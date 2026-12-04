/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Basic -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroMono
import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroTac
import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroDualCfg
import Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordEmit

/-!
# Touched-address (`OKT`) sidecar for `InlineEncodeSessionRecord`

Untrusted, strictly additive sidecar proving `encodeSessionRecordFin_exitsTouched`,
`encodeSessionRecordOp_OKT`, and `atomicEncodeSessionRecordTbl_OKT` (`64 ≤ w`, every `B`).
Uses time-monotone `MonoInv` / `MonoPT.toBPT_of_detB_time` paired with the existing functional
`DetB` specs (`prologue_det`, `stage0A_det`, `stageB_det`, `stageC_det`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Inline.EncodeSessionRecord

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits
  wordsFor instBitCodecList)
open _root_.ReductionDsl (Ty Env Expr AtomicPureOp partyToBool ghostStIo binStIo hdrT hdrOfV
  e2eRecordExtras e2eEncodeSessionRecord atomicSig atomicPureOps)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (PublicKey MessageKeyGenerator SenderChain ReceiverChain GhostState)
open CryptoVerification.E2E (Bytes encodeRecordUnderExtras ofU8)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe execs_cons execs_nil execs_append
  execs_time)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF
  u1 u2 u3 u4 u5 rdCode wrCode stepCode bodyCode copyLoop copyLoop_length)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_length)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (ProPre)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord (recCapBytes u32Fld lenFld
  AppendSt17 RecOutSt KeepScr1
  ldScr stScr constByte const32 const256 const768000 maskMod64XACode sext32XACode
  append17SetupCode append17FinCode emitField17Code emitFalse17Code emitTrue17Code emitField32Code
  rdKCode lebLenBody lebLenLoop lebLenCode u32FldLenCode i32FldLenCode
  emitCByteWriteArm emitCByteReg emitCRaw32Body emitCRaw32Loop emitCRaw32
  emitCFramedPrep emitCFramedBytes emitCPadBody emitCPadLoop emitCPad
  copyRaw256Body copyRaw256Loop copyRaw256Code copyNatPre copyNatFastBody copyNatFastLoop
  copyNatTailProbe copyNatTailBody copyNatTailLoop copyNatCode)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan (SliceAt
  encode_idKey_len encode_pk_len encode_privKey_len encode_ghostState_eq encode_opt_none encode_opt_some encode_senderChain_eq
  encode_chainKey_eq encode_receiverChain_eq encode_messageKey_eq encode_list_nil encode_list_cons
  MkTableAt tblSize tblSize_le_ghostStIo RcTableAt rcWireBody sessWireBody rdBitCode scan1Body scan1Loop
  scan1BytesCode mkBodyLenCode loadPackBytes emitCPackBody emitCPackLoop emitCPack
  emitCTagDynLen emitCTagVarStep emitCTagVarBody emitCTagVarLoop emitCTagVar
  emitCU32C emitCI32C emitCLenHdr)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordStageA (rTop rLeft rGhost
  rRegA rL1 rRegB rL2 rBobR rH0 rH1 rEk rH2 rSpk rH3 rOpkOpt rH4 rPqspk rKem RecordLayout
  ldArgX maskLoad32E pro0Code pro1aCode pro1bCode pro2Code pro3Code pro4Code prologueCode addTot
  segA1aCode segA1bCode segA1cCode segA1Code scSomeArm segA2Code mkScanBody mkScanLoop rcHeadCode
  ckSomeArm rcTailCode rcScanBody rcScanLoop segA3Code pendAliceArm pendBobArm pendTrueArm
  segA4Code segA5Code segA6Code copyScrBody copyScrLoop segA7Code stageACode stage0ACode
  Stage0APost prologue_det stage0A_det)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordStageBC (StageBCPre
  KeepCore KeepNo3 rcsIoSum scWireOut
  SrkTableAt srkTableAt_of_rcTableAt BlobAt.mono_ext emitPack2Raw32Code emitPack3Raw32Code
  emitReadU32FldCode emitScrU32FldCode peekCkIdxCode emitChainKeyHdr skCkBody skCkLoop skCkSetup
  segB0Code b1KeyStepBody b1KeyStepLoop segB1Code mkSeedArm mkEmitBody mkEmitLoop peekScIdxCode
  chainHdrSender chainHdrRecv chainLoopBody chainLoop segB23Code pendLenAlice pendPreArm
  b4EkLoopBody b4EkLoop kybEmitArm b4Field14Code b4Field15Code segB4Code stageBCode zipProbeCode
  zipSrkStep stageCLoopBody stageCLoop stageCCode stageBCCode encode_binState_length_le
  segB0_det segB1_det segB23_det segB4_det stageB_det stageC_det)
open Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord (encodeSessionRecordFin
  encSRExtra extract_recordLayout encodeSessionRecordOp encodeSessionRecordOp_OK
  atomicEncodeSessionRecordTbl)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (isSimple isSimpleAll InstrTouchedBelow
  InstrsTouchedBelow instrsTouchedBelow_append BlockExitsTouched genTouched_un InlineOp.OKT InlineTbl.OKT)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore (blockAt_split_wp
  BlockPostTouched simple_blockPostTouched execs_preserves isSimpleAll_of_noMemSimpleAll
  noMemSimpleAll_instrsTouchedBelow execs_mem_of_noMemSimpleAll scrStraightCheck scrStraight_pt)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroMono (MonoPT MonoInv
  blockAt_rawWhile_parts)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCfg (shiftInstr shiftCode shiftCode_length)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroDualCfg (V16 DCVal DCSt DCSpec
  DCStSat dcValSat dcCheck dcCheck_mono isNoJump shiftCode_nil shiftCode_cons
  shiftCode_append shiftCode_of_isNoJump)

private theorem add_div_le_add_div_succ {a b c : Nat} (hc : 0 < c) :
    (a + b) / c ≤ a / c + b / c + 1 := by
  have ha := Nat.div_add_mod a c
  have hb := Nat.div_add_mod b c
  have hma := Nat.mod_lt a hc
  have hmb := Nat.mod_lt b hc
  have hle : a + b < c * (a / c + b / c + 2) := by
    rw [Nat.mul_add, Nat.mul_add]; omega
  have := Nat.div_lt_of_lt_mul hle
  omega


/-! ## 1. Universal straight-line leaves & parametric `shiftCode` rewrite helpers -/

section MonoLeaves

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

private def keep11 : Fin numRegs → Bool := fun i => decide (i.val < 11)
private def keep11NoA : Fin numRegs → Bool := fun i => decide (i.val < 11 ∧ i ≠ xA)

private theorem rdBit_exec_facts (B0 : Nat) (c : RAMCfg numRegs)
    (hB : c.data.regs xA + c.data.regs xS / c.data.regs xW < B0) :
    (execs rdBitCode c).data.mem = c.data.mem ∧
    (execs rdBitCode c).data.regs u3 ≤ 1 ∧
    (execs rdBitCode c).data.regs u4 = 0 ∧
    (∀ i : Fin numRegs, i.val < 11 → (execs rdBitCode c).data.regs i = c.data.regs i) ∧
    (c.data.regs xMask = 2 ^ c.data.regs xW - 1 → 0 < c.data.regs xW →
      (execs rdBitCode c).data.regs u3 = (sb (c.data.regs xW) c.data.mem (c.data.regs xA) (c.data.regs xS)).toNat) ∧
    InstrsTouchedBelow B0 rdBitCode c := by
  refine ⟨rfl, ?_, rfl, fun i hi => execs_preserves keep11 rdBitCode c (by decide) i (by simp [keep11, hi]), ?_, ?_⟩
  · simp +decide only [rdBitCode, execs_cons, execs_nil, exec, set_regs, RAMBinOp.eval, Function.update_apply,
      ite_true, ite_false]
    exact Nat.and_le_right
  · intro hM hW0
    simp +decide only [rdBitCode, execs_cons, execs_nil, exec, set_regs, RAMBinOp.eval, Function.update_apply,
      ite_true, ite_false, hM]
    change (c.data.mem (c.data.regs xA + c.data.regs xS / c.data.regs xW) &&& (2 ^ c.data.regs xW - 1)) >>>
      (c.data.regs xS % c.data.regs xW) &&& 1 = (sb (c.data.regs xW) c.data.mem (c.data.regs xA) (c.data.regs xS)).toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    have htb : (c.data.mem (c.data.regs xA + c.data.regs xS / c.data.regs xW) % 2 ^ c.data.regs xW).testBit
        (c.data.regs xS % c.data.regs xW) =
        (c.data.mem (c.data.regs xA + c.data.regs xS / c.data.regs xW)).testBit (c.data.regs xS % c.data.regs xW) := by
      rw [Nat.testBit_mod_two_pow]; simp [Nat.mod_lt _ hW0]
    rw [sb, ← htb, Nat.testBit_eq_decide_div_mod_eq]
    generalize c.data.mem (c.data.regs xA + c.data.regs xS / c.data.regs xW) % 2 ^ c.data.regs xW /
        2 ^ (c.data.regs xS % c.data.regs xW) = q
    cases Nat.mod_two_eq_zero_or_one q <;> simp_all
  · simp +decide only [rdBitCode, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
      Function.update_apply, ite_true, ite_false, true_and, and_true]; exact hB

private theorem rdK_exec_facts (k1 k2 B0 : Nat) (c : RAMCfg numRegs)
    (hB : c.data.regs xA + c.data.regs xS / c.data.regs xW + 1 < B0) :
    (execs (rdKCode k1 k2) c).data.mem = c.data.mem ∧
    (∀ i : Fin numRegs, i.val < 11 → (execs (rdKCode k1 k2) c).data.regs i = c.data.regs i) ∧
    InstrsTouchedBelow B0 (rdKCode k1 k2) c := by
  have hkp : Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.progPreserves keep11 (rdKCode k1 k2) = true := by
    simp [rdKCode, Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.progPreserves,
      Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.instrPreserves, keep11]
  refine ⟨rfl, fun i hi => execs_preserves keep11 (rdKCode k1 k2) c hkp i (by simp [keep11, hi]), ?_⟩
  simp +decide only [rdKCode, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
    Function.update_apply, ite_true, ite_false, true_and, and_true]; omega


private theorem wrCode_exec_facts (B0 : Nat) (c : RAMCfg numRegs)
    (hB : c.data.regs xD + c.data.regs xP / c.data.regs xW + 1 < B0) :
    (∀ z < c.data.regs xD, (execs wrCode c).data.mem z = c.data.mem z) ∧
    (∀ i : Fin numRegs, i.val < 11 → (execs wrCode c).data.regs i = c.data.regs i) ∧
    InstrsTouchedBelow B0 wrCode c := by
  refine ⟨fun z hz => ?_, fun i hi => execs_preserves keep11 wrCode c (by decide) i (by simp [keep11, hi]), ?_⟩
  · simp +decide only [wrCode, execs_cons, execs_nil, exec, set_regs, RAMBinOp.eval,
      Function.update_apply, ite_true, ite_false]
    generalize c.data.regs xP / c.data.regs xW = q
    simp [show z ≠ c.data.regs xD + q by omega, show z ≠ c.data.regs xD + q + 1 by omega]
  · simp +decide only [wrCode, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem,
      RAMBinOp.eval, Function.update_apply, ite_true, ite_false, true_and, and_true]; omega

private theorem noMem_mono {o len : Nat} (keep : Fin numRegs → Bool) (is : List (RAMInstr numRegs))
    {Inv : RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o is) (hlen : is.length = len := by rfl)
    (hnm : Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.isNoMemSimpleAll is = true := by decide)
    (hkp : Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.progPreserves keep is = true := by decide)
    (hInv : ∀ c c', Inv c → c.time ≤ c'.time → c'.data.mem = c.data.mem →
      (∀ i, keep i = true → c'.data.regs i = c.data.regs i) → Inv c')
    (hB : ∀ c c', c.time ≤ c'.time → c'.data.mem = c.data.mem →
      (∀ i, keep i = true → c'.data.regs i = c.data.regs i) → B c ≤ B c') :
    MonoInv (spec := spec) w M p o len Inv B :=
  MonoInv.noMem is hb hlen hnm fun c hI =>
    have ht : c.time ≤ (execs is c).time := by simp
    have hm := execs_mem_of_noMemSimpleAll hnm c
    have hr := execs_preserves keep is c hkp
    ⟨hInv c (execs is c) hI ht hm hr, hB c (execs is c) ht hm hr⟩


private theorem MonoPT.seqM {o o₂ la lb : Nat} {P Q R : RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (h1 : MonoPT (spec := spec) w M p o la P (fun c c' => Q c' ∧ B c ≤ B c') B)
    (h2 : MonoPT (spec := spec) w M p o₂ lb Q (fun c c' => R c' ∧ B c ≤ B c') B)
    (ho : o + la = o₂ := by omega) :
    MonoPT (spec := spec) w M p o (la + lb) P (fun c c' => R c' ∧ B c ≤ B c') B :=
  MonoPT.seq h1 h2 ho (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h.2)
    (fun _ _ _ _ _ h1' h2' => ⟨h2'.1, le_trans h1'.2 h2'.2⟩)

private theorem MonoPT.seqM_end {o o₂ la lb : Nat} {P Q : RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (h1 : MonoPT (spec := spec) w M p o la P (fun c c' => Q c' ∧ B c ≤ B c') B)
    (h2 : MonoPT (spec := spec) w M p o₂ lb Q (fun c c' => B c ≤ B c') B)
    (ho : o + la = o₂ := by omega) :
    MonoPT (spec := spec) w M p o (la + lb) P (fun c c' => B c ≤ B c') B :=
  MonoPT.seq h1 h2 ho (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ h1' h2' => le_trans h1'.2 h2')

private theorem MonoPT.seqM_true {o o₂ la lb : Nat} {P Q : RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (h1 : MonoPT (spec := spec) w M p o la P (fun c c' => Q c' ∧ B c ≤ B c') B)
    (h2 : MonoPT (spec := spec) w M p o₂ lb Q (fun c c' => B c ≤ B c') B)
    (ho : o + la = o₂ := by omega) :
    MonoPT (spec := spec) w M p o (la + lb) P (fun _ _ => True) B :=
  MonoPT.seq h1 h2 ho (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ => trivial)

private abbrev updS2 (hp1 v : Nat) (c : RAMCfg numRegs) : RAMCfg numRegs :=
  { c with pc := c.pc + 3, data := ⟨Function.update (Function.update c.data.regs u5 2) u1 (hp1 + 2), Function.update c.data.mem (hp1 + 2) v⟩, time := c.time + 3, touched := insert (hp1 + 2) c.touched }



private theorem v16_get_ofFn {α : Type} (f : Fin numRegs → α) (i : Fin numRegs) :
    (V16.ofFn f).get i = f i := by fin_cases i <;> rfl

private theorem shiftCode_iteCode (o o0 : Nat) (cnd : RAMCond numRegs) (e t : List (RAMInstr numRegs)) :
    shiftCode o (iteCode cnd e t o0) = iteCode cnd (shiftCode o e) (shiftCode o t) (o + o0) := by
  simp only [iteCode, shiftCode_cons, shiftCode_append, shiftInstr, shiftCode_length]
  congr 1; · congr 1; omega
  · congr 1; congr 1; congr 1; omega

private theorem shiftCode_rdBit (o : Nat) : shiftCode o rdBitCode = rdBitCode := shiftCode_of_isNoJump o (by decide)
private theorem shiftCode_rdK (o k1 k2 : Nat) : shiftCode o (rdKCode k1 k2) = rdKCode k1 k2 := by
  simp only [rdKCode, shiftCode_cons, shiftCode_nil, shiftInstr]
private theorem shiftCode_ldScr (o s : Nat) (d : Fin numRegs) : shiftCode o (ldScr s d) = ldScr s d := by
  simp only [ldScr, shiftCode_cons, shiftCode_nil, shiftInstr]
private theorem shiftCode_stScr (o s : Nat) (r : Fin numRegs) : shiftCode o (stScr s r) = stScr s r := by
  simp only [stScr, shiftCode_cons, shiftCode_nil, shiftInstr]
private theorem shiftCode_constByte (o : Nat) (d : Fin numRegs) (b : BitVec 8) : shiftCode o (constByte d b) = constByte d b := by
  simp only [constByte, shiftCode_cons, shiftCode_nil, shiftInstr]
private theorem shiftCode_const32 (o : Nat) (d : Fin numRegs) : shiftCode o (const32 d) = const32 d := by
  simp only [const32, shiftCode_cons, shiftCode_nil, shiftInstr]
private theorem shiftCode_const256 (o : Nat) (d : Fin numRegs) : shiftCode o (const256 d) = const256 d := by
  simp only [const256, shiftCode_cons, shiftCode_nil, shiftInstr]
private theorem shiftCode_rdCode (o : Nat) : shiftCode o rdCode = rdCode := shiftCode_of_isNoJump o (by decide)
private theorem shiftCode_maskMod64 (o : Nat) : shiftCode o maskMod64XACode = maskMod64XACode := shiftCode_of_isNoJump o (by decide)
private theorem shiftCode_sext32 (o : Nat) : shiftCode o sext32XACode = sext32XACode := shiftCode_of_isNoJump o (by decide)
private theorem shiftCode_emitF17 (o k : Nat) : shiftCode o (emitField17Code k) = emitField17Code k := by
  simp only [emitField17Code, wrCode, shiftCode_append, shiftCode_cons, shiftCode_nil, shiftInstr]
private theorem shiftCode_cByteArm (o : Nat) : shiftCode o emitCByteWriteArm = emitCByteWriteArm := shiftCode_of_isNoJump o (by decide)
private theorem shiftCode_addTot (o : Nat) (r : Fin numRegs) : shiftCode o (addTot r) = addTot r := by
  simp only [addTot, shiftCode_append, shiftCode_ldScr, shiftCode_stScr, shiftCode_cons, shiftCode_nil, shiftInstr]
private theorem shiftCode_body (o : Nat) : shiftCode o bodyCode = bodyCode := shiftCode_of_isNoJump o (by decide)
private theorem shiftCode_copyRawB (o : Nat) : shiftCode o copyRaw256Body = copyRaw256Body := shiftCode_of_isNoJump o (by decide)
private theorem shiftCode_copyNatPre (o : Nat) : shiftCode o copyNatPre = copyNatPre := shiftCode_of_isNoJump o (by decide)
private theorem shiftCode_copyNatFast (o : Nat) : shiftCode o copyNatFastBody = copyNatFastBody := shiftCode_of_isNoJump o (by decide)
private theorem shiftCode_copyNatProbe (o : Nat) : shiftCode o copyNatTailProbe = copyNatTailProbe := shiftCode_of_isNoJump o (by decide)
private theorem shiftCode_copyNatTail (o : Nat) : shiftCode o copyNatTailBody = copyNatTailBody := shiftCode_of_isNoJump o (by decide)

private theorem shiftCode_lebLen (o o0 : Nat) : shiftCode o (lebLenCode o0) = lebLenCode (o + o0) := by
  simp only [lebLenCode, lebLenLoop, lebLenBody, shiftCode_append,
    shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc]

private theorem shiftCode_u32FldLen (o o0 : Nat) : shiftCode o (u32FldLenCode o0) = u32FldLenCode (o + o0) := by
  simp only [u32FldLenCode, shiftCode_append, shiftCode_iteCode, shiftCode_lebLen,
    shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc]

private theorem shiftCode_i32FldLen (o o0 : Nat) : shiftCode o (i32FldLenCode o0) = i32FldLenCode (o + o0) := by
  simp only [i32FldLenCode, shiftCode_append, shiftCode_iteCode, shiftCode_lebLen, shiftCode_sext32,
    shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc]

private theorem shiftCode_scan1 (o o0 : Nat) : shiftCode o (scan1BytesCode o0) = scan1BytesCode (o + o0) := by
  simp only [scan1BytesCode, scan1Loop, scan1Body, shiftCode_append, shiftCode_rdBit,
    shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc]

private theorem shiftCode_mkBodyLen (o o0 : Nat) : shiftCode o (mkBodyLenCode o0) = mkBodyLenCode (o + o0) := by
  simp only [mkBodyLenCode, shiftCode_append, shiftCode_iteCode, shiftCode_u32FldLen, shiftCode_lebLen,
    shiftCode_maskMod64, shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc]

private theorem shiftCode_emitCByteReg (o o0 : Nat) : shiftCode o (emitCByteReg o0) = emitCByteReg (o + o0) := by
  simp only [emitCByteReg, shiftCode_append, shiftCode_iteCode, shiftCode_cByteArm,
    shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc]

private theorem shiftCode_emitCPackLoop (o o0 : Nat) : shiftCode o (emitCPackLoop o0) = emitCPackLoop (o + o0) := by
  simp only [emitCPackLoop, emitCPackBody, shiftCode_append, shiftCode_emitCByteReg, shiftCode_const256,
    shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc]

private theorem shiftCode_emitCPack (bs : List (BitVec 8)) (o o0 : Nat)
    (hnm : isNoJump (loadPackBytes bs) = true) :
    shiftCode o (emitCPack bs o0) = emitCPack bs (o + o0) := by
  simp only [emitCPack, shiftCode_append, shiftCode_emitCPackLoop,
    shiftCode_of_isNoJump o hnm, shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc]

private theorem shiftCode_emitCTagDynLen (tag : BitVec 8) (base o o0 : Nat) :
    shiftCode o (emitCTagDynLen tag base o0) = emitCTagDynLen tag base (o + o0) := by
  simp only [emitCTagDynLen, shiftCode_append, shiftCode_emitCPackLoop, shiftCode_constByte,
    shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc]

private theorem shiftCode_emitCTagVar (tag : BitVec 8) (o o0 : Nat) :
    shiftCode o (emitCTagVar tag o0) = emitCTagVar tag (o + o0) := by
  simp only [emitCTagVar, emitCTagVarLoop, emitCTagVarBody, emitCTagVarStep, shiftCode_append,
    shiftCode_emitCByteReg, shiftCode_constByte,
    shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc]

private theorem shiftCode_emitCU32C (tag : BitVec 8) (o o0 : Nat) :
    shiftCode o (emitCU32C tag o0) = emitCU32C tag (o + o0) := by
  simp only [emitCU32C, shiftCode_append, shiftCode_iteCode, shiftCode_emitCTagVar,
    shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc]

private theorem shiftCode_emitCI32C (tag : BitVec 8) (o o0 : Nat) :
    shiftCode o (emitCI32C tag o0) = emitCI32C tag (o + o0) := by
  simp only [emitCI32C, shiftCode_append, shiftCode_iteCode, shiftCode_emitCTagVar, shiftCode_sext32,
    shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc]

private theorem shiftCode_emitCLenHdr (tag : BitVec 8) (o o0 : Nat) :
    shiftCode o (emitCLenHdr tag o0) = emitCLenHdr tag (o + o0) := by
  simp only [emitCLenHdr, shiftCode_append, shiftCode_maskMod64, shiftCode_emitCTagVar, Nat.add_assoc]

private theorem shiftCode_emitCRaw32 (o o0 : Nat) :
    shiftCode o (emitCRaw32 o0) = emitCRaw32 (o + o0) := by
  simp only [emitCRaw32, emitCRaw32Loop, emitCRaw32Body, shiftCode_append,
    shiftCode_emitCByteReg, shiftCode_const32, shiftCode_rdK,
    shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc]

private theorem shiftCode_emitCFramedBytes (o o0 : Nat) :
    shiftCode o (emitCFramedBytes o0) = emitCFramedBytes (o + o0) := by
  simp only [emitCFramedBytes, emitCFramedPrep, copyLoop, shiftCode_append,
    shiftCode_body, shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc]

private theorem shiftCode_emitCPad (k1 k2 o o0 : Nat) :
    shiftCode o (emitCPad k1 k2 o0) = emitCPad k1 k2 (o + o0) := by
  simp only [emitCPad, emitCPadLoop, emitCPadBody, shiftCode_append,
    shiftCode_iteCode, shiftCode_emitCByteReg, shiftCode_rdCode,
    shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc]

private theorem shiftCode_emitReadU32Fld (tag : BitVec 8) (o o0 : Nat) :
    shiftCode o (emitReadU32FldCode tag o0) = emitReadU32FldCode tag (o + o0) := by
  simp only [emitReadU32FldCode, shiftCode_append, shiftCode_emitCU32C, shiftCode_rdK,
    shiftCode_const32, shiftCode_ldScr, shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc]

private theorem shiftCode_emitScrU32Fld (s : Nat) (tag : BitVec 8) (o o0 : Nat) :
    shiftCode o (emitScrU32FldCode s tag o0) = emitScrU32FldCode s tag (o + o0) := by
  simp only [emitScrU32FldCode, shiftCode_append, shiftCode_emitCU32C, shiftCode_ldScr, Nat.add_assoc]

private theorem shiftCode_copyRaw256 (o o0 : Nat) :
    shiftCode o (copyRaw256Code o0) = copyRaw256Code (o + o0) := by
  simp only [copyRaw256Code, copyRaw256Loop, shiftCode_append,
    shiftCode_copyRawB, shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc]

private theorem shiftCode_copyNat (o o0 : Nat) :
    shiftCode o (copyNatCode o0) = copyNatCode (o + o0) := by
  simp only [copyNatCode, copyNatTailLoop, copyNatFastLoop, shiftCode_append,
    shiftCode_copyNatPre, shiftCode_copyNatFast, shiftCode_copyNatProbe, shiftCode_copyNatTail,
    shiftCode_emitF17, shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc]

private theorem shiftCode_segA16 (o : Nat) :
    shiftCode o (segA1Code 0 ++ segA2Code 170 ++ segA3Code 255 ++ segA4Code 617 ++ segA5Code 753 ++ segA6Code 814) =
    segA1Code o ++ segA2Code (o + 170) ++ segA3Code (o + 255) ++ segA4Code (o + 617) ++ segA5Code (o + 753) ++ segA6Code (o + 814) := by
  have h1 : shiftCode o (segA1Code 0) = segA1Code o := by
    simp only [segA1Code, segA1aCode, segA1bCode, segA1cCode, shiftCode_append,
      shiftCode_u32FldLen, shiftCode_rdK, shiftCode_rdBit, shiftCode_const32, shiftCode_const256,
      shiftCode_constByte, shiftCode_ldScr, shiftCode_addTot,
      shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc]
  have h2 : shiftCode o (segA2Code 170) = segA2Code (o + 170) := by
    simp only [segA2Code, scSomeArm, shiftCode_append, shiftCode_iteCode, shiftCode_u32FldLen,
      shiftCode_rdBit, shiftCode_rdK, shiftCode_const32, shiftCode_const256, shiftCode_constByte,
      shiftCode_ldScr, shiftCode_addTot, shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc]
  have h3 : shiftCode o (segA3Code 255) = segA3Code (o + 255) := by
    simp only [segA3Code, rcScanLoop, rcScanBody, rcHeadCode, ckSomeArm, rcTailCode, mkScanLoop,
      mkScanBody, shiftCode_append, shiftCode_iteCode, shiftCode_u32FldLen,
      shiftCode_lebLen, shiftCode_scan1, shiftCode_mkBodyLen, shiftCode_rdBit, shiftCode_rdK,
      shiftCode_const32, shiftCode_const256, shiftCode_constByte, shiftCode_ldScr, shiftCode_stScr,
      shiftCode_maskMod64, shiftCode_addTot, shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc]
  have h4 : shiftCode o (segA4Code 617) = segA4Code (o + 617) := by
    simp only [segA4Code, pendTrueArm, pendAliceArm, pendBobArm, shiftCode_append, shiftCode_iteCode,
      shiftCode_u32FldLen, shiftCode_i32FldLen, shiftCode_lebLen, shiftCode_rdBit, shiftCode_constByte,
      shiftCode_ldScr, shiftCode_stScr, shiftCode_addTot, shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc]
  have h5 : shiftCode o (segA5Code 753) = segA5Code (o + 753) := by
    simp only [segA5Code, shiftCode_append, shiftCode_u32FldLen,
      shiftCode_constByte, shiftCode_ldScr, shiftCode_addTot,
      shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc]
  have h6 : shiftCode o (segA6Code 814) = segA6Code (o + 814) := by
    simp only [segA6Code, shiftCode_append, shiftCode_iteCode, shiftCode_scan1, shiftCode_lebLen,
      shiftCode_maskMod64, shiftCode_addTot, shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc]
  simp only [shiftCode_append, h1, h2, h3, h4, h5, h6]

private theorem shiftCode_b4a (o : Nat) :
    shiftCode o (([.const u1 0] ++ stScr 3 u1 ++ [.const u4 2]) ++ b4EkLoop 5 ++ b4Field14Code 602) =
    ([.const u1 0] ++ stScr 3 u1 ++ [.const u4 2]) ++ b4EkLoop (o + 5) ++ b4Field14Code (o + 602) := by
  have hL : shiftCode o (b4EkLoop 5) = b4EkLoop (o + 5) := by
    simp only [b4EkLoop, b4EkLoopBody, pendPreArm, pendLenAlice, shiftCode_append,
      shiftCode_iteCode, shiftCode_lebLen, shiftCode_i32FldLen, shiftCode_emitCTagDynLen,
      shiftCode_emitCTagVar, shiftCode_emitCI32C, shiftCode_emitScrU32Fld, shiftCode_emitCPad,
      shiftCode_emitCPack [0x6a#8, 0x21#8, 0x05#8] _ _ (by decide),
      shiftCode_emitCPack [0x12#8, 0x21#8, 0x05#8] _ _ (by decide),
      shiftCode_ldScr, shiftCode_stScr, shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc]
  have h14 : shiftCode o (b4Field14Code 602) = b4Field14Code (o + 602) := by
    simp only [b4Field14Code, kybEmitArm, shiftCode_append, shiftCode_iteCode, shiftCode_u32FldLen,
      shiftCode_emitCLenHdr, shiftCode_emitScrU32Fld, shiftCode_emitCPad,
      shiftCode_emitCPack [0x12#8, 0xa1#8, 0x0c#8, 0x08#8] _ _ (by decide),
      shiftCode_constByte, shiftCode_ldScr, shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc]
  simp only [shiftCode_append, hL, h14, shiftCode_stScr, shiftCode_cons, shiftCode_nil, shiftInstr]

private theorem shiftCode_b4b (o : Nat) :
    shiftCode o (b4Field15Code 0) = b4Field15Code o := by
  simp only [b4Field15Code, shiftCode_append, shiftCode_iteCode, shiftCode_scan1,
    shiftCode_emitCLenHdr, shiftCode_emitCFramedBytes, shiftCode_ldScr, shiftCode_stScr,
    shiftCode_cons, shiftCode_nil, shiftInstr]

end MonoLeaves

/-! ## 2. Stage 0 + Stage (a) (`prologue_pt`, `stageA_mono`, `stage0A_pt`) -/

section Stage0A

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

private def ProSt (hp0 : Nat) (m0 : Nat → Nat) (curF : Nat) (c : RAMCfg numRegs) : Prop :=
  c.data.regs regHp = hp0 ∧ c.data.regs xF = curF ∧ ∀ x < hp0, c.data.mem x = m0 x

private theorem pro_scr_upd {o hp0 B0 f : Nat} {m0 : Nat → Nat}
    (code : List (RAMInstr numRegs)) (hb : BlockAt p o code)
    (hchk : scrStraightCheck regHp (fun i => decide (i = xF))
      (fun k => decide (k < 16)) (fun k => decide (k < 16)) code = true)
    (hB : hp0 + 16 ≤ B0) :
    BlockPostTouched (spec := spec) w M p o code.length (ProSt hp0 m0 f)
      (fun _ c' => ProSt hp0 m0 f c') (fun _ => B0) :=
  scrStraight_pt regHp hp0 (fun i => decide (i = xF)) (fun k => decide (k < 16))
    (fun k => decide (k < 16)) (ProSt hp0 m0 f) code hb hchk (fun _ h => h.1)
    (fun _ d _ ⟨hHp, hF, hlow⟩ hkd hne =>
      ⟨by simp [MainSecurity.RAMData.set, hne.symm, hHp],
       by have hFne : xF ≠ d := fun e => by subst e; simp at hkd
          simp [MainSecurity.RAMData.set, hFne, hF], hlow⟩)
    (fun _ d _ ⟨hHp, hF, hlow⟩ hkd hne =>
      ⟨by simp [MainSecurity.RAMData.set, hne.symm, hHp],
       by have hFne : xF ≠ d := fun e => by subst e; simp at hkd
          simp [MainSecurity.RAMData.set, hFne, hF], hlow⟩)
    (fun _ k _ ⟨hHp, hF, hlow⟩ _ =>
      ⟨hHp, hF, fun x hx => by simp [Function.update_of_ne (by omega : x ≠ hp0 + k), hlow x hx]⟩)
    (fun k hk => by simp only [decide_eq_true_eq] at hk; omega)
    (fun k hk => by simp only [decide_eq_true_eq] at hk; omega)

private theorem maskLoad32E_pt {o B0 : Nat} (hb : BlockAt p o maskLoad32E) :
    BlockPostTouched (spec := spec) w M p o 10
      (fun c => c.data.regs u1 + 1 < B0)
      (fun c c' => c'.data.mem = c.data.mem ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i)
      (fun _ => B0) :=
  simple_blockPostTouched maskLoad32E hb rfl fun c _ hu1 _ =>
    ⟨⟨rfl, fun i hi hA => execs_preserves keep11NoA maskLoad32E c (by decide) i (by simp [keep11NoA, hi, hA])⟩,
     by simp +decide only [maskLoad32E, const32, List.cons_append, List.nil_append, InstrsTouchedBelow,
          InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
          true_and, and_true]; exact hu1⟩

private theorem pro_ldMask {o hp0 B0 curF nextF ptr : Nat} {m0 : Nat → Nat}
    (hb : BlockAt p o ([.const u5 1, .bin .add xF xF u5, .load xF xF, .load u1 xF] ++ maskLoad32E))
    (hnext : m0 (curF + 1) = nextF) (hptr : m0 nextF = ptr)
    (hcurB : curF + 1 < hp0) (hnextB : nextF < hp0) (hptrB : ptr + 1 < B0) (hhpB : hp0 ≤ B0) :
    BlockPostTouched (spec := spec) w M p o 14 (ProSt hp0 m0 curF)
      (fun _ c' => ProSt hp0 m0 nextF c') (fun _ => B0) := by
  obtain ⟨hb1, hb2⟩ := blockAt_split_wp 4 hb rfl
  have h1 : BlockPostTouched (spec := spec) w M p o 4 (ProSt hp0 m0 curF)
      (fun _ c₁ => ProSt hp0 m0 nextF c₁ ∧ c₁.data.regs u1 = ptr) (fun _ => B0) :=
    simple_blockPostTouched _ hb1 rfl fun c _ ⟨hHp, hF, hlow⟩ _ => by
      have hm1 : c.data.mem (curF + 1) = nextF := (hlow _ hcurB).trans hnext
      have hm2 : c.data.mem nextF = ptr := (hlow _ hnextB).trans hptr
      exact ⟨⟨⟨by det_simp [hHp], by det_simp [hF, hm1], hlow⟩, by det_simp [hF, hm1, hm2]⟩,
        by simp +decide only [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval,
             Function.update_apply, ite_true, ite_false, true_and, and_true, hF, hm1]; omega⟩
  exact h1.seq1 ((maskLoad32E_pt (spec := spec) (B0 := B0) hb2).conseq
    (fun _ ⟨_, hu1⟩ => by rw [hu1]; exact hptrB)
    (fun _ _ ⟨⟨hHp, hF, hlow⟩, _⟩ ⟨hm, hk⟩ =>
      ⟨(hk regHp (by decide) (by decide)).trans hHp, (hk xF (by decide) (by decide)).trans hF,
       fun x hx => (congrFun hm x).trans (hlow x hx)⟩))

private theorem prologue_pt (dst o : Nat) (hb : BlockAt p o (prologueCode w dst o))
    (fp hp0 hb0 f0 q0 B0 : Nat) (m0 : Nat → Nat)
    (regA regB bobR spkU pqspkU : Nat) (opkOpt : Option Nat)
    (ek kem : List (BitVec 8)) (g : GhostState Bytes)
    (hw : 64 ≤ w) (hdst_fit : Fits w dst)
    (hL : RecordLayout w fp hp0 hb0 dst m0 regA regB bobR spkU pqspkU opkOpt ek kem g)
    (hfh : Fits w (hp0 + 20)) (hB : hp0 + 16 ≤ B0) :
    BlockPostTouched (spec := spec) w M p o 187 (ProPre fp hp0 m0 q0 f0)
      (fun _ c' => c'.data.regs regHp = hp0 ∧ c'.data.regs xW = w ∧
        c'.data.regs xA = rGhost m0 fp dst + 1 ∧ c'.data.regs xS = 1 ∧
        c'.data.mem (hp0 + 1) = rGhost m0 fp dst + 1 ∧ c'.data.mem (hp0 + 6) = hp0 + 16)
      (fun _ => B0) := by
  obtain ⟨_, hdet⟩ := prologue_det (spec := spec) (M := M) dst o hb fp hp0 hb0 f0 q0 m0
    regA regB bobR spkU pqspkU opkOpt ek kem g hw hdst_fit hL hfh
  refine (BlockPostTouched.of_detB hdet ?_).conseq (fun _ h => h)
    (fun _ _ _ hS => ⟨hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1,
      hS.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
  have htop := hL.htop; have hleft := hL.hleft; have hl1 := hL.hl1; have hl2 := hL.hl2
  have hh0 := hL.hh0; have hh1 := hL.hh1; have hh2 := hL.hh2; have hh3 := hL.hh3; have hh4 := hL.hh4
  have hdst_hp : fp + (dst + 1) < hp0 := lt_of_lt_of_le hL.hdst hL.hhb
  have ha_g_le : rGhost m0 fp dst + 1 ≤ hp0 := by obtain ⟨_, _, hp_top, _⟩ := hL.bGhost; omega
  obtain ⟨hb0, hbr1⟩ := blockAt_split_wp 32
    (show BlockAt p o (pro0Code w dst ++ (pro1aCode ++ (pro1bCode ++
      (pro2Code ++ (pro3Code (o + 119) ++ pro4Code))))) by
      simpa [prologueCode, List.append_assoc] using hb) rfl
  obtain ⟨hb1a, hbr2⟩ := blockAt_split_wp 28 hbr1 rfl
  obtain ⟨hb1b, hbr3⟩ := blockAt_split_wp 28 hbr2 rfl
  obtain ⟨hb2, hbr4⟩ := blockAt_split_wp 31 hbr3 rfl
  obtain ⟨hb3, hb4⟩ := blockAt_split_wp 27 hbr4 rfl
  -- pro0Code
  set p0a := [RAMInstr.const u1 1, .const xW w, .bin .sub xMask xW u1, .bin .shiftLeft u2 u1 xMask,
    .bin .sub xMask u2 u1, .bin .add xMask u2 xMask] ++ ldArgX dst ++
    [.const u5 1, .bin .add u1 xF u5, .load xA u1, .bin .add xA xA u5] ++ stScr 1 xA ++ [.const xS 0]
  obtain ⟨hb0a, hb0bc⟩ := blockAt_split_wp 19
    (show BlockAt p o (p0a ++ (rdBitCode ++ (stScr 2 u3 ++ [.copy xB u3]))) by
      simpa [pro0Code, p0a, List.append_assoc] using hb0) (by simp [p0a, ldArgX])
  obtain ⟨hb0b, hb0c⟩ := blockAt_split_wp 9 hb0bc rfl
  have s0 : BlockPostTouched (spec := spec) w M p o 32 (ProPre fp hp0 m0 q0 f0)
      (fun _ c' => ProSt hp0 m0 (rTop m0 fp dst) c') (fun _ => B0) := by
    have s0a : BlockPostTouched (spec := spec) w M p o 19 (ProPre fp hp0 m0 q0 f0)
        (fun _ c₁ => ProSt hp0 m0 (rTop m0 fp dst) c₁ ∧ c₁.data.regs xW = w ∧
          c₁.data.regs xA = rGhost m0 fp dst + 1 ∧ c₁.data.regs xS = 0) (fun _ => B0) :=
      simple_blockPostTouched p0a hb0a rfl fun c _ ⟨_, hFp, hHp, hm, _⟩ _ => by
        have hm_upd : (execs p0a c).data.mem = Function.update m0 (hp0 + 1) (rGhost m0 fp dst + 1) := by
          det_simp [p0a, ldArgX, stScr, hFp, hHp, hm, rTop, rGhost]
        refine ⟨⟨⟨by det_simp [p0a, ldArgX, stScr, hHp], by det_simp [p0a, ldArgX, stScr, hFp, hm, rTop],
          fun x hx => by rw [hm_upd, Function.update_of_ne (by omega)]⟩,
          by det_simp [p0a, ldArgX, stScr], by det_simp [p0a, ldArgX, stScr, hFp, hm, rTop, rGhost],
          by det_simp [p0a, ldArgX, stScr]⟩, ?_⟩
        simp +decide only [p0a, ldArgX, stScr, List.cons_append, List.nil_append, InstrsTouchedBelow,
          InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply,
          ite_true, ite_false, true_and, and_true, hFp, hHp, hm]
        change fp + (dst + 1) < B0 ∧ rTop m0 fp dst + 1 < B0 ∧ hp0 + 1 < B0; omega
    have s0b : BlockPostTouched (spec := spec) w M p (o + 19) 9
        (fun c => ProSt hp0 m0 (rTop m0 fp dst) c ∧ c.data.regs xW = w ∧
          c.data.regs xA = rGhost m0 fp dst + 1 ∧ c.data.regs xS = 0)
        (fun _ c' => ProSt hp0 m0 (rTop m0 fp dst) c') (fun _ => B0) :=
      simple_blockPostTouched rdBitCode hb0b rfl fun c _ ⟨⟨hHp, hF, hlow⟩, hW, hA, hS⟩ _ =>
        let ⟨hm, _, _, hk, _, ht⟩ := rdBit_exec_facts B0 c (by rw [hA, hS, hW, Nat.zero_div]; omega)
        ⟨⟨(hk regHp (by decide)).trans hHp, (hk xF (by decide)).trans hF,
          fun x hx => (congrFun hm x).trans (hlow x hx)⟩, ht⟩
    exact (s0a.seq1 s0b).seq1 ((pro_scr_upd (spec := spec) (w := w) (M := M) (hp0 := hp0) (B0 := B0)
      (f := rTop m0 fp dst) (m0 := m0) _ hb0c (by decide) hB).len_eq (len' := 4) (by simp))
  -- pro1aCode
  obtain ⟨hb1a1, hb1a2⟩ := blockAt_split_wp 2 (show BlockAt p (o + 32) ([.load xF xF, .load u1 xF] ++
    (maskLoad32E ++ ([.copy xE xA] ++ (([.const u5 1, .bin .add xF xF u5, .load xF xF, .load u1 xF] ++
      maskLoad32E) ++ [.copy xD xA])))) by simpa [pro1aCode, List.append_assoc] using hb1a) rfl
  obtain ⟨hb1aM1, hb1a3⟩ := blockAt_split_wp 10 hb1a2 rfl
  obtain ⟨hb1aC1, hb1a4⟩ := blockAt_split_wp 1 hb1a3 rfl
  obtain ⟨hb1aLM, hb1aC2⟩ := blockAt_split_wp 14 hb1a4 rfl
  have s1a : BlockPostTouched (spec := spec) w M p (o + 32) 28 (ProSt hp0 m0 (rTop m0 fp dst))
      (fun _ c' => ProSt hp0 m0 (rL1 m0 fp dst) c') (fun _ => B0) := by
    have a1 : BlockPostTouched (spec := spec) w M p (o + 32) 2 (ProSt hp0 m0 (rTop m0 fp dst))
        (fun _ c₁ => ProSt hp0 m0 (rLeft m0 fp dst) c₁ ∧ c₁.data.regs u1 = rRegA m0 fp dst) (fun _ => B0) :=
      simple_blockPostTouched _ hb1a1 rfl fun c _ ⟨hHp, hF, hlow⟩ _ => by
        have hm1 : c.data.mem (rTop m0 fp dst) = rLeft m0 fp dst := hlow _ (by omega)
        have hm2 : c.data.mem (rLeft m0 fp dst) = rRegA m0 fp dst := hlow _ (by omega)
        exact ⟨⟨⟨by det_simp [hHp], by det_simp [hF, hm1], hlow⟩, by det_simp [hF, hm1, hm2]⟩,
          by simp +decide only [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, Function.update_apply,
               ite_true, and_true, hF, hm1]; omega⟩
    have a2 : BlockPostTouched (spec := spec) w M p (o + 32 + 2) 10
        (fun c => ProSt hp0 m0 (rLeft m0 fp dst) c ∧ c.data.regs u1 = rRegA m0 fp dst)
        (fun _ c' => ProSt hp0 m0 (rLeft m0 fp dst) c') (fun _ => B0) :=
      (maskLoad32E_pt (spec := spec) (B0 := B0) hb1aM1).conseq
        (fun _ ⟨_, hu1⟩ => by rw [hu1]; have := hL.pRegA; omega)
        (fun _ _ ⟨⟨hHp, hF, hlow⟩, _⟩ ⟨hm, hk⟩ =>
          ⟨(hk regHp (by decide) (by decide)).trans hHp, (hk xF (by decide) (by decide)).trans hF,
           fun x hx => (congrFun hm x).trans (hlow x hx)⟩)
    exact (((a1.seq1 a2).seq1
      ((pro_scr_upd (spec := spec) (w := w) (M := M) (hp0 := hp0) (B0 := B0) (f := rLeft m0 fp dst) (m0 := m0)
        _ hb1aC1 (by decide) hB).len_eq (len' := 1) rfl)).seq1
      (pro_ldMask (nextF := rL1 m0 fp dst) (ptr := rRegB m0 fp dst) hb1aLM rfl rfl (by omega) (by omega)
        (by have := hL.pRegB; omega) (by omega))).seq1
      ((pro_scr_upd (spec := spec) (w := w) (M := M) (hp0 := hp0) (B0 := B0) (f := rL1 m0 fp dst) (m0 := m0)
        _ hb1aC2 (by decide) hB).len_eq (len' := 1) rfl)
  -- pro1bCode
  obtain ⟨hb1b1, hb1b2⟩ := blockAt_split_wp 14
    (show BlockAt p (o + 60) (([.const u5 1, .bin .add xF xF u5, .load xF xF, .load u1 xF] ++ maskLoad32E) ++
      ([.const u2 1, .bin .sub u2 u2 xB, .bin .mul u3 xB xA, .bin .mul u4 u2 xD, .bin .add u3 u3 u4] ++
        stScr 9 u3 ++ [.bin .mul u3 xB xD, .bin .mul u4 u2 xE, .bin .add u3 u3 u4] ++ stScr 10 u3)) by
      simpa [pro1bCode, List.append_assoc] using hb1b) rfl
  have s1b := (pro_ldMask (nextF := rL2 m0 fp dst) (ptr := rBobR m0 fp dst) hb1b1 rfl rfl (by omega) (by omega)
      (by have := hL.pBobR; omega) (by omega)).seq1
    ((pro_scr_upd (spec := spec) (w := w) (M := M) (hp0 := hp0) (B0 := B0) (f := rL2 m0 fp dst) (m0 := m0)
      _ hb1b2 (by decide) hB).len_eq (len' := 14) rfl)
  -- pro2Code
  obtain ⟨hb2a, hb2bc⟩ := blockAt_split_wp 6 (show BlockAt p (o + 88)
    ([.const u5 1, .bin .add xF xF u5, .load xF xF, .bin .add xF xF u5, .load xF xF, .load u1 xF] ++
      (stScr 4 u1 ++ (([.const u5 1, .bin .add xF xF u5, .load xF xF, .load u1 xF] ++ maskLoad32E) ++
        (stScr 11 xA ++ [.const u5 1, .bin .add xF xF u5, .load xF xF, .load u1 xF, .const u4 0])))) by
    simpa [pro2Code, List.append_assoc] using hb2) rfl
  obtain ⟨hb2b, hb2c⟩ := blockAt_split_wp 3 hb2bc rfl
  obtain ⟨hb2d, hb2ef⟩ := blockAt_split_wp 14 hb2c rfl
  obtain ⟨hb2e, hb2f⟩ := blockAt_split_wp 3 hb2ef rfl
  have s2 : BlockPostTouched (spec := spec) w M p (o + 88) 31 (ProSt hp0 m0 (rL2 m0 fp dst))
      (fun _ c' => ProSt hp0 m0 (rH3 m0 fp dst) c' ∧ c'.data.regs u1 = rOpkOpt m0 fp dst ∧ c'.data.regs u4 = 0)
      (fun _ => B0) := by
    have p2a : BlockPostTouched (spec := spec) w M p (o + 88) 6 (ProSt hp0 m0 (rL2 m0 fp dst))
        (fun _ c' => ProSt hp0 m0 (rH1 m0 fp dst) c') (fun _ => B0) :=
      simple_blockPostTouched _ hb2a rfl fun c _ ⟨hHp, hF, hlow⟩ _ => by
        have hm1 : c.data.mem (rL2 m0 fp dst + 1) = rH0 m0 fp dst := hlow _ (by omega)
        have hm2 : c.data.mem (rH0 m0 fp dst + 1) = rH1 m0 fp dst := hlow _ (by omega)
        exact ⟨⟨by det_simp [hHp], by det_simp [hF, hm1, hm2], hlow⟩,
          by simp +decide only [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval,
               Function.update_apply, ite_true, ite_false, true_and, and_true, hF, hm1, hm2]; omega⟩
    have p2f : BlockPostTouched (spec := spec) w M p (o + 88 + 6 + 3 + 14 + 3) 5
        (ProSt hp0 m0 (rH2 m0 fp dst))
        (fun _ c' => ProSt hp0 m0 (rH3 m0 fp dst) c' ∧ c'.data.regs u1 = rOpkOpt m0 fp dst ∧ c'.data.regs u4 = 0)
        (fun _ => B0) :=
      simple_blockPostTouched _ hb2f rfl fun c _ ⟨hHp, hF, hlow⟩ _ => by
        have hm1 : c.data.mem (rH2 m0 fp dst + 1) = rH3 m0 fp dst := hlow _ (by omega)
        have hm2 : c.data.mem (rH3 m0 fp dst) = rOpkOpt m0 fp dst := hlow _ (by omega)
        exact ⟨⟨⟨by det_simp [hHp], by det_simp [hF, hm1], hlow⟩, by det_simp [hF, hm1, hm2], rfl⟩,
          by simp +decide only [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval,
               Function.update_apply, ite_true, ite_false, true_and, and_true, hF, hm1]; omega⟩
    exact (((p2a.seq1 ((pro_scr_upd (spec := spec) (w := w) (M := M) (hp0 := hp0) (B0 := B0)
      (f := rH1 m0 fp dst) (m0 := m0) _ hb2b (by decide) hB).len_eq (len' := 3) rfl)).seq1
      (pro_ldMask (nextF := rH2 m0 fp dst) (ptr := rSpk m0 fp dst) hb2d rfl rfl (by omega) (by omega)
        (by have := hL.pSpk; omega) (by omega))).seq1
      ((pro_scr_upd (spec := spec) (w := w) (M := M) (hp0 := hp0) (B0 := B0)
        (f := rH2 m0 fp dst) (m0 := m0) _ hb2e (by decide) hB).len_eq (len' := 3) rfl)).seq1 p2f
  -- pro3Code
  have s3 : BlockPostTouched (spec := spec) w M p (o + 119) 27
      (fun c => ProSt hp0 m0 (rH3 m0 fp dst) c ∧ c.data.regs u1 = rOpkOpt m0 fp dst ∧ c.data.regs u4 = 0)
      (fun _ c' => ProSt hp0 m0 (rH3 m0 fp dst) c') (fun _ => B0) := by
    refine BlockPostTouched.ite_pt (.eq u1 u4) hb3 (le := 18) (lt := 7)
      (PreT := ProSt hp0 m0 (rH3 m0 fp dst))
      (PreE := fun c => (ProSt hp0 m0 (rH3 m0 fp dst) c ∧ c.data.regs u1 = rOpkOpt m0 fp dst ∧ c.data.regs u4 = 0) ∧
        condHolds c (.eq u1 u4) = false)
      (PostT := fun _ c' => ProSt hp0 m0 (rH3 m0 fp dst) c')
      (PostE := fun _ c' => ProSt hp0 m0 (rH3 m0 fp dst) c')
      (by simp) (by simp) rfl
      (fun hbT => (pro_scr_upd (spec := spec) (w := w) (M := M) (hp0 := hp0) (B0 := B0)
        (f := rH3 m0 fp dst) (m0 := m0) _ hbT (by decide) hB).len_eq (len' := 7) rfl)
      (fun hbE => ?_)
      (fun _ _ h _ => ⟨h.1, fun _ h' => h'⟩)
      (fun _ _ h hcnd => ⟨⟨h, hcnd⟩, fun _ h' => h'⟩)
    cases hopk : opkOpt with
    | none =>
      exact BlockPostTouched.vacuous fun c _ ⟨⟨_, hu1, hu4⟩, hcnd⟩ => by
        simp [condHolds, hu1, hu4, hL.opkNone hopk] at hcnd
    | some u =>
      obtain ⟨_, hcOpt_le, hm_cOpt_le, _⟩ := hL.opkSome u hopk
      obtain ⟨he1, he23⟩ := blockAt_split_wp 1 (show BlockAt p _ ([.load u1 u1] ++
        (maskLoad32E ++ ([.const u2 1] ++ stScr 12 u2 ++ stScr 13 xA))) by
        simpa [List.append_assoc] using hbE) rfl
      obtain ⟨he2, he3⟩ := blockAt_split_wp 10 he23 rfl
      have e1 : BlockPostTouched (spec := spec) w M p _ 1
          (fun c => (ProSt hp0 m0 (rH3 m0 fp dst) c ∧ c.data.regs u1 = rOpkOpt m0 fp dst ∧ c.data.regs u4 = 0) ∧
            condHolds c (.eq u1 u4) = false)
          (fun _ c₁ => ProSt hp0 m0 (rH3 m0 fp dst) c₁ ∧ c₁.data.regs u1 = m0 (rOpkOpt m0 fp dst)) (fun _ => B0) :=
        simple_blockPostTouched _ he1 rfl fun c _ ⟨⟨⟨hHp, hF, hlow⟩, hu1, _⟩, _⟩ _ =>
          ⟨⟨⟨hHp, hF, hlow⟩, by det_simp [hu1]; exact hlow _ (by omega)⟩, by simp +decide only [InstrsTouchedBelow, InstrTouchedBelow, hu1, and_true]; omega⟩
      have e2 : BlockPostTouched (spec := spec) w M p _ 10
          (fun c => ProSt hp0 m0 (rH3 m0 fp dst) c ∧ c.data.regs u1 = m0 (rOpkOpt m0 fp dst))
          (fun _ c' => ProSt hp0 m0 (rH3 m0 fp dst) c') (fun _ => B0) :=
        (maskLoad32E_pt (spec := spec) (B0 := B0) he2).conseq
          (fun _ ⟨_, hu1⟩ => by rw [hu1]; omega)
          (fun _ _ ⟨⟨hHp, hF, hlow⟩, _⟩ ⟨hm, hk⟩ =>
            ⟨(hk regHp (by decide) (by decide)).trans hHp, (hk xF (by decide) (by decide)).trans hF,
             fun x hx => (congrFun hm x).trans (hlow x hx)⟩)
      exact (e1.seq1 e2).seq1 ((pro_scr_upd (spec := spec) (w := w) (M := M) (hp0 := hp0) (B0 := B0)
        (f := rH3 m0 fp dst) (m0 := m0) _ he3 (by decide) hB).len_eq (len' := 7) rfl)
  -- pro4Code
  obtain ⟨hb4a, hb4bc⟩ := blockAt_split_wp 14 (show BlockAt p (o + 146)
    (([.const u5 1, .bin .add xF xF u5, .load xF xF, .load u1 xF] ++ maskLoad32E) ++
      (stScr 14 xA ++ ([.const u5 1, .bin .add u1 xF u5, .load u1 u1] ++
        (stScr 5 u1 ++ [.const u1 0] ++ stScr 3 u1 ++ stScr 15 u1 ++
         [.const u1 8, .const u5 8, .bin .add u1 u1 u5, .bin .add u1 regHp u1] ++ stScr 6 u1 ++
         ldScr 1 xA ++ [.const xS 1])))) by simpa [pro4Code, List.append_assoc] using hb4) rfl
  obtain ⟨hb4b, hb4cd⟩ := blockAt_split_wp 3 hb4bc rfl
  obtain ⟨hb4c, hb4d⟩ := blockAt_split_wp 3 hb4cd rfl
  have p4c : BlockPostTouched (spec := spec) w M p _ 3 (ProSt hp0 m0 (rH4 m0 fp dst))
      (fun _ c' => ProSt hp0 m0 (rH4 m0 fp dst) c') (fun _ => B0) :=
    simple_blockPostTouched _ hb4c rfl fun c _ ⟨hHp, hF, hlow⟩ _ =>
      ⟨⟨hHp, hF, hlow⟩, by simp +decide only [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
         RAMBinOp.eval, Function.update_apply, ite_true, ite_false, true_and, and_true, hF]; omega⟩
  have s4 : BlockPostTouched (spec := spec) w M p (o + 146) 41 (ProSt hp0 m0 (rH3 m0 fp dst))
      (fun _ _ => True) (fun _ => B0) :=
    ((((pro_ldMask (nextF := rH4 m0 fp dst) (ptr := rPqspk m0 fp dst) hb4a rfl rfl (by omega) (by omega)
      (by have := hL.pPqspk; omega) (by omega)).seq1
      ((pro_scr_upd (spec := spec) (w := w) (M := M) (hp0 := hp0) (B0 := B0)
        (f := rH4 m0 fp dst) (m0 := m0) _ hb4b (by decide) hB).len_eq (len' := 3) rfl)).seq1 p4c).seq1
      ((pro_scr_upd (spec := spec) (w := w) (M := M) (hp0 := hp0) (B0 := B0)
        (f := rH4 m0 fp dst) (m0 := m0) _ hb4d (by decide) hB).len_eq (len' := 21) rfl)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial)
  exact (((s0.seq1 s1a).seq1 s1b).seq1 s2).seq1 (s3.seq1 s4) |>.toBlockTouched

/-- Time-monotone invariant for `stageACode` (`segA1..segA6`): ZERO `SliceAt` / `MkTableAt` /
`RcTableAt`! Both `xS` and the table bump pointer `mem[hp0 + 6]` grow at bounded linear rates in
`c.time - t0`. -/
private abbrev AInv (w hp0 a_g t0 : Nat) (c : RAMCfg numRegs) : Prop :=
  t0 ≤ c.time ∧
  c.data.regs regHp = hp0 ∧
  c.data.regs xW = w ∧
  c.data.regs xA = a_g ∧
  c.data.mem (hp0 + 1) = a_g ∧
  hp0 + 16 ≤ c.data.mem (hp0 + 6) ∧
  c.data.mem (hp0 + 6) ≤ hp0 + 16 + (c.time - t0) ∧
  c.data.regs xS ≤ 1 + 32 * (c.time - t0)

private abbrev ACeil (hp0 t0 : Nat) (c : RAMCfg numRegs) : Nat :=
  hp0 + 200 + (c.time - t0)

private theorem aInv_goto {w hp0 a_g t0 : Nat} (c : RAMCfg numRegs) (pc' : Nat)
    (h : AInv w hp0 a_g t0 c) : AInv w hp0 a_g t0 (goto c pc') :=
  ⟨by have := h.1; simp [goto]; omega, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
   by have := h.1; have := h.2.2.2.2.2.2.1; simp [goto]; omega,
   by have := h.1; have := h.2.2.2.2.2.2.2; simp [goto]; omega⟩

private theorem aCeil_goto {hp0 t0 : Nat} (c : RAMCfg numRegs) (pc' : Nat) :
    ACeil hp0 t0 c ≤ ACeil hp0 t0 (goto c pc') := by
  simp [ACeil, goto]; omega


private def mkInitA : DCSt :=
  let regs : V16 DCVal := V16.ofFn fun i =>
    if i == regHp then .fOff 0 else if i == xW then .wVal
    else if i == xA then .aOff 0 else if i == xS then .sOff 0 else .top
  let scr : V16 DCVal := V16.ofFn fun k =>
    if k.val == 1 then .aOff 0 else if k.val == 6 then .tOff 0 else .top
  ⟨regs, scr, 0, 0, 0⟩

private def specA : DCSpec :=
  { useD := false, useT := true, rateP := 0, rateS := 32,
    maxPSlack := 0, maxSSlack := 1024, maxTSlack := 16,
    postPSlack := 0, postSSlack := 1024, postTSlack := 16,
    keep := fun _ => false, allowFWr := fun k => decide (k.val != 1),
    init := mkInitA,
    postReq := fun st => match st.scr.get ⟨6, by decide⟩ with | .tOff 0 => true | _ => false }

private def codeA16 : List (RAMInstr numRegs) :=
  segA1Code 0 ++ segA2Code 170 ++ segA3Code 255 ++ segA4Code 617 ++ segA5Code 753 ++ segA6Code 814

set_option maxRecDepth 8192 in
private theorem chk_A16 : dcCheck specA codeA16 = true := by decide

private theorem stageA_mono {o hp0 a_g t0 : Nat} (hb : BlockAt p o (stageACode w o))
    (hw : 64 ≤ w) (ha : a_g ≤ hp0) :
    MonoPT (spec := spec) w M p o 948 (AInv w hp0 a_g t0)
      (fun c c' => ACeil hp0 t0 c ≤ ACeil hp0 t0 c') (ACeil hp0 t0) := by
  obtain ⟨hb16, hbA7⟩ := blockAt_split_wp 874 (show BlockAt p o
    ((segA1Code o ++ segA2Code (o + 170) ++ segA3Code (o + 255) ++
      segA4Code (o + 617) ++ segA5Code (o + 753) ++ segA6Code (o + 814)) ++ segA7Code w (o + 874)) by
    simpa [stageACode, List.append_assoc] using hb) (by simp)
  have hb16' : BlockAt p o (shiftCode o codeA16) := by
    rw [codeA16, shiftCode_segA16]; exact hb16
  let A7Pre (c : RAMCfg numRegs) : Prop :=
    t0 ≤ c.time ∧ c.data.regs regHp = hp0 ∧
    hp0 + 16 ≤ c.data.mem (hp0 + 6) ∧ c.data.mem (hp0 + 6) ≤ hp0 + 16 + (c.time - t0) + 16
  have s16 : MonoPT (spec := spec) w M p o 874 (AInv w hp0 a_g t0)
      (fun c c' => A7Pre c' ∧ ACeil hp0 t0 c ≤ ACeil hp0 t0 c') (ACeil hp0 t0) := by
    have hdc := dcCheck_mono (spec := spec) (w := w) (hp := hp0) (dVal := 0) (P0 := 0) (aMax := a_g) (S0 := 1) (t0 := t0) (len := 874)
      (M := M) (p := p) specA codeA16 (ACeil hp0 t0) (fun _ => true) hb16' (by simp [codeA16]) chk_A16
      (fun _ _ ht => by simp only [ACeil]; omega) (fun h => by simp [specA] at h)
      (fun _ _ => by simp only [ACeil]; omega) (fun h => by simp [specA] at h)
      (fun _ _ => by simp only [ACeil]; omega)
      (fun c ht => by
        simp only [ACeil, specA]
        have h1 : (1 + 32 * (c.time - t0) + 1024) / w ≤ (1 + 32 * (c.time - t0) + 1024) / 64 :=
          Nat.div_le_div_left hw (by omega)
        omega)
      (fun _ _ _ => by simp only [ACeil, specA]; omega)
    refine hdc.mono (fun c _ ⟨ht0, hHp, hW, hA, hs1, hs6l, hs6u, hS⟩ =>
      ⟨ht0, le_rfl, hHp, hW, fun h => by simp [specA] at h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
       fun i => by
         fin_cases i <;> simp +decide [specA, mkInitA, v16_get_ofFn, dcValSat, regHp, xW, xA, xS]
         · exact hHp
         · exact hW
         · exact le_of_eq hA
         · exact hS,
       fun k => by fin_cases k <;> simp +decide [specA, mkInitA, v16_get_ofFn, dcValSat, hs1, hs6l, hs6u]⟩)
      (fun _ c' _ _ _ ⟨⟨st', _, _, htS, hreq, hsat⟩, hB⟩ => ?_) (fun _ _ _ _ _ _ => le_rfl)
    have hs6 := hsat.2.2.2.2.2.2.2.2.2 ⟨6, by decide⟩
    cases hst6 : st'.scr.get ⟨6, by decide⟩ <;> simp [specA, hst6] at hreq
    rename_i dt; cases dt <;> simp at hreq
    rw [hst6] at hs6; dsimp only [dcValSat, specA] at hs6; dsimp only [specA] at htS
    exact ⟨⟨hsat.1, hsat.2.2.1, hs6.2.1, by omega⟩, hB⟩
  -- segA7Code (74)
  have sA7 : MonoPT (spec := spec) w M p (o + 874) 74 A7Pre
      (fun c c' => ACeil hp0 t0 c ≤ ACeil hp0 t0 c') (ACeil hp0 t0) := by
    obtain ⟨h7a, h7bc⟩ := blockAt_split_wp 7 (show BlockAt p (o + 874)
      ((ldScr 6 xE ++ [.const xF 1, .const u4 8, .const u5 8, .bin .add u4 u4 u5]) ++
       (copyScrLoop (o + 874 + 7) ++ ([.const u4 8, .const u5 8, .bin .add u4 u4 u5, .bin .add u4 regHp u4,
         .const u5 6, .bin .add u1 xE u5, .store u1 u4, .const u5 7, .bin .add u1 xE u5, .store u1 u4,
         .copy regHp xE] ++ append17SetupCode w ++ ldScr 2 u3 ++ emitField17Code 1 ++
         const768000 u1 ++ [.store regHp u1] ++ ldScr 1 xA ++ [.const xS 1]))) by
      simpa [segA7Code, List.append_assoc] using hbA7) rfl
    obtain ⟨h7b, h7c⟩ := blockAt_split_wp 8 h7bc rfl
    let C7Inv (c : RAMCfg numRegs) : Prop :=
      t0 ≤ c.time ∧ c.data.regs regHp = hp0 ∧ hp0 + 16 ≤ c.data.regs xE ∧
      c.data.regs xE ≤ hp0 + 16 + (c.time - t0) + 16 ∧ c.data.regs xF ≤ 16 ∧ c.data.regs u4 = 16
    have m7a : MonoPT (spec := spec) w M p (o + 874) 7 A7Pre
        (fun c c' => C7Inv c' ∧ ACeil hp0 t0 c ≤ ACeil hp0 t0 c') (ACeil hp0 t0) :=
      MonoPT.simple _ h7a rfl fun c _ ⟨ht0, hHp, hs6l, hs6u⟩ _ =>
        ⟨⟨⟨by simp; omega, by det_simp [ldScr, hHp], by det_simp [ldScr, hHp]; omega,
           by det_simp [ldScr, hHp]; omega, by det_simp [ldScr], by det_simp [ldScr]⟩, by simp [ACeil]; omega⟩,
         by simp +decide only [ldScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
              exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false, true_and, and_true, hHp, execs_time, ACeil]; omega⟩
    have m7b : MonoInv (spec := spec) w M p (o + 874 + 7) 8 C7Inv (ACeil hp0 t0) :=
      MonoInv.rawWhileCondLe h7b rfl (by omega)
        (fun c pc' ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨by simp [goto]; omega, h2, h3, by simp [goto]; omega, h5, h6⟩)
        aCeil_goto fun hbB =>
          MonoPT.simple copyScrBody hbB rfl fun c _ ⟨⟨h1, h2, h3, h4, h5, h6⟩, hcnd⟩ _ => by
            have hlt : c.data.regs xF < 16 := by simp [condHolds, h6] at hcnd; omega
            refine ⟨⟨⟨by simp; omega, by det_simp [copyScrBody, h2], by det_simp [copyScrBody, h3],
              by det_simp [copyScrBody]; omega, by det_simp [copyScrBody]; omega, by det_simp [copyScrBody, h6]⟩,
              by simp [ACeil]; omega⟩, ?_⟩
            simp +decide only [copyScrBody, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem,
              RAMBinOp.eval, Function.update_apply, ite_true, ite_false, true_and, and_true, h2, execs_time, ACeil]; omega
    have m7c : MonoPT (spec := spec) w M p (o + 874 + 15) 59 C7Inv
        (fun c c' => ACeil hp0 t0 c ≤ ACeil hp0 t0 c') (ACeil hp0 t0) := by
      obtain ⟨h7c1, h7cr1⟩ := blockAt_split_wp 11 (show BlockAt p (o + 874 + 15)
        ([.const u4 8, .const u5 8, .bin .add u4 u4 u5, .bin .add u4 regHp u4,
          .const u5 6, .bin .add u1 xE u5, .store u1 u4, .const u5 7, .bin .add u1 xE u5, .store u1 u4,
          .copy regHp xE] ++
         (append17SetupCode w ++ (ldScr 2 u3 ++ (emitField17Code 1 ++
          (const768000 u1 ++ ([.store regHp u1] ++ ldScr 1 xA ++ [.const xS 1])))))) by
        simpa [List.append_assoc] using h7c) rfl
      obtain ⟨h7c2, h7cr2⟩ := blockAt_split_wp 15 h7cr1 (by simp [append17SetupCode])
      obtain ⟨h7c3, h7cr3⟩ := blockAt_split_wp 3 h7cr2 rfl
      obtain ⟨h7c4, h7cr4⟩ := blockAt_split_wp 16 h7cr3 (by simp [emitField17Code, wrCode])
      obtain ⟨h7c5, h7c6⟩ := blockAt_split_wp 9 h7cr4 (by simp [const768000])
      let P7_1 (c : RAMCfg numRegs) : Prop :=
        t0 ≤ c.time ∧ hp0 + 16 ≤ c.data.regs regHp ∧ c.data.regs regHp ≤ hp0 + 16 + (c.time - t0) + 16
      let P7_2 (c : RAMCfg numRegs) : Prop :=
        P7_1 c ∧ c.data.regs xD = c.data.regs regHp + 17 ∧ c.data.regs xP = 0 ∧ c.data.regs xW = w
      have mc1 : MonoPT (spec := spec) w M p (o + 874 + 15) 11 C7Inv
          (fun c c' => P7_1 c' ∧ ACeil hp0 t0 c ≤ ACeil hp0 t0 c') (ACeil hp0 t0) :=
        MonoPT.simple _ h7c1 rfl fun c _ ⟨h1, _, h3, h4, _, _⟩ _ =>
          ⟨⟨⟨by simp; omega, by det_simp [h3], by det_simp []; omega⟩, by simp [ACeil]; omega⟩,
           by simp +decide only [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem,
                RAMBinOp.eval, Function.update_apply, ite_true, ite_false, true_and, and_true, execs_time, ACeil]; omega⟩
      have mc2 : MonoPT (spec := spec) w M p (o + 874 + 15 + 11) 15 P7_1
          (fun c c' => P7_2 c' ∧ ACeil hp0 t0 c ≤ ACeil hp0 t0 c') (ACeil hp0 t0) := by
        obtain ⟨h2a, h2b⟩ := blockAt_split_wp 6 (show BlockAt p _
          ([.const u1 9, .const u5 8, .bin .add u1 u1 u5, .bin .add xD regHp u1, .const xP 0, .store xD xP] ++
           [.const u1 1, .const xW w, .bin .sub xMask xW u1, .bin .shiftLeft u2 u1 xMask,
            .bin .sub xMask u2 u1, .bin .add xMask u2 xMask, .const xB 9, .bin .shiftLeft xB u1 xB, .bin .sub xB xB u1])
          from h7c2) rfl
        have m2a : MonoPT (spec := spec) w M p _ 6 P7_1
            (fun c c' => (P7_1 c' ∧ c'.data.regs xD = c'.data.regs regHp + 17 ∧ c'.data.regs xP = 0) ∧
              ACeil hp0 t0 c ≤ ACeil hp0 t0 c') (ACeil hp0 t0) :=
          MonoPT.simple _ h2a rfl fun c _ ⟨h1, h2, h3⟩ _ =>
            ⟨⟨⟨⟨by simp; omega, by det_simp [h2], by det_simp []; omega⟩, by det_simp [], by det_simp []⟩,
              by simp [ACeil]; omega⟩,
             by simp +decide only [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
                  RAMBinOp.eval, Function.update_apply, ite_true, ite_false, true_and, and_true, execs_time, ACeil]; omega⟩
        have m2b : MonoPT (spec := spec) w M p _ 9
            (fun c => P7_1 c ∧ c.data.regs xD = c.data.regs regHp + 17 ∧ c.data.regs xP = 0)
            (fun c c' => P7_2 c' ∧ ACeil hp0 t0 c ≤ ACeil hp0 t0 c') (ACeil hp0 t0) :=
          MonoPT.simple _ h2b rfl fun c _ ⟨⟨h1, h2, h3⟩, hD, hP⟩ _ =>
            ⟨⟨⟨⟨by simp; omega, by det_simp [h2], by det_simp []; omega⟩,
               by det_simp [hD], by det_simp [hP], by det_simp []⟩, by simp [ACeil]; omega⟩,
             noMemSimpleAll_instrsTouchedBelow _ (by simp [
               Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.isNoMemSimpleAll,
               Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.isNoMemSimple]) c⟩
        exact (MonoPT.seqM m2a m2b).len_eq rfl
      have mc3 : MonoInv (spec := spec) w M p (o + 874 + 15 + 11 + 15) 3 P7_2 (ACeil hp0 t0) :=
        MonoInv.simple _ h7c3 rfl rfl fun c _ ⟨⟨h1, h2, h3⟩, hD, hP, hW⟩ _ =>
          ⟨⟨⟨by simp; omega, by det_simp [ldScr, h2], by det_simp [ldScr]; omega⟩,
            by det_simp [ldScr, hD], by det_simp [ldScr, hP], by det_simp [ldScr, hW]⟩,
           by simp [ACeil]; omega,
           by simp +decide only [ldScr, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
                RAMBinOp.eval, Function.update_apply, ite_true, ite_false, true_and, and_true, execs_time, ACeil]; omega⟩
      have mc4 : MonoPT (spec := spec) w M p (o + 874 + 15 + 11 + 15 + 3) 16 P7_2
          (fun c c' => P7_1 c' ∧ ACeil hp0 t0 c ≤ ACeil hp0 t0 c') (ACeil hp0 t0) :=
        MonoPT.simple (emitField17Code 1) h7c4 (by simp [emitField17Code, wrCode, isSimpleAll, isSimple])
          fun c _ ⟨⟨h1, h2, h3⟩, hD, hP, hW⟩ _ => by
            obtain ⟨_, hkW, htW⟩ := wrCode_exec_facts (ACeil hp0 t0 (execs (emitField17Code 1) c)) c (by
              simp only [ACeil, execs_time, hD, hP, hW, Nat.zero_div]; omega)
            have hHp' : (execs (emitField17Code 1) c).data.regs regHp = c.data.regs regHp := by
              rw [emitField17Code, execs_append]; det_simp [hkW regHp (by decide)]
            refine ⟨⟨⟨by simp; omega, by rw [hHp']; exact h2, by rw [hHp', execs_time]; omega⟩,
              by simp [ACeil]; omega⟩, ?_⟩
            rw [emitField17Code, instrsTouchedBelow_append]
            exact ⟨htW, noMemSimpleAll_instrsTouchedBelow _ (by decide) _⟩
      have mc5 : MonoInv (spec := spec) w M p (o + 874 + 15 + 11 + 15 + 3 + 16) 9 P7_1 (ACeil hp0 t0) :=
        noMem_mono (fun i => decide (i = regHp)) (const768000 u1) h7c5 (len := 9) rfl (by decide) (by decide)
          (fun c c' ⟨h1, h2, h3⟩ ht _ hr => ⟨by omega, by rw [hr regHp (by decide)]; exact h2, by rw [hr regHp (by decide)]; omega⟩)
          (fun _ _ ht _ _ => by simp [ACeil]; omega)
      have mc6 : MonoPT (spec := spec) w M p (o + 874 + 15 + 11 + 15 + 3 + 16 + 9) 5 P7_1
          (fun c c' => ACeil hp0 t0 c ≤ ACeil hp0 t0 c') (ACeil hp0 t0) :=
        MonoPT.simple _ h7c6 rfl fun c _ ⟨h1, h2, h3⟩ _ =>
          ⟨by simp [ACeil]; omega,
           by simp +decide only [ldScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
                exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
                true_and, and_true, execs_time, ACeil]; omega⟩
      exact (MonoPT.seqM_end (MonoPT.seqM (MonoPT.seqM (MonoPT.seqM (MonoPT.seqM mc1 mc2) mc3) mc4) mc5) mc6).len_eq rfl
    exact (MonoPT.seqM_end (MonoPT.seqM m7a m7b) m7c).len_eq rfl
  exact (MonoPT.seqM_end s16 sA7).len_eq rfl

private theorem stage0A_pt (dst o : Nat) (hb : BlockAt p o (stage0ACode w dst o))
    (fp hp0 hb0 f0 q0 B0 : Nat) (m0 : Nat → Nat)
    (regA regB bobR spkU pqspkU : Nat) (opkOpt : Option Nat)
    (ek kem : List (BitVec 8)) (g : GhostState Bytes)
    (hw : 64 ≤ w) (hdst_fit : Fits w dst)
    (hL : RecordLayout w fp hp0 hb0 dst m0 regA regB bobR spkU pqspkU opkOpt ek kem g)
    (hfh1 : Fits w (hp0 + 16 + tblSize g.session.receiverChains + 20))
    (hB : hp0 + 200 + 500 * ghostStIo g ≤ B0) :
    let hp1 := hp0 + 16 + tblSize g.session.receiverChains
    let ek32 := ek.take 32 ++ List.replicate (32 - ek.length) 0#8
    let kem1568 := kem.take 1568 ++ List.replicate (1568 - kem.length) 0#8
    let totLen := (sessWireBody regA regB bobR spkU pqspkU opkOpt ek32 kem1568 g).length
    let isB := partyToBool g.party
    let mode := if !g.session.pendingPreKey then 0 else if isB then 1 else 2
    let remBits := match g.session.remoteIdentity with | none => 1 | some _ => 257
    let S_rcs := 1 + 288 + remBits + 288 + (BitCodec.encode g.session.senderChain).length
    BlockPostTouched (spec := spec) w M p o 1135 (ProPre fp hp0 m0 q0 f0)
      (fun _ c' => Nonempty (Stage0APost w fp hp0 hp1 m0 q0 (rGhost m0 fp dst + 1) totLen isB
        (rEk m0 fp dst) (rKem m0 fp dst) mode (if isB then bobR else regB)
        (if isB then regB else regA) spkU opkOpt pqspkU g.session.receiverChains S_rcs c'))
      (fun _ => B0) := by
  obtain ⟨_, hdet⟩ := stage0A_det (spec := spec) (M := M) dst o hb fp hp0 hb0 f0 q0 m0
    regA regB bobR spkU pqspkU opkOpt ek kem g hw hdst_fit hL hfh1
  obtain ⟨hbP, hbA⟩ := blockAt_split_wp 187 (show BlockAt p o (prologueCode w dst o ++ stageACode w (o + 187)) from hb) (by simp)
  have ha_g_le : rGhost m0 fp dst + 1 ≤ hp0 := by obtain ⟨_, _, hp_top, _⟩ := hL.bGhost; omega
  have hPro := prologue_pt (spec := spec) (M := M) dst o hbP fp hp0 hb0 f0 q0 (hp0 + 200) m0
    regA regB bobR spkU pqspkU opkOpt ek kem g hw hdst_fit hL (fits_mono hfh1 (by omega)) (by omega)
  refine BlockPostTouched.param (fun c => c.time) fun t0 => ?_
  have hProM : MonoPT (spec := spec) w M p o 187
      (fun c => c.time = t0 ∧ ProPre fp hp0 m0 q0 f0 c)
      (fun _ c' => AInv w hp0 (rGhost m0 fp dst + 1) t0 c') (ACeil hp0 t0) := by
    intro T c c' hpc ⟨ht0, hPre⟩ hc'
    obtain ⟨hpc', ⟨hHp, hW, hA, hS, hs1, hs6⟩, ht⟩ := hPro T c c' hpc hPre hc'
    have htle : t0 ≤ c'.time :=
      ht0 ▸ (Computational.Proofs.WordRAM.RamLib.Run.runIn_some w M p o (o + 187) T c c' hc').2
    exact ⟨hpc', ⟨htle, hHp, hW, hA, hs1, by omega, by omega, by omega⟩, ht.mono (by simp [ACeil])⟩
  have hAll : MonoPT (spec := spec) w M p o 1135
      (fun c => c.time = t0 ∧ ProPre fp hp0 m0 q0 f0 c) (fun _ _ => True) (ACeil hp0 t0) :=
    (MonoPT.seq hProM (stageA_mono (t0 := t0) hbA hw ha_g_le) (by omega)
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => trivial)).len_eq rfl
  exact MonoPT.toBPT_of_detB_time
    (hdet.mono' (Pre' := fun c => c.time = t0 ∧ ProPre fp hp0 m0 q0 f0 c)
      (fun _ h => h.2) (fun _ _ _ h => h) le_rfl) hAll (fun _ _ h => h)
    (fun c c' _ ⟨ht0, _⟩ _ _ htime => by simp only [ACeil]; omega)

end Stage0A


/-! ## 3. Stage (b) + Stage (c) unified `BCParam` / `bc_dcCheck` leaves -/

section BCLeaves

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

private def keepNone : Fin numRegs → Bool := fun _ => false
private def keepA : Fin numRegs → Bool := fun i => decide (i = xA)
private def keepS : Fin numRegs → Bool := fun i => decide (i = xS)
private def keep11NoP : Fin numRegs → Bool := fun i => decide (i.val < 11 ∧ i ≠ xP)

/-- Bundled static parameters for Stage (b) / Stage (c) time-monotone touched proofs. -/
private structure BCParam (w : Nat) where
  fp : Nat
  hp0 : Nat
  hp1 : Nat
  a_g : Nat
  pEk : Nat
  pKem : Nat
  t0 : Nat
  P0 : Nat
  C0 : Nat
  m1 : Nat → Nat
  hw : 64 ≤ w
  h01 : hp0 ≤ hp1
  ha : a_g ≤ hp0
  hEk : pEk + 1 < hp0
  hKem : pKem + 1 < hp0
  hC : P0 / 64 + 25 ≤ C0

private abbrev BCInv (K : BCParam w) (c : RAMCfg numRegs) : Prop :=
  K.t0 ≤ c.time ∧ c.data.regs regFp = K.fp ∧ c.data.regs regHp = K.hp1 ∧
  c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xD = K.hp1 + 17 ∧
  c.data.regs xP ≤ K.P0 + 16 * (c.time - K.t0) ∧
  c.data.mem (K.hp1 + 1) = K.a_g ∧ c.data.mem (K.hp1 + 4) = K.pEk ∧ c.data.mem (K.hp1 + 5) = K.pKem ∧
  (∀ z, z < K.hp1 → c.data.mem z = K.m1 z)

private abbrev BCCeil (K : BCParam w) (c : RAMCfg numRegs) : Nat := K.hp1 + K.C0 + (c.time - K.t0)

private theorem bcInv_goto {K : BCParam w} (c : RAMCfg numRegs) (pc' : Nat) (h : BCInv K c) :
    BCInv K (goto c pc') :=
  ⟨by have := h.1; simp [goto]; omega, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
   by have := h.1; have := h.2.2.2.2.2.2.1; simp [goto]; omega, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩

private theorem bcCeil_goto {K : BCParam w} (c : RAMCfg numRegs) (pc' : Nat) :
    BCCeil K c ≤ BCCeil K (goto c pc') := by simp [BCCeil, goto]; omega

private theorem bcInv_upd {K : BCParam w} {c c' : RAMCfg numRegs} (hI : BCInv K c)
    (ht : c.time ≤ c'.time)
    (hfp : c'.data.regs regFp = c.data.regs regFp) (hhp : c'.data.regs regHp = c.data.regs regHp)
    (hw : c'.data.regs xW = c.data.regs xW) (hm : c'.data.regs xMask = c.data.regs xMask)
    (hd : c'.data.regs xD = c.data.regs xD) (hp : c'.data.regs xP = c.data.regs xP)
    (hm1 : c'.data.mem (K.hp1 + 1) = c.data.mem (K.hp1 + 1))
    (hm4 : c'.data.mem (K.hp1 + 4) = c.data.mem (K.hp1 + 4))
    (hm5 : c'.data.mem (K.hp1 + 5) = c.data.mem (K.hp1 + 5))
    (hlow : ∀ z < K.hp1, c'.data.mem z = c.data.mem z) : BCInv K c' :=
  ⟨by omega, hfp.trans hI.2.1, hhp.trans hI.2.2.1, hw.trans hI.2.2.2.1, hm.trans hI.2.2.2.2.1,
   hd.trans hI.2.2.2.2.2.1, by rw [hp]; have := hI.2.2.2.2.2.2.1; omega,
   hm1.trans hI.2.2.2.2.2.2.2.1, hm4.trans hI.2.2.2.2.2.2.2.2.1,
   hm5.trans hI.2.2.2.2.2.2.2.2.2.1, fun z hz => (hlow z hz).trans (hI.2.2.2.2.2.2.2.2.2.2 z hz)⟩

private structure BCKeep (hp1 : Nat) (rk : Fin numRegs → Bool) (Extra : RAMCfg numRegs → Prop) : Prop where
  gt : ∀ c pc', Extra c → Extra (goto c pc')
  upd : ∀ c c', Extra c → c.time ≤ c'.time →
    (∀ k, 1 ≤ k → k < 16 → c'.data.mem (hp1 + k) = c.data.mem (hp1 + k)) →
    (∀ z < hp1, c'.data.mem z = c.data.mem z) →
    (∀ i, rk i = true → c'.data.regs i = c.data.regs i) → Extra c'

private theorem BCKeep.of_sub {hp1 : Nat} {rk1 rk2 : Fin numRegs → Bool} {Extra : RAMCfg numRegs → Prop}
    (h : BCKeep hp1 rk1 Extra) (hsub : ∀ i, rk1 i = true → rk2 i = true) : BCKeep hp1 rk2 Extra :=
  ⟨h.gt, fun c c' hE ht hm1 hm2 hr => h.upd c c' hE ht hm1 hm2 fun i hi => hr i (hsub i hi)⟩

private theorem bcKeep_true (hp1 : Nat) (rk : Fin numRegs → Bool) : BCKeep hp1 rk (fun _ => True) :=
  ⟨fun _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩

private def mkInitBC (xA_a xS_s s2_save s1_a s45_a : Bool) : DCSt :=
  let regs : V16 DCVal := V16.ofFn fun i =>
    if i == regHp then .fOff 0 else if i == xW then .wVal
    else if i == xD then .dOff 0 else if i == xP then .pOff 0
    else if xA_a && i == xA then .aOff 0 else if xS_s && i == xS then .sOff 0 else .top
  let scr : V16 DCVal := V16.ofFn fun k =>
    if s1_a && k.val == 1 then .aOff 0
    else if s45_a && (k.val == 4 || k.val == 5) then .aOff 0
    else if s2_save && k.val == 2 then .sSave
    else .top
  ⟨regs, scr, 0, 0, 0⟩

private def allow0 : Fin numRegs → Bool := fun k => decide (k.val == 0)
private def allow03 : Fin numRegs → Bool := fun k => decide (k.val == 0 || k.val == 3)
private def allow036 : Fin numRegs → Bool := fun k => decide (k.val == 0 || k.val == 3 || k.val == 6)

private def specBC (xA_a xS_s s2_save s1_a s45_a : Bool) (rk : Fin numRegs → Bool)
    (allowF : Fin numRegs → Bool := allow0) (outA outS : Bool := false) : DCSpec :=
  { useD := true, useT := false, rateP := 16, rateS := 32,
    maxPSlack := 64, maxSSlack := 1024, maxTSlack := 0, hdrPSlack := 0,
    postPSlack := 0, postSSlack := if outS then 0 else 1024, postTSlack := 0,
    keep := fun i => decide (i == regFp || i == xMask || rk i),
    allowFWr := allowF, init := mkInitBC xA_a xS_s s2_save s1_a s45_a,
    postReq := fun st =>
      (!outA || match st.regs.get xA with | .aOff 0 => true | _ => false) &&
      (!outS || match st.regs.get xS with | .sOff 0 => true | _ => false) }

/-- Universal `BCParam` wrapper around `dcCheck_mono`: a single `by decide` certificate
proves `MonoPT` preserving `BCInv K`, any `Extra` predicate, and optional exit `xA`/`xS` bounds! -/
private theorem bc_dcCheck {K : BCParam w} {o len aMax S0 : Nat}
    {xA_a xS_s s2_save s1_a s45_a outA outS : Bool} {rk allowF : Fin numRegs → Bool}
    {keepXA : Nat → Bool} {Extra : RAMCfg numRegs → Prop}
    (code0 : List (RAMInstr numRegs))
    (hb : BlockAt p o (shiftCode o code0)) (hlen : code0.length = len)
    (hchk : dcCheck (specBC xA_a xS_s s2_save s1_a s45_a rk allowF outA outS) code0 keepXA = true)
    (haM : aMax + S0 / w + 20 < K.hp1 + K.C0)
    (hs1_a : s1_a = true → K.a_g ≤ aMax)
    (hs45_a : s45_a = true → K.pEk ≤ aMax ∧ K.pKem ≤ aMax)
    (hA0 : allowF ⟨1, by decide⟩ = false ∧ allowF ⟨4, by decide⟩ = false ∧ allowF ⟨5, by decide⟩ = false)
    (hEx : ∀ c c', Extra c → c.time ≤ c'.time →
      (∀ k : Fin numRegs, allowF k = false → c'.data.mem (K.hp1 + k.val) = c.data.mem (K.hp1 + k.val)) →
      (∀ z < K.hp1, c'.data.mem z = c.data.mem z) →
      (∀ i, rk i = true → c'.data.regs i = c.data.regs i) → Extra c') :
    MonoPT (spec := spec) w M p o len
      (fun c => BCInv K c ∧ Extra c ∧
        (xA_a = true → c.data.regs xA ≤ aMax) ∧
        (xS_s = true → c.data.regs xS ≤ S0 + 32 * (c.time - K.t0)) ∧
        (s2_save = true → c.data.mem (K.hp1 + 2) ≤ S0 + 32 * (c.time - K.t0)))
      (fun c c' => (BCInv K c' ∧ Extra c' ∧
        (outA = true → c'.data.regs xA ≤ aMax) ∧
        (outS = true → c'.data.regs xS ≤ S0 + 32 * (c'.time - K.t0))) ∧
        BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
  have hw := K.hw; have hC := K.hC
  let S := specBC xA_a xS_s s2_save s1_a s45_a rk allowF outA outS
  have hdc := dcCheck_mono (spec := spec) (w := w) (hp := K.hp1) (dVal := K.hp1 + 17) (P0 := K.P0)
    (aMax := aMax) (S0 := S0) (t0 := K.t0) (M := M) (p := p) S code0 (BCCeil K) keepXA hb hlen hchk
    (fun _ _ ht => by simp only [BCCeil]; omega) (fun _ => by omega)
    (fun _ _ => by simp only [BCCeil]; omega)
    (fun _ c ht => by
      simp only [BCCeil, S, specBC]
      have h1 : (K.P0 + 16 * (c.time - K.t0) + 64) / w ≤ (K.P0 + 16 * (c.time - K.t0) + 64) / 64 :=
        Nat.div_le_div_left hw (by omega)
      have h2 := add_div_le_add_div_succ (a := K.P0) (b := 16 * (c.time - K.t0) + 64) (c := 64) (by omega)
      omega)
    (fun _ _ => by
      simp only [BCCeil]
      have haM0 : aMax + 20 < K.hp1 + K.C0 :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_add_right aMax (S0 / w)) 20) haM
      omega)
    (fun c ht => by
      simp only [BCCeil, S, specBC]
      have h1 := add_div_le_add_div_succ (a := S0) (b := 32 * (c.time - K.t0) + 1024) (c := w) (by omega)
      rw [← Nat.add_assoc] at h1
      have h2 : (32 * (c.time - K.t0) + 1024) / w ≤ (32 * (c.time - K.t0) + 1024) / 64 :=
        Nat.div_le_div_left hw (by omega)
      omega)
    (fun h => by simp [S, specBC] at h)
  refine hdc.mono (fun c _ ⟨hI, _, hA, hS, hS2⟩ =>
    ⟨hI.1, le_rfl, hI.2.2.1, hI.2.2.2.1, fun _ => ⟨hI.2.2.2.2.2.1, by simp [S, specBC]; exact hI.2.2.2.2.2.2.1⟩,
     fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
     fun i => by
       fin_cases i <;> simp +decide [S, specBC, mkInitBC, v16_get_ofFn, dcValSat, regHp, xW, xD, xP, xA, xS]
       · exact hI.2.2.1
       · exact hI.2.2.2.1
       · exact hI.2.2.2.2.2.1
       · cases xA_a <;> simp; exact hA rfl
       · cases xS_s <;> simp; exact hS rfl,
     fun k => by
       fin_cases k <;> simp +decide [S, specBC, mkInitBC, v16_get_ofFn, dcValSat]
       · cases s1_a <;> simp; rw [hI.2.2.2.2.2.2.2.1]; exact hs1_a rfl
       · cases s2_save <;> simp; exact hS2 rfl
       · cases s45_a <;> simp; rw [hI.2.2.2.2.2.2.2.2.1]; exact (hs45_a rfl).1
       · cases s45_a <;> simp; rw [hI.2.2.2.2.2.2.2.2.2.1]; exact (hs45_a rfl).2⟩)
    (fun c c' _ ⟨hI, hE, _, _, _⟩ _ ⟨⟨st', hpS, hsS, _, hreq, hsat⟩, hB⟩ => ?_)
    (fun _ _ _ _ _ _ => le_rfl)
  obtain ⟨ht0, hct, hHp, hW, hD, hkp, hlo, hfw, hRs, _⟩ := hsat
  have hD' := hD rfl
  simp only [S, specBC, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hreq
  have hfp' : c'.data.regs regFp = K.fp := (hkp regFp (by simp [S, specBC])).trans hI.2.1
  have hmk' : c'.data.regs xMask = 2 ^ w - 1 := (hkp xMask (by simp [S, specBC])).trans hI.2.2.2.2.1
  have hP' : c'.data.regs xP ≤ K.P0 + 16 * (c'.time - K.t0) := by
    have := hD'.2; dsimp only [S, specBC] at this hpS; omega
  have hm1' : c'.data.mem (K.hp1 + 1) = K.a_g := (hfw ⟨1, by decide⟩ hA0.1).trans hI.2.2.2.2.2.2.2.1
  have hm4' : c'.data.mem (K.hp1 + 4) = K.pEk := (hfw ⟨4, by decide⟩ hA0.2.1).trans hI.2.2.2.2.2.2.2.2.1
  have hm5' : c'.data.mem (K.hp1 + 5) = K.pKem := (hfw ⟨5, by decide⟩ hA0.2.2).trans hI.2.2.2.2.2.2.2.2.2.1
  have hlow' : ∀ z < K.hp1, c'.data.mem z = K.m1 z := fun z hz => (hlo z hz).trans (hI.2.2.2.2.2.2.2.2.2.2 z hz)
  refine ⟨⟨⟨ht0, hfp', hHp, hW, hmk', hD'.1, hP', hm1', hm4', hm5', hlow'⟩,
    hEx c c' hE hct hfw hlo (fun i hi => hkp i (by simp [S, specBC, hi])), ?_, ?_⟩, hB⟩
  · intro hoA; rcases hreq.1 with h | h
    · rw [hoA] at h; cases h
    · have hxa := hRs xA; cases hstA : st'.regs.get xA <;> simp [hstA] at h
      rename_i da; cases da <;> simp at h
      rw [hstA] at hxa; dsimp only [dcValSat] at hxa; omega
  · intro hoS; rcases hreq.2 with h | h
    · rw [hoS] at h; cases h
    · have hxs := hRs xS; cases hstS : st'.regs.get xS <;> simp [hstS] at h
      rename_i ds; cases ds <;> simp at h
      rw [hstS] at hxs; dsimp only [dcValSat, S, specBC] at hxs hsS; rw [hoS] at hsS; simp at hsS; omega

/-- Specialization of `bc_dcCheck` when `allowF = allow0` (works with any `BCKeep K.hp1 rk Extra`). -/
private theorem bc_dc0 {K : BCParam w} {o len aMax S0 : Nat}
    {xA_a xS_s s2_save s1_a s45_a outA outS : Bool} {rk : Fin numRegs → Bool}
    {keepXA : Nat → Bool} {Extra : RAMCfg numRegs → Prop}
    (code0 : List (RAMInstr numRegs))
    (hb : BlockAt p o (shiftCode o code0)) (hlen : code0.length = len)
    (hchk : dcCheck (specBC xA_a xS_s s2_save s1_a s45_a rk allow0 outA outS) code0 keepXA = true)
    (haM : aMax + S0 / w + 20 < K.hp1 + K.C0)
    (hs1_a : s1_a = true → K.a_g ≤ aMax)
    (hs45_a : s45_a = true → K.pEk ≤ aMax ∧ K.pKem ≤ aMax)
    (hK : BCKeep K.hp1 rk Extra) :
    MonoPT (spec := spec) w M p o len
      (fun c => BCInv K c ∧ Extra c ∧
        (xA_a = true → c.data.regs xA ≤ aMax) ∧
        (xS_s = true → c.data.regs xS ≤ S0 + 32 * (c.time - K.t0)) ∧
        (s2_save = true → c.data.mem (K.hp1 + 2) ≤ S0 + 32 * (c.time - K.t0)))
      (fun c c' => (BCInv K c' ∧ Extra c' ∧
        (outA = true → c'.data.regs xA ≤ aMax) ∧
        (outS = true → c'.data.regs xS ≤ S0 + 32 * (c'.time - K.t0))) ∧
        BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
  bc_dcCheck code0 hb hlen hchk haM hs1_a hs45_a ⟨rfl, rfl, rfl⟩
    fun c c' hE ht hfw hlo hr => hK.upd c c' hE ht
      (fun k hk1 hk16 => hfw ⟨k, hk16⟩ (by simp [allow0]; omega)) hlo hr

/-- Zero-stream specialization of `bc_dc0`. -/
private theorem bc_dc0_noS {K : BCParam w} {o len : Nat} {rk : Fin numRegs → Bool}
    {Extra : RAMCfg numRegs → Prop} (code0 : List (RAMInstr numRegs))
    (hb : BlockAt p o (shiftCode o code0)) (hlen : code0.length = len)
    (hchk : dcCheck (specBC false false false false false rk) code0 = true)
    (hK : BCKeep K.hp1 rk Extra) :
    MonoInv (spec := spec) w M p o len (fun c => BCInv K c ∧ Extra c) (BCCeil K) :=
  (bc_dc0 (aMax := K.a_g) (S0 := 0) (keepXA := fun _ => true) code0 hb hlen hchk
    (by have := K.ha; have := K.h01; have := K.hC; simp; omega)
    (fun h => by cases h) (fun h => by cases h) hK).mono
    (fun _ _ ⟨hI, hE⟩ => ⟨hI, hE, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩)
    (fun _ _ _ _ _ ⟨⟨hI', hE', _, _⟩, hB⟩ => ⟨⟨hI', hE'⟩, hB⟩) (fun _ _ _ _ _ _ => le_rfl)

private theorem chk_emitCByteReg : dcCheck (specBC false false false false false keep11NoP) (emitCByteReg 0) = true := by decide
private theorem chk_emitFalse17 : dcCheck (specBC false false false false false keep11NoP) emitFalse17Code = true := by decide
private theorem chk_emitTrue17 : dcCheck (specBC false false false false false keep11NoP) emitTrue17Code = true := by decide
private theorem chk_lenHdr22 : dcCheck (specBC false false false false false keepS) (emitCLenHdr 0x22#8 0) = true := by decide
private theorem chk_lenHdr2a : dcCheck (specBC false false false false false keepNone) (emitCLenHdr 0x2a#8 0) = true := by decide
private theorem chk_lenHdr3a : dcCheck (specBC false false false false false keepS) (emitCLenHdr 0x3a#8 0) = true := by decide
private theorem chk_u32c08 : dcCheck (specBC false false false false false keepNone) (emitCU32C 0x08#8 0) = true := by decide
private theorem chk_framed : dcCheck (specBC true true false false false keepNone) (emitCFramedBytes 0) = true := by decide
set_option maxRecDepth 2048 in
private theorem chk_ckHdrMid : dcCheck (specBC false false false false false keepS)
    (u32FldLenCode 0 ++ emitCTagDynLen 0x1a#8 34 16 ++ emitScrU32FldCode 2 0x08#8 68) = true := by decide
private theorem chk_scHdrMid : dcCheck (specBC false false false false false keepS)
    (u32FldLenCode 0 ++ emitCTagDynLen 0x32#8 105 16) = true := by decide
private theorem chk_copyRaw256 : dcCheck (specBC true true false false false keepA) (copyRaw256Code 0) = true := by decide
set_option maxRecDepth 2048 in
private theorem chk_copyNat : dcCheck (specBC true true false false false keepA allow0 false true) (copyNatCode 0) = true := by decide

private theorem bc_emitCByteReg {K : BCParam w} {o : Nat} {Extra : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (emitCByteReg o)) (hK : BCKeep K.hp1 keep11NoP Extra) :
    MonoInv (spec := spec) w M p o 25 (fun c => BCInv K c ∧ Extra c) (BCCeil K) :=
  bc_dc0_noS (emitCByteReg 0) (by simpa [shiftCode_emitCByteReg] using hb) (by simp) chk_emitCByteReg hK

private theorem bc_emitBool17 {K : BCParam w} {o : Nat} (b : Bool) {Extra : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (if b then emitTrue17Code else emitFalse17Code))
    (hK : BCKeep K.hp1 keep11NoP Extra) :
    MonoInv (spec := spec) w M p o 17 (fun c => BCInv K c ∧ Extra c) (BCCeil K) := by
  cases b
  · exact bc_dc0_noS emitFalse17Code (by rw [shiftCode_of_isNoJump o (by decide)]; exact hb) rfl chk_emitFalse17 hK
  · exact bc_dc0_noS emitTrue17Code (by rw [shiftCode_of_isNoJump o (by decide)]; exact hb) rfl chk_emitTrue17 hK

private theorem bc_emitCPack_cert {K : BCParam w} {o len : Nat} {Extra : RAMCfg numRegs → Prop}
    (bs : List (BitVec 8)) (hb : BlockAt p o (emitCPack bs o)) (hlen : (emitCPack bs 0).length = len)
    (hnm : isNoJump (loadPackBytes bs) = true)
    (hchk : dcCheck (specBC false false false false false keepS) (emitCPack bs 0) = true)
    (hK : BCKeep K.hp1 keepS Extra) :
    MonoInv (spec := spec) w M p o len (fun c => BCInv K c ∧ Extra c) (BCCeil K) :=
  bc_dc0_noS (emitCPack bs 0) (by simpa [shiftCode_emitCPack bs o 0 hnm] using hb) hlen hchk hK

private theorem bc_emitCFramedBytes {K : BCParam w} {o S0 : Nat} {Extra : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (emitCFramedBytes o)) (hS0 : K.a_g + S0 / w + 20 < K.hp1 + K.C0)
    (hK : BCKeep K.hp1 keepNone Extra) :
    MonoPT (spec := spec) w M p o 46
      (fun c => BCInv K c ∧ Extra c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS ≤ S0 + 32 * (c.time - K.t0))
      (fun c c' => (BCInv K c' ∧ Extra c') ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
  (bc_dc0 (aMax := K.a_g) (S0 := S0) (keepXA := fun _ => true) (emitCFramedBytes 0)
    (by simpa [shiftCode_emitCFramedBytes] using hb) (by simp) chk_framed hS0
    (fun h => by cases h) (fun h => by cases h) hK).mono
    (fun _ _ ⟨hI, hE, hA, hS⟩ => ⟨hI, hE, (fun _ => by omega), (fun _ => hS), (fun h => by cases h)⟩)
    (fun _ _ _ _ _ ⟨⟨hI', hE', _, _⟩, hB⟩ => ⟨⟨hI', hE'⟩, hB⟩) (fun _ _ _ _ _ _ => le_rfl)

private theorem bc_copyRaw256 {K : BCParam w} {o S : Nat} {Extra : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (copyRaw256Code o)) (hS : K.a_g + S / w + 20 < K.hp1 + K.C0)
    (hK : BCKeep K.hp1 keepNone Extra) :
    MonoPT (spec := spec) w M p o 58
      (fun c => BCInv K c ∧ Extra c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S)
      (fun c c' => (BCInv K c' ∧ Extra c' ∧ c'.data.regs xA = K.a_g) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
  have hKA : BCKeep K.hp1 keepA (fun c => Extra c ∧ c.data.regs xA = K.a_g) :=
    ⟨fun c pc' ⟨hE, hA⟩ => ⟨hK.gt c pc' hE, hA⟩,
     fun c c' ⟨hE, hA⟩ ht hm1 hm2 hr =>
       ⟨hK.upd c c' hE ht hm1 hm2 (fun _ h => by simp [keepNone] at h), (hr xA (by decide)).trans hA⟩⟩
  exact (bc_dc0 (aMax := K.a_g) (S0 := S) (keepXA := fun _ => true) (copyRaw256Code 0)
    (by simpa [shiftCode_copyRaw256] using hb) (by simp) chk_copyRaw256 hS
    (fun h => by cases h) (fun h => by cases h) hKA).mono
    (fun _ _ ⟨hI, hE, hA, hs⟩ => ⟨hI, ⟨hE, hA⟩, (fun _ => by omega), (fun _ => by omega), (fun h => by cases h)⟩)
    (fun _ _ _ _ _ ⟨⟨hI', ⟨hE', hA'⟩, _, _⟩, hB⟩ => ⟨⟨hI', hE', hA'⟩, hB⟩) (fun _ _ _ _ _ _ => le_rfl)

private theorem bc_copyNat {K : BCParam w} {o S0 : Nat} {Extra : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (copyNatCode o)) (hS0 : K.a_g + S0 / w + 20 < K.hp1 + K.C0)
    (hK : BCKeep K.hp1 keepNone Extra) :
    MonoPT (spec := spec) w M p o 187
      (fun c => BCInv K c ∧ Extra c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS ≤ S0 + 32 * (c.time - K.t0))
      (fun c c' => (BCInv K c' ∧ Extra c' ∧ c'.data.regs xA = K.a_g ∧
        c'.data.regs xS ≤ S0 + 32 * (c'.time - K.t0)) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
  have hKA : BCKeep K.hp1 keepA (fun c => Extra c ∧ c.data.regs xA = K.a_g) :=
    ⟨fun c pc' ⟨hE, hA⟩ => ⟨hK.gt c pc' hE, hA⟩,
     fun c c' ⟨hE, hA⟩ ht hm1 hm2 hr =>
       ⟨hK.upd c c' hE ht hm1 hm2 (fun _ h => by simp [keepNone] at h), (hr xA (by decide)).trans hA⟩⟩
  exact (bc_dc0 (aMax := K.a_g) (S0 := S0) (keepXA := fun _ => true) (copyNatCode 0)
    (by simpa [shiftCode_copyNat] using hb) (by simp) chk_copyNat hS0
    (fun h => by cases h) (fun h => by cases h) hKA).mono
    (fun _ _ ⟨hI, hE, hA, hS⟩ => ⟨hI, ⟨hE, hA⟩, (fun _ => by omega), (fun _ => hS), (fun h => by cases h)⟩)
    (fun _ _ _ _ _ ⟨⟨hI', ⟨hE', hA'⟩, _, hS'⟩, hB⟩ => ⟨⟨hI', hE', hA', hS' rfl⟩, hB⟩)
    (fun _ _ _ _ _ _ => le_rfl)

private theorem bc_emitCRaw32_exact {K : BCParam w} {o S : Nat} {Extra : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (emitCRaw32 o)) (hS_bd : K.a_g + (S + 256) / w + 1 < K.hp1 + K.C0)
    (hK : BCKeep K.hp1 keepNone Extra) :
    MonoPT (spec := spec) w M p o 65
      (fun c => BCInv K c ∧ Extra c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S)
      (fun c c' => (BCInv K c' ∧ Extra c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S + 256) ∧
        BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
  let LInv (c : RAMCfg numRegs) : Prop :=
    BCInv K c ∧ Extra c ∧ c.data.regs xA = K.a_g ∧
    c.data.regs xF ≤ 32 ∧ c.data.regs xS + 8 * c.data.regs xF = S + 256 ∧ c.data.regs u4 = 0
  obtain ⟨h1, h2⟩ := blockAt_split_wp 5 (show BlockAt p o ((const32 xF ++ [.const u4 0]) ++ emitCRaw32Loop (o + 5)) by
    simpa [emitCRaw32, List.append_assoc] using hb) rfl
  have s1 : MonoPT (spec := spec) w M p o 5
      (fun c => BCInv K c ∧ Extra c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S)
      (fun c c' => LInv c' ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ h1 rfl fun c _ ⟨hI, hE, hA, hS⟩ _ =>
      ⟨⟨⟨⟨by simp; omega, by det_simp [const32, hI.2.1], by det_simp [const32, hI.2.2.1],
          by det_simp [const32, hI.2.2.2.1], by det_simp [const32, hI.2.2.2.2.1],
          by det_simp [const32, hI.2.2.2.2.2.1], by det_simp [const32]; omega,
          hI.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2⟩,
         hK.upd c _ hE (by rw [execs_time]; omega) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ h => by simp [keepNone] at h),
         by det_simp [const32, hA], by det_simp [const32], by det_simp [const32, hS],
         by det_simp [const32]⟩, by simp [BCCeil]; omega⟩, noMemSimpleAll_instrsTouchedBelow _ (by decide) c⟩
  have h2u : BlockAt p (o + 5) ([.branch (.eq xF u4) ((o + 5) + 58 + 2)] ++ (emitCRaw32Body (o + 6) ++ [.jump (o + 5)])) := by
    simpa only [emitCRaw32Loop, List.cons_append, List.nil_append, show o + 5 + 1 = o + 6 by omega] using h2
  have hbr : p[o + 5]? = some (.branch (.eq xF u4) ((o + 5) + 58 + 2)) := h2u.left.singleton
  have h2' : BlockAt p (o + 5 + 1) (emitCRaw32Body (o + 6) ++ [.jump (o + 5)]) := h2u.right
  have hBlen : (emitCRaw32Body (o + 6)).length = 58 := by simp [emitCRaw32Body, rdKCode, emitCByteReg, iteCode, emitCByteWriteArm, emitField17Code, wrCode]
  have hj : p[(o + 5) + 1 + 58]? = some (.jump (o + 5)) := by
    simpa only [hBlen] using (h2'.right (b₁ := emitCRaw32Body (o + 6))).singleton
  have hbB : BlockAt p (o + 6) (emitCRaw32Body (o + 6)) := h2'.left
  have sL := MonoPT.whileLoopLe (Inv := LInv) (.eq xF u4) hbr hj
    (fun c pc' ⟨hI, hE, hA, hF, hS, h4⟩ => ⟨bcInv_goto c pc' hI, hK.gt c pc' hE, hA, hF, hS, h4⟩) bcCeil_goto
    (by
      obtain ⟨hb1, hbr1⟩ := blockAt_split_wp 28 (show BlockAt p (o + 6) ((rdKCode 8 1 ++ [.copy xE u3]) ++
        (emitCByteReg (o + 6 + 28) ++ [.const u4 8, .bin .add xS xS u4, .const u4 1, .bin .sub xF xF u4, .const u4 0])) by
        simpa [emitCRaw32Body, List.append_assoc] using hbB) rfl
      obtain ⟨hb2, hb3⟩ := blockAt_split_wp 25 hbr1 (by simp)
      let MidE (c : RAMCfg numRegs) : Prop :=
        Extra c ∧ c.data.regs xA = K.a_g ∧ 1 ≤ c.data.regs xF ∧ c.data.regs xF ≤ 32 ∧
        c.data.regs xS + 8 * c.data.regs xF = S + 256
      have hKM : BCKeep K.hp1 keep11NoP MidE :=
        ⟨fun c pc' ⟨hE, h⟩ => ⟨hK.gt c pc' hE, h⟩,
         fun c c' ⟨hE, hA, h1, h32, hS⟩ ht hm1 hm2 hr =>
           ⟨hK.upd c c' hE ht hm1 hm2 (fun _ h => by simp [keepNone] at h),
            (hr xA (by decide)).trans hA, by rw [hr xF (by decide)]; exact h1,
            by rw [hr xF (by decide)]; exact h32, by rw [hr xS (by decide), hr xF (by decide)]; exact hS⟩⟩
      have m1 : MonoPT (spec := spec) w M p (o + 6) 28 (fun c => LInv c ∧ condHolds c (.eq xF u4) = false)
          (fun c c' => (BCInv K c' ∧ MidE c') ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
        MonoPT.simple _ hb1 rfl fun c _ ⟨⟨hI, hE, hA, hF, hS, h4⟩, hcnd⟩ _ => by
          have hpos : 1 ≤ c.data.regs xF := by simp [condHolds, h4] at hcnd; omega
          obtain ⟨hmR, hkR, htR⟩ := rdK_exec_facts 8 1 (BCCeil K (execs _ c)) c (by
            simp only [BCCeil, execs_time, hI.2.2.2.1, hA]
            have : c.data.regs xS / w ≤ (S + 256) / w := Nat.div_le_div_right (by omega); omega)
          have hmf : (execs (rdKCode 8 1 ++ [.copy xE u3]) c).data.mem = c.data.mem := by
            rw [execs_append]; simpa [exec, set_mem] using hmR
          have hreg : ∀ i : Fin numRegs, i.val < 11 → i ≠ xE →
              (execs (rdKCode 8 1 ++ [.copy xE u3]) c).data.regs i = c.data.regs i := fun i hi hne => by
            rw [execs_append]; simpa [exec, set_regs, hne] using hkR i hi
          refine ⟨⟨⟨bcInv_upd hI (by rw [execs_time]; omega)
            (hreg regFp (by decide) (by decide)) (hreg regHp (by decide) (by decide))
            (hreg xW (by decide) (by decide)) (hreg xMask (by decide) (by decide))
            (hreg xD (by decide) (by decide)) (hreg xP (by decide) (by decide))
            (congrFun hmf _) (congrFun hmf _) (congrFun hmf _) (fun z _ => congrFun hmf z),
            hK.upd c _ hE (by rw [execs_time]; omega) (fun _ _ _ => congrFun hmf _)
              (fun _ _ => congrFun hmf _) (fun _ h => by simp [keepNone] at h),
            (hreg xA (by decide) (by decide)).trans hA, by rw [hreg xF (by decide) (by decide)]; omega,
            by rw [hreg xF (by decide) (by decide)]; omega,
            by rw [hreg xS (by decide) (by decide), hreg xF (by decide) (by decide)]; omega⟩, by simp [BCCeil]; omega⟩, ?_⟩
          rw [instrsTouchedBelow_append]; exact ⟨htR, noMemSimpleAll_instrsTouchedBelow _ (by decide) _⟩
      have m3 : MonoPT (spec := spec) w M p (o + 6 + 53) 5 (fun c => BCInv K c ∧ MidE c)
          (fun c c' => LInv c' ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
        MonoPT.simple _ hb3 rfl fun c _ ⟨hI, hE, hA, h1, h32, hS⟩ _ =>
          ⟨⟨⟨⟨by simp; omega, by det_simp [hI.2.1], by det_simp [hI.2.2.1], by det_simp [hI.2.2.2.1],
              by det_simp [hI.2.2.2.2.1], by det_simp [hI.2.2.2.2.2.1], by det_simp []; omega,
              hI.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2⟩,
             hK.upd c _ hE (by rw [execs_time]; omega) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ h => by simp [keepNone] at h),
             by det_simp [hA], by det_simp []; omega, by det_simp []; omega, by det_simp []⟩,
            by simp [BCCeil]; omega⟩, noMemSimpleAll_instrsTouchedBelow _ (by decide) c⟩
      exact (MonoPT.seqM (MonoPT.seqM m1 (bc_emitCByteReg hb2 hKM)) m3).len_eq rfl)
  exact (MonoPT.seq s1 sL (by omega) (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h.2.1)
    (fun _ _ c' _ _ h1' ⟨⟨hI', hE', hA', _, hS', h4'⟩, hB', hcnd'⟩ => by
      have hF0 : c'.data.regs xF = 0 := by simp [condHolds, h4'] at hcnd'; exact hcnd'
      exact ⟨⟨hI', hE', hA', by rw [hF0] at hS'; omega⟩, le_trans h1'.2 hB'⟩)).len_eq rfl



private theorem bc_ldScr1_xA {K : BCParam w} {o : Nat} {Extra : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (ldScr 1 xA)) (hK : BCKeep K.hp1 keepS Extra) :
    MonoPT (spec := spec) w M p o 3 (fun c => BCInv K c ∧ Extra c)
      (fun c c' => (BCInv K c' ∧ Extra c' ∧ c'.data.regs xA = K.a_g) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
  MonoPT.simple (ldScr 1 xA) hb rfl fun c _ ⟨hI, hE⟩ _ =>
    ⟨⟨⟨bcInv_upd hI (by rw [execs_time]; omega) (by det_simp [ldScr]) (by det_simp [ldScr])
        (by det_simp [ldScr]) (by det_simp [ldScr]) (by det_simp [ldScr]) (by det_simp [ldScr])
        rfl rfl rfl (fun _ _ => rfl),
       hK.upd c _ hE (by rw [execs_time]; omega) (fun _ _ _ => rfl) (fun _ _ => rfl)
         (fun i hi => by simp only [keepS, decide_eq_true_eq] at hi; subst hi; det_simp [ldScr]),
       by det_simp [ldScr, hI.2.2.1, hI.2.2.2.2.2.2.2.1]⟩, by simp [BCCeil]; omega⟩,
     by have := K.hC; simp +decide only [ldScr, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
          RAMBinOp.eval, Function.update_apply, ite_true, ite_false, true_and, and_true,
          hI.2.2.1, execs_time, BCCeil]; omega⟩

private theorem bc_ldScr3_c1 {K : BCParam w} {o S q' b3 : Nat}
    (hb : BlockAt p o (ldScr 3 u2 ++ [.const u4 1])) :
    MonoPT (spec := spec) w M p o 4
      (fun c => BCInv K c ∧ (c.data.mem (K.hp1 + 6) = q' ∧ c.data.mem (K.hp1 + 3) = b3) ∧
        c.data.regs xA = K.a_g ∧ c.data.regs xS = S)
      (fun c c' => (BCInv K c' ∧ (c'.data.mem (K.hp1 + 6) = q' ∧ c'.data.mem (K.hp1 + 3) = b3) ∧
        c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S ∧
        c'.data.regs u2 = b3 ∧ c'.data.regs u4 = 1) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
  MonoPT.simple _ hb rfl fun c _ ⟨hI, hE, hA, hS⟩ _ =>
    ⟨⟨⟨bcInv_upd hI (by rw [execs_time]; omega) (by det_simp [ldScr]) (by det_simp [ldScr]) (by det_simp [ldScr])
        (by det_simp [ldScr]) (by det_simp [ldScr]) (by det_simp [ldScr]) rfl rfl rfl (fun _ _ => rfl),
       hE, by det_simp [ldScr, hA], by det_simp [ldScr, hS], by det_simp [ldScr, hI.2.2.1, hE.2], by det_simp [ldScr]⟩,
      by simp [BCCeil]; omega⟩,
     by have := K.hC; simp +decide only [ldScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
          exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
          true_and, and_true, hI.2.2.1, execs_time, BCCeil]; omega⟩

end BCLeaves

/-! ## 4. Stage (b) (`segB0`, `segB1`, `segB23`, `segB4`, `stageB_pt`) -/

section StageB

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

private theorem SliceAt.of_opt {w a hp S : Nat} {m : Nat → Nat} {α : Type} [BitCodec α]
    {x : Option α} {tail : List Bool} (h : SliceAt w m a hp S (BitCodec.encode x ++ tail)) :
    ∃ r, SliceAt w m a hp S (x.isSome :: r) := by
  cases x with
  | none => exact ⟨tail, by simpa [encode_opt_none] using h⟩
  | some v => exact ⟨BitCodec.encode v ++ tail, by simpa [encode_opt_some] using h⟩

private theorem SliceAt.of_list {w a hp S : Nat} {m : Nat → Nat} {α : Type} [BitCodec α]
    {xs : List α} {tail : List Bool} (h : SliceAt w m a hp S (BitCodec.encode xs ++ tail)) :
    ∃ r, SliceAt w m a hp S ((!xs.isEmpty) :: r) := by
  cases xs with
  | nil => exact ⟨tail, by simpa [encode_list_nil] using h⟩
  | cons x xs => exact ⟨BitCodec.encode x ++ BitCodec.encode xs ++ tail,
      by simpa [encode_list_cons, List.append_assoc] using h⟩

private theorem bc_rdBit_slice {K : BCParam w} {o S : Nat} {b : Bool} {rest : List Bool}
    {Extra : RAMCfg numRegs → Prop} (hb : BlockAt p o rdBitCode)
    (hsl : SliceAt w K.m1 K.a_g K.hp1 S (b :: rest)) (hK : BCKeep K.hp1 keep11NoP Extra) :
    MonoPT (spec := spec) w M p o 9
      (fun c => BCInv K c ∧ Extra c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S)
      (fun c c' => (BCInv K c' ∧ Extra c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S ∧
        c'.data.regs u3 = b.toNat ∧ c'.data.regs u4 = 0) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
  MonoPT.simple rdBitCode hb rfl fun c _ ⟨hI, hE, hA, hS⟩ _ => by
    have hw := K.hw; have hC := K.hC
    have ha0 : K.a_g + S / w < K.hp1 := hsl.2.1 S (by simp)
    have hbit0 : sb w K.m1 K.a_g S = b := by have h0 := hsl.2.2 0 (by simp); simp only [Nat.add_zero] at h0; exact h0
    obtain ⟨hm, _, hu4, hk, hsb, ht⟩ := rdBit_exec_facts (BCCeil K (execs rdBitCode c)) c (by
      simp only [BCCeil, execs_time, hI.2.2.2.1, hA, hS]; omega)
    have hu3 : (execs rdBitCode c).data.regs u3 = b.toNat := by
      have h1 := hsb (by rw [hI.2.2.2.1]; exact hI.2.2.2.2.1) (by rw [hI.2.2.2.1]; omega)
      rw [hI.2.2.2.1, hA, hS] at h1; rw [h1]; unfold sb; rw [hI.2.2.2.2.2.2.2.2.2.2 _ ha0]; exact congrArg Bool.toNat hbit0
    exact ⟨⟨⟨⟨by simp; omega, (hk regFp (by decide)).trans hI.2.1, (hk regHp (by decide)).trans hI.2.2.1,
      (hk xW (by decide)).trans hI.2.2.2.1, (hk xMask (by decide)).trans hI.2.2.2.2.1,
      (hk xD (by decide)).trans hI.2.2.2.2.2.1, by rw [hk xP (by decide)]; simp; omega,
      by rw [hm]; exact hI.2.2.2.2.2.2.2.1, by rw [hm]; exact hI.2.2.2.2.2.2.2.2.1,
      by rw [hm]; exact hI.2.2.2.2.2.2.2.2.2.1, fun z hz => by rw [hm]; exact hI.2.2.2.2.2.2.2.2.2.2 z hz⟩,
      hK.upd c _ hE (by rw [execs_time]; omega) (fun _ _ _ => by rw [hm]) (fun _ _ => by rw [hm]) (fun i hi => hk i (by simp [keep11NoP] at hi; exact hi.1)),
      (hk xA (by decide)).trans hA, (hk xS (by decide)).trans hS, hu3, hu4⟩, by simp [BCCeil]; omega⟩, ht⟩



private theorem chk_pack2b : dcCheck (specBC false false false false false keepS) (emitCPack [0x12#8, 0x20#8] 0) = true := by decide
private theorem chk_pack3c : dcCheck (specBC false false false false false keepS) (emitCPack [0x0a#8, 0x21#8, 0x05#8] 0) = true := by decide

private theorem bc_emitPack2Raw32 {K : BCParam w} {o S : Nat}
    {Extra : RAMCfg numRegs → Prop} (hb : BlockAt p o (emitPack2Raw32Code 0x12#8 0x20#8 o))
    (hS : K.a_g + (S + 256) / w + 1 < K.hp1 + K.C0) (hK : BCKeep K.hp1 keepNone Extra) :
    MonoPT (spec := spec) w M p o 119
      (fun c => BCInv K c ∧ Extra c ∧ c.data.regs xS = S)
      (fun c c' => (BCInv K c' ∧ Extra c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S + 256) ∧
        BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
  obtain ⟨h1, h23⟩ := blockAt_split_wp 51 (show BlockAt p o (emitCPack [0x12#8, 0x20#8] o ++ (ldScr 1 xA ++ emitCRaw32 (o + 54))) from hb) (by simp)
  obtain ⟨h2, h3⟩ := blockAt_split_wp 3 h23 rfl
  have hKS : BCKeep K.hp1 keepS (fun c => Extra c ∧ c.data.regs xS = S) :=
    ⟨fun c pc' ⟨hE, hs⟩ => ⟨hK.gt c pc' hE, hs⟩,
     fun c c' ⟨hE, hs⟩ ht hm1 hm2 hr => ⟨hK.upd c c' hE ht hm1 hm2 (fun _ h => by simp [keepNone] at h), (hr xS (by decide)).trans hs⟩⟩
  have m1 := bc_emitCPack_cert (spec := spec) (M := M) (len := 51) [0x12#8, 0x20#8] h1 (by simp) (by decide) chk_pack2b hKS
  have m2 : MonoPT (spec := spec) w M p (o + 51) 3
      (fun c => BCInv K c ∧ Extra c ∧ c.data.regs xS = S)
      (fun c c' => (BCInv K c' ∧ Extra c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    (bc_ldScr1_xA h2 hKS).mono (fun _ _ h => h)
      (fun _ _ _ _ _ ⟨⟨hI', ⟨hE', hs'⟩, hA'⟩, hB'⟩ => ⟨⟨hI', hE', hA', hs'⟩, hB'⟩) (fun _ _ _ _ _ _ => le_rfl)
  exact (MonoPT.seqM (MonoPT.seqM m1 m2) (bc_emitCRaw32_exact h3 hS hK)).len_eq rfl

private theorem bc_emitPack3Raw32 {K : BCParam w} {o S : Nat}
    {Extra : RAMCfg numRegs → Prop} (hb : BlockAt p o (emitPack3Raw32Code 0x0a#8 0x21#8 0x05#8 o))
    (hS : K.a_g + (S + 256) / w + 1 < K.hp1 + K.C0) (hK : BCKeep K.hp1 keepNone Extra) :
    MonoPT (spec := spec) w M p o 127
      (fun c => BCInv K c ∧ Extra c ∧ c.data.regs xS = S)
      (fun c c' => (BCInv K c' ∧ Extra c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S + 256) ∧
        BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
  obtain ⟨h1, h23⟩ := blockAt_split_wp 59 (show BlockAt p o (emitCPack [0x0a#8, 0x21#8, 0x05#8] o ++ (ldScr 1 xA ++ emitCRaw32 (o + 62))) from hb) (by simp)
  obtain ⟨h2, h3⟩ := blockAt_split_wp 3 h23 rfl
  have hKS : BCKeep K.hp1 keepS (fun c => Extra c ∧ c.data.regs xS = S) :=
    ⟨fun c pc' ⟨hE, hs⟩ => ⟨hK.gt c pc' hE, hs⟩,
     fun c c' ⟨hE, hs⟩ ht hm1 hm2 hr => ⟨hK.upd c c' hE ht hm1 hm2 (fun _ h => by simp [keepNone] at h), (hr xS (by decide)).trans hs⟩⟩
  have m1 := bc_emitCPack_cert (spec := spec) (M := M) (len := 59) [0x0a#8, 0x21#8, 0x05#8] h1 (by simp) (by decide) chk_pack3c hKS
  have m2 : MonoPT (spec := spec) w M p (o + 59) 3
      (fun c => BCInv K c ∧ Extra c ∧ c.data.regs xS = S)
      (fun c c' => (BCInv K c' ∧ Extra c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    (bc_ldScr1_xA h2 hKS).mono (fun _ _ h => h)
      (fun _ _ _ _ _ ⟨⟨hI', ⟨hE', hs'⟩, hA'⟩, hB'⟩ => ⟨⟨hI', hE', hA', hs'⟩, hB'⟩) (fun _ _ _ _ _ _ => le_rfl)
  exact (MonoPT.seqM (MonoPT.seqM m1 m2) (bc_emitCRaw32_exact h3 hS hK)).len_eq rfl

private theorem bc_emitChainKeyHdr {K : BCParam w} {o S : Nat} {Extra : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (emitChainKeyHdr o)) (hS : K.a_g + (S + 256) / w + 1 < K.hp1 + K.C0)
    (hK : BCKeep K.hp1 keepNone Extra) (hExS2 : ∀ c v, Extra c → Extra (updS2 K.hp1 v c)) :
    MonoPT (spec := spec) w M p o 169
      (fun c => BCInv K c ∧ Extra c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S)
      (fun c c' => (BCInv K c' ∧ Extra c' ∧ c'.data.mem (K.hp1 + 2) = 2 ∧ c'.data.regs xS = S) ∧
        BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
  have hC := K.hC
  obtain ⟨h1, hr1⟩ := blockAt_split_wp 38 (show BlockAt p o (peekCkIdxCode ++
    ((u32FldLenCode (o + 38) ++ emitCTagDynLen 0x1a#8 34 (o + 54) ++ emitScrU32FldCode 2 0x08#8 (o + 106)) ++
      ([.const u1 2] ++ stScr 2 u1))) by simpa [emitChainKeyHdr, List.append_assoc] using hb) rfl
  obtain ⟨hMid, h5⟩ := blockAt_split_wp 127 hr1 (by simp)
  have hKS : BCKeep K.hp1 keepS (fun c => Extra c ∧ c.data.regs xS = S) :=
    ⟨fun c pc' ⟨hE, hs⟩ => ⟨hK.gt c pc' hE, hs⟩,
     fun c c' ⟨hE, hs⟩ ht hm1 hm2 hr => ⟨hK.upd c c' hE ht hm1 hm2 (fun _ h => by simp [keepNone] at h), (hr xS (by decide)).trans hs⟩⟩
  have s1 : MonoPT (spec := spec) w M p o 38 (fun c => BCInv K c ∧ Extra c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S)
      (fun c c' => (BCInv K c' ∧ Extra c' ∧ c'.data.regs xS = S) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
    obtain ⟨hp1, hpr1⟩ := blockAt_split_wp 6 (show BlockAt p o (([.copy xE xS] ++ const256 u5 ++ [.bin .add xS xS u5]) ++
      (rdKCode 4 8 ++ ([.copy xS xE] ++ stScr 2 u3 ++ [.copy xA u3]))) by simpa [peekCkIdxCode, List.append_assoc] using h1) rfl
    obtain ⟨hp2, hp3⟩ := blockAt_split_wp 27 hpr1 rfl
    have s1a : MonoPT (spec := spec) w M p o 6 (fun c => BCInv K c ∧ Extra c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S)
        (fun c c' => (BCInv K c' ∧ Extra c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S + 256 ∧ c'.data.regs xE = S) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
      MonoPT.simple _ hp1 rfl fun c _ ⟨hI, hE, hA, hs⟩ _ =>
        ⟨⟨⟨bcInv_upd hI (by rw [execs_time]; omega) (by det_simp [const256]) (by det_simp [const256])
            (by det_simp [const256]) (by det_simp [const256]) (by det_simp [const256]) (by det_simp [const256])
            rfl rfl rfl (fun _ _ => rfl),
           hK.upd c _ hE (by rw [execs_time]; omega) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ h => by simp [keepNone] at h),
           by det_simp [const256, hA], by det_simp [const256, hs], by det_simp [const256, hs]⟩,
          by simp only [BCCeil, execs_time]; omega⟩, noMemSimpleAll_instrsTouchedBelow _ (by decide) c⟩
    have s1b : MonoInv (spec := spec) w M p (o + 6) 27
        (fun c => BCInv K c ∧ Extra c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S + 256 ∧ c.data.regs xE = S) (BCCeil K) :=
      MonoInv.simple (rdKCode 4 8) hp2 rfl rfl fun c _ ⟨hI, hE, hA, hs, hEreg⟩ _ =>
        let ⟨hmR, hkR, htR⟩ := rdK_exec_facts 4 8 (BCCeil K (execs (rdKCode 4 8) c)) c (by simp only [BCCeil, execs_time, hA, hs, hI.2.2.2.1]; omega)
        ⟨⟨bcInv_upd hI (by rw [execs_time]; omega) (hkR regFp (by decide)) (hkR regHp (by decide)) (hkR xW (by decide))
           (hkR xMask (by decide)) (hkR xD (by decide)) (hkR xP (by decide))
           (by rw [hmR]) (by rw [hmR]) (by rw [hmR]) (fun _ _ => by rw [hmR]),
          hK.upd c _ hE (by rw [execs_time]; omega) (fun _ _ _ => by rw [hmR]) (fun _ _ => by rw [hmR]) (fun _ h => by simp [keepNone] at h),
          (hkR xA (by decide)).trans hA, (hkR xS (by decide)).trans hs, (hkR xE (by decide)).trans hEreg⟩,
         by simp only [BCCeil, execs_time]; omega, htR⟩
    have s1c : MonoPT (spec := spec) w M p (o + 6 + 27) 5
        (fun c => BCInv K c ∧ Extra c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S + 256 ∧ c.data.regs xE = S)
        (fun c c' => (BCInv K c' ∧ Extra c' ∧ c'.data.regs xS = S) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
      MonoPT.simple _ hp3 rfl fun c _ ⟨hI, hE, _, _, hEreg⟩ _ => by
        let tail : List (RAMInstr numRegs) := [.copy xS xE] ++ stScr 2 u3 ++ [.copy xA u3]
        have hm_eq : (execs tail c).data.mem = Function.update c.data.mem (K.hp1 + 2) (c.data.regs u3) := by det_simp [tail, stScr, hI.2.2.1]
        have hE' : Extra (execs tail c) :=
          hK.upd _ _ (hExS2 c (c.data.regs u3) hE) (by rw [execs_time]; change c.time + 3 ≤ c.time + 5; omega)
            (fun _ _ _ => by rw [hm_eq]) (fun _ _ => by rw [hm_eq]) (fun _ h => by simp [keepNone] at h)
        refine ⟨⟨⟨bcInv_upd hI (by rw [execs_time]; omega) (by det_simp [stScr]) (by det_simp [stScr]) (by det_simp [stScr])
          (by det_simp [stScr]) (by det_simp [stScr]) (by det_simp [stScr])
          (by rw [hm_eq, Function.update_of_ne (by omega)]) (by rw [hm_eq, Function.update_of_ne (by omega)])
          (by rw [hm_eq, Function.update_of_ne (by omega)]) (fun z hz => by rw [hm_eq, Function.update_of_ne (by omega)]),
          hE', by det_simp [stScr, hEreg]⟩, by simp only [BCCeil, execs_time]; omega⟩, ?_⟩
        simp +decide only [stScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
          exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
          true_and, and_true, hI.2.2.1, execs_time, BCCeil]; omega
    exact (MonoPT.seqM (MonoPT.seqM s1a s1b) s1c).len_eq rfl
  have sMid : MonoInv (spec := spec) w M p (o + 38) 127 (fun c => BCInv K c ∧ Extra c ∧ c.data.regs xS = S) (BCCeil K) :=
    bc_dc0_noS (u32FldLenCode 0 ++ emitCTagDynLen 0x1a#8 34 16 ++ emitScrU32FldCode 2 0x08#8 68)
      (by simpa [shiftCode_append, shiftCode_u32FldLen, shiftCode_emitCTagDynLen, shiftCode_emitScrU32Fld, Nat.add_assoc] using hMid)
      (by simp) chk_ckHdrMid hKS
  have s5 : MonoPT (spec := spec) w M p (o + 165) 4 (fun c => BCInv K c ∧ Extra c ∧ c.data.regs xS = S)
      (fun c c' => (BCInv K c' ∧ Extra c' ∧ c'.data.mem (K.hp1 + 2) = 2 ∧ c'.data.regs xS = S) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ h5 rfl fun c _ ⟨hI, hE, hs⟩ _ => by
      let code : List (RAMInstr numRegs) := [.const u1 2] ++ stScr 2 u1
      have hm_eq : (execs code c).data.mem = Function.update c.data.mem (K.hp1 + 2) 2 := by det_simp [code, stScr, hI.2.2.1]
      have hE' : Extra (execs code c) :=
        hK.upd _ _ (hExS2 c 2 hE) (by rw [execs_time]; change c.time + 3 ≤ c.time + 4; omega)
          (fun _ _ _ => by rw [hm_eq]) (fun _ _ => by rw [hm_eq]) (fun _ h => by simp [keepNone] at h)
      refine ⟨⟨⟨bcInv_upd hI (by rw [execs_time]; omega) (by det_simp [stScr]) (by det_simp [stScr]) (by det_simp [stScr])
        (by det_simp [stScr]) (by det_simp [stScr]) (by det_simp [stScr])
        (by rw [hm_eq, Function.update_of_ne (by omega)]) (by rw [hm_eq, Function.update_of_ne (by omega)])
        (by rw [hm_eq, Function.update_of_ne (by omega)]) (fun z hz => by rw [hm_eq, Function.update_of_ne (by omega)]),
        hE', by rw [hm_eq, Function.update_self], by det_simp [stScr, hs]⟩, by simp [BCCeil]; omega⟩, ?_⟩
      simp +decide only [stScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
        exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
        true_and, and_true, hI.2.2.1, execs_time, BCCeil]; omega
  exact (MonoPT.seqM (MonoPT.seqM s1 sMid) s5).len_eq rfl

private theorem skCkBody_mono {K : BCParam w} {o S k : Nat} {Extra : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (skCkBody o)) (hk : k < 2) (hS : K.a_g + (S + 256) / w + 1 < K.hp1 + K.C0)
    (hK : BCKeep K.hp1 keepNone Extra)
    (hExS2 : ∀ c v, Extra c → Extra (updS2 K.hp1 v c)) :
    MonoPT (spec := spec) w M p o 310
      (fun c => BCInv K c ∧ Extra c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S ∧ c.data.mem (K.hp1 + 2) = k)
      (fun c c' => (BCInv K c' ∧ Extra c' ∧ c'.data.regs xA = K.a_g ∧
        c'.data.regs xS = S + (if k = 0 then 256 else 288) ∧ c'.data.mem (K.hp1 + 2) = k + 1 ∧
        c'.data.regs u1 = k + 1 ∧ c'.data.regs u4 = 2) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
  have hC := K.hC
  obtain ⟨h1, hr1⟩ := blockAt_split_wp 4 (show BlockAt p o ((ldScr 2 u1 ++ [.const u4 0]) ++
    (iteCode (.eq u1 u4) (emitChainKeyHdr (o + 5)) ([.const u1 1] ++ stScr 2 u1) (o + 4) ++
      (emitPack2Raw32Code 0x12#8 0x20#8 (o + 179) ++
        (ldScr 2 u1 ++ [.const u4 1, .bin .sub u2 u1 u4] ++ const32 u5 ++
          [.bin .mul u5 u5 u2, .bin .add xS xS u5, .const u4 2])))) by
    simpa [skCkBody, List.append_assoc] using hb) rfl
  obtain ⟨h2, hr2⟩ := blockAt_split_wp 175 hr1 (by simp)
  obtain ⟨h3, h4⟩ := blockAt_split_wp 119 hr2 (by simp)
  have s1 : MonoPT (spec := spec) w M p o 4
      (fun c => BCInv K c ∧ Extra c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S ∧ c.data.mem (K.hp1 + 2) = k)
      (fun c c' => (BCInv K c' ∧ Extra c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S ∧
        c'.data.regs u1 = k ∧ c'.data.regs u4 = 0) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ h1 rfl fun c _ ⟨hI, hE, hA, hs, hs2⟩ _ =>
      ⟨⟨⟨⟨by simp; omega, by det_simp [ldScr, hI.2.1], by det_simp [ldScr, hI.2.2.1], by det_simp [ldScr, hI.2.2.2.1],
          by det_simp [ldScr, hI.2.2.2.2.1], by det_simp [ldScr, hI.2.2.2.2.2.1], by det_simp [ldScr]; omega,
          hI.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2⟩,
         hK.upd c _ hE (by rw [execs_time]; omega) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ h => by simp [keepNone] at h),
         by det_simp [ldScr, hA], by det_simp [ldScr, hs], by det_simp [ldScr, hI.2.2.1, hs2], by det_simp [ldScr]⟩,
        by simp [BCCeil]; omega⟩,
       by simp +decide only [ldScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
            exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false, true_and, and_true,
            hI.2.2.1, execs_time, BCCeil]; omega⟩
  have s2 : MonoPT (spec := spec) w M p (o + 4) 175
      (fun c => BCInv K c ∧ Extra c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S ∧
        c.data.regs u1 = k ∧ c.data.regs u4 = 0)
      (fun c c' => (BCInv K c' ∧ (Extra c' ∧ c'.data.mem (K.hp1 + 2) = k + 1) ∧ c'.data.regs xS = S) ∧
        BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
    obtain ⟨hbr, hbE, hj, hbT⟩ :=
      Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.blockAt_iteCode_parts h2
    refine (MonoPT.iteLe (.eq u1 u4) hbr hj
      (fun c pc' ⟨hI, hE, h⟩ => ⟨bcInv_goto c pc' hI, hK.gt c pc' hE, h⟩)
      (fun c c' pc₁ pc₂ ⟨⟨hI, ⟨hE, hs2⟩, hs⟩, hB⟩ =>
        ⟨⟨bcInv_goto c' pc₂ hI, ⟨hK.gt c' pc₂ hE, hs2⟩, hs⟩,
         le_trans (bcCeil_goto c pc₁) (le_trans hB (bcCeil_goto c' pc₂))⟩)
      (fun c c' pc₁ ⟨hP, hB⟩ => ⟨hP, le_trans (bcCeil_goto c pc₁) hB⟩) bcCeil_goto ?_ ?_).len_eq (by simp)
    · rcases k with _ | k'
      · exact MonoPT.vacuous fun c _ ⟨⟨_, _, _, _, hu1, hu4⟩, hcnd⟩ => by simp [condHolds, hu1, hu4] at hcnd
      · have hk1 : k' = 0 := by omega
        subst hk1
        exact (bc_emitChainKeyHdr hbE hS hK hExS2).mono (fun _ _ ⟨⟨hI, hE, hA, hs, _⟩, _⟩ => ⟨hI, hE, hA, hs⟩)
          (fun _ _ _ _ _ ⟨⟨hI', hE', hs2', hs'⟩, hB'⟩ => ⟨⟨hI', ⟨hE', hs2'⟩, hs'⟩, hB'⟩) (fun _ _ _ _ _ _ => le_rfl)
    · rcases k with _ | k'
      · exact MonoPT.simple _ hbT rfl fun c _ ⟨⟨hI, hE, _, hs, _⟩, _⟩ _ => by
          let code : List (RAMInstr numRegs) := [.const u1 1] ++ stScr 2 u1
          have hm_eq : (execs code c).data.mem = Function.update c.data.mem (K.hp1 + 2) 1 := by det_simp [code, stScr, hI.2.2.1]
          have hlen : code.length = 4 := rfl
          have hE' : Extra (execs code c) := hK.upd _ _ (hExS2 c 1 hE)
            (by rw [execs_time, hlen]; change c.time + 3 ≤ c.time + 4; omega)
            (fun _ _ _ => by rw [hm_eq]) (fun _ _ => by rw [hm_eq]) (fun _ h => by simp [keepNone] at h)
          refine ⟨⟨⟨⟨by simp; omega, by det_simp [stScr, hI.2.1], by det_simp [stScr, hI.2.2.1],
            by det_simp [stScr, hI.2.2.2.1], by det_simp [stScr, hI.2.2.2.2.1], by det_simp [stScr, hI.2.2.2.2.2.1],
            by det_simp [stScr]; omega,
            by rw [hm_eq, Function.update_of_ne (by omega)]; exact hI.2.2.2.2.2.2.2.1,
            by rw [hm_eq, Function.update_of_ne (by omega)]; exact hI.2.2.2.2.2.2.2.2.1,
            by rw [hm_eq, Function.update_of_ne (by omega)]; exact hI.2.2.2.2.2.2.2.2.2.1,
            fun z hz => by rw [hm_eq, Function.update_of_ne (by omega)]; exact hI.2.2.2.2.2.2.2.2.2.2 z hz⟩,
            ⟨hE', by rw [hm_eq, Function.update_self]⟩, by det_simp [stScr, hs]⟩, by simp [BCCeil]; omega⟩, ?_⟩
          simp +decide only [stScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
            exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
            true_and, and_true, hI.2.2.1, execs_time, BCCeil]; omega
      · exact MonoPT.vacuous fun c _ ⟨⟨_, _, _, _, hu1, hu4⟩, hcnd⟩ => by simp [condHolds, hu1, hu4] at hcnd
  have hK2 : BCKeep K.hp1 keepNone (fun c => Extra c ∧ c.data.mem (K.hp1 + 2) = k + 1) :=
    ⟨fun c pc' ⟨hE, hs2⟩ => ⟨hK.gt c pc' hE, hs2⟩,
     fun c c' ⟨hE, hs2⟩ ht hm1 hm2 hr => ⟨hK.upd c c' hE ht hm1 hm2 hr, (hm1 2 (by omega) (by omega)).trans hs2⟩⟩
  have s4 : MonoPT (spec := spec) w M p (o + 298) 12
      (fun c => BCInv K c ∧ (Extra c ∧ c.data.mem (K.hp1 + 2) = k + 1) ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S + 256)
      (fun c c' => (BCInv K c' ∧ Extra c' ∧ c'.data.regs xA = K.a_g ∧
        c'.data.regs xS = S + (if k = 0 then 256 else 288) ∧ c'.data.mem (K.hp1 + 2) = k + 1 ∧
        c'.data.regs u1 = k + 1 ∧ c'.data.regs u4 = 2) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ h4 rfl fun c _ ⟨hI, ⟨hE, hs2⟩, hA, hs⟩ _ =>
      ⟨⟨⟨⟨by simp; omega, by det_simp [ldScr, const32, hI.2.1], by det_simp [ldScr, const32, hI.2.2.1],
          by det_simp [ldScr, const32, hI.2.2.2.1], by det_simp [ldScr, const32, hI.2.2.2.2.1],
          by det_simp [ldScr, const32, hI.2.2.2.2.2.1], by det_simp [ldScr, const32]; omega,
          hI.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2⟩,
         hK.upd c _ hE (by rw [execs_time]; omega) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ h => by simp [keepNone] at h),
         by det_simp [ldScr, const32, hA],
         by det_simp [ldScr, const32, hI.2.2.1, hs2, hs]; cases k with | zero => simp | succ k' => simp; omega,
         hs2, by det_simp [ldScr, const32, hI.2.2.1, hs2], by det_simp [ldScr, const32]⟩, by simp [BCCeil]; omega⟩,
       by simp +decide only [ldScr, const32, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
            exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false, true_and, and_true,
            hI.2.2.1, execs_time, BCCeil]; omega⟩
  exact (MonoPT.seqM (MonoPT.seqM (MonoPT.seqM s1 s2) (bc_emitPack2Raw32 h3 hS hK2)) s4).len_eq rfl

private theorem skCkLoop_mono {K : BCParam w} {o S k : Nat} {Extra : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (skCkLoop o)) (hk : k ≤ 2)
    (hS : K.a_g + (S + (if k = 0 then 544 else if k = 1 then 288 else 0)) / w + 1 < K.hp1 + K.C0)
    (hK : BCKeep K.hp1 keepNone Extra)
    (hExS2 : ∀ c v, Extra c → Extra (updS2 K.hp1 v c)) :
    MonoPT (spec := spec) w M p o 312
      (fun c => BCInv K c ∧ Extra c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S ∧
        c.data.mem (K.hp1 + 2) = k ∧ c.data.regs u1 = k ∧ c.data.regs u4 = 2)
      (fun c c' => (BCInv K c' ∧ Extra c' ∧ c'.data.regs xA = K.a_g ∧
        c'.data.regs xS = S + (if k = 0 then 544 else if k = 1 then 288 else 0)) ∧
        BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
  let LInv (c : RAMCfg numRegs) : Prop :=
    ∃ j ≤ 2, k ≤ j ∧ BCInv K c ∧ Extra c ∧ c.data.regs xA = K.a_g ∧
    c.data.regs xS = S + (if j = k then 0 else if k = 0 ∧ j = 1 then 256 else if k = 0 then 544 else 288) ∧
    c.data.mem (K.hp1 + 2) = j ∧ c.data.regs u1 = j ∧ c.data.regs u4 = 2
  obtain ⟨hbr, hbB, hj⟩ := blockAt_rawWhile_parts (show BlockAt p o (.branch (.eq u1 u4) (o + 312) :: (skCkBody (o + 1) ++ [.jump o])) from hb)
    (lb := 310) (by simp) (by omega)
  have hW := MonoPT.whileLoopLe (Inv := LInv) (.eq u1 u4) hbr hj
    (fun c pc' ⟨j, hj2, hkj, hI, hE, h⟩ => ⟨j, hj2, hkj, bcInv_goto c pc' hI, hK.gt c pc' hE, h⟩) bcCeil_goto
    (by
      intro T c c' hpc ⟨⟨j, hj2, hkj, hI, hE, hA, hs, hs2, hu1, hu4⟩, hcnd⟩ hc'
      have hjlt : j < 2 := by simp [condHolds, hu1, hu4] at hcnd; omega
      have hS_j : K.a_g + (c.data.regs xS + 256) / w + 1 < K.hp1 + K.C0 := by
        rw [hs]; have : S + (if j = k then 0 else if k = 0 ∧ j = 1 then 256 else if k = 0 then 544 else 288) + 256 ≤
          S + (if k = 0 then 544 else if k = 1 then 288 else 0) := by split_ifs <;> omega
        have := Nat.div_le_div_right (c := w) this; omega
      obtain ⟨hpc', ⟨⟨hI', hE', hA', hs', hs2', hu1', hu4'⟩, hB'⟩, ht'⟩ :=
        skCkBody_mono (spec := spec) (M := M) hbB hjlt hS_j hK hExS2 T c c' hpc ⟨hI, hE, hA, rfl, hs2⟩ hc'
      exact ⟨hpc', ⟨⟨j + 1, by omega, by omega, hI', hE', hA', by rw [hs', hs]; split_ifs <;> omega,
        hs2', hu1', hu4'⟩, hB'⟩, ht'⟩)
  exact hW.mono (fun _ _ ⟨hI, hE, hA, hs, hs2, hu1, hu4⟩ => ⟨k, hk, le_rfl, hI, hE, hA, by simp [hs], hs2, hu1, hu4⟩)
    (fun _ c' _ _ _ ⟨⟨j, hj2, hkj, hI', hE', hA', hs', _, hu1', hu4'⟩, hB', hcnd'⟩ => by
      have hj_eq : j = 2 := by simp [condHolds, hu1', hu4'] at hcnd'; exact hcnd'
      subst hj_eq
      exact ⟨⟨hI', hE', hA', by rw [hs']; split_ifs <;> omega⟩, hB'⟩)
    (fun _ _ _ _ _ _ => le_rfl)

private def keepBC : Fin numRegs → Bool :=
  fun i => decide (i = regFp ∨ i = regHp ∨ i = xW ∨ i = xMask ∨ i = xD ∨ i = xP)

private theorem bcInv_of_keepBC {K : BCParam w} {c : RAMCfg numRegs} (is : List (RAMInstr numRegs))
    (hI : BCInv K c)
    (hkp : Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.progPreserves keepBC is = true := by decide)
    (hm1 : (execs is c).data.mem (K.hp1 + 1) = c.data.mem (K.hp1 + 1))
    (hm4 : (execs is c).data.mem (K.hp1 + 4) = c.data.mem (K.hp1 + 4))
    (hm5 : (execs is c).data.mem (K.hp1 + 5) = c.data.mem (K.hp1 + 5))
    (hlow : ∀ z < K.hp1, (execs is c).data.mem z = c.data.mem z) :
    BCInv K (execs is c) :=
  have hr := execs_preserves keepBC is c hkp
  bcInv_upd hI (by rw [execs_time]; omega)
    (hr regFp (by decide)) (hr regHp (by decide)) (hr xW (by decide))
    (hr xMask (by decide)) (hr xD (by decide)) (hr xP (by decide))
    hm1 hm4 hm5 hlow

private abbrev MkEmitE6 (hp1 q' S' : Nat) (c : RAMCfg numRegs) : Prop :=
  c.data.mem (hp1 + 2) = S' + 1 ∧ c.data.mem (hp1 + 6) = q' ∧ c.data.mem (hp1 + 3) = 0

private theorem mkEmit_s1_mono {K : BCParam w} {o q' S' : Nat}
    (hm1 : BlockAt p o ([.const u5 1, .bin .add xS xS u5] ++ (stScr 2 xS ++ (ldScr 6 u1 ++ [.load xA u1]))))
    (hq_lt : q' + 1 < K.hp1) :
    MonoPT (spec := spec) w M p o 9
      (fun c => BCInv K c ∧ c.data.regs xS = S' ∧ c.data.mem (K.hp1 + 6) = q' ∧ c.data.mem (K.hp1 + 3) = 0)
      (fun c c' => (BCInv K c' ∧ MkEmitE6 K.hp1 q' S' c' ∧ c'.data.regs xS = S' + 1) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
  have hC := K.hC
  obtain ⟨h1a, h1b⟩ := blockAt_split_wp 5 (show BlockAt p o
    (([.const u5 1, .bin .add xS xS u5] ++ stScr 2 xS) ++ (ldScr 6 u1 ++ [.load xA u1])) by
    simpa [List.append_assoc] using hm1) rfl
  have m1a : MonoPT (spec := spec) w M p o 5
      (fun c => BCInv K c ∧ c.data.regs xS = S' ∧ c.data.mem (K.hp1 + 6) = q' ∧ c.data.mem (K.hp1 + 3) = 0)
      (fun c c' => (BCInv K c' ∧ MkEmitE6 K.hp1 q' S' c' ∧ c'.data.regs xS = S' + 1) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ h1a rfl fun c _ ⟨hI, hs', hs6', hs3'⟩ _ => by
      let code : List (RAMInstr numRegs) := [.const u5 1, .bin .add xS xS u5] ++ stScr 2 xS
      have hm_eq : (execs code c).data.mem = Function.update c.data.mem (K.hp1 + 2) (S' + 1) := by
        det_simp [code, stScr, hI.2.2.1, hs']
      refine ⟨⟨⟨bcInv_of_keepBC code hI (by decide)
        (by rw [hm_eq, Function.update_of_ne (by omega)])
        (by rw [hm_eq, Function.update_of_ne (by omega)])
        (by rw [hm_eq, Function.update_of_ne (by omega)])
        (fun z hz => by rw [hm_eq, Function.update_of_ne (by omega)]),
        ⟨by rw [hm_eq, Function.update_self], by rw [hm_eq, Function.update_of_ne (by omega)]; exact hs6',
         by rw [hm_eq, Function.update_of_ne (by omega)]; exact hs3'⟩,
        by det_simp [code, stScr, hs']⟩, by simp [BCCeil]; omega⟩, ?_⟩
      simp +decide only [stScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
        exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
        true_and, and_true, hI.2.2.1, execs_time, BCCeil]; omega
  have m1b : MonoPT (spec := spec) w M p (o + 5) 4
      (fun c => BCInv K c ∧ MkEmitE6 K.hp1 q' S' c ∧ c.data.regs xS = S' + 1)
      (fun c c' => (BCInv K c' ∧ MkEmitE6 K.hp1 q' S' c' ∧ c'.data.regs xS = S' + 1) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ h1b rfl fun c _ ⟨hI, hE6, hs'⟩ _ =>
      ⟨⟨⟨bcInv_of_keepBC (ldScr 6 u1 ++ [.load xA u1]) hI (by decide) rfl rfl rfl (fun _ _ => rfl),
        hE6, by det_simp [ldScr, hs']⟩, by simp [BCCeil]; omega⟩,
       by simp +decide only [ldScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
            exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
            true_and, and_true, hI.2.2.1, hE6.2.1, execs_time, BCCeil]; omega⟩
  exact (MonoPT.seqM m1a m1b).len_eq rfl

private theorem mkEmit_s3_mono {K : BCParam w} {o q' S' seedLen : Nat}
    (hm3 : BlockAt p o (ldScr 6 u1 ++ [.const u5 1, .bin .add u1 u1 u5, .load u2 u1,
      .const u4 9, .bin .mul u2 u2 u4, .bin .add u2 u2 u5, .bin .add xS xS u2] ++
      (ldScr 1 xA ++ (rdKCode 4 8 ++ [.copy xA u3]))))
    (hq_lt : q' + 1 < K.hp1) (hseed_eq : K.m1 (q' + 1) = seedLen)
    (ha_end : K.a_g + (S' + 1 + 9 * seedLen + 1) / w + 1 < K.hp1 + K.C0) :
    MonoPT (spec := spec) w M p o 41
      (fun c => BCInv K c ∧ MkEmitE6 K.hp1 q' S' c ∧ c.data.regs xS = S' + 1)
      (fun c c' => (BCInv K c' ∧ MkEmitE6 K.hp1 q' S' c') ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
  have hw := K.hw; have hC := K.hC
  obtain ⟨h3a1, hr1⟩ := blockAt_split_wp 6 (show BlockAt p o
    ((ldScr 6 u1 ++ [.const u5 1, .bin .add u1 u1 u5, .load u2 u1]) ++
     (([.const u4 9, .bin .mul u2 u2 u4, .bin .add u2 u2 u5, .bin .add xS xS u2] ++ ldScr 1 xA) ++
      (rdKCode 4 8 ++ [.copy xA u3]))) by
    simpa [List.append_assoc] using hm3) rfl
  obtain ⟨h3a2, hr2⟩ := blockAt_split_wp 7 hr1 rfl
  obtain ⟨h3b, h3c⟩ := blockAt_split_wp 27 hr2 rfl
  have m3a1 : MonoPT (spec := spec) w M p o 6
      (fun c => BCInv K c ∧ MkEmitE6 K.hp1 q' S' c ∧ c.data.regs xS = S' + 1)
      (fun c c' => (BCInv K c' ∧ MkEmitE6 K.hp1 q' S' c' ∧ c'.data.regs xS = S' + 1 ∧
        c'.data.regs u2 = seedLen ∧ c'.data.regs u5 = 1) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ h3a1 rfl fun c _ ⟨hI, hE6, hs'⟩ _ =>
      ⟨⟨⟨bcInv_of_keepBC _ hI (by decide) rfl rfl rfl (fun _ _ => rfl),
        hE6, by det_simp [ldScr, hs'],
        by det_simp [ldScr, hI.2.2.1, hE6.2.1, hI.2.2.2.2.2.2.2.2.2.2 (q' + 1) (by omega), hseed_eq],
        by det_simp [ldScr]⟩, by simp [BCCeil]; omega⟩,
       by simp +decide only [ldScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
            exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
            true_and, and_true, hI.2.2.1, hE6.2.1, execs_time, BCCeil]; omega⟩
  have m3a2 : MonoPT (spec := spec) w M p (o + 6) 7
      (fun c => BCInv K c ∧ MkEmitE6 K.hp1 q' S' c ∧ c.data.regs xS = S' + 1 ∧
        c.data.regs u2 = seedLen ∧ c.data.regs u5 = 1)
      (fun c c' => (BCInv K c' ∧ MkEmitE6 K.hp1 q' S' c' ∧ c'.data.regs xA = K.a_g ∧
        c'.data.regs xS = S' + 1 + (9 * seedLen + 1)) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ h3a2 rfl fun c _ ⟨hI, hE6, hs', hu2, hu5⟩ _ =>
      ⟨⟨⟨bcInv_of_keepBC _ hI (by decide) rfl rfl rfl (fun _ _ => rfl),
        hE6, by det_simp [ldScr, hI.2.2.1, hI.2.2.2.2.2.2.2.1],
        by det_simp [ldScr, hs', hu2, hu5]; rw [Nat.mul_comm seedLen 9]⟩, by simp [BCCeil]; omega⟩,
       by simp +decide only [ldScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
            exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
            true_and, and_true, hI.2.2.1, execs_time, BCCeil]; omega⟩
  have m3b : MonoPT (spec := spec) w M p (o + 13) 27
      (fun c => BCInv K c ∧ MkEmitE6 K.hp1 q' S' c ∧ c.data.regs xA = K.a_g ∧
        c.data.regs xS = S' + 1 + (9 * seedLen + 1))
      (fun c c' => (BCInv K c' ∧ MkEmitE6 K.hp1 q' S' c') ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ h3b rfl fun c _ ⟨hI, hE6, hA, hs'⟩ _ => by
      obtain ⟨hmR, hkR, htR⟩ := rdK_exec_facts 4 8 (BCCeil K (execs (rdKCode 4 8) c)) c (by
        simp only [BCCeil, execs_time, hA, hs', hI.2.2.2.1]; rw [← Nat.add_assoc]; omega)
      exact ⟨⟨⟨bcInv_upd hI (by rw [execs_time]; omega)
        (hkR regFp (by decide)) (hkR regHp (by decide)) (hkR xW (by decide))
        (hkR xMask (by decide)) (hkR xD (by decide)) (hkR xP (by decide))
        (by rw [hmR]) (by rw [hmR]) (by rw [hmR]) (fun _ _ => by rw [hmR]),
        by rw [MkEmitE6, hmR]; exact hE6⟩, by simp [BCCeil]; omega⟩, htR⟩
  have m3c : MonoPT (spec := spec) w M p (o + 40) 1
      (fun c => BCInv K c ∧ MkEmitE6 K.hp1 q' S' c)
      (fun c c' => (BCInv K c' ∧ MkEmitE6 K.hp1 q' S' c') ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ h3c rfl fun c _ ⟨hI, hE6⟩ _ =>
      ⟨⟨⟨bcInv_of_keepBC [.copy xA u3] hI (by decide) rfl rfl rfl (fun _ _ => rfl), hE6⟩,
        by simp [BCCeil]; omega⟩, noMemSimpleAll_instrsTouchedBelow _ (by decide) c⟩
  exact (MonoPT.seqM (MonoPT.seqM (MonoPT.seqM m3a1 m3a2) m3b) m3c).len_eq rfl

private theorem mkEmit_s5_mono {K : BCParam w} {o q' S' : Nat}
    (hm5 : BlockAt p o (ldScr 6 u1 ++ [.const u5 1, .bin .add u1 u1 u5, .load xA u1, .const u1 0]))
    (hq_lt : q' + 1 < K.hp1) :
    MonoInv (spec := spec) w M p o 7 (fun c => BCInv K c ∧ MkEmitE6 K.hp1 q' S' c) (BCCeil K) := by
  have hC := K.hC
  exact MonoInv.simple _ hm5 rfl rfl fun c _ ⟨hI, hE6⟩ _ =>
    ⟨⟨bcInv_of_keepBC _ hI (by decide) rfl rfl rfl (fun _ _ => rfl), hE6⟩,
     by simp [BCCeil]; omega,
     by simp +decide only [ldScr, List.cons_append, List.nil_append, InstrsTouchedBelow,
          InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
          true_and, and_true, hI.2.2.1, hE6.2.1, execs_time, BCCeil]; omega⟩

private theorem mkEmit_s6_mono {K : BCParam w} {o q' S' : Nat}
    (hm6 : BlockAt p o (iteCode (.eq xA u1) (mkSeedArm (o + 1)) [] o))
    (hq_lt : q' + 1 < K.hp1) (ha_seed : K.a_g + (S' + 1) / w + 20 < K.hp1 + K.C0) :
    MonoInv (spec := spec) w M p o 122 (fun c => BCInv K c ∧ MkEmitE6 K.hp1 q' S' c) (BCCeil K) := by
  have hC := K.hC
  have hKE6 : BCKeep K.hp1 keepNone (MkEmitE6 K.hp1 q' S') :=
    ⟨fun _ _ h => h, fun _ _ ⟨a, b, d⟩ _ hm1 _ _ =>
      ⟨(hm1 2 (by omega) (by omega)).trans a, (hm1 6 (by omega) (by omega)).trans b,
       (hm1 3 (by omega) (by omega)).trans d⟩⟩
  refine MonoInv.iteCodeLe hm6 (le := 120) (lt := 0) (by simp) rfl (fun c pc' ⟨hI, h6⟩ => ⟨bcInv_goto c pc' hI, h6⟩) bcCeil_goto
    (fun hbE => ?_) (fun _ => MonoInv.nil _ _ _)
  obtain ⟨ha1, har1⟩ := blockAt_split_wp 62 (show BlockAt p _ (emitCLenHdr 0x2a#8 _ ++
    ((ldScr 6 u1 ++ [.const u5 1, .bin .add u1 u1 u5, .load xF u1]) ++
      ((ldScr 1 xA ++ ldScr 2 xS) ++ emitCFramedBytes _))) by simpa [mkSeedArm, List.append_assoc] using hbE) (by simp)
  obtain ⟨ha2a, har2⟩ := blockAt_split_wp 6 har1 rfl
  obtain ⟨ha2b, ha3⟩ := blockAt_split_wp 6 har2 rfl
  have ma2a : MonoPT (spec := spec) w M p (o + 1 + 62) 6
      (fun c => BCInv K c ∧ MkEmitE6 K.hp1 q' S' c)
      (fun c c' => (BCInv K c' ∧ MkEmitE6 K.hp1 q' S' c') ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ ha2a rfl fun c _ ⟨hI, hE6⟩ _ =>
      ⟨⟨⟨bcInv_of_keepBC _ hI (by decide) rfl rfl rfl (fun _ _ => rfl), hE6⟩, by simp [BCCeil]; omega⟩,
       by simp +decide only [ldScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
            exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply, ite_true, ite_false, true_and, and_true,
            hI.2.2.1, hE6.2.1, execs_time, BCCeil]; omega⟩
  have ma2b : MonoPT (spec := spec) w M p (o + 1 + 62 + 6) 6
      (fun c => BCInv K c ∧ MkEmitE6 K.hp1 q' S' c)
      (fun c c' => (BCInv K c' ∧ MkEmitE6 K.hp1 q' S' c' ∧ c'.data.regs xA = K.a_g ∧
        c'.data.regs xS ≤ (S' + 1) + 32 * (c'.time - K.t0)) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ ha2b rfl fun c _ ⟨hI, hE6⟩ _ =>
      ⟨⟨⟨bcInv_of_keepBC _ hI (by decide) rfl rfl rfl (fun _ _ => rfl),
        hE6, by det_simp [ldScr, hI.2.2.1, hI.2.2.2.2.2.2.2.1],
        by det_simp [ldScr, hI.2.2.1, hE6.1]; omega⟩, by simp [BCCeil]; omega⟩,
       by simp +decide only [ldScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
            exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false, true_and, and_true,
            hI.2.2.1, execs_time, BCCeil]; omega⟩
  exact (MonoPT.seqM (MonoPT.seqM (MonoPT.seqM
    (bc_dc0_noS (len := 62) (emitCLenHdr 0x2a#8 0) (by simpa [shiftCode_emitCLenHdr] using ha1) (by simp) chk_lenHdr2a hKE6)
    ma2a) ma2b) (bc_emitCFramedBytes ha3 ha_seed hKE6)).len_eq rfl

private theorem mkEmit_s7_mono {K : BCParam w} {o q' S' seedLen mkLen : Nat}
    (hm7 : BlockAt p o (ldScr 2 xS ++ ldScr 6 u1 ++ [.const u5 1, .bin .add u2 u1 u5, .load u2 u2, .const u5 2,
      .bin .add u1 u1 u5] ++ stScr 6 u1 ++ [.const u4 9, .bin .mul u2 u2 u4] ++ constByte u3 33#8 ++
      [.bin .add u2 u2 u3, .bin .add xS xS u2] ++ ldScr 1 xA))
    (hq_lt : q' + 1 < K.hp1) (hseed_eq : K.m1 (q' + 1) = seedLen) (hmk_len : mkLen = 9 * seedLen + 33) :
    MonoPT (spec := spec) w M p o 26 (fun c => BCInv K c ∧ MkEmitE6 K.hp1 q' S' c)
      (fun c c' => (BCInv K c' ∧ (c'.data.mem (K.hp1 + 6) = q' + 2 ∧ c'.data.mem (K.hp1 + 3) = 0) ∧
        c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S' + 1 + mkLen) ∧
        BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
  have hC := K.hC
  obtain ⟨h7a1, hr1⟩ := blockAt_split_wp 6 (show BlockAt p o
    ((ldScr 2 xS ++ ldScr 6 u1) ++
     (([.const u5 1, .bin .add u2 u1 u5, .load u2 u2, .const u5 2, .bin .add u1 u1 u5] ++ stScr 6 u1) ++
      (([.const u4 9, .bin .mul u2 u2 u4] ++ constByte u3 33#8) ++
       ([.bin .add u2 u2 u3, .bin .add xS xS u2] ++ ldScr 1 xA)))) by
    simpa [List.append_assoc] using hm7) rfl
  obtain ⟨h7a2, hr2⟩ := blockAt_split_wp 8 hr1 rfl
  obtain ⟨h7b1, h7b2⟩ := blockAt_split_wp 7 hr2 rfl
  have m7a1 : MonoPT (spec := spec) w M p o 6 (fun c => BCInv K c ∧ MkEmitE6 K.hp1 q' S' c)
      (fun c c' => (BCInv K c' ∧ MkEmitE6 K.hp1 q' S' c' ∧ c'.data.regs xS = S' + 1 ∧ c'.data.regs u1 = q') ∧
        BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ h7a1 rfl fun c _ ⟨hI, hE6⟩ _ =>
      ⟨⟨⟨bcInv_of_keepBC _ hI (by decide) rfl rfl rfl (fun _ _ => rfl),
        hE6, by det_simp [ldScr, hI.2.2.1, hE6.1], by det_simp [ldScr, hI.2.2.1, hE6.2.1]⟩,
        by simp [BCCeil]; omega⟩,
       by simp +decide only [ldScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
            exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
            true_and, and_true, hI.2.2.1, execs_time, BCCeil]; omega⟩
  have m7a2 : MonoPT (spec := spec) w M p (o + 6) 8
      (fun c => BCInv K c ∧ MkEmitE6 K.hp1 q' S' c ∧ c.data.regs xS = S' + 1 ∧ c.data.regs u1 = q')
      (fun c c' => (BCInv K c' ∧ (c'.data.mem (K.hp1 + 6) = q' + 2 ∧ c'.data.mem (K.hp1 + 3) = 0) ∧
        c'.data.regs xS = S' + 1 ∧ c'.data.regs u2 = seedLen) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ h7a2 rfl fun c _ ⟨hI, hE6, hs', hu1⟩ _ => by
      let p2 : List (RAMInstr numRegs) :=
        [.const u5 1, .bin .add u2 u1 u5, .load u2 u2, .const u5 2, .bin .add u1 u1 u5] ++ stScr 6 u1
      have hm_eq : (execs p2 c).data.mem = Function.update c.data.mem (K.hp1 + 6) (q' + 2) := by
        det_simp [p2, stScr, hI.2.2.1, hu1]
      refine ⟨⟨⟨bcInv_of_keepBC p2 hI (by decide)
        (by rw [hm_eq, Function.update_of_ne (by omega)])
        (by rw [hm_eq, Function.update_of_ne (by omega)])
        (by rw [hm_eq, Function.update_of_ne (by omega)])
        (fun z hz => by rw [hm_eq, Function.update_of_ne (by omega)]),
        ⟨by rw [hm_eq, Function.update_self], by rw [hm_eq, Function.update_of_ne (by omega)]; exact hE6.2.2⟩,
        by det_simp [p2, stScr, hs'],
        by det_simp [p2, stScr, hu1, hI.2.2.2.2.2.2.2.2.2.2 (q' + 1) (by omega), hseed_eq]⟩,
        by simp [BCCeil]; omega⟩, ?_⟩
      simp +decide only [stScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
        exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
        true_and, and_true, hI.2.2.1, hu1, execs_time, BCCeil]; omega
  have m7b1 : MonoPT (spec := spec) w M p (o + 14) 7
      (fun c => BCInv K c ∧ (c.data.mem (K.hp1 + 6) = q' + 2 ∧ c.data.mem (K.hp1 + 3) = 0) ∧
        c.data.regs xS = S' + 1 ∧ c.data.regs u2 = seedLen)
      (fun c c' => (BCInv K c' ∧ (c'.data.mem (K.hp1 + 6) = q' + 2 ∧ c'.data.mem (K.hp1 + 3) = 0) ∧
        c'.data.regs xS = S' + 1 ∧ c'.data.regs u2 = 9 * seedLen ∧ c'.data.regs u3 = 33) ∧
        BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ h7b1 rfl fun c _ ⟨hI, h63, hs', hu2⟩ _ =>
      ⟨⟨⟨bcInv_of_keepBC _ hI (by decide) rfl rfl rfl (fun _ _ => rfl),
        h63, by det_simp [constByte, hs'],
        by det_simp [constByte, hu2]; rw [Nat.mul_comm seedLen 9],
        by det_simp [constByte]⟩, by simp [BCCeil]; omega⟩,
       noMemSimpleAll_instrsTouchedBelow _ (by decide) c⟩
  have m7b2 : MonoPT (spec := spec) w M p (o + 21) 5
      (fun c => BCInv K c ∧ (c.data.mem (K.hp1 + 6) = q' + 2 ∧ c.data.mem (K.hp1 + 3) = 0) ∧
        c.data.regs xS = S' + 1 ∧ c.data.regs u2 = 9 * seedLen ∧ c.data.regs u3 = 33)
      (fun c c' => (BCInv K c' ∧ (c'.data.mem (K.hp1 + 6) = q' + 2 ∧ c'.data.mem (K.hp1 + 3) = 0) ∧
        c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S' + 1 + mkLen) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ h7b2 rfl fun c _ ⟨hI, h63, hs', hu2, hu3⟩ _ =>
      ⟨⟨⟨bcInv_of_keepBC _ hI (by decide) rfl rfl rfl (fun _ _ => rfl),
        h63, by det_simp [ldScr, hI.2.2.1, hI.2.2.2.2.2.2.2.1],
        by det_simp [ldScr, hs', hu2, hu3, hmk_len]⟩, by simp [BCCeil]; omega⟩,
       by simp +decide only [ldScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
            exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
            true_and, and_true, hI.2.2.1, execs_time, BCCeil]; omega⟩
  exact (MonoPT.seqM (MonoPT.seqM (MonoPT.seqM m7a1 m7a2) m7b1) m7b2).len_eq rfl

private theorem mkEmitLoop_mono {K : BCParam w} {o q S : Nat}
    (hb : BlockAt p o (mkEmitLoop o)) (mks : List MessageKeyGenerator) (tail : List Bool)
    (hmk : MkTableAt K.m1 q mks) (hq : q + 2 * mks.length ≤ K.hp1)
    (hsl : SliceAt w K.m1 K.a_g K.hp1 S (BitCodec.encode mks ++ tail)) :
    MonoPT (spec := spec) w M p o 334
      (fun c => BCInv K c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S ∧
        c.data.mem (K.hp1 + 6) = q ∧ c.data.mem (K.hp1 + 3) = 0 ∧
        c.data.regs u3 = (!mks.isEmpty).toNat ∧ c.data.regs u4 = 0)
      (fun c c' => (BCInv K c' ∧ c'.data.regs xA = K.a_g ∧
        c'.data.regs xS = S + (BitCodec.encode mks).length - 1 ∧
        c'.data.mem (K.hp1 + 6) = q + 2 * mks.length ∧ c'.data.mem (K.hp1 + 3) = 0) ∧
        BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
  have hw := K.hw; have hC := K.hC
  obtain ⟨hbr, hbB, hj⟩ := blockAt_rawWhile_parts (show BlockAt p o (.branch (.eq u3 u4) (o + 334) :: (mkEmitBody (o + 1) ++ [.jump o])) from hb)
    (lb := 332) (by simp) (by omega)
  let LInv (c : RAMCfg numRegs) : Prop :=
    ∃ mks' : List MessageKeyGenerator, ∃ q' S' : Nat,
      q' + 2 * mks'.length = q + 2 * mks.length ∧
      S' + (BitCodec.encode mks').length = S + (BitCodec.encode mks).length ∧
      MkTableAt K.m1 q' mks' ∧ SliceAt w K.m1 K.a_g K.hp1 S' (BitCodec.encode mks' ++ tail) ∧
      BCInv K c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S' ∧
      c.data.mem (K.hp1 + 6) = q' ∧ c.data.mem (K.hp1 + 3) = 0 ∧
      c.data.regs u3 = (!mks'.isEmpty).toNat ∧ c.data.regs u4 = 0
  have hW := MonoPT.whileLoopLe (Inv := LInv) (.eq u3 u4) hbr hj
    (fun c pc' ⟨mks', q', S', hq', hS', hmk', hsl', hI, h⟩ =>
      ⟨mks', q', S', hq', hS', hmk', hsl', bcInv_goto c pc' hI, h⟩) bcCeil_goto
    (by
      intro T c c' hpc ⟨⟨mks', q', S', hq', hS', hmk', hsl', hI, hA, hs, hs6, hs3, hu3, hu4⟩, hcnd⟩ hc'
      rcases mks' with _ | ⟨mk, rest⟩
      · simp [condHolds, hu3, hu4] at hcnd
      obtain ⟨hq_lt, hseed_eq, hmk_rest⟩ := hmk'; simp only [List.length_cons] at hq'
      rw [encode_list_cons, List.append_assoc, List.append_assoc] at hsl'
      have hsl_mk : SliceAt w K.m1 K.a_g K.hp1 (S' + 1) (BitCodec.encode mk ++ (BitCodec.encode rest ++ tail)) := by
        simpa [List.append_assoc] using hsl'.right
      have hmk_enc := encode_messageKey_eq mk
      have hmk_len : (BitCodec.encode mk).length = 9 * mk.seed.length + 33 := by
        rw [hmk_enc]; simp [fl_length]
      have hsl_rest : SliceAt w K.m1 K.a_g K.hp1 (S' + 1 + (BitCodec.encode mk).length) (BitCodec.encode rest ++ tail) :=
        hsl_mk.right
      have ha_end : K.a_g + (S' + 1 + 9 * mk.seed.length + 1) / w + 1 < K.hp1 + K.C0 := by
        have hlt := hsl_mk.2.1 (S' + 1 + 9 * mk.seed.length + 1) (by rw [List.length_append, hmk_len]; omega)
        omega
      have ha_seed : K.a_g + (S' + 1) / w + 20 < K.hp1 + K.C0 := by
        have hlt := hsl_mk.2.1 (S' + 1) (by rw [List.length_append, hmk_len]; omega)
        omega
      obtain ⟨r_b, hsl_rb⟩ := SliceAt.of_list hsl_rest
      -- Split mkEmitBody (332) into 7 blocks
      obtain ⟨hm1, hmr1⟩ := blockAt_split_wp 9 (show BlockAt p (o + 1)
        (([.const u5 1, .bin .add xS xS u5] ++ (stScr 2 xS ++ (ldScr 6 u1 ++ [.load xA u1]))) ++
         (emitCLenHdr 0x22#8 _ ++ ((ldScr 6 u1 ++ [.const u5 1, .bin .add u1 u1 u5, .load u2 u1,
            .const u4 9, .bin .mul u2 u2 u4, .bin .add u2 u2 u5, .bin .add xS xS u2] ++
            (ldScr 1 xA ++ (rdKCode 4 8 ++ [.copy xA u3]))) ++
          (emitCU32C 0x08#8 _ ++ ((ldScr 6 u1 ++ [.const u5 1, .bin .add u1 u1 u5, .load xA u1, .const u1 0]) ++
           (iteCode (.eq xA u1) (mkSeedArm _) [] _ ++
            (ldScr 2 xS ++ ldScr 6 u1 ++ [.const u5 1, .bin .add u2 u1 u5, .load u2 u2, .const u5 2,
              .bin .add u1 u1 u5] ++ stScr 6 u1 ++ [.const u4 9, .bin .mul u2 u2 u4] ++ constByte u3 33#8 ++
              [.bin .add u2 u2 u3, .bin .add xS xS u2] ++ ldScr 1 xA ++ rdBitCode))))))) by
        simpa [mkEmitBody, List.append_assoc] using hbB) rfl
      obtain ⟨hm2, hmr2⟩ := blockAt_split_wp 62 hmr1 (by simp)
      obtain ⟨hm3, hmr3⟩ := blockAt_split_wp 41 hmr2 rfl
      obtain ⟨hm4, hmr4⟩ := blockAt_split_wp 56 hmr3 (by simp)
      obtain ⟨hm5, hmr5⟩ := blockAt_split_wp 7 hmr4 rfl
      obtain ⟨hm6, hmr6⟩ := blockAt_split_wp 122 hmr5 (by simp)
      obtain ⟨hm7, hm8⟩ := blockAt_split_wp 26 hmr6 rfl
      have hKE6 : BCKeep K.hp1 keepNone (MkEmitE6 K.hp1 q' S') :=
        ⟨fun _ _ h => h, fun _ _ ⟨a, b, d⟩ _ hm1 _ _ =>
          ⟨(hm1 2 (by omega) (by omega)).trans a, (hm1 6 (by omega) (by omega)).trans b,
           (hm1 3 (by omega) (by omega)).trans d⟩⟩
      have hKE6S : BCKeep K.hp1 keepS (fun c => MkEmitE6 K.hp1 q' S' c ∧ c.data.regs xS = S' + 1) :=
        ⟨fun _ _ h => h, fun c c' ⟨h6, hs'⟩ ht hm1 hm2 hr =>
          ⟨hKE6.upd c c' h6 ht hm1 hm2 (fun _ h => by simp [keepNone] at h), (hr xS (by decide)).trans hs'⟩⟩
      have s1 := mkEmit_s1_mono (spec := spec) (M := M) (K := K) (q' := q') (S' := S') hm1 (by omega)
      have s3 := mkEmit_s3_mono (spec := spec) (M := M) (K := K) (q' := q') (S' := S') hm3 (by omega) hseed_eq ha_end
      have s5 := mkEmit_s5_mono (spec := spec) (M := M) (K := K) (q' := q') (S' := S') hm5 (by omega)
      have s6 := mkEmit_s6_mono (spec := spec) (M := M) (K := K) (q' := q') (S' := S') hm6 (by omega) ha_seed
      have s7 := mkEmit_s7_mono (spec := spec) (M := M) (K := K) (q' := q') (S' := S') hm7 (by omega) hseed_eq hmk_len
      have s17 := MonoPT.seqM (MonoPT.seqM (MonoPT.seqM s1
        (bc_dc0_noS (len := 62) (emitCLenHdr 0x22#8 0) (by simpa [shiftCode_emitCLenHdr] using hm2) (by simp) chk_lenHdr22 hKE6S))
        (MonoPT.seqM s3 ((bc_dc0_noS (len := 56) (emitCU32C 0x08#8 0) (by simpa [shiftCode_emitCU32C] using hm4) (by simp) chk_u32c08 hKE6).seq (s5.seq s6 (by omega)) (by omega)))) s7
      have s8 := bc_rdBit_slice (spec := spec) (M := M) hm8 hsl_rb (K := K)
        (Extra := fun c => c.data.mem (K.hp1 + 6) = q' + 2 ∧ c.data.mem (K.hp1 + 3) = 0)
        ⟨fun _ _ h => h, fun c c' ⟨a, b⟩ _ hm1 _ _ =>
          ⟨(hm1 6 (by omega) (by omega)).trans a, (hm1 3 (by omega) (by omega)).trans b⟩⟩
      have sAll := (MonoPT.seqM s17 s8).len_eq (len' := 332) rfl
      obtain ⟨hpc', ⟨⟨hI', ⟨hs6'', hs3''⟩, hA', hs'', hu3'', hu4''⟩, hB'⟩, ht'⟩ :=
        sAll T c c' hpc ⟨hI, hs, hs6, hs3⟩ hc'
      exact ⟨hpc', ⟨⟨rest, q' + 2, S' + 1 + (BitCodec.encode mk).length, by omega,
        by rw [encode_list_cons] at hS'; simp only [List.length_append, List.length_singleton] at hS'; omega,
        hmk_rest, hsl_rest, hI', hA', hs'', hs6'', hs3'', hu3'', hu4''⟩, hB'⟩, ht'⟩)
  exact hW.mono (fun _ _ ⟨hI, hA, hs, hs6, hs3, hu3, hu4⟩ => ⟨mks, q, S, rfl, rfl, hmk, hsl, hI, hA, hs, hs6, hs3, hu3, hu4⟩)
    (fun _ _ _ _ _ ⟨⟨mks', q', S', hq', hS', _, _, hI', hA', hs', hs6', hs3', hu3', hu4'⟩, hB', hcnd'⟩ => by
      rcases mks' with _ | ⟨_, _⟩
      · simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, encode_list_nil, List.length_singleton] at hq' hS'
        exact ⟨⟨hI', hA', by omega, by omega, hs3'⟩, hB'⟩
      · simp [condHolds, hu3', hu4'] at hcnd')
    (fun _ _ _ _ _ _ => le_rfl)



private theorem chk_B0 : dcCheck (specBC false false false false false keepS) (segB0Code 0) = true := by decide

private theorem segB0_mono {K : BCParam w} {o : Nat} {Extra : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (segB0Code o)) (hK : BCKeep K.hp1 keepS Extra) :
    MonoInv (spec := spec) w M p o 68 (fun c => BCInv K c ∧ Extra c) (BCCeil K) :=
  bc_dc0_noS (segB0Code 0) (by simpa [segB0Code, shiftCode_append, shiftCode_emitCLenHdr,
    shiftCode_ldScr, Nat.add_zero] using hb) (by simp) chk_B0 hK

private def codeB1a : List (RAMInstr numRegs) :=
  emitReadU32FldCode 0x08#8 0 ++ [.const u1 0] ++ stScr 3 u1 ++ [.const u4 3]
set_option maxRecDepth 2048 in
private theorem chk_B1a : dcCheck (specBC true true false true false keepNone allow03 true true)
    codeB1a (fun _ => true) = true := by decide
set_option maxRecDepth 2048 in
private theorem chk_B1b : dcCheck (specBC false true false true false keepNone)
    (ldScr 1 xA ++ emitReadU32FldCode 0x28#8 3) = true := by decide
private theorem chk_pack2 : dcCheck (specBC false false false false false keepS) (emitCPack [0x22#8, 0x20#8] 0) = true := by decide
private theorem chk_pack3a : dcCheck (specBC false false false false false keepS) (emitCPack [0x1a#8, 0x21#8, 0x05#8] 0) = true := by decide
private theorem chk_pack3b : dcCheck (specBC false false false false false keepS) (emitCPack [0x12#8, 0x21#8, 0x05#8] 0) = true := by decide
private theorem chk_ldRaw32 : dcCheck (specBC false true false true false keepNone allow0 true true)
    (ldScr 1 xA ++ emitCRaw32 3) = true := by decide

private theorem segB1_mono {K : BCParam w} {o : Nat} (hb : BlockAt p o (segB1Code o)) :
    MonoPT (spec := spec) w M p o 472
      (fun c => BCInv K c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS ≤ 1 + 32 * (c.time - K.t0))
      (fun _ _ => True) (BCCeil K) := by
  have hS0 : K.a_g + 1 / w + 20 < K.hp1 + K.C0 := by
    have := K.ha; have := K.h01; have := K.hC; have := K.hw; rw [Nat.div_eq_of_lt (by omega)]; omega
  let B1Inv (c : RAMCfg numRegs) : Prop :=
    BCInv K c ∧ c.data.regs xA ≤ K.a_g ∧ c.data.regs xS ≤ 1 + 32 * (c.time - K.t0)
  have hB1Gt : ∀ c pc', B1Inv c → B1Inv (goto c pc') :=
    fun c pc' ⟨hI, hA, hS⟩ => ⟨bcInv_goto c pc' hI, hA, by simp [goto]; omega⟩
  have hKS : BCKeep K.hp1 keepS (fun c => c.data.regs xS ≤ 1 + 32 * (c.time - K.t0)) :=
    ⟨fun c pc' h => by simp [goto]; omega,
     fun c c' h ht _ _ hr => by rw [hr xS (by decide)]; omega⟩
  obtain ⟨h1, hr1⟩ := blockAt_split_wp 97 (show BlockAt p o
    ((emitReadU32FldCode 0x08#8 o ++ [.const u1 0] ++ stScr 3 u1 ++ [.const u4 3]) ++
     (b1KeyStepLoop (o + 97) ++ (ldScr 1 xA ++ emitReadU32FldCode 0x28#8 (o + 380)))) by
    simpa [segB1Code, List.append_assoc] using hb) (by simp)
  obtain ⟨h2, h3⟩ := blockAt_split_wp 280 hr1 (by simp)
  have h1' : BlockAt p o (shiftCode o codeB1a) := by
    simpa [codeB1a, shiftCode_append, shiftCode_emitReadU32Fld, shiftCode_stScr, shiftCode_cons,
      shiftCode_nil, shiftInstr, Nat.add_zero] using h1
  have hlen1 : codeB1a.length = 97 := by simp [codeB1a]
  have s1 : MonoPT (spec := spec) w M p o 97
      (fun c => BCInv K c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS ≤ 1 + 32 * (c.time - K.t0))
      (fun c c' => B1Inv c' ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    (bc_dcCheck (spec := spec) (M := M) (K := K) (o := o) (len := 97) (aMax := K.a_g) (S0 := 1)
      (xA_a := true) (xS_s := true) (s2_save := false) (s1_a := true) (s45_a := false)
      (outA := true) (outS := true) (rk := keepNone) (allowF := allow03) (keepXA := fun _ => true) (Extra := fun _ => True)
      codeB1a h1' hlen1 chk_B1a hS0 (fun _ => le_rfl) (fun h => by cases h) ⟨rfl, rfl, rfl⟩ (fun _ _ _ _ _ _ _ => trivial)).mono
      (fun _ _ ⟨hI, hA, hS⟩ => ⟨hI, trivial, (fun _ => by omega), (fun _ => hS), (fun h => by cases h)⟩)
      (fun _ _ _ _ _ ⟨⟨hI', _, hA', hS'⟩, hB⟩ => ⟨⟨hI', hA' rfl, hS' rfl⟩, hB⟩) (fun _ _ _ _ _ _ => le_rfl)
  have s2 : MonoInv (spec := spec) w M p (o + 97) 280 B1Inv (BCCeil K) := by
    refine MonoInv.rawWhileLe h2 (lb := 278) (by simp) (by omega) hB1Gt bcCeil_goto fun hbB => ?_
    obtain ⟨hb1, hbr1⟩ := blockAt_split_wp 4 (show BlockAt p _ ((ldScr 3 u1 ++ [.const u4 0]) ++
      (iteCode (.eq u1 u4) (ldScr 3 u1 ++ [.const u4 1] ++
        iteCode (.eq u1 u4) (emitCPack [0x22#8, 0x20#8] _ ++ [.const u3 1])
          (rdBitCode ++ [.const u5 1, .bin .add xS xS u5] ++
            iteCode (.eq u3 u4) (emitCPack [0x1a#8, 0x21#8, 0x05#8] _ ++ [.const u3 1]) [.const u3 0] _) _)
        (emitCPack [0x12#8, 0x21#8, 0x05#8] _ ++ [.const u3 1]) _ ++
       ([.const u4 0] ++ (iteCode (.eq u3 u4) (ldScr 1 xA ++ emitCRaw32 _) [] _ ++
        (ldScr 3 u1 ++ [.const u4 1, .bin .add u1 u1 u4] ++ stScr 3 u1 ++ [.const u4 3]))))) by
      simpa [b1KeyStepBody, List.append_assoc] using hbB) rfl
    obtain ⟨hb2, hbr2⟩ := blockAt_split_wp 194 hbr1 (by simp)
    obtain ⟨hb3, hbr3⟩ := blockAt_split_wp 1 hbr2 rfl
    obtain ⟨hb4, hb5⟩ := blockAt_split_wp 70 hbr3 (by simp)
    let Mid (c : RAMCfg numRegs) : Prop :=
      BCInv K c ∧ c.data.regs xS ≤ 1 + 32 * (c.time - K.t0) ∧ (c.data.regs u3 = 0 → c.data.regs xA ≤ K.a_g)
    have hMidGt : ∀ c pc', Mid c → Mid (goto c pc') :=
      fun c pc' ⟨hI, hS, hA⟩ => ⟨bcInv_goto c pc' hI, by simp [goto]; omega, hA⟩
    have m1 : MonoInv (spec := spec) w M p _ 4 B1Inv (BCCeil K) :=
      MonoInv.simple _ hb1 rfl rfl fun c _ ⟨hI, hA, hS⟩ _ =>
        ⟨⟨bcInv_upd hI (by rw [execs_time]; omega) (by det_simp [ldScr]) (by det_simp [ldScr]) (by det_simp [ldScr])
          (by det_simp [ldScr]) (by det_simp [ldScr]) (by det_simp [ldScr]) rfl rfl rfl (fun _ _ => rfl),
          by det_simp [ldScr, hA], by det_simp [ldScr]; omega⟩, by simp [BCCeil]; omega,
         by have := K.hC; simp +decide only [ldScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
              exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false, true_and, and_true, hI.2.2.1, execs_time, BCCeil]; omega⟩
    have mkPackC1 : ∀ {oP lenP : Nat} (bs : List (BitVec 8)) (hbP : BlockAt p oP (emitCPack bs oP ++ [.const u3 1]))
        (hlen : (emitCPack bs 0).length = lenP)
        (hnm : Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroDualCfg.isNoJump (loadPackBytes bs) = true)
        (hchk : dcCheck (specBC false false false false false keepS) (emitCPack bs 0) = true),
        MonoPT (spec := spec) w M p oP (lenP + 1) B1Inv (fun c c' => Mid c' ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
      fun {oP lenP} bs hbP hlen hnm hchk => by
        obtain ⟨hp1, hp2⟩ := blockAt_split_wp lenP hbP (by
          have hs := shiftCode_emitCPack bs oP 0 hnm; simp only [Nat.add_zero] at hs
          rw [← hs, shiftCode_length]; exact hlen)
        have mp2 : MonoPT (spec := spec) w M p _ 1 (fun c => BCInv K c ∧ c.data.regs xS ≤ 1 + 32 * (c.time - K.t0))
            (fun c c' => Mid c' ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
          MonoPT.simple _ hp2 rfl fun c _ ⟨hI, hS⟩ _ =>
            ⟨⟨⟨bcInv_upd hI (by rw [execs_time]; omega) (by det_simp []) (by det_simp []) (by det_simp [])
              (by det_simp []) (by det_simp []) (by det_simp []) rfl rfl rfl (fun _ _ => rfl),
              by det_simp []; omega, fun h => by simp +decide [exec, set_regs] at h⟩, by simp [BCCeil]; omega⟩,
             noMemSimpleAll_instrsTouchedBelow _ (by decide) c⟩
        exact (MonoPT.seqM (bc_emitCPack_cert bs hp1 hlen hnm hchk hKS) mp2).mono
          (fun _ _ ⟨hI, _, hS⟩ => ⟨hI, hS⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl)
    have m2 : MonoPT (spec := spec) w M p (o + 97 + 1 + 4) 194 B1Inv (fun c c' => Mid c' ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
      obtain ⟨hbr, hbE, hj, hbT⟩ := Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.blockAt_iteCode_parts hb2
      refine (MonoPT.iteLe (.eq u1 u4) hbr hj hB1Gt
        (fun c c' pc₁ pc₂ ⟨hM, hB⟩ => ⟨hMidGt c' pc₂ hM, le_trans (bcCeil_goto c pc₁) (le_trans hB (bcCeil_goto c' pc₂))⟩)
        (fun c c' pc₁ ⟨hM, hB⟩ => ⟨hM, le_trans (bcCeil_goto c pc₁) hB⟩) bcCeil_goto ?_ ?_).len_eq (by simp)
      · obtain ⟨he1, he2⟩ := blockAt_split_wp 4 (show BlockAt p _ ((ldScr 3 u1 ++ [.const u4 1]) ++ iteCode (.eq u1 u4) _ _ _) by
          simpa [List.append_assoc] using hbE) rfl
        have me1 : MonoInv (spec := spec) w M p _ 4 B1Inv (BCCeil K) :=
          MonoInv.simple _ he1 rfl rfl fun c _ ⟨hI, hA, hS⟩ _ =>
            ⟨⟨bcInv_upd hI (by rw [execs_time]; omega) (by det_simp [ldScr]) (by det_simp [ldScr]) (by det_simp [ldScr])
              (by det_simp [ldScr]) (by det_simp [ldScr]) (by det_simp [ldScr]) rfl rfl rfl (fun _ _ => rfl),
              by det_simp [ldScr, hA], by det_simp [ldScr]; omega⟩, by simp [BCCeil]; omega,
             by have := K.hC; simp +decide only [ldScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
                  exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false, true_and, and_true, hI.2.2.1, execs_time, BCCeil]; omega⟩
        obtain ⟨hbr', hbE', hj', hbT'⟩ := Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.blockAt_iteCode_parts he2
        have me2 : MonoPT (spec := spec) w M p (o + 97 + 1 + 4 + 1 + 4) 128 B1Inv (fun c c' => Mid c' ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
          refine (MonoPT.iteLe (.eq u1 u4) hbr' hj' hB1Gt
            (fun c c' pc₁ pc₂ ⟨hM, hB⟩ => ⟨hMidGt c' pc₂ hM, le_trans (bcCeil_goto c pc₁) (le_trans hB (bcCeil_goto c' pc₂))⟩)
            (fun c c' pc₁ ⟨hM, hB⟩ => ⟨hM, le_trans (bcCeil_goto c pc₁) hB⟩) bcCeil_goto ?_ ?_).len_eq (by simp)
          · exact (mkPackC1 [0x22#8, 0x20#8] hbE' (by simp) (by decide) chk_pack2).mono
              (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl)
          · obtain ⟨ht1, ht2⟩ := blockAt_split_wp 11 (show BlockAt p _ ((rdBitCode ++ [.const u5 1, .bin .add xS xS u5]) ++ iteCode (.eq u3 u4) _ _ _) by
              simpa [List.append_assoc] using hbT') rfl
            have mt1 : MonoInv (spec := spec) w M p _ 11 B1Inv (BCCeil K) :=
              MonoInv.simple _ ht1 rfl rfl fun c _ ⟨hI, hA, hS⟩ _ => by
                have hw := K.hw; have hC := K.hC
                obtain ⟨hmR, _, _, hkR, _, htR⟩ := rdBit_exec_facts (BCCeil K (execs (rdBitCode ++ [.const u5 1, .bin .add xS xS u5]) c)) c (by
                  simp only [BCCeil, execs_time, hI.2.2.2.1]
                  have := Nat.div_le_div_right (c := w) hS
                  have := add_div_le_add_div_succ (a := 1) (b := 32 * (c.time - K.t0)) (c := w) (by omega)
                  have := Nat.div_le_div_left hw (by omega : 0 < 64) (a := 32 * (c.time - K.t0)); omega)
                have hmf : (execs (rdBitCode ++ [.const u5 1, .bin .add xS xS u5]) c).data.mem = c.data.mem := by
                  rw [execs_append]; det_simp [hmR]
                refine ⟨⟨bcInv_upd hI (by rw [execs_time]; omega)
                  (by rw [execs_append]; det_simp [hkR regFp (by decide)]) (by rw [execs_append]; det_simp [hkR regHp (by decide)])
                  (by rw [execs_append]; det_simp [hkR xW (by decide)]) (by rw [execs_append]; det_simp [hkR xMask (by decide)])
                  (by rw [execs_append]; det_simp [hkR xD (by decide)]) (by rw [execs_append]; det_simp [hkR xP (by decide)])
                  (by rw [hmf]) (by rw [hmf]) (by rw [hmf]) (fun _ _ => by rw [hmf]),
                  by rw [execs_append]; det_simp [hkR xA (by decide)]; exact hA,
                  by have hlen11 : (rdBitCode ++ [RAMInstr.const u5 1, RAMInstr.bin RAMBinOp.add xS xS u5]).length = 11 := rfl
                     rw [execs_time, execs_append, hlen11]; det_simp [hkR xS (by decide)]; omega⟩, by simp [BCCeil]; omega, ?_⟩
                rw [instrsTouchedBelow_append]; exact ⟨htR, noMemSimpleAll_instrsTouchedBelow _ (by decide) _⟩
            obtain ⟨hbr2, hbE2, hj2, hbT2⟩ := Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.blockAt_iteCode_parts ht2
            have mt2 : MonoPT (spec := spec) w M p _ 63 B1Inv (fun c c' => Mid c' ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
              (MonoPT.iteLe (.eq u3 u4) hbr2 hj2 hB1Gt
                (fun c c' pc₁ pc₂ ⟨hM, hB⟩ => ⟨hMidGt c' pc₂ hM, le_trans (bcCeil_goto c pc₁) (le_trans hB (bcCeil_goto c' pc₂))⟩)
                (fun c c' pc₁ ⟨hM, hB⟩ => ⟨hM, le_trans (bcCeil_goto c pc₁) hB⟩) bcCeil_goto
                ((mkPackC1 [0x1a#8, 0x21#8, 0x05#8] hbE2 (by simp) (by decide) chk_pack3a).mono
                  (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))
                (MonoPT.simple _ hbT2 rfl fun c _ ⟨⟨hI, hA, hS⟩, _⟩ _ =>
                  ⟨⟨⟨bcInv_upd hI (by rw [execs_time]; omega) (by det_simp []) (by det_simp []) (by det_simp [])
                    (by det_simp []) (by det_simp []) (by det_simp []) rfl rfl rfl (fun _ _ => rfl),
                    by det_simp []; omega, fun _ => by det_simp []; exact hA⟩, by simp [BCCeil]; omega⟩,
                   noMemSimpleAll_instrsTouchedBelow _ (by decide) c⟩)).len_eq (by simp)
            exact ((MonoPT.seqM mt1 mt2).mono (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl)).len_eq rfl
        exact ((MonoPT.seqM me1 me2).mono (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl)).len_eq rfl
      · exact (mkPackC1 [0x12#8, 0x21#8, 0x05#8] hbT (by simp) (by decide) chk_pack3b).mono
          (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl)
    have m3 : MonoPT (spec := spec) w M p _ 1 Mid (fun c c' => (Mid c' ∧ c'.data.regs u4 = 0) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
      MonoPT.simple _ hb3 rfl fun c _ ⟨hI, hS, hA⟩ _ =>
        ⟨⟨⟨⟨bcInv_upd hI (by rw [execs_time]; omega) (by det_simp []) (by det_simp []) (by det_simp [])
          (by det_simp []) (by det_simp []) (by det_simp []) rfl rfl rfl (fun _ _ => rfl),
          by det_simp []; omega, fun hu => by
            simp +decide only [execs_cons, execs_nil, exec, set_regs, Function.update_apply, ite_false] at hu
            det_simp []; exact hA hu⟩, by det_simp []⟩,
          by simp [BCCeil]; omega⟩, noMemSimpleAll_instrsTouchedBelow _ (by decide) c⟩
    have m4 : MonoPT (spec := spec) w M p (o + 97 + 1 + 4 + 194 + 1) 70 (fun c => Mid c ∧ c.data.regs u4 = 0)
        (fun c c' => B1Inv c' ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
      obtain ⟨hbr, hbE, hj, hbT⟩ := Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.blockAt_iteCode_parts hb4
      have mE : MonoPT (spec := spec) w M p (o + 97 + 1 + 4 + 194 + 1 + 1) (ldScr 1 xA ++ emitCRaw32 (o + 97 + 1 + 203)).length
          (fun c => (Mid c ∧ c.data.regs u4 = 0) ∧ condHolds c (.eq u3 u4) = false)
          (fun c c' => B1Inv c' ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
        (bc_dc0 (aMax := K.a_g) (S0 := 1) (keepXA := fun _ => true) (len := (ldScr 1 xA ++ emitCRaw32 (o + 97 + 1 + 203)).length)
          (ldScr 1 xA ++ emitCRaw32 3)
          (by simpa [shiftCode_append, shiftCode_emitCRaw32, shiftCode_ldScr, Nat.add_assoc] using hbE)
          (by simp) chk_ldRaw32 hS0 (fun _ => le_rfl) (fun h => by cases h) (bcKeep_true K.hp1 keepNone)).mono
          (fun _ _ ⟨⟨⟨hI, hS, _⟩, _⟩, _⟩ => ⟨hI, trivial, (fun h => by cases h), (fun _ => hS), (fun h => by cases h)⟩)
          (fun _ _ _ _ _ ⟨⟨hI', _, hA', hS'⟩, hB⟩ => ⟨⟨hI', hA' rfl, hS' rfl⟩, hB⟩) (fun _ _ _ _ _ _ => le_rfl)
      refine (MonoPT.iteLe (.eq u3 u4) hbr hj
        (fun c pc' ⟨hM, h4⟩ => ⟨hMidGt c pc' hM, h4⟩)
        (fun c c' pc₁ pc₂ ⟨h1', hB⟩ => ⟨hB1Gt c' pc₂ h1', le_trans (bcCeil_goto c pc₁) (le_trans hB (bcCeil_goto c' pc₂))⟩)
        (fun c c' pc₁ ⟨hP, hB⟩ => ⟨hP, le_trans (bcCeil_goto c pc₁) hB⟩) bcCeil_goto mE
        (MonoPT.simple _ hbT rfl fun c _ ⟨⟨⟨hI, hS, hA⟩, hu4⟩, hcnd⟩ _ =>
          ⟨⟨⟨hI, hA (by simp [condHolds, hu4] at hcnd; exact hcnd), hS⟩, le_rfl⟩, trivial⟩)).len_eq (by simp)
    have m5 : MonoInv (spec := spec) w M p _ 9 B1Inv (BCCeil K) :=
      MonoInv.simple _ hb5 rfl rfl fun c _ ⟨hI, hA, hS⟩ _ => by
        let c5 : List (RAMInstr numRegs) := ldScr 3 u1 ++ [.const u4 1, .bin .add u1 u1 u4] ++ stScr 3 u1 ++ [.const u4 3]
        have hm_eq : (execs c5 c).data.mem = Function.update c.data.mem (K.hp1 + 3) (c.data.mem (K.hp1 + 3) + 1) := by
          det_simp [c5, ldScr, stScr, hI.2.2.1]
        refine ⟨⟨bcInv_upd hI (by rw [execs_time]; omega) (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr])
          (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr])
          (by rw [hm_eq, Function.update_of_ne (by omega)]) (by rw [hm_eq, Function.update_of_ne (by omega)])
          (by rw [hm_eq, Function.update_of_ne (by omega)]) (fun z hz => by rw [hm_eq, Function.update_of_ne (by omega)]),
          by det_simp [ldScr, stScr]; exact hA, by det_simp [ldScr, stScr]; omega⟩, by simp [BCCeil]; omega, ?_⟩
        have := K.hC
        simp +decide only [ldScr, stScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
          exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
          true_and, and_true, hI.2.2.1, execs_time, BCCeil]; omega
    exact (MonoPT.seqM (MonoPT.seqM (MonoPT.seqM (MonoPT.seqM m1 m2) m3) m4) m5).len_eq rfl
  have s3 : MonoPT (spec := spec) w M p (o + 377) 95 B1Inv (fun c c' => BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    (bc_dc0 (aMax := K.a_g) (S0 := 1) (keepXA := fun _ => true) (ldScr 1 xA ++ emitReadU32FldCode 0x28#8 3)
      (by simpa [shiftCode_append, shiftCode_emitReadU32Fld, shiftCode_ldScr, Nat.add_assoc] using h3)
      (by simp) chk_B1b hS0 (fun _ => le_rfl) (fun h => by cases h) (bcKeep_true K.hp1 keepNone)).mono
      (fun _ _ ⟨hI, _, hS⟩ => ⟨hI, trivial, (fun h => by cases h), (fun _ => hS), (fun h => by cases h)⟩)
      (fun _ _ _ _ _ h => h.2) (fun _ _ _ _ _ _ => le_rfl)
  exact (MonoPT.seqM_true (MonoPT.seqM s1 s2) s3).len_eq rfl

private def SegB23Inv (K : BCParam w) (tail : List Bool) (c : RAMCfg numRegs) : Prop :=
  ∃ (isSc : Bool) (scOpt' : Option SenderChain) (rcs' : List ReceiverChain) (q' S' : Nat),
    (isSc = true → scOpt' ≠ none) ∧ (isSc = false → scOpt' = none) ∧
    q' + tblSize rcs' ≤ K.hp1 ∧
    RcTableAt K.m1 q' (S' + (match scOpt' with | none => 0 | some sc => (BitCodec.encode sc).length)) rcs' ∧
    SliceAt w K.m1 K.a_g K.hp1 S'
      ((match scOpt' with | none => [] | some sc => BitCodec.encode sc) ++ (BitCodec.encode rcs' ++ tail)) ∧
    BCInv K c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S' ∧
    c.data.mem (K.hp1 + 6) = q' ∧ c.data.mem (K.hp1 + 3) = isSc.toNat ∧
    c.data.regs u3 = (if isSc then 1 else (!rcs'.isEmpty).toNat) ∧ c.data.regs u4 = 0

private theorem segB23Inv_goto {K : BCParam w} {tail : List Bool} (c : RAMCfg numRegs) (pc' : Nat)
    (h : SegB23Inv K tail c) : SegB23Inv K tail (goto c pc') :=
  let ⟨isSc, scOpt', rcs', q', S', h1, h2, h3, h4, h5, hI, hr⟩ := h
  ⟨isSc, scOpt', rcs', q', S', h1, h2, h3, h4, h5, bcInv_goto c pc' hI, hr⟩

private theorem peekScIdx_mono {K : BCParam w} {o q' S' : Nat}
    (hs1 : BlockAt p o peekScIdxCode)
    (hS768 : K.a_g + (S' + 768) / w + 1 < K.hp1 + K.C0) :
    MonoPT (spec := spec) w M p o 37
      (fun c => BCInv K c ∧ (c.data.mem (K.hp1 + 6) = q' ∧ c.data.mem (K.hp1 + 3) = 1) ∧
        c.data.regs xA = K.a_g ∧ c.data.regs xS = S')
      (fun c c' => (BCInv K c' ∧ (c'.data.mem (K.hp1 + 6) = q' ∧ c'.data.mem (K.hp1 + 3) = 1) ∧
        c'.data.regs xS = S') ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
  have hw := K.hw; have hC := K.hC
  obtain ⟨h1, hr1⟩ := blockAt_split_wp 5 (show BlockAt p o
      (([.copy xE xS] ++ const256 u5) ++
        ([.const u2 3, .bin .mul u5 u5 u2, .bin .add xS xS u5] ++
          (rdKCode 4 8 ++ [.copy xS xE, .copy xA u3]))) by
    simpa [peekScIdxCode, List.append_assoc] using hs1) rfl
  obtain ⟨h2, hr2⟩ := blockAt_split_wp 3 hr1 rfl
  obtain ⟨h3, h4⟩ := blockAt_split_wp 27 hr2 rfl
  have m1 : MonoPT (spec := spec) w M p o 5
      (fun c => BCInv K c ∧ (c.data.mem (K.hp1 + 6) = q' ∧ c.data.mem (K.hp1 + 3) = 1) ∧
        c.data.regs xA = K.a_g ∧ c.data.regs xS = S')
      (fun c c' => (BCInv K c' ∧ (c'.data.mem (K.hp1 + 6) = q' ∧ c'.data.mem (K.hp1 + 3) = 1) ∧
        c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S' ∧ c'.data.regs xE = S' ∧ c'.data.regs u5 = 256) ∧
        BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ h1 rfl fun c _ ⟨hI, hE, hA, hS⟩ _ =>
      ⟨⟨⟨bcInv_of_keepBC _ hI (by decide) rfl rfl rfl (fun _ _ => rfl),
         hE, by det_simp [const256, hA], by det_simp [const256, hS],
         by det_simp [const256, hS], by det_simp [const256]⟩,
        by simp [BCCeil]; omega⟩,
       noMemSimpleAll_instrsTouchedBelow _ (by decide) c⟩
  have m2 : MonoPT (spec := spec) w M p (o + 5) 3
      (fun c => BCInv K c ∧ (c.data.mem (K.hp1 + 6) = q' ∧ c.data.mem (K.hp1 + 3) = 1) ∧
        c.data.regs xA = K.a_g ∧ c.data.regs xS = S' ∧ c.data.regs xE = S' ∧ c.data.regs u5 = 256)
      (fun c c' => (BCInv K c' ∧ (c'.data.mem (K.hp1 + 6) = q' ∧ c'.data.mem (K.hp1 + 3) = 1) ∧
        c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S' + 768 ∧ c'.data.regs xE = S') ∧
        BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ h2 rfl fun c _ ⟨hI, hE, hA, hS, hEx, h5⟩ _ =>
      ⟨⟨⟨bcInv_of_keepBC _ hI (by decide) rfl rfl rfl (fun _ _ => rfl),
         hE, by det_simp [hA], by det_simp [hS, h5], by det_simp [hEx]⟩,
        by simp [BCCeil]; omega⟩,
       noMemSimpleAll_instrsTouchedBelow _ (by decide) c⟩
  have m3 : MonoPT (spec := spec) w M p (o + 5 + 3) 27
      (fun c => BCInv K c ∧ (c.data.mem (K.hp1 + 6) = q' ∧ c.data.mem (K.hp1 + 3) = 1) ∧
        c.data.regs xA = K.a_g ∧ c.data.regs xS = S' + 768 ∧ c.data.regs xE = S')
      (fun c c' => (BCInv K c' ∧ (c'.data.mem (K.hp1 + 6) = q' ∧ c'.data.mem (K.hp1 + 3) = 1) ∧
        c'.data.regs xE = S') ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ h3 (by decide) fun c _ ⟨hI, hE, hA, hS, hEx⟩ _ => by
      obtain ⟨hmR, hkR, htR⟩ := rdK_exec_facts 4 8 (BCCeil K (execs (rdKCode 4 8) c)) c (by
        simp only [BCCeil, execs_time, hA, hS, hI.2.2.2.1]; omega)
      exact ⟨⟨⟨bcInv_upd hI (by rw [execs_time]; omega)
          (hkR regFp (by decide)) (hkR regHp (by decide)) (hkR xW (by decide))
          (hkR xMask (by decide)) (hkR xD (by decide)) (hkR xP (by decide))
          (by rw [hmR]) (by rw [hmR]) (by rw [hmR]) (fun _ _ => by rw [hmR]),
        ⟨by rw [hmR]; exact hE.1, by rw [hmR]; exact hE.2⟩,
        (hkR xE (by decide)).trans hEx⟩, by simp only [BCCeil, execs_time]; omega⟩, htR⟩
  have m4 : MonoPT (spec := spec) w M p (o + 5 + 3 + 27) 2
      (fun c => BCInv K c ∧ (c.data.mem (K.hp1 + 6) = q' ∧ c.data.mem (K.hp1 + 3) = 1) ∧
        c.data.regs xE = S')
      (fun c c' => (BCInv K c' ∧ (c'.data.mem (K.hp1 + 6) = q' ∧ c'.data.mem (K.hp1 + 3) = 1) ∧
        c'.data.regs xS = S') ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ h4 rfl fun c _ ⟨hI, hE, hEx⟩ _ =>
      ⟨⟨⟨bcInv_of_keepBC _ hI (by decide) rfl rfl rfl (fun _ _ => rfl),
         hE, by det_simp [hEx]⟩, by simp [BCCeil]; omega⟩,
       noMemSimpleAll_instrsTouchedBelow _ (by decide) c⟩
  exact (MonoPT.seqM (MonoPT.seqM (MonoPT.seqM m1 m2) m3) m4).len_eq (len' := 37) rfl



private theorem segB23_sender_s2 {K : BCParam w} {oC q' S' : Nat}
    (hc2 : BlockAt p (oC + 4)
      (iteCode (.eq u2 u4) (chainHdrRecv (oC + 5)) (chainHdrSender (oC + 79)) (oC + 4)))
    (hS768 : K.a_g + (S' + 768) / w + 1 < K.hp1 + K.C0) :
    MonoPT (spec := spec) w M p (oC + 4) 180
      (fun c => BCInv K c ∧ (c.data.mem (K.hp1 + 6) = q' ∧ c.data.mem (K.hp1 + 3) = 1) ∧
        c.data.regs xA = K.a_g ∧ c.data.regs xS = S' ∧ c.data.regs u2 = 1 ∧ c.data.regs u4 = 1)
      (fun c c' => (BCInv K c' ∧ (c'.data.mem (K.hp1 + 6) = q' ∧ c'.data.mem (K.hp1 + 3) = 1) ∧
        c'.data.regs xS = S') ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
  let ES (c : RAMCfg numRegs) : Prop := c.data.mem (K.hp1 + 6) = q' ∧ c.data.mem (K.hp1 + 3) = 1
  have hKES_S : BCKeep K.hp1 keepS (fun c => ES c ∧ c.data.regs xS = S') :=
    ⟨fun _ _ h => h, fun _ _ ⟨⟨a, b⟩, hs'⟩ _ hm1 _ hr =>
      ⟨⟨(hm1 6 (by omega) (by omega)).trans a, (hm1 3 (by omega) (by omega)).trans b⟩, (hr xS (by decide)).trans hs'⟩⟩
  obtain ⟨hbr, _, hj, hbT⟩ :=
    Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.blockAt_iteCode_parts hc2
  have hle_c2 : (chainHdrRecv (oC + 5)).length = 73 := by simp
  have hlt_c2 : (chainHdrSender (oC + 79)).length = 105 := by simp
  rw [hle_c2] at hbr hj hbT; rw [hlt_c2] at hj
  obtain ⟨hs1, hsMid⟩ := blockAt_split_wp 37 (show BlockAt p (oC + 4 + 73 + 2)
    (peekScIdxCode ++ (u32FldLenCode (oC + 79 + 37) ++ emitCTagDynLen 0x32#8 105 (oC + 79 + 53))) by
    simpa only [chainHdrSender, List.append_assoc] using hbT) rfl
  have mMid : MonoInv (spec := spec) w M p (oC + 4 + 73 + 2 + 37) 68 (fun c => BCInv K c ∧ ES c ∧ c.data.regs xS = S') (BCCeil K) :=
    bc_dc0_noS (len := 68) (u32FldLenCode 0 ++ emitCTagDynLen 0x32#8 105 16)
      (by simpa [shiftCode_append, shiftCode_u32FldLen, shiftCode_emitCTagDynLen, Nat.add_assoc] using hsMid)
      (by simp) chk_scHdrMid hKES_S
  have mT : MonoPT (spec := spec) w M p (oC + 4 + 73 + 2) 105
      (fun c => (BCInv K c ∧ ES c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S' ∧ c.data.regs u2 = 1 ∧ c.data.regs u4 = 1) ∧
        condHolds c (RAMCond.eq u2 u4))
      (fun c c' => (BCInv K c' ∧ ES c' ∧ c'.data.regs xS = S') ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    ((MonoPT.seqM (peekScIdx_mono hs1 hS768) mMid).mono
      (fun _ _ ⟨⟨hI, hE, hA, hS, _, _⟩, _⟩ => ⟨hI, hE, hA, hS⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl)).len_eq rfl
  exact (MonoPT.iteLe
    (Pre := fun c => BCInv K c ∧ ES c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S' ∧ c.data.regs u2 = 1 ∧ c.data.regs u4 = 1)
    (Post := fun c c' => (BCInv K c' ∧ ES c' ∧ c'.data.regs xS = S') ∧ BCCeil K c ≤ BCCeil K c') (B := BCCeil K)
    (.eq u2 u4) hbr hj (fun c pc' ⟨hI, hr⟩ => ⟨bcInv_goto c pc' hI, hr⟩)
    (fun c c' pc₁ pc₂ ⟨⟨hI, hr⟩, hB⟩ => ⟨⟨bcInv_goto c' pc₂ hI, hr⟩, le_trans (bcCeil_goto c pc₁) (le_trans hB (bcCeil_goto c' pc₂))⟩)
    (fun c c' pc₁ ⟨hP, hB⟩ => ⟨hP, le_trans (bcCeil_goto c pc₁) hB⟩) bcCeil_goto
    (MonoPT.vacuous fun c _ ⟨⟨_, _, _, _, hu2, hu4⟩, hcnd⟩ => by simp [condHolds, hu2, hu4] at hcnd) mT).len_eq rfl

private theorem segB23_sender_s4 {K : BCParam w} {oC q' S' : Nat}
    (hc4 : BlockAt p (oC + 4 + 180 + 127) (skCkSetup (oC + 311))) :
    MonoPT (spec := spec) w M p (oC + 4 + 180 + 127) 24
      (fun c => BCInv K c ∧ (c.data.mem (K.hp1 + 6) = q' ∧ c.data.mem (K.hp1 + 3) = 1) ∧
        c.data.regs xA = K.a_g ∧ c.data.regs xS = S' + 256)
      (fun c c' => (BCInv K c' ∧ (c'.data.mem (K.hp1 + 6) = q' ∧ c'.data.mem (K.hp1 + 3) = 1) ∧
        c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S' + 256 ∧
        c'.data.mem (K.hp1 + 2) = 0 ∧ c'.data.regs u1 = 0 ∧ c'.data.regs u4 = 2) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
  have hC := K.hC
  let ES (c : RAMCfg numRegs) : Prop := c.data.mem (K.hp1 + 6) = q' ∧ c.data.mem (K.hp1 + 3) = 1
  obtain ⟨hp1, hpr1⟩ := blockAt_split_wp 4 (show BlockAt p _ ((ldScr 3 u2 ++ [.const u4 1]) ++
    (iteCode (.eq u2 u4) _ [.const u1 0] _ ++ (stScr 2 u1 ++ [.const u4 2]))) by
    simpa [skCkSetup, List.append_assoc] using hc4) rfl
  obtain ⟨hp2, hp3⟩ := blockAt_split_wp 16 hpr1 (by simp)
  obtain ⟨hbr, _, hj, hbT⟩ :=
    Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.blockAt_iteCode_parts hp2
  have mp1 : MonoPT (spec := spec) w M p (oC + 4 + 180 + 127) 4 (fun c => BCInv K c ∧ ES c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S' + 256)
      (fun c c' => (BCInv K c' ∧ ES c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S' + 256 ∧
        c'.data.regs u2 = 1 ∧ c'.data.regs u4 = 1) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ hp1 rfl fun c _ ⟨hI, hE, hA, hS⟩ _ =>
      ⟨⟨⟨bcInv_upd hI (by rw [execs_time]; omega) (by det_simp [ldScr]) (by det_simp [ldScr]) (by det_simp [ldScr])
          (by det_simp [ldScr]) (by det_simp [ldScr]) (by det_simp [ldScr]) rfl rfl rfl (fun _ _ => rfl),
         hE, by det_simp [ldScr, hA], by det_simp [ldScr, hS], by det_simp [ldScr, hI.2.2.1, hE.2], by det_simp [ldScr]⟩,
        by simp [BCCeil]; omega⟩,
       by simp +decide only [ldScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
            exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
            true_and, and_true, hI.2.2.1, execs_time, BCCeil]; omega⟩
  have mp2 : MonoPT (spec := spec) w M p (oC + 4 + 180 + 127 + 4) 16
      (fun c => BCInv K c ∧ ES c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S' + 256 ∧ c.data.regs u2 = 1 ∧ c.data.regs u4 = 1)
      (fun c c' => (BCInv K c' ∧ ES c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S' + 256 ∧ c'.data.regs u1 = 0) ∧
        BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    (MonoPT.iteLe
      (Pre := fun c => BCInv K c ∧ ES c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S' + 256 ∧ c.data.regs u2 = 1 ∧ c.data.regs u4 = 1)
      (Post := fun c c' => (BCInv K c' ∧ ES c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S' + 256 ∧ c'.data.regs u1 = 0) ∧
        BCCeil K c ≤ BCCeil K c') (B := BCCeil K)
      (.eq u2 u4) hbr hj (fun c pc' ⟨hI, hr⟩ => ⟨bcInv_goto c pc' hI, hr⟩)
      (fun c c' pc₁ pc₂ ⟨⟨hI, hr⟩, hB⟩ => ⟨⟨bcInv_goto c' pc₂ hI, hr⟩, le_trans (bcCeil_goto c pc₁) (le_trans hB (bcCeil_goto c' pc₂))⟩)
      (fun c c' pc₁ ⟨hP, hB⟩ => ⟨hP, le_trans (bcCeil_goto c pc₁) hB⟩) bcCeil_goto
      (MonoPT.vacuous fun c _ ⟨⟨_, _, _, _, hu2, hu4⟩, hcnd⟩ => by simp [condHolds, hu2, hu4] at hcnd)
      (MonoPT.simple _ hbT rfl fun c _ ⟨⟨hI, hE, hA, hS, _, _⟩, _⟩ _ =>
        ⟨⟨⟨bcInv_upd hI (by rw [execs_time]; omega) (by det_simp []) (by det_simp []) (by det_simp []) (by det_simp [])
            (by det_simp []) (by det_simp []) rfl rfl rfl (fun _ _ => rfl),
           hE, by det_simp [hA], by det_simp [hS], by det_simp []⟩, by simp [BCCeil]; omega⟩,
         noMemSimpleAll_instrsTouchedBelow _ (by decide) c⟩)).len_eq rfl
  have mp3 : MonoPT (spec := spec) w M p (oC + 4 + 180 + 127 + 4 + 16) 4
      (fun c => BCInv K c ∧ ES c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S' + 256 ∧ c.data.regs u1 = 0)
      (fun c c' => (BCInv K c' ∧ ES c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S' + 256 ∧
        c'.data.mem (K.hp1 + 2) = 0 ∧ c'.data.regs u1 = 0 ∧ c'.data.regs u4 = 2) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ hp3 rfl fun c _ ⟨hI, hE, hA, hS, hu1⟩ _ => by
      have hm_eq : (execs (stScr 2 u1 ++ [.const u4 2]) c).data.mem = Function.update c.data.mem (K.hp1 + 2) 0 := by
        det_simp [stScr, hI.2.2.1, hu1]
      refine ⟨⟨⟨bcInv_upd hI (by rw [execs_time]; omega) (by det_simp [stScr]) (by det_simp [stScr]) (by det_simp [stScr])
        (by det_simp [stScr]) (by det_simp [stScr]) (by det_simp [stScr])
        (by rw [hm_eq, Function.update_of_ne (by omega)]) (by rw [hm_eq, Function.update_of_ne (by omega)])
        (by rw [hm_eq, Function.update_of_ne (by omega)]) (fun z hz => by rw [hm_eq, Function.update_of_ne (by omega)]),
        ⟨by rw [hm_eq, Function.update_of_ne (by omega)]; exact hE.1, by rw [hm_eq, Function.update_of_ne (by omega)]; exact hE.2⟩,
        by det_simp [stScr, hA], by det_simp [stScr, hS], by rw [hm_eq, Function.update_self],
        by det_simp [stScr, hu1], by det_simp [stScr]⟩, by simp [BCCeil]; omega⟩, ?_⟩
      simp +decide only [stScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
        exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
        true_and, and_true, hI.2.2.1, execs_time, BCCeil]; omega
  exact (MonoPT.seqM (MonoPT.seqM mp1 mp2) mp3).len_eq rfl

private theorem segB23_sender_s67 {K : BCParam w} {oC q' S' : Nat} {sc : SenderChain}
    {rcs' : List ReceiverChain} {tail : List Bool}
    (hc6 : BlockAt p (oC + 4 + 180 + 127 + 24 + 312) (ldScr 3 u2 ++ [.const u4 1]))
    (hc7 : BlockAt p (oC + 4 + 180 + 127 + 24 + 312 + 4)
      (iteCode (.eq u2 u4) (rdBitCode ++ mkEmitLoop (oC + 661) ++ [.const u5 1, .bin .add xS xS u5] ++ rdBitCode)
        ([.const u1 0] ++ stScr 3 u1 ++ rdBitCode) (oC + 651)))
    (hq' : q' + tblSize rcs' ≤ K.hp1)
    (hrc' : RcTableAt K.m1 q' (S' + (BitCodec.encode sc).length) rcs')
    (hsl' : SliceAt w K.m1 K.a_g K.hp1 S' (BitCodec.encode sc ++ (BitCodec.encode rcs' ++ tail)))
    (hsc_len : (BitCodec.encode sc).length = 800) :
    MonoPT (spec := spec) w M p (oC + 4 + 180 + 127 + 24 + 312) 373
      (fun c => BCInv K c ∧ (c.data.mem (K.hp1 + 6) = q' ∧ c.data.mem (K.hp1 + 3) = 1) ∧
        c.data.regs xA = K.a_g ∧ c.data.regs xS = S' + 800)
      (fun c c' => SegB23Inv K tail c' ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
  have hC := K.hC
  let ES (c : RAMCfg numRegs) : Prop := c.data.mem (K.hp1 + 6) = q' ∧ c.data.mem (K.hp1 + 3) = 1
  obtain ⟨hbr, _, hj, hbT⟩ :=
    Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.blockAt_iteCode_parts hc7
  have hle_c7 : (rdBitCode ++ mkEmitLoop (oC + 661) ++ ([.const u5 1, .bin .add xS xS u5] : List (RAMInstr numRegs)) ++ rdBitCode).length = 354 := by simp
  have hlt_c7 : (([.const u1 0] : List (RAMInstr numRegs)) ++ stScr 3 u1 ++ rdBitCode).length = 13 := rfl
  rw [hle_c7] at hbr hj hbT; rw [hlt_c7] at hj
  obtain ⟨ht1, ht2⟩ := blockAt_split_wp 4 (show BlockAt p (oC + 4 + 180 + 127 + 24 + 312 + 4 + 354 + 2)
    (([.const u1 0] ++ stScr 3 u1) ++ rdBitCode) by simpa [List.append_assoc] using hbT) rfl
  have hsl_r : SliceAt w K.m1 K.a_g K.hp1 (S' + 800) (BitCodec.encode rcs' ++ tail) := by
    simpa [hsc_len] using hsl'.right
  obtain ⟨r1, hsl1⟩ := SliceAt.of_list hsl_r
  have s6 : MonoPT (spec := spec) w M p (oC + 4 + 180 + 127 + 24 + 312) 4 (fun c => BCInv K c ∧ ES c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S' + 800)
      (fun c c' => (BCInv K c' ∧ ES c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S' + 800 ∧
        c'.data.regs u2 = 1 ∧ c'.data.regs u4 = 1) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ hc6 rfl fun c _ ⟨hI, hE, hA, hS⟩ _ =>
      ⟨⟨⟨bcInv_upd hI (by rw [execs_time]; omega) (by det_simp [ldScr]) (by det_simp [ldScr]) (by det_simp [ldScr])
          (by det_simp [ldScr]) (by det_simp [ldScr]) (by det_simp [ldScr]) rfl rfl rfl (fun _ _ => rfl),
         hE, by det_simp [ldScr, hA], by det_simp [ldScr, hS], by det_simp [ldScr, hI.2.2.1, hE.2], by det_simp [ldScr]⟩,
        by simp [BCCeil]; omega⟩,
       by simp +decide only [ldScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
            exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
            true_and, and_true, hI.2.2.1, execs_time, BCCeil]; omega⟩
  have s7 : MonoPT (spec := spec) w M p (oC + 4 + 180 + 127 + 24 + 312 + 4) 369
      (fun c => BCInv K c ∧ ES c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S' + 800 ∧ c.data.regs u2 = 1 ∧ c.data.regs u4 = 1)
      (fun c c' => SegB23Inv K tail c' ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
    have mt1 : MonoPT (spec := spec) w M p (oC + 4 + 180 + 127 + 24 + 312 + 4 + 354 + 2) 4
        (fun c => (BCInv K c ∧ ES c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S' + 800 ∧ c.data.regs u2 = 1 ∧ c.data.regs u4 = 1) ∧ condHolds c (.eq u2 u4) = true)
        (fun c c' => (BCInv K c' ∧ (c'.data.mem (K.hp1 + 6) = q' ∧ c'.data.mem (K.hp1 + 3) = 0) ∧
          c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S' + 800) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
      MonoPT.simple _ ht1 rfl fun c _ ⟨⟨hI, hE, hA, hS, _, _⟩, _⟩ _ => by
        have hm_eq : (execs ([.const u1 0] ++ stScr 3 u1) c).data.mem = Function.update c.data.mem (K.hp1 + 3) 0 := by
          det_simp [stScr, hI.2.2.1]
        refine ⟨⟨⟨bcInv_upd hI (by rw [execs_time]; omega) (by det_simp [stScr]) (by det_simp [stScr]) (by det_simp [stScr])
          (by det_simp [stScr]) (by det_simp [stScr]) (by det_simp [stScr])
          (by rw [hm_eq, Function.update_of_ne (by omega)]) (by rw [hm_eq, Function.update_of_ne (by omega)])
          (by rw [hm_eq, Function.update_of_ne (by omega)]) (fun z hz => by rw [hm_eq, Function.update_of_ne (by omega)]),
          ⟨by rw [hm_eq, Function.update_of_ne (by omega)]; exact hE.1, by rw [hm_eq, Function.update_self]⟩,
          by det_simp [stScr, hA], by det_simp [stScr, hS]⟩, by simp [BCCeil]; omega⟩, ?_⟩
        simp +decide only [stScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
          exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
          true_and, and_true, hI.2.2.1, execs_time, BCCeil]; omega
    exact (MonoPT.iteLe
      (Pre := fun c => BCInv K c ∧ ES c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S' + 800 ∧ c.data.regs u2 = 1 ∧ c.data.regs u4 = 1)
      (Post := fun c c' => SegB23Inv K tail c' ∧ BCCeil K c ≤ BCCeil K c') (B := BCCeil K)
      (.eq u2 u4) hbr hj (fun c pc' ⟨hI, hr⟩ => ⟨bcInv_goto c pc' hI, hr⟩)
      (fun c c' pc₁ pc₂ ⟨hL, hB⟩ => ⟨segB23Inv_goto c' pc₂ hL, le_trans (bcCeil_goto c pc₁) (le_trans hB (bcCeil_goto c' pc₂))⟩)
      (fun c c' pc₁ ⟨hL, hB⟩ => ⟨hL, le_trans (bcCeil_goto c pc₁) hB⟩) bcCeil_goto
      (MonoPT.vacuous fun c _ ⟨⟨_, _, _, _, hu2, hu4⟩, hcnd⟩ => by simp [condHolds, hu2, hu4] at hcnd)
      ((MonoPT.seq mt1
        (bc_rdBit_slice (spec := spec) (M := M) ht2 hsl1 (K := K) (Extra := fun c => c.data.mem (K.hp1 + 6) = q' ∧ c.data.mem (K.hp1 + 3) = 0)
          ⟨fun _ _ h => h, fun _ _ ⟨a, b⟩ _ hm1 _ _ =>
            ⟨(hm1 6 (by omega) (by omega)).trans a, (hm1 3 (by omega) (by omega)).trans b⟩⟩)
        (by omega) (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h.2)
        (fun _ _ _ _ _ h1' ⟨⟨hI', ⟨hs6', hs3'⟩, hA', hS', hu3', hu4'⟩, hB'⟩ =>
          ⟨⟨false, none, rcs', q', S' + 800, fun h => by simp at h, fun _ => rfl, hq',
            by simpa [hsc_len] using hrc', by simpa using hsl_r, hI', hA', hS', hs6', hs3',
            by simpa using hu3', hu4'⟩, le_trans h1'.2 hB'⟩)).len_eq rfl)).len_eq rfl
  exact (MonoPT.seq s6 s7 (by omega) (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h.2)
    (fun _ _ _ _ _ h1' h2' => ⟨h2'.1, le_trans h1'.2 h2'.2⟩)).len_eq rfl

private theorem segB23_sender_step {K : BCParam w} {oC q' S' : Nat} {sc : SenderChain}
    {rcs' : List ReceiverChain} {tail : List Bool}
    (hbB : BlockAt p oC (chainLoopBody oC))
    (hq' : q' + tblSize rcs' ≤ K.hp1)
    (hrc' : RcTableAt K.m1 q' (S' + (BitCodec.encode sc).length) rcs')
    (hsl' : SliceAt w K.m1 K.a_g K.hp1 S' (BitCodec.encode sc ++ (BitCodec.encode rcs' ++ tail))) :
    MonoPT (spec := spec) w M p oC 1020
      (fun c => BCInv K c ∧ (c.data.mem (K.hp1 + 6) = q' ∧ c.data.mem (K.hp1 + 3) = 1) ∧
        c.data.regs xA = K.a_g ∧ c.data.regs xS = S')
      (fun c c' => SegB23Inv K tail c' ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
  have hw := K.hw; have hC := K.hC
  obtain ⟨hc1, hcr1⟩ := blockAt_split_wp 4 (show BlockAt p oC ((ldScr 3 u2 ++ [.const u4 1]) ++
    (iteCode (.eq u2 u4) (chainHdrRecv (oC + 5)) (chainHdrSender (oC + 79)) (oC + 4) ++
     (emitPack3Raw32Code 0x0a#8 0x21#8 0x05#8 (oC + 184) ++
      (skCkSetup (oC + 311) ++ (skCkLoop (oC + 335) ++ ((ldScr 3 u2 ++ [.const u4 1]) ++
        iteCode (.eq u2 u4) (rdBitCode ++ mkEmitLoop (oC + 661) ++ [.const u5 1, .bin .add xS xS u5] ++ rdBitCode)
          ([.const u1 0] ++ stScr 3 u1 ++ rdBitCode) (oC + 651))))))) by
    simpa [chainLoopBody, List.append_assoc] using hbB) rfl
  obtain ⟨hc2, hcr2⟩ := blockAt_split_wp 180 hcr1 (by simp)
  obtain ⟨hc3, hcr3⟩ := blockAt_split_wp 127 hcr2 (by simp)
  obtain ⟨hc4, hcr4⟩ := blockAt_split_wp 24 hcr3 (by simp)
  obtain ⟨hc5, hcr5⟩ := blockAt_split_wp 312 hcr4 (by simp)
  obtain ⟨hc6, hc7⟩ := blockAt_split_wp 4 hcr5 rfl
  have hsc_len : (BitCodec.encode sc).length = 800 := by
    rw [encode_senderChain_eq, List.length_append, List.length_append, List.length_append,
      encode_pk_len, encode_privKey_len, encode_bv_length, encode_bv_length]
  have hS768 : K.a_g + (S' + 768) / w + 1 < K.hp1 + K.C0 := by
    have := hsl'.2.1 (S' + 768) (by simp [hsc_len]; omega); omega
  have hS256 : K.a_g + (S' + 256) / w + 1 < K.hp1 + K.C0 := by
    have := hsl'.2.1 (S' + 256) (by simp [hsc_len]; omega); omega
  have hS800 : K.a_g + (S' + 256 + 544) / w + 1 < K.hp1 + K.C0 := by
    have := hsl'.2.1 (S' + 799) (by simp [hsc_len]; omega)
    have : (S' + 256 + 544) / w ≤ (S' + 799) / w + 1 := by
      have h := add_div_le_add_div_succ (a := S' + 799) (b := 1) (c := w) (by omega)
      rw [Nat.div_eq_of_lt (a := 1) (by omega)] at h; omega
    omega
  let ES (c : RAMCfg numRegs) : Prop := c.data.mem (K.hp1 + 6) = q' ∧ c.data.mem (K.hp1 + 3) = 1
  have hKES : BCKeep K.hp1 keepNone ES :=
    ⟨fun _ _ h => h, fun _ _ ⟨a, b⟩ _ hm1 _ _ =>
      ⟨(hm1 6 (by omega) (by omega)).trans a, (hm1 3 (by omega) (by omega)).trans b⟩⟩
  have hKES_s2 : ∀ c v, ES c → ES (updS2 K.hp1 v c) :=
    fun c v ⟨a, b⟩ => ⟨by simp [a], by simp [b]⟩
  have s1 : MonoPT (spec := spec) w M p oC 4 (fun c => BCInv K c ∧ ES c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S')
      (fun c c' => (BCInv K c' ∧ ES c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S' ∧
        c'.data.regs u2 = 1 ∧ c'.data.regs u4 = 1) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ hc1 rfl fun c _ ⟨hI, hE, hA, hS⟩ _ =>
      ⟨⟨⟨bcInv_upd hI (by rw [execs_time]; omega) (by det_simp [ldScr]) (by det_simp [ldScr]) (by det_simp [ldScr])
          (by det_simp [ldScr]) (by det_simp [ldScr]) (by det_simp [ldScr]) rfl rfl rfl (fun _ _ => rfl),
         hE, by det_simp [ldScr, hA], by det_simp [ldScr, hS], by det_simp [ldScr, hI.2.2.1, hE.2], by det_simp [ldScr]⟩,
        by simp [BCCeil]; omega⟩,
       by simp +decide only [ldScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
            exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
            true_and, and_true, hI.2.2.1, execs_time, BCCeil]; omega⟩
  have s5' : MonoPT (spec := spec) w M p (oC + 4 + 180 + 127 + 24) 312
      (fun c => BCInv K c ∧ ES c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S' + 256 ∧
        c.data.mem (K.hp1 + 2) = 0 ∧ c.data.regs u1 = 0 ∧ c.data.regs u4 = 2)
      (fun c c' => (BCInv K c' ∧ ES c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S' + 800) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    (skCkLoop_mono (spec := spec) (M := M) hc5 (by decide) (by simpa [Nat.add_assoc] using hS800) hKES hKES_s2).mono
      (fun _ _ h => h) (fun _ _ _ _ _ ⟨⟨hI', hE', hA', hs'⟩, hB'⟩ => ⟨⟨hI', hE', hA', by simpa [Nat.add_assoc] using hs'⟩, hB'⟩) (fun _ _ _ _ _ _ => le_rfl)
  exact (MonoPT.seqM (MonoPT.seqM (MonoPT.seqM (MonoPT.seqM (MonoPT.seqM s1
    (segB23_sender_s2 hc2 hS768))
    (bc_emitPack3Raw32 hc3 hS256 hKES)) (segB23_sender_s4 hc4)) s5')
    (segB23_sender_s67 hc6 hc7 hq' hrc' hsl' hsc_len)).len_eq (len' := 1020) rfl

private theorem segB23_recv_step {K : BCParam w} {oC q' S' : Nat} {rc : ReceiverChain}
    {rest : List ReceiverChain} {tail : List Bool}
    (hbB : BlockAt p oC (chainLoopBody oC))
    (hq' : q' + tblSize (rc :: rest) ≤ K.hp1)
    (hrc' : RcTableAt K.m1 q' S' (rc :: rest))
    (hsl' : SliceAt w K.m1 K.a_g K.hp1 S' (BitCodec.encode (rc :: rest) ++ tail)) :
    MonoPT (spec := spec) w M p oC 1020
      (fun c => BCInv K c ∧ (c.data.mem (K.hp1 + 6) = q' ∧ c.data.mem (K.hp1 + 3) = 0) ∧
        c.data.regs xA = K.a_g ∧ c.data.regs xS = S')
      (fun c c' => SegB23Inv K tail c' ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
  have hw := K.hw; have hC := K.hC
  obtain ⟨hc1, hcr1⟩ := blockAt_split_wp 4 (show BlockAt p oC ((ldScr 3 u2 ++ [.const u4 1]) ++
    (iteCode (.eq u2 u4) (chainHdrRecv (oC + 5)) (chainHdrSender (oC + 79)) (oC + 4) ++
     (emitPack3Raw32Code 0x0a#8 0x21#8 0x05#8 (oC + 184) ++
      (skCkSetup (oC + 311) ++ (skCkLoop (oC + 335) ++ ((ldScr 3 u2 ++ [.const u4 1]) ++
        iteCode (.eq u2 u4) (rdBitCode ++ mkEmitLoop (oC + 661) ++ [.const u5 1, .bin .add xS xS u5] ++ rdBitCode)
          ([.const u1 0] ++ stScr 3 u1 ++ rdBitCode) (oC + 651))))))) by
    simpa [chainLoopBody, List.append_assoc] using hbB) rfl
  obtain ⟨hc2, hcr2⟩ := blockAt_split_wp 180 hcr1 (by simp)
  obtain ⟨hc3, hcr3⟩ := blockAt_split_wp 127 hcr2 (by simp)
  obtain ⟨hc4, hcr4⟩ := blockAt_split_wp 24 hcr3 (by simp)
  obtain ⟨hc5, hcr5⟩ := blockAt_split_wp 312 hcr4 (by simp)
  obtain ⟨hc6, hc7⟩ := blockAt_split_wp 4 hcr5 rfl
  obtain ⟨_, _, _, hmk_rc, hrc_rest⟩ := hrc'
  simp only [encode_list_cons, List.append_assoc] at hsl'
  have hsl_rc : SliceAt w K.m1 K.a_g K.hp1 (S' + 1) (BitCodec.encode rc ++ (BitCodec.encode rest ++ tail)) := by
    simpa [List.append_assoc] using hsl'.right
  have hsl_ck : SliceAt w K.m1 K.a_g K.hp1 (S' + 1 + 256)
      (BitCodec.encode rc.chainKey ++ (BitCodec.encode rc.messageKeys ++ (BitCodec.encode rest ++ tail))) := by
    rw [encode_receiverChain_eq, List.append_assoc] at hsl_rc
    simpa [encode_pk_len, List.append_assoc] using hsl_rc.right
  obtain ⟨r_ck, hsl_ckb⟩ := SliceAt.of_opt hsl_ck
  have hck_len : (BitCodec.encode rc.chainKey).length = if rc.chainKey.isSome then 289 else 1 := by
    cases rc.chainKey with
    | none => simp [encode_opt_none]
    | some ck => simp [encode_opt_some, encode_chainKey_eq]
  have hsl_mks : SliceAt w K.m1 K.a_g K.hp1 (S' + 1 + 256 + (BitCodec.encode rc.chainKey).length)
      (BitCodec.encode rc.messageKeys ++ (BitCodec.encode rest ++ tail)) := hsl_ck.right
  obtain ⟨r_mk, hsl_mkb⟩ := SliceAt.of_list hsl_mks
  have hsl_rest : SliceAt w K.m1 K.a_g K.hp1 (S' + 1 + (BitCodec.encode rc).length) (BitCodec.encode rest ++ tail) :=
    hsl_rc.right
  obtain ⟨r_re, hsl_reb⟩ := SliceAt.of_list hsl_rest
  have hrc_len : (BitCodec.encode rc).length = 256 + (BitCodec.encode rc.chainKey).length + (BitCodec.encode rc.messageKeys).length := by
    rw [encode_receiverChain_eq]; simp [encode_pk_len, Nat.add_assoc]
  have hmkl_pos : 1 ≤ (BitCodec.encode rc.messageKeys).length := by
    cases rc.messageKeys <;> simp [encode_list_nil, encode_list_cons]
  have hS257 : K.a_g + (S' + 1 + 256) / w + 1 < K.hp1 + K.C0 := by
    have := hsl_rc.2.1 (S' + 1 + 256) (by rw [List.length_append, hrc_len]; omega); omega
  have hk_val : 2 - rc.chainKey.isSome.toNat ≤ 2 := by omega
  have hS_ck_end : K.a_g + (S' + 1 + 256 + 1 +
      (if 2 - rc.chainKey.isSome.toNat = 0 then 544 else if 2 - rc.chainKey.isSome.toNat = 1 then 288 else 0)) / w + 1 <
      K.hp1 + K.C0 := by
    have h0 := hsl_mks.2.1 (S' + 1 + 256 + (BitCodec.encode rc.chainKey).length) (by simp; omega)
    have heq : S' + 1 + 256 + 1 +
        (if 2 - rc.chainKey.isSome.toNat = 0 then 544 else if 2 - rc.chainKey.isSome.toNat = 1 then 288 else 0) =
        S' + 1 + 256 + (BitCodec.encode rc.chainKey).length := by
      rw [hck_len]; cases rc.chainKey <;> simp
    rw [heq]; omega
  let ER0 (c : RAMCfg numRegs) : Prop := c.data.mem (K.hp1 + 6) = q' ∧ c.data.mem (K.hp1 + 3) = 0
  let ER3 (c : RAMCfg numRegs) : Prop := c.data.mem (K.hp1 + 6) = q' + 3 ∧ c.data.mem (K.hp1 + 3) = 0
  have hKER3 : BCKeep K.hp1 keepNone ER3 :=
    ⟨fun _ _ h => h, fun _ _ ⟨a, b⟩ _ hm1 _ _ =>
      ⟨(hm1 6 (by omega) (by omega)).trans a, (hm1 3 (by omega) (by omega)).trans b⟩⟩
  have hKER3_S : BCKeep K.hp1 keepS (fun c => ER3 c ∧ c.data.regs xS = S' + 1) :=
    ⟨fun _ _ h => h, fun _ _ ⟨⟨a, b⟩, hs'⟩ _ hm1 _ hr =>
      ⟨⟨(hm1 6 (by omega) (by omega)).trans a, (hm1 3 (by omega) (by omega)).trans b⟩, (hr xS (by decide)).trans hs'⟩⟩
  have hKER3_s2 : ∀ c v, ER3 c → ER3 (updS2 K.hp1 v c) :=
    fun c v ⟨a, b⟩ => ⟨by simp [a], by simp [b]⟩
  have s1 : MonoPT (spec := spec) w M p oC 4 (fun c => BCInv K c ∧ ER0 c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S')
      (fun c c' => (BCInv K c' ∧ ER0 c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S' ∧
        c'.data.regs u2 = 0 ∧ c'.data.regs u4 = 1) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ hc1 rfl fun c _ ⟨hI, hE, hA, hS⟩ _ =>
      ⟨⟨⟨bcInv_upd hI (by rw [execs_time]; omega) (by det_simp [ldScr]) (by det_simp [ldScr]) (by det_simp [ldScr])
          (by det_simp [ldScr]) (by det_simp [ldScr]) (by det_simp [ldScr]) rfl rfl rfl (fun _ _ => rfl),
         hE, by det_simp [ldScr, hA], by det_simp [ldScr, hS], by det_simp [ldScr, hI.2.2.1, hE.2], by det_simp [ldScr]⟩,
        by simp [BCCeil]; omega⟩,
       by simp +decide only [ldScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
            exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
            true_and, and_true, hI.2.2.1, execs_time, BCCeil]; omega⟩
  have s2 : MonoPT (spec := spec) w M p (oC + 4) 180
      (fun c => BCInv K c ∧ ER0 c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S' ∧ c.data.regs u2 = 0 ∧ c.data.regs u4 = 1)
      (fun c c' => (BCInv K c' ∧ ER3 c' ∧ c'.data.regs xS = S' + 1) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
    obtain ⟨hbr, hbE, hj, _⟩ :=
      Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.blockAt_iteCode_parts hc2
    have hle_c2 : (chainHdrRecv (oC + 5)).length = 73 := by simp
    have hlt_c2 : (chainHdrSender (oC + 79)).length = 105 := by simp
    rw [hle_c2] at hbr hj; rw [hlt_c2] at hj
    obtain ⟨hr1, hr2⟩ := blockAt_split_wp 11 (show BlockAt p _ (([.const u5 1, .bin .add xS xS u5] ++
      (ldScr 6 u1 ++ [.load xA u1, .const u4 3, .bin .add u1 u1 u4] ++ stScr 6 u1)) ++ emitCLenHdr 0x3a#8 _) by
      simpa [chainHdrRecv, List.append_assoc] using hbE) rfl
    have mE1 : MonoPT (spec := spec) w M p (oC + 4 + 1) 11
        (fun c => (BCInv K c ∧ ER0 c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S' ∧ c.data.regs u2 = 0 ∧ c.data.regs u4 = 1) ∧
          condHolds c (.eq u2 u4) = false)
        (fun c c' => (BCInv K c' ∧ ER3 c' ∧ c'.data.regs xS = S' + 1) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
      MonoPT.simple _ hr1 rfl fun c _ ⟨⟨hI, hE, _, hS, _, _⟩, _⟩ _ => by
        have hq_lt : q' < K.hp1 := by simp only [tblSize] at hq'; omega
        let e1Code : List (RAMInstr numRegs) :=
          [.const u5 1, .bin .add xS xS u5] ++ (ldScr 6 u1 ++ [.load xA u1, .const u4 3, .bin .add u1 u1 u4] ++ stScr 6 u1)
        have hm_eq : (execs e1Code c).data.mem = Function.update c.data.mem (K.hp1 + 6) (q' + 3) := by
          det_simp [e1Code, ldScr, stScr, hI.2.2.1, hE.1]
        refine ⟨⟨⟨bcInv_upd hI (by rw [execs_time]; omega) (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr])
          (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr])
          (by det_simp [ldScr, stScr])
          (by rw [hm_eq, Function.update_of_ne (by omega)]) (by rw [hm_eq, Function.update_of_ne (by omega)])
          (by rw [hm_eq, Function.update_of_ne (by omega)]) (fun z hz => by rw [hm_eq, Function.update_of_ne (by omega)]),
          ⟨by rw [hm_eq, Function.update_self], by rw [hm_eq, Function.update_of_ne (by omega)]; exact hE.2⟩,
          by det_simp [ldScr, stScr, hS]⟩, by simp [BCCeil]; omega⟩, ?_⟩
        simp +decide only [ldScr, stScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
          exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
          true_and, and_true, hI.2.2.1, hE.1, execs_time, BCCeil]; omega
    exact (MonoPT.iteLe
      (Pre := fun c => BCInv K c ∧ ER0 c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S' ∧ c.data.regs u2 = 0 ∧ c.data.regs u4 = 1)
      (Post := fun c c' => (BCInv K c' ∧ ER3 c' ∧ c'.data.regs xS = S' + 1) ∧ BCCeil K c ≤ BCCeil K c') (B := BCCeil K)
      (.eq u2 u4) hbr hj (fun c pc' ⟨hI, hr⟩ => ⟨bcInv_goto c pc' hI, hr⟩)
      (fun c c' pc₁ pc₂ ⟨⟨hI, hr⟩, hB⟩ => ⟨⟨bcInv_goto c' pc₂ hI, hr⟩, le_trans (bcCeil_goto c pc₁) (le_trans hB (bcCeil_goto c' pc₂))⟩)
      (fun c c' pc₁ ⟨hP, hB⟩ => ⟨hP, le_trans (bcCeil_goto c pc₁) hB⟩) bcCeil_goto
      ((MonoPT.seq mE1 (bc_dc0_noS (len := 62) (emitCLenHdr 0x3a#8 0) (by simpa [shiftCode_emitCLenHdr, Nat.add_assoc] using hr2) (by simp) chk_lenHdr3a hKER3_S) (by omega)
        (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h.2)
        (fun _ _ _ _ _ h1' h2' => ⟨h2'.1, le_trans h1'.2 h2'.2⟩)).len_eq rfl)
      (MonoPT.vacuous fun c _ ⟨⟨_, _, _, _, hu2, hu4⟩, hcnd⟩ => by simp [condHolds, hu2, hu4] at hcnd)).len_eq rfl
  have s4 : MonoPT (spec := spec) w M p (oC + 4 + 180 + 127) 24 (fun c => BCInv K c ∧ ER3 c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S' + 1 + 256)
      (fun c c' => (BCInv K c' ∧ ER3 c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S' + 1 + 256 + 1 ∧
        c'.data.mem (K.hp1 + 2) = 2 - rc.chainKey.isSome.toNat ∧
        c'.data.regs u1 = 2 - rc.chainKey.isSome.toNat ∧ c'.data.regs u4 = 2) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
    obtain ⟨hp1, hpr1⟩ := blockAt_split_wp 4 (show BlockAt p _ ((ldScr 3 u2 ++ [.const u4 1]) ++
      (iteCode (.eq u2 u4) (rdBitCode ++ [.const u5 1, .bin .add xS xS u5, .const u1 2, .bin .sub u1 u1 u3]) [.const u1 0] _ ++
       (stScr 2 u1 ++ [.const u4 2]))) by simpa [skCkSetup, List.append_assoc] using hc4) rfl
    obtain ⟨hp2, hp3⟩ := blockAt_split_wp 16 hpr1 (by simp)
    obtain ⟨hbr, hbE, hj, _⟩ :=
      Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.blockAt_iteCode_parts hp2
    have mp1 : MonoPT (spec := spec) w M p (oC + 4 + 180 + 127) 4 (fun c => BCInv K c ∧ ER3 c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S' + 1 + 256)
        (fun c c' => (BCInv K c' ∧ ER3 c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S' + 1 + 256 ∧
          c'.data.regs u2 = 0 ∧ c'.data.regs u4 = 1) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
      MonoPT.simple _ hp1 rfl fun c _ ⟨hI, hE, hA, hS⟩ _ =>
        ⟨⟨⟨bcInv_upd hI (by rw [execs_time]; omega) (by det_simp [ldScr]) (by det_simp [ldScr]) (by det_simp [ldScr])
            (by det_simp [ldScr]) (by det_simp [ldScr]) (by det_simp [ldScr]) rfl rfl rfl (fun _ _ => rfl),
           hE, by det_simp [ldScr, hA], by det_simp [ldScr, hS], by det_simp [ldScr, hI.2.2.1, hE.2], by det_simp [ldScr]⟩,
          by simp [BCCeil]; omega⟩,
         by simp +decide only [ldScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
              exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
              true_and, and_true, hI.2.2.1, execs_time, BCCeil]; omega⟩
    have mp2 : MonoPT (spec := spec) w M p (oC + 4 + 180 + 127 + 4) 16
        (fun c => BCInv K c ∧ ER3 c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S' + 1 + 256 ∧ c.data.regs u2 = 0 ∧ c.data.regs u4 = 1)
        (fun c c' => (BCInv K c' ∧ ER3 c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S' + 1 + 256 + 1 ∧
          c'.data.regs u1 = 2 - rc.chainKey.isSome.toNat) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
          have me1 : MonoPT (spec := spec) w M p (oC + 4 + 180 + 127 + 4 + 1) 9
              (fun c => (BCInv K c ∧ ER3 c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S' + 1 + 256 ∧ c.data.regs u2 = 0 ∧ c.data.regs u4 = 1) ∧
                condHolds c (.eq u2 u4) = false)
              (fun c c' => (BCInv K c' ∧ ER3 c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S' + 1 + 256 ∧
                c'.data.regs u3 = rc.chainKey.isSome.toNat ∧ c'.data.regs u4 = 0) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
            (bc_rdBit_slice (spec := spec) (M := M) hbE.left hsl_ckb (K := K) (hKER3.of_sub (fun _ h => by simp [keepNone] at h))).mono
              (fun _ _ ⟨⟨hI, hE, hA, hS, _, _⟩, _⟩ => ⟨hI, hE, hA, hS⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl)
          have me2 : MonoPT (spec := spec) w M p (oC + 4 + 180 + 127 + 4 + 1 + 9) 4
              (fun c => BCInv K c ∧ ER3 c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S' + 1 + 256 ∧
                c.data.regs u3 = rc.chainKey.isSome.toNat ∧ c.data.regs u4 = 0)
              (fun c c' => (BCInv K c' ∧ ER3 c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S' + 1 + 256 + 1 ∧
                c'.data.regs u1 = 2 - rc.chainKey.isSome.toNat) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
            MonoPT.simple _ hbE.right rfl fun c _ ⟨hI, hE, hA, hS, hu3', _⟩ _ =>
              ⟨⟨⟨bcInv_upd hI (by rw [execs_time]; omega) (by det_simp []) (by det_simp []) (by det_simp []) (by det_simp [])
                  (by det_simp []) (by det_simp []) rfl rfl rfl (fun _ _ => rfl),
                 hE, by det_simp [hA], by det_simp [hS], by det_simp [hu3']⟩, by simp [BCCeil]; omega⟩,
               noMemSimpleAll_instrsTouchedBelow _ (by decide) c⟩
          exact (MonoPT.iteLe
            (Pre := fun c => BCInv K c ∧ ER3 c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S' + 1 + 256 ∧ c.data.regs u2 = 0 ∧ c.data.regs u4 = 1)
            (Post := fun c c' => (BCInv K c' ∧ ER3 c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S' + 1 + 256 + 1 ∧
              c'.data.regs u1 = 2 - rc.chainKey.isSome.toNat) ∧ BCCeil K c ≤ BCCeil K c') (B := BCCeil K)
            (.eq u2 u4) hbr hj (fun c pc' ⟨hI, hr⟩ => ⟨bcInv_goto c pc' hI, hr⟩)
            (fun c c' pc₁ pc₂ ⟨⟨hI, hr⟩, hB⟩ => ⟨⟨bcInv_goto c' pc₂ hI, hr⟩, le_trans (bcCeil_goto c pc₁) (le_trans hB (bcCeil_goto c' pc₂))⟩)
            (fun c c' pc₁ ⟨hP, hB⟩ => ⟨hP, le_trans (bcCeil_goto c pc₁) hB⟩) bcCeil_goto
            ((MonoPT.seqM me1 me2).len_eq rfl)
            (MonoPT.vacuous fun c _ ⟨⟨_, _, _, _, hu2, hu4⟩, hcnd⟩ => by simp [condHolds, hu2, hu4] at hcnd)).len_eq rfl
    have mp3 : MonoPT (spec := spec) w M p (oC + 4 + 180 + 127 + 4 + 16) 4
        (fun c => BCInv K c ∧ ER3 c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S' + 1 + 256 + 1 ∧
          c.data.regs u1 = 2 - rc.chainKey.isSome.toNat)
        (fun c c' => (BCInv K c' ∧ ER3 c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S' + 1 + 256 + 1 ∧
          c'.data.mem (K.hp1 + 2) = 2 - rc.chainKey.isSome.toNat ∧
          c'.data.regs u1 = 2 - rc.chainKey.isSome.toNat ∧ c'.data.regs u4 = 2) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
      MonoPT.simple _ hp3 rfl fun c _ ⟨hI, hE, hA, hS, hu1⟩ _ => by
        have hm_eq : (execs (stScr 2 u1 ++ [.const u4 2]) c).data.mem = Function.update c.data.mem (K.hp1 + 2) (2 - rc.chainKey.isSome.toNat) := by
          det_simp [stScr, hI.2.2.1, hu1]
        refine ⟨⟨⟨bcInv_upd hI (by rw [execs_time]; omega) (by det_simp [stScr]) (by det_simp [stScr]) (by det_simp [stScr])
          (by det_simp [stScr]) (by det_simp [stScr]) (by det_simp [stScr])
          (by rw [hm_eq, Function.update_of_ne (by omega)]) (by rw [hm_eq, Function.update_of_ne (by omega)])
          (by rw [hm_eq, Function.update_of_ne (by omega)]) (fun z hz => by rw [hm_eq, Function.update_of_ne (by omega)]),
          ⟨by rw [hm_eq, Function.update_of_ne (by omega)]; exact hE.1, by rw [hm_eq, Function.update_of_ne (by omega)]; exact hE.2⟩,
          by det_simp [stScr, hA], by det_simp [stScr, hS], by rw [hm_eq, Function.update_self],
          by det_simp [stScr, hu1], by det_simp [stScr]⟩, by simp [BCCeil]; omega⟩, ?_⟩
        simp +decide only [stScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
          exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
          true_and, and_true, hI.2.2.1, execs_time, BCCeil]; omega
    exact (MonoPT.seqM (MonoPT.seqM mp1 mp2) mp3).len_eq rfl
  set S_mk := S' + 1 + 256 + (BitCodec.encode rc.chainKey).length
  have hS_mk_eq : S' + 1 + 256 + 1 + (if 2 - rc.chainKey.isSome.toNat = 0 then 544 else if 2 - rc.chainKey.isSome.toNat = 1 then 288 else 0) = S_mk := by
    dsimp only [S_mk]; rw [hck_len]; cases rc.chainKey <;> simp
  have s67 : MonoPT (spec := spec) w M p (oC + 4 + 180 + 127 + 24 + 312) 373 (fun c => BCInv K c ∧ ER3 c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S_mk)
      (fun c c' => SegB23Inv K tail c' ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
    obtain ⟨hbr, hbE, hj, _⟩ :=
      Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.blockAt_iteCode_parts hc7
    have hle_c7 : (rdBitCode ++ mkEmitLoop (oC + 661) ++ ([.const u5 1, .bin .add xS xS u5] : List (RAMInstr numRegs)) ++ rdBitCode).length = 354 := by simp
    have hlt_c7 : (([.const u1 0] : List (RAMInstr numRegs)) ++ stScr 3 u1 ++ rdBitCode).length = 13 := rfl
    rw [hle_c7] at hbr hj; rw [hlt_c7] at hj
    obtain ⟨he1, her1⟩ := blockAt_split_wp 9 (show BlockAt p _ (rdBitCode ++ (mkEmitLoop _ ++ ([.const u5 1, .bin .add xS xS u5] ++ rdBitCode))) by
      simpa [List.append_assoc] using hbE) rfl
    obtain ⟨he2, her2⟩ := blockAt_split_wp 334 her1 (by simp)
    obtain ⟨he3, he4⟩ := blockAt_split_wp 2 her2 rfl
    have hq_mk : q' + 3 + 2 * rc.messageKeys.length ≤ K.hp1 := by simp only [tblSize] at hq'; omega
    have s6 : MonoPT (spec := spec) w M p (oC + 4 + 180 + 127 + 24 + 312) 4 (fun c => BCInv K c ∧ ER3 c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S_mk)
        (fun c c' => (BCInv K c' ∧ ER3 c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S_mk ∧
          c'.data.regs u2 = 0 ∧ c'.data.regs u4 = 1) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
      MonoPT.simple _ hc6 rfl fun c _ ⟨hI, hE, hA, hS⟩ _ =>
        ⟨⟨⟨bcInv_upd hI (by rw [execs_time]; omega) (by det_simp [ldScr]) (by det_simp [ldScr]) (by det_simp [ldScr])
            (by det_simp [ldScr]) (by det_simp [ldScr]) (by det_simp [ldScr]) rfl rfl rfl (fun _ _ => rfl),
           hE, by det_simp [ldScr, hA], by det_simp [ldScr, hS], by det_simp [ldScr, hI.2.2.1, hE.2], by det_simp [ldScr]⟩,
          by simp [BCCeil]; omega⟩,
         by simp +decide only [ldScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
              exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
              true_and, and_true, hI.2.2.1, execs_time, BCCeil]; omega⟩
    have me12 : MonoPT (spec := spec) w M p (oC + 4 + 180 + 127 + 24 + 312 + 4 + 1) (9 + 334)
        (fun c => (BCInv K c ∧ ER3 c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S_mk ∧ c.data.regs u2 = 0 ∧ c.data.regs u4 = 1) ∧
          condHolds c (.eq u2 u4) = false)
        (fun c c' => (BCInv K c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S_mk + (BitCodec.encode rc.messageKeys).length - 1 ∧
          c'.data.mem (K.hp1 + 6) = q' + 3 + 2 * rc.messageKeys.length ∧ c'.data.mem (K.hp1 + 3) = 0) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
      MonoPT.seqM
        ((bc_rdBit_slice (spec := spec) (M := M) he1 hsl_mkb (K := K) (hKER3.of_sub (fun _ h => by simp [keepNone] at h))).mono
          (fun _ _ ⟨⟨hI, hE, hA, hS, _, _⟩, _⟩ => ⟨hI, hE, hA, hS⟩)
          (fun _ _ _ _ _ ⟨⟨hI', hE', hA', hS', hu3', hu4'⟩, hB'⟩ => ⟨⟨hI', hA', hS', hE'.1, hE'.2, hu3', hu4'⟩, hB'⟩)
          (fun _ _ _ _ _ _ => le_rfl))
        (mkEmitLoop_mono (spec := spec) (M := M) he2 rc.messageKeys (BitCodec.encode rest ++ tail) hmk_rc hq_mk hsl_mks)
    have me3 : MonoPT (spec := spec) w M p (oC + 4 + 180 + 127 + 24 + 312 + 4 + 1 + 9 + 334) 2
        (fun c => BCInv K c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S_mk + (BitCodec.encode rc.messageKeys).length - 1 ∧
          c.data.mem (K.hp1 + 6) = q' + 3 + 2 * rc.messageKeys.length ∧ c.data.mem (K.hp1 + 3) = 0)
        (fun c c' => (BCInv K c' ∧ (c'.data.mem (K.hp1 + 6) = q' + 3 + 2 * rc.messageKeys.length ∧ c'.data.mem (K.hp1 + 3) = 0) ∧
          c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S' + 1 + (BitCodec.encode rc).length) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
      MonoPT.simple _ he3 rfl fun c _ ⟨hI, hA, hS, hs6', hs3'⟩ _ =>
        ⟨⟨⟨bcInv_upd hI (by rw [execs_time]; omega) (by det_simp []) (by det_simp []) (by det_simp []) (by det_simp [])
            (by det_simp []) (by det_simp []) rfl rfl rfl (fun _ _ => rfl),
           ⟨hs6', hs3'⟩, by det_simp [hA], by det_simp [hS]; dsimp only [S_mk]; omega⟩, by simp [BCCeil]; omega⟩,
         noMemSimpleAll_instrsTouchedBelow _ (by decide) c⟩
    have me4 := bc_rdBit_slice (spec := spec) (M := M) he4 hsl_reb (K := K)
      (Extra := fun c => c.data.mem (K.hp1 + 6) = q' + 3 + 2 * rc.messageKeys.length ∧ c.data.mem (K.hp1 + 3) = 0)
      ⟨fun _ _ h => h, fun _ _ ⟨a, b⟩ _ hm1 _ _ =>
        ⟨(hm1 6 (by omega) (by omega)).trans a, (hm1 3 (by omega) (by omega)).trans b⟩⟩
    have s7 : MonoPT (spec := spec) w M p (oC + 4 + 180 + 127 + 24 + 312 + 4) 369
        (fun c => BCInv K c ∧ ER3 c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S_mk ∧ c.data.regs u2 = 0 ∧ c.data.regs u4 = 1)
        (fun c c' => SegB23Inv K tail c' ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
      (MonoPT.iteLe
        (Pre := fun c => BCInv K c ∧ ER3 c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S_mk ∧ c.data.regs u2 = 0 ∧ c.data.regs u4 = 1)
        (Post := fun c c' => SegB23Inv K tail c' ∧ BCCeil K c ≤ BCCeil K c') (B := BCCeil K)
        (.eq u2 u4) hbr hj (fun c pc' ⟨hI, hr⟩ => ⟨bcInv_goto c pc' hI, hr⟩)
        (fun c c' pc₁ pc₂ ⟨hL, hB⟩ => ⟨segB23Inv_goto c' pc₂ hL, le_trans (bcCeil_goto c pc₁) (le_trans hB (bcCeil_goto c' pc₂))⟩)
        (fun c c' pc₁ ⟨hL, hB⟩ => ⟨hL, le_trans (bcCeil_goto c pc₁) hB⟩) bcCeil_goto
        (((MonoPT.seqM (MonoPT.seqM me12 me3) me4).mono (fun _ _ h => h)
          (fun _ _ _ _ _ ⟨⟨hI', ⟨hs6', hs3'⟩, hA', hS', hu3', hu4'⟩, hB'⟩ =>
            ⟨⟨false, none, rest, q' + 3 + 2 * rc.messageKeys.length, S' + 1 + (BitCodec.encode rc).length,
              fun h => by simp at h, fun _ => rfl, by simp only [tblSize] at hq'; omega,
              by simpa using hrc_rest, by simpa using hsl_rest, hI', hA', hS', hs6', hs3',
              by simpa using hu3', hu4'⟩, hB'⟩) (fun _ _ _ _ _ _ => le_rfl)).len_eq rfl)
        (MonoPT.vacuous fun c _ ⟨⟨_, _, _, _, hu2, hu4⟩, hcnd⟩ => by simp [condHolds, hu2, hu4] at hcnd)).len_eq rfl
    exact (MonoPT.seq s6 s7 (by omega) (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h.2)
      (fun _ _ _ _ _ h1' h2' => ⟨h2'.1, le_trans h1'.2 h2'.2⟩)).len_eq rfl
  have s5' : MonoPT (spec := spec) w M p (oC + 4 + 180 + 127 + 24) 312
      (fun c => BCInv K c ∧ ER3 c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S' + 1 + 256 + 1 ∧
        c.data.mem (K.hp1 + 2) = 2 - rc.chainKey.isSome.toNat ∧
        c.data.regs u1 = 2 - rc.chainKey.isSome.toNat ∧ c.data.regs u4 = 2)
      (fun c c' => (BCInv K c' ∧ ER3 c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S_mk) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    (skCkLoop_mono (spec := spec) (M := M) hc5 hk_val hS_ck_end hKER3 hKER3_s2).mono
      (fun _ _ h => h) (fun _ _ _ _ _ ⟨⟨hI', hE', hA', hs'⟩, hB'⟩ => ⟨⟨hI', hE', hA', hS_mk_eq ▸ hs'⟩, hB'⟩) (fun _ _ _ _ _ _ => le_rfl)
  exact (MonoPT.seqM (MonoPT.seqM (MonoPT.seqM (MonoPT.seqM (MonoPT.seqM s1 s2)
    (bc_emitPack3Raw32 hc3 hS257 hKER3)) s4) s5') s67).len_eq (len' := 1020) rfl

private theorem segB23_mono {K : BCParam w} {o q S_sc : Nat} {scOpt : Option SenderChain}
    {rcs : List ReceiverChain} {tail : List Bool}
    (hb : BlockAt p o (segB23Code o)) (hq : q + tblSize rcs ≤ K.hp1)
    (hrc : RcTableAt K.m1 q (S_sc + (BitCodec.encode scOpt).length) rcs)
    (hsl : SliceAt w K.m1 K.a_g K.hp1 S_sc (BitCodec.encode scOpt ++ (BitCodec.encode rcs ++ tail))) :
    MonoPT (spec := spec) w M p o 1056
      (fun c => BCInv K c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S_sc ∧ c.data.mem (K.hp1 + 6) = q)
      (fun _ _ => True) (BCCeil K) := by
  have hw := K.hw; have hC := K.hC
  obtain ⟨hb0, hbr0⟩ := blockAt_split_wp 9 (show BlockAt p o (rdBitCode ++ ([.const u5 1, .bin .add xS xS u5] ++
    (iteCode (.eq u3 u4) ([.const u1 1] ++ stScr 3 u1 ++ [.const u3 1, .const u4 0])
      ([.const u1 0] ++ stScr 3 u1 ++ rdBitCode) (o + 11) ++
     (chainLoop (o + 32) ++ [.const u5 1, .bin .add xS xS u5])))) by
    simpa [segB23Code, List.append_assoc] using hb) rfl
  obtain ⟨hb1, hbr1⟩ := blockAt_split_wp 2 hbr0 rfl
  obtain ⟨hb2, hbr2⟩ := blockAt_split_wp 21 hbr1 (by simp)
  obtain ⟨hbLoop, hbEnd⟩ := blockAt_split_wp 1022 hbr2 (by simp)
  -- Init: rdBitCode ; xS += 1 ; iteCode -> SegB23Inv K tail
  obtain ⟨r0, hsl0⟩ := SliceAt.of_opt hsl
  have m01 : MonoPT (spec := spec) w M p o 11
      (fun c => BCInv K c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S_sc ∧ c.data.mem (K.hp1 + 6) = q)
      (fun c c' => (BCInv K c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S_sc + 1 ∧
        c'.data.mem (K.hp1 + 6) = q ∧ c'.data.regs u3 = scOpt.isSome.toNat ∧ c'.data.regs u4 = 0) ∧
        BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    (MonoPT.seqM
      ((bc_rdBit_slice (spec := spec) (M := M) hb0 hsl0 (K := K) (Extra := fun c => c.data.mem (K.hp1 + 6) = q)
        ⟨fun _ _ h => h, fun _ _ h _ hm1 _ _ => (hm1 6 (by omega) (by omega)).trans h⟩).mono
        (fun _ _ ⟨hI, hA, hS, hs6⟩ => ⟨hI, hs6, hA, hS⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))
      (MonoPT.simple _ hb1 rfl fun c _ ⟨hI, hs6, hA, hS, hu3, hu4⟩ _ =>
        ⟨⟨⟨bcInv_upd hI (by rw [execs_time]; omega) (by det_simp []) (by det_simp []) (by det_simp []) (by det_simp [])
            (by det_simp []) (by det_simp []) rfl rfl rfl (fun _ _ => rfl),
           by det_simp [hA], by det_simp [hS], hs6, by det_simp [hu3], by det_simp [hu4]⟩, by simp [BCCeil]; omega⟩,
         noMemSimpleAll_instrsTouchedBelow _ (by decide) c⟩)).len_eq rfl
  have m2 : MonoPT (spec := spec) w M p (o + 11) 21
      (fun c => BCInv K c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S_sc + 1 ∧
        c.data.mem (K.hp1 + 6) = q ∧ c.data.regs u3 = scOpt.isSome.toNat ∧ c.data.regs u4 = 0)
      (fun c c' => SegB23Inv K tail c' ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
    obtain ⟨hbr, hbE, hj, hbT⟩ :=
      Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.blockAt_iteCode_parts hb2
    refine (MonoPT.iteLe (.eq u3 u4) hbr hj
      (fun c pc' ⟨hI, hr⟩ => ⟨bcInv_goto c pc' hI, hr⟩)
      (fun c c' pc₁ pc₂ ⟨hL, hB⟩ => ⟨segB23Inv_goto c' pc₂ hL, le_trans (bcCeil_goto c pc₁) (le_trans hB (bcCeil_goto c' pc₂))⟩)
      (fun c c' pc₁ ⟨hL, hB⟩ => ⟨hL, le_trans (bcCeil_goto c pc₁) hB⟩) bcCeil_goto ?_ ?_).len_eq rfl
    · cases scOpt with
      | none => exact MonoPT.vacuous fun c _ ⟨⟨_, _, _, _, hu3, hu4⟩, hcnd⟩ => by simp [condHolds, hu3, hu4] at hcnd
      | some sc =>
        exact MonoPT.simple _ hbE rfl fun c _ ⟨⟨hI, hA, hS, hs6, _, _⟩, _⟩ _ => by
          let ecode : List (RAMInstr numRegs) := [.const u1 1] ++ stScr 3 u1 ++ [.const u3 1, .const u4 0]
          have hm_eq : (execs ecode c).data.mem = Function.update c.data.mem (K.hp1 + 3) 1 := by det_simp [ecode, stScr, hI.2.2.1]
          have hsl' : SliceAt w K.m1 K.a_g K.hp1 (S_sc + 1) (BitCodec.encode sc ++ (BitCodec.encode rcs ++ tail)) := by
            rw [encode_opt_some, List.append_assoc] at hsl; simpa [List.append_assoc] using hsl.right
          have hrc' : RcTableAt K.m1 q (S_sc + 1 + (BitCodec.encode sc).length) rcs := by
            rw [encode_opt_some] at hrc; simpa [Nat.add_assoc, Nat.add_comm 1] using hrc
          refine ⟨⟨⟨true, some sc, rcs, q, S_sc + 1, fun _ => by simp, fun h => by simp at h, hq, hrc', hsl',
            bcInv_upd hI (by rw [execs_time]; omega) (by det_simp [stScr]) (by det_simp [stScr]) (by det_simp [stScr])
              (by det_simp [stScr]) (by det_simp [stScr]) (by det_simp [stScr])
              (by rw [hm_eq, Function.update_of_ne (by omega)]) (by rw [hm_eq, Function.update_of_ne (by omega)])
              (by rw [hm_eq, Function.update_of_ne (by omega)]) (fun z hz => by rw [hm_eq, Function.update_of_ne (by omega)]),
            by det_simp [stScr, hA], by det_simp [stScr, hS], by rw [hm_eq, Function.update_of_ne (by omega)]; exact hs6,
            by rw [hm_eq, Function.update_self]; rfl, by det_simp [stScr], by det_simp [stScr]⟩, by simp [BCCeil]; omega⟩, ?_⟩
          simp +decide only [stScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
            exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
            true_and, and_true, hI.2.2.1, execs_time, BCCeil]; omega
    · cases scOpt with
      | some sc => exact MonoPT.vacuous fun c _ ⟨⟨_, _, _, _, hu3, hu4⟩, hcnd⟩ => by simp [condHolds, hu3, hu4] at hcnd
      | none =>
        obtain ⟨hbT1, hbT2⟩ := blockAt_split_wp 4 (show BlockAt p _ (([.const u1 0] ++ stScr 3 u1) ++ rdBitCode) by
          simpa [List.append_assoc] using hbT) rfl
        have hsl' : SliceAt w K.m1 K.a_g K.hp1 (S_sc + 1) (BitCodec.encode rcs ++ tail) := by
          rw [encode_opt_none] at hsl; simpa using hsl.right
        obtain ⟨r1, hsl1⟩ := SliceAt.of_list hsl'
        have hrc' : RcTableAt K.m1 q (S_sc + 1) rcs := by rw [encode_opt_none] at hrc; simpa using hrc
        have mt1 : MonoPT (spec := spec) w M p (o + 11 + 6 + 2) 4
            (fun c => (BCInv K c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS = S_sc + 1 ∧
              c.data.mem (K.hp1 + 6) = q ∧ c.data.regs u3 = (none : Option SenderChain).isSome.toNat ∧
              c.data.regs u4 = 0) ∧ condHolds c (.eq u3 u4) = true)
            (fun c c' => (BCInv K c' ∧ (c'.data.mem (K.hp1 + 6) = q ∧ c'.data.mem (K.hp1 + 3) = 0) ∧
              c'.data.regs xA = K.a_g ∧ c'.data.regs xS = S_sc + 1) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
          MonoPT.simple _ hbT1 rfl fun c _ ⟨⟨hI, hA, hS, hs6, _, _⟩, _⟩ _ => by
            let t1code : List (RAMInstr numRegs) := [.const u1 0] ++ stScr 3 u1
            have hm_eq : (execs t1code c).data.mem = Function.update c.data.mem (K.hp1 + 3) 0 := by det_simp [t1code, stScr, hI.2.2.1]
            refine ⟨⟨⟨bcInv_upd hI (by rw [execs_time]; omega) (by det_simp [stScr]) (by det_simp [stScr]) (by det_simp [stScr])
              (by det_simp [stScr]) (by det_simp [stScr]) (by det_simp [stScr])
              (by rw [hm_eq, Function.update_of_ne (by omega)]) (by rw [hm_eq, Function.update_of_ne (by omega)])
              (by rw [hm_eq, Function.update_of_ne (by omega)]) (fun z hz => by rw [hm_eq, Function.update_of_ne (by omega)]),
              ⟨by rw [hm_eq, Function.update_of_ne (by omega)]; exact hs6, by rw [hm_eq, Function.update_self]⟩,
              by det_simp [stScr, hA], by det_simp [stScr, hS]⟩, by simp [BCCeil]; omega⟩, ?_⟩
            simp +decide only [stScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
              exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
              true_and, and_true, hI.2.2.1, execs_time, BCCeil]; omega
        have mt2 := bc_rdBit_slice (spec := spec) (M := M) hbT2 hsl1 (K := K)
          (Extra := fun c => c.data.mem (K.hp1 + 6) = q ∧ c.data.mem (K.hp1 + 3) = 0)
          ⟨fun _ _ h => h, fun _ _ ⟨a, b⟩ _ hm1 _ _ =>
            ⟨(hm1 6 (by omega) (by omega)).trans a, (hm1 3 (by omega) (by omega)).trans b⟩⟩
        exact (MonoPT.seq mt1 mt2 (by omega) (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h.2)
          (fun _ _ _ _ _ h1' ⟨⟨hI', ⟨hs6', hs3'⟩, hA', hS', hu3', hu4'⟩, hB'⟩ =>
            ⟨⟨false, none, rcs, q, S_sc + 1, fun h => by simp at h, fun _ => rfl, hq, by simpa using hrc',
              by simpa using hsl', hI', hA', hS', hs6', hs3', by simpa using hu3', hu4'⟩, le_trans h1'.2 hB'⟩)).len_eq rfl
  -- Main chainLoop (1022)
  have mLoop : MonoInv (spec := spec) w M p (o + 32) 1022 (SegB23Inv K tail) (BCCeil K) :=
    MonoInv.rawWhileCondLe hbLoop (lb := 1020) (by simp) (by omega) segB23Inv_goto bcCeil_goto fun hbB => by
      intro T c c' hpc ⟨⟨isSc, scOpt', rcs', q', S', hTsc, hFsc, hq', hrc', hsl', hI, hA, hS, hs6, hs3, hu3, hu4⟩, hcnd⟩ hc'
      cases isSc with
      | true =>
        rcases scOpt' with _ | sc
        · exact absurd rfl (hTsc rfl)
        exact segB23_sender_step (spec := spec) (M := M) hbB hq' hrc' hsl' T c c' hpc ⟨hI, ⟨hs6, hs3⟩, hA, hS⟩ hc'
      | false =>
        have hsc_none : scOpt' = none := hFsc rfl
        subst hsc_none
        rcases rcs' with _ | ⟨rc, rest⟩
        · simp [condHolds, hu3, hu4] at hcnd
        exact segB23_recv_step (spec := spec) (M := M) hbB hq' (by simpa using hrc') (by simpa using hsl') T c c' hpc
          ⟨hI, ⟨hs6, hs3⟩, hA, hS⟩ hc'
  have mEnd : MonoPT (spec := spec) w M p (o + 1054) 2 (SegB23Inv K tail)
      (fun c c' => BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ hbEnd rfl fun c _ _ _ => ⟨by simp [BCCeil]; omega, noMemSimpleAll_instrsTouchedBelow _ (by decide) c⟩
  exact (MonoPT.seqM_true (MonoPT.seqM (MonoPT.seqM m01 m2) mLoop) mEnd).len_eq rfl



private def codeB4a : List (RAMInstr numRegs) :=
  ([.const u1 0] ++ stScr 3 u1 ++ [.const u4 2]) ++ b4EkLoop 5 ++ b4Field14Code 602

set_option maxRecDepth 8192 in
private theorem chk_B4a :
    dcCheck (specBC false false false false true keepNone allow03) codeB4a (fun pc => decide (pc != 5)) = true := by decide

set_option maxRecDepth 2048 in
private theorem chk_B4b :
    dcCheck (specBC false false true true false keepNone allow036) (b4Field15Code 0) = true := by decide

private theorem segB4_mono {K : BCParam w} {o S_pend : Nat} (hb : BlockAt p o (segB4Code o))
    (hSp : K.a_g + (S_pend + 1) / w + 20 < K.hp1 + K.C0) :
    MonoPT (spec := spec) w M p o 1065 (fun c => BCInv K c ∧ c.data.regs xS = S_pend)
      (fun _ _ => True) (BCCeil K) := by
  have hC := K.hC
  obtain ⟨h0, hr0⟩ := blockAt_split_wp 5 (show BlockAt p o
    (([.const u5 1, .bin .add xS xS u5] ++ stScr 2 xS) ++
     ((([.const u1 0] ++ stScr 3 u1 ++ [.const u4 2]) ++ b4EkLoop (o + 10) ++ b4Field14Code (o + 607)) ++
      b4Field15Code (o + 899))) by simpa [segB4Code, List.append_assoc] using hb) rfl
  obtain ⟨hA, hB⟩ := blockAt_split_wp 894 hr0 (by simp)
  have s0 : MonoPT (spec := spec) w M p o 5 (fun c => BCInv K c ∧ c.data.regs xS = S_pend)
      (fun c c' => (BCInv K c' ∧ c'.data.mem (K.hp1 + 2) = S_pend + 1) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ h0 rfl fun c _ ⟨hI, hS⟩ _ => by
      let c0 : List (RAMInstr numRegs) := [.const u5 1, .bin .add xS xS u5] ++ stScr 2 xS
      have hm_eq : (execs c0 c).data.mem = Function.update c.data.mem (K.hp1 + 2) (S_pend + 1) := by
        det_simp [c0, stScr, hI.2.2.1, hS]
      refine ⟨⟨⟨bcInv_upd hI (by rw [execs_time]; omega) (by det_simp [stScr]) (by det_simp [stScr])
        (by det_simp [stScr]) (by det_simp [stScr]) (by det_simp [stScr]) (by det_simp [stScr])
        (by rw [hm_eq, Function.update_of_ne (by omega)]) (by rw [hm_eq, Function.update_of_ne (by omega)])
        (by rw [hm_eq, Function.update_of_ne (by omega)]) (fun z hz => by rw [hm_eq, Function.update_of_ne (by omega)]),
        by rw [hm_eq, Function.update_self]⟩, by simp [BCCeil]; omega⟩, ?_⟩
      simp +decide only [stScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
        exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
        true_and, and_true, hI.2.2.1, execs_time, BCCeil]; omega
  have sA : MonoInv (spec := spec) w M p (o + 5) 894 (fun c => BCInv K c ∧ c.data.mem (K.hp1 + 2) = S_pend + 1) (BCCeil K) :=
    (bc_dcCheck (aMax := K.hp0) (S0 := 0) (keepXA := fun pc => decide (pc != 5))
      (Extra := fun c => c.data.mem (K.hp1 + 2) = S_pend + 1) codeB4a
      (by rw [codeB4a, shiftCode_b4a]; simpa only [Nat.add_assoc] using hA)
      (by have h1 : (b4EkLoop 5).length = 597 := by simp
          have h2 : (b4Field14Code 602).length = 292 := by simp
          simp [codeB4a, stScr, h1, h2]) chk_B4a
      (by have := K.h01; simp; omega) (fun h => by cases h)
      (fun _ => ⟨by have := K.hEk; omega, by have := K.hKem; omega⟩) ⟨rfl, rfl, rfl⟩
      (fun _ _ h2 _ hfw _ _ => (hfw ⟨2, by decide⟩ rfl).trans h2)).mono
      (fun _ _ ⟨hI, h2⟩ => ⟨hI, h2, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩)
      (fun _ _ _ _ _ ⟨⟨hI', h2', _, _⟩, hB'⟩ => ⟨⟨hI', h2'⟩, hB'⟩) (fun _ _ _ _ _ _ => le_rfl)
  have sB : MonoPT (spec := spec) w M p (o + 899) 166 (fun c => BCInv K c ∧ c.data.mem (K.hp1 + 2) = S_pend + 1)
      (fun c c' => BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    (bc_dcCheck (aMax := K.a_g) (S0 := S_pend + 1) (keepXA := fun _ => true) (Extra := fun _ => True)
      (b4Field15Code 0) (by simpa [shiftCode_b4b] using hB) (by simp) chk_B4b hSp
      (fun _ => le_rfl) (fun h => by cases h) ⟨rfl, rfl, rfl⟩ (fun _ _ _ _ _ _ _ => trivial)).mono
      (fun _ _ ⟨hI, h2⟩ => ⟨hI, trivial, (fun h => by cases h), (fun h => by cases h), (fun _ => by omega)⟩)
      (fun _ _ _ _ _ h => h.2) (fun _ _ _ _ _ _ => le_rfl)
  exact (MonoPT.seqM_true (MonoPT.seqM s0 sA) sB).len_eq rfl

private theorem rcsIoSum_le_ghostStIo (g : GhostState Bytes) :
    rcsIoSum g.session.receiverChains ≤ ghostStIo g := by
  have hsum : ∀ rcs : List ReceiverChain,
      rcsIoSum rcs = (rcs.map fun rc => 8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum := by
    intro rcs; induction rcs with
    | nil => rfl
    | cons rc rcs ih => simp [rcsIoSum, ih]
  unfold ghostStIo; rw [hsum]; omega

private theorem stageB_pt {ℓ : Nat} {Pt : Type} (o : Nat) (hb : BlockAt p o (stageBCode o))
    (fp hp0 hb0 q0 pGhost pEk pKem B0 : Nat) (m1 : Nat → Nat)
    (regIdA regIdB bobRemoteRegId : BitVec 32)
    (hdr : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) (g : GhostState Bytes)
    (hw : 64 ≤ w) (hhb1 : hb0 ≤ hp0 + 16 + tblSize g.session.receiverChains)
    (hfhB : Fits w (hp0 + 16 + tblSize g.session.receiverChains + 108020))
    (hbEk : BlobAt w m1 hb0 (hp0 + 16 + tblSize g.session.receiverChains) pEk (BitCodec.encode (ofU8 hdr.2.1)))
    (hfEk : Fits w (9 * (ofU8 hdr.2.1).length + 1)) (hEk_lt : pEk + 1 < hp0)
    (hbKem : BlobAt w m1 hb0 (hp0 + 16 + tblSize g.session.receiverChains) pKem (BitCodec.encode (ofU8 hdr.2.2.2.2.2)))
    (hfKem : Fits w (9 * (ofU8 hdr.2.2.2.2.2).length + 1)) (hKem_lt : pKem + 1 < hp0)
    (hbGhost : BlobAt w m1 hb0 (hp0 + 16 + tblSize g.session.receiverChains) pGhost (BitCodec.encode g))
    (hfGhost : Fits w (BitCodec.encode g).length) (ha_le : pGhost + 1 ≤ hp0)
    (hRcTbl : RcTableAt m1 (hp0 + 16)
      (1 + 288 + (match g.session.remoteIdentity with | none => 1 | some _ => 257) +
        288 + (BitCodec.encode g.session.senderChain).length)
      g.session.receiverChains)
    (hB : hp0 + 16 + tblSize g.session.receiverChains + 29_520_000 + 775 * ghostStIo g ≤ B0) :
    let hp1 := hp0 + 16 + tblSize g.session.receiverChains
    let a_g := pGhost + 1
    let ek := ofU8 hdr.2.1
    let kem := ofU8 hdr.2.2.2.2.2
    let ek32 := ek.take 32 ++ List.replicate (32 - ek.length) 0#8
    let kem1568 := kem.take 1568 ++ List.replicate (1568 - kem.length) 0#8
    let spkU := hdr.2.2.1.toNat
    let opkOpt := hdr.2.2.2.1.map UInt32.toNat
    let pqspkU := hdr.2.2.2.2.1.toNat
    let totLen := (sessWireBody regIdA.toNat regIdB.toNat bobRemoteRegId.toNat
      spkU pqspkU opkOpt ek32 kem1568 g).length
    let isB := partyToBool g.party
    let mode := if !g.session.pendingPreKey then 0 else if isB then 1 else 2
    let remReg := if isB then bobRemoteRegId.toNat else regIdB.toNat
    let locReg := if isB then regIdB.toNat else regIdA.toNat
    let remBits := match g.session.remoteIdentity with | none => 1 | some _ => 257
    let S_rcs := 1 + 288 + remBits + 288 + (BitCodec.encode g.session.senderChain).length
    let S_ep := S_rcs + (BitCodec.encode g.session.receiverChains).length + 1 +
      9 * g.session.pqRatchetState.length + 1
    let wireBytes := encodeRecordUnderExtras
      (e2eRecordExtras regIdA regIdB bobRemoteRegId (hdrOfV hdr)) g
    BlockPostTouched (spec := spec) w M p o 2661
      (fun c => RecOutSt w fp hp1 m1 q0 isB [] c ∧
        c.data.regs xA = a_g ∧ c.data.regs xS = 1 ∧
        c.data.mem (hp1 + 1) = a_g ∧ c.data.mem (hp1 + 3) = totLen ∧
        c.data.mem (hp1 + 4) = pEk ∧ c.data.mem (hp1 + 5) = pKem ∧
        c.data.mem (hp1 + 6) = hp0 + 16 ∧ c.data.mem (hp1 + 8) = mode ∧
        c.data.mem (hp1 + 9) = remReg ∧ c.data.mem (hp1 + 10) = locReg ∧
        c.data.mem (hp1 + 11) = spkU ∧
        c.data.mem (hp1 + 12) = (if opkOpt.isSome then 1 else 0) ∧
        c.data.mem (hp1 + 13) = opkOpt.getD 0 ∧ c.data.mem (hp1 + 14) = pqspkU)
      (fun c c' => RecOutSt w fp hp1 m1 q0 isB wireBytes c' ∧
        KeepCore hp1 c c' ∧ c'.data.regs xA = a_g ∧ c'.data.regs xS = S_ep)
      (fun _ => B0) := by
  let hp1 := hp0 + 16 + tblSize g.session.receiverChains
  let a_g := pGhost + 1
  let ek := ofU8 hdr.2.1; let kem := ofU8 hdr.2.2.2.2.2
  let ek32 := ek.take 32 ++ List.replicate (32 - ek.length) 0#8
  let kem1568 := kem.take 1568 ++ List.replicate (1568 - kem.length) 0#8
  let spkU := hdr.2.2.1.toNat; let opkOpt := hdr.2.2.2.1.map UInt32.toNat; let pqspkU := hdr.2.2.2.2.1.toNat
  let totLen := (sessWireBody regIdA.toNat regIdB.toNat bobRemoteRegId.toNat spkU pqspkU opkOpt ek32 kem1568 g).length
  let isB := partyToBool g.party
  let mode := if !g.session.pendingPreKey then 0 else if isB then 1 else 2
  let remReg := if isB then bobRemoteRegId.toNat else regIdB.toNat
  let locReg := if isB then regIdB.toNat else regIdA.toNat
  let remBits := match g.session.remoteIdentity with | none => 1 | some _ => 257
  let S_sc := 1 + 288 + remBits + 288
  let S_rcs := S_sc + (BitCodec.encode g.session.senderChain).length
  let S_pend := S_rcs + (BitCodec.encode g.session.receiverChains).length
  have hrem_enc : (BitCodec.encode g.session.remoteIdentity).length = remBits := by
    dsimp only [remBits]; cases g.session.remoteIdentity <;> simp [encode_opt_none, encode_opt_some, encode_idKey_len]
  have hsl0 : SliceAt w m1 a_g hp1 0 (BitCodec.encode g) := SliceAt.of_blob (by omega) hbGhost hfGhost
  rw [encode_ghostState_eq] at hsl0
  have hsl1 := hsl0.right; simp only [List.length_singleton, Nat.zero_add] at hsl1
  have hsl2 : SliceAt w m1 a_g hp1 S_sc (BitCodec.encode g.session.senderChain ++ (BitCodec.encode g.session.receiverChains ++
      ([g.session.pendingPreKey] ++ ((fl g.session.pqRatchetState ++ [false]) ++ (BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs))))) := by
    simpa [S_sc, encode_bv_length, encode_idKey_len, hrem_enc, Nat.add_assoc] using hsl1.right.right.right.right.right
  have hsl3 := hsl2.right
  have hsl4 := hsl3.right
  have hSp_lt : a_g + (S_pend + 1) / w + 20 < hp1 + 110_000 := by
    have := hsl4.2.1 (S_pend + 1) (by simp only [List.length_append, List.length_singleton]; omega); omega
  let hmkK (t0 : Nat) : BCParam w :=
    { fp := fp, hp0 := hp0, hp1 := hp1, a_g := a_g, pEk := pEk, pKem := pKem, t0 := t0,
      P0 := 6_912_001, C0 := 110_000, m1 := m1, hw := hw, h01 := by omega, ha := ha_le,
      hEk := hEk_lt, hKem := hKem_lt, hC := by decide }
  have hRec_to_BC : ∀ (t0 : Nat) (xs : List (BitVec 8)) (c : RAMCfg numRegs),
      c.time = t0 → RecOutSt w fp hp1 m1 q0 isB xs c →
      c.data.mem (hp1 + 1) = a_g → c.data.mem (hp1 + 4) = pEk → c.data.mem (hp1 + 5) = pKem →
      BCInv (hmkK t0) c := fun t0 xs c ht hR hm1 hm4 hm5 =>
    ⟨by dsimp only [hmkK]; omega, hR.1.2.1, hR.1.2.2.1, hR.1.2.2.2.1, hR.1.2.2.2.2.1, hR.1.2.2.2.2.2.2.1,
     by dsimp only [hmkK]; rw [hR.1.2.2.2.2.2.2.2.1]; simp only [List.length_cons, fl_length, recCapBytes]
        have : (xs.take 768000).length ≤ 768000 := List.length_take_le _ _; omega,
     hm1, hm4, hm5, hR.1.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨hbB0, hbr0⟩ := blockAt_split_wp 68 (show BlockAt p o (segB0Code o ++ (segB1Code (o + 68) ++
    (segB23Code (o + 540) ++ segB4Code (o + 1596)))) by simpa [stageBCode, List.append_assoc] using hb) (by simp)
  obtain ⟨hb1, hbr1⟩ := blockAt_split_wp 472 hbr0 (by simp)
  obtain ⟨hb23, hb4⟩ := blockAt_split_wp 1056 hbr1 (by simp)
  -- Helper: lift any DetB + time-param MonoPT to BlockPostTouched with bound B0
  have hLift : ∀ {o' len t : Nat} {Pre : RAMCfg numRegs → Prop} {gF : RAMCfg numRegs → RAMCfg numRegs}
      {Post : RAMCfg numRegs → RAMCfg numRegs → Prop},
      MacroExtDet.DetB (spec := spec) w M p o' len Pre gF Post t →
      (∀ t0, ∃ (PM : RAMCfg numRegs → RAMCfg numRegs → Prop),
        MonoPT (spec := spec) w M p o' len (fun c => c.time = t0 ∧ Pre c) PM (BCCeil (hmkK t0))) →
      hp1 + 110_000 + t ≤ B0 →
      BlockPostTouched (spec := spec) w M p o' len Pre Post (fun _ => B0) := fun hd hm ht =>
    BlockPostTouched.param (fun c => c.time) fun t0 => by
      obtain ⟨PM, hm0⟩ := hm t0
      exact MonoPT.toBPT_of_detB_time (hd.mono' (fun _ h => h.2) (fun _ _ _ h => h) le_rfl) hm0
        (fun _ _ h => h) (fun c c' _ ⟨ht0, _⟩ _ _ htime => by simp only [BCCeil, hmkK]; omega)
  -- Segment B0
  obtain ⟨_, hd0⟩ := segB0_det (spec := spec) (M := M) o hbB0 fp hp1 a_g totLen 1 m1 q0 isB hw hfhB
  let P0 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp1 m1 q0 isB [] c ∧
    c.data.regs xA = a_g ∧ c.data.regs xS = 1 ∧ c.data.mem (hp1 + 1) = a_g ∧ c.data.mem (hp1 + 3) = totLen ∧
    c.data.mem (hp1 + 4) = pEk ∧ c.data.mem (hp1 + 5) = pKem ∧ c.data.mem (hp1 + 6) = hp0 + 16 ∧
    c.data.mem (hp1 + 8) = mode ∧ c.data.mem (hp1 + 9) = remReg ∧ c.data.mem (hp1 + 10) = locReg ∧
    c.data.mem (hp1 + 11) = spkU ∧ c.data.mem (hp1 + 12) = (if opkOpt.isSome then 1 else 0) ∧
    c.data.mem (hp1 + 13) = opkOpt.getD 0 ∧ c.data.mem (hp1 + 14) = pqspkU
  let xs0 := 0x0a#8 :: Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord.leb (totLen % 2 ^ 64)
  have pt0 := hLift (hd0.mono' (Pre' := P0) (Q' := fun c c' => RecOutSt w fp hp1 m1 q0 isB xs0 c' ∧ KeepScr1 hp1 c c' ∧
      c'.data.regs xA = a_g ∧ c'.data.regs xS = 1)
    (fun _ h => ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.1⟩) (fun _ _ _ h => h) le_rfl)
    (fun t0 => ⟨_, (segB0_mono hbB0 (bcKeep_true hp1 keepS)).mono
      (fun c _ ⟨ht, hP⟩ => ⟨hRec_to_BC t0 [] c ht hP.1 hP.2.2.2.1 hP.2.2.2.2.2.1 hP.2.2.2.2.2.2.1, trivial⟩)
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl)⟩) (by omega)
  -- Segment B1
  obtain ⟨_, hd1⟩ := segB1_det (spec := spec) (M := M) (o + 68) hb1 fp hp1 a_g 1 m1 q0 isB
    g.session.sessionVersion g.session.previousCounter g.session.localIdentity g.session.remoteIdentity
    g.session.rootKey _ xs0 hw hfhB hsl1
  have hrb_eq : (if g.session.remoteIdentity.isSome then 257 else 1) = remBits := by
    dsimp only [remBits]; cases g.session.remoteIdentity <;> rfl
  let P1 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp1 m1 q0 isB xs0 c ∧
    c.data.regs xA = a_g ∧ c.data.regs xS = 1 ∧ c.data.mem (hp1 + 1) = a_g ∧
    c.data.mem (hp1 + 4) = pEk ∧ c.data.mem (hp1 + 5) = pKem ∧ c.data.mem (hp1 + 6) = hp0 + 16 ∧
    c.data.mem (hp1 + 8) = mode ∧ c.data.mem (hp1 + 9) = remReg ∧ c.data.mem (hp1 + 10) = locReg ∧
    c.data.mem (hp1 + 11) = spkU ∧ c.data.mem (hp1 + 12) = (if opkOpt.isSome then 1 else 0) ∧
    c.data.mem (hp1 + 13) = opkOpt.getD 0 ∧ c.data.mem (hp1 + 14) = pqspkU
  let outB1 : List (BitVec 8) :=
    u32Fld 0x08#8 g.session.sessionVersion.toNat ++
    ([0x12#8, 0x21#8, 0x05#8] ++ g.session.localIdentity.publicKey.bytes.toList) ++
    ((g.session.remoteIdentity.map fun r => [0x1a#8, 0x21#8, 0x05#8] ++ r.publicKey.bytes.toList).getD []) ++
    ([0x22#8, 0x20#8] ++ keyToBytes32 g.session.rootKey) ++
    u32Fld 0x28#8 g.session.previousCounter.toNat
  let xs1 := xs0 ++ outB1
  have pt1 := hLift (hd1.mono' (Pre' := P1) (Q' := fun c c' => RecOutSt w fp hp1 m1 q0 isB xs1 c' ∧
      KeepNo3 hp1 c c' ∧ c'.data.regs xA = a_g ∧ c'.data.regs xS = (1 + 288 + if g.session.remoteIdentity.isSome then 257 else 1) + 288)
    (fun _ h => ⟨h.1, h.2.2.2.1, h.2.1, h.2.2.1⟩) (fun _ _ _ h => h) le_rfl)
    (fun t0 => ⟨_, (segB1_mono (K := hmkK t0) hb1).mono
      (fun c _ ⟨ht, hP⟩ => ⟨hRec_to_BC t0 xs0 c ht hP.1 hP.2.2.2.1 hP.2.2.2.2.1 hP.2.2.2.2.2.1, hP.2.1, by rw [hP.2.2.1]; omega⟩)
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl)⟩) (by omega)
  -- Segment B23
  obtain ⟨_, hd23⟩ := segB23_det (spec := spec) (M := M) (o + 540) hb23 fp hp1 a_g (hp0 + 16) S_sc
    g.session.senderChain g.session.receiverChains _ m1 q0 isB xs1 hw hfhB (by dsimp only [hp1]; omega) hRcTbl hsl2
  let P23 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp1 m1 q0 isB xs1 c ∧
    c.data.regs xA = a_g ∧ c.data.regs xS = S_sc ∧ c.data.mem (hp1 + 1) = a_g ∧
    c.data.mem (hp1 + 4) = pEk ∧ c.data.mem (hp1 + 5) = pKem ∧ c.data.mem (hp1 + 6) = hp0 + 16 ∧
    c.data.mem (hp1 + 8) = mode ∧ c.data.mem (hp1 + 9) = remReg ∧ c.data.mem (hp1 + 10) = locReg ∧
    c.data.mem (hp1 + 11) = spkU ∧ c.data.mem (hp1 + 12) = (if opkOpt.isSome then 1 else 0) ∧
    c.data.mem (hp1 + 13) = opkOpt.getD 0 ∧ c.data.mem (hp1 + 14) = pqspkU
  have hrcs_le := rcsIoSum_le_ghostStIo g
  let outB23 : List (BitVec 8) :=
    scWireOut g.session.senderChain ++
    (g.session.receiverChains.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten
  let xs2 := xs1 ++ outB23
  have pt23 := hLift (hd23.mono' (Pre' := P23) (Q' := fun c c' => RecOutSt w fp hp1 m1 q0 isB xs2 c' ∧
      KeepCore hp1 c c' ∧ c'.data.regs xA = a_g ∧ c'.data.regs xS = S_pend)
    (fun _ h => ⟨h.1, h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.1, h.2.2.1⟩) (fun _ _ _ h => h) le_rfl)
    (fun t0 => ⟨_, (segB23_mono (K := hmkK t0) hb23 (by dsimp only [hmkK, hp1]; omega) hRcTbl hsl2).mono
      (fun c _ ⟨ht, hP⟩ => ⟨hRec_to_BC t0 xs1 c ht hP.1 hP.2.2.2.1 hP.2.2.2.2.1 hP.2.2.2.2.2.1, hP.2.1, hP.2.2.1, hP.2.2.2.2.2.2.1⟩)
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl)⟩)
    (by have : recCapBytes = 768000 := rfl; omega)
  -- Segment B4
  have hopk_lt : ∀ u, opkOpt = some u → u < 2 ^ 32 := by
    intro u hu; dsimp only [opkOpt] at hu; rcases ho : hdr.2.2.2.1 with _ | v
    · simp [ho] at hu
    · simp only [ho, Option.map_some, Option.some.injEq] at hu; exact hu ▸ v.toBitVec.isLt
  have hremR_lt : remReg < 2 ^ 32 := by dsimp only [remReg]; cases isB <;> [exact regIdB.isLt; exact bobRemoteRegId.isLt]
  have hlocR_lt : locReg < 2 ^ 32 := by dsimp only [locReg]; cases isB <;> [exact regIdA.isLt; exact regIdB.isLt]
  obtain ⟨_, hd4⟩ := segB4_det (spec := spec) (M := M) (o + 1596) hb4 fp hp1 hb0 a_g S_pend pEk pKem
    remReg locReg spkU pqspkU opkOpt ek kem g.session.pqRatchetState _ m1 q0 isB g.session.pendingPreKey xs2
    hw hfhB hremR_lt hlocR_lt hdr.2.2.1.toBitVec.isLt hdr.2.2.2.2.1.toBitVec.isLt hopk_lt hbEk hfEk hbKem hfKem hsl4
  let P4 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp1 m1 q0 isB xs2 c ∧
    c.data.mem (hp1 + 1) = a_g ∧ c.data.mem (hp1 + 4) = pEk ∧ c.data.mem (hp1 + 5) = pKem ∧
    c.data.mem (hp1 + 8) = mode ∧ c.data.mem (hp1 + 9) = remReg ∧ c.data.mem (hp1 + 10) = locReg ∧
    c.data.mem (hp1 + 11) = spkU ∧ c.data.mem (hp1 + 12) = (if opkOpt.isSome then 1 else 0) ∧
    c.data.mem (hp1 + 13) = opkOpt.getD 0 ∧ c.data.mem (hp1 + 14) = pqspkU ∧ c.data.regs xS = S_pend
  have hpq_le : g.session.pqRatchetState.length ≤ 32 * ghostStIo g := by unfold ghostStIo; omega
  have pt4 := hLift (hd4.mono' (Pre' := P4) (Q' := fun _ _ => True) (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    (fun t0 => ⟨_, (segB4_mono (K := hmkK t0) hb4 hSp_lt).mono
      (fun c _ ⟨ht, hP⟩ => ⟨hRec_to_BC t0 xs2 c ht hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2⟩)
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl)⟩)
    (by have : recCapBytes = 768000 := rfl; omega)
  -- Sequence all 4 touched proofs, then intersect with `stageB_det`!
  have pt01 := BlockPostTouched.seq_pt (Post := fun _ c' => P23 c') pt0 pt1 rfl rfl
    (fun c _ h0 ⟨hR, hK, hA, hS⟩ => ⟨hR, hA, hS, (hK 1 le_rfl (by decide)).trans h0.2.2.2.1,
      (hK 4 (by decide) (by decide)).trans h0.2.2.2.2.2.1, (hK 5 (by decide) (by decide)).trans h0.2.2.2.2.2.2.1,
      (hK 6 (by decide) (by decide)).trans h0.2.2.2.2.2.2.2.1, (hK 8 (by decide) (by decide)).trans h0.2.2.2.2.2.2.2.2.1,
      (hK 9 (by decide) (by decide)).trans h0.2.2.2.2.2.2.2.2.2.1, (hK 10 (by decide) (by decide)).trans h0.2.2.2.2.2.2.2.2.2.2.1,
      (hK 11 (by decide) (by decide)).trans h0.2.2.2.2.2.2.2.2.2.2.2.1, (hK 12 (by decide) (by decide)).trans h0.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (hK 13 (by decide) (by decide)).trans h0.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hK 14 (by decide) (by decide)).trans h0.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
    (fun c c1 _ h0 ⟨hR0, hK0, hA0, hS0⟩ ⟨hR1, hK1, hA1, hS1⟩ =>
      ⟨hR1, hA1, by rw [hS1, hrb_eq], (hK1 1 le_rfl (by decide) (by decide)).trans ((hK0 1 le_rfl (by decide)).trans h0.2.2.2.1),
       (hK1 4 (by decide) (by decide) (by decide)).trans ((hK0 4 (by decide) (by decide)).trans h0.2.2.2.2.2.1),
       (hK1 5 (by decide) (by decide) (by decide)).trans ((hK0 5 (by decide) (by decide)).trans h0.2.2.2.2.2.2.1),
       (hK1 6 (by decide) (by decide) (by decide)).trans ((hK0 6 (by decide) (by decide)).trans h0.2.2.2.2.2.2.2.1),
       (hK1 8 (by decide) (by decide) (by decide)).trans ((hK0 8 (by decide) (by decide)).trans h0.2.2.2.2.2.2.2.2.1),
       (hK1 9 (by decide) (by decide) (by decide)).trans ((hK0 9 (by decide) (by decide)).trans h0.2.2.2.2.2.2.2.2.2.1),
       (hK1 10 (by decide) (by decide) (by decide)).trans ((hK0 10 (by decide) (by decide)).trans h0.2.2.2.2.2.2.2.2.2.2.1),
       (hK1 11 (by decide) (by decide) (by decide)).trans ((hK0 11 (by decide) (by decide)).trans h0.2.2.2.2.2.2.2.2.2.2.2.1),
       (hK1 12 (by decide) (by decide) (by decide)).trans ((hK0 12 (by decide) (by decide)).trans h0.2.2.2.2.2.2.2.2.2.2.2.2.1),
       (hK1 13 (by decide) (by decide) (by decide)).trans ((hK0 13 (by decide) (by decide)).trans h0.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
       (hK1 14 (by decide) (by decide) (by decide)).trans ((hK0 14 (by decide) (by decide)).trans h0.2.2.2.2.2.2.2.2.2.2.2.2.2.2)⟩)
  have pt012 := BlockPostTouched.seq_pt (Post := fun _ c' => P4 c') pt01 pt23 rfl rfl (fun _ _ _ h => h)
    (fun _ _ _ _ h1 ⟨hR2, hK2, _, hS2⟩ =>
      ⟨hR2, (hK2 1 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h1.2.2.2.1,
       (hK2 4 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h1.2.2.2.2.1,
       (hK2 5 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h1.2.2.2.2.2.1,
       (hK2 8 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h1.2.2.2.2.2.2.2.1,
       (hK2 9 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h1.2.2.2.2.2.2.2.2.1,
       (hK2 10 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h1.2.2.2.2.2.2.2.2.2.1,
       (hK2 11 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h1.2.2.2.2.2.2.2.2.2.2.1,
       (hK2 12 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h1.2.2.2.2.2.2.2.2.2.2.2.1,
       (hK2 13 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h1.2.2.2.2.2.2.2.2.2.2.2.2.1,
       (hK2 14 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2, hS2⟩)
  have ptAll := BlockPostTouched.seq_pt (Post := fun _ _ => True) pt012 pt4 rfl rfl (fun _ _ _ h => h) (fun _ _ _ _ _ _ => trivial)
  obtain ⟨_, hdAll⟩ := stageB_det (spec := spec) (M := M) o hb fp hp0 hb0 q0 pGhost pEk pKem m1
    regIdA regIdB bobRemoteRegId hdr g hw hhb1 hfhB hbEk hfEk hbKem hfKem hbGhost hfGhost hRcTbl
  exact MonoPT.toBPT_of_detB hdAll (MonoPT.of_bpt ptAll (fun _ _ _ _ _ _ => le_rfl))
    (fun _ _ h => h) (fun _ _ _ _ _ _ => le_rfl)

end StageB

/-! ## 5. Stage (c) (`stageC_pt`) and Entry `OKT` (`stageBC_pt`, `encodeSessionRecordFin_exitsTouched`, `OKT`) -/

section StageC

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

private theorem stageC_pt {ℓ : Nat} {Pt : Type} (dst o : Nat) (hb : BlockAt p o (stageCCode dst o))
    (fp hp0 hb0 q0 a_g pEk pKem S_ep B0 : Nat) (m1 : Nat → Nat)
    (regIdA regIdB bobRemoteRegId : BitVec 32)
    (hdr : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) (g : GhostState Bytes)
    (hw : 64 ≤ w) (hfp_dst : fp + dst < hp0) (hhb : hb0 ≤ hp0)
    (ha_le : a_g ≤ hp0) (hEk_lt : pEk + 1 < hp0) (hKem_lt : pKem + 1 < hp0)
    (hsrk : SrkTableAt w m1 a_g (hp0 + 16 + tblSize g.session.receiverChains)
      (hp0 + 16) (g.session.receiverChains.map (·.senderRatchetKey)))
    (hsl_ep : SliceAt w m1 a_g (hp0 + 16 + tblSize g.session.receiverChains) S_ep
      (BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs))
    (hfhC : Fits w ((hp0 + 16 + tblSize g.session.receiverChains) + 20 +
      (BitCodec.encode (e2eEncodeSessionRecord ((regIdA, (regIdB, (bobRemoteRegId, hdr))), g))).length))
    (hB : (hp0 + 16 + tblSize g.session.receiverChains) + 110_000 +
      864 * binStIo (e2eEncodeSessionRecord ((regIdA, (regIdB, (bobRemoteRegId, hdr))), g)) ≤ B0) :
    let hp1 := hp0 + 16 + tblSize g.session.receiverChains
    let wireBytes := encodeRecordUnderExtras (e2eRecordExtras regIdA regIdB bobRemoteRegId (hdrOfV hdr)) g
    let out := e2eEncodeSessionRecord ((regIdA, (regIdB, (bobRemoteRegId, hdr))), g)
    let bs_out := BitCodec.encode out
    BlockPostTouched (spec := spec) w M p o 375
      (fun c => RecOutSt w fp hp1 m1 q0 (partyToBool g.party) wireBytes c ∧
        c.data.mem (hp1 + 1) = a_g ∧ c.data.mem (hp1 + 4) = pEk ∧ c.data.mem (hp1 + 5) = pKem ∧
        c.data.mem (hp1 + 7) = hp0 + 16 ∧ c.data.mem (hp1 + 15) = g.session.receiverChains.length ∧
        c.data.regs xA = a_g ∧ c.data.regs xS = S_ep)
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧
        c'.data.regs regHp = hp1 + 17 + wordsFor w bs_out.length ∧
        (∀ x, x < hp1 → x ≠ fp + dst → c'.data.mem x = m1 x) ∧
        0 < hp1 + 16 ∧ Fits w bs_out.length ∧
        BlobAt w c'.data.mem hb0 (c'.data.regs regHp) (hp1 + 16) bs_out ∧
        c'.data.mem (fp + dst) = hp1 + 16)
      (fun _ => B0) := by
  let hp1 := hp0 + 16 + tblSize g.session.receiverChains
  let srks := g.session.receiverChains.map (·.senderRatchetKey)
  have hSep_lt : a_g + S_ep / w + 20 < hp1 + 110_000 := by
    have hpos : 0 < (BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs).length := by
      cases g.chainEpochs <;> simp [encode_list_nil, encode_list_cons]
    have := hsl_ep.2.1 S_ep (by omega); omega
  obtain ⟨_, hdC⟩ := stageC_det (spec := spec) (M := M) dst o hb fp hp0 hb0 q0 a_g S_ep m1
    regIdA regIdB bobRemoteRegId hdr g hw hfp_dst hhb hsrk hsl_ep hfhC
  obtain ⟨hbF1, hbr1⟩ := blockAt_split_wp 17 (show BlockAt p o (emitFalse17Code ++
    (([.const u1 1] ++ stScr 3 u1 ++ [.const u3 1, .const u4 0]) ++
     (stageCLoop (o + 23) ++ (emitFalse17Code ++ append17FinCode dst)))) by
    simpa [stageCCode, List.append_assoc] using hb) rfl
  obtain ⟨hbInit, hbr2⟩ := blockAt_split_wp 6 hbr1 rfl
  obtain ⟨hbLoop, hbr3⟩ := blockAt_split_wp 319 hbr2 (by simp)
  obtain ⟨hbF2, hbFin⟩ := blockAt_split_wp 17 hbr3 rfl
  refine BlockPostTouched.param (fun c => c.time) fun t0 => ?_
  let K : BCParam w :=
    { fp := fp, hp0 := hp0, hp1 := hp1, a_g := a_g, pEk := pEk, pKem := pKem, t0 := t0,
      P0 := 6_912_001, C0 := 110_000, m1 := m1, hw := hw, h01 := by omega, ha := ha_le,
      hEk := hEk_lt, hKem := hKem_lt, hC := by decide }
  have hC := K.hC
  let CInv (c : RAMCfg numRegs) : Prop :=
    ∃ (isFirst : Bool) (srks' : List PublicKey) (q' : Nat),
      SrkTableAt w K.m1 K.a_g K.hp1 q' srks' ∧
      BCInv K c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS ≤ S_ep + 32 * (c.time - K.t0) ∧
      c.data.mem (K.hp1 + 3) = isFirst.toNat ∧
      c.data.mem (K.hp1 + 7) = q' ∧ c.data.mem (K.hp1 + 15) = srks'.length ∧
      (isFirst = false → srks' = [] → c.data.regs u3 = 0) ∧ c.data.regs u4 = 0
  have hCInv_gt : ∀ c pc', CInv c → CInv (goto c pc') :=
    fun c pc' ⟨b, ss, q', hs, hI, hA, hS, h3, h7, h15, hu3, hu4⟩ =>
      ⟨b, ss, q', hs, bcInv_goto c pc' hI, hA, by simp [goto]; omega, h3, h7, h15, hu3, hu4⟩
  have hKE_init : BCKeep K.hp1 keep11NoP (fun c => c.data.mem (K.hp1 + 7) = hp0 + 16 ∧
      c.data.mem (K.hp1 + 15) = srks.length ∧ c.data.regs xA = a_g ∧ c.data.regs xS = S_ep) :=
    ⟨fun _ _ h => h, fun _ _ ⟨h7, h15, hA, hS⟩ _ hm1 _ hr =>
      ⟨(hm1 7 (by omega) (by omega)).trans h7, (hm1 15 (by omega) (by omega)).trans h15,
       (hr xA (by decide)).trans hA, (hr xS (by decide)).trans hS⟩⟩
  have sF1 := bc_emitBool17 (spec := spec) (M := M) (K := K) (b := false) hbF1 hKE_init
  have sInit : MonoPT (spec := spec) w M p (o + 17) 6
      (fun c => BCInv K c ∧ c.data.mem (K.hp1 + 7) = hp0 + 16 ∧
        c.data.mem (K.hp1 + 15) = srks.length ∧ c.data.regs xA = a_g ∧ c.data.regs xS = S_ep)
      (fun c c' => CInv c' ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ hbInit rfl fun c _ ⟨hI, h7, h15, hA, hS⟩ _ => by
      let initCode : List (RAMInstr numRegs) := [.const u1 1] ++ stScr 3 u1 ++ [.const u3 1, .const u4 0]
      have hm_eq : (execs initCode c).data.mem = Function.update c.data.mem (K.hp1 + 3) 1 := by det_simp [initCode, stScr, hI.2.2.1]
      refine ⟨⟨⟨true, srks, hp0 + 16, hsrk,
        bcInv_upd hI (by rw [execs_time]; omega) (by det_simp [stScr]) (by det_simp [stScr]) (by det_simp [stScr])
          (by det_simp [stScr]) (by det_simp [stScr]) (by det_simp [stScr])
          (by rw [hm_eq, Function.update_of_ne (by omega)]) (by rw [hm_eq, Function.update_of_ne (by omega)])
          (by rw [hm_eq, Function.update_of_ne (by omega)]) (fun z hz => by rw [hm_eq, Function.update_of_ne (by omega)]),
        by det_simp [stScr]; exact hA, by det_simp [stScr, hS]; omega,
        by rw [hm_eq, Function.update_self]; rfl, by rw [hm_eq, Function.update_of_ne (by omega)]; exact h7,
        by rw [hm_eq, Function.update_of_ne (by omega)]; exact h15, fun h => by simp at h, by det_simp [stScr]⟩,
        by simp [BCCeil]; omega⟩, ?_⟩
      simp +decide only [stScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
        exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
        true_and, and_true, hI.2.2.1, execs_time, BCCeil]; omega
  -- Main stageCLoop (319)
  have sLoop : MonoInv (spec := spec) w M p (o + 23) 319 CInv (BCCeil K) :=
    MonoInv.rawWhileCondLe hbLoop (lb := 317) (by simp) (by omega) hCInv_gt bcCeil_goto fun hbB => by
      intro T c c' hpc ⟨⟨isFirst, srks', q', hsrk', hI, hA, hS, hs3, hs7, hs15, hu3, hu4⟩, hcnd⟩ hc'
      obtain ⟨hb1, hbr1'⟩ := blockAt_split_wp 4 (show BlockAt p _ ((ldScr 3 u1 ++ [.const u4 1]) ++
        (iteCode (.eq u1 u4) (zipSrkStep _) ([.const u1 0] ++ stScr 3 u1) _ ++ (copyNatCode _ ++ zipProbeCode))) by
        simpa [stageCLoopBody, List.append_assoc] using hbB) rfl
      obtain ⟨hb2, hbr2'⟩ := blockAt_split_wp 109 hbr1' (by simp)
      obtain ⟨hb3, hb4⟩ := blockAt_split_wp 187 hbr2' (by simp)
      let Mid (srks'' : List PublicKey) (q'' : Nat) (c : RAMCfg numRegs) : Prop :=
        BCInv K c ∧ (c.data.mem (K.hp1 + 3) = 0 ∧ c.data.mem (K.hp1 + 7) = q'' ∧ c.data.mem (K.hp1 + 15) = srks''.length) ∧
        c.data.regs xA = K.a_g ∧ c.data.regs xS ≤ S_ep + 32 * (c.time - K.t0)
      have hMid_tail : ∀ (srks'' : List PublicKey) (q'' : Nat), SrkTableAt w K.m1 K.a_g K.hp1 q'' srks'' →
          MonoPT (spec := spec) w M p (o + 23 + 1 + 4 + 109) 204 (Mid srks'' q'') (fun c c' => CInv c' ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) := by
        intro srks'' q'' hsrk''
        have hK37 : BCKeep K.hp1 keepNone (fun c => c.data.mem (K.hp1 + 3) = 0 ∧ c.data.mem (K.hp1 + 7) = q'' ∧
            c.data.mem (K.hp1 + 15) = srks''.length) :=
          ⟨fun _ _ h => h, fun _ _ ⟨a, b, d⟩ _ hm1 _ _ =>
            ⟨(hm1 3 (by omega) (by omega)).trans a, (hm1 7 (by omega) (by omega)).trans b,
             (hm1 15 (by omega) (by omega)).trans d⟩⟩
        have hb3' : BlockAt p (o + 23 + 1 + 4 + 109) (copyNatCode (o + 23 + 1 + 4 + 109)) := by
          simpa only [Nat.add_assoc] using hb3
        have mCN := bc_copyNat (spec := spec) (M := M) (K := K) hb3' hSep_lt hK37
        have mZP : MonoPT (spec := spec) w M p (o + 23 + 1 + 4 + 109 + 187) 17 (Mid srks'' q'')
            (fun c c' => CInv c' ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
          MonoPT.simple _ hb4 (by simp [zipProbeCode, rdBitCode, ldScr, isSimpleAll, isSimple])
            fun c _ ⟨hI', ⟨h3', h7', h15'⟩, hA', hS'⟩ _ => by
              have hsp : zipProbeCode = rdBitCode ++ (ldScr 15 u1 ++ [.const u2 1, .bin .sub u1 u2 u1, .bin .sub u1 u2 u1, .bin .mul u3 u1 u3, .const u4 0]) := by
                simp [zipProbeCode, List.append_assoc]
              obtain ⟨hmR, _, _, hkR, _, htR⟩ := rdBit_exec_facts (BCCeil K (execs zipProbeCode c)) c (by
                simp only [BCCeil, execs_time, hI'.2.2.2.1, hA']
                have h1 := Nat.div_le_div_right (c := w) hS'
                have h2 : (S_ep + 32 * (c.time - K.t0)) / w ≤ S_ep / w + (32 * (c.time - K.t0)) / w + 1 := add_div_le_add_div_succ (by omega)
                have h3 : (32 * (c.time - K.t0)) / w ≤ (32 * (c.time - K.t0)) / 64 := Nat.div_le_div_left (by omega) (by omega)
                dsimp only [K] at hS' h1 h2 h3 ⊢; omega)
              have hmf : (execs zipProbeCode c).data.mem = c.data.mem := by rw [hsp, execs_append]; det_simp [ldScr, hmR]
              have hlenZ : zipProbeCode.length = 17 := rfl
              refine ⟨⟨⟨false, srks'', q'', hsrk'',
                bcInv_upd hI' (by rw [execs_time]; omega)
                  (by rw [hsp, execs_append]; det_simp [ldScr, hkR regFp (by decide)])
                  (by rw [hsp, execs_append]; det_simp [ldScr, hkR regHp (by decide)])
                  (by rw [hsp, execs_append]; det_simp [ldScr, hkR xW (by decide)])
                  (by rw [hsp, execs_append]; det_simp [ldScr, hkR xMask (by decide)])
                  (by rw [hsp, execs_append]; det_simp [ldScr, hkR xD (by decide)])
                  (by rw [hsp, execs_append]; det_simp [ldScr, hkR xP (by decide)])
                  (by rw [hmf]) (by rw [hmf]) (by rw [hmf]) (fun _ _ => by rw [hmf]),
                by rw [hsp, execs_append]; det_simp [ldScr, hkR xA (by decide), hA'],
                by rw [execs_time, hlenZ, hsp, execs_append]; det_simp [ldScr, hkR xS (by decide)]; omega,
                by rw [hmf]; exact h3', by rw [hmf]; exact h7', by rw [hmf]; exact h15',
                fun _ hnil => by rw [hsp, execs_append]; det_simp [ldScr, hkR regHp (by decide), hI'.2.2.1, hmR, h15', hnil, List.length_nil]; simp,
                by rw [hsp, execs_append]; det_simp [ldScr]⟩, by simp [BCCeil]; omega⟩, ?_⟩
              rw [hsp, instrsTouchedBelow_append]
              refine ⟨htR, ?_⟩
              simp +decide only [ldScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
                exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
                true_and, and_true, hkR regHp (by decide), hI'.2.2.1, execs_time, BCCeil]; omega
        exact (MonoPT.seq mCN mZP (by omega) (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h.2)
          (fun _ _ _ _ _ h1' h2' => ⟨h2'.1, le_trans h1'.2 h2'.2⟩)).len_eq rfl
      have m1 : MonoPT (spec := spec) w M p (o + 23 + 1) 4
          (fun c => BCInv K c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS ≤ S_ep + 32 * (c.time - K.t0) ∧
            c.data.mem (K.hp1 + 3) = isFirst.toNat ∧ c.data.mem (K.hp1 + 7) = q' ∧ c.data.mem (K.hp1 + 15) = srks'.length)
          (fun c c' => (BCInv K c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS ≤ S_ep + 32 * (c'.time - K.t0) ∧
            c'.data.mem (K.hp1 + 3) = isFirst.toNat ∧ c'.data.mem (K.hp1 + 7) = q' ∧ c'.data.mem (K.hp1 + 15) = srks'.length ∧
            c'.data.regs u1 = isFirst.toNat ∧ c'.data.regs u4 = 1) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
        MonoPT.simple _ hb1 rfl fun c _ ⟨hI', hA', hS', h3', h7', h15'⟩ _ =>
          ⟨⟨⟨bcInv_upd hI' (by rw [execs_time]; omega) (by det_simp [ldScr]) (by det_simp [ldScr]) (by det_simp [ldScr])
              (by det_simp [ldScr]) (by det_simp [ldScr]) (by det_simp [ldScr]) rfl rfl rfl (fun _ _ => rfl),
             by det_simp [ldScr, hA'], by det_simp [ldScr]; omega, h3', h7', h15',
             by det_simp [ldScr, hI'.2.2.1, h3'], by det_simp [ldScr]⟩, by simp [BCCeil]; omega⟩,
           by simp +decide only [ldScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
                exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
                true_and, and_true, hI'.2.2.1, execs_time, BCCeil]; omega⟩
      cases isFirst with
      | true =>
        obtain ⟨hbr, _, hj, hbT⟩ :=
          Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.blockAt_iteCode_parts hb2
        let Pre2T (c : RAMCfg numRegs) : Prop :=
          BCInv K c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS ≤ S_ep + 32 * (c.time - K.t0) ∧
          c.data.mem (K.hp1 + 3) = 1 ∧ c.data.mem (K.hp1 + 7) = q' ∧ c.data.mem (K.hp1 + 15) = srks'.length ∧
          c.data.regs u1 = 1 ∧ c.data.regs u4 = 1
        have m2 : MonoPT (spec := spec) w M p (o + 23 + 1 + 4) 109 Pre2T
            (fun c c' => Mid srks' q' c' ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
          (MonoPT.iteLe (le := 103) (lt := 4) (Pre := Pre2T)
            (Post := fun c c' => Mid srks' q' c' ∧ BCCeil K c ≤ BCCeil K c') (B := BCCeil K) (.eq u1 u4)
            (by simpa [zipSrkStep] using hbr) (by simpa [zipSrkStep] using hj)
            (fun c pc' ⟨hI', hA', hS', hr⟩ => ⟨bcInv_goto c pc' hI', hA', by simp [goto]; omega, hr⟩)
            (fun c c' pc₁ pc₂ ⟨⟨hI', h37, hA', hS'⟩, hB⟩ =>
              ⟨⟨bcInv_goto c' pc₂ hI', h37, hA', by simp [goto]; omega⟩, le_trans (bcCeil_goto c pc₁) (le_trans hB (bcCeil_goto c' pc₂))⟩)
            (fun c c' pc₁ ⟨hM, hB⟩ => ⟨hM, le_trans (bcCeil_goto c pc₁) hB⟩) bcCeil_goto
            (MonoPT.vacuous fun c _ ⟨⟨_, _, _, _, _, _, hu1, hu4'⟩, hcnd'⟩ => by simp [condHolds, hu1, hu4'] at hcnd')
            (MonoPT.simple (Pre := fun c => Pre2T c ∧ condHolds c (.eq u1 u4) = true)
              (Post := fun c c' => Mid srks' q' c' ∧ BCCeil K c ≤ BCCeil K c') (B := BCCeil K)
              _ (by simpa [zipSrkStep] using hbT) rfl fun c _ hpre _ => by
              dsimp only [Pre2T] at hpre
              obtain ⟨⟨hI', hA', hS', _, h7', h15', _, _⟩, _⟩ := hpre
              let tCode : List (RAMInstr numRegs) := .const u1 0 :: stScr 3 u1
              have hm_eq : (execs tCode c).data.mem = Function.update c.data.mem (K.hp1 + 3) 0 := by det_simp [tCode, stScr, hI'.2.2.1]
              dsimp only [tCode] at hm_eq
              refine ⟨⟨⟨bcInv_upd hI' (by rw [execs_time]; omega) (by det_simp [stScr]) (by det_simp [stScr]) (by det_simp [stScr])
                (by det_simp [stScr]) (by det_simp [stScr]) (by det_simp [stScr])
                (by rw [hm_eq, Function.update_of_ne (by omega)]) (by rw [hm_eq, Function.update_of_ne (by omega)])
                (by rw [hm_eq, Function.update_of_ne (by omega)]) (fun z hz => by rw [hm_eq, Function.update_of_ne (by omega)]),
                ⟨by rw [hm_eq, Function.update_self], by rw [hm_eq, Function.update_of_ne (by omega)]; exact h7',
                 by rw [hm_eq, Function.update_of_ne (by omega)]; exact h15'⟩,
                by det_simp [stScr, hA'], by det_simp [stScr]; omega⟩, by simp [BCCeil]; omega⟩, ?_⟩
              simp +decide only [stScr, InstrsTouchedBelow, InstrTouchedBelow,
                exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
                true_and, and_true, hI'.2.2.1, execs_time, BCCeil]; omega)).len_eq rfl
        have sAll := (MonoPT.seqM (MonoPT.seqM m1 m2) (hMid_tail srks' q' hsrk')).len_eq (len' := 317) rfl
        exact sAll T c c' hpc ⟨hI, hA, hS, hs3, hs7, hs15⟩ hc'
      | false =>
        rcases srks' with _ | ⟨srk, rest⟩
        · have := hu3 rfl rfl; simp [condHolds, this, hu4] at hcnd
        obtain ⟨hq2_lt, hsl_srk, hsrk_rest⟩ := hsrk'
        have hsrk_len : (BitCodec.encode srk).length = 256 := encode_pk_len srk
        have hS_srk : K.a_g + K.m1 (q' + 1) / w + 20 < K.hp1 + K.C0 := by
          have h1 := hsl_srk.2.1 (K.m1 (q' + 1)) (by rw [hsrk_len]; omega)
          have hC0 : K.C0 = 110_000 := rfl; omega
        obtain ⟨hbr, hbE, hj, _⟩ :=
          Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.blockAt_iteCode_parts hb2
        have hbE' : BlockAt p (o + 23 + 1 + 4 + 1) (zipSrkStep (o + 23 + 1 + 4 + 1)) := by
          simpa only [Nat.add_assoc] using hbE
        obtain ⟨z1, zr1⟩ := blockAt_split_wp 13 (show BlockAt p _ (([.const u5 1, .bin .add u1 xS u5] ++ stScr 2 u1 ++
          ldScr 15 u1 ++ [.const u5 1, .bin .sub u1 u1 u5] ++ stScr 15 u1) ++
          (emitTrue17Code ++ ((ldScr 7 u1 ++ [.const u5 1, .bin .add u2 u1 u5, .load xS u2,
             .const u5 2, .bin .add u2 u1 u5, .load u2 u2] ++ stScr 7 u2) ++ (copyRaw256Code (o + 23 + 1 + 4 + 1 + 42) ++ ldScr 2 xS)))) by
          simpa [zipSrkStep, List.append_assoc] using hbE') rfl
        obtain ⟨z2, zr2⟩ := blockAt_split_wp 17 zr1 rfl
        obtain ⟨z3, zr3⟩ := blockAt_split_wp 12 zr2 rfl
        obtain ⟨z4, z5⟩ := blockAt_split_wp 58 zr3 (by simp)
        let Ez1 (c : RAMCfg numRegs) : Prop :=
          c.data.mem (K.hp1 + 2) ≤ S_ep + 32 * (c.time - K.t0) ∧ c.data.mem (K.hp1 + 3) = 0 ∧
          c.data.mem (K.hp1 + 7) = q' ∧ c.data.mem (K.hp1 + 15) = rest.length ∧ c.data.regs xA = K.a_g
        let Ez3 (c : RAMCfg numRegs) : Prop :=
          c.data.mem (K.hp1 + 2) ≤ S_ep + 32 * (c.time - K.t0) ∧ c.data.mem (K.hp1 + 3) = 0 ∧
          c.data.mem (K.hp1 + 7) = K.m1 (q' + 2) ∧ c.data.mem (K.hp1 + 15) = rest.length
        have hKEz1 : BCKeep K.hp1 keep11NoP Ez1 :=
          ⟨fun c pc' ⟨h2, h3, h7, h15, hA'⟩ => ⟨by simp [goto]; omega, h3, h7, h15, hA'⟩,
           fun c c' ⟨h2, h3, h7, h15, hA'⟩ ht hm1 _ hr =>
             ⟨by rw [hm1 2 (by omega) (by omega)]; omega, (hm1 3 (by omega) (by omega)).trans h3,
              (hm1 7 (by omega) (by omega)).trans h7, (hm1 15 (by omega) (by omega)).trans h15, (hr xA (by decide)).trans hA'⟩⟩
        have hKEz3 : BCKeep K.hp1 keepNone Ez3 :=
          ⟨fun c pc' ⟨h2, h3, h7, h15⟩ => ⟨by simp [goto]; omega, h3, h7, h15⟩,
           fun c c' ⟨h2, h3, h7, h15⟩ ht hm1 _ _ =>
             ⟨by rw [hm1 2 (by omega) (by omega)]; omega, (hm1 3 (by omega) (by omega)).trans h3,
              (hm1 7 (by omega) (by omega)).trans h7, (hm1 15 (by omega) (by omega)).trans h15⟩⟩
        let Pre2F (c : RAMCfg numRegs) : Prop :=
          BCInv K c ∧ c.data.regs xA = K.a_g ∧ c.data.regs xS ≤ S_ep + 32 * (c.time - K.t0) ∧
          c.data.mem (K.hp1 + 3) = 0 ∧ c.data.mem (K.hp1 + 7) = q' ∧ c.data.mem (K.hp1 + 15) = rest.length + 1 ∧
          c.data.regs u1 = 0 ∧ c.data.regs u4 = 1
        have mz1 : MonoPT (spec := spec) w M p (o + 23 + 1 + 4 + 1) 13
            (fun c => Pre2F c ∧ condHolds c (.eq u1 u4) = false)
            (fun c c' => (BCInv K c' ∧ Ez1 c') ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
          MonoPT.simple _ z1 rfl fun c _ ⟨⟨hI', hA', hS', h3', h7', h15', _, _⟩, _⟩ _ => by
            let z1Code : List (RAMInstr numRegs) :=
              [.const u5 1, .bin .add u1 xS u5] ++ stScr 2 u1 ++ ldScr 15 u1 ++ [.const u5 1, .bin .sub u1 u1 u5] ++ stScr 15 u1
            have hm_eq : (execs z1Code c).data.mem = Function.update (Function.update c.data.mem (K.hp1 + 2) (c.data.regs xS + 1)) (K.hp1 + 15) rest.length := by
              det_simp [z1Code, ldScr, stScr, hI'.2.2.1, h15']
              rw [ite_eq_right (by omega), Nat.add_sub_cancel]
            refine ⟨⟨⟨bcInv_upd hI' (by rw [execs_time]; omega) (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr])
              (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr])
              (by det_simp [ldScr, stScr])
              (by rw [hm_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
              (by rw [hm_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
              (by rw [hm_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
              (fun z hz => by rw [hm_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]),
              by rw [hm_eq, Function.update_of_ne (by omega), Function.update_self]; simp; omega,
              by rw [hm_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h3',
              by rw [hm_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h7',
              by rw [hm_eq, Function.update_self], by det_simp [ldScr, stScr, hA']⟩, by simp [BCCeil]; omega⟩, ?_⟩
            simp +decide only [ldScr, stScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
              exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
              true_and, and_true, hI'.2.2.1, execs_time, BCCeil]; omega
        have mz3 : MonoPT (spec := spec) w M p (o + 23 + 1 + 4 + 1 + 13 + 17) 12 (fun c => BCInv K c ∧ Ez1 c)
            (fun c c' => (BCInv K c' ∧ Ez3 c' ∧ c'.data.regs xA = K.a_g ∧ c'.data.regs xS = K.m1 (q' + 1)) ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
          MonoPT.simple _ z3 rfl fun c _ ⟨hI', h2', h3', h7', h15', hA'⟩ _ => by
            let z3Code : List (RAMInstr numRegs) :=
              ldScr 7 u1 ++ [.const u5 1, .bin .add u2 u1 u5, .load xS u2, .const u5 2, .bin .add u2 u1 u5, .load u2 u2] ++ stScr 7 u2
            have hm_eq : (execs z3Code c).data.mem = Function.update c.data.mem (K.hp1 + 7) (K.m1 (q' + 2)) := by
              det_simp [z3Code, ldScr, stScr, hI'.2.2.1, h7', hI'.2.2.2.2.2.2.2.2.2.2 (q' + 2) (by omega)]
            refine ⟨⟨⟨bcInv_upd hI' (by rw [execs_time]; omega) (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr])
              (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr])
              (by det_simp [ldScr, stScr])
              (by rw [hm_eq, Function.update_of_ne (by omega)]) (by rw [hm_eq, Function.update_of_ne (by omega)])
              (by rw [hm_eq, Function.update_of_ne (by omega)]) (fun z hz => by rw [hm_eq, Function.update_of_ne (by omega)]),
              ⟨by rw [hm_eq, Function.update_of_ne (by omega)]; simp; omega,
               by rw [hm_eq, Function.update_of_ne (by omega)]; exact h3', by rw [hm_eq, Function.update_self],
               by rw [hm_eq, Function.update_of_ne (by omega)]; exact h15'⟩,
              by det_simp [ldScr, stScr, hA'],
              by det_simp [ldScr, stScr, hI'.2.2.1, h7', hI'.2.2.2.2.2.2.2.2.2.2 (q' + 1) (by omega)]⟩, by simp [BCCeil]; omega⟩, ?_⟩
            simp +decide only [ldScr, stScr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
              exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
              true_and, and_true, hI'.2.2.1, h7', execs_time, BCCeil]; omega
        have mz5 : MonoPT (spec := spec) w M p (o + 23 + 1 + 4 + 1 + 13 + 17 + 12 + 58) 3 (fun c => BCInv K c ∧ Ez3 c ∧ c.data.regs xA = K.a_g)
            (fun c c' => Mid rest (K.m1 (q' + 2)) c' ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
          MonoPT.simple (ldScr 2 xS) z5 rfl fun c _ ⟨hI', ⟨h2', h3', h7', h15'⟩, hA'⟩ _ =>
            ⟨⟨⟨bcInv_upd hI' (by rw [execs_time]; omega) (by det_simp [ldScr]) (by det_simp [ldScr]) (by det_simp [ldScr])
                (by det_simp [ldScr]) (by det_simp [ldScr]) (by det_simp [ldScr]) rfl rfl rfl (fun _ _ => rfl),
               ⟨h3', h7', h15'⟩, by det_simp [ldScr, hA'], by det_simp [ldScr, hI'.2.2.1]; omega⟩, by simp [BCCeil]; omega⟩,
             by simp +decide only [ldScr, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
                  Function.update_apply, ite_true, ite_false, true_and, and_true, hI'.2.2.1, execs_time, BCCeil]; omega⟩
        have mE := (MonoPT.seqM (MonoPT.seqM (MonoPT.seqM (MonoPT.seqM mz1 (bc_emitBool17 (spec := spec) (M := M) (b := true) z2 hKEz1)) mz3)
          (bc_copyRaw256 z4 hS_srk hKEz3)) mz5).len_eq (len' := 103) rfl
        have m2 : MonoPT (spec := spec) w M p (o + 23 + 1 + 4) 109 Pre2F
            (fun c c' => Mid rest (K.m1 (q' + 2)) c' ∧ BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
          (MonoPT.iteLe (le := 103) (lt := 4) (Pre := Pre2F)
            (Post := fun c c' => Mid rest (K.m1 (q' + 2)) c' ∧ BCCeil K c ≤ BCCeil K c') (B := BCCeil K) (.eq u1 u4)
            (by simpa [zipSrkStep] using hbr) (by simpa [zipSrkStep] using hj)
            (fun c pc' ⟨hI', hA', hS', hr⟩ => ⟨bcInv_goto c pc' hI', hA', by simp [goto]; omega, hr⟩)
            (fun c c' pc₁ pc₂ ⟨⟨hI', h37, hA', hS'⟩, hB⟩ =>
              ⟨⟨bcInv_goto c' pc₂ hI', h37, hA', by simp [goto]; omega⟩, le_trans (bcCeil_goto c pc₁) (le_trans hB (bcCeil_goto c' pc₂))⟩)
            (fun c c' pc₁ ⟨hM, hB⟩ => ⟨hM, le_trans (bcCeil_goto c pc₁) hB⟩) bcCeil_goto mE
            (MonoPT.vacuous fun c _ ⟨⟨_, _, _, _, _, _, hu1, hu4'⟩, hcnd'⟩ => by simp [condHolds, hu1, hu4'] at hcnd')).len_eq rfl
        have sAll := (MonoPT.seqM (MonoPT.seqM m1 m2) (hMid_tail rest (K.m1 (q' + 2)) hsrk_rest)).len_eq (len' := 317) rfl
        exact sAll T c c' hpc ⟨hI, hA, hS, hs3, hs7, hs15⟩ hc'
  have sF2 := bc_emitBool17 (spec := spec) (M := M) (K := K) (b := false) hbF2 (bcKeep_true K.hp1 keep11NoP)
  have sFin : MonoPT (spec := spec) w M p (o + 359) 16 (fun c => BCInv K c ∧ True)
      (fun c c' => BCCeil K c ≤ BCCeil K c') (BCCeil K) :=
    MonoPT.simple _ hbFin rfl fun c _ ⟨hI, _⟩ _ =>
      ⟨by simp only [BCCeil, execs_time]; omega, by
        have h01 := K.h01
        simp +decide only [append17FinCode, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem,
          RAMBinOp.eval, Function.update_apply, ite_true, ite_false, true_and, and_true, hI.2.1, hI.2.2.1, execs_time, BCCeil]
        dsimp only [K] at h01 ⊢; omega⟩
  have sAll := (MonoPT.seqM_true (MonoPT.seqM (MonoPT.seqM (MonoPT.seqM sF1 sInit) sLoop)
    (sF2.mono (fun _ _ ⟨_, _, _, _, hI, _⟩ => ⟨hI, trivial⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl)))
    sFin).len_eq (len' := 375) rfl
  exact MonoPT.toBPT_of_detB_time
    (hdC.mono' (Pre' := fun c => c.time = t0 ∧ RecOutSt w fp hp1 m1 q0 (partyToBool g.party) _ c ∧
        c.data.mem (hp1 + 1) = a_g ∧ c.data.mem (hp1 + 4) = pEk ∧ c.data.mem (hp1 + 5) = pKem ∧
        c.data.mem (hp1 + 7) = hp0 + 16 ∧ c.data.mem (hp1 + 15) = g.session.receiverChains.length ∧
        c.data.regs xA = a_g ∧ c.data.regs xS = S_ep)
      (fun _ h => ⟨h.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩)
      (fun _ _ _ h => h) le_rfl)
    sAll
    (fun c _ ⟨ht, hR, hm1, hm4, hm5, hm7, hm15, hA, hS⟩ =>
      ⟨⟨by dsimp only [K]; omega, hR.1.2.1, hR.1.2.2.1, hR.1.2.2.2.1, hR.1.2.2.2.2.1, hR.1.2.2.2.2.2.2.1,
        by dsimp only [K]; rw [hR.1.2.2.2.2.2.2.2.1]; simp only [List.length_cons, fl_length, recCapBytes]
           have : ((encodeRecordUnderExtras (e2eRecordExtras regIdA regIdB bobRemoteRegId (hdrOfV hdr)) g).take 768000).length ≤ 768000 :=
             List.length_take_le _ _; omega,
        hm1, hm4, hm5, hR.1.2.2.2.2.2.2.2.2.1⟩, hm7, hm15.trans (List.length_map _).symm, hA, hS⟩)
    (fun c c' _ ⟨ht0, _⟩ _ _ htime => by simp only [BCCeil, K]; omega)

end StageC


/-! ## 6. Combined Stage (b)+(c) and public `OKT` entry points -/

section EntryOKT

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

private theorem stageBC_pt {ℓ : Nat} {Pt : Type} (dst o : Nat) (hb : BlockAt p o (stageBCCode dst o))
    (fp hp0 hb0 q0 pGhost pEk pKem B0 : Nat) (m0 : Nat → Nat)
    (regIdA regIdB bobRemoteRegId : BitVec 32)
    (hdr : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) (g : GhostState Bytes)
    (hw : 64 ≤ w) (hfp_dst : fp + dst < hp0) (hhb : hb0 ≤ hp0)
    (hbEk : BlobAt w m0 hb0 hp0 pEk (BitCodec.encode (ofU8 hdr.2.1)))
    (hfEk : Fits w (9 * (ofU8 hdr.2.1).length + 1))
    (hbKem : BlobAt w m0 hb0 hp0 pKem (BitCodec.encode (ofU8 hdr.2.2.2.2.2)))
    (hfKem : Fits w (9 * (ofU8 hdr.2.2.2.2.2).length + 1))
    (hbGhost : BlobAt w m0 hb0 hp0 pGhost (BitCodec.encode g))
    (hfGhost : Fits w (BitCodec.encode g).length)
    (hfhB : Fits w (hp0 + 16 + tblSize g.session.receiverChains + 108020))
    (hfhC : Fits w ((hp0 + 16 + tblSize g.session.receiverChains) + 20 +
      (BitCodec.encode (e2eEncodeSessionRecord ((regIdA, (regIdB, (bobRemoteRegId, hdr))), g))).length))
    (hB_B : hp0 + 16 + tblSize g.session.receiverChains + 29_520_000 + 775 * ghostStIo g ≤ B0)
    (hB_C : (hp0 + 16 + tblSize g.session.receiverChains) + 110_000 +
      864 * binStIo (e2eEncodeSessionRecord ((regIdA, (regIdB, (bobRemoteRegId, hdr))), g)) ≤ B0) :
    let hp1 := hp0 + 16 + tblSize g.session.receiverChains
    let ek := ofU8 hdr.2.1; let kem := ofU8 hdr.2.2.2.2.2
    let ek32 := ek.take 32 ++ List.replicate (32 - ek.length) 0#8
    let kem1568 := kem.take 1568 ++ List.replicate (1568 - kem.length) 0#8
    let spkU := hdr.2.2.1.toNat; let opkOpt := hdr.2.2.2.1.map UInt32.toNat; let pqspkU := hdr.2.2.2.2.1.toNat
    let totLen := (sessWireBody regIdA.toNat regIdB.toNat bobRemoteRegId.toNat spkU pqspkU opkOpt ek32 kem1568 g).length
    let isB := partyToBool g.party
    let mode := if !g.session.pendingPreKey then 0 else if isB then 1 else 2
    let remReg := if isB then bobRemoteRegId.toNat else regIdB.toNat
    let locReg := if isB then regIdB.toNat else regIdA.toNat
    let remBits := match g.session.remoteIdentity with | none => 1 | some _ => 257
    let S_rcs := 1 + 288 + remBits + 288 + (BitCodec.encode g.session.senderChain).length
    BlockPostTouched (spec := spec) w M p o 3036
      (fun c => Nonempty (StageBCPre w fp hp0 hp1 m0 q0 (pGhost + 1) totLen isB pEk pKem
        mode remReg locReg spkU opkOpt pqspkU g.session.receiverChains S_rcs c))
      (fun _ _ => True) (fun _ => B0) := by
  let hp1 := hp0 + 16 + tblSize g.session.receiverChains
  have hEk_lt : pEk + 1 < hp0 := by
    obtain ⟨_, _, htop, _⟩ := hbEk
    have hpos : 0 < (BitCodec.encode (ofU8 hdr.2.1)).length := by cases ofU8 hdr.2.1 <;> simp [encode_list_nil, encode_list_cons]
    have hw1 : 1 ≤ wordsFor w (BitCodec.encode (ofU8 hdr.2.1)).length := by
      unfold wordsFor; rw [ite_eq_right (by omega)]; exact Nat.div_pos (by omega) (by omega)
    omega
  have hKem_lt : pKem + 1 < hp0 := by
    obtain ⟨_, _, htop, _⟩ := hbKem
    have hpos : 0 < (BitCodec.encode (ofU8 hdr.2.2.2.2.2)).length := by cases ofU8 hdr.2.2.2.2.2 <;> simp [encode_list_nil, encode_list_cons]
    have hw1 : 1 ≤ wordsFor w (BitCodec.encode (ofU8 hdr.2.2.2.2.2)).length := by
      unfold wordsFor; rw [ite_eq_right (by omega)]; exact Nat.div_pos (by omega) (by omega)
    omega
  have ha_le : pGhost + 1 ≤ hp0 := by obtain ⟨_, _, htop, _⟩ := hbGhost; omega
  obtain ⟨hbB, hbC⟩ := blockAt_split_wp 2661 (show BlockAt p o (stageBCode o ++ stageCCode dst (o + 2661)) from hb) (by simp)
  refine BlockPostTouched.param (fun c => c.data.mem) fun mc => ?_
  let S_rcs := 1 + 288 + (match g.session.remoteIdentity with | none => 1 | some _ => 257) +
    288 + (BitCodec.encode g.session.senderChain).length
  by_cases hmc_ok : (∀ x, x < hp0 → mc x = m0 x) ∧ RcTableAt mc (hp0 + 16) S_rcs g.session.receiverChains
  · obtain ⟨hmc0, hrc_mc⟩ := hmc_ok
    have hbEk1 : BlobAt w mc hb0 hp1 pEk (BitCodec.encode (ofU8 hdr.2.1)) :=
      BlobAt.mono_ext (by omega) hbEk hmc0 (by omega)
    have hbKem1 : BlobAt w mc hb0 hp1 pKem (BitCodec.encode (ofU8 hdr.2.2.2.2.2)) :=
      BlobAt.mono_ext (by omega) hbKem hmc0 (by omega)
    have hbGhost1 : BlobAt w mc hb0 hp1 pGhost (BitCodec.encode g) :=
      BlobAt.mono_ext (by omega) hbGhost hmc0 (by omega)
    have hsl0 : SliceAt w mc (pGhost + 1) hp1 0 (BitCodec.encode g) := SliceAt.of_blob (by omega) hbGhost1 hfGhost
    rw [encode_ghostState_eq] at hsl0
    have hrem_enc : (BitCodec.encode g.session.remoteIdentity).length =
        match g.session.remoteIdentity with | none => 1 | some _ => 257 := by
      cases g.session.remoteIdentity <;> simp [encode_opt_none, encode_opt_some, encode_idKey_len]
    have hsl_rcs : SliceAt w mc (pGhost + 1) hp1 S_rcs (BitCodec.encode g.session.receiverChains ++
        ([g.session.pendingPreKey] ++ ((fl g.session.pqRatchetState ++ [false]) ++ (BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs)))) := by
      simpa [S_rcs, encode_bv_length, encode_idKey_len, hrem_enc, Nat.add_assoc] using hsl0.right.right.right.right.right.right.right
    have hsl_ep : SliceAt w mc (pGhost + 1) hp1
        (S_rcs + (BitCodec.encode g.session.receiverChains).length + 1 + 9 * g.session.pqRatchetState.length + 1)
        (BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs) := by
      simpa [fl_length, Nat.add_assoc] using hsl_rcs.right.right.right
    have hsl0_0 : SliceAt w m0 (pGhost + 1) hp0 0 (BitCodec.encode g) := SliceAt.of_blob (by omega) hbGhost hfGhost
    rw [encode_ghostState_eq] at hsl0_0
    have hsl_rcs0 : SliceAt w m0 (pGhost + 1) hp0 S_rcs (BitCodec.encode g.session.receiverChains ++
        ([g.session.pendingPreKey] ++ ((fl g.session.pqRatchetState ++ [false]) ++ (BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs)))) := by
      simpa [S_rcs, encode_bv_length, encode_idKey_len, hrem_enc, Nat.add_assoc] using hsl0_0.right.right.right.right.right.right.right
    have hsrk := srkTableAt_of_rcTableAt (m0 := m0) (m1 := mc) (hp0 := hp0) (hp1 := hp1)
      hmc0 (hp0 + 16) S_rcs g.session.receiverChains _ (by dsimp only [hp1]; omega) (by dsimp only [hp1]; omega) hrc_mc hsl_rcs0
    have ptB := stageB_pt (spec := spec) (M := M) o hbB fp hp0 hb0 q0 pGhost pEk pKem B0 mc
      regIdA regIdB bobRemoteRegId hdr g hw (by omega) hfhB
      hbEk1 hfEk hEk_lt hbKem1 hfKem hKem_lt hbGhost1 hfGhost ha_le hrc_mc hB_B
    have ptC := stageC_pt (spec := spec) (M := M) dst (o + 2661) hbC fp hp0 hb0 q0 (pGhost + 1) pEk pKem
      (S_rcs + (BitCodec.encode g.session.receiverChains).length + 1 + 9 * g.session.pqRatchetState.length + 1)
      B0 mc regIdA regIdB bobRemoteRegId hdr g hw hfp_dst hhb ha_le hEk_lt hKem_lt hsrk hsl_ep hfhC hB_C
    exact (BlockPostTouched.seq_pt (Post := fun _ _ => True)
      (ptB.mono (Pre' := fun c => c.data.mem = mc ∧ Nonempty (StageBCPre w fp hp0 hp1 m0 q0 (pGhost + 1) _
          (partyToBool g.party) pEk pKem _ _ _ _ _ _ g.session.receiverChains S_rcs c))
        (fun c _ ⟨hmc, ⟨st⟩⟩ => by
          have hlow : ∀ x < hp1, c.data.mem x = mc x := fun x _ => congrFun hmc x
          exact ⟨⟨⟨st.hRec.1.1, st.hRec.1.2.1, st.hRec.1.2.2.1, st.hRec.1.2.2.2.1, st.hRec.1.2.2.2.2.1,
            st.hRec.1.2.2.2.2.2.1, st.hRec.1.2.2.2.2.2.2.1, st.hRec.1.2.2.2.2.2.2.2.1, hlow,
            st.hRec.1.2.2.2.2.2.2.2.2.2.1, st.hRec.1.2.2.2.2.2.2.2.2.2.2⟩, st.hRec.2⟩,
            st.hxA, st.hxS, st.s1, st.s3, st.s4, st.s5, st.s6, st.s8, st.s9, st.s10, st.s11, st.s12, st.s13, st.s14⟩)
        (fun _ _ _ _ _ h => h) (fun _ _ _ => le_rfl))
      ptC rfl rfl
      (fun _ _ ⟨_, ⟨st⟩⟩ ⟨hR, hK, hA, hS⟩ =>
        ⟨hR, (hK 1 (by omega) (by omega) (by omega) (by omega) (by omega)).trans st.s1,
         (hK 4 (by omega) (by omega) (by omega) (by omega) (by omega)).trans st.s4,
         (hK 5 (by omega) (by omega) (by omega) (by omega) (by omega)).trans st.s5,
         (hK 7 (by omega) (by omega) (by omega) (by omega) (by omega)).trans st.s7,
         (hK 15 (by omega) (by omega) (by omega) (by omega) (by omega)).trans st.s15, hA, hS⟩)
      (fun _ _ _ _ _ _ => trivial))
  · refine BlockPostTouched.vacuous fun c _ ⟨hmc, ⟨st⟩⟩ => hmc_ok ?_
    have hlow := st.hRec.1.2.2.2.2.2.2.2.2.1
    have hmc_eq : ∀ x, x < hp1 → mc x = st.m1 x := fun x hx => (congrFun hmc x).symm.trans (hlow x hx)
    exact ⟨fun x hx => (hmc_eq x (by dsimp only [hp1]; omega)).trans (st.hm0 x hx),
      st.hRcTbl.ext (hp0 + 16) S_rcs g.session.receiverChains (fun x _ _ => hmc_eq x (by dsimp only [hp1]; omega))⟩

/-- **`BlockExitsTouched` for `encodeSessionRecordFin w dst oF` (`4171` instructions).** -/
theorem encodeSessionRecordFin_exitsTouched {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs} (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (v : ((atomicPureOps ℓ Pt).dom AtomicPureOp.encodeSessionRecord).denote)
    (hb dst room oF : Nat) (hroom : 2 ≤ room) (hw : 64 ≤ w)
    (hblk : BlockAt p oF (encodeSessionRecordFin w dst oF)) :
    BlockExitsTouched (spec := spec) w M p oF 4171
      (fun c =>
        (c.data.regs regFp + dst + room ≤ hb ∧ hb ≤ c.data.regs regHp ∧
          Fits w (c.data.regs regHp + encSRExtra ℓ Pt v)) ∧
        Repr w (@sEnc (atomicSig ℓ Pt) _) hb (c.data.regs regHp) c.data.mem
          ((atomicPureOps ℓ Pt).dom AtomicPureOp.encodeSessionRecord) v
          (c.data.mem (c.data.regs regFp + (dst + 1))))
      (fun c => c.data.regs regHp + encSRExtra ℓ Pt v) := by
  have hb0A : BlockAt p oF (stage0ACode w dst oF) := hblk.left
  have hbBC : BlockAt p (oF + 1135) (stageBCCode dst (oF + 1135)) := by
    have h := hblk.right; simpa [encodeSessionRecordFin] using h
  refine (BlockPostTouched.param (Post := fun _ _ => True)
    (fun c => (c.queries, c.data.regs regFp, c.data.regs regHp, c.data.regs xF, c.data.mem)) ?_).toBlockExitsTouched
  rintro ⟨q0, fp, hp0, f0, m0⟩
  set B0 := hp0 + encSRExtra ℓ Pt v
  by_cases hValid :
      (fp + dst + room ≤ hb ∧ hb ≤ hp0 ∧ Fits w B0) ∧
      Repr w (@sEnc (atomicSig ℓ Pt) _) hb hp0 m0
        ((atomicPureOps ℓ Pt).dom AtomicPureOp.encodeSessionRecord) v (m0 (fp + (dst + 1)))
  · obtain ⟨⟨hdr_le, hbh, hfit⟩, hR⟩ := hValid
    have hL := extract_recordLayout ℓ Pt hw (by omega) hbh v hR
    have hfit' : Fits w (hp0 + (30000000 + 1377 * ghostStIo v.2 + 864 * binStIo (e2eEncodeSessionRecord v))) := hfit
    have hB0_eq : B0 = hp0 + (30000000 + 1377 * ghostStIo v.2 + 864 * binStIo (e2eEncodeSessionRecord v)) := rfl
    have hdst_fit : Fits w dst := fits_mono hfit' (by omega)
    have htbl_le := tblSize_le_ghostStIo v.2
    have hbs0 := encode_binState_length_le (e2eEncodeSessionRecord v)
    have hv_wf :
        (BitCodec.encode (e2eEncodeSessionRecord ((v.1.1, (v.1.2.1, (v.1.2.2.1, v.1.2.2.2))), v.2))).length =
        (BitCodec.encode (e2eEncodeSessionRecord v)).length := rfl
    have hfh1 : Fits w (hp0 + 16 + tblSize v.2.session.receiverChains + 20) := fits_mono hfit' (by omega)
    have hfhB : Fits w (hp0 + 16 + tblSize v.2.session.receiverChains + 108020) := fits_mono hfit' (by omega)
    have hfhC : Fits w ((hp0 + 16 + tblSize v.2.session.receiverChains) + 20 +
        (BitCodec.encode (e2eEncodeSessionRecord ((v.1.1, (v.1.2.1, (v.1.2.2.1, v.1.2.2.2))), v.2))).length) :=
      fits_mono hfit' (by rw [hv_wf]; omega)
    have p0A := stage0A_pt (spec := spec) (w := w) (M := M) (p := p) dst oF hb0A
      fp hp0 hb f0 q0 B0 m0 v.1.1.toNat v.1.2.1.toNat v.1.2.2.1.toNat
      v.1.2.2.2.2.2.1.toNat v.1.2.2.2.2.2.2.2.1.toNat (v.1.2.2.2.2.2.2.1.map UInt32.toNat)
      (ofU8 v.1.2.2.2.2.1) (ofU8 v.1.2.2.2.2.2.2.2.2) v.2 hw hdst_fit hL hfh1 (by omega)
    have hv_bin :
        binStIo (e2eEncodeSessionRecord ((v.1.1, (v.1.2.1, (v.1.2.2.1, v.1.2.2.2))), v.2)) =
        binStIo (e2eEncodeSessionRecord v) := rfl
    have pBC := stageBC_pt (spec := spec) (w := w) (M := M) (p := p) (ℓ := ℓ) (Pt := Pt)
      dst (oF + 1135) hbBC fp hp0 hb q0 (rGhost m0 fp dst) (rEk m0 fp dst) (rKem m0 fp dst) B0 m0
      v.1.1 v.1.2.1 v.1.2.2.1 v.1.2.2.2 v.2 hw (by omega) hbh hL.bEk hL.fEk hL.bKem hL.fKem
      hL.bGhost hL.fGhost hfhB hfhC (by omega) (by rw [hv_bin]; omega)
    exact (BlockPostTouched.seq_pt (Post := fun _ _ => True) p0A pBC rfl rfl
      (fun _ _ _ ⟨s⟩ =>
        ⟨⟨s.m1, s.hRec, s.hxA, s.hxS, s.hm0, s.hRcTbl, s.s1, s.s2, s.s3, s.s4, s.s5,
          s.s6, s.s7, s.s8, s.s9, s.s10, s.s11, s.s12, s.s13, s.s14, s.s15⟩⟩)
      (fun _ _ _ _ _ _ => trivial)).mono
      (fun c _ ⟨heq, _⟩ => by simp only [Prod.mk.injEq] at heq; obtain ⟨hq, hfp, hhp, hf0, hm⟩ := heq; exact ⟨hq, hfp, hhp, hm, hf0⟩)
      (fun _ _ _ _ _ _ => trivial)
      (fun c _ ⟨heq, _⟩ => by simp only [Prod.mk.injEq] at heq; rw [heq.2.2.1])
  · refine BlockPostTouched.vacuous fun c _ ⟨heq, hP, hR⟩ => hValid ?_
    simp only [Prod.mk.injEq] at heq; obtain ⟨_, hfp, hhp, _, hm⟩ := heq
    rw [hfp, hhp] at hP; rw [hfp, hhp, hm] at hR; exact ⟨hP, hR⟩

/-- **`InlineOp.OKT` for `encodeSessionRecordOp ℓ Pt w`** (`64 ≤ w`, every `B`). -/
theorem encodeSessionRecordOp_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (encodeSessionRecordOp ℓ Pt w) := by
  refine InlineOp.OKT.of_OK (encodeSessionRecordOp_OK ℓ Pt w B hw) ?_
  intro M Γ a ga la ra Xa hA
  refine genTouched_un _ a (fun _ dst oF => encodeSessionRecordFin w dst oF) 4171
    (fun ρ => encSRExtra ℓ Pt (a.eval ρ)) hA le_rfl
    (fun _ => by simp only [Expr.cost, encodeSessionRecordOp, Nat.mul_add]; omega)
    (fun _ h => h.1) ?_
  intro p offs dst room oP hroom hblk ρ hb ι spec _ _
  refine (encodeSessionRecordFin_exitsTouched ℓ Pt (a.eval ρ) hb dst room (oP + la) hroom hw hblk).mono
    (fun _ _ ⟨hFP, _, hR⟩ => by obtain ⟨_, _, _, hdr_le, hbh, hfit, _⟩ := hFP; exact ⟨⟨hdr_le, hbh, hfit⟩, hR⟩)
    (fun _ _ _ => le_rfl)

/-- **`InlineTbl.OKT` for `atomicEncodeSessionRecordTbl ℓ Pt w`** (`64 ≤ w`, every `B`). -/
theorem atomicEncodeSessionRecordTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat)
    (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicEncodeSessionRecordTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicEncodeSessionRecordTbl, reduceCtorEq, Option.some.injEq] at h
  case encodeSessionRecord => subst h; exact encodeSessionRecordOp_OKT ℓ Pt w B hw

end EntryOKT

end Computational.Proofs.WordRAM.Compile.Touched.Inline.EncodeSessionRecord


