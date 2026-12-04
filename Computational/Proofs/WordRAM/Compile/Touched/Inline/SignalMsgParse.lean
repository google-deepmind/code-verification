/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Templates.BytesAndConv  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse  -- proof-setup: allow-public-import

/-!
# Touched-address sidecar: `InlineSignalMsgParse` (`signalMsgParse`, `isValidSignalWire`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Inline.SignalMsgParse

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits)
open _root_.ReductionDsl (Ty Env Expr AtomicPureOp atomicSig atomicPureOps)
open _root_.CryptoGames.LibsignalSession (SignalMessage)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll execs_cons execs_nil
  execs_append)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.MacroExt (opReq)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xD xP xA xS xE xF u3 u4 u5
  rdCode wrCode stepCode bodyCode copyLoop)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (blob_facts)
open Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop (dfixCode dstepCode dbodyCode
  deconvLoop)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode)
open Computational.Proofs.WordRAM.Compile.Templates.SignalMsgParse (rW rMask rPtr rRem rEnd
  rPos rDepth rMode rAcc rShift t1 t2 t3 smFailCode smSyncCode fastReadCode slowReadCode
  readByteBlock contOkCode mergeOvfPre mergeOvfFail mergeOkCode pushGroupCode skipFixedBy
  skipFixedDisp skipNonEndDisp valU32Code valStoreSlice valDisp keyDisp dispBlock smBody smLoop
  smValidInit smPostCheck smParseBlock smParseBlock_length SmParsePost smParseBlock_det)
open Computational.Proofs.WordRAM.Compile.Templates.SignalMsgOut (smOutBound SmOutSlots smOutNone
  smInitScalars smInitPairs smPkSetup smSlicePre smSlicePost smAllocSlice smAddrCheck smAddrNone
  smAddrLink smAddrSome smAddrArm smFinish smOutSome smOut)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (isValidSignalWireStore
  isValidSignalWireFin signalMsgParseFin isValidSignalWireX signalMsgParseX codeIsValidSignalWire
  codeSignalMsgParse gen_isValidSignalWire gen_signalMsgParse isValidSignalWireOp signalMsgParseOp
  atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (isSimpleAll InstrsTouchedBelow
  InstrTouchedBelow instrsTouchedBelow_append BlockExitsTouched GenOKT genTouched_un
  InlineOp.OKT InlineTbl.OKT)
open Computational.Proofs.WordRAM.Compile.Touched.Templates.BitCopy (rdCode_instrsTouchedBelow
  wrCode_instrsTouchedBelow stepCode_instrsTouchedBelow)
open Computational.Proofs.WordRAM.Compile.Touched.Templates.BytesAndConv
  (dfixCode_instrsTouchedBelow dstepCode_instrsTouchedBelow)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore (PostTouched
  BlockPostTouched simple_blockPostTouched blockAt_split_wp blockAt_cons_wp blockAt_congr_arg
  blockAt_iteCode_parts blockAt_iteCode_len_parts blockAt_while_parts isNoMemSimpleAll
  isSimpleAll_of_noMemSimpleAll noMemSimpleAll_instrsTouchedBelow execs_mem_of_noMemSimpleAll
  progPreserves progPreserves_append progPreserves_iteCode progPreserves_cons progNoStore
  progNoStore_append progNoStore_iteCode progNoStore_cons execs_preserves execs_noStore)

/-! ## 1. Compact local helpers -/

section Helpers

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

private theorem pt_simple {o len B : Nat} (is : List (RAMInstr numRegs))
    {Pre Post : RAMCfg numRegs → Prop} (hb : BlockAt p o is)
    (hlen : is.length = len := by rfl) (hsimp : isSimpleAll is = true := by decide)
    (htch : ∀ c, c.pc = o → Pre c → SafeAll w is c → InstrsTouchedBelow B is c)
    (hpost : ∀ c, c.pc = o → Pre c → SafeAll w is c → Post (execs is c)) :
    PostTouched (spec := spec) w M p o len Pre Post B := by
  subst hlen
  exact simple_blockPostTouched is hb hsimp fun c hpc hc hs => ⟨hpost c hpc hc hs, htch c hpc hc hs⟩

private theorem pt_noMem {o len B : Nat} (is : List (RAMInstr numRegs))
    {Pre Post : RAMCfg numRegs → Prop} (hb : BlockAt p o is)
    (hlen : is.length = len := by rfl) (hnm : isNoMemSimpleAll is = true := by decide)
    (hpost : ∀ c, c.pc = o → Pre c → SafeAll w is c → Post (execs is c)) :
    PostTouched (spec := spec) w M p o len Pre Post B :=
  pt_simple is hb hlen (isSimpleAll_of_noMemSimpleAll hnm)
    (fun c _ _ _ => noMemSimpleAll_instrsTouchedBelow B hnm c) hpost

private theorem _root_.Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.BlockPostTouched.seqP
    {o o2 la lb B : Nat} {PreA PreB PostB : RAMCfg numRegs → Prop}
    (hA : PostTouched (spec := spec) w M p o la PreA PreB B)
    (hB : PostTouched (spec := spec) w M p o2 lb PreB PostB B)
    (ho2 : o + la = o2 := by
      first | rfl | omega | (simp [mergeOvfPre, mergeOvfFail, mergeOkCode, contOkCode]; first | done | omega)) :
    PostTouched (spec := spec) w M p o (la + lb) PreA PostB B :=
  BlockPostTouched.seq1 hA hB ho2

private theorem pt_ite {o le lt B : Nat} (cnd : RAMCond numRegs)
    (e t : List (RAMInstr numRegs)) {Pre PreE PreT Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cnd e t o))
    (hle : e.length = le := by simp [iteCode]) (hlt : t.length = lt := by simp [iteCode])
    (hE : PostTouched (spec := spec) w M p (o + 1) le PreE Post B)
    (hT : PostTouched (spec := spec) w M p (o + le + 2) lt PreT Post B)
    (hPE : ∀ c, c.pc = o → Pre c → condHolds c cnd = false → PreE (goto c (o + 1)))
    (hPT : ∀ c, c.pc = o → Pre c → condHolds c cnd = true → PreT (goto c (o + le + 2)))
    (hPost : ∀ c pc', Post c → Post (goto c pc') := by intro _ _ h; exact h) :
    PostTouched (spec := spec) w M p o (le + 2 + lt) Pre Post B := by
  subst hle; subst hlt
  exact PostTouched.of_iteCode cnd e t hb hPost hE hT hPE hPT

private theorem execs_wrCode_mem_lt {c : RAMCfg numRegs} {a : Nat} (ha : a < c.data.regs xD) :
    (execs wrCode c).data.mem a = c.data.mem a := by
  have hz := Nat.zero_le (c.data.regs xP / c.data.regs xW)
  have hne1 : a ≠ c.data.regs xD + c.data.regs xP / c.data.regs xW := by omega
  have hne2 : a ≠ c.data.regs xD + c.data.regs xP / c.data.regs xW + 1 := by omega
  simp +decide only [wrCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
    Function.update_apply, ite_true, ite_false]
  rw [ite_eq_right hne2, ite_eq_right hne1]

private theorem execs_dfixCode_xS_le (c : RAMCfg numRegs) :
    (execs dfixCode c).data.regs xS ≤ c.data.regs xS + 9 := by
  have hf : c.data.regs u3 &&& 1 ≤ 1 := Nat.and_le_right
  simp +decide only [dfixCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
    Function.update_apply, ite_true, ite_false]
  omega

end Helpers

/-! ## 2. `Templates.SignalMsgParse` (`smParseBlock_blockExitsTouched`) -/

section SignalMsgParseTouched

private def SmValidMode (m : Nat) : Prop := m ≤ 123 ∧ m ≠ 107 ∧ m ≠ 109

private def SmBufRel (w x pos : Nat) (c : RAMCfg numRegs) : Prop :=
  1 ≤ c.data.regs rRem ∧ c.data.regs rRem ≤ w ∧
  x + 1 < c.data.regs rPtr ∧
  9 * pos + c.data.regs rRem = w * (c.data.regs rPtr - (x + 1))

private def SmTInv (w hp x bodyLen : Nat) (c : RAMCfg numRegs) : Prop :=
  c.data.regs regHp = hp ∧ c.data.regs rW = w ∧
  c.data.regs rEnd = bodyLen - 8 ∧ c.data.regs rPos ≤ bodyLen - 8 ∧
  c.data.regs rDepth ≤ 100 ∧ SmValidMode (c.data.regs rMode) ∧
  (c.data.regs rShift = 0 → c.data.regs rAcc = 0) ∧
  c.data.mem (hp + 126) = x + 1 ∧ c.data.mem (hp + 109) ≤ bodyLen - 8 ∧
  (c.data.regs rPos < bodyLen - 8 → SmBufRel w x (c.data.regs rPos) c)

private def SmFailPre (w hp x bodyLen : Nat) (c : RAMCfg numRegs) : Prop :=
  c.data.regs regHp = hp ∧ c.data.regs rW = w ∧
  c.data.regs rEnd = bodyLen - 8 ∧ c.data.regs rDepth ≤ 100 ∧
  c.data.mem (hp + 126) = x + 1 ∧ c.data.mem (hp + 109) ≤ bodyLen - 8

private theorem SmTInv.toFailPre {w hp x bodyLen : Nat} {c : RAMCfg numRegs}
    (h : SmTInv w hp x bodyLen c) : SmFailPre w hp x bodyLen c :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩

private abbrev smKeepBase : Fin numRegs → Bool := fun i =>
  decide (i = regHp ∨ i = rW ∨ i = rEnd ∨ i = rPos ∨ i = rDepth ∨ i = rPtr ∨ i = rRem)

private abbrev smKeepCore : Fin numRegs → Bool := fun i =>
  decide (i = regHp ∨ i = rW ∨ i = rEnd ∨ i = rPos ∨ i = rDepth ∨
    i = rMode ∨ i = rAcc ∨ i = rShift ∨ i = rPtr ∨ i = rRem)

private theorem smTInv_of_base {w hp x bodyLen : Nat} {c c' : RAMCfg numRegs}
    (hI : SmTInv w hp x bodyLen c) (hm : c'.data.mem = c.data.mem)
    (hr : ∀ i, smKeepBase i = true → c'.data.regs i = c.data.regs i)
    (hM : SmValidMode (c'.data.regs rMode))
    (hSA : c'.data.regs rShift = 0 → c'.data.regs rAcc = 0) :
    SmTInv w hp x bodyLen c' := by
  have hHp := hr regHp (by decide); have hW := hr rW (by decide)
  have hE := hr rEnd (by decide); have hP := hr rPos (by decide)
  have hD := hr rDepth (by decide); have hPt := hr rPtr (by decide); have hRm := hr rRem (by decide)
  obtain ⟨r1, r2, r3, r4, r5, _, _, m1, m2, hBuf⟩ := hI
  refine ⟨hHp.trans r1, hW.trans r2, hE.trans r3, hP ▸ r4, hD ▸ r5, hM, hSA,
    hm ▸ m1, hm ▸ m2, fun hlt => ?_⟩
  rw [hP] at hlt ⊢; obtain ⟨b1, b2, b3, b4⟩ := hBuf hlt
  exact ⟨hRm ▸ b1, hRm ▸ b2, hPt ▸ b3, by rw [hRm, hPt]; exact b4⟩

private theorem smTInv_of_keep {w hp x bodyLen : Nat} {c c' : RAMCfg numRegs}
    (hI : SmTInv w hp x bodyLen c) (hm : c'.data.mem = c.data.mem)
    (hr : ∀ i, smKeepCore i = true → c'.data.regs i = c.data.regs i) :
    SmTInv w hp x bodyLen c' :=
  smTInv_of_base hI hm (fun i hi => hr i (by fin_cases i <;> revert hi <;> decide))
    (by rw [hr rMode (by decide)]; exact hI.2.2.2.2.2.1)
    (fun h0 => by rw [hr rAcc (by decide)]; exact hI.2.2.2.2.2.2.1 ((hr rShift (by decide)).symm.trans h0))

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

private theorem pt_smKeep {o len hp x bodyLen B : Nat} (is : List (RAMInstr numRegs))
    (hb : BlockAt p o is) (hlen : is.length = len := by rfl)
    (hnm : isNoMemSimpleAll is = true := by decide)
    (hkp : progPreserves smKeepCore is = true := by decide) :
    PostTouched (spec := spec) w M p o len (SmTInv w hp x bodyLen) (SmTInv w hp x bodyLen) B :=
  pt_noMem is hb hlen hnm fun c _ hI _ =>
    smTInv_of_keep hI (execs_mem_of_noMemSimpleAll hnm c) (execs_preserves smKeepCore is c hkp)

private theorem pt_smKeepP {o len hp x bodyLen B : Nat} (is : List (RAMInstr numRegs))
    {P Q : RAMCfg numRegs → Prop} (hb : BlockAt p o is)
    (hlen : is.length = len := by rfl) (hnm : isNoMemSimpleAll is = true := by decide)
    (hkp : progPreserves smKeepCore is = true := by decide)
    (hQ : ∀ c, SmTInv w hp x bodyLen c → P c → Q (execs is c)) :
    PostTouched (spec := spec) w M p o len
      (fun c => SmTInv w hp x bodyLen c ∧ P c) (fun c => SmTInv w hp x bodyLen c ∧ Q c) B :=
  pt_noMem is hb hlen hnm fun c _ ⟨hI, hP⟩ _ =>
    ⟨smTInv_of_keep hI (execs_mem_of_noMemSimpleAll hnm c) (execs_preserves smKeepCore is c hkp), hQ c hI hP⟩

private theorem pt_smBase {o len hp x bodyLen B : Nat} (is : List (RAMInstr numRegs))
    {P Q : RAMCfg numRegs → Prop} (hb : BlockAt p o is)
    (hlen : is.length = len := by rfl) (hnm : isNoMemSimpleAll is = true := by decide)
    (hkp : progPreserves smKeepBase is = true := by decide)
    (hM : ∀ c, SmTInv w hp x bodyLen c → P c → SmValidMode ((execs is c).data.regs rMode))
    (hSA : ∀ c, SmTInv w hp x bodyLen c → P c →
      (execs is c).data.regs rShift = 0 → (execs is c).data.regs rAcc = 0)
    (hQ : ∀ c, SmTInv w hp x bodyLen c → P c → Q (execs is c)) :
    PostTouched (spec := spec) w M p o len
      (fun c => SmTInv w hp x bodyLen c ∧ P c) (fun c => SmTInv w hp x bodyLen c ∧ Q c) B :=
  pt_noMem is hb hlen hnm fun c _ ⟨hI, hP⟩ _ =>
    ⟨smTInv_of_base hI (execs_mem_of_noMemSimpleAll hnm c) (execs_preserves smKeepBase is c hkp)
      (hM c hI hP) (hSA c hI hP), hQ c hI hP⟩

private theorem pt_smInv {o len hp x bodyLen B : Nat} (is : List (RAMInstr numRegs))
    (hb : BlockAt p o is) (hlen : is.length = len := by rfl)
    (hnm : isNoMemSimpleAll is = true := by decide)
    (hkp : progPreserves smKeepBase is = true := by decide)
    (hM : ∀ c, SmTInv w hp x bodyLen c → SmValidMode ((execs is c).data.regs rMode))
    (hSA : ∀ c, SmTInv w hp x bodyLen c →
      (execs is c).data.regs rShift = 0 → (execs is c).data.regs rAcc = 0) :
    PostTouched (spec := spec) w M p o len (SmTInv w hp x bodyLen) (SmTInv w hp x bodyLen) B :=
  pt_noMem is hb hlen hnm fun c _ hI _ =>
    smTInv_of_base hI (execs_mem_of_noMemSimpleAll hnm c) (execs_preserves smKeepBase is c hkp)
      (hM c hI) (hSA c hI)

private theorem smSyncCode_pt (o : Nat) (hb : BlockAt p o smSyncCode)
    (hp x bodyLen B : Nat) (hw0 : 0 < w)
    (hxh : x + 1 + 9 * bodyLen / w + 1 ≤ hp) (hB : hp + 127 ≤ B) :
    PostTouched (spec := spec) w M p o 15
      (fun c => c.data.regs regHp = hp ∧ c.data.regs rW = w ∧
        c.data.mem (hp + 126) = x + 1 ∧ c.data.regs rPos < bodyLen)
      (fun c => c.data.regs regHp = hp ∧ c.data.regs rW = w ∧
        SmBufRel w x (c.data.regs rPos) c) B := by
  refine pt_simple smSyncCode hb rfl rfl
    (fun c _ ⟨hH, hW, hm126, hpos⟩ _ => ?_) (fun c _ ⟨hH, hW, hm126, _⟩ _ => ?_)
  · have hdiv : 9 * c.data.regs rPos / w ≤ 9 * bodyLen / w := Nat.div_le_div_right (by omega)
    have _ := Nat.zero_le (9 * c.data.regs rPos / w); have _ := Nat.zero_le (9 * bodyLen / w)
    simp +decide only [smSyncCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
      set_regs, set_mem, Function.update_apply, ite_true, ite_false, true_and, and_true]
    rw [hH, hW, show hp + (63 + 63) = hp + 126 by omega, hm126]; exact ⟨by omega, by omega⟩
  · have hmod_lt := Nat.mod_lt (9 * c.data.regs rPos) hw0
    have hdiv_mod := Nat.div_add_mod (9 * c.data.regs rPos) w
    simp +decide only [SmBufRel, smSyncCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
      set_mem, Function.update_apply, ite_true, ite_false]
    rw [hH, hW, show hp + (63 + 63) = hp + 126 by omega, hm126]
    simp only [true_and]
    set q := (9 * c.data.regs rPos) / w; have _ : 0 ≤ q := Nat.zero_le _
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [show x + 1 + q + 1 - (x + 1) = q + 1 by omega, Nat.mul_add, Nat.mul_one]; omega

private theorem smAddSync_pt (reg : Fin numRegs) {o hp x bodyLen B : Nat}
    (hb : BlockAt p o ([.bin .add rPos rPos reg] ++ smSyncCode))
    (hw0 : 0 < w) (hxh : x + 1 + 9 * bodyLen / w + 1 ≤ hp) (hB : hp + 127 ≤ B) (hlen9 : 9 ≤ bodyLen) :
    PostTouched (spec := spec) w M p o 16
      (fun c => SmTInv w hp x bodyLen c ∧ c.data.regs rPos + c.data.regs reg ≤ bodyLen - 8)
      (SmTInv w hp x bodyLen) B := by
  obtain ⟨hbAdd, hbSy⟩ := blockAt_split_wp 1 hb rfl
  have sAdd : PostTouched (spec := spec) w M p o 1
      (fun c => SmTInv w hp x bodyLen c ∧ c.data.regs rPos + c.data.regs reg ≤ bodyLen - 8)
      (fun c => c.data.regs regHp = hp ∧ c.data.regs rW = w ∧ c.data.regs rEnd = bodyLen - 8 ∧
        c.data.regs rPos ≤ bodyLen - 8 ∧ c.data.regs rDepth ≤ 100 ∧ SmValidMode (c.data.regs rMode) ∧
        (c.data.regs rShift = 0 → c.data.regs rAcc = 0) ∧
        c.data.mem (hp + 126) = x + 1 ∧ c.data.mem (hp + 109) ≤ bodyLen - 8) B :=
    pt_noMem [.bin .add rPos rPos reg] hbAdd rfl rfl
      fun c _ ⟨⟨hH, hW, hE, _, hD, hM, hSA, hm126, hm109, _⟩, hle⟩ _ => by
        simp +decide only [execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
          Function.update_apply, ite_true, ite_false]
        rw [hH, hW, hE]; exact ⟨rfl, rfl, rfl, hle, hD, hM, hSA, hm126, hm109⟩
  have sSy := PostTouched.keepMem
    (fun m => m (hp + 126) = x + 1 ∧ m (hp + 109) ≤ bodyLen - 8) hbSy rfl (by decide)
    (PostTouched.keepRegs
      (fun i => decide (i = rEnd ∨ i = rPos ∨ i = rDepth ∨ i = rMode ∨ i = rAcc ∨ i = rShift))
      (fun c => c.data.regs rEnd = bodyLen - 8 ∧ c.data.regs rPos ≤ bodyLen - 8 ∧
        c.data.regs rDepth ≤ 100 ∧ SmValidMode (c.data.regs rMode) ∧
        (c.data.regs rShift = 0 → c.data.regs rAcc = 0))
      hbSy rfl (by decide)
      (fun _ _ ⟨hE, hp0, hD, hM, hSA⟩ hk =>
        ⟨(hk rEnd (by decide)).trans hE, (hk rPos (by decide)) ▸ hp0, (hk rDepth (by decide)) ▸ hD,
         (hk rMode (by decide)) ▸ hM, fun h0 => by rw [hk rAcc (by decide)]; exact hSA ((hk rShift (by decide)).symm.trans h0)⟩)
      (smSyncCode_pt (spec := spec) (w := w) (M := M) (o + 1) hbSy hp x bodyLen B hw0 hxh hB))
  exact (sAdd.seqP (sSy.mono2
    (fun _ ⟨hH, hW, hE, hp0, hD, hM, hSA, hm126, hm109⟩ =>
      ⟨⟨⟨hH, hW, hm126, by omega⟩, hE, hp0, hD, hM, hSA⟩, hm126, hm109⟩)
    (fun _ ⟨⟨⟨hH, hW, hBuf⟩, hE, hp0, hD, hM, hSA⟩, hm126, hm109⟩ =>
      ⟨hH, hW, hE, hp0, hD, hM, hSA, hm126, hm109, fun _ => hBuf⟩))).len_eq rfl

private theorem readByteBlock_pt (o : Nat) (hb : BlockAt p o (readByteBlock o))
    (hp x bodyLen pos B : Nat) (hw : 64 ≤ w) (hpos : pos < bodyLen)
    (hxh : x + 1 + 9 * bodyLen / w + 1 ≤ hp) (hB : hp + 127 ≤ B) :
    PostTouched (spec := spec) w M p o 26
      (fun c => c.data.regs rW = w ∧ c.data.regs rPos = pos ∧ SmBufRel w x pos c)
      (fun c => c.data.regs rPos = pos + 1 ∧ SmBufRel w x (pos + 1) c) B := by
  have hbPre : BlockAt p o [.const t3 1, .bin .add rPos rPos t3, .const t2 9] := hb.left
  have hbIte : BlockAt p (o + 3) (iteCode (.lt t2 rRem) slowReadCode fastReadCode (o + 3)) := hb.right
  obtain ⟨_, hbSlow, _, hbFast⟩ := blockAt_iteCode_parts hbIte
  have sPre : PostTouched (spec := spec) w M p o 3
      (fun c => c.data.regs rW = w ∧ c.data.regs rPos = pos ∧ SmBufRel w x pos c)
      (fun c => c.data.regs rW = w ∧ c.data.regs rPos = pos + 1 ∧
        c.data.regs t2 = 9 ∧ c.data.regs t3 = 1 ∧ SmBufRel w x pos c) B :=
    pt_noMem _ hbPre rfl (by decide) fun c _ ⟨hW, hp0, hr1, hrw, hptr, heq⟩ _ => by
      simp +decide only [SmBufRel, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
        Function.update_apply, ite_true, ite_false]
      rw [hW, hp0]; exact ⟨rfl, rfl, trivial, trivial, hr1, hrw, hptr, heq⟩
  have sSlow : PostTouched (spec := spec) w M p (o + 4) 15
      (fun c => c.data.regs rW = w ∧ c.data.regs rPos = pos + 1 ∧
        c.data.regs t2 = 9 ∧ c.data.regs t3 = 1 ∧ c.data.regs rRem ≤ 9 ∧ SmBufRel w x pos c)
      (fun c => c.data.regs rPos = pos + 1 ∧ SmBufRel w x (pos + 1) c) B := by
    refine pt_simple slowReadCode hbSlow rfl rfl
      (fun c _ ⟨_, _, _, _, hr9, _, _, hptr, heq⟩ _ => ?_)
      (fun c _ ⟨hW, hp1, _, ht3, hr9, hr1, _, hptr, heq⟩ _ => ?_)
    · have hle : w * (c.data.regs rPtr - (x + 1)) ≤ 9 * bodyLen := by omega
      have hdiv : c.data.regs rPtr - (x + 1) ≤ 9 * bodyLen / w := by
        have hd := Nat.div_le_div_right (c := w) hle; rwa [Nat.mul_div_right _ (by omega)] at hd
      simp +decide only [slowReadCode, InstrsTouchedBelow, InstrTouchedBelow, and_true]; omega
    · simp +decide only [SmBufRel, slowReadCode, execs_cons, execs_nil, exec, RAMBinOp.eval,
        set_regs, Function.update_apply, ite_true, ite_false]
      rw [hW, hp1, ht3]
      refine ⟨rfl, by omega, by omega, by omega, ?_⟩
      rw [show c.data.regs rPtr + 1 - (x + 1) = (c.data.regs rPtr - (x + 1)) + 1 by omega,
        show w * (c.data.regs rPtr - (x + 1) + 1) = w * (c.data.regs rPtr - (x + 1)) + w by ring, ← heq]
      omega
  have sFast : PostTouched (spec := spec) w M p (o + 20) 6
      (fun c => c.data.regs rPos = pos + 1 ∧ c.data.regs t2 = 9 ∧
        9 < c.data.regs rRem ∧ SmBufRel w x pos c)
      (fun c => c.data.regs rPos = pos + 1 ∧ SmBufRel w x (pos + 1) c) B :=
    pt_noMem fastReadCode hbFast rfl (by decide) fun c _ ⟨hp1, ht2, hgt9, _, hrw, hptr, heq⟩ _ => by
      simp +decide only [SmBufRel, fastReadCode, execs_cons, execs_nil, exec, RAMBinOp.eval,
        set_regs, Function.update_apply, ite_true, ite_false]
      rw [hp1, ht2]; exact ⟨rfl, by omega, by omega, hptr, by omega⟩
  exact (sPre.seqP (pt_ite (.lt t2 rRem) slowReadCode fastReadCode hbIte rfl rfl sSlow sFast
    (fun c _ ⟨hW, hp1, ht2, ht3, hB0⟩ hcnd => by
      dsimp only [goto, condHolds] at hcnd ⊢; rw [ht2] at hcnd
      exact ⟨hW, hp1, ht2, ht3, by simp at hcnd; omega, hB0⟩)
    (fun c _ ⟨_, hp1, ht2, _, hB0⟩ hcnd => by
      dsimp only [goto, condHolds] at hcnd ⊢; rw [ht2] at hcnd
      exact ⟨hp1, ht2, of_decide_eq_true hcnd, hB0⟩))).len_eq rfl

private theorem smFail_pt {oF hp x bodyLen B : Nat} (hbf : BlockAt p oF smFailCode) (hB : hp + 127 ≤ B) :
    PostTouched (spec := spec) w M p oF 6 (SmFailPre w hp x bodyLen) (SmTInv w hp x bodyLen) B := by
  refine pt_simple smFailCode hbf rfl rfl
    (fun c _ ⟨hH, _⟩ _ => by
      simp +decide only [smFailCode, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
        Function.update_apply, ite_false, true_and, and_true]; rw [hH]; omega)
    (fun c _ ⟨hH, hW, hE, hD, hm126, hm109⟩ _ => ?_)
  simp +decide only [SmTInv, SmValidMode, smFailCode, execs_cons, execs_nil, exec, set_regs, set_mem,
    Function.update_apply, ite_true, ite_false]
  rw [hH, hW, hE]
  exact ⟨rfl, rfl, rfl, le_refl _, hD, trivial, trivial,
    by rw [ite_eq_right (by omega)]; exact hm126,
    by rw [ite_eq_right (by omega)]; exact hm109, fun hlt => absurd hlt (Nat.lt_irrefl _)⟩

private theorem skipFixedBy_pt {oK hp x bodyLen B : Nat} (hbk : BlockAt p oK (skipFixedBy oK))
    (hw0 : 0 < w) (hxh : x + 1 + 9 * bodyLen / w + 1 ≤ hp) (hB : hp + 127 ≤ B) (hlen9 : 9 ≤ bodyLen) :
    PostTouched (spec := spec) w M p oK 25 (SmTInv w hp x bodyLen) (SmTInv w hp x bodyLen) B := by
  obtain ⟨hbSub, hbkR⟩ := blockAt_cons_wp hbk
  obtain ⟨hbSkOk, hbSkFail⟩ := blockAt_iteCode_len_parts 16 hbkR rfl
  have sSub := (pt_smKeepP (spec := spec) (w := w) (M := M) (hp := hp) (x := x) (bodyLen := bodyLen) (B := B)
    [.bin .sub t3 rEnd rPos] hbSub (P := fun _ => True) (Q := fun c => c.data.regs t3 = bodyLen - 8 - c.data.regs rPos)
    (hQ := fun c hI _ => by
      simp +decide only [execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
        Function.update_apply, ite_true, ite_false]; rw [hI.2.2.1])).mono2 (fun _ h => ⟨h, trivial⟩) (fun _ h => h)
  exact (sSub.seqP (pt_ite (.lt t3 t2) _ smFailCode hbkR rfl rfl
    (smAddSync_pt t2 hbSkOk hw0 hxh hB hlen9) (smFail_pt hbSkFail hB)
    (fun c _ ⟨hI, ht3⟩ hcnd => by
      dsimp only [goto, condHolds] at hcnd ⊢; rw [ht3] at hcnd
      have := hI.2.2.2.1; exact ⟨hI, by simp at hcnd; omega⟩)
    (fun _ _ ⟨hI, _⟩ _ => hI.toFailPre))).len_eq rfl

private theorem skipNonEndDisp_pt {oS hp x bodyLen B : Nat} (hbs : BlockAt p oS (skipNonEndDisp oS))
    (hw0 : 0 < w) (hxh : x + 1 + 9 * bodyLen / w + 1 ≤ hp) (hB : hp + 127 ≤ B) (hlen9 : 9 ≤ bodyLen) :
    PostTouched (spec := spec) w M p oS 70
      (fun c => SmTInv w hp x bodyLen c ∧ c.data.regs rDepth < 100) (SmTInv w hp x bodyLen) B := by
  obtain ⟨hbS0, hbsR⟩ := blockAt_cons_wp hbs
  obtain ⟨hbSc, hbPush⟩ := blockAt_iteCode_len_parts 63 hbsR (by simp)
  obtain ⟨hbScE, hbScT⟩ := blockAt_iteCode_len_parts 60 hbSc (by simp [iteCode])
  obtain ⟨hbScEC, hbScEI⟩ := blockAt_split_wp 1 hbScE rfl
  obtain ⟨hbFx, hb114⟩ := blockAt_iteCode_len_parts 55 hbScEI (by simp)
  obtain ⟨hbFxC, hbFxI⟩ := blockAt_split_wp 1 (blockAt_congr_arg (oS + 5) skipFixedDisp (oS + 5) hbFx (by omega) (by omega)) rfl
  obtain ⟨hbFx8, hbFx4⟩ := blockAt_iteCode_len_parts 26 hbFxI (by simp)
  obtain ⟨hbFx8C, hbFx8K0⟩ := blockAt_split_wp 1 hbFx8 rfl
  obtain ⟨hbFx4C, hbFx4K0⟩ := blockAt_split_wp 1 hbFx4 rfl
  have sPush : PostTouched (spec := spec) w M p (oS + 66) 4
      (fun c => SmTInv w hp x bodyLen c ∧ c.data.regs rDepth < 100) (SmTInv w hp x bodyLen) B :=
    pt_simple pushGroupCode hbPush rfl rfl
      (fun c _ ⟨hI, hDlt⟩ _ => by
        simp +decide only [pushGroupCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
          set_regs, Function.update_apply, ite_true, ite_false, true_and, and_true]; rw [hI.1]; omega)
      (fun c _ ⟨⟨hH, hW, hE, hp0, _, hM, hSA, hm126, hm109, hBuf⟩, hDlt⟩ _ => by
        simp +decide only [SmTInv, SmBufRel, pushGroupCode, execs_cons, execs_nil, exec, RAMBinOp.eval,
          set_regs, set_mem, Function.update_apply, ite_true, ite_false]
        rw [hH, hW, hE]
        exact ⟨rfl, rfl, rfl, hp0, by omega, hM, hSA,
          by rw [ite_eq_right (by omega)]; exact hm126, by rw [ite_eq_right (by omega)]; exact hm109, hBuf⟩)
  have sM1 := pt_smInv (spec := spec) (w := w) (M := M) (hp := hp) (x := x) (bodyLen := bodyLen) (B := B) [.const rMode 1] hbScT
    (hM := fun _ _ => by simp +decide [SmValidMode, execs_cons, execs_nil, exec, set_regs])
    (hSA := fun _ hI h0 => by
      simp +decide only [execs_cons, execs_nil, exec, set_regs, Function.update_apply, ite_false] at h0 ⊢; exact hI.2.2.2.2.2.2.1 h0)
  have s114 := pt_smInv (spec := spec) (w := w) (M := M) (hp := hp) (x := x) (bodyLen := bodyLen) (B := B)
    [.const t2 57, .bin .add rMode t2 t2] hb114
    (hM := fun _ _ => by simp +decide [SmValidMode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs])
    (hSA := fun _ hI h0 => by
      simp +decide only [execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, Function.update_apply, ite_false] at h0 ⊢; exact hI.2.2.2.2.2.2.1 h0)
  have sFx : PostTouched (spec := spec) w M p (oS + 5) 55 (SmTInv w hp x bodyLen) (SmTInv w hp x bodyLen) B :=
    ((pt_smKeep _ hbFxC).seqP (pt_ite (le := 26) (lt := 26) (.eq t3 t2) _ _ hbFxI (by simp) (by simp)
      (((pt_smKeep _ hbFx8C).seqP (skipFixedBy_pt (blockAt_congr_arg (oS + 8) skipFixedBy (oS + 8) hbFx8K0 (by omega) (by omega)) hw0 hxh hB hlen9)).len_eq rfl)
      (((pt_smKeep _ hbFx4C).seqP (skipFixedBy_pt (blockAt_congr_arg (oS + 35) skipFixedBy (oS + 35) hbFx4K0 (by omega) (by omega)) hw0 hxh hB hlen9)).len_eq rfl)
      (fun _ _ h _ => h) (fun _ _ h _ => h))).len_eq rfl
  have sScE := ((pt_smKeep _ hbScEC).seqP (pt_ite (.eq t3 t2) _ _ hbScEI (by simp) rfl sFx s114 (fun _ _ h _ => h) (fun _ _ h _ => h))).len_eq rfl
  have sSc := pt_ite (.eq t3 rAcc) _ _ hbSc (by simp [iteCode]) rfl sScE sM1 (fun _ _ h _ => h) (fun _ _ h _ => h)
  have sC0 := pt_smKeepP (spec := spec) (w := w) (M := M) (hp := hp) (x := x) (bodyLen := bodyLen) (B := B) [.const t2 3] hbS0
    (P := fun c => c.data.regs rDepth < 100) (Q := fun c => c.data.regs rDepth < 100)
    (hQ := fun _ _ h => by simpa +decide [execs_cons, execs_nil, exec, set_regs] using h)
  exact (sC0.seqP (pt_ite (.eq t3 t2) _ _ hbsR (by simp) rfl sSc sPush
    (fun _ _ ⟨hI, _⟩ _ => hI) (fun _ _ h _ => h))).len_eq rfl

private theorem valDisp_pt {oV hp x bodyLen B : Nat} (hbValD : BlockAt p oV (valDisp oV))
    (hw0 : 0 < w) (hxh : x + 1 + 9 * bodyLen / w + 1 ≤ hp) (hB : hp + 127 ≤ B) (hlen9 : 9 ≤ bodyLen) :
    PostTouched (spec := spec) w M p oV 52 (SmTInv w hp x bodyLen) (SmTInv w hp x bodyLen) B := by
  obtain ⟨hbVP, hbValDI⟩ := blockAt_split_wp 2 hbValD rfl
  obtain ⟨hbVS, hbVL⟩ := blockAt_iteCode_len_parts 13 hbValDI (by simp)
  have sVP := (pt_smKeepP (spec := spec) (w := w) (M := M) (hp := hp) (x := x) (bodyLen := bodyLen) (B := B)
    [.const t2 52, .bin .add t2 t2 t2] hbVP (P := fun _ => True) (Q := fun c => c.data.regs t2 = 104)
    (hQ := fun _ _ _ => by simp +decide [execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs])).mono2
    (fun _ h => ⟨h, trivial⟩) (fun _ h => h)
  have sVS : PostTouched (spec := spec) w M p (oV + 3) 13
      (fun c => SmTInv w hp x bodyLen c ∧ c.data.regs rMode ≤ 104) (SmTInv w hp x bodyLen) B := by
    obtain ⟨hbVC, hbVSI⟩ := blockAt_cons_wp hbVS
    obtain ⟨hbVU32, hbV0⟩ := blockAt_iteCode_len_parts 9 hbVSI rfl
    have sVC := pt_smKeepP (spec := spec) (w := w) (M := M) (hp := hp) (x := x) (bodyLen := bodyLen) (B := B) [.const t2 1] hbVC
      (P := fun c => c.data.regs rMode ≤ 104) (Q := fun c => c.data.regs rMode ≤ 104 ∧ c.data.regs t2 = 1)
      (hQ := fun _ _ h => by simp +decide [execs_cons, execs_nil, exec, set_regs, h])
    have sVU32 : PostTouched (spec := spec) w M p (oV + 5) 9
        (fun c => SmTInv w hp x bodyLen c ∧ c.data.regs rMode ≤ 104 ∧ c.data.regs t2 = 1) (SmTInv w hp x bodyLen) B :=
      pt_simple valU32Code hbVU32 rfl rfl
        (fun c _ ⟨hI, hM, ht2⟩ _ => by
          simp +decide only [valU32Code, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
            set_regs, Function.update_apply, ite_true, ite_false, true_and, and_true]
          rw [hI.1, ht2]; exact ⟨by omega, by omega⟩)
        (fun c _ ⟨⟨hH, hW, hE, hp0, hD, _, hSA, hm126, hm109, hBuf⟩, hM, ht2⟩ _ => by
          simp +decide only [SmTInv, SmValidMode, SmBufRel, valU32Code, execs_cons, execs_nil, exec,
            RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true, ite_false]
          rw [hH, hW, hE, ht2]
          exact ⟨rfl, rfl, rfl, hp0, hD, trivial, hSA,
            by rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact hm126,
            by rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact hm109, hBuf⟩)
    have sV0 := pt_smInv (spec := spec) (w := w) (M := M) (hp := hp) (x := x) (bodyLen := bodyLen) (B := B) [.const rMode 0] hbV0
      (hM := fun _ _ => by simp +decide [SmValidMode, execs_cons, execs_nil, exec, set_regs])
      (hSA := fun _ hI h0 => by
        simp +decide only [execs_cons, execs_nil, exec, set_regs, Function.update_apply, ite_false] at h0 ⊢; exact hI.2.2.2.2.2.2.1 h0)
    exact (sVC.seqP (pt_ite (.eq rMode t2) valU32Code [.const rMode 0] hbVSI rfl rfl sVU32 sV0
      (fun _ _ h _ => h) (fun _ _ ⟨hI, _⟩ _ => hI))).len_eq rfl
  have sVL : PostTouched (spec := spec) w M p (oV + 17) 35 (SmTInv w hp x bodyLen) (SmTInv w hp x bodyLen) B := by
    obtain ⟨hbVSub, hbVLI⟩ := blockAt_cons_wp hbVL
    obtain ⟨hbVLOk, hbVLF⟩ := blockAt_iteCode_len_parts 26 hbVLI (by simp [iteCode])
    obtain ⟨hbVLSt, hbVLOkI⟩ := blockAt_split_wp 8 hbVLOk rfl
    obtain ⟨hbVLAdv, _⟩ := blockAt_iteCode_len_parts 16 hbVLOkI rfl
    have sVSub := (pt_smKeepP (spec := spec) (w := w) (M := M) (hp := hp) (x := x) (bodyLen := bodyLen) (B := B)
      [.bin .sub t3 rEnd rPos] hbVSub (P := fun _ => True) (Q := fun c => c.data.regs t3 = bodyLen - 8 - c.data.regs rPos)
      (hQ := fun c hI _ => by
        simp +decide only [execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
          Function.update_apply, ite_true, ite_false]; rw [hI.2.2.1])).mono2 (fun _ h => ⟨h, trivial⟩) (fun _ h => h)
    have sStSl : PostTouched (spec := spec) w M p (oV + 19) 8
        (fun c => SmTInv w hp x bodyLen c ∧ c.data.regs rPos + c.data.regs t1 ≤ bodyLen - 8)
        (fun c => SmTInv w hp x bodyLen c ∧ c.data.regs rPos + c.data.regs t1 ≤ bodyLen - 8) B :=
      pt_simple valStoreSlice hbVLSt rfl rfl
        (fun c _ ⟨hI, _⟩ _ => by
          have hM := hI.2.2.2.2.2.1; unfold SmValidMode at hM
          simp +decide only [valStoreSlice, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
            set_regs, Function.update_apply, ite_true, ite_false, true_and, and_true]
          rw [hI.1]; exact ⟨by omega, by omega, by omega⟩)
        (fun c _ ⟨⟨hH, hW, hE, hp0, hD, hM, hSA, hm126, hm109, hBuf⟩, hple⟩ _ => by
          unfold SmValidMode at hM
          simp +decide only [SmTInv, SmValidMode, SmBufRel, valStoreSlice, execs_cons, execs_nil, exec,
            RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true, ite_false]
          rw [hH, hW, hE]
          refine ⟨⟨rfl, rfl, rfl, hp0, hD, trivial, hSA,
            by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact hm126,
            ?_, hBuf⟩, hple⟩
          by_cases h108 : c.data.regs rMode = 108
          · rw [h108, ite_eq_right (by omega), ite_eq_left (by omega)]; exact hp0
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact hm109)
    have sVLOk := (sStSl.seqP (PostTouched.of_iteCode_empty_then_len 16 (.eq t1 rMode) _ hbVLOkI rfl
      (fun _ _ h => h) (smAddSync_pt t1 hbVLAdv hw0 hxh hB hlen9)
      (fun _ _ h _ => h) (fun _ _ ⟨hI, _⟩ _ => hI))).len_eq rfl
    exact (sVSub.seqP (pt_ite (.lt t3 t1) _ smFailCode hbVLI (by simp [iteCode]) rfl sVLOk (smFail_pt hbVLF hB)
      (fun c _ ⟨hI, ht3⟩ hcnd => by
        dsimp only [goto, condHolds] at hcnd ⊢; rw [ht3] at hcnd
        have := hI.2.2.2.1; exact ⟨hI, by simp at hcnd; omega⟩)
      (fun _ _ ⟨hI, _⟩ _ => hI.toFailPre))).len_eq rfl
  exact (sVP.seqP (pt_ite (.lt t2 rMode) _ _ hbValDI (by simp) (by simp) sVS sVL
    (fun c _ ⟨hI, ht2⟩ hcnd => by
      dsimp only [goto, condHolds] at hcnd ⊢; rw [ht2] at hcnd; exact ⟨hI, by simp at hcnd; omega⟩)
    (fun _ _ ⟨hI, _⟩ _ => hI))).len_eq rfl

private theorem keyDisp_pt {oK hp x bodyLen B : Nat} (hbKeyD : BlockAt p oK (keyDisp oK))
    (hw0 : 0 < w) (hxh : x + 1 + 9 * bodyLen / w + 1 ≤ hp) (hB : hp + 127 ≤ B) (hlen9 : 9 ≤ bodyLen) :
    PostTouched (spec := spec) w M p oK 241
      (fun c => SmTInv w hp x bodyLen c ∧ c.data.regs rAcc = 0) (SmTInv w hp x bodyLen) B := by
  obtain ⟨hbKC0, hbKeyDI⟩ := blockAt_cons_wp hbKeyD
  obtain ⟨hbKF1, hbKT1⟩ := blockAt_iteCode_len_parts 6 hbKeyDI rfl
  obtain ⟨hbKSh32, hbKT1I⟩ := blockAt_split_wp 2 hbKT1 rfl
  obtain ⟨hbKF2, hbKT2⟩ := blockAt_iteCode_len_parts 6 hbKT1I rfl
  obtain ⟨hbKSplit, hbKT2I⟩ := blockAt_split_wp 5 hbKT2 rfl
  obtain ⟨hbKF3, hbKDepthI⟩ := blockAt_iteCode_len_parts 6 hbKT2I rfl
  obtain ⟨hbTopK, hbInnerK⟩ := blockAt_iteCode_len_parts 112 hbKDepthI (by simp)
  have sTopK : PostTouched (spec := spec) w M p (oK + 33) 112
      (fun c => SmTInv w hp x bodyLen c ∧ c.data.regs rDepth = 0 ∧ c.data.regs rAcc = 0 ∧ 1 ≤ c.data.regs t1)
      (SmTInv w hp x bodyLen) B := by
    obtain ⟨hbTC, hbTopKI⟩ := blockAt_cons_wp hbTopK
    obtain ⟨hbKnown, hbUnk⟩ := blockAt_iteCode_len_parts 30 hbTopKI (by simp)
    have sKnown : PostTouched (spec := spec) w M p (oK + 35) 30
        (fun c => SmTInv w hp x bodyLen c ∧ c.data.regs rAcc = 0 ∧ 1 ≤ c.data.regs t1 ∧ c.data.regs t1 ≤ 6)
        (SmTInv w hp x bodyLen) B := by
      let KnP (c : RAMCfg numRegs) : Prop := c.data.regs rAcc = 0 ∧ 1 ≤ c.data.regs t1 ∧ c.data.regs t1 ≤ 6
      obtain ⟨hbKP, hbKnownI⟩ := blockAt_split_wp 2 hbKnown rfl
      obtain ⟨hbKB, hbKU⟩ := blockAt_iteCode_len_parts 14 hbKnownI (by simp)
      obtain ⟨hbKBP, hbKBI⟩ := blockAt_split_wp 2 hbKB rfl
      obtain ⟨hbKBF, hbKBOk⟩ := blockAt_iteCode_len_parts 6 hbKBI rfl
      obtain ⟨hbKUP, hbKUI⟩ := blockAt_cons_wp hbKU
      obtain ⟨hbKUF, hbKUOk⟩ := blockAt_iteCode_len_parts 6 hbKUI rfl
      have sKn (code : List (RAMInstr numRegs)) {o' l' : Nat} (hbc : BlockAt p o' code)
          (hl : code.length = l' := by rfl) (hnm : isNoMemSimpleAll code = true := by decide)
          (hkp : progPreserves smKeepBase code = true := by decide)
          (hM : ∀ c, SmTInv w hp x bodyLen c → KnP c → SmValidMode ((execs code c).data.regs rMode))
          (hQ : ∀ c, KnP c → KnP (execs code c)) :
          PostTouched (spec := spec) w M p o' l' (fun c => SmTInv w hp x bodyLen c ∧ KnP c)
            (fun c => SmTInv w hp x bodyLen c ∧ KnP c) B :=
        pt_smBase code hbc hl hnm hkp hM (fun c _ hK _ => (hQ c hK).1) (fun c _ hK => hQ c hK)
      have sKB := ((sKn _ hbKBP (hM := fun _ hI _ => by simpa +decide [execs_cons, execs_nil, exec, set_regs] using hI.2.2.2.2.2.1)
          (hQ := fun _ h => by simpa +decide [KnP, execs_cons, execs_nil, exec, set_regs] using h)).seqP
        (pt_ite (.eq t3 t2) smFailCode _ hbKBI rfl rfl (smFail_pt hbKBF hB)
          ((sKn _ hbKBOk (hM := fun _ _ ⟨_, h1, h6⟩ => by
              simp +decide only [SmValidMode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, Function.update_apply, ite_true, ite_false]; omega)
            (hQ := fun _ h => by simpa +decide [KnP, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs] using h)).mono2 (fun _ h => h) (fun _ h => h.1))
          (fun _ _ ⟨hI, _⟩ _ => hI.toFailPre) (fun _ _ h _ => h))).len_eq rfl
      have sKU := ((sKn _ hbKUP (hM := fun _ hI _ => by simpa +decide [execs_cons, execs_nil, exec, set_regs] using hI.2.2.2.2.2.1)
          (hQ := fun _ h => by simpa +decide [KnP, execs_cons, execs_nil, exec, set_regs] using h)).seqP
        (pt_ite (.eq t3 rAcc) smFailCode _ hbKUI rfl rfl (smFail_pt hbKUF hB)
          ((sKn _ hbKUOk (hM := fun _ _ ⟨_, h1, h6⟩ => by
              simp +decide only [SmValidMode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, Function.update_apply, ite_true, ite_false]; omega)
            (hQ := fun _ h => by simpa +decide [KnP, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs] using h)).mono2 (fun _ h => h) (fun _ h => h.1))
          (fun _ _ ⟨hI, _⟩ _ => hI.toFailPre) (fun _ _ h _ => h))).len_eq rfl
      exact ((sKn _ hbKP (hM := fun _ hI _ => by simpa +decide [execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs] using hI.2.2.2.2.2.1)
          (hQ := fun _ h => by simpa +decide [KnP, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs] using h)).seqP
        (pt_ite (.eq rShift t2) _ _ hbKnownI (by simp) (by simp) sKB sKU
          (fun _ _ h _ => h) (fun _ _ h _ => h))).len_eq rfl
    obtain ⟨hbUnkC, hbUnkI⟩ := blockAt_split_wp 1 hbUnk rfl
    obtain ⟨hbUnkSk0, hbUnkF⟩ := blockAt_iteCode_len_parts 70 hbUnkI (by simp)
    have sUnk := ((pt_smKeepP (spec := spec) (w := w) (M := M) (hp := hp) (x := x) (bodyLen := bodyLen) (B := B)
        [.const t2 4] hbUnkC (P := fun c => c.data.regs rDepth < 100) (Q := fun c => c.data.regs rDepth < 100)
        (hQ := fun _ _ h => by simpa +decide [execs_cons, execs_nil, exec, set_regs] using h)).seqP
      (pt_ite (.eq t3 t2) _ _ hbUnkI (by simp) rfl
        (skipNonEndDisp_pt (blockAt_congr_arg (oK + 68) skipNonEndDisp (oK + 68) hbUnkSk0 (by omega) (by omega)) hw0 hxh hB hlen9)
        (smFail_pt hbUnkF hB) (fun _ _ h _ => h) (fun _ _ ⟨hI, _⟩ _ => hI.toFailPre))).len_eq rfl
    have sTC := pt_smKeepP (spec := spec) (w := w) (M := M) (hp := hp) (x := x) (bodyLen := bodyLen) (B := B) [.const t2 6] hbTC
      (P := fun c => c.data.regs rDepth = 0 ∧ c.data.regs rAcc = 0 ∧ 1 ≤ c.data.regs t1)
      (Q := fun c => c.data.regs rDepth = 0 ∧ c.data.regs rAcc = 0 ∧ 1 ≤ c.data.regs t1 ∧ c.data.regs t2 = 6)
      (hQ := fun _ _ h => by simp +decide [execs_cons, execs_nil, exec, set_regs, h])
    exact (sTC.seqP (pt_ite (.lt t2 t1) _ _ hbTopKI (by simp) (by simp [iteCode]) sKnown sUnk
      (fun c _ ⟨hI, _, hA, ht1, ht2⟩ hcnd => by
        dsimp only [goto, condHolds] at hcnd ⊢; rw [ht2] at hcnd; exact ⟨hI, hA, ht1, by simp at hcnd; omega⟩)
      (fun _ _ ⟨hI, hD0, _⟩ _ => by dsimp only [goto]; exact ⟨hI, by rw [hD0]; decide⟩))).len_eq rfl
  have sInnerK : PostTouched (spec := spec) w M p (oK + 146) 95
      (fun c => SmTInv w hp x bodyLen c ∧ 0 < c.data.regs rDepth) (SmTInv w hp x bodyLen) B := by
    obtain ⟨hbIC0, hbInnerKI⟩ := blockAt_cons_wp hbInnerK
    obtain ⟨hbInNE, hbInEnd⟩ := blockAt_iteCode_len_parts 80 hbInnerKI (by simp [iteCode])
    obtain ⟨hbInNEC, hbInNEI⟩ := blockAt_split_wp 2 hbInNE rfl
    obtain ⟨hbInNEF, hbInNESk0⟩ := blockAt_iteCode_len_parts 6 hbInNEI rfl
    obtain ⟨hbEndLd, hbInEndI⟩ := blockAt_split_wp 2 hbInEnd rfl
    obtain ⟨hbEndF, hbEndPop⟩ := blockAt_iteCode_len_parts 6 hbInEndI rfl
    have sInNEC := (pt_smKeepP (spec := spec) (w := w) (M := M) (hp := hp) (x := x) (bodyLen := bodyLen) (B := B)
      [.const t2 50, .bin .add t2 t2 t2] hbInNEC (P := fun _ => True) (Q := fun c => c.data.regs t2 = 100)
      (hQ := fun _ _ _ => by simp +decide [execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs])).mono2
      (fun _ h => ⟨h, trivial⟩) (fun _ h => h)
    have sInNE := (sInNEC.seqP (pt_ite (.lt rDepth t2) _ _ hbInNEI rfl (by simp)
      (smFail_pt hbInNEF hB)
      (skipNonEndDisp_pt (blockAt_congr_arg (oK + 158) skipNonEndDisp (oK + 158) hbInNESk0 (by omega) (by omega)) hw0 hxh hB hlen9)
      (fun _ _ ⟨hI, _⟩ _ => hI.toFailPre)
      (fun c _ ⟨hI, ht2⟩ hcnd => by dsimp only [goto, condHolds] at hcnd ⊢; rw [ht2] at hcnd; exact ⟨hI, of_decide_eq_true hcnd⟩))).len_eq rfl
    have sEndLd : PostTouched (spec := spec) w M p (oK + 229) 2
        (SmTInv w hp x bodyLen) (SmTInv w hp x bodyLen) B :=
      pt_simple [.bin .add t2 regHp rDepth, .load t2 t2] hbEndLd rfl rfl
        (fun c _ hI _ => by
          have hD := hI.2.2.2.2.1
          simp +decide only [InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs,
            Function.update_apply, ite_true, true_and, and_true]; rw [hI.1]; omega)
        (fun c _ hI _ => smTInv_of_keep hI (execs_noStore _ c (by decide)) (execs_preserves smKeepCore _ c (by decide)))
    have sEndPop : PostTouched (spec := spec) w M p (oK + 239) 2
        (SmTInv w hp x bodyLen) (SmTInv w hp x bodyLen) B :=
      pt_noMem [.const t2 1, .bin .sub rDepth rDepth t2] hbEndPop rfl (by decide)
        fun c _ ⟨hH, hW, hE, hp0, hD, hM, hSA, hm126, hm109, hBuf⟩ _ => by
          simp +decide only [SmTInv, SmBufRel, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
            Function.update_apply, ite_true, ite_false]
          rw [hH, hW, hE]; exact ⟨rfl, rfl, rfl, hp0, by omega, hM, hSA, hm126, hm109, hBuf⟩
    have sEnd := (sEndLd.seqP (pt_ite (.eq t1 t2) _ _ hbInEndI rfl rfl (smFail_pt hbEndF hB) sEndPop
      (fun _ _ hI _ => hI.toFailPre) (fun _ _ hI _ => hI))).len_eq rfl
    exact ((pt_smKeep [.const t2 4] hbIC0).mono2 (fun _ h => h.1) (fun _ h => h)).seqP
      (pt_ite (.eq t3 t2) _ _ hbInnerKI (by simp [iteCode]) (by simp) sInNE sEnd
        (fun _ _ h _ => h) (fun _ _ h _ => h)) |>.len_eq rfl
  have sKDepthI := pt_ite (.lt rAcc rDepth) _ _ hbKDepthI (by simp) (by simp) sTopK sInnerK
    (Pre := fun c => SmTInv w hp x bodyLen c ∧ c.data.regs rAcc = 0 ∧ 1 ≤ c.data.regs t1)
    (fun c _ ⟨hI, hA, ht1⟩ hcnd => by
      dsimp only [goto, condHolds] at hcnd ⊢; rw [hA] at hcnd; exact ⟨hI, by simp at hcnd; omega, hA, ht1⟩)
    (fun c _ ⟨hI, hA, _⟩ hcnd => by
      dsimp only [goto, condHolds] at hcnd ⊢; rw [hA] at hcnd; exact ⟨hI, of_decide_eq_true hcnd⟩)
  have sKSplit := pt_smKeepP (spec := spec) (w := w) (M := M) (hp := hp) (x := x) (bodyLen := bodyLen) (B := B)
    [.const t2 7, .bin .and t3 t1 t2, .const t2 3, .bin .shiftRight t1 t1 t2, .const t2 6] hbKSplit
    (P := fun c => c.data.regs rAcc = 0 ∧ 8 ≤ c.data.regs t1) (Q := fun c => c.data.regs rAcc = 0 ∧ 1 ≤ c.data.regs t1)
    (hQ := fun c _ ⟨hA, ht1⟩ => by
      have hdiv8 : 1 ≤ c.data.regs t1 >>> 3 := by rw [Nat.shiftRight_eq_div_pow]; omega
      simp +decide only [execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, Function.update_apply, ite_true, ite_false]
      exact ⟨hA, hdiv8⟩)
  have sKSh32 := pt_smKeepP (spec := spec) (w := w) (M := M) (hp := hp) (x := x) (bodyLen := bodyLen) (B := B)
    [.const t2 32, .bin .shiftRight t2 t1 t2] hbKSh32
    (P := fun c => c.data.regs rAcc = 0 ∧ 8 ≤ c.data.regs t1) (Q := fun c => c.data.regs rAcc = 0 ∧ 8 ≤ c.data.regs t1)
    (hQ := fun _ _ h => by simpa +decide [execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs] using h)
  have sKC0 := pt_smKeepP (spec := spec) (w := w) (M := M) (hp := hp) (x := x) (bodyLen := bodyLen) (B := B) [.const t2 7] hbKC0
    (P := fun c => c.data.regs rAcc = 0) (Q := fun c => c.data.regs rAcc = 0 ∧ c.data.regs t2 = 7)
    (hQ := fun _ _ h => by simp +decide [execs_cons, execs_nil, exec, set_regs, h])
  have sKT2 := (sKSplit.seqP (pt_ite (.lt t3 t2) smFailCode _ hbKT2I rfl (by simp [iteCode])
    (smFail_pt hbKF3 hB) sKDepthI (fun _ _ ⟨hI, _⟩ _ => hI.toFailPre) (fun _ _ h _ => h))).len_eq rfl
  have sKT1 := (sKSh32.seqP (pt_ite (.eq t2 t3) smFailCode _ hbKT1I rfl (by simp [iteCode])
    (smFail_pt hbKF2 hB) sKT2 (fun _ _ ⟨hI, _⟩ _ => hI.toFailPre) (fun _ _ h _ => h))).len_eq rfl
  exact (sKC0.seqP (pt_ite (.lt t2 t1) smFailCode _ hbKeyDI rfl (by simp [iteCode])
    (smFail_pt hbKF1 hB) sKT1 (fun _ _ ⟨hI, _⟩ _ => hI.toFailPre)
    (fun c _ ⟨hI, hA, ht2⟩ hcnd => by
      dsimp only [goto, condHolds] at hcnd ⊢; rw [ht2] at hcnd
      have := of_decide_eq_true hcnd; exact ⟨hI, hA, by omega⟩))).len_eq rfl

private theorem smBody_pt {oB hp x bodyLen B : Nat} (hbLBody : BlockAt p oB (smBody oB))
    (hw : 64 ≤ w) (hxh : x + 1 + 9 * bodyLen / w + 1 ≤ hp) (hB : hp + 127 ≤ B) (hlen9 : 9 ≤ bodyLen) :
    PostTouched (spec := spec) w M p oB 361
      (fun c => SmTInv w hp x bodyLen c ∧ condHolds c (.eq rPos rEnd) = false) (SmTInv w hp x bodyLen) B := by
  have hw0 : 0 < w := by omega
  obtain ⟨hbRead, hbRest1⟩ := blockAt_split_wp 26 hbLBody (by simp)
  obtain ⟨hbSh, hbMainI⟩ := blockAt_split_wp 3 hbRest1 rfl
  obtain ⟨hbCont, hbTerm⟩ := blockAt_iteCode_len_parts 16 hbMainI (by simp)
  have sRead : PostTouched (spec := spec) w M p oB 26
      (fun c => SmTInv w hp x bodyLen c ∧ condHolds c (.eq rPos rEnd) = false) (SmTInv w hp x bodyLen) B := by
    intro T c c' hpc ⟨⟨hH, hW, hE, hp0, hD, hM, hSA, hm126, hm109, hBuf⟩, hcnd⟩ hc'
    have hlt : c.data.regs rPos < bodyLen - 8 := by
      dsimp only [condHolds] at hcnd; rw [hE] at hcnd; simp at hcnd; omega
    have sR := PostTouched.keepMem
      (fun m => m (hp + 126) = x + 1 ∧ m (hp + 109) ≤ bodyLen - 8) hbRead rfl
      (by simp only [readByteBlock, progNoStore_append, progNoStore_iteCode, progNoStore_cons]; decide)
      (PostTouched.keepRegs
        (fun i => decide (i = regHp ∨ i = rW ∨ i = rEnd ∨ i = rDepth ∨ i = rMode ∨ i = rAcc ∨ i = rShift))
        (fun c => c.data.regs regHp = hp ∧ c.data.regs rW = w ∧ c.data.regs rEnd = bodyLen - 8 ∧
          c.data.regs rDepth ≤ 100 ∧ SmValidMode (c.data.regs rMode) ∧ (c.data.regs rShift = 0 → c.data.regs rAcc = 0))
        hbRead rfl
        (by simp only [readByteBlock, progPreserves_append, progPreserves_iteCode, progPreserves_cons]; decide)
        (fun _ _ ⟨hH0, hW0, hE0, hD0, hM0, hSA0⟩ hk =>
          ⟨(hk regHp (by decide)).trans hH0, (hk rW (by decide)).trans hW0, (hk rEnd (by decide)).trans hE0,
           (hk rDepth (by decide)) ▸ hD0, (hk rMode (by decide)) ▸ hM0,
           fun h0 => by rw [hk rAcc (by decide)]; exact hSA0 ((hk rShift (by decide)).symm.trans h0)⟩)
        (readByteBlock_pt (spec := spec) (w := w) (M := M) oB hbRead hp x bodyLen (c.data.regs rPos) B hw (by omega) hxh hB))
    obtain ⟨hpc', ⟨⟨⟨hp1, hBuf1⟩, hH1, hW1, hE1, hD1, hM1, hSA1⟩, hm126_1, hm109_1⟩, hT⟩ :=
      sR T c c' hpc ⟨⟨⟨hW, rfl, hBuf hlt⟩, hH, hW, hE, hD, hM, hSA⟩, hm126, hm109⟩ hc'
    exact ⟨hpc', ⟨hH1, hW1, hE1, by omega, hD1, hM1, hSA1, hm126_1, hm109_1, fun _ => by rw [hp1]; exact hBuf1⟩, hT⟩
  have sSh := (pt_smKeepP (spec := spec) (w := w) (M := M) (hp := hp) (x := x) (bodyLen := bodyLen) (B := B) _ hbSh
    (P := fun _ => True) (Q := fun c => c.data.regs t3 = 0)
    (hQ := fun _ _ _ => by simp +decide [execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs])).mono2
    (fun _ h => ⟨h, trivial⟩) (fun _ h => h)
  have sCont : PostTouched (spec := spec) w M p (oB + 30) 16 (SmTInv w hp x bodyLen) (SmTInv w hp x bodyLen) B := by
    obtain ⟨hbC0, hbContI⟩ := blockAt_cons_wp hbCont
    obtain ⟨hbCF, hbCOk⟩ := blockAt_iteCode_len_parts 6 hbContI rfl
    have sCOk := pt_smInv (spec := spec) (w := w) (M := M) (hp := hp) (x := x) (bodyLen := bodyLen) (B := B) contOkCode hbCOk
      (hM := fun _ hI => by simpa +decide [contOkCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs] using hI.2.2.2.2.2.1)
      (hSA := fun _ _ h0 => by
        simp +decide only [contOkCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, Function.update_apply, ite_true, ite_false] at h0; omega)
    exact ((pt_smKeep _ hbC0).seqP (pt_ite (.lt rShift t2) smFailCode contOkCode hbContI rfl rfl
      (smFail_pt hbCF hB) sCOk (fun _ _ hI _ => hI.toFailPre) (fun _ _ hI _ => hI))).len_eq rfl
  let oT := oB + 47
  obtain ⟨hbMergeI, hbDispB⟩ := blockAt_split_wp 19 hbTerm (by simp [iteCode])
  have sMergeArm : PostTouched (spec := spec) w M p oT 19
      (fun c => SmTInv w hp x bodyLen c ∧ c.data.regs t3 = 0)
      (fun c => SmTInv w hp x bodyLen c ∧ c.data.regs rAcc = 0) B := by
    obtain ⟨hbMS, _⟩ := blockAt_iteCode_len_parts 17 hbMergeI (by simp)
    obtain ⟨hbMP, hbMSI⟩ := blockAt_split_wp 7 hbMS rfl
    obtain ⟨hbMF, hbMOk⟩ := blockAt_iteCode_len_parts 4 hbMSI rfl
    have sMF := (pt_smBase (spec := spec) (w := w) (M := M) (hp := hp) (x := x) (bodyLen := bodyLen) (B := B)
      mergeOvfFail hbMF (P := fun _ => True) (Q := fun c => c.data.regs rAcc = 0)
      (hM := fun _ _ _ => by simp +decide [SmValidMode, mergeOvfFail, execs_cons, execs_nil, exec, set_regs])
      (hSA := fun _ _ _ _ => by simp +decide [mergeOvfFail, execs_cons, execs_nil, exec, set_regs])
      (hQ := fun _ _ _ => by simp +decide [mergeOvfFail, execs_cons, execs_nil, exec, set_regs])).mono2
      (fun _ h => ⟨h, trivial⟩) (fun _ h => h)
    have sMOk := (pt_smBase (spec := spec) (w := w) (M := M) (hp := hp) (x := x) (bodyLen := bodyLen) (B := B)
      mergeOkCode hbMOk (P := fun _ => True) (Q := fun c => c.data.regs rAcc = 0)
      (hM := fun _ hI _ => by simpa +decide [mergeOkCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs] using hI.2.2.2.2.2.1)
      (hSA := fun _ _ _ _ => by simp +decide [mergeOkCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs])
      (hQ := fun _ _ _ => by simp +decide [mergeOkCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs])).mono2
      (fun _ h => ⟨h, trivial⟩) (fun _ h => h)
    have sMS := ((pt_smKeep mergeOvfPre hbMP).seqP (pt_ite (.eq t2 t3) mergeOvfFail mergeOkCode hbMSI rfl rfl sMF sMOk
      (fun _ _ h _ => h) (fun _ _ h _ => h))).len_eq rfl
    exact (PostTouched.of_iteCode_empty_then_len 17 (.eq rShift t3) _ hbMergeI (by simp)
      (fun _ _ h => h) sMS (fun _ _ ⟨hI, _⟩ _ => hI)
      (fun c _ ⟨hI, ht3⟩ hcnd => by
        dsimp only [condHolds] at hcnd; rw [ht3] at hcnd
        exact ⟨hI, hI.2.2.2.2.2.2.1 (of_decide_eq_true hcnd)⟩)).len_eq rfl
  let oD := oT + 19
  have hbDisp := blockAt_congr_arg oD dispBlock oD hbDispB (by omega) (by omega)
  obtain ⟨hbValD0, hbKeyD0⟩ := blockAt_iteCode_len_parts 52 hbDisp (by simp)
  have sTerm := (sMergeArm.seqP (pt_ite (le := 52) (lt := 241) (.eq rMode t3) _ _ hbDisp (by simp) (by simp)
    (valDisp_pt (blockAt_congr_arg (oD + 1) valDisp (oD + 1) hbValD0 (by omega) (by omega)) hw0 hxh hB hlen9)
    (keyDisp_pt (blockAt_congr_arg (oD + 54) keyDisp (oD + 54) hbKeyD0 (by omega) (by omega)) hw0 hxh hB hlen9)
    (fun _ _ ⟨hI, _⟩ _ => hI) (fun _ _ h _ => h))).len_eq rfl
  exact ((sRead.seqP sSh).seqP (pt_ite (.eq t2 t3) _ _ hbMainI (by simp) (by simp) sCont sTerm
    (fun _ _ ⟨hI, _⟩ _ => hI) (fun _ _ h _ => h))).len_eq rfl

private theorem smPostCheck_pt {oP hp x bodyLen B : Nat} (hbPost : BlockAt p oP (smPostCheck oP))
    (hw : 64 ≤ w) (hxh : x + 1 + 9 * bodyLen / w + 1 ≤ hp) (hB : hp + 127 ≤ B) (hlen9 : 9 ≤ bodyLen) :
    PostTouched (spec := spec) w M p oP 78 (SmTInv w hp x bodyLen) (fun _ => True) B := by
  have hw0 : 0 < w := by omega
  obtain ⟨hbPostPre, hbPostI⟩ := blockAt_split_wp 30 hbPost rfl
  let pre13 : List (RAMInstr numRegs) :=
    [.load t1 regHp, .bin .add t1 t1 rMode, .bin .add t1 t1 rShift, .bin .add t1 t1 rDepth,
     .const t2 54, .bin .add t2 t2 t2, .bin .add t2 regHp t2, .load t3 t2, .const rShift 1,
     .bin .sub t3 rShift t3, .bin .add t1 t1 t3, .bin .add t2 t2 rShift, .load rPos t2]
  let pre17 : List (RAMInstr numRegs) :=
    [.bin .add t2 t2 rShift, .load t3 t2, .const t2 33, .bin .sub t2 t2 t3, .bin .add t1 t1 t2,
     .const t2 51, .bin .add t2 t2 t2, .bin .add t2 regHp t2, .load t3 t2,
     .bin .sub t3 rShift t3, .bin .add t1 t1 t3, .const t3 15, .bin .add t2 t2 t3,
     .load t3 t2, .bin .sub t3 rShift t3, .bin .add t1 t1 t3, .const t3 0]
  obtain ⟨hbPre13, hbPre17⟩ := blockAt_split_wp 13 (show BlockAt p oP (pre13 ++ pre17) from hbPostPre) rfl
  have sPre13 : PostTouched (spec := spec) w M p oP 13 (SmTInv w hp x bodyLen)
      (fun c => c.data.regs regHp = hp ∧ c.data.regs rW = w ∧ c.data.regs t2 = hp + 109 ∧
        c.data.regs rShift = 1 ∧ c.data.mem (hp + 126) = x + 1 ∧ c.data.regs rPos ≤ bodyLen - 8) B :=
    pt_simple pre13 hbPre13 rfl rfl
      (fun c _ hI _ => by
        simp +decide only [pre13, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
          set_regs, Function.update_apply, ite_true, ite_false, true_and, and_true]
        rw [hI.1]; exact ⟨by omega, by omega, by omega⟩)
      (fun c _ ⟨hH, hW, _, _, _, _, _, hm126, hm109, _⟩ _ => by
        simp +decide only [pre13, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
          Function.update_apply, ite_true, ite_false]
        rw [hH, hW, show hp + 108 + 1 = hp + 109 by omega]; exact ⟨rfl, rfl, rfl, trivial, hm126, hm109⟩)
  have sPre17 : PostTouched (spec := spec) w M p (oP + 13) 17
      (fun c => c.data.regs regHp = hp ∧ c.data.regs rW = w ∧ c.data.regs t2 = hp + 109 ∧
        c.data.regs rShift = 1 ∧ c.data.mem (hp + 126) = x + 1 ∧ c.data.regs rPos ≤ bodyLen - 8)
      (fun c => c.data.regs regHp = hp ∧ c.data.regs rW = w ∧
        c.data.mem (hp + 126) = x + 1 ∧ c.data.regs rPos ≤ bodyLen - 8) B :=
    pt_simple pre17 hbPre17 rfl rfl
      (fun c _ ⟨hH, _, ht2, hS1, _⟩ _ => by
        simp +decide only [pre17, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
          set_regs, Function.update_apply, ite_true, ite_false, true_and, and_true]
        rw [hH, ht2, hS1]; exact ⟨by omega, by omega, by omega⟩)
      (fun c _ ⟨hH, hW, _, _, hm126, hp0⟩ _ => by
        have hr := execs_preserves (fun i : Fin numRegs => decide (i = regHp ∨ i = rW ∨ i = rPos)) pre17 c (by decide)
        exact ⟨(hr regHp (by decide)).trans hH, (hr rW (by decide)).trans hW,
          by rw [execs_noStore pre17 c (by decide)]; exact hm126, (hr rPos (by decide)) ▸ hp0⟩)
  obtain ⟨hbPostE, hbPostT⟩ := blockAt_iteCode_len_parts 1 hbPostI rfl
  obtain ⟨hbPTSL, hbPTail⟩ := blockAt_split_wp 41 hbPostT (by simp : (smSyncCode ++ readByteBlock (oP + 48)).length = 41)
  obtain ⟨hbPSync, hbPRead⟩ := blockAt_split_wp 15 hbPTSL rfl
  have sPSync := PostTouched.keepRegs (fun i => decide (i = rPos)) (fun c => c.data.regs rPos < bodyLen)
    hbPSync rfl (by decide) (fun _ _ hp0 hk => (hk rPos (by decide)) ▸ hp0)
    (smSyncCode_pt (spec := spec) (w := w) (M := M) (oP + 33) hbPSync hp x bodyLen B hw0 hxh hB)
  have sPRead : PostTouched (spec := spec) w M p (oP + 48) 26
      (fun c => c.data.regs rW = w ∧ c.data.regs rPos < bodyLen ∧ SmBufRel w x (c.data.regs rPos) c)
      (fun _ => True) B := fun T c c' hpc ⟨hW, hpos, hBuf⟩ hc' =>
    let ⟨hpc', _, hT⟩ := readByteBlock_pt (oP + 48) hbPRead hp x bodyLen (c.data.regs rPos) B hw hpos hxh hB T c c' hpc ⟨hW, rfl, hBuf⟩ hc'
    ⟨hpc', trivial, hT⟩
  have sPostT : PostTouched (spec := spec) w M p (oP + 33) 45
      (fun c => c.data.regs regHp = hp ∧ c.data.regs rW = w ∧ c.data.mem (hp + 126) = x + 1 ∧ c.data.regs rPos ≤ bodyLen - 8)
      (fun _ => True) B :=
    ((((sPSync.mono2 (fun _ ⟨hH, hW, hm126, hp0⟩ => ⟨⟨hH, hW, hm126, by omega⟩, by omega⟩)
      (fun _ ⟨⟨_, hW, hBuf⟩, hpos⟩ => ⟨hW, hpos, hBuf⟩)).seqP sPRead (by simp [smSyncCode])).seqP
      (pt_noMem (Pre := fun _ => True) (Post := fun _ => True) _ hbPTail rfl (by decide) fun _ _ _ _ => trivial)
      (by simp [smSyncCode])).len_eq (by simp [smSyncCode]))
  exact ((sPre13.seqP sPre17).seqP (pt_ite (.eq t1 t3) [.const rAcc 0] _ hbPostI rfl (by simp)
    (pt_noMem (Pre := fun _ => True) (Post := fun _ => True) [.const rAcc 0] hbPostE rfl (by decide) fun _ _ _ _ => trivial) sPostT
    (fun _ _ _ _ => trivial) (fun _ _ h _ => h))).len_eq rfl

/-- **`smParseBlock` `BlockExitsTouched`**: matches `SignalMsgParse.smParseBlock_det` under any
ceiling `hp + 127 ≤ B`. -/
theorem smParseBlock_blockExitsTouched (dst o : Nat)
    (hb : BlockAt p o (smParseBlock w dst o))
    {hb0 fp hp x q0 B : Nat} {m0 : Nat → Nat} {body : List (BitVec 8)}
    (hw : 64 ≤ w) (hfp : fp + dst + 1 < hp)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode body))
    (hB : hp + 127 ≤ B) :
    BlockExitsTouched (spec := spec) w M p o 543
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem (fp + dst + 1) = x ∧ ∀ addr, addr < hp → c.data.mem addr = m0 addr)
      (fun _ => B) := by
  have hw0 : 0 < w := by omega
  obtain ⟨hmx_len, _, hxh⟩ := blob_facts hw0 hBlob
  have _ := Nat.zero_le (9 * body.length / w); have hx1_lt_hp : x + 1 < hp := by omega
  let smHdr : List (RAMInstr numRegs) :=
    [.const t1 1, .const t2 dst, .bin .add t2 regFp t2, .bin .add t2 t2 t1,
     .load t1 t2, .load rEnd t1, .const t2 1, .bin .add t1 t1 t2, .const rW w,
     .bin .sub rMask rW t2, .bin .shiftLeft t3 t2 rMask, .bin .sub rMask t3 t2,
     .bin .add rMask t3 rMask, .const t2 41, .bin .add t2 t2 t2, .bin .sub t2 t2 rEnd, .const t3 0]
  let smVer : List (RAMInstr numRegs) :=
    [.load t3 t1, .bin .and t3 t3 rMask, .const t2 5, .bin .shiftRight t3 t3 t2,
     .const t2 15, .bin .and t3 t3 t2, .const t2 3, .bin .sub rPos t2 t3,
     .const t2 4, .bin .sub t2 t3 t2, .bin .add rPos rPos t2, .const t2 0]
  have hb' : BlockAt p o (smHdr ++ iteCode (.eq t2 t3) [.const rAcc 0]
      (smVer ++ iteCode (.eq rPos t2) [.const rAcc 0]
        (smValidInit ++ smLoop (o + 102) ++ smPostCheck (o + 465)) (o + 32)) (o + 17)) := hb
  obtain ⟨hbHdr, hbOutI⟩ := blockAt_split_wp 17 hb' rfl
  obtain ⟨hbOutE, hbOutT⟩ := blockAt_iteCode_len_parts 1 hbOutI rfl
  obtain ⟨hbVer, hbInI⟩ := blockAt_split_wp 12 hbOutT rfl
  obtain ⟨hbInE, hbInT⟩ := blockAt_iteCode_len_parts 1 hbInI rfl
  have sHdr : PostTouched (spec := spec) w M p o 17
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem (fp + dst + 1) = x ∧ ∀ addr, addr < hp → c.data.mem addr = m0 addr)
      (fun c => c.data.regs regHp = hp ∧ c.data.regs rW = w ∧ c.data.regs t1 = x + 1 ∧
        c.data.regs rEnd = 9 * body.length + 1 ∧ c.data.regs t2 = 82 - (9 * body.length + 1) ∧
        c.data.regs t3 = 0) B :=
    pt_simple smHdr hbHdr rfl rfl
      (fun c _ ⟨_, hF, _, hdst_x, _⟩ _ => by
        simp +decide only [smHdr, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
          set_regs, set_mem, Function.update_apply, ite_true, ite_false, true_and, and_true]
        rw [hF, hdst_x]; exact ⟨by omega, by omega⟩)
      (fun c _ ⟨_, hF, hH, hdst_x, hlow⟩ _ => by
        have hmx : c.data.mem x = 9 * body.length + 1 := by rw [hlow x (by omega), hmx_len]
        simp +decide only [smHdr, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
          Function.update_apply, ite_true, ite_false]; rw [hF, hH, hdst_x, hmx]; simp)
  have sVer : PostTouched (spec := spec) w M p (o + 20) 12
      (fun c => c.data.regs regHp = hp ∧ c.data.regs rW = w ∧ c.data.regs t1 = x + 1 ∧ c.data.regs rEnd = 9 * body.length + 1)
      (fun c => c.data.regs regHp = hp ∧ c.data.regs rW = w ∧ c.data.regs t1 = x + 1 ∧ c.data.regs rEnd = 9 * body.length + 1) B :=
    pt_simple smVer hbVer rfl rfl
      (fun c _ ⟨_, _, ht1, _⟩ _ => by
        simp +decide only [smVer, InstrsTouchedBelow, InstrTouchedBelow, and_true]; rw [ht1]; omega)
      (fun c _ ⟨hH, hW, ht1, hE⟩ _ => by
        simp +decide only [smVer, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
          Function.update_apply, ite_true, ite_false]; rw [hH, hW, ht1, hE]; simp)
  have sValid : PostTouched (spec := spec) w M p (o + 35) 508
      (fun c => 9 ≤ body.length ∧ c.data.regs regHp = hp ∧ c.data.regs rW = w ∧
        c.data.regs t1 = x + 1 ∧ c.data.regs rEnd = 9 * body.length + 1) (fun _ => True) B := by
    by_cases hlen9 : 9 ≤ body.length
    swap; · exact BlockPostTouched.vacuous fun _ _ hc => hlen9 hc.1
    obtain ⟨hbInTL, hbPost⟩ := blockAt_split_wp 430 hbInT (by simp)
    obtain ⟨hbInit, hbLoop⟩ := blockAt_split_wp 67 hbInTL (by simp)
    obtain ⟨hbInitPre, hbInitSync⟩ := blockAt_split_wp 52 hbInit rfl
    have sInitPre : PostTouched (spec := spec) w M p (o + 35) 52
        (fun c => 9 ≤ body.length ∧ c.data.regs regHp = hp ∧ c.data.regs rW = w ∧
          c.data.regs t1 = x + 1 ∧ c.data.regs rEnd = 9 * body.length + 1)
        (fun c => c.data.regs regHp = hp ∧ c.data.regs rW = w ∧ c.data.regs rEnd = body.length - 8 ∧
          c.data.regs rPos = 1 ∧ c.data.regs rDepth = 0 ∧ c.data.regs rMode = 0 ∧
          c.data.regs rAcc = 0 ∧ c.data.regs rShift = 0 ∧
          c.data.mem (hp + 126) = x + 1 ∧ c.data.mem (hp + 109) = 1) B :=
      pt_simple _ hbInitPre rfl rfl
        (fun c _ ⟨_, hH, _⟩ _ => by
          simp +decide only [InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs,
            Function.update_apply, ite_true, ite_false, true_and, and_true]
          rw [hH]; repeat' constructor <;> omega)
        (fun c _ ⟨_, hH, hW, ht1, hE⟩ _ => by
          have hdiv9 : (9 * body.length + 1 - 1) / 9 = body.length := by omega
          simp +decide only [execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
            Function.update_apply, ite_true, ite_false]
          rw [hH, hW, ht1, hE, hdiv9]; simp only [↓reduceIte, true_and]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega)])
    have sInitSync := PostTouched.keepMem (fun m => m (hp + 126) = x + 1 ∧ m (hp + 109) = 1) hbInitSync rfl (by decide)
      (PostTouched.keepRegs
        (fun i => decide (i = rEnd ∨ i = rPos ∨ i = rDepth ∨ i = rMode ∨ i = rAcc ∨ i = rShift))
        (fun c => c.data.regs rEnd = body.length - 8 ∧ c.data.regs rPos = 1 ∧ c.data.regs rDepth = 0 ∧
          c.data.regs rMode = 0 ∧ c.data.regs rAcc = 0 ∧ c.data.regs rShift = 0)
        hbInitSync rfl (by decide)
        (fun _ _ ⟨hE, hp0, hD, hM, hA0, hS0⟩ hk =>
          ⟨(hk rEnd (by decide)).trans hE, (hk rPos (by decide)).trans hp0, (hk rDepth (by decide)).trans hD,
           (hk rMode (by decide)).trans hM, (hk rAcc (by decide)).trans hA0, (hk rShift (by decide)).trans hS0⟩)
        (smSyncCode_pt (spec := spec) (w := w) (M := M) (o + 87) hbInitSync hp x body.length B hw0 hxh hB))
    have sValidInit : PostTouched (spec := spec) w M p (o + 35) 67
        (fun c => 9 ≤ body.length ∧ c.data.regs regHp = hp ∧ c.data.regs rW = w ∧
          c.data.regs t1 = x + 1 ∧ c.data.regs rEnd = 9 * body.length + 1) (SmTInv w hp x body.length) B :=
      (sInitPre.seqP (sInitSync.mono2
        (fun _ ⟨hH, hW, hE, hp0, hD, hM, hA0, hS0, hm126, hm109⟩ =>
          ⟨⟨⟨hH, hW, hm126, by rw [hp0]; omega⟩, hE, hp0, hD, hM, hA0, hS0⟩, hm126, hm109⟩)
        (fun _ ⟨⟨⟨hH, hW, hBuf⟩, hE, hp0, hD, hM, hA0, _⟩, hm126, hm109⟩ =>
          ⟨hH, hW, hE, by rw [hp0]; omega, by rw [hD]; omega, by rw [hM]; exact ⟨by omega, by omega, by omega⟩,
           fun _ => hA0, hm126, by rw [hm109]; omega, fun _ => hBuf⟩))).len_eq rfl
    obtain ⟨hbLBr, hbLRest⟩ := blockAt_cons_wp hbLoop
    obtain ⟨hbLBody, hbLJmp⟩ := blockAt_split_wp 361 hbLRest (by simp)
    have sLoop : PostTouched (spec := spec) w M p (o + 102) 363
        (SmTInv w hp x body.length) (SmTInv w hp x body.length) B :=
      PostTouched.mono2 (BlockPostTouched.loop (.eq rPos rEnd) (SmTInv w hp x body.length)
        hbLBr.singleton hbLJmp.singleton (fun _ _ h => h)
        (smBody_pt hbLBody hw hxh hB hlen9)) (fun _ h => h) (fun _ h => h.1)
    exact ((sValidInit.seqP sLoop).seqP (smPostCheck_pt hbPost hw hxh hB hlen9)).len_eq rfl
  have sInIte := pt_ite (.eq rPos t2) [.const rAcc 0] _ hbInI rfl (by simp)
    (pt_noMem (Pre := fun _ => True) (Post := fun _ => True) [.const rAcc 0] hbInE rfl (by decide) fun _ _ _ _ => trivial) sValid
    (fun _ _ _ _ => trivial) (fun _ _ h _ => h)
  have sOutT : PostTouched (spec := spec) w M p (o + 20) 523
      (fun c => 9 ≤ body.length ∧ c.data.regs regHp = hp ∧ c.data.regs rW = w ∧
        c.data.regs t1 = x + 1 ∧ c.data.regs rEnd = 9 * body.length + 1) (fun _ => True) B := by
    by_cases h9 : 9 ≤ body.length
    · exact PostTouched.mono2 ((sVer.seqP (sInIte.mono2 (fun _ h => ⟨h9, h⟩) (fun _ h => h))).len_eq rfl)
        (fun _ h => h.2) (fun _ h => h)
    · exact BlockPostTouched.vacuous fun _ _ hc => h9 hc.1
  exact ((sHdr.seqP (pt_ite (.eq t2 t3) [.const rAcc 0] _ hbOutI rfl (by simp [smVer, iteCode])
    (pt_noMem (Pre := fun _ => True) (Post := fun _ => True) [.const rAcc 0] hbOutE rfl (by decide) fun _ _ _ _ => trivial) sOutT
    (fun _ _ _ _ => trivial)
    (fun c _ ⟨hH, hW, ht1, hE, ht2, ht3⟩ hcnd => by
      dsimp only [goto, condHolds] at hcnd ⊢; rw [ht2, ht3] at hcnd
      have := of_decide_eq_true hcnd; exact ⟨by omega, hH, hW, ht1, hE⟩))).len_eq rfl).toBlockExitsTouched

end SignalMsgParseTouched

/-! ## 3. `Templates.SignalMsgOut` (`smOut_none_blockExitsTouched`, `smOut_some_blockExitsTouched`) -/

section SignalMsgOutTouched

private def SmSliceTouch (w fp hp hpCur : Nat) (m_entry : Nat → Nat) (c : RAMCfg numRegs) : Prop :=
  c.data.regs regFp = fp ∧ c.data.regs regHp = hpCur ∧ c.data.regs xW = w ∧
  c.data.regs xF = hp + 128 ∧ (∀ a, a < hp + 128 → c.data.mem a = m_entry a)

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

theorem smOut_none_blockExitsTouched (dst oOut : Nat) (hb : BlockAt p oOut (smOut w dst oOut))
    (fp hp q0 B : Nat) (m0 : Nat → Nat) (hdst : fp + dst < hp) (hB : hp ≤ B) :
    BlockExitsTouched (spec := spec) w M p oOut 379
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.regs rAcc = 0 ∧ (∀ addr, addr < hp → c.data.mem addr = m0 addr)) (fun _ => B) := by
  have hb0' : BlockAt p oOut ([RAMInstr.const u4 1] ++
      iteCode (.eq rAcc u4) (smOutNone dst) (smOutSome w dst (oOut + 7)) (oOut + 1)) := hb
  obtain ⟨_, hbNone, _, _⟩ := blockAt_iteCode_parts hb0'.right
  have s0 : PostTouched (spec := spec) w M p oOut 1
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.regs rAcc = 0 ∧ (∀ addr, addr < hp → c.data.mem addr = m0 addr))
      (fun c => c.data.regs regFp = fp ∧ c.data.regs rAcc = 0 ∧ c.data.regs u4 = 1) B :=
    pt_noMem [.const u4 1] hb0'.left rfl (by decide) fun c _ ⟨_, hF, _, hrA, _⟩ _ => by
      simp +decide only [rAcc, execs_cons, execs_nil, exec, set_regs, Function.update_apply,
        ite_true, ite_false]; rw [hF, hrA]; simp
  have sNone : PostTouched (spec := spec) w M p (oOut + 2) 4 (fun c => c.data.regs regFp = fp) (fun _ => True) B :=
    pt_simple (smOutNone dst) hbNone rfl rfl
      (fun c _ hF _ => by
        simp +decide only [smOutNone, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
          set_regs, Function.update_apply, ite_true, ite_false, true_and, and_true]; rw [hF]; omega)
      (fun _ _ _ _ => trivial)
  exact ((s0.seqP (pt_ite (.eq rAcc u4) (smOutNone dst) (smOutSome w dst (oOut + 7)) hb0'.right rfl rfl
    sNone (BlockPostTouched.vacuous fun _ _ h => h) (fun _ _ ⟨hF, _⟩ _ => hF)
    (fun c _ ⟨_, hrA, hu4⟩ hcnd => by
      dsimp only [condHolds] at hcnd; rw [hrA, hu4] at hcnd; simp at hcnd))).len_eq (by simp)).toBlockExitsTouched

private theorem smAllocSlice_pt (offPos offLen ptrOff oA : Nat)
    (hb : BlockAt p oA (smAllocSlice offPos offLen ptrOff oA))
    (fp hp hpCur x sPos sLen bodyLen B : Nat) (m_entry : Nat → Nat)
    (hoffPos : offPos ≤ 13) (hoffLen : offLen ≤ 13) (hptrOff : ptrOff < 20)
    (hhpCur : hp + 150 ≤ hpCur) (hm126 : m_entry (hp + 126) = x + 1)
    (hmPos : m_entry (hp + 112 + offPos) = sPos) (hmLen : m_entry (hp + 112 + offLen) = sLen)
    (hxh : x + 1 + 9 * bodyLen / w + 1 ≤ hp) (hsl : sPos + sLen ≤ bodyLen)
    (hB : hpCur + 9 * sLen / w + 2 < B) :
    PostTouched (spec := spec) w M p oA 70
      (SmSliceTouch w fp hp hpCur m_entry) (SmSliceTouch w fp hp (hpCur + 9 * sLen / w + 2) m_entry) B := by
  have _ := Nat.zero_le (9 * sLen / w)
  have hbPre : BlockAt p oA (smSlicePre offPos offLen ptrOff) := hb.left
  have hbLoop : BlockAt p (oA + 25) (copyLoop (oA + 25)) := hb.right.left
  have hbPost : BlockAt p (oA + 63) smSlicePost := hb.right.right
  have sPre : PostTouched (spec := spec) w M p oA 25 (SmSliceTouch w fp hp hpCur m_entry)
      (fun c => SmSliceTouch w fp hp hpCur m_entry c ∧ c.data.regs xA = x + 1 ∧
        c.data.regs xS = 9 * sPos ∧ c.data.regs xE = 9 * sPos + 9 * sLen ∧
        c.data.regs xD = hpCur + 1 ∧ c.data.regs xP = 0 ∧ c.data.mem hpCur = 9 * sLen + 1) B :=
    pt_simple (smSlicePre offPos offLen ptrOff) hbPre rfl rfl
      (fun c _ ⟨_, hH, _, hF, _⟩ _ => by
        simp +decide only [smSlicePre, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
          set_regs, Function.update_apply, ite_true, ite_false, true_and, and_true]
        rw [hH, hF]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)
      (fun c _ ⟨hFp, hH, hW, hF, hm⟩ _ => by
        have hsub112 : hp + 128 - 15 - 1 = hp + 112 := by omega
        have h126' : hp + 112 + 14 = hp + 126 := by omega
        simp +decide only [SmSliceTouch, smSlicePre, execs_cons, execs_nil, exec, RAMBinOp.eval,
          set_regs, set_mem, Function.update_apply, ite_true, ite_false]
        rw [hFp, hH, hW, hF, hsub112, h126', ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), (hm _ (by omega)).trans hm126,
          (hm _ (by omega)).trans hmPos, (hm _ (by omega)).trans hmLen]
        refine ⟨⟨rfl, rfl, rfl, rfl, fun a ha => by
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact hm a ha⟩,
          rfl, by omega, by omega, rfl, trivial, by split_ifs <;> omega⟩)
  obtain ⟨hBr, hbBody, hJmp⟩ := blockAt_while_parts (body := bodyCode) hbLoop
  let LoopTInv (c : RAMCfg numRegs) : Prop :=
    SmSliceTouch w fp hp hpCur m_entry c ∧ c.data.regs xA = x + 1 ∧
    c.data.regs xE = 9 * sPos + 9 * sLen ∧ c.data.regs xD = hpCur + 1 ∧
    c.data.mem hpCur = 9 * sLen + 1 ∧
    ∃ j, j ≤ sLen ∧ c.data.regs xS = 9 * sPos + 9 * j ∧ c.data.regs xP = 9 * j
  have sBody : PostTouched (spec := spec) w M p (oA + 26) 36
      (fun c => LoopTInv c ∧ condHolds c (.eq xS xE) = false) LoopTInv B :=
    pt_simple bodyCode hbBody rfl rfl
      (fun c _ ⟨⟨⟨_, _, hW, _, _⟩, hA, hE, hD, _, j, hj, hS, hP⟩, hcnd⟩ _ => by
        have hjlt : j < sLen := by dsimp only [condHolds] at hcnd; rw [hS, hE] at hcnd; simp at hcnd; omega
        unfold bodyCode; rw [instrsTouchedBelow_append, instrsTouchedBelow_append]
        have hdivS : (9 * sPos + 9 * j) / w ≤ 9 * bodyLen / w := Nat.div_le_div_right (by omega)
        have hdivP : 9 * j / w ≤ 9 * sLen / w := Nat.div_le_div_right (by omega)
        have _ := Nat.zero_le ((9 * sPos + 9 * j) / w); have _ := Nat.zero_le (9 * bodyLen / w)
        have _ := Nat.zero_le (9 * j / w)
        have hr1 := execs_preserves (fun i : Fin numRegs => decide (i.val < 11)) rdCode c (by decide)
        exact ⟨⟨rdCode_instrsTouchedBelow hW hA hS (by omega),
          wrCode_instrsTouchedBelow ((hr1 xW (by decide)).trans hW) ((hr1 xD (by decide)).trans hD)
            ((hr1 xP (by decide)).trans hP) (by omega)⟩, stepCode_instrsTouchedBelow B _⟩)
      (fun c _ ⟨⟨⟨hFp, hH, hW, hF, hm⟩, hA, hE, hD, hmCur, j, hj, hS, hP⟩, hcnd⟩ _ => by
        have hjlt : j < sLen := by dsimp only [condHolds] at hcnd; rw [hS, hE] at hcnd; simp at hcnd; omega
        unfold bodyCode; rw [execs_append, execs_append]
        set c1 := execs rdCode c; set c2 := execs wrCode c1
        have hr1 := execs_preserves (fun i : Fin numRegs => decide (i.val < 11)) rdCode c (by decide)
        have hr2 := execs_preserves (fun i : Fin numRegs => decide (i.val < 11)) wrCode c1 (by decide)
        have keep : ∀ i : Fin numRegs, i.val < 11 → c2.data.regs i = c.data.regs i :=
          fun i hi => (hr2 i (decide_eq_true hi)).trans (hr1 i (decide_eq_true hi))
        have c1D : c1.data.regs xD = hpCur + 1 := (hr1 xD (by decide)).trans hD
        have hm1 := execs_noStore rdCode c (by decide)
        simp +decide only [LoopTInv, SmSliceTouch, stepCode, execs_cons, execs_nil, exec, RAMBinOp.eval,
          set_regs, set_mem, Function.update_apply, ite_true, ite_false]
        rw [(keep regFp (by decide)).trans hFp, (keep regHp (by decide)).trans hH,
          (keep xW (by decide)).trans hW, (keep xF (by decide)).trans hF,
          (keep xA (by decide)).trans hA, (keep xE (by decide)).trans hE,
          (keep xD (by decide)).trans hD, (keep xS (by decide)).trans hS, (keep xP (by decide)).trans hP]
        exact ⟨⟨rfl, rfl, rfl, rfl, fun a ha => by rw [execs_wrCode_mem_lt (by rw [c1D]; omega), hm1]; exact hm a ha⟩,
          rfl, rfl, rfl, by rw [execs_wrCode_mem_lt (by rw [c1D]; omega), hm1]; exact hmCur,
          j + 1, by omega, by omega, by omega⟩)
  have sLoop : PostTouched (spec := spec) w M p (oA + 25) 38
      (fun c => SmSliceTouch w fp hp hpCur m_entry c ∧ c.data.regs xA = x + 1 ∧
        c.data.regs xS = 9 * sPos ∧ c.data.regs xE = 9 * sPos + 9 * sLen ∧
        c.data.regs xD = hpCur + 1 ∧ c.data.regs xP = 0 ∧ c.data.mem hpCur = 9 * sLen + 1)
      (fun c => SmSliceTouch w fp hp hpCur m_entry c ∧ c.data.mem hpCur = 9 * sLen + 1) B :=
    PostTouched.mono2 (BlockPostTouched.loop (.eq xS xE) LoopTInv hBr hJmp (fun _ _ h => h) sBody)
      (fun _ ⟨hSt, hA, hS, hE, hD, hP, hmCur⟩ => ⟨hSt, hA, hE, hD, hmCur, 0, Nat.zero_le _, by simpa using hS, hP⟩)
      (fun _ ⟨⟨hSt, _, _, _, hmCur, _⟩, _⟩ => ⟨hSt, hmCur⟩)
  have sPost : PostTouched (spec := spec) w M p (oA + 63) 7
      (fun c => SmSliceTouch w fp hp hpCur m_entry c ∧ c.data.mem hpCur = 9 * sLen + 1)
      (SmSliceTouch w fp hp (hpCur + 9 * sLen / w + 2) m_entry) B :=
    pt_simple smSlicePost hbPost rfl rfl
      (fun c _ ⟨⟨_, hH, _⟩, _⟩ _ => by
        simp +decide only [smSlicePost, InstrsTouchedBelow, InstrTouchedBelow, and_true]; rw [hH]; omega)
      (fun c _ ⟨⟨hFp, hH, hW, hF, hm⟩, hmCur⟩ _ => by
        simp +decide only [SmSliceTouch, smSlicePost, execs_cons, execs_nil, exec, RAMBinOp.eval,
          set_regs, set_mem, Function.update_apply, ite_true, ite_false]
        rw [hFp, hH, hW, hF, hmCur, show 9 * sLen + 1 - 1 = 9 * sLen by omega]
        exact ⟨rfl, by omega, rfl, rfl, hm⟩)
  exact ((sPre.seqP sLoop).seqP sPost).len_eq rfl

theorem smOut_some_blockExitsTouched
    (body : List (BitVec 8)) (ver : BitVec 8) (ctr prev : BitVec 32)
    (rkPos ctPos ctLen pqPos pqLen addrOk addrPos addrLen : Nat)
    (hrk : rkPos + 33 ≤ body.length) (hct : ctPos + ctLen ≤ body.length)
    (hpq : pqPos + pqLen ≤ body.length) (haddrOk : addrOk = 0 ∨ addrOk = 1)
    (haddr : addrOk = 1 → addrPos + addrLen ≤ body.length)
    (dst oOut hb0 fp hp x q0 B : Nat) (m0 : Nat → Nat) (hw : 64 ≤ w)
    (hb : BlockAt p oOut (smOut w dst oOut))
    (hdst : fp + dst < hb0) (_hhb : hb0 ≤ hp)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode body))
    (hB : hp + smOutBound ctLen pqLen addrOk addrLen ≤ B) :
    BlockExitsTouched (spec := spec) w M p oOut 379
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.regs rAcc = 1 ∧ (∀ addr, addr < hp → c.data.mem addr = m0 addr) ∧
        SmOutSlots hp x ver ctr prev rkPos ctPos ctLen pqPos pqLen addrOk addrPos addrLen c.data.mem)
      (fun _ => B) := by
  obtain ⟨_, _, hxh⟩ := blob_facts (by omega : 0 < w) hBlob
  have _ := Nat.zero_le (9 * body.length / w); have _ := Nat.zero_le (255 / w)
  have _ := Nat.zero_le (9 * ctLen / w); have _ := Nat.zero_le (9 * pqLen / w); have _ := Nat.zero_le (9 * addrLen / w)
  have _ : 255 / w ≤ 255 := Nat.div_le_self _ _
  have _ : 9 * ctLen / w ≤ 9 * ctLen := Nat.div_le_self _ _
  have _ : 9 * pqLen / w ≤ 9 * pqLen := Nat.div_le_self _ _
  have _ : 9 * addrLen / w ≤ 9 * addrLen := Nat.div_le_self _ _
  let base := hp + 128; let hp1 := base + 22 + 255 / w
  let hp2 := hp1 + 9 * ctLen / w + 2; let hp3 := hp2 + 9 * pqLen / w + 2
  have hhp3_lt_B : hp + 128 + 22 + 255 / w + (9 * ctLen / w + 2) + (9 * pqLen / w + 2) < B := by
    unfold smOutBound at hB; rcases haddrOk with rfl | rfl <;> simp at hB <;> omega
  have _ : hp + 150 < B := by omega
  have hb0' : BlockAt p oOut ([RAMInstr.const u4 1] ++
      iteCode (.eq rAcc u4) (smOutNone dst) (smOutSome w dst (oOut + 7)) (oOut + 1)) := hb
  obtain ⟨_, _, _, hbSome⟩ := blockAt_iteCode_parts hb0'.right
  let oS := oOut + 7
  have hbSome' : BlockAt p oS (smOutSome w dst oS) := by simpa using hbSome
  obtain ⟨hbS6, hbFn⟩ := blockAt_split_wp 369 hbSome' (by simp [smInitScalars, smInitPairs, smPkSetup, deconvLoop, smAllocSlice, smAddrArm])
  obtain ⟨hbS5, hbAd⟩ := blockAt_split_wp 281 hbS6 (by simp [smInitScalars, smInitPairs, smPkSetup, deconvLoop, smAllocSlice])
  obtain ⟨hbS4, hbPq⟩ := blockAt_split_wp 211 hbS5 (by simp [smInitScalars, smInitPairs, smPkSetup, deconvLoop, smAllocSlice])
  obtain ⟨hbS3, hbCt⟩ := blockAt_split_wp 141 hbS4 (by simp [smInitScalars, smInitPairs, smPkSetup, deconvLoop])
  obtain ⟨hbS2, hbPkL⟩ := blockAt_split_wp 97 hbS3 (by simp [smInitScalars, smInitPairs, smPkSetup])
  obtain ⟨hbS1, hbPkS⟩ := blockAt_split_wp 76 hbS2 (by simp [smInitScalars, smInitPairs])
  obtain ⟨hbSc, hbPr⟩ := blockAt_split_wp 40 hbS1 (by simp [smInitScalars])
  intro T c0 c' hpc0 ⟨_, hFp0, hHp0, hrAcc0, _, hSlots⟩ hc'
  let m_entry := c0.data.mem
  have s0 : PostTouched (spec := spec) w M p oOut 1
      (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs rAcc = 1 ∧ c.data.mem = m_entry)
      (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs rAcc = 1 ∧ c.data.regs u4 = 1 ∧ c.data.mem = m_entry) B :=
    pt_noMem [.const u4 1] hb0'.left rfl (by decide) fun c _ ⟨hF, hH, hrA, hm⟩ _ => by
      simp +decide only [rAcc, execs_cons, execs_nil, exec, set_regs, Function.update_apply, ite_true, ite_false]
      rw [hF, hH, hrA]; exact ⟨rfl, rfl, rfl, trivial, hm⟩
  have sSc : PostTouched (spec := spec) w M p oS 40
      (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m_entry)
      (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xW = w ∧
        c.data.regs xE = 256 ∧ c.data.regs xF = base ∧ c.data.regs u4 = base + 19 ∧
        c.data.regs u5 = 1 ∧ (∀ a, a < base → c.data.mem a = m_entry a)) B :=
    pt_simple (smInitScalars w) hbSc rfl rfl
      (fun c _ ⟨_, hH, _⟩ _ => by
        simp +decide only [smInitScalars, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
          set_regs, Function.update_apply, ite_true, ite_false, true_and, and_true]
        rw [hH]; repeat' constructor <;> omega)
      (fun c _ ⟨hF, hH, hm⟩ _ => by
        simp +decide only [smInitScalars, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
          set_mem, Function.update_apply, ite_true, ite_false]
        rw [hF, hH, hm]; dsimp +zeta only [base]
        refine ⟨rfl, rfl, trivial, trivial, rfl, rfl, trivial, fun a ha => ?_⟩
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
  have sPr : PostTouched (spec := spec) w M p (oS + 40) 36
      (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xW = w ∧
        c.data.regs xE = 256 ∧ c.data.regs xF = base ∧ c.data.regs u4 = base + 19 ∧
        c.data.regs u5 = 1 ∧ (∀ a, a < base → c.data.mem a = m_entry a))
      (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xW = w ∧
        c.data.regs xE = 256 ∧ c.data.regs xF = base ∧ c.data.regs u3 = base + 20 ∧
        c.data.regs u5 = 1 ∧ (∀ a, a < base → c.data.mem a = m_entry a)) B :=
    pt_simple smInitPairs hbPr rfl rfl
      (fun c _ ⟨_, _, _, _, hF, _, hu5, _⟩ _ => by
        simp +decide only [smInitPairs, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
          set_regs, Function.update_apply, ite_true, ite_false, true_and, and_true]
        rw [hF, hu5]; repeat' constructor <;> omega)
      (fun c _ ⟨hFp, hH, hW, hE, hF, hu4, hu5, hm⟩ _ => by
        simp +decide only [smInitPairs, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
          set_mem, Function.update_apply, ite_true, ite_false]
        rw [hFp, hH, hW, hE, hF, hu4, hu5]; dsimp +zeta only [base] at *
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun a ha => ?_⟩
        have hne : ∀ k, a ≠ hp + (128 + k) := fun k => by omega
        have hne0 : a ≠ hp + 128 := by omega
        simp only [Nat.add_assoc, hne, hne0, ↓reduceIte]; exact hm a ha)
  have sPkS : PostTouched (spec := spec) w M p (oS + 76) 21
      (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xW = w ∧
        c.data.regs xE = 256 ∧ c.data.regs xF = base ∧ c.data.regs u3 = base + 20 ∧
        c.data.regs u5 = 1 ∧ (∀ a, a < base → c.data.mem a = m_entry a))
      (fun c => SmSliceTouch w fp hp hp1 m_entry c ∧ c.data.regs xD = base + 21 ∧
        c.data.regs xA = x + 1 ∧ c.data.regs xE = 256 ∧ c.data.regs xP = 0 ∧
        c.data.regs xS = 9 * (rkPos + 1)) B :=
    pt_simple smPkSetup hbPkS rfl rfl
      (fun c _ ⟨_, hH, _, _, _, hu3, hu5, _⟩ _ => by
        simp +decide only [smPkSetup, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
          set_regs, Function.update_apply, ite_true, ite_false, true_and, and_true]
        rw [hH, hu3, hu5]; repeat' constructor <;> omega)
      (fun c _ ⟨hFp, hH, hW, hE, hF, hu3, hu5, hm⟩ _ => by
        simp +decide only [SmSliceTouch, smPkSetup, execs_cons, execs_nil, exec, RAMBinOp.eval,
          set_regs, set_mem, Function.update_apply, ite_true, ite_false]
        rw [hFp, hH, hW, hE, hF, hu3, hu5, show base + 20 + 1 = base + 21 by omega,
          show hp + 109 + 15 + 2 = hp + 126 by omega,
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          (hm _ (by omega)).trans hSlots.2.2.2.1,
          (hm _ (by omega)).trans hSlots.2.2.2.2.2.2.2.2.2.2.2]
        dsimp +zeta only [hp1, base]; rw [show 256 - 1 = 255 from rfl]
        exact ⟨⟨rfl, by omega, rfl, rfl, fun a ha => by rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact hm a ha⟩,
          rfl, rfl, rfl, trivial, by omega⟩)
  obtain ⟨hPkBr, hbPkBody, hPkJ⟩ := blockAt_while_parts (body := dbodyCode) hbPkL
  let PkLoopTInv (c : RAMCfg numRegs) : Prop :=
    SmSliceTouch w fp hp hp1 m_entry c ∧ c.data.regs xD = base + 21 ∧ c.data.regs xA = x + 1 ∧
    c.data.regs xE = 256 ∧ ∃ j, j ≤ 32 ∧ c.data.regs xP = 8 * j ∧ c.data.regs xS ≤ 9 * (rkPos + 1) + 9 * j
  have sPkBody : PostTouched (spec := spec) w M p (oS + 98) 42
      (fun c => PkLoopTInv c ∧ condHolds c (.eq xP xE) = false) PkLoopTInv B :=
    pt_simple dbodyCode hbPkBody rfl rfl
      (fun c _ ⟨⟨⟨_, _, hW, _, _⟩, hD, hA, hE, j, hj, hP, hS⟩, hcnd⟩ _ => by
        have hjlt : j < 32 := by dsimp only [condHolds] at hcnd; rw [hP, hE] at hcnd; simp at hcnd; omega
        unfold dbodyCode; rw [instrsTouchedBelow_append, instrsTouchedBelow_append, instrsTouchedBelow_append]
        have hdivS : c.data.regs xS / w ≤ 9 * body.length / w := Nat.div_le_div_right (by omega)
        have hdivP : 8 * j / w ≤ 255 / w := Nat.div_le_div_right (by omega)
        have _ := Nat.zero_le (c.data.regs xS / w); have _ := Nat.zero_le (8 * j / w)
        have hr1 := execs_preserves (fun i : Fin numRegs => decide (i.val < 11)) rdCode c (by decide)
        have hrdf := execs_preserves (fun i : Fin numRegs => decide (i.val < 11 ∧ i ≠ xS)) dfixCode (execs rdCode c) (by decide)
        exact ⟨⟨⟨rdCode_instrsTouchedBelow hW hA rfl (by omega), dfixCode_instrsTouchedBelow B _⟩,
          wrCode_instrsTouchedBelow ((hrdf xW (by decide)).trans ((hr1 xW (by decide)).trans hW))
            ((hrdf xD (by decide)).trans ((hr1 xD (by decide)).trans hD))
            ((hrdf xP (by decide)).trans ((hr1 xP (by decide)).trans hP)) (by omega)⟩,
          dstepCode_instrsTouchedBelow B _⟩)
      (fun c _ ⟨⟨⟨hFp, hH, hW, hF, hm⟩, hD, hA, hE, j, hj, hP, hS⟩, hcnd⟩ _ => by
        have hjlt : j < 32 := by dsimp only [condHolds] at hcnd; rw [hP, hE] at hcnd; simp at hcnd; omega
        unfold dbodyCode; rw [execs_append, execs_append, execs_append]
        set c1 := execs dfixCode (execs rdCode c); set c2 := execs wrCode c1
        have hr1 := execs_preserves (fun i : Fin numRegs => decide (i.val < 11)) rdCode c (by decide)
        have hrdf := execs_preserves (fun i : Fin numRegs => decide (i.val < 11 ∧ i ≠ xS)) dfixCode (execs rdCode c) (by decide)
        have hr2 := execs_preserves (fun i : Fin numRegs => decide (i.val < 11)) wrCode c1 (by decide)
        have keep : ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → c2.data.regs i = c.data.regs i :=
          fun i hi hne => (hr2 i (decide_eq_true hi)).trans ((hrdf i (decide_eq_true ⟨hi, hne⟩)).trans (hr1 i (decide_eq_true hi)))
        have c1D : c1.data.regs xD = base + 21 := (hrdf xD (by decide)).trans ((hr1 xD (by decide)).trans hD)
        have hS2 : c2.data.regs xS ≤ 9 * (rkPos + 1) + 9 * j + 9 := by
          rw [hr2 xS (by decide)]
          have h1 := execs_dfixCode_xS_le (execs rdCode c); rw [hr1 xS (by decide)] at h1; dsimp only [c1]; omega
        have hm1 := execs_noStore rdCode c (by decide)
        simp +decide only [PkLoopTInv, SmSliceTouch, dstepCode, execs_cons, execs_nil, exec, RAMBinOp.eval,
          set_regs, set_mem, Function.update_apply, ite_true, ite_false]
        rw [(keep regFp (by decide) (by decide)).trans hFp, (keep regHp (by decide) (by decide)).trans hH,
          (keep xW (by decide) (by decide)).trans hW, (keep xF (by decide) (by decide)).trans hF,
          (keep xD (by decide) (by decide)).trans hD, (keep xA (by decide) (by decide)).trans hA,
          (keep xE (by decide) (by decide)).trans hE, (keep xP (by decide) (by decide)).trans hP]
        exact ⟨⟨rfl, rfl, rfl, rfl, fun a ha => by rw [execs_wrCode_mem_lt (by rw [c1D]; omega),
          execs_mem_of_noMemSimpleAll (is := dfixCode) rfl _, hm1]; exact hm a ha⟩,
          rfl, rfl, rfl, j + 1, by omega, by omega, by omega⟩)
  have sPkL : PostTouched (spec := spec) w M p (oS + 97) 44
      (fun c => SmSliceTouch w fp hp hp1 m_entry c ∧ c.data.regs xD = base + 21 ∧
        c.data.regs xA = x + 1 ∧ c.data.regs xE = 256 ∧ c.data.regs xP = 0 ∧ c.data.regs xS = 9 * (rkPos + 1))
      (SmSliceTouch w fp hp hp1 m_entry) B :=
    PostTouched.mono2 (BlockPostTouched.loop (.eq xP xE) PkLoopTInv hPkBr hPkJ (fun _ _ h => h) sPkBody)
      (fun _ ⟨hSt, hD, hA, hE, hP, hS⟩ => ⟨hSt, hD, hA, hE, 0, Nat.zero_le _, hP, by omega⟩)
      (fun _ ⟨⟨hSt, _⟩, _⟩ => hSt)
  have sCt := smAllocSlice_pt (spec := spec) (M := M) 6 7 9 (oS + 141) hbCt fp hp hp1 x ctPos ctLen body.length B m_entry
    (by decide) (by decide) (by decide) (by omega) hSlots.2.2.2.2.2.2.2.2.2.2.2
    (by simpa [show hp + 112 + 6 = hp + 118 by omega] using hSlots.2.2.2.2.1)
    (by simpa [show hp + 112 + 7 = hp + 119 by omega] using hSlots.2.2.2.2.2.1) hxh hct (by omega)
  have sPq := smAllocSlice_pt (spec := spec) (M := M) 9 10 11 (oS + 211) hbPq fp hp hp2 x pqPos pqLen body.length B m_entry
    (by decide) (by decide) (by decide) (by omega) hSlots.2.2.2.2.2.2.2.2.2.2.2
    (by simpa [show hp + 112 + 9 = hp + 121 by omega] using hSlots.2.2.2.2.2.2.1)
    (by simpa [show hp + 112 + 10 = hp + 122 by omega] using hSlots.2.2.2.2.2.2.2.1) hxh hpq (by omega)
  have sAd : PostTouched (spec := spec) w M p (oS + 281) 88 (SmSliceTouch w fp hp hp3 m_entry)
      (fun c => c.data.regs regFp = fp ∧ c.data.regs xF = base) B := by
    obtain ⟨_, hbAdN, _, hbAdS⟩ := blockAt_iteCode_parts hbAd.right
    have sChk : PostTouched (spec := spec) w M p (oS + 281) 7 (SmSliceTouch w fp hp hp3 m_entry)
        (fun c => SmSliceTouch w fp hp hp3 m_entry c ∧ c.data.regs u3 = addrOk ∧ c.data.regs u5 = 1) B :=
      pt_simple smAddrCheck hbAd.left rfl rfl
        (fun c _ ⟨_, _, _, hF, _⟩ _ => by
          simp +decide only [smAddrCheck, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
            set_regs, Function.update_apply, ite_true, ite_false, true_and, and_true]; rw [hF]; omega)
        (fun c _ ⟨hFp, hH, hW, hF, hm⟩ _ => by
          simp +decide only [SmSliceTouch, smAddrCheck, execs_cons, execs_nil, exec, RAMBinOp.eval,
            set_regs, set_mem, Function.update_apply, ite_true, ite_false]
          rw [hFp, hH, hW, hF, show base - 15 - 1 + 11 = hp + 123 by omega,
            (hm _ (by omega)).trans hSlots.2.2.2.2.2.2.2.2.1]
          exact ⟨⟨rfl, rfl, rfl, rfl, hm⟩, rfl, trivial⟩)
    rcases haddrOk with ha0 | ha1
    · have sAdN : PostTouched (spec := spec) w M p (oS + 289) 4 (SmSliceTouch w fp hp hp3 m_entry)
          (fun c => c.data.regs regFp = fp ∧ c.data.regs xF = base) B :=
        pt_simple smAddrNone hbAdN rfl rfl
          (fun c _ ⟨_, _, _, hF, _⟩ _ => by
            simp +decide only [smAddrNone, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
              set_regs, Function.update_apply, ite_true, ite_false, true_and, and_true]; rw [hF]; omega)
          (fun c _ ⟨hFp, _, _, hF, _⟩ _ => by
            simp +decide only [smAddrNone, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
              set_mem, Function.update_apply, ite_false]; exact ⟨hFp, hF⟩)
      exact (sChk.seqP (pt_ite (.eq u3 u5) smAddrNone (smAddrSome (oS + 294)) hbAd.right rfl rfl
        sAdN (BlockPostTouched.vacuous fun _ _ h => h) (fun _ _ ⟨hSt, _⟩ _ => hSt)
        (fun c _ ⟨_, hu3, hu5⟩ hcnd => by dsimp only [condHolds] at hcnd; rw [hu3, hu5, ha0] at hcnd; simp at hcnd))).len_eq rfl
    · have had_le := haddr ha1
      have hhp4_lt : hp3 + 9 * addrLen / w + 2 < B := by unfold smOutBound at hB; simp only [ha1, ↓reduceIte] at hB; omega
      have sAdSl := smAllocSlice_pt (spec := spec) (M := M) 12 13 13 (oS + 294) hbAdS.left
        fp hp hp3 x addrPos addrLen body.length B m_entry (by decide) (by decide) (by decide)
        (by omega) hSlots.2.2.2.2.2.2.2.2.2.2.2
        (by simpa [show hp + 112 + 12 = hp + 124 by omega] using hSlots.2.2.2.2.2.2.2.2.2.1)
        (by simpa [show hp + 112 + 13 = hp + 125 by omega] using hSlots.2.2.2.2.2.2.2.2.2.2.1) hxh had_le hhp4_lt
      have sAdLnk : PostTouched (spec := spec) w M p (oS + 364) 5
          (SmSliceTouch w fp hp (hp3 + 9 * addrLen / w + 2) m_entry)
          (fun c => c.data.regs regFp = fp ∧ c.data.regs xF = base) B :=
        pt_simple smAddrLink hbAdS.right rfl rfl
          (fun c _ ⟨_, _, _, hF, _⟩ _ => by
            simp +decide only [smAddrLink, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
              set_regs, Function.update_apply, ite_true, ite_false, true_and, and_true]; rw [hF]; omega)
          (fun c _ ⟨hFp, _, _, hF, _⟩ _ => by
            simp +decide only [smAddrLink, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
              set_mem, Function.update_apply, ite_false]; exact ⟨hFp, hF⟩)
      exact (sChk.seqP (pt_ite (.eq u3 u5) smAddrNone (smAddrSome (oS + 294)) hbAd.right rfl rfl
        (BlockPostTouched.vacuous fun _ _ h => h) ((sAdSl.seqP sAdLnk).len_eq rfl)
        (fun c _ ⟨_, hu3, hu5⟩ hcnd => by dsimp only [condHolds] at hcnd; rw [hu3, hu5, ha1] at hcnd; simp at hcnd)
        (fun _ _ ⟨hSt, _⟩ _ => hSt))).len_eq rfl
  have sFn : PostTouched (spec := spec) w M p (oS + 369) 3
      (fun c => c.data.regs regFp = fp ∧ c.data.regs xF = base) (fun _ => True) B :=
    pt_simple (smFinish dst) hbFn rfl rfl
      (fun c _ ⟨hFp, _⟩ _ => by
        simp +decide only [smFinish, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
          set_regs, Function.update_apply, ite_true, ite_false, true_and, and_true]; rw [hFp]; omega)
      (fun _ _ _ _ => trivial)
  have sSome : PostTouched (spec := spec) w M p oS 372
      (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m_entry) (fun _ => True) B :=
    (((((((sSc.seqP sPr).seqP sPkS).seqP sPkL).seqP sCt).seqP sPq).seqP sAd).seqP sFn).len_eq (by decide)
  exact (((s0.seqP (pt_ite (.eq rAcc u4) (smOutNone dst) (smOutSome w dst (oOut + 7)) hb0'.right rfl rfl
    (BlockPostTouched.vacuous fun _ _ h => h) (sSome.len_eq (by simp))
    (fun c _ ⟨_, _, hrA, hu4, _⟩ hcnd => by dsimp only [condHolds] at hcnd; rw [hrA, hu4] at hcnd; simp at hcnd)
    (fun _ _ ⟨hF, hH, _, _, hm⟩ _ => ⟨hF, hH, hm⟩))).len_eq (by simp)).toBlockExitsTouched)
    T c0 c' hpc0 ⟨hFp0, hHp0, hrAcc0, rfl⟩ hc'

end SignalMsgOutTouched

/-! ## 4. Finisher `BlockExitsTouched` & `InlineTbl.OKT` -/

section FinisherTouched

private theorem smOutBound_eq_of_ok {body : List (BitVec 8)} {m : SignalMessage}
    {ctPos ctLen pqPos pqLen addrOk addrPos addrLen : Nat}
    (hct_le : ctPos + ctLen ≤ body.length) (hm_ct : m.ciphertext = (body.drop ctPos).take ctLen)
    (hpq_le : pqPos + pqLen ≤ body.length) (hm_pq : m.pqRatchet = (body.drop pqPos).take pqLen)
    (had_ok : addrOk ≤ 1) (had_le : addrPos + addrLen ≤ body.length)
    (hm_ad : m.addresses = if addrOk = 1 then some ((body.drop addrPos).take addrLen) else none) :
    smOutBound m.ciphertext.length m.pqRatchet.length
        (if m.addresses.isSome then 1 else 0)
        (match m.addresses with | some a => a.length | none => 0) =
      smOutBound ctLen pqLen addrOk addrLen := by
  have hct_l : m.ciphertext.length = ctLen := by rw [hm_ct, List.length_take, List.length_drop]; omega
  have hpq_l : m.pqRatchet.length = pqLen := by rw [hm_pq, List.length_take, List.length_drop]; omega
  rw [hct_l, hpq_l, hm_ad]
  rcases (by omega : addrOk = 0 ∨ addrOk = 1) with rfl | rfl
  · simp [smOutBound]
  · simp only [↓reduceIte, Option.isSome_some, List.length_take, List.length_drop, smOutBound]; omega

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

theorem isValidSignalWireFin_exitsTouched (body : List (BitVec 8)) (hb_base dst room oF : Nat)
    (hroom : 2 ≤ room) (hw : 64 ≤ w) (hblk : BlockAt p oF (isValidSignalWireFin w dst oF)) :
    BlockExitsTouched (spec := spec) w M p oF 546
      (fun c =>
        (c.data.regs regFp + dst + room ≤ hb_base ∧ 0 < hb_base ∧
          hb_base ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + isValidSignalWireX body)) ∧
        BlobAt w c.data.mem hb_base (c.data.regs regHp)
          (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode body))
      (fun c => c.data.regs regHp + isValidSignalWireX body) := by
  have hbP : BlockAt p oF (smParseBlock w dst oF) := hblk.left
  have hbS : BlockAt p (oF + 543) (isValidSignalWireStore dst) := by simpa only [smParseBlock_length] using hblk.right
  intro T c0 c' hpc0 ⟨⟨hdr, _, hbh, hfit⟩, hBlob⟩ hc'
  let q0 := c0.queries; let fp := c0.data.regs regFp; let hp := c0.data.regs regHp
  let m0 := c0.data.mem; let x := m0 (fp + (dst + 1)); let B := hp + isValidSignalWireX body
  obtain ⟨_, dP⟩ := smParseBlock_det (spec := spec) (M := M) (fp := fp) (q0 := q0)
    dst oF hbP hw (by omega) hBlob (fits_mono hfit (by unfold isValidSignalWireX; omega))
  have exP := smParseBlock_blockExitsTouched (spec := spec) (M := M) dst oF hbP
    (fp := fp) (q0 := q0) (B := B) hw (by omega) hBlob (by dsimp only [B, isValidSignalWireX]; omega)
  have sP : PostTouched (spec := spec) w M p oF 543 _ (SmParsePost w fp hp x q0 m0 body) B :=
    BlockPostTouched.of_detB dP exP.toBlockTouched
  have sS : PostTouched (spec := spec) w M p (oF + 543) 3 (SmParsePost w fp hp x q0 m0 body) (fun _ => True) B :=
    pt_simple (isValidSignalWireStore dst) hbS rfl rfl
      (fun c _ hPost _ => by
        simp +decide only [isValidSignalWireStore, InstrsTouchedBelow, InstrTouchedBelow, exec,
          RAMBinOp.eval, set_regs, Function.update_apply, ite_true, ite_false, hPost.2.1, true_and, and_true]
        dsimp only [B, isValidSignalWireX]; omega)
      (fun _ _ _ _ => trivial)
  exact ((sP.seqP sS).len_eq rfl).toBlockExitsTouched T c0 c' hpc0
    ⟨rfl, rfl, rfl, show m0 (fp + dst + 1) = x by rw [show fp + dst + 1 = fp + (dst + 1) by omega], fun _ _ => rfl⟩ hc'

theorem signalMsgParseFin_exitsTouched (body : List (BitVec 8)) (hb_base dst room oF : Nat)
    (hroom : 2 ≤ room) (hw : 64 ≤ w) (hblk : BlockAt p oF (signalMsgParseFin w dst oF)) :
    BlockExitsTouched (spec := spec) w M p oF 922
      (fun c =>
        (c.data.regs regFp + dst + room ≤ hb_base ∧ 0 < hb_base ∧
          hb_base ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + signalMsgParseX body)) ∧
        BlobAt w c.data.mem hb_base (c.data.regs regHp)
          (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode body))
      (fun c => c.data.regs regHp + signalMsgParseX body) := by
  have hbP : BlockAt p oF (smParseBlock w dst oF) := hblk.left
  have hbOut : BlockAt p (oF + 543) (smOut w dst (oF + 543)) := by simpa only [smParseBlock_length] using hblk.right
  intro T c0 c' hpc0 ⟨⟨hdr, _, hbh, hfit⟩, hBlob⟩ hc'
  let q0 := c0.queries; let fp := c0.data.regs regFp; let hp := c0.data.regs regHp
  let m0 := c0.data.mem; let x := m0 (fp + (dst + 1)); let B := hp + signalMsgParseX body
  have hfit_parse : Fits w (hp + 9 * body.length + 200) := fits_mono hfit <| by
    unfold signalMsgParseX; cases SignalMessage.tryFrom protoSignalCodec body <;> dsimp only <;> omega
  have hB127 : hp + 127 ≤ B := by
    dsimp only [B, signalMsgParseX]; cases SignalMessage.tryFrom protoSignalCodec body <;> dsimp only <;> omega
  obtain ⟨_, dP⟩ := smParseBlock_det (spec := spec) (M := M) (fp := fp) (q0 := q0)
    dst oF hbP hw (by omega) hBlob hfit_parse
  have exP := smParseBlock_blockExitsTouched (spec := spec) (M := M) dst oF hbP
    (fp := fp) (q0 := q0) (B := B) hw (by omega) hBlob hB127
  have sP : PostTouched (spec := spec) w M p oF 543 _ (SmParsePost w fp hp x q0 m0 body) B :=
    BlockPostTouched.of_detB dP exP.toBlockTouched
  have sOut : PostTouched (spec := spec) w M p (oF + 543) 379 (SmParsePost w fp hp x q0 m0 body) (fun _ => True) B := by
    intro T1 c1 c2 hpc1 ⟨hq1, hfp1, hhp1, _, _, hlow1, hpost⟩ hc2
    rcases htry : SignalMessage.tryFrom protoSignalCodec body with err | m
    · rw [htry] at hpost
      obtain ⟨hpc2, hT2⟩ := smOut_none_blockExitsTouched (spec := spec) (M := M) dst (oF + 543)
        hbOut fp hp q0 B m0 (by omega) (by dsimp only [B, signalMsgParseX]; rw [htry]; omega)
        T1 c1 c2 hpc1 ⟨hq1, hfp1, hhp1, hpost, hlow1⟩ hc2
      exact ⟨hpc2, trivial, hT2⟩
    · rw [htry] at hpost
      obtain ⟨_, hrA, h101, _, h103, h105, _, ⟨rkPos, _, h109, _, _, _, hrk, _, _⟩, _,
        ⟨ctPos, ctLen, h118, h119, _, hct, hm_ct⟩, ⟨pqPos, pqLen, h121, h122, _, hpq, hm_pq⟩,
        ⟨addrOk, addrPos, addrLen, h123, h124, h125, had_ok, _, had_le, hm_ad⟩, h126⟩ := hpost
      have hbnd_eq := smOutBound_eq_of_ok hct hm_ct hpq hm_pq had_ok had_le hm_ad
      have hle_X : smOutBound ctLen pqLen addrOk addrLen ≤ signalMsgParseX body := by
        rcases had : m.addresses with _ | a <;>
          simp only [signalMsgParseX, htry, had, Option.isSome_none, Option.isSome_some,
            Bool.false_eq_true, ↓reduceIte] at hbnd_eq ⊢ <;> omega
      obtain ⟨hpc2, hT2⟩ := smOut_some_blockExitsTouched (spec := spec) (M := M) body
        m.messageVersion m.counter m.previousCounter rkPos ctPos ctLen pqPos pqLen addrOk addrPos addrLen
        hrk hct hpq (by omega) (fun _ => had_le) dst (oF + 543) hb_base fp hp x q0 B m0 hw hbOut
        (by omega) hbh hBlob (by dsimp only [B]; omega) T1 c1 c2 hpc1
        ⟨hq1, hfp1, hhp1, hrA, hlow1, h101, h103, h105, h109, h118, h119, h121, h122, h123, h124, h125, h126⟩ hc2
      exact ⟨hpc2, trivial, hT2⟩
  exact ((sP.seqP sOut).len_eq rfl).toBlockExitsTouched T c0 c' hpc0
    ⟨rfl, rfl, rfl, show m0 (fp + dst + 1) = x by rw [show fp + dst + 1 = fp + (dst + 1) by omega], fun _ _ => rfl⟩ hc'

end FinisherTouched

section TableOKT

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

theorem gen_isValidSignalWire_OKT {w B : Nat} {M : RAMMacros}
    {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.isValidSignalWire))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B (codeIsValidSignalWire w ga la) (la + 546) (opReq ra)
      (fun ρ => Xa ρ + isValidSignalWireX (a.eval ρ))
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.isValidSignalWire a) := by
  refine GenOKT.of_genOK (gen_isValidSignalWire ℓ Pt hw a ga la ra Xa hA.toGenOK) ?_
  refine genTouched_un (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.isValidSignalWire a) a
    (fun _ dst oF => isValidSignalWireFin w dst oF) 546
    (fun ρ => isValidSignalWireX (a.eval ρ)) hA le_rfl
    (fun _ => by simp only [Expr.cost, Nat.mul_add]; omega) (fun _ h => h.1) ?_
  intro p _ dst room oP hrf hblk ρ hb_base ι spec _ _ T c c' hpc ⟨⟨_, _, hb0, hdr, hbh, hfit, _⟩, _, hR⟩ hc'
  exact isValidSignalWireFin_exitsTouched (spec := spec) (a.eval ρ) hb_base dst room (oP + la)
    hrf hw hblk T c c' hpc ⟨⟨hdr, hb0, hbh, hfit⟩, hR.2.2⟩ hc'

theorem gen_signalMsgParse_OKT {w B : Nat} {M : RAMMacros}
    {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.signalMsgParse))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B (codeSignalMsgParse w ga la) (la + 922) (opReq ra)
      (fun ρ => Xa ρ + signalMsgParseX (a.eval ρ))
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.signalMsgParse a) := by
  refine GenOKT.of_genOK (gen_signalMsgParse ℓ Pt hw a ga la ra Xa hA.toGenOK) ?_
  refine genTouched_un (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.signalMsgParse a) a
    (fun _ dst oF => signalMsgParseFin w dst oF) 922
    (fun ρ => signalMsgParseX (a.eval ρ)) hA le_rfl
    (fun _ => by simp only [Expr.cost, Nat.mul_add]; omega) (fun _ h => h.1) ?_
  intro p _ dst room oP hrf hblk ρ hb_base ι spec _ _ T c c' hpc ⟨⟨_, _, hb0, hdr, hbh, hfit, _⟩, _, hR⟩ hc'
  exact signalMsgParseFin_exitsTouched (spec := spec) (a.eval ρ) hb_base dst room (oP + la)
    hrf hw hblk T c c' hpc ⟨⟨hdr, hb0, hbh, hfit⟩, hR.2.2⟩ hc'

theorem isValidSignalWireOp_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (isValidSignalWireOp ℓ Pt w) :=
  fun _ _ a ga la ra Xa hA => gen_isValidSignalWire_OKT ℓ Pt hw a ga la ra Xa hA

theorem signalMsgParseOp_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (signalMsgParseOp ℓ Pt w) :=
  fun _ _ a ga la ra Xa hA => gen_signalMsgParse_OKT ℓ Pt hw a ga la ra Xa hA

theorem atomicSignalMsgParseTbl_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicSignalMsgParseTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicSignalMsgParseTbl, reduceCtorEq, Option.some.injEq] at h
  case signalMsgParse => subst h; exact signalMsgParseOp_OKT ℓ Pt w B hw
  case isValidSignalWire => subst h; exact isValidSignalWireOp_OKT ℓ Pt w B hw

end TableOKT

end Computational.Proofs.WordRAM.Compile.Touched.Inline.SignalMsgParse
