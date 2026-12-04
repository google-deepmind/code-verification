/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.Basic  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineWireInner  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineParsePreKey  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlinePartneredInner  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCfg
import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroStream
import Computational.Proofs.WordRAM.Compile.Touched.Templates.BitCopy

/-!
# Touched-address sidecar for `PreKey` wire inline ops (`PreKeyWire`)

Additive `PostTouched` / `BlockExitsTouched` / `GenOKT` / `InlineTbl.OKT` sidecar for:
* `Templates.PreKeyParse` (`pkParse_blockTouched`);
* `InlineWireInner` (`wireInnerFin_exitsTouched`, `atomicWireInnerTbl_OKT`);
* `InlineParsePreKey` (`parsePreKeyFin_exitsTouched`, `atomicParsePreKeyTbl_OKT`);
* `InlinePartneredInner` (`partneredInnerFin_exitsTouched`, `atomicPartneredInnerTbl_OKT`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Inline.PreKeyWire

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits)
open _root_.ReductionDsl (Ty Env Expr AtomicPureOp atomicSig atomicPureOps e2eDecodePreKeyMsg)
open _root_.CryptoVerification.E2E (PreKeyMessageFields ofU8)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll execs_cons execs_nil execs_append)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen)
open Computational.Proofs.WordRAM.Compile.MacroExt (opReq)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3
  u4 u5 rdCode wrCode stepCode bodyCode copyLoop rdCode_length)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (blob_facts)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length)
open Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps (whisperFinOpt)
open Computational.Proofs.WordRAM.Compile.Templates.PreKeyParse (pkInit pkFail pkReadTail pkReadPre
  pkCapCode pkVarDiv1 pkVarUpd pkVarCont pkVar11Ok pkVar11 pkVarNext pkVarStore pkVarEnd pkVarOk
  pkVar pkSt2Then pkSt2 pkExpTbl pkExpPost pk69Ok pk69 pk21Ok pk21 pkNot69 pkTagPre pkTagMatch
  pkExpTag pkNonVar pkInBounds pkBodyCore pkBody pkLoop pkParse pkBody_length pkBodyCore_length
  pkParse_length PkSt runFrom PkParsedSlots runFrom_pk_decode_some runFrom_pk_decode_none
  PkPreEnd PkRealizes pkParse_det)
open Computational.Proofs.WordRAM.Compile.InlineWireInner (wireInnerX wireInnerLd
  wireInnerWhisperChk wireInnerPrekeySel wireInnerSel wireInnerNone wireInnerOptSetup
  wireInnerSome wireInnerOut wireInnerFin wireInnerLd_length wireInnerSel_length
  codeWireInner gen_wireInner wireInnerBytesOp atomicWireInnerTbl)
open Computational.Proofs.WordRAM.Compile.InlineParsePreKey (parsePreKeyX parsePreKeyNone
  pkAllocInit allocSlicePre allocSlicePost allocSlice pkPass1 pkPass2 pkPass3 ldSlotF pkPass4
  mkU32InPlace mkPairD pkBuildScalars pkBuildHdr pkBuildOuter parsePreKeySome parsePreKeyOut
  parsePreKeyFin pkAllocInit_length pkPass1_length pkPass2_length pkPass3_length pkPass4_length
  pkBuildScalars_length pkBuildHdr_length parsePreKeySome_length parsePreKeyNone_length
  codeParsePreKey gen_parsePreKey parsePreKeyWireOp atomicParsePreKeyTbl)
open Computational.Proofs.WordRAM.Compile.InlinePartneredInner (partX partLdX partWhisperBob
  partNonPrekey partUnpackA partUnpackIkEk partUnpackSpk partUnpackOpkPre partOpkSome partOpkNone
  partUnpackOpkPost partUnpackOpk partUnpackKem partLenAndInit partScalars cmpSaveU3 cmpSwap
  cmpReadHdr cmpTail cmpBody cmpLoop cmpOuterPre cmpOuterStep cmpOuterBody cmpOuterLoop
  partPrekeyFinish partPrekey partSel partneredInnerFin
  partNonPrekey_length partUnpackA_length partUnpackIkEk_length partUnpackSpk_length
  partUnpackOpkPre_length partOpkSome_length partOpkNone_length partUnpackOpk_length
  partUnpackKem_length partScalars_length cmpSaveU3_length cmpReadHdr_length cmpBody_length
  cmpLoop_length cmpOuterPre_length cmpOuterBody_length cmpOuterLoop_length partPrekey_length
  partSel_length partP1 partPReg partP2 partPHdr partXC partPIk partH1 partPEk partH2 partPSpk
  partH3 partPOpk partH4 partPPq partPKem PartDomLayout unpack_partnered_dom PartDescTable
  PartBaseInv partScalars_det codePartneredInner gen_partneredInner partneredInnerBytesOp
  atomicPartneredInnerTbl)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (isSimpleAll InstrTouchedBelow
  InstrsTouchedBelow instrsTouchedBelow_append BlockTouched BlockExitsTouched
  GenOKT genTouched_un InlineOp.OKT InlineTbl.OKT)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore (PostTouched BlockPostTouched
  simple_blockPostTouched isNoMemSimpleAll isSimpleAll_of_noMemSimpleAll
  noMemSimpleAll_instrsTouchedBelow blockAt_split_wp blockAt_iteCode_len_parts blockAt_while_parts
  blockAt_congr_arg execs_preserves execs_noStore)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCfg (CfgSpec cfgCheck
  cfgCheck_mono shiftInstr shiftCode shiftCode_nil shiftCode_cons shiftCode_append shiftCode_iteCode)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroStream (shiftCode_of_simple)
open Computational.Proofs.WordRAM.Compile.Touched.Templates.BitCopy (rdCode_instrsTouchedBelow
  wrCode_instrsTouchedBelow)

/-! ## 0. Shared `PostTouched` & `copyLoop` combinators -/

section Helpers

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private theorem pt_simple {o B : Nat} (is : List (RAMInstr numRegs)) {Pre Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o is) (hsim : isSimpleAll is = true := by decide)
    (htb : ∀ c, c.pc = o → Pre c → SafeAll w is c → InstrsTouchedBelow B is c)
    (hpst : ∀ c, c.pc = o → Pre c → SafeAll w is c → Post (execs is c)) :
    PostTouched (spec := spec) w M p o is.length Pre Post B :=
  simple_blockPostTouched is hb hsim fun c hpc hc hs => ⟨hpst c hpc hc hs, htb c hpc hc hs⟩

private theorem pt_noMem {o B : Nat} (is : List (RAMInstr numRegs)) {Pre Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o is) (hnm : isNoMemSimpleAll is = true := by decide)
    (hpst : ∀ c, c.pc = o → Pre c → SafeAll w is c → Post (execs is c)) :
    PostTouched (spec := spec) w M p o is.length Pre Post B :=
  pt_simple is hb (isSimpleAll_of_noMemSimpleAll hnm)
    (fun c _ _ _ => noMemSimpleAll_instrsTouchedBelow B hnm c) hpst

private theorem pt_seq {o la lb B : Nat} {P1 P2 P3 : RAMCfg numRegs → Prop}
    (h1 : PostTouched (spec := spec) w M p o la P1 P2 B)
    (h2 : PostTouched (spec := spec) w M p (o + la) lb P2 P3 B) :
    PostTouched (spec := spec) w M p o (la + lb) P1 P3 B :=
  h1.seq1 h2 rfl

private theorem pt_seqLen {o o2 la lb len B : Nat} {P1 P2 P3 : RAMCfg numRegs → Prop}
    (h1 : PostTouched (spec := spec) w M p o la P1 P2 B)
    (h2 : PostTouched (spec := spec) w M p o2 lb P2 P3 B)
    (ho : o + la = o2 := by omega) (hl : la + lb = len := by omega) :
    PostTouched (spec := spec) w M p o len P1 P3 B :=
  (h1.seq1 h2 ho).len_eq hl

private theorem pt_mono {o len B : Nat} {Pre Pre' Post Post' : RAMCfg numRegs → Prop}
    (h : PostTouched (spec := spec) w M p o len Pre Post B)
    (hP : ∀ c, Pre' c → Pre c) (hQ : ∀ c', Post c' → Post' c') :
    PostTouched (spec := spec) w M p o len Pre' Post' B :=
  h.mono2 hP hQ

private theorem pt_ite {o B : Nat} (le lt : Nat) (cnd : RAMCond numRegs)
    (e t : List (RAMInstr numRegs)) {Pre PreE PreT Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cnd e t o)) (hle : e.length = le) (hlt : t.length = lt)
    (hPost : ∀ c pc', Post c → Post (goto c pc'))
    (hE : PostTouched (spec := spec) w M p (o + 1) le PreE Post B)
    (hT : PostTouched (spec := spec) w M p (o + le + 2) lt PreT Post B)
    (hPE : ∀ c, c.pc = o → Pre c → condHolds c cnd = false → PreE (goto c (o + 1)))
    (hPT : ∀ c, c.pc = o → Pre c → condHolds c cnd = true → PreT (goto c (o + le + 2))) :
    PostTouched (spec := spec) w M p o (le + 2 + lt) Pre Post B := by
  subst hle; subst hlt
  exact PostTouched.of_iteCode cnd e t hb hPost hE hT hPE hPT

private theorem pt_while {o lb B : Nat} (cnd : RAMCond numRegs) (Inv : RAMCfg numRegs → Prop)
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ c pc', Inv c → Inv (goto c pc'))
    (hBody : PostTouched (spec := spec) w M p (o + 1) lb
      (fun c => Inv c ∧ condHolds c cnd = false) Inv B) :
    PostTouched (spec := spec) w M p o (lb + 2) Inv (fun c' => Inv c' ∧ condHolds c' cnd = true) B :=
  BlockPostTouched.loop cnd Inv hbr hj hInv hBody

private theorem pt_of_det_bt {o len t B : Nat} {Pre Post : RAMCfg numRegs → Prop}
    {g : RAMCfg numRegs → RAMCfg numRegs}
    (hd : DetB (spec := spec) w M p o len Pre g (fun _ c' => Post c') t)
    (ht : BlockTouched (spec := spec) w M p o len Pre (fun _ => B)) :
    PostTouched (spec := spec) w M p o len Pre Post B :=
  BlockPostTouched.of_detB hd ht

private theorem mask_lt {m k d : Nat} (hm : m < 2 ^ k) (h : (m >>> d) &&& 1 = 1) : d < k := by
  by_contra hge
  have hpow : 2 ^ k ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
  have h0 : m >>> d = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (by omega)
  rw [h0] at h; simp at h

private theorem execs_rdCode_reg {c : RAMCfg numRegs} {r : Fin numRegs} (hr : r.val < 11) :
    (execs rdCode c).data.regs r = c.data.regs r :=
  execs_preserves (fun i => decide (i.val < 11)) rdCode c rfl r (by simpa)

private theorem execs_rdCode_mem (c : RAMCfg numRegs) : (execs rdCode c).data.mem = c.data.mem :=
  execs_noStore rdCode c rfl

private theorem execs_wrCode_reg {c : RAMCfg numRegs} {r : Fin numRegs} (hr : r.val < 11) :
    (execs wrCode c).data.regs r = c.data.regs r :=
  execs_preserves (fun i => decide (i.val < 11)) wrCode c rfl r (by simpa)

private theorem execs_wrCode_mem_lt {c : RAMCfg numRegs} {a : Nat} (ha : a < c.data.regs xD) :
    (execs wrCode c).data.mem a = c.data.mem a := by
  have := Nat.zero_le (c.data.regs xP / c.data.regs xW)
  simp +decide only [wrCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
    Function.update_apply, ite_true, ite_false]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem pk_st22_decode {hp : Nat} {m0 : Nat → Nat} {bs : List (BitVec 8)}
    (hst22 : (runFrom (43 + bs.length / 128) bs.length bs (PkSt.init m0 hp)).core.st = 22) :
    ∃ m, e2eDecodePreKeyMsg bs = some m ∧
      PkParsedSlots bs m m0 hp (runFrom (43 + bs.length / 128) bs.length bs (PkSt.init m0 hp)).slots := by
  cases hd : e2eDecodePreKeyMsg bs with
  | some m => exact ⟨m, rfl, (runFrom_pk_decode_some (F := 43 + bs.length / 128) rfl hd m0 hp le_rfl).2⟩
  | none =>
    have h23 := runFrom_pk_decode_none (F := 43 + bs.length / 128) rfl hd m0 hp le_rfl
    omega

/-- Generic `PostTouched` for `BitCopy.copyLoop`: preserves `regFp, regHp, xW, xF` and memory
below `dst` while reading `src + S/w` and writing `dst + P/w`. -/
private theorem copyLoop_pt {oL fp hpCur xf src srcMax dst tot B : Nat} {m0 : Nat → Nat}
    (hb : BlockAt p oL (copyLoop oL))
    (hsrc : src + srcMax / w + 1 < B) (hdst : dst + tot / w + 1 < B) :
    let Inv (c : RAMCfg numRegs) : Prop :=
      c.data.regs regFp = fp ∧ c.data.regs regHp = hpCur ∧ c.data.regs xW = w ∧
      c.data.regs xF = xf ∧ (∀ a < dst, c.data.mem a = m0 a) ∧
      c.data.regs xA = src ∧ c.data.regs xD = dst ∧
      c.data.regs xS ≤ c.data.regs xE ∧ c.data.regs xE ≤ srcMax ∧
      c.data.regs xP + (c.data.regs xE - c.data.regs xS) = tot ∧
      (c.data.regs xE - c.data.regs xS) % 9 = 0
    PostTouched (spec := spec) w M p oL 38 Inv Inv B := by
  intro Inv
  obtain ⟨hBr, hbBody, hJmp⟩ := blockAt_while_parts (body := bodyCode) hb
  have hStep : PostTouched (spec := spec) w M p (oL + 1) 36
      (fun c => Inv c ∧ condHolds c (.eq xS xE) = false) Inv B :=
    pt_simple bodyCode hbBody rfl
      (fun c _ ⟨⟨_, _, hW, _, _, hA, hD, hSE, hEm, hTot, hMod⟩, hcnd⟩ _ => by
        have hlt : c.data.regs xS < c.data.regs xE := by simp [condHolds] at hcnd; omega
        have hdS : c.data.regs xS / w ≤ srcMax / w := Nat.div_le_div_right (by omega)
        have hdP : c.data.regs xP / w ≤ tot / w := Nat.div_le_div_right (by omega)
        unfold bodyCode; rw [instrsTouchedBelow_append, instrsTouchedBelow_append]
        refine ⟨⟨rdCode_instrsTouchedBelow hW hA rfl (by omega), ?_⟩,
          by simp +decide [stepCode, InstrsTouchedBelow, InstrTouchedBelow]⟩
        exact wrCode_instrsTouchedBelow (w := w) (d := dst) (P := c.data.regs xP)
          ((execs_rdCode_reg (by decide)).trans hW) ((execs_rdCode_reg (by decide)).trans hD)
          (execs_rdCode_reg (by decide)) (by omega))
      (fun c _ ⟨⟨hF, hH, hW, hxF, hm, hA, hD, hSE, hEm, hTot, hMod⟩, hcnd⟩ _ => by
        have hlt : c.data.regs xS < c.data.regs xE := by simp [condHolds] at hcnd; omega
        unfold bodyCode; rw [execs_append, execs_append]
        set c1 := execs rdCode c; set c2 := execs wrCode c1
        have h1 : ∀ r : Fin numRegs, r.val < 11 → c1.data.regs r = c.data.regs r := fun _ hr => execs_rdCode_reg hr
        have h2 : ∀ r : Fin numRegs, r.val < 11 → c2.data.regs r = c.data.regs r := fun r hr => (execs_wrCode_reg hr).trans (h1 r hr)
        have hm2 : ∀ a < dst, c2.data.mem a = m0 a := fun a ha => by
          rw [execs_wrCode_mem_lt (by rw [h1 xD (by decide), hD]; exact ha), congrFun (execs_rdCode_mem c) a]; exact hm a ha
        simp +decide only [Inv, stepCode, execs_cons, execs_nil, exec, RAMBinOp.eval,
          set_regs, set_mem, Function.update_apply, ite_true, ite_false]
        rw [h2 regFp (by decide), h2 regHp (by decide), h2 xW (by decide), h2 xF (by decide),
          h2 xA (by decide), h2 xD (by decide), h2 xS (by decide), h2 xE (by decide), h2 xP (by decide),
          hF, hH, hW, hxF, hA, hD]
        exact ⟨rfl, rfl, rfl, rfl, hm2, rfl, rfl, by omega, hEm, by omega, by omega⟩)
  exact pt_mono (pt_while (.eq xS xE) Inv hBr hJmp (fun _ _ h => h) hStep) (fun _ h => h) (fun _ h => h.1)

/-! ## 1. Shared `Templates.PreKeyParse` (`pkParse_blockTouched`) -/

private def PkMemInv (w hp x N_c : Nat) (c : RAMCfg numRegs) : Prop :=
  c.data.regs regHp = hp ∧ c.data.regs xW = w ∧
  c.data.regs xA = x + 1 ∧ c.data.regs xE = 9 * N_c

private abbrev pkSpec (kp : Fin numRegs → Bool) : CfgSpec numRegs :=
  { fReg := regHp, hReg := regFp, wReg := xW, dReg := xD, pReg := xP,
    keep := fun i => decide (i = xW ∨ i = xA ∨ i = xE) || kp i,
    allowFRd := fun _ => false, allowFWr := fun off => decide (0 ≤ off ∧ off < 10) }

private theorem pk_cfg {o len hp x N_c B : Nat} (kp : Fin numRegs → Bool)
    (code0 : List (RAMInstr numRegs)) {P : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (shiftCode o code0)) (hl : code0.length = len)
    (hchk : cfgCheck (pkSpec kp) code0 = true := by decide) (hB : hp + 10 ≤ B)
    (hP : ∀ c c', (∀ i, kp i = true → c'.data.regs i = c.data.regs i) → P c → P c') :
    PostTouched (spec := spec) w M p o len (fun c => PkMemInv w hp x N_c c ∧ P c)
      (fun c' => PkMemInv w hp x N_c c' ∧ P c') B := by
  intro T c c' hpc ⟨hI, hPc⟩ hc'
  have hM := cfgCheck_mono (spec := spec) (w := w) (M := M) (pkSpec kp) code0 hp 0 0 0 0 0 c.time
    (fun _ => False) (fun _ => 0) (fun _ => B) hb hl hchk (by simp) (fun _ _ _ => le_rfl)
    (fun _ h => by cases h) (fun _ _ _ _ _ h => h) (fun h => by cases h) (fun _ _ h => h)
    (fun h => by cases h)
    (fun off hok _ a ha _ _ => by simp only [Bool.false_eq_true, false_or, decide_eq_true_eq] at hok; omega)
    (fun h => by cases h) (fun _ _ => by dsimp only [pkSpec]; omega) (fun h => by cases h)
  obtain ⟨hpc', ⟨hC, _, hkr, _, _, _⟩, ht⟩ := hM T c c' hpc
    ⟨le_rfl, hI.1, (fun h => by cases h), (fun h => by cases h), (fun _ h => by cases h),
     (fun _ h => by cases h), fun _ h => h.elim⟩ hc'
  exact ⟨hpc', ⟨⟨hC.2.1, (hkr xW (by simp)).trans hI.2.1, (hkr xA (by simp)).trans hI.2.2.1,
    (hkr xE (by simp)).trans hI.2.2.2⟩, hP c c' (fun i hi => hkr i (by simp [hi])) hPc⟩, ht⟩

private theorem pk_cfg0 {o len hp x N_c B : Nat} (code0 : List (RAMInstr numRegs))
    (hb : BlockAt p o (shiftCode o code0)) (hl : code0.length = len)
    (hchk : cfgCheck (pkSpec (fun _ => false)) code0 = true := by decide) (hB : hp + 10 ≤ B) :
    PostTouched (spec := spec) w M p o len (PkMemInv w hp x N_c) (PkMemInv w hp x N_c) B :=
  pt_mono (pk_cfg (fun _ => false) code0 (P := fun _ => True) hb hl hchk hB (fun _ _ _ _ => trivial))
    (fun _ h => ⟨h, trivial⟩) (fun _ h => h.1)

private theorem pkBody_pt (oB hp x N_c B : Nat) (hb : BlockAt p oB (pkBody oB))
    (hxh : x + 1 + 9 * N_c / w + 1 ≤ hp) (hB : hp + 10 ≤ B) :
    PostTouched (spec := spec) w M p oB 151 (PkMemInv w hp x N_c) (PkMemInv w hp x N_c) B := by
  let Inv := PkMemInv w hp x N_c
  have hGo : ∀ c pc', Inv c → Inv (goto c pc') := fun _ _ h => h
  dsimp only [pkBody] at hb
  obtain ⟨hbCore, hbTail⟩ := blockAt_split_wp 150 hb (pkBodyCore_length oB)
  dsimp only [pkBodyCore] at hbCore
  obtain ⟨hbFail0, hbIn⟩ := blockAt_iteCode_len_parts 1 hbCore rfl
  dsimp only [pkInBounds] at hbIn
  obtain ⟨hbRP, hbInIte⟩ := blockAt_split_wp 24 hbIn rfl
  obtain ⟨hbNV, hbV⟩ := blockAt_iteCode_len_parts 63 hbInIte (by simp)
  have hRP : PostTouched (spec := spec) w M p (oB + 3) 24
      (fun c => Inv c ∧ c.data.regs xS < 9 * N_c)
      (fun c => Inv c ∧ c.data.regs u5 = 1 ∧ c.data.regs u2 = (174088 >>> c.data.regs xD) &&& 1) B :=
    pt_simple pkReadPre hbRP rfl
      (fun c _ ⟨⟨_, hW, hA, _⟩, hSlt⟩ _ => by
        unfold pkReadPre; rw [instrsTouchedBelow_append]
        have := Nat.div_le_div_right (c := w) (show c.data.regs xS ≤ 9 * N_c by omega)
        exact ⟨rdCode_instrsTouchedBelow hW hA rfl (by omega),
          by simp +decide [pkReadTail, InstrsTouchedBelow, InstrTouchedBelow]⟩)
      (fun c _ ⟨⟨hH, hW, hA, hE⟩, _⟩ _ => by
        unfold pkReadPre; rw [execs_append]; set c1 := execs rdCode c
        have h1 : ∀ r : Fin numRegs, r.val < 11 → c1.data.regs r = c.data.regs r := fun _ hr => execs_rdCode_reg hr
        simp +decide only [Inv, PkMemInv, pkReadTail, execs_cons, execs_nil, exec, RAMBinOp.eval,
          set_regs, Function.update_apply, ite_true, ite_false]
        rw [h1 regHp (by decide), h1 xW (by decide), h1 xA (by decide), h1 xE (by decide), hH, hW, hA, hE]
        exact ⟨⟨rfl, rfl, rfl, rfl⟩, trivial⟩)
  have hVar : PostTouched (spec := spec) w M p (oB + 3 + 24 + 63 + 2) 58
      (fun c => Inv c ∧ c.data.regs xD < 18) Inv B := by
    have hbV' : BlockAt p (oB + 92) (pkVar (oB + 92)) :=
      blockAt_congr_arg (oB + 92) pkVar (oB + 92) hbV (by omega) (by omega)
    dsimp only [pkVar] at hbV'
    obtain ⟨hbCapDiv, hbIte1⟩ := blockAt_split_wp 11 hbV' (by simp)
    obtain ⟨hbOk, hbF1⟩ := blockAt_iteCode_len_parts 44 hbIte1 (by simp)
    have hCapDiv : PostTouched (spec := spec) w M p (oB + 92) 11
        (fun c => Inv c ∧ c.data.regs xD < 18) (fun c => Inv c ∧ c.data.regs xD < 18) B :=
      pk_cfg (fun i => i == xD) (pkCapCode 0 ++ pkVarDiv1)
        (by simpa [pkCapCode, shiftCode_append, shiftCode_iteCode, shiftCode_cons, shiftCode_nil,
          shiftInstr, shiftCode_of_simple _ pkVarDiv1 rfl] using hbCapDiv)
        rfl (by decide) hB (fun _ _ hr hD => (hr xD (by decide)).trans_lt hD)
    have hbOk' : BlockAt p (oB + 104) (pkVarOk (oB + 104)) :=
      blockAt_congr_arg (oB + 104) pkVarOk (oB + 104) hbOk (by omega) (by omega)
    dsimp only [pkVarOk] at hbOk'
    obtain ⟨hbUpd, hbOkIte⟩ := blockAt_split_wp 5 hbOk' rfl
    obtain ⟨hbEnd, hbCont⟩ := blockAt_iteCode_len_parts 30 hbOkIte (by simp)
    have hUpd : PostTouched (spec := spec) w M p (oB + 104) 5
        (fun c => Inv c ∧ c.data.regs xD < 18) (fun c => Inv c ∧ c.data.regs xD < 18 ∧ c.data.regs u5 = 1) B :=
      pt_noMem pkVarUpd hbUpd rfl fun _ _ ⟨⟨hH, hW, hA, hE⟩, hD⟩ _ => by
        simp +decide only [Inv, PkMemInv, pkVarUpd, execs_cons, execs_nil, exec, set_regs,
          Function.update_apply, ite_true, ite_false]; rw [hH, hW, hA, hE]; exact ⟨⟨rfl, rfl, rfl, rfl⟩, hD, trivial⟩
    have hCont : PostTouched (spec := spec) w M p (oB + 141) 7 Inv Inv B := pk_cfg0 (pkVarCont 0) (by
      have := blockAt_congr_arg (oB + 141) pkVarCont (oB + 141) hbCont (by omega) (by omega)
      simpa [pkVarCont, pkFail, shiftCode_append, shiftCode_iteCode, shiftCode_cons, shiftCode_nil, shiftInstr] using this) rfl (by decide) hB
    have hEnd : PostTouched (spec := spec) w M p (oB + 109 + 1) 30
        (fun c => Inv c ∧ c.data.regs xD < 18 ∧ c.data.regs u5 = 1) Inv B := by
      have hbEnd' : BlockAt p (oB + 110) (pkVarEnd (oB + 110)) :=
        blockAt_congr_arg (oB + 110) pkVarEnd (oB + 110) hbEnd (by omega) (by omega)
      dsimp only [pkVarEnd] at hbEnd'
      obtain ⟨hbE0, hbEIte⟩ := blockAt_split_wp 4 hbEnd' rfl
      obtain ⟨hbSt, hbEF⟩ := blockAt_iteCode_len_parts 23 hbEIte (by simp)
      have hbSt' : BlockAt p (oB + 115) (pkVarStore (oB + 115)) :=
        blockAt_congr_arg (oB + 115) pkVarStore (oB + 115) hbSt (by omega) (by omega)
      dsimp only [pkVarStore] at hbSt'
      obtain ⟨hbS0, hbSIte⟩ := blockAt_split_wp 4 hbSt' rfl
      have hSt : PostTouched (spec := spec) w M p (oB + 114 + 1) 23
          (fun c => Inv c ∧ c.data.regs xD < 18 ∧ c.data.regs u5 = 1) Inv B :=
        pt_seqLen
          ((pt_simple (Post := Inv) _ hbS0 rfl
            (fun c _ ⟨⟨hH, _⟩, hD, hu5⟩ _ => by
              have : c.data.regs xD >>> 1 ≤ 8 := by rw [Nat.shiftRight_eq_div_pow]; omega
              simp +decide only [InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs,
                Function.update_apply, ite_true, ite_false, hH, hu5, true_and, and_true]; omega)
            (fun _ _ ⟨⟨hH, hW, hA, hE⟩, _⟩ _ => by
              simp +decide only [Inv, PkMemInv, execs_cons, execs_nil, exec, set_regs,
                Function.update_apply, ite_true, ite_false]; rw [hH, hW, hA, hE]; exact ⟨rfl, rfl, rfl, rfl⟩)).len_eq (len' := 4) rfl)
          (pk_cfg0 (len := 19) (iteCode (.eq xD u4) pkVarNext (pkVar11 5) 0)
            (by simpa [pkVar11, pkVar11Ok, pkVarNext, pkFail, shiftCode_append, shiftCode_iteCode,
              shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc] using hbSIte) (by simp) (by decide) hB)
      exact pt_seqLen
        (pk_cfg (len := 4) (fun i => i == xD || i == u5)
          [.bin .sub u3 xF u5, .bin .sub u1 u5 u1, .bin .mul u3 u3 u1, .const u4 0]
          (by simpa [shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc] using hbE0) rfl (by decide) hB
          (fun _ _ hr ⟨hD, hu5⟩ => ⟨(hr xD (by decide)).trans_lt hD, (hr u5 (by decide)).trans hu5⟩))
        (pt_ite 23 1 (.lt u4 u3) (pkVarStore (oB + 115)) pkFail hbEIte (by simp) rfl hGo hSt
          (pk_cfg0 (len := 1) pkFail (by simpa [pkFail, shiftCode_cons, shiftCode_nil, shiftInstr] using hbEF) rfl (by decide) hB)
          (fun _ _ h _ => h) (fun _ _ h _ => h.1))
    exact pt_seqLen hCapDiv
      (pt_ite 44 1 (.lt u3 u1) (pkVarOk (oB + 104)) pkFail hbIte1 (by simp) rfl hGo
        (pt_seqLen hUpd (pt_ite 30 7 (.eq u2 u5) (pkVarEnd (oB + 110)) (pkVarCont (oB + 141)) hbOkIte (by simp) (by simp)
          hGo hEnd (by simpa [Nat.add_assoc] using hCont) (fun _ _ h _ => h) (fun _ _ h _ => h.1)))
        (pk_cfg0 (len := 1) pkFail (by simpa [pkFail, shiftCode_cons, shiftCode_nil, shiftInstr] using hbF1) rfl (by decide) hB)
        (fun _ _ h _ => h) (fun _ _ h _ => h.1))
  have hNonVar : PostTouched (spec := spec) w M p (oB + 3 + 24 + 1) 63
      (fun c => Inv c ∧ c.data.regs u5 = 1) Inv B := by
    have hbNV' : BlockAt p (oB + 28) (pkNonVar (oB + 28)) :=
      blockAt_congr_arg (oB + 28) pkNonVar (oB + 28) hbNV (by omega) (by omega)
    dsimp only [pkNonVar] at hbNV'
    obtain ⟨hbP0, hbNVIte⟩ := blockAt_split_wp 1 hbNV' rfl
    obtain ⟨hbExp, hbSt2⟩ := blockAt_iteCode_len_parts 52 hbNVIte (by simp)
    have hSt2 : PostTouched (spec := spec) w M p (oB + 83) 8 Inv Inv B := pk_cfg0 (pkSt2 0) (by
      have := blockAt_congr_arg (oB + 83) pkSt2 (oB + 83) hbSt2 (by omega) (by omega)
      simpa [pkSt2, pkSt2Then, shiftCode_append, shiftCode_iteCode, shiftCode_cons, shiftCode_nil, shiftInstr] using this) rfl (by decide) hB
    have hExp : PostTouched (spec := spec) w M p (oB + 29 + 1) 52
        (fun c => Inv c ∧ c.data.regs u5 = 1) Inv B := by
      have hbExp' : BlockAt p (oB + 30) (pkExpTag (oB + 30)) :=
        blockAt_congr_arg (oB + 30) pkExpTag (oB + 30) hbExp (by omega) (by omega)
      dsimp only [pkExpTag] at hbExp'
      obtain ⟨hbTP, hbEI⟩ := blockAt_split_wp 16 hbExp' (by simp)
      obtain ⟨hbEF, hbTM⟩ := blockAt_iteCode_len_parts 1 hbEI rfl
      have hTP : PostTouched (spec := spec) w M p (oB + 30) 16
          (fun c => Inv c ∧ c.data.regs u5 = 1) (fun c => Inv c ∧ c.data.regs u5 = 1) B :=
        pk_cfg (fun i => i == u5) (pkExpTbl 0 ++ pkExpPost)
          (by simpa [pkExpTbl, pkExpPost, shiftCode_append, shiftCode_iteCode, shiftCode_cons, shiftCode_nil, shiftInstr] using hbTP)
          rfl (by decide) hB (fun _ _ hr hu5 => (hr u5 (by decide)).trans hu5)
      have hTM : PostTouched (spec := spec) w M p (oB + 46 + 1 + 2) 33
          (fun c => Inv c ∧ c.data.regs u5 = 1) Inv B := by
        have hbTM' : BlockAt p (oB + 49) (pkTagMatch (oB + 49)) :=
          blockAt_congr_arg (oB + 49) pkTagMatch (oB + 49) hbTM (by omega) (by omega)
        dsimp only [pkTagMatch] at hbTM'
        obtain ⟨hbTPre, hbTI⟩ := blockAt_split_wp 7 hbTM' rfl
        obtain ⟨hbN69, hb69⟩ := blockAt_iteCode_len_parts 13 hbTI (by simp)
        have hTPre : PostTouched (spec := spec) w M p (oB + 49) 7
            (fun c => Inv c ∧ c.data.regs u5 = 1)
            (fun c => Inv c ∧ c.data.regs u5 = 1 ∧ c.data.regs u2 = (576 >>> c.data.regs xD) &&& 1) B :=
          pt_noMem pkTagPre hbTPre rfl fun _ _ ⟨⟨hH, hW, hA, hE⟩, hu5⟩ _ => by
            simp +decide only [Inv, PkMemInv, pkTagPre, execs_cons, execs_nil, exec, RAMBinOp.eval,
              set_regs, Function.update_apply, ite_true, ite_false]
            rw [hH, hW, hA, hE, hu5]; exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
        have hN69 : PostTouched (spec := spec) w M p (oB + 57) 13 Inv Inv B := pk_cfg0 (pkNot69 0) (by
          have := blockAt_congr_arg (oB + 57) pkNot69 (oB + 57) hbN69 (by omega) (by omega)
          simpa [pkNot69, pk21, pk21Ok, pkFail, shiftCode_append, shiftCode_iteCode,
            shiftCode_cons, shiftCode_nil, shiftInstr, Nat.add_assoc] using this) rfl (by decide) hB
        have h69 : PostTouched (spec := spec) w M p (oB + 56 + 13 + 2) 11
            (fun c => Inv c ∧ c.data.regs xD < 10) Inv B := by
          have hb69' : BlockAt p (oB + 71) (pk69 (oB + 71)) :=
            blockAt_congr_arg (oB + 71) pk69 (oB + 71) hb69 (by omega) (by omega)
          dsimp only [pk69] at hb69'
          obtain ⟨hb0, hbI⟩ := blockAt_split_wp 1 hb69' rfl
          obtain ⟨hbOk, hbF⟩ := blockAt_iteCode_len_parts 7 hbI rfl
          exact pt_seqLen
            (pk_cfg (len := 1) (fun i => i == xD) [.const u4 32] (by simpa [shiftCode_cons, shiftCode_nil, shiftInstr] using hb0) rfl (by decide) hB
              (fun _ _ hr hD => (hr xD (by decide)).trans_lt hD))
            (pt_ite 7 1 (.lt u3 u4) pk69Ok pkFail hbI rfl rfl hGo
              (pt_simple (Pre := fun c => Inv c ∧ c.data.regs xD < 10) pk69Ok hbOk rfl
                (fun _ _ ⟨⟨hH, _⟩, hD⟩ _ => by
                  simp +decide only [pk69Ok, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
                    set_regs, Function.update_apply, ite_true, ite_false, hH, true_and, and_true]; omega)
                (fun _ _ ⟨⟨hH, hW, hA, hE⟩, _⟩ _ => by
                  simp +decide only [Inv, PkMemInv, pk69Ok, execs_cons, execs_nil, exec, set_regs,
                    set_mem, Function.update_apply, ite_true, ite_false]; rw [hH, hW, hA, hE]; exact ⟨rfl, rfl, rfl, rfl⟩))
              (pk_cfg0 (len := 1) pkFail (by simpa [pkFail, shiftCode_cons, shiftCode_nil, shiftInstr] using hbF) rfl (by decide) hB)
              (fun _ _ h _ => h) (fun _ _ h _ => h.1))
        exact pt_seqLen hTPre (pt_ite 13 11 (.eq u2 u5) (pkNot69 (oB + 57)) (pk69 (oB + 71)) hbTI (by simp) (by simp)
          hGo (by simpa [Nat.add_assoc] using hN69) h69 (fun _ _ h _ => h.1)
          (fun _ _ ⟨hI, hu5, hu2⟩ hq => by
            simp only [condHolds, hu2, hu5, decide_eq_true_eq] at hq
            exact ⟨hI, mask_lt (by decide : 576 < 2 ^ 10) hq⟩))
      exact pt_seqLen hTP (pt_ite 1 33 (.eq u3 u2) pkFail (pkTagMatch (oB + 49)) hbEI rfl (by simp) hGo
        (pk_cfg0 (len := 1) pkFail (by simpa [pkFail, shiftCode_cons, shiftCode_nil, shiftInstr] using hbEF) rfl (by decide) hB) hTM
        (fun _ _ h _ => h.1) (fun _ _ h _ => h))
    exact pt_seqLen
      (pk_cfg (len := 1) (fun i => i == u5) [.const u4 2] (by simpa [shiftCode_cons, shiftCode_nil, shiftInstr] using hbP0) rfl (by decide) hB
        (fun _ _ hr hu5 => (hr u5 (by decide)).trans hu5))
      (pt_ite 52 8 (.eq xD u4) (pkExpTag (oB + 30)) (pkSt2 (oB + 83)) hbNVIte (by simp) (by simp) hGo
        hExp (by simpa [Nat.add_assoc] using hSt2) (fun _ _ h _ => h) (fun _ _ h _ => h.1))
  have hIn : PostTouched (spec := spec) w M p (oB + 1 + 2) 147 (fun c => Inv c ∧ c.data.regs xS < 9 * N_c) Inv B :=
    pt_seqLen hRP (pt_ite 63 58 (.eq u2 u5) (pkNonVar (oB + 28)) (pkVar (oB + 92)) hbInIte (by simp) (by simp)
      hGo hNonVar hVar (fun _ _ ⟨hI, hu5, _⟩ _ => ⟨hI, hu5⟩)
      (fun _ _ ⟨hI, hu5, hu2⟩ hq => by
        simp only [condHolds, hu2, hu5, decide_eq_true_eq] at hq
        exact ⟨hI, mask_lt (by decide : 174088 < 2 ^ 18) hq⟩))
  exact pt_seqLen
    (pt_ite 1 147 (.lt xS xE) pkFail (pkInBounds (oB + 3)) hbCore rfl (by simp) hGo
      (pk_cfg0 (len := 1) pkFail (by simpa [pkFail, shiftCode_cons, shiftCode_nil, shiftInstr] using hbFail0) rfl (by decide) hB) hIn
      (fun _ _ h _ => h) (fun _ _ h hq => ⟨h, by simp only [condHolds, h.2.2.2, decide_eq_true_eq] at hq; exact hq⟩))
    (pk_cfg0 (len := 1) [.const u4 21] (by simpa [shiftCode_cons, shiftCode_nil, shiftInstr] using hbTail) rfl (by decide) hB)

/-- Shared constant-ceiling `BlockTouched` for the 171-instruction `pkParse` template. -/
theorem pkParse_blockTouched (o : Nat) (hb : BlockAt p o (pkParse w o))
    (hbase fp hp x q0 B : Nat) (bs : List (BitVec 8)) (m0 : Nat → Nat) (hw : 64 ≤ w)
    (hBlob : BlobAt w m0 hbase hp x (BitCodec.encode bs)) (hB : hp + 10 ≤ B) :
    BlockTouched (spec := spec) w M p o 171
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.regs xA = x ∧ c.data.mem = m0) (fun _ => B) := by
  obtain ⟨hLx, -, hxh⟩ := blob_facts (by omega : 0 < w) hBlob
  have hz := Nat.zero_le (9 * bs.length / w)
  dsimp only [pkParse] at hb
  obtain ⟨hbInit, hbLoop⟩ := blockAt_split_wp 18 hb rfl
  obtain ⟨hBr, hbBody, hJmp⟩ := blockAt_while_parts (body := pkBody (o + 19)) hbLoop
  have hInit : PostTouched (spec := spec) w M p o 18
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.regs xA = x ∧ c.data.mem = m0) (PkMemInv w hp x bs.length) B :=
    pt_simple (pkInit w) hbInit rfl
      (fun _ _ ⟨_, _, hH, hA, _⟩ _ => by
        simp +decide only [pkInit, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
          set_regs, set_mem, Function.update_apply, ite_true, ite_false, hH, hA, true_and, and_true]
        exact ⟨by omega, by omega, by omega⟩)
      (fun _ _ ⟨_, _, hH, hA, hm⟩ _ => by
        simp +decide only [PkMemInv, pkInit, execs_cons, execs_nil, exec, RAMBinOp.eval,
          set_regs, set_mem, Function.update_apply, ite_true, ite_false, hH, hA, hm, hLx]
        exact ⟨trivial, trivial, trivial, by omega⟩)
  exact (pt_seqLen (hl := by simp [pkBody_length]) hInit
    (pt_while (.lt u4 xD) (PkMemInv w hp x bs.length) hBr
      (by simpa only [pkBody_length] using hJmp) (fun _ _ h => h)
      (pt_mono (pkBody_pt (o + 19) hp x bs.length B hbBody hxh hB)
        (fun _ h => h.1) (fun _ h => h)))).toBlockExitsTouched.toBlockTouched

private theorem pt_constU2_22 {o fp hp x bsLen q0 B : Nat} {m0 : Nat → Nat} {sf : PkSt}
    (hb : BlockAt p o [.const u2 22]) :
    PostTouched (spec := spec) w M p o 1 (PkRealizes w fp hp x bsLen m0 q0 sf)
      (fun c => PkRealizes w fp hp x bsLen m0 q0 sf c ∧ c.data.regs u2 = 22) B :=
  pt_noMem [.const u2 22] hb rfl fun _ _ ⟨⟨hq, hF, hH, hW, hM, hB', hA, hE, hD, hS, hP, hxF, hlo, hsl⟩, h21⟩ _ => by
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlo, hsl⟩, h21⟩, ?_⟩
    all_goals simp +decide only [execs_cons, execs_nil, exec, set_regs, Function.update_apply,
      ite_true, ite_false, hq, hF, hH, hW, hM, hB', hA, hE, hD, hS, hP, hxF]

private theorem wireInnerLd_pt {dst o hbase fp hp x q0 B : Nat} {m0 : Nat → Nat} {c0 : RAMCfg numRegs}
    (hb : BlockAt p o (wireInnerLd dst)) (hF : c0.data.regs regFp = fp) (hH : c0.data.regs regHp = hp)
    (hq : c0.queries = q0) (hm : c0.data.mem = m0) (hx : m0 (fp + (dst + 1)) = x)
    (hdst : fp + dst + 2 ≤ hbase) (hbh : hbase ≤ hp) (hB : hp ≤ B) :
    PostTouched (spec := spec) w M p o 5 (fun c => c = c0)
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.regs xA = x ∧ c.data.mem = m0) B :=
  pt_simple (wireInnerLd dst) hb rfl
    (fun _ _ hc _ => by
      subst hc
      simp +decide only [wireInnerLd, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
        set_regs, Function.update_apply, ite_true, ite_false, hF, true_and, and_true]; omega)
    (fun _ _ hc _ => by
      subst hc
      simp +decide only [wireInnerLd, execs_cons, execs_nil, exec, RAMBinOp.eval,
        set_regs, set_mem, Function.update_apply, ite_true, ite_false, hq, hF, hH, hm, Nat.add_assoc, hx, and_self])

/-! ## 2. Unified `wireInnerOut` & `InlineWireInner` -/

private theorem wireInnerOut_pt {dst o fp hp x bsLen B : Nat} (hb : BlockAt p o (wireInnerOut dst o))
    (hdst : fp + dst < hp) (hxh : x + 1 + 9 * bsLen / w + 1 ≤ hp)
    (hB : hp + 3 + 9 * bsLen / w < B) :
    PostTouched (spec := spec) w M p o 64
      (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xW = w ∧
        c.data.regs xA = x + 1 ∧
        (c.data.regs u3 = 0 →
          c.data.regs xS ≤ c.data.regs xE ∧ c.data.regs xE ≤ 9 * bsLen ∧
          (c.data.regs xE - c.data.regs xS) % 9 = 0))
      (fun _ => True) B := by
  dsimp only [wireInnerOut] at hb
  obtain ⟨hbZ, hbIte⟩ := blockAt_split_wp 1 hb rfl
  obtain ⟨hbNone, hbSome⟩ := blockAt_iteCode_len_parts 3 hbIte rfl
  have hz := Nat.zero_le (9 * bsLen / w)
  have hZ : PostTouched (spec := spec) w M p o 1
      (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xW = w ∧
        c.data.regs xA = x + 1 ∧ (c.data.regs u3 = 0 → c.data.regs xS ≤ c.data.regs xE ∧ c.data.regs xE ≤ 9 * bsLen ∧ (c.data.regs xE - c.data.regs xS) % 9 = 0))
      (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xW = w ∧
        c.data.regs xA = x + 1 ∧ c.data.regs u4 = 0 ∧ (c.data.regs u3 = 0 → c.data.regs xS ≤ c.data.regs xE ∧ c.data.regs xE ≤ 9 * bsLen ∧ (c.data.regs xE - c.data.regs xS) % 9 = 0)) B :=
    pt_noMem [.const u4 0] hbZ rfl fun _ _ ⟨hF, hH, hW, hA, hu3⟩ _ => by
      simp +decide only [execs_cons, execs_nil, exec, set_regs, Function.update_apply, ite_true, ite_false]
      exact ⟨hF, hH, hW, hA, trivial, hu3⟩
  have hNone : PostTouched (spec := spec) w M p (o + 1 + 1) 3 (fun c => c.data.regs regFp = fp) (fun _ => True) B :=
    pt_simple (wireInnerNone dst) hbNone rfl
      (fun _ _ hF _ => by
        simp +decide only [wireInnerNone, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
          set_regs, Function.update_apply, ite_true, ite_false, hF, true_and, and_true]; omega)
      (fun _ _ _ _ => trivial)
  have hSome : PostTouched (spec := spec) w M p (o + 1 + 3 + 2) 58
      (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xW = w ∧
        c.data.regs xA = x + 1 ∧ c.data.regs xS ≤ c.data.regs xE ∧ c.data.regs xE ≤ 9 * bsLen ∧
        (c.data.regs xE - c.data.regs xS) % 9 = 0) (fun _ => True) B := by
    have hbS' := blockAt_congr_arg (o + 6) (wireInnerSome dst) (o + 6) hbSome (by omega) (by omega)
    dsimp only [wireInnerSome] at hbS'
    obtain ⟨hbSet, hbRest⟩ := blockAt_split_wp 10 hbS' rfl
    obtain ⟨hbLoop, hbFin⟩ := blockAt_split_wp 38 hbRest rfl
    intro T c c' hpc ⟨hF, hH, hW, hA, hSE, hEm, hMod⟩ hc'
    let tot := c.data.regs xE - c.data.regs xS
    have hdiv_tot : tot / w ≤ 9 * bsLen / w := Nat.div_le_div_right (by dsimp [tot]; omega)
    let m1 := (execs wireInnerOptSetup c).data.mem
    have hSet : PostTouched (spec := spec) w M p (o + 6) 10 (fun c0 => c0 = c)
        (fun c1 => c1.data.regs regFp = fp ∧ c1.data.regs regHp = hp + 1 ∧ c1.data.regs xW = w ∧
          c1.data.regs xF = hp ∧ (∀ a < hp + 2, c1.data.mem a = m1 a) ∧ c1.data.regs xA = x + 1 ∧
          c1.data.regs xD = hp + 2 ∧ c1.data.regs xS ≤ c1.data.regs xE ∧ c1.data.regs xE ≤ 9 * bsLen ∧
          c1.data.regs xP + (c1.data.regs xE - c1.data.regs xS) = tot ∧ (c1.data.regs xE - c1.data.regs xS) % 9 = 0) B :=
      pt_simple wireInnerOptSetup hbSet rfl
        (fun c0 _ hc0 _ => by
          subst hc0
          simp +decide only [wireInnerOptSetup, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
            set_regs, set_mem, Function.update_apply, ite_true, ite_false, hH, true_and, and_true]
          exact ⟨by omega, by omega, by omega⟩)
        (fun c0 _ hc0 _ => by
          subst hc0; refine ⟨?_, ?_, ?_, ?_, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
          all_goals simp +decide only [wireInnerOptSetup, execs_cons, execs_nil, exec, RAMBinOp.eval,
            set_regs, set_mem, Function.update_apply, ite_true, ite_false, hF, hH, hW, hA]
          · exact hSE
          · exact hEm
          · dsimp [tot]; omega
          · exact hMod)
    have hLoop := copyLoop_pt (spec := spec) (w := w) (M := M) (fp := fp) (hpCur := hp + 1)
      (xf := hp) (src := x + 1) (srcMax := 9 * bsLen) (dst := hp + 2) (tot := tot) (B := B)
      (m0 := m1) hbLoop (by omega) (by omega)
    have hFin : PostTouched (spec := spec) w M p (o + 6 + 10 + 38) 10
        (fun c2 => c2.data.regs regFp = fp ∧ c2.data.regs regHp = hp + 1) (fun _ => True) B :=
      pt_simple (whisperFinOpt dst) hbFin rfl
        (fun _ _ ⟨hF2, hH2⟩ _ => by
          simp +decide only [whisperFinOpt, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
            set_regs, Function.update_apply, ite_true, ite_false, hF2, hH2, true_and, and_true]
          exact ⟨by omega, by omega⟩)
        (fun _ _ _ _ => trivial)
    exact (pt_seqLen (pt_seq hSet hLoop) (pt_mono hFin (fun _ h => ⟨h.1, h.2.1⟩) (fun _ _ => trivial))) T c c' hpc rfl hc'
  exact pt_seqLen hZ (pt_ite 3 58 (.eq u3 u4) (wireInnerNone dst) (wireInnerSome dst (o + 6)) hbIte
    rfl (by simp) (fun _ _ _ => trivial) hNone hSome (fun _ _ h _ => h.1)
    (fun c _ ⟨hF, hH, hW, hA, hu4, hu3⟩ hq => by
      obtain ⟨h1, h2, h3⟩ := hu3 (by simp [condHolds, hu4] at hq; exact hq)
      exact ⟨hF, hH, hW, hA, h1, h2, h3⟩))

theorem wireInnerFin_exitsTouched (bs : List (BitVec 8)) (hbase dst room oF : Nat)
    (hroom : 2 ≤ room) (hw : 64 ≤ w) (hblk : BlockAt p oF (wireInnerFin w dst oF)) :
    BlockExitsTouched (spec := spec) w M p oF 260
      (fun c =>
        (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧
          hbase ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + wireInnerX bs.length)) ∧
        BlobAt w c.data.mem hbase (c.data.regs regHp)
          (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode bs))
      (fun c => c.data.regs regHp + wireInnerX bs.length) := by
  intro T c0 c' hpc0 ⟨⟨hdr, hb0_pos, hbh, hfit⟩, hBlob⟩ hc'
  let q0 := c0.queries; let fp := c0.data.regs regFp; let hp := c0.data.regs regHp
  let m0 := c0.data.mem; let x := m0 (fp + (dst + 1)); let B := hp + wireInnerX bs.length
  have hB_ge : hp + (40 * bs.length + 3500) ≤ B := by dsimp [B, wireInnerX]; omega
  change BlobAt w m0 hbase hp x (BitCodec.encode bs) at hBlob
  obtain ⟨_, -, hxh⟩ := blob_facts (by omega : 0 < w) hBlob
  have hz_src := Nat.zero_le (9 * bs.length / w); have hd_le := Nat.div_le_self (9 * bs.length) w
  dsimp only [wireInnerFin] at hblk
  obtain ⟨hb02, hbOut⟩ := blockAt_split_wp 196 hblk (by simp [wireInnerLd_length, pkParse_length, wireInnerSel_length])
  obtain ⟨hb01, hbSel⟩ := blockAt_split_wp 176 hb02 (by simp [wireInnerLd_length, pkParse_length])
  obtain ⟨hbLd, hbPk⟩ := blockAt_split_wp 5 hb01 rfl
  have sLd := wireInnerLd_pt (spec := spec) (w := w) (M := M) (B := B) hbLd rfl rfl rfl rfl rfl (by omega) hbh (by omega)
  obtain ⟨_, dPk⟩ := pkParse_det (spec := spec) (M := M) (oF + 5) hbPk hbase fp hp x q0 bs m0 hw
    hBlob (fits_mono hfit (by dsimp [wireInnerX]; omega)) (fits_mono hfit (by dsimp [wireInnerX]; omega))
  have sPk := pt_of_det_bt dPk (pkParse_blockTouched (oF + 5) hbPk hbase fp hp x q0 B bs m0 hw hBlob (by omega))
  let sf := runFrom (43 + bs.length / 128) bs.length bs (PkSt.init m0 hp)
  have sSel : PostTouched (spec := spec) w M p (oF + 176) 20 (PkRealizes w fp hp x bs.length m0 q0 sf)
      (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xW = w ∧ c.data.regs xA = x + 1 ∧
        (c.data.regs u3 = 0 → c.data.regs xS ≤ c.data.regs xE ∧ c.data.regs xE ≤ 9 * bs.length ∧ (c.data.regs xE - c.data.regs xS) % 9 = 0)) B := by
    dsimp only [wireInnerSel] at hbSel
    obtain ⟨hbC, hbSI⟩ := blockAt_split_wp 1 hbSel rfl
    obtain ⟨hbWh, hbPkS⟩ := blockAt_iteCode_len_parts 7 hbSI rfl
    have hWh : PostTouched (spec := spec) w M p (oF + 177 + 1) 7 (PkRealizes w fp hp x bs.length m0 q0 sf)
        (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xW = w ∧ c.data.regs xA = x + 1 ∧
          (c.data.regs u3 = 0 → c.data.regs xS ≤ c.data.regs xE ∧ c.data.regs xE ≤ 9 * bs.length ∧ (c.data.regs xE - c.data.regs xS) % 9 = 0)) B :=
      pt_simple wireInnerWhisperChk hbWh rfl
        (fun _ _ hR _ => by
          have hA := hR.1.2.2.2.2.2.2.1
          simp +decide only [wireInnerWhisperChk, InstrsTouchedBelow, InstrTouchedBelow, hA, and_true]; omega)
        (fun _ _ ⟨⟨_, hF, hH, hW, _, _, hA, hE, _⟩, _⟩ _ => by
          simp +decide only [wireInnerWhisperChk, execs_cons, execs_nil, exec, RAMBinOp.eval,
            set_regs, Function.update_apply, ite_true, ite_false]
          rw [hF, hH, hW, hA, hE]; exact ⟨rfl, rfl, rfl, rfl, fun _ => ⟨by omega, le_rfl, by omega⟩⟩)
    have hPkS : PostTouched (spec := spec) w M p (oF + 177 + 7 + 2) 10
        (fun c => PkRealizes w fp hp x bs.length m0 q0 sf c ∧ sf.core.st = 22)
        (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xW = w ∧ c.data.regs xA = x + 1 ∧
          (c.data.regs u3 = 0 → c.data.regs xS ≤ c.data.regs xE ∧ c.data.regs xE ≤ 9 * bs.length ∧ (c.data.regs xE - c.data.regs xS) % 9 = 0)) B :=
      pt_simple wireInnerPrekeySel hbPkS rfl
        (fun _ _ ⟨hR, _⟩ _ => by
          have hH := hR.1.2.2.1
          simp +decide only [wireInnerPrekeySel, InstrsTouchedBelow, InstrTouchedBelow, exec,
            RAMBinOp.eval, set_regs, Function.update_apply, ite_true, ite_false, hH, true_and, and_true]
          exact ⟨by omega, by omega⟩)
        (fun c _ ⟨⟨⟨_, hF, hH, hW, _, _, hA, _, _, _, _, _, _, hsl⟩, _⟩, hst22⟩ _ => by
          obtain ⟨m, _, hslots⟩ := pk_st22_decode hst22
          obtain ⟨inPos, hs4, hin_le, _⟩ := hslots.2.2.2.2.1
          have hm4 : c.data.mem (hp + 4) = 9 * inPos := by rw [hsl 4, hs4]
          have hm5 : c.data.mem (hp + 5) = m.inner.length := by rw [hsl 5, hslots.2.2.2.2.2.1]
          simp +decide only [wireInnerPrekeySel, execs_cons, execs_nil, exec, RAMBinOp.eval,
            set_regs, set_mem, Function.update_apply, ite_true, ite_false]
          rw [hF, hH, hW, hA, hm4, hm5]; exact ⟨rfl, rfl, rfl, rfl, fun _ => ⟨by omega, by omega, by omega⟩⟩)
    exact pt_seqLen (pt_constU2_22 hbC) (pt_ite 7 10 (.eq xD u2) wireInnerWhisperChk wireInnerPrekeySel hbSI rfl rfl
      (fun _ _ h => h) hWh hPkS (fun _ _ ⟨hR, _⟩ _ => hR)
      (fun _ _ ⟨hR, hu2⟩ hq => ⟨hR, by have hD := hR.1.2.2.2.2.2.2.2.2.1; simp only [condHolds, hD, hu2, decide_eq_true_eq] at hq; exact hq⟩))
  have sOut := wireInnerOut_pt (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (x := x)
    (bsLen := bs.length) (B := B) hbOut (by omega) hxh (by omega)
  have ⟨hpc', _, ht⟩ := (pt_seqLen (pt_seq (pt_seq sLd sPk) sSel) sOut) T c0 c' hpc0 rfl hc'
  exact ⟨hpc', ht⟩

end Helpers

section WireInnerOKT

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

theorem gen_wireInner_OKT {w B : Nat} {M : RAMMacros} {Γ : List (Ty (atomicSig ℓ Pt))}
    (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.wireInnerBytes))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B (codeWireInner w ga la) (la + 260) (opReq ra)
      (fun ρ => Xa ρ + wireInnerX (a.eval ρ).length)
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.wireInnerBytes a) := by
  refine GenOKT.of_genOK (gen_wireInner ℓ Pt hw a ga la ra Xa hA.toGenOK) ?_
  refine genTouched_un (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.wireInnerBytes a) a
    (fun _ dst oF => wireInnerFin w dst oF) 260
    (fun ρ => wireInnerX (a.eval ρ).length) hA le_rfl
    (fun _ => by simp only [Expr.cost, Nat.mul_add]; omega) (fun _ h => h.1) ?_
  intro p _ dst room oP hrf hblk ρ hb ι spec _ _ T c c' hpc ⟨hP, _, hR⟩ hc'
  obtain ⟨_, _, hb0, hdr, hbh, hfit, _⟩ := hP
  exact wireInnerFin_exitsTouched (spec := spec) (a.eval ρ) hb dst room (oP + la)
    hrf hw hblk T c c' hpc ⟨⟨hdr, hb0, hbh, hfit⟩, hR.2.2⟩ hc'

theorem wireInnerBytesOp_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (wireInnerBytesOp ℓ Pt w) :=
  fun _ _ a ga la ra Xa hA => gen_wireInner_OKT ℓ Pt hw a ga la ra Xa hA

theorem atomicWireInnerTbl_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicWireInnerTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicWireInnerTbl, reduceCtorEq, Option.some.injEq] at h
  subst h; exact wireInnerBytesOp_OKT ℓ Pt w B hw

end WireInnerOKT

/-! ## 3. `InlineParsePreKey` (`parsePreKeyFin_exitsTouched`, `atomicParsePreKeyTbl_OKT`) -/

section ParsePreKeyBlocks

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private def PkAllocInv (w fp hp0 hpCur x : Nat) (m0 : Nat → Nat) (sf : PkSt)
    (c : RAMCfg numRegs) : Prop :=
  c.data.regs regFp = fp ∧ c.data.regs regHp = hpCur ∧ c.data.regs xW = w ∧
  c.data.regs xF = hp0 ∧ (∀ a < hp0, c.data.mem a = m0 a) ∧
  (∀ j < 10, c.data.mem (hp0 + j) = sf.slots j) ∧ c.data.mem (hp0 + 10) = x + 1

private theorem allocSlice_pt {slotIdx oA fp hp0 hpCur x bsLen pos slLen B : Nat}
    {m0 : Nat → Nat} {sf : PkSt} (hb : BlockAt p oA (allocSlice slotIdx oA))
    (hhp0 : hp0 + 11 ≤ hpCur) (hsIdx : slotIdx < 10) (hslot : sf.slots slotIdx = 9 * pos)
    (hle : pos + slLen ≤ bsLen) (hxh : x + 1 + 9 * bsLen / w + 1 ≤ hp0)
    (hB : hpCur + (9 * slLen) / w + 2 < B) :
    PostTouched (spec := spec) w M p oA 60
      (fun c => PkAllocInv w fp hp0 hpCur x m0 sf c ∧ c.data.regs u2 = slLen)
      (PkAllocInv w fp hp0 (hpCur + (9 * slLen) / w + 2) x m0 sf) B := by
  dsimp only [allocSlice] at hb
  obtain ⟨hbPre, hbRest⟩ := blockAt_split_wp 15 hb rfl
  obtain ⟨hbLoop, hbPost⟩ := blockAt_split_wp 38 hbRest rfl
  intro T c c' hpc ⟨⟨hF, hH, hW, hxF, hlo, hsl, h10⟩, hu2⟩ hc'
  have hz_src := Nat.zero_le (9 * bsLen / w); have hz_sl := Nat.zero_le ((9 * slLen) / w)
  let m1 := (execs (allocSlicePre slotIdx) c).data.mem
  have hm1_lt : ∀ a < hpCur, m1 a = c.data.mem a := fun a ha => by
    simp +decide only [m1, allocSlicePre, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
      set_mem, Function.update_apply, ite_true, ite_false, hH]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hm1_hp : m1 hpCur = 9 * slLen + 1 := by
    simp +decide only [m1, allocSlicePre, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
      set_mem, Function.update_apply, ite_true, ite_false, hH, hu2]; rw [ite_eq_right (by omega)]; omega
  have hPre : PostTouched (spec := spec) w M p oA 15 (fun c0 => c0 = c)
      (fun c1 => c1.data.regs regFp = fp ∧ c1.data.regs regHp = hpCur ∧ c1.data.regs xW = w ∧
        c1.data.regs xF = hp0 ∧ (∀ a < hpCur + 1, c1.data.mem a = m1 a) ∧ c1.data.regs xA = x + 1 ∧
        c1.data.regs xD = hpCur + 1 ∧ c1.data.regs xS ≤ c1.data.regs xE ∧ c1.data.regs xE ≤ 9 * bsLen ∧
        c1.data.regs xP + (c1.data.regs xE - c1.data.regs xS) = 9 * slLen ∧ (c1.data.regs xE - c1.data.regs xS) % 9 = 0) B :=
    pt_simple (allocSlicePre slotIdx) hbPre rfl
      (fun c0 _ hc0 _ => by
        subst c0
        simp +decide only [allocSlicePre, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
          set_regs, set_mem, Function.update_apply, ite_true, ite_false, hH, hxF, true_and, and_true]
        exact ⟨by omega, by omega, by omega, by omega⟩)
      (fun c0 _ hc0 _ => by
        subst c0; have hmS : c.data.mem (hp0 + slotIdx) = 9 * pos := by rw [hsl slotIdx hsIdx, hslot]
        refine ⟨?_, ?_, ?_, ?_, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals simp +decide only [allocSlicePre, execs_cons, execs_nil, exec, RAMBinOp.eval,
          set_regs, set_mem, Function.update_apply, ite_true, ite_false, hF, hH, hW, hxF, h10, hmS, hu2]
        all_goals omega)
  have hLoop := copyLoop_pt (spec := spec) (w := w) (M := M) (fp := fp) (hpCur := hpCur)
    (xf := hp0) (src := x + 1) (srcMax := 9 * bsLen) (dst := hpCur + 1) (tot := 9 * slLen) (B := B)
    (m0 := m1) hbLoop (by omega) (by omega)
  have hPost : PostTouched (spec := spec) w M p (oA + 15 + 38) 7
      (fun c2 => c2.data.regs regFp = fp ∧ c2.data.regs regHp = hpCur ∧ c2.data.regs xW = w ∧
        c2.data.regs xF = hp0 ∧ ∀ a < hpCur + 1, c2.data.mem a = m1 a)
      (PkAllocInv w fp hp0 (hpCur + (9 * slLen) / w + 2) x m0 sf) B :=
    pt_simple allocSlicePost hbPost rfl
      (fun _ _ ⟨_, hH2, _, _, _⟩ _ => by
        simp +decide only [allocSlicePost, InstrsTouchedBelow, InstrTouchedBelow, hH2, and_true]; omega)
      (fun c2 _ ⟨hF2, hH2, hW2, hxF2, hm2⟩ _ => by
        have hmem_hp : c2.data.mem hpCur = 9 * slLen + 1 := (hm2 hpCur (by omega)).trans hm1_hp
        have hm2_lt : ∀ a < hpCur, c2.data.mem a = c.data.mem a := fun a ha => (hm2 a (by omega)).trans (hm1_lt a ha)
        simp +decide only [PkAllocInv, allocSlicePost, execs_cons, execs_nil, exec, RAMBinOp.eval,
          set_regs, set_mem, Function.update_apply, ite_true, ite_false]
        rw [hF2, hH2, hW2, hxF2, hmem_hp, Nat.add_sub_cancel]
        exact ⟨rfl, by omega, rfl, rfl, fun a ha => (hm2_lt a (by omega)).trans (hlo a ha),
          fun j hj => (hm2_lt (hp0 + j) (by omega)).trans (hsl j hj), (hm2_lt (hp0 + 10) (by omega)).trans h10⟩)
  exact (pt_seqLen (pt_seq hPre hLoop) (pt_mono hPost (fun _ ⟨a, b, c, d, e, _⟩ => ⟨a, b, c, d, e⟩) (fun _ h => h))) T c c' hpc rfl hc'

private theorem pkBuildTail_pt (dst o5 fp hp0 hp5 B : Nat)
    (hb : BlockAt p o5 (pkBuildScalars ++ (pkBuildHdr ++ pkBuildOuter dst)))
    (hdst : fp + dst < hp0) (hhp0 : hp0 + 11 ≤ hp5) (hB : hp5 + 24 ≤ B) :
    PostTouched (spec := spec) w M p o5 104
      (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp5 ∧
        c.data.regs xW = w ∧ c.data.regs xF = hp0) (fun _ => True) B := by
  obtain ⟨hbSc, hbR⟩ := blockAt_split_wp 44 hb pkBuildScalars_length
  obtain ⟨hbHdr, hbOut⟩ := blockAt_split_wp 43 hbR pkBuildHdr_length
  let TInv (h : Nat) (c : RAMCfg numRegs) : Prop :=
    c.data.regs regFp = fp ∧ c.data.regs regHp = h ∧ c.data.regs xW = w ∧ c.data.regs xF = hp0 ∧ c.data.regs u5 = 1
  have ld_pt : ∀ (r : Fin numRegs) (j o0 h : Nat), BlockAt p o0 (ldSlotF r j) →
      r ≠ regFp → r ≠ regHp → r ≠ xW → r ≠ xF → r ≠ u5 → j < 10 →
      PostTouched (spec := spec) w M p o0 3 (TInv h) (TInv h) B :=
    fun r j o0 h hbl h1 h2 h3 h4 h5 hj => pt_simple (ldSlotF r j) hbl rfl
      (fun _ _ ⟨_, _, _, hxF, _⟩ _ => by
        simp +decide only [ldSlotF, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
          set_regs, Function.update_apply, ite_true, ite_false, hxF, true_and, and_true]; omega)
      (fun _ _ ⟨hF, hH, hW, hxF, hu5⟩ _ => by
        simp +decide only [TInv, ldSlotF, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
          Function.update_apply, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, ite_false]
        exact ⟨hF, hH, hW, hxF, hu5⟩)
  have mk2_pt : ∀ (a b d : Fin numRegs) (o0 h : Nat),
      BlockAt p o0 [.copy u1 regHp, .store regHp a, .bin .add regHp regHp u5, .store regHp b, .bin .add regHp regHp u5, .copy d u1] →
      d ≠ regFp → d ≠ regHp → d ≠ xW → d ≠ xF → d ≠ u5 → h + 1 < B →
      PostTouched (spec := spec) w M p o0 6 (TInv h) (TInv (h + 2)) B :=
    fun a b d o0 h hbl h1 h2 h3 h4 h5 hh => pt_simple _ hbl rfl
      (fun _ _ ⟨_, hH, _, _, hu5⟩ _ => by
        simp +decide only [InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
          set_regs, Function.update_apply, ite_true, ite_false, hH, hu5, true_and, and_true]
        exact ⟨by omega, hh⟩)
      (fun _ _ ⟨hF, hH, hW, hxF, hu5⟩ _ => by
        simp +decide only [TInv, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
          Function.update_apply, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, ite_true, ite_false]
        rw [hF, hH, hW, hxF, hu5]; exact ⟨rfl, by omega, rfl, rfl, rfl⟩)
  dsimp only [pkBuildScalars] at hbSc
  obtain ⟨h, hsEnd⟩ := blockAt_split_wp 41 hbSc rfl; obtain ⟨h, hm4⟩ := blockAt_split_wp 35 h rfl
  obtain ⟨h, hm3⟩ := blockAt_split_wp 29 h rfl; obtain ⟨h, hm2⟩ := blockAt_split_wp 23 h rfl
  obtain ⟨h, hm1⟩ := blockAt_split_wp 17 h rfl; obtain ⟨h, hl5⟩ := blockAt_split_wp 14 h rfl
  obtain ⟨h, hl4⟩ := blockAt_split_wp 11 h rfl; obtain ⟨h, hl3⟩ := blockAt_split_wp 8 h rfl
  obtain ⟨h, hl2⟩ := blockAt_split_wp 5 h rfl; obtain ⟨hs0, hl1⟩ := blockAt_split_wp 2 h rfl
  have s1 : PostTouched (spec := spec) w M p o5 44
      (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp5 ∧ c.data.regs xW = w ∧ c.data.regs xF = hp0) (TInv (hp5 + 9)) B :=
    pt_seqLen (pt_seq (pt_seq (pt_seq (pt_seq (pt_seq (pt_seq (pt_seq (pt_seq (pt_seq
      ((pt_noMem _ hs0 rfl fun _ _ ⟨hF, hH, hW, hxF⟩ _ => by
        simp +decide only [TInv, execs_cons, execs_nil, exec, set_regs, Function.update_apply, ite_true, ite_false]
        exact ⟨hF, hH, hW, hxF, trivial⟩).len_eq (len' := 2) rfl)
      (ld_pt xP 6 _ hp5 hl1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
      (ld_pt xMask 7 _ hp5 hl2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
      (ld_pt xB 8 _ hp5 hl3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
      (ld_pt xA 1 _ hp5 hl4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
      (ld_pt xS 0 _ hp5 hl5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
      (mk2_pt u4 xP xP _ hp5 hm1 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)))
      (mk2_pt u4 xMask xMask _ _ hm2 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)))
      (mk2_pt u4 xB xB _ _ hm3 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)))
      (mk2_pt u4 xA xA _ _ hm4 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)))
      ((pt_simple _ hsEnd rfl
        (fun _ _ ⟨_, hH, _, _, _⟩ _ => by simp +decide only [InstrsTouchedBelow, InstrTouchedBelow, hH, and_true]; omega)
        (fun _ _ ⟨hF, hH, hW, hxF, hu5⟩ _ => by
          simp +decide only [TInv, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, Function.update_apply, ite_true, ite_false]
          rw [hF, hH, hW, hxF, hu5]; exact ⟨rfl, by omega, rfl, rfl, rfl⟩)).len_eq (len' := 3) rfl)
  dsimp only [pkBuildHdr] at hbHdr
  obtain ⟨h, hp5b⟩ := blockAt_split_wp 37 hbHdr rfl; obtain ⟨h, hp4b⟩ := blockAt_split_wp 31 h rfl
  obtain ⟨h, hp3b⟩ := blockAt_split_wp 25 h rfl; obtain ⟨h, hp2b⟩ := blockAt_split_wp 19 h rfl
  obtain ⟨hh0, hp1b⟩ := blockAt_split_wp 13 h rfl
  have s2 : PostTouched (spec := spec) w M p (o5 + 44) 43 (TInv (hp5 + 9)) (TInv (hp5 + 19)) B :=
    pt_mono (pt_seqLen (pt_seq (pt_seq (pt_seq (pt_seq
      ((pt_noMem (Post := TInv (hp5 + 9)) _ hh0 rfl fun _ _ ⟨hF, hH, hW, hxF, _⟩ _ => by
        simp +decide only [TInv, execs_cons, execs_nil, exec, set_regs, Function.update_apply, ite_true, ite_false]
        exact ⟨hF, hH, hW, hxF, trivial⟩).len_eq (len' := 13) rfl)
      (mk2_pt xB u2 xD _ (hp5 + 9) hp1b (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)))
      (mk2_pt xA xD xD _ _ hp2b (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)))
      (mk2_pt xMask xD xD _ _ hp3b (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)))
      (mk2_pt xS xD xD _ _ hp4b (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)))
      (mk2_pt xE xD xD _ _ hp5b (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)))
      (fun _ h => h) (fun _ ⟨a, b, c, d, e⟩ => ⟨a, by omega, c, d, e⟩)
  dsimp only [pkBuildOuter] at hbOut
  obtain ⟨h, hoEnd⟩ := blockAt_split_wp 12 hbOut rfl; obtain ⟨ho1, ho2⟩ := blockAt_split_wp 6 h rfl
  have s3 : PostTouched (spec := spec) w M p (o5 + 44 + 43) 17 (TInv (hp5 + 19)) (fun _ => True) B :=
    pt_seqLen (pt_seq (mk2_pt xD u3 xD _ _ ho1 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega))
      (mk2_pt xP xD xD _ _ ho2 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)))
      ((pt_simple _ hoEnd rfl
        (fun _ _ ⟨hF, hH, _, _, _⟩ _ => by
          simp +decide only [InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
            set_regs, Function.update_apply, ite_true, ite_false, hF, hH, true_and, and_true]
          exact ⟨by omega, by omega⟩) (fun _ _ _ _ => trivial)).len_eq (len' := 5) rfl)
  exact pt_seqLen (pt_seq s1 s2) s3

theorem parsePreKeyFin_exitsTouched (bs : List (BitVec 8)) (hbase dst room oF : Nat)
    (hroom : 2 ≤ room) (hw : 64 ≤ w) (hblk : BlockAt p oF (parsePreKeyFin w dst oF)) :
    BlockExitsTouched (spec := spec) w M p oF 539
      (fun c =>
        (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧
          hbase ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + parsePreKeyX bs.length)) ∧
        BlobAt w c.data.mem hbase (c.data.regs regHp)
          (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode bs))
      (fun c => c.data.regs regHp + parsePreKeyX bs.length) := by
  intro T c0 c' hpc0 ⟨⟨hdr, hb0_pos, hbh, hfit⟩, hBlob⟩ hc'
  let q0 := c0.queries; let fp := c0.data.regs regFp; let hp0 := c0.data.regs regHp
  let m0 := c0.data.mem; let x := m0 (fp + (dst + 1)); let B := hp0 + parsePreKeyX bs.length
  have hB_ge : hp0 + (40 * bs.length + 66000) ≤ B := by dsimp [B, parsePreKeyX]; omega
  change BlobAt w m0 hbase hp0 x (BitCodec.encode bs) at hBlob
  obtain ⟨_, -, hxh⟩ := blob_facts (by omega : 0 < w) hBlob
  have hz_src := Nat.zero_le (9 * bs.length / w)
  dsimp only [parsePreKeyFin] at hblk
  obtain ⟨hb01, hbOut⟩ := blockAt_split_wp 176 hblk (by simp [wireInnerLd_length, pkParse_length])
  obtain ⟨hbLd, hbPk⟩ := blockAt_split_wp 5 hb01 rfl
  have sLd := wireInnerLd_pt (spec := spec) (w := w) (M := M) (B := B) hbLd rfl rfl rfl rfl rfl (by omega) hbh (by omega)
  obtain ⟨_, dPk⟩ := pkParse_det (spec := spec) (M := M) (oF + 5) hbPk hbase fp hp0 x q0 bs m0 hw
    hBlob (fits_mono hfit (by dsimp [parsePreKeyX]; omega)) (fits_mono hfit (by dsimp [parsePreKeyX]; omega))
  have sPk := pt_of_det_bt dPk (pkParse_blockTouched (oF + 5) hbPk hbase fp hp0 x q0 B bs m0 hw hBlob (by omega))
  let sf := runFrom (43 + bs.length / 128) bs.length bs (PkSt.init m0 hp0)
  dsimp only [parsePreKeyOut] at hbOut
  obtain ⟨hbC, hbOI⟩ := blockAt_split_wp 1 hbOut rfl
  obtain ⟨hbNone, hbSome⟩ := blockAt_iteCode_len_parts 4 hbOI (parsePreKeyNone_length dst)
  have sNone : PostTouched (spec := spec) w M p (oF + 177 + 1) 4 (fun c => c.data.regs regFp = fp) (fun _ => True) B :=
    pt_simple (parsePreKeyNone dst) hbNone rfl
      (fun _ _ hF _ => by
        simp +decide only [parsePreKeyNone, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
          set_regs, Function.update_apply, ite_true, ite_false, hF, true_and, and_true]; omega)
      (fun _ _ _ _ => trivial)
  have sSome : PostTouched (spec := spec) w M p (oF + 177 + 4 + 2) 356
      (fun c => PkRealizes w fp hp0 x bs.length m0 q0 sf c ∧ sf.core.st = 22) (fun _ => True) B := by
    intro T c c' hpc ⟨hR, hst22⟩ hc'
    obtain ⟨m, _, hslots⟩ := pk_st22_decode hst22
    obtain ⟨bkPos, hs2, hbk_le, _⟩ := hslots.2.2.1; obtain ⟨ikPos, hs3, hik_le, _⟩ := hslots.2.2.2.1
    obtain ⟨inPos, hs4, hin_le, _⟩ := hslots.2.2.2.2.1; have hs5 := hslots.2.2.2.2.2.1
    obtain ⟨kyPos, hs9, hky_eq, _⟩ := hslots.2.2.2.2.2.2.2.2.2.1
    have hd288 := Nat.div_le_self 288 w; have hd14112 := Nat.div_le_self 14112 w
    have hdin := Nat.div_le_self (9 * m.inner.length) w
    have hz288 := Nat.zero_le (288 / w); have hz14112 := Nat.zero_le (14112 / w); have hzin := Nat.zero_le ((9 * m.inner.length) / w)
    let oS := oF + 183
    have hbS := blockAt_congr_arg oS (parsePreKeySome dst) oS hbSome (by omega) (by omega)
    dsimp only [parsePreKeySome] at hbS
    obtain ⟨hbInit, hbR1⟩ := blockAt_split_wp 6 hbS pkAllocInit_length
    obtain ⟨hbP1, hbR2⟩ := blockAt_split_wp 61 hbR1 (pkPass1_length _)
    obtain ⟨hbP2, hbR3⟩ := blockAt_split_wp 61 hbR2 (pkPass2_length _)
    obtain ⟨hbP3, hbR4⟩ := blockAt_split_wp 61 hbR3 (pkPass3_length _)
    obtain ⟨hbP4, hbTail⟩ := blockAt_split_wp 63 hbR4 (pkPass4_length _)
    dsimp only [pkPass1] at hbP1; obtain ⟨hb1a, hb1b⟩ := blockAt_split_wp 1 hbP1 rfl
    dsimp only [pkPass2] at hbP2; obtain ⟨hb2a, hb2b⟩ := blockAt_split_wp 1 hbP2 rfl
    dsimp only [pkPass3] at hbP3; obtain ⟨hb3a, hb3b⟩ := blockAt_split_wp 1 hbP3 rfl
    dsimp only [pkPass4] at hbP4; obtain ⟨hb4a, hb4b⟩ := blockAt_split_wp 3 hbP4 rfl
    let hp1 := hp0 + 11; let hp2 := hp1 + 288 / w + 2; let hp3 := hp2 + 288 / w + 2
    let hp4 := hp3 + 14112 / w + 2; let hp5 := hp4 + (9 * m.inner.length) / w + 2
    have hhp5_B : hp5 + 24 ≤ B := by dsimp [hp5, hp4, hp3, hp2, hp1]; omega
    have mkU2 : ∀ {o1 hpCur} (k : Nat), BlockAt p o1 [.const u2 k] →
        PostTouched (spec := spec) w M p o1 1 (PkAllocInv w fp hp0 hpCur x m0 sf)
          (fun c1 => PkAllocInv w fp hp0 hpCur x m0 sf c1 ∧ c1.data.regs u2 = k) B :=
      fun k hbU => pt_noMem [.const u2 k] hbU rfl fun _ _ ⟨hF, hH, hW, hxF, hlo, hsl, h10⟩ _ => by
        simp +decide only [PkAllocInv, execs_cons, execs_nil, exec, set_regs, set_mem, Function.update_apply, ite_true, ite_false]
        exact ⟨⟨hF, hH, hW, hxF, hlo, hsl, h10⟩, trivial⟩
    have sInit : PostTouched (spec := spec) w M p oS 6 (PkRealizes w fp hp0 x bs.length m0 q0 sf) (PkAllocInv w fp hp0 hp1 x m0 sf) B :=
      pt_simple pkAllocInit hbInit rfl
        (fun _ _ hR' _ => by
          have hH := hR'.1.2.2.1
          simp +decide only [pkAllocInit, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
            set_regs, Function.update_apply, ite_true, ite_false, hH, true_and, and_true]
          dsimp [hp5, hp4, hp3, hp2, hp1] at hhp5_B; omega)
        (fun _ _ ⟨⟨_, hF, hH, hW, _, _, hA, _, _, _, _, _, hlo, hsl⟩, _⟩ _ => by
          simp +decide only [PkAllocInv, pkAllocInit, execs_cons, execs_nil, exec, RAMBinOp.eval,
            set_regs, set_mem, Function.update_apply, ite_true, ite_false]
          rw [hF, hH, hW, hA]
          exact ⟨rfl, rfl, rfl, rfl, fun a ha => by rw [ite_eq_right (fun h => absurd h (by omega))]; exact hlo a ha,
            fun j hj => by rw [ite_eq_right (fun h => absurd h (by omega))]; exact hsl j, by simp⟩)
    have s4a : PostTouched (spec := spec) w M p (oS + 189) 3 (PkAllocInv w fp hp0 hp4 x m0 sf)
        (fun c1 => PkAllocInv w fp hp0 hp4 x m0 sf c1 ∧ c1.data.regs u2 = m.inner.length) B :=
      pt_simple (ldSlotF u2 5) hb4a rfl
        (fun _ _ ⟨_, _, _, hxF, _⟩ _ => by
          simp +decide only [ldSlotF, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
            set_regs, Function.update_apply, ite_true, ite_false, hxF, true_and, and_true]; omega)
        (fun c1 _ ⟨hF, hH, hW, hxF, hlo, hsl, h10⟩ _ => by
          have hm5 : c1.data.mem (hp0 + 5) = m.inner.length := by rw [hsl 5 (by decide), hs5]
          simp +decide only [PkAllocInv, ldSlotF, execs_cons, execs_nil, exec, RAMBinOp.eval,
            set_regs, set_mem, Function.update_apply, ite_true, ite_false]
          rw [hF, hH, hW, hxF, hm5]; exact ⟨⟨rfl, rfl, rfl, rfl, hlo, hsl, h10⟩, rfl⟩)
    exact (pt_seqLen (pt_seq (pt_seq (pt_seq (pt_seq sInit
      (pt_seq (mkU2 32 hb1a) (allocSlice_pt (bsLen := bs.length) (pos := ikPos) (slLen := 32)
        (blockAt_congr_arg (oS + 7) (allocSlice 3) (oS + 7) hb1b (by omega) (by omega))
        (by dsimp [hp1]; omega) (by decide) hs3 hik_le hxh (by change hp1 + 288 / w + 2 < B; dsimp [hp5, hp4, hp3, hp2] at hhp5_B ⊢; omega))))
      (pt_seq (mkU2 32 hb2a) (allocSlice_pt (bsLen := bs.length) (pos := bkPos) (slLen := 32)
        (blockAt_congr_arg (oS + 68) (allocSlice 2) (oS + 68) hb2b (by omega) (by omega))
        (by dsimp [hp2, hp1]; omega) (by decide) hs2 hbk_le hxh (by change hp2 + 288 / w + 2 < B; dsimp [hp5, hp4, hp3] at hhp5_B ⊢; omega))))
      (pt_seq (mkU2 1568 hb3a) (allocSlice_pt (bsLen := bs.length) (pos := kyPos) (slLen := 1568)
        (blockAt_congr_arg (oS + 129) (allocSlice 9) (oS + 129) hb3b (by omega) (by omega))
        (by dsimp [hp3, hp2, hp1]; omega) (by decide) hs9 (le_of_eq hky_eq) hxh (by change hp3 + 14112 / w + 2 < B; dsimp [hp5, hp4] at hhp5_B ⊢; omega))))
      (pt_seq s4a (allocSlice_pt (bsLen := bs.length) (pos := inPos) (slLen := m.inner.length)
        (blockAt_congr_arg (oS + 192) (allocSlice 4) (oS + 192) hb4b (by omega) (by omega))
        (by dsimp [hp4, hp3, hp2, hp1]; omega) (by decide) hs4 hin_le hxh (by dsimp [hp5] at hhp5_B ⊢; omega))))
      (pt_mono (pkBuildTail_pt dst (oS + 252) fp hp0 hp5 B (by simpa only [Nat.add_assoc] using hbTail)
        (by omega) (by dsimp [hp5, hp4, hp3, hp2, hp1]; omega) hhp5_B)
        (fun _ ⟨a, b, c, d, _⟩ => ⟨a, b, c, d⟩) (fun _ _ => trivial))) T c c' (by dsimp [oS]; omega) hR hc'
  have ⟨hpc', _, ht⟩ := (pt_seqLen (pt_seq (pt_seq sLd sPk) (pt_constU2_22 hbC))
    (pt_ite 4 356 (.eq xD u2) (parsePreKeyNone dst) (parsePreKeySome dst (oF + 183)) hbOI
      (parsePreKeyNone_length dst) (parsePreKeySome_length dst _) (fun _ _ _ => trivial)
      sNone sSome (fun _ _ ⟨hR, _⟩ _ => hR.1.2.1)
      (fun _ _ ⟨hR, hu2⟩ hq => ⟨hR, by have hD := hR.1.2.2.2.2.2.2.2.2.1; simp only [condHolds, hD, hu2, decide_eq_true_eq] at hq; exact hq⟩))) T c0 c' hpc0 rfl hc'
  exact ⟨hpc', ht⟩

end ParsePreKeyBlocks

section ParsePreKeyOKT

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

theorem gen_parsePreKey_OKT {w B : Nat} {M : RAMMacros} {Γ : List (Ty (atomicSig ℓ Pt))}
    (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.parsePreKeyWire))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B (codeParsePreKey w ga la) (la + 539) (opReq ra)
      (fun ρ => Xa ρ + parsePreKeyX (a.eval ρ).length)
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.parsePreKeyWire a) := by
  refine GenOKT.of_genOK (gen_parsePreKey ℓ Pt hw a ga la ra Xa hA.toGenOK) ?_
  refine genTouched_un (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.parsePreKeyWire a) a
    (fun _ dst oF => parsePreKeyFin w dst oF) 539
    (fun ρ => parsePreKeyX (a.eval ρ).length) hA le_rfl
    (fun _ => by simp only [Expr.cost, Nat.mul_add]; omega) (fun _ h => h.1) ?_
  intro p _ dst room oP hrf hblk ρ hb ι spec _ _ T c c' hpc ⟨hP, _, hR⟩ hc'
  obtain ⟨_, _, hb0, hdr, hbh, hfit, _⟩ := hP
  exact parsePreKeyFin_exitsTouched (spec := spec) (a.eval ρ) hb dst room (oP + la)
    hrf hw hblk T c c' hpc ⟨⟨hdr, hb0, hbh, hfit⟩, hR.2.2⟩ hc'

theorem parsePreKeyWireOp_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (parsePreKeyWireOp ℓ Pt w) :=
  fun _ _ a ga la ra Xa hA => gen_parsePreKey_OKT ℓ Pt hw a ga la ra Xa hA

theorem atomicParsePreKeyTbl_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicParsePreKeyTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicParsePreKeyTbl, reduceCtorEq, Option.some.injEq] at h
  subst h; exact parsePreKeyWireOp_OKT ℓ Pt w B hw

end ParsePreKeyOKT

/-! ## 4. `InlinePartneredInner` (`partneredInnerFin_exitsTouched`, `atomicPartneredInnerTbl_OKT`) -/

section PartneredInnerBlocks

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private def PartTInv (w fp hp : Nat) (m0 : Nat → Nat) (sf : PkSt) (c : RAMCfg numRegs) : Prop :=
  c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xW = w ∧
  (∀ a < hp, c.data.mem a = m0 a) ∧ (∀ j < 10, c.data.mem (hp + j) = sf.slots j)

private theorem partMem_upd {fp hp x pIk pEk pKem : Nat} {m0 : Nat → Nat} {sf : PkSt}
    {c c' : RAMCfg numRegs}
    (hR : c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp ∧ c'.data.regs xW = w)
    (hT : PartTInv w fp hp m0 sf c) (hD : PartDescTable hp x pIk pEk pKem sf c.data.mem)
    (hm : ∀ a, (a < hp + 11 ∨ (hp + 14 ≤ a ∧ a ≤ hp + 22)) → c'.data.mem a = c.data.mem a) :
    PartTInv w fp hp m0 sf c' ∧ PartDescTable hp x pIk pEk pKem sf c'.data.mem :=
  ⟨⟨hR.1, hR.2.1, hR.2.2, fun a ha => (hm a (Or.inl (by omega))).trans (hT.2.2.2.1 a ha),
    fun j hj => (hm (hp + j) (Or.inl (by omega))).trans (hT.2.2.2.2 j hj)⟩,
   ⟨(hm _ (Or.inl (by omega))).trans hD.1, (hm _ (Or.inr ⟨by omega, by omega⟩)).trans hD.2.1,
    (hm _ (Or.inr ⟨by omega, by omega⟩)).trans hD.2.2.1, (hm _ (Or.inr ⟨by omega, by omega⟩)).trans hD.2.2.2.1,
    (hm _ (Or.inr ⟨by omega, by omega⟩)).trans hD.2.2.2.2.1, (hm _ (Or.inr ⟨by omega, by omega⟩)).trans hD.2.2.2.2.2.1,
    (hm _ (Or.inr ⟨by omega, by omega⟩)).trans hD.2.2.2.2.2.2.1, (hm _ (Or.inr ⟨by omega, by omega⟩)).trans hD.2.2.2.2.2.2.2.1,
    (hm _ (Or.inr ⟨by omega, by omega⟩)).trans hD.2.2.2.2.2.2.2.2.1, (hm _ (Or.inr ⟨by omega, by omega⟩)).trans hD.2.2.2.2.2.2.2.2.2⟩⟩

/-- Lightweight `BlockTouched` for `partScalars` (paired with upstream `partScalars_det`). -/
private theorem partScalars_bt {dst o hbase fp hp root B : Nat}
    {bobAcc : Bool} {regIdA : BitVec 32} {ikAPk ekAPk : List UInt8}
    {spkId : UInt32} {opkId? : Option UInt32} {pqspkId : UInt32} {kemCt : List UInt8}
    {bs : List (BitVec 8)} {m0 : Nat → Nat}
    (hb : BlockAt p o (partScalars dst o)) (hdst : fp + dst + 2 ≤ hp)
    (hroot_eq : m0 (fp + (dst + 1)) = root)
    (hL : PartDomLayout w hbase hp root m0 bobAcc regIdA ikAPk ekAPk spkId opkId? pqspkId kemCt bs)
    (hB : hp + 23 ≤ B) :
    BlockTouched (spec := spec) w M p o 130
      (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ ∀ a < hp, c.data.mem a = m0 a) (fun _ => B) := by
  let Lo (c : RAMCfg numRegs) : Prop := c.data.regs regHp = hp ∧ ∀ a < hp, c.data.mem a = m0 a
  let P2 (c : RAMCfg numRegs) : Prop := Lo c ∧ c.data.mem (hp + 15) = partPIk m0 root ∧ c.data.mem (hp + 18) = partPEk m0 root
  dsimp only [partScalars] at hb
  obtain ⟨h, hbLen⟩ := blockAt_split_wp 104 hb (by simp [partUnpackA_length, partUnpackIkEk_length, partUnpackSpk_length, partUnpackOpk_length, partUnpackKem_length])
  obtain ⟨h, hbKem⟩ := blockAt_split_wp 82 h (by simp [partUnpackA_length, partUnpackIkEk_length, partUnpackSpk_length, partUnpackOpk_length])
  obtain ⟨h, hbOpk⟩ := blockAt_split_wp 62 h (by simp [partUnpackA_length, partUnpackIkEk_length, partUnpackSpk_length])
  obtain ⟨h, hbSpk⟩ := blockAt_split_wp 51 h (by simp [partUnpackA_length, partUnpackIkEk_length])
  obtain ⟨hbA, hbIk⟩ := blockAt_split_wp 25 h (partUnpackA_length dst)
  have sA : PostTouched (spec := spec) w M p o 25
      (fun c => c.data.regs regFp = fp ∧ Lo c) (fun c => Lo c ∧ c.data.regs xD = partPHdr m0 root ∧ c.data.regs u5 = 1) B :=
    pt_simple (partUnpackA dst) hbA rfl
      (fun c _ ⟨hF, hH, hlo⟩ _ => by
        have hr0 := hL.root_le; have hr1 := hL.p1_le; have hr2 := hL.preg_le; have hr3 := hL.p2_le
        have hfd1 : fp + dst + 1 = fp + (dst + 1) := by omega
        have hm_fd : c.data.mem (fp + (dst + 1)) = root := by rw [hlo _ (by omega), hroot_eq]
        have hm_rt1 : c.data.mem (root + 1) = partP1 m0 root := hlo _ (by omega)
        have hm_p1 : c.data.mem (partP1 m0 root) = partPReg m0 root := hlo _ (by omega)
        have hm_p11 : c.data.mem (partP1 m0 root + 1) = partP2 m0 root := hlo _ (by omega)
        simp +decide only [partUnpackA, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
          set_regs, set_mem, Function.update_apply, ite_true, ite_false, hF, hH, hfd1, hm_fd, hm_rt1, hm_p1, hm_p11,
          ite_eq_right (by omega : fp + (dst + 1) ≠ hp + 10), ite_eq_right (by omega : root + 1 ≠ hp + 10),
          ite_eq_right (by omega : partP1 m0 root ≠ hp + 10), ite_eq_right (by omega : partP1 m0 root + 1 ≠ hp + 10), true_and, and_true]
        and_intros <;> omega)
      (fun c _ ⟨hF, hH, hlo⟩ _ => by
        have hr0 := hL.root_le; have hr1 := hL.p1_le; have hr3 := hL.p2_le
        have hfd1 : fp + dst + 1 = fp + (dst + 1) := by omega
        have hm_fd : c.data.mem (fp + (dst + 1)) = root := by rw [hlo _ (by omega), hroot_eq]
        have hm_rt1 : c.data.mem (root + 1) = partP1 m0 root := hlo _ (by omega)
        have hm_p11 : c.data.mem (partP1 m0 root + 1) = partP2 m0 root := hlo _ (by omega)
        have hm_p2 : c.data.mem (partP2 m0 root) = partPHdr m0 root := hlo _ (by omega)
        simp +decide only [Lo, partUnpackA, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
          Function.update_apply, ite_true, ite_false]
        rw [hF, hH, hfd1, ite_eq_right (by omega : fp + (dst + 1) ≠ hp + 10), hm_fd,
          ite_eq_right (by omega : root + 1 ≠ hp + 10), hm_rt1,
          ite_eq_right (by omega : partP1 m0 root + 1 ≠ hp + 10), hm_p11,
          ite_eq_right (by omega : partP2 m0 root ≠ hp + 10), hm_p2]
        exact ⟨⟨rfl, fun a ha => by rw [ite_eq_right (by omega)]; exact hlo a ha⟩, rfl, trivial⟩)
  have sIk : PostTouched (spec := spec) w M p (o + 25) 26
      (fun c => Lo c ∧ c.data.regs xD = partPHdr m0 root ∧ c.data.regs u5 = 1)
      (fun c => P2 c ∧ c.data.regs xD = partH2 m0 root ∧ c.data.regs u5 = 1) B :=
    pt_simple partUnpackIkEk hbIk rfl
      (fun c _ ⟨⟨hH, hlo⟩, hxD, hu5⟩ _ => by
        have hph := hL.phdr_le; have hh1 := hL.h1_le
        have hm_hdr1 : c.data.mem (partPHdr m0 root + 1) = partH1 m0 root := hlo _ (by omega)
        simp +decide only [partUnpackIkEk, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
          set_regs, set_mem, Function.update_apply, ite_true, ite_false, hH, hxD, hu5,
          show hp + 14 + 1 = hp + 15 by omega, show hp + 15 + 1 = hp + 16 by omega,
          ite_eq_right (by omega : partPHdr m0 root + 1 ≠ hp + 14),
          ite_eq_right (by omega : partPHdr m0 root + 1 ≠ hp + 15),
          ite_eq_right (by omega : partPHdr m0 root + 1 ≠ hp + 16), hm_hdr1, true_and, and_true]
        and_intros <;> omega)
      (fun c _ ⟨⟨hH, hlo⟩, hxD, hu5⟩ _ => by
        have hph := hL.phdr_le; have hh1 := hL.h1_le
        have hm_ik : c.data.mem (partPHdr m0 root) = partPIk m0 root := hlo _ (by omega)
        have hm_h1 : c.data.mem (partPHdr m0 root + 1) = partH1 m0 root := hlo _ (by omega)
        have hm_ek : c.data.mem (partH1 m0 root) = partPEk m0 root := hlo _ (by omega)
        have hm_h2 : c.data.mem (partH1 m0 root + 1) = partH2 m0 root := hlo _ (by omega)
        simp +decide only [P2, Lo, partUnpackIkEk, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
          Function.update_apply, ite_true, ite_false]
        rw [hH, hxD, hu5,
          show hp + 14 + 1 = hp + 15 by omega, show hp + 15 + 1 = hp + 16 by omega,
          show hp + 16 + 1 = hp + 17 by omega, show hp + 17 + 1 = hp + 18 by omega,
          show hp + 18 + 1 = hp + 19 by omega, hm_ik,
          ite_eq_right (by omega : partPHdr m0 root + 1 ≠ hp + 16), ite_eq_right (by omega : partPHdr m0 root + 1 ≠ hp + 15),
          ite_eq_right (by omega : partPHdr m0 root + 1 ≠ hp + 14), hm_h1,
          ite_eq_right (by omega : partH1 m0 root ≠ hp + 16), ite_eq_right (by omega : partH1 m0 root ≠ hp + 15),
          ite_eq_right (by omega : partH1 m0 root ≠ hp + 14), hm_ek,
          ite_eq_right (by omega : partH1 m0 root + 1 ≠ hp + 19), ite_eq_right (by omega : partH1 m0 root + 1 ≠ hp + 18),
          ite_eq_right (by omega : partH1 m0 root + 1 ≠ hp + 17), ite_eq_right (by omega : partH1 m0 root + 1 ≠ hp + 16),
          ite_eq_right (by omega : partH1 m0 root + 1 ≠ hp + 15), ite_eq_right (by omega : partH1 m0 root + 1 ≠ hp + 14), hm_h2]
        refine ⟨⟨⟨rfl, fun a ha => by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact hlo a ha⟩,
          by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl],
          by rw [ite_eq_right (by omega), ite_eq_left rfl]⟩, rfl, rfl⟩)
  have sSpk : PostTouched (spec := spec) w M p (o + 51) 11
      (fun c => P2 c ∧ c.data.regs xD = partH2 m0 root ∧ c.data.regs u5 = 1)
      (fun c => P2 c ∧ c.data.regs xD = partH3 m0 root ∧ c.data.regs u5 = 1) B :=
    pt_simple partUnpackSpk hbSpk rfl
      (fun c _ ⟨⟨⟨hH, hlo⟩, _⟩, hxD, hu5⟩ _ => by
        have hh2 := hL.h2_le; have hpspk := hL.pspk_le
        have hm_h2 : c.data.mem (partH2 m0 root) = partPSpk m0 root := hlo _ (by omega)
        simp +decide only [partUnpackSpk, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
          set_regs, Function.update_apply, ite_true, ite_false, hH, hxD, hu5, hm_h2, true_and, and_true]; and_intros <;> omega)
      (fun c _ ⟨⟨⟨hH, hlo⟩, h15, h18⟩, hxD, hu5⟩ _ => by
        have hh2 := hL.h2_le; have hm_h3 : c.data.mem (partH2 m0 root + 1) = partH3 m0 root := hlo _ (by omega)
        simp +decide only [P2, Lo, partUnpackSpk, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
          Function.update_apply, ite_true, ite_false]
        rw [hH, hxD, hu5, hm_h3]; exact ⟨⟨⟨rfl, hlo⟩, h15, h18⟩, rfl, rfl⟩)
  have sOpk : PostTouched (spec := spec) w M p (o + 62) 20
      (fun c => P2 c ∧ c.data.regs xD = partH3 m0 root ∧ c.data.regs u5 = 1)
      (fun c => P2 c ∧ c.data.regs xD = partH4 m0 root ∧ c.data.regs u5 = 1) B := by
    dsimp only [partUnpackOpk] at hbOpk
    obtain ⟨hb01, hbPost⟩ := blockAt_split_wp 13 hbOpk (by simp [partUnpackOpkPre_length, partOpkSome_length, partOpkNone_length])
    obtain ⟨hbPre, hbIte⟩ := blockAt_split_wp 4 hb01 partUnpackOpkPre_length
    obtain ⟨hbSome, hbNone⟩ := blockAt_iteCode_len_parts 5 hbIte partOpkSome_length
    have hPre : PostTouched (spec := spec) w M p (o + 62) 4
        (fun c => P2 c ∧ c.data.regs xD = partH3 m0 root ∧ c.data.regs u5 = 1)
        (fun c => P2 c ∧ c.data.regs xD = partH4 m0 root ∧ c.data.regs u5 = 1 ∧ c.data.regs u4 = partPOpk m0 root ∧ c.data.regs u2 = 0) B :=
      pt_simple partUnpackOpkPre hbPre rfl
        (fun _ _ ⟨_, hxD, hu5⟩ _ => by
          have hh3 := hL.h3_le
          simp +decide only [partUnpackOpkPre, InstrsTouchedBelow, InstrTouchedBelow, exec,
            RAMBinOp.eval, set_regs, Function.update_apply, ite_true, ite_false, hxD, hu5, true_and, and_true]; omega)
        (fun c _ ⟨⟨⟨hH, hlo⟩, h15, h18⟩, hxD, hu5⟩ _ => by
          have hh3 := hL.h3_le
          have hm_opt : c.data.mem (partH3 m0 root) = partPOpk m0 root := hlo _ (by omega)
          have hm_h4 : c.data.mem (partH3 m0 root + 1) = partH4 m0 root := hlo _ (by omega)
          simp +decide only [P2, Lo, partUnpackOpkPre, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
            Function.update_apply, ite_true, ite_false]
          rw [hH, hxD, hu5, hm_opt, hm_h4]; exact ⟨⟨⟨rfl, hlo⟩, h15, h18⟩, rfl, rfl, rfl, trivial⟩)
    have hMid : PostTouched (spec := spec) w M p (o + 62 + 4) 9
        (fun c => P2 c ∧ c.data.regs xD = partH4 m0 root ∧ c.data.regs u5 = 1 ∧ c.data.regs u4 = partPOpk m0 root ∧ c.data.regs u2 = 0)
        (fun c => P2 c ∧ c.data.regs xD = partH4 m0 root ∧ c.data.regs u5 = 1) B :=
      pt_ite 5 2 (.eq u4 u2) partOpkSome partOpkNone hbIte rfl rfl (fun _ _ h => h)
        (pt_simple partOpkSome hbSome rfl
          (Pre := fun c => P2 c ∧ c.data.regs xD = partH4 m0 root ∧ c.data.regs u5 = 1 ∧ c.data.regs u4 = partPOpk m0 root ∧ partPOpk m0 root ≠ 0)
          (fun c _ ⟨⟨⟨_, hlo⟩, _⟩, _, hu5, hu4, hne⟩ _ => by
            cases ho : opkId? with
            | none => exact absurd (hL.opk_none ho) hne
            | some u =>
              obtain ⟨_, hp_le, hpu_le, _⟩ := hL.opk_some u ho
              have hm_opt : c.data.mem (partPOpk m0 root) = m0 (partPOpk m0 root) := hlo _ (by omega)
              simp +decide only [partOpkSome, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
                set_regs, set_mem, Function.update_apply, ite_true, ite_false, hu5, hu4, hm_opt, true_and, and_true]; omega)
          (fun c _ ⟨hP2, hxD, hu5, _, _⟩ _ => by
            have hpr := execs_preserves (fun i => decide (i = regHp ∨ i = xD ∨ i = u5)) partOpkSome c rfl
            have hm := execs_noStore partOpkSome c rfl
            exact ⟨⟨⟨(hpr regHp (by decide)).trans hP2.1.1, hm ▸ hP2.1.2⟩, hm ▸ hP2.2.1, hm ▸ hP2.2.2⟩,
              (hpr xD (by decide)).trans hxD, (hpr u5 (by decide)).trans hu5⟩))
        (pt_noMem (Pre := fun c => P2 c ∧ c.data.regs xD = partH4 m0 root ∧ c.data.regs u5 = 1)
          partOpkNone hbNone rfl fun c _ ⟨hP2, hxD, hu5⟩ _ => by
          have hpr := execs_preserves (fun i => decide (i = regHp ∨ i = xD ∨ i = u5)) partOpkNone c rfl
          have hm := execs_noStore partOpkNone c rfl
          exact ⟨⟨⟨(hpr regHp (by decide)).trans hP2.1.1, hm ▸ hP2.1.2⟩, hm ▸ hP2.2.1, hm ▸ hP2.2.2⟩,
            (hpr xD (by decide)).trans hxD, (hpr u5 (by decide)).trans hu5⟩)
        (fun _ _ ⟨a, b, c, d, e⟩ hq => ⟨a, b, c, d, by simp [condHolds, d, e] at hq; exact hq⟩)
        (fun _ _ ⟨a, b, c, _, _⟩ _ => ⟨a, b, c⟩)
    have hPost := pt_simple (spec := spec) (w := w) (M := M) (B := B) partUnpackOpkPost
      (by simpa only [Nat.add_assoc] using hbPost) rfl
      (Pre := fun c => P2 c ∧ c.data.regs xD = partH4 m0 root ∧ c.data.regs u5 = 1)
      (Post := fun c => P2 c ∧ c.data.regs xD = partH4 m0 root ∧ c.data.regs u5 = 1)
      (fun _ _ ⟨⟨⟨hH, _⟩, _⟩, _, hu5⟩ _ => by
        simp +decide only [partUnpackOpkPost, InstrsTouchedBelow, InstrTouchedBelow, exec,
          RAMBinOp.eval, set_regs, Function.update_apply, ite_true, ite_false, hH, hu5, true_and, and_true]; omega)
      (fun c _ ⟨hP2, hxD, hu5⟩ _ => by
        have hpr := execs_preserves (fun i => decide (i = regHp ∨ i = xD ∨ i = u5)) partUnpackOpkPost c rfl
        have hm := execs_noStore partUnpackOpkPost c rfl
        exact ⟨⟨⟨(hpr regHp (by decide)).trans hP2.1.1, hm ▸ hP2.1.2⟩, hm ▸ hP2.2.1, hm ▸ hP2.2.2⟩,
          (hpr xD (by decide)).trans hxD, (hpr u5 (by decide)).trans hu5⟩)
    exact pt_seqLen (pt_seq hPre hMid) hPost (hl := rfl)
  have sKem : PostTouched (spec := spec) w M p (o + 82) 22
      (fun c => P2 c ∧ c.data.regs xD = partH4 m0 root ∧ c.data.regs u5 = 1)
      (fun c => P2 c ∧ c.data.regs xE = partPKem m0 root) B :=
    pt_simple partUnpackKem hbKem rfl
      (fun c _ ⟨⟨⟨hH, hlo⟩, _⟩, hxD, hu5⟩ _ => by
        have hh4 := hL.h4_le; have hppq := hL.ppq_le
        have hm_h4 : c.data.mem (partH4 m0 root) = partPPq m0 root := hlo _ (by omega)
        simp +decide only [partUnpackKem, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
          set_regs, set_mem, Function.update_apply, ite_true, ite_false, hH, hxD, hu5, hm_h4, true_and, and_true]
        and_intros <;> omega)
      (fun c _ ⟨⟨⟨hH, hlo⟩, h15, h18⟩, hxD, hu5⟩ _ => by
        have hh4 := hL.h4_le; have hm_kem : c.data.mem (partH4 m0 root + 1) = partPKem m0 root := hlo _ (by omega)
        simp +decide only [P2, Lo, partUnpackKem, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
          Function.update_apply, ite_true, ite_false]
        rw [hH, hxD, hu5, hm_kem, show hp + 20 + 1 = hp + 21 by omega, show hp + 21 + 1 = hp + 22 by omega]
        exact ⟨⟨⟨rfl, fun a ha => by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact hlo a ha⟩,
          by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact h15,
          by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact h18⟩, rfl⟩)
  have sLen : PostTouched (spec := spec) w M p (o + 104) 26
      (fun c => P2 c ∧ c.data.regs xE = partPKem m0 root) (fun _ => True) B :=
    pt_simple partLenAndInit hbLen rfl
      (fun _ _ ⟨⟨⟨hH, _⟩, h15, h18⟩, hxE⟩ _ => by
        have hpik := hL.pik_le; have hpek := hL.pek_le; have hpkem := hL.pkem_le
        simp +decide only [partLenAndInit, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
          set_regs, set_mem, Function.update_apply, ite_true, ite_false, hH, h15,
          show hp + 15 + 3 = hp + 18 by omega, h18, hxE, true_and, and_true]; and_intros <;> omega)
      (fun _ _ _ _ => trivial)
  exact (pt_seqLen (pt_seq (pt_seq (pt_seq (pt_seq sA sIk) sSpk) sOpk) sKem) sLen).toBlockExitsTouched.toBlockTouched

/-- Pure `PostTouched` for `cmpOuterLoop` via two nested `pt_while` loops (zero `DetB`). -/
private theorem cmpOuterLoop_pt {oO hbase fp hp x ikPos bkPos kyberPos pIk pEk pKem B : Nat}
    {bs : List (BitVec 8)} {ikAPk ekAPk kemCt : List UInt8} {m0 : Nat → Nat} {sf : PkSt}
    (hb : BlockAt p oO (cmpOuterLoop oO)) (hw0 : 0 < w)
    (hBlobBs : BlobAt w m0 hbase hp x (BitCodec.encode bs))
    (hs3 : sf.slots 3 = 9 * ikPos) (hik_le : ikPos + 32 ≤ bs.length)
    (hs2 : sf.slots 2 = 9 * bkPos) (hbk_le : bkPos + 32 ≤ bs.length)
    (hs9 : sf.slots 9 = 9 * kyberPos) (hct_le : kyberPos + 1568 ≤ bs.length)
    (hIk : m0 pIk = 9 * ikAPk.length + 1 ∧ BlobAt w m0 hbase hp pIk (BitCodec.encode (ofU8 ikAPk)))
    (hEk : m0 pEk = 9 * ekAPk.length + 1 ∧ BlobAt w m0 hbase hp pEk (BitCodec.encode (ofU8 ekAPk)))
    (hKem : m0 pKem = 9 * kemCt.length + 1 ∧ BlobAt w m0 hbase hp pKem (BitCodec.encode (ofU8 kemCt)))
    (hB : hp + 23 ≤ B) :
    PostTouched (spec := spec) w M p oO 96
      (fun c => PartTInv w fp hp m0 sf c ∧ PartDescTable hp x pIk pEk pKem sf c.data.mem ∧
        c.data.mem (hp + 13) = 0 ∧ c.data.regs u1 = 0 ∧ c.data.regs u2 = 9)
      (fun c => PartTInv w fp hp m0 sf c ∧ PartDescTable hp x pIk pEk pKem sf c.data.mem) B := by
  obtain ⟨_, _, hxh⟩ := blob_facts hw0 hBlobBs
  obtain ⟨_, _, hik_end⟩ := blob_facts hw0 hIk.2; obtain ⟨_, _, hek_end⟩ := blob_facts hw0 hEk.2
  obtain ⟨_, _, hkem_end⟩ := blob_facts hw0 hKem.2
  simp only [ofU8, List.length_map] at hik_end hek_end hkem_end
  have hz_bs := Nat.zero_le (9 * bs.length / w); have hz_ik := Nat.zero_le (9 * ikAPk.length / w)
  have hz_ek := Nat.zero_le (9 * ekAPk.length / w); have hz_kem := Nat.zero_le (9 * kemCt.length / w)
  let OuterInv (c : RAMCfg numRegs) : Prop :=
    PartTInv w fp hp m0 sf c ∧ PartDescTable hp x pIk pEk pKem sf c.data.mem ∧
    (c.data.regs u1 = 0 ∨ c.data.regs u1 = 3 ∨ c.data.regs u1 = 6 ∨ c.data.regs u1 = 9) ∧
    c.data.mem (hp + 13) = c.data.regs u1 ∧ c.data.regs u2 = 9
  let InnerInv (cur : Nat) (c : RAMCfg numRegs) : Prop :=
    PartTInv w fp hp m0 sf c ∧ PartDescTable hp x pIk pEk pKem sf c.data.mem ∧
    c.data.mem (hp + 13) = cur ∧ c.data.regs xA = x + 1 ∧
    c.data.regs xS ≤ c.data.regs xE ∧ c.data.regs xE ≤ 9 * bs.length ∧
    (c.data.regs xE - c.data.regs xS) % 9 = 0 ∧
    ∃ pXs xsLen, c.data.regs xD = pXs + 1 ∧ c.data.regs xF = 9 * xsLen ∧ pXs + 1 + 9 * xsLen / w + 1 ≤ hp
  obtain ⟨hOBr, hbOBody, hOJmp⟩ := blockAt_while_parts (body := cmpOuterBody (oO + 1)) hb
  dsimp only [cmpOuterBody] at hbOBody
  obtain ⟨hbPL, hbOStep⟩ := blockAt_split_wp 87 hbOBody (by simp [cmpOuterPre_length, cmpLoop_length])
  obtain ⟨hbOPre, hbILoop⟩ := blockAt_split_wp 17 hbPL cmpOuterPre_length
  obtain ⟨hIBr, hbIBody, hIJmp⟩ := blockAt_while_parts (body := cmpBody (oO + 19)) hbILoop
  dsimp only [cmpBody] at hbIBody
  obtain ⟨h, hbTl⟩ := blockAt_split_wp 56 hbIBody (by simp [rdCode_length, cmpSaveU3_length, cmpReadHdr_length])
  obtain ⟨h, hbIIte⟩ := blockAt_split_wp 22 h (by simp [rdCode_length, cmpSaveU3_length])
  obtain ⟨hbRd1, hbSv⟩ := blockAt_split_wp 19 h rdCode_length
  obtain ⟨hbC1, hbRH⟩ := blockAt_iteCode_len_parts 1 hbIIte rfl
  have sBody : PostTouched (spec := spec) w M p (oO + 1) 94
      (fun c => OuterInv c ∧ condHolds c (.eq u1 u2) = false) OuterInv B := by
    intro T c c' hpc ⟨⟨hPT, hDesc, hCur4, hm13, hu2⟩, hcnd⟩ hc'
    let cur := c.data.regs u1
    have hCur3 : cur = 0 ∨ cur = 3 ∨ cur = 6 := by simp [condHolds, hu2] at hcnd; rcases hCur4 with h | h | h | h <;> omega
    have sPre : PostTouched (spec := spec) w M p (oO + 1) 17
        (fun c0 => OuterInv c0 ∧ c0.data.regs u1 = cur) (InnerInv cur) B :=
      pt_simple cmpOuterPre hbOPre rfl
        (fun c0 _ ⟨⟨⟨_, hH, _, _, _⟩, hd, _, _, _⟩, hu1⟩ _ => by
          have hpXs : c0.data.mem (hp + 14 + cur + 1) < hp := by
            rcases hCur3 with h | h | h <;> rw [h]
            · rw [show hp + 14 + 0 + 1 = hp + 15 by omega, hd.2.2.1]; omega
            · rw [show hp + 14 + 3 + 1 = hp + 18 by omega, hd.2.2.2.2.2.1]; omega
            · rw [show hp + 14 + 6 + 1 = hp + 21 by omega, hd.2.2.2.2.2.2.2.2.1]; omega
          simp +decide only [cmpOuterPre, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
            set_regs, set_mem, Function.update_apply, ite_true, ite_false, hH, hu1,
            show hp + 14 + cur + 1 + 1 = hp + 14 + cur + 2 by omega, true_and, and_true]; and_intros <;> omega)
        (fun c0 _ ⟨⟨⟨hF, hH, hW, hlo, hsl⟩, hd, _, hm13', _⟩, hu1⟩ _ => by
          have h142 : hp + 14 + cur + 1 + 1 = hp + 14 + cur + 2 := by omega
          simp +decide only [InnerInv, PartTInv, cmpOuterPre, execs_cons, execs_nil,
            exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true, ite_false]
          rw [hF, hH, hW, hu1, h142]; refine ⟨⟨rfl, rfl, rfl, hlo, hsl⟩, hd, hm13'.trans hu1, hd.1, ?_⟩
          rcases hCur3 with h | h | h <;> rw [h]
          · rw [show hp + 14 + 0 = hp + 14 by omega, show hp + 14 + 0 + 1 = hp + 15 by omega,
              show hp + 14 + 0 + 2 = hp + 16 by omega, hd.2.1, hs3, hd.2.2.1, hd.2.2.2.1, hlo pIk (by omega), hIk.1]
            exact ⟨by omega, by omega, by omega, pIk, ikAPk.length, rfl, by omega, hik_end⟩
          · rw [show hp + 14 + 3 = hp + 17 by omega, show hp + 14 + 3 + 1 = hp + 18 by omega,
              show hp + 14 + 3 + 2 = hp + 19 by omega, hd.2.2.2.2.1, hs2, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1, hlo pEk (by omega), hEk.1]
            exact ⟨by omega, by omega, by omega, pEk, ekAPk.length, rfl, by omega, hek_end⟩
          · rw [show hp + 14 + 6 = hp + 20 by omega, show hp + 14 + 6 + 1 = hp + 21 by omega,
              show hp + 14 + 6 + 2 = hp + 22 by omega, hd.2.2.2.2.2.2.2.1, hs9, hd.2.2.2.2.2.2.2.2.1,
              hd.2.2.2.2.2.2.2.2.2, hlo pKem (by omega), hKem.1]
            exact ⟨by omega, by omega, by omega, pKem, kemCt.length, rfl, by omega, hkem_end⟩)
    have sIBody : PostTouched (spec := spec) w M p (oO + 19) 68
        (fun c1 => InnerInv cur c1 ∧ condHolds c1 (.eq xS xE) = false) (InnerInv cur) B := by
      have sRd1 : PostTouched (spec := spec) w M p (oO + 19) 19
          (fun c1 => InnerInv cur c1 ∧ condHolds c1 (.eq xS xE) = false)
          (fun c1 => InnerInv cur c1 ∧ c1.data.regs xS + 9 ≤ c1.data.regs xE) B :=
        pt_simple rdCode hbRd1 rfl
          (fun c1 _ ⟨⟨⟨_, _, hW, _⟩, _, _, hA, hSE, hEm, hMod, _⟩, hcnd1⟩ _ => by
            have hlt : c1.data.regs xS < c1.data.regs xE := by simp [condHolds] at hcnd1; omega
            have := Nat.div_le_div_right (c := w) (show c1.data.regs xS ≤ 9 * bs.length by omega)
            exact rdCode_instrsTouchedBelow hW hA rfl (by omega))
          (fun c1 _ ⟨⟨⟨hF, hH, hW, hlo, hsl⟩, hd, h13, hA, hSE, hEm, hMod, pXs, xsLen, hD, hxF, hXsEnd⟩, hcnd1⟩ _ => by
            have hlt : c1.data.regs xS < c1.data.regs xE := by simp [condHolds] at hcnd1; omega
            have h1 : ∀ r : Fin numRegs, r.val < 11 → (execs rdCode c1).data.regs r = c1.data.regs r := fun _ hr => execs_rdCode_reg hr
            have hm1 := execs_rdCode_mem c1
            exact ⟨⟨⟨(h1 regFp (by decide)).trans hF, (h1 regHp (by decide)).trans hH, (h1 xW (by decide)).trans hW,
              hm1 ▸ hlo, hm1 ▸ hsl⟩, hm1 ▸ hd, (congrFun hm1 (hp + 13)).trans h13, (h1 xA (by decide)).trans hA,
              by rw [h1 xS (by decide), h1 xE (by decide)]; exact hSE, (h1 xE (by decide)).trans_le hEm,
              by rw [h1 xS (by decide), h1 xE (by decide)]; exact hMod,
              pXs, xsLen, (h1 xD (by decide)).trans hD, (h1 xF (by decide)).trans hxF, hXsEnd⟩,
              by rw [h1 xS (by decide), h1 xE (by decide)]; omega⟩)
      have sSv : PostTouched (spec := spec) w M p (oO + 38) 3
          (fun c1 => InnerInv cur c1 ∧ c1.data.regs xS + 9 ≤ c1.data.regs xE)
          (fun c1 => InnerInv cur c1 ∧ c1.data.regs xS + 9 ≤ c1.data.regs xE) B :=
        pt_simple cmpSaveU3 hbSv rfl
          (fun _ _ ⟨⟨⟨_, hH, _⟩, _⟩, _⟩ _ => by
            simp +decide only [cmpSaveU3, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
              set_regs, Function.update_apply, ite_true, ite_false, hH, true_and, and_true]; omega)
          (fun c1 _ ⟨⟨hT, hD, h13, hA, hSE, hEm, hMod, pXs, xsLen, hxD, hxF, hXsEnd⟩, hS9⟩ _ => by
            have ⟨hT', hD'⟩ := partMem_upd (c := c1) (c' := execs cmpSaveU3 c1)
              (by simp +decide [cmpSaveU3, execs_cons, execs_nil, exec, set_regs, hT.1, hT.2.1, hT.2.2.1]) hT hD
              fun a ha => by
                simp +decide only [cmpSaveU3, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
                  Function.update_apply, ite_true, ite_false, hT.2.1]
                exact ite_eq_right (by rcases ha with h | ⟨h1, h2⟩ <;> omega)
            have h13' : (execs cmpSaveU3 c1).data.mem (hp + 13) = cur := by
              simp +decide only [cmpSaveU3, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
                Function.update_apply, ite_true, ite_false, hT.2.1]; rw [ite_eq_right (by omega)]; exact h13
            have hpr := execs_preserves (fun i => decide (i = xA ∨ i = xS ∨ i = xE ∨ i = xD ∨ i = xF)) cmpSaveU3 c1 rfl
            exact ⟨⟨hT', hD', h13', (hpr xA (by decide)).trans hA, by rw [hpr xS (by decide), hpr xE (by decide)]; exact hSE,
              (hpr xE (by decide)).trans_le hEm, by rw [hpr xS (by decide), hpr xE (by decide)]; exact hMod,
              pXs, xsLen, (hpr xD (by decide)).trans hxD, (hpr xF (by decide)).trans hxF, hXsEnd⟩,
              by rw [hpr xS (by decide), hpr xE (by decide)]; exact hS9⟩)
      have sRH : PostTouched (spec := spec) w M p (oO + 41 + 1 + 2) 31
          (fun c1 => InnerInv cur c1 ∧ c1.data.regs xS + 9 ≤ c1.data.regs xE ∧ c1.data.regs xP < c1.data.regs xF)
          (fun c1 => InnerInv cur c1 ∧ c1.data.regs xS + 9 ≤ c1.data.regs xE) B :=
        pt_simple cmpReadHdr hbRH rfl
          (fun c1 _ ⟨⟨⟨_, _, hW, _⟩, _, _, _, _, _, _, pXs, xsLen, hD, hxF, hXsEnd⟩, _, hPF⟩ _ => by
            have hz_xs := Nat.zero_le (9 * xsLen / w)
            have := Nat.div_le_div_right (c := w) (show c1.data.regs xP ≤ 9 * xsLen by omega)
            unfold cmpReadHdr; rw [instrsTouchedBelow_append, instrsTouchedBelow_append]
            refine ⟨⟨by simp +decide [cmpSwap, InstrsTouchedBelow, InstrTouchedBelow], ?_⟩,
              by simp +decide [cmpSwap, InstrsTouchedBelow, InstrTouchedBelow]⟩
            exact rdCode_instrsTouchedBelow (w := w) (a := pXs + 1) (S := c1.data.regs xP)
              (by simp +decide [cmpSwap, execs_cons, execs_nil, exec, set_regs, hW])
              (by simp +decide [cmpSwap, execs_cons, execs_nil, exec, set_regs, hD])
              (by simp +decide [cmpSwap, execs_cons, execs_nil, exec, set_regs]) (by omega))
          (fun c1 _ ⟨⟨⟨hF, hH, hW, hlo, hsl⟩, hd, h13, hA, hSE, hEm, hMod, pXs, xsLen, hD, hxF, hXsEnd⟩, hS9, _⟩ _ => by
            unfold cmpReadHdr; rw [execs_append, execs_append]
            set c2 := execs cmpSwap c1; set c3 := execs rdCode c2
            have hm3 : c3.data.mem = c1.data.mem := by rw [execs_rdCode_mem c2]; exact execs_noStore cmpSwap c1 rfl
            have h3 : ∀ r : Fin numRegs, r.val < 11 → c3.data.regs r = c2.data.regs r := fun _ hr => execs_rdCode_reg hr
            simp +decide only [InnerInv, PartTInv, cmpSwap, execs_cons, execs_nil, exec, set_regs, set_mem,
              Function.update_apply, ite_true, ite_false]
            rw [h3 regFp (by decide), h3 regHp (by decide), h3 xW (by decide), h3 xA (by decide),
              h3 xE (by decide), h3 xD (by decide), h3 xP (by decide), h3 xF (by decide), hm3]
            simp +decide only [c2, cmpSwap, execs_cons, execs_nil, exec, set_regs, Function.update_apply, ite_true, ite_false]
            rw [hF, hH, hW, hA, hD, hxF]
            exact ⟨⟨⟨rfl, rfl, rfl, hlo, hsl⟩, hd, h13, rfl, hSE, hEm, hMod, pXs, xsLen, rfl, rfl, hXsEnd⟩, hS9⟩)
      have sC1 : PostTouched (spec := spec) w M p (oO + 41 + 1) 1
          (fun c1 => InnerInv cur c1 ∧ c1.data.regs xS + 9 ≤ c1.data.regs xE)
          (fun c1 => InnerInv cur c1 ∧ c1.data.regs xS + 9 ≤ c1.data.regs xE) B :=
        pt_noMem [.const u3 1] hbC1 rfl fun _ _ ⟨⟨⟨hF, hH, hW, hlo, hsl⟩, hd, h13, hA, hSE, hEm, hMod, pXs, xsLen, hD, hxF, hXsEnd⟩, hS9⟩ _ => by
          simp +decide only [InnerInv, PartTInv, PartDescTable, execs_cons, execs_nil, exec, set_regs, set_mem, Function.update_apply, ite_false]
          exact ⟨⟨⟨hF, hH, hW, hlo, hsl⟩, hd, h13, hA, hSE, hEm, hMod, pXs, xsLen, hD, hxF, hXsEnd⟩, hS9⟩
      have sTl : PostTouched (spec := spec) w M p (oO + 75) 12
          (fun c1 => InnerInv cur c1 ∧ c1.data.regs xS + 9 ≤ c1.data.regs xE) (InnerInv cur) B :=
        pt_simple cmpTail hbTl rfl
          (fun _ _ ⟨⟨⟨_, hH, _⟩, _⟩, _⟩ _ => by
            simp +decide only [cmpTail, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
              set_regs, set_mem, Function.update_apply, ite_true, ite_false, hH, true_and, and_true]
            exact ⟨by omega, by omega, by omega⟩)
          (fun c1 _ ⟨⟨hT, hD, h13, hA, _, hEm, hMod, pXs, xsLen, hxD, hxF, hXsEnd⟩, hS9⟩ _ => by
            have ⟨hT', hD'⟩ := partMem_upd (c := c1) (c' := execs cmpTail c1)
              (by simp +decide [cmpTail, execs_cons, execs_nil, exec, set_regs, hT.1, hT.2.1, hT.2.2.1]) hT hD
              fun a ha => by
                simp +decide only [cmpTail, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
                  Function.update_apply, ite_true, ite_false, hT.2.1]
                exact ite_eq_right (by rcases ha with h | ⟨h1, h2⟩ <;> omega)
            have h13' : (execs cmpTail c1).data.mem (hp + 13) = cur := by
              simp +decide only [cmpTail, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
                Function.update_apply, ite_true, ite_false, hT.2.1]; rw [ite_eq_right (by omega)]; exact h13
            have hpr := execs_preserves (fun i => decide (i = xA ∨ i = xE ∨ i = xD ∨ i = xF)) cmpTail c1 rfl
            have hS' : (execs cmpTail c1).data.regs xS = c1.data.regs xS + 9 := by
              simp +decide [cmpTail, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs]
            exact ⟨hT', hD', h13', (hpr xA (by decide)).trans hA, by rw [hS', hpr xE (by decide)]; exact hS9,
              (hpr xE (by decide)).trans_le hEm, by rw [hS', hpr xE (by decide)]; omega,
              pXs, xsLen, (hpr xD (by decide)).trans hxD, (hpr xF (by decide)).trans hxF, hXsEnd⟩)
      exact pt_seqLen (pt_seq (pt_seq sRd1 sSv)
        (pt_ite 1 31 (.lt xP xF) [.const u3 1] cmpReadHdr hbIIte rfl cmpReadHdr_length (fun _ _ h => h)
          sC1 sRH (fun _ _ h _ => h) (fun _ _ ⟨hI, hS9⟩ hq => ⟨hI, hS9, by simp [condHolds] at hq; exact hq⟩))) sTl
    have sILoop : PostTouched (spec := spec) w M p (oO + 18) 70 (InnerInv cur) (InnerInv cur) B :=
      (pt_mono (pt_while (.eq xS xE) (InnerInv cur) hIBr (by simpa only [cmpBody_length] using hIJmp) (fun _ _ h => h) sIBody)
        (fun _ h => h) (fun _ h => h.1)).len_eq (by simp [cmpBody_length])
    have sStep : PostTouched (spec := spec) w M p (oO + 88) 7 (InnerInv cur) OuterInv B :=
      pt_simple cmpOuterStep hbOStep rfl
        (fun _ _ ⟨⟨_, hH, _⟩, _⟩ _ => by
          simp +decide only [cmpOuterStep, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
            set_regs, set_mem, Function.update_apply, ite_true, ite_false, hH, true_and, and_true]; exact ⟨by omega, by omega⟩)
        (fun c1 _ ⟨hT, hD, h13, _⟩ _ => by
          have ⟨hT', hD'⟩ := partMem_upd (c := c1) (c' := execs cmpOuterStep c1)
            (by simp +decide [cmpOuterStep, execs_cons, execs_nil, exec, set_regs, hT.1, hT.2.1, hT.2.2.1]) hT hD
            fun a ha => by
              simp +decide only [cmpOuterStep, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
                Function.update_apply, ite_true, ite_false, hT.2.1]
              exact ite_eq_right (by rcases ha with h | ⟨h1, h2⟩ <;> omega)
          refine ⟨hT', hD', ?_⟩
          simp +decide only [cmpOuterStep, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
            Function.update_apply, ite_true, ite_false]
          rw [hT.2.1, h13]; exact ⟨by rcases hCur3 with h | h | h <;> omega, by simp, trivial⟩)
    exact (pt_seqLen (pt_seq sPre sILoop) sStep) T c c' hpc ⟨⟨hPT, hDesc, hCur4, hm13, hu2⟩, rfl⟩ hc'
  exact pt_mono (pt_while (.eq u1 u2) OuterInv hOBr (by simpa only [cmpOuterBody_length] using hOJmp) (fun _ _ h => h) sBody)
    (fun _ ⟨a, b, c, d, e⟩ => ⟨a, b, Or.inl d, by rw [c, d], e⟩) (fun _ ⟨⟨a, b, _⟩, _⟩ => ⟨a, b⟩)

theorem partneredInnerFin_exitsTouched
    (inp : ((atomicPureOps 0 Unit).dom .partneredInnerBytes).denote)
    (hbase dst room oF : Nat) (hroom : 2 ≤ room) (hw : 64 ≤ w)
    (hblk : BlockAt p oF (partneredInnerFin w dst oF)) :
    BlockExitsTouched (spec := spec) w M p oF 505
      (fun c =>
        (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧
          hbase ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + partX inp.2.2.2.length)) ∧
        PartDomLayout w hbase (c.data.regs regHp)
          (c.data.mem (c.data.regs regFp + (dst + 1))) c.data.mem
          inp.1 inp.2.1 inp.2.2.1.1 inp.2.2.1.2.1 inp.2.2.1.2.2.1 inp.2.2.1.2.2.2.1
          inp.2.2.1.2.2.2.2.1 inp.2.2.1.2.2.2.2.2 inp.2.2.2)
      (fun c => c.data.regs regHp + partX inp.2.2.2.length) := by
  obtain ⟨bobAcc, regIdA, ⟨ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt⟩, bs⟩ := inp
  intro T c0 c' hpc0 ⟨⟨hdr_rm, hb0_pos, hbh, hfit⟩, hL⟩ hc'
  let q0 := c0.queries; let fp := c0.data.regs regFp; let hp := c0.data.regs regHp
  let m0 := c0.data.mem; let root := m0 (fp + (dst + 1)); let x := partXC m0 root
  let B := hp + partX bs.length
  have hB_ge : hp + (40 * bs.length + 120000) ≤ B := by dsimp [B, partX]; omega
  dsimp only at hL hfit
  change PartDomLayout w hbase hp root m0 bobAcc regIdA ikAPk ekAPk spkId opkId? pqspkId kemCt bs at hL
  have hw0 : 0 < w := by omega
  obtain ⟨_, -, hxh⟩ := blob_facts hw0 hL.blob_bs
  have hz_src := Nat.zero_le (9 * bs.length / w); have hd_le := Nat.div_le_self (9 * bs.length) w
  dsimp only [partneredInnerFin] at hblk
  obtain ⟨hb02, hbOut⟩ := blockAt_split_wp 441 hblk (by simp [partLdX, pkParse_length, partSel_length])
  obtain ⟨hb01, hbSel⟩ := blockAt_split_wp 182 hb02 (by simp [partLdX, pkParse_length])
  obtain ⟨hbLd, hbPk⟩ := blockAt_split_wp 11 hb01 rfl
  have sLd : PostTouched (spec := spec) w M p oF 11 (fun c => c = c0)
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xA = x ∧ c.data.mem = m0) B :=
    pt_simple (partLdX dst) hbLd rfl
      (fun c _ hc _ => by
        subst hc; have hr0 := hL.root_le; have hr1 := hL.p1_le; have hr2 := hL.p2_le
        have hfd1 : c.data.regs regFp + dst + 1 = c.data.regs regFp + (dst + 1) := by omega
        simp +decide only [partLdX, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
          set_regs, set_mem, Function.update_apply, ite_true, ite_false, hfd1, true_and, and_true]
        dsimp [fp, m0, root, partP1, partP2] at *; and_intros <;> omega)
      (fun c _ hc _ => by
        subst hc; have hfd1 : c.data.regs regFp + dst + 1 = c.data.regs regFp + (dst + 1) := by omega
        simp +decide only [partLdX, execs_cons, execs_nil, exec, RAMBinOp.eval,
          set_regs, set_mem, Function.update_apply, ite_true, ite_false, hfd1]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
  obtain ⟨_, dPk⟩ := pkParse_det (spec := spec) (M := M) (oF + 11) hbPk hbase fp hp x q0 bs m0 hw
    hL.blob_bs (fits_mono hfit (by dsimp [partX]; omega)) hL.fit_bs
  have sPk := pt_of_det_bt dPk (pkParse_blockTouched (oF + 11) hbPk hbase fp hp x q0 B bs m0 hw hL.blob_bs (by omega))
  let sf := runFrom (43 + bs.length / 128) bs.length bs (PkSt.init m0 hp)
  have sSel : PostTouched (spec := spec) w M p (oF + 182) 259 (PkRealizes w fp hp x bs.length m0 q0 sf)
      (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xW = w ∧ c.data.regs xA = x + 1 ∧
        (c.data.regs u3 = 0 → c.data.regs xS ≤ c.data.regs xE ∧ c.data.regs xE ≤ 9 * bs.length ∧ (c.data.regs xE - c.data.regs xS) % 9 = 0)) B := by
    dsimp only [partSel] at hbSel
    obtain ⟨hbC, hbSI⟩ := blockAt_split_wp 1 hbSel rfl
    obtain ⟨hbNP, hbPK⟩ := blockAt_iteCode_len_parts 15 hbSI (partNonPrekey_length dst)
    have hNP : PostTouched (spec := spec) w M p (oF + 183 + 1) 15 (PkRealizes w fp hp x bs.length m0 q0 sf)
        (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xW = w ∧ c.data.regs xA = x + 1 ∧
          (c.data.regs u3 = 0 → c.data.regs xS ≤ c.data.regs xE ∧ c.data.regs xE ≤ 9 * bs.length ∧ (c.data.regs xE - c.data.regs xS) % 9 = 0)) B :=
      pt_simple (partNonPrekey dst) hbNP rfl
        (fun c _ ⟨⟨_, hF, _, _, _, _, hA, _, _, _, _, _, hlo, _⟩, _⟩ _ => by
          have hr0 := hL.root_le; have hfd1 : fp + dst + 1 = fp + (dst + 1) := by omega
          have hm_rt : c.data.mem (fp + (dst + 1)) = root := by rw [hlo _ (by omega)]
          simp +decide only [partNonPrekey, wireInnerWhisperChk, partWhisperBob, List.cons_append, List.nil_append,
            InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem,
            Function.update_apply, ite_true, ite_false, hF, hA, hfd1, hm_rt, true_and, and_true]; exact ⟨by omega, by omega, by omega⟩)
        (fun _ _ ⟨⟨_, hF, hH, hW, _, _, hA, hE, _⟩, _⟩ _ => by
          simp +decide only [partNonPrekey, wireInnerWhisperChk, partWhisperBob, List.cons_append, List.nil_append,
            execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, Function.update_apply, ite_true, ite_false]
          rw [hF, hH, hW, hA, hE]; exact ⟨rfl, rfl, rfl, rfl, fun _ => ⟨by omega, le_rfl, by omega⟩⟩)
    have hPK : PostTouched (spec := spec) w M p (oF + 183 + 15 + 2) 241
        (fun c => PkRealizes w fp hp x bs.length m0 q0 sf c ∧ sf.core.st = 22)
        (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xW = w ∧ c.data.regs xA = x + 1 ∧
          (c.data.regs u3 = 0 → c.data.regs xS ≤ c.data.regs xE ∧ c.data.regs xE ≤ 9 * bs.length ∧ (c.data.regs xE - c.data.regs xS) % 9 = 0)) B := by
      intro T c c' hpc ⟨hR, hst22⟩ hc'
      obtain ⟨m, _, hslots⟩ := pk_st22_decode hst22
      obtain ⟨bkPos, hs2, hbk_le, _⟩ := hslots.2.2.1; obtain ⟨ikPos, hs3, hik_le, _⟩ := hslots.2.2.2.1
      obtain ⟨inPos, hs4, hin_le, _⟩ := hslots.2.2.2.2.1; have hs5 := hslots.2.2.2.2.2.1
      obtain ⟨kyPos, hs9, hct_eq, _⟩ := hslots.2.2.2.2.2.2.2.2.2.1
      let oT := oF + 200
      have hbPK' := blockAt_congr_arg oT (partPrekey dst) oT hbPK (by omega) (by omega)
      dsimp only [partPrekey] at hbPK'
      obtain ⟨hbSL, hbFn⟩ := blockAt_split_wp 226 hbPK' (by simp [partScalars_length, cmpOuterLoop_length])
      obtain ⟨hbSc, hbLp⟩ := blockAt_split_wp 130 hbSL (partScalars_length dst oT)
      obtain ⟨_, dSc⟩ := partScalars_det (spec := spec) (M := M) dst oT hbSc hbase fp hp root x bs.length q0
        bobAcc regIdA ikAPk ekAPk spkId opkId? pqspkId kemCt bs m m0 sf hw (by omega)
        (fits_mono hfit (by dsimp [partX]; omega)) rfl hL hslots
      have hScBT : BlockTouched (spec := spec) w M p oT 130 (PkPreEnd w fp hp x bs.length m0 q0 sf) (fun _ => B) :=
        fun T0 c0 c1 ⟨hpc1, hPre⟩ hc1 =>
          partScalars_bt (B := B) hbSc (by omega) rfl hL (by omega) T0 c0 c1
            ⟨hpc1, hPre.2.1, hPre.2.2.1, hPre.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ hc1
      have sSc : PostTouched (spec := spec) w M p oT 130 (PkPreEnd w fp hp x bs.length m0 q0 sf)
          (fun c1 => PartTInv w fp hp m0 sf c1 ∧ PartDescTable hp x (partPIk m0 root) (partPEk m0 root) (partPKem m0 root) sf c1.data.mem ∧
            c1.data.mem (hp + 13) = 0 ∧ c1.data.regs u1 = 0 ∧ c1.data.regs u2 = 9) B :=
        pt_mono (pt_of_det_bt dSc hScBT) (fun _ h => h)
          (fun _ ⟨hB1, hD, _, h13, hu1, hu2⟩ =>
            ⟨⟨hB1.2.1, hB1.2.2.1, hB1.2.2.2.1, hB1.2.2.2.2.2.2.1, hB1.2.2.2.2.2.2.2⟩, hD, h13, hu1, hu2⟩)
      have sLp := cmpOuterLoop_pt (spec := spec) (w := w) (M := M) (fp := fp) (B := B) (sf := sf)
        (blockAt_congr_arg (oT + 130) cmpOuterLoop (oT + 130) hbLp (by omega) (by omega))
        hw0 hL.blob_bs hs3 hik_le hs2 hbk_le hs9 (le_of_eq hct_eq)
        ⟨hL.pik_hdr, hL.blob_ik⟩ ⟨hL.pek_hdr, hL.blob_ek⟩ ⟨hL.pkem_hdr, hL.blob_kem⟩ (by omega)
      have sFn : PostTouched (spec := spec) w M p (oT + 226) 15
          (fun c1 => PartTInv w fp hp m0 sf c1 ∧ PartDescTable hp x (partPIk m0 root) (partPEk m0 root) (partPKem m0 root) sf c1.data.mem)
          (fun c1 => c1.data.regs regFp = fp ∧ c1.data.regs regHp = hp ∧ c1.data.regs xW = w ∧ c1.data.regs xA = x + 1 ∧
            (c1.data.regs u3 = 0 → c1.data.regs xS ≤ c1.data.regs xE ∧ c1.data.regs xE ≤ 9 * bs.length ∧ (c1.data.regs xE - c1.data.regs xS) % 9 = 0)) B :=
        pt_simple partPrekeyFinish hbFn rfl
          (fun _ _ ⟨⟨_, hH, _⟩, _⟩ _ => by
            simp +decide only [partPrekeyFinish, InstrsTouchedBelow, InstrTouchedBelow, exec,
              RAMBinOp.eval, set_regs, Function.update_apply, ite_true, ite_false, hH, true_and, and_true]
            exact ⟨by omega, by omega, by omega, by omega⟩)
          (fun c1 _ ⟨⟨hF, hH, hW, _, hsl⟩, hd⟩ _ => by
            have hm4 : c1.data.mem (hp + 4) = 9 * inPos := by rw [hsl 4 (by decide), hs4]
            have hm5 : c1.data.mem (hp + 5) = m.inner.length := by rw [hsl 5 (by decide), hs5]
            simp +decide only [partPrekeyFinish, execs_cons, execs_nil, exec, RAMBinOp.eval,
              set_regs, set_mem, Function.update_apply, ite_true, ite_false]
            rw [hF, hH, hW, hd.1, hm4, hm5]; exact ⟨rfl, rfl, rfl, rfl, fun _ => ⟨by omega, by omega, by omega⟩⟩)
      exact (pt_seqLen (pt_seq sSc sLp) sFn) T c c' (by dsimp [oT]; omega) hR.1 hc'
    exact pt_seqLen (pt_constU2_22 hbC) (pt_ite 15 241 (.eq xD u2) (partNonPrekey dst) (partPrekey dst (oF + 200)) hbSI
      (partNonPrekey_length dst) (partPrekey_length dst _) (fun _ _ h => h) hNP hPK (fun _ _ ⟨hR, _⟩ _ => hR)
      (fun _ _ ⟨hR, hu2⟩ hq => ⟨hR, by have hD := hR.1.2.2.2.2.2.2.2.2.1; simp only [condHolds, hD, hu2, decide_eq_true_eq] at hq; exact hq⟩))
  have sOut := wireInnerOut_pt (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (x := x)
    (bsLen := bs.length) (B := B) hbOut (by omega) hxh (by omega)
  have ⟨hpc', _, ht⟩ := (pt_seqLen (pt_seq (pt_seq sLd sPk) sSel) sOut) T c0 c' hpc0 rfl hc'
  exact ⟨hpc', ht⟩

end PartneredInnerBlocks

section PartneredInnerOKT

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

theorem gen_partneredInner_OKT {w B : Nat} {M : RAMMacros} {Γ : List (Ty (atomicSig ℓ Pt))}
    (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.partneredInnerBytes))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B (codePartneredInner w ga la) (la + 505) (opReq ra)
      (fun ρ => Xa ρ + partX (a.eval ρ).2.2.2.length)
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.partneredInnerBytes a) := by
  refine GenOKT.of_genOK (gen_partneredInner ℓ Pt hw a ga la ra Xa hA.toGenOK) ?_
  refine genTouched_un (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.partneredInnerBytes a) a
    (fun _ dst oF => partneredInnerFin w dst oF) 505
    (fun ρ => partX (a.eval ρ).2.2.2.length) hA le_rfl
    (fun _ => by simp only [Expr.cost, Nat.mul_add]; omega) (fun _ h => h.1) ?_
  intro p _ dst room oP hrf hblk ρ hb ι spec _ _ T c c' hpc ⟨hP, _, hR⟩ hc'
  obtain ⟨_, _, hb0, hdr, hbh, hfit, _⟩ := hP
  have hLay := unpack_partnered_dom hw hR
  exact partneredInnerFin_exitsTouched (spec := spec) (a.eval ρ) hb dst room (oP + la)
    hrf hw hblk T c c' hpc ⟨⟨hdr, hb0, hbh, hfit⟩, hLay⟩ hc'

theorem partneredInnerBytesOp_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (partneredInnerBytesOp ℓ Pt w) :=
  fun _ _ a ga la ra Xa hA => gen_partneredInner_OKT ℓ Pt hw a ga la ra Xa hA

theorem atomicPartneredInnerTbl_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicPartneredInnerTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicPartneredInnerTbl, reduceCtorEq, Option.some.injEq] at h
  subst h; exact partneredInnerBytesOp_OKT ℓ Pt w B hw

end PartneredInnerOKT

end Computational.Proofs.WordRAM.Compile.Touched.Inline.PreKeyWire
