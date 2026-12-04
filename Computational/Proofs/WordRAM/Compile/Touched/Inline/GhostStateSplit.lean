/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroMono  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Templates.BytesAndConv  -- proof-setup: allow-public-import

/-!
# Touched-address sidecar for `InlineGhostState` & `InlineGhostStateSplit`

Uses `AutoTouchedMacroMono` (`MonoInv` / `MonoPT`) with parametric bit-copy (`splitRdWrStep_pt`,
`jBitLoop`), bump-allocator (`splitAlloc_mono`), linked-list `snoc` (`listSnoc_mono`), and
stream-invariant (`xS ≤ xP`) combinators so every stage in `ghostStateSplit` and `ghostStateJoin`
is proved value-free and bit-free.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Inline.GhostStateSplit

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits wordsFor)
open _root_.ReductionDsl (Ty Expr AtomicPureOp atomicSig atomicPureOps ghostPartsT GhostStT
  partyToBool ghostSplitEval ghostJoinEval)
open _root_.CryptoGames.LibsignalSession (GhostState)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.RamLib.Run (InR runIn_sub runIn_out mem_support_obind)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt ValFitsW
  cellPtr)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs execs_cons execs_nil execs_append)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF
  u1 u2 u3 u4 u5 rdCode wrCode stepCode bodyCode copyLoop)
open Computational.Proofs.WordRAM.Compile.Templates.ConvLoop (fixCode)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length
  wordsFor_le_self div_le_wordsFor)
open Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop (dfixCode dstepCode dbodyCode)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encodeList_eq_flatMap
  encode_identityKey_len appendSetupCode appendFinCode emitFieldCode
  emitFalseCode emitTrueCode emitZero2Code mask8Code stepS8Code rawBodyCode rawSegLoop
  emitRawBlobCode convBodyCode convSegLoop emitFramedBv256Code emitBytesCode natSetupCode
  nat4StepCode nat1StepCode emitNatCode ghostJoinExtra ghostJoin_len_pos ghostJoin_len_le_extra
  spinePtr navHops navSpineCode navSpineCode_length emitSpineBoolCode emitSpineBlobCode
  remIdSomeCode emitRemIdCode scPubNav scPrivNav scCkNav scIdxNav scSomeCode emitScCode
  emitPqStCode emitEpCode cEpsSetup cEpsLoadCell cEpsDec cEpsBody emitCEpsCode
  ckSavePair ckKeyNav ckIdxNav ckSomeCode ckIteCode mkSetup mkSeedNav mkCtrNav mkDec mkBody mkLoop
  mkSectionCode rcSetup rcHeadNav ckLoadCode rcBody emitRecvChainsCode
  ghostStateJoinFin ghostStateJoinFin_det ghostStateJoinOp atomicGhostStateTbl
  atomicGhostStateTbl_OK)
open Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit (encode_ghostState_eq
  ghostSplitExtra ReadSt addOff30Code loadHp0OffCode storeHp0OffCode splitSetupCode splitSetup_det
  readBitCode readBitToSpineCode readBitToSpine_det readRawBlobCode
  readRawToSpineCode readRawToSlot_det skipTagCheckCode skipBytesBodyCode
  scanBytesCode skipBytesTailCode readSeedKeyCode readBytesPrepCode readBytesPostCode
  readBytesBlobCode natInitPreCode nat4StepPreCode nat1PrepCode
  nat1StepPreCode readNatCode wordsFor_32_le wordsFor_256_le remIdBoxCode
  remIdSomeBuildCode readRemIdStageCode readRemIdStage_det scAllocCode
  scSomeBuildCode readScStageCode readScStage_det readPqStStageCode readPqStStage_det
  readEpStageCode readEpStage_det cEpsAllocHdrCode cEpsSnocCoreCode cEpsSnocCode
  cEpsFinishCode readCEpsStageCode readCEpsStage_det ckAllocCode
  ckSomeBuildCode readCkOptCode mksSnocCoreCode mksSnocCode
  mksFinishCode readMksCode rcWords rcCheckTailCode rcCheckCode rcSnocCoreCode
  rcSnocCode readRcsTake5Code skipMkCtrCode skipMksCode skipRcSrkCode skipRcCkRestCode
  skipRcTailCode readRcsStageCode readRcsStage_det valFitsW_ghostSplitEval rcWords_sum_le_extra
  cEps_words_le_extra wireLinkStepCode splitFinCode ghostStateSplitFin ghostStateSplitOp
  atomicGhostStateSplitTbl atomicGhostStateSplitTbl_OK atomicGhostStateFullTbl)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (InstrTouchedBelow InstrsTouchedBelow
  isSimple isSimpleAll BlockExitsTouched InlineOp.OKT InlineTbl.OKT instrsTouchedBelow_append
  genTouched_un)
open Computational.Proofs.WordRAM.Compile.Touched.Templates.BitCopy (rdCode_instrsTouchedBelow
  wrCode_instrsTouchedBelow)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore (BlockPostTouched
  blockAt_split_wp isNoMemSimple isNoMemSimpleAll isSimpleAll_of_noMemSimpleAll
  noMemSimpleAll_instrsTouchedBelow execs_mem_of_noMemSimpleAll progPreserves execs_preserves
  progNoStore execs_noStore instrNoStore instrPreserves)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroMono (MonoPT MonoInv
  blockAt_rawWhile_parts)

local syntax "esimp" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
local macro_rules
  | `(tactic| esimp [$ls,*]) =>
    `(tactic| simp +decide [execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
      Function.update_apply, ite_true, ite_false, $ls,*])

local syntax "tsimp" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
local macro_rules
  | `(tactic| tsimp [$ls,*]) =>
    `(tactic| simp +decide [InstrsTouchedBelow, InstrTouchedBelow, execs_cons, execs_nil, exec,
      RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true, ite_false, $ls,*])

/-! ## 1. Value-free monotone invariant (`SplitInv` / `SplitCeil`) & combinators -/

section MonoSplit

private def SplitInv (w dst fp hp0 a : Nat) (ptrs : List Nat) (c : RAMCfg numRegs) : Prop :=
  c.data.regs regFp = fp ∧ c.data.regs xW = w ∧ c.data.regs xA = a ∧
  hp0 + 30 ≤ c.data.regs regHp ∧ c.data.mem (fp + dst) = hp0 ∧
  ∀ off ∈ ptrs, off < 30 ∧ hp0 + 30 ≤ c.data.mem (hp0 + off) ∧ c.data.mem (hp0 + off) < c.data.regs regHp

private def SplitCeil (w a : Nat) (c : RAMCfg numRegs) : Nat :=
  max (c.data.regs regHp + 1) (a + c.data.regs xS / w + 2)

private abbrev splitKeepRegs : Fin numRegs → Bool := fun i =>
  decide (i = regFp ∨ i = regHp ∨ i = xW ∨ i = xA ∨ i = xS)

private abbrev splitKeepNoS : Fin numRegs → Bool := fun i =>
  decide (i = regFp ∨ i = regHp ∨ i = xW ∨ i = xA)

private abbrev splitKeepWithF : Fin numRegs → Bool := fun i =>
  decide (i = regFp ∨ i = regHp ∨ i = xW ∨ i = xA ∨ i = xS ∨ i = xF)

private abbrev splitKeepNoSF : Fin numRegs → Bool := fun i =>
  decide (i = regFp ∨ i = regHp ∨ i = xW ∨ i = xA ∨ i = xF)

private theorem splitInv_goto {w dst fp hp0 a : Nat} {ptrs : List Nat} (c : RAMCfg numRegs)
    (pc' : Nat) (h : SplitInv w dst fp hp0 a ptrs c) : SplitInv w dst fp hp0 a ptrs (goto c pc') := h

private theorem splitCeil_mono {w a : Nat} {c c' : RAMCfg numRegs}
    (hH : c.data.regs regHp ≤ c'.data.regs regHp) (hS : c.data.regs xS ≤ c'.data.regs xS) :
    SplitCeil w a c ≤ SplitCeil w a c' := by
  unfold SplitCeil; have := Nat.div_le_div_right (c := w) hS; omega

private theorem splitInv_sub {w dst fp hp0 a : Nat} {p1 p2 : List Nat} {c : RAMCfg numRegs}
    (h : SplitInv w dst fp hp0 a p2 c) (hsub : ∀ x ∈ p1, x ∈ p2) :
    SplitInv w dst fp hp0 a p1 c :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun off hoff => h.2.2.2.2.2 off (hsub off hoff)⟩

private theorem execs_wrCode_mem_lt {c : RAMCfg numRegs} {addr : Nat} (ha : addr < c.data.regs xD) :
    (execs wrCode c).data.mem addr = c.data.mem addr := by
  have _ := Nat.zero_le (c.data.regs xP / c.data.regs xW)
  simp +decide only [wrCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
    Function.update_apply, ite_true, ite_false]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem execs_dfixCode_xS_ge (c : RAMCfg numRegs) :
    c.data.regs xS ≤ (execs dfixCode c).data.regs xS := by
  esimp [dfixCode]

private theorem splitInv_of_keep {w dst fp hp0 a : Nat} {ptrs : List Nat} {c c' : RAMCfg numRegs}
    (h : SplitInv w dst fp hp0 a ptrs c)
    (hFp : c'.data.regs regFp = c.data.regs regFp) (hW : c'.data.regs xW = c.data.regs xW)
    (hA : c'.data.regs xA = c.data.regs xA) (hH : c.data.regs regHp ≤ c'.data.regs regHp)
    (hmF : c'.data.mem (fp + dst) = c.data.mem (fp + dst))
    (hmP : ∀ off ∈ ptrs, c'.data.mem (hp0 + off) = c.data.mem (hp0 + off)) :
    SplitInv w dst fp hp0 a ptrs c' :=
  ⟨hFp.trans h.1, hW.trans h.2.1, hA.trans h.2.2.1, le_trans h.2.2.2.1 hH,
   hmF.trans h.2.2.2.2.1, fun off hoff => by
    rw [hmP off hoff]; have hp := h.2.2.2.2.2 off hoff
    exact ⟨hp.1, hp.2.1, lt_of_lt_of_le hp.2.2 hH⟩⟩

private theorem addOff30_exec (r tmp : Fin numRegs) (hne : r ≠ tmp) (off : Nat) (hoff : off < 30)
    (c : RAMCfg numRegs) :
    (execs (addOff30Code r tmp off) c).data.regs r = c.data.regs r + off ∧
    (execs (addOff30Code r tmp off) c).data.mem = c.data.mem ∧
    (∀ i, i ≠ r → i ≠ tmp → (execs (addOff30Code r tmp off) c).data.regs i = c.data.regs i) := by
  have hne' : tmp ≠ r := hne.symm
  refine ⟨?_, by simp [addOff30Code, execs_cons, execs_nil, exec, set_mem], fun i hir hit => by
    simp only [addOff30Code, execs_cons, execs_nil, exec, set_regs, Function.update_apply,
      hir, hit, ite_false]⟩
  simp only [addOff30Code, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
    Function.update_apply, ite_true, hne, hne', ite_false]; omega

/-- Shared `[hp0 + off]` address setup for both `loadHp0OffCode` and `storeHp0OffCode`. -/
private theorem hp0Addr_exec {w dst fp hp0 a off : Nat} {ptrs : List Nat} (d : Fin numRegs)
    (hd_fp : d ≠ regFp) (hd4 : d ≠ u4) (hoff : off < 30)
    (c : RAMCfg numRegs) (hI : SplitInv w dst fp hp0 a ptrs c) :
    let code := [.const d dst, .bin .add d regFp d, .load d d] ++ addOff30Code d u4 off
    (execs code c).data.regs d = hp0 + off ∧ (execs code c).data.mem = c.data.mem ∧
    (∀ i, i ≠ d → i ≠ u4 → (execs code c).data.regs i = c.data.regs i) := by
  set c1 := execs [.const d dst, .bin .add d regFp d, .load d d] c
  have h1 : c1.data.regs d = hp0 ∧ c1.data.mem = c.data.mem ∧ (∀ i, i ≠ d → c1.data.regs i = c.data.regs i) :=
    ⟨by simp [c1, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, hd_fp.symm, hI.1, hI.2.2.2.2.1],
     by simp [c1, execs_cons, execs_nil, exec, set_mem],
     fun i hi => by simp [c1, execs_cons, execs_nil, exec, set_regs, Function.update_apply, hi]⟩
  have h2 := addOff30_exec d u4 hd4 off hoff c1
  exact ⟨by rw [execs_append, h2.1, h1.1], by rw [execs_append, h2.2.1, h1.2.1],
    fun i hid hi4 => by rw [execs_append]; exact (h2.2.2 i hid hi4).trans (h1.2.2 i hid)⟩

private theorem hp0Addr_touched {w dst fp hp0 a off B : Nat} {ptrs : List Nat} (d : Fin numRegs)
    (hd_fp : d ≠ regFp) (hfp : fp + dst < B) (c : RAMCfg numRegs) (hI : SplitInv w dst fp hp0 a ptrs c) :
    InstrsTouchedBelow B ([.const d dst, .bin .add d regFp d, .load d d] ++ addOff30Code d u4 off) c := by
  rw [instrsTouchedBelow_append]
  exact ⟨by simp [InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, hd_fp.symm, hI.1]; omega,
    noMemSimpleAll_instrsTouchedBelow _ (by simp [addOff30Code, isNoMemSimpleAll, isNoMemSimple]) _⟩

private theorem progNoStore_of_noMem : ∀ {is : List (RAMInstr numRegs)}, isNoMemSimpleAll is = true → progNoStore is = true
  | [], _ => rfl
  | i :: rs, h => by
    change (isNoMemSimple i && isNoMemSimpleAll rs) = true at h
    simp only [Bool.and_eq_true] at h
    have hi : instrNoStore i = true := by cases i <;> simp [isNoMemSimple, instrNoStore] at h ⊢
    change (instrNoStore i && progNoStore rs) = true
    rw [hi, progNoStore_of_noMem h.2]; rfl

private theorem progPreserves_mono {k1 k2 : Fin numRegs → Bool} (himp : ∀ i, k2 i = true → k1 i = true) :
    ∀ {is : List (RAMInstr numRegs)}, progPreserves k1 is = true → progPreserves k2 is = true
  | [], _ => rfl
  | i :: rs, h => by
    change (instrPreserves k1 i && progPreserves k1 rs) = true at h
    change (instrPreserves k2 i && progPreserves k2 rs) = true
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨?_, progPreserves_mono himp h.2⟩
    have h1 := h.1
    cases i <;> simp only [instrPreserves] at h1 ⊢
    all_goals first | exact h1 | exact absurd h1 (by decide) | (cases hk : k2 _ with | false => rfl | true => simp [himp _ hk] at h1)

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

private theorem split_noMemKeep {o len dst fp hp0 a : Nat} {ptrs : List Nat}
    (is : List (RAMInstr numRegs)) (hb : BlockAt p o is) (hl : is.length = len := by rfl)
    (hnm : isNoMemSimpleAll is = true := by decide)
    (hkp : progPreserves splitKeepRegs is = true := by decide) :
    MonoInv (spec := spec) w M p o len (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a) :=
  MonoInv.noMemKeep splitKeepRegs is hb hl hnm hkp
    (fun c c' hI hm hr => splitInv_of_keep hI (hr regFp (by decide)) (hr xW (by decide))
      (hr xA (by decide)) (le_of_eq (hr regHp (by decide)).symm) (by rw [hm]) (fun _ _ => by rw [hm]))
    (fun _ _ _ hr => splitCeil_mono (le_of_eq (hr regHp (by decide)).symm) (le_of_eq (hr xS (by decide)).symm))

private theorem split_bumpS {o len dst fp hp0 a : Nat} {ptrs : List Nat}
    (is : List (RAMInstr numRegs)) (hb : BlockAt p o is) (hl : is.length = len := by rfl)
    (hnm : isNoMemSimpleAll is = true := by decide)
    (hkp : progPreserves splitKeepNoS is = true := by decide)
    (hS : ∀ c, c.data.regs xS ≤ (execs is c).data.regs xS) :
    MonoInv (spec := spec) w M p o len (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a) :=
  MonoInv.noMem is hb hl hnm fun c hI =>
    have hm := execs_mem_of_noMemSimpleAll hnm c
    have hr := execs_preserves splitKeepNoS is c hkp
    ⟨splitInv_of_keep hI (hr regFp (by decide)) (hr xW (by decide)) (hr xA (by decide))
      (le_of_eq (hr regHp (by decide)).symm) (by rw [hm]) (fun _ _ => by rw [hm]),
     splitCeil_mono (le_of_eq (hr regHp (by decide)).symm) (hS c)⟩

private theorem rdCode_mono_ext {o dst fp hp0 a : Nat} {ptrs : List Nat} {P : RAMCfg numRegs → Prop}
    (hP : ∀ c c', P c → c'.data.mem = c.data.mem →
      (∀ i, splitKeepWithF i = true → c'.data.regs i = c.data.regs i) → P c')
    (hb : BlockAt p o rdCode) :
    MonoInv (spec := spec) w M p o 19 (fun c => SplitInv w dst fp hp0 a ptrs c ∧ P c) (SplitCeil w a) :=
  MonoInv.simple rdCode hb rfl rfl fun c _ ⟨hI, hPc⟩ _ =>
    have hr := execs_preserves splitKeepWithF rdCode c (by decide)
    have hm := execs_noStore rdCode c (by decide)
    ⟨⟨splitInv_of_keep hI (hr regFp (by decide)) (hr xW (by decide)) (hr xA (by decide))
        (le_of_eq (hr regHp (by decide)).symm) (by rw [hm]) (fun _ _ => by rw [hm]),
      hP c _ hPc hm hr⟩,
     splitCeil_mono (le_of_eq (hr regHp (by decide)).symm) (le_of_eq (hr xS (by decide)).symm),
     rdCode_instrsTouchedBelow hI.2.1 hI.2.2.1 rfl (by
       rw [SplitCeil, hr xS (by decide)]; exact lt_of_lt_of_le (by omega) (le_max_right _ _))⟩

private theorem rdCode_mono {o dst fp hp0 a : Nat} {ptrs : List Nat} (hb : BlockAt p o rdCode) :
    MonoInv (spec := spec) w M p o 19 (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a) :=
  (rdCode_mono_ext (P := fun _ => True) (fun _ _ _ _ _ => trivial) hb).mono
    (fun _ _ h => ⟨h, trivial⟩) (fun _ _ _ _ _ h => ⟨h.1.1, h.2⟩) (fun _ _ _ _ _ _ => le_rfl)

private theorem loadHp0Off_exec {dst fp hp0 a off : Nat} {ptrs : List Nat} (d : Fin numRegs)
    (hd : splitKeepRegs d = false) (hd4 : d ≠ u4) (hoff : off < 30) (hfp : fp + dst < hp0)
    (c : RAMCfg numRegs) (hI : SplitInv w dst fp hp0 a ptrs c) :
    let c' := execs (loadHp0OffCode dst d off) c
    SplitInv w dst fp hp0 a ptrs c' ∧ SplitCeil w a c ≤ SplitCeil w a c' ∧
    c'.data.regs d = c.data.mem (hp0 + off) ∧ c'.data.mem = c.data.mem ∧
    (∀ i, i ≠ d → i ≠ u4 → c'.data.regs i = c.data.regs i) ∧
    InstrsTouchedBelow (SplitCeil w a c') (loadHp0OffCode dst d off) c := by
  have hd_fp : d ≠ regFp := fun e => by subst e; simp [splitKeepRegs] at hd
  have hH' := hI.2.2.2.1
  have hce : execs (loadHp0OffCode dst d off) c = exec (.load d d) (execs ([.const d dst, .bin .add d regFp d, .load d d] ++ addOff30Code d u4 off) c) := by
    unfold loadHp0OffCode; rw [execs_append]; rfl
  have hA0 := hp0Addr_exec d hd_fp hd4 hoff c hI
  have hreg : ∀ i, i ≠ d → i ≠ u4 → (execs (loadHp0OffCode dst d off) c).data.regs i = c.data.regs i := fun i hid hi4 => by
    rw [hce]; simp only [exec, set_regs, Function.update_apply, hid, ite_false]; exact hA0.2.2 i hid hi4
  have hkeep : ∀ i, splitKeepRegs i = true → (execs (loadHp0OffCode dst d off) c).data.regs i = c.data.regs i :=
    fun i hi => hreg i (fun e => by rw [e, hd] at hi; cases hi) (fun e => by rw [e] at hi; exact absurd hi (by decide))
  have hmem : (execs (loadHp0OffCode dst d off) c).data.mem = c.data.mem := by
    rw [hce]; simp only [exec, set_mem, hA0.2.1]
  have hBhp : hp0 + 30 < SplitCeil w a (execs (loadHp0OffCode dst d off) c) := by
    rw [SplitCeil, hkeep regHp (by decide)]; exact lt_of_lt_of_le (by omega) (le_max_left _ _)
  refine ⟨splitInv_of_keep hI (hkeep regFp (by decide)) (hkeep xW (by decide)) (hkeep xA (by decide))
      (le_of_eq (hkeep regHp (by decide)).symm) (by rw [hmem]) (fun _ _ => by rw [hmem]),
    splitCeil_mono (le_of_eq (hkeep regHp (by decide)).symm) (le_of_eq (hkeep xS (by decide)).symm),
    by rw [hce]; simp only [exec, set_regs, Function.update_apply, ite_true, hA0.1, hA0.2.1],
    hmem, hreg, ?_⟩
  set B := SplitCeil w a (execs (loadHp0OffCode dst d off) c)
  change InstrsTouchedBelow B (loadHp0OffCode dst d off) c
  unfold loadHp0OffCode; rw [instrsTouchedBelow_append]
  exact ⟨hp0Addr_touched d hd_fp (by omega) c hI, by simp only [InstrsTouchedBelow, InstrTouchedBelow, and_true]; rw [hA0.1]; omega⟩

private theorem loadHp0Off_mono {o dst fp hp0 a off : Nat} {ptrs : List Nat} (d : Fin numRegs)
    (hd : splitKeepRegs d = false) (hd4 : d ≠ u4) (hoff : off < 30) (hfp : fp + dst < hp0)
    (hb : BlockAt p o (loadHp0OffCode dst d off)) :
    MonoInv (spec := spec) w M p o 8 (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a) :=
  MonoInv.simple (loadHp0OffCode dst d off) hb (by simp)
    (by simp [loadHp0OffCode, addOff30Code, isSimpleAll, isSimple]) fun c _ hI _ =>
    let h := loadHp0Off_exec d hd hd4 hoff hfp c hI; ⟨h.1, h.2.1, h.2.2.2.2.2⟩

private theorem storeHp0Off_exec {dst fp hp0 a off : Nat} {ptrs : List Nat} (s : Fin numRegs)
    (hoff : off < 30) (hfp : fp + dst < hp0) (c : RAMCfg numRegs) (hI : SplitInv w dst fp hp0 a ptrs c) :
    let c' := execs (storeHp0OffCode dst s off) c
    (∀ addr, addr ≠ hp0 + off → c'.data.mem addr = c.data.mem addr) ∧
    (s ≠ u1 → s ≠ u4 → c'.data.mem (hp0 + off) = c.data.regs s) ∧
    (∀ i, i ≠ u1 → i ≠ u4 → c'.data.regs i = c.data.regs i) ∧
    SplitCeil w a c ≤ SplitCeil w a c' ∧
    InstrsTouchedBelow (SplitCeil w a c') (storeHp0OffCode dst s off) c := by
  have hH' := hI.2.2.2.1
  have hce : execs (storeHp0OffCode dst s off) c = exec (.store u1 s) (execs ([.const u1 dst, .bin .add u1 regFp u1, .load u1 u1] ++ addOff30Code u1 u4 off) c) := by
    unfold storeHp0OffCode; rw [execs_append]; rfl
  have hA0 := hp0Addr_exec u1 (by decide) (by decide) hoff c hI
  have hreg : ∀ i, i ≠ u1 → i ≠ u4 → (execs (storeHp0OffCode dst s off) c).data.regs i = c.data.regs i := fun i hi1 hi4 => by
    rw [hce]; simp only [exec]; exact hA0.2.2 i hi1 hi4
  have hBhp : hp0 + 30 < SplitCeil w a (execs (storeHp0OffCode dst s off) c) := by
    rw [SplitCeil, hreg regHp (by decide) (by decide)]; exact lt_of_lt_of_le (by omega) (le_max_left _ _)
  refine ⟨fun addr hne => by rw [hce]; simp only [exec, Function.update_apply, hA0.1, hA0.2.1, hne, ite_false],
    fun hs1 hs4 => by rw [hce]; simp only [exec, Function.update_apply, hA0.1, ite_true]; exact hA0.2.2 s hs1 hs4,
    hreg, splitCeil_mono (le_of_eq (hreg regHp (by decide) (by decide)).symm)
      (le_of_eq (hreg xS (by decide) (by decide)).symm), ?_⟩
  set B := SplitCeil w a (execs (storeHp0OffCode dst s off) c)
  change InstrsTouchedBelow B (storeHp0OffCode dst s off) c
  unfold storeHp0OffCode; rw [instrsTouchedBelow_append]
  exact ⟨hp0Addr_touched u1 (by decide) (by omega) c hI, by simp only [InstrsTouchedBelow, InstrTouchedBelow, and_true]; rw [hA0.1]; omega⟩

private theorem storeHp0Off_mono {o dst fp hp0 a off : Nat} {ptrs : List Nat} (s : Fin numRegs)
    (hoff : off < 30) (hnot : off ∉ ptrs) (hfp : fp + dst < hp0)
    (hb : BlockAt p o (storeHp0OffCode dst s off)) :
    MonoInv (spec := spec) w M p o 8 (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a) :=
  MonoInv.simple (storeHp0OffCode dst s off) hb (by simp)
    (by simp [storeHp0OffCode, addOff30Code, isSimpleAll, isSimple]) fun c _ hI _ =>
    let ⟨hmem, _, hreg, hC, hT⟩ := storeHp0Off_exec s hoff hfp c hI
    ⟨splitInv_of_keep hI (hreg regFp (by decide) (by decide)) (hreg xW (by decide) (by decide))
      (hreg xA (by decide) (by decide)) (le_of_eq (hreg regHp (by decide) (by decide)).symm)
      (hmem _ (by omega)) (fun o' ho' => hmem _ (fun heq => hnot ((show o' = off by omega) ▸ ho'))), hC, hT⟩

private theorem storeHp0Off_ptr_mono {o dst fp hp0 a off : Nat} {ptrs : List Nat} (s : Fin numRegs)
    (hs1 : s ≠ u1) (hs4 : s ≠ u4) (hoff : off < 30) (hfp : fp + dst < hp0)
    (hb : BlockAt p o (storeHp0OffCode dst s off)) :
    MonoPT (spec := spec) w M p o 8
      (fun c => SplitInv w dst fp hp0 a ptrs c ∧ hp0 + 30 ≤ c.data.regs s ∧ c.data.regs s < c.data.regs regHp)
      (fun c c' => SplitInv w dst fp hp0 a (off :: ptrs) c' ∧ SplitCeil w a c ≤ SplitCeil w a c' ∧
        (∀ i, i ≠ u1 → i ≠ u4 → c'.data.regs i = c.data.regs i)) (SplitCeil w a) :=
  MonoPT.simple (storeHp0OffCode dst s off) hb
    (by simp [storeHp0OffCode, addOff30Code, isSimpleAll, isSimple]) fun c _ ⟨hI, hsL, hsU⟩ _ =>
    let ⟨hmem, hms, hreg, hC, hT⟩ := storeHp0Off_exec s hoff hfp c hI
    have hHp := hreg regHp (by decide) (by decide)
    ⟨⟨⟨(hreg regFp (by decide) (by decide)).trans hI.1, (hreg xW (by decide) (by decide)).trans hI.2.1,
       (hreg xA (by decide) (by decide)).trans hI.2.2.1, by rw [hHp]; exact hI.2.2.2.1,
       (hmem _ (by omega)).trans hI.2.2.2.2.1,
       fun o' ho' => by
         by_cases heq : o' = off
         · subst heq; rw [hms hs1 hs4, hHp]; exact ⟨hoff, hsL, hsU⟩
         · rcases List.mem_cons.mp ho' with rfl | ho'
           · exact absurd rfl heq
           · rw [hmem _ (by omega), hHp]; exact hI.2.2.2.2.2 o' ho'⟩, hC, hreg⟩, hT⟩

/-- Shared bump-allocator combinator (`remIdBox`, `scAlloc`, `ckAlloc`, `cEpsAllocHdr`). -/
private theorem splitAlloc_mono {o len dst fp hp0 a dh : Nat} {ptrs : List Nat}
    (code : List (RAMInstr numRegs)) (hb : BlockAt p o code)
    (hl : code.length = len := by rfl) (hs : isSimpleAll code = true := by decide)
    (hfp : fp + dst < hp0)
    (hHp : ∀ c, (execs code c).data.regs regHp = c.data.regs regHp + dh)
    (hkp : progPreserves (fun i => decide (i = regFp ∨ i = xW ∨ i = xA ∨ i = xS)) code = true := by decide)
    (hmem : ∀ c addr, addr < c.data.regs regHp → (execs code c).data.mem addr = c.data.mem addr)
    (hT : ∀ c, SplitInv w dst fp hp0 a ptrs c → InstrsTouchedBelow (SplitCeil w a (execs code c)) code c) :
    MonoInv (spec := spec) w M p o len (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a) :=
  MonoInv.simple code hb hl hs fun c _ hI _ => by
    have hr := execs_preserves _ code c hkp
    have hH := hI.2.2.2.1; have hHp' := hHp c
    exact ⟨splitInv_of_keep hI (hr regFp (by decide)) (hr xW (by decide)) (hr xA (by decide))
      (by omega) (hmem c _ (by omega)) (fun off hoff => hmem c _ (by have := (hI.2.2.2.2.2 off hoff).1; omega)),
      splitCeil_mono (by omega) (le_of_eq (hr xS (by decide)).symm), hT c hI⟩

private theorem readBit_mono {o dst fp hp0 a : Nat} {ptrs : List Nat} (hb : BlockAt p o readBitCode) :
    MonoInv (spec := spec) w M p o 22 (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a) := by
  obtain ⟨hbRd, hbT⟩ := blockAt_split_wp 19 hb rfl
  exact (rdCode_mono (spec := spec) hbRd).seq (split_bumpS _ hbT rfl (by decide) (by decide) fun c => by esimp []) (by omega)

private theorem skipTagCheck_mono_ext {o dst fp hp0 a : Nat} {ptrs : List Nat}
    {P : RAMCfg numRegs → Prop}
    (hP : ∀ c c', P c → c'.data.mem = c.data.mem →
      (∀ i, splitKeepWithF i = true → c'.data.regs i = c.data.regs i) → P c')
    (hb : BlockAt p o skipTagCheckCode) :
    MonoInv (spec := spec) w M p o 22 (fun c => SplitInv w dst fp hp0 a ptrs c ∧ P c) (SplitCeil w a) := by
  obtain ⟨hbRd, hbT⟩ := blockAt_split_wp 19 hb rfl
  exact (rdCode_mono_ext (spec := spec) hP hbRd).seq
    (MonoInv.noMemKeep splitKeepWithF _ hbT rfl (by decide) (by decide)
      (fun c c' ⟨hI, hPc⟩ hm hr =>
        ⟨splitInv_of_keep hI (hr regFp (by decide)) (hr xW (by decide)) (hr xA (by decide))
          (le_of_eq (hr regHp (by decide)).symm) (by rw [hm]) (fun _ _ => by rw [hm]),
         hP c c' hPc hm hr⟩)
      (fun _ _ _ hr => splitCeil_mono (le_of_eq (hr regHp (by decide)).symm) (le_of_eq (hr xS (by decide)).symm)))
    (by omega)

private theorem skipTagCheck_mono {o dst fp hp0 a : Nat} {ptrs : List Nat}
    (hb : BlockAt p o skipTagCheckCode) :
    MonoInv (spec := spec) w M p o 22 (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a) :=
  (skipTagCheck_mono_ext (P := fun _ => True) (fun _ _ _ _ _ => trivial) hb).mono
    (fun _ _ h => ⟨h, trivial⟩) (fun _ _ _ _ _ h => ⟨h.1.1, h.2⟩) (fun _ _ _ _ _ _ => le_rfl)

private theorem scanBytes_mono_ext {o dst fp hp0 a : Nat} {ptrs : List Nat}
    {P : RAMCfg numRegs → Prop}
    (hP_goto : ∀ c pc', P c → P (goto c pc'))
    (hP_keep : ∀ c c', P c → c'.data.mem = c.data.mem →
      (∀ i, splitKeepWithF i = true → c'.data.regs i = c.data.regs i) → P c')
    (hP_add9 : ∀ c c', P c → c'.data.mem = c.data.mem →
      (∀ i, splitKeepNoSF i = true → c'.data.regs i = c.data.regs i) →
      c'.data.regs xS = c.data.regs xS + 9 → P c')
    (hb : BlockAt p o (scanBytesCode o)) :
    MonoInv (spec := spec) w M p o 48 (fun c => SplitInv w dst fp hp0 a ptrs c ∧ P c) (SplitCeil w a) := by
  obtain ⟨hb0, hbL⟩ := blockAt_split_wp 22 hb rfl
  refine (skipTagCheck_mono_ext (spec := spec) hP_keep hb0).seq
    (MonoInv.rawWhile (spec := spec) (lb := 24) hbL (by simp [skipBytesBodyCode]) (by omega)
      (fun c pc' ⟨hI, hPc⟩ => ⟨splitInv_goto c pc' hI, hP_goto c pc' hPc⟩) (fun _ _ => rfl) fun hbB => by
        obtain ⟨hbAdd, hbChk⟩ := blockAt_split_wp 2 hbB rfl
        refine (MonoInv.noMem (len := 2) _ hbAdd rfl (by decide) fun c ⟨hI, hPc⟩ => ?_).seq
          (skipTagCheck_mono_ext hP_keep hbChk) (by omega)
        have hm := execs_mem_of_noMemSimpleAll (is := [.const u5 9, .bin .add xS xS u5]) (by decide) c
        have hr := execs_preserves splitKeepNoSF [.const u5 9, .bin .add xS xS u5] c (by decide)
        have hS9 : (execs [.const u5 9, .bin .add xS xS u5] c).data.regs xS = c.data.regs xS + 9 := by esimp []
        exact ⟨⟨splitInv_of_keep hI (hr regFp (by decide)) (hr xW (by decide)) (hr xA (by decide))
            (le_of_eq (hr regHp (by decide)).symm) (by rw [hm]) (fun _ _ => by rw [hm]),
          hP_add9 c _ hPc hm hr hS9⟩, splitCeil_mono (le_of_eq (hr regHp (by decide)).symm) (by omega)⟩) (by omega)

private theorem skipBytesTail_mono_ext {o dst fp hp0 a : Nat} {ptrs : List Nat}
    {P : RAMCfg numRegs → Prop}
    (hP_goto : ∀ c pc', P c → P (goto c pc'))
    (hP_keep : ∀ c c', P c → c'.data.mem = c.data.mem →
      (∀ i, splitKeepWithF i = true → c'.data.regs i = c.data.regs i) → P c')
    (hP_add9 : ∀ c c', P c → c'.data.mem = c.data.mem →
      (∀ i, splitKeepNoSF i = true → c'.data.regs i = c.data.regs i) →
      c'.data.regs xS = c.data.regs xS + 9 → P c')
    (hP_add1 : ∀ c c', P c → c'.data.mem = c.data.mem →
      (∀ i, splitKeepNoSF i = true → c'.data.regs i = c.data.regs i) →
      c'.data.regs xS = c.data.regs xS + 1 → P c')
    (hb : BlockAt p o (skipBytesTailCode o)) :
    MonoInv (spec := spec) w M p o 50 (fun c => SplitInv w dst fp hp0 a ptrs c ∧ P c) (SplitCeil w a) := by
  obtain ⟨hbSc, hbAdd⟩ := blockAt_split_wp 48 hb (by simp)
  refine (scanBytes_mono_ext (spec := spec) hP_goto hP_keep hP_add9 hbSc).seq
    (MonoInv.noMem _ hbAdd rfl (by decide) fun c ⟨hI, hPc⟩ => ?_) (by omega)
  have hm := execs_mem_of_noMemSimpleAll (is := [.const u5 1, .bin .add xS xS u5]) (by decide) c
  have hr := execs_preserves splitKeepNoSF [.const u5 1, .bin .add xS xS u5] c (by decide)
  have hS1 : (execs [.const u5 1, .bin .add xS xS u5] c).data.regs xS = c.data.regs xS + 1 := by esimp []
  exact ⟨⟨splitInv_of_keep hI (hr regFp (by decide)) (hr xW (by decide)) (hr xA (by decide))
      (le_of_eq (hr regHp (by decide)).symm) (by rw [hm]) (fun _ _ => by rw [hm]),
    hP_add1 c _ hPc hm hr hS1⟩, splitCeil_mono (le_of_eq (hr regHp (by decide)).symm) (by omega)⟩

private theorem skipBytesTail_mono {o dst fp hp0 a : Nat} {ptrs : List Nat}
    (hb : BlockAt p o (skipBytesTailCode o)) :
    MonoInv (spec := spec) w M p o 50 (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a) :=
  (skipBytesTail_mono_ext (P := fun _ => True) (fun _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) hb).mono
    (fun _ _ h => ⟨h, trivial⟩) (fun _ _ _ _ _ h => ⟨h.1.1, h.2⟩) (fun _ _ _ _ _ _ => le_rfl)

/-- Shared single-iteration step for `rdCode ++ mid ++ wrCode ++ st` (`rawBody`, `dbody`, `body`). -/
private theorem splitRdWrStep_exec {w dst fp hp0 a h0 B : Nat} {ptrs : List Nat}
    (mid st : List (RAMInstr numRegs)) (c : RAMCfg numRegs)
    (hmid : isNoMemSimpleAll mid = true) (hmidK : progPreserves (fun i : Fin numRegs => decide (i.val < 11 ∧ i ≠ xS)) mid = true)
    (hmidS : ∀ c', c'.data.regs xS ≤ (execs mid c').data.regs xS)
    (hst : isNoMemSimpleAll st = true) (hstK : progPreserves (fun i : Fin numRegs => decide (i.val < 11 ∧ i ≠ xP ∧ i ≠ xS)) st = true)
    (hI : SplitInv w dst fp hp0 a ptrs c) (hfp : fp + dst < hp0)
    (hh : c.data.regs regHp = h0) (hxD : c.data.regs xD = h0 + 1)
    (hBrd : a + c.data.regs xS / w + 1 < B) (hBwr : h0 + 1 + c.data.regs xP / w + 1 < B) :
    let c' := execs (rdCode ++ mid ++ wrCode ++ st) c
    SplitInv w dst fp hp0 a ptrs c' ∧
    (∀ i : Fin numRegs, i.val < 11 → i ≠ xP → i ≠ xS → c'.data.regs i = c.data.regs i) ∧
    (∀ addr < h0 + 1, c'.data.mem addr = c.data.mem addr) ∧
    c.data.regs xS ≤ (execs mid (execs rdCode c)).data.regs xS ∧
    (execs wrCode (execs mid (execs rdCode c))).data.regs xP = c.data.regs xP ∧
    (execs wrCode (execs mid (execs rdCode c))).data.regs xS = (execs mid (execs rdCode c)).data.regs xS ∧
    InstrsTouchedBelow B (rdCode ++ mid ++ wrCode ++ st) c := by
  have hH := hI.2.2.2.1
  set c0 := execs rdCode c; set c1 := execs mid c0; set c2 := execs wrCode c1
  have hk0 := execs_preserves (fun i : Fin numRegs => decide (i.val < 11)) rdCode c (by decide)
  have hk1 := execs_preserves _ mid c0 hmidK
  have hk2 := execs_preserves (fun i : Fin numRegs => decide (i.val < 11)) wrCode c1 (by decide)
  have hk3 := execs_preserves _ st c2 hstK
  have hreg2 : ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → c2.data.regs i = c.data.regs i := fun i hi hiS =>
    (hk2 i (decide_eq_true hi)).trans ((hk1 i (decide_eq_true ⟨hi, hiS⟩)).trans (hk0 i (decide_eq_true hi)))
  have hreg3 : ∀ i : Fin numRegs, i.val < 11 → i ≠ xP → i ≠ xS →
      (execs (rdCode ++ mid ++ wrCode ++ st) c).data.regs i = c.data.regs i := fun i hi hiP hiS => by
    repeat rw [execs_append]
    exact (hk3 i (decide_eq_true ⟨hi, hiP, hiS⟩)).trans (hreg2 i hi hiS)
  have hm1 : c1.data.mem = c.data.mem :=
    (execs_mem_of_noMemSimpleAll hmid c0).trans (execs_noStore rdCode c (by decide))
  have hm3 : ∀ addr < h0 + 1, (execs (rdCode ++ mid ++ wrCode ++ st) c).data.mem addr = c.data.mem addr := fun addr ha => by
    repeat rw [execs_append]
    rw [execs_mem_of_noMemSimpleAll hst c2,
      execs_wrCode_mem_lt (by rw [(hk1 xD (by decide)).trans ((hk0 xD (by decide)).trans hxD)]; exact ha), hm1]
  have hc1S : c.data.regs xS ≤ c1.data.regs xS := by have := hmidS c0; rwa [hk0 xS (by decide)] at this
  refine ⟨splitInv_of_keep hI (hreg3 regFp (by decide) (by decide) (by decide))
      (hreg3 xW (by decide) (by decide) (by decide)) (hreg3 xA (by decide) (by decide) (by decide))
      (le_of_eq (hreg3 regHp (by decide) (by decide) (by decide)).symm)
      (hm3 _ (by omega)) (fun off hoff => hm3 _ (by have := (hI.2.2.2.2.2 off hoff).1; omega)),
    hreg3, hm3, hc1S, hreg2 xP (by decide) (by decide), hk2 xS (by decide), ?_⟩
  repeat rw [instrsTouchedBelow_append]
  refine ⟨⟨⟨rdCode_instrsTouchedBelow hI.2.1 hI.2.2.1 rfl hBrd,
    noMemSimpleAll_instrsTouchedBelow _ hmid _⟩,
    wrCode_instrsTouchedBelow ((hk1 xW (by decide)).trans ((hk0 xW (by decide)).trans hI.2.1))
      ((hk1 xD (by decide)).trans ((hk0 xD (by decide)).trans hxD))
      ((hk1 xP (by decide)).trans (hk0 xP (by decide))) hBwr⟩,
    noMemSimpleAll_instrsTouchedBelow _ hst _⟩

/-- Shared fixed-size blob loop (`readRawBlobCode` & prefix of `readSeedKeyCode`). -/
private theorem readFixedBlob_preLoop {o lb shift dst fp hp0 a : Nat} {ptrs : List Nat}
    (body mid st : List (RAMInstr numRegs)) (hsh : shift = 5 ∨ shift = 8) (hfp : fp + dst < hp0)
    (hbody_eq : body = rdCode ++ mid ++ wrCode ++ st) (hlb : body.length = lb) (hbody_simp : isSimpleAll body = true)
    (hmid : isNoMemSimpleAll mid = true) (hmidK : progPreserves (fun i : Fin numRegs => decide (i.val < 11 ∧ i ≠ xS)) mid = true)
    (hmidS : ∀ c, c.data.regs xS ≤ (execs mid c).data.regs xS)
    (hst : isNoMemSimpleAll st = true) (hstK : progPreserves (fun i : Fin numRegs => decide (i.val < 11 ∧ i ≠ xP ∧ i ≠ xS)) st = true)
    (hstP : ∀ c, (execs st c).data.regs xP = c.data.regs xP + 8)
    (hstS : ∀ c, c.data.regs xS ≤ (execs st c).data.regs xS)
    (hb : BlockAt p o ([.const u4 1, .const u5 shift, .bin .shiftLeft xE u4 u5, .store regHp xE,
      .bin .add xD regHp u4, .const xP 0, .store xD xP] ++
      (.branch (.eq xP xE) (o + 7 + lb + 2) :: (body ++ [.jump (o + 7)])))) (h0 S0 : Nat) :
    let N := 2 ^ shift
    let BCeil : RAMCfg numRegs → Nat := fun c => max (h0 + 2 + (N - 1) / w + 1) (a + c.data.regs xS / w + 2)
    MonoPT (spec := spec) w M p o (7 + (lb + 2))
      (fun c => SplitInv w dst fp hp0 a ptrs c ∧ c.data.regs regHp = h0 ∧ c.data.regs xS = S0)
      (fun _ c₁ => SplitInv w dst fp hp0 a ptrs c₁ ∧ c₁.data.regs regHp = h0 ∧ c₁.data.regs xE = N ∧ S0 ≤ c₁.data.regs xS)
      BCeil := by
  obtain ⟨hbPre, hbLoop⟩ := blockAt_split_wp 7 hb rfl
  let N := 2 ^ shift
  have hNpos : 8 ≤ N := by rcases hsh with rfl | rfl <;> decide
  have hNdiv : 8 ∣ N := by rcases hsh with rfl | rfl <;> decide
  have _ := Nat.zero_le ((N - 1) / w)
  let BCeil : RAMCfg numRegs → Nat := fun c => max (h0 + 2 + (N - 1) / w + 1) (a + c.data.regs xS / w + 2)
  let LInv : RAMCfg numRegs → Prop := fun c =>
    SplitInv w dst fp hp0 a ptrs c ∧ c.data.regs regHp = h0 ∧ c.data.regs xD = h0 + 1 ∧
    c.data.regs xE = N ∧ c.data.regs xP ≤ N ∧ 8 ∣ c.data.regs xP ∧ S0 ≤ c.data.regs xS
  have hPre : MonoPT (spec := spec) w M p o 7
      (fun c => SplitInv w dst fp hp0 a ptrs c ∧ c.data.regs regHp = h0 ∧ c.data.regs xS = S0) (fun _ c₁ => LInv c₁) BCeil :=
    MonoPT.simple _ hbPre (by simp [isSimpleAll, isSimple]) fun c _ ⟨hI, hh, hS0⟩ _ => by
      have hH := hI.2.2.2.1; have h1 : 1 <<< shift = N := by rcases hsh with rfl | rfl <;> rfl
      refine ⟨⟨⟨by esimp [hI.1], by esimp [hI.2.1], by esimp [hI.2.2.1], by esimp [hH],
        by esimp [hh]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact hI.2.2.2.2.1,
        fun off hoff => by have hpt := hI.2.2.2.2.2 off hoff; esimp [hh]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact ⟨hpt.1, hpt.2.1, by omega⟩⟩,
        by esimp [hh], by esimp [hh], by esimp [h1], by esimp [], by esimp [], by esimp [hS0]⟩, ?_⟩
      tsimp [hh]; exact ⟨lt_of_lt_of_le (by omega) (le_max_left _ _), lt_of_lt_of_le (by omega) (le_max_left _ _)⟩
  obtain ⟨hbr, hbBody, hj⟩ := blockAt_rawWhile_parts (lb := lb) hbLoop hlb (by omega)
  have hLoop := MonoInv.whileLoop (spec := spec) (w := w) (M := M) (Inv := LInv) (B := BCeil) (.eq xP xE) hbr hj
    (fun _ _ h => h) (fun _ _ => rfl)
    ((MonoPT.simple (Pre := fun c => LInv c ∧ condHolds c (.eq xP xE) = false) body hbBody hbody_simp
      fun c _ ⟨⟨hI, hh, hxD, hxE, hxPle, h8, hSge⟩, hcnd⟩ _ => by
      have hxPlt : c.data.regs xP < N := by dsimp only [condHolds] at hcnd; rw [hxE] at hcnd; simp at hcnd; omega
      have hdivP : c.data.regs xP / w ≤ (N - 1) / w := Nat.div_le_div_right (by omega)
      set c0 := execs rdCode c; set c1 := execs mid c0; set c2 := execs wrCode c1
      have hk0 := execs_preserves (fun i : Fin numRegs => decide (i.val < 11)) rdCode c (by decide)
      have hk1 := execs_preserves _ mid c0 hmidK
      have hk2 := execs_preserves (fun i : Fin numRegs => decide (i.val < 11)) wrCode c1 (by decide)
      have hc1S : c.data.regs xS ≤ c1.data.regs xS := by have := hmidS c0; rwa [hk0 xS (by decide)] at this
      have hc2S : c2.data.regs xS = c1.data.regs xS := hk2 xS (by decide)
      have hxP' : (execs (rdCode ++ mid ++ wrCode ++ st) c).data.regs xP = c.data.regs xP + 8 := by
        rw [execs_append, execs_append, execs_append, hstP]
        have hP2 : c2.data.regs xP = c.data.regs xP := (hk2 xP (by decide)).trans ((hk1 xP (by decide)).trans (hk0 xP (by decide)))
        rw [hP2]
      have hxSge' : c.data.regs xS ≤ (execs (rdCode ++ mid ++ wrCode ++ st) c).data.regs xS := by
        rw [execs_append, execs_append, execs_append]
        change c.data.regs xS ≤ (execs st c2).data.regs xS
        have := hstS c2; omega
      have hdivS := Nat.div_le_div_right (c := w) hxSge'
      have hSt := splitRdWrStep_exec (B := BCeil (execs (rdCode ++ mid ++ wrCode ++ st) c)) mid st c
        hmid hmidK hmidS hst hstK hI hfp hh hxD
        (lt_of_lt_of_le (by omega) (le_max_right _ _)) (lt_of_lt_of_le (by omega) (le_max_left _ _))
      rw [hbody_eq]
      exact ⟨⟨⟨hSt.1, (hSt.2.1 regHp (by decide) (by decide) (by decide)).trans hh,
        (hSt.2.1 xD (by decide) (by decide) (by decide)).trans hxD,
        (hSt.2.1 xE (by decide) (by decide) (by decide)).trans hxE,
        by rw [hxP']; obtain ⟨k, hk⟩ := h8; obtain ⟨m, hm⟩ := hNdiv; omega,
        by rw [hxP']; obtain ⟨k, hk⟩ := h8; exact ⟨k + 1, by omega⟩, by omega⟩,
        by dsimp only [BCeil]; omega⟩, hSt.2.2.2.2.2.2⟩).len_eq hlb)
  exact MonoPT.seq hPre hLoop (by omega) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h.2)
    (fun _ _ _ _ _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2.2.1, h.1.2.2.2.2.2.2⟩)

private theorem readRawBlob_mono {o shift dst fp hp0 a : Nat} {ptrs : List Nat}
    (hsh : shift = 5 ∨ shift = 8) (hfp : fp + dst < hp0)
    (hb : BlockAt p o (readRawBlobCode shift o)) :
    MonoInv (spec := spec) w M p o 56 (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a) := by
  obtain ⟨hb12, hbPost⟩ := blockAt_split_wp 49 hb (by simp)
  unfold MonoInv MonoPT; intro T c0 c' hpc0 hI0 hc'
  let h0 := c0.data.regs regHp; let S0 := c0.data.regs xS; let N := 2 ^ shift
  have _ := Nat.zero_le ((N - 1) / w)
  have h12 := readFixedBlob_preLoop (spec := spec) (w := w) (M := M) (dst := dst) (fp := fp) (hp0 := hp0) (a := a)
    (ptrs := ptrs) (lb := 40) rawBodyCode mask8Code ([.const u5 8, .bin .add xP xP u5] ++ stepS8Code)
    hsh hfp (by simp [rawBodyCode, emitFieldCode, List.append_assoc]) (by simp) (by decide) (by decide) (by decide)
    (fun c => by rw [execs_preserves (fun i : Fin numRegs => decide (i = xS)) mask8Code c (by decide) xS (by decide)])
    (by decide) (by decide) (fun c => by esimp [stepS8Code]) (fun c => by esimp [stepS8Code])
    (by simpa [readRawBlobCode, InlineGhostStateSplit.readRawSegLoop, List.append_assoc] using hb12) h0 S0
  let postCode : List (RAMInstr numRegs) := [.copy xF regHp, .const u4 1, .bin .sub u3 xE u4,
    .bin .div u3 u3 xW, .const u4 2, .bin .add regHp regHp u4, .bin .add regHp regHp u3]
  have hPost : MonoPT (spec := spec) w M p (o + 49) 7
      (fun c => SplitInv w dst fp hp0 a ptrs c ∧ c.data.regs regHp = h0 ∧ c.data.regs xE = N ∧ S0 ≤ c.data.regs xS)
      (fun c c₂ => SplitInv w dst fp hp0 a ptrs c₂ ∧ c₂.data.regs regHp = h0 + 2 + (N - 1) / w ∧
        S0 ≤ c₂.data.regs xS ∧ c₂.data.regs xS = c.data.regs xS) (SplitCeil w a) :=
    MonoPT.simple postCode hbPost (by decide) fun c _ ⟨hI, hh, hxE, hSge⟩ _ => by
      have hm := execs_mem_of_noMemSimpleAll (is := postCode) (by decide) c
      have hHp' : (execs postCode c).data.regs regHp = h0 + 2 + (N - 1) / w := by esimp [postCode, hh, hxE, hI.2.1]
      have hS' : (execs postCode c).data.regs xS = c.data.regs xS := by esimp [postCode]
      exact ⟨⟨splitInv_of_keep hI (by esimp [postCode]) (by esimp [postCode]) (by esimp [postCode])
          (by rw [hHp', hh]; omega) (by rw [hm]) (fun _ _ => by rw [hm]), hHp', by omega, hS'⟩,
        noMemSimpleAll_instrsTouchedBelow _ (by decide) _⟩
  rw [runIn_sub (spec := spec) w M p (a := o) (b := o + 49) T ⟨le_rfl, by omega⟩] at hc'
  obtain ⟨cm, hcm, hc2'⟩ := mem_support_obind hc'
  obtain ⟨hpcm, hLm, t1⟩ := h12 T c0 cm hpc0 ⟨hI0, rfl, rfl⟩ hcm
  rw [runIn_sub (spec := spec) w M p (a := o + 49) (b := o + 49 + 7) T ⟨by omega, by omega⟩] at hc2'
  obtain ⟨c3, hc3, hc2''⟩ := mem_support_obind hc2'
  obtain ⟨hpc3, ⟨hI3, hH3, hS3, hScm⟩, t2⟩ := hPost T cm c3 (by omega) hLm hc3
  rw [runIn_out w M p o (o + 56) T c3 (by simp only [InR]; omega)] at hc2''
  simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc2''; rcases hc2'' with rfl
  exact ⟨by omega, ⟨hI3, splitCeil_mono (by rw [hH3]; omega) hS3⟩,
    (t1.mono (by dsimp only [SplitCeil]; rw [hH3, hScm])).trans t2⟩

private theorem readSeedKey_mono {o dst fp hp0 a : Nat} {ptrs : List Nat}
    (hfp : fp + dst < hp0) (hb : BlockAt p o (readSeedKeyCode o)) :
    MonoInv (spec := spec) w M p o 110 (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a) := by
  obtain ⟨hb123, hbPost⟩ := blockAt_split_wp 101 hb (by simp)
  obtain ⟨hb12, hbSkip⟩ := blockAt_split_wp 51 hb123 (by simp)
  unfold MonoInv MonoPT; intro T c0 c' hpc0 hI0 hc'
  let h0 := c0.data.regs regHp; let S0 := c0.data.regs xS
  have _ := Nat.zero_le (255 / w)
  have h12 := readFixedBlob_preLoop (spec := spec) (w := w) (M := M) (dst := dst) (fp := fp) (hp0 := hp0) (a := a)
    (ptrs := ptrs) (lb := 42) dbodyCode dfixCode dstepCode (Or.inr rfl) hfp rfl (by simp) (by decide)
    (by decide) (by decide) execs_dfixCode_xS_ge (by decide) (by decide)
    (fun c => by esimp [dstepCode]) (fun c => by esimp [dstepCode])
    (by simpa [readSeedKeyCode, Templates.DeconvLoop.deconvLoop, List.append_assoc] using hb12) h0 S0
  have hSkip := skipBytesTail_mono_ext (spec := spec) (w := w) (M := M) (dst := dst) (fp := fp) (hp0 := hp0) (a := a)
    (ptrs := ptrs) (P := fun c => c.data.regs regHp = h0 ∧ S0 ≤ c.data.regs xS)
    (fun _ _ h => h)
    (fun _ _ ⟨hh, hS⟩ _ hr => ⟨(hr regHp (by decide)).trans hh, by rw [hr xS (by decide)]; exact hS⟩)
    (fun _ _ ⟨hh, hS⟩ _ hr _ => ⟨(hr regHp (by decide)).trans hh, by omega⟩)
    (fun _ _ ⟨hh, hS⟩ _ hr _ => ⟨(hr regHp (by decide)).trans hh, by omega⟩) hbSkip
  let postCode : List (RAMInstr numRegs) := [.copy xF regHp, .const u4 1, .const u5 8,
    .bin .shiftLeft u3 u4 u5, .bin .sub u3 u3 u4, .bin .div u3 u3 xW, .const u4 2,
    .bin .add regHp regHp u4, .bin .add regHp regHp u3]
  have hPost : MonoPT (spec := spec) w M p (o + 101) 9
      (fun c => SplitInv w dst fp hp0 a ptrs c ∧ c.data.regs regHp = h0 ∧ S0 ≤ c.data.regs xS)
      (fun c c₂ => SplitInv w dst fp hp0 a ptrs c₂ ∧ c₂.data.regs regHp = h0 + 2 + 255 / w ∧
        S0 ≤ c₂.data.regs xS ∧ c₂.data.regs xS = c.data.regs xS) (SplitCeil w a) :=
    MonoPT.simple postCode hbPost (by decide) fun c _ ⟨hI, hh, hSge⟩ _ => by
      have hm := execs_mem_of_noMemSimpleAll (is := postCode) (by decide) c
      have hHp' : (execs postCode c).data.regs regHp = h0 + 2 + 255 / w := by esimp [postCode, hh, hI.2.1]
      have hS' : (execs postCode c).data.regs xS = c.data.regs xS := by esimp [postCode]
      exact ⟨⟨splitInv_of_keep hI (by esimp [postCode]) (by esimp [postCode]) (by esimp [postCode])
          (by rw [hHp', hh]; omega) (by rw [hm]) (fun _ _ => by rw [hm]), hHp', by omega, hS'⟩,
        noMemSimpleAll_instrsTouchedBelow _ (by decide) _⟩
  rw [runIn_sub (spec := spec) w M p (a := o) (b := o + 51) T ⟨le_rfl, by omega⟩] at hc'
  obtain ⟨c1, hc1, hr1⟩ := mem_support_obind hc'
  obtain ⟨hpc1, hL1, t1⟩ := h12 T c0 c1 hpc0 ⟨hI0, rfl, rfl⟩ hc1
  rw [runIn_sub (spec := spec) w M p (a := o + 51) (b := o + 51 + 50) T ⟨by omega, by omega⟩] at hr1
  obtain ⟨c2, hc2, hr2⟩ := mem_support_obind hr1
  obtain ⟨hpc2, ⟨⟨hI2, hH2, hS2⟩, hC12⟩, t2⟩ := hSkip T c1 c2 (by omega) ⟨hL1.1, hL1.2.1, hL1.2.2.2⟩ hc2
  rw [runIn_sub (spec := spec) w M p (a := o + 101) (b := o + 101 + 9) T ⟨by omega, by omega⟩] at hr2
  obtain ⟨c3, hc3, hr3⟩ := mem_support_obind hr2
  obtain ⟨hpc3, ⟨hI3, hH3, hS3, hSc2⟩, t3⟩ := hPost T c2 c3 (by omega) ⟨hI2, hH2, hS2⟩ hc3
  rw [runIn_out w M p o (o + 110) T c3 (by simp only [InR]; omega)] at hr3
  simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr3; rcases hr3 with rfl
  have hBC1 : max (h0 + 2 + 255 / w + 1) (a + c1.data.regs xS / w + 2) ≤ SplitCeil w a c' := by
    have : a + c1.data.regs xS / w + 2 ≤ SplitCeil w a c2 := le_trans (le_max_right _ _) hC12
    dsimp only [SplitCeil] at this ⊢; rw [hH2] at this; rw [hH3, hSc2]; omega
  exact ⟨by omega, ⟨hI3, splitCeil_mono (by rw [hH3]; omega) hS3⟩,
    ((t1.mono hBC1).trans (t2.mono (splitCeil_mono (by rw [hH2, hH3]; omega) (by rw [hSc2])))).trans t3⟩

private theorem readBytesBlob_mono {o dst fp hp0 a : Nat} {ptrs : List Nat}
    (hfp : fp + dst < hp0) (hb : BlockAt p o (readBytesBlobCode o)) :
    MonoInv (spec := spec) w M p o 121 (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a) := by
  obtain ⟨hb12345, hbPost⟩ := blockAt_split_wp 113 hb (by simp)
  obtain ⟨hb1234, hbEmit⟩ := blockAt_split_wp 96 hb12345 (by simp)
  obtain ⟨hb123, hbLoop⟩ := blockAt_split_wp 58 hb1234 (by simp)
  obtain ⟨hb12, hbPrep⟩ := blockAt_split_wp 49 hb123 (by simp)
  obtain ⟨hbCopy, hbScan⟩ := blockAt_split_wp 1 hb12 rfl
  unfold MonoInv MonoPT; intro T c0 c' hpc0 hI0 hc'
  let h0 := c0.data.regs regHp; let S0 := c0.data.regs xS
  let ScanP : RAMCfg numRegs → Prop := fun c =>
    c.data.regs regHp = h0 ∧ c.data.regs xF = S0 ∧ S0 ≤ c.data.regs xS ∧ 9 ∣ (c.data.regs xS - S0)
  have hCopy : MonoPT (spec := spec) w M p o 1
      (fun c => SplitInv w dst fp hp0 a ptrs c ∧ c.data.regs regHp = h0 ∧ c.data.regs xS = S0)
      (fun _ c₁ => SplitInv w dst fp hp0 a ptrs c₁ ∧ ScanP c₁) (SplitCeil w a) :=
    MonoPT.simple [.copy xF xS] hbCopy (by decide) fun c _ ⟨hI, hh, hS0⟩ _ =>
      ⟨⟨splitInv_of_keep hI (by esimp []) (by esimp []) (by esimp []) (by esimp []) (by esimp []) (fun _ _ => by esimp []),
        by esimp [ScanP, hh, hS0]⟩, noMemSimpleAll_instrsTouchedBelow _ (by decide) _⟩
  have hScan := scanBytes_mono_ext (spec := spec) (w := w) (M := M) (dst := dst) (fp := fp) (hp0 := hp0) (a := a)
    (ptrs := ptrs) (P := ScanP) (fun _ _ h => h)
    (fun _ _ ⟨hh, hF, hS, h9⟩ _ hr => ⟨(hr regHp (by decide)).trans hh, (hr xF (by decide)).trans hF,
      by rw [hr xS (by decide)]; exact hS, by rw [hr xS (by decide)]; exact h9⟩)
    (fun _ _ ⟨hh, hF, hS, h9⟩ _ hr hS9 => ⟨(hr regHp (by decide)).trans hh, (hr xF (by decide)).trans hF,
      by omega, by obtain ⟨k, hk⟩ := h9; exact ⟨k + 1, by omega⟩⟩) hbScan
  rw [runIn_sub (spec := spec) w M p (a := o) (b := o + 1) T ⟨le_rfl, by omega⟩] at hc'
  obtain ⟨c1, hc1, hr1⟩ := mem_support_obind hc'
  obtain ⟨hpc1, ⟨hI1, hP1⟩, t1⟩ := hCopy T c0 c1 hpc0 ⟨hI0, rfl, rfl⟩ hc1
  rw [runIn_sub (spec := spec) w M p (a := o + 1) (b := o + 1 + 48) T ⟨by omega, by omega⟩] at hr1
  obtain ⟨c2, hc2, hr2⟩ := mem_support_obind hr1
  obtain ⟨hpc2, ⟨⟨hI2, hH2, hF2, hS2ge, h9⟩, hC12⟩, t2⟩ := hScan T c1 c2 hpc1 ⟨hI1, hP1⟩ hc2
  let S_end := c2.data.regs xS
  have _ := Nat.zero_le ((S_end - S0) / w)
  let BCeil : RAMCfg numRegs → Nat := fun _ => max (h0 + 2 + (S_end - S0) / w + 1) (a + S_end / w + 2)
  let LInv : RAMCfg numRegs → Prop := fun c =>
    SplitInv w dst fp hp0 a ptrs c ∧ c.data.regs regHp = h0 ∧ c.data.regs xD = h0 + 1 ∧
    c.data.regs xE = S_end ∧ S0 ≤ c.data.regs xS ∧ c.data.regs xS ≤ S_end ∧
    9 ∣ (S_end - c.data.regs xS) ∧ c.data.regs xP = c.data.regs xS - S0
  have hPrep : MonoPT (spec := spec) w M p (o + 49) 9
      (fun c => SplitInv w dst fp hp0 a ptrs c ∧ c.data.regs regHp = h0 ∧ c.data.regs xF = S0 ∧ c.data.regs xS = S_end)
      (fun _ c₃ => LInv c₃) BCeil :=
    MonoPT.simple readBytesPrepCode hbPrep (by decide) fun c _ ⟨hI, hh, hF, hSe⟩ _ => by
      have hH := hI.2.2.2.1
      refine ⟨⟨⟨by esimp [readBytesPrepCode, hI.1], by esimp [readBytesPrepCode, hI.2.1],
        by esimp [readBytesPrepCode, hI.2.2.1], by esimp [readBytesPrepCode, hH],
        by esimp [readBytesPrepCode, hh]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact hI.2.2.2.2.1,
        fun off hoff => by have hpt := hI.2.2.2.2.2 off hoff; esimp [readBytesPrepCode, hh]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact ⟨hpt.1, hpt.2.1, by omega⟩⟩,
        by esimp [readBytesPrepCode, hh], by esimp [readBytesPrepCode, hh], by esimp [readBytesPrepCode, hSe],
        by esimp [readBytesPrepCode, hF], by esimp [readBytesPrepCode, hF]; omega,
        by esimp [readBytesPrepCode, hF]; exact h9, by esimp [readBytesPrepCode, hF]⟩, ?_⟩
      tsimp [readBytesPrepCode, hh]; exact ⟨lt_of_lt_of_le (by omega) (le_max_left _ _), lt_of_lt_of_le (by omega) (le_max_left _ _)⟩
  obtain ⟨hbr, hbBody, hj⟩ := blockAt_rawWhile_parts (lb := 36) hbLoop (by simp) (by omega)
  have hLoop := MonoPT.whileLoop (spec := spec) (w := w) (M := M) (Inv := LInv) (B := BCeil) (.eq xS xE) hbr hj
    (fun _ _ h => h) (fun _ _ => rfl)
    (MonoPT.simple (Pre := fun c => LInv c ∧ condHolds c (.eq xS xE) = false) bodyCode hbBody rfl
      fun c _ ⟨⟨hI, hh, hxD, hxE, hSlo, hShi, h9r, hxP⟩, hcnd⟩ _ => by
      have hSlt : c.data.regs xS < S_end := by dsimp only [condHolds] at hcnd; rw [hxE] at hcnd; simp at hcnd; omega
      have hdivS : c.data.regs xS / w ≤ S_end / w := Nat.div_le_div_right (by omega)
      have hdivP : c.data.regs xP / w ≤ (S_end - S0) / w := Nat.div_le_div_right (by omega)
      have hSt := splitRdWrStep_exec (B := BCeil c) [] stepCode c (by decide) (by decide) (fun _ => le_rfl)
        (by decide) (by decide) hI hfp hh hxD
        (lt_of_lt_of_le (by omega) (le_max_right _ _)) (lt_of_lt_of_le (by omega) (le_max_left _ _))
      have hbe : bodyCode = rdCode ++ [] ++ wrCode ++ stepCode := by simp [bodyCode]
      have hxS' : (execs (rdCode ++ [] ++ wrCode ++ stepCode) c).data.regs xS = c.data.regs xS + 9 := by
        rw [execs_append, execs_append, execs_append]; esimp [stepCode]
        have hS1 := hSt.2.2.2.2.2.1; simp only [execs_nil] at hS1
        rw [hS1, execs_preserves (fun i : Fin numRegs => decide (i.val < 11)) rdCode c (by decide) xS (by decide)]
      have hxP' : (execs (rdCode ++ [] ++ wrCode ++ stepCode) c).data.regs xP = c.data.regs xP + 9 := by
        rw [execs_append, execs_append, execs_append]; esimp [stepCode]; exact hSt.2.2.2.2.1
      rw [hbe]
      exact ⟨⟨⟨hSt.1, (hSt.2.1 regHp (by decide) (by decide) (by decide)).trans hh,
        (hSt.2.1 xD (by decide) (by decide) (by decide)).trans hxD,
        (hSt.2.1 xE (by decide) (by decide) (by decide)).trans hxE,
        by omega, by obtain ⟨k, hk⟩ := h9r; omega,
        by rw [hxS']; obtain ⟨k, hk⟩ := h9r; exact ⟨k - 1, by omega⟩, by omega⟩, le_rfl⟩, hSt.2.2.2.2.2.2⟩)
  have hEmit : MonoPT (spec := spec) w M p (o + 96) 17
      (fun c => SplitInv w dst fp hp0 a ptrs c ∧ c.data.regs regHp = h0 ∧ c.data.regs xD = h0 + 1 ∧
        c.data.regs xS = S_end ∧ c.data.regs xP = S_end - S0)
      (fun _ c₅ => SplitInv w dst fp hp0 a ptrs c₅ ∧ c₅.data.regs regHp = h0 ∧
        c₅.data.regs xS = S_end ∧ c₅.data.regs xP = S_end - S0 + 1) BCeil :=
    MonoPT.simple emitFalseCode hbEmit (by decide) fun c _ ⟨hI, hh, hxD, hxS, hxP⟩ _ => by
      have hH := hI.2.2.2.1; unfold emitFalseCode emitFieldCode
      set c0' := exec (.const u3 0) c; set c1' := execs wrCode c0'
      have hc0r : ∀ i : Fin numRegs, i.val < 11 → c0'.data.regs i = c.data.regs i := fun i hi => by
        have hi3 : i ≠ u3 := fun e => by subst e; simp at hi
        simp [c0', exec, set_regs, hi3]
      have hkpW := execs_preserves (fun i : Fin numRegs => decide (i.val < 11)) wrCode c0' (by decide)
      have hregW : ∀ i : Fin numRegs, i.val < 11 → c1'.data.regs i = c.data.regs i := fun i hi =>
        (hkpW i (decide_eq_true hi)).trans (hc0r i hi)
      have hregE : ∀ i : Fin numRegs, i.val < 11 → i ≠ xP →
          (execs (.const u3 0 :: (wrCode ++ [.const u5 1, .bin .add xP xP u5])) c).data.regs i = c.data.regs i := fun i hi hiP => by
        rw [execs_cons, execs_append]; have hi5 : i ≠ u5 := fun e => by subst e; simp at hi
        simp +decide only [execs_cons, execs_nil, exec, set_regs, Function.update_apply, hiP, hi5, ite_false]; exact hregW i hi
      have hmemE : ∀ addr < h0 + 1,
          (execs (.const u3 0 :: (wrCode ++ [.const u5 1, .bin .add xP xP u5])) c).data.mem addr = c.data.mem addr := fun addr ha => by
        rw [execs_cons, execs_append]; simp +decide only [execs_cons, execs_nil, exec, set_mem]
        exact execs_wrCode_mem_lt (c := c0') (by rw [hc0r xD (by decide), hxD]; exact ha)
      refine ⟨⟨splitInv_of_keep hI (hregE regFp (by decide) (by decide)) (hregE xW (by decide) (by decide))
          (hregE xA (by decide) (by decide)) (le_of_eq (hregE regHp (by decide) (by decide)).symm)
          (hmemE _ (by omega)) (fun off hoff => hmemE _ (by have := (hI.2.2.2.2.2 off hoff).1; omega)),
        (hregE regHp (by decide) (by decide)).trans hh, (hregE xS (by decide) (by decide)).trans hxS,
        by change (execs (wrCode ++ [.const u5 1, .bin .add xP xP u5]) c0').data.regs xP = S_end - S0 + 1
           rw [execs_append]; esimp []; rw [hregW xP (by decide), hxP]⟩,
        by simp only [InstrsTouchedBelow, InstrTouchedBelow, true_and]; rw [instrsTouchedBelow_append]
           exact ⟨wrCode_instrsTouchedBelow ((hc0r xW (by decide)).trans hI.2.1) ((hc0r xD (by decide)).trans hxD)
             ((hc0r xP (by decide)).trans hxP) (lt_of_lt_of_le (by omega) (le_max_left _ _)),
             noMemSimpleAll_instrsTouchedBelow _ (by decide) _⟩⟩
  have hPost : MonoPT (spec := spec) w M p (o + 113) 8
      (fun c => SplitInv w dst fp hp0 a ptrs c ∧ c.data.regs regHp = h0 ∧ c.data.regs xS = S_end ∧ c.data.regs xP = S_end - S0 + 1)
      (fun _ c₆ => SplitInv w dst fp hp0 a ptrs c₆ ∧ c₆.data.regs regHp = h0 + 2 + (S_end - S0) / w ∧ c₆.data.regs xS = S_end + 1)
      (SplitCeil w a) :=
    MonoPT.simple readBytesPostCode hbPost (by decide) fun c _ ⟨hI, hh, hxS, hxP⟩ _ => by
      have hm := execs_mem_of_noMemSimpleAll (is := readBytesPostCode) (by decide) c
      have hHp' : (execs readBytesPostCode c).data.regs regHp = h0 + 2 + (S_end - S0) / w := by esimp [readBytesPostCode, hh, hxP, hI.2.1]
      have hS' : (execs readBytesPostCode c).data.regs xS = S_end + 1 := by esimp [readBytesPostCode, hxS]
      exact ⟨⟨splitInv_of_keep hI (by esimp [readBytesPostCode]) (by esimp [readBytesPostCode]) (by esimp [readBytesPostCode])
          (by rw [hHp', hh]; omega) (by rw [hm]) (fun _ _ => by rw [hm]), hHp', hS'⟩,
        noMemSimpleAll_instrsTouchedBelow _ (by decide) _⟩
  rw [runIn_sub (spec := spec) w M p (a := o + 49) (b := o + 49 + 9) T ⟨by omega, by omega⟩] at hr2
  obtain ⟨c3, hc3, hr3⟩ := mem_support_obind hr2
  obtain ⟨hpc3, hL3, t3⟩ := hPrep T c2 c3 (by omega) ⟨hI2, hH2, hF2, rfl⟩ hc3
  rw [runIn_sub (spec := spec) w M p (a := o + 58) (b := o + 58 + 38) T ⟨by omega, by omega⟩] at hr3
  obtain ⟨c4, hc4, hr4⟩ := mem_support_obind hr3
  obtain ⟨hpc4, ⟨hL4, _, hcnd4⟩, t4⟩ := hLoop T c3 c4 (by omega) hL3 hc4
  have hS4 : c4.data.regs xS = S_end := by dsimp only [condHolds] at hcnd4; rw [hL4.2.2.2.1] at hcnd4; simp at hcnd4; exact hcnd4
  rw [runIn_sub (spec := spec) w M p (a := o + 96) (b := o + 96 + 17) T ⟨by omega, by omega⟩] at hr4
  obtain ⟨c5, hc5, hr5⟩ := mem_support_obind hr4
  obtain ⟨hpc5, h5, t5⟩ := hEmit T c4 c5 (by omega) ⟨hL4.1, hL4.2.1, hL4.2.2.1, hS4, by rw [hL4.2.2.2.2.2.2.2, hS4]⟩ hc5
  rw [runIn_sub (spec := spec) w M p (a := o + 113) (b := o + 113 + 8) T ⟨by omega, by omega⟩] at hr5
  obtain ⟨c6, hc6, hr6⟩ := mem_support_obind hr5
  obtain ⟨hpc6, ⟨hI6, hH6, hS6⟩, t6⟩ := hPost T c5 c6 (by omega) h5 hc6
  rw [runIn_out w M p o (o + 121) T c6 (by simp only [InR]; omega)] at hr6
  simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr6; rcases hr6 with rfl
  have hdiv_end : S_end / w ≤ (S_end + 1) / w := Nat.div_le_div_right (by omega)
  have hSC2 : SplitCeil w a c2 ≤ SplitCeil w a c' := splitCeil_mono (by rw [hH2, hH6]; omega) (by rw [hS6]; dsimp only [S_end]; omega)
  have hBC6 : BCeil c5 ≤ SplitCeil w a c' := by dsimp only [BCeil, SplitCeil]; rw [hH6, hS6]; omega
  exact ⟨by omega, ⟨hI6, splitCeil_mono (by rw [hH6]; omega) (by rw [hS6]; omega)⟩,
    (((((t1.mono (le_trans hC12 hSC2)).trans (t2.mono hSC2)).trans (t3.mono hBC6)).trans (t4.mono hBC6)).trans (t5.mono hBC6)).trans t6⟩

/-! ## 2. `readNat`, optional/list/snoc stages, and skip loops -/

private theorem readNat_mono {o dst fp hp0 a : Nat} {ptrs : List Nat} (hb : BlockAt p o (readNatCode o)) :
    MonoInv (spec := spec) w M p o 107 (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a) := by
  obtain ⟨hb1234, hbTail⟩ := blockAt_split_wp 105 hb (by simp)
  obtain ⟨hb123, hbL1⟩ := blockAt_split_wp 73 hb1234 (by simp)
  obtain ⟨hb12, hbP1⟩ := blockAt_split_wp 70 hb123 (by simp)
  obtain ⟨hbInit, hbL4⟩ := blockAt_split_wp 31 hb12 rfl
  obtain ⟨hbIPreRd, hbIA⟩ := blockAt_split_wp 30 hbInit rfl
  obtain ⟨hbIPre, hbIRd⟩ := blockAt_split_wp 11 hbIPreRd rfl
  exact (((((split_noMemKeep (len := 11) natInitPreCode hbIPre rfl).seq (rdCode_mono hbIRd) (by omega)).seq
      (split_noMemKeep (len := 1) _ hbIA rfl) (by omega)).seq
    (MonoInv.rawWhile (spec := spec) (lb := 37) hbL4 (by simp) (by omega) splitInv_goto (fun _ _ => rfl) fun hbB => by
      obtain ⟨hbPreRd, hbA⟩ := blockAt_split_wp 36 hbB rfl; obtain ⟨hbPre, hbRd⟩ := blockAt_split_wp 17 hbPreRd rfl
      exact ((split_bumpS (len := 17) nat4StepPreCode hbPre rfl (by decide) (by decide) fun c => by esimp [nat4StepPreCode]).seq
        (rdCode_mono hbRd) (by omega)).seq (split_noMemKeep (len := 1) _ hbA rfl) (by omega)) (by omega)).seq
    (split_noMemKeep (len := 3) nat1PrepCode hbP1 rfl) (by omega)).seq
    (MonoInv.rawWhile (spec := spec) (lb := 30) hbL1 (by simp) (by omega) splitInv_goto (fun _ _ => rfl) fun hbB => by
      obtain ⟨hbPreRd, hbP⟩ := blockAt_split_wp 27 hbB rfl; obtain ⟨hbPre, hbRd⟩ := blockAt_split_wp 8 hbPreRd rfl
      exact ((split_bumpS (len := 8) nat1StepPreCode hbPre rfl (by decide) (by decide) fun c => by esimp [nat1StepPreCode]).seq
        (rdCode_mono hbRd) (by omega)).seq (split_noMemKeep (len := 3) nat1PrepCode hbP rfl) (by omega)) (by omega)
    |>.seq (split_bumpS (len := 2) _ hbTail rfl (by decide) (by decide) fun c => by esimp []) (by omega)

private theorem readBitToSpine_mono {o dst slot fp hp0 a : Nat} {ptrs : List Nat}
    (hsl : slot < 30) (hnot : slot ∉ ptrs) (hfp : fp + dst < hp0) (hb : BlockAt p o (readBitToSpineCode dst slot)) :
    MonoInv (spec := spec) w M p o 30 (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a) := by
  obtain ⟨hb1, hb2⟩ := blockAt_split_wp 22 hb rfl
  exact (readBit_mono (spec := spec) hb1).seq (storeHp0Off_mono u3 hsl hnot hfp hb2) (by omega)

private theorem readRawToSpine_mono {o shift dst slot fp hp0 a : Nat} {ptrs : List Nat}
    (hsh : shift = 5 ∨ shift = 8) (hsl : slot < 30) (hnot : slot ∉ ptrs) (hfp : fp + dst < hp0)
    (hb : BlockAt p o (readRawToSpineCode shift dst slot o)) :
    MonoInv (spec := spec) w M p o 64 (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a) := by
  obtain ⟨hb1, hb2⟩ := blockAt_split_wp 56 hb (by simp)
  exact (readRawBlob_mono (spec := spec) hsh hfp hb1).seq (storeHp0Off_mono xF hsl hnot hfp hb2) (by omega)

private theorem readOptStage_mono {o le dst slot fp hp0 a : Nat} {ptrs : List Nat}
    {someBuild : List (RAMInstr numRegs)}
    (hlen : someBuild.length = le) (hsl : slot < 30) (hnot : slot ∉ ptrs) (hfp : fp + dst < hp0)
    (hb : BlockAt p o (readBitCode ++ [.const u4 0] ++
      (.branch (.eq u3 u4) (o + le + 25) :: someBuild ++ .jump (o + le + 26) :: [.const u3 0]) ++
      storeHp0OffCode dst u3 slot))
    (hSome : BlockAt p (o + 24) someBuild → MonoInv (spec := spec) w M p (o + 24) le (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a)) :
    MonoInv (spec := spec) w M p o (le + 34) (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a) := by
  obtain ⟨hb123, hbSt⟩ := blockAt_split_wp (le + 26) hb (by simp [hlen]; omega)
  obtain ⟨hb12, hbIte⟩ := blockAt_split_wp 23 hb123 rfl
  obtain ⟨hbRd, hbZ⟩ := blockAt_split_wp 22 hb12 rfl
  exact ((((readBit_mono (spec := spec) hbRd).seq (split_noMemKeep (len := 1) [.const u4 0] hbZ rfl) (by omega)).seq
    (MonoInv.rawIte (spec := spec) (le := le) (lt := 1) hbIte hlen (by omega) (by omega)
      splitInv_goto (fun _ _ => rfl) (fun hE => (hSome (by simpa [Nat.add_assoc] using hE)).off_eq (by omega))
      (fun hT => split_noMemKeep (len := 1) [.const u3 0] hT rfl)) (by omega)).seq
    (storeHp0Off_mono u3 hsl hnot hfp hbSt) (by omega)).len_eq (by omega)

private theorem readRemIdStage_mono {o dst fp hp0 a : Nat} {ptrs : List Nat}
    (hnot : 6 ∉ ptrs) (hfp : fp + dst < hp0) (hb : BlockAt p o (readRemIdStageCode dst o)) :
    MonoInv (spec := spec) w M p o 94 (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a) :=
  readOptStage_mono (le := 60) (by simp [remIdSomeBuildCode]) (by omega) hnot hfp hb fun hbS => by
    obtain ⟨hb1, hb2⟩ := blockAt_split_wp 56 hbS (by simp)
    exact (readRawBlob_mono (spec := spec) (Or.inr rfl) hfp hb1).seq
      (splitAlloc_mono (dh := 1) remIdBoxCode hb2 rfl rfl hfp (fun c => by esimp [remIdBoxCode]) (by decide)
        (fun c addr ha => by simp +decide only [remIdBoxCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true, ite_false]; rw [ite_eq_right (by omega)])
        (fun c _ => by set B := SplitCeil w a (execs remIdBoxCode c)
                       have hBh : c.data.regs regHp + 1 < B := by dsimp only [B, SplitCeil]; esimp [remIdBoxCode]
                       tsimp [remIdBoxCode]; omega)) (by omega)

private theorem readScStage_mono {o dst fp hp0 a : Nat} {ptrs : List Nat}
    (h18 : 18 ∉ ptrs) (h24 : 24 ∉ ptrs) (h25 : 25 ∉ ptrs) (h26 : 26 ∉ ptrs)
    (hfp : fp + dst < hp0) (hb : BlockAt p o (readScStageCode dst o)) :
    MonoInv (spec := spec) w M p o 322 (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a) :=
  readOptStage_mono (le := 288) (by simp [scSomeBuildCode]) (by omega) h18 hfp hb fun hbS => by
    obtain ⟨hb12345, hb6⟩ := blockAt_split_wp 272 hbS (by simp)
    obtain ⟨hb1234, hb5⟩ := blockAt_split_wp 248 hb12345 (by simp)
    obtain ⟨hb123, hb4⟩ := blockAt_split_wp 192 hb1234 (by simp)
    obtain ⟨hb12, hb3⟩ := blockAt_split_wp 128 hb123 (by simp)
    obtain ⟨hb1, hb2⟩ := blockAt_split_wp 64 hb12 (by simp)
    obtain ⟨hb5a, hb5c⟩ := blockAt_split_wp 16 hb5 (by simp); obtain ⟨hb5a1, hb5a2⟩ := blockAt_split_wp 8 hb5a (by simp)
    exact ((((((readRawToSpine_mono (spec := spec) (Or.inr rfl) (by omega) h24 hfp hb1).seq
      (readRawToSpine_mono (Or.inr rfl) (by omega) h25 hfp hb2) (by omega)).seq
      (readRawToSpine_mono (Or.inr rfl) (by omega) h26 hfp hb3) (by omega)).seq
      (readRawBlob_mono (Or.inl rfl) hfp hb4) (by omega)).seq
      (((loadHp0Off_mono xD (by decide) (by decide) (by omega) hfp hb5a1).seq
        (loadHp0Off_mono xE (by decide) (by decide) (by omega) hfp hb5a2) (by omega)).seq
        (loadHp0Off_mono xP (by decide) (by decide) (by omega) hfp hb5c) (by omega)) (by omega)).seq
      (splitAlloc_mono (dh := 7) scAllocCode hb6 rfl rfl hfp (fun c => by esimp [scAllocCode]) (by decide)
        (fun c addr ha => by simp +decide only [scAllocCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true, ite_false]; repeat rw [ite_eq_right (by omega)])
        (fun c _ => by set B := SplitCeil w a (execs scAllocCode c)
                       have hBh : c.data.regs regHp + 7 < B := by dsimp only [B, SplitCeil]; esimp [scAllocCode]
                       tsimp [scAllocCode]; omega)) (by omega))

private theorem readPqStStage_mono {o dst fp hp0 a : Nat} {ptrs : List Nat}
    (hnot : 21 ∉ ptrs) (hfp : fp + dst < hp0) (hb : BlockAt p o (readPqStStageCode dst o)) :
    MonoInv (spec := spec) w M p o 129 (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a) := by
  obtain ⟨hb1, hb2⟩ := blockAt_split_wp 121 hb (by simp)
  exact (readBytesBlob_mono (spec := spec) hfp hb1).seq (storeHp0Off_mono xF (by omega) hnot hfp hb2) (by omega)

private theorem readEpStage_mono {o dst fp hp0 a : Nat} {ptrs : List Nat}
    (hnot : 14 ∉ ptrs) (hfp : fp + dst < hp0) (hb : BlockAt p o (readEpStageCode dst o)) :
    MonoInv (spec := spec) w M p o 115 (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a) := by
  obtain ⟨hb1, hb2⟩ := blockAt_split_wp 107 hb (by simp)
  exact (readNat_mono (spec := spec) hb1).seq (storeHp0Off_mono xD (by omega) hnot hfp hb2) (by omega)

private theorem readCkOpt_mono {o dst fp hp0 a : Nat} {ptrs : List Nat}
    (h25 : 25 ∉ ptrs) (h29 : 29 ∉ ptrs) (hfp : fp + dst < hp0) (hb : BlockAt p o (readCkOptCode dst o)) :
    MonoInv (spec := spec) w M p o 170 (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a) :=
  readOptStage_mono (le := 136) (by simp [ckSomeBuildCode]) (by omega) h25 hfp hb fun hbS => by
    obtain ⟨hb123, hb4⟩ := blockAt_split_wp 128 hbS (by simp)
    obtain ⟨hb12, hb3⟩ := blockAt_split_wp 120 hb123 (by simp)
    obtain ⟨hb1, hb2⟩ := blockAt_split_wp 64 hb12 (by simp)
    exact (((readRawToSpine_mono (spec := spec) (Or.inr rfl) (by omega) h29 hfp hb1).seq
      (readRawBlob_mono (Or.inl rfl) hfp hb2) (by omega)).seq
      (loadHp0Off_mono xD (by decide) (by decide) (by omega) hfp hb3) (by omega)).seq
      (splitAlloc_mono (dh := 3) ckAllocCode hb4 rfl rfl hfp (fun c => by esimp [ckAllocCode]) (by decide)
        (fun c addr ha => by simp +decide only [ckAllocCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true, ite_false]; repeat rw [ite_eq_right (by omega)])
        (fun c _ => by set B := SplitCeil w a (execs ckAllocCode c)
                       have hBh : c.data.regs regHp + 3 < B := by dsimp only [B, SplitCeil]; esimp [ckAllocCode]
                       tsimp [ckAllocCode]; omega)) (by omega)

/-- Shared header-allocation + scratch initialization for `cEpsInit`, `mksInit`, `rcInit`. -/
private theorem listHdrInit_mono {o dst fp hp0 a hdrOff cntOff tailOff : Nat} {ptrs : List Nat}
    (hhdr : hdrOff < 30) (hcnt : cntOff < 30) (htail : tailOff < 30)
    (hcnt_ne : cntOff ≠ hdrOff) (hcnt_not : cntOff ∉ ptrs) (hfp : fp + dst < hp0)
    (hb : BlockAt p o (cEpsAllocHdrCode ++ storeHp0OffCode dst u3 hdrOff ++
      storeHp0OffCode dst xE cntOff ++ storeHp0OffCode dst xD tailOff)) :
    MonoPT (spec := spec) w M p o 31 (SplitInv w dst fp hp0 a ptrs)
      (fun c c' => SplitInv w dst fp hp0 a (tailOff :: hdrOff :: ptrs) c' ∧ SplitCeil w a c ≤ SplitCeil w a c') (SplitCeil w a) := by
  obtain ⟨hb123, hb4⟩ := blockAt_split_wp 23 hb (by simp)
  obtain ⟨hb12, hb3⟩ := blockAt_split_wp 15 hb123 (by simp)
  obtain ⟨hb1, hb2⟩ := blockAt_split_wp 7 hb12 rfl
  have h1 : MonoPT (spec := spec) w M p o 7 (SplitInv w dst fp hp0 a ptrs)
      (fun c c₁ => SplitInv w dst fp hp0 a ptrs c₁ ∧ SplitCeil w a c ≤ SplitCeil w a c₁ ∧
        hp0 + 30 ≤ c₁.data.regs u3 ∧ c₁.data.regs u3 < c₁.data.regs regHp ∧
        hp0 + 30 ≤ c₁.data.regs xD ∧ c₁.data.regs xD < c₁.data.regs regHp) (SplitCeil w a) :=
    MonoPT.simple cEpsAllocHdrCode hb1 rfl fun c _ hI _ => by
      have hH := hI.2.2.2.1; set B := SplitCeil w a (execs cEpsAllocHdrCode c)
      have hHp' : (execs cEpsAllocHdrCode c).data.regs regHp = c.data.regs regHp + 2 := by esimp [cEpsAllocHdrCode]
      have hmem : ∀ addr < c.data.regs regHp, (execs cEpsAllocHdrCode c).data.mem addr = c.data.mem addr := fun addr ha => by
        simp +decide only [cEpsAllocHdrCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true, ite_false]
        repeat rw [ite_eq_right (by omega)]
      have hBh : c.data.regs regHp + 2 < B := by dsimp only [B, SplitCeil]; omega
      exact ⟨⟨splitInv_of_keep hI (by esimp [cEpsAllocHdrCode]) (by esimp [cEpsAllocHdrCode]) (by esimp [cEpsAllocHdrCode])
          (by omega) (hmem _ (by omega)) (fun off hoff => hmem _ (by have := (hI.2.2.2.2.2 off hoff).1; omega)),
        splitCeil_mono (by omega) (by esimp [cEpsAllocHdrCode]),
        by esimp [cEpsAllocHdrCode]; omega, by esimp [cEpsAllocHdrCode],
        by esimp [cEpsAllocHdrCode]; omega, by esimp [cEpsAllocHdrCode]⟩, by change InstrsTouchedBelow B cEpsAllocHdrCode c; tsimp [cEpsAllocHdrCode]; omega⟩
  have h2 := storeHp0Off_ptr_mono (spec := spec) (w := w) (M := M) (a := a) (ptrs := ptrs) u3 (by decide) (by decide) hhdr hfp hb2
  have h3 : MonoPT (spec := spec) w M p (o + 15) 8
      (fun c => SplitInv w dst fp hp0 a (hdrOff :: ptrs) c ∧ hp0 + 30 ≤ c.data.regs xD ∧ c.data.regs xD < c.data.regs regHp)
      (fun c c' => SplitInv w dst fp hp0 a (hdrOff :: ptrs) c' ∧ SplitCeil w a c ≤ SplitCeil w a c' ∧
        hp0 + 30 ≤ c'.data.regs xD ∧ c'.data.regs xD < c'.data.regs regHp) (SplitCeil w a) :=
    MonoPT.simple (storeHp0OffCode dst xE cntOff) hb3 (by simp [storeHp0OffCode, addOff30Code, isSimpleAll, isSimple]) fun c _ ⟨hI, hDL, hDU⟩ _ =>
      let ⟨hmem, _, hreg, hC, hT⟩ := storeHp0Off_exec xE hcnt hfp c hI
      have hnot' : cntOff ∉ hdrOff :: ptrs := by simp [hcnt_ne, hcnt_not]
      ⟨⟨splitInv_of_keep hI (hreg regFp (by decide) (by decide)) (hreg xW (by decide) (by decide))
          (hreg xA (by decide) (by decide)) (le_of_eq (hreg regHp (by decide) (by decide)).symm)
          (hmem _ (by omega)) (fun o' ho' => hmem _ (fun heq => hnot' ((show o' = cntOff by omega) ▸ ho'))),
        hC, by rw [hreg xD (by decide) (by decide)]; exact hDL,
        by rw [hreg xD (by decide) (by decide), hreg regHp (by decide) (by decide)]; exact hDU⟩, hT⟩
  have h4 := storeHp0Off_ptr_mono (spec := spec) (w := w) (M := M) (a := a) (ptrs := hdrOff :: ptrs) xD (by decide) (by decide) htail hfp hb4
  have h12 : MonoPT (spec := spec) w M p o 15 (SplitInv w dst fp hp0 a ptrs)
      (fun c c' => SplitInv w dst fp hp0 a (hdrOff :: ptrs) c' ∧ SplitCeil w a c ≤ SplitCeil w a c' ∧
        hp0 + 30 ≤ c'.data.regs xD ∧ c'.data.regs xD < c'.data.regs regHp) (SplitCeil w a) :=
    MonoPT.seq h1 h2 (by omega) (fun _ _ _ _ _ h => ⟨h.1, h.2.2.1, h.2.2.2.1⟩) (fun _ _ _ _ _ _ h => h.2.1)
      (fun _ _ _ _ _ a' b' => ⟨b'.1, le_trans a'.2.1 b'.2.1,
        by rw [b'.2.2 xD (by decide) (by decide)]; exact a'.2.2.2.2.1,
        by rw [b'.2.2 xD (by decide) (by decide), b'.2.2 regHp (by decide) (by decide)]; exact a'.2.2.2.2.2⟩)
  have h123 : MonoPT (spec := spec) w M p o 23 (SplitInv w dst fp hp0 a ptrs)
      (fun c c' => SplitInv w dst fp hp0 a (hdrOff :: ptrs) c' ∧ SplitCeil w a c ≤ SplitCeil w a c' ∧
        hp0 + 30 ≤ c'.data.regs xD ∧ c'.data.regs xD < c'.data.regs regHp) (SplitCeil w a) :=
    MonoPT.seq h12 h3 (by omega) (fun _ _ _ _ _ h => ⟨h.1, h.2.2.1, h.2.2.2⟩) (fun _ _ _ _ _ _ h => h.2.1)
      (fun _ _ _ _ _ a' b' => ⟨b'.1, le_trans a'.2.1 b'.2.1, b'.2.2.1, b'.2.2.2⟩)
  exact MonoPT.seq h123 h4 (by omega) (fun _ _ _ _ _ h => ⟨h.1, h.2.2.1, h.2.2.2⟩) (fun _ _ _ _ _ _ h => h.2.1)
    (fun _ _ _ _ _ a' b' => ⟨b'.1, le_trans a'.2.1 b'.2.1⟩)

/-- Shared finish-store combinator for `cEpsFinish`, `mksFinish`, `rcFinish`. -/
private theorem finishStore_mono {o dst fp hp0 a hdrOff cntOff : Nat} {ptrs : List Nat}
    (hhdr : hdrOff < 30) (hhdr_in : hdrOff ∈ ptrs) (hcnt : cntOff < 30) (hfp : fp + dst < hp0)
    (hb : BlockAt p o (loadHp0OffCode dst xD hdrOff ++ loadHp0OffCode dst xE cntOff ++ [.store xD xE])) :
    MonoInv (spec := spec) w M p o 17 (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a) := by
  obtain ⟨hb12, hb3⟩ := blockAt_split_wp 16 hb (by simp)
  obtain ⟨hb1, hb2⟩ := blockAt_split_wp 8 hb12 (by simp)
  have h1 : MonoPT (spec := spec) w M p o 8 (SplitInv w dst fp hp0 a ptrs)
      (fun c c₁ => SplitInv w dst fp hp0 a ptrs c₁ ∧ SplitCeil w a c ≤ SplitCeil w a c₁ ∧
        hp0 + 30 ≤ c₁.data.regs xD ∧ c₁.data.regs xD < c₁.data.regs regHp) (SplitCeil w a) :=
    MonoPT.simple _ hb1 (by simp [loadHp0OffCode, addOff30Code, isSimpleAll, isSimple]) fun c _ hI _ =>
      let h := loadHp0Off_exec xD (by decide) (by decide) hhdr hfp c hI
      have hpt := hI.2.2.2.2.2 hdrOff hhdr_in
      ⟨⟨h.1, h.2.1, by rw [h.2.2.1]; exact hpt.2.1,
        by rw [h.2.2.1, h.2.2.2.2.1 regHp (by decide) (by decide)]; exact hpt.2.2⟩, h.2.2.2.2.2⟩
  have h2 : MonoPT (spec := spec) w M p (o + 8) 8
      (fun c => SplitInv w dst fp hp0 a ptrs c ∧ hp0 + 30 ≤ c.data.regs xD ∧ c.data.regs xD < c.data.regs regHp)
      (fun c c₂ => SplitInv w dst fp hp0 a ptrs c₂ ∧ SplitCeil w a c ≤ SplitCeil w a c₂ ∧
        hp0 + 30 ≤ c₂.data.regs xD ∧ c₂.data.regs xD < c₂.data.regs regHp) (SplitCeil w a) :=
    MonoPT.simple _ hb2 (by simp [loadHp0OffCode, addOff30Code, isSimpleAll, isSimple]) fun c _ ⟨hI, hDL, hDU⟩ _ =>
      let h := loadHp0Off_exec xE (by decide) (by decide) hcnt hfp c hI
      ⟨⟨h.1, h.2.1, by rw [h.2.2.2.2.1 xD (by decide) (by decide)]; exact hDL,
        by rw [h.2.2.2.2.1 xD (by decide) (by decide), h.2.2.2.2.1 regHp (by decide) (by decide)]; exact hDU⟩, h.2.2.2.2.2⟩
  have h3 : MonoPT (spec := spec) w M p (o + 16) 1
      (fun c => SplitInv w dst fp hp0 a ptrs c ∧ hp0 + 30 ≤ c.data.regs xD ∧ c.data.regs xD < c.data.regs regHp)
      (fun c c₃ => SplitInv w dst fp hp0 a ptrs c₃ ∧ SplitCeil w a c ≤ SplitCeil w a c₃) (SplitCeil w a) :=
    MonoPT.simple [.store xD xE] hb3 (by decide) fun c _ ⟨hI, hDL, hDU⟩ _ => by
      set B := SplitCeil w a (execs [.store xD xE] c)
      have hBh : c.data.regs regHp < B := by dsimp only [B, SplitCeil]; simp [execs_cons, execs_nil, exec]
      exact ⟨⟨splitInv_of_keep hI (by esimp []) (by esimp []) (by esimp []) (by esimp [])
          (by esimp []; intro heq; omega) (fun off hoff => by have := (hI.2.2.2.2.2 off hoff).1; esimp []; intro heq; omega),
        by dsimp only [B, SplitCeil]; simp [execs_cons, execs_nil, exec]⟩, by change InstrsTouchedBelow B [.store xD xE] c; tsimp []; omega⟩
  have h12 : MonoPT (spec := spec) w M p o 16 (SplitInv w dst fp hp0 a ptrs)
      (fun c c₂ => SplitInv w dst fp hp0 a ptrs c₂ ∧ SplitCeil w a c ≤ SplitCeil w a c₂ ∧
        hp0 + 30 ≤ c₂.data.regs xD ∧ c₂.data.regs xD < c₂.data.regs regHp) (SplitCeil w a) :=
    MonoPT.seq h1 h2 (by omega) (fun _ _ _ _ _ h => ⟨h.1, h.2.2.1, h.2.2.2⟩) (fun _ _ _ _ _ _ h => h.2.1)
      (fun _ _ _ _ _ a' b' => ⟨b'.1, le_trans a'.2.1 b'.2.1, b'.2.2.1, b'.2.2.2⟩)
  exact MonoPT.seq h12 h3 (by omega) (fun _ _ _ _ _ h => ⟨h.1, h.2.2.1, h.2.2.2⟩) (fun _ _ _ _ _ _ h => h.2)
    (fun _ _ _ _ _ a' b' => ⟨b'.1, le_trans a'.2.1 b'.2⟩)

/-- Shared 5-step linked-list `snoc` core combinator for `cEpsSnoc`, `mksSnoc`, and `rcSnoc`. -/
private theorem listSnoc5_mono {o len dst fp hp0 a tailOff cntOff : Nat} {ptrs : List Nat}
    (pR cR : Fin numRegs) (core : List (RAMInstr numRegs))
    (ht : tailOff < 30) (ht_in : tailOff ∈ ptrs) (hc : cntOff < 30) (hc_not : cntOff ∉ ptrs)
    (hfp : fp + dst < hp0)
    (hCore : ∀ c, SplitInv w dst fp hp0 a ptrs c → hp0 + 30 ≤ c.data.regs pR → c.data.regs pR < c.data.regs regHp →
      SplitInv w dst fp hp0 a ptrs (execs core c) ∧ SplitCeil w a c ≤ SplitCeil w a (execs core c) ∧
      hp0 + 30 ≤ (execs core c).data.regs pR ∧ (execs core c).data.regs pR < (execs core c).data.regs regHp ∧
      InstrsTouchedBelow (SplitCeil w a (execs core c)) core c)
    (hb : BlockAt p o (loadHp0OffCode dst pR tailOff ++ loadHp0OffCode dst cR cntOff ++ core ++
      storeHp0OffCode dst pR tailOff ++ storeHp0OffCode dst cR cntOff))
    (hpK : splitKeepRegs pR = false := by decide) (hcK : splitKeepRegs cR = false := by decide)
    (hp1 : pR ≠ u1 := by decide) (hp4 : pR ≠ u4 := by decide) (hc4 : cR ≠ u4 := by decide)
    (hcp : pR ≠ cR := by decide) (hl : core.length = len := by rfl) (hs : isSimpleAll core = true := by decide) :
    MonoInv (spec := spec) w M p o (len + 32) (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a) := by
  have hpHp : regHp ≠ pR := fun e => by rw [← e] at hpK; exact absurd hpK (by decide)
  have hcHp : regHp ≠ cR := fun e => by rw [← e] at hcK; exact absurd hcK (by decide)
  obtain ⟨hb1234, hb5⟩ := blockAt_split_wp (len + 24) hb (by simp [hl]; omega)
  obtain ⟨hb123, hb4⟩ := blockAt_split_wp (len + 16) hb1234 (by simp [hl]; omega)
  obtain ⟨hb12, hb3⟩ := blockAt_split_wp 16 hb123 (by simp)
  obtain ⟨hb1, hb2⟩ := blockAt_split_wp 8 hb12 (by simp)
  have h1 : MonoPT (spec := spec) w M p o 8 (SplitInv w dst fp hp0 a ptrs)
      (fun c c₁ => SplitInv w dst fp hp0 a ptrs c₁ ∧ SplitCeil w a c ≤ SplitCeil w a c₁ ∧
        hp0 + 30 ≤ c₁.data.regs pR ∧ c₁.data.regs pR < c₁.data.regs regHp) (SplitCeil w a) :=
    MonoPT.simple _ hb1 (by simp [loadHp0OffCode, addOff30Code, isSimpleAll, isSimple]) fun c _ hI _ =>
      let h := loadHp0Off_exec pR hpK hp4 ht hfp c hI; have hpt := hI.2.2.2.2.2 tailOff ht_in
      ⟨⟨h.1, h.2.1, by rw [h.2.2.1]; exact hpt.2.1, by rw [h.2.2.1, h.2.2.2.2.1 regHp hpHp (by decide)]; exact hpt.2.2⟩, h.2.2.2.2.2⟩
  have h2 : MonoPT (spec := spec) w M p (o + 8) 8
      (fun c => SplitInv w dst fp hp0 a ptrs c ∧ hp0 + 30 ≤ c.data.regs pR ∧ c.data.regs pR < c.data.regs regHp)
      (fun c c₂ => SplitInv w dst fp hp0 a ptrs c₂ ∧ SplitCeil w a c ≤ SplitCeil w a c₂ ∧
        hp0 + 30 ≤ c₂.data.regs pR ∧ c₂.data.regs pR < c₂.data.regs regHp) (SplitCeil w a) :=
    MonoPT.simple _ hb2 (by simp [loadHp0OffCode, addOff30Code, isSimpleAll, isSimple]) fun c _ ⟨hI, hL, hU⟩ _ =>
      let h := loadHp0Off_exec cR hcK hc4 hc hfp c hI
      ⟨⟨h.1, h.2.1, by rw [h.2.2.2.2.1 pR hcp hp4]; exact hL,
        by rw [h.2.2.2.2.1 pR hcp hp4, h.2.2.2.2.1 regHp hcHp (by decide)]; exact hU⟩, h.2.2.2.2.2⟩
  have h3 : MonoPT (spec := spec) w M p (o + 16) len
      (fun c => SplitInv w dst fp hp0 a ptrs c ∧ hp0 + 30 ≤ c.data.regs pR ∧ c.data.regs pR < c.data.regs regHp)
      (fun c c₃ => SplitInv w dst fp hp0 a ptrs c₃ ∧ SplitCeil w a c ≤ SplitCeil w a c₃ ∧
        hp0 + 30 ≤ c₃.data.regs pR ∧ c₃.data.regs pR < c₃.data.regs regHp) (SplitCeil w a) :=
    (MonoPT.simple core hb3 hs fun c _ ⟨hI, hL, hU⟩ _ =>
      let ⟨h1', h2', h3', h4', h5'⟩ := hCore c hI hL hU; ⟨⟨h1', h2', h3', h4'⟩, h5'⟩).len_eq hl
  have h4 : MonoPT (spec := spec) w M p (o + (len + 16)) 8
      (fun c => SplitInv w dst fp hp0 a ptrs c ∧ hp0 + 30 ≤ c.data.regs pR ∧ c.data.regs pR < c.data.regs regHp)
      (fun c c' => SplitInv w dst fp hp0 a ptrs c' ∧ SplitCeil w a c ≤ SplitCeil w a c') (SplitCeil w a) :=
    (storeHp0Off_ptr_mono (spec := spec) (w := w) (M := M) (a := a) (ptrs := ptrs) pR hp1 hp4 ht hfp hb4).mono
      (fun _ _ h => h) (fun _ _ _ _ _ h => ⟨splitInv_sub h.1 (fun _ hx => List.mem_cons_of_mem _ hx), h.2.1⟩) (fun _ _ _ _ _ _ => le_rfl)
  have h5 := storeHp0Off_mono (spec := spec) (w := w) (M := M) (a := a) (ptrs := ptrs) cR hc hc_not hfp hb5
  have h12 : MonoPT (spec := spec) w M p o 16 (SplitInv w dst fp hp0 a ptrs)
      (fun c c₂ => SplitInv w dst fp hp0 a ptrs c₂ ∧ SplitCeil w a c ≤ SplitCeil w a c₂ ∧
        hp0 + 30 ≤ c₂.data.regs pR ∧ c₂.data.regs pR < c₂.data.regs regHp) (SplitCeil w a) :=
    MonoPT.seq h1 h2 (by omega) (fun _ _ _ _ _ h => ⟨h.1, h.2.2.1, h.2.2.2⟩) (fun _ _ _ _ _ _ h => h.2.1)
      (fun _ _ _ _ _ a' b' => ⟨b'.1, le_trans a'.2.1 b'.2.1, b'.2.2.1, b'.2.2.2⟩)
  have h123 : MonoPT (spec := spec) w M p o (16 + len) (SplitInv w dst fp hp0 a ptrs)
      (fun c c₃ => SplitInv w dst fp hp0 a ptrs c₃ ∧ SplitCeil w a c ≤ SplitCeil w a c₃ ∧
        hp0 + 30 ≤ c₃.data.regs pR ∧ c₃.data.regs pR < c₃.data.regs regHp) (SplitCeil w a) :=
    MonoPT.seq h12 h3 (by omega) (fun _ _ _ _ _ h => ⟨h.1, h.2.2.1, h.2.2.2⟩) (fun _ _ _ _ _ _ h => h.2.1)
      (fun _ _ _ _ _ a' b' => ⟨b'.1, le_trans a'.2.1 b'.2.1, b'.2.2.1, b'.2.2.2⟩)
  have h1234 : MonoInv (spec := spec) w M p o (16 + len + 8) (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a) :=
    MonoPT.seq h123 h4 (by omega) (fun _ _ _ _ _ h => ⟨h.1, h.2.2.1, h.2.2.2⟩) (fun _ _ _ _ _ _ h => h.2)
      (fun _ _ _ _ _ a' b' => ⟨b'.1, le_trans a'.2.1 b'.2⟩)
  exact (MonoInv.seq h1234 h5 (by omega)).len_eq (by omega)

/-- Shared `init + chk + rawWhile(body) + finish` list-stage combinator. -/
private theorem listStage_mono {o lc lb lf dst fp hp0 a hdrOff cntOff tailOff : Nat} {ptrs : List Nat}
    {cnd : RAMCond numRegs} {chk body fin : List (RAMInstr numRegs)}
    (hhdr : hdrOff < 30) (hcnt : cntOff < 30) (htail : tailOff < 30)
    (hcnt_ne : cntOff ≠ hdrOff) (hcnt_not : cntOff ∉ ptrs) (hfp : fp + dst < hp0)
    (hb : BlockAt p o ((cEpsAllocHdrCode ++ storeHp0OffCode dst u3 hdrOff ++
      storeHp0OffCode dst xE cntOff ++ storeHp0OffCode dst xD tailOff) ++ chk ++
      (.branch cnd (o + (31 + lc) + lb + 2) :: (body ++ [.jump (o + (31 + lc))])) ++ fin))
    (hlc : chk.length = lc) (hlb : body.length = lb)
    (hChk : BlockAt p (o + 31) chk → MonoInv (spec := spec) w M p (o + 31) lc (SplitInv w dst fp hp0 a (tailOff :: hdrOff :: ptrs)) (SplitCeil w a))
    (hBody : BlockAt p (o + (31 + lc) + 1) body → MonoInv (spec := spec) w M p (o + (31 + lc) + 1) lb (SplitInv w dst fp hp0 a (tailOff :: hdrOff :: ptrs)) (SplitCeil w a))
    (hFin : BlockAt p (o + (31 + lc + (lb + 2))) fin → MonoInv (spec := spec) w M p (o + (31 + lc + (lb + 2))) lf (SplitInv w dst fp hp0 a (tailOff :: hdrOff :: ptrs)) (SplitCeil w a)) :
    MonoInv (spec := spec) w M p o (31 + lc + (lb + 2) + lf) (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a) := by
  obtain ⟨hb123, hbFin⟩ := blockAt_split_wp (31 + lc + (lb + 2)) hb (by simp [hlc, hlb]; omega)
  obtain ⟨hb12, hbLoop⟩ := blockAt_split_wp (31 + lc) hb123 (by simp [hlc]; omega)
  obtain ⟨hbHdr, hbChk⟩ := blockAt_split_wp 31 hb12 (by simp)
  have h1 := listHdrInit_mono (spec := spec) (w := w) (M := M) (a := a) (ptrs := ptrs) hhdr hcnt htail hcnt_ne hcnt_not hfp hbHdr
  have h2 := hChk hbChk
  have h3 := MonoInv.rawWhile (spec := spec) (lb := lb) hbLoop hlb (by omega) splitInv_goto (fun _ _ => rfl) hBody
  have h4 := hFin hbFin
  have h234 := (h2.seq h3 (by omega)).seq h4 (by omega)
  exact (MonoPT.seq h1 h234 (by omega) (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h.2)
    (fun _ _ _ _ _ a' b' => ⟨splitInv_sub b'.1 (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)), le_trans a'.2 b'.2⟩)).len_eq (by omega)

private theorem cEpsSnoc_mono {o dst fp hp0 a : Nat} (hfp : fp + dst < hp0) (hb : BlockAt p o (cEpsSnocCode dst)) :
    MonoInv (spec := spec) w M p o 42 (SplitInv w dst fp hp0 a [28, 16]) (SplitCeil w a) :=
  listSnoc5_mono (ptrs := [28, 16]) (tailOff := 28) (cntOff := 27) xE xF cEpsSnocCoreCode
    (by omega) (by simp) (by omega) (by decide) hfp
    (fun c hI hL hU => by
      have hH := hI.2.2.2.1; set B := SplitCeil w a (execs cEpsSnocCoreCode c)
      have hHp' : (execs cEpsSnocCoreCode c).data.regs regHp = c.data.regs regHp + 2 := by esimp [cEpsSnocCoreCode]
      have hmem : ∀ addr < hp0 + 30, (execs cEpsSnocCoreCode c).data.mem addr = c.data.mem addr := fun addr ha => by
        simp +decide only [cEpsSnocCoreCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true, ite_false]
        repeat rw [ite_eq_right (by omega)]
      have hBh : c.data.regs regHp + 2 < B := by dsimp only [B, SplitCeil]; omega
      exact ⟨splitInv_of_keep hI (by esimp [cEpsSnocCoreCode]) (by esimp [cEpsSnocCoreCode]) (by esimp [cEpsSnocCoreCode])
        (by omega) (hmem _ (by omega)) (fun off hoff => hmem _ (by have := (hI.2.2.2.2.2 off hoff).1; omega)),
        splitCeil_mono (by omega) (by esimp [cEpsSnocCoreCode]), by esimp [cEpsSnocCoreCode]; omega,
        by esimp [cEpsSnocCoreCode], by change InstrsTouchedBelow B cEpsSnocCoreCode c; tsimp [cEpsSnocCoreCode]; omega⟩) hb

private theorem readCEpsStage_mono {o dst fp hp0 a : Nat} (hfp : fp + dst < hp0) (hb : BlockAt p o (readCEpsStageCode dst o)) :
    MonoInv (spec := spec) w M p o 247 (SplitInv w dst fp hp0 a []) (SplitCeil w a) :=
  (listStage_mono (spec := spec) (ptrs := []) (hdrOff := 16) (cntOff := 27) (tailOff := 28)
    (lc := 22) (lb := 173) (lf := 19) (by omega) (by omega) (by omega) (by omega) (by simp) hfp
    (by simpa [readCEpsStageCode, InlineGhostStateSplit.cEpsInitCode, InlineGhostStateSplit.cEpsLoop,
      show o + 53 = o + (31 + 22) by omega, show o + 228 = o + (31 + 22) + 173 + 2 by omega, List.append_assoc] using hb)
    rfl (by simp) skipTagCheck_mono
    (fun hbB => by
      obtain ⟨hb123, hb4⟩ := blockAt_split_wp 151 hbB (by simp)
      obtain ⟨hb12', hb3⟩ := blockAt_split_wp 109 hb123 (by simp); obtain ⟨hb1, hb2⟩ := blockAt_split_wp 2 hb12' rfl
      exact (((split_bumpS (len := 2) _ hb1 rfl (by decide) (by decide) fun c => by esimp []).seq
        (readNat_mono (by simpa [Nat.add_assoc] using hb2)) (by omega)).seq (cEpsSnoc_mono hfp hb3) (by omega)).seq (skipTagCheck_mono hb4) (by omega))
    (fun hbFin => by
      have hbFin' : BlockAt p (o + (31 + 22 + (173 + 2)))
          ([.const u5 1, .bin .add xS xS u5] ++ (loadHp0OffCode dst xD 16 ++ loadHp0OffCode dst xE 27 ++ [.store xD xE])) := by
        simpa [cEpsFinishCode, List.append_assoc] using hbFin
      obtain ⟨hbF1, hbF2⟩ := blockAt_split_wp 2 hbFin' rfl
      exact (split_bumpS (len := 2) _ hbF1 rfl (by decide) (by decide) fun c => by esimp []).seq
        (finishStore_mono (by omega) (by simp) (by omega) hfp hbF2) (by omega))).len_eq (by omega)

private theorem mksSnoc_mono {o dst fp hp0 a : Nat} (hfp : fp + dst < hp0) (hb : BlockAt p o (mksSnocCode dst)) :
    MonoInv (spec := spec) w M p o 53 (SplitInv w dst fp hp0 a [28, 26, 23, 20]) (SplitCeil w a) := by
  have hb' : BlockAt p o (loadHp0OffCode dst xD 29 ++ (loadHp0OffCode dst xE 28 ++ loadHp0OffCode dst xP 27 ++
      mksSnocCoreCode ++ storeHp0OffCode dst xE 28 ++ storeHp0OffCode dst xP 27)) := by
    simpa [mksSnocCode, List.append_assoc] using hb
  obtain ⟨hb1, hbRest⟩ := blockAt_split_wp 8 hb' (by simp)
  exact (loadHp0Off_mono (spec := spec) xD (by decide) (by decide) (by omega) hfp hb1).seq
    (listSnoc5_mono (ptrs := [28, 26, 23, 20]) (tailOff := 28) (cntOff := 27) xE xP mksSnocCoreCode
      (by omega) (by simp) (by omega) (by decide) hfp
      (fun c hI hL hU => by
        have hH := hI.2.2.2.1; set B := SplitCeil w a (execs mksSnocCoreCode c)
        have hHp' : (execs mksSnocCoreCode c).data.regs regHp = c.data.regs regHp + 4 := by esimp [mksSnocCoreCode]
        have hmem : ∀ addr < hp0 + 30, (execs mksSnocCoreCode c).data.mem addr = c.data.mem addr := fun addr ha => by
          simp +decide only [mksSnocCoreCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true, ite_false]
          repeat rw [ite_eq_right (by omega)]
        have hBh : c.data.regs regHp + 4 < B := by dsimp only [B, SplitCeil]; omega
        exact ⟨splitInv_of_keep hI (by esimp [mksSnocCoreCode]) (by esimp [mksSnocCoreCode]) (by esimp [mksSnocCoreCode])
          (by omega) (hmem _ (by omega)) (fun off hoff => hmem _ (by have := (hI.2.2.2.2.2 off hoff).1; omega)),
          splitCeil_mono (by omega) (by esimp [mksSnocCoreCode]), by esimp [mksSnocCoreCode]; omega,
          by esimp [mksSnocCoreCode], by change InstrsTouchedBelow B mksSnocCoreCode c; tsimp [mksSnocCoreCode]; omega⟩) hbRest) (by omega)

private theorem readMks_mono {o dst fp hp0 a : Nat} (hfp : fp + dst < hp0) (hb : BlockAt p o (readMksCode dst o)) :
    MonoInv (spec := spec) w M p o 325 (SplitInv w dst fp hp0 a [23, 20]) (SplitCeil w a) :=
  (listStage_mono (spec := spec) (ptrs := [23, 20]) (hdrOff := 26) (cntOff := 27) (tailOff := 28)
    (lc := 22) (lb := 251) (lf := 19) (by omega) (by omega) (by omega) (by omega) (by decide) hfp
    (by simpa [readMksCode, InlineGhostStateSplit.mksInitCode, InlineGhostStateSplit.mksLoop,
      show o + 53 = o + (31 + 22) by omega, show o + 306 = o + (31 + 22) + 251 + 2 by omega, List.append_assoc] using hb)
    rfl (by simp) skipTagCheck_mono
    (fun hbB => by
      obtain ⟨hb12345, hb6⟩ := blockAt_split_wp 229 hbB (by simp)
      obtain ⟨hb1234, hb5⟩ := blockAt_split_wp 176 hb12345 (by simp)
      obtain ⟨hb123, hb4⟩ := blockAt_split_wp 120 hb1234 (by simp)
      obtain ⟨hb12', hb3⟩ := blockAt_split_wp 112 hb123 (by simp); obtain ⟨hb1, hb2⟩ := blockAt_split_wp 2 hb12' rfl
      exact (((((split_bumpS (len := 2) _ hb1 rfl (by decide) (by decide) fun c => by esimp []).seq
        (readSeedKey_mono hfp (by simpa [Nat.add_assoc] using hb2)) (by omega)).seq
        (storeHp0Off_mono xF (by omega) (by decide) hfp hb3) (by omega)).seq
        (readRawBlob_mono (Or.inl rfl) hfp (by simpa [Nat.add_assoc] using hb4)) (by omega)).seq
        (mksSnoc_mono hfp hb5) (by omega)).seq (skipTagCheck_mono hb6) (by omega))
    (fun hbFin => by
      have hbFin' : BlockAt p (o + (31 + 22 + (251 + 2)))
          ([.const u5 1, .bin .add xS xS u5] ++ (loadHp0OffCode dst xD 26 ++ loadHp0OffCode dst xE 27 ++ [.store xD xE])) := by
        simpa [mksFinishCode, List.append_assoc] using hbFin
      obtain ⟨hbF1, hbF2⟩ := blockAt_split_wp 2 hbFin' rfl
      exact (split_bumpS (len := 2) _ hbF1 rfl (by decide) (by decide) fun c => by esimp []).seq
        (finishStore_mono (by omega) (by simp) (by omega) hfp hbF2) (by omega))).len_eq (by omega)

private theorem rcCheck_mono {o dst fp hp0 a : Nat} {ptrs : List Nat} (hfp : fp + dst < hp0)
    (hb : BlockAt p o (rcCheckCode dst)) :
    MonoInv (spec := spec) w M p o 34 (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a) := by
  obtain ⟨hb12, hb3⟩ := blockAt_split_wp 30 hb (by simp); obtain ⟨hb1, hb2⟩ := blockAt_split_wp 22 hb12 rfl
  exact ((skipTagCheck_mono (spec := spec) hb1).seq (loadHp0Off_mono xD (by decide) (by decide) (by omega) hfp hb2) (by omega)).seq
    (split_noMemKeep (len := 4) rcCheckTailCode hb3 rfl) (by omega)

private theorem rcSnoc_mono {o dst fp hp0 a : Nat} (hfp : fp + dst < hp0) (hb : BlockAt p o (rcSnocCode dst)) :
    MonoInv (spec := spec) w M p o 73 (SplitInv w dst fp hp0 a [23, 20]) (SplitCeil w a) := by
  have hb' : BlockAt p o ((loadHp0OffCode dst xD 24 ++ loadHp0OffCode dst xE 25 ++ loadHp0OffCode dst xP 26) ++
      (loadHp0OffCode dst xF 23 ++ loadHp0OffCode dst u5 22 ++ rcSnocCoreCode ++
       storeHp0OffCode dst xF 23 ++ storeHp0OffCode dst u5 22)) := by
    simpa [rcSnocCode, List.append_assoc] using hb
  obtain ⟨hb123, hbRest⟩ := blockAt_split_wp 24 hb' (by simp)
  obtain ⟨hb12, hb3⟩ := blockAt_split_wp 16 hb123 (by simp); obtain ⟨hb1, hb2⟩ := blockAt_split_wp 8 hb12 (by simp)
  exact (((loadHp0Off_mono (spec := spec) xD (by decide) (by decide) (by omega) hfp hb1).seq
      (loadHp0Off_mono xE (by decide) (by decide) (by omega) hfp hb2) (by omega)).seq
      (loadHp0Off_mono xP (by decide) (by decide) (by omega) hfp hb3) (by omega)).seq
    (listSnoc5_mono (ptrs := [23, 20]) (tailOff := 23) (cntOff := 22) xF u5 rcSnocCoreCode
      (by omega) (by simp) (by omega) (by decide) hfp
      (fun c hI hL hU => by
        have hH := hI.2.2.2.1; set B := SplitCeil w a (execs rcSnocCoreCode c)
        have hHp' : (execs rcSnocCoreCode c).data.regs regHp = c.data.regs regHp + 6 := by esimp [rcSnocCoreCode]
        have hmem : ∀ addr < hp0 + 30, (execs rcSnocCoreCode c).data.mem addr = c.data.mem addr := fun addr ha => by
          simp +decide only [rcSnocCoreCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true, ite_false]
          repeat rw [ite_eq_right (by omega)]
        have hBh : c.data.regs regHp + 6 < B := by dsimp only [B, SplitCeil]; omega
        exact ⟨splitInv_of_keep hI (by esimp [rcSnocCoreCode]) (by esimp [rcSnocCoreCode]) (by esimp [rcSnocCoreCode])
          (by omega) (hmem _ (by omega)) (fun off hoff => hmem _ (by have := (hI.2.2.2.2.2 off hoff).1; omega)),
          splitCeil_mono (by omega) (by esimp [rcSnocCoreCode]), by esimp [rcSnocCoreCode]; omega,
          by esimp [rcSnocCoreCode], by change InstrsTouchedBelow B rcSnocCoreCode c; tsimp [rcSnocCoreCode]; omega⟩) hbRest) (by omega)

private theorem readRcsTake5_mono {o dst fp hp0 a : Nat} (hfp : fp + dst < hp0) (hb : BlockAt p o (readRcsTake5Code dst o)) :
    MonoInv (spec := spec) w M p o 752 (SplitInv w dst fp hp0 a []) (SplitCeil w a) := by
  have hb' : BlockAt p o ((cEpsAllocHdrCode ++ storeHp0OffCode dst u3 20 ++
      storeHp0OffCode dst xE 22 ++ storeHp0OffCode dst xD 23) ++ rcCheckCode dst ++
      (.branch (.eq u3 u4) (o + (31 + 34) + 668 + 2) :: (InlineGhostStateSplit.rcBodyCode dst (o + (31 + 34) + 1) ++ [.jump (o + (31 + 34))])) ++
      InlineGhostStateSplit.rcFinishCode dst) := by
    simpa [readRcsTake5Code, InlineGhostStateSplit.rcInitCode, InlineGhostStateSplit.rcLoop,
      show o + 65 = o + (31 + 34) by omega, show o + 735 = o + (31 + 34) + 668 + 2 by omega, List.append_assoc] using hb
  exact (listStage_mono (spec := spec) (ptrs := []) (hdrOff := 20) (cntOff := 22) (tailOff := 23)
    (lc := 34) (lb := 668) (lf := 17) (by omega) (by omega) (by omega) (by omega) (by simp) hfp hb'
    (by simp) (by simp) (rcCheck_mono hfp)
    (fun hbB => by
      obtain ⟨hb12345, hb6⟩ := blockAt_split_wp 634 hbB (by simp)
      obtain ⟨hb1234, hb5⟩ := blockAt_split_wp 561 hb12345 (by simp)
      obtain ⟨hb123, hb4⟩ := blockAt_split_wp 236 hb1234 (by simp)
      obtain ⟨hb12', hb3⟩ := blockAt_split_wp 66 hb123 (by simp); obtain ⟨hb1, hb2⟩ := blockAt_split_wp 2 hb12' rfl
      exact (((((split_bumpS (len := 2) _ hb1 rfl (by decide) (by decide) fun c => by esimp []).seq
        (readRawToSpine_mono (slot := 24) (Or.inr rfl) (by omega) (by decide) hfp (by simpa [Nat.add_assoc] using hb2)) (by omega)).seq
        (readCkOpt_mono (by decide) (by decide) hfp (by simpa [Nat.add_assoc] using hb3)) (by omega)).seq
        (readMks_mono hfp (by simpa [Nat.add_assoc] using hb4)) (by omega)).seq
        (rcSnoc_mono hfp hb5) (by omega)).seq (rcCheck_mono hfp hb6) (by omega))
    (fun hbFin => finishStore_mono (by omega) (by simp) (by omega) hfp hbFin)).len_eq (by omega)

private theorem skipMks_mono {o dst fp hp0 a : Nat} {ptrs : List Nat} (hb : BlockAt p o (skipMksCode o)) :
    MonoInv (spec := spec) w M p o 104 (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a) := by
  obtain ⟨hb12, hb3⟩ := blockAt_split_wp 102 hb (by simp); obtain ⟨hb1, hb2⟩ := blockAt_split_wp 22 hb12 rfl
  exact ((skipTagCheck_mono (spec := spec) hb1).seq
    (MonoInv.rawWhile (spec := spec) (lb := 78) hb2 (by simp) (by omega) splitInv_goto (fun _ _ => rfl) fun hbB => by
      obtain ⟨hbA123, hbA4⟩ := blockAt_split_wp 56 hbB (by simp)
      obtain ⟨hbA12, hbA3⟩ := blockAt_split_wp 52 hbA123 (by simp); obtain ⟨hbA1, hbA2⟩ := blockAt_split_wp 2 hbA12 rfl
      exact (((split_bumpS (len := 2) _ hbA1 rfl (by decide) (by decide) fun c => by esimp []).seq
        (skipBytesTail_mono hbA2) (by omega)).seq
        (split_bumpS (len := 4) skipMkCtrCode hbA3 rfl (by decide) (by decide) fun c => by esimp [skipMkCtrCode]) (by omega)).seq
        (skipTagCheck_mono hbA4) (by omega)) (by omega)).seq
    (split_bumpS (len := 2) _ hb3 rfl (by decide) (by decide) fun c => by esimp []) (by omega)

private theorem skipRcTail_mono {o dst fp hp0 a : Nat} {ptrs : List Nat} (hb : BlockAt p o (skipRcTailCode o)) :
    MonoInv (spec := spec) w M p o 184 (SplitInv w dst fp hp0 a ptrs) (SplitCeil w a) := by
  obtain ⟨hb12, hb3⟩ := blockAt_split_wp 182 hb (by simp); obtain ⟨hb1, hb2⟩ := blockAt_split_wp 22 hb12 rfl
  exact ((skipTagCheck_mono (spec := spec) hb1).seq
    (MonoInv.rawWhile (spec := spec) (lb := 158) hb2 (by simp) (by omega) splitInv_goto (fun _ _ => rfl) fun hbB => by
      obtain ⟨hbA1234, hbA5⟩ := blockAt_split_wp 136 hbB (by simp)
      obtain ⟨hbA123, hbA4⟩ := blockAt_split_wp 32 hbA1234 (by simp)
      obtain ⟨hbA12, hbA3⟩ := blockAt_split_wp 27 hbA123 (by simp); obtain ⟨hbA1, hbA2⟩ := blockAt_split_wp 5 hbA12 rfl
      exact ((((split_bumpS (len := 5) skipRcSrkCode hbA1 rfl (by decide) (by decide) fun c => by esimp [skipRcSrkCode]).seq
        (readBit_mono hbA2) (by omega)).seq
        (split_bumpS (len := 5) skipRcCkRestCode hbA3 rfl (by decide) (by decide) fun c => by esimp [skipRcCkRestCode]) (by omega)).seq
        (skipMks_mono hbA4) (by omega)).seq (skipTagCheck_mono hbA5) (by omega)) (by omega)).seq
    (split_bumpS (len := 2) _ hb3 rfl (by decide) (by decide) fun c => by esimp []) (by omega)

private theorem readRcsStage_mono {o dst fp hp0 a : Nat} (hfp : fp + dst < hp0) (hb : BlockAt p o (readRcsStageCode dst o)) :
    MonoInv (spec := spec) w M p o 936 (SplitInv w dst fp hp0 a []) (SplitCeil w a) := by
  obtain ⟨hb1, hb2⟩ := blockAt_split_wp 752 hb (by simp)
  exact (readRcsTake5_mono (spec := spec) hfp hb1).seq (skipRcTail_mono hb2) (by omega)

end MonoSplit

/-! ## 3. `ghostStateSplitFin_exitsTouched` & `OKT` entries -/

section TopLevel

private theorem encode_bytes_len (bs : List (BitVec 8)) : (BitCodec.encode bs).length = 9 * bs.length + 1 := by
  rw [encodeList_eq_flatMap]; simp; omega

private theorem prefix_seg_getElem (bs_all pre seg suf : List Bool) (heq : bs_all = pre ++ seg ++ suf)
    {t : Nat} (ht : t < seg.length) : bs_all[pre.length + t]'(by rw [heq]; simp; omega) = seg[t]'ht := by
  have hg : bs_all[pre.length + t]'(by rw [heq]; simp; omega) = (pre ++ seg ++ suf)[pre.length + t]'(by simp; omega) := by congr 1
  rw [hg, List.getElem_append_left (by simp; omega), List.getElem_append_right (Nat.le_add_right _ _)]; simp

private theorem readSt_splitInv {w dst fp hp0 a q0 : Nat} {m0 : Nat → Nat} {bs_all : List Bool}
    {S : Nat} {c : RAMCfg numRegs} (h : ReadSt w dst fp hp0 a m0 q0 bs_all S c) : SplitInv w dst fp hp0 a [] c :=
  ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.1, h.2.2.2.2.2.2.2.2.1, fun _ hm => nomatch hm⟩

private theorem readSt_ceil_le {w dst fp hp0 a q0 B0 : Nat} {m0 : Nat → Nat} {bs_all : List Bool}
    {S : Nat} {c : RAMCfg numRegs} (hw : 0 < w) (h : ReadSt w dst fp hp0 a m0 q0 bs_all S c)
    (hS : S ≤ bs_all.length) (hH : c.data.regs regHp + 1 ≤ B0) (hB : hp0 + 30 ≤ B0) : SplitCeil w a c ≤ B0 := by
  have hS_eq := h.2.2.2.2.2.2.2.1; have ha_hp0 := h.2.2.2.2.2.2.2.2.2.2.2.1
  have hdiv : S / w ≤ wordsFor w bs_all.length := le_trans (Nat.div_le_div_right hS) (div_le_wordsFor hw)
  unfold SplitCeil; rw [hS_eq]; omega

private theorem splitSetup_pt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs} (o dst : Nat) (hb : BlockAt p o (splitSetupCode w dst))
    (fp hp0 hb_base g_ptr q0 B0 : Nat) (m0 : Nat → Nat) (bs_all : List Bool)
    (hw : 16 ≤ w) (hfp_hb : fp + dst + 2 ≤ hb_base) (hblob : BlobAt w m0 hb_base hp0 g_ptr bs_all)
    (hslot1 : m0 (fp + (dst + 1)) = g_ptr) (hfh0 : Fits w (hp0 + 30)) (hB_hp0 : hp0 + 30 ≤ B0) :
    BlockPostTouched (spec := spec) w M p o 20
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp0 ∧ c.data.mem = m0)
      (fun _ c' => ReadSt w dst fp hp0 (g_ptr + 1) m0 q0 bs_all 0 c' ∧ c'.data.regs regHp ≤ hp0 + 30) (fun _ => B0) := by
  have hd := splitSetup_det (spec := spec) (w := w) (M := M) o w dst hb fp hp0 hb_base g_ptr m0 q0 bs_all hw rfl hfp_hb hblob hslot1 hfh0
  have hbh : hb_base ≤ hp0 := by have := hblob.2.1; have := hblob.2.2.1; omega
  have hm : MonoPT (spec := spec) w M p o 20 (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp0) (fun _ _ => True) (fun _ => B0) :=
    MonoPT.simple (splitSetupCode w dst) hb (by simp [splitSetupCode, addOff30Code, isSimpleAll, isSimple]) fun c _ ⟨hFp, _⟩ _ =>
      ⟨trivial, by unfold splitSetupCode; rw [instrsTouchedBelow_append]
                   exact ⟨by tsimp [hFp]; omega, noMemSimpleAll_instrsTouchedBelow _ (by simp [addOff30Code, isNoMemSimpleAll, isNoMemSimple]) _⟩⟩
  exact (MonoPT.toBPT_of_detB hd hm (fun _ _ h => ⟨h.2.1, h.2.2.1⟩) (fun _ _ _ _ _ _ => le_rfl)).mono
    (fun _ _ h => h) (fun _ _ _ _ _ h => ⟨h.1, le_of_eq h.2.1⟩) (fun _ _ _ => le_rfl)

private theorem splitFin_pt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs} (o dst : Nat) (hb : BlockAt p o (splitFinCode dst))
    (fp hp0 a S0 q0 B0 : Nat) (m0 : Nat → Nat) (bs_all : List Bool) (hB : hp0 + 30 ≤ B0) :
    BlockPostTouched (spec := spec) w M p o 35 (ReadSt w dst fp hp0 a m0 q0 bs_all S0) (fun _ _ => True) (fun _ => B0) := by
  have hstep : ∀ {k : Nat} {c : RAMCfg numRegs}, c.data.regs u1 = hp0 + 2 * k → c.data.regs u4 = 1 →
      c.data.regs u5 = 2 → k < 10 →
      (execs wireLinkStepCode c).data.regs u1 = hp0 + 2 * (k + 1) ∧
      (execs wireLinkStepCode c).data.regs u4 = 1 ∧ (execs wireLinkStepCode c).data.regs u5 = 2 ∧
      InstrsTouchedBelow B0 wireLinkStepCode c := fun {k c} hu1 hu4 hu5 hk =>
    ⟨by esimp [wireLinkStepCode, hu1, hu5]; omega, by esimp [wireLinkStepCode, hu4],
     by esimp [wireLinkStepCode, hu5], by tsimp [wireLinkStepCode, hu1, hu4]; omega⟩
  have hchain : ∀ {cs : List (RAMInstr numRegs)} {k : Nat} {c : RAMCfg numRegs},
      (execs cs c).data.regs u1 = hp0 + 2 * k → (execs cs c).data.regs u4 = 1 → (execs cs c).data.regs u5 = 2 →
      InstrsTouchedBelow B0 cs c → k < 10 →
      (execs (cs ++ wireLinkStepCode) c).data.regs u1 = hp0 + 2 * (k + 1) ∧
      (execs (cs ++ wireLinkStepCode) c).data.regs u4 = 1 ∧ (execs (cs ++ wireLinkStepCode) c).data.regs u5 = 2 ∧
      InstrsTouchedBelow B0 (cs ++ wireLinkStepCode) c := fun h1 h4 h5 hT hk =>
    let s := hstep h1 h4 h5 hk
    ⟨by rw [execs_append]; exact s.1, by rw [execs_append]; exact s.2.1,
     by rw [execs_append]; exact s.2.2.1, by rw [instrsTouchedBelow_append]; exact ⟨hT, s.2.2.2⟩⟩
  exact (MonoPT.simple (splitFinCode dst) hb (by simp [splitFinCode, wireLinkStepCode, isSimpleAll, isSimple]) fun c _ hR _ => by
    have hFp := hR.2.1; have hmF := hR.2.2.2.2.2.2.2.2.1
    have hfp_lt : fp + dst < hp0 := by have := hR.2.2.2.2.2.2.2.2.2.2.2.1; have := hR.2.2.2.2.2.2.2.2.2.2.2.2; omega
    let pre : List (RAMInstr numRegs) := [.const u1 dst, .bin .add u1 regFp u1, .load u1 u1, .const u4 1, .const u5 2]
    have s := (show (execs pre c).data.regs u1 = hp0 + 2 * 0 ∧ (execs pre c).data.regs u4 = 1 ∧
        (execs pre c).data.regs u5 = 2 ∧ InstrsTouchedBelow B0 pre c from
      ⟨by esimp [pre, hFp, hmF], by esimp [pre], by esimp [pre], by tsimp [pre, hFp]; omega⟩)
    iterate 10 (have s := hchain s.1 s.2.1 s.2.2.1 s.2.2.2 (by omega))
    exact ⟨trivial, s.2.2.2⟩).len_eq (by simp [splitFinCode, wireLinkStepCode])

theorem ghostStateSplitFin_exitsTouched {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    (ℓ : Nat) (Pt : Type) [BitCodec Pt] (g : GhostState (List (BitVec 8)))
    (hb_base dst room oF : Nat) (hroom : 2 ≤ room) (hw : 16 ≤ w)
    (hb : BlockAt p oF (ghostStateSplitFin w dst oF)) :
    BlockExitsTouched (spec := spec) w M p oF 2214
      (fun c =>
        (0 < hb_base ∧ c.data.regs regFp + dst + room ≤ hb_base ∧
          hb_base ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + ghostSplitExtra g)) ∧
        ValFitsW w (@sEnc (atomicSig ℓ Pt) _) (ghostPartsT (ℓ := ℓ) (Pt := Pt))
          (ghostSplitEval (ℓ := ℓ) (Pt := Pt) g) ∧
        Repr w (@sEnc (atomicSig ℓ Pt) _) hb_base (c.data.regs regHp) c.data.mem
          (GhostStT (ℓ := ℓ) (Pt := Pt)) g (c.data.mem (c.data.regs regFp + (dst + 1))))
      (fun c => c.data.regs regHp + ghostSplitExtra g) := by
  have hb14 : BlockAt p (oF + 2179) (splitFinCode dst) := by simpa [ghostStateSplitFin, Nat.add_assoc] using hb.right
  have hb13 : BlockAt p (oF + 1932) (readCEpsStageCode dst (oF + 1932)) := by simpa [ghostStateSplitFin, Nat.add_assoc] using hb.left.right
  have hb12 : BlockAt p (oF + 1817) (readEpStageCode dst (oF + 1817)) := by simpa [ghostStateSplitFin, Nat.add_assoc] using hb.left.left.right
  have hb11 : BlockAt p (oF + 1688) (readPqStStageCode dst (oF + 1688)) := by simpa [ghostStateSplitFin, Nat.add_assoc] using hb.left.left.left.right
  have hb10 : BlockAt p (oF + 1658) (readBitToSpineCode dst 12) := by simpa [ghostStateSplitFin, Nat.add_assoc] using hb.left.left.left.left.right
  have hb9 : BlockAt p (oF + 722) (readRcsStageCode dst (oF + 722)) := by simpa [ghostStateSplitFin, Nat.add_assoc] using hb.left.left.left.left.left.right
  have hb8 : BlockAt p (oF + 400) (readScStageCode dst (oF + 400)) := by simpa [ghostStateSplitFin, Nat.add_assoc] using hb.left.left.left.left.left.left.right
  have hb7 : BlockAt p (oF + 336) (readRawToSpineCode 5 dst 10 (oF + 336)) := by simpa [ghostStateSplitFin, Nat.add_assoc] using hb.left.left.left.left.left.left.left.right
  have hb6 : BlockAt p (oF + 272) (readRawToSpineCode 8 dst 8 (oF + 272)) := by simpa [ghostStateSplitFin, Nat.add_assoc] using hb.left.left.left.left.left.left.left.left.right
  have hb5 : BlockAt p (oF + 178) (readRemIdStageCode dst (oF + 178)) := by simpa [ghostStateSplitFin, Nat.add_assoc] using hb.left.left.left.left.left.left.left.left.left.right
  have hb4 : BlockAt p (oF + 114) (readRawToSpineCode 8 dst 4 (oF + 114)) := by simpa [ghostStateSplitFin, Nat.add_assoc] using hb.left.left.left.left.left.left.left.left.left.left.right
  have hb3 : BlockAt p (oF + 50) (readRawToSpineCode 5 dst 2 (oF + 50)) := by simpa [ghostStateSplitFin, Nat.add_assoc] using hb.left.left.left.left.left.left.left.left.left.left.left.right
  have hb2 : BlockAt p (oF + 20) (readBitToSpineCode dst 0) := by simpa [ghostStateSplitFin, Nat.add_assoc] using hb.left.left.left.left.left.left.left.left.left.left.left.left.right
  have hb1 : BlockAt p oF (splitSetupCode w dst) := hb.left.left.left.left.left.left.left.left.left.left.left.left.left
  refine (BlockPostTouched.param (Post := fun _ _ => True)
    (fun c => (c.queries, c.data.regs regFp, c.data.regs regHp, c.data.mem)) fun ⟨q0, fp, hp0, m0⟩ => ?_).toBlockExitsTouched
  by_cases hV : (0 < hb_base ∧ fp + dst + room ≤ hb_base ∧ hb_base ≤ hp0 ∧ Fits w (hp0 + ghostSplitExtra g)) ∧
      ValFitsW w (@sEnc (atomicSig ℓ Pt) _) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostSplitEval (ℓ := ℓ) (Pt := Pt) g) ∧
      Repr w (@sEnc (atomicSig ℓ Pt) _) hb_base hp0 m0 (GhostStT (ℓ := ℓ) (Pt := Pt)) g (m0 (fp + (dst + 1)))
  swap
  · exact BlockPostTouched.vacuous fun _ _ ⟨heq, hc⟩ => by
      simp only [Prod.mk.injEq] at heq; obtain ⟨_, hfp, hhp, hm⟩ := heq; rw [hfp, hhp, hm] at hc; exact hV hc
  obtain ⟨⟨hhb0, hwin, hbh, hfit⟩, hVF, ⟨_, hfL, hblob_g⟩⟩ := hV
  obtain ⟨hf_ep, hf_cel, hf_ce, hf_rc_mks, hf_pq_enc⟩ := valFitsW_ghostSplitEval hVF
  set B0 := hp0 + ghostSplitExtra g; set st := g.session; set bs_all := BitCodec.encode g
  change Fits w bs_all.length at hfL; change BlobAt w m0 hb_base hp0 (m0 (fp + (dst + 1))) bs_all at hblob_g
  set g_ptr := m0 (fp + (dst + 1)); set a := g_ptr + 1
  have hfp_lt : fp + dst < hp0 := by omega
  have hfh0 : Fits w (hp0 + 30) := fits_mono hfit (by dsimp only [B0]; unfold ghostSplitExtra; dsimp only; omega)
  let s1 : List Bool := [partyToBool g.party]; let s2 := BitCodec.encode st.sessionVersion
  let s3 := BitCodec.encode st.localIdentity; let s4 := BitCodec.encode st.remoteIdentity
  let s5 := BitCodec.encode st.rootKey; let s6 := BitCodec.encode st.previousCounter
  let s7 := BitCodec.encode st.senderChain; let s8 := BitCodec.encode st.receiverChains
  let s9 : List Bool := [st.pendingPreKey]; let s10 := BitCodec.encode st.pqRatchetState
  let s11 := BitCodec.encode g.epoch; let s12 := BitCodec.encode g.chainEpochs
  have hbs_decomp : bs_all = s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7 ++ s8 ++ s9 ++ s10 ++ s11 ++ s12 := by
    have hs8 : s8 = ((st.receiverChains.take 5).flatMap fun rc => true :: BitCodec.encode rc) ++
        ((st.receiverChains.drop 5).flatMap fun rc => true :: BitCodec.encode rc) ++ [false] := by
      dsimp only [s8]; rw [encodeList_eq_flatMap st.receiverChains]
      conv_lhs => rw [← List.take_append_drop 5 st.receiverChains, List.flatMap_append]
    have hs12 : s12 = (g.chainEpochs.flatMap fun e => true :: BitCodec.encode e) ++ [false] := encodeList_eq_flatMap g.chainEpochs
    dsimp only [bs_all, s1, s2, s3, s4, s5, s6, s7, s9, s10, s11]; rw [encode_ghostState_eq g, ← hs8, ← hs12]
  let p0 : List Bool := []; let p1 := p0 ++ s1; let p2 := p1 ++ s2; let p3 := p2 ++ s3
  let p4 := p3 ++ s4; let p5 := p4 ++ s5; let p6 := p5 ++ s6; let p7 := p6 ++ s7
  let p8 := p7 ++ s8; let p9 := p8 ++ s9; let p10 := p9 ++ s10; let p11 := p10 ++ s11; let p12 := p11 ++ s12
  have hp12_eq : bs_all = p12 := by simpa only [p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0, List.nil_append, List.append_assoc] using hbs_decomp
  have hlen_s2 : s2.length = 32 := encode_bv_length st.sessionVersion
  have hlen_s3 : s3.length = 256 := encode_identityKey_len st.localIdentity
  have hlen_s5 : s5.length = 256 := encode_bv_length st.rootKey
  have hlen_s6 : s6.length = 32 := encode_bv_length st.previousCounter
  have hwf32 : wordsFor w 32 ≤ 2 := wordsFor_32_le hw; have hwf256 : wordsFor w 256 ≤ 16 := wordsFor_256_le hw
  have hwf_pq : wordsFor w s10.length ≤ 9 * st.pqRatchetState.length + 1 := by
    have hpq_len : s10.length = 9 * st.pqRatchetState.length + 1 := encode_bytes_len st.pqRatchetState
    have hle := wordsFor_le_self (w := w) (L := s10.length) (by omega); omega
  have hrc_sum_le := rcWords_sum_le_extra hw (st.receiverChains.take 5); have hce_words_le := cEps_words_le_extra g.chainEpochs
  let hL0 := hp0 + 30; let hL2 := hL0 + (1 + wordsFor w 32); let hL3 := hL2 + (1 + wordsFor w 256)
  let hL4 := hL3 + 18; let hL5 := hL4 + (1 + wordsFor w 256); let hL6 := hL5 + (1 + wordsFor w 32)
  let hL7 := hL6 + 61; let hL8 := hL7 + (2 + ((st.receiverChains.take 5).map (rcWords w)).sum)
  let hL10 := hL8 + (1 + wordsFor w s10.length); let hL12 := hL10 + (2 + 2 * g.chainEpochs.length)
  have hL12_bound : hL12 + 62 ≤ B0 := by
    dsimp only [B0, hL12, hL10, hL8, hL7, hL6, hL5, hL4, hL3, hL2, hL0]; unfold ghostSplitExtra; dsimp only [st] at hwf_pq hrc_sum_le ⊢; omega
  have hB_hp0 : hp0 + 30 ≤ B0 := by dsimp only [hL12, hL10, hL8, hL7, hL6, hL5, hL4, hL3, hL2, hL0] at hL12_bound; omega
  let Pre0 : RAMCfg numRegs → Prop := fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp0 ∧ c.data.mem = m0
  -- Stage-chaining helper combining `MonoInv` + `DetB` into `BlockPostTouched`
  have stepB : ∀ {l1 l2 l12 S1 S2' S2 h1 h2 t : Nat} {gd : RAMCfg numRegs → RAMCfg numRegs}
      {P1 : RAMCfg numRegs → Prop} {Q2 : RAMCfg numRegs → RAMCfg numRegs → Prop},
      BlockPostTouched (spec := spec) w M p oF l1 Pre0 (fun _ c => ReadSt w dst fp hp0 a m0 q0 bs_all S1 c ∧ c.data.regs regHp ≤ h1) (fun _ => B0) →
      MonoInv (spec := spec) w M p (oF + l1) l2 (SplitInv w dst fp hp0 a []) (SplitCeil w a) →
      DetB (spec := spec) w M p (oF + l1) l2 P1 gd Q2 t →
      (∀ c, ReadSt w dst fp hp0 a m0 q0 bs_all S1 c ∧ c.data.regs regHp ≤ h1 → P1 c) →
      (∀ c c', ReadSt w dst fp hp0 a m0 q0 bs_all S1 c ∧ c.data.regs regHp ≤ h1 → Q2 c c' →
        ReadSt w dst fp hp0 a m0 q0 bs_all S2' c' ∧ c'.data.regs regHp ≤ h2) →
      S2' = S2 → l1 + l2 = l12 → S2 ≤ bs_all.length → h2 + 1 ≤ B0 →
      BlockPostTouched (spec := spec) w M p oF l12 Pre0 (fun _ c => ReadSt w dst fp hp0 a m0 q0 bs_all S2 c ∧ c.data.regs regHp ≤ h2) (fun _ => B0) :=
    fun hPrev hm hd hP hQ hSeq hl hSle h2B =>
      let hSt : BlockPostTouched (spec := spec) w M p (oF + _) _
          (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all _ c ∧ c.data.regs regHp ≤ _)
          (fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all _ c' ∧ c'.data.regs regHp ≤ _) (fun _ => B0) :=
        MonoPT.toBPT_of_detB
          (hd.mono' hP (fun c _ hp hq => hQ c _ hp hq) le_rfl) hm
          (fun _ _ h => readSt_splitInv h.1)
          (fun _ _ _ _ hq _ => readSt_ceil_le (by omega) hq.1 (by omega) (by omega) hB_hp0)
      (BlockPostTouched.seqC hPrev hSt (fun _ _ _ _ hq => hq) (fun _ _ _ _ _ _ ⟨hR, hH⟩ => ⟨hSeq ▸ hR, hH⟩)).len_eq hl
  have c1 : BlockPostTouched (spec := spec) w M p oF 20 Pre0
      (fun _ c => ReadSt w dst fp hp0 a m0 q0 bs_all p0.length c ∧ c.data.regs regHp ≤ hL0) (fun _ => B0) :=
    splitSetup_pt (spec := spec) (M := M) oF dst hb1 fp hp0 hb_base g_ptr q0 B0 m0 bs_all hw (by omega) hblob_g rfl hfh0 hB_hp0
  obtain ⟨_, hd2⟩ := readBitToSpine_det (spec := spec) (w := w) (M := M) (oF + 20) dst 0 hb2 fp hp0 a m0 q0 bs_all p0.length hw (by omega)
    (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0, s1]) hfL hfh0
  have c2 := stepB (S2 := p1.length) (l12 := 50) (h2 := hL0) c1 (readBitToSpine_mono (by omega) (by simp) hfp_lt hb2) hd2
    (fun _ h => h.1) (fun _ _ hP hQ => ⟨hQ.1, by rw [hQ.2.1]; exact hP.2⟩) (by simp [p1, p0, s1]) rfl
    (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0, s1]) (by dsimp only [hL12, hL10, hL8, hL7, hL6, hL5, hL4, hL3, hL2, hL0] at hL12_bound ⊢; omega)
  obtain ⟨_, hd3⟩ := readRawToSlot_det (spec := spec) (w := w) (M := M) (ℓ := ℓ) (Pt := Pt) (oF + 50) 5 dst 2 4 hL0 .u32 st.sessionVersion hb3
    fp hp0 a p1.length m0 q0 bs_all s2 hw (by omega) (by omega) (by decide) (by omega) rfl hlen_s2
    (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, hlen_s2])
    (fun t ht => (prefix_seg_getElem bs_all p1 s2 _ (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2]; rfl) (by rw [hlen_s2]; omega)).symm)
    hfL (fits_mono hfit (by simp only [Nat.reduceMul]; omega))
  have c3 := stepB (S2 := p2.length) (l12 := 114) (h2 := hL2) c2 (readRawToSpine_mono (Or.inl rfl) (by omega) (by simp) hfp_lt hb3) hd3
    (fun _ h => h) (fun _ _ hP hQ => ⟨hQ.1, by simp only [hL2, Nat.reduceMul] at *; omega⟩) (by simp [p2, hlen_s2]) rfl
    (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, hlen_s2]) (by dsimp only [hL12, hL10, hL8, hL7, hL6, hL5, hL4, hL3, hL2, hL0] at hL12_bound ⊢; omega)
  obtain ⟨_, hd4⟩ := readRawToSlot_det (spec := spec) (w := w) (M := M) (ℓ := ℓ) (Pt := Pt) (oF + 114) 8 dst 4 32 hL2 .idKey st.localIdentity hb4
    fp hp0 a p2.length m0 q0 bs_all s3 hw (by omega) le_rfl (by decide) (by omega) rfl hlen_s3
    (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, hlen_s3])
    (fun t ht => (prefix_seg_getElem bs_all p2 s3 _ (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6, p5, p4, p3]; rfl) (by rw [hlen_s3]; omega)).symm)
    hfL (fits_mono hfit (by simp only [Nat.reduceMul]; omega))
  have c4 := stepB (S2 := p3.length) (l12 := 178) (h2 := hL3) c3 (readRawToSpine_mono (Or.inr rfl) (by omega) (by simp) hfp_lt hb4) hd4
    (fun _ h => h) (fun _ _ hP hQ => ⟨hQ.1, by simp only [hL3, Nat.reduceMul] at *; omega⟩) (by simp [p3, hlen_s3]) rfl
    (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, hlen_s3]) (by dsimp only [hL12, hL10, hL8, hL7, hL6, hL5, hL4, hL3, hL2, hL0] at hL12_bound ⊢; omega)
  obtain ⟨_, hd5⟩ := readRemIdStage_det (spec := spec) (w := w) (M := M) (ℓ := ℓ) (Pt := Pt) (oF + 178) dst hL3 hb5
    fp hp0 a p3.length st.remoteIdentity m0 q0 bs_all hw (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6, p5, p4, s4])
    (fun t ht => prefix_seg_getElem bs_all p3 s4 _ (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6, p5, p4]; rfl) ht)
    hfL (fits_mono hfit (by omega))
  have c5 := stepB (S2 := p4.length) (l12 := 272) (h2 := hL4) c4 (readRemIdStage_mono (by simp) hfp_lt hb5) hd5
    (fun _ h => h) (fun _ _ hP hQ => ⟨hQ.1, by dsimp only [hL4]; omega⟩) (by simp [p4, s4]) rfl
    (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6, p5, p4, s4]) (by dsimp only [hL12, hL10, hL8, hL7, hL6, hL5, hL4, hL3, hL2, hL0] at hL12_bound ⊢; omega)
  obtain ⟨_, hd6⟩ := readRawToSlot_det (spec := spec) (w := w) (M := M) (ℓ := ℓ) (Pt := Pt) (oF + 272) 8 dst 8 32 hL4 .bv256 st.rootKey hb6
    fp hp0 a p4.length m0 q0 bs_all s5 hw (by omega) le_rfl (by decide) (by omega) rfl hlen_s5
    (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6, p5, hlen_s5])
    (fun t ht => (prefix_seg_getElem bs_all p4 s5 _ (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6, p5]; rfl) (by rw [hlen_s5]; omega)).symm)
    hfL (fits_mono hfit (by simp only [Nat.reduceMul]; omega))
  have c6 := stepB (S2 := p5.length) (l12 := 336) (h2 := hL5) c5 (readRawToSpine_mono (Or.inr rfl) (by omega) (by simp) hfp_lt hb6) hd6
    (fun _ h => h) (fun _ _ hP hQ => ⟨hQ.1, by simp only [hL5, Nat.reduceMul] at *; omega⟩) (by simp [p5, hlen_s5]) rfl
    (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6, p5, hlen_s5]) (by dsimp only [hL12, hL10, hL8, hL7, hL6, hL5, hL4, hL3, hL2, hL0] at hL12_bound ⊢; omega)
  obtain ⟨_, hd7⟩ := readRawToSlot_det (spec := spec) (w := w) (M := M) (ℓ := ℓ) (Pt := Pt) (oF + 336) 5 dst 10 4 hL5 .u32 st.previousCounter hb7
    fp hp0 a p5.length m0 q0 bs_all s6 hw (by omega) (by omega) (by decide) (by omega) rfl hlen_s6
    (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6, hlen_s6])
    (fun t ht => (prefix_seg_getElem bs_all p5 s6 _ (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6]; rfl) (by rw [hlen_s6]; omega)).symm)
    hfL (fits_mono hfit (by simp only [Nat.reduceMul]; omega))
  have c7 := stepB (S2 := p6.length) (l12 := 400) (h2 := hL6) c6 (readRawToSpine_mono (Or.inl rfl) (by omega) (by simp) hfp_lt hb7) hd7
    (fun _ h => h) (fun _ _ hP hQ => ⟨hQ.1, by simp only [hL6, Nat.reduceMul] at *; omega⟩) (by simp [p6, hlen_s6]) rfl
    (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6, hlen_s6]) (by dsimp only [hL12, hL10, hL8, hL7, hL6, hL5, hL4, hL3, hL2, hL0] at hL12_bound ⊢; omega)
  obtain ⟨_, hd8⟩ := readScStage_det (spec := spec) (w := w) (M := M) (ℓ := ℓ) (Pt := Pt) (oF + 400) dst hL6 hb8
    fp hp0 a p6.length st.senderChain m0 q0 bs_all hw (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, s7])
    (fun t ht => prefix_seg_getElem bs_all p6 s7 _ (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7]; rfl) ht)
    hfL (fits_mono hfit (by omega))
  have c8 := stepB (S2 := p7.length) (l12 := 722) (h2 := hL7) c7 (readScStage_mono (by simp) (by simp) (by simp) (by simp) hfp_lt hb8) hd8
    (fun _ h => h) (fun _ _ hP hQ => ⟨hQ.1, by dsimp only [hL7]; omega⟩) (by simp [p7, s7]) rfl
    (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, s7]) (by dsimp only [hL12, hL10, hL8, hL7, hL6, hL5, hL4, hL3, hL2, hL0] at hL12_bound ⊢; omega)
  obtain ⟨_, hd9⟩ := readRcsStage_det (spec := spec) (w := w) (M := M) (ℓ := ℓ) (Pt := Pt) (oF + 722) dst hL7 hb9
    fp hp0 a p7.length st.receiverChains m0 q0 bs_all hw hf_rc_mks (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, s8])
    (fun t ht => prefix_seg_getElem bs_all p7 s8 _ (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8]; rfl) ht)
    hfL (fits_mono hfit (by omega))
  have c9 := stepB (S2 := p8.length) (l12 := 1658) (h2 := hL8) c8 (readRcsStage_mono hfp_lt hb9) hd9
    (fun _ h => h) (fun _ _ hP hQ => ⟨hQ.1, by dsimp only [hL8]; omega⟩) (by simp [p8, s8]) rfl
    (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, s8]) (by dsimp only [hL12, hL10, hL8, hL7, hL6, hL5, hL4, hL3, hL2, hL0] at hL12_bound ⊢; omega)
  obtain ⟨_, hd10⟩ := readBitToSpine_det (spec := spec) (w := w) (M := M) (oF + 1658) dst 12 hb10 fp hp0 a m0 q0 bs_all p8.length hw (by omega)
    (by rw [hp12_eq]; simp [p12, p11, p10, p9, s9]) hfL hfh0
  have c10 := stepB (S2 := p9.length) (l12 := 1688) (h2 := hL8) c9 (readBitToSpine_mono (by omega) (by simp) hfp_lt hb10) hd10
    (fun _ h => h.1) (fun _ _ hP hQ => ⟨hQ.1, by rw [hQ.2.1]; exact hP.2⟩) (by simp [p9, s9]) rfl
    (by rw [hp12_eq]; simp [p12, p11, p10, p9, s9]) (by dsimp only [hL12, hL10, hL8, hL7, hL6, hL5, hL4, hL3, hL2, hL0] at hL12_bound ⊢; omega)
  obtain ⟨_, hd11⟩ := readPqStStage_det (spec := spec) (w := w) (M := M) (ℓ := ℓ) (Pt := Pt) (oF + 1688) dst hL8 hb11
    fp hp0 a p9.length st.pqRatchetState m0 q0 bs_all hw (by rw [hp12_eq]; simp [p12, p11, p10, s10])
    (fun t ht => prefix_seg_getElem bs_all p9 s10 _ (by rw [hp12_eq]; simp [p12, p11, p10]; rfl) ht)
    hfL hf_pq_enc (fits_mono hfit (by change hL8 + 1 + wordsFor w s10.length + 1 ≤ B0; omega))
  have c11 := stepB (S2 := p10.length) (l12 := 1817) (h2 := hL10) c10 (readPqStStage_mono (by simp) hfp_lt hb11) hd11
    (fun _ h => h) (fun _ _ hP hQ => ⟨hQ.1, by dsimp only [hL10, s10]; omega⟩) (by simp [p10, s10]) rfl
    (by rw [hp12_eq]; simp [p12, p11, p10, s10]) (by dsimp only [hL12, hL10, hL8, hL7, hL6, hL5, hL4, hL3, hL2, hL0] at hL12_bound ⊢; omega)
  obtain ⟨_, hd12⟩ := readEpStage_det (spec := spec) (w := w) (M := M) (ℓ := ℓ) (Pt := Pt) (oF + 1817) dst hb12
    fp hp0 a p10.length g.epoch m0 q0 bs_all hw hf_ep (by rw [hp12_eq]; simp [p12, p11, s11])
    (fun t ht => prefix_seg_getElem bs_all p10 s11 s12 hp12_eq ht) hfL hfh0
  have c12 := stepB (S2 := p11.length) (l12 := 1932) (h2 := hL10) c11 (readEpStage_mono (by simp) hfp_lt hb12) hd12
    (fun _ h => h.1) (fun _ _ hP hQ => ⟨hQ.1, by rw [hQ.2.1]; exact hP.2⟩) (by simp [p11, s11]) rfl
    (by rw [hp12_eq]; simp [p12, p11, s11]) (by dsimp only [hL12, hL10, hL8, hL7, hL6, hL5, hL4, hL3, hL2, hL0] at hL12_bound ⊢; omega)
  obtain ⟨_, hd13⟩ := readCEpsStage_det (spec := spec) (w := w) (M := M) (ℓ := ℓ) (Pt := Pt) (oF + 1932) dst hL10 hb13
    fp hp0 a p11.length g.chainEpochs m0 q0 bs_all hw hf_cel hf_ce (by rw [hp12_eq]; simp [p12, s12])
    (fun t ht => prefix_seg_getElem bs_all p11 s12 [] (by rw [hp12_eq]; simp [p12]) ht) hfL (fits_mono hfit (by omega))
  have c13 := stepB (S2 := p12.length) (l12 := 2179) (h2 := hL12) c12 (readCEpsStage_mono hfp_lt hb13) hd13
    (fun _ h => h) (fun _ _ hP hQ => ⟨hQ.1, by dsimp only [hL12]; omega⟩) (by simp [p12, s12]) rfl
    (by rw [hp12_eq]) (by dsimp only [hL12] at hL12_bound ⊢; omega)
  exact ((BlockPostTouched.seqC c13 (splitFin_pt (spec := spec) (w := w) (M := M) (oF + 2179) dst hb14 fp hp0 a p12.length q0 B0 m0 bs_all hB_hp0)
      (fun _ _ _ _ hq => hq.1) (fun _ _ _ _ _ _ _ => trivial)).len_eq (by omega)).mono
    (fun _ _ ⟨heq, _⟩ => by simp only [Prod.mk.injEq] at heq; exact heq)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ ⟨heq, _⟩ => by simp only [Prod.mk.injEq] at heq; rw [heq.2.2.1])

theorem ghostStateSplitOp_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (ghostStateSplitOp ℓ Pt w) := by
  refine InlineOp.OKT.of_OK (atomicGhostStateSplitTbl_OK ℓ Pt w B hw .ghostStateSplit _ rfl) ?_
  intro M Γ a ga la ra Xa hA
  refine genTouched_un _ a (fun _ dst oF => ghostStateSplitFin w dst oF) 2214
    (fun ρ => ghostSplitExtra (a.eval ρ)) hA le_rfl
    (fun _ => by simp only [Expr.cost, ghostStateSplitOp, Nat.mul_add]; omega) (fun _ h => h.1) ?_
  intro p offs dst room oP hroom hblk ρ hb ι spec _ _
  refine (ghostStateSplitFin_exitsTouched ℓ Pt (a.eval ρ) hb dst room (oP + la) hroom (by omega) hblk).mono
    (fun _ _ ⟨⟨_, _, hb0, hw', hbh, hfit, _⟩, ⟨_, hVF, _⟩, hr⟩ => ⟨⟨hb0, hw', hbh, hfit⟩, hVF, hr⟩) (fun _ _ _ => le_rfl)

theorem atomicGhostStateSplitTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicGhostStateSplitTbl ℓ Pt w) := by
  intro o io h; cases o <;> simp only [atomicGhostStateSplitTbl, reduceCtorEq, Option.some.injEq] at h
  case ghostStateSplit => subst h; exact ghostStateSplitOp_OKT ℓ Pt w B hw

/-! ## 4. Monotone-ceiling touched sidecar for `InlineGhostState` (`ghostStateJoin`) -/

section MonoJoin

private def JoinInv (w fp hp : Nat) (m0 : Nat → Nat) (c : RAMCfg numRegs) : Prop :=
  c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xW = w ∧
  c.data.regs xD = hp + 5 ∧ ∀ x < hp, c.data.mem x = m0 x

private def JoinCeil (w hp : Nat) (c : RAMCfg numRegs) : Nat :=
  max (hp + 5) (hp + 5 + c.data.regs xP / w + 2)

private theorem joinCeil_mono {w hp : Nat} {c1 c2 : RAMCfg numRegs}
    (h : c1.data.regs xP ≤ c2.data.regs xP) : JoinCeil w hp c1 ≤ JoinCeil w hp c2 := by
  unfold JoinCeil; have := Nat.div_le_div_right (c := w) h; omega

private abbrev keepWr : Fin numRegs → Bool := fun r =>
  decide (r = regFp ∨ r = regHp ∨ r = xW ∨ r = xD ∨ r = xP ∨ r = xA ∨ r = xS ∨ r = xE ∨ r = xF ∨ r = xMask ∨ r = xB)

private abbrev keepJoinBase : Fin numRegs → Bool := fun r =>
  decide (r = regFp ∨ r = regHp ∨ r = xW ∨ r = xD ∨ r = xP)

private theorem joinInv_of_keep {w fp hp : Nat} {m0 : Nat → Nat} {c c' : RAMCfg numRegs}
    (hJ : JoinInv w fp hp m0 c) (hr : ∀ i, keepJoinBase i = true → c'.data.regs i = c.data.regs i)
    (hlow' : ∀ x < hp, c'.data.mem x = m0 x) :
    JoinInv w fp hp m0 c' ∧ JoinCeil w hp c ≤ JoinCeil w hp c' :=
  ⟨⟨(hr regFp (by decide)).trans hJ.1, (hr regHp (by decide)).trans hJ.2.1,
    (hr xW (by decide)).trans hJ.2.2.1, (hr xD (by decide)).trans hJ.2.2.2.1, hlow'⟩,
   joinCeil_mono (le_of_eq (hr xP (by decide)).symm)⟩

private abbrev JPT {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (w fp hp : Nat) (m0 : Nat → Nat)
    (M : RAMMacros) (p : RAMProgram numRegs) (o len : Nat) (P Q : RAMCfg numRegs → Prop) : Prop :=
  MonoPT (spec := spec) w M p o len (fun c => JoinInv w fp hp m0 c ∧ P c)
    (fun c c' => JoinInv w fp hp m0 c' ∧ Q c' ∧ JoinCeil w hp c ≤ JoinCeil w hp c') (JoinCeil w hp)

private abbrev JMem {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (w fp hp : Nat) (m0 : Nat → Nat)
    (M : RAMMacros) (p : RAMProgram numRegs) (o len : Nat)
    (P : RAMCfg numRegs → Prop) (Q : RAMCfg numRegs → RAMCfg numRegs → Prop) : Prop :=
  MonoPT (spec := spec) w M p o len (fun c => JoinInv w fp hp m0 c ∧ P c)
    (fun c c' => JoinInv w fp hp m0 c' ∧ Q c c' ∧ JoinCeil w hp c ≤ JoinCeil w hp c' ∧
      (∀ x < hp + 5, c'.data.mem x = c.data.mem x)) (JoinCeil w hp)

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

private theorem jSeq {fp hp o o2 la lb : Nat} {m0 : Nat → Nat} {P Q R : RAMCfg numRegs → Prop}
    (hA : JPT (spec := spec) w fp hp m0 M p o la P Q) (hB : JPT (spec := spec) w fp hp m0 M p o2 lb Q R)
    (ho2 : o + la = o2 := by omega) : JPT (spec := spec) w fp hp m0 M p o (la + lb) P R :=
  MonoPT.seq hA hB ho2 (fun _ _ _ _ _ ⟨hJ, hQ, _⟩ => ⟨hJ, hQ⟩) (fun _ _ _ _ _ _ h2 => h2.2.2)
    (fun _ _ _ _ _ ⟨_, _, hB1⟩ ⟨hJ2, hR2, hB2⟩ => ⟨hJ2, hR2, le_trans hB1 hB2⟩)

private theorem jSeqL {fp hp o o2 la lb len : Nat} {m0 : Nat → Nat} {P Q R : RAMCfg numRegs → Prop}
    (hA : JPT (spec := spec) w fp hp m0 M p o la P Q) (hB : JPT (spec := spec) w fp hp m0 M p o2 lb Q R)
    (ho2 : o + la = o2 := by omega) (hl : la + lb = len := by omega) :
    JPT (spec := spec) w fp hp m0 M p o len P R := (jSeq hA hB ho2).len_eq hl

private theorem jConseq {fp hp o len : Nat} {m0 : Nat → Nat} {P P' Q Q' : RAMCfg numRegs → Prop}
    (h : JPT (spec := spec) w fp hp m0 M p o len P Q)
    (hP : ∀ c, JoinInv w fp hp m0 c → P' c → P c) (hQ : ∀ c, JoinInv w fp hp m0 c → Q c → Q' c) :
    JPT (spec := spec) w fp hp m0 M p o len P' Q' :=
  h.mono (fun c _ ⟨hJ, h'⟩ => ⟨hJ, hP c hJ h'⟩) (fun _ c' _ _ _ ⟨hJ', hq, hB⟩ => ⟨hJ', hQ c' hJ' hq, hB⟩)
    (fun _ _ _ _ _ _ => le_rfl)

private theorem jToMono {fp hp o len : Nat} {m0 : Nat → Nat}
    (h : JPT (spec := spec) w fp hp m0 M p o len (fun _ => True) (fun _ => True)) :
    MonoInv (spec := spec) w M p o len (JoinInv w fp hp m0) (JoinCeil w hp) :=
  h.mono (fun _ _ hJ => ⟨hJ, trivial⟩) (fun _ _ _ _ _ ⟨hJ, _, hB⟩ => ⟨hJ, hB⟩) (fun _ _ _ _ _ _ => le_rfl)

private theorem jOfMem {fp hp o len : Nat} {m0 : Nat → Nat}
    {P : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (P' Q' : RAMCfg numRegs → Prop) (h : JMem (spec := spec) w fp hp m0 M p o len P Q)
    (hP : ∀ c, JoinInv w fp hp m0 c → P' c → P c)
    (hQ : ∀ c c', JoinInv w fp hp m0 c → P' c → JoinInv w fp hp m0 c' → Q c c' →
      (∀ x < hp + 5, c'.data.mem x = c.data.mem x) → Q' c') :
    JPT (spec := spec) w fp hp m0 M p o len P' Q' :=
  h.mono (fun c _ ⟨hJ, h'⟩ => ⟨hJ, hP c hJ h'⟩)
    (fun c c' _ ⟨hJ, h'⟩ _ ⟨hJ', hq, hB, hm⟩ => ⟨hJ', hQ c c' hJ h' hJ' hq hm, hB⟩) (fun _ _ _ _ _ _ => le_rfl)

private theorem jMemSeq {fp hp o o2 la lb : Nat} {m0 : Nat → Nat}
    {P1 P2 : RAMCfg numRegs → Prop} {Q1 Q2 Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (hA : JMem (spec := spec) w fp hp m0 M p o la P1 Q1) (hB : JMem (spec := spec) w fp hp m0 M p o2 lb P2 Q2)
    (ho2 : o + la = o2 := by omega)
    (hmid : ∀ c c₁, JoinInv w fp hp m0 c → P1 c → JoinInv w fp hp m0 c₁ → Q1 c c₁ → P2 c₁)
    (hpost : ∀ c c₁ c₂, JoinInv w fp hp m0 c → P1 c → Q1 c c₁ → Q2 c₁ c₂ → Q c c₂) :
    JMem (spec := spec) w fp hp m0 M p o (la + lb) P1 Q :=
  MonoPT.seq hA hB ho2 (fun c c₁ _ ⟨hJ, hP⟩ _ ⟨hJ1, hQ1, _, _⟩ => ⟨hJ1, hmid c c₁ hJ hP hJ1 hQ1⟩)
    (fun _ _ _ _ _ _ h2 => h2.2.2.1)
    (fun c c₁ c₂ _ ⟨hJ, hP⟩ ⟨_, hQ1, hB1, hm1⟩ ⟨hJ2, hQ2, hB2, hm2⟩ =>
      ⟨hJ2, hpost c c₁ c₂ hJ hP hQ1 hQ2, le_trans hB1 hB2, fun x hx => (hm2 x hx).trans (hm1 x hx)⟩)

private theorem jStep {fp hp o len : Nat} {m0 : Nat → Nat} {P Q : RAMCfg numRegs → Prop}
    (is : List (RAMInstr numRegs)) (hb : BlockAt p o is) (hlen : is.length = len := by rfl)
    (hsimp : isSimpleAll is = true := by decide) (hkp : progPreserves keepJoinBase is = true := by decide)
    (hstep : ∀ c, JoinInv w fp hp m0 c → P c →
      (∀ x < hp, (execs is c).data.mem x = m0 x) ∧ Q (execs is c) ∧ InstrsTouchedBelow (JoinCeil w hp c) is c) :
    JPT (spec := spec) w fp hp m0 M p o len P Q := by
  subst hlen
  refine MonoPT.simple is hb hsimp fun c _ ⟨hJ, hP⟩ _ => ?_
  have hr := execs_preserves keepJoinBase is c hkp
  have ⟨hlow', hpst, htch⟩ := hstep c hJ hP
  have ⟨hJ', hB⟩ := joinInv_of_keep hJ hr hlow'
  exact ⟨⟨hJ', hpst, hB⟩, (show JoinCeil w hp (execs is c) = JoinCeil w hp c by unfold JoinCeil; rw [hr xP (by decide)]) ▸ htch⟩

private theorem jLoad {fp hp o len : Nat} {m0 : Nat → Nat} {P Q : RAMCfg numRegs → Prop}
    (is : List (RAMInstr numRegs)) (hb : BlockAt p o is) (hlen : is.length = len := by rfl)
    (hsimp : isSimpleAll is = true := by decide) (hns : progNoStore is = true := by decide)
    (hkp : progPreserves keepJoinBase is = true := by decide)
    (hPost : ∀ c, JoinInv w fp hp m0 c → P c → Q (execs is c) ∧ InstrsTouchedBelow (JoinCeil w hp c) is c) :
    JPT (spec := spec) w fp hp m0 M p o len P Q :=
  jStep is hb hlen hsimp hkp fun c hJ hP =>
    ⟨fun x hx => by rw [execs_noStore is c hns]; exact hJ.2.2.2.2 x hx, hPost c hJ hP⟩

private theorem jWhile {fp hp o lb tgt : Nat} {m0 : Nat → Nat} {cnd : RAMCond numRegs}
    {body : List (RAMInstr numRegs)} {I : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (.branch cnd tgt :: (body ++ [.jump o]))) (hlb : body.length = lb) (ht : tgt = o + lb + 2)
    (hBody : BlockAt p (o + 1) body → JPT (spec := spec) w fp hp m0 M p (o + 1) lb (fun c => I c ∧ condHolds c cnd = false) I)
    (hI_goto : ∀ c pc', I c → I (goto c pc') := by intro _ _ h; exact h) :
    JPT (spec := spec) w fp hp m0 M p o (lb + 2) I I :=
  (MonoInv.rawWhileCond (spec := spec) (w := w) (M := M) (Inv := fun c => JoinInv w fp hp m0 c ∧ I c)
    (B := JoinCeil w hp) hb hlb ht (fun c pc' ⟨hJ, hI⟩ => ⟨hJ, hI_goto c pc' hI⟩) (fun _ _ => rfl)
    fun hbB => (hBody hbB).mono (fun _ _ ⟨⟨hJ, hI⟩, hcnd⟩ => ⟨hJ, hI, hcnd⟩)
      (fun _ _ _ _ _ ⟨hJ, hI, hB⟩ => ⟨⟨hJ, hI⟩, hB⟩) (fun _ _ _ _ _ _ => le_rfl)).mono
    (fun _ _ h => h) (fun _ _ _ _ _ ⟨⟨hJ, hI⟩, hB⟩ => ⟨hJ, hI, hB⟩) (fun _ _ _ _ _ _ => le_rfl)

private theorem jIte {fp hp o le lt tgt1 tgt2 : Nat} {m0 : Nat → Nat} {cnd : RAMCond numRegs}
    {e t : List (RAMInstr numRegs)} {P Q : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (.branch cnd tgt1 :: (e ++ .jump tgt2 :: t))) (hle : e.length = le)
    (ht1 : tgt1 = o + le + 2) (ht2 : tgt2 = o + (le + 2 + lt))
    (hE : BlockAt p (o + 1) e → JPT (spec := spec) w fp hp m0 M p (o + 1) le (fun c => P c ∧ condHolds c cnd = false) Q)
    (hT : BlockAt p (o + le + 2) t → JPT (spec := spec) w fp hp m0 M p (o + le + 2) lt (fun c => P c ∧ condHolds c cnd = true) Q)
    (hP_goto : ∀ c pc', P c → P (goto c pc') := by intro _ _ h; exact h)
    (hQ_goto : ∀ c pc', Q c → Q (goto c pc') := by intro _ _ h; exact h) :
    JPT (spec := spec) w fp hp m0 M p o (le + 2 + lt) P Q :=
  MonoPT.rawIte hb hle ht1 ht2 (fun c pc' ⟨hJ, hP⟩ => ⟨hJ, hP_goto c pc' hP⟩)
    (fun _ c' _ pc₂ ⟨hJ, hQ, hB⟩ => ⟨hJ, hQ_goto c' pc₂ hQ, hB⟩) (fun _ _ _ h => h) (fun _ _ => rfl)
    (fun hbE => (hE hbE).mono (fun _ _ ⟨⟨hJ, hP⟩, hc⟩ => ⟨hJ, hP, hc⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))
    (fun hbT => (hT hbT).mono (fun _ _ ⟨⟨hJ, hP⟩, hc⟩ => ⟨hJ, hP, hc⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))

private theorem jWr {o fp hp : Nat} {m0 : Nat → Nat} (hb : BlockAt p o wrCode) :
    JMem (spec := spec) w fp hp m0 M p o 14 (fun _ => True)
      (fun c c' => ∀ i, keepWr i = true → c'.data.regs i = c.data.regs i) :=
  MonoPT.simple wrCode hb (by decide) fun c _ ⟨hJ, _⟩ _ => by
    have hr := execs_preserves keepWr wrCode c (by decide)
    have hml : ∀ x < hp + 5, (execs wrCode c).data.mem x = c.data.mem x := fun x hx =>
      execs_wrCode_mem_lt (by rw [hJ.2.2.2.1]; exact hx)
    have ⟨hJ', hB⟩ := joinInv_of_keep hJ (fun i hi => hr i (by revert hi; fin_cases i <;> decide))
      (fun x hx => (hml x (by omega)).trans (hJ.2.2.2.2 x hx))
    exact ⟨⟨hJ', hr, hB, hml⟩, wrCode_instrsTouchedBelow hJ.2.2.1 hJ.2.2.2.1 rfl (by unfold JoinCeil; rw [hr xP (by decide)]; omega)⟩

private theorem jEmitField {o k fp hp : Nat} {m0 : Nat → Nat} (hb : BlockAt p o (emitFieldCode k)) :
    JMem (spec := spec) w fp hp m0 M p o 16 (fun _ => True)
      (fun c c' => c'.data.regs xA = c.data.regs xA ∧ c'.data.regs xS = c.data.regs xS ∧
        c'.data.regs xE = c.data.regs xE ∧ c'.data.regs xF = c.data.regs xF) := by
  have h2 : JMem (spec := spec) w fp hp m0 M p (o + 14) 2 (fun _ => True)
      (fun c c' => c'.data.regs xA = c.data.regs xA ∧ c'.data.regs xS = c.data.regs xS ∧
        c'.data.regs xE = c.data.regs xE ∧ c'.data.regs xF = c.data.regs xF) :=
    MonoPT.simple [.const u5 k, .bin .add xP xP u5] (by simpa [emitFieldCode] using hb.right)
      (by simp [isSimpleAll, isSimple]) fun c _ ⟨hJ, _⟩ _ => by
      have hr := execs_preserves (fun i : Fin numRegs => decide (i = regFp ∨ i = regHp ∨ i = xW ∨ i = xD ∨ i = xA ∨ i = xS ∨ i = xE ∨ i = xF))
        [.const u5 k, .bin .add xP xP u5] c (by simp [progPreserves, instrPreserves]; decide)
      have hm := execs_mem_of_noMemSimpleAll (is := [.const u5 k, .bin .add xP xP u5]) (by simp [isNoMemSimpleAll, isNoMemSimple]) c
      have hP : (execs [.const u5 k, .bin .add xP xP u5] c).data.regs xP = c.data.regs xP + k := by esimp []
      exact ⟨⟨⟨(hr regFp (by decide)).trans hJ.1, (hr regHp (by decide)).trans hJ.2.1,
          (hr xW (by decide)).trans hJ.2.2.1, (hr xD (by decide)).trans hJ.2.2.2.1,
          fun x hx => by rw [hm]; exact hJ.2.2.2.2 x hx⟩,
        ⟨hr xA (by decide), hr xS (by decide), hr xE (by decide), hr xF (by decide)⟩,
        joinCeil_mono (by omega), fun _ _ => by rw [hm]⟩,
        noMemSimpleAll_instrsTouchedBelow _ (by simp [isNoMemSimpleAll, isNoMemSimple]) c⟩
  exact jMemSeq (jWr hb.left) h2 (by omega) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ hr1 ⟨hA, hS, hE, hF⟩ => ⟨hA.trans (hr1 xA (by decide)), hS.trans (hr1 xS (by decide)), hE.trans (hr1 xE (by decide)), hF.trans (hr1 xF (by decide))⟩)

private theorem jEmitConst {o v k fp hp : Nat} {m0 : Nat → Nat} (hb : BlockAt p o (.const u3 v :: emitFieldCode k)) :
    JMem (spec := spec) w fp hp m0 M p o 17 (fun _ => True) (fun c c' => c'.data.regs xF = c.data.regs xF) := by
  have hb' : BlockAt p o ([RAMInstr.const u3 v] ++ emitFieldCode k) := hb
  have h1 : JMem (spec := spec) w fp hp m0 M p o 1 (fun _ => True) (fun c c' => c'.data.regs xF = c.data.regs xF) :=
    MonoPT.simple _ hb'.left (by simp [isSimpleAll, isSimple]) fun c _ ⟨hJ, _⟩ _ => by
      have hr := execs_preserves keepJoinBase [.const u3 v] c (by simp [progPreserves, instrPreserves]; decide)
      have hm := execs_mem_of_noMemSimpleAll (is := [.const u3 v]) (by simp [isNoMemSimpleAll, isNoMemSimple]) c
      have ⟨hJ', hB⟩ := joinInv_of_keep hJ hr fun x hx => by rw [hm]; exact hJ.2.2.2.2 x hx
      exact ⟨⟨hJ', by esimp [], hB, fun _ _ => by rw [hm]⟩, noMemSimpleAll_instrsTouchedBelow _ (by simp [isNoMemSimpleAll, isNoMemSimple]) c⟩
  exact (jMemSeq h1 (jEmitField (by simpa using hb'.right)) (by omega) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ h1 ⟨_, _, _, h2⟩ => h2.trans h1)).len_eq (by omega)

private theorem jEmitFalse {o fp hp : Nat} {m0 : Nat → Nat} (hb : BlockAt p o emitFalseCode) :
    JMem (spec := spec) w fp hp m0 M p o 17 (fun _ => True) (fun c c' => c'.data.regs xF = c.data.regs xF) :=
  jEmitConst hb

private theorem jEmitTrue {o fp hp : Nat} {m0 : Nat → Nat} (hb : BlockAt p o emitTrueCode) :
    JMem (spec := spec) w fp hp m0 M p o 17 (fun _ => True) (fun c c' => c'.data.regs xF = c.data.regs xF) :=
  jEmitConst hb

private theorem jEmitZero2 {o fp hp : Nat} {m0 : Nat → Nat} (hb : BlockAt p o emitZero2Code) :
    JMem (spec := spec) w fp hp m0 M p o 17 (fun _ => True) (fun c c' => c'.data.regs xF = c.data.regs xF) :=
  jEmitConst hb

/-- Unified `xS ≤ xP` bit-copy loop covering `emitRawBlobCode`, `emitFramedBv256Code`, and `emitBytesCode`
with **zero** blob-length hypotheses (only `xA ≤ hp` and `xS ≤ xP`)! -/
private theorem jBitLoop {oL lm ls fp hp : Nat} {m0 : Nat → Nat} (mid st : List (RAMInstr numRegs))
    (hlm : mid.length = lm) (hls : st.length = ls)
    (hb : BlockAt p oL (.branch (.eq xS xE) (oL + (19 + lm + 14 + ls) + 2) ::
      ((rdCode ++ mid ++ wrCode ++ st) ++ [.jump oL])))
    (hmid : isNoMemSimpleAll mid = true) (hmidK : progPreserves keepWr mid = true)
    (hst : isNoMemSimpleAll st = true)
    (hstK : progPreserves (fun i => decide (i = regFp ∨ i = regHp ∨ i = xW ∨ i = xD ∨ i = xA)) st = true)
    (hstPS : ∀ c, c.data.regs xS ≤ c.data.regs xP →
      c.data.regs xP ≤ (execs st c).data.regs xP ∧ (execs st c).data.regs xS ≤ (execs st c).data.regs xP) :
    JMem (spec := spec) w fp hp m0 M p oL (19 + lm + 14 + ls + 2)
      (fun c => c.data.regs xA ≤ hp ∧ c.data.regs xS ≤ c.data.regs xP) (fun _ _ => True) := by
  intro T c0 c' hpc ⟨hJ0, hA0, hSP0⟩ hc'
  set m1 := c0.data.mem
  let I : RAMCfg numRegs → Prop := fun c => c.data.regs xA ≤ hp ∧ c.data.regs xS ≤ c.data.regs xP ∧ ∀ x < hp + 5, c.data.mem x = m1 x
  have hL := jWhile (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (m0 := m0) (I := I)
    (lb := 19 + lm + 14 + ls) hb (by simp only [List.length_append, hlm, hls]; rfl) (by omega) fun hbB => by
    have hb' : BlockAt p (oL + 1) (rdCode ++ (mid ++ (wrCode ++ st))) := by simpa only [List.append_assoc] using hbB
    obtain ⟨hbR, hb1⟩ := blockAt_split_wp 19 hb' rfl
    obtain ⟨hbM, hb2⟩ := blockAt_split_wp lm hb1 hlm
    obtain ⟨hbW, hbSt⟩ := blockAt_split_wp 14 hb2 rfl
    have sR : JPT (spec := spec) w fp hp m0 M p (oL + 1) 19 (fun c => I c ∧ condHolds c (.eq xS xE) = false) I :=
      jLoad rdCode hbR rfl (by decide) (by decide) (by decide) fun c hJ ⟨⟨hA, hSP, hm1⟩, _⟩ =>
        have hr := execs_preserves keepWr rdCode c (by decide); have hm := execs_noStore rdCode c (by decide)
        ⟨⟨by rw [hr xA (by decide)]; exact hA, by rw [hr xS (by decide), hr xP (by decide)]; exact hSP, fun x hx => by rw [hm]; exact hm1 x hx⟩,
         rdCode_instrsTouchedBelow hJ.2.2.1 rfl rfl (by unfold JoinCeil; have := Nat.div_le_div_right (c := w) hSP; omega)⟩
    have sM : JPT (spec := spec) w fp hp m0 M p (oL + 1 + 19) lm I I :=
      jLoad mid hbM hlm (isSimpleAll_of_noMemSimpleAll hmid) (progNoStore_of_noMem hmid)
        (progPreserves_mono (by intro i hi; fin_cases i <;> revert hi <;> decide) hmidK)
        fun c _ ⟨hA, hSP, hm1⟩ =>
          have hr := execs_preserves keepWr mid c hmidK; have hm := execs_mem_of_noMemSimpleAll hmid c
          ⟨⟨by rw [hr xA (by decide)]; exact hA, by rw [hr xS (by decide), hr xP (by decide)]; exact hSP, fun x hx => by rw [hm]; exact hm1 x hx⟩,
           noMemSimpleAll_instrsTouchedBelow _ hmid c⟩
    have sW : JPT (spec := spec) w fp hp m0 M p (oL + 1 + 19 + lm) 14 I I :=
      jOfMem I I (jWr hbW) (fun _ _ _ => trivial) fun c _ _ ⟨hA, hSP, hm1⟩ _ hr hm =>
        ⟨by rw [hr xA (by decide)]; exact hA, by rw [hr xS (by decide), hr xP (by decide)]; exact hSP, fun x hx => (hm x hx).trans (hm1 x hx)⟩
    have sSt : JPT (spec := spec) w fp hp m0 M p (oL + 1 + 19 + lm + 14) ls I I :=
      (MonoPT.simple st hbSt (isSimpleAll_of_noMemSimpleAll hst) fun c _ ⟨hJ, hA, hSP, hm1⟩ _ => by
        have hr := execs_preserves _ st c hstK; have hm := execs_mem_of_noMemSimpleAll hst c
        have ⟨hPge, hSP'⟩ := hstPS c hSP
        exact ⟨⟨⟨(hr regFp (by decide)).trans hJ.1, (hr regHp (by decide)).trans hJ.2.1, (hr xW (by decide)).trans hJ.2.2.1,
            (hr xD (by decide)).trans hJ.2.2.2.1, fun x hx => by rw [hm]; exact hJ.2.2.2.2 x hx⟩,
          ⟨by rw [hr xA (by decide)]; exact hA, hSP', fun x hx => by rw [hm]; exact hm1 x hx⟩, joinCeil_mono hPge⟩,
          noMemSimpleAll_instrsTouchedBelow _ hst c⟩).len_eq hls
    exact jSeqL (jSeq (jSeq sR sM) sW) sSt
  obtain ⟨hpc', ⟨hJ', ⟨_, _, hm'⟩, hB⟩, ht⟩ := hL T c0 c' hpc ⟨hJ0, hA0, hSP0, fun _ _ => rfl⟩ hc'
  exact ⟨hpc', ⟨hJ', trivial, hB, hm'⟩, ht⟩

private theorem emitRawBlob_jmem {o shift fp hp : Nat} {m0 : Nat → Nat} (hb : BlockAt p o (emitRawBlobCode shift o)) :
    JMem (spec := spec) w fp hp m0 M p o 47 (fun c => c.data.regs u1 < hp) (fun _ _ => True) := by
  let pre : List (RAMInstr numRegs) := [.const u4 1, .bin .add xA u1 u4, .const xS 0, .const u5 shift, .bin .shiftLeft xE u4 u5]
  have hPre : JMem (spec := spec) w fp hp m0 M p o 5 (fun c => c.data.regs u1 < hp)
      (fun _ c' => c'.data.regs xA ≤ hp ∧ c'.data.regs xS ≤ c'.data.regs xP) :=
    MonoPT.simple pre hb.left (by simp [pre, isSimpleAll, isSimple]) fun c _ ⟨hJ, hu1⟩ _ => by
      have hr := execs_preserves keepJoinBase pre c (by simp [pre, progPreserves, instrPreserves]; decide)
      have hm := execs_mem_of_noMemSimpleAll (is := pre) (by simp [pre, isNoMemSimpleAll, isNoMemSimple]) c
      have ⟨hJ', hB⟩ := joinInv_of_keep hJ hr fun x hx => by rw [hm]; exact hJ.2.2.2.2 x hx
      exact ⟨⟨hJ', ⟨by esimp [pre]; omega, by esimp [pre]⟩, hB, fun _ _ => by rw [hm]⟩,
        noMemSimpleAll_instrsTouchedBelow _ (is := pre) (by simp [pre, isNoMemSimpleAll, isNoMemSimple]) c⟩
  have hLoop := jBitLoop (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (m0 := m0) (lm := 3) (ls := 4)
    mask8Code ([.const u5 8, .bin .add xP xP u5] ++ stepS8Code) rfl rfl
    (by simpa [emitRawBlobCode, rawSegLoop, rawBodyCode, emitFieldCode, List.append_assoc] using hb.right)
    (by decide) (by decide) (by decide) (by decide) (fun c h => by esimp [stepS8Code]; omega)
  exact (jMemSeq hPre hLoop (by omega) (fun _ _ _ _ _ hq => hq) (fun _ _ _ _ _ _ _ => trivial)).len_eq (by omega)

private theorem emitFramedBv256_jmem {o fp hp : Nat} {m0 : Nat → Nat} (hb : BlockAt p o (emitFramedBv256Code o)) :
    JMem (spec := spec) w fp hp m0 M p o 66 (fun c => c.data.regs u1 < hp) (fun _ _ => True) := by
  let pre : List (RAMInstr numRegs) := [.const u4 1, .bin .add xA u1 u4, .const xS 0, .const u5 8, .bin .shiftLeft xE u4 u5]
  have hPre : JMem (spec := spec) w fp hp m0 M p o 5 (fun c => c.data.regs u1 < hp)
      (fun _ c' => c'.data.regs xA ≤ hp ∧ c'.data.regs xS ≤ c'.data.regs xP) :=
    MonoPT.simple pre hb.left.left (by decide) fun c _ ⟨hJ, hu1⟩ _ => by
      have hr := execs_preserves keepJoinBase pre c (by decide); have hm := execs_noStore pre c (by decide)
      have ⟨hJ', hB⟩ := joinInv_of_keep hJ hr fun x hx => by rw [hm]; exact hJ.2.2.2.2 x hx
      exact ⟨⟨hJ', ⟨by esimp [pre]; omega, by esimp [pre]⟩, hB, fun _ _ => by rw [hm]⟩, noMemSimpleAll_instrsTouchedBelow _ (is := pre) (by decide) c⟩
  have hLoop := jBitLoop (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (m0 := m0) (lm := 5) (ls := 4)
    fixCode ([.const u5 9, .bin .add xP xP u5] ++ stepS8Code) rfl rfl
    (by simpa [emitFramedBv256Code, convSegLoop, convBodyCode, emitFieldCode, List.append_assoc] using hb.left.right)
    (by decide) (by decide) (by decide) (by decide) (fun c h => by esimp [stepS8Code]; omega)
  exact (jMemSeq ((jMemSeq (Q := fun _ _ => True) hPre hLoop (by omega) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => trivial)).len_eq (len' := 49) (by omega))
    (jEmitFalse (by simpa [emitFramedBv256Code, convSegLoop, convBodyCode, Nat.add_assoc] using hb.right))
    (by omega) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)).len_eq (by omega)

private theorem emitBytes_jmem {o fp hp : Nat} {m0 : Nat → Nat} (hb : BlockAt p o (emitBytesCode o)) :
    JMem (spec := spec) w fp hp m0 M p o 60 (fun c => c.data.regs u1 < hp) (fun _ _ => True) := by
  let pre : List (RAMInstr numRegs) := [.load u2 u1, .const u4 1, .bin .sub xE u2 u4, .bin .add xA u1 u4, .const xS 0]
  have hPre : JMem (spec := spec) w fp hp m0 M p o 5 (fun c => c.data.regs u1 < hp)
      (fun _ c' => c'.data.regs xA ≤ hp ∧ c'.data.regs xS ≤ c'.data.regs xP) :=
    MonoPT.simple pre hb.left.left (by decide) fun c _ ⟨hJ, hu1⟩ _ => by
      have hr := execs_preserves keepJoinBase pre c (by decide); have hm := execs_noStore pre c (by decide)
      have ⟨hJ', hB⟩ := joinInv_of_keep hJ hr fun x hx => by rw [hm]; exact hJ.2.2.2.2 x hx
      exact ⟨⟨hJ', ⟨by esimp [pre]; omega, by esimp [pre]⟩, hB, fun _ _ => by rw [hm]⟩,
        by unfold JoinCeil; rw [hr xP (by decide)]; tsimp [pre]; omega⟩
  have hLoop := jBitLoop (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (m0 := m0) (lm := 0) (ls := 3)
    [] stepCode rfl rfl (by simpa [emitBytesCode, copyLoop, bodyCode, List.append_assoc] using hb.left.right)
    (by decide) (by decide) (by decide) (by decide) (fun c h => by esimp [stepCode]; omega)
  exact (jMemSeq ((jMemSeq (Q := fun _ _ => True) hPre hLoop (by omega) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => trivial)).len_eq (len' := 43) (by omega))
    (jEmitFalse (by simpa [emitBytesCode, Nat.add_assoc] using hb.right))
    (by omega) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)).len_eq (by omega)

private theorem emitNat_jmem {o fp hp : Nat} {m0 : Nat → Nat} (hb : BlockAt p o (emitNatCode o)) :
    JMem (spec := spec) w fp hp m0 M p o 82 (fun _ => True) (fun _ _ => True) := by
  intro T c0 c' hpc ⟨hJ, _⟩ hc'; set m1 := c0.data.mem
  let I : RAMCfg numRegs → Prop := fun s => ∀ x < hp + 5, s.data.mem x = m1 x
  have hnm' : ∀ {o' len' : Nat} (is : List (RAMInstr numRegs)), BlockAt p o' is → is.length = len' →
      isNoMemSimpleAll is = true → progPreserves keepJoinBase is = true → JPT (spec := spec) w fp hp m0 M p o' len' I I :=
    fun is hb' hl hnm hkp => jLoad is hb' hl (isSimpleAll_of_noMemSimpleAll hnm) (progNoStore_of_noMem hnm) hkp
      fun c _ hm1 => ⟨fun x hx => by rw [execs_mem_of_noMemSimpleAll hnm c]; exact hm1 x hx, noMemSimpleAll_instrsTouchedBelow _ hnm c⟩
  have hAll := jSeqL (len := 82) (jSeq (jSeq (jSeq
    (hnm' (len' := 9) natSetupCode hb.left.left.left.left rfl (by decide) (by decide))
    (jWhile (I := I) (lb := 30) (by simpa [emitNatCode, InlineGhostState.nat4Loop, InlineGhostState.nat4BodyCode] using hb.left.left.left.right) (by simp) (by omega) fun hbB =>
      jSeqL (jConseq (hnm' (len' := 14) nat4StepCode hbB.left rfl (by decide) (by decide)) (fun _ _ h => h.1) (fun _ _ h => h))
        (jOfMem I I (jEmitField (by simpa [nat4StepCode] using hbB.right))
          (fun _ _ _ => trivial) (fun _ _ _ hm1 _ _ hm x hx => (hm x hx).trans (hm1 x hx)))))
    (hnm' (len' := 1) [.const xE 0] (by simpa [emitNatCode, InlineGhostState.nat4Loop, InlineGhostState.nat4BodyCode, Nat.add_assoc] using hb.left.left.right) rfl (by decide) (by decide)))
    (jWhile (I := I) (lb := 21) (by simpa [emitNatCode, InlineGhostState.nat4Loop, InlineGhostState.nat4BodyCode, InlineGhostState.nat1Loop, InlineGhostState.nat1BodyCode, Nat.add_assoc] using hb.left.right) (by simp) (by omega) fun hbB =>
      jSeqL (jConseq (hnm' (len' := 5) nat1StepCode hbB.left rfl (by decide) (by decide)) (fun _ _ h => h.1) (fun _ _ h => h))
        (jOfMem I I (jEmitField (by simpa [nat1StepCode] using hbB.right))
          (fun _ _ _ => trivial) (fun _ _ _ hm1 _ _ hm x hx => (hm x hx).trans (hm1 x hx)))))
    (jOfMem I I (jEmitZero2 (by simpa [emitNatCode, InlineGhostState.nat4Loop, InlineGhostState.nat4BodyCode, InlineGhostState.nat1Loop, InlineGhostState.nat1BodyCode, Nat.add_assoc] using hb.right))
      (fun _ _ _ => trivial) (fun _ _ _ hm1 _ _ hm x hx => (hm x hx).trans (hm1 x hx)))
  obtain ⟨hpc', ⟨hJ', hm', hB⟩, ht⟩ := hAll T c0 c' hpc ⟨hJ, fun _ _ => rfl⟩ hc'
  exact ⟨hpc', ⟨hJ', trivial, hB, hm'⟩, ht⟩

private theorem navSpine_jpt {o dst fp hp : Nat} {m0 : Nat → Nat} (hslot : fp + (dst + 1) < hp) :
    ∀ (k : Nat), BlockAt p o (navSpineCode dst k) → (∀ j < k, spinePtr m0 (m0 (fp + (dst + 1))) j + 1 < hp) →
      JPT (spec := spec) w fp hp m0 M p o (4 + 2 * k) (fun _ => True)
        (fun c' => c'.data.regs u1 = spinePtr m0 (m0 (fp + (dst + 1))) k ∧ c'.data.regs u4 = 1)
  | 0, hb, _ =>
    (jLoad (len := 4) [.const u4 1, .const u1 (dst + 1), .bin .add u1 regFp u1, .load u1 u1]
      (by simpa [navSpineCode, navHops] using hb) rfl (by simp [isSimpleAll, isSimple])
      (by simp [progNoStore, instrNoStore]) (by simp [progPreserves, instrPreserves]; decide) fun c hJ _ =>
        ⟨by esimp [hJ.1, hJ.2.2.2.2 _ hslot, spinePtr], by tsimp [hJ.1]; unfold JoinCeil; omega⟩).len_eq (by omega)
  | k + 1, hb, hsp => by
    have hb' : BlockAt p o (navSpineCode dst k ++ [.bin .add u1 u1 u4, .load u1 u1]) := by simpa [navSpineCode, navHops] using hb
    exact jSeqL (navSpine_jpt hslot k hb'.left (fun j hj => hsp j (by omega)))
      (jLoad (len := 2) [.bin .add u1 u1 u4, .load u1 u1] (by simpa [navSpineCode_length] using hb'.right) rfl (by decide) (by decide) (by decide)
        fun c hJ ⟨hu1, hu4⟩ => ⟨by esimp [hu1, hu4, hJ.2.2.2.2 _ (hsp k (by omega)), spinePtr],
          by tsimp [hu1, hu4]; have := hsp k (by omega); unfold JoinCeil; omega⟩) (by omega) (by omega)

private theorem emitSpineBool_mono {o dst k fp hp : Nat} {m0 : Nat → Nat} (hb : BlockAt p o (emitSpineBoolCode dst k))
    (hslot : fp + (dst + 1) < hp) (hsp : ∀ j ≤ k, spinePtr m0 (m0 (fp + (dst + 1))) j + 1 < hp) :
    MonoInv (spec := spec) w M p o (21 + 2 * k) (JoinInv w fp hp m0) (JoinCeil w hp) :=
  jToMono (jSeqL (jSeq (jConseq (navSpine_jpt hslot k hb.left.left (fun j hj => hsp j (by omega))) (fun _ _ h => h) (fun _ _ h => h.1))
    (jLoad (len := 1) [.load u3 u1] (by simpa [emitSpineBoolCode] using hb.left.right) rfl (by decide) (by decide) (by decide)
      fun c _ hu1 => ⟨trivial, by tsimp [hu1]; have := hsp k le_rfl; unfold JoinCeil; omega⟩) (by omega))
    (jOfMem (fun _ => True) (fun _ => True) (jEmitField (by simpa [emitSpineBoolCode, show o + (4 + 2 * k + 1) = o + (5 + 2 * k) by omega] using hb.right))
      (fun _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)) (by omega) (by omega))

private theorem emitSpineBlob_mono {o dst k shift fp hp : Nat} {m0 : Nat → Nat}
    (hb : BlockAt p o (emitSpineBlobCode dst k shift o)) (hslot : fp + (dst + 1) < hp)
    (hsp : ∀ j ≤ k, spinePtr m0 (m0 (fp + (dst + 1))) j + 1 < hp) (hptr : m0 (spinePtr m0 (m0 (fp + (dst + 1))) k) < hp) :
    MonoInv (spec := spec) w M p o (52 + 2 * k) (JoinInv w fp hp m0) (JoinCeil w hp) :=
  jToMono (jSeqL (jSeq (jConseq (navSpine_jpt hslot k hb.left.left (fun j hj => hsp j (by omega))) (fun _ _ h => h) (fun _ _ h => h.1))
    (jLoad (len := 1) [.load u1 u1] (by simpa [emitSpineBlobCode] using hb.left.right) rfl (by decide) (by decide) (by decide)
      fun c hJ hu1 => have hpk : spinePtr m0 (m0 (fp + (dst + 1))) k < hp := by have := hsp k le_rfl; omega
        ⟨by esimp [hu1, hJ.2.2.2.2 _ hpk]; exact hptr, by tsimp [hu1]; unfold JoinCeil; omega⟩) (by omega))
    (jOfMem (fun c => c.data.regs u1 < hp) (fun _ => True)
      (emitRawBlob_jmem (by simpa [emitSpineBlobCode, show o + (4 + 2 * k + 1) = o + (5 + 2 * k) by omega] using hb.right))
      (fun _ _ h => h) (fun _ _ _ _ _ _ _ => trivial)) (by omega) (by omega))

private theorem emitRemId_mono {o dst fp hp : Nat} {m0 : Nat → Nat} (hb : BlockAt p o (emitRemIdCode dst o))
    (hslot : fp + (dst + 1) < hp) (hsp : ∀ j ≤ 3, spinePtr m0 (m0 (fp + (dst + 1))) j + 1 < hp)
    (hrem : let p3 := spinePtr m0 (m0 (fp + (dst + 1))) 3; m0 p3 ≠ 0 → m0 p3 < hp ∧ m0 (m0 p3) < hp) :
    MonoInv (spec := spec) w M p o 97 (JoinInv w fp hp m0) (JoinCeil w hp) := by
  set p3 := spinePtr m0 (m0 (fp + (dst + 1))) 3; have hp3 : p3 < hp := by have := hsp 3 le_rfl; omega
  exact jToMono (jSeqL (jSeq (jConseq (navSpine_jpt hslot 3 hb.left.left (fun j hj => hsp j (by omega))) (fun _ _ h => h) (fun _ _ h => h.1))
    (jLoad (len := 2) (Q := fun c' => c'.data.regs u2 = m0 p3 ∧ c'.data.regs u4 = 0)
      [.load u2 u1, .const u4 0] (by simpa [emitRemIdCode] using hb.left.right) rfl (by decide) (by decide) (by decide)
      fun c hJ hu1 => ⟨⟨by esimp [hu1, hJ.2.2.2.2 p3 hp3, p3], by esimp []⟩, by tsimp [hu1]; unfold JoinCeil; omega⟩))
    (jIte (P := fun c => c.data.regs u2 = m0 p3 ∧ c.data.regs u4 = 0) (Q := fun _ => True)
      (le := 66) (lt := 17) (by simpa [emitRemIdCode, List.append_assoc, Nat.add_assoc] using hb.right) (by simp) (by omega) (by omega)
      (fun hbS => by
        by_cases hne : m0 p3 = 0
        · exact MonoPT.vacuous fun c _ ⟨_, ⟨hu2, hu4⟩, hcnd⟩ => by simp [condHolds, hu2, hu4, hne] at hcnd
        · obtain ⟨hbox, hik⟩ := hrem hne
          have hbS' : BlockAt p (o + 13) ([.load xF u2] ++ emitTrueCode ++ [.copy u1 xF] ++ emitRawBlobCode 8 (o + 32)) := by
            simpa [remIdSomeCode, show o + 12 + 1 = o + 13 by omega, show o + 13 + 19 = o + 32 by omega] using hbS
          exact jSeqL (jSeq (jSeq
            (jConseq (jLoad (len := 1) (P := fun c => c.data.regs u2 = m0 p3) (Q := fun c' => c'.data.regs xF < hp)
              [.load xF u2] hbS'.left.left.left rfl (by decide) (by decide) (by decide) fun c hJ hu2 =>
              ⟨by esimp [hu2, hJ.2.2.2.2 _ hbox]; exact hik, by tsimp [hu2]; unfold JoinCeil; omega⟩) (fun _ _ h => h.1.1) (fun _ _ h => h))
            (jOfMem (fun c => c.data.regs xF < hp) (fun c => c.data.regs xF < hp)
              (jEmitTrue (by simpa [Nat.add_assoc] using hbS'.left.left.right))
              (fun _ _ _ => trivial) (fun _ _ _ hxF _ hxF' _ => hxF'.symm ▸ hxF)))
            (jLoad (len := 1) [.copy u1 xF] (by simpa [Nat.add_assoc] using hbS'.left.right) rfl (by decide) (by decide) (by decide)
              fun c _ hxF => ⟨by esimp []; exact hxF, noMemSimpleAll_instrsTouchedBelow _ (by decide) c⟩))
            (jOfMem (fun c => c.data.regs u1 < hp) (fun _ => True)
              (emitRawBlob_jmem (by simpa [Nat.add_assoc] using hbS'.right))
              (fun _ _ h => h) (fun _ _ _ _ _ _ _ => trivial)))
      (fun hbF => jOfMem _ (fun _ => True) (jEmitFalse hbF) (fun _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial))))

private theorem scField_jpt {o len shift fp hp scPtr : Nat} {m0 : Nat → Nat} (nav : List (RAMInstr numRegs))
    (hb : BlockAt p o (nav ++ emitRawBlobCode shift (o + len))) (hlen : nav.length = len)
    (hNav : ∀ c, JoinInv w fp hp m0 c → c.data.mem hp = scPtr → (execs nav c).data.regs u1 < hp ∧ InstrsTouchedBelow (JoinCeil w hp c) nav c)
    (hsimp : isSimpleAll nav = true := by decide) (hns : progNoStore nav = true := by decide)
    (hkp : progPreserves keepJoinBase nav = true := by decide) :
    JPT (spec := spec) w fp hp m0 M p o (len + 47) (fun c => c.data.mem hp = scPtr) (fun c => c.data.mem hp = scPtr) :=
  jSeqL (jLoad nav hb.left hlen hsimp hns hkp fun c hJ hsc => let ⟨hu1, ht⟩ := hNav c hJ hsc; ⟨⟨hu1, by rw [execs_noStore nav c hns]; exact hsc⟩, ht⟩)
    (jOfMem (fun c => c.data.regs u1 < hp ∧ c.data.mem hp = scPtr) (fun c => c.data.mem hp = scPtr)
      (emitRawBlob_jmem (by simpa [hlen] using hb.right)) (fun _ _ h => h.1) (fun _ _ _ ⟨_, hsc⟩ _ _ hm => (hm hp (by omega)).trans hsc))

private theorem emitSc_mono {o dst fp hp : Nat} {m0 : Nat → Nat} (hb : BlockAt p o (emitScCode dst o))
    (hslot : fp + (dst + 1) < hp) (hsp : ∀ j ≤ 9, spinePtr m0 (m0 (fp + (dst + 1))) j + 1 < hp)
    (hsc : let p9 := spinePtr m0 (m0 (fp + (dst + 1))) 9; m0 p9 ≠ 0 →
      let sc := m0 (m0 p9); let p1 := m0 sc; let p2 := m0 (sc + 1)
      m0 p9 < hp ∧ sc + 1 < hp ∧ p1 + 1 < hp ∧ p2 + 1 < hp ∧
      m0 p1 < hp ∧ m0 (p1 + 1) < hp ∧ m0 p2 < hp ∧ m0 (p2 + 1) < hp) :
    MonoInv (spec := spec) w M p o 269 (JoinInv w fp hp m0) (JoinCeil w hp) := by
  set p9 := spinePtr m0 (m0 (fp + (dst + 1))) 9; have hp9 : p9 < hp := by have := hsp 9 le_rfl; omega
  exact jToMono (jSeqL (jSeq (jConseq (navSpine_jpt hslot 9 hb.left.left (fun j hj => hsp j (by omega))) (fun _ _ h => h) (fun _ _ h => h.1))
    (jLoad (len := 2) (Q := fun c' => c'.data.regs u2 = m0 p9 ∧ c'.data.regs u4 = 0)
      [.load u2 u1, .const u4 0] (by simpa [emitScCode] using hb.left.right) rfl (by decide) (by decide) (by decide)
      fun c hJ hu1 => ⟨⟨by esimp [hu1, hJ.2.2.2.2 p9 hp9, p9], by esimp []⟩, by tsimp [hu1]; unfold JoinCeil; omega⟩))
    (jIte (P := fun c => c.data.regs u2 = m0 p9 ∧ c.data.regs u4 = 0) (Q := fun _ => True)
      (le := 226) (lt := 17) (by simpa [emitScCode, List.append_assoc, Nat.add_assoc] using hb.right) (by simp) (by omega) (by omega)
      (fun hbS => by
        by_cases hne : m0 p9 = 0
        · exact MonoPT.vacuous fun c _ ⟨_, ⟨hu2, hu4⟩, hcnd⟩ => by simp [condHolds, hu2, hu4, hne] at hcnd
        · obtain ⟨hbox, hsc_lt, hp1_lt, hp2_lt, hpub, hpriv, hck, hidx⟩ := hsc hne
          set sc := m0 (m0 p9); set p1 := m0 sc; set p2 := m0 (sc + 1)
          have hbS' : BlockAt p (o + 24 + 1) (((([.load u1 u2, .store regHp u1] ++ emitTrueCode) ++
              (scPubNav ++ emitRawBlobCode 8 (o + 25 + 22))) ++ (scPrivNav ++ emitRawBlobCode 8 (o + 25 + 74))) ++
              (scCkNav ++ emitRawBlobCode 8 (o + 25 + 126)) ++ (scIdxNav ++ emitRawBlobCode 5 (o + 25 + 179))) := by
            simpa [scSomeCode, show o + 24 + 1 = o + 25 by omega] using hbS
          obtain ⟨hb01234, hbF4⟩ := blockAt_split_wp 173 hbS' (by simp [scPubNav, scPrivNav, scCkNav, InlineGhostState.emitRawBlobCode_length])
          obtain ⟨hb0123, hbF3⟩ := blockAt_split_wp 121 hb01234 (by simp [scPubNav, scPrivNav, InlineGhostState.emitRawBlobCode_length])
          obtain ⟨hb012, hbF2⟩ := blockAt_split_wp 69 hb0123 (by simp [scPubNav, InlineGhostState.emitRawBlobCode_length])
          obtain ⟨hb01, hbF1⟩ := blockAt_split_wp 19 hb012 (by simp)
          obtain ⟨hbS0, hbST⟩ := blockAt_split_wp 2 hb01 rfl
          exact jConseq (jSeqL (jSeq (jSeq (jSeq (jSeq
            (jConseq (jStep (len := 2) (P := fun c => c.data.regs u2 = m0 p9) (Q := fun c' => c'.data.mem hp = sc)
              [.load u1 u2, .store regHp u1] hbS0 rfl (by decide) (by decide) fun c hJ hu2 =>
              ⟨fun x hx => by esimp [hJ.2.1, show x ≠ hp by omega, hJ.2.2.2.2 x hx],
               by esimp [hJ.2.1, hu2, hJ.2.2.2.2 _ hbox, sc], by tsimp [hJ.2.1, hu2]; unfold JoinCeil; omega⟩) (fun _ _ h => h.1.1) (fun _ _ h => h))
            (jOfMem (fun c => c.data.mem hp = sc) (fun c => c.data.mem hp = sc) (jEmitTrue hbST)
              (fun _ _ _ => trivial) (fun _ _ _ h _ _ hm => (hm hp (by omega)).trans h)))
            (scField_jpt (scPtr := sc) (len := 3) scPubNav (by simpa [show o + 24 + 1 + 19 + 3 = o + 25 + 22 by omega] using hbF1) rfl fun c hJ h =>
              ⟨by esimp [scPubNav, hJ.2.1, h, hJ.2.2.2.2 sc (by omega), hJ.2.2.2.2 p1 (by omega), p1]; exact hpub,
               by tsimp [scPubNav, hJ.2.1, h, hJ.2.2.2.2 sc (by omega)]; unfold JoinCeil; omega⟩))
            (scField_jpt (scPtr := sc) (len := 5) scPrivNav (by simpa [show o + 24 + 1 + 69 + 5 = o + 25 + 74 by omega] using hbF2) rfl fun c hJ h =>
              ⟨by esimp [scPrivNav, hJ.2.1, h, hJ.2.2.2.2 sc (by omega), hJ.2.2.2.2 (p1 + 1) hp1_lt, p1]; exact hpriv,
               by tsimp [scPrivNav, hJ.2.1, h, hJ.2.2.2.2 sc (by omega)]; unfold JoinCeil; omega⟩))
            (scField_jpt (scPtr := sc) (len := 5) scCkNav (by simpa [show o + 24 + 1 + 121 + 5 = o + 25 + 126 by omega] using hbF3) rfl fun c hJ h =>
              ⟨by esimp [scCkNav, hJ.2.1, h, hJ.2.2.2.2 (sc + 1) hsc_lt, hJ.2.2.2.2 p2 (by omega), p2]; exact hck,
               by tsimp [scCkNav, hJ.2.1, h, hJ.2.2.2.2 (sc + 1) hsc_lt]; unfold JoinCeil; omega⟩))
            (scField_jpt (scPtr := sc) (len := 6) scIdxNav (by simpa [show o + 24 + 1 + 173 + 6 = o + 25 + 179 by omega] using hbF4) rfl fun c hJ h =>
              ⟨by esimp [scIdxNav, hJ.2.1, h, hJ.2.2.2.2 (sc + 1) hsc_lt, hJ.2.2.2.2 (p2 + 1) hp2_lt, p2]; exact hidx,
               by tsimp [scIdxNav, hJ.2.1, h, hJ.2.2.2.2 (sc + 1) hsc_lt]; unfold JoinCeil; omega⟩))
            (fun _ _ h => h) (fun _ _ _ => trivial))
      (fun hbF => jOfMem _ (fun _ => True) (jEmitFalse hbF) (fun _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial))))

private theorem emitPqSt_mono {o dst fp hp : Nat} {m0 : Nat → Nat} (hb : BlockAt p o (emitPqStCode dst o))
    (hslot : fp + (dst + 1) < hp) (hsp : ∀ j < 11, spinePtr m0 (m0 (fp + (dst + 1))) j + 1 < hp)
    (hpq : spinePtr m0 (m0 (fp + (dst + 1))) 11 < hp) :
    MonoInv (spec := spec) w M p o 86 (JoinInv w fp hp m0) (JoinCeil w hp) :=
  jToMono (jSeqL
    (jConseq (navSpine_jpt hslot 11 hb.left hsp) (fun _ _ h => h) (fun _ _ h => h.1.symm ▸ hpq))
    (jOfMem (fun c => c.data.regs u1 < hp) (fun _ => True) (emitBytes_jmem (by simpa [emitPqStCode] using hb.right))
      (fun _ _ h => h) (fun _ _ _ _ _ _ _ => trivial)))

private theorem emitEp_mono {o dst fp hp : Nat} {m0 : Nat → Nat} (hb : BlockAt p o (emitEpCode dst o))
    (hslot : fp + (dst + 1) < hp) (hsp : ∀ j ≤ 7, spinePtr m0 (m0 (fp + (dst + 1))) j + 1 < hp) :
    MonoInv (spec := spec) w M p o 101 (JoinInv w fp hp m0) (JoinCeil w hp) :=
  jToMono (jSeqL (jSeq (jConseq (navSpine_jpt hslot 7 hb.left.left (fun j hj => hsp j (by omega))) (fun _ _ h => h) (fun _ _ h => h.1))
    (jLoad (len := 1) [.load xF u1] (by simpa [emitEpCode] using hb.left.right) rfl (by decide) (by decide) (by decide)
      fun c _ hu1 => ⟨trivial, by tsimp [hu1]; have := hsp 7 le_rfl; unfold JoinCeil; omega⟩))
    (jOfMem (fun _ => True) (fun _ => True) (emitNat_jmem (by simpa [emitEpCode, Nat.add_assoc] using hb.right))
      (fun _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)))

private def CellsChain (m0 : Nat → Nat) (hp : Nat) (P : Nat → Prop) : Nat → Nat → Prop
  | 0, _ => True
  | k + 1, cell => cell + 1 < hp ∧ P (m0 cell) ∧ CellsChain m0 hp P k (m0 (cell + 1))

private theorem cellsChain_of_forall {m0 : Nat → Nat} {hp : Nat} {P : Nat → Prop} :
    ∀ (n head : Nat), (∀ k < n, cellPtr m0 head k + 1 < hp ∧ P (m0 (cellPtr m0 head k))) → CellsChain m0 hp P n head
  | 0, _, _ => trivial
  | k + 1, head, h => ⟨(h 0 (by omega)).1, (h 0 (by omega)).2, cellsChain_of_forall k (m0 (head + 1)) fun j hj => h (j + 1) (by omega)⟩

private theorem cellsChain_mono_n {m0 : Nat → Nat} {hp : Nat} {P : Nat → Prop} :
    ∀ {n1 n2 head : Nat}, n1 ≤ n2 → CellsChain m0 hp P n2 head → CellsChain m0 hp P n1 head
  | 0, _, _, _, _ => trivial
  | _ + 1, 0, _, hle, _ => by omega
  | _ + 1, _ + 1, _, hle, ⟨hc, hp0, hrest⟩ => ⟨hc, hp0, cellsChain_mono_n (by omega) hrest⟩

private theorem cEpsDec_jpt {o fp hp : Nat} {m0 : Nat → Nat} {P : Nat → Prop} (hb : BlockAt p o cEpsDec) :
    JPT (spec := spec) w fp hp m0 M p o 5
      (fun c => 1 ≤ c.data.mem hp ∧ CellsChain m0 hp P (c.data.mem hp - 1) (c.data.mem (hp + 1)))
      (fun c' => c'.data.regs u2 = c'.data.mem hp ∧ c'.data.regs u4 = 0 ∧ CellsChain m0 hp P (c'.data.mem hp) (c'.data.mem (hp + 1))) :=
  jStep cEpsDec hb rfl (by decide) (by decide) fun c hJ ⟨_, hc⟩ =>
    ⟨fun x hx => by esimp [cEpsDec, hJ.2.1, show x ≠ hp by omega, hJ.2.2.2.2 x hx],
     by esimp [cEpsDec, hJ.2.1, hc], by tsimp [cEpsDec, hJ.2.1]; unfold JoinCeil; omega⟩

private theorem emitCEps_mono {o dst fp hp : Nat} {m0 : Nat → Nat} (hb : BlockAt p o (emitCEpsCode dst o))
    (hslot : fp + (dst + 1) < hp) (hsp : ∀ j ≤ 8, spinePtr m0 (m0 (fp + (dst + 1))) j + 1 < hp)
    (hhdr : m0 (spinePtr m0 (m0 (fp + (dst + 1))) 8) + 1 < hp)
    (hch : let hdr := m0 (spinePtr m0 (m0 (fp + (dst + 1))) 8); CellsChain m0 hp (fun _ => True) (m0 hdr) (m0 (hdr + 1))) :
    MonoInv (spec := spec) w M p o 158 (JoinInv w fp hp m0) (JoinCeil w hp) := by
  set p8 := spinePtr m0 (m0 (fp + (dst + 1))) 8; set hdr := m0 p8; have hp8 : p8 < hp := by have := hsp 8 le_rfl; omega
  let LInv : RAMCfg numRegs → Prop := fun c => c.data.regs u2 = c.data.mem hp ∧ c.data.regs u4 = 0 ∧
    CellsChain m0 hp (fun _ => True) (c.data.mem hp) (c.data.mem (hp + 1))
  exact jToMono (jSeqL (jSeq (jSeq
    (navSpine_jpt hslot 8 hb.left.left.left (fun j hj => hsp j (by omega)))
    (jStep (len := 8) InlineGhostState.cEpsInitCode (by simpa [cEpsSetup] using hb.left.left.right) rfl (by decide) (by decide)
      fun c hJ ⟨hu1, hu4⟩ =>
        have hcp8 : c.data.mem p8 = hdr := hJ.2.2.2.2 p8 hp8
        ⟨fun x hx => by esimp [InlineGhostState.cEpsInitCode, hJ.2.1, hu4, show x ≠ hp + 1 by omega, show x ≠ hp by omega, hJ.2.2.2.2 x hx],
         by esimp [LInv, InlineGhostState.cEpsInitCode, hJ.2.1, hu1, hu4, show spinePtr m0 (m0 (fp + (dst + 1))) 8 = p8 from rfl,
              hcp8, hJ.2.2.2.2 hdr (by omega), hJ.2.2.2.2 (hdr + 1) hhdr, show hdr + 1 ≠ hp by omega, hch],
         by tsimp [InlineGhostState.cEpsInitCode, hJ.2.1, hu1, hu4, show spinePtr m0 (m0 (fp + (dst + 1))) 8 = p8 from rfl, hcp8]; unfold JoinCeil; omega⟩))
    (jWhile (I := LInv) (lb := 111) (by simpa [emitCEpsCode, cEpsSetup, InlineGhostState.cEpsInitCode, InlineGhostState.cEpsLoop] using hb.left.right)
      (by simp [cEpsBody, cEpsLoadCell, cEpsDec]) (by omega) fun hbB => by
      have hbB' : BlockAt p (o + 28 + 1) (emitTrueCode ++ cEpsLoadCell ++ emitNatCode (o + 28 + 1 + 24) ++ cEpsDec) := by
        simpa [cEpsBody] using hbB
      obtain ⟨hb123, hb4⟩ := blockAt_split_wp 106 hbB' (by simp [cEpsLoadCell, InlineGhostState.emitNatCode_length])
      obtain ⟨hb12, hb3⟩ := blockAt_split_wp 24 hb123 (by simp [cEpsLoadCell]); obtain ⟨hb1, hb2⟩ := blockAt_split_wp 17 hb12 rfl
      exact jSeqL (jSeq (jSeq
        (jOfMem (fun c => LInv c ∧ condHolds c (.eq u2 u4) = false)
          (fun c => 1 ≤ c.data.mem hp ∧ CellsChain m0 hp (fun _ => True) (c.data.mem hp) (c.data.mem (hp + 1))) (jEmitTrue hb1)
          (fun _ _ _ => trivial) fun c c' _ ⟨⟨hu2, hu4, hc⟩, hcnd⟩ _ _ hm => by
            simp only [condHolds, decide_eq_false_iff_not] at hcnd; rw [hm hp (by omega), hm (hp + 1) (by omega)]; exact ⟨by omega, hc⟩)
        (jStep (len := 7) cEpsLoadCell hb2 rfl (by decide) (by decide) fun c hJ ⟨hpos, hc⟩ => by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c.data.mem hp ≠ 0); rw [hk] at hc; obtain ⟨hcell, _, hrest⟩ := hc
          exact ⟨fun x hx => by esimp [cEpsLoadCell, hJ.2.1, show x ≠ hp + 1 by omega, hJ.2.2.2.2 x hx],
            by esimp [cEpsLoadCell, hJ.2.1, hk, hJ.2.2.2.2 _ hcell, hrest], by tsimp [cEpsLoadCell, hJ.2.1]; unfold JoinCeil; omega⟩))
        (jOfMem (fun c => 1 ≤ c.data.mem hp ∧ CellsChain m0 hp (fun _ => True) (c.data.mem hp - 1) (c.data.mem (hp + 1)))
          (fun c => 1 ≤ c.data.mem hp ∧ CellsChain m0 hp (fun _ => True) (c.data.mem hp - 1) (c.data.mem (hp + 1)))
          (emitNat_jmem (by simpa [Nat.add_assoc] using hb3)) (fun _ _ _ => trivial)
          fun _ _ _ ⟨hpos, hc⟩ _ _ hm => by rw [hm hp (by omega), hm (hp + 1) (by omega)]; exact ⟨hpos, hc⟩))
        (cEpsDec_jpt (P := fun _ => True) hb4)))
    (jOfMem LInv (fun _ => True) (jEmitFalse (by simpa [emitCEpsCode, cEpsSetup, InlineGhostState.cEpsInitCode, InlineGhostState.cEpsLoop, Nat.add_assoc] using hb.right))
      (fun _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)))

private def MkPred (m0 : Nat → Nat) (hp : Nat) (mk : Nat) : Prop :=
  mk + 1 < hp ∧ m0 mk < hp ∧ m0 (mk + 1) < hp

private def RcPred (m0 : Nat → Nat) (hp : Nat) (rc : Nat) : Prop :=
  rc + 1 < hp ∧ m0 rc < hp ∧ m0 (rc + 1) + 1 < hp ∧
  (let p2 := m0 (rc + 1); let ck := m0 p2; let mkHdr := m0 (p2 + 1)
   (ck ≠ 0 → ck < hp ∧ m0 ck + 1 < hp ∧ m0 (m0 ck) < hp ∧ m0 (m0 ck + 1) < hp) ∧
   mkHdr + 1 < hp ∧ CellsChain m0 hp (MkPred m0 hp) (m0 mkHdr) (m0 (mkHdr + 1)))

private theorem ckIte_jpt {o fp hp ckPtr : Nat} {m0 m1 : Nat → Nat} (hb : BlockAt p o (ckIteCode o))
    (hck : ckPtr ≠ 0 → ckPtr < hp ∧ m0 ckPtr + 1 < hp ∧ m0 (m0 ckPtr) < hp ∧ m0 (m0 ckPtr + 1) < hp) :
    JPT (spec := spec) w fp hp m0 M p o 144
      (fun c => c.data.regs u2 = ckPtr ∧ c.data.regs u4 = 0 ∧ ∀ j < 3, c.data.mem (hp + j) = m1 (hp + j))
      (fun c' => ∀ j < 3, c'.data.mem (hp + j) = m1 (hp + j)) :=
  (jIte (P := fun c => c.data.regs u2 = ckPtr ∧ c.data.regs u4 = 0 ∧ ∀ j < 3, c.data.mem (hp + j) = m1 (hp + j))
    (Q := fun c' => ∀ j < 3, c'.data.mem (hp + j) = m1 (hp + j))
    (le := 125) (lt := 17) (by simpa [ckIteCode, List.append_assoc] using hb) (by simp) (by omega) (by omega)
    (fun hbS => by
      by_cases hne : ckPtr = 0
      · exact MonoPT.vacuous fun c _ ⟨_, ⟨hu2, hu4, _⟩, hcnd⟩ => by simp [condHolds, hu2, hu4, hne] at hcnd
      · obtain ⟨hck_lt, hpck_lt, hkey, hidx⟩ := hck hne; set pck := m0 ckPtr
        let CkI : RAMCfg numRegs → Prop := fun c => (∀ j < 3, c.data.mem (hp + j) = m1 (hp + j)) ∧ c.data.mem (hp + 3) = pck
        have hbS' : BlockAt p (o + 1) (ckSavePair ++ emitTrueCode ++ (ckKeyNav ++ emitRawBlobCode 8 (o + 1 + 25)) ++
            (ckIdxNav ++ emitRawBlobCode 5 (o + 1 + 78))) := by simpa [ckSomeCode] using hbS
        obtain ⟨hb123, hbI⟩ := blockAt_split_wp 72 hbS' (by simp [ckSavePair, ckKeyNav, InlineGhostState.emitRawBlobCode_length])
        obtain ⟨hb12, hbK⟩ := blockAt_split_wp 21 hb123 (by simp [ckSavePair]); obtain ⟨hb1, hb2⟩ := blockAt_split_wp 4 hb12 rfl
        obtain ⟨hbK1, hbK2⟩ := blockAt_split_wp 4 hbK rfl; obtain ⟨hbI1, hbI2⟩ := blockAt_split_wp 6 hbI rfl
        exact jSeqL (jSeq (jSeq (jSeq (jSeq
          (jConseq (jStep (len := 4) (P := fun c => c.data.regs u2 = ckPtr ∧ ∀ j < 3, c.data.mem (hp + j) = m1 (hp + j))
            (Q := CkI) ckSavePair hb1 rfl (by decide) (by decide) fun c hJ ⟨hu2, hm1⟩ =>
            ⟨fun x hx => by esimp [ckSavePair, hJ.2.1, show x ≠ hp + 3 by omega, hJ.2.2.2.2 x hx],
             ⟨fun j hj => by esimp [ckSavePair, hJ.2.1, show j ≠ 3 by omega, hm1 j hj],
              by esimp [ckSavePair, hJ.2.1, hu2, hJ.2.2.2.2 ckPtr hck_lt, pck]⟩,
             by tsimp [ckSavePair, hJ.2.1, hu2]; unfold JoinCeil; omega⟩) (fun _ _ h => ⟨h.1.1, h.1.2.2⟩) (fun _ _ h => h))
          (jOfMem CkI CkI (jEmitTrue hb2) (fun _ _ _ => trivial) fun _ _ _ ⟨hm1, hp3⟩ _ _ hm =>
            ⟨fun j hj => (hm (hp + j) (by omega)).trans (hm1 j hj), (hm (hp + 3) (by omega)).trans hp3⟩))
          (jLoad (len := 4) ckKeyNav hbK1 rfl (by decide) (by decide) (by decide) fun c hJ ⟨hm1, hp3⟩ =>
            ⟨⟨⟨fun j hj => by rw [execs_noStore ckKeyNav c (by decide)]; exact hm1 j hj,
               by rw [execs_noStore ckKeyNav c (by decide)]; exact hp3⟩,
              by esimp [ckKeyNav, hJ.2.1, hp3, hJ.2.2.2.2 pck (by omega)]; exact hkey⟩,
             by tsimp [ckKeyNav, hJ.2.1, hp3]; unfold JoinCeil; omega⟩))
          (jOfMem (fun c => CkI c ∧ c.data.regs u1 < hp) CkI (emitRawBlob_jmem (by simpa [Nat.add_assoc] using hbK2))
            (fun _ _ h => h.2) fun _ _ _ ⟨⟨hm1, hp3⟩, _⟩ _ _ hm =>
              ⟨fun j hj => (hm (hp + j) (by omega)).trans (hm1 j hj), (hm (hp + 3) (by omega)).trans hp3⟩))
          (jLoad (len := 6) ckIdxNav hbI1 rfl (by decide) (by decide) (by decide) fun c hJ ⟨hm1, hp3⟩ =>
            ⟨⟨⟨fun j hj => by rw [execs_noStore ckIdxNav c (by decide)]; exact hm1 j hj,
               by rw [execs_noStore ckIdxNav c (by decide)]; exact hp3⟩,
              by esimp [ckIdxNav, hJ.2.1, hp3, hJ.2.2.2.2 (pck + 1) hpck_lt]; exact hidx⟩,
             by tsimp [ckIdxNav, hJ.2.1, hp3]; unfold JoinCeil; omega⟩))
          (jOfMem (fun c => CkI c ∧ c.data.regs u1 < hp) (fun c' => ∀ j < 3, c'.data.mem (hp + j) = m1 (hp + j))
            (emitRawBlob_jmem (by simpa [Nat.add_assoc] using hbI2)) (fun _ _ h => h.2)
            fun _ _ _ ⟨⟨hm1, _⟩, _⟩ _ _ hm j hj => (hm (hp + j) (by omega)).trans (hm1 j hj)))
    (fun hbF => jOfMem (fun c => (c.data.regs u2 = ckPtr ∧ c.data.regs u4 = 0 ∧ ∀ j < 3, c.data.mem (hp + j) = m1 (hp + j)) ∧ condHolds c (.eq u2 u4) = true)
      (fun c' => ∀ j < 3, c'.data.mem (hp + j) = m1 (hp + j)) (jEmitFalse hbF)
      (fun _ _ _ => trivial) fun _ _ _ h _ _ hm j hj => (hm (hp + j) (by omega)).trans (h.1.2.2 j hj))).len_eq (by omega)

private theorem mkSection_jpt {o fp hp p2 : Nat} {m0 m1 : Nat → Nat} (hb : BlockAt p o (mkSectionCode o))
    (hp2 : p2 + 1 < hp) (hmh : m0 (p2 + 1) + 1 < hp)
    (hch : CellsChain m0 hp (MkPred m0 hp) (m0 (m0 (p2 + 1))) (m0 (m0 (p2 + 1) + 1))) :
    JPT (spec := spec) w fp hp m0 M p o 184
      (fun c => c.data.mem (hp + 2) = p2 ∧ ∀ j < 2, c.data.mem (hp + j) = m1 (hp + j))
      (fun c' => ∀ j < 2, c'.data.mem (hp + j) = m1 (hp + j)) := by
  set mh := m0 (p2 + 1)
  let LInv : RAMCfg numRegs → Prop := fun c => (∀ j < 2, c.data.mem (hp + j) = m1 (hp + j)) ∧
    c.data.regs u2 = c.data.mem (hp + 2) ∧ c.data.regs u4 = 0 ∧ CellsChain m0 hp (MkPred m0 hp) (c.data.mem (hp + 2)) (c.data.mem (hp + 3))
  exact jSeqL (jSeq
    (jStep (len := 13) mkSetup hb.left.left rfl (by decide) (by decide) fun c hJ ⟨hp2m, hm1⟩ =>
      ⟨fun x hx => by esimp [mkSetup, hJ.2.1, show x ≠ hp + 3 by omega, show x ≠ hp + 2 by omega, hJ.2.2.2.2 x hx],
       ⟨fun j hj => by esimp [mkSetup, hJ.2.1, show hp + j ≠ hp + 2 + 1 by omega, show j ≠ 2 by omega, hm1 j hj],
        by esimp [mkSetup, hJ.2.1, hp2m, hJ.2.2.2.2 (p2 + 1) hp2, hJ.2.2.2.2 mh (by omega), hJ.2.2.2.2 (mh + 1) hmh, mh, show m0 (p2 + 1) ≠ hp + 1 by omega, hch]⟩,
       by tsimp [mkSetup, hJ.2.1, hp2m, hJ.2.2.2.2 (p2 + 1) hp2]; unfold JoinCeil; omega⟩)
    (jWhile (I := LInv) (lb := 152) (by simpa [mkSectionCode, mkSetup, mkLoop] using hb.left.right) (by simp) (by omega) fun hbB => by
      let S1 : RAMCfg numRegs → Prop := fun c => (∀ j < 2, c.data.mem (hp + j) = m1 (hp + j)) ∧ 1 ≤ c.data.mem (hp + 2) ∧ CellsChain m0 hp (MkPred m0 hp) (c.data.mem (hp + 2)) (c.data.mem (hp + 3))
      let S2 : RAMCfg numRegs → Prop := fun c => (∀ j < 2, c.data.mem (hp + j) = m1 (hp + j)) ∧ 1 ≤ c.data.mem (hp + 2) ∧ CellsChain m0 hp (MkPred m0 hp) (c.data.mem (hp + 2) - 1) (c.data.mem (hp + 3))
      have hbB' : BlockAt p (o + 13 + 1) (emitTrueCode ++ mkSeedNav ++ emitFramedBv256Code (o + 13 + 1 + 22) ++
          mkCtrNav ++ emitRawBlobCode 5 (o + 13 + 1 + 98) ++ mkDec) := by simpa [mkBody] using hbB
      obtain ⟨hb12345, hb6⟩ := blockAt_split_wp 145 hbB' (by simp [mkSeedNav, mkCtrNav, InlineGhostState.emitFramedBv256Code_length, InlineGhostState.emitRawBlobCode_length])
      obtain ⟨hb1234, hb5⟩ := blockAt_split_wp 98 hb12345 (by simp [mkSeedNav, mkCtrNav, InlineGhostState.emitFramedBv256Code_length])
      obtain ⟨hb123, hb4⟩ := blockAt_split_wp 88 hb1234 (by simp [mkSeedNav, InlineGhostState.emitFramedBv256Code_length])
      obtain ⟨hb12, hb3⟩ := blockAt_split_wp 22 hb123 (by simp [mkSeedNav]); obtain ⟨hb1, hb2⟩ := blockAt_split_wp 17 hb12 rfl
      exact jSeqL (jSeq (jSeq (jSeq (jSeq
        (jOfMem (fun c => LInv c ∧ condHolds c (.eq u2 u4) = false) S1 (jEmitTrue hb1) (fun _ _ _ => trivial)
          fun _ _ _ ⟨⟨hm1, hu2, hu4, hc⟩, hcnd⟩ _ _ hm => by
            dsimp only [S1]; simp only [condHolds, decide_eq_false_iff_not] at hcnd
            rw [hm (hp + 2) (by omega), hm (hp + 3) (by omega)]
            exact ⟨fun j hj => (hm (hp + j) (by omega)).trans (hm1 j hj), by omega, hc⟩)
        (jLoad (len := 5) mkSeedNav hb2 rfl (by decide) (by decide) (by decide) fun c hJ ⟨hm1, hpos, hc⟩ => by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c.data.mem (hp + 2) ≠ 0); have hc0 := hc; rw [hk] at hc0; obtain ⟨hcell, ⟨hmk, hseed, _⟩, _⟩ := hc0
          exact ⟨⟨⟨fun j hj => by rw [execs_noStore mkSeedNav c (by decide)]; exact hm1 j hj,
            by rw [execs_noStore mkSeedNav c (by decide)]; exact hpos, by rw [execs_noStore mkSeedNav c (by decide)]; exact hc⟩,
            by esimp [mkSeedNav, hJ.2.1, hJ.2.2.2.2 _ (by omega : c.data.mem (hp + 3) < hp), hJ.2.2.2.2 _ (by omega : m0 (c.data.mem (hp + 3)) < hp), hseed]⟩,
            by tsimp [mkSeedNav, hJ.2.1, hJ.2.2.2.2 _ (by omega : c.data.mem (hp + 3) < hp)]; unfold JoinCeil; omega⟩))
        (jOfMem (fun c => S1 c ∧ c.data.regs u1 < hp) S1 (emitFramedBv256_jmem (by simpa [Nat.add_assoc] using hb3))
          (fun _ _ h => h.2) fun _ _ _ ⟨⟨hm1, hpos, hc⟩, _⟩ _ _ hm =>
            ⟨fun j hj => (hm (hp + j) (by omega)).trans (hm1 j hj), by rw [hm (hp + 2) (by omega)]; exact hpos,
             by rw [hm (hp + 2) (by omega), hm (hp + 3) (by omega)]; exact hc⟩))
        (jStep (len := 10) mkCtrNav hb4 rfl (by decide) (by decide) fun c hJ ⟨hm1, hpos, hc⟩ => by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c.data.mem (hp + 2) ≠ 0); rw [hk] at hc; obtain ⟨hcell, ⟨hmk, _, hctr⟩, hrest⟩ := hc
          exact ⟨fun x hx => by esimp [mkCtrNav, hJ.2.1, show x ≠ hp + 3 by omega, hJ.2.2.2.2 x hx],
            ⟨⟨fun j hj => by esimp [mkCtrNav, hJ.2.1, show j ≠ 3 by omega, hm1 j hj],
              by esimp [mkCtrNav, hJ.2.1, hk, hJ.2.2.2.2 _ hcell, hrest]⟩,
             by esimp [mkCtrNav, hJ.2.1, hJ.2.2.2.2 _ (by omega : c.data.mem (hp + 3) < hp), show m0 (c.data.mem (hp + 3)) ≠ hp + 2 by omega, hJ.2.2.2.2 _ hmk, hctr]⟩,
            by tsimp [mkCtrNav, hJ.2.1, hJ.2.2.2.2 _ (by omega : c.data.mem (hp + 3) < hp)]; unfold JoinCeil; omega⟩))
        (jOfMem (fun c => S2 c ∧ c.data.regs u1 < hp) S2 (emitRawBlob_jmem (by simpa [Nat.add_assoc] using hb5))
          (fun _ _ h => h.2) fun _ _ _ ⟨⟨hm1, hpos, hc⟩, _⟩ _ _ hm =>
            ⟨fun j hj => (hm (hp + j) (by omega)).trans (hm1 j hj), by rw [hm (hp + 2) (by omega)]; exact hpos,
             by rw [hm (hp + 2) (by omega), hm (hp + 3) (by omega)]; exact hc⟩))
        (jStep (len := 7) mkDec hb6 rfl (by decide) (by decide) fun c hJ ⟨hm1, _, hc⟩ =>
          ⟨fun x hx => by esimp [mkDec, hJ.2.1, show x ≠ hp + 2 by omega, hJ.2.2.2.2 x hx],
           ⟨fun j hj => by esimp [mkDec, hJ.2.1, show j ≠ 2 by omega, hm1 j hj], by esimp [mkDec, hJ.2.1, hc]⟩,
           by tsimp [mkDec, hJ.2.1]; unfold JoinCeil; omega⟩)))
    (jOfMem LInv (fun c' => ∀ j < 2, c'.data.mem (hp + j) = m1 (hp + j)) (jEmitFalse (by simpa [mkSectionCode, mkSetup, Nat.add_assoc] using hb.right))
      (fun _ _ _ => trivial) fun _ _ _ ⟨hm1, _⟩ _ _ hm j hj => (hm (hp + j) (by omega)).trans (hm1 j hj))

private theorem emitRecvChains_mono {o dst fp hp : Nat} {m0 : Nat → Nat} (hb : BlockAt p o (emitRecvChainsCode dst o))
    (hslot : fp + (dst + 1) < hp) (hsp : ∀ j ≤ 10, spinePtr m0 (m0 (fp + (dst + 1))) j + 1 < hp)
    (hhdr : m0 (spinePtr m0 (m0 (fp + (dst + 1))) 10) + 1 < hp)
    (hch : let hdr := m0 (spinePtr m0 (m0 (fp + (dst + 1))) 10); CellsChain m0 hp (RcPred m0 hp) (m0 hdr) (m0 (hdr + 1))) :
    MonoInv (spec := spec) w M p o 468 (JoinInv w fp hp m0) (JoinCeil w hp) := by
  set p10 := spinePtr m0 (m0 (fp + (dst + 1))) 10; set hdr := m0 p10; have hp10 : p10 < hp := by have := hsp 10 le_rfl; omega
  let LInv : RAMCfg numRegs → Prop := fun c => c.data.regs u2 = c.data.mem hp ∧ c.data.regs u4 = 0 ∧
    CellsChain m0 hp (RcPred m0 hp) (c.data.mem hp) (c.data.mem (hp + 1))
  exact jToMono (jSeqL (jSeq (jSeq
    (navSpine_jpt hslot 10 hb.left.left.left (fun j hj => hsp j (by omega)))
    (jStep (len := 11) InlineGhostState.rcInitCode (by simpa [rcSetup] using hb.left.left.right) rfl (by decide) (by decide)
      fun c hJ ⟨hu1, hu4⟩ =>
        have hcp10 : c.data.mem p10 = hdr := hJ.2.2.2.2 p10 hp10
        ⟨fun x hx => by esimp [InlineGhostState.rcInitCode, hJ.2.1, hu4, show x ≠ hp + 1 by omega, show x ≠ hp by omega, hJ.2.2.2.2 x hx],
         by have hch5 : CellsChain m0 hp (RcPred m0 hp) (m0 hdr - (m0 hdr - 5)) (m0 (hdr + 1)) := cellsChain_mono_n (by omega) hch
            esimp [LInv, InlineGhostState.rcInitCode, hJ.2.1, hu1, hu4, show spinePtr m0 (m0 (fp + (dst + 1))) 10 = p10 from rfl,
              hcp10, hJ.2.2.2.2 hdr (by omega), hJ.2.2.2.2 (hdr + 1) hhdr, show hdr + 1 ≠ hp by omega, hch5],
         by tsimp [InlineGhostState.rcInitCode, hJ.2.1, hu1, hu4, show spinePtr m0 (m0 (fp + (dst + 1))) 10 = p10 from rfl, hcp10]; unfold JoinCeil; omega⟩))
    (jWhile (I := LInv) (lb := 414) (by simpa [emitRecvChainsCode, rcSetup, InlineGhostState.rcInitCode, InlineGhostState.rcLoop] using hb.left.right)
      (by simp) (by omega) fun hbB => by
      let R1 : RAMCfg numRegs → Prop := fun c => 1 ≤ c.data.mem hp ∧ CellsChain m0 hp (RcPred m0 hp) (c.data.mem hp) (c.data.mem (hp + 1))
      let R2 : RAMCfg numRegs → Prop := fun c => 1 ≤ c.data.mem hp ∧ CellsChain m0 hp (RcPred m0 hp) (c.data.mem hp - 1) (c.data.mem (hp + 1)) ∧
        (let p2 := c.data.mem (hp + 2); let ck := m0 p2; let mkHdr := m0 (p2 + 1)
         p2 + 1 < hp ∧ (ck ≠ 0 → ck < hp ∧ m0 ck + 1 < hp ∧ m0 (m0 ck) < hp ∧ m0 (m0 ck + 1) < hp) ∧
         mkHdr + 1 < hp ∧ CellsChain m0 hp (MkPred m0 hp) (m0 mkHdr) (m0 (mkHdr + 1)))
      have hbB' : BlockAt p (o + 35 + 1) (emitTrueCode ++ rcHeadNav ++ emitRawBlobCode 8 (o + 35 + 1 + 29) ++
          ckLoadCode ++ ckIteCode (o + 35 + 1 + 81) ++ mkSectionCode (o + 35 + 1 + 225) ++ cEpsDec) := by
        simpa [rcBody] using hbB
      obtain ⟨hb123456, hb7⟩ := blockAt_split_wp 409 hbB' (by simp [rcHeadNav, ckLoadCode, InlineGhostState.emitRawBlobCode_length, InlineGhostState.ckIteCode_length, InlineGhostState.mkSectionCode_length])
      obtain ⟨hb12345, hb6⟩ := blockAt_split_wp 225 hb123456 (by simp [rcHeadNav, ckLoadCode, InlineGhostState.emitRawBlobCode_length, InlineGhostState.ckIteCode_length])
      obtain ⟨hb1234, hb5⟩ := blockAt_split_wp 81 hb12345 (by simp [rcHeadNav, ckLoadCode, InlineGhostState.emitRawBlobCode_length])
      obtain ⟨hb123, hb4⟩ := blockAt_split_wp 76 hb1234 (by simp [rcHeadNav, InlineGhostState.emitRawBlobCode_length])
      obtain ⟨hb12, hb3⟩ := blockAt_split_wp 29 hb123 (by simp [rcHeadNav]); obtain ⟨hb1, hb2⟩ := blockAt_split_wp 17 hb12 rfl
      have hR5 : JPT (spec := spec) w fp hp m0 M p (o + 35 + 1 + 81) 144
          (fun c => R2 c ∧ c.data.regs u2 = m0 (c.data.mem (hp + 2)) ∧ c.data.regs u4 = 0) R2 :=
        fun T c c' hpc ⟨hJ, ⟨hpos, hc, hp2⟩, hu2, hu4⟩ hc' => by
          have hR := ckIte_jpt (m1 := c.data.mem) (ckPtr := m0 (c.data.mem (hp + 2))) hb5 hp2.2.1
            T c c' hpc ⟨hJ, hu2, hu4, fun _ _ => rfl⟩ hc'
          have hm0' := hR.2.1.2.1 0 (by omega); simp only [Nat.add_zero] at hm0'
          exact ⟨hR.1, ⟨hR.2.1.1, ⟨by rw [hm0']; exact hpos, by rw [hm0', hR.2.1.2.1 1 (by omega)]; exact hc,
            by rw [hR.2.1.2.1 2 (by omega)]; exact hp2⟩, hR.2.1.2.2⟩, hR.2.2⟩
      have hR6 : JPT (spec := spec) w fp hp m0 M p (o + 35 + 1 + 225) 184 R2
          (fun c' => 1 ≤ c'.data.mem hp ∧ CellsChain m0 hp (RcPred m0 hp) (c'.data.mem hp - 1) (c'.data.mem (hp + 1))) :=
        fun T c c' hpc ⟨hJ, hpos, hc, hp2⟩ hc' => by
          have hR := mkSection_jpt (m1 := c.data.mem) (p2 := c.data.mem (hp + 2)) hb6
            hp2.1 hp2.2.2.1 hp2.2.2.2 T c c' hpc ⟨hJ, rfl, fun _ _ => rfl⟩ hc'
          have hm0' := hR.2.1.2.1 0 (by omega); simp only [Nat.add_zero] at hm0'
          exact ⟨hR.1, ⟨hR.2.1.1, ⟨by rw [hm0']; exact hpos, by rw [hm0', hR.2.1.2.1 1 (by omega)]; exact hc⟩, hR.2.1.2.2⟩, hR.2.2⟩
      exact jSeqL (jSeq (jSeq (jSeq (jSeq (jSeq
        (jOfMem (fun c => LInv c ∧ condHolds c (.eq u2 u4) = false) R1 (jEmitTrue hb1) (fun _ _ _ => trivial)
          fun _ _ _ ⟨⟨hu2, hu4, hc⟩, hcnd⟩ _ _ hm => by
            dsimp only [R1]; simp only [condHolds, decide_eq_false_iff_not] at hcnd
            rw [hm hp (by omega), hm (hp + 1) (by omega)]; exact ⟨by omega, hc⟩)
        (jStep (len := 12) rcHeadNav hb2 rfl (by decide) (by decide) fun c hJ ⟨hpos, hc⟩ => by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c.data.mem hp ≠ 0); rw [hk] at hc
          obtain ⟨hcell, ⟨hrc, hsrk, hp2_lt, hck, hmh, hmkch⟩, hrest⟩ := hc
          exact ⟨fun x hx => by esimp [rcHeadNav, hJ.2.1, show x ≠ hp + 2 by omega, show x ≠ hp + 1 by omega, hJ.2.2.2.2 x hx],
            ⟨⟨by esimp [rcHeadNav, hJ.2.1, show hp ≠ hp + 2 by omega, hpos],
              by esimp [rcHeadNav, hJ.2.1, show hp ≠ hp + 2 by omega, hk, hJ.2.2.2.2 _ hcell, hrest],
              by esimp [rcHeadNav, hJ.2.1, hJ.2.2.2.2 _ (by omega : c.data.mem (hp + 1) < hp), show m0 (c.data.mem (hp + 1)) ≠ hp by omega, hJ.2.2.2.2 _ hrc]; exact ⟨hp2_lt, hck, hmh, hmkch⟩⟩,
             by esimp [rcHeadNav, hJ.2.1, hJ.2.2.2.2 _ (by omega : c.data.mem (hp + 1) < hp), show m0 (c.data.mem (hp + 1)) ≠ hp + 1 by omega, hJ.2.2.2.2 _ (by omega : m0 (c.data.mem (hp + 1)) < hp), hsrk]⟩,
            by tsimp [rcHeadNav, hJ.2.1, hJ.2.2.2.2 _ (by omega : c.data.mem (hp + 1) < hp)]; unfold JoinCeil; omega⟩))
        (jOfMem (fun c => R2 c ∧ c.data.regs u1 < hp) R2 (emitRawBlob_jmem (by simpa [Nat.add_assoc] using hb3))
          (fun _ _ h => h.2) fun _ _ _ ⟨⟨hpos, hc, hp2⟩, _⟩ _ _ hm =>
            ⟨by rw [hm hp (by omega)]; exact hpos, by rw [hm hp (by omega), hm (hp + 1) (by omega)]; exact hc, by rw [hm (hp + 2) (by omega)]; exact hp2⟩))
        (jLoad (len := 5) ckLoadCode hb4 rfl (by decide) (by decide) (by decide) fun c hJ ⟨hpos, hc, hp2⟩ =>
          have hm := execs_noStore ckLoadCode c (by decide); have hp2_lt := hp2.1
          ⟨⟨⟨by rw [hm]; exact hpos, by rw [hm]; exact hc, by rw [hm]; exact hp2⟩,
            by rw [hm]; esimp [ckLoadCode, hJ.2.1, hJ.2.2.2.2 _ (by omega : c.data.mem (hp + 2) < hp)]⟩,
           by tsimp [ckLoadCode, hJ.2.1]; unfold JoinCeil; omega⟩))
        hR5) hR6) (cEpsDec_jpt (P := RcPred m0 hp) hb7)))
    (jOfMem LInv (fun _ => True) (jEmitFalse (by simpa [emitRecvChainsCode, rcSetup, InlineGhostState.rcInitCode, InlineGhostState.rcLoop, Nat.add_assoc] using hb.right))
      (fun _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)))

private theorem appendSetup_mono {o fp hp : Nat} {m0 : Nat → Nat} (hb : BlockAt p o (appendSetupCode w)) :
    MonoPT (spec := spec) w M p o 13 (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0)
      (fun _ c' => JoinInv w fp hp m0 c') (JoinCeil w hp) :=
  MonoPT.simple _ hb (by simp [appendSetupCode, isSimpleAll, isSimple]) fun c _ ⟨hFp, hHp, hm⟩ _ =>
    ⟨⟨by esimp [appendSetupCode, hFp], by esimp [appendSetupCode, hHp], by esimp [appendSetupCode],
      by esimp [appendSetupCode, hHp], fun x hx => by esimp [appendSetupCode, hHp, hm, show x ≠ hp + 5 by omega]⟩,
     by unfold JoinCeil; tsimp [appendSetupCode, hHp]⟩

private theorem appendFin_mono {o dst fp hp : Nat} {m0 : Nat → Nat} (hb : BlockAt p o (appendFinCode dst)) (hdst : fp + dst < hp) :
    MonoPT (spec := spec) w M p o 12 (JoinInv w fp hp m0)
      (fun c c' => c'.data.regs regFp = fp ∧ c'.data.mem (fp + dst) = hp + 4 ∧
        c'.data.mem (hp + 4) = c'.data.regs xP ∧ JoinCeil w hp c ≤ JoinCeil w hp c') (JoinCeil w hp) :=
  MonoPT.simple _ hb (by simp [appendFinCode, isSimpleAll, isSimple]) fun c _ ⟨hFp, hHp, _, _, _⟩ _ =>
    ⟨⟨by esimp [appendFinCode, hFp], by esimp [appendFinCode, hFp, hHp],
      by esimp [appendFinCode, hFp, hHp, show hp + 4 ≠ fp + dst by omega],
      joinCeil_mono (by esimp [appendFinCode])⟩,
     by tsimp [appendFinCode, hFp, hHp]; unfold JoinCeil; omega⟩

theorem ghostStateJoinFin_exitsTouched (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (parts : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote)
    (hb_base dst room oF : Nat) (hroom : 2 ≤ room) (hw : 16 ≤ w)
    (hb : BlockAt p oF (ghostStateJoinFin w dst oF)) :
    BlockExitsTouched (spec := spec) w M p oF 1490
      (fun c =>
        (0 < hb_base ∧ c.data.regs regFp + dst + room ≤ hb_base ∧
          hb_base ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + ghostJoinExtra parts)) ∧
        Repr w (@sEnc (atomicSig ℓ Pt) _) hb_base (c.data.regs regHp) c.data.mem
          (ghostPartsT (ℓ := ℓ) (Pt := Pt)) parts (c.data.mem (c.data.regs regFp + (dst + 1))))
      (fun c => c.data.regs regHp + ghostJoinExtra parts) := by
  obtain ⟨g, hg⟩ := ghostStateJoinFin_det (spec := spec) (M := M) ℓ Pt parts hb_base dst room oF hroom hw hb
  refine MonoPT.toExitsTouched_of_detB hg
    (PostM := fun c c' => c'.data.mem (c.data.regs regFp + dst) = c.data.regs regHp + 4 ∧ c'.data.mem (c.data.regs regHp + 4) = c'.data.regs xP)
    (BM := fun c' => c'.data.mem (c'.data.regs regFp + dst) + 1 + c'.data.regs xP / w + 2) ?_ (fun _ _ h => h) ?_
  · intro T c c' hpc ⟨⟨_, hwin, hbh, _⟩, hRepr⟩ hc'
    set fp := c.data.regs regFp; set hp := c.data.regs regHp; set m0 := c.data.mem
    have hslot : fp + (dst + 1) < hp := by omega
    have hb14 : BlockAt p (oF + 1478) (appendFinCode dst) := by simpa [ghostStateJoinFin, Nat.add_assoc] using hb.right
    have hb13 : BlockAt p (oF + 1320) (emitCEpsCode dst (oF + 1320)) := by simpa [ghostStateJoinFin, Nat.add_assoc] using hb.left.right
    have hb12 : BlockAt p (oF + 1219) (emitEpCode dst (oF + 1219)) := by simpa [ghostStateJoinFin, Nat.add_assoc] using hb.left.left.right
    have hb11 : BlockAt p (oF + 1133) (emitPqStCode dst (oF + 1133)) := by simpa [ghostStateJoinFin, Nat.add_assoc] using hb.left.left.left.right
    have hb10 : BlockAt p (oF + 1100) (emitSpineBoolCode dst 6) := by simpa [ghostStateJoinFin, Nat.add_assoc] using hb.left.left.left.left.right
    have hb9 : BlockAt p (oF + 632) (emitRecvChainsCode dst (oF + 632)) := by simpa [ghostStateJoinFin, Nat.add_assoc] using hb.left.left.left.left.left.right
    have hb8 : BlockAt p (oF + 363) (emitScCode dst (oF + 363)) := by simpa [ghostStateJoinFin, Nat.add_assoc] using hb.left.left.left.left.left.left.right
    have hb7 : BlockAt p (oF + 301) (emitSpineBlobCode dst 5 5 (oF + 301)) := by simpa [ghostStateJoinFin, Nat.add_assoc] using hb.left.left.left.left.left.left.left.right
    have hb6 : BlockAt p (oF + 241) (emitSpineBlobCode dst 4 8 (oF + 241)) := by simpa [ghostStateJoinFin, Nat.add_assoc] using hb.left.left.left.left.left.left.left.left.right
    have hb5 : BlockAt p (oF + 144) (emitRemIdCode dst (oF + 144)) := by simpa [ghostStateJoinFin, Nat.add_assoc] using hb.left.left.left.left.left.left.left.left.left.right
    have hb4 : BlockAt p (oF + 88) (emitSpineBlobCode dst 2 8 (oF + 88)) := by simpa [ghostStateJoinFin, Nat.add_assoc] using hb.left.left.left.left.left.left.left.left.left.left.right
    have hb3 : BlockAt p (oF + 34) (emitSpineBlobCode dst 1 5 (oF + 34)) := by simpa [ghostStateJoinFin, Nat.add_assoc] using hb.left.left.left.left.left.left.left.left.left.left.left.right
    have hb2 : BlockAt p (oF + 13) (emitSpineBoolCode dst 0) := by simpa [ghostStateJoinFin] using hb.left.left.left.left.left.left.left.left.left.left.left.left.right
    have hb1 : BlockAt p oF (appendSetupCode w) := hb.left.left.left.left.left.left.left.left.left.left.left.left.left
    rcases parts with ⟨isB, ver, locId, remId?, rk, prevCtr, pend, ep, cEps, sc?, rcs, pqSt⟩
    obtain ⟨_, _, hp0, _, _, _, hp1, ⟨_, _, hblob_ver⟩, _, _, hp2, ⟨_, _, hblob_loc⟩,
      _, _, hp3, hR_rem, _, _, hp4, ⟨_, _, hblob_rk⟩, _, _, hp5, ⟨_, _, hblob_prev⟩,
      _, _, hp6, _, _, _, hp7, _, _, _, hp8, hR_cEps, _, _, hp9, hR_sc,
      _, _, hp10, hR_rcs, ⟨_, _, hblob_pq⟩⟩ := hRepr
    have hsp_all : ∀ j ≤ 10, spinePtr m0 (m0 (fp + (dst + 1))) j + 1 < hp := fun j hj => by
      rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j; all_goals try (dsimp only [spinePtr]; omega)
    have hMid : MonoInv (spec := spec) w M p (oF + 13) 1465 (JoinInv w fp hp m0) (JoinCeil w hp) :=
      ((((((((((((emitSpineBool_mono hb2 hslot fun j hj => hsp_all j (by omega)).seq
        (emitSpineBlob_mono hb3 hslot (fun j hj => hsp_all j (by omega)) (by dsimp only [spinePtr]; have := hblob_ver.2.2.1; omega))).seq
        (emitSpineBlob_mono hb4 hslot (fun j hj => hsp_all j (by omega)) (by dsimp only [spinePtr]; have := hblob_loc.2.2.1; omega))).seq
        (emitRemId_mono hb5 hslot (fun j hj => hsp_all j (by omega)) (by
          dsimp only [spinePtr]; intro hne; cases remId? with
          | none => exact False.elim (hne hR_rem)
          | some _ => obtain ⟨_, _, hbx, _, _, hbl⟩ := hR_rem; have := hbl.2.2.1; exact ⟨by omega, by omega⟩))).seq
        (emitSpineBlob_mono hb6 hslot (fun j hj => hsp_all j (by omega)) (by dsimp only [spinePtr]; have := hblob_rk.2.2.1; omega))).seq
        (emitSpineBlob_mono hb7 hslot (fun j hj => hsp_all j (by omega)) (by dsimp only [spinePtr]; have := hblob_prev.2.2.1; omega))).seq
        (emitSc_mono hb8 hslot (fun j hj => hsp_all j (by omega)) (by
          dsimp only [spinePtr]; intro hne; cases sc? with
          | none => exact False.elim (hne hR_sc)
          | some sc =>
            rcases sc with ⟨⟨_, _⟩, ⟨_, _⟩⟩
            obtain ⟨_, _, hbx, _, _, hsc2, ⟨_, _, hp1_2, ⟨_, _, hbPub⟩, ⟨_, _, hbPriv⟩⟩, ⟨_, _, hp2_2, ⟨_, _, hbCk⟩, ⟨_, _, hbIdx⟩⟩⟩ := hR_sc
            have := hbPub.2.2.1; have := hbPriv.2.2.1; have := hbCk.2.2.1; have := hbIdx.2.2.1
            exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))).seq
        (emitRecvChains_mono hb9 hslot hsp_all (by dsimp only [spinePtr]; obtain ⟨_, _, h2, _⟩ := hR_rcs; omega) (by
          dsimp only [spinePtr]; obtain ⟨_, _, _, hlen, _, hcells⟩ := hR_rcs; rw [hlen]
          refine cellsChain_of_forall rcs.length _ fun k hk => ?_
          obtain ⟨_, hc2, _, _, hrc2, ⟨_, _, hbSrk⟩, ⟨_, _, hp2_2, hRck, hRmks⟩⟩ := hcells k hk
          have := hbSrk.2.2.1
          refine ⟨by omega, by omega, by omega, by omega, ?_, by obtain ⟨_, _, hmk2, _⟩ := hRmks; omega, ?_⟩
          · intro hne; cases hckV : (rcs.get ⟨k, hk⟩).2.1 with
            | none => rw [hckV] at hRck; exact False.elim (hne hRck)
            | some p => rw [hckV] at hRck; rcases p with ⟨_, _⟩; obtain ⟨_, _, hbx, _, _, hpck2, ⟨_, _, hbCk⟩, ⟨_, _, hbIdx⟩⟩ := hRck
                        have := hbCk.2.2.1; have := hbIdx.2.2.1; exact ⟨by omega, by omega, by omega, by omega⟩
          · obtain ⟨_, _, _, hmkLen, _, hmkCells⟩ := hRmks; rw [hmkLen]
            refine cellsChain_of_forall _ _ fun j hj => ?_
            obtain ⟨_, hmc2, _, _, hmkp2, ⟨_, _, hbSd⟩, ⟨_, _, hbCt⟩⟩ := hmkCells j hj
            have := hbSd.2.2.1; have := hbCt.2.2.1; exact ⟨by omega, by omega, by omega, by omega⟩))).seq
        (emitSpineBool_mono hb10 hslot fun j hj => hsp_all j (by omega))).seq
        (emitPqSt_mono hb11 hslot (fun j hj => hsp_all j (by omega)) (by dsimp only [spinePtr]; have := hblob_pq.2.2.1; omega))).seq
        (emitEp_mono hb12 hslot fun j hj => hsp_all j (by omega))).seqLen
        (emitCEps_mono hb13 hslot (fun j hj => hsp_all j (by omega)) (by dsimp only [spinePtr]; obtain ⟨_, _, h2, _⟩ := hR_cEps; omega) (by
          dsimp only [spinePtr]; obtain ⟨_, _, _, hlen, _, hcells⟩ := hR_cEps; rw [hlen]
          exact cellsChain_of_forall cEps.length _ fun k hk => ⟨by have := (hcells k hk).2.1; omega, trivial⟩)))
    have hAll : MonoPT (spec := spec) w M p oF 1490
        (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0)
        (fun _ c' => c'.data.regs regFp = fp ∧ c'.data.mem (fp + dst) = hp + 4 ∧ c'.data.mem (hp + 4) = c'.data.regs xP) (JoinCeil w hp) :=
      (MonoPT.seq ((MonoPT.seq (appendSetup_mono hb1) hMid (by omega) (fun _ _ _ _ _ h => h)
          (fun _ _ _ _ _ _ h2 => h2.2) (fun _ _ _ _ _ _ h2 => h2.1)).len_eq (len' := 1478) (by omega))
        (appendFin_mono hb14 (by omega)) (by omega) (fun _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ h2 => h2.2.2.2) (fun _ _ _ _ _ _ h2 => ⟨h2.1, h2.2.1, h2.2.2.1⟩)).len_eq (by omega)
    obtain ⟨hpc', ⟨hfp', hslot', hlen'⟩, ht⟩ := hAll T c c' hpc ⟨rfl, rfl, rfl⟩ hc'
    refine ⟨hpc', ⟨hslot', hlen'⟩, ht.mono ?_⟩
    dsimp only; unfold JoinCeil; rw [hfp', hslot']; have := Nat.zero_le (c'.data.regs xP / w); omega
  · intro c c' _ _ ⟨_, hfp', _, _, _, _, _, hblob'⟩ ⟨hslot', hlen'⟩
    have hL_eq : c'.data.regs xP = (BitCodec.encode (ghostJoinEval parts)).length := by
      have h1 : c'.data.mem (c'.data.mem (c.data.regs regFp + dst)) = (BitCodec.encode (ghostJoinEval parts)).length := hblob'.1
      rw [hslot'] at h1; omega
    have hL_pos := ghostJoin_len_pos parts; have hL_le := ghostJoin_len_le_extra parts
    have hdiv : (BitCodec.encode (ghostJoinEval parts)).length / w + 1 ≤ (BitCodec.encode (ghostJoinEval parts)).length := by
      set L := (BitCodec.encode (ghostJoinEval parts)).length
      by_cases h1 : L = 1
      · rw [h1, Nat.div_eq_of_lt (by omega)]
      · have := Nat.div_le_div_left (by omega : 2 ≤ w) (by omega : 0 < 2) (a := L); omega
    rw [hfp', hslot', hL_eq]; omega

theorem ghostStateJoinOp_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (ghostStateJoinOp ℓ Pt w) := by
  refine InlineOp.OKT.of_OK (atomicGhostStateTbl_OK ℓ Pt w B hw .ghostStateJoin _ rfl) ?_
  intro M Γ a ga la ra Xa hA
  refine genTouched_un _ a (fun _ dst oF => ghostStateJoinFin w dst oF) 1490 (fun ρ => ghostJoinExtra (a.eval ρ))
    hA le_rfl (fun _ => by simp only [Expr.cost, ghostStateJoinOp, Nat.mul_add]; omega) (fun _ h => h.1) ?_
  intro p offs dst room oP hroom hblk ρ hb ι spec _ _
  refine (ghostStateJoinFin_exitsTouched ℓ Pt (a.eval ρ) hb dst room (oP + la) hroom (by omega) hblk).mono
    (fun _ _ ⟨hP, _, hr⟩ => ⟨⟨hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1⟩, hr⟩) (fun _ _ _ => le_rfl)

theorem atomicGhostStateTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicGhostStateTbl ℓ Pt w) := by
  intro o io h; cases o <;> simp only [atomicGhostStateTbl, reduceCtorEq, Option.some.injEq] at h
  case ghostStateJoin => subst h; exact ghostStateJoinOp_OKT ℓ Pt w B hw

end MonoJoin

theorem atomicGhostStateFullTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicGhostStateFullTbl ℓ Pt w) := by
  intro o io h; cases o <;> simp only [atomicGhostStateFullTbl, reduceCtorEq, Option.some.injEq] at h
  case ghostStateJoin => subst h; exact ghostStateJoinOp_OKT ℓ Pt w B hw
  case ghostStateSplit => subst h; exact ghostStateSplitOp_OKT ℓ Pt w B hw

end TopLevel

end Computational.Proofs.WordRAM.Compile.Touched.Inline.GhostStateSplit
