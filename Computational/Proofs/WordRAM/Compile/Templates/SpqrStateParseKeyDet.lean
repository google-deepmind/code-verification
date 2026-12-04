/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrCore
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac

/-!
# `DetB` Proofs for Key Dispatch, Varint Merging & Pop Tail (`SpqrStateParseKeyDet`, lane L1d)

Untrusted. Proves deterministic Word-RAM execution specs (`DetB`) and exact step bounds for:
1. `spqrFailCode`, `spqrSyncCode`, `spqrContArm`, `spqrMergeShiftBlock`
2. Pure `21 × 128` key-table classification (`KeyCodeSpec` / `schemaKeyCode_spec`)
3. `keyDisp` (`schemaDispBody`, `groupDispBody`, `skipFixedArm`, `keyStartGroup0`, `fusePosChk`)
4. `spqrPopTail` (`spqrPopAll bs bs.length 4`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseKeyDet

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll
  execs_cons execs_nil execs_queries)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len blob_facts)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length fits_64)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes (SpqrMState spqrMFail
  spqrSkipNonEnd spqrDispatchSchema spqrFinishKey spqrMStep v1MaxBytesTag v1EncTag v1DecTag)
open Computational.Proofs.WordRAM.Compile.Templates.SignalMsgParse (rW rMask rPtr rBuf rRem
  rEnd rPos rDepth rMode rAcc rShift t1 t2 t3 readByteBlock
  det_mono_len ite_true_det1 ite_false_detP cons_head cons_tail ite_else_block ite_then_block
  SmBufSync SmRegKeep smBufSync_of_eq readByte_det)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore (AvoidRegs NoStore
  RegOnlyAvoid execs_noStore execs_avoidRegs execs_avoidReg)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrCore (spqrCoreRegs
  smBufSync_avoid SpqrV1MemRel_of_agree spqrCore_regOnly spqrCore_sameMem spqrCore_updMem)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse (
  orderedEnds_le_top validMsgTiers_len ValidModeTarget SpqrMInv spqrMInv_curEnd_le
  spqrMInv_msgDepth_le spqrMStep_preserves spqrPopAll msgStkPot loopCode_length
  spqrFailCode spqrSyncCode spqrContOkCode c63_t3 spqrContArm spqrMergeOkCode c1_t3
  spqrMerge63Disp spqrMergeShiftBlock popOneCode popLvl3 popLvl2 popLvl1 spqrPopGuardPre
  spqrPopActive spqrPopSlowPre spqrPopSlow spqrPopTail unkLookupCode contFirstCode c128_t2
  fuseRead2Inner c0_t2 fusePosChk subPosPre clrModeT2 skipFixedOk skipFixedBy
  keyStartGroup0 c2_t3 c8_t2 c4_t2 skipFixedArm keyTailOtherIte keyTailSchema shr32_t2
  c0_rMode keyGe128Check keyGe126Schema c126_t2 tblHitCode schemaLookupIte c96_t2
  schemaDispBody c153_t3 endGrpSubCode endGrpTopCode endGroupMatch groupStartCode
  groupOtherTailIte groupOtherWt wt3Pre groupNonEndOk grpDepthPre grpDepthIte grpDepthCheck
  grpHi32Ite grpHi32Check c7_t2 grpMinKeyIte groupNotEnd grpLoadTop groupDispBody c253_t2
  keyDisp valDisp termValIte spqrPostCheck spqrFailCode_length spqrSyncCode_length
  spqrContOkCode_length c63_t3_length spqrContIte_length spqrContArm_length
  spqrMergeOkCode_length c1_t3_length spqrMerge63Ite_length spqrMerge63Disp_length
  spqrMergeShiftIte_length spqrMergeShiftBlock_length popOneCode_length popLvl3Inner_length
  popLvl3Ite_length popLvl3_length popLvl2Inner_length popLvl2Ite_length popLvl2_length
  popLvl1Inner_length popLvl1Ite_length popLvl1_length spqrPopGuardPre_length
  spqrPopGuardIte_length spqrPopActive_length spqrPopSlowPre_length spqrPopSlowIte_length
  spqrPopSlow_length spqrPopTail_length unkLookupCode_length contFirstCode_length
  c128_t2_length fuseContIte_length fuseRead2Inner_length c0_t2_length fusePosChk_length
  subPosPre_length addPosT2_length clrModeT2_length skipFixedOk_length skipFixedIte_length
  skipFixedBy_length keyStartGroup0_length c2_t3_length c8_t2_length c4_t2_length
  skipFixedChoose_length skipFixedArm_length keyTailOtherIte_length keyTailIte_length
  keyTailSchema_length shr32_t2_length c0_rMode_length keyGe128Ite_length
  keyGe128Check_length keyGe126Ite_length keyGe126Schema_length c126_t2_length
  tblHitCode_length schemaLookupIte_length c96_t2_length schemaPostIte_length
  schemaDispBody_length c153_t3_length endGrpSubCode_length endGrpTopCode_length
  endGrpIte_length endGroupMatch_length groupStartCode_length groupOtherTailIte_length
  groupOtherPostIte_length groupOtherWt_length wt3Pre_length groupNonEndIte_length
  groupNonEndOk_length grpDepthPre_length grpDepthIte_length grpDepthCheck_length
  grpHi32Ite_length grpHi32Check_length c7_t2_length grpMinKeyIte_length groupNotEnd_length
  grpLoadTop_length groupDispIte_length groupDispBody_length c253_t2_length
  keyDispIte_length keyDisp_length
  rowOf rowOf_le_twenty encMTMode3 encMT encMT_eq_zero_iff encCtx unkWtEntry keyTableCell
  KeyTableAt_upd MsgStkMem_upd SpqrV1MemRel SpqrV1MemRel_upd_nonV1 SpqrCoreInv)

section KeyDetProofs

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-! ## 1. Error invariant, `SpqrCoreInv` preservation helpers, `spqrFailCode_det` & `spqrSyncCode_det` -/

/-- Zero-length empty block rule (`execs [] = id`, `0` steps). -/
theorem det_nil (o : Nat) (Pre : RAMCfg numRegs → Prop) :
    DetB (spec := spec) w M p o 0 Pre id (fun _ c' => Pre c') 0 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) [] o (by simp [BlockAt])).mono'
    (fun _ _ => trivial) (fun _ _ h _ => h) le_rfl

/-- Minimal loop-exit invariant established after `spqrFailCode` sets `err = 1`. -/
structure SpqrErrInv (w fp hp topEnd q0 : Nat) (m0 : Nat → Nat)
    (queries : Nat) (regs : Fin numRegs → Nat) (mem : Nat → Nat) : Prop where
  queries_eq : queries = q0
  reg_hp     : regs regHp = hp
  hp_dyn_lo  : hp + 256 ≤ regs regFp
  hp_dyn_hi  : regs regFp ≤ hp + 256 + 3 * topEnd
  reg_w      : regs rW = w
  reg_mask   : regs rMask = 2 ^ w - 1
  reg_end    : regs rEnd = hp + 104
  reg_pos    : regs rPos = topEnd
  reg_depth  : regs rDepth = topEnd
  reg_mode   : regs rMode = 0
  reg_shift  : regs rShift = 0
  mem_low    : ∀ addr, addr < hp → mem addr = m0 addr
  err_slot   : mem (hp + 112) = 1
  top_slot   : mem (hp + 114) = topEnd
  fp_slot    : mem (hp + 115) = fp

/-- Unified core invariant across both `s.err = 0` and `s.err = 1` (where `spqrFailCode` leaves
`mem[hp + 9]` untouched because neither loop exit nor `spqrPostCheck` reads `mem[hp + 9]`). -/
@[expose] def SpqrCoreOrErr (w fp hp x topEnd q0 : Nat) (m0 : Nat → Nat) (s : SpqrMState)
    (queries : Nat) (regs : Fin numRegs → Nat) (mem : Nat → Nat) : Prop :=
  if s.err = 0 then SpqrCoreInv w fp hp x topEnd q0 m0 s queries regs mem
  else SpqrCoreInv w fp hp x topEnd q0 m0 { s with acc := mem (hp + 9) } queries regs mem

theorem spqrCoreOrErr_of_core {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {s : SpqrMState}
    {queries : Nat} {regs : Fin numRegs → Nat} {mem : Nat → Nat}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s queries regs mem) :
    SpqrCoreOrErr w fp hp x topEnd q0 m0 s queries regs mem := by
  unfold SpqrCoreOrErr; split_ifs with he
  · exact hc
  · rw [hc.acc_slot]; exact hc

theorem spqrErrInv_of_err {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {s : SpqrMState}
    {queries : Nat} {regs : Fin numRegs → Nat} {mem : Nat → Nat}
    (hinv : SpqrMInv topEnd s) (herr : s.err ≠ 0)
    (hc : SpqrCoreOrErr w fp hp x topEnd q0 m0 s queries regs mem) :
    SpqrErrInv w fp hp topEnd q0 m0 queries regs mem := by
  have he1 : s.err = 1 := by have := hinv.err_le; omega
  obtain ⟨hpos, hce, hmd, _, hmo, _, hsh⟩ := hinv.fail_state he1
  unfold SpqrCoreOrErr at hc; rw [ite_eq_right herr] at hc
  exact
    { queries_eq := hc.queries_eq, reg_hp := hc.reg_hp, hp_dyn_lo := hc.hp_dyn_lo,
      hp_dyn_hi := by simpa [hpos] using hc.hp_dyn_hi, reg_w := hc.reg_w, reg_mask := hc.reg_mask,
      reg_end := by simpa [hmd] using hc.reg_end, reg_pos := by simpa [hpos] using hc.reg_pos,
      reg_depth := by simpa [hce] using hc.reg_depth,
      reg_mode := by simpa [encMT, hmo] using hc.reg_mode,
      reg_shift := by simpa [hsh] using hc.reg_shift, mem_low := hc.mem_low,
      err_slot := by simpa [he1] using hc.err_slot, top_slot := hc.top_slot, fp_slot := hc.fp_slot }

/-- Core registers untouched by pure scratch/buffer blocks. -/
@[expose] def SpqrRegKeep (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs regHp = c.data.regs regHp ∧
  c'.data.regs regFp = c.data.regs regFp ∧
  c'.data.regs rW = c.data.regs rW ∧
  c'.data.regs rMask = c.data.regs rMask ∧
  c'.data.regs rEnd = c.data.regs rEnd ∧
  c'.data.regs rPos = c.data.regs rPos ∧
  c'.data.regs rDepth = c.data.regs rDepth ∧
  c'.data.regs rMode = c.data.regs rMode ∧
  c'.data.regs rAcc = c.data.regs rAcc ∧
  c'.data.regs rShift = c.data.regs rShift

theorem spqrCore_of_keep {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {s : SpqrMState}
    {c c' : RAMCfg numRegs}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s c.queries c.data.regs c.data.mem)
    (hq : c'.queries = c.queries) (hm : c'.data.mem = c.data.mem)
    (hk : SpqrRegKeep c c') :
    SpqrCoreInv w fp hp x topEnd q0 m0 s c'.queries c'.data.regs c'.data.mem :=
  spqrCore_sameMem hc hq hm hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.1
    (hk.2.2.2.2.1.trans hc.reg_end) (hk.2.2.2.2.2.1.trans hc.reg_pos)
    (hk.2.2.2.2.2.2.1.trans hc.reg_depth) (hk.2.2.2.2.2.2.2.1.trans hc.reg_mode)
    (hk.2.2.2.2.2.2.2.2.1.trans hc.reg_acc) (hk.2.2.2.2.2.2.2.2.2.trans hc.reg_shift)

theorem spqrV1MemRel_congr {mem : Nat → Nat} {hp hpDyn : Nat} {s1 s2 : SpqrMState}
    (hv1 : SpqrV1MemRel mem hp hpDyn s1) (hpos : s1.pos ≤ s2.pos) (hsl : s2.slots = s1.slots)
    (hep : s2.encPtsRev = s1.encPtsRev) (hepo : s2.encPolysRev = s1.encPolysRev)
    (hdp : s2.decPtsRev = s1.decPtsRev) :
    SpqrV1MemRel mem hp hpDyn s2 :=
  SpqrV1MemRel_of_agree hv1 (fun _ _ => rfl) hpos (congrFun hsl 80) (congrFun hsl 81)
    (fun k _ => congrFun hsl k) (congrFun hsl 95) (congrFun hsl 99) hep hepo hdp

theorem spqrCore_of_advPos {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {s : SpqrMState}
    {c c' : RAMCfg numRegs} {pos' : Nat}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s c.queries c.data.regs c.data.mem)
    (hq : c'.queries = c.queries) (hm : c'.data.mem = c.data.mem)
    (hpos : c'.data.regs rPos = pos') (hle : s.pos ≤ pos')
    (hk : SmRegKeep c c') :
    SpqrCoreInv w fp hp x topEnd q0 m0 { s with pos := pos' }
      c'.queries c'.data.regs c'.data.mem :=
  spqrCore_sameMem hc hq hm hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.1
    (hk.2.2.2.2.1.trans hc.reg_end) hpos (hk.2.2.2.2.2.1.trans hc.reg_depth)
    (hk.2.2.2.2.2.2.1.trans hc.reg_mode) (hk.2.2.2.2.2.2.2.1.trans hc.reg_acc)
    (hk.2.2.2.2.2.2.2.2.trans hc.reg_shift) (hPosLe := hle)

theorem spqrCore_setMT {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {s0 : SpqrMState}
    {m tgt vt : Nat} {queries : Nat} {regs : Fin numRegs → Nat} {mem : Nat → Nat}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s0 queries regs mem)
    (hrm : regs rMode = encMT (hp + 400 + 3 * topEnd)
      { s0 with mode := m, target := tgt, nextVarTag := vt }) :
    SpqrCoreInv w fp hp x topEnd q0 m0
      { s0 with mode := m, target := tgt, nextVarTag := vt } queries regs mem :=
  spqrCore_sameMem hc rfl rfl rfl rfl rfl rfl hc.reg_end hc.reg_pos hc.reg_depth hrm
    hc.reg_acc hc.reg_shift

/-! ### Internal composable combinators (`iteT1`, `iteF2`, `seqDet`, reflective frame helpers) -/

private theorem iteT1 {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o L ot lt tT tB : Nat}
    {Pre PreT Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cnd e t o))
    (hT : ∃ gT, DetB (spec := spec) w M p ot lt PreT gT (fun _ c' => Post c') tT)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hPT : ∀ c, c.pc = o → Pre c → PreT (goto c ot) := by intro _ _ h; exact h)
    (hot : o + e.length + 2 = ot := by simp; try omega)
    (hlt : t.length = lt := by simp; try omega)
    (hL : e.length + 2 + lt = L := by simp; try omega)
    (ht : tT + 1 ≤ tB := by omega) :
    ∃ g, DetB (spec := spec) w M p o L Pre g (fun _ c' => Post c') tB := by
  obtain ⟨gT, hgT⟩ := hT
  obtain ⟨g, hg⟩ := ite_true_det1 cnd e t o hb Pre hgT hc hPT hot hlt
  exact ⟨g, det_mono_len hg hL (fun _ h => h) (fun _ _ _ h => h) ht⟩

private theorem iteF2 {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o L le tE tB : Nat}
    {Pre PreE Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cnd e t o))
    (hE : ∃ gE, DetB (spec := spec) w M p (o + 1) le PreE gE (fun _ c' => Post c') tE)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hPE : ∀ c, c.pc = o → Pre c → PreE (goto c (o + 1)) := by intro _ _ h; exact h)
    (hPost : ∀ c pc', Post c → Post (goto c pc') := by intro _ _ h; exact h)
    (hle : e.length = le := by simp; try omega)
    (hL : le + 2 + t.length = L := by simp; try omega)
    (ht : tE + 2 ≤ tB := by omega) :
    ∃ g, DetB (spec := spec) w M p o L Pre g (fun _ c' => Post c') tB := by
  obtain ⟨gE, hgE⟩ := hE
  obtain ⟨g, hg⟩ := ite_false_detP cnd e t o hb Pre hPost hgE hc hPE hle
  exact ⟨g, det_mono_len hg hL (fun _ h => h) (fun _ _ _ h => h) ht⟩

private theorem seqDet {o n1 n2 n t1 t2 tB : Nat} {Pre Mid Post : RAMCfg numRegs → Prop}
    {g1 : RAMCfg numRegs → RAMCfg numRegs}
    (h1 : DetB (spec := spec) w M p o n1 Pre g1 (fun _ c1 => Mid c1) t1)
    (h2 : ∃ g2, DetB (spec := spec) w M p (o + n1) n2 Mid g2 (fun _ c2 => Post c2) t2)
    (hn : n1 + n2 = n := by simp; try omega) (ht : t1 + t2 ≤ tB := by omega) :
    ∃ g, DetB (spec := spec) w M p o n Pre g (fun _ c' => Post c') tB := by
  obtain ⟨g2, hg2⟩ := h2
  exact ⟨_, det_mono_len (det_seq h1 hg2 (fun _ _ _ h => h)) hn (fun _ h => h)
    (fun _ _ _ h => h.2) ht⟩

private theorem det_const_t {rd : Fin numRegs} {v o : Nat}
    (hb : BlockAt p o [.const rd v]) (hv : Fits w v) {Pre Post : RAMCfg numRegs → Prop}
    (hPost : ∀ c, Pre c → Post (execs [.const rd v] c)) :
    DetB (spec := spec) w M p o 1 Pre (execs [.const rd v]) (fun _ c' => Post c') 1 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const rd v] o hb).mono'
    (fun _ _ => ⟨hv, trivial⟩) (fun c _ h _ => hPost c h) le_rfl

private theorem spqrCoreOrErr_regOnly {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {s : SpqrMState}
    {code : List (RAMInstr numRegs)} {c : RAMCfg numRegs}
    (hc : SpqrCoreOrErr w fp hp x topEnd q0 m0 s c.queries c.data.regs c.data.mem)
    (hR : RegOnlyAvoid spqrCoreRegs code = true) :
    SpqrCoreOrErr w fp hp x topEnd q0 m0 s
      (execs code c).queries (execs code c).data.regs (execs code c).data.mem := by
  have hm : (execs code c).data.mem = c.data.mem :=
    execs_noStore code c (Bool.and_eq_true _ _ |>.mp hR).1
  unfold SpqrCoreOrErr at hc ⊢
  split_ifs at hc ⊢ with he
  · exact spqrCore_regOnly hc hR
  · have h' := spqrCore_regOnly hc hR; rw [hm] at h' ⊢; exact h'

private theorem spqrCore_upd0_regOnly {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {s : SpqrMState}
    {code : List (RAMInstr numRegs)} {c : RAMCfg numRegs}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s c.queries
      (Function.update c.data.regs rMode 0) c.data.mem)
    (hA : AvoidRegs [regHp, regFp, rW, rMask, rEnd, rPos, rDepth, rAcc, rShift] code = true)
    (hns : NoStore code = true) :
    SpqrCoreInv w fp hp x topEnd q0 m0 s (execs code c).queries
      (Function.update (execs code c).data.regs rMode 0) (execs code c).data.mem := by
  have hk := execs_avoidRegs [regHp, regFp, rW, rMask, rEnd, rPos, rDepth, rAcc, rShift] code c hA
  have hu : ∀ r, r ∈ [regHp, regFp, rW, rMask, rEnd, rPos, rDepth, rAcc, rShift] →
      Function.update (execs code c).data.regs rMode 0 r = Function.update c.data.regs rMode 0 r := by
    intro r hr
    have hne : r ≠ rMode := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [Function.update_of_ne hne, Function.update_of_ne hne, hk r hr]
  exact spqrCore_sameMem hc (execs_queries code c) (execs_noStore code c hns)
    (hu regHp (by decide)) (hu regFp (by decide)) (hu rW (by decide)) (hu rMask (by decide))
    ((hu rEnd (by decide)).trans hc.reg_end) ((hu rPos (by decide)).trans hc.reg_pos)
    ((hu rDepth (by decide)).trans hc.reg_depth)
    (by simp only [Function.update_self]; simpa only [Function.update_self] using hc.reg_mode)
    ((hu rAcc (by decide)).trans hc.reg_acc) ((hu rShift (by decide)).trans hc.reg_shift)

private theorem spqrCore_to_upd0 {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {s : SpqrMState}
    {q' : Nat} {r' : Fin numRegs → Nat} {m' : Nat → Nat} {q : Nat} {r : Fin numRegs → Nat}
    {m : Nat → Nat}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s q r m) (hm0 : s.mode = 0)
    (hq : q' = q) (hm : m' = m)
    (hk : ∀ u ∈ [regHp, regFp, rW, rMask, rEnd, rPos, rDepth, rAcc, rShift], r' u = r u) :
    SpqrCoreInv w fp hp x topEnd q0 m0 s q' (Function.update r' rMode 0) m' :=
  spqrCore_sameMem hc hq hm
    (by rw [Function.update_of_ne (by decide)]; exact hk regHp (by decide))
    (by rw [Function.update_of_ne (by decide)]; exact hk regFp (by decide))
    (by rw [Function.update_of_ne (by decide)]; exact hk rW (by decide))
    (by rw [Function.update_of_ne (by decide)]; exact hk rMask (by decide))
    (by rw [Function.update_of_ne (by decide), hk rEnd (by decide)]; exact hc.reg_end)
    (by rw [Function.update_of_ne (by decide), hk rPos (by decide)]; exact hc.reg_pos)
    (by rw [Function.update_of_ne (by decide), hk rDepth (by decide)]; exact hc.reg_depth)
    (by simp [encMT, hm0])
    (by rw [Function.update_of_ne (by decide), hk rAcc (by decide)]; exact hc.reg_acc)
    (by rw [Function.update_of_ne (by decide), hk rShift (by decide)]; exact hc.reg_shift)

private theorem spqrCore_restore_rMode {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat}
    {s0 : SpqrMState} {m tgt vt : Nat} {queries : Nat} {regs : Fin numRegs → Nat}
    {mem : Nat → Nat}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s0 queries (Function.update regs rMode 0) mem)
    (hrm : regs rMode = encMT (hp + 400 + 3 * topEnd)
      { s0 with mode := m, target := tgt, nextVarTag := vt }) :
    SpqrCoreInv w fp hp x topEnd q0 m0
      { s0 with mode := m, target := tgt, nextVarTag := vt } queries regs mem :=
  spqrCore_sameMem hc rfl rfl
    (by rw [Function.update_of_ne (by decide)]) (by rw [Function.update_of_ne (by decide)])
    (by rw [Function.update_of_ne (by decide)]) (by rw [Function.update_of_ne (by decide)])
    (by have := hc.reg_end; rwa [Function.update_of_ne (by decide)] at this)
    (by have := hc.reg_pos; rwa [Function.update_of_ne (by decide)] at this)
    (by have := hc.reg_depth; rwa [Function.update_of_ne (by decide)] at this) hrm
    (by have := hc.reg_acc; rwa [Function.update_of_ne (by decide)] at this)
    (by have := hc.reg_shift; rwa [Function.update_of_ne (by decide)] at this)

private theorem spqrFailCode_upd_core {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat}
    {s0 : SpqrMState} {c : RAMCfg numRegs} {r0 : Fin numRegs → Nat}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s0 c.queries r0 c.data.mem)
    (hneq : ∀ u, u ≠ rMode → c.data.regs u = r0 u) (hpos : s0.pos ≤ topEnd) :
    SpqrCoreOrErr w fp hp x topEnd q0 m0 (spqrMFail topEnd s0)
      (execs spqrFailCode c).queries (execs spqrFailCode c).data.regs
      (execs spqrFailCode c).data.mem ∧
    (execs spqrFailCode c).data.regs rMode = 0 ∧ (execs spqrFailCode c).data.regs rShift = 0 ∧
    (execs spqrFailCode c).data.regs t1 = 0 ∧ (execs spqrFailCode c).data.regs t2 = 0 := by
  have hH : c.data.regs regHp = hp := (hneq regHp (by decide)).trans hc.reg_hp
  have hmem : (execs spqrFailCode c).data.mem = Function.update c.data.mem (hp + 112) 1 := by
    det_simp [spqrFailCode, hH]
  have hk := execs_avoidRegs [regHp, regFp, rW, rMask, rAcc] spqrFailCode c (by rfl)
  have hfp : (execs spqrFailCode c).data.regs regFp = r0 regFp :=
    (hk regFp (by decide)).trans (hneq regFp (by decide))
  refine ⟨?_, by det_simp [spqrFailCode], by det_simp [spqrFailCode],
    by det_simp [spqrFailCode], by det_simp [spqrFailCode]⟩
  unfold SpqrCoreOrErr; rw [ite_eq_right (by simp [spqrMFail])]
  have hag : ∀ a, a ≠ hp + 112 → (execs spqrFailCode c).data.mem a = c.data.mem a :=
    fun a ha => by rw [hmem, Function.update_of_ne ha]
  refine spqrCore_updMem hc (· = hp + 112) hag (fun _ h => by omega) (fun _ h => by omega)
    (fun _ h => by omega) (execs_queries spqrFailCode c)
    ((hk regHp (by decide)).trans hH) (by rw [hfp]; exact hc.hp_dyn_lo)
    (by rw [hfp]; exact le_trans hc.hp_dyn_hi (by simp [spqrMFail]; omega))
    ((hk rW (by decide)).trans ((hneq rW (by decide)).trans hc.reg_w))
    ((hk rMask (by decide)).trans ((hneq rMask (by decide)).trans hc.reg_mask))
    (by det_simp [spqrFailCode, spqrMFail, hH]; omega)
    (by det_simp [spqrFailCode, spqrMFail, hH, show hp + 112 + 2 = hp + 114 by omega,
          show hp + 114 ≠ hp + 112 by omega, hc.top_slot])
    (by det_simp [spqrFailCode, spqrMFail, hH, show hp + 112 + 2 = hp + 114 by omega,
          show hp + 114 ≠ hp + 112 by omega, hc.top_slot])
    (by det_simp [spqrFailCode, spqrMFail, encMT])
    ((hk rAcc (by decide)).trans ((hneq rAcc (by decide)).trans hc.reg_acc))
    (by det_simp [spqrFailCode, spqrMFail])
    (fun k h1 h8 => (hag _ (by omega)).trans (hc.vn_slots k h1 h8))
    (fun k h10 h67 => (hag _ (by omega)).trans (hc.ch_slots k h10 h67))
    rfl (by rw [hmem, Function.update_self]; rfl)
    (fun hgd => (hag _ (by omega)).trans (hc.saved_ctx hgd))
    ((hag _ (by omega)).trans hc.link_slot) trivial
    (fun j h1 h2 => (hag _ (by omega)).trans (hc.grp_stk j h1 h2))
    (by rw [hfp]
        exact SpqrV1MemRel_of_agree hc.v1_rel
          (fun a ha => hag a (by rcases ha with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega))
          (by simp [spqrMFail]; exact hpos))

/-- `spqrFailCode` (14 instrs, 14 steps): transitions any `SpqrCoreInv` state `s0` with
`s0.pos ≤ topEnd` into `SpqrCoreOrErr` for `spqrMFail topEnd s0`, setting `rMode = 0, rShift = 0,
t1 = 0, t2 = 0`. -/
theorem spqrFailCode_det (o : Nat) (hb : BlockAt p o spqrFailCode)
    (fp hp x topEnd q0 : Nat) (m0 : Nat → Nat) (s0 : SpqrMState)
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * topEnd + 3200)) (hpos : s0.pos ≤ topEnd) :
    DetB (spec := spec) w M p o 14
      (fun c => SpqrCoreInv w fp hp x topEnd q0 m0 s0 c.queries c.data.regs c.data.mem)
      (execs spqrFailCode)
      (fun _ c' =>
        SpqrCoreOrErr w fp hp x topEnd q0 m0 (spqrMFail topEnd s0)
          c'.queries c'.data.regs c'.data.mem ∧
        c'.data.regs rMode = 0 ∧ c'.data.regs rShift = 0 ∧
        c'.data.regs t1 = 0 ∧ c'.data.regs t2 = 0)
      14 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) spqrFailCode o hb).mono'
    (fun c hc => by det_simp [spqrFailCode, hc.reg_hp]; and_intros <;> fits_close)
    (fun _ _ hc _ => spqrFailCode_upd_core hc (fun _ _ => rfl) hpos) le_rfl

/-- `spqrSyncCode` (14 instrs, 14 steps): synchronizes `(rPtr, rBuf, rRem)` to bit offset `9 * pos`
for any `pos ≤ bs.length` using `mem[hp + 117] = x + 1`. -/
theorem spqrSyncCode_det (o : Nat) (hb : BlockAt p o spqrSyncCode)
    {hb0 : Nat} (hp x pos : Nat) (m0 : Nat → Nat) {bs : Bytes}
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hfit : Fits w (hp + 9 * bs.length + 3200)) (hpos : pos ≤ bs.length) :
    DetB (spec := spec) w M p o 14
      (fun c => c.data.regs regHp = hp ∧ c.data.regs rW = w ∧ c.data.regs rMask = 2 ^ w - 1 ∧
        c.data.regs rPos = pos ∧ c.data.mem (hp + 117) = x + 1 ∧
        (∀ addr, addr < hp → c.data.mem addr = m0 addr))
      (execs spqrSyncCode)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs rPos = pos ∧ SmRegKeep c c' ∧ SmBufSync w x m0 pos c')
      14 := by
  have hw0 : 0 < w := by omega
  obtain ⟨_, _, hxh⟩ := blob_facts hw0 hBlob
  have hle_div : (9 * pos) / w ≤ (9 * bs.length) / w := Nat.div_le_div_right (by omega)
  have hsrc : x + 1 + (9 * pos) / w < hp := by omega
  have hmod_lt : (9 * pos) % w < w := Nat.mod_lt _ hw0
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) spqrSyncCode o hb).mono'
    (fun c ⟨hH, hW, hM, hP, hm117, _⟩ => by
      have hfp : Fits w (9 * pos) := fits_mono hfit (by omega)
      have hfptr : Fits w (x + 1 + (9 * pos) / w + 1) := fits_mono hfit (by omega)
      have hmw : (c.data.mem (x + 1 + (9 * pos) / w) &&& (2 ^ w - 1)) < 2 ^ w := by
        rw [and_two_pow_sub_one]; exact Nat.mod_lt _ (Nat.two_pow_pos w)
      det_simp [spqrSyncCode, hH, hW, hM, hP, hm117]
      exact ⟨fits_64 hw (by decide), hfp, fits_mono hfp (Nat.div_le_self _ _),
        fits_mono Nat.lt_two_pow_self (le_of_lt hmod_lt),
        fits_mono Nat.lt_two_pow_self (Nat.sub_le _ _), fits_64 hw (by decide),
        fits_mono hfit (by omega), fits_mono hfptr (by omega), hmw,
        fits_mono hmw (Nat.shiftRight_le _ _), fits_64 hw (by decide), hfptr⟩)
    (fun c _ ⟨hH, hW, hM, hP, hm117, hm⟩ _ => by
      have hk := execs_avoidRegs spqrCoreRegs spqrSyncCode c (by rfl)
      have hmem_src := hm _ hsrc
      exact ⟨execs_queries spqrSyncCode c, execs_noStore spqrSyncCode c (by rfl),
        (hk rPos (by decide)).trans hP,
        ⟨hk regHp (by decide), hk regFp (by decide), hk rW (by decide), hk rMask (by decide),
         hk rEnd (by decide), hk rDepth (by decide), hk rMode (by decide), hk rAcc (by decide),
         hk rShift (by decide)⟩,
        by det_simp [SmBufSync, spqrSyncCode, hH, hW, hM, hP, hm117, hmem_src]⟩) le_rfl

/-! ## 2. Varint continuation (`spqrContArm_det`) & multi-byte merge (`spqrMergeShiftBlock_det`) -/

private theorem sub_128_eq_and_127 {b : Nat} (h128 : 128 ≤ b) (h256 : b < 256) :
    b - 128 = b &&& 127 := by
  have : b &&& 127 = b % 128 := by simpa using and_two_pow_sub_one b 7
  omega

private theorem shift_cont_lt_64 {x sh vi : Nat} (hx : x < 128) (hvi : vi ≤ 9)
    (hsh : sh = 7 * vi) (hne : sh ≠ 63) : x <<< sh < 2 ^ 64 := by
  rw [Nat.shiftLeft_eq]
  have h1 : x * 2 ^ sh < 128 * 2 ^ sh := Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)
  have h2 : 128 * 2 ^ sh ≤ 128 * 2 ^ 56 :=
    Nat.mul_le_mul_left 128 (Nat.pow_le_pow_right (by norm_num) (by omega))
  omega

private theorem shift_merge_lt_64 {b sh vi : Nat} (hb : b < 128) (hvi : vi ≤ 9)
    (hsh : sh = 7 * vi) (hovf : ¬ (sh = 63 ∧ 1 < b)) : b <<< sh < 2 ^ 64 := by
  by_cases h63 : sh = 63
  · rw [h63, Nat.shiftLeft_eq]
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> norm_num
  · exact shift_cont_lt_64 hb hvi hsh h63

/-- Helper updating only `mem[hp + 9]` and `rShift` in `SpqrCoreInv` (`spqrContOkCode`,
`spqrMergeOkCode`, `contFirstCode`). -/
private theorem spqrCore_upd_acc_shift {w fp hp x topEnd q0 acc' sh' : Nat} {m0 : Nat → Nat}
    {s : SpqrMState} {code : List (RAMInstr numRegs)} {c : RAMCfg numRegs}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s c.queries c.data.regs c.data.mem)
    (hA : AvoidRegs [regHp, regFp, rW, rMask, rEnd, rPos, rDepth, rMode, rAcc] code = true)
    (hmem : (execs code c).data.mem = Function.update c.data.mem (hp + 9) acc')
    (hsh : (execs code c).data.regs rShift = sh') :
    SpqrCoreInv w fp hp x topEnd q0 m0 { s with acc := acc', shift := sh' }
      (execs code c).queries (execs code c).data.regs (execs code c).data.mem := by
  have hk := execs_avoidRegs [regHp, regFp, rW, rMask, rEnd, rPos, rDepth, rMode, rAcc] code c hA
  have hag : ∀ a, a ≠ hp + 9 → (execs code c).data.mem a = c.data.mem a :=
    fun a ha => by rw [hmem, Function.update_of_ne ha]
  exact spqrCore_updMem hc (· = hp + 9) hag (fun _ h => by omega) (fun _ h => by omega)
    (fun _ h => by omega) (execs_queries code c)
    ((hk regHp (by decide)).trans hc.reg_hp)
    (by rw [hk regFp (by decide)]; exact hc.hp_dyn_lo)
    (by rw [hk regFp (by decide)]; exact hc.hp_dyn_hi)
    ((hk rW (by decide)).trans hc.reg_w) ((hk rMask (by decide)).trans hc.reg_mask)
    ((hk rEnd (by decide)).trans hc.reg_end) ((hk rPos (by decide)).trans hc.reg_pos)
    ((hk rDepth (by decide)).trans hc.reg_depth)
    ((hk rMode (by decide)).trans hc.reg_mode) ((hk rAcc (by decide)).trans hc.reg_acc) hsh
    (fun k h1 h8 => (hag _ (by omega)).trans (hc.vn_slots k h1 h8))
    (fun k h10 h67 => (hag _ (by omega)).trans (hc.ch_slots k h10 h67))
    (by rw [hmem, Function.update_self]) ((hag _ (by omega)).trans hc.err_slot)
    (fun hgd => (hag _ (by omega)).trans (hc.saved_ctx hgd))
    ((hag _ (by omega)).trans hc.link_slot)
    (by rw [hmem]; exact MsgStkMem_upd hc.msg_stk (Or.inl (by omega)))
    (fun j h1 h2 => (hag _ (by omega)).trans (hc.grp_stk j h1 h2))
    (by rw [hk regFp (by decide)]
        exact SpqrV1MemRel_of_agree hc.v1_rel
          (fun a ha => hag a (by rcases ha with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)))

/-- `spqrContArm` (27 instrs): accumulates a continuation byte `128 ≤ b < 256` at `p1 = s.pos + 1`
or fails when `s.shift = 63`. -/
theorem spqrContArm_det (o : Nat) (hb : BlockAt p o (spqrContArm o))
    {fp hp x q0 : Nat} {m0 : Nat → Nat} (bs : Bytes) (s : SpqrMState)
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * bs.length + 3200))
    (hinv : SpqrMInv bs.length s) (hlt : s.pos < s.curEnd)
    (hb_ge : 128 ≤ (bs.getD s.pos 0#8).toNat) :
    let b := (bs.getD s.pos 0#8).toNat
    let sOut := spqrMStep bs bs.length s
    ∃ g, DetB (spec := spec) w M p o 27
      (fun c =>
        SpqrCoreInv w fp hp x bs.length q0 m0 { s with pos := s.pos + 1 }
          c.queries c.data.regs c.data.mem ∧
        c.data.regs t1 = b ∧
        (s.pos + 1 < bs.length → SmBufSync w x m0 (s.pos + 1) c))
      g
      (fun _ c' =>
        SpqrCoreOrErr w fp hp x bs.length q0 m0 sOut c'.queries c'.data.regs c'.data.mem ∧
        (sOut.pos < bs.length → SmBufSync w x m0 sOut.pos c'))
      (if s.shift = 63 then 16 else 13) := by
  dsimp only
  set b := (bs.getD s.pos 0#8).toNat
  have hb_lt : b < 256 := (bs.getD s.pos 0#8).isLt
  have hce := spqrMInv_curEnd_le hinv
  have hstep_eq : spqrMStep bs bs.length s =
      (if s.shift = 63 then spqrMFail bs.length s
       else { s with pos := s.pos + 1, acc := s.acc ||| ((b &&& 127) <<< s.shift),
                     shift := s.shift + 7 }) := by
    unfold spqrMStep; rw [ite_eq_left hlt]; dsimp only; rw [ite_eq_right (by omega)]
  have hbIte : BlockAt p (o + 1) (iteCode (.eq rShift t3) spqrContOkCode spqrFailCode (o + 1)) :=
    hb.right
  let Mid (c1 : RAMCfg numRegs) : Prop :=
    SpqrCoreInv w fp hp x bs.length q0 m0 { s with pos := s.pos + 1 }
      c1.queries c1.data.regs c1.data.mem ∧
    c1.data.regs t1 = b ∧ c1.data.regs t3 = 63 ∧
    (s.pos + 1 < bs.length → SmBufSync w x m0 (s.pos + 1) c1)
  let Pre (c : RAMCfg numRegs) : Prop :=
    SpqrCoreInv w fp hp x bs.length q0 m0 { s with pos := s.pos + 1 }
      c.queries c.data.regs c.data.mem ∧
    c.data.regs t1 = b ∧ (s.pos + 1 < bs.length → SmBufSync w x m0 (s.pos + 1) c)
  have hC63 : DetB (spec := spec) w M p o 1 Pre (execs c63_t3) (fun _ c1 => Mid c1) 1 :=
    det_const_t hb.left (fits_64 hw (by decide)) fun c ⟨hc, ht1, hbs⟩ =>
      ⟨spqrCore_regOnly hc (by rfl), by det_simp [ht1], by det_simp [],
       fun h => smBufSync_avoid (hbs h) (by rfl)⟩
  rw [hstep_eq]
  by_cases h63 : s.shift = 63
  · rw [ite_eq_left h63, ite_eq_left h63]
    have hFail : DetB (spec := spec) w M p (o + 13) 14 Mid _
        (fun _ c' => SpqrCoreOrErr w fp hp x bs.length q0 m0 (spqrMFail bs.length s)
          c'.queries c'.data.regs c'.data.mem ∧
          ((spqrMFail bs.length s).pos < bs.length → SmBufSync w x m0 (spqrMFail bs.length s).pos c')) 14 :=
      (spqrFailCode_det (spec := spec) (w := w) (M := M) (p := p)
        (o + 13) (ite_then_block hbIte) fp hp x bs.length q0 m0 { s with pos := s.pos + 1 }
        hw hfit (by dsimp only; omega)).mono' (fun _ h => h.1)
        (fun _ _ _ hce' => ⟨hce'.1, fun hlt' => by simp [spqrMFail] at hlt'⟩) le_rfl
    exact seqDet hC63 (iteT1 (L := 26) (tB := 15) hbIte ⟨_, hFail⟩ fun c1 _ ⟨hc1, _, ht3, _⟩ => by
      simp [condHolds, hc1.reg_shift, ht3, h63])
  · rw [ite_eq_right h63, ite_eq_right h63]
    obtain ⟨vi, hvi, hsh_vi, _⟩ := hinv.shift_ok
    have hsh_lt := shift_cont_lt_64 (x := b - 128) (by omega) hvi hsh_vi h63
    have hor_lt : (s.acc ||| ((b - 128) <<< s.shift)) < 2 ^ 64 :=
      Nat.or_lt_two_pow hinv.acc_lt hsh_lt
    have hOk : DetB (spec := spec) w M p (o + 2) 10 Mid (execs spqrContOkCode)
        (fun _ c' =>
          SpqrCoreOrErr w fp hp x bs.length q0 m0
            { s with pos := s.pos + 1, acc := s.acc ||| ((b &&& 127) <<< s.shift),
                     shift := s.shift + 7 } c'.queries c'.data.regs c'.data.mem ∧
          (s.pos + 1 < bs.length → SmBufSync w x m0 (s.pos + 1) c')) 10 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p) spqrContOkCode (o + 2)
        (ite_else_block hbIte)).mono'
        (fun c1 ⟨hc1, ht1, _, _⟩ => by
          det_simp [spqrContOkCode, hc1.reg_hp, hc1.reg_shift, ht1, hc1.acc_slot]
          exact ⟨fits_64 hw (by decide), fits_64 hw (by omega), fits_64 hw hsh_lt,
            fits_64 hw (by decide), fits_mono hfit (by omega), fits_64 hw hor_lt,
            fits_64 hw (by decide), fits_64 hw (by omega)⟩)
        (fun c1 _ ⟨hc1, ht1, _, hbs⟩ _ =>
          ⟨spqrCoreOrErr_of_core (spqrCore_upd_acc_shift hc1 (by rfl)
            (by det_simp [spqrContOkCode, hc1.reg_hp, hc1.reg_shift, ht1, hc1.acc_slot,
                  sub_128_eq_and_127 hb_ge hb_lt])
            (by det_simp [spqrContOkCode, hc1.reg_shift])),
           fun h => smBufSync_avoid (hbs h) (by rfl)⟩) le_rfl
    exact seqDet hC63 (iteF2 (L := 26) (tB := 12) hbIte ⟨_, hOk⟩ fun c1 _ ⟨hc1, _, ht3, _⟩ => by
      simp [condHolds, hc1.reg_shift, ht3, h63])

/-- `spqrMergeShiftBlock` (34 instrs): merges terminal varint byte `b < 128` when `s.shift > 0`
(yielding `t1 = s.acc ||| (b <<< s.shift) < 2 ^ 64`, `rShift = 0`, `mem[hp + 9] = 0`, `t2 = hp + 9`,
and preserving `regFp` and `mem[hp]`), or fails when `s.shift = 63 ∧ 1 < b` (`t1 = 0, t2 = 0`). -/
theorem spqrMergeShiftBlock_det (o : Nat) (hb : BlockAt p o (spqrMergeShiftBlock o))
    {fp hp x q0 b : Nat} {m0 : Nat → Nat} (bs : Bytes) (s : SpqrMState)
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * bs.length + 3200))
    (hinv : SpqrMInv bs.length s) (hlt : s.pos < s.curEnd)
    (hb_lt : b < 128) :
    let val := s.acc ||| (b <<< s.shift)
    ∃ g, DetB (spec := spec) w M p o 34
      (fun c =>
        SpqrCoreInv w fp hp x bs.length q0 m0 { s with pos := s.pos + 1 }
          c.queries c.data.regs c.data.mem ∧
        c.data.regs regFp ≤ hp + 256 + 3 * s.pos ∧
        c.data.mem hp ≤ 1 + s.pos ∧
        c.data.regs t1 = b ∧
        (s.pos + 1 < bs.length → SmBufSync w x m0 (s.pos + 1) c))
      g
      (fun _ c' =>
        if s.shift = 63 ∧ 1 < b then
          SpqrCoreOrErr w fp hp x bs.length q0 m0 (spqrMFail bs.length s)
            c'.queries c'.data.regs c'.data.mem ∧
          c'.data.regs rMode = 0 ∧ c'.data.regs rShift = 0 ∧
          c'.data.regs t1 = 0 ∧ c'.data.regs t2 = 0
        else
          SpqrCoreInv w fp hp x bs.length q0 m0 { s with pos := s.pos + 1, acc := 0, shift := 0 }
            c'.queries c'.data.regs c'.data.mem ∧
          c'.data.regs regFp ≤ hp + 256 + 3 * s.pos ∧
          c'.data.mem hp ≤ 1 + s.pos ∧
          c'.data.regs t1 = val ∧ val < 2 ^ 64 ∧
          c'.data.regs t2 = hp + 9 ∧
          (s.pos + 1 < bs.length → SmBufSync w x m0 (s.pos + 1) c'))
      (if s.shift = 63 ∧ 1 < b then 20 else if s.shift = 63 then 13 else 9) := by
  dsimp only
  have hce := spqrMInv_curEnd_le hinv
  obtain ⟨vi, hvi, hsh_vi, _⟩ := hinv.shift_ok
  have hbOuter : BlockAt p (o + 1)
      (iteCode (.lt rShift t3) (spqrMerge63Disp (o + 2)) spqrMergeOkCode (o + 1)) := hb.right
  let Pre (c : RAMCfg numRegs) : Prop :=
    SpqrCoreInv w fp hp x bs.length q0 m0 { s with pos := s.pos + 1 }
      c.queries c.data.regs c.data.mem ∧
    c.data.regs regFp ≤ hp + 256 + 3 * s.pos ∧ c.data.mem hp ≤ 1 + s.pos ∧
    c.data.regs t1 = b ∧ (s.pos + 1 < bs.length → SmBufSync w x m0 (s.pos + 1) c)
  let Mid (c1 : RAMCfg numRegs) : Prop := Pre c1 ∧ c1.data.regs t3 = 63
  let PostM (c' : RAMCfg numRegs) : Prop :=
    if s.shift = 63 ∧ 1 < b then
      SpqrCoreOrErr w fp hp x bs.length q0 m0 (spqrMFail bs.length s)
        c'.queries c'.data.regs c'.data.mem ∧
      c'.data.regs rMode = 0 ∧ c'.data.regs rShift = 0 ∧ c'.data.regs t1 = 0 ∧ c'.data.regs t2 = 0
    else
      SpqrCoreInv w fp hp x bs.length q0 m0 { s with pos := s.pos + 1, acc := 0, shift := 0 }
        c'.queries c'.data.regs c'.data.mem ∧
      c'.data.regs regFp ≤ hp + 256 + 3 * s.pos ∧ c'.data.mem hp ≤ 1 + s.pos ∧
      c'.data.regs t1 = (s.acc ||| (b <<< s.shift)) ∧ (s.acc ||| (b <<< s.shift)) < 2 ^ 64 ∧
      c'.data.regs t2 = hp + 9 ∧ (s.pos + 1 < bs.length → SmBufSync w x m0 (s.pos + 1) c')
  have hC63 : DetB (spec := spec) w M p o 1 Pre (execs c63_t3) (fun _ c1 => Mid c1) 1 :=
    det_const_t hb.left (fits_64 hw (by decide)) fun c ⟨hc, hfp, hgen, ht1, hbs⟩ =>
      ⟨⟨spqrCore_regOnly hc (by rfl), by det_simp [hfp], hgen, by det_simp [ht1],
        fun h => smBufSync_avoid (hbs h) (by rfl)⟩, by det_simp []⟩
  have hOkHelper : ∀ (oM : Nat), BlockAt p oM spqrMergeOkCode → ¬ (s.shift = 63 ∧ 1 < b) →
      DetB (spec := spec) w M p oM 7 Pre (execs spqrMergeOkCode) (fun _ c' => PostM c') 7 := by
    intro oM hbM hno
    have hsh_lt := shift_merge_lt_64 hb_lt hvi hsh_vi hno
    have hor_lt : (s.acc ||| (b <<< s.shift)) < 2 ^ 64 := Nat.or_lt_two_pow hinv.acc_lt hsh_lt
    refine (det_straight (spec := spec) (w := w) (M := M) (p := p) spqrMergeOkCode oM hbM).mono'
      (fun c2 ⟨hc2, _, _, ht1, _⟩ => by
        det_simp [spqrMergeOkCode, hc2.reg_hp, hc2.reg_shift, ht1, hc2.acc_slot]
        exact ⟨fits_64 hw hsh_lt, fits_64 hw (by decide), fits_mono hfit (by omega),
          fits_64 hw hor_lt, fits_64 hw (by decide)⟩)
      (fun c2 _ ⟨hc2, hfp, hgen, ht1, hbs⟩ _ => by
        dsimp only [PostM]; rw [ite_eq_right hno]
        have hmem : (execs spqrMergeOkCode c2).data.mem = Function.update c2.data.mem (hp + 9) 0 := by
          det_simp [spqrMergeOkCode, hc2.reg_hp]
        exact ⟨spqrCore_upd_acc_shift hc2 (by rfl) hmem (by det_simp [spqrMergeOkCode]),
          by rw [execs_avoidReg regFp spqrMergeOkCode c2 (by rfl)]; exact hfp,
          by rw [hmem, Function.update_of_ne (by omega)]; exact hgen,
          by det_simp [spqrMergeOkCode, hc2.reg_hp, hc2.reg_shift, ht1, hc2.acc_slot], hor_lt,
          by det_simp [spqrMergeOkCode, hc2.reg_hp],
          fun h => smBufSync_avoid (hbs h) (by rfl)⟩) le_rfl
  by_cases hlt63 : s.shift < 63
  · have h63_ne : s.shift ≠ 63 := by omega
    have hno : ¬ (s.shift = 63 ∧ 1 < b) := fun h => h63_ne h.1
    rw [ite_eq_right hno, ite_eq_right h63_ne]
    exact seqDet hC63 (iteT1 (L := 33) (tB := 8) hbOuter
      ⟨_, hOkHelper (o + 27) (ite_then_block hbOuter) hno⟩
      (fun c1 _ ⟨⟨hc1, _⟩, ht3⟩ => by simp [condHolds, hc1.reg_shift, ht3, hlt63])
      (hPT := fun _ _ h => h.1))
  · have h63 : s.shift = 63 := by omega
    have hb63 : BlockAt p (o + 2) (spqrMerge63Disp (o + 2)) := ite_else_block hbOuter
    have hb63Ite : BlockAt p (o + 3)
        (iteCode (.lt t3 t1) spqrMergeOkCode spqrFailCode (o + 3)) := hb63.right
    let Mid2 (c2 : RAMCfg numRegs) : Prop := Pre c2 ∧ c2.data.regs t3 = 1
    have hC1 : DetB (spec := spec) w M p (o + 2) 1 Mid (execs c1_t3) (fun _ c2 => Mid2 c2) 1 :=
      det_const_t hb63.left (fits_64 hw (by decide)) fun c1 ⟨⟨hc1, hfp, hgen, ht1, hbs⟩, _⟩ =>
        ⟨⟨spqrCore_regOnly hc1 (by rfl), by det_simp [hfp], hgen, by det_simp [ht1],
          fun h => smBufSync_avoid (hbs h) (by rfl)⟩, by det_simp []⟩
    have wrap63 : ∀ {t63 : Nat},
        (∃ g63, DetB (spec := spec) w M p (o + 3) 23 Mid2 g63 (fun _ c' => PostM c') t63) →
        ∃ g, DetB (spec := spec) w M p o 34 Pre g (fun _ c' => PostM c') (t63 + 4) := fun {t63} h63D =>
      seqDet hC63 (iteF2 (L := 33) (tB := t63 + 3) hbOuter
        (seqDet (n := 24) (tB := t63 + 1) hC1 h63D (hn := rfl) (ht := by omega))
        (fun c1 _ ⟨⟨hc1, _⟩, ht3⟩ => by simp [condHolds, hc1.reg_shift, ht3, hlt63]))
    by_cases hb1 : 1 < b
    · have hovf : s.shift = 63 ∧ 1 < b := ⟨h63, hb1⟩
      rw [ite_eq_left hovf]
      have hFail : DetB (spec := spec) w M p (o + 12) 14 Mid2 _ (fun _ c' => PostM c') 15 :=
        (spqrFailCode_det (spec := spec) (w := w) (M := M) (p := p)
          (o + 12) (ite_then_block hb63Ite) fp hp x bs.length q0 m0 { s with pos := s.pos + 1 }
          hw hfit (by dsimp only; omega)).mono' (fun _ h => h.1.1)
          (fun _ _ _ h => by dsimp only [PostM]; rw [ite_eq_left hovf]; exact h) (by omega)
      exact wrap63 (t63 := 16) (iteT1 (L := 23) (tB := 16) hb63Ite ⟨_, hFail⟩
        (fun c2 _ ⟨⟨_, _, _, ht1, _⟩, ht3⟩ => by simp [condHolds, ht3, ht1, hb1]))
    · have hno : ¬ (s.shift = 63 ∧ 1 < b) := fun h => hb1 h.2
      rw [ite_eq_right hno, ite_eq_left h63]
      exact wrap63 (t63 := 9) (iteF2 (L := 23) (tB := 9) hb63Ite
        ⟨_, hOkHelper (o + 4) (ite_else_block hb63Ite) hno⟩
        (fun c2 _ ⟨⟨_, _, _, ht1, _⟩, ht3⟩ => by simp [condHolds, ht3, ht1, hb1])
        (hPE := fun _ _ h => h.1))

/-! ## 3. Pure `21 × 128` key-table classification (`KeyCodeSpec` & `schemaKeyCode_spec`) -/

/-- Effective dispatch code produced by `schemaLookupIte` in `schemaDispBody`. -/
@[expose] def schemaKeyCode (auxBase : Nat) (s0 : SpqrMState) (key : Nat) : Nat :=
  if key < 126 then keyTableCell auxBase (rowOf s0.ctx (s0.slots 81)) key
  else if key < 128 then 0
  else if key >>> 32 = 0 then unkWtEntry (key &&& 7)
  else 0

/-- 5-way pure classification of `(spqrFinishKey topEnd p1 key s, schemaKeyCode auxBase s0 key)`
when `s.grpDepth = 0`. -/
inductive KeyCodeSpec (auxBase topEnd p1 key : Nat) (s0 : SpqrMState) :
    SpqrMState → Nat → Prop
  | fail :
      KeyCodeSpec auxBase topEnd p1 key s0 (spqrMFail topEnd s0) 0
  | startGrp (hge8 : 8 ≤ key) (hhi : key >>> 32 = 0) (hwt : key &&& 7 = 3) :
      KeyCodeSpec auxBase topEnd p1 key s0
        { s0 with grpDepth := s0.grpDepth + 1, grpStk := (key >>> 3) :: s0.grpStk } 1
  | fixed32 (hge8 : 8 ≤ key) (hhi : key >>> 32 = 0) (hwt : key &&& 7 = 5) :
      KeyCodeSpec auxBase topEnd p1 key s0
        (if s0.curEnd - p1 < 4 then spqrMFail topEnd s0 else { s0 with pos := p1 + 4 }) 2
  | fixed64 (hge8 : 8 ≤ key) (hhi : key >>> 32 = 0) (hwt : key &&& 7 = 1) :
      KeyCodeSpec auxBase topEnd p1 key s0
        (if s0.curEnd - p1 < 8 then spqrMFail topEnd s0 else { s0 with pos := p1 + 8 }) 3
  | enterMode (m tgt vt : Nat) (hm : m ≠ 0)
      (hgt : 96 < encMT auxBase { s0 with mode := m, target := tgt, nextVarTag := vt }) :
      KeyCodeSpec auxBase topEnd p1 key s0
        { s0 with mode := m, target := tgt, nextVarTag := vt }
        (encMT auxBase { s0 with mode := m, target := tgt, nextVarTag := vt })

private def spqrSchemaSkip (topEnd p1 tag wt : Nat) (s0 : SpqrMState) : SpqrMState :=
  if wt = 4 then spqrMFail topEnd s0
  else if s0.msgDepth + s0.grpDepth = 100 then spqrMFail topEnd s0
  else spqrSkipNonEnd topEnd p1 tag wt s0

private theorem unk_keyCodeSpec {auxBase topEnd p1 key : Nat} {s0 : SpqrMState}
    (hge8 : 8 ≤ key) (hhi : key >>> 32 = 0) (hwt5 : (key &&& 7) ≤ 5) (hgd : s0.grpDepth = 0)
    (hmd : s0.msgDepth ≤ 4) :
    KeyCodeSpec auxBase topEnd p1 key s0
      (spqrSchemaSkip topEnd p1 (key >>> 3) (key &&& 7) s0)
      (unkWtEntry (key &&& 7)) := by
  unfold spqrSchemaSkip
  have h100 : s0.msgDepth + s0.grpDepth ≠ 100 := by omega
  rcases (show (key &&& 7) = 0 ∨ (key &&& 7) = 1 ∨ (key &&& 7) = 2 ∨ (key &&& 7) = 3 ∨
      (key &&& 7) = 4 ∨ (key &&& 7) = 5 by omega) with hw | hw | hw | hw | hw | hw <;>
    simp only [hw, Nat.reduceEqDiff, ↓reduceIte, h100, spqrSkipNonEnd, unkWtEntry]
  · simpa [encMT] using KeyCodeSpec.enterMode (auxBase := auxBase) (topEnd := topEnd) (p1 := p1)
      (key := key) (s0 := s0) 1 s0.target s0.nextVarTag (by decide) (by simp [encMT])
  · exact KeyCodeSpec.fixed64 hge8 hhi hw
  · simpa [encMT] using KeyCodeSpec.enterMode (auxBase := auxBase) (topEnd := topEnd) (p1 := p1)
      (key := key) (s0 := s0) 2 s0.target s0.nextVarTag (by decide) (by simp [encMT])
  · exact KeyCodeSpec.startGrp hge8 hhi hw
  · exact KeyCodeSpec.fail
  · exact KeyCodeSpec.fixed32 hge8 hhi hw

private def dispReqVar (topEnd wt : Nat) (s0 : SpqrMState) (m tgt : Nat) : SpqrMState :=
  if wt = 0 then { s0 with mode := m, target := tgt } else spqrMFail topEnd s0

private def dispReqLen (topEnd wt : Nat) (s0 : SpqrMState) (m tgt : Nat) : SpqrMState :=
  if wt = 2 then { s0 with mode := m, target := tgt } else spqrMFail topEnd s0

private def dispSkip (topEnd p1 tag wt : Nat) (s0 : SpqrMState) : SpqrMState :=
  spqrSchemaSkip topEnd p1 tag wt s0

private def dispCtx3 (topEnd wt tag : Nat) (s0 : SpqrMState) : SpqrMState :=
  if wt = 2 then { s0 with mode := 3, target := 7, nextVarTag := tag } else spqrMFail topEnd s0

private theorem reqWt_keyCodeSpec (auxBase wReq : Nat) {topEnd p1 key : Nat} (s0 : SpqrMState)
    (m tgt v : Nat) (hm : m ≠ 0)
    (henc : encMT auxBase { s0 with mode := m, target := tgt, nextVarTag := s0.nextVarTag } = v)
    (hgt : 96 < v) :
    KeyCodeSpec auxBase topEnd p1 key s0
      (if (key &&& 7) = wReq then { s0 with mode := m, target := tgt } else spqrMFail topEnd s0)
      (if (key &&& 7) = wReq then v else 0) := by
  by_cases hw : (key &&& 7) = wReq
  · rw [ite_eq_left hw, ite_eq_left hw, ← henc]
    exact KeyCodeSpec.enterMode m tgt s0.nextVarTag hm (by rw [henc]; exact hgt)
  · rw [ite_eq_right hw, ite_eq_right hw]; exact KeyCodeSpec.fail

theorem key_and_7_lt {key : Nat} : (key &&& 7) < 8 := by
  have : key &&& 7 = key % 8 := by simpa using and_two_pow_sub_one key 3
  omega

private theorem keyTableCell_wt_gt5 {auxBase r key : Nat} (hr : r ≤ 20) (hwt : 5 < (key &&& 7)) :
    keyTableCell auxBase r key = 0 := by
  unfold keyTableCell; by_cases hk8 : key < 8
  · rw [ite_eq_left hk8]
  · rw [ite_eq_right hk8]
    have hw0 : (key &&& 7) ≠ 0 := by omega
    have hw2 : (key &&& 7) ≠ 2 := by omega
    have hunk : unkWtEntry (key &&& 7) = 0 := by unfold unkWtEntry; split_ifs <;> omega
    dsimp only
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨
        r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨
        r = 18 ∨ r = 19 ∨ r = 20 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [Nat.reduceEqDiff, ↓reduceIte, hw0, hw2, hunk]; split_ifs <;> rfl

private theorem spqrDispatchSchema_fold (topEnd p1 tag wt : Nat) (s0 : SpqrMState) :
    spqrDispatchSchema topEnd p1 tag wt s0 =
    (let skip := dispSkip topEnd p1 tag wt s0
     let reqVar (m tgt : Nat) := dispReqVar topEnd wt s0 m tgt
     let reqLen (m tgt : Nat) := dispReqLen topEnd wt s0 m tgt
     if s0.ctx = 0 then
       if tag = 1 then reqLen 3 1 else if tag = 2 then reqLen 3 2 else if tag = 3 then reqLen 3 3 else skip
     else if s0.ctx = 1 then
       if tag = 1 then reqLen 7 2 else if tag = 2 then reqVar 4 4 else if tag = 3 then reqVar 4 5
       else if tag = 4 then reqLen 3 4 else skip
     else if s0.ctx = 2 then
       if tag = 1 then reqVar 4 11 else if tag = 2 then reqVar 5 12 else if tag = 3 then reqLen 3 6
       else if tag = 4 then reqLen 7 13 else if tag = 5 then reqVar 5 15 else if tag = 6 then reqLen 3 5 else skip
     else if s0.ctx = 3 then
       if 1 ≤ tag ∧ tag ≤ 11 then dispCtx3 topEnd wt tag s0 else skip
     else if s0.ctx = 4 then
       if tag = 1 then reqVar 4 7 else if tag = 2 then reqVar 4 8 else skip
     else if s0.ctx = 5 then
       if tag = 1 then reqVar 4 17 else if tag = 2 then reqVar 4 18 else skip
     else if s0.ctx = 6 then
       if tag = 1 then reqLen 3 8 else if tag = 2 then reqLen 3 9 else skip
     else if s0.ctx = 7 then
       let vt := s0.slots 81
       if tag = 1 then reqLen 3 10
       else if v1EncTag vt ≠ 0 ∧ tag = v1EncTag vt then reqLen 3 11
       else if v1DecTag vt ≠ 0 ∧ tag = v1DecTag vt then reqLen 3 12
       else skip
     else if s0.ctx = 8 then
       let b := 20 + 12 * s0.curLinkIdx
       if tag = 1 then reqVar 4 (b + 1) else if tag = 2 then reqLen 7 (b + 2)
       else if tag = 3 then reqLen 7 (b + 4) else skip
     else if s0.ctx = 9 then
       let b := 26 + 12 * s0.curLinkIdx
       if tag = 1 then reqVar 4 (b + 1) else if tag = 2 then reqLen 7 (b + 2)
       else if tag = 3 then reqLen 7 (b + 4) else skip
     else if s0.ctx = 10 then
       let mb := v1MaxBytesTag (s0.slots 81)
       if tag = 1 then reqVar 5 83 else if tag = 2 then reqLen 3 13
       else if tag = 3 ∧ 3 ≤ mb then reqLen 7 89
       else if tag = 4 ∧ 4 ≤ mb then reqLen 7 91
       else if tag = 5 ∧ 5 ≤ mb then reqLen 7 93
       else skip
     else if s0.ctx = 11 then
       if tag = 1 then reqVar 4 96 else if tag = 2 then reqLen 8 0 else if tag = 3 then reqLen 8 1 else skip
     else if s0.ctx = 12 then
       if tag = 1 then reqVar 4 100 else if tag = 2 then reqVar 4 101 else if tag = 3 then reqLen 8 2
       else if tag = 4 then reqVar 6 103 else skip
     else
       if tag = 1 then reqLen 7 85 else if tag = 2 then reqLen 7 87 else skip) := rfl

private theorem spqrFinishKey_gd0 (topEnd p1 key : Nat) (s : SpqrMState) (hgd : s.grpDepth = 0) :
    spqrFinishKey topEnd p1 key s =
      let s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
      if key < 8 then spqrMFail topEnd s0
      else if 0 < (key >>> 32) then spqrMFail topEnd s0
      else if 5 < (key &&& 7) then spqrMFail topEnd s0
      else spqrDispatchSchema topEnd p1 (key >>> 3) (key &&& 7) s0 := by
  unfold spqrFinishKey; dsimp only
  split_ifs <;> simp_all

set_option linter.unusedSimpArgs false in
/-- Exact equivalence between `spqrFinishKey` (`grpDepth = 0`) and `schemaKeyCode`. -/
theorem schemaKeyCode_spec {auxBase topEnd p1 key : Nat} {s : SpqrMState}
    (hgd : s.grpDepth = 0) (hmd : s.msgDepth ≤ 4) (hctx : s.ctx ≤ 13)
    (hvt : s.slots 81 ≤ 11) (hli : s.curLinkIdx ≤ 4) :
    let s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
    KeyCodeSpec auxBase topEnd p1 key s0
      (spqrFinishKey topEnd p1 key s) (schemaKeyCode auxBase s0 key) := by
  dsimp only; rw [spqrFinishKey_gd0 topEnd p1 key s hgd]
  set s0 : SpqrMState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  dsimp only
  have hgd0 : s0.grpDepth = 0 := hgd; have hmd0 : s0.msgDepth ≤ 4 := hmd
  have hctx0 : s0.ctx ≤ 13 := hctx; have hvt0 : s0.slots 81 ≤ 11 := hvt
  have hli0 : s0.curLinkIdx ≤ 4 := hli
  clear_value s0; clear s hgd hmd hctx hvt hli
  have em : ∀ (m tgt v : Nat), m ≠ 0 →
      encMT auxBase { s0 with mode := m, target := tgt, nextVarTag := s0.nextVarTag } = v → 96 < v →
      KeyCodeSpec auxBase topEnd p1 key s0 { s0 with mode := m, target := tgt } v :=
    fun m tgt v hm henc hgt => henc ▸ KeyCodeSpec.enterMode m tgt s0.nextVarTag hm (by rw [henc]; exact hgt)
  by_cases hk126 : key < 126
  · unfold schemaKeyCode; rw [ite_eq_left hk126]
    by_cases hk8 : key < 8
    · unfold keyTableCell; dsimp only; rw [ite_eq_left hk8, ite_eq_left hk8]; exact KeyCodeSpec.fail
    · have hhi : key >>> 32 = 0 := by rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]
      rw [ite_eq_right hk8, ite_eq_right (show ¬ 0 < key >>> 32 by omega)]
      by_cases hwt5 : 5 < (key &&& 7)
      · rw [ite_eq_left hwt5, keyTableCell_wt_gt5 (rowOf_le_twenty hctx0) hwt5]; exact KeyCodeSpec.fail
      · rw [ite_eq_right hwt5, spqrDispatchSchema_fold]
        have hunk : KeyCodeSpec auxBase topEnd p1 key s0
            (dispSkip topEnd p1 (key >>> 3) (key &&& 7) s0) (unkWtEntry (key &&& 7)) :=
          unk_keyCodeSpec (by omega) hhi (by omega) hgd0 hmd0
        have htag_pos : 1 ≤ key >>> 3 := by rw [Nat.shiftRight_eq_div_pow]; omega
        unfold keyTableCell dispReqVar dispReqLen; rw [ite_eq_right hk8]; dsimp only
        rcases (show s0.ctx = 0 ∨ s0.ctx = 1 ∨ s0.ctx = 2 ∨ s0.ctx = 3 ∨ s0.ctx = 4 ∨
            s0.ctx = 5 ∨ s0.ctx = 6 ∨ s0.ctx = 7 ∨ s0.ctx = 8 ∨ s0.ctx = 9 ∨
            s0.ctx = 10 ∨ s0.ctx = 11 ∨ s0.ctx = 12 ∨ s0.ctx = 13 by omega) with
          hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
        · simp only [rowOf, hc, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte] at em ⊢
          split_ifs
          all_goals
            first
            | apply KeyCodeSpec.fail | apply hunk
            | apply em 3 1 (auxBase + 128 * 1) (by decide) (by simp [encMT, encMTMode3]) (by omega)
            | apply em 3 2 (auxBase + 128 * 2) (by decide) (by simp [encMT, encMTMode3]) (by omega)
            | apply em 3 3 (auxBase + 128 * 3) (by decide) (by simp [encMT, encMTMode3]) (by omega)
        · simp only [rowOf, hc, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte] at em ⊢
          split_ifs
          all_goals
            first
            | apply KeyCodeSpec.fail | apply hunk
            | apply em 7 2 252 (by decide) (by simp [encMT]) (by decide)
            | apply em 4 4 114 (by decide) (by simp [encMT]) (by decide)
            | apply em 4 5 115 (by decide) (by simp [encMT]) (by decide)
            | apply em 3 4 (auxBase + 128 * 4) (by decide) (by simp [encMT, encMTMode3]) (by omega)
        · simp only [rowOf, hc, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte] at em ⊢
          split_ifs
          all_goals
            first
            | apply KeyCodeSpec.fail | apply hunk
            | apply em 4 11 121 (by decide) (by simp [encMT]) (by decide)
            | apply em 5 12 105 (by decide) (by simp [encMT]) (by decide)
            | apply em 3 6 (auxBase + 128 * 6) (by decide) (by simp [encMT, encMTMode3]) (by omega)
            | apply em 7 13 263 (by decide) (by simp [encMT]) (by decide)
            | apply em 5 15 106 (by decide) (by simp [encMT]) (by decide)
            | apply em 3 5 233 (by decide) (by simp [encMT, encMTMode3]) (by decide)
        · simp only [rowOf, hc, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]
          by_cases ht11 : key >>> 3 ≤ 11
          · rw [ite_eq_left ⟨htag_pos, ht11⟩, ite_eq_left ht11]; unfold dispCtx3
            by_cases hw2 : (key &&& 7) = 2
            · rw [ite_eq_left hw2, ite_eq_left hw2]
              simpa [encMT, encMTMode3, hc] using KeyCodeSpec.enterMode (auxBase := auxBase)
                (topEnd := topEnd) (p1 := p1) (key := key) (s0 := s0) 3 7 (key >>> 3)
                (by decide) (by simp [encMT, encMTMode3]; omega)
            · rw [ite_eq_right hw2, ite_eq_right hw2]; exact KeyCodeSpec.fail
          · rw [ite_eq_right (fun h => ht11 h.2), ite_eq_right ht11]; exact hunk
        · simp only [rowOf, hc, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte] at em ⊢
          split_ifs
          all_goals
            first
            | apply KeyCodeSpec.fail | apply hunk
            | apply em 4 7 117 (by decide) (by simp [encMT]) (by decide)
            | apply em 4 8 118 (by decide) (by simp [encMT]) (by decide)
        · simp only [rowOf, hc, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte] at em ⊢
          split_ifs
          all_goals
            first
            | apply KeyCodeSpec.fail | apply hunk
            | apply em 4 17 127 (by decide) (by simp [encMT]) (by decide)
            | apply em 4 18 128 (by decide) (by simp [encMT]) (by decide)
        · simp only [rowOf, hc, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte] at em ⊢
          split_ifs
          all_goals
            first
            | apply KeyCodeSpec.fail | apply hunk
            | apply em 3 8 (auxBase + 128 * 12) (by decide) (by simp [encMT, encMTMode3]) (by omega)
            | apply em 3 9 (auxBase + 128 * 13) (by decide) (by simp [encMT, encMTMode3]) (by omega)
        · have h7 : (v1EncTag (s0.slots 81) = 0 ∧ v1DecTag (s0.slots 81) = 0) ∨
              (v1EncTag (s0.slots 81) = 2 ∧ v1DecTag (s0.slots 81) = 0) ∨
              (v1EncTag (s0.slots 81) = 0 ∧ v1DecTag (s0.slots 81) = 2) ∨
              (v1EncTag (s0.slots 81) = 0 ∧ v1DecTag (s0.slots 81) = 3) ∨
              (v1EncTag (s0.slots 81) = 2 ∧ v1DecTag (s0.slots 81) = 3) := by
            rcases (show s0.slots 81 = 0 ∨ s0.slots 81 = 1 ∨ s0.slots 81 = 2 ∨ s0.slots 81 = 3 ∨
              s0.slots 81 = 4 ∨ s0.slots 81 = 5 ∨ s0.slots 81 = 6 ∨ s0.slots 81 = 7 ∨
              s0.slots 81 = 8 ∨ s0.slots 81 = 9 ∨ s0.slots 81 = 10 ∨ s0.slots 81 = 11 by omega)
              with hv | hv | hv | hv | hv | hv | hv | hv | hv | hv | hv | hv <;>
              simp [hv, v1EncTag, v1DecTag]
          rcases h7 with ⟨he, hd⟩ | ⟨he, hd⟩ | ⟨he, hd⟩ | ⟨he, hd⟩ | ⟨he, hd⟩ <;>
          · simp only [rowOf, hc, he, hd, Nat.reduceEqDiff, Nat.reduceLeDiff,
              ne_eq, not_true_eq_false, not_false_eq_true, true_and, false_and, and_true,
              and_false, ↓reduceIte] at em ⊢
            split_ifs
            all_goals
              first
              | apply KeyCodeSpec.fail | apply hunk
              | apply em 3 10 232 (by decide) (by simp [encMT, encMTMode3]) (by decide)
              | apply em 3 11 (auxBase + 128 * 18) (by decide) (by simp [encMT, encMTMode3]) (by omega)
              | apply em 3 12 (auxBase + 128 * 19) (by decide) (by simp [encMT, encMTMode3]) (by omega)
        · simp only [rowOf, hc, Nat.reduceEqDiff, Nat.reduceLeDiff, or_false, true_or, ↓reduceIte] at em ⊢
          split_ifs
          all_goals
            first
            | apply KeyCodeSpec.fail | apply hunk
            | apply em 4 (20 + 12 * s0.curLinkIdx + 1) 212 (by decide)
                (by unfold encMT; simp only [Nat.reduceEqDiff, ↓reduceIte]; rw [ite_eq_left (by omega), ite_eq_left (by omega)]) (by decide)
            | apply em 7 (20 + 12 * s0.curLinkIdx + 2) 352 (by decide)
                (by unfold encMT; simp only [Nat.reduceEqDiff, ↓reduceIte]; rw [ite_eq_left (by omega)]; omega) (by decide)
            | apply em 7 (20 + 12 * s0.curLinkIdx + 4) 354 (by decide)
                (by unfold encMT; simp only [Nat.reduceEqDiff, ↓reduceIte]; rw [ite_eq_left (by omega)]; omega) (by decide)
        · simp only [rowOf, hc, Nat.reduceEqDiff, Nat.reduceLeDiff, or_true, ↓reduceIte] at em ⊢
          split_ifs
          all_goals
            first
            | apply KeyCodeSpec.fail | apply hunk
            | apply em 4 (26 + 12 * s0.curLinkIdx + 1) 218 (by decide)
                (by unfold encMT; simp only [Nat.reduceEqDiff, ↓reduceIte]; rw [ite_eq_left (by omega), ite_eq_right (by omega)]) (by decide)
            | apply em 7 (26 + 12 * s0.curLinkIdx + 2) 358 (by decide)
                (by unfold encMT; simp only [Nat.reduceEqDiff, ↓reduceIte]; rw [ite_eq_left (by omega)]; omega) (by decide)
            | apply em 7 (26 + 12 * s0.curLinkIdx + 4) 360 (by decide)
                (by unfold encMT; simp only [Nat.reduceEqDiff, ↓reduceIte]; rw [ite_eq_left (by omega)]; omega) (by decide)
        · have h10 : v1MaxBytesTag (s0.slots 81) = 0 ∨ v1MaxBytesTag (s0.slots 81) = 2 ∨
              v1MaxBytesTag (s0.slots 81) = 3 ∨ v1MaxBytesTag (s0.slots 81) = 4 ∨
              v1MaxBytesTag (s0.slots 81) = 5 := by
            rcases (show s0.slots 81 = 0 ∨ s0.slots 81 = 1 ∨ s0.slots 81 = 2 ∨ s0.slots 81 = 3 ∨
              s0.slots 81 = 4 ∨ s0.slots 81 = 5 ∨ s0.slots 81 = 6 ∨ s0.slots 81 = 7 ∨
              s0.slots 81 = 8 ∨ s0.slots 81 = 9 ∨ s0.slots 81 = 10 ∨ s0.slots 81 = 11 by omega)
              with hv | hv | hv | hv | hv | hv | hv | hv | hv | hv | hv | hv <;>
              simp [hv, v1MaxBytesTag]
          rcases h10 with hmb | hmb | hmb | hmb | hmb <;>
          · simp only [rowOf, hc, hmb, Nat.reduceEqDiff, Nat.reduceLeDiff,
              or_self, and_true, and_false, ↓reduceIte] at em ⊢
            split_ifs
            all_goals
              first
              | apply KeyCodeSpec.fail | apply hunk
              | apply em 5 83 107 (by decide) (by simp [encMT]) (by decide)
              | apply em 3 13 (auxBase + 128 * 20) (by decide) (by simp [encMT, encMTMode3]) (by omega)
              | apply em 7 89 339 (by decide) (by simp [encMT]) (by decide)
              | apply em 7 91 341 (by decide) (by simp [encMT]) (by decide)
              | apply em 7 93 343 (by decide) (by simp [encMT]) (by decide)
        · simp only [rowOf, hc, Nat.reduceEqDiff, Nat.reduceLeDiff, or_self, ↓reduceIte] at em ⊢
          split_ifs
          all_goals
            first
            | apply KeyCodeSpec.fail | apply hunk
            | apply em 4 96 206 (by decide) (by simp [encMT]) (by decide)
            | apply em 8 0 97 (by decide) (by simp [encMT]) (by decide)
            | apply em 8 1 98 (by decide) (by simp [encMT]) (by decide)
        · simp only [rowOf, hc, Nat.reduceEqDiff, Nat.reduceLeDiff, or_self, ↓reduceIte] at em ⊢
          split_ifs
          all_goals
            first
            | apply KeyCodeSpec.fail | apply hunk
            | apply em 4 100 210 (by decide) (by simp [encMT]) (by decide)
            | apply em 4 101 211 (by decide) (by simp [encMT]) (by decide)
            | apply em 8 2 102 (by decide) (by simp [encMT]) (by decide)
            | apply em 6 103 104 (by decide) (by simp [encMT]) (by decide)
        · simp only [rowOf, hc, Nat.reduceEqDiff, Nat.reduceLeDiff, or_self, ↓reduceIte] at em ⊢
          split_ifs
          all_goals
            first
            | apply KeyCodeSpec.fail | apply hunk
            | apply em 7 85 335 (by decide) (by simp [encMT]) (by decide)
            | apply em 7 87 337 (by decide) (by simp [encMT]) (by decide)
  · unfold schemaKeyCode; rw [ite_eq_right hk126]
    have hk8 : ¬ (key < 8) := by omega
    by_cases hk128 : key < 128
    · rw [ite_eq_left hk128]
      have hwt_gt5 : 5 < (key &&& 7) := by
        rcases (show key = 126 ∨ key = 127 by omega) with rfl | rfl <;> decide
      have hhi : key >>> 32 = 0 := by rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]
      rw [ite_eq_right hk8, ite_eq_right (by omega), ite_eq_left hwt_gt5]; exact KeyCodeSpec.fail
    · rw [ite_eq_right hk128]
      by_cases hhi0 : key >>> 32 = 0
      · rw [ite_eq_left hhi0, ite_eq_right hk8, ite_eq_right (by omega)]
        by_cases hwt5 : 5 < (key &&& 7)
        · rw [ite_eq_left hwt5, show unkWtEntry (key &&& 7) = 0 by unfold unkWtEntry; split_ifs <;> omega]
          exact KeyCodeSpec.fail
        · rw [ite_eq_right hwt5]
          have htag16 : 16 ≤ key >>> 3 := by rw [Nat.shiftRight_eq_div_pow]; omega
          have hvt_enc : v1EncTag (s0.slots 81) ≤ 2 := by unfold v1EncTag; split <;> omega
          have hvt_dec : v1DecTag (s0.slots 81) ≤ 3 := by unfold v1DecTag; split <;> omega
          have hd_eq : spqrDispatchSchema topEnd p1 (key >>> 3) (key &&& 7) s0 =
              spqrSchemaSkip topEnd p1 (key >>> 3) (key &&& 7) s0 := by
            rw [spqrDispatchSchema_fold]; dsimp only
            rcases (show s0.ctx = 0 ∨ s0.ctx = 1 ∨ s0.ctx = 2 ∨ s0.ctx = 3 ∨ s0.ctx = 4 ∨
                s0.ctx = 5 ∨ s0.ctx = 6 ∨ s0.ctx = 7 ∨ s0.ctx = 8 ∨ s0.ctx = 9 ∨
                s0.ctx = 10 ∨ s0.ctx = 11 ∨ s0.ctx = 12 ∨ s0.ctx = 13 by omega) with
              hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc <;>
              (simp only [hc, Nat.reduceEqDiff, ↓reduceIte]; (repeat rw [ite_eq_right (by omega)]); rfl)
          rw [hd_eq]; exact unk_keyCodeSpec (by omega) hhi0 (by omega) hgd0 hmd0
      · rw [ite_eq_right hhi0, ite_eq_right hk8, ite_eq_left (by omega)]; exact KeyCodeSpec.fail

/-! ## 4. 4-level unrolled submessage pop tail (`spqrPopTail_det`) -/

/-- Exact net potential overhead of `spqrPopTail` above `msgStkPot` drop on `sMid.err = 0`. -/
@[expose] def popNetOverhead (topEnd : Nat) (sMid : SpqrMState) : Nat :=
  if sMid.pos < sMid.curEnd then 1
  else if ¬ sMid.pos < topEnd then 11
  else if sMid.ctx = 13 then 6
  else if sMid.ctx = 8 ∨ sMid.ctx = 9 then 8
  else if sMid.ctx ≤ 7 then 12
  else 15

/-- Exact step count of the unrolled `popLvl` chain (`k = 0` is `popOneCode`, `k = 1` is `popLvl3`,
`k = 2` is `popLvl2`, `k = 3` is `popLvl1`). -/
@[expose] def popRemSteps (bs : Bytes) (topEnd : Nat) : Nat → SpqrMState → Nat
  | 0, _ => 4
  | k + 1, s =>
    let s1 := spqrMStep bs topEnd s
    if s1.pos < s1.curEnd then 6
    else if 0 < s1.msgDepth then 6 + popRemSteps bs topEnd k s1
    else 7

/-- Exact step bound of `spqrPopTail` on `sMid`. -/
@[expose] def popTailStepBound (bs : Bytes) (topEnd : Nat) (sMid : SpqrMState) : Nat :=
  if sMid.err ≠ 0 then 6
  else if sMid.pos < sMid.curEnd then 1
  else if sMid.msgDepth = 0 then 6
  else if ¬ (sMid.shift = 0 ∧ sMid.mode = 0 ∧ sMid.grpDepth = 0) then 26
  else 11 + popRemSteps bs topEnd 3 sMid

theorem encMT_le_bound {topEnd : Nat} {s : SpqrMState} (auxBase : Nat) (hinv : SpqrMInv topEnd s) :
    encMT auxBase s ≤ auxBase + 2600 := by
  have hm3 : encMTMode3 auxBase s.target s.nextVarTag ≤ auxBase + 2600 := by
    have := hinv.var_tag.2; unfold encMTMode3; split_ifs <;> omega
  have hmt := hinv.mt_ok; unfold ValidModeTarget at hmt
  have hlc := hinv.link_cnt.1
  have ht4 : s.mode = 4 → s.target ≤ 101 := fun h => by have := hmt.2.2.2.1 h; omega
  have ht7 : s.mode = 7 → s.target ≤ 93 := fun h => by have := hmt.2.2.2.2.2.2.1 h; omega
  unfold encMT; split_ifs <;> first | exact hm3 | omega

private theorem popOneCode_det (o : Nat) (hb : BlockAt p o popOneCode)
    (fp hp x topEnd q0 : Nat) (m0 : Nat → Nat) (bs : Bytes) (s : SpqrMState)
    (hfit : Fits w (hp + 9 * topEnd + 3200)) (hinv : SpqrMInv topEnd s)
    (hnlt : ¬ s.pos < s.curEnd) (hmd : 0 < s.msgDepth)
    (hsh : s.shift = 0) (hmo : s.mode = 0) (hgd : s.grpDepth = 0) :
    let s1 := spqrMStep bs topEnd s
    DetB (spec := spec) w M p o 4
      (fun c =>
        SpqrCoreInv w fp hp x topEnd q0 m0 s c.queries c.data.regs c.data.mem ∧
        c.data.regs t1 = 1 ∧ c.data.regs t3 = hp + 104 ∧
        (s.pos < topEnd → SmBufSync w x m0 s.pos c))
      (execs popOneCode)
      (fun _ c' =>
        SpqrCoreInv w fp hp x topEnd q0 m0 s1 c'.queries c'.data.regs c'.data.mem ∧
        c'.data.regs t1 = 1 ∧ c'.data.regs t3 = hp + 104 ∧
        (s1.pos < topEnd → SmBufSync w x m0 s1.pos c'))
      4 := by
  dsimp only
  have hmd_le := spqrMInv_msgDepth_le hinv
  have hlen := validMsgTiers_len hinv.tiers_ok
  rcases hstk : s.msgStk with _ | ⟨⟨pCtx, pEnd⟩, rest⟩
  · rw [hstk] at hlen; simp at hlen; omega
  have hrest_len : rest.length = s.msgDepth - 1 := by rw [hstk, List.length_cons] at hlen; omega
  have hpEnd_le : pEnd ≤ topEnd := by have h := hinv.ends_ord; rw [hstk] at h; exact orderedEnds_le_top h.2.2
  rw [show spqrMStep bs topEnd s =
      { s with ctx := pCtx, curEnd := pEnd, msgDepth := s.msgDepth - 1, msgStk := rest } by
    unfold spqrMStep; rw [ite_eq_right hnlt, ite_eq_left ⟨hsh, hmo, hgd⟩, hstk]; simp [hpEnd_le]]
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) popOneCode o hb).mono'
    (fun c ⟨hc, ht1, _, _⟩ => by det_simp [popOneCode, hc.reg_end, ht1]; and_intros <;> fits_close)
    (fun c _ ⟨hc, ht1, ht3, hbs⟩ _ => by
      have hms := hc.msg_stk; rw [hstk] at hms; obtain ⟨hm_ctx, hm_end, hms_rest⟩ := hms
      have hk := execs_avoidRegs [regHp, regFp, rW, rMask, rPos, rMode, rShift, t1, t3] popOneCode c (by rfl)
      have ha1 : hp + 104 + 2 * s.msgDepth - 1 = hp + 104 + 2 * rest.length + 1 := by omega
      have ha0 : hp + 104 + 2 * rest.length + 1 - 1 = hp + 104 + 2 * rest.length := by omega
      exact ⟨spqrCore_sameMem hc (execs_queries popOneCode c) (execs_noStore popOneCode c (by rfl))
          (hk regHp (by decide)) (hk regFp (by decide)) (hk rW (by decide)) (hk rMask (by decide))
          (by det_simp [popOneCode, hc.reg_end, ht1]; omega)
          ((hk rPos (by decide)).trans hc.reg_pos)
          (by det_simp [popOneCode, hc.reg_end, ht1]; rw [ha1]; exact hm_end)
          ((hk rMode (by decide)).trans hc.reg_mode)
          (by det_simp [popOneCode, encCtx, hgd, hc.reg_end, ht1]; rw [ha1, ha0]; exact hm_ctx)
          ((hk rShift (by decide)).trans hc.reg_shift)
          (hSaved := fun h => absurd hgd h) (hMsg := hms_rest),
        (hk t1 (by decide)).trans ht1, (hk t3 (by decide)).trans ht3,
        fun h => smBufSync_avoid (hbs h) (by rfl)⟩) le_rfl

private theorem popStepIte_det {next : List (RAMInstr numRegs)} (k : Nat) (o : Nat)
    (hb : BlockAt p o (popOneCode ++
      iteCode (.eq rPos rDepth) ([]) (iteCode (.lt t3 rEnd) ([]) next (o + 6)) (o + 4)))
    (fp hp x topEnd q0 : Nat) (m0 : Nat → Nat) (bs : Bytes) (s : SpqrMState)
    (hfit : Fits w (hp + 9 * topEnd + 3200))
    (hinv : SpqrMInv topEnd s) (herr : s.err = 0)
    (hnlt : ¬ s.pos < s.curEnd) (hmd : 0 < s.msgDepth)
    (hsh : s.shift = 0) (hmo : s.mode = 0) (hgd : s.grpDepth = 0)
    (hNext : ∀ (s1 : SpqrMState),
      s1 = spqrMStep bs topEnd s → SpqrMInv topEnd s1 → s1.err = 0 →
      ¬ s1.pos < s1.curEnd → 0 < s1.msgDepth →
      s1.shift = 0 → s1.mode = 0 → s1.grpDepth = 0 →
      ∃ gN, DetB (spec := spec) w M p (o + 8) next.length
        (fun c =>
          SpqrCoreInv w fp hp x topEnd q0 m0 s1 c.queries c.data.regs c.data.mem ∧
          c.data.regs t1 = 1 ∧ c.data.regs t3 = hp + 104 ∧
          (s1.pos < topEnd → SmBufSync w x m0 s1.pos c))
        gN
        (fun _ c' =>
          SpqrCoreInv w fp hp x topEnd q0 m0 (spqrPopAll bs topEnd (k + 1) s1)
            c'.queries c'.data.regs c'.data.mem ∧
          c'.data.regs t1 = 1 ∧ c'.data.regs t3 = hp + 104 ∧
          ((spqrPopAll bs topEnd (k + 1) s1).pos < topEnd →
            SmBufSync w x m0 (spqrPopAll bs topEnd (k + 1) s1).pos c'))
        (popRemSteps bs topEnd k s1)) :
    let sOut := spqrPopAll bs topEnd (k + 2) s
    ∃ g, DetB (spec := spec) w M p o (8 + next.length)
      (fun c =>
        SpqrCoreInv w fp hp x topEnd q0 m0 s c.queries c.data.regs c.data.mem ∧
        c.data.regs t1 = 1 ∧ c.data.regs t3 = hp + 104 ∧
        (s.pos < topEnd → SmBufSync w x m0 s.pos c))
      g
      (fun _ c' =>
        SpqrCoreInv w fp hp x topEnd q0 m0 sOut c'.queries c'.data.regs c'.data.mem ∧
        c'.data.regs t1 = 1 ∧ c'.data.regs t3 = hp + 104 ∧
        (sOut.pos < topEnd → SmBufSync w x m0 sOut.pos c'))
      (popRemSteps bs topEnd (k + 1) s) := by
  dsimp only
  set s1 := spqrMStep bs topEnd s
  rw [show spqrPopAll bs topEnd (k + 2) s = spqrPopAll bs topEnd (k + 1) s1 by
    simp [spqrPopAll, hnlt, hmd, s1]]
  have hinv1 : SpqrMInv topEnd s1 := (spqrMStep_preserves bs hinv (Or.inr hmd)).1
  have hf1 : s1.err = 0 ∧ s1.shift = 0 ∧ s1.mode = 0 ∧ s1.grpDepth = 0 := by
    dsimp only [s1]; unfold spqrMStep; rw [ite_eq_right hnlt, ite_eq_left ⟨hsh, hmo, hgd⟩]
    rcases s.msgStk.headD (0, topEnd) with ⟨_, _⟩; exact ⟨herr, hsh, hmo, hgd⟩
  have hbIte : BlockAt p (o + 4)
      (iteCode (.eq rPos rDepth) ([]) (iteCode (.lt t3 rEnd) ([]) next (o + 6)) (o + 4)) := hb.right
  have hOne := popOneCode_det (spec := spec) (w := w) (M := M) (p := p) o hb.left
    fp hp x topEnd q0 m0 bs s hfit hinv hnlt hmd hsh hmo hgd
  let Mid1 (c1 : RAMCfg numRegs) : Prop :=
    SpqrCoreInv w fp hp x topEnd q0 m0 s1 c1.queries c1.data.regs c1.data.mem ∧
    c1.data.regs t1 = 1 ∧ c1.data.regs t3 = hp + 104 ∧ (s1.pos < topEnd → SmBufSync w x m0 s1.pos c1)
  unfold popRemSteps; dsimp only
  by_cases hlt1 : s1.pos < s1.curEnd
  · rw [show spqrPopAll bs topEnd (k + 1) s1 = s1 by simp [spqrPopAll, hlt1], ite_eq_left hlt1]
    exact seqDet hOne (iteF2 (L := 4 + next.length) (tB := 2) hbIte ⟨_, det_nil (o + 5) Mid1⟩
      (fun c1 _ ⟨hc1, _⟩ => by
        have h1 : c1.data.regs rPos = s1.pos := hc1.reg_pos
        have h2 : c1.data.regs rDepth = s1.curEnd := hc1.reg_depth
        simp only [condHolds, h1, h2, decide_eq_false_iff_not]; omega)
      (hle := rfl) (hL := by simp [iteCode_length]; omega)) (hn := by omega) (ht := by omega)
  · rw [ite_eq_right hlt1]
    have heq1 : s1.pos = s1.curEnd := by have := hinv1.pos_le; omega
    have hbInner : BlockAt p (o + 6) (iteCode (.lt t3 rEnd) ([]) next (o + 6)) := ite_then_block hbIte
    by_cases hmd1 : 0 < s1.msgDepth
    · rw [ite_eq_left hmd1]
      have hIn := iteT1 (Pre := Mid1) (L := 2 + next.length) (tB := popRemSteps bs topEnd k s1 + 1) hbInner
        (hNext s1 rfl hinv1 hf1.1 hlt1 hmd1 hf1.2.1 hf1.2.2.1 hf1.2.2.2)
        (fun c1 _ ⟨hc1, _, ht3, _⟩ => by
          have hE : c1.data.regs rEnd = hp + 104 + 2 * s1.msgDepth := hc1.reg_end
          simp [condHolds, ht3, hE]; omega)
        (hot := by simp) (hlt := rfl) (hL := by simp) (ht := le_rfl)
      exact seqDet hOne (iteT1 (Pre := Mid1) (L := 4 + next.length) (tB := popRemSteps bs topEnd k s1 + 2) hbIte hIn
        (fun c1 _ ⟨hc1, _⟩ => by
          have h1 : c1.data.regs rPos = s1.pos := hc1.reg_pos
          have h2 : c1.data.regs rDepth = s1.curEnd := hc1.reg_depth
          simp [condHolds, h1, h2, heq1])
        (hot := by simp) (hlt := by simp [iteCode_length]) (hL := by simp; omega) (ht := by omega))
        (hn := by omega) (ht := by dsimp only [s1]; omega)
    · rw [ite_eq_right hmd1, show spqrPopAll bs topEnd (k + 1) s1 = s1 by simp [spqrPopAll, hlt1, hmd1]]
      have hIn := iteF2 (Pre := Mid1) (L := 2 + next.length) (tB := 2) hbInner
        ⟨_, det_nil (spec := spec) (w := w) (M := M) (p := p) (o + 7) Mid1⟩
        (fun c1 _ ⟨hc1, _, ht3, _⟩ => by
          have hE : c1.data.regs rEnd = hp + 104 + 2 * s1.msgDepth := hc1.reg_end
          simp [condHolds, ht3, hE]; omega)
        (hle := rfl) (hL := by simp) (ht := le_rfl)
      exact seqDet hOne (iteT1 (Pre := Mid1) (L := 4 + next.length) (tB := 3) hbIte hIn
        (fun c1 _ ⟨hc1, _⟩ => by
          have h1 : c1.data.regs rPos = s1.pos := hc1.reg_pos
          have h2 : c1.data.regs rDepth = s1.curEnd := hc1.reg_depth
          simp [condHolds, h1, h2, heq1])
        (hot := by simp) (hlt := by simp [iteCode_length]) (hL := by simp; omega) (ht := by omega))
        (hn := by omega) (ht := by omega)

private theorem popLvl1_det (o : Nat) (hb : BlockAt p o (popLvl1 o))
    (fp hp x topEnd q0 : Nat) (m0 : Nat → Nat) (bs : Bytes) (s : SpqrMState)
    (hfit : Fits w (hp + 9 * topEnd + 3200))
    (hinv : SpqrMInv topEnd s) (herr : s.err = 0)
    (hnlt : ¬ s.pos < s.curEnd) (hmd : 0 < s.msgDepth)
    (hsh : s.shift = 0) (hmo : s.mode = 0) (hgd : s.grpDepth = 0) :
    let sOut := spqrPopAll bs topEnd 4 s
    ∃ g, DetB (spec := spec) w M p o 28
      (fun c =>
        SpqrCoreInv w fp hp x topEnd q0 m0 s c.queries c.data.regs c.data.mem ∧
        c.data.regs t1 = 1 ∧ c.data.regs t3 = hp + 104 ∧
        (s.pos < topEnd → SmBufSync w x m0 s.pos c))
      g
      (fun _ c' =>
        SpqrCoreInv w fp hp x topEnd q0 m0 sOut c'.queries c'.data.regs c'.data.mem ∧
        c'.data.regs t1 = 1 ∧ c'.data.regs t3 = hp + 104 ∧
        (sOut.pos < topEnd → SmBufSync w x m0 sOut.pos c'))
      (popRemSteps bs topEnd 3 s) := by
  have hb2 := ite_then_block (ite_then_block hb.right)
  have hb3 := ite_then_block (ite_then_block hb2.right)
  have hb4 := ite_then_block (ite_then_block hb3.right)
  obtain ⟨g, hg⟩ := popStepIte_det (next := popLvl2 (o + 8)) 2 o hb fp hp x topEnd q0 m0 bs s
    hfit hinv herr hnlt hmd hsh hmo hgd fun s1 _ hi1 he1 hn1 hm1 hs1 hmo1 hg1 => by
      obtain ⟨g2, hg2⟩ := popStepIte_det (next := popLvl3 (o + 16)) 1 (o + 8) hb2 fp hp x topEnd
        q0 m0 bs s1 hfit hi1 he1 hn1 hm1 hs1 hmo1 hg1 fun s2 _ hi2 he2 hn2 hm2 hs2 hmo2 hg2 => by
          obtain ⟨g3, hg3⟩ := popStepIte_det (next := popOneCode) 0 (o + 16) hb3 fp hp x topEnd
            q0 m0 bs s2 hfit hi2 he2 hn2 hm2 hs2 hmo2 hg2 fun s3 _ hi3 _ hn3 hm3 hs3 hmo3 hg3 => by
              rw [show spqrPopAll bs topEnd 1 s3 = spqrMStep bs topEnd s3 by simp [spqrPopAll, hn3, hm3]]
              exact ⟨_, popOneCode_det (spec := spec) (w := w) (M := M) (p := p) (o + 24) hb4 fp hp x topEnd q0 m0 bs s3 hfit hi3 hn3 hm3 hs3 hmo3 hg3⟩
          exact ⟨g3, det_mono_len hg3 (by simp) (fun _ h => h) (fun _ _ _ h => h) le_rfl⟩
      exact ⟨g2, det_mono_len hg2 (by simp) (fun _ h => h) (fun _ _ _ h => h) le_rfl⟩
  exact ⟨g, det_mono_len hg (by simp) (fun _ h => h) (fun _ _ _ h => h) le_rfl⟩

/-- `spqrPopTail` (55 instrs): executes `spqrPopAll bs bs.length 4 sMid` from `SpqrCoreOrErr`
within `popTailStepBound bs bs.length sMid` steps. -/
theorem spqrPopTail_det (o : Nat) (hb : BlockAt p o (spqrPopTail o))
    {fp hp x q0 : Nat} {m0 : Nat → Nat} (bs : Bytes) (sMid : SpqrMState)
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * bs.length + 3200))
    (hinv : SpqrMInv bs.length sMid) :
    let sOut := spqrPopAll bs bs.length 4 sMid
    ∃ g, DetB (spec := spec) w M p o 55
      (fun c =>
        SpqrCoreOrErr w fp hp x bs.length q0 m0 sMid c.queries c.data.regs c.data.mem ∧
        (sMid.pos < bs.length → SmBufSync w x m0 sMid.pos c))
      g
      (fun _ c' =>
        SpqrCoreOrErr w fp hp x bs.length q0 m0 sOut c'.queries c'.data.regs c'.data.mem ∧
        (sOut.pos < bs.length → SmBufSync w x m0 sOut.pos c'))
      (popTailStepBound bs bs.length sMid) := by
  dsimp only
  let Pre (c : RAMCfg numRegs) : Prop :=
    SpqrCoreOrErr w fp hp x bs.length q0 m0 sMid c.queries c.data.regs c.data.mem ∧
    (sMid.pos < bs.length → SmBufSync w x m0 sMid.pos c)
  let PostOut (c' : RAMCfg numRegs) : Prop :=
    SpqrCoreOrErr w fp hp x bs.length q0 m0 (spqrPopAll bs bs.length 4 sMid)
      c'.queries c'.data.regs c'.data.mem ∧
    ((spqrPopAll bs bs.length 4 sMid).pos < bs.length →
      SmBufSync w x m0 (spqrPopAll bs bs.length 4 sMid).pos c')
  by_cases herr_ne : sMid.err ≠ 0
  · have he1 : sMid.err = 1 := by have := hinv.err_le; omega
    obtain ⟨hpos, hce, hmd0, _⟩ := hinv.fail_state he1
    have hdone : spqrPopAll bs bs.length 4 sMid = sMid := by simp [spqrPopAll, show ¬ sMid.pos < sMid.curEnd by omega, hmd0]
    unfold popTailStepBound; rw [ite_eq_left herr_ne]
    have hbSlow : BlockAt p (o + 1) (spqrPopSlow (o + 1)) := ite_else_block hb
    let MidS (c1 : RAMCfg numRegs) : Prop := Pre c1 ∧ c1.data.regs t3 = hp + 104
    have hPreDet : DetB (spec := spec) w M p (o + 1) 2 Pre (execs spqrPopSlowPre)
        (fun _ c1 => MidS c1) 2 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p) spqrPopSlowPre (o + 1) hbSlow.left).mono'
        (fun c ⟨hc, _⟩ => by
          have he := spqrErrInv_of_err hinv herr_ne hc
          det_simp [spqrPopSlowPre, he.reg_hp]; and_intros <;> fits_close)
        (fun c _ ⟨hc, hbs⟩ _ => by
          have he := spqrErrInv_of_err hinv herr_ne hc
          exact ⟨⟨spqrCoreOrErr_regOnly hc (by rfl), fun h => smBufSync_avoid (hbs h) (by rfl)⟩,
            by det_simp [spqrPopSlowPre, he.reg_hp]⟩) le_rfl
    have hSI : ∃ g, DetB (spec := spec) w M p (o + 3) 51 MidS g (fun _ c' => PostOut c') 2 :=
      iteF2 (Pre := MidS) (Post := PostOut) (L := 51) (tB := 2) hbSlow.right
        ⟨_, (det_nil (spec := spec) (w := w) (M := M) (p := p) (o + 4) MidS).mono' (fun _ h => h)
          (fun _ _ h _ => by dsimp only [PostOut]; rw [hdone]; exact h.1) le_rfl⟩
        (fun c1 _ ⟨⟨hc1, _⟩, ht3⟩ => by
          have he := spqrErrInv_of_err hinv herr_ne hc1
          simp [condHolds, ht3, he.reg_end])
        (hle := rfl) (hL := by simp) (ht := le_rfl)
    exact iteF2 (Pre := Pre) (Post := PostOut) (L := 55) (tB := 6) hb
      (seqDet (n := 53) hPreDet hSI (hn := rfl) (ht := le_rfl))
      (fun c _ ⟨hc, _⟩ => by
        have he := spqrErrInv_of_err hinv herr_ne hc
        simp [condHolds, he.reg_pos, he.reg_depth]) (hle := by simp) (hL := by simp) (ht := by omega)
  · have herr : sMid.err = 0 := Classical.not_not.mp herr_ne
    have hce := spqrMInv_curEnd_le hinv
    unfold popTailStepBound; rw [ite_eq_right herr_ne]
    by_cases hlt : sMid.pos < sMid.curEnd
    · rw [ite_eq_left hlt]
      have hdone : spqrPopAll bs bs.length 4 sMid = sMid := by simp [spqrPopAll, hlt]
      exact iteT1 (Pre := Pre) (Post := PostOut) hb ⟨_, (det_nil (o + 55) Pre).mono' (fun _ h => h)
        (fun _ _ h _ => by dsimp only [PostOut]; rw [hdone]; exact h) le_rfl⟩
        (fun c _ ⟨hc, _⟩ => by
          unfold SpqrCoreOrErr at hc; rw [ite_eq_left herr] at hc
          simp [condHolds, hc.reg_pos, hc.reg_depth, hlt]) (ht := by omega)
    · rw [ite_eq_right hlt]
      have hbSlow : BlockAt p (o + 1) (spqrPopSlow (o + 1)) := ite_else_block hb
      have hbSlowIte : BlockAt p (o + 3)
          (iteCode (.lt t3 rEnd) ([]) (spqrPopActive (o + 5)) (o + 3)) := hbSlow.right
      let Pre0 (c : RAMCfg numRegs) : Prop :=
        SpqrCoreInv w fp hp x bs.length q0 m0 sMid c.queries c.data.regs c.data.mem ∧
        (sMid.pos < bs.length → SmBufSync w x m0 sMid.pos c)
      let MidS (c1 : RAMCfg numRegs) : Prop := Pre0 c1 ∧ c1.data.regs t3 = hp + 104
      have hPreDet : DetB (spec := spec) w M p (o + 1) 2 Pre0 (execs spqrPopSlowPre)
          (fun _ c1 => MidS c1) 2 :=
        (det_straight (spec := spec) (w := w) (M := M) (p := p) spqrPopSlowPre (o + 1) hbSlow.left).mono'
          (fun c ⟨hc, _⟩ => by det_simp [spqrPopSlowPre, hc.reg_hp]; and_intros <;> fits_close)
          (fun c _ ⟨hc, hbs⟩ _ =>
            ⟨⟨spqrCore_regOnly hc (by rfl), fun h => smBufSync_avoid (hbs h) (by rfl)⟩,
             by det_simp [spqrPopSlowPre, hc.reg_hp]⟩) le_rfl
      have wrapSlow : ∀ {tS : Nat},
          (∃ gS, DetB (spec := spec) w M p (o + 3) 51 MidS gS (fun _ c' => PostOut c') tS) →
          ∃ g, DetB (spec := spec) w M p o 55 Pre g (fun _ c' => PostOut c') (tS + 4) := fun hS =>
        iteF2 hb (seqDet (n := 53) hPreDet hS (hn := rfl) (ht := le_rfl))
          (fun c _ ⟨hc, _⟩ => by
            unfold SpqrCoreOrErr at hc; rw [ite_eq_left herr] at hc
            simp [condHolds, hc.reg_pos, hc.reg_depth, hlt])
          (fun c _ ⟨hc, hbs⟩ => by unfold SpqrCoreOrErr at hc; rw [ite_eq_left herr] at hc; exact ⟨hc, hbs⟩)
          (ht := by omega)
      by_cases hmd0 : sMid.msgDepth = 0
      · rw [ite_eq_left hmd0]
        have hdone : spqrPopAll bs bs.length 4 sMid = sMid := by simp [spqrPopAll, hlt, hmd0]
        exact wrapSlow (iteF2 hbSlowIte ⟨_, (det_nil (o + 4) MidS).mono' (fun _ h => h)
          (fun _ _ ⟨⟨hc1, hbs⟩, _⟩ _ => by
            dsimp only [PostOut]; rw [hdone]; exact ⟨spqrCoreOrErr_of_core hc1, hbs⟩) le_rfl⟩
          (fun c1 _ ⟨⟨hc1, _⟩, ht3⟩ => by simp [condHolds, ht3, hc1.reg_end, hmd0])
          (hle := rfl) (hL := by simp) (ht := by omega))
      · rw [ite_eq_right hmd0]
        have hmd_pos : 0 < sMid.msgDepth := by omega
        have hbAct : BlockAt p (o + 5) (spqrPopActive (o + 5)) := ite_then_block hbSlowIte
        have hbGIte : BlockAt p (o + 10)
            (iteCode (.lt t2 t1) spqrFailCode (popLvl1 (o + 26)) (o + 10)) := hbAct.right
        have hencMT_le := encMT_le_bound (hp + 400 + 3 * bs.length) hinv
        obtain ⟨vi, hvi, hsh_vi, _⟩ := hinv.shift_ok
        let gval := ((254 - encCtx (hp + 400 + 3 * bs.length) sMid) ||| sMid.shift) |||
            encMT (hp + 400 + 3 * bs.length) sMid
        let MidG (c2 : RAMCfg numRegs) : Prop :=
          Pre0 c2 ∧ c2.data.regs t1 = 1 ∧ c2.data.regs t2 = gval ∧ c2.data.regs t3 = hp + 104
        have hGPre : DetB (spec := spec) w M p (o + 5) 5 MidS (execs spqrPopGuardPre)
            (fun _ c2 => MidG c2) 5 :=
          (det_straight (spec := spec) (w := w) (M := M) (p := p) spqrPopGuardPre (o + 5) hbAct.left).mono'
            (fun c1 ⟨⟨hc1, _⟩, _⟩ => by
              have hsub : 254 - encCtx (hp + 400 + 3 * bs.length) sMid < 2 ^ w := fits_64 hw (by omega)
              have hsh_lt : sMid.shift < 2 ^ w := fits_64 hw (by omega)
              have hmt_lt : encMT (hp + 400 + 3 * bs.length) sMid < 2 ^ w := fits_mono hfit (by omega)
              det_simp [spqrPopGuardPre, hc1.reg_acc, hc1.reg_shift, hc1.reg_mode]
              exact ⟨fits_64 hw (by decide), fits_64 hw (by decide), hsub,
                Nat.or_lt_two_pow hsub hsh_lt, Nat.or_lt_two_pow (Nat.or_lt_two_pow hsub hsh_lt) hmt_lt⟩)
            (fun c1 _ ⟨⟨hc1, hbs⟩, ht3⟩ _ =>
              ⟨⟨spqrCore_regOnly hc1 (by rfl), fun h => smBufSync_avoid (hbs h) (by rfl)⟩,
               by det_simp [spqrPopGuardPre],
               by det_simp [spqrPopGuardPre, hc1.reg_acc, hc1.reg_shift, hc1.reg_mode, gval],
               (execs_avoidReg t3 spqrPopGuardPre c1 (by rfl)).trans ht3⟩) le_rfl
        have hgval_iff : gval < 1 ↔ (sMid.shift = 0 ∧ sMid.mode = 0 ∧ sMid.grpDepth = 0) := by
          have hd_le := hinv.depth_le
          have hsub0 : 254 - encCtx (hp + 400 + 3 * bs.length) sMid = 0 ↔ sMid.grpDepth = 0 := by
            unfold encCtx; by_cases hgd : sMid.grpDepth = 0
            · rw [ite_eq_left hgd]; constructor <;> intro <;> omega
            · rw [ite_eq_right hgd]; constructor <;> intro <;> omega
          have hmt0 := encMT_eq_zero_iff (auxBase := hp + 400 + 3 * bs.length) hinv.mt_ok.1
          rw [show (gval < 1) ↔ gval = 0 by omega]; dsimp only [gval]
          rw [Nat.or_eq_zero_iff, Nat.or_eq_zero_iff, hsub0, hmt0]; tauto
        have wrapAct : ∀ {tG : Nat},
            (∃ gG, DetB (spec := spec) w M p (o + 10) 44 MidG gG (fun _ c' => PostOut c') tG) →
            ∃ g, DetB (spec := spec) w M p o 55 Pre g (fun _ c' => PostOut c') (tG + 10) := fun hG =>
          wrapSlow (iteT1 hbSlowIte (seqDet (n := 49) hGPre hG (hn := rfl) (ht := le_rfl))
            (fun c1 _ ⟨⟨hc1, _⟩, ht3⟩ => by simp [condHolds, ht3, hc1.reg_end]; omega)
            (hL := by simp) (ht := by omega))
        by_cases hok : sMid.shift = 0 ∧ sMid.mode = 0 ∧ sMid.grpDepth = 0
        · rw [ite_eq_right (not_not.mpr hok)]
          obtain ⟨gL1, hL1⟩ := popLvl1_det (spec := spec) (w := w) (M := M) (p := p) (o + 26) (ite_then_block hbGIte) fp hp x bs.length q0 m0
            bs sMid hfit hinv herr hlt hmd_pos hok.1 hok.2.1 hok.2.2
          have hL1' := hL1.mono' (Pre' := MidG) (Q' := fun _ c' => PostOut c')
            (fun _ ⟨⟨hc2, hbs⟩, ht1, _, ht3⟩ => ⟨hc2, ht1, ht3, hbs⟩)
            (fun _ _ _ ⟨hc', _, _, hbs'⟩ => ⟨spqrCoreOrErr_of_core hc', hbs'⟩) le_rfl
          have hRes := wrapAct (iteT1 (Post := PostOut) hbGIte ⟨_, hL1'⟩
            (fun c2 _ ⟨_, ht1, ht2, _⟩ => by simp [condHolds, ht2, ht1, hgval_iff.mpr hok])
            (hL := by simp) (ht := le_rfl))
          obtain ⟨g, hg⟩ := hRes
          exact ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩
        · rw [ite_eq_left hok]
          have hpop_fail : spqrPopAll bs bs.length 4 sMid = spqrMFail bs.length sMid := by
            simp only [spqrPopAll, hlt, not_false_eq_true, hmd_pos, and_self, ↓reduceIte]
            rw [show spqrMStep bs bs.length sMid = spqrMFail bs.length sMid by
              unfold spqrMStep; rw [ite_eq_right hlt, ite_eq_right hok]]
            simp [spqrMFail]
          have hFail := (spqrFailCode_det (spec := spec) (w := w) (M := M) (p := p)
            (o + 11) (ite_else_block hbGIte) fp hp x bs.length q0 m0 sMid hw hfit
            (le_trans hinv.pos_le hce)).mono' (Pre' := MidG) (Q' := fun _ c' => PostOut c')
            (fun _ h => h.1.1)
            (fun _ _ _ ⟨hce', _⟩ => by
              dsimp only [PostOut]; rw [hpop_fail]; exact ⟨hce', fun h => by simp [spqrMFail] at h⟩) le_rfl
          exact wrapAct (iteF2 (Post := PostOut) hbGIte ⟨_, hFail⟩
            (fun c2 _ ⟨_, ht1, ht2, _⟩ => by
              simp [condHolds, ht2, ht1]; exact fun h => hok (hgval_iff.mp (by omega)))
            (hL := by simp) (ht := by omega))

/-! ## 5. Key dispatch (`fusePosChk_det`, `skipFixedArm_det`, `schemaDispBody_det`,
`groupDispBody_det`, `keyDisp_det`, and `keyDisp_err_zero_det`) -/

/-- Unified postcondition of `keyDisp` (and its sub-arms) from post-key state `s1` (`s1.pos = p1`). -/
@[expose] def KeyDispPost (w fp hp x q0 : Nat) (m0 : Nat → Nat) (bs : Bytes)
    (s1 : SpqrMState) (c' : RAMCfg numRegs) : Prop :=
  if s1.err = 0 ∧ s1.mode ≠ 0 ∧ s1.pos < s1.curEnd ∧ (bs.getD s1.pos 0#8).toNat < 128 then
    SpqrCoreInv w fp hp x bs.length q0 m0 { s1 with pos := s1.pos + 1 }
      c'.queries c'.data.regs c'.data.mem ∧
    c'.data.regs regFp ≤ hp + 256 + 3 * s1.pos ∧
    c'.data.mem hp ≤ 1 + s1.pos ∧
    c'.data.regs t1 = (bs.getD s1.pos 0#8).toNat ∧
    c'.data.regs t2 = 128 ∧
    (s1.pos + 1 < bs.length → SmBufSync w x m0 (s1.pos + 1) c')
  else
    let sMid := if s1.err = 0 ∧ s1.mode ≠ 0 ∧ s1.pos < s1.curEnd then
                  spqrMStep bs bs.length s1
                else s1
    SpqrCoreOrErr w fp hp x bs.length q0 m0 sMid c'.queries c'.data.regs c'.data.mem ∧
    c'.data.regs t2 = 0 ∧
    (sMid.pos < bs.length → SmBufSync w x m0 sMid.pos c')

/-- Exact step bound of `keyDisp` on `(key, s)` (`s.err = 0, s.mode = 0, s.pos < s.curEnd`). -/
@[expose] def keyDispStepBound (w : Nat) (bs : Bytes) (key : Nat) (s : SpqrMState) : Nat :=
  let p1 := s.pos + 1
  let s1 := spqrFinishKey bs.length p1 key s
  let wt := key &&& 7
  let rb := if 9 < w - (9 * p1) % w then 10 else 20
  let b2 := (bs.getD p1 0#8).toNat
  if s1.err ≠ 0 then 54
  else if s.grpDepth = 0 then
    let lk := if key < 126 then 0 else 12
    if s1.mode ≠ 0 then
      if ¬ (p1 < s.curEnd) then 11 + lk
      else if b2 < 128 then 11 + lk + rb
      else 18 + lk + rb
    else if wt = 3 then 20 + lk
    else if wt = 5 then 37 + lk
    else 38 + lk
  else
    if wt = 4 then 12
    else if wt = 3 then 27
    else if s1.mode ≠ 0 then
      if ¬ (p1 < s.curEnd) then 34
      else if b2 < 128 then 34 + rb
      else 41 + rb
    else if wt = 5 then 57
    else 58

private theorem keyDispPost_of_fail {w fp hp x q0 : Nat} {m0 : Nat → Nat} {bs : Bytes}
    {s0 : SpqrMState} {c' : RAMCfg numRegs}
    (hce : SpqrCoreOrErr w fp hp x bs.length q0 m0 (spqrMFail bs.length s0)
      c'.queries c'.data.regs c'.data.mem)
    (ht2 : c'.data.regs t2 = 0) :
    KeyDispPost w fp hp x q0 m0 bs (spqrMFail bs.length s0) c' := by
  unfold KeyDispPost; simp only [spqrMFail, Nat.one_ne_zero, false_and, ↓reduceIte]
  exact ⟨hce, ht2, fun h => by omega⟩

private theorem keyDispPost_of_modeZero {w fp hp x q0 : Nat} {m0 : Nat → Nat} {bs : Bytes}
    {s1 : SpqrMState} {c' : RAMCfg numRegs} (hm0 : s1.mode = 0)
    (hc : SpqrCoreInv w fp hp x bs.length q0 m0 s1 c'.queries c'.data.regs c'.data.mem)
    (ht2 : c'.data.regs t2 = 0) (hbs : s1.pos < bs.length → SmBufSync w x m0 s1.pos c') :
    KeyDispPost w fp hp x q0 m0 bs s1 c' := by
  unfold KeyDispPost; simp only [hm0, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte]
  exact ⟨spqrCoreOrErr_of_core hc, ht2, hbs⟩

private theorem tag_shl3_or4 (g : Nat) : ((g <<< 3) ||| 4) = 8 * g + 4 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  rcases i with _ | _ | _ | k
  · simp [Nat.testBit_zero]; omega
  · simp [Nat.testBit_succ, Nat.testBit_zero, show (8 * g + 4) / 2 = 4 * g + 2 by omega]; omega
  · simp [Nat.testBit_succ, Nat.testBit_zero,
      show (8 * g + 4) / 2 = 4 * g + 2 by omega, show (4 * g + 2) / 2 = 2 * g + 1 by omega]
  · simp [Nat.testBit_succ, show (8 * g + 4) / 2 = 4 * g + 2 by omega,
      show (4 * g + 2) / 2 = 2 * g + 1 by omega, show (2 * g + 1) / 2 = g by omega]

private theorem startGrp_key_add1 {key : Nat} (hwt : key &&& 7 = 3) :
    key + 1 = (((key >>> 3) <<< 3) ||| 4) := by
  have hm : key % 8 = 3 := by have h := and_two_pow_sub_one key 3; simp at h; omega
  rw [tag_shl3_or4, Nat.shiftRight_eq_div_pow]; have := Nat.div_add_mod key 8; omega

private theorem endGrp_key_iff {key g : Nat} (hg1 : 1 ≤ g) (hg29 : g < 2 ^ 29) :
    key = ((g <<< 3) ||| 4) ↔ (8 ≤ key ∧ key >>> 32 = 0 ∧ (key &&& 7) = 4 ∧ key >>> 3 = g) := by
  rw [tag_shl3_or4, show key &&& 7 = key % 8 by simpa using and_two_pow_sub_one key 3,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  constructor
  · intro hk; subst hk; omega
  · rintro ⟨_, _, hm, hd⟩; have := Nat.div_add_mod key 8; omega

private theorem unkLookupCode_det (o : Nat) (hb : BlockAt p o unkLookupCode)
    (fp hp x topEnd q0 key : Nat) (m0 : Nat → Nat) (s0 : SpqrMState)
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * topEnd + 3200)) (hm0 : s0.mode = 0) :
    DetB (spec := spec) w M p o 7
      (fun c =>
        SpqrCoreInv w fp hp x topEnd q0 m0 s0 c.queries c.data.regs c.data.mem ∧
        c.data.regs t1 = key ∧ (s0.pos < topEnd → SmBufSync w x m0 s0.pos c))
      (execs unkLookupCode)
      (fun _ c' =>
        SpqrCoreInv w fp hp x topEnd q0 m0 s0
          c'.queries (Function.update c'.data.regs rMode 0) c'.data.mem ∧
        c'.data.regs rMode = unkWtEntry (key &&& 7) ∧ c'.data.regs t1 = key ∧
        (s0.pos < topEnd → SmBufSync w x m0 s0.pos c'))
      7 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) unkLookupCode o hb).mono'
    (fun c ⟨hc, ht1, _⟩ => by
      have hwt_lt : (key &&& 7) < 8 := key_and_7_lt
      det_simp [unkLookupCode, hc.reg_hp, ht1, hc.tbl_rel.unk_cached]
      and_intros <;> fits_close)
    (fun c _ ⟨hc, ht1, hbs⟩ _ =>
      ⟨spqrCore_to_upd0 hc hm0 (execs_queries unkLookupCode c) (execs_noStore unkLookupCode c (by rfl))
         (execs_avoidRegs _ unkLookupCode c (by rfl)),
       by det_simp [unkLookupCode, hc.reg_hp, ht1, hc.tbl_rel.unk_cached,
            hc.tbl_rel.unk_cells (key &&& 7) key_and_7_lt],
       (execs_avoidReg t1 unkLookupCode c (by rfl)).trans ht1,
       fun h => smBufSync_avoid (hbs h) (by rfl)⟩) le_rfl

/-- `fusePosChk` (38 instrs): inline 2nd-byte lookahead when entering value mode `s1.mode ≠ 0`. -/
private theorem fusePosChk_det (o : Nat) (hb : BlockAt p o (fusePosChk o))
    {hb0 : Nat} (fp hp x q0 : Nat) (m0 : Nat → Nat) (bs : Bytes) (s1 : SpqrMState)
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hfit : Fits w (hp + 9 * bs.length + 3200))
    (herr : s1.err = 0) (hm : s1.mode ≠ 0) (hsh : s1.shift = 0) (hacc : s1.acc = 0)
    (hce : s1.curEnd ≤ bs.length) :
    let rb := if 9 < w - (9 * s1.pos) % w then 10 else 20
    let b2 := (bs.getD s1.pos 0#8).toNat
    ∃ g, DetB (spec := spec) w M p o 38
      (fun c =>
        SpqrCoreInv w fp hp x bs.length q0 m0 s1 c.queries c.data.regs c.data.mem ∧
        (s1.pos < bs.length → SmBufSync w x m0 s1.pos c))
      g
      (fun _ c' => KeyDispPost w fp hp x q0 m0 bs s1 c')
      (if ¬ (s1.pos < s1.curEnd) then 3
       else if b2 < 128 then 3 + rb
       else 10 + rb) := by
  dsimp only
  let Pre (c : RAMCfg numRegs) : Prop :=
    SpqrCoreInv w fp hp x bs.length q0 m0 s1 c.queries c.data.regs c.data.mem ∧
    (s1.pos < bs.length → SmBufSync w x m0 s1.pos c)
  by_cases hlt : s1.pos < s1.curEnd
  · rw [ite_eq_right (not_not.mpr hlt)]
    have hpos_lt : s1.pos < bs.length := lt_of_lt_of_le hlt hce
    have hbInner : BlockAt p (o + 3) (fuseRead2Inner (o + 3)) := ite_then_block hb
    have hbCont : BlockAt p (o + 30) (iteCode (.lt t1 t2) contFirstCode ([]) (o + 30)) := hbInner.right
    set b2 := (bs.getD s1.pos 0#8).toNat
    have hb2_lt256 : b2 < 256 := (bs.getD s1.pos 0#8).isLt
    obtain ⟨gRB, hRB0⟩ := readByte_det (spec := spec) (w := w) (M := M) (p := p) (o + 3)
      hbInner.left.left hw hBlob hpos_lt (fits_mono hfit (by omega))
    let MidRB (c1 : RAMCfg numRegs) : Prop :=
      SpqrCoreInv w fp hp x bs.length q0 m0 { s1 with pos := s1.pos + 1 }
        c1.queries c1.data.regs c1.data.mem ∧
      c1.data.regs regFp ≤ hp + 256 + 3 * s1.pos ∧ c1.data.mem hp ≤ 1 + s1.pos ∧
      c1.data.regs t1 = b2 ∧ SmBufSync w x m0 (s1.pos + 1) c1
    have hRB : DetB (spec := spec) w M p (o + 3) 26 Pre gRB (fun _ c1 => MidRB c1)
        (if 9 < w - (9 * s1.pos) % w then 10 else 20) :=
      hRB0.mono'
        (fun c ⟨hc, hbs⟩ => ⟨hc.reg_w, hc.reg_mask, hc.reg_pos, hbs hpos_lt, hc.mem_low⟩)
        (fun c _ ⟨hc, _⟩ ⟨hq, hmem, hP, ht1, hk, hbs'⟩ =>
          ⟨spqrCore_of_advPos hc hq hmem hP (by omega) hk,
           by rw [hk.2.1]; exact hc.hp_dyn_hi, by rw [hmem]; exact hc.v1_rel.gen_pos.2, ht1, hbs'⟩) le_rfl
    let Mid128 (c2 : RAMCfg numRegs) : Prop := MidRB c2 ∧ c2.data.regs t2 = 128
    have hC128 : DetB (spec := spec) w M p (o + 29) 1 MidRB (execs c128_t2) (fun _ c2 => Mid128 c2) 1 :=
      det_const_t hbInner.left.right (fits_64 hw (by decide)) fun c1 ⟨hc1, hfp, hgen, ht1, hbs1⟩ =>
        ⟨⟨spqrCore_regOnly hc1 (by rfl), by det_simp [hfp], hgen, by det_simp [ht1],
          smBufSync_avoid hbs1 (by rfl)⟩, by det_simp []⟩
    have hPre128 := det_seq hRB hC128 (fun _ _ _ h => h)
    have wrapIn : ∀ {tC : Nat},
        (∃ gC, DetB (spec := spec) w M p (o + 30) 8 Mid128 gC
          (fun _ c' => KeyDispPost w fp hp x q0 m0 bs s1 c') tC) →
        ∃ g, DetB (spec := spec) w M p o 38 Pre g
          (fun _ c' => KeyDispPost w fp hp x q0 m0 bs s1 c')
          (tC + 2 + (if 9 < w - (9 * s1.pos) % w then 10 else 20)) := fun hC =>
      iteT1 hb (seqDet (n := 35) (det_mono_len (n2 := 27) hPre128 rfl (fun _ h => h) (fun _ _ _ h => h.2) le_rfl)
        hC (hn := rfl) (ht := le_rfl))
        (fun c _ ⟨hc, _⟩ => by simp [condHolds, hc.reg_pos, hc.reg_depth, hlt]) (ht := by omega)
    by_cases hb2_lt : b2 < 128
    · rw [ite_eq_left hb2_lt]
      have hEmp := (det_nil (spec := spec) (w := w) (M := M) (p := p) (o + 38) Mid128).mono'
        (Q' := fun _ c' => KeyDispPost w fp hp x q0 m0 bs s1 c')
        (fun _ h => h)
        (fun _ _ ⟨⟨hc2, hfp, hgen, ht1, hbs2⟩, ht2⟩ _ => by
          unfold KeyDispPost; rw [ite_eq_left ⟨herr, hm, hlt, hb2_lt⟩]
          exact ⟨hc2, hfp, hgen, ht1, ht2, fun _ => hbs2⟩) le_rfl
      have hRes := wrapIn (iteT1 hbCont ⟨_, hEmp⟩
        (fun c2 _ ⟨⟨_, _, _, ht1, _⟩, ht2⟩ => by simp [condHolds, ht1, ht2, hb2_lt]) (ht := le_rfl))
      obtain ⟨g, hg⟩ := hRes; exact ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩
    · rw [ite_eq_right hb2_lt]
      have hstep_eq : spqrMStep bs bs.length s1 =
          { s1 with pos := s1.pos + 1, acc := b2 - 128, shift := 7 } := by
        unfold spqrMStep; rw [ite_eq_left hlt]; dsimp only
        rw [ite_eq_right hb2_lt, ite_eq_right (show s1.shift ≠ 63 by omega), hacc, hsh,
          ← sub_128_eq_and_127 (by omega) hb2_lt256]; simp
      have hCF : DetB (spec := spec) w M p (o + 31) 6 Mid128 (execs contFirstCode)
          (fun _ c' => KeyDispPost w fp hp x q0 m0 bs s1 c') 6 :=
        (det_straight (spec := spec) (w := w) (M := M) (p := p) contFirstCode (o + 31)
          (ite_else_block hbCont)).mono'
          (fun c2 ⟨⟨hc2, _, _, ht1, _⟩, ht2⟩ => by
            det_simp [contFirstCode, hc2.reg_hp, ht1, ht2]
            exact ⟨fits_64 hw (by omega), fits_64 hw (by decide), fits_mono hfit (by omega),
              fits_64 hw (by decide), fits_64 hw (by decide)⟩)
          (fun c2 _ ⟨⟨hc2, _, _, ht1, hbs2⟩, ht2⟩ _ => by
            unfold KeyDispPost
            rw [ite_eq_right (fun h => hb2_lt h.2.2.2)]; dsimp only
            rw [ite_eq_left ⟨herr, hm, hlt⟩, hstep_eq]
            exact ⟨spqrCoreOrErr_of_core (spqrCore_upd_acc_shift hc2 (by rfl)
              (by det_simp [contFirstCode, hc2.reg_hp, ht1, ht2])
              (by det_simp [contFirstCode])),
              by det_simp [contFirstCode], fun _ => smBufSync_avoid hbs2 (by rfl)⟩) le_rfl
      have hRes := wrapIn (iteF2 hbCont ⟨_, hCF⟩
        (fun c2 _ ⟨⟨_, _, _, ht1, _⟩, ht2⟩ => by simp [condHolds, ht1, ht2, hb2_lt]) (ht := le_rfl))
      obtain ⟨g, hg⟩ := hRes; exact ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩
  · rw [ite_eq_left hlt]
    have hC0 : DetB (spec := spec) w M p (o + 1) 1 Pre (execs c0_t2)
        (fun _ c' => KeyDispPost w fp hp x q0 m0 bs s1 c') 1 :=
      det_const_t (ite_else_block hb) (fits_64 hw (by decide)) fun c ⟨hc, hbs⟩ => by
        unfold KeyDispPost; rw [ite_eq_right (fun h => hlt h.2.2.1)]; dsimp only
        rw [ite_eq_right (fun h => hlt h.2.2)]
        exact ⟨spqrCoreOrErr_of_core (spqrCore_regOnly hc (by rfl)), by det_simp [],
          fun h => smBufSync_avoid (hbs h) (by rfl)⟩
    exact iteF2 hb ⟨_, hC0⟩ (fun c _ ⟨hc, _⟩ => by simp [condHolds, hc.reg_pos, hc.reg_depth, hlt])
      (ht := by omega)

/-- `skipFixedBy` (34 instrs): advances `rPos` by `k = t2 ∈ {4, 8}` and re-syncs `(rPtr, rBuf, rRem)`
when `k ≤ s0.curEnd - s0.pos`, or fails when `s0.curEnd - s0.pos < k`. -/
private theorem skipFixedBy_det (o : Nat) (hb : BlockAt p o (skipFixedBy o))
    {hb0 : Nat} (fp hp x q0 k rm : Nat) (m0 : Nat → Nat) (bs : Bytes) (s0 : SpqrMState)
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hfit : Fits w (hp + 9 * bs.length + 3200))
    (hm0 : s0.mode = 0) (hpos_le : s0.pos ≤ s0.curEnd) (hce : s0.curEnd ≤ bs.length)
    (hk8 : k ≤ 8) :
    let s1 := if s0.curEnd - s0.pos < k then spqrMFail bs.length s0
              else { s0 with pos := s0.pos + k }
    ∃ g, DetB (spec := spec) w M p o 34
      (fun c =>
        SpqrCoreInv w fp hp x bs.length q0 m0 s0
          c.queries (Function.update c.data.regs rMode 0) c.data.mem ∧
        c.data.regs rMode = rm ∧ c.data.regs t2 = k)
      g
      (fun _ c' => KeyDispPost w fp hp x q0 m0 bs s1 c')
      (if s0.curEnd - s0.pos < k then 16 else 20) := by
  dsimp only
  have hbIte : BlockAt p (o + 1) (iteCode (.lt t3 t2) skipFixedOk spqrFailCode (o + 1)) := hb.right
  let Pre (c : RAMCfg numRegs) : Prop :=
    SpqrCoreInv w fp hp x bs.length q0 m0 s0
      c.queries (Function.update c.data.regs rMode 0) c.data.mem ∧
    c.data.regs rMode = rm ∧ c.data.regs t2 = k
  let Mid (c1 : RAMCfg numRegs) : Prop := Pre c1 ∧ c1.data.regs t3 = s0.curEnd - s0.pos
  have hSub : DetB (spec := spec) w M p o 1 Pre (execs subPosPre) (fun _ c1 => Mid c1) 1 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) subPosPre o hb.left).mono'
      (fun c ⟨hc, _, _⟩ => by
        have hD : c.data.regs rDepth = s0.curEnd := by simpa +decide [Function.update_apply] using hc.reg_depth
        have hP : c.data.regs rPos = s0.pos := by simpa +decide [Function.update_apply] using hc.reg_pos
        det_simp [subPosPre, hD, hP]; fits_close)
      (fun c _ ⟨hc, hrm, ht2⟩ _ => by
        have hD : c.data.regs rDepth = s0.curEnd := by simpa +decide [Function.update_apply] using hc.reg_depth
        have hP : c.data.regs rPos = s0.pos := by simpa +decide [Function.update_apply] using hc.reg_pos
        exact ⟨⟨spqrCore_upd0_regOnly hc (by rfl) (by rfl), by det_simp [subPosPre, hrm],
          by det_simp [subPosPre, ht2]⟩, by det_simp [subPosPre, hD, hP]⟩) le_rfl
  by_cases hlt : s0.curEnd - s0.pos < k
  · rw [ite_eq_left hlt, ite_eq_left hlt]
    have hFail : DetB (spec := spec) w M p (o + 20) 14 Mid (execs spqrFailCode)
        (fun _ c' => KeyDispPost w fp hp x q0 m0 bs (spqrMFail bs.length s0) c') 14 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p) spqrFailCode (o + 20)
        (ite_then_block hbIte)).mono'
        (fun c1 ⟨⟨hc1, _, _⟩, _⟩ => by
          have hH : c1.data.regs regHp = hp := by simpa +decide [Function.update_apply] using hc1.reg_hp
          det_simp [spqrFailCode, hH]; and_intros <;> fits_close)
        (fun c1 _ ⟨⟨hc1, _, _⟩, _⟩ _ => by
          obtain ⟨hce', _, _, _, ht2⟩ := spqrFailCode_upd_core hc1
            (fun u hu => (Function.update_of_ne hu _ _).symm) (le_trans hpos_le hce)
          exact keyDispPost_of_fail hce' ht2) le_rfl
    exact seqDet (n := 34) hSub (iteT1 (L := 33) hbIte ⟨_, hFail⟩ (fun c1 _ ⟨⟨_, _, ht2⟩, ht3⟩ => by
      simp [condHolds, ht3, ht2, hlt]) (hL := rfl) (ht := le_rfl)) (hn := rfl) (ht := le_rfl)
  · rw [ite_eq_right hlt, ite_eq_right hlt]
    have hbOk : BlockAt p (o + 2) ([.bin .add rPos rPos t2] ++ (spqrSyncCode ++ clrModeT2)) :=
      ite_else_block hbIte
    let MidA (c2 : RAMCfg numRegs) : Prop :=
      SpqrCoreInv w fp hp x bs.length q0 m0 { s0 with pos := s0.pos + k }
        c2.queries (Function.update c2.data.regs rMode 0) c2.data.mem
    have hAdd : DetB (spec := spec) w M p (o + 2) 1 Mid (execs [.bin .add rPos rPos t2])
        (fun _ c2 => MidA c2) 1 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p) [.bin .add rPos rPos t2] (o + 2)
        hbOk.left).mono'
        (fun c1 ⟨⟨hc1, _, ht2⟩, _⟩ => by
          have hP : c1.data.regs rPos = s0.pos := by simpa +decide [Function.update_apply] using hc1.reg_pos
          det_simp [hP, ht2]; fits_close)
        (fun c1 _ ⟨⟨hc, _, ht2⟩, _⟩ _ => by
          have hP : c1.data.regs rPos = s0.pos := by simpa +decide [Function.update_apply] using hc.reg_pos
          exact spqrCore_sameMem hc (execs_queries _ c1) rfl
            (by det_simp []) (by det_simp []) (by det_simp []) (by det_simp [])
            (by det_simp []; simpa +decide [Function.update_apply] using hc.reg_end)
            (by det_simp [hP, ht2])
            (by det_simp []; simpa +decide [Function.update_apply] using hc.reg_depth)
            (by det_simp [encMT, hm0])
            (by det_simp []; simpa +decide [Function.update_apply, encCtx] using hc.reg_acc)
            (by det_simp []; simpa +decide [Function.update_apply] using hc.reg_shift) (hPosLe := by dsimp only; omega)) le_rfl
    let MidS (c3 : RAMCfg numRegs) : Prop := MidA c3 ∧ SmBufSync w x m0 (s0.pos + k) c3
    have hSync : DetB (spec := spec) w M p (o + 3) 14 MidA (execs spqrSyncCode)
        (fun _ c3 => MidS c3) 14 :=
      (spqrSyncCode_det (o + 3) hbOk.right.left hp x (s0.pos + k) m0 hw hBlob hfit (by omega)).mono'
        (fun c2 hc2 => ⟨by simpa +decide [Function.update_apply] using hc2.reg_hp,
          by simpa +decide [Function.update_apply] using hc2.reg_w,
          by simpa +decide [Function.update_apply] using hc2.reg_mask,
          by simpa +decide [Function.update_apply] using hc2.reg_pos, hc2.x1_slot, hc2.mem_low⟩)
        (fun c2 _ hc ⟨hq, hmem, hP, hk, hbs'⟩ =>
          ⟨spqrCore_sameMem hc hq hmem
             (by simp +decide [hk.1]) (by simp +decide [hk.2.1])
             (by simp +decide [hk.2.2.1]) (by simp +decide [hk.2.2.2.1])
             (by rw [Function.update_of_ne (by decide), hk.2.2.2.2.1]; simpa +decide [Function.update_apply] using hc.reg_end)
             (by rw [Function.update_of_ne (by decide)]; exact hP)
             (by rw [Function.update_of_ne (by decide), hk.2.2.2.2.2.1]; simpa +decide [Function.update_apply] using hc.reg_depth)
             (by simp [encMT, hm0])
             (by rw [Function.update_of_ne (by decide), hk.2.2.2.2.2.2.2.1]; simpa +decide [Function.update_apply] using hc.reg_acc)
             (by rw [Function.update_of_ne (by decide), hk.2.2.2.2.2.2.2.2]; simpa +decide [Function.update_apply] using hc.reg_shift),
           hbs'⟩) le_rfl
    have hClr : DetB (spec := spec) w M p (o + 17) 2 MidS (execs clrModeT2)
        (fun _ c' => KeyDispPost w fp hp x q0 m0 bs { s0 with pos := s0.pos + k } c') 2 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p) clrModeT2 (o + 17) hbOk.right.right).mono'
        (fun _ _ => by det_simp [clrModeT2]; and_intros <;> fits_close)
        (fun c3 _ ⟨hc, hbs3⟩ _ =>
          keyDispPost_of_modeZero hm0
            (spqrCore_sameMem hc (execs_queries clrModeT2 c3) (execs_noStore clrModeT2 c3 (by rfl))
              (by det_simp [clrModeT2]) (by det_simp [clrModeT2])
              (by det_simp [clrModeT2]) (by det_simp [clrModeT2])
              (by det_simp [clrModeT2]; simpa +decide [Function.update_apply] using hc.reg_end)
              (by det_simp [clrModeT2]; simpa +decide [Function.update_apply] using hc.reg_pos)
              (by det_simp [clrModeT2]; simpa +decide [Function.update_apply] using hc.reg_depth)
              (by det_simp [clrModeT2, encMT, hm0])
              (by det_simp [clrModeT2]; simpa +decide [Function.update_apply] using hc.reg_acc)
              (by det_simp [clrModeT2]; simpa +decide [Function.update_apply] using hc.reg_shift))
            (by det_simp [clrModeT2]) (fun _ => smBufSync_avoid hbs3 (by rfl))) le_rfl
    have hOkSeq := det_seq (det_seq hAdd hSync (fun _ _ _ h => h)) hClr (fun _ _ _ h => h.2)
    exact seqDet (n := 34) hSub (iteF2 (L := 33) hbIte ⟨_, det_mono_len (n2 := 17) hOkSeq (by omega)
      (fun _ h => h) (fun _ _ _ h => h.2) le_rfl⟩
      (fun c1 _ ⟨⟨_, _, ht2⟩, ht3⟩ => by simp [condHolds, ht3, ht2, hlt]) (hL := rfl) (ht := le_rfl))
      (hn := rfl) (ht := le_rfl)

/-- `skipFixedArm` (39 instrs): selects `k = 4` (`rMode = 2`) or `k = 8` (`rMode = 3`) and runs
`skipFixedBy`. -/
private theorem skipFixedArm_det (o : Nat) (hb : BlockAt p o (skipFixedArm o))
    {hb0 : Nat} (fp hp x q0 rm : Nat) (m0 : Nat → Nat) (bs : Bytes) (s0 : SpqrMState)
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hfit : Fits w (hp + 9 * bs.length + 3200))
    (hm0 : s0.mode = 0) (hpos_le : s0.pos ≤ s0.curEnd) (hce : s0.curEnd ≤ bs.length) :
    let k := if rm = 2 then 4 else 8
    let s1 := if s0.curEnd - s0.pos < k then spqrMFail bs.length s0
              else { s0 with pos := s0.pos + k }
    ∃ g, DetB (spec := spec) w M p o 39
      (fun c =>
        SpqrCoreInv w fp hp x bs.length q0 m0 s0
          c.queries (Function.update c.data.regs rMode 0) c.data.mem ∧
        c.data.regs rMode = rm)
      g
      (fun _ c' => KeyDispPost w fp hp x q0 m0 bs s1 c')
      (if s0.curEnd - s0.pos < k then (if rm = 2 then 19 else 20)
       else (if rm = 2 then 23 else 24)) := by
  dsimp only
  set k := if rm = 2 then 4 else 8
  have hk8 : k ≤ 8 := by dsimp only [k]; split_ifs <;> decide
  have hbCh : BlockAt p (o + 1) (iteCode (.eq rMode t3) c8_t2 c4_t2 (o + 1)) := hb.left.right
  let Pre (c : RAMCfg numRegs) : Prop :=
    SpqrCoreInv w fp hp x bs.length q0 m0 s0
      c.queries (Function.update c.data.regs rMode 0) c.data.mem ∧ c.data.regs rMode = rm
  let Mid2 (c1 : RAMCfg numRegs) : Prop := Pre c1 ∧ c1.data.regs t3 = 2
  let MidK (c2 : RAMCfg numRegs) : Prop := Pre c2 ∧ c2.data.regs t2 = k
  have hC2 : DetB (spec := spec) w M p o 1 Pre (execs c2_t3) (fun _ c1 => Mid2 c1) 1 :=
    det_const_t hb.left.left (fits_64 hw (by decide)) fun c ⟨hc, hm⟩ =>
      ⟨⟨spqrCore_upd0_regOnly hc (by rfl) (by rfl), by det_simp [hm]⟩, by det_simp []⟩
  obtain ⟨gBy, hBy⟩ := skipFixedBy_det (spec := spec) (w := w) (M := M) (p := p) (o + 5) hb.right
    fp hp x q0 k rm m0 bs s0 hw hBlob hfit hm0 hpos_le hce hk8
  have hBy' := hBy.mono' (Pre' := MidK) (fun _ ⟨⟨hc, hm⟩, ht2⟩ => ⟨hc, hm, ht2⟩)
    (fun _ _ _ h => h) le_rfl
  by_cases h2 : rm = 2
  · have hk4 : k = 4 := by simp [k, h2]
    have hC4 : DetB (spec := spec) w M p (o + 4) 1 Mid2 (execs c4_t2) (fun _ c2 => MidK c2) 1 :=
      det_const_t (ite_then_block hbCh) (fits_64 hw (by decide)) fun c1 ⟨⟨hc1, hm⟩, _⟩ =>
        ⟨⟨spqrCore_upd0_regOnly hc1 (by rfl) (by rfl), by det_simp [hm]⟩, by det_simp [hk4]⟩
    have hCh := iteT1 (Pre := Mid2) (L := 4) (tB := 2) hbCh ⟨_, hC4⟩
      (fun c1 _ ⟨⟨_, hm⟩, ht3⟩ => by simp [condHolds, hm, ht3, h2]) (ht := le_rfl)
    obtain ⟨g12, h12⟩ := seqDet (n := 5) (tB := 3) hC2 hCh (hn := rfl) (ht := le_rfl)
    obtain ⟨g, hg⟩ := seqDet (n := 39) h12 ⟨_, hBy'⟩ (hn := rfl) (ht := le_rfl)
    exact ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ h => h) (by simp [h2]; split_ifs <;> omega)⟩
  · have hk8_eq : k = 8 := by simp [k, h2]
    have hC8 : DetB (spec := spec) w M p (o + 2) 1 Mid2 (execs c8_t2) (fun _ c2 => MidK c2) 1 :=
      det_const_t (ite_else_block hbCh) (fits_64 hw (by decide)) fun c1 ⟨⟨hc1, hm⟩, _⟩ =>
        ⟨⟨spqrCore_upd0_regOnly hc1 (by rfl) (by rfl), by det_simp [hm]⟩, by det_simp [hk8_eq]⟩
    have hCh := iteF2 (Pre := Mid2) (L := 4) (tB := 3) hbCh ⟨_, hC8⟩
      (fun c1 _ ⟨⟨_, hm⟩, ht3⟩ => by simp [condHolds, hm, ht3, h2]) (ht := le_rfl)
    obtain ⟨g12, h12⟩ := seqDet (n := 5) (tB := 4) hC2 hCh (hn := rfl) (ht := le_rfl)
    obtain ⟨g, hg⟩ := seqDet (n := 39) h12 ⟨_, hBy'⟩ (hn := rfl) (ht := le_rfl)
    exact ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ h => h) (by simp [h2]; split_ifs <;> omega)⟩

/-- `keyStartGroup0` (9 instrs, 9 steps): enters `grpDepth = 1` from `grpDepth = 0`. -/
private theorem keyStartGroup0_det (o : Nat) (hb : BlockAt p o keyStartGroup0)
    (fp hp x q0 key : Nat) (m0 : Nat → Nat) (bs : Bytes) (s0 : SpqrMState)
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * bs.length + 3200))
    (hgd0 : s0.grpDepth = 0) (hms_len : s0.msgStk.length ≤ 4) (hm0 : s0.mode = 0) (hsh0 : s0.shift = 0)
    (hhi : key >>> 32 = 0) (hwt : key &&& 7 = 3) :
    let s1 := { s0 with grpDepth := s0.grpDepth + 1, grpStk := (key >>> 3) :: s0.grpStk }
    DetB (spec := spec) w M p o 9
      (fun c =>
        SpqrCoreInv w fp hp x bs.length q0 m0 s0
          c.queries (Function.update c.data.regs rMode 0) c.data.mem ∧
        c.data.regs rMode = 1 ∧ c.data.regs t1 = key ∧
        (s0.pos < bs.length → SmBufSync w x m0 s0.pos c))
      (execs keyStartGroup0)
      (fun _ c' => KeyDispPost w fp hp x q0 m0 bs s1 c')
      9 := by
  dsimp only
  have hk_lt32 : key < 2 ^ 32 := by rw [Nat.shiftRight_eq_div_pow] at hhi; omega
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) keyStartGroup0 o hb).mono'
    (fun c ⟨hc, hrm, ht1, _⟩ => by
      have hH : c.data.regs regHp = hp := by simpa +decide [Function.update_apply] using hc.reg_hp
      det_simp [keyStartGroup0, hH, hrm, ht1]; and_intros <;> fits_close)
    (fun c _ ⟨hc, hrm, ht1, hbs⟩ _ => by
      have hH : c.data.regs regHp = hp := by simpa +decide [Function.update_apply] using hc.reg_hp
      have hAcc : c.data.regs rAcc = encCtx (hp + 400 + 3 * bs.length) s0 := by
        simpa +decide [Function.update_apply] using hc.reg_acc
      have hSh : c.data.regs rShift = 0 := by
        have := hc.reg_shift; rw [Function.update_of_ne (by decide)] at this; omega
      have hmem : (execs keyStartGroup0 c).data.mem =
          Function.update (Function.update c.data.mem (hp + 113) (c.data.regs rAcc)) (hp + 153) (key + 1) := by
        det_simp [keyStartGroup0, hH, hrm, ht1]
      have hk := execs_avoidRegs [regHp, regFp, rW, rMask, rEnd, rPos, rDepth, rShift] keyStartGroup0 c (by rfl)
      have hag : ∀ a, ¬ (a = hp + 113 ∨ a = hp + 153) → (execs keyStartGroup0 c).data.mem a = c.data.mem a :=
        fun a ha => by rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      refine keyDispPost_of_modeZero hm0
        (spqrCore_updMem hc (fun a => a = hp + 113 ∨ a = hp + 153) hag
          (fun _ h => by omega) (fun _ h => by omega) (fun _ h => by omega)
          (execs_queries keyStartGroup0 c) ((hk regHp (by decide)).trans hH)
          (by rw [hk regFp (by decide)]; simpa +decide [Function.update_apply] using hc.hp_dyn_lo)
          (by rw [hk regFp (by decide)]; simpa +decide [Function.update_apply] using hc.hp_dyn_hi)
          (by rw [hk rW (by decide)]; simpa +decide [Function.update_apply] using hc.reg_w)
          (by rw [hk rMask (by decide)]; simpa +decide [Function.update_apply] using hc.reg_mask)
          (by rw [hk rEnd (by decide)]; simpa +decide [Function.update_apply] using hc.reg_end)
          (by rw [hk rPos (by decide)]; simpa +decide [Function.update_apply] using hc.reg_pos)
          (by rw [hk rDepth (by decide)]; simpa +decide [Function.update_apply] using hc.reg_depth)
          (by det_simp [keyStartGroup0, encMT, hm0, hSh])
          (by det_simp [keyStartGroup0, encCtx, hgd0])
          (by rw [hk rShift (by decide), hSh, hsh0])
          (fun k h1 h8 => (hag _ (by omega)).trans (hc.vn_slots k h1 h8))
          (fun k h10 h67 => (hag _ (by omega)).trans (hc.ch_slots k h10 h67))
          ((hag _ (by omega)).trans hc.acc_slot) ((hag _ (by omega)).trans hc.err_slot)
          (fun _ => by rw [hmem, Function.update_of_ne (by omega), Function.update_self, hAcc]; simp [encCtx, hgd0])
          ((hag _ (by omega)).trans hc.link_slot)
          (by dsimp only; rw [hmem]; exact MsgStkMem_upd (MsgStkMem_upd hc.msg_stk (Or.inr (by omega))) (Or.inr (by omega)))
          (fun j hj1 hj2 => by
            have hj : j = 1 := by dsimp only at hj2; omega
            subst hj; rw [hmem, Function.update_self, startGrp_key_add1 hwt]; simp [hgd0])
          (by rw [hk regFp (by decide)]
              have hv0 : SpqrV1MemRel c.data.mem hp (c.data.regs regFp) s0 := by
                simpa +decide [Function.update_apply] using hc.v1_rel
              exact SpqrV1MemRel_of_agree hv0
                (fun a ha => hag a (by rcases ha with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega))))
        (by det_simp [keyStartGroup0]) (fun h => smBufSync_avoid (hbs h) (by rfl))) le_rfl

/-- `keyTailOtherIte` / `groupOtherTailIte` (55 instrs). -/
private theorem keyTailOtherIte_det (o : Nat)
    (hb : BlockAt p o (iteCode (.eq rMode rShift) (skipFixedArm (o + 1)) spqrFailCode o))
    {hb0 : Nat} (fp hp x q0 rm : Nat) (m0 : Nat → Nat) (bs : Bytes) (s0 : SpqrMState)
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hfit : Fits w (hp + 9 * bs.length + 3200))
    (hm0 : s0.mode = 0) (hsh0 : s0.shift = 0)
    (hpos_le : s0.pos ≤ s0.curEnd) (hce : s0.curEnd ≤ bs.length)
    (hrm : rm = 0 ∨ rm = 2 ∨ rm = 3) :
    let s1 :=
      if rm = 0 then spqrMFail bs.length s0
      else let k := if rm = 2 then 4 else 8
           if s0.curEnd - s0.pos < k then spqrMFail bs.length s0 else { s0 with pos := s0.pos + k }
    ∃ g, DetB (spec := spec) w M p o 55
      (fun c =>
        SpqrCoreInv w fp hp x bs.length q0 m0 s0
          c.queries (Function.update c.data.regs rMode 0) c.data.mem ∧
        c.data.regs rMode = rm)
      g
      (fun _ c' => KeyDispPost w fp hp x q0 m0 bs s1 c')
      (if rm = 0 then 15
       else let k := if rm = 2 then 4 else 8
            if s0.curEnd - s0.pos < k then (if rm = 2 then 21 else 22)
            else (if rm = 2 then 25 else 26)) := by
  dsimp only
  let Pre (c : RAMCfg numRegs) : Prop :=
    SpqrCoreInv w fp hp x bs.length q0 m0 s0
      c.queries (Function.update c.data.regs rMode 0) c.data.mem ∧ c.data.regs rMode = rm
  rcases hrm with rfl | h23
  · simp only [↓reduceIte]
    have hFail := (spqrFailCode_det (spec := spec) (w := w) (M := M) (p := p) (o + 41)
      (ite_then_block hb) fp hp x bs.length q0 m0 s0 hw hfit (le_trans hpos_le hce)).mono'
      (Pre' := Pre) (fun c ⟨hc, hrm0⟩ => by
        rwa [show Function.update c.data.regs rMode 0 = c.data.regs by
          ext r; by_cases hr : r = rMode <;> simp [hr, hrm0]] at hc)
      (fun _ _ _ ⟨hce', _, _, _, ht2⟩ => keyDispPost_of_fail hce' ht2) le_rfl
    exact iteT1 hb ⟨_, hFail⟩ fun c _ ⟨hc, hrm0⟩ => by
      have hSh : c.data.regs rShift = 0 := by have := hc.reg_shift; rw [Function.update_of_ne (by decide)] at this; omega
      simp [condHolds, hrm0, hSh]
  · have hrm_ne0 : rm ≠ 0 := by omega
    rw [ite_eq_right hrm_ne0, ite_eq_right hrm_ne0]
    exact iteF2 hb (skipFixedArm_det (o + 1) (ite_else_block hb) fp hp x q0 rm m0 bs s0 hw hBlob hfit hm0 hpos_le hce)
      (fun c _ ⟨hc, hm_eq⟩ => by
        have hSh : c.data.regs rShift = 0 := by have := hc.reg_shift; rw [Function.update_of_ne (by decide)] at this; omega
        simp [condHolds, hm_eq, hSh, hrm_ne0])
      (ht := by split_ifs <;> omega)

/-- `schemaLookupIte` (20 instrs): computes `rMode = schemaKeyCode auxBase s0 key`. -/
private theorem schemaLookupIte_det (o : Nat) (hb : BlockAt p o (schemaLookupIte o))
    (fp hp x topEnd q0 key : Nat) (m0 : Nat → Nat) (s0 : SpqrMState)
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * topEnd + 3200)) (hk_lt64 : key < 2 ^ 64)
    (hgd0 : s0.grpDepth = 0) (hm0 : s0.mode = 0) (hsh0 : s0.shift = 0)
    (hctx : s0.ctx ≤ 13) :
    let auxBase := hp + 400 + 3 * topEnd
    let code := schemaKeyCode auxBase s0 key
    ∃ g, DetB (spec := spec) w M p o 20
      (fun c =>
        SpqrCoreInv w fp hp x topEnd q0 m0 s0 c.queries c.data.regs c.data.mem ∧
        c.data.regs t1 = key ∧ c.data.regs t2 = 126 ∧
        (s0.pos < topEnd → SmBufSync w x m0 s0.pos c))
      g
      (fun _ c' =>
        SpqrCoreInv w fp hp x topEnd q0 m0 s0
          c'.queries (Function.update c'.data.regs rMode 0) c'.data.mem ∧
        c'.data.regs rMode = code ∧ c'.data.regs t1 = key ∧
        (s0.pos < topEnd → SmBufSync w x m0 s0.pos c'))
      (if key < 126 then 3 else 15) := by
  dsimp only
  set auxBase := hp + 400 + 3 * topEnd
  let Pre (c : RAMCfg numRegs) : Prop :=
    SpqrCoreInv w fp hp x topEnd q0 m0 s0 c.queries c.data.regs c.data.mem ∧
    c.data.regs t1 = key ∧ c.data.regs t2 = 126 ∧ (s0.pos < topEnd → SmBufSync w x m0 s0.pos c)
  let PostL (c' : RAMCfg numRegs) : Prop :=
    SpqrCoreInv w fp hp x topEnd q0 m0 s0
      c'.queries (Function.update c'.data.regs rMode 0) c'.data.mem ∧
    c'.data.regs rMode = schemaKeyCode auxBase s0 key ∧ c'.data.regs t1 = key ∧
    (s0.pos < topEnd → SmBufSync w x m0 s0.pos c')
  by_cases hk126 : key < 126
  · rw [ite_eq_left hk126]
    have hr_le20 := rowOf_le_twenty (vt := s0.slots 81) hctx
    have hHit : DetB (spec := spec) w M p (o + 18) 2 Pre (execs tblHitCode) (fun _ c' => PostL c') 2 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p) tblHitCode (o + 18)
        (ite_then_block hb)).mono'
        (fun c ⟨hc, ht1, _, _⟩ => by
          have hAcc := hc.reg_acc; unfold encCtx at hAcc; rw [ite_eq_left hgd0] at hAcc
          det_simp [tblHitCode, hAcc, ht1]; fits_close)
        (fun c _ ⟨hc, ht1, _, hbs⟩ _ => by
          have hAcc := hc.reg_acc; unfold encCtx at hAcc; rw [ite_eq_left hgd0] at hAcc
          exact ⟨spqrCore_to_upd0 hc hm0 (execs_queries tblHitCode c) (execs_noStore tblHitCode c (by rfl))
              (execs_avoidRegs _ tblHitCode c (by rfl)),
            by unfold schemaKeyCode; rw [ite_eq_left hk126]
               det_simp [tblHitCode, hAcc, ht1, hc.tbl_rel.key_cells _ key hr_le20 hk126]; rfl,
            (execs_avoidReg t1 tblHitCode c (by rfl)).trans ht1,
            fun h => smBufSync_avoid (hbs h) (by rfl)⟩) le_rfl
    exact iteT1 hb ⟨_, hHit⟩ fun c _ ⟨_, ht1, ht2, _⟩ => by simp [condHolds, ht1, ht2, hk126]
  · rw [ite_eq_right hk126]
    have hbGe : BlockAt p (o + 1) (keyGe126Schema (o + 1)) := ite_else_block hb
    have hb126Ite : BlockAt p (o + 2)
        (iteCode (.lt t1 t2) (keyGe128Check (o + 3)) c0_rMode (o + 2)) := hbGe.right
    let Mid128 (c1 : RAMCfg numRegs) : Prop :=
      SpqrCoreInv w fp hp x topEnd q0 m0 s0 c1.queries c1.data.regs c1.data.mem ∧
      c1.data.regs t1 = key ∧ c1.data.regs t2 = 128 ∧ (s0.pos < topEnd → SmBufSync w x m0 s0.pos c1)
    have hC128 : DetB (spec := spec) w M p (o + 1) 1 Pre (execs c128_t2) (fun _ c1 => Mid128 c1) 1 :=
      det_const_t hbGe.left (fits_64 hw (by decide)) fun c ⟨hc, ht1, _, hbs⟩ =>
        ⟨spqrCore_regOnly hc (by rfl), by det_simp [ht1], by det_simp [],
         fun h => smBufSync_avoid (hbs h) (by rfl)⟩
    have hC0H : ∀ (o0 : Nat) (P : RAMCfg numRegs → Prop), BlockAt p o0 c0_rMode →
        schemaKeyCode auxBase s0 key = 0 →
        (∀ c, P c → SpqrCoreInv w fp hp x topEnd q0 m0 s0 c.queries c.data.regs c.data.mem ∧
          c.data.regs t1 = key ∧ (s0.pos < topEnd → SmBufSync w x m0 s0.pos c)) →
        DetB (spec := spec) w M p o0 1 P (execs c0_rMode) (fun _ c' => PostL c') 1 :=
      fun o0 P hb0 hcode0 hP => det_const_t hb0 (fits_64 hw (by decide)) fun c2 h2 => by
        obtain ⟨hc2, ht1, hbs2⟩ := hP c2 h2
        exact ⟨spqrCore_to_upd0 hc2 hm0 (execs_queries c0_rMode c2) rfl (execs_avoidRegs _ c0_rMode c2 (by rfl)),
          by rw [hcode0]; det_simp [], by det_simp [ht1], fun h => smBufSync_avoid (hbs2 h) (by rfl)⟩
    have wrapGe : ∀ {tG : Nat}, tG ≤ 12 →
        (∃ gG, DetB (spec := spec) w M p (o + 2) 15 Mid128 gG (fun _ c' => PostL c') tG) →
        ∃ g, DetB (spec := spec) w M p o 20 Pre g (fun _ c' => PostL c') 15 := fun htG hG =>
      iteF2 hb (seqDet hC128 hG (hn := rfl) (ht := le_rfl))
        (fun c _ ⟨_, ht1, ht2, _⟩ => by simp [condHolds, ht1, ht2, hk126]) (ht := by omega)
    by_cases hk128 : key < 128
    · have hcode0 : schemaKeyCode auxBase s0 key = 0 := by unfold schemaKeyCode; rw [ite_eq_right hk126, ite_eq_left hk128]
      exact wrapGe (tG := 2) (by decide) (iteT1 (Pre := Mid128) (tB := 2) hb126Ite ⟨_, hC0H (o + 16) Mid128 (ite_then_block hb126Ite) hcode0
          (fun _ ⟨hc, ht1, _, hbs⟩ => ⟨hc, ht1, hbs⟩)⟩
        (fun c1 _ ⟨_, ht1, ht2, _⟩ => by simp [condHolds, ht1, ht2, hk128]) (hL := by simp) (ht := by omega))
    · have hbChk : BlockAt p (o + 3) (keyGe128Check (o + 3)) := ite_else_block hb126Ite
      have hb128Ite : BlockAt p (o + 5) (iteCode (.eq t2 rShift) c0_rMode unkLookupCode (o + 5)) := hbChk.right
      let MidShr (c2 : RAMCfg numRegs) : Prop :=
        SpqrCoreInv w fp hp x topEnd q0 m0 s0 c2.queries c2.data.regs c2.data.mem ∧
        c2.data.regs t1 = key ∧ c2.data.regs t2 = key >>> 32 ∧ (s0.pos < topEnd → SmBufSync w x m0 s0.pos c2)
      have hShr : DetB (spec := spec) w M p (o + 3) 2 Mid128 (execs shr32_t2) (fun _ c2 => MidShr c2) 2 :=
        (det_straight (spec := spec) (w := w) (M := M) (p := p) shr32_t2 (o + 3) hbChk.left).mono'
          (fun c1 ⟨_, ht1, _, _⟩ => by
            det_simp [shr32_t2, ht1]
            exact ⟨fits_64 hw (by decide), fits_64 hw (lt_of_le_of_lt (Nat.shiftRight_le _ _) hk_lt64)⟩)
          (fun c1 _ ⟨hc1, ht1, _, hbs1⟩ _ =>
            ⟨spqrCore_regOnly hc1 (by rfl), by det_simp [shr32_t2, ht1],
             by det_simp [shr32_t2, ht1], fun h => smBufSync_avoid (hbs1 h) (by rfl)⟩) le_rfl
      have wrap128 : ∀ {t8 : Nat}, t8 ≤ 8 →
          (∃ g8, DetB (spec := spec) w M p (o + 5) 10 MidShr g8 (fun _ c' => PostL c') t8) →
          ∃ g, DetB (spec := spec) w M p o 20 Pre g (fun _ c' => PostL c') 15 := fun ht8 h8 =>
        wrapGe (by omega) (iteF2 hb126Ite (seqDet hShr h8 (hn := rfl) (ht := le_rfl))
          (fun c1 _ ⟨_, ht1, ht2, _⟩ => by simp [condHolds, ht1, ht2, hk128]) (hL := by simp) (ht := le_rfl))
      by_cases hhi0 : key >>> 32 = 0
      · have hcode_unk : schemaKeyCode auxBase s0 key = unkWtEntry (key &&& 7) := by
          unfold schemaKeyCode; rw [ite_eq_right hk126, ite_eq_right hk128, ite_eq_left hhi0]
        have hUnk := (unkLookupCode_det (spec := spec) (w := w) (M := M) (p := p) (o + 8)
          (ite_then_block hb128Ite) fp hp x topEnd q0 key m0 s0 hw hfit hm0).mono'
          (Pre' := MidShr) (Q' := fun _ c' => PostL c')
          (fun _ ⟨hc, ht1, _, hbs⟩ => ⟨hc, ht1, hbs⟩)
          (fun _ _ _ ⟨hc', hrm, ht1, hbs'⟩ => ⟨hc', by rw [hcode_unk]; exact hrm, ht1, hbs'⟩) le_rfl
        exact wrap128 (by decide) (iteT1 hb128Ite ⟨_, hUnk⟩
          (fun c2 _ ⟨hc2, _, ht2, _⟩ => by simp [condHolds, ht2, hc2.reg_shift, hsh0, hhi0])
          (hL := by simp) (ht := le_rfl))
      · have hcode0 : schemaKeyCode auxBase s0 key = 0 := by
          unfold schemaKeyCode; rw [ite_eq_right hk126, ite_eq_right hk128, ite_eq_right hhi0]
        exact wrap128 (by decide) (iteF2 hb128Ite ⟨_, hC0H (o + 6) MidShr (ite_else_block hb128Ite) hcode0
            (fun _ ⟨hc, ht1, _, hbs⟩ => ⟨hc, ht1, hbs⟩)⟩
          (fun c2 _ ⟨hc2, _, ht2, _⟩ => by simp [condHolds, ht2, hc2.reg_shift, hsh0, hhi0])
          (hL := by simp) (ht := le_rfl))

/-- `schemaDispBody` (129 instrs): complete schema-mode (`grpDepth = 0`) key dispatch. -/
private theorem schemaDispBody_det (o : Nat) (hb : BlockAt p o (schemaDispBody o))
    {hb0 : Nat} (fp hp x q0 key : Nat) (m0 : Nat → Nat) (bs : Bytes) (s : SpqrMState)
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hfit : Fits w (hp + 9 * bs.length + 3200))
    (hinv : SpqrMInv bs.length s) (herr : s.err = 0) (hlt : s.pos < s.curEnd)
    (hgd0 : s.grpDepth = 0) (hk_lt64 : key < 2 ^ 64) :
    let p1 := s.pos + 1
    let s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
    let s1 := spqrFinishKey bs.length p1 key s
    ∃ g, DetB (spec := spec) w M p o 129
      (fun c =>
        SpqrCoreInv w fp hp x bs.length q0 m0 s0 c.queries c.data.regs c.data.mem ∧
        c.data.regs t1 = key ∧ (p1 < bs.length → SmBufSync w x m0 p1 c))
      g
      (fun _ c' => KeyDispPost w fp hp x q0 m0 bs s1 c')
      (keyDispStepBound w bs key s - 2) := by
  dsimp only
  set p1 := s.pos + 1
  set s0 : SpqrMState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  set auxBase := hp + 400 + 3 * bs.length
  have hce := spqrMInv_curEnd_le hinv; have hmd_le4 := spqrMInv_msgDepth_le hinv
  have hctx13 := (hinv.ctx_ok herr).1
  have hms_len : s0.msgStk.length ≤ 4 := by
    change s.msgStk.length ≤ 4; rw [validMsgTiers_len hinv.tiers_ok]; exact hmd_le4
  have hbPost : BlockAt p (o + 22)
      (iteCode (.lt t2 rMode) (keyTailSchema (o + 23)) (fusePosChk (o + 91)) (o + 22)) := hb.right
  let Pre (c : RAMCfg numRegs) : Prop :=
    SpqrCoreInv w fp hp x bs.length q0 m0 s0 c.queries c.data.regs c.data.mem ∧
    c.data.regs t1 = key ∧ (p1 < bs.length → SmBufSync w x m0 p1 c)
  let Mid126 (c1 : RAMCfg numRegs) : Prop := Pre c1 ∧ c1.data.regs t2 = 126
  have hC126 : DetB (spec := spec) w M p o 1 Pre (execs c126_t2) (fun _ c1 => Mid126 c1) 1 :=
    det_const_t hb.left.left.left (fits_64 hw (by decide)) fun c ⟨hc, ht1, hbs⟩ =>
      ⟨⟨spqrCore_regOnly hc (by rfl), by det_simp [ht1], fun h => smBufSync_avoid (hbs h) (by rfl)⟩, by det_simp []⟩
  obtain ⟨gLkp, hLkp0⟩ := schemaLookupIte_det (spec := spec) (w := w) (M := M) (p := p) (o + 1)
    hb.left.left.right fp hp x bs.length q0 key m0 s0 hw hfit hk_lt64 hgd0 rfl rfl hctx13
  let code := schemaKeyCode auxBase s0 key
  let MidL (c2 : RAMCfg numRegs) : Prop :=
    SpqrCoreInv w fp hp x bs.length q0 m0 s0
      c2.queries (Function.update c2.data.regs rMode 0) c2.data.mem ∧
    c2.data.regs rMode = code ∧ c2.data.regs t1 = key ∧ (p1 < bs.length → SmBufSync w x m0 p1 c2)
  have hLkp := hLkp0.mono' (Pre' := Mid126) (Q' := fun _ c2 => MidL c2)
    (fun _ ⟨⟨hc, ht1, hbs⟩, ht2⟩ => ⟨hc, ht1, ht2, hbs⟩) (fun _ _ _ h => h) le_rfl
  let Mid96 (c3 : RAMCfg numRegs) : Prop := MidL c3 ∧ c3.data.regs t2 = 96
  have hC96 : DetB (spec := spec) w M p (o + 21) 1 MidL (execs c96_t2) (fun _ c3 => Mid96 c3) 1 :=
    det_const_t hb.left.right (fits_64 hw (by decide)) fun c2 ⟨hc2, hrm, ht1, hbs⟩ =>
      ⟨⟨spqrCore_upd0_regOnly hc2 (by rfl) (by rfl), by det_simp [hrm], by det_simp [ht1],
        fun h => smBufSync_avoid (hbs h) (by rfl)⟩, by det_simp []⟩
  have hHead := det_seq (det_seq hC126 hLkp (fun _ _ _ h => h)) hC96 (fun _ _ _ h => h.2)
  have hspec := schemaKeyCode_spec (auxBase := auxBase) (topEnd := bs.length) (p1 := p1) (key := key)
    hgd0 hmd_le4 hctx13 hinv.var_tag.1 hinv.link_cnt.2.1
  have hbTail : BlockAt p (o + 23) (keyTailSchema (o + 23)) := ite_else_block hbPost
  have hbTailIte : BlockAt p (o + 24)
      (iteCode (.eq rMode t3) (keyTailOtherIte (o + 25)) keyStartGroup0 (o + 24)) := hbTail.right
  let MidT3 (c4 : RAMCfg numRegs) : Prop := MidL c4 ∧ c4.data.regs t3 = 1
  have hC1 : DetB (spec := spec) w M p (o + 23) 1 Mid96 (execs c1_t3) (fun _ c4 => MidT3 c4) 1 :=
    det_const_t hbTail.left (fits_64 hw (by decide)) fun c3 ⟨⟨hc3, hrm, ht1, hbs⟩, _⟩ =>
      ⟨⟨spqrCore_upd0_regOnly hc3 (by rfl) (by rfl), by det_simp [hrm], by det_simp [ht1],
        fun h => smBufSync_avoid (hbs h) (by rfl)⟩, by det_simp []⟩
  change ∃ g, DetB w M p o 129 Pre g
    (fun _ c' => KeyDispPost w fp hp x q0 m0 bs (spqrFinishKey bs.length p1 key s) c')
    (keyDispStepBound w bs key s - 2)
  generalize hs1_eq : spqrFinishKey bs.length p1 key s = s1 at hspec ⊢
  change KeyCodeSpec auxBase bs.length p1 key s0 s1 code at hspec
  generalize hcode_cval : code = cval at hspec
  have wrapTail : ∀ {tT : Nat} (hle96 : ¬ 96 < cval),
      (∃ gT, DetB (spec := spec) w M p (o + 24) 66 MidT3 gT
        (fun _ c' => KeyDispPost w fp hp x q0 m0 bs s1 c') tT) →
      1 + (if key < 126 then 3 else 15) + 1 + (1 + tT + 2) ≤ keyDispStepBound w bs key s - 2 →
      ∃ g, DetB (spec := spec) w M p o 129 Pre g
        (fun _ c' => KeyDispPost w fp hp x q0 m0 bs s1 c') (keyDispStepBound w bs key s - 2) :=
    fun {tT} hle96 hT htB =>
      seqDet (det_mono_len hHead (by omega) (fun _ h => h) (fun _ _ _ h => h.2) le_rfl)
        (iteF2 (Pre := Mid96) (L := 107) (tB := 1 + tT + 2) hbPost
          (seqDet (n := 67) (tB := 1 + tT) hC1 hT (hn := rfl) (ht := le_rfl))
          (fun c3 _ ⟨⟨_, hrm, _, _⟩, ht2⟩ => by simp [condHolds, ht2, hrm, hcode_cval, hle96])
          (hL := by simp) (ht := le_rfl)) (hn := rfl) (ht := by omega)
  cases hspec with
  | fail =>
    obtain ⟨gO, hO⟩ := keyTailOtherIte_det (spec := spec) (w := w) (M := M) (p := p) (o + 25) (ite_else_block hbTailIte) fp hp x q0 0 m0 bs s0
      hw hBlob hfit rfl rfl (by dsimp only [s0]; omega) hce (Or.inl rfl)
    refine wrapTail (by decide) (iteF2 (Pre := MidT3) (L := 66) (tB := 17) hbTailIte ⟨_, hO.mono' (Pre' := MidT3)
        (fun _ ⟨⟨hc4, hrm, _, _⟩, _⟩ => ⟨hc4, by rw [hrm, hcode_cval]⟩)
        (fun _ _ _ h => by simpa using h) (by simp)⟩
      (fun c4 _ ⟨⟨_, hrm, _, _⟩, ht3⟩ => by simp [condHolds, hrm, hcode_cval, ht3])
      (hL := by simp) (ht := le_rfl)) ?_
    unfold keyDispStepBound; dsimp only; rw [hs1_eq]
    simp only [spqrMFail, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte]; split_ifs <;> omega
  | startGrp hge8 hhi hwt =>
    have hSG := (keyStartGroup0_det (spec := spec) (w := w) (M := M) (p := p) (o + 81) (ite_then_block hbTailIte) fp hp x q0 key m0 bs s0
      hw hfit hgd0 hms_len rfl rfl hhi hwt).mono' (Pre' := MidT3)
      (fun _ ⟨⟨hc4, hrm, ht1, hbs⟩, _⟩ => ⟨hc4, by rw [hrm, hcode_cval], ht1, hbs⟩)
      (fun _ _ _ h => h) le_rfl
    refine wrapTail (by decide) (iteT1 (Pre := MidT3) (L := 66) (tB := 10) hbTailIte ⟨_, hSG⟩
      (fun c4 _ ⟨⟨_, hrm, _, _⟩, ht3⟩ => by simp [condHolds, hrm, hcode_cval, ht3])
      (hL := by simp) (ht := le_rfl)) ?_
    unfold keyDispStepBound; dsimp only; rw [hs1_eq]
    simp only [s0, herr, hgd0, hwt, ne_eq, not_true_eq_false, ↓reduceIte]; split_ifs <;> omega
  | fixed32 hge8 hhi hwt =>
    obtain ⟨gO, hO⟩ := keyTailOtherIte_det (spec := spec) (w := w) (M := M) (p := p) (o + 25) (ite_else_block hbTailIte) fp hp x q0 2 m0 bs s0
      hw hBlob hfit rfl rfl (by dsimp only [s0]; omega) hce (Or.inr (Or.inl rfl))
    refine wrapTail (by decide) (iteF2 (Pre := MidT3) (L := 66)
        (tB := (if s0.curEnd - s0.pos < 4 then 21 else 25) + 2) hbTailIte ⟨_, hO.mono' (Pre' := MidT3)
        (fun _ ⟨⟨hc4, hrm, _, _⟩, _⟩ => ⟨hc4, by rw [hrm, hcode_cval]⟩)
        (fun _ _ _ h => by simpa using h) (by dsimp only; split_ifs <;> omega)⟩
      (fun c4 _ ⟨⟨_, hrm, _, _⟩, ht3⟩ => by simp [condHolds, hrm, hcode_cval, ht3])
      (hL := by simp) (ht := le_rfl)) ?_
    unfold keyDispStepBound; dsimp only; rw [hs1_eq]
    by_cases hlt4 : s0.curEnd - p1 < 4
    · simp only [hlt4, ↓reduceIte, spqrMFail, ne_eq, Nat.one_ne_zero, not_false_eq_true]; split_ifs <;> omega
    · simp only [hlt4, ↓reduceIte, s0, herr, hgd0, hwt, ne_eq, not_true_eq_false]; split_ifs <;> omega
  | fixed64 hge8 hhi hwt =>
    obtain ⟨gO, hO⟩ := keyTailOtherIte_det (spec := spec) (w := w) (M := M) (p := p) (o + 25) (ite_else_block hbTailIte) fp hp x q0 3 m0 bs s0
      hw hBlob hfit rfl rfl (by dsimp only [s0]; omega) hce (Or.inr (Or.inr rfl))
    refine wrapTail (by decide) (iteF2 (Pre := MidT3) (L := 66)
        (tB := (if s0.curEnd - s0.pos < 8 then 22 else 26) + 2) hbTailIte ⟨_, hO.mono' (Pre' := MidT3)
        (fun _ ⟨⟨hc4, hrm, _, _⟩, _⟩ => ⟨hc4, by rw [hrm, hcode_cval]⟩)
        (fun _ _ _ h => by simpa using h) (by dsimp only; split_ifs <;> omega)⟩
      (fun c4 _ ⟨⟨_, hrm, _, _⟩, ht3⟩ => by simp [condHolds, hrm, hcode_cval, ht3])
      (hL := by simp) (ht := le_rfl)) ?_
    unfold keyDispStepBound; dsimp only; rw [hs1_eq]
    by_cases hlt8 : s0.curEnd - p1 < 8
    · simp only [hlt8, ↓reduceIte, spqrMFail, ne_eq, Nat.one_ne_zero, not_false_eq_true]; split_ifs <;> omega
    · simp only [hlt8, ↓reduceIte, s0, herr, hgd0, hwt, ne_eq, not_true_eq_false]; split_ifs <;> omega
  | enterMode m tgt vt hm hgt =>
    let sM : SpqrMState := { s0 with mode := m, target := tgt, nextVarTag := vt }
    obtain ⟨gF, hF0⟩ := fusePosChk_det (spec := spec) (w := w) (M := M) (p := p) (o + 91) (ite_then_block hbPost) fp hp x q0 m0 bs sM
      hw hBlob hfit herr hm rfl rfl hce
    have hF := hF0.mono' (Pre' := Mid96)
      (fun _ ⟨⟨hc3, hrm, _, hbs⟩, _⟩ => ⟨spqrCore_restore_rMode hc3 (by rw [hrm, hcode_cval]), hbs⟩)
      (fun _ _ _ h => h) le_rfl
    let tF := if ¬ (sM.pos < sM.curEnd) then 3
      else if (bs.getD sM.pos 0#8).toNat < 128 then 3 + (if 9 < w - (9 * sM.pos) % w then 10 else 20)
      else 10 + (if 9 < w - (9 * sM.pos) % w then 10 else 20)
    refine seqDet (det_mono_len hHead (by omega) (fun _ h => h) (fun _ _ _ h => h.2) le_rfl)
      (iteT1 (Pre := Mid96) (L := 107) (tB := tF + 1) hbPost ⟨_, hF⟩
        (fun c3 _ ⟨⟨_, hrm, _, _⟩, ht2⟩ => by simp [condHolds, ht2, hrm, hcode_cval, hgt])
        (hL := by simp) (ht := le_rfl)) (hn := rfl) ?_
    unfold keyDispStepBound; dsimp only [tF]; rw [hs1_eq]
    simp only [sM, s0, herr, hgd0, hm, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte]
    split_ifs <;> omega

/-- `endGroupMatch` (10 instrs, 6 steps): pops one group tag (`grpDepth -= 1`). -/
private theorem endGroupMatch_det (o : Nat) (hb : BlockAt p o (endGroupMatch o))
    (fp hp x q0 : Nat) (m0 : Nat → Nat) (bs : Bytes) (s0 : SpqrMState)
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * bs.length + 3200))
    (hm0 : s0.mode = 0) (hgd_pos : 0 < s0.grpDepth) (hgd_le : s0.grpDepth ≤ 100)
    (hglen : s0.grpStk.length = s0.grpDepth) :
    let s1 := { s0 with grpDepth := s0.grpDepth - 1, grpStk := s0.grpStk.tail }
    ∃ g, DetB (spec := spec) w M p o 10
      (fun c =>
        SpqrCoreInv w fp hp x bs.length q0 m0 s0 c.queries c.data.regs c.data.mem ∧
        (s0.pos < bs.length → SmBufSync w x m0 s0.pos c))
      g (fun _ c' => KeyDispPost w fp hp x q0 m0 bs s1 c') 6 := by
  dsimp only
  let s1 : SpqrMState := { s0 with grpDepth := s0.grpDepth - 1, grpStk := s0.grpStk.tail }
  have hbIte : BlockAt p (o + 1) (iteCode (.eq rAcc t3) endGrpSubCode endGrpTopCode (o + 1)) := hb.right
  let Pre (c : RAMCfg numRegs) : Prop :=
    SpqrCoreInv w fp hp x bs.length q0 m0 s0 c.queries c.data.regs c.data.mem ∧
    (s0.pos < bs.length → SmBufSync w x m0 s0.pos c)
  let Mid (c1 : RAMCfg numRegs) : Prop := Pre c1 ∧ c1.data.regs t3 = 153
  have hC153 : DetB (spec := spec) w M p o 1 Pre (execs c153_t3) (fun _ c1 => Mid c1) 1 :=
    det_const_t hb.left (fits_64 hw (by decide)) fun c ⟨hc, hbs⟩ =>
      ⟨⟨spqrCore_regOnly hc (by rfl), fun h => smBufSync_avoid (hbs h) (by rfl)⟩, by det_simp []⟩
  have htail_grp : ∀ j, 1 ≤ j → j ≤ s0.grpDepth - 1 →
      s0.grpStk.tail.getD (s0.grpDepth - 1 - j) 0 = s0.grpStk.getD (s0.grpDepth - j) 0 := by
    intro j hj1 hj2; rcases hstk : s0.grpStk with _ | ⟨_, _⟩
    · rw [hstk] at hglen; simp at hglen; omega
    · simp only [List.tail_cons]; rw [show s0.grpDepth - j = (s0.grpDepth - 1 - j) + 1 by omega, List.getD_cons_succ]
  by_cases hgd1 : s0.grpDepth = 1
  · have hTop : DetB (spec := spec) w M p (o + 6) 4 Mid (execs endGrpTopCode)
        (fun _ c' => KeyDispPost w fp hp x q0 m0 bs s1 c') 4 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p) endGrpTopCode (o + 6)
        (ite_then_block hbIte)).mono'
        (fun c1 ⟨⟨hc1, _⟩, _⟩ => by det_simp [endGrpTopCode, hc1.reg_hp]; and_intros <;> fits_close)
        (fun c1 _ ⟨⟨hc, hbs1⟩, _⟩ _ => by
          have hk := execs_avoidRegs [regHp, regFp, rW, rMask, rEnd, rPos, rDepth, rMode, rShift] endGrpTopCode c1 (by rfl)
          exact keyDispPost_of_modeZero hm0
            (spqrCore_sameMem hc (execs_queries endGrpTopCode c1) (execs_noStore endGrpTopCode c1 (by rfl))
              (hk regHp (by decide)) (hk regFp (by decide)) (hk rW (by decide)) (hk rMask (by decide))
              ((hk rEnd (by decide)).trans hc.reg_end) ((hk rPos (by decide)).trans hc.reg_pos)
              ((hk rDepth (by decide)).trans hc.reg_depth) ((hk rMode (by decide)).trans hc.reg_mode)
              (by det_simp [endGrpTopCode, encCtx, s1, hgd1, hc.reg_hp, hc.saved_ctx (by omega)])
              ((hk rShift (by decide)).trans hc.reg_shift)
              (hSaved := fun h => by dsimp only [s1] at h; omega)
              (hGrp := fun _ hj1 hj2 => by dsimp only [s1] at hj2; omega))
            (by det_simp [endGrpTopCode]) (fun h => smBufSync_avoid (hbs1 h) (by rfl))) le_rfl
    exact seqDet hC153 (iteT1 (Pre := Mid) (L := 9) (tB := 5) hbIte ⟨_, hTop⟩ fun c1 _ ⟨⟨hc1, _⟩, ht3⟩ => by
      simp [condHolds, hc1.reg_acc, ht3, encCtx, hgd1])
  · have hnz : s0.grpDepth ≠ 0 := by omega
    have hnz1 : s0.grpDepth - 1 ≠ 0 := by omega
    have hSub : DetB (spec := spec) w M p (o + 2) 3 Mid (execs endGrpSubCode)
        (fun _ c' => KeyDispPost w fp hp x q0 m0 bs s1 c') 3 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p) endGrpSubCode (o + 2)
        (ite_else_block hbIte)).mono'
        (fun c1 ⟨⟨hc1, _⟩, _⟩ => by
          have hAcc := hc1.reg_acc; unfold encCtx at hAcc; rw [ite_eq_right hnz] at hAcc
          det_simp [endGrpSubCode, hAcc]; and_intros <;> fits_close)
        (fun c1 _ ⟨⟨hc, hbs1⟩, _⟩ _ => by
          have hAcc := hc.reg_acc; unfold encCtx at hAcc; rw [ite_eq_right hnz] at hAcc
          have hk := execs_avoidRegs [regHp, regFp, rW, rMask, rEnd, rPos, rDepth, rMode, rShift] endGrpSubCode c1 (by rfl)
          exact keyDispPost_of_modeZero hm0
            (spqrCore_sameMem hc (execs_queries endGrpSubCode c1) (execs_noStore endGrpSubCode c1 (by rfl))
              (hk regHp (by decide)) (hk regFp (by decide)) (hk rW (by decide)) (hk rMask (by decide))
              ((hk rEnd (by decide)).trans hc.reg_end) ((hk rPos (by decide)).trans hc.reg_pos)
              ((hk rDepth (by decide)).trans hc.reg_depth) ((hk rMode (by decide)).trans hc.reg_mode)
              (by det_simp [endGrpSubCode, encCtx, s1, hnz1, hAcc]; omega)
              ((hk rShift (by decide)).trans hc.reg_shift)
              (hSaved := fun _ => hc.saved_ctx hnz)
              (hGrp := fun j hj1 hj2 => by
                dsimp only [s1] at hj2 ⊢; rw [htail_grp j hj1 hj2]; exact hc.grp_stk j hj1 (by omega)))
            (by det_simp [endGrpSubCode]) (fun h => smBufSync_avoid (hbs1 h) (by rfl))) le_rfl
    exact seqDet hC153 (iteF2 (Pre := Mid) (L := 9) (tB := 5) hbIte ⟨_, hSub⟩ fun c1 _ ⟨⟨hc1, _⟩, ht3⟩ => by
      simp [condHolds, hc1.reg_acc, ht3]; unfold encCtx; split_ifs <;> omega)

/-- `groupStartCode` (6 instrs, 6 steps): pushes nested group tag. -/
private theorem groupStartCode_det (o : Nat) (hb : BlockAt p o groupStartCode)
    (fp hp x q0 key : Nat) (m0 : Nat → Nat) (bs : Bytes) (s0 : SpqrMState)
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * bs.length + 3200))
    (hm0 : s0.mode = 0) (hgd_pos : 0 < s0.grpDepth) (hgd_lt100 : s0.grpDepth < 100)
    (hms_len : s0.msgStk.length ≤ 4) (hhi : key >>> 32 = 0) (hwt : key &&& 7 = 3) :
    let s1 := { s0 with grpDepth := s0.grpDepth + 1, grpStk := (key >>> 3) :: s0.grpStk }
    DetB (spec := spec) w M p o 6
      (fun c =>
        SpqrCoreInv w fp hp x bs.length q0 m0 s0 c.queries c.data.regs c.data.mem ∧
        c.data.regs t1 = key ∧ (s0.pos < bs.length → SmBufSync w x m0 s0.pos c))
      (execs groupStartCode) (fun _ c' => KeyDispPost w fp hp x q0 m0 bs s1 c') 6 := by
  dsimp only
  let s1 : SpqrMState := { s0 with grpDepth := s0.grpDepth + 1, grpStk := (key >>> 3) :: s0.grpStk }
  have hk_lt32 : key < 2 ^ 32 := by rw [Nat.shiftRight_eq_div_pow] at hhi; omega
  have hnz0 : s0.grpDepth ≠ 0 := by omega
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) groupStartCode o hb).mono'
    (fun c ⟨hc, ht1, _⟩ => by
      have hAcc := hc.reg_acc; unfold encCtx at hAcc; rw [ite_eq_right hnz0] at hAcc
      det_simp [groupStartCode, hc.reg_hp, hAcc, ht1]; and_intros <;> fits_close)
    (fun c _ ⟨hc, ht1, hbs⟩ _ => by
      have hAcc := hc.reg_acc; unfold encCtx at hAcc; rw [ite_eq_right hnz0] at hAcc
      have hmem : (execs groupStartCode c).data.mem =
          Function.update c.data.mem (hp + (152 + s0.grpDepth + 1)) (key + 1) := by
        det_simp [groupStartCode, hc.reg_hp, hAcc, ht1]
      have hk := execs_avoidRegs [regHp, regFp, rW, rMask, rEnd, rPos, rDepth, rMode, rShift] groupStartCode c (by rfl)
      have hag : ∀ a, a ≠ hp + (152 + s0.grpDepth + 1) → (execs groupStartCode c).data.mem a = c.data.mem a :=
        fun a ha => by rw [hmem, Function.update_of_ne ha]
      exact keyDispPost_of_modeZero hm0
        (spqrCore_updMem hc (· = hp + (152 + s0.grpDepth + 1)) hag
          (fun _ h => by omega) (fun _ h => by omega) (fun _ h => by omega)
          (execs_queries groupStartCode c) ((hk regHp (by decide)).trans hc.reg_hp)
          (by rw [hk regFp (by decide)]; exact hc.hp_dyn_lo)
          (by rw [hk regFp (by decide)]; exact hc.hp_dyn_hi)
          ((hk rW (by decide)).trans hc.reg_w) ((hk rMask (by decide)).trans hc.reg_mask)
          ((hk rEnd (by decide)).trans hc.reg_end) ((hk rPos (by decide)).trans hc.reg_pos)
          ((hk rDepth (by decide)).trans hc.reg_depth) ((hk rMode (by decide)).trans hc.reg_mode)
          (by det_simp [groupStartCode, encCtx, s1, hAcc, Nat.succ_ne_zero]; omega)
          ((hk rShift (by decide)).trans hc.reg_shift)
          (fun k h1 h8 => (hag _ (by omega)).trans (hc.vn_slots k h1 h8))
          (fun k h10 h67 => (hag _ (by omega)).trans (hc.ch_slots k h10 h67))
          ((hag _ (by omega)).trans hc.acc_slot) ((hag _ (by omega)).trans hc.err_slot)
          (fun _ => (hag _ (by omega)).trans (hc.saved_ctx hnz0))
          ((hag _ (by omega)).trans hc.link_slot)
          (by dsimp only [s1]; rw [hmem]; exact MsgStkMem_upd hc.msg_stk (Or.inr (by omega)))
          (fun j hj1 hj2 => by
            dsimp only [s1] at hj2 ⊢
            by_cases hjeq : j = s0.grpDepth + 1
            · subst hjeq
              rw [hmem, show hp + 152 + (s0.grpDepth + 1) = hp + (152 + s0.grpDepth + 1) by omega,
                Function.update_self, Nat.sub_self, List.getD_cons_zero, startGrp_key_add1 hwt]
            · rw [hmem, Function.update_of_ne (by omega),
                show s0.grpDepth + 1 - j = (s0.grpDepth - j) + 1 by omega, List.getD_cons_succ]
              exact hc.grp_stk j hj1 (by omega))
          (by rw [hk regFp (by decide)]
              exact SpqrV1MemRel_of_agree hc.v1_rel
                (fun a ha => hag a (by rcases ha with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega))))
        (by det_simp [groupStartCode]) (fun h => smBufSync_avoid (hbs h) (by rfl))) le_rfl

/-- `groupOtherWt` (103 instrs): handles non-`StartGroup`, non-`EndGroup` wire types inside a group. -/
private theorem groupOtherWt_det (o : Nat) (hb : BlockAt p o (groupOtherWt o))
    {hb0 : Nat} (fp hp x q0 key : Nat) (m0 : Nat → Nat) (bs : Bytes) (s0 : SpqrMState)
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hfit : Fits w (hp + 9 * bs.length + 3200))
    (herr : s0.err = 0) (hm0 : s0.mode = 0) (hsh0 : s0.shift = 0) (hacc0 : s0.acc = 0)
    (hpos_le : s0.pos ≤ s0.curEnd) (hce : s0.curEnd ≤ bs.length)
    (hwt_ne3 : (key &&& 7) ≠ 3) (hwt_ne4 : (key &&& 7) ≠ 4) :
    let wt := key &&& 7
    let s1 := if 5 < wt then spqrMFail bs.length s0
              else spqrSkipNonEnd bs.length s0.pos (key >>> 3) wt s0
    let rb := if 9 < w - (9 * s0.pos) % w then 10 else 20
    let b2 := (bs.getD s0.pos 0#8).toNat
    ∃ g, DetB (spec := spec) w M p o 103
      (fun c =>
        SpqrCoreInv w fp hp x bs.length q0 m0 s0 c.queries c.data.regs c.data.mem ∧
        c.data.regs t1 = key ∧ (s0.pos < bs.length → SmBufSync w x m0 s0.pos c))
      g (fun _ c' => KeyDispPost w fp hp x q0 m0 bs s1 c')
      (if s1.err ≠ 0 then 32
       else if s1.mode ≠ 0 then
         if ¬ (s0.pos < s0.curEnd) then 12 else if b2 < 128 then 12 + rb else 19 + rb
       else if wt = 5 then 35 else 36) := by
  dsimp only
  set wt := key &&& 7
  have hbPost : BlockAt p (o + 8)
      (iteCode (.lt t2 rMode) (groupOtherTailIte (o + 9)) (fusePosChk (o + 65)) (o + 8)) := hb.right
  let MidU (c1 : RAMCfg numRegs) : Prop :=
    SpqrCoreInv w fp hp x bs.length q0 m0 s0
      c1.queries (Function.update c1.data.regs rMode 0) c1.data.mem ∧
    c1.data.regs rMode = unkWtEntry wt ∧ c1.data.regs t1 = key ∧ (s0.pos < bs.length → SmBufSync w x m0 s0.pos c1)
  have hUnk := unkLookupCode_det (spec := spec) (w := w) (M := M) (p := p) o hb.left.left fp hp x bs.length q0 key m0 s0 hw hfit hm0
  let Mid96 (c2 : RAMCfg numRegs) : Prop := MidU c2 ∧ c2.data.regs t2 = 96
  have hC96 : DetB (spec := spec) w M p (o + 7) 1 MidU (execs c96_t2) (fun _ c2 => Mid96 c2) 1 :=
    det_const_t hb.left.right (fits_64 hw (by decide)) fun c1 ⟨hc1, hrm, ht1, hbs⟩ =>
      ⟨⟨spqrCore_upd0_regOnly hc1 (by rfl) (by rfl), by det_simp [hrm], by det_simp [ht1],
        fun h => smBufSync_avoid (hbs h) (by rfl)⟩, by det_simp []⟩
  have hHead := det_seq hUnk hC96 (fun _ _ _ h => h)
  have hwt_lt8 : wt < 8 := key_and_7_lt
  have goFuse : ∀ (m : Nat), m ≠ 0 → 96 < unkWtEntry wt →
      unkWtEntry wt = encMT (hp + 400 + 3 * bs.length) { s0 with mode := m } →
      (if 5 < wt then spqrMFail bs.length s0 else spqrSkipNonEnd bs.length s0.pos (key >>> 3) wt s0) =
        { s0 with mode := m } →
      ∃ g, DetB (spec := spec) w M p o 103 _ g
        (fun _ c' => KeyDispPost w fp hp x q0 m0 bs { s0 with mode := m } c')
        (if ¬ (s0.pos < s0.curEnd) then 12
         else if (bs.getD s0.pos 0#8).toNat < 128 then 12 + (if 9 < w - (9 * s0.pos) % w then 10 else 20)
         else 19 + (if 9 < w - (9 * s0.pos) % w then 10 else 20)) := fun m hm hgt henc _ => by
    obtain ⟨gF, hF0⟩ := fusePosChk_det (spec := spec) (w := w) (M := M) (p := p) (o + 65) (ite_then_block hbPost) fp hp x q0 m0 bs
      { s0 with mode := m } hw hBlob hfit herr hm hsh0 hacc0 hce
    have hF := hF0.mono' (Pre' := Mid96)
      (fun _ ⟨⟨hc2, hrm, _, hbs⟩, _⟩ => ⟨spqrCore_restore_rMode (m := m) (tgt := s0.target)
        (vt := s0.nextVarTag) hc2 (hrm.trans henc), hbs⟩) (fun _ _ _ h => h) le_rfl
    exact seqDet (det_mono_len hHead (by omega) (fun _ h => h) (fun _ _ _ h => h.2) le_rfl)
      (iteT1 (Pre := Mid96) (L := 95) (tB := (if ¬ (s0.pos < s0.curEnd) then 3
          else if (bs.getD s0.pos 0#8).toNat < 128 then 3 + (if 9 < w - (9 * s0.pos) % w then 10 else 20)
          else 10 + (if 9 < w - (9 * s0.pos) % w then 10 else 20)) + 1)
        hbPost ⟨_, hF⟩ (fun c2 _ ⟨⟨_, hrm, _, _⟩, ht2⟩ => by simp [condHolds, ht2, hrm, hgt])
        (hL := by simp) (ht := le_rfl)) (hn := rfl) (ht := by split_ifs <;> omega)
  have goTail : ∀ (rm : Nat) (hrm : rm = 0 ∨ rm = 2 ∨ rm = 3), unkWtEntry wt = rm →
      let s1 := if rm = 0 then spqrMFail bs.length s0
                else let k := if rm = 2 then 4 else 8
                     if s0.curEnd - s0.pos < k then spqrMFail bs.length s0 else { s0 with pos := s0.pos + k }
      ∃ g, DetB (spec := spec) w M p o 103 _ g (fun _ c' => KeyDispPost w fp hp x q0 m0 bs s1 c')
        (if rm = 0 then 25
         else let k := if rm = 2 then 4 else 8
              if s0.curEnd - s0.pos < k then (if rm = 2 then 31 else 32)
              else (if rm = 2 then 35 else 36)) := fun rm hrm hu => by
    obtain ⟨gT, hT0⟩ := keyTailOtherIte_det (spec := spec) (w := w) (M := M) (p := p) (o + 9) (ite_else_block hbPost) fp hp x q0 rm m0 bs s0
      hw hBlob hfit hm0 hsh0 hpos_le hce hrm
    have hT := hT0.mono' (Pre' := Mid96) (fun _ ⟨⟨hc2, hrm2, _, _⟩, _⟩ => ⟨hc2, hrm2.trans hu⟩)
      (fun _ _ _ h => by simpa using h) le_rfl
    exact seqDet (det_mono_len hHead (by omega) (fun _ h => h) (fun _ _ _ h => h.2) le_rfl)
      (iteF2 (Pre := Mid96) (L := 95) (tB := (if rm = 0 then 15
          else let k := if rm = 2 then 4 else 8
               if s0.curEnd - s0.pos < k then (if rm = 2 then 21 else 22)
               else (if rm = 2 then 25 else 26)) + 2)
        hbPost ⟨_, hT⟩ (fun c2 _ ⟨⟨_, hrm2, _, _⟩, ht2⟩ => by
          simp [condHolds, ht2, hrm2, hu]; omega) (hL := by simp) (ht := le_rfl))
      (hn := rfl) (ht := by dsimp only; split_ifs <;> omega)
  rcases (show wt = 0 ∨ wt = 2 ∨ wt = 5 ∨ wt = 1 ∨ 5 < wt by omega) with hw0 | hw2 | hw5 | hw1 | hw_gt5
  · have hs1 : (if 5 < wt then spqrMFail bs.length s0 else spqrSkipNonEnd bs.length s0.pos (key >>> 3) wt s0) =
        { s0 with mode := 1 } := by simp [spqrSkipNonEnd, hw0]
    rw [hs1, ite_eq_right (by simp [herr]), ite_eq_left (by simp)]
    exact goFuse 1 (by decide) (by simp [unkWtEntry, hw0]) (by simp [unkWtEntry, encMT, hw0]) hs1
  · have hs1 : (if 5 < wt then spqrMFail bs.length s0 else spqrSkipNonEnd bs.length s0.pos (key >>> 3) wt s0) =
        { s0 with mode := 2 } := by simp [spqrSkipNonEnd, hw2]
    rw [hs1, ite_eq_right (by simp [herr]), ite_eq_left (by simp)]
    exact goFuse 2 (by decide) (by simp [unkWtEntry, hw2]) (by simp [unkWtEntry, encMT, hw2]) hs1
  · have hs1 : (if 5 < wt then spqrMFail bs.length s0 else spqrSkipNonEnd bs.length s0.pos (key >>> 3) wt s0) =
        (if s0.curEnd - s0.pos < 4 then spqrMFail bs.length s0 else { s0 with pos := s0.pos + 4 }) := by
      simp [spqrSkipNonEnd, hw5]
    rw [hs1]
    obtain ⟨g, hg⟩ := goTail 2 (Or.inr (Or.inl rfl)) (by simp [unkWtEntry, hw5])
    exact ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ h => by simpa using h) (by
      by_cases h4 : s0.curEnd - s0.pos < 4 <;> simp [h4, spqrMFail, herr, hm0, hw5])⟩
  · have hs1 : (if 5 < wt then spqrMFail bs.length s0 else spqrSkipNonEnd bs.length s0.pos (key >>> 3) wt s0) =
        (if s0.curEnd - s0.pos < 8 then spqrMFail bs.length s0 else { s0 with pos := s0.pos + 8 }) := by
      simp [spqrSkipNonEnd, hw1]
    rw [hs1]
    obtain ⟨g, hg⟩ := goTail 3 (Or.inr (Or.inr rfl)) (by simp [unkWtEntry, hw1])
    exact ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ h => by simpa using h) (by
      by_cases h8 : s0.curEnd - s0.pos < 8 <;> simp [h8, spqrMFail, herr, hm0, hw1])⟩
  · rw [ite_eq_left hw_gt5]
    obtain ⟨g, hg⟩ := goTail 0 (Or.inl rfl) (by unfold unkWtEntry; split_ifs <;> omega)
    exact ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ h => by simpa using h) (by simp [spqrMFail])⟩

/-- `groupDispBody` (183 instrs): complete group-mode (`grpDepth > 0`) key dispatch. -/
private theorem groupDispBody_det (o : Nat) (hb : BlockAt p o (groupDispBody o))
    {hb0 : Nat} (fp hp x q0 key : Nat) (m0 : Nat → Nat) (bs : Bytes) (s : SpqrMState)
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hfit : Fits w (hp + 9 * bs.length + 3200))
    (hinv : SpqrMInv bs.length s) (herr : s.err = 0) (hlt : s.pos < s.curEnd)
    (hgd_pos : 0 < s.grpDepth) (hk_lt64 : key < 2 ^ 64) :
    let p1 := s.pos + 1
    let s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
    let s1 := spqrFinishKey bs.length p1 key s
    ∃ g, DetB (spec := spec) w M p o 183
      (fun c =>
        SpqrCoreInv w fp hp x bs.length q0 m0 s0 c.queries c.data.regs c.data.mem ∧
        c.data.regs t1 = key ∧ (p1 < bs.length → SmBufSync w x m0 p1 c))
      g (fun _ c' => KeyDispPost w fp hp x q0 m0 bs s1 c')
      (keyDispStepBound w bs key s - 3) := by
  dsimp only
  set p1 := s.pos + 1
  set s0 : SpqrMState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  have hce := spqrMInv_curEnd_le hinv; have hmd_le4 := spqrMInv_msgDepth_le hinv
  have hd_le100 := hinv.depth_le; have hgd_le100 : s.grpDepth ≤ 100 := by omega
  have hgd_nz : s.grpDepth ≠ 0 := by omega
  have hms_len : s0.msgStk.length ≤ 4 := by
    change s.msgStk.length ≤ 4; rw [validMsgTiers_len hinv.tiers_ok]; exact hmd_le4
  have hglen := hinv.grp_len
  rcases hstk : s.grpStk with _ | ⟨gTop, gRest⟩
  · rw [hstk] at hglen; simp at hglen; omega
  obtain ⟨hg1, hg29⟩ := hinv.grp_tags gTop (by rw [hstk]; exact List.Mem.head _)
  let expEnd := (gTop <<< 3) ||| 4
  have hbDispIte : BlockAt p (o + 2)
      (iteCode (.eq t1 t2) (groupNotEnd (o + 3)) (endGroupMatch (o + 173)) (o + 2)) := hb.right
  let Pre (c : RAMCfg numRegs) : Prop :=
    SpqrCoreInv w fp hp x bs.length q0 m0 s0 c.queries c.data.regs c.data.mem ∧
    c.data.regs t1 = key ∧ (p1 < bs.length → SmBufSync w x m0 p1 c)
  let MidTop (c1 : RAMCfg numRegs) : Prop := Pre c1 ∧ c1.data.regs t2 = expEnd
  have hLoad : DetB (spec := spec) w M p o 2 Pre (execs grpLoadTop) (fun _ c1 => MidTop c1) 2 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) grpLoadTop o hb.left).mono'
      (fun c ⟨hc, _, _⟩ => by
        have hAcc := hc.reg_acc; unfold encCtx at hAcc; dsimp only [s0] at hAcc; rw [ite_eq_right hgd_nz] at hAcc
        det_simp [grpLoadTop, hc.reg_hp, hAcc]; fits_close)
      (fun c _ ⟨hc, ht1, hbs⟩ _ => by
        have hAcc := hc.reg_acc; unfold encCtx at hAcc; dsimp only [s0] at hAcc; rw [ite_eq_right hgd_nz] at hAcc
        have htop : c.data.mem (hp + (152 + s.grpDepth)) = expEnd := by
          have hg := hc.grp_stk s.grpDepth hgd_pos le_rfl; dsimp only [s0] at hg
          rw [Nat.sub_self, hstk, List.getD_cons_zero] at hg
          rwa [show hp + (152 + s.grpDepth) = hp + 152 + s.grpDepth by omega]
        exact ⟨⟨spqrCore_regOnly hc (by rfl), by det_simp [grpLoadTop, ht1],
          fun h => smBufSync_avoid (hbs h) (by rfl)⟩,
          by det_simp [grpLoadTop, hc.reg_hp, hAcc, htop]⟩) le_rfl
  by_cases hend : key = expEnd
  · obtain ⟨_, _, hwt4, htag_eq⟩ := (endGrp_key_iff hg1 hg29).mp hend
    have hs1_eq : spqrFinishKey bs.length p1 key s =
        { s0 with grpDepth := s0.grpDepth - 1, grpStk := s0.grpStk.tail } := by
      unfold spqrFinishKey; dsimp only
      have ⟨hk8, hhi0, _, _⟩ := (endGrp_key_iff hg1 hg29).mp hend
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right hgd_nz, ite_eq_left hwt4, hstk, List.headD_cons, ite_eq_left htag_eq]
    obtain ⟨gE, hE0⟩ := endGroupMatch_det (spec := spec) (w := w) (M := M) (p := p) (o + 173) (by simpa using ite_then_block hbDispIte)
      fp hp x q0 m0 bs s0 hw hfit rfl hgd_pos hgd_le100 hglen
    have hE := hE0.mono' (Pre' := MidTop)
      (Q' := fun _ c' => KeyDispPost w fp hp x q0 m0 bs (spqrFinishKey bs.length p1 key s) c')
      (fun _ ⟨⟨hc1, _, hbs1⟩, _⟩ => ⟨hc1, hbs1⟩)
      (fun _ _ _ h => by dsimp only [p1] at h hs1_eq ⊢; rwa [hs1_eq]) le_rfl
    refine seqDet hLoad (iteT1 (Pre := MidTop) (L := 181) (tB := 7) hbDispIte ⟨_, hE⟩
      (fun c1 _ ⟨⟨_, ht1, _⟩, ht2⟩ => by simp [condHolds, ht1, ht2, hend]) (hL := by simp) (ht := le_rfl))
      (hn := rfl) ?_
    unfold keyDispStepBound; dsimp only; rw [hs1_eq]
    simp [s0, herr, hgd_nz, hwt4]
  · have hbNE : BlockAt p (o + 3) (groupNotEnd (o + 3)) := ite_else_block hbDispIte
    have hbMinIte : BlockAt p (o + 4)
        (iteCode (.lt t2 t1) spqrFailCode (grpHi32Check (o + 20)) (o + 4)) := hbNE.right
    let Mid7 (c2 : RAMCfg numRegs) : Prop := Pre c2 ∧ c2.data.regs t2 = 7
    have hC7 : DetB (spec := spec) w M p (o + 3) 1 MidTop (execs c7_t2) (fun _ c2 => Mid7 c2) 1 :=
      det_const_t hbNE.left (fits_64 hw (by decide)) fun c1 ⟨⟨hc1, ht1, hbs⟩, _⟩ =>
        ⟨⟨spqrCore_regOnly hc1 (by rfl), by det_simp [ht1], fun h => smBufSync_avoid (hbs h) (by rfl)⟩, by det_simp []⟩
    let PostK (c' : RAMCfg numRegs) : Prop :=
      KeyDispPost w fp hp x q0 m0 bs (spqrFinishKey bs.length p1 key s) c'
    have hFailWrap : ∀ (oF : Nat) (Pf : RAMCfg numRegs → Prop), BlockAt p oF spqrFailCode →
        spqrFinishKey bs.length p1 key s = spqrMFail bs.length s0 →
        (∀ c, Pf c → SpqrCoreInv w fp hp x bs.length q0 m0 s0 c.queries c.data.regs c.data.mem) →
        DetB (spec := spec) w M p oF 14 Pf (execs spqrFailCode) (fun _ c' => PostK c') 14 :=
      fun oF Pf hbF hs1 hPf => (spqrFailCode_det (spec := spec) (w := w) (M := M) (p := p)
        oF hbF fp hp x bs.length q0 m0 s0 hw hfit (by dsimp only [s0]; omega)).mono'
        hPf (fun _ _ _ ⟨hce', _, _, _, ht2⟩ => by
          dsimp only [PostK]; rw [hs1]; exact keyDispPost_of_fail hce' ht2) le_rfl
    have wrapNE : ∀ {tN : Nat}, tN + 5 ≤ keyDispStepBound w bs key s - 3 →
        (∃ gN, DetB (spec := spec) w M p (o + 4) 168 Mid7 gN (fun _ c' => PostK c') tN) →
        ∃ g, DetB (spec := spec) w M p o 183 Pre g (fun _ c' => PostK c')
          (keyDispStepBound w bs key s - 3) := fun {tN} htN hN =>
      seqDet hLoad (iteF2 (Pre := MidTop) (L := 181) (tB := 1 + tN + 2) hbDispIte
        (seqDet (n := 169) (tB := 1 + tN) hC7 hN (hn := rfl) (ht := le_rfl))
        (fun c1 _ ⟨⟨_, ht1, _⟩, ht2⟩ => by simp [condHolds, ht1, ht2, hend]) (hL := by simp) (ht := le_rfl))
        (hn := rfl) (ht := by omega)
    by_cases hk7 : 7 < key
    · have hbHi : BlockAt p (o + 20) (grpHi32Check (o + 20)) := ite_then_block hbMinIte
      have hbHiIte : BlockAt p (o + 22)
          (iteCode (.eq t2 rShift) spqrFailCode (grpDepthCheck (o + 38)) (o + 22)) := hbHi.right
      let MidShr (c3 : RAMCfg numRegs) : Prop := Pre c3 ∧ c3.data.regs t2 = key >>> 32
      have hShr : DetB (spec := spec) w M p (o + 20) 2 Mid7 (execs shr32_t2) (fun _ c3 => MidShr c3) 2 :=
        (det_straight (spec := spec) (w := w) (M := M) (p := p) shr32_t2 (o + 20) hbHi.left).mono'
          (fun c2 ⟨⟨_, ht1, _⟩, _⟩ => by
            det_simp [shr32_t2, ht1]
            exact ⟨fits_64 hw (by decide), fits_64 hw (lt_of_le_of_lt (Nat.shiftRight_le _ _) hk_lt64)⟩)
          (fun c2 _ ⟨⟨hc2, ht1, hbs⟩, _⟩ _ =>
            ⟨⟨spqrCore_regOnly hc2 (by rfl), by det_simp [shr32_t2, ht1],
              fun h => smBufSync_avoid (hbs h) (by rfl)⟩, by det_simp [shr32_t2, ht1]⟩) le_rfl
      have wrapHi : ∀ {tH : Nat}, tH + 8 ≤ keyDispStepBound w bs key s - 3 →
          (∃ gH, DetB (spec := spec) w M p (o + 22) 150 MidShr gH (fun _ c' => PostK c') tH) →
          ∃ g, DetB (spec := spec) w M p o 183 Pre g (fun _ c' => PostK c')
            (keyDispStepBound w bs key s - 3) := fun {tH} htH hH =>
        wrapNE (by omega) (iteT1 (Pre := Mid7) (L := 168) (tB := 2 + tH + 1) hbMinIte
          (seqDet (n := 152) (tB := 2 + tH) hShr hH (hn := rfl) (ht := le_rfl))
          (fun c2 _ ⟨⟨_, ht1, _⟩, ht2⟩ => by simp [condHolds, ht2, ht1, hk7]) (hL := by simp) (ht := le_rfl))
      by_cases hhi0 : key >>> 32 = 0
      · have hbDC : BlockAt p (o + 38) (grpDepthCheck (o + 38)) := ite_then_block hbHiIte
        have hbDIte : BlockAt p (o + 42)
            (iteCode (.lt t2 t3) spqrFailCode (groupNonEndOk (o + 58)) (o + 42)) := hbDC.right
        let dval := 408 + 2 * (s.msgDepth + s.grpDepth)
        let MidD (c4 : RAMCfg numRegs) : Prop := Pre c4 ∧ c4.data.regs t2 = dval ∧ c4.data.regs t3 = 608
        have hDP : DetB (spec := spec) w M p (o + 38) 4 MidShr (execs grpDepthPre) (fun _ c4 => MidD c4) 4 :=
          (det_straight (spec := spec) (w := w) (M := M) (p := p) grpDepthPre (o + 38) hbDC.left).mono'
            (fun c3 ⟨⟨hc3, _, _⟩, _⟩ => by
              have hAcc := hc3.reg_acc; unfold encCtx at hAcc; dsimp only [s0] at hAcc; rw [ite_eq_right hgd_nz] at hAcc
              det_simp [grpDepthPre, hc3.reg_end, hc3.reg_hp, hAcc, s0]; and_intros <;> fits_close)
            (fun c3 _ ⟨⟨hc3, ht1, hbs⟩, _⟩ _ => by
              have hAcc := hc3.reg_acc; unfold encCtx at hAcc; dsimp only [s0] at hAcc; rw [ite_eq_right hgd_nz] at hAcc
              exact ⟨⟨spqrCore_regOnly hc3 (by rfl), by det_simp [grpDepthPre, ht1],
                fun h => smBufSync_avoid (hbs h) (by rfl)⟩,
                by det_simp [grpDepthPre, hc3.reg_end, hc3.reg_hp, hAcc, s0, dval]; omega,
                by det_simp [grpDepthPre]⟩) le_rfl
        have wrapDep : ∀ {tD : Nat}, tD + 13 ≤ keyDispStepBound w bs key s - 3 →
            (∃ gD, DetB (spec := spec) w M p (o + 42) 130 MidD gD (fun _ c' => PostK c') tD) →
            ∃ g, DetB (spec := spec) w M p o 183 Pre g (fun _ c' => PostK c')
              (keyDispStepBound w bs key s - 3) := fun {tD} htD hD =>
          wrapHi (by omega) (iteT1 (Pre := MidShr) (L := 150) (tB := 4 + tD + 1) hbHiIte
            (seqDet (n := 134) (tB := 4 + tD) hDP hD (hn := rfl) (ht := le_rfl))
            (fun c3 _ ⟨⟨hc3, _, _⟩, ht2⟩ => by simp [condHolds, ht2, hc3.reg_shift, hhi0, s0])
            (hL := by simp) (ht := le_rfl))
        have hwt4_fail : (key &&& 7) = 4 → spqrFinishKey bs.length p1 key s = spqrMFail bs.length s0 := by
          intro hwt4
          have htag_ne : key >>> 3 ≠ gTop := fun ht =>
            hend ((endGrp_key_iff hg1 hg29).mpr ⟨by omega, hhi0, hwt4, ht⟩)
          unfold spqrFinishKey; dsimp only
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right hgd_nz, ite_eq_left hwt4, hstk, List.headD_cons, ite_eq_right htag_ne]
          simp only [← hstk]; rfl
        by_cases hd100 : s.msgDepth + s.grpDepth < 100
        · have hd_lt608 : dval < 608 := by dsimp only [dval]; omega
          have hd_ne100 : s.msgDepth + s.grpDepth ≠ 100 := by omega
          have hbNOk : BlockAt p (o + 58) (groupNonEndOk (o + 58)) := ite_then_block hbDIte
          have hbNIte : BlockAt p (o + 61)
              (iteCode (.eq t3 t2) (groupOtherWt (o + 62)) groupStartCode (o + 61)) := hbNOk.right
          let MidW (c5 : RAMCfg numRegs) : Prop := Pre c5 ∧ c5.data.regs t3 = (key &&& 7) ∧ c5.data.regs t2 = 3
          have hWt3 : DetB (spec := spec) w M p (o + 58) 3 MidD (execs wt3Pre) (fun _ c5 => MidW c5) 3 :=
            (det_straight (spec := spec) (w := w) (M := M) (p := p) wt3Pre (o + 58) hbNOk.left).mono'
              (fun c4 ⟨⟨_, ht1, _⟩, _, _⟩ => by
                have hlt8 : (key &&& 7) < 8 := key_and_7_lt
                det_simp [wt3Pre, ht1]; and_intros <;> fits_close)
              (fun c4 _ ⟨⟨hc4, ht1, hbs⟩, _, _⟩ _ =>
                ⟨⟨spqrCore_regOnly hc4 (by rfl), by det_simp [wt3Pre, ht1],
                  fun h => smBufSync_avoid (hbs h) (by rfl)⟩,
                 by det_simp [wt3Pre, ht1], by det_simp [wt3Pre]⟩) le_rfl
          have wrapW : ∀ {tW : Nat}, tW + 17 ≤ keyDispStepBound w bs key s - 3 →
              (∃ gW, DetB (spec := spec) w M p (o + 61) 111 MidW gW (fun _ c' => PostK c') tW) →
              ∃ g, DetB (spec := spec) w M p o 183 Pre g (fun _ c' => PostK c')
                (keyDispStepBound w bs key s - 3) := fun {tW} htW hW =>
            wrapDep (by omega) (iteT1 (Pre := MidD) (L := 130) (tB := 3 + tW + 1) hbDIte
              (seqDet (n := 114) (tB := 3 + tW) hWt3 hW (hn := rfl) (ht := le_rfl))
              (fun c4 _ ⟨_, ht2, ht3⟩ => by simp [condHolds, ht2, ht3, hd_lt608])
              (hL := by simp) (ht := le_rfl))
          by_cases hwt3 : (key &&& 7) = 3
          · have hs1_eq : spqrFinishKey bs.length p1 key s =
                { s0 with grpDepth := s0.grpDepth + 1, grpStk := (key >>> 3) :: s0.grpStk } := by
              unfold spqrFinishKey; dsimp only
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right hgd_nz, ite_eq_right (by omega), ite_eq_right hd_ne100]
              simp only [spqrSkipNonEnd, hwt3, ↓reduceIte]; rfl
            have hGS := (groupStartCode_det (spec := spec) (w := w) (M := M) (p := p) (o + 166) (by simpa using ite_then_block hbNIte)
              fp hp x q0 key m0 bs s0 hw hfit rfl hgd_pos (by dsimp only [s0]; omega) hms_len hhi0 hwt3).mono'
              (Pre' := MidW) (Q' := fun _ c' => PostK c') (fun _ h => h.1)
              (fun _ _ _ h => by dsimp only [PostK, p1] at h hs1_eq ⊢; rwa [hs1_eq]) le_rfl
            refine wrapW ?_ (iteT1 hbNIte ⟨_, hGS⟩
              (fun c5 _ ⟨_, ht3, ht2⟩ => by simp [condHolds, ht3, ht2, hwt3]) (hL := by simp) (ht := le_rfl))
            unfold keyDispStepBound; dsimp only; rw [hs1_eq]
            simp [s0, herr, hgd_nz, hwt3]
          · have hbOW : BlockAt p (o + 62) (groupOtherWt (o + 62)) := ite_else_block hbNIte
            by_cases hwt4 : (key &&& 7) = 4
            · have hs1_eq := hwt4_fail hwt4
              have hbPostW : BlockAt p (o + 70)
                  (iteCode (.lt t2 rMode) (groupOtherTailIte (o + 71)) (fusePosChk (o + 127)) (o + 70)) :=
                hbOW.right
              let MidUW (c6 : RAMCfg numRegs) : Prop :=
                SpqrCoreInv w fp hp x bs.length q0 m0 s0
                  c6.queries (Function.update c6.data.regs rMode 0) c6.data.mem ∧ c6.data.regs rMode = 0
              have hUnkW := (unkLookupCode_det (spec := spec) (w := w) (M := M) (p := p) (o + 62) hbOW.left.left fp hp x bs.length q0 key m0 s0
                hw hfit rfl).mono' (Pre' := MidW) (Q' := fun _ c6 => MidUW c6) (fun _ h => h.1)
                (fun _ _ _ ⟨hc', hrm, _, _⟩ => ⟨hc', by rw [hrm, hwt4]; rfl⟩) le_rfl
              let Mid96W (c7 : RAMCfg numRegs) : Prop := MidUW c7 ∧ c7.data.regs t2 = 96
              have hC96W : DetB (spec := spec) w M p (o + 69) 1 MidUW (execs c96_t2) (fun _ c7 => Mid96W c7) 1 :=
                det_const_t hbOW.left.right (fits_64 hw (by decide)) fun c6 ⟨hc6, hrm⟩ =>
                  ⟨⟨spqrCore_upd0_regOnly hc6 (by rfl) (by rfl), by det_simp [hrm]⟩, by det_simp []⟩
              obtain ⟨gTW, hTW0⟩ := keyTailOtherIte_det (spec := spec) (w := w) (M := M) (p := p) (o + 71) (ite_else_block hbPostW) fp hp x q0 0
                m0 bs s0 hw hBlob hfit rfl rfl (by dsimp only [s0]; omega) hce (Or.inl rfl)
              have hTW := hTW0.mono' (Pre' := Mid96W) (Q' := fun _ c' => PostK c') (fun _ h => h.1)
                (fun _ _ _ h => by dsimp only [PostK, p1] at h hs1_eq ⊢; rwa [hs1_eq]) le_rfl
              have hPW := iteF2 (Pre := Mid96W) (L := 95) (tB := 17) hbPostW ⟨_, hTW⟩
                (fun c7 _ ⟨⟨_, hrm⟩, ht2⟩ => by simp [condHolds, ht2, hrm]) (hL := by simp) (ht := le_rfl)
              have hOW := seqDet (n := 103) (tB := 25) ((det_seq hUnkW hC96W (fun _ _ _ h => h)).mono'
                (fun _ h => h) (fun _ _ _ h => h.2) le_rfl) hPW (hn := rfl) (ht := le_rfl)
              refine wrapW ?_ (iteF2 hbNIte hOW
                (fun c5 _ ⟨_, ht3, ht2⟩ => by simp [condHolds, ht3, ht2, hwt3]) (hL := by simp) (ht := le_rfl))
              unfold keyDispStepBound; dsimp only; rw [hs1_eq]; simp [spqrMFail]
            · have hs1_eq : spqrFinishKey bs.length p1 key s =
                  (if 5 < (key &&& 7) then spqrMFail bs.length s0
                   else spqrSkipNonEnd bs.length p1 (key >>> 3) (key &&& 7) s0) := by
                unfold spqrFinishKey; dsimp only
                rw [ite_eq_right (by omega), ite_eq_right (by omega)]
                by_cases h5 : 5 < (key &&& 7)
                · rw [ite_eq_left h5, ite_eq_left h5]
                · rw [ite_eq_right h5, ite_eq_right hgd_nz, ite_eq_right hwt4, ite_eq_right hd_ne100, ite_eq_right h5]
              obtain ⟨gOW, hOW0⟩ := groupOtherWt_det (spec := spec) (w := w) (M := M) (p := p) (o + 62) hbOW fp hp x q0 key m0 bs s0
                hw hBlob hfit herr rfl rfl rfl (by dsimp only [s0]; omega) hce hwt3 hwt4
              have hOW := hOW0.mono' (Pre' := MidW) (Q' := fun _ c' => PostK c') (fun _ h => h.1)
                (fun _ _ _ h => by dsimp only [PostK, p1, s0] at h hs1_eq ⊢; rwa [hs1_eq]) le_rfl
              refine wrapW ?_ (iteF2 hbNIte ⟨_, hOW⟩
                (fun c5 _ ⟨_, ht3, ht2⟩ => by simp [condHolds, ht3, ht2, hwt3]) (hL := by simp) (ht := le_rfl))
              unfold keyDispStepBound; dsimp only [s0]; rw [hs1_eq]
              by_cases he1 : (if 5 < (key &&& 7) then spqrMFail bs.length s0
                  else spqrSkipNonEnd bs.length p1 (key >>> 3) (key &&& 7) s0).err ≠ 0
              · rw [ite_eq_left he1, ite_eq_left he1]
              · rw [ite_eq_right he1, ite_eq_right he1, ite_eq_right hgd_nz, ite_eq_right hwt4, ite_eq_right hwt3]
                split_ifs <;> omega
        · have hd_eq100 : s.msgDepth + s.grpDepth = 100 := by omega
          have hs1_eq : spqrFinishKey bs.length p1 key s = spqrMFail bs.length s0 := by
            by_cases hwt4 : (key &&& 7) = 4
            · exact hwt4_fail hwt4
            · unfold spqrFinishKey; dsimp only
              rw [ite_eq_right (by omega), ite_eq_right (by omega)]
              by_cases h5 : 5 < (key &&& 7)
              · rw [ite_eq_left h5]
              · rw [ite_eq_right h5, ite_eq_right hgd_nz, ite_eq_right hwt4, ite_eq_left hd_eq100]
          refine wrapDep ?_ (iteF2 hbDIte ⟨_, hFailWrap (o + 43) MidD (ite_else_block hbDIte) hs1_eq (fun _ h => h.1.1)⟩
            (fun c4 _ ⟨_, ht2, ht3⟩ => by simp [condHolds, ht2, ht3, dval]; omega) (hL := by simp) (ht := le_rfl))
          unfold keyDispStepBound; dsimp only; rw [hs1_eq]; simp [spqrMFail]
      · have hs1_eq : spqrFinishKey bs.length p1 key s = spqrMFail bs.length s0 := by
          unfold spqrFinishKey; dsimp only; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        refine wrapHi ?_ (iteF2 hbHiIte ⟨_, hFailWrap (o + 23) MidShr (ite_else_block hbHiIte) hs1_eq (fun _ h => h.1.1)⟩
          (fun c3 _ ⟨⟨hc3, _, _⟩, ht2⟩ => by simp [condHolds, ht2, hc3.reg_shift, hhi0, s0])
          (hL := by simp) (ht := le_rfl))
        unfold keyDispStepBound; dsimp only; rw [hs1_eq]; simp [spqrMFail]
    · have hs1_eq : spqrFinishKey bs.length p1 key s = spqrMFail bs.length s0 := by
        unfold spqrFinishKey; dsimp only; rw [ite_eq_left (by omega)]
      refine wrapNE ?_ (iteF2 hbMinIte ⟨_, hFailWrap (o + 5) Mid7 (ite_else_block hbMinIte) hs1_eq (fun _ h => h.1.1)⟩
        (fun c2 _ ⟨⟨_, ht1, _⟩, ht2⟩ => by simp [condHolds, ht2, ht1, hk7]) (hL := by simp) (ht := le_rfl))
      unfold keyDispStepBound; dsimp only; rw [hs1_eq]; simp [spqrMFail]

/-- `keyDisp` (315 instrs): top-level key dispatch + inline 2nd-byte lookahead (`fusePosChk`),
running in `keyDispStepBound w bs key s` steps and establishing `KeyDispPost`. -/
theorem keyDisp_det (o : Nat) (hb : BlockAt p o (keyDisp o))
    {hb0 fp hp x q0 key : Nat} {m0 : Nat → Nat} (bs : Bytes) (s : SpqrMState)
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hfit : Fits w (hp + 9 * bs.length + 3200))
    (hinv : SpqrMInv bs.length s) (herr : s.err = 0) (hlt : s.pos < s.curEnd)
    (hk_lt64 : key < 2 ^ 64) :
    let p1 := s.pos + 1
    let s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
    let s1 := spqrFinishKey bs.length p1 key s
    ∃ g, DetB (spec := spec) w M p o 315
      (fun c =>
        SpqrCoreInv w fp hp x bs.length q0 m0 s0 c.queries c.data.regs c.data.mem ∧
        c.data.regs t1 = key ∧ (p1 < bs.length → SmBufSync w x m0 p1 c))
      g (fun _ c' => KeyDispPost w fp hp x q0 m0 bs s1 c')
      (keyDispStepBound w bs key s) := by
  dsimp only
  set p1 := s.pos + 1
  set s0 : SpqrMState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  have hbIte : BlockAt p (o + 1)
      (iteCode (.lt t2 rAcc) (groupDispBody (o + 2)) (schemaDispBody (o + 186)) (o + 1)) := hb.right
  let Pre (c : RAMCfg numRegs) : Prop :=
    SpqrCoreInv w fp hp x bs.length q0 m0 s0 c.queries c.data.regs c.data.mem ∧
    c.data.regs t1 = key ∧ (p1 < bs.length → SmBufSync w x m0 p1 c)
  let Mid (c1 : RAMCfg numRegs) : Prop := Pre c1 ∧ c1.data.regs t2 = 253
  have hC253 : DetB (spec := spec) w M p o 1 Pre (execs c253_t2) (fun _ c1 => Mid c1) 1 :=
    det_const_t hb.left (fits_64 hw (by decide)) fun c ⟨hc, ht1, hbs⟩ =>
      ⟨⟨spqrCore_regOnly hc (by rfl), by det_simp [ht1], fun h => smBufSync_avoid (hbs h) (by rfl)⟩, by det_simp []⟩
  have hk_ge3 : 3 ≤ keyDispStepBound w bs key s := by unfold keyDispStepBound; dsimp only; split_ifs <;> omega
  by_cases hgd0 : s.grpDepth = 0
  · obtain ⟨gS, hS0⟩ := schemaDispBody_det (spec := spec) (w := w) (M := M) (p := p) (o + 186) (by simpa using ite_then_block hbIte)
      fp hp x q0 key m0 bs s hw hBlob hfit hinv herr hlt hgd0 hk_lt64
    exact seqDet hC253 (iteT1 (Pre := Mid) (L := 314) (tB := keyDispStepBound w bs key s - 2 + 1) hbIte
      ⟨_, hS0.mono' (Pre' := Mid) (fun _ h => h.1) (fun _ _ _ h => h) le_rfl⟩
      (fun c1 _ ⟨⟨hc1, _, _⟩, ht2⟩ => by simp [condHolds, ht2, hc1.reg_acc, encCtx, s0, hgd0]; omega)
      (ht := le_rfl)) (ht := by omega)
  · have hgd_le100 : s.grpDepth ≤ 100 := by have := hinv.depth_le; omega
    obtain ⟨gG, hG0⟩ := groupDispBody_det (spec := spec) (w := w) (M := M) (p := p) (o + 2) (ite_else_block hbIte)
      fp hp x q0 key m0 bs s hw hBlob hfit hinv herr hlt (by omega) hk_lt64
    exact seqDet hC253 (iteF2 (Pre := Mid) (L := 314) (tB := keyDispStepBound w bs key s - 3 + 2) hbIte
      ⟨_, hG0.mono' (Pre' := Mid) (fun _ h => h.1) (fun _ _ _ h => h) le_rfl⟩
      (fun c1 _ ⟨⟨hc1, _, _⟩, ht2⟩ => by simp [condHolds, ht2, hc1.reg_acc, encCtx, s0, hgd0]; omega)
      (ht := le_rfl)) (ht := by omega)

/-- `keyDisp` fallthrough spec (`≤ 27` steps) when `spqrMergeShiftBlock` failed (`s.shift = 63 ∧ 1 < b`). -/
theorem keyDisp_err_zero_det (o : Nat) (hb : BlockAt p o (keyDisp o))
    {fp hp x q0 : Nat} {m0 : Nat → Nat} (bs : Bytes) (s : SpqrMState)
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * bs.length + 3200))
    (hinv : SpqrMInv bs.length s) (herr0 : s.err = 0) :
    let sf := spqrMFail bs.length s
    ∃ g, DetB (spec := spec) w M p o 315
      (fun c =>
        SpqrCoreOrErr w fp hp x bs.length q0 m0 sf c.queries c.data.regs c.data.mem ∧
        c.data.regs t1 = 0)
      g
      (fun _ c' =>
        SpqrCoreOrErr w fp hp x bs.length q0 m0 sf c'.queries c'.data.regs c'.data.mem ∧
        c'.data.regs t2 = 0)
      27 := by
  dsimp only
  set sf := spqrMFail bs.length s
  have hsf_err : sf.err ≠ 0 := by simp [sf, spqrMFail]
  have hctx13 : sf.ctx ≤ 13 := (hinv.ctx_ok herr0).1
  have hbIte : BlockAt p (o + 1)
      (iteCode (.lt t2 rAcc) (groupDispBody (o + 2)) (schemaDispBody (o + 186)) (o + 1)) := hb.right
  let Pre (c : RAMCfg numRegs) : Prop :=
    SpqrCoreOrErr w fp hp x bs.length q0 m0 sf c.queries c.data.regs c.data.mem ∧ c.data.regs t1 = 0
  let PostE (c' : RAMCfg numRegs) : Prop :=
    SpqrCoreOrErr w fp hp x bs.length q0 m0 sf c'.queries c'.data.regs c'.data.mem ∧ c'.data.regs t2 = 0
  let Mid (c1 : RAMCfg numRegs) : Prop := Pre c1 ∧ c1.data.regs t2 = 253
  have hC253 : DetB (spec := spec) w M p o 1 Pre (execs c253_t2) (fun _ c1 => Mid c1) 1 :=
    det_const_t hb.left (fits_64 hw (by decide)) fun c ⟨hc, ht1⟩ =>
      ⟨⟨spqrCoreOrErr_regOnly hc (by rfl), by det_simp [ht1]⟩, by det_simp []⟩
  have hFailSf : ∀ (oF : Nat) (PF : RAMCfg numRegs → Prop), BlockAt p oF spqrFailCode →
      (∀ c, PF c → SpqrCoreOrErr w fp hp x bs.length q0 m0 sf c.queries c.data.regs c.data.mem) →
      DetB (spec := spec) w M p oF 14 PF (execs spqrFailCode) (fun _ c' => PostE c') 14 :=
    fun oF PF hbF hPF => (det_straight (spec := spec) (w := w) (M := M) (p := p) spqrFailCode oF hbF).mono'
      (fun c hP => by
        have hc := hPF c hP; unfold SpqrCoreOrErr at hc; rw [ite_eq_right hsf_err] at hc
        det_simp [spqrFailCode, hc.reg_hp]; and_intros <;> fits_close)
      (fun c _ hP _ => by
        have hc := hPF c hP; unfold SpqrCoreOrErr at hc; rw [ite_eq_right hsf_err] at hc
        obtain ⟨hce', _, _, _, ht2⟩ := spqrFailCode_upd_core hc (fun _ _ => rfl) (by simp [sf, spqrMFail])
        have hsf_idem : spqrMFail bs.length { sf with acc := c.data.mem (hp + 9) } = sf := by
          simp [sf, spqrMFail]
        rw [hsf_idem] at hce'; exact ⟨hce', ht2⟩) le_rfl
  by_cases hgd0 : s.grpDepth = 0
  · have hbSch : BlockAt p (o + 186) (schemaDispBody (o + 186)) := by simpa using ite_then_block hbIte
    have hbPost : BlockAt p (o + 208)
        (iteCode (.lt t2 rMode) (keyTailSchema (o + 209)) (fusePosChk (o + 277)) (o + 208)) := hbSch.right
    have hbTail : BlockAt p (o + 209) (keyTailSchema (o + 209)) := ite_else_block hbPost
    have hbTailIte : BlockAt p (o + 210)
        (iteCode (.eq rMode t3) (keyTailOtherIte (o + 211)) keyStartGroup0 (o + 210)) := hbTail.right
    have hbOther : BlockAt p (o + 211) (keyTailOtherIte (o + 211)) := ite_else_block hbTailIte
    let Mid126 (c2 : RAMCfg numRegs) : Prop := Pre c2 ∧ c2.data.regs t2 = 126
    have hC126 : DetB (spec := spec) w M p (o + 186) 1 Mid (execs c126_t2) (fun _ c2 => Mid126 c2) 1 :=
      det_const_t hbSch.left.left.left (fits_64 hw (by decide)) fun c1 ⟨⟨hc1, ht1⟩, _⟩ =>
        ⟨⟨spqrCoreOrErr_regOnly hc1 (by rfl), by det_simp [ht1]⟩, by det_simp []⟩
    have hHit : DetB (spec := spec) w M p (o + 205) 2 Mid126 (execs tblHitCode) (fun _ c3 => Pre c3) 2 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p) tblHitCode (o + 205)
        (ite_then_block hbSch.left.left.right)).mono'
        (fun c2 ⟨⟨hc2, ht1⟩, _⟩ => by
          unfold SpqrCoreOrErr at hc2; rw [ite_eq_right hsf_err] at hc2
          have hr20 : rowOf s.ctx (s.slots 81) ≤ 20 := rowOf_le_twenty hctx13
          have hAcc := hc2.reg_acc; simp only [encCtx, sf, spqrMFail, hgd0, ↓reduceIte] at hAcc
          det_simp [tblHitCode, hAcc, ht1]; fits_close)
        (fun c2 _ ⟨⟨hc2, ht1⟩, _⟩ _ => by
          unfold SpqrCoreOrErr at hc2; rw [ite_eq_right hsf_err] at hc2
          have hr20 : rowOf s.ctx (s.slots 81) ≤ 20 := rowOf_le_twenty hctx13
          have hAcc := hc2.reg_acc; simp only [encCtx, sf, spqrMFail, hgd0, ↓reduceIte] at hAcc
          have hcell0 : c2.data.mem ((hp + 400 + 3 * bs.length) + 128 * rowOf s.ctx (s.slots 81) + 0) = 0 := by
            rw [hc2.tbl_rel.key_cells _ 0 hr20 (by decide)]; rfl
          have hk := execs_avoidRegs [regHp, regFp, rW, rMask, rEnd, rPos, rDepth, rAcc, rShift, t1] tblHitCode c2 (by rfl)
          have hm : (execs tblHitCode c2).data.mem = c2.data.mem := execs_noStore tblHitCode c2 (by rfl)
          refine ⟨?_, (hk t1 (by decide)).trans ht1⟩
          unfold SpqrCoreOrErr; rw [ite_eq_right hsf_err, hm]
          exact spqrCore_sameMem hc2 (execs_queries tblHitCode c2) hm
            (hk regHp (by decide)) (hk regFp (by decide)) (hk rW (by decide)) (hk rMask (by decide))
            ((hk rEnd (by decide)).trans hc2.reg_end) ((hk rPos (by decide)).trans hc2.reg_pos)
            ((hk rDepth (by decide)).trans hc2.reg_depth)
            (by det_simp [tblHitCode, hAcc, ht1, hcell0, encMT, sf, spqrMFail])
            ((hk rAcc (by decide)).trans hc2.reg_acc) ((hk rShift (by decide)).trans hc2.reg_shift)
            (hSaved := hc2.saved_ctx) (hMsg := hc2.msg_stk) (hGrp := hc2.grp_stk)) le_rfl
    have hLkp := iteT1 (Pre := Mid126) (L := 20) (tB := 3) hbSch.left.left.right ⟨_, hHit⟩
      (fun c2 _ ⟨⟨_, ht1⟩, ht2⟩ => by simp [condHolds, ht1, ht2]) (ht := le_rfl)
    let Mid96 (c4 : RAMCfg numRegs) : Prop := Pre c4 ∧ c4.data.regs t2 = 96
    have hC96 : DetB (spec := spec) w M p (o + 207) 1 Pre (execs c96_t2) (fun _ c4 => Mid96 c4) 1 :=
      det_const_t hbSch.left.right (fits_64 hw (by decide)) fun c3 ⟨hc3, ht1⟩ =>
        ⟨⟨spqrCoreOrErr_regOnly hc3 (by rfl), by det_simp [ht1]⟩, by det_simp []⟩
    let MidT3 (c5 : RAMCfg numRegs) : Prop := Pre c5 ∧ c5.data.regs t3 = 1
    have hC1 : DetB (spec := spec) w M p (o + 209) 1 Mid96 (execs c1_t3) (fun _ c5 => MidT3 c5) 1 :=
      det_const_t hbTail.left (fits_64 hw (by decide)) fun c4 ⟨⟨hc4, ht1⟩, _⟩ =>
        ⟨⟨spqrCoreOrErr_regOnly hc4 (by rfl), by det_simp [ht1]⟩, by det_simp []⟩
    have hOth := iteT1 (Pre := MidT3) (L := 55) (tB := 15) hbOther
      ⟨_, hFailSf (o + 252) MidT3 (ite_then_block hbOther) (fun _ h => h.1.1)⟩
      (fun c5 _ ⟨⟨hc5, _⟩, _⟩ => by
        unfold SpqrCoreOrErr at hc5; rw [ite_eq_right hsf_err] at hc5
        simp [condHolds, hc5.reg_mode, hc5.reg_shift, encMT, sf, spqrMFail]) (hL := by simp) (ht := le_rfl)
    have hTI := iteF2 (Pre := MidT3) (L := 66) (tB := 17) hbTailIte hOth
      (fun c5 _ ⟨⟨hc5, _⟩, ht3⟩ => by
        unfold SpqrCoreOrErr at hc5; rw [ite_eq_right hsf_err] at hc5
        simp [condHolds, hc5.reg_mode, ht3, encMT, sf, spqrMFail]) (hL := by simp) (ht := le_rfl)
    have hPI := iteF2 (Pre := Mid96) (L := 107) (tB := 20) hbPost
      (seqDet (n := 67) (tB := 18) hC1 hTI (hn := rfl) (ht := le_rfl))
      (fun c4 _ ⟨⟨hc4, _⟩, ht2⟩ => by
        unfold SpqrCoreOrErr at hc4; rw [ite_eq_right hsf_err] at hc4
        simp [condHolds, ht2, hc4.reg_mode, encMT, sf, spqrMFail]) (hL := by simp) (ht := le_rfl)
    obtain ⟨g1, h1⟩ := seqDet (n := 21) (tB := 4) hC126 hLkp (hn := by omega) (ht := le_rfl)
    have hSch := seqDet (n := 129) (tB := 25) ((det_seq h1 hC96 (fun _ _ _ h => h)).mono'
      (fun _ h => h) (fun _ _ _ h => h.2) le_rfl) hPI (hn := rfl) (ht := le_rfl)
    exact seqDet hC253 (iteT1 (Pre := Mid) (L := 314) (tB := 26) hbIte hSch
      (fun c1 _ ⟨⟨hc1, _⟩, ht2⟩ => by
        unfold SpqrCoreOrErr at hc1; rw [ite_eq_right hsf_err] at hc1
        simp [condHolds, ht2, hc1.reg_acc, encCtx, sf, spqrMFail, hgd0]; omega)
      (hL := by simp) (ht := le_rfl)) (ht := by omega)
  · have hgd_pos : 0 < s.grpDepth := by omega
    have hgd_le100 : s.grpDepth ≤ 100 := by have := hinv.depth_le; omega
    have hglen := hinv.grp_len
    rcases hstk : s.grpStk with _ | ⟨gTop, _⟩
    · rw [hstk] at hglen; simp at hglen; omega
    obtain ⟨hg1, _⟩ := hinv.grp_tags gTop (by rw [hstk]; exact List.Mem.head _)
    have hexp_pos : 0 < ((gTop <<< 3) ||| 4) := by rw [tag_shl3_or4]; omega
    have hbGrp : BlockAt p (o + 2) (groupDispBody (o + 2)) := ite_else_block hbIte
    have hbDI : BlockAt p (o + 4)
        (iteCode (.eq t1 t2) (groupNotEnd (o + 5)) (endGroupMatch (o + 175)) (o + 4)) := hbGrp.right
    have hbNE : BlockAt p (o + 5) (groupNotEnd (o + 5)) := ite_else_block hbDI
    have hbMin : BlockAt p (o + 6)
        (iteCode (.lt t2 t1) spqrFailCode (grpHi32Check (o + 22)) (o + 6)) := hbNE.right
    let MidTop (c2 : RAMCfg numRegs) : Prop := Pre c2 ∧ 0 < c2.data.regs t2
    have hLoad : DetB (spec := spec) w M p (o + 2) 2 Mid (execs grpLoadTop) (fun _ c2 => MidTop c2) 2 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p) grpLoadTop (o + 2) hbGrp.left).mono'
        (fun c1 ⟨⟨hc1, _⟩, _⟩ => by
          unfold SpqrCoreOrErr at hc1; rw [ite_eq_right hsf_err] at hc1
          have hAcc := hc1.reg_acc; simp only [encCtx, sf, spqrMFail, hgd0, ↓reduceIte] at hAcc
          det_simp [grpLoadTop, hc1.reg_hp, hAcc]; fits_close)
        (fun c1 _ ⟨⟨hc1, ht1⟩, _⟩ _ => by
          have hc1' := hc1; unfold SpqrCoreOrErr at hc1'; rw [ite_eq_right hsf_err] at hc1'
          have hAcc := hc1'.reg_acc; simp only [encCtx, sf, spqrMFail, hgd0, ↓reduceIte] at hAcc
          have htop : c1.data.mem (hp + (152 + s.grpDepth)) = ((gTop <<< 3) ||| 4) := by
            have hg := hc1'.grp_stk s.grpDepth hgd_pos le_rfl; dsimp only [sf, spqrMFail] at hg
            rw [Nat.sub_self, hstk, List.getD_cons_zero] at hg
            rwa [show hp + (152 + s.grpDepth) = hp + 152 + s.grpDepth by omega]
          exact ⟨⟨spqrCoreOrErr_regOnly hc1 (by rfl), by det_simp [grpLoadTop, ht1]⟩,
            by det_simp [grpLoadTop, hc1'.reg_hp, hAcc, htop]; exact hexp_pos⟩) le_rfl
    let Mid7 (c3 : RAMCfg numRegs) : Prop := Pre c3 ∧ c3.data.regs t2 = 7
    have hC7 : DetB (spec := spec) w M p (o + 5) 1 MidTop (execs c7_t2) (fun _ c3 => Mid7 c3) 1 :=
      det_const_t hbNE.left (fits_64 hw (by decide)) fun c2 ⟨⟨hc2, ht1⟩, _⟩ =>
        ⟨⟨spqrCoreOrErr_regOnly hc2 (by rfl), by det_simp [ht1]⟩, by det_simp []⟩
    have hMI := iteF2 (Pre := Mid7) (L := 168) (tB := 16) hbMin
      ⟨_, hFailSf (o + 7) Mid7 (ite_else_block hbMin) (fun _ h => h.1.1)⟩
      (fun c3 _ ⟨⟨_, ht1⟩, ht2⟩ => by simp [condHolds, ht2, ht1]) (hL := by simp) (ht := le_rfl)
    have hDI := iteF2 (Pre := MidTop) (L := 181) (tB := 19) hbDI
      (seqDet (n := 169) (tB := 17) hC7 hMI (hn := rfl) (ht := le_rfl))
      (fun c2 _ ⟨⟨_, ht1⟩, ht2_pos⟩ => by simp [condHolds, ht1]; omega) (hL := by simp) (ht := le_rfl)
    have hGrp := seqDet (n := 183) (tB := 21) hLoad hDI (hn := rfl) (ht := le_rfl)
    exact seqDet hC253 (iteF2 (Pre := Mid) (L := 314) (tB := 23) hbIte hGrp
      (fun c1 _ ⟨⟨hc1, _⟩, ht2⟩ => by
        unfold SpqrCoreOrErr at hc1; rw [ite_eq_right hsf_err] at hc1
        simp [condHolds, ht2, hc1.reg_acc, encCtx, sf, spqrMFail, hgd0]; omega)
      (hL := by simp) (ht := le_rfl)) (ht := by omega)

end KeyDetProofs

end Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseKeyDet
