/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesIte
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrCore
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParsePost

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT loopT_zero loopT_succ)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (det_param)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length fits_64)
open Computational.Proofs.WordRAM.Compile.Templates.SignalMsgParse (rW rMask rPtr rBuf rRem
  rEnd rPos rDepth rMode rAcc rShift t1 t2 t3 det_mono_len ite_true_det1 ite_false_detP)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore (blkSplit detLiftEx
  detMonoEx detParamEx detParamWit detSeqEx detVacEx execs_avoidRegs)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesIte (iteElseBlk iteFalse
  iteFalseNil iteThenBlk iteTrue iteTrueNil)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrCore (SliceChain_of_agree
  spqrCore_regOnly)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes (SliceRef FlatPqState
  readDirAt readLinkAt slotsToFlat SpqrMState spqrMInit spqrMRunAux spqrMDecode rSpqrOk
  SliceChain FlatSpqrSlots SpqrParseMPost)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse (rHpBase OrderedEnds
  ValidMsgTiers SpqrMInv det_loopBlock rowOf rowOf_le_twenty encMT encMT_eq_zero_iff encCtx
  isV1ScalarSlot SpqrV1MemRel SpqrCoreInv SliceChain_upd_out postChk postErr postNorm95Pre
  postNorm95Clr postNormSet1 postNorm95Ite postNorm95 postNorm99Pre postNorm99Clr postNorm99Ite
  postNorm99 postProtect postLoop82Init postLoop82Pre postLoop82Clr postLoop82Ite postLoop82Adv
  postLoop82Body postLoop82Lp postLoop82 postGenGt1 postOkPre postOkGenIte postFinOk postOkBody
  postTopIte spqrPostCheck postNorm95Clr_length postNormSet1_length postNorm99Clr_length
  postErr_length postOkBody_length)

/-! ## 1. Existential `DetB` sequencing & bitwise/slot helpers -/

section Helpers

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

theorem seq_ex {o la lb l tA tB t : Nat} {Pre Mid Post : RAMCfg numRegs → Prop}
    (hA : ∃ gA, DetB (spec := spec) w M p o la Pre gA (fun _ c' => Mid c') tA)
    (hB : ∃ gB, DetB (spec := spec) w M p (o + la) lb Mid gB (fun _ c'' => Post c'') tB)
    (hl : la + lb = l := by simp; try omega) (ht : tA + tB ≤ t := by omega) :
    ∃ g, DetB (spec := spec) w M p o l Pre g (fun _ c'' => Post c'') t :=
  detSeqEx hA hB rfl hl ht

theorem param_ex {α : Type} {o l t : Nat} {Pre : RAMCfg numRegs → Prop}
    {Post : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (f : RAMCfg numRegs → α)
    (h : ∀ v, ∃ g, DetB (spec := spec) w M p o l (fun c => Pre c ∧ f c = v) g Post t) :
    ∃ g, DetB (spec := spec) w M p o l Pre g Post t :=
  det_param Pre f (fun v c => Pre c ∧ f c = v) Post (fun _ hp => ⟨hp, rfl⟩)
    (fun v => let ⟨g, hg⟩ := h v; ⟨g, hg.mono' (fun _ hp => hp) (fun _ _ _ hq _ => hq) le_rfl⟩)

theorem blk_split {o oB : Nat} {a b : List (RAMInstr numRegs)}
    (hb : BlockAt p o (a ++ b)) (ho : o + a.length = oB := by simp; try omega) :
    BlockAt p o a ∧ BlockAt p oB b :=
  blkSplit hb ho

private theorem or_pos_left {a b : Nat} (ha : 0 < a) : 0 < a ||| b := by
  by_contra h0; have hz : a ||| b = 0 := by omega
  rw [Nat.or_eq_zero_iff] at hz; omega

private theorem encMT_le_bound {topEnd auxBase : Nat} {s : SpqrMState} (hinv : SpqrMInv topEnd s)
    (haux : 400 ≤ auxBase) : encMT auxBase s ≤ auxBase + 2600 := by
  have hm3 : SpqrStateParse.encMTMode3 auxBase s.target s.nextVarTag ≤ auxBase + 2600 := by
    have := hinv.var_tag.2; unfold SpqrStateParse.encMTMode3; split_ifs <;> omega
  have ht := hinv.mt_ok; unfold SpqrStateParse.ValidModeTarget at ht
  have hlc := hinv.link_cnt.1
  have ht4 : s.mode = 4 → s.target ≤ 101 := fun h => by have := ht.2.2.2.1 h; omega
  have ht7 : s.mode = 7 → s.target ≤ 93 := fun h => by have := ht.2.2.2.2.2.2.1 h; omega
  unfold encMT; split_ifs <;> first | exact hm3 | omega

private theorem slotsToFlat_ext {s1 s2 : Nat → Nat} {ep epo dp : List SliceRef}
    (hvn : ∀ k, 1 ≤ k → k ≤ 8 → s1 k = s2 k)
    (hch : ∀ k, 10 ≤ k → k ≤ 67 → s1 k = s2 k)
    (h80 : s1 80 = s2 80) (h81 : s1 81 = s2 81)
    (hscal : ∀ k, isV1ScalarSlot k → s1 k = s2 k)
    (h95 : s1 95 = s2 95) (h99 : s1 99 = s2 99) :
    slotsToFlat s1 ep epo dp = slotsToFlat s2 ep epo dp := by
  have hd : ∀ base, 20 ≤ base → base + 5 ≤ 67 → readDirAt s1 base = readDirAt s2 base := fun b h1 h2 => by
    simp (discharger := omega) only [readDirAt, hch]
  have hl : ∀ base, 20 ≤ base → base + 11 ≤ 67 → readLinkAt s1 base = readLinkAt s2 base := fun b h1 h2 => by
    simp (discharger := omega) only [readLinkAt, hd]
  have hsc : ∀ k, 82 ≤ k ∧ k ≤ 94 ∨ k = 96 ∨ k = 100 ∨ k = 101 ∨ k = 103 → s1 k = s2 k :=
    fun k hk => hscal k hk
  simp (discharger := decide) only [slotsToFlat, hvn, hch, hl, h80, h81, hsc, h95, h99]

end Helpers

/-! ## 2. `spqrPostCheck_det`: validity check, V1 generation normalization, and epilogue -/

section PostCheck

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-- Loop-exit error state matching `SpqrStateParseKeyDet.SpqrErrInv`. -/
structure SpqrErrInvLocal (w fp hp topEnd q0 : Nat) (m0 : Nat → Nat)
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

@[expose] def SpqrCoreOrErrLocal (w fp hp x topEnd q0 : Nat) (m0 : Nat → Nat) (s : SpqrMState)
    (queries : Nat) (regs : Fin numRegs → Nat) (mem : Nat → Nat) : Prop :=
  if s.err = 0 then SpqrCoreInv w fp hp x topEnd q0 m0 s queries regs mem
  else SpqrErrInvLocal w fp hp topEnd q0 m0 queries regs mem

/-- Post-normalization invariant right before `postFinOk`. -/
private structure PostNormInv (fp hp hpDyn x q0 : Nat) (m0 : Nat → Nat) (bs : Bytes)
    (s : SpqrMState) (queries : Nat) (regs : Fin numRegs → Nat) (mem : Nat → Nat) : Prop where
  queries_eq : queries = q0
  reg_hp     : regs regHp = hp
  reg_fp     : regs regFp = hpDyn
  hp_dyn_lo  : hp + 256 ≤ hpDyn
  hp_dyn_hi  : hpDyn ≤ hp + 256 + 3 * bs.length
  mem_low    : ∀ a, a < hp → mem a = m0 a
  fp_slot    : mem (hp + 115) = fp
  x1_slot    : mem (hp + 117) = x + 1
  vn_slots   : ∀ k, 1 ≤ k → k ≤ 8 → mem (hp + k) = s.slots k
  ch_slots   : ∀ k, 10 ≤ k → k ≤ 67 → mem (hp + k) = s.slots k
  slot80     : mem (hp + 80) = s.slots 80
  slot81     : mem (hp + 81) = s.slots 81
  scalars    : ∀ k, isV1ScalarSlot k → mem (hp + k) = s.slots k
  slot95     : mem (hp + 95) = s.slots 95
  slot99     : mem (hp + 99) = s.slots 99
  sc97       : SliceChain mem (hp + 256) hpDyn (mem (hp + 97)) s.encPtsRev
  sc98       : SliceChain mem (hp + 256) hpDyn (mem (hp + 98)) s.encPolysRev
  sc102      : SliceChain mem (hp + 256) hpDyn (mem (hp + 102)) s.decPtsRev

private theorem postNormInv_gen1 {w fp hp x q0 : Nat} {m0 : Nat → Nat} {bs : Bytes}
    {s : SpqrMState} {queries : Nat} {regs : Fin numRegs → Nat} {mem : Nat → Nat}
    (hinv : SpqrMInv bs.length s)
    (hc : SpqrCoreInv w fp hp x bs.length q0 m0 s queries regs mem)
    (hpos : s.pos = bs.length) (hgen1 : mem hp = 1) :
    PostNormInv fp hp (regs regFp) x q0 m0 bs s queries regs mem := by
  have h95p : mem (hp + 95) = s.slots 95 ∧
      SliceChain mem (hp + 256) (regs regFp) (mem (hp + 97)) s.encPtsRev ∧
      SliceChain mem (hp + 256) (regs regFp) (mem (hp + 98)) s.encPolysRev := by
    have := hinv.v1_flags.2.1
    rcases (show s.slots 95 = 1 ∨ s.slots 95 = 0 by omega) with h1 | h0
    · obtain ⟨h, c1, c2⟩ := hc.v1_rel.enc_on h1; exact ⟨by rw [h, hgen1, h1], c1, c2⟩
    · obtain ⟨h, c1, c2⟩ := (hc.v1_rel.enc_off h0).2 hgen1; obtain ⟨_, z1, z2⟩ := hinv.enc_zero h0
      exact ⟨by rw [h, h0], z1.symm ▸ c1, z2.symm ▸ c2⟩
  have h99p : mem (hp + 99) = s.slots 99 ∧
      SliceChain mem (hp + 256) (regs regFp) (mem (hp + 102)) s.decPtsRev := by
    have := hinv.v1_flags.2.2.1
    rcases (show s.slots 99 = 1 ∨ s.slots 99 = 0 by omega) with h1 | h0
    · obtain ⟨h, c3⟩ := hc.v1_rel.dec_on h1; exact ⟨by rw [h, hgen1, h1], c3⟩
    · obtain ⟨h, c3⟩ := (hc.v1_rel.dec_off h0).2 hgen1; obtain ⟨_, z3⟩ := hinv.dec_zero h0
      exact ⟨by rw [h, h0], z3.symm ▸ c3⟩
  exact
    { queries_eq := hc.queries_eq, reg_hp := hc.reg_hp, reg_fp := rfl
      hp_dyn_lo := hc.hp_dyn_lo, hp_dyn_hi := hpos ▸ hc.hp_dyn_hi, mem_low := hc.mem_low
      fp_slot := hc.fp_slot, x1_slot := hc.x1_slot, vn_slots := hc.vn_slots, ch_slots := hc.ch_slots
      slot80 := hc.v1_rel.slot80, slot81 := hc.v1_rel.slot81
      scalars := fun k hk => by
        have hk_rng : 82 ≤ k ∧ k ≤ 103 := by unfold isV1ScalarSlot at hk; omega
        have hle := hc.v1_rel.stamps_le k hk_rng.1 hk_rng.2
        obtain ⟨heq, hlt⟩ := hc.v1_rel.scalars k hk
        by_cases hst : mem (hp + 49 + k) = mem hp
        · exact heq hst
        · obtain ⟨hs0, hm0⟩ := hlt (by omega); rw [hm0 hgen1, hs0]
      slot95 := h95p.1, slot99 := h99p.1, sc97 := h95p.2.1, sc98 := h95p.2.2, sc102 := h99p.2 }

private theorem postErr_det (o : Nat) (hb : BlockAt p o postErr)
    (fp hp x topEnd q0 : Nat) (m0 : Nat → Nat) (bs : Bytes)
    (htop : topEnd = bs.length) (hnone : spqrMDecode bs = none)
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * bs.length + 3200)) :
    DetB (spec := spec) w M p o 7
      (fun c => c.queries = q0 ∧ c.data.regs regHp = hp ∧
        hp + 256 ≤ c.data.regs regFp ∧ c.data.regs regFp ≤ hp + 256 + 3 * topEnd ∧
        (∀ a, a < hp → c.data.mem a = m0 a) ∧ c.data.mem (hp + 115) = fp)
      (execs postErr)
      (fun _ c' => c'.data.regs rHpBase = hp ∧ SpqrParseMPost fp hp x q0 m0 bs c') 7 := by
  subst htop; det_blk hb [postErr, rHpBase, rSpqrOk, SpqrParseMPost, hnone]

private theorem postFinOk_det (o : Nat) (hb : BlockAt p o postFinOk)
    (fp hp hpDyn x q0 : Nat) (m0 : Nat → Nat) (bs : Bytes) (s : SpqrMState)
    (hsome : spqrMDecode bs = some (slotsToFlat s.slots s.encPtsRev s.encPolysRev s.decPtsRev))
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * bs.length + 3200)) :
    DetB (spec := spec) w M p o 11
      (fun c => PostNormInv fp hp hpDyn x q0 m0 bs s c.queries c.data.regs c.data.mem)
      (execs postFinOk)
      (fun _ c' => c'.data.regs rHpBase = hp ∧ SpqrParseMPost fp hp x q0 m0 bs c') 11 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) postFinOk o hb).mono'
    (fun c hc => by det_simp [postFinOk, hc.reg_hp]; and_intros <;> fits_close)
    (fun c _ ⟨hq, hH, hF, hlo, hhi, hmem, h115, h117, hvn, hch, h80, h81, hscal, h95, h99,
        hsc97, hsc98, hsc102⟩ _ => by
      have h115' : (if hp + 115 = hp then x + 1 else c.data.mem (hp + 115)) = fp := by
        rw [ite_eq_right (by omega)]; exact h115
      det_simp [postFinOk, rHpBase, rSpqrOk, SpqrParseMPost, hsome, hq, hH, hF, h117, h115']
      refine ⟨fun a ha => by rw [ite_eq_right (by omega)]; exact hmem a ha, hlo, hhi,
        Function.update_self .., s.encPtsRev, s.encPolysRev, s.decPtsRev, ?_,
        by rw [Function.update_of_ne (by omega)]; exact SliceChain_upd_out (Or.inl (by omega)) hsc97,
        by rw [Function.update_of_ne (by omega)]; exact SliceChain_upd_out (Or.inl (by omega)) hsc98,
        by rw [Function.update_of_ne (by omega)]; exact SliceChain_upd_out (Or.inl (by omega)) hsc102⟩
      exact slotsToFlat_ext
        (fun k h1 h2 => by rw [Function.update_of_ne (by omega)]; exact hvn k h1 h2)
        (fun k h1 h2 => by rw [Function.update_of_ne (by omega)]; exact hch k h1 h2)
        (by rw [Function.update_of_ne (by omega)]; exact h80)
        (by rw [Function.update_of_ne (by omega)]; exact h81)
        (fun k hk => by have : 82 ≤ k ∧ k ≤ 103 := by unfold isV1ScalarSlot at hk; omega
                        rw [Function.update_of_ne (by omega)]; exact hscal k hk)
        (by rw [Function.update_of_ne (by omega)]; exact h95)
        (by rw [Function.update_of_ne (by omega)]; exact h99)) le_rfl

/-- Shared header predicate for `postNorm95_det` / `postNorm99_det` / `postLoop82_det`. -/
private def PostRegs (hp rfp gen q_in : Nat) (c : RAMCfg numRegs) : Prop :=
  c.queries = q_in ∧ c.data.regs regHp = hp ∧ c.data.regs regFp = rfp ∧
  c.data.regs t1 = gen ∧ c.data.regs t3 = 0

private theorem postNorm95_det (o : Nat) (hb : BlockAt p o (postNorm95 o))
    (bs : Bytes) (hp hpDyn gen q_in rfp_in : Nat) (s : SpqrMState) (m_in : Nat → Nat)
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * bs.length + 3200)) (hinv : SpqrMInv bs.length s) :
    ∃ g, DetB (spec := spec) w M p o 14
      (fun c => PostRegs hp rfp_in gen q_in c ∧ c.data.mem = m_in ∧
        (s.slots 95 = 1 → m_in (hp + 95) = gen ∧
          SliceChain m_in (hp + 256) hpDyn (m_in (hp + 97)) s.encPtsRev ∧
          SliceChain m_in (hp + 256) hpDyn (m_in (hp + 98)) s.encPolysRev) ∧
        (s.slots 95 = 0 → m_in (hp + 95) < gen))
      g
      (fun _ c' => PostRegs hp rfp_in gen q_in c' ∧ c'.data.mem (hp + 95) = s.slots 95 ∧
        SliceChain c'.data.mem (hp + 256) hpDyn (c'.data.mem (hp + 97)) s.encPtsRev ∧
        SliceChain c'.data.mem (hp + 256) hpDyn (c'.data.mem (hp + 98)) s.encPolysRev ∧
        (∀ a, a ≠ hp + 95 → a ≠ hp + 97 → a ≠ hp + 98 → c'.data.mem a = m_in a)) 12 := by
  obtain ⟨hbPre, hbIte⟩ := blk_split (oB := o + 3) hb
  let Pre (c : RAMCfg numRegs) : Prop := PostRegs hp rfp_in gen q_in c ∧ c.data.mem = m_in ∧
    (s.slots 95 = 1 → m_in (hp + 95) = gen ∧
      SliceChain m_in (hp + 256) hpDyn (m_in (hp + 97)) s.encPtsRev ∧
      SliceChain m_in (hp + 256) hpDyn (m_in (hp + 98)) s.encPolysRev) ∧
    (s.slots 95 = 0 → m_in (hp + 95) < gen)
  let Mid (c1 : RAMCfg numRegs) : Prop := Pre c1 ∧ c1.data.regs t2 = hp + 95 ∧ c1.data.regs rShift = m_in (hp + 95)
  let Post (c' : RAMCfg numRegs) : Prop := PostRegs hp rfp_in gen q_in c' ∧ c'.data.mem (hp + 95) = s.slots 95 ∧
    SliceChain c'.data.mem (hp + 256) hpDyn (c'.data.mem (hp + 97)) s.encPtsRev ∧
    SliceChain c'.data.mem (hp + 256) hpDyn (c'.data.mem (hp + 98)) s.encPolysRev ∧
    (∀ a, a ≠ hp + 95 → a ≠ hp + 97 → a ≠ hp + 98 → c'.data.mem a = m_in a)
  have dPre : ∃ g, DetB (spec := spec) w M p o 3 Pre g (fun _ c1 => Mid c1) 3 := by
    det_blk hbPre [postNorm95Pre, Pre, Mid] unfolding [PostRegs]
  have h95_le := hinv.v1_flags.2.1
  rcases (show s.slots 95 = 1 ∨ s.slots 95 = 0 by omega) with hs95 | hs0
  · have dT : ∃ g, DetB (spec := spec) w M p (o + 12) 2 Mid g (fun _ c' => Post c') 2 :=
      ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) postNormSet1 (o + 12) (iteThenBlk hbIte)).mono'
        (fun _ _ => by det_simp [postNormSet1]; fits_close)
        (fun c1 _ ⟨⟨⟨hq, hH, hF, ht1, ht3⟩, hm, hon, _⟩, ht2, _⟩ _ => by
          obtain ⟨_, hsc1, hsc2⟩ := hon hs95
          det_simp [Post, PostRegs, postNormSet1, hq, hm, hH, hF, ht1, ht2, ht3, hs95]
          exact ⟨by rw [ite_eq_right (by omega)]; exact SliceChain_upd_out (Or.inl (by omega)) hsc1,
            by rw [ite_eq_right (by omega)]; exact SliceChain_upd_out (Or.inl (by omega)) hsc2,
            fun a ha _ _ => ite_eq_right ha⟩) le_rfl⟩
    exact seq_ex (l := 14) (t := 12) dPre (iteTrue (L := 11) hbIte dT
      (fun _ _ ⟨⟨⟨_, _, _, ht1, _⟩, _, hon, _⟩, _, hrs⟩ => by simp [condHolds, hrs, ht1, (hon hs95).1])
      (fun _ _ h => h))
  · obtain ⟨_, he1, he2⟩ := hinv.enc_zero hs0
    have dE : ∃ g, DetB (spec := spec) w M p (o + 4) 7 Mid g (fun _ c' => Post c') 7 := by
      det_blk (iteElseBlk hbIte) [postNorm95Clr, Pre, Mid, Post, hs0, he1, he2, SliceChain] unfolding [PostRegs]
    exact seq_ex (l := 14) (t := 12) dPre (iteFalse (L := 11) hbIte (fun _ _ h => h) dE
      (fun _ _ ⟨⟨⟨_, _, _, ht1, _⟩, _, _, hoff⟩, _, hrs⟩ => by simp [condHolds, hrs, ht1, ne_of_lt (hoff hs0)])
      (fun _ _ h => h))

private theorem postNorm99_det (o : Nat) (hb : BlockAt p o (postNorm99 o))
    (bs : Bytes) (hp hpDyn gen q_in rfp_in : Nat) (s : SpqrMState) (m_in : Nat → Nat)
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * bs.length + 3200)) (hinv : SpqrMInv bs.length s) :
    ∃ g, DetB (spec := spec) w M p o 11
      (fun c => PostRegs hp rfp_in gen q_in c ∧ c.data.mem = m_in ∧
        (s.slots 99 = 1 → m_in (hp + 99) = gen ∧
          SliceChain m_in (hp + 256) hpDyn (m_in (hp + 102)) s.decPtsRev) ∧
        (s.slots 99 = 0 → m_in (hp + 99) < gen))
      g
      (fun _ c' => PostRegs hp rfp_in gen q_in c' ∧ c'.data.mem (hp + 99) = s.slots 99 ∧
        SliceChain c'.data.mem (hp + 256) hpDyn (c'.data.mem (hp + 102)) s.decPtsRev ∧
        (∀ a, a ≠ hp + 99 → a ≠ hp + 102 → c'.data.mem a = m_in a)) 9 := by
  obtain ⟨hbPre, hbIte⟩ := blk_split (oB := o + 3) hb
  let Pre (c : RAMCfg numRegs) : Prop := PostRegs hp rfp_in gen q_in c ∧ c.data.mem = m_in ∧
    (s.slots 99 = 1 → m_in (hp + 99) = gen ∧ SliceChain m_in (hp + 256) hpDyn (m_in (hp + 102)) s.decPtsRev) ∧
    (s.slots 99 = 0 → m_in (hp + 99) < gen)
  let Mid (c1 : RAMCfg numRegs) : Prop := Pre c1 ∧ c1.data.regs t2 = hp + 99 ∧ c1.data.regs rShift = m_in (hp + 99)
  let Post (c' : RAMCfg numRegs) : Prop := PostRegs hp rfp_in gen q_in c' ∧ c'.data.mem (hp + 99) = s.slots 99 ∧
    SliceChain c'.data.mem (hp + 256) hpDyn (c'.data.mem (hp + 102)) s.decPtsRev ∧
    (∀ a, a ≠ hp + 99 → a ≠ hp + 102 → c'.data.mem a = m_in a)
  have dPre : ∃ g, DetB (spec := spec) w M p o 3 Pre g (fun _ c1 => Mid c1) 3 := by
    det_blk hbPre [postNorm99Pre, Pre, Mid] unfolding [PostRegs]
  have h99_le := hinv.v1_flags.2.2.1
  rcases (show s.slots 99 = 1 ∨ s.slots 99 = 0 by omega) with hs99 | hs0
  · have dT : ∃ g, DetB (spec := spec) w M p (o + 9) 2 Mid g (fun _ c' => Post c') 2 :=
      ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) postNormSet1 (o + 9) (iteThenBlk hbIte)).mono'
        (fun _ _ => by det_simp [postNormSet1]; fits_close)
        (fun c1 _ ⟨⟨⟨hq, hH, hF, ht1, ht3⟩, hm, hon, _⟩, ht2, _⟩ _ => by
          det_simp [Post, PostRegs, postNormSet1, hq, hm, hH, hF, ht1, ht2, ht3, hs99]
          exact ⟨by rw [ite_eq_right (by omega)]; exact SliceChain_upd_out (Or.inl (by omega)) (hon hs99).2,
            fun a ha _ => ite_eq_right ha⟩) le_rfl⟩
    exact seq_ex (l := 11) (t := 9) dPre (iteTrue (L := 8) hbIte dT
      (fun _ _ ⟨⟨⟨_, _, _, ht1, _⟩, _, hon, _⟩, _, hrs⟩ => by simp [condHolds, hrs, ht1, (hon hs99).1])
      (fun _ _ h => h))
  · obtain ⟨_, hd1⟩ := hinv.dec_zero hs0
    have dE : ∃ g, DetB (spec := spec) w M p (o + 4) 4 Mid g (fun _ c' => Post c') 4 := by
      det_blk (iteElseBlk hbIte) [postNorm99Clr, Pre, Mid, Post, hs0, hd1, SliceChain] unfolding [PostRegs]
    exact seq_ex (l := 11) (t := 9) dPre (iteFalse (L := 8) hbIte (fun _ _ h => h) dE
      (fun _ _ ⟨⟨⟨_, _, _, ht1, _⟩, _, _, hoff⟩, _, hrs⟩ => by simp [condHolds, hrs, ht1, ne_of_lt (hoff hs0)])
      (fun _ _ h => h))

private theorem postLoop82_det (o : Nat) (hb : BlockAt p o (postLoop82 o))
    (bs : Bytes) (hp gen q0 rfp : Nat) (m_p : Nat → Nat)
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * bs.length + 3200)) :
    ∃ g, DetB (spec := spec) w M p o 14
      (fun c => PostRegs hp rfp gen q0 c ∧ c.data.mem = m_p) g
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regHp = hp ∧ c'.data.regs regFp = rfp ∧
        (∀ k, 82 ≤ k → k ≤ 103 →
          c'.data.mem (hp + k) = if m_p (hp + 49 + k) = gen then m_p (hp + k) else 0) ∧
        (∀ a, (a < hp + 82 ∨ hp + 103 < a) → c'.data.mem a = m_p a)) 230 := by
  obtain ⟨hbInit, hbLp⟩ := blk_split (oB := o + 4) hb
  let Inv : Nat → RAMCfg numRegs → Prop := fun rem c =>
    rem ≤ 22 ∧ PostRegs hp rfp gen q0 c ∧ c.data.regs rPtr = hp + 82 + (22 - rem) ∧
    c.data.regs rRem = rem ∧ c.data.regs rBuf = 49 ∧
    (∀ k, 82 ≤ k → k < 82 + (22 - rem) →
      c.data.mem (hp + k) = if m_p (hp + 49 + k) = gen then m_p (hp + k) else 0) ∧
    (∀ k, 82 + (22 - rem) ≤ k → k ≤ 103 → c.data.mem (hp + k) = m_p (hp + k)) ∧
    (∀ a, (a < hp + 82 ∨ hp + 103 < a) → c.data.mem a = m_p a)
  have dInit : ∃ g, DetB (spec := spec) w M p o 4
      (fun c => PostRegs hp rfp gen q0 c ∧ c.data.mem = m_p) g (fun _ c1 => Inv 22 c1) 4 := by
    det_blk hbInit [postLoop82Init] unfolding [PostRegs]
  have hbBody : BlockAt p (o + 5) (postLoop82Body (o + 5)) :=
    (show BlockAt p (o + 4) ([RAMInstr.branch (.eq rRem t3) (o + 14)] ++
      (postLoop82Body (o + 5) ++ [RAMInstr.jump (o + 4)])) from hbLp).right.left
  obtain ⟨hbBP0, hbBAdv⟩ := blk_split (oB := o + 10) hbBody
  obtain ⟨hbBPre, hbBIte⟩ := blk_split (oB := o + 7) hbBP0
  have hBody : ∀ k, ∃ g, DetB (spec := spec) w M p (o + 5) 8 (Inv (k + 1)) g (fun _ c' => Inv k c') 8 := by
    intro k
    by_cases hk21 : k + 1 ≤ 22
    swap; exact detVacEx (fun _ h => hk21 h.1)
    set cur := 82 + (22 - (k + 1))
    refine detParamEx (fun c => c.data.mem) fun m_c => ?_
    have dBP : ∃ g, DetB (spec := spec) w M p (o + 5) 2 (fun c => Inv (k + 1) c ∧ c.data.mem = m_c) g
        (fun _ c1 => Inv (k + 1) c1 ∧ c1.data.mem = m_c ∧ c1.data.regs rShift = m_c (hp + 49 + cur)) 2 := by
      det_blk hbBPre [postLoop82Pre, cur] unfolding [PostRegs]
      det_simp [postLoop82Pre, cur, *]; exact congrArg m_c (by omega)
    let MidIte (c2 : RAMCfg numRegs) : Prop :=
      PostRegs hp rfp gen q0 c2 ∧ c2.data.regs rPtr = hp + cur ∧
      c2.data.regs rRem = k + 1 ∧ c2.data.regs rBuf = 49 ∧
      (∀ j, 82 ≤ j → j < cur + 1 →
        c2.data.mem (hp + j) = if m_p (hp + 49 + j) = gen then m_p (hp + j) else 0) ∧
      (∀ j, cur + 1 ≤ j → j ≤ 103 → c2.data.mem (hp + j) = m_p (hp + j)) ∧
      (∀ a, (a < hp + 82 ∨ hp + 103 < a) → c2.data.mem a = m_p a)
    have hIte : ∃ gI, DetB (spec := spec) w M p (o + 7) 3
        (fun c1 => Inv (k + 1) c1 ∧ c1.data.mem = m_c ∧ c1.data.regs rShift = m_c (hp + 49 + cur))
        gI (fun _ c2 => MidIte c2) 3 := by
      by_cases hst : m_p (hp + 49 + cur) = gen
      · exact detMonoEx (iteTrueNil (L := 3) hbBIte
          (fun _ _ ⟨⟨_, ⟨_, _, _, ht1, _⟩, _, _, _, _, _, hd3⟩, hm, hrs⟩ => by
            simp [condHolds, hrs, ht1, hm ▸ hd3 (hp + 49 + cur) (Or.inr (by omega)), hst])
          (fun _ _ ⟨⟨_, hPR, hrP, hrR, hrB, hd1, hd2, hd3⟩, _, _⟩ =>
            ⟨hPR, by dsimp only [goto, cur]; omega, hrR, hrB,
              fun j h1 h2 => if h : j < cur then hd1 j h1 h else by
                have hje : j = cur := by omega
                subst hje; dsimp only [goto]; rw [ite_eq_left hst]; exact hd2 cur (by omega) (by omega),
              fun j h1 h2 => hd2 j (by omega) h2, hd3⟩)) (fun _ h => h) (fun _ _ _ h => h) (by omega)
      · have dClr : ∃ g, DetB (spec := spec) w M p (o + 8) 1
            (fun c1 => Inv (k + 1) c1 ∧ c1.data.mem = m_c) g (fun _ c2 => MidIte c2) 1 :=
          ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) postLoop82Clr (o + 8) (iteElseBlk hbBIte)).mono'
            (fun _ _ => ⟨trivial, trivial⟩)
            (fun c1 _ ⟨⟨_, ⟨hq, hH, hF, ht1, ht3⟩, hrP, hrR, hrB, hd1, hd2, hd3⟩, hm⟩ _ => by
              have hrP' : c1.data.regs rPtr = hp + cur := by omega
              det_simp [MidIte, PostRegs, postLoop82Clr, hq, hm, hH, hF, ht1, ht3, hrP', hrR, hrB]
              exact ⟨fun j h1 h2 => if h : j < cur then (by rw [ite_eq_right (by omega)]; exact hm ▸ hd1 j h1 h)
                else (by have hje : j = cur := (by omega); rw [hje, ite_eq_left rfl, ite_eq_right hst]),
                fun j h1 h2 => by rw [ite_eq_right (by omega)]; exact hm ▸ hd2 j (by omega) h2,
                fun a ha => by rw [ite_eq_right (by omega)]; exact hm ▸ hd3 a ha⟩) le_rfl⟩
        exact iteFalse (L := 3) hbBIte (fun _ _ h => h) dClr
          (fun _ _ ⟨⟨_, ⟨_, _, _, ht1, _⟩, _, _, _, _, _, hd3⟩, hm, hrs⟩ => by
            simp [condHolds, hrs, ht1, hm ▸ hd3 (hp + 49 + cur) (Or.inr (by omega)), hst])
          (fun _ _ ⟨hI, hm, _⟩ => ⟨hI, hm⟩)
    have dAdv : ∃ g, DetB (spec := spec) w M p (o + 10) 3 MidIte g (fun _ c' => Inv k c') 3 :=
      ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) postLoop82Adv (o + 10) hbBAdv).mono'
        (fun c2 ⟨_, hrP, hrR, _⟩ => by det_simp [postLoop82Adv, hrP, hrR]; and_intros <;> fits_close)
        (fun c2 _ ⟨⟨hq, hH, hF, ht1, ht3⟩, hrP, hrR, hrB, hd1, hd2, hd3⟩ _ => by
          det_simp [Inv, PostRegs, postLoop82Adv, hq, hH, hF, ht1, ht3, hrP, hrR, hrB, Nat.add_sub_cancel]
          exact ⟨by omega, by omega, fun j h1 h2 => hd1 j h1 (by omega),
            fun j h1 h2 => hd2 j (by omega) h2, hd3⟩) le_rfl⟩
    exact seq_ex (l := 8) (t := 8) (seq_ex (l := 5) (t := 5) dBP hIte) dAdv
  obtain ⟨gLp, hgLp⟩ := det_loopBlock (fun _ => 8) (.eq rRem t3) (postLoop82Body (o + 5)) Inv hbLp
    (fun _ _ _ h => h) (fun _ _ h => by simp [condHolds, h.2.2.2.1, h.2.1.2.2.2.2])
    (fun _ _ _ h => by simp [condHolds, h.2.2.2.1, h.2.1.2.2.2.2]) hBody 22
  exact seq_ex (l := 14) (t := 230) dInit
    ⟨gLp, hgLp.mono' (t' := 226) (fun _ h => h)
      (fun _ _ _ ⟨_, ⟨hq, hH, hF, _⟩, _, _, _, hd1, _, hd3⟩ =>
        ⟨hq, hH, hF, fun k h1 h2 => hd1 k h1 (by omega), hd3⟩) (by decide)⟩

private theorem postGenGt1_det (o : Nat) (hb : BlockAt p o (postGenGt1 o))
    (fp hp hpDyn x q0 gen : Nat) (m0 : Nat → Nat) (bs : Bytes) (s : SpqrMState)
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * bs.length + 3200))
    (hinv : SpqrMInv bs.length s) (hpos : s.pos = bs.length) :
    ∃ g, DetB (spec := spec) w M p o 53
      (fun c => SpqrCoreInv w fp hp x bs.length q0 m0 s c.queries c.data.regs c.data.mem ∧
        c.data.regs regFp = hpDyn ∧ c.data.mem hp = gen ∧ c.data.regs t1 = gen ∧ c.data.regs t3 = 0)
      g (fun _ c' => PostNormInv fp hp hpDyn x q0 m0 bs s c'.queries c'.data.regs c'.data.mem) 265 := by
  obtain ⟨hb012, hbLp⟩ := blk_split (oB := o + 39) hb
  obtain ⟨hb01, hbPr⟩ := blk_split (oB := o + 25) hb012
  obtain ⟨hb95, hb99⟩ := blk_split (oB := o + 14) hb01
  refine detParamWit (fun c => c.data.mem) fun m_in ⟨cw, ⟨hc0, hF0, hg0, _, _⟩, hm0⟩ => ?_
  rw [hm0] at hc0 hg0
  let Mid1 (c1 : RAMCfg numRegs) : Prop := PostRegs hp hpDyn gen q0 c1 ∧
    c1.data.mem (hp + 95) = s.slots 95 ∧
    SliceChain c1.data.mem (hp + 256) hpDyn (c1.data.mem (hp + 97)) s.encPtsRev ∧
    SliceChain c1.data.mem (hp + 256) hpDyn (c1.data.mem (hp + 98)) s.encPolysRev ∧
    (∀ a, a ≠ hp + 95 → a ≠ hp + 97 → a ≠ hp + 98 → c1.data.mem a = m_in a)
  let Mid2 (c2 : RAMCfg numRegs) : Prop := PostRegs hp hpDyn gen q0 c2 ∧
    c2.data.mem (hp + 95) = s.slots 95 ∧ c2.data.mem (hp + 99) = s.slots 99 ∧
    SliceChain c2.data.mem (hp + 256) hpDyn (c2.data.mem (hp + 97)) s.encPtsRev ∧
    SliceChain c2.data.mem (hp + 256) hpDyn (c2.data.mem (hp + 98)) s.encPolysRev ∧
    SliceChain c2.data.mem (hp + 256) hpDyn (c2.data.mem (hp + 102)) s.decPtsRev ∧
    (∀ a, a ≠ hp + 95 → a ≠ hp + 97 → a ≠ hp + 98 → a ≠ hp + 99 → a ≠ hp + 102 → c2.data.mem a = m_in a)
  obtain ⟨g95, hg95⟩ := postNorm95_det (spec := spec) (M := M) o hb95 bs hp hpDyn gen q0 hpDyn s m_in hw hfit hinv
  have s95' : ∃ g, DetB (spec := spec) w M p o 14
      (fun c => (SpqrCoreInv w fp hp x bs.length q0 m0 s c.queries c.data.regs c.data.mem ∧
        c.data.regs regFp = hpDyn ∧ c.data.mem hp = gen ∧ c.data.regs t1 = gen ∧ c.data.regs t3 = 0) ∧
        c.data.mem = m_in) g (fun _ c1 => Mid1 c1) 12 :=
    ⟨g95, hg95.mono' (fun _ ⟨⟨hc, hF, _, ht1, ht3⟩, hm⟩ => ⟨⟨hc.queries_eq, hc.reg_hp, hF, ht1, ht3⟩, hm,
      fun h1 => by have he := hF0 ▸ hc0.v1_rel.enc_on h1; exact ⟨hg0 ▸ he.1, he.2.1, he.2.2⟩,
      fun h0 => hg0 ▸ (hc0.v1_rel.enc_off h0).1⟩) (fun _ _ _ h => h) le_rfl⟩
  have s99 : ∃ g, DetB (spec := spec) w M p (o + 14) 11 Mid1 g (fun _ c2 => Mid2 c2) 9 := by
    refine detParamWit (fun c1 => c1.data.mem) fun m1 ⟨c1w, ⟨_, hm95, hsc97, hsc98, hkeep1⟩, hm1⟩ => ?_
    rw [hm1] at hm95 hsc97 hsc98 hkeep1
    obtain ⟨g99, hg99⟩ := postNorm99_det (spec := spec) (M := M) (o + 14) hb99 bs hp hpDyn gen q0 hpDyn s m1 hw hfit hinv
    exact ⟨g99, hg99.mono'
      (fun _ ⟨⟨hPR, _⟩, hm⟩ => ⟨hPR, hm,
        fun h1 => by
          have hd := hF0 ▸ hc0.v1_rel.dec_on h1
          rw [hkeep1 (hp + 99) (by omega) (by omega) (by omega), hkeep1 (hp + 102) (by omega) (by omega) (by omega)]
          exact ⟨hg0 ▸ hd.1, SliceChain_of_agree (fun z hz _ => hkeep1 z (by omega) (by omega) (by omega)) hd.2⟩,
        fun h0 => by rw [hkeep1 (hp + 99) (by omega) (by omega) (by omega)]; exact hg0 ▸ (hc0.v1_rel.dec_off h0).1⟩)
      (fun _ _ _ ⟨hPR, hm99, hsc102, hkeep2⟩ =>
        have hag2 := fun z hz _ => hkeep2 z (by omega) (by omega)
        ⟨hPR, (hkeep2 (hp + 95) (by omega) (by omega)).trans hm95, hm99,
         SliceChain_of_agree hag2 ((hkeep2 (hp + 97) (by omega) (by omega)).symm ▸ hsc97),
         SliceChain_of_agree hag2 ((hkeep2 (hp + 98) (by omega) (by omega)).symm ▸ hsc98), hsc102,
         fun a h1 h2 h3 h4 h5 => (hkeep2 a h4 h5).trans (hkeep1 a h1 h2 h3)⟩) le_rfl⟩
  have sPrLp : ∃ g, DetB (spec := spec) w M p (o + 25) 28 Mid2 g
      (fun _ c' => PostNormInv fp hp hpDyn x q0 m0 bs s c'.queries c'.data.regs c'.data.mem) 244 := by
    refine detParamWit (fun c2 => c2.data.mem) fun m2 ⟨c2w, ⟨_, hm95, hm99, hsc97, hsc98, hsc102, hkeep2⟩, hm2⟩ => ?_
    rw [hm2] at hm95 hm99 hsc97 hsc98 hsc102 hkeep2
    let m_p := Function.update (Function.update (Function.update (Function.update
      (Function.update m2 (hp + 144) gen) (hp + 146) gen) (hp + 147) gen) (hp + 148) gen) (hp + 151) gen
    have dPr : ∃ g, DetB (spec := spec) w M p (o + 25) 14 (fun c2 => Mid2 c2 ∧ c2.data.mem = m2) g
        (fun _ c3 => PostRegs hp hpDyn gen q0 c3 ∧ c3.data.mem = m_p) 14 := by
      det_blk hbPr [postProtect, m_p] unfolding [PostRegs]
    obtain ⟨gLp, hgLp⟩ := postLoop82_det (spec := spec) (M := M) (o + 39) hbLp bs hp gen q0 hpDyn m_p hw hfit
    have hmp_low : ∀ z, z < hp + 144 ∨ hp + 151 < z → m_p z = m2 z := fun z hz => by
      dsimp only [m_p]; simp (discharger := omega) only [Function.update_of_ne]
    exact seq_ex (l := 28) (t := 244) dPr
      ⟨gLp, hgLp.mono' (fun _ h => h) (fun _ _ _ ⟨hq, hH, hF, h82, hout⟩ => by
        have hag_hi := fun z hz _ => (hout z (Or.inr (by omega))).trans (hmp_low z (Or.inr (by omega)))
        have hprot : ∀ k, k ∈ [95, 97, 98, 99, 102] → m_p (hp + 49 + k) = gen := by
          intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl | rfl | rfl <;>
            (dsimp only [m_p]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self])
        have hnon82 : ∀ z, z < hp + 82 ∨ (hp + 103 < z ∧ z < hp + 144) → _ = m_in z := fun z hz =>
          (hout z (by omega)).trans ((hmp_low z (by omega)).trans
            (hkeep2 z (by omega) (by omega) (by omega) (by omega) (by omega)))
        exact
          { queries_eq := hq, reg_hp := hH, reg_fp := hF,
            hp_dyn_lo := hF0 ▸ hc0.hp_dyn_lo, hp_dyn_hi := hpos ▸ hF0 ▸ hc0.hp_dyn_hi,
            mem_low := fun a ha => (hnon82 a (Or.inl (by omega))).trans (hc0.mem_low a ha),
            fp_slot := (hnon82 (hp + 115) (Or.inr ⟨by omega, by omega⟩)).trans hc0.fp_slot,
            x1_slot := (hnon82 (hp + 117) (Or.inr ⟨by omega, by omega⟩)).trans hc0.x1_slot,
            vn_slots := fun k h1 h2 => (hnon82 (hp + k) (Or.inl (by omega))).trans (hc0.vn_slots k h1 h2),
            ch_slots := fun k h1 h2 => (hnon82 (hp + k) (Or.inl (by omega))).trans (hc0.ch_slots k h1 h2),
            slot80 := (hnon82 (hp + 80) (Or.inl (by omega))).trans hc0.v1_rel.slot80,
            slot81 := (hnon82 (hp + 81) (Or.inl (by omega))).trans hc0.v1_rel.slot81,
            scalars := fun k hk => by
              have hk_rng : 82 ≤ k ∧ k ≤ 103 ∧ k ≠ 95 ∧ k ≠ 97 ∧ k ≠ 98 ∧ k ≠ 99 ∧ k ≠ 102 := by
                unfold isV1ScalarSlot at hk; omega
              have hmp_st : m_p (hp + 49 + k) = m_in (hp + 49 + k) := by
                dsimp only [m_p]; simp (discharger := omega) only [Function.update_of_ne]
                exact hkeep2 (hp + 49 + k) (by omega) (by omega) (by omega) (by omega) (by omega)
              have hmp_val : m_p (hp + k) = m_in (hp + k) := by
                rw [hmp_low (hp + k) (Or.inl (by omega))]
                exact hkeep2 (hp + k) (by omega) (by omega) (by omega) (by omega) (by omega)
              rw [h82 k hk_rng.1 hk_rng.2.1, hmp_st, hmp_val]
              have hst_le := hg0 ▸ hc0.v1_rel.stamps_le k hk_rng.1 hk_rng.2.1
              obtain ⟨heq, hlt⟩ := hc0.v1_rel.scalars k hk
              by_cases hst : m_in (hp + 49 + k) = gen
              · rw [ite_eq_left hst]; exact heq (hg0.symm ▸ hst)
              · rw [ite_eq_right hst]; exact (hlt (by omega)).1.symm,
            slot95 := by rw [h82 95 (by decide) (by decide), ite_eq_left (hprot 95 (by decide)),
              hmp_low (hp + 95) (Or.inl (by omega)), hm95],
            slot99 := by rw [h82 99 (by decide) (by decide), ite_eq_left (hprot 99 (by decide)),
              hmp_low (hp + 99) (Or.inl (by omega)), hm99],
            sc97 := by rw [h82 97 (by decide) (by decide), ite_eq_left (hprot 97 (by decide)),
              hmp_low (hp + 97) (Or.inl (by omega))]; exact SliceChain_of_agree (fun a ha _ => hag_hi a (by omega) (by omega)) hsc97,
            sc98 := by rw [h82 98 (by decide) (by decide), ite_eq_left (hprot 98 (by decide)),
              hmp_low (hp + 98) (Or.inl (by omega))]; exact SliceChain_of_agree (fun a ha _ => hag_hi a (by omega) (by omega)) hsc98,
            sc102 := by rw [h82 102 (by decide) (by decide), ite_eq_left (hprot 102 (by decide)),
              hmp_low (hp + 102) (Or.inl (by omega))]; exact SliceChain_of_agree (fun a ha _ => hag_hi a (by omega) (by omega)) hsc102 }) le_rfl⟩
  exact seq_ex (l := 53) (t := 265) (seq_ex (l := 25) (t := 21) s95' s99) sPrLp

/-- Complete specification of `spqrPostCheck` (`96` instructions, `≤ 305` steps). -/
theorem spqrPostCheck_det (o : Nat) (hb : BlockAt p o (spqrPostCheck o))
    (fp hp x q0 : Nat) (m0 : Nat → Nat) (bs : Bytes) (s : SpqrMState)
    (hs_eq : s = spqrMRunAux bs bs.length (6 * bs.length) (spqrMInit bs.length))
    (hinv : SpqrMInv bs.length s) (hpos : s.pos = bs.length) (hd0 : s.msgDepth = 0)
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * bs.length + 3200)) :
    ∃ g, DetB (spec := spec) w M p o 96
      (fun c => SpqrCoreOrErrLocal w fp hp x bs.length q0 m0 s c.queries c.data.regs c.data.mem)
      g (fun _ c' => c'.data.regs rHpBase = hp ∧ SpqrParseMPost fp hp x q0 m0 bs c') 305 := by
  obtain ⟨hbChk, hbTopIte⟩ := blk_split (oB := o + 18) hb
  by_cases herr : s.err = 0
  · set auxBase := hp + 400 + 3 * bs.length
    have hshift_le : s.shift ≤ 63 := by obtain ⟨_, _, hsh, _⟩ := hinv.shift_ok; omega
    have hmt_le := encMT_le_bound (auxBase := auxBase) hinv (by omega)
    have hgd_le : s.grpDepth ≤ 100 := by have := hinv.depth_le; omega
    let chkVal : Nat :=
      ((((0 ||| s.shift) ||| encMT auxBase s) ||| (254 - encCtx auxBase s)) ||| 0) ||| 0
    let MidChk (c1 : RAMCfg numRegs) : Prop :=
      SpqrCoreInv w fp hp x bs.length q0 m0 s c1.queries c1.data.regs c1.data.mem ∧
      c1.data.regs t1 = chkVal ∧ c1.data.regs t3 = 0
    have dChk : DetB (spec := spec) w M p o 18
        (fun c => SpqrCoreOrErrLocal w fp hp x bs.length q0 m0 s c.queries c.data.regs c.data.mem)
        (execs postChk) (fun _ c1 => MidChk c1) 18 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p) postChk o hbChk).mono'
        (fun c hce => by
          have hc : SpqrCoreInv w fp hp x bs.length q0 m0 s c.queries c.data.regs c.data.mem := by
            simpa [SpqrCoreOrErrLocal, herr] using hce
          have h112 := hc.err_slot.trans herr; have hE : c.data.regs rEnd = hp + 104 := by rw [hc.reg_end, hd0]
          have hP := hc.reg_pos.trans hpos
          have hf0 : Fits w (0 ||| s.shift) := Nat.or_lt_two_pow (fits_64 hw (by decide)) (fits_64 hw (by omega))
          have hf1 : Fits w ((0 ||| s.shift) ||| encMT auxBase s) :=
            Nat.or_lt_two_pow hf0 (fits_mono hfit (by dsimp only [auxBase] at hmt_le ⊢; omega))
          have hf2 : Fits w (((0 ||| s.shift) ||| encMT auxBase s) ||| (254 - encCtx auxBase s)) :=
            Nat.or_lt_two_pow hf1 (fits_64 hw (by omega))
          det_simp [postChk, hc.reg_hp, h112, hc.reg_shift, hc.reg_mode, hc.reg_acc, hE, hP,
            hc.top_slot, Nat.xor_self, Nat.or_zero]
          and_intros <;> first | exact hf0 | exact hf1 | exact hf2 | fits_close)
        (fun c _ hce _ => by
          have hc : SpqrCoreInv w fp hp x bs.length q0 m0 s c.queries c.data.regs c.data.mem := by
            simpa [SpqrCoreOrErrLocal, herr] using hce
          have h112 := hc.err_slot.trans herr; have hE : c.data.regs rEnd = hp + 104 := by rw [hc.reg_end, hd0]
          have hP := hc.reg_pos.trans hpos
          exact ⟨spqrCore_regOnly hc (by rfl),
            by det_simp [postChk, chkVal, auxBase, hc.reg_hp, h112, hc.reg_shift, hc.reg_mode,
                 hc.reg_acc, hE, hP, hc.top_slot, Nat.xor_self, Nat.or_zero],
            by det_simp [postChk]⟩) le_rfl
    have hchk_iff : chkVal = 0 ↔ s.shift = 0 ∧ s.mode = 0 ∧ s.grpDepth = 0 := by
      dsimp only [chkVal]
      simp only [Nat.zero_or, Nat.or_zero, Nat.or_eq_zero_iff, encMT_eq_zero_iff hinv.mt_ok.1]
      have hsub : 254 - encCtx auxBase s = 0 ↔ s.grpDepth = 0 := by
        unfold encCtx; by_cases hgd : s.grpDepth = 0
        · rw [ite_eq_left hgd]; dsimp only [auxBase]; constructor <;> intro <;> omega
        · rw [ite_eq_right hgd]; constructor <;> intro <;> omega
      rw [hsub]; tauto
    by_cases hvalid : chkVal = 0
    · obtain ⟨hs0, hm0, hgd0⟩ := hchk_iff.mp hvalid
      have hsome : spqrMDecode bs = some (slotsToFlat s.slots s.encPtsRev s.encPolysRev s.decPtsRev) := by
        unfold spqrMDecode; rw [← hs_eq, ite_eq_left ⟨herr, hs0, hm0, hgd0, hd0, hpos⟩]
      obtain ⟨hbOk01, hbFinOk⟩ := blk_split (oB := o + 85) (iteThenBlk hbTopIte)
      obtain ⟨hbOkPre, hbGenIte⟩ := blk_split (oB := o + 30) hbOk01
      have hOkBody : ∃ g, DetB (spec := spec) w M p (o + 27) 69
          (fun c1 => SpqrCoreInv w fp hp x bs.length q0 m0 s c1.queries c1.data.regs c1.data.mem) g
          (fun _ c' => c'.data.regs rHpBase = hp ∧ SpqrParseMPost fp hp x q0 m0 bs c') 285 := by
        refine detParamEx (fun c1 => (c1.data.regs regFp, c1.data.mem hp)) fun ⟨hpDyn, gen⟩ => ?_
        let MidOkPre (c2 : RAMCfg numRegs) : Prop :=
          SpqrCoreInv w fp hp x bs.length q0 m0 s c2.queries c2.data.regs c2.data.mem ∧
          c2.data.regs regFp = hpDyn ∧ c2.data.mem hp = gen ∧
          c2.data.regs t1 = gen ∧ c2.data.regs t2 = 1 ∧ c2.data.regs t3 = 0
        have dOkPre : DetB (spec := spec) w M p (o + 27) 3
            (fun c1 => SpqrCoreInv w fp hp x bs.length q0 m0 s c1.queries c1.data.regs c1.data.mem ∧
              (c1.data.regs regFp, c1.data.mem hp) = (hpDyn, gen)) (execs postOkPre)
            (fun _ c2 => MidOkPre c2) 3 :=
          (det_straight (spec := spec) (w := w) (M := M) (p := p) postOkPre (o + 27) hbOkPre).mono'
            (fun _ _ => by det_simp [postOkPre]; and_intros <;> fits_close)
            (fun c1 _ ⟨hc, hfg⟩ _ => by
              have hF := (Prod.mk.inj hfg).1; have hg := (Prod.mk.inj hfg).2
              exact ⟨spqrCore_regOnly hc (by rfl), by det_simp [postOkPre, hF], hg,
                by det_simp [postOkPre, hc.reg_hp, hg], by det_simp [postOkPre], by det_simp [postOkPre]⟩) le_rfl
        have hGenIte : ∃ gG, DetB (spec := spec) w M p (o + 30) 55 MidOkPre gG
            (fun _ c3 => PostNormInv fp hp hpDyn x q0 m0 bs s c3.queries c3.data.regs c3.data.mem) 267 := by
          by_cases hgt1 : 1 < gen
          · exact iteTrue (L := 55) hbGenIte
              (postGenGt1_det (spec := spec) (M := M) (o + 32) (iteThenBlk hbGenIte) fp hp hpDyn x q0 gen m0 bs s hw hfit hinv hpos)
              (fun _ _ ⟨_, _, _, ht1, ht2, _⟩ => by simp [condHolds, ht1, ht2, hgt1])
              (fun _ _ ⟨hc, hF, hg, ht1, _, ht3⟩ => ⟨hc, hF, hg, ht1, ht3⟩)
          · exact detMonoEx (iteFalseNil (L := 55) hbGenIte (fun _ _ h => h)
              (fun _ _ ⟨_, _, _, ht1, ht2, _⟩ => by simp [condHolds, ht1, ht2, hgt1])
              (fun _ _ ⟨hc, hF, hg, _⟩ => by
                dsimp only [goto]; rw [← hF]
                exact postNormInv_gen1 hinv hc hpos (by have := hc.v1_rel.gen_pos.1; omega)))
              (fun _ h => h) (fun _ _ _ h => h) (by omega)
        exact seq_ex (l := 69) (t := 285) (seq_ex (l := 58) (t := 270) ⟨_, dOkPre⟩ hGenIte)
          ⟨_, postFinOk_det (spec := spec) (M := M) (o + 85) hbFinOk fp hp hpDyn x q0 m0 bs s hsome hw hfit⟩
      exact seq_ex (l := 96) (t := 305) ⟨_, dChk⟩
        (iteTrue (L := 78) hbTopIte hOkBody
          (fun _ _ ⟨_, ht1, ht3⟩ => by simp [condHolds, ht1, ht3, hvalid]) (fun _ _ h => h.1))
    · have hnone : spqrMDecode bs = none := by
        unfold spqrMDecode; rw [← hs_eq, ite_eq_right]; rintro ⟨_, hs0, hm0, hgd0, _, _⟩
        exact hvalid (hchk_iff.mpr ⟨hs0, hm0, hgd0⟩)
      exact seq_ex (l := 96) (t := 305) ⟨_, dChk⟩
        (iteFalse (L := 78) hbTopIte (fun _ _ h => h)
          ⟨_, postErr_det (spec := spec) (M := M) (o + 19) (iteElseBlk hbTopIte) fp hp x bs.length q0 m0 bs rfl hnone hw hfit⟩
          (fun _ _ ⟨_, ht1, ht3⟩ => by simp [condHolds, ht1, ht3, hvalid])
          (fun _ _ ⟨hc, _, _⟩ => ⟨hc.queries_eq, hc.reg_hp, hc.hp_dyn_lo, hpos ▸ hc.hp_dyn_hi, hc.mem_low, hc.fp_slot⟩))
  · have hnone : spqrMDecode bs = none := by
      unfold spqrMDecode; rw [← hs_eq, ite_eq_right]; rintro ⟨he0, _⟩; exact herr he0
    let MidErr (c1 : RAMCfg numRegs) : Prop :=
      c1.queries = q0 ∧ c1.data.regs regHp = hp ∧
      hp + 256 ≤ c1.data.regs regFp ∧ c1.data.regs regFp ≤ hp + 256 + 3 * bs.length ∧
      (∀ a, a < hp → c1.data.mem a = m0 a) ∧ c1.data.mem (hp + 115) = fp ∧
      0 < c1.data.regs t1 ∧ c1.data.regs t3 = 0
    have dChk : DetB (spec := spec) w M p o 18
        (fun c => SpqrCoreOrErrLocal w fp hp x bs.length q0 m0 s c.queries c.data.regs c.data.mem)
        (execs postChk) (fun _ c1 => MidErr c1) 18 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p) postChk o hbChk).mono'
        (fun c hce => by
          have he : SpqrErrInvLocal w fp hp bs.length q0 m0 c.queries c.data.regs c.data.mem := by
            simpa [SpqrCoreOrErrLocal, herr] using hce
          have hf2 : Fits w (1 ||| (254 - c.data.regs rAcc)) :=
            Nat.or_lt_two_pow (fits_64 hw (by decide)) (fits_64 hw (by omega))
          det_simp [postChk, he.reg_hp, he.err_slot, he.reg_shift, he.reg_mode, he.reg_end,
            he.reg_pos, he.top_slot, Nat.xor_self, Nat.or_zero]
          and_intros <;> first | exact hf2 | fits_close)
        (fun c _ hce _ => by
          have he : SpqrErrInvLocal w fp hp bs.length q0 m0 c.queries c.data.regs c.data.mem := by
            simpa [SpqrCoreOrErrLocal, herr] using hce
          det_simp [MidErr, postChk, he.queries_eq, he.reg_hp, he.err_slot, he.reg_shift, he.reg_mode,
            he.reg_end, he.reg_pos, he.top_slot, Nat.xor_self, Nat.or_zero]
          exact ⟨he.hp_dyn_lo, he.hp_dyn_hi, he.mem_low, he.fp_slot, or_pos_left (by decide)⟩) le_rfl
    exact seq_ex (l := 96) (t := 305) ⟨_, dChk⟩
      (iteFalse (L := 78) hbTopIte (fun _ _ h => h)
        ⟨_, postErr_det (spec := spec) (M := M) (o + 19) (iteElseBlk hbTopIte) fp hp x bs.length q0 m0 bs rfl hnone hw hfit⟩
        (fun _ _ ⟨_, _, _, _, _, _, ht1, ht3⟩ => by simp [condHolds, ht3, ne_of_gt ht1])
        (fun _ _ ⟨hq, hH, hlo, hhi, hmem, h115, _, _⟩ => ⟨hq, hH, hlo, hhi, hmem, h115⟩))

end PostCheck

end Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParsePost
