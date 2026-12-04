/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey6 -- proof-setup: allow-public-import

/-!
# Unified `P043` `PreKeyRecord::deserialize` Loop & `MallocngIface` Contracts (`Protocol.CodecsPreKey`)

Proves the unified allocator-parametric `P043` decode loop (`pkr_loop_gen_at_74`) and entry point
(`pre_key_record_deserialize_gen_atom_ok`), and instantiates them for `MallocngIface`
(`pre_key_record_deserialize_atom_ok`, `pre_key_record_deserialize_sym_ok`,
`pre_key_record_deserialize_sym_32k_ok`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPreKey

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk MachineRegs SepProp SepPersistent Dfrac Entails
  StackBelow emp regsOwn ptsTo ptsToU32 ptsToU64 ptsToUninit Reaches
  ptsTo_append sepConj_mono_left sepConj_mono_right sepExists sepExists_intro sepExists_elim
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint skipField mergeBytes)
open CryptoVerification.LibsignalTripleRatchet (varintSlow)
open CryptoVerification.RecordCodecs (PreKeyRecord PreKeyRecordStructure decodeFieldsLoop)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolCodecsCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire ProtocolExtSpqr DecodeVarintSlowPost decodeVarintSlowCallSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProtocolProstPrimitives ProstBufCursorOwn mergeVarintField
  decodeVarintSliceSpec prostInt32MergeSpec prostBytesMergeVecSpec prostSkipFieldSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey1 (
  preKeyRecordDeserializeSym FILE_CAP DECODE_SPK_PHYS DECODE_SPK_SLOTS
  PreKeyRecordResultOwn preKeyRecordDeserializeSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey2 (
  prostDecodeSubStack prostDecodeSubStack_bounds
  prostLoopPhys prostLoopSlots prostLoop_le_budget
  prostBytesMergeStepPhys_le prostCost72_bounds
  bv64_ofNat_sub cursor_advance_bound mergeBytes_some_suffix
  ptsToU64_pair_eq ptsTo_split_at_drop ptsTo_split_last_at_m1
  signExtend64_bit63 signExtend32_ze64_bit31 decodeVarint_cons_bit7_false
)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey3 (
  preKeyRecordDeserializeAtom PkrBaseEnv PkrSavedRegs PkrSavedArea
  pkrSavedRegs_step pkr_sub208_bound pkr_sp0_off_bd pkr_uninit_split
  reaches_perm_from_2nd ofNat64_eq_zero_iff pkr_ok_empty_at_168
)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey6 (
  pkrResOfLoop pkr_cur_pack PkrLoopBackend PkrGenFieldsOwn PkrLoopEnv PkrLoopState PkrGenLoopIH
  pkrBytesMergeSpec pkrInt32MergeSpec pkrSkipFieldSpec
  pkrDecodeVarintSliceSpec pkrDecodeVarintSlowSpec
  pkr_dispatch_gen_at_d4 pkr_key_slice_gen_at_a0 pkr_key_slow_gen_at_150
)

attribute [local irreducible] prostDecodeSubStack PreKeyRecordResultOwn

/-! ## 1. Unified Main Decode Loop (`+0x074`) & Top-Level Entry (`+0x000`) -/

private theorem pkr_loop_step_gen_at_74 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : PkrLoopEnv (onExit := onExit) (pl := pl) ctx)
    (st : PreKeyRecordStructure) (s : E.B.State) (curBs : List (BitVec 8))
    (hcur_pos : 1 ≤ curBs.length) (hcur_le : curBs.length ≤ E.base.bs.length)
    (hd_cur : curBs = E.base.bs.drop (E.base.bs.length - curBs.length))
    (hs_inv : E.B.Inv s curBs.length) (hs : PkrSavedRegs E.base.rb r)
    (hx22 : r.x22 = (E.base.rb.sp - 208#64) + 32#64)
    (hx21 : r.x21 = (E.base.rb.sp - 208#64) + 40#64)
    (hx2 : r.x2 = BitVec.ofNat 64 curBs.length) (hih : PkrGenLoopIH E curBs.length) :
    Reaches onExit (pl.atomAddr preKeyRecordDeserializeAtom.id + 0x074#64)
      (PkrLoopState E r s st curBs)
      (E.base.post (pkrResOfLoop (decodeFieldsLoop PreKeyRecordStructure.mergeField curBs.length st curBs))) := by
  have hcode := E.base.hcode
  match hcons : curBs with
  | [] => simp at hcur_pos
  | b0 :: rest0 =>
    have hsplit := ptsTo_split_at_drop (dq := E.base.dqSlice) E.hs_bd hcur_le hd_cur
    let curPtr := E.base.slicePtr + BitVec.ofNat 64 (E.base.bs.length - (b0 :: rest0).length)
    dsimp only [PkrLoopState, PkrSavedArea]
    sym_open_inv [ProstBufCursorOwn] as ⟨hc104, hc32, hcData⟩
    have hsplit_head : ptsTo curPtr E.base.dqSlice (b0 :: rest0) =
        (ptsTo curPtr E.base.dqSlice [b0] ∗ ptsTo (curPtr + 1#64) E.base.dqSlice rest0) := by
      have h := ptsTo_append (addr := curPtr) (dq := E.base.dqSlice) (bs1 := [b0]) (bs2 := rest0) (by simp at hcData ⊢; omega)
      rwa [show ([b0] : List (BitVec 8)).length = 1 from rfl] at h
    conv => arg 3; arg 2; arg 1; rw [show r = { r with
        x2 := BitVec.ofNat 64 (b0 :: rest0).length, x19 := E.base.rb.x8,
        x20 := (E.base.rb.sp - 208#64) + 48#64, x21 := (E.base.rb.sp - 208#64) + 40#64,
        x22 := (E.base.rb.sp - 208#64) + 32#64, x29 := (E.base.rb.sp - 208#64) + 160#64, sp := E.base.rb.sp - 208#64 } by
      rcases hs with ⟨h20, hsp, h29, h19, _⟩; cases r; dsimp at *; subst hx2 hx21 hx22 h20 hsp h29 h19; rfl]
    rw [show (E.base.rb.sp - 208#64 + 32#64) + 8#64 = E.base.rb.sp - 208#64 + 40#64 by rw [BitVec.add_assoc]; rfl,
        hsplit, hsplit_head]
    dsimp only [ptsToU64]
    have hcur_same := pkr_cur_pack (E.base.rb.sp - 208#64) curPtr (b0 :: rest0) hc104 hc32 hcData
    sym_steps; sym_branch hb7
    · sym_steps; sym_branch hhi10
      · have hgt10 : 10#64 < BitVec.ofNat 64 (b0 :: rest0).length := by simpa using hhi10
        have := E.hbs_cap; unfold FILE_CAP at this
        rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : 10 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hgt10
        apply reaches_perm_from_2nd
          (pkr_key_slice_gen_at_a0 E st s (b0 :: rest0) hcur_pos hcur_le hd_cur ⟨by simp, Or.inl (by omega)⟩
            hs_inv (pkrSavedRegs_step hs) rfl rfl rfl rfl hih)
        dsimp only [PkrLoopState, PkrSavedArea]; rw [hsplit, hsplit_head]; sep_rw [hcur_same]; sep_frame
      · have hneL : (b0 :: rest0) ≠ [] := by simp
        obtain ⟨pLast, hpLast_eq, hsplit_last⟩ := ptsTo_split_last_at_m1 curPtr E.base.dqSlice (b0 :: rest0)
          hneL (by have := E.hbs_cap; unfold FILE_CAP at this; omega) hcData
        have hpLast_x8a : curPtr + BitVec.ofNat 64 (b0 :: rest0).length = pLast + 1#64 := by
          rw [← hpLast_eq, BitVec.sub_add_cancel]
        have hpLast_x8b : E.base.slicePtr + BitVec.ofNat 64 (E.base.bs.length - (rest0.length + 1) + (rest0.length + 1)) =
            pLast + 1#64 := by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact hpLast_x8a
        have hmerge_last : (ptsTo curPtr E.base.dqSlice [b0] ∗ ptsTo (curPtr + 1#64) E.base.dqSlice rest0) ⊢
            ptsTo curPtr E.base.dqSlice (b0 :: rest0).dropLast ∗ ptsTo pLast E.base.dqSlice [(b0 :: rest0).getLast hneL] := by
          rw [← hsplit_head, hsplit_last]; exact Entails.rfl
        refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right (regsOwn _)
          (by sep_rw [hmerge_last]; exact Entails.rfl))) ?_
        sym_step; conv => arg 3; arg 2; arg 1; simp only [hpLast_x8a, hpLast_x8b]
        sym_steps; sym_branch hlast7
        · apply reaches_perm_from_2nd
            (pkr_key_slow_gen_at_150 E st s (b0 :: rest0) hcur_pos hcur_le hd_cur hs_inv (pkrSavedRegs_step hs) hih)
          dsimp only [PkrLoopState, PkrSavedArea]; rw [hsplit, hsplit_last]; sep_rw [hcur_same]; sep_frame
        · apply reaches_perm_from_2nd
            (pkr_key_slice_gen_at_a0 E st s (b0 :: rest0) hcur_pos hcur_le hd_cur
              ⟨hneL, Or.inr (by simpa [signExtend32_ze64_bit31] using hlast7)⟩
              hs_inv (pkrSavedRegs_step hs) rfl rfl rfl rfl hih)
          dsimp only [PkrLoopState, PkrSavedArea]; rw [hsplit, hsplit_last]; sep_rw [hcur_same]; sep_frame
    · have hdec1 : decodeVarint (b0 :: rest0) = some (b0.signExtend 64, rest0) :=
        decodeVarint_cons_bit7_false (by simpa [signExtend64_bit63] using hb7)
      sym_step; sym_step; sym_step; sym_step; sym_step
      have hsub1 : E.base.bs.length - (rest0.length + 1) + 1 = E.base.bs.length - rest0.length := by simp at hcur_le; omega
      have hlen1 : BitVec.ofNat 64 (rest0.length + 1) - 1#64 = BitVec.ofNat 64 rest0.length := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
          bv64_ofNat_sub (by omega) (by have := E.hbs_cap; unfold FILE_CAP at this; simp at hcur_le; omega)]; simp
      apply reaches_perm_from_2nd
        (pkr_dispatch_gen_at_d4 E (b0.signExtend 64) st s (b0 :: rest0) rest0 hcur_pos hcur_le hd_cur hdec1
          hs_inv (pkrSavedRegs_step hs) rfl hih)
      dsimp only [PkrLoopState, PkrSavedArea]; rw [hsplit, hsplit_head, hsub1, hlen1]
      sep_rw [pkr_cur_pack (E.base.rb.sp - 208#64) _ rest0 hc104 hc32 (E.drop_bd (by simp at hcur_le; omega))]; sep_frame

private theorem pkr_loop_gen_at_74 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (E : PkrLoopEnv (onExit := onExit) (pl := pl) ctx) :
    ∀ (curBs : List (BitVec 8)) (r : MachineRegs) (st : PreKeyRecordStructure) (s : E.B.State),
      1 ≤ curBs.length → curBs.length ≤ E.base.bs.length →
      curBs = E.base.bs.drop (E.base.bs.length - curBs.length) →
      E.B.Inv s curBs.length → PkrSavedRegs E.base.rb r →
      r.x22 = (E.base.rb.sp - 208#64) + 32#64 → r.x21 = (E.base.rb.sp - 208#64) + 40#64 →
      r.x2 = BitVec.ofNat 64 curBs.length →
      Reaches onExit (pl.atomAddr preKeyRecordDeserializeAtom.id + 0x074#64)
        (PkrLoopState E r s st curBs)
        (E.base.post (pkrResOfLoop (decodeFieldsLoop PreKeyRecordStructure.mergeField curBs.length st curBs))) := by
  have hrec : ∀ (n : Nat) (curBs : List (BitVec 8)), curBs.length = n →
      ∀ (r : MachineRegs) (st : PreKeyRecordStructure) (s : E.B.State),
      1 ≤ curBs.length → curBs.length ≤ E.base.bs.length →
      curBs = E.base.bs.drop (E.base.bs.length - curBs.length) →
      E.B.Inv s curBs.length → PkrSavedRegs E.base.rb r →
      r.x22 = (E.base.rb.sp - 208#64) + 32#64 → r.x21 = (E.base.rb.sp - 208#64) + 40#64 →
      r.x2 = BitVec.ofNat 64 curBs.length →
      Reaches onExit (pl.atomAddr preKeyRecordDeserializeAtom.id + 0x074#64)
        (PkrLoopState E r s st curBs)
        (E.base.post (pkrResOfLoop (decodeFieldsLoop PreKeyRecordStructure.mergeField curBs.length st curBs))) :=
    fun n => Nat.strongRecOn n fun _ ih curBs hlen r st s hpos hle hd hs_inv hs hx22 hx21 hx2 =>
      pkr_loop_step_gen_at_74 E st s curBs hpos hle hd hs_inv hs hx22 hx21 hx2
        (fun nextBs r' st' s' hlt => ih nextBs.length (by subst hlen; exact hlt) nextBs rfl r' st' s')
  intro curBs; exact hrec curBs.length curBs rfl

theorem pre_key_record_deserialize_gen_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {dqSlice : Dfrac}
    {physAvail slotsAvail physNeed slotsNeed stackNeed : Nat}
    (B : PkrLoopBackend ctx m dqSlice (physAvail - physNeed) (slotsAvail - slotsNeed) stackNeed)
    (sretPtr slicePtr : BitVec 64) (bs : List (BitVec 8))
    (hst : 208 + prostDecodeSubStack m ≤ stackNeed)
    (hinit : ∀ (sp0 : BitVec 64),
      sp0.toNat + 208 ≤ 2 ^ 64 → physNeed ≤ physAvail → slotsNeed ≤ slotsAvail → bs.length ≤ FILE_CAP →
      (ptsToU64 (sp0 + 48#64) .full 0#64 ∗ ptsToU64 (sp0 + 56#64) .full 1#64 ∗ ptsToU64 (sp0 + 64#64) .full 0#64 ∗
       ptsToU64 (sp0 + 72#64) .full 0#64 ∗ ptsToU64 (sp0 + 80#64) .full 1#64 ∗ ptsToU64 (sp0 + 88#64) .full 0#64 ∗
       m.Heap physAvail slotsAvail) ⊢
      ∃ₛ s0 : B.State, ⌜B.Inv s0 bs.length⌝ ∗ B.Field1Own (sp0 + 48#64) s0 [] ∗ B.Field2Own (sp0 + 72#64) s0 [] ∗ B.Heap s0)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hwire : ProtocolExtWire onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr preKeyRecordDeserializeAtom.id) ctx
      (preKeyRecordDeserializeSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  have hcode : ctx ⊢ CodeAtomLoaded preKeyRecordDeserializeAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  dsimp only [preKeyRecordDeserializeSpec]
  have hpeek : StackBelow rb.sp stackNeed = (⌜stackNeed ≤ rb.sp.toNat⌝ ∗ StackBelow rb.sp stackNeed) := by
    unfold StackBelow
    exact Entails.antisymm (pure_sepConj_elim_left fun h => pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl))
      (pure_sepConj_elim_left fun _ => Entails.rfl)
  conv => arg 3; arg 2; arg 2; arg 1; rw [hpeek]
  sym_open_inv as ⟨hsp_cap, hx8, hx0, hx1, hsret_bd, hs_bd, hbs_cap, hpa_need, hsa_need⟩
  subst hx8; subst hx0
  conv => arg 3; arg 2; arg 1; arg 1; rw [show rb = { rb with x1 := BitVec.ofNat 64 bs.length } by
    cases rb; dsimp at hx1; subst hx1; rfl]
  sym_stack_alloc 208
  have hsp208_bd : (rb.sp - 208#64).toNat + 208 ≤ 2 ^ 64 := pkr_sub208_bound (n := stackNeed - 208) (by omega)
  rw [show ptsToUninit (rb.sp - 208#64) 208 = ptsToUninit (rb.sp - 208#64 + 0#64) (208 - 0) by rw [BitVec.add_zero],
    pkr_uninit_split (rb.sp - 208#64) 0 32 208 (by omega) hsp208_bd,
    pkr_uninit_split (rb.sp - 208#64) 32 16 208 (by omega) hsp208_bd,
    pkr_uninit_split (rb.sp - 208#64) 48 16 208 (by omega) hsp208_bd,
    pkr_uninit_split (rb.sp - 208#64) 64 16 208 (by omega) hsp208_bd,
    pkr_uninit_split (rb.sp - 208#64) 80 16 208 (by omega) hsp208_bd,
    pkr_uninit_split (rb.sp - 208#64) 96 4 208 (by omega) hsp208_bd,
    pkr_uninit_split (rb.sp - 208#64) 100 4 208 (by omega) hsp208_bd,
    pkr_uninit_split (rb.sp - 208#64) 104 8 208 (by omega) hsp208_bd,
    pkr_uninit_split (rb.sp - 208#64) 112 48 208 (by omega) hsp208_bd,
    pkr_uninit_split (rb.sp - 208#64) 160 16 208 (by omega) hsp208_bd,
    pkr_uninit_split (rb.sp - 208#64) 176 16 208 (by omega) hsp208_bd, BitVec.add_zero]
  let Ebase : PkrBaseEnv (onExit := onExit) (pl := pl) ctx :=
    ⟨m, rb.x0, dqSlice, bs, physAvail - physNeed, slotsAvail - slotsNeed, stackNeed, rb,
      hsp, hsp_cap, hst, hsret_bd, hpl, halloc, hcodecs, hrt, hm, hwire⟩
  sym_steps; sym_branch hempty
  · have hnil : bs = [] := List.eq_nil_of_length_eq_zero
      ((ofNat64_eq_zero_iff (by unfold FILE_CAP at hbs_cap; omega)).mp hempty)
    subst hnil; simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
    apply reaches_perm_from_2nd
      (pkr_ok_empty_at_168 Ebase physAvail slotsAvail rfl (Nat.sub_le _ _) (Nat.sub_le _ _) ⟨rfl, rfl, rfl, rfl, {}⟩)
    dsimp only [PkrSavedArea, Ebase]; sep_frame
  · have hpos : 1 ≤ bs.length := by
      by_contra hc; have h0 : bs.length = 0 := by omega
      simp [h0] at hempty
    sym_step; sym_step; sym_step; sym_step
    simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]; sym_bind_regs rLoop
    have hp32 := ptsToU64_pair_eq (rb.sp - 208#64 + 32#64) rb.x0 (BitVec.ofNat 64 bs.length)
    have hp48 := ptsToU64_pair_eq (rb.sp - 208#64 + 48#64) 0#64 1#64
    have hp64 := ptsToU64_pair_eq (rb.sp - 208#64 + 64#64) 0#64 0#64
    have hp80 := ptsToU64_pair_eq (rb.sp - 208#64 + 80#64) 1#64 0#64
    rw [show (rb.sp - 208#64 + 48#64) + 8#64 = rb.sp - 208#64 + 56#64 by rw [BitVec.add_assoc]; rfl] at hp48
    rw [show (rb.sp - 208#64 + 64#64) + 8#64 = rb.sp - 208#64 + 72#64 by rw [BitVec.add_assoc]; rfl] at hp64
    rw [show (rb.sp - 208#64 + 80#64) + 8#64 = rb.sp - 208#64 + 88#64 by rw [BitVec.add_assoc]; rfl] at hp80
    have hcur_pack :
        (ptsTo (rb.sp - 208#64 + 104#64) .full (leBytes64 (rb.sp - 208#64 + 32#64)) ∗
         ptsToU64 (rb.sp - 208#64 + 32#64) .full rb.x0 ∗
         ptsToU64 (rb.sp - 208#64 + 32#64 + 8#64) .full (BitVec.ofNat 64 bs.length)) ⊢
        ProstBufCursorOwn (rb.sp - 208#64 + 104#64) (rb.sp - 208#64 + 32#64)
          (rb.x0 + BitVec.ofNat 64 (bs.length - bs.length)) bs := by
      rw [Nat.sub_self, show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
      exact pure_sepConj_intro_left ⟨pkr_sp0_off_bd hsp208_bd (by decide), pkr_sp0_off_bd hsp208_bd (by decide), hs_bd⟩ Entails.rfl
    rw [show PreKeyRecord.deserialize bs =
      pkrResOfLoop (decodeFieldsLoop PreKeyRecordStructure.mergeField bs.length PreKeyRecordStructure.empty bs) from rfl]
    refine Reaches.mono_pre (by
      rw [hp32, hp48, hp64, hp80]; sep_rw [hinit (rb.sp - 208#64) hsp208_bd hpa_need hsa_need hbs_cap]; exact Entails.rfl) ?_
    sym_open_inv as ⟨s0, hs0_inv⟩
    let Eloop : PkrLoopEnv (onExit := onExit) (pl := pl) ctx := ⟨Ebase, B, hs_bd, hbs_cap⟩
    refine Reaches.mono_pre
      (by dsimp only [PkrLoopState, PkrSavedArea, PkrGenFieldsOwn, PreKeyRecordStructure.empty, ptsToU32, Eloop, Ebase]
          rw [show (BitVec.truncate 32 0#64 : BitVec 32) = 0#32 from rfl]; sep_rw [hcur_pack]; sep_frame)
      (pkr_loop_gen_at_74 Eloop bs rLoop PreKeyRecordStructure.empty s0
        hpos (Nat.le_refl _) (by rw [Nat.sub_self]; rfl) hs0_inv ⟨rfl, rfl, rfl, rfl, {}⟩ rfl rfl rfl)

/-! ## 2. `MallocngIface` Backend & Top-Level `AbiCallOk` Theorems -/

private theorem entails_pull_exists {α : Type} {P Q : SepProp} {Φ : α → SepProp}
    (h : ∀ a, P ∗ Φ a ⊢ Q) : P ∗ (∃ₛ a, Φ a) ⊢ Q := by
  rw [Carbon.sepConj_comm, Carbon.sepExists_sepConj_left]
  exact sepExists_elim fun a => Entails.trans (by rw [Carbon.sepConj_comm]; exact Entails.rfl) (h a)

private theorem pack_ex_budget {Q : Nat → Nat → SepProp} {pa sa paLo saLo : Nat}
    (hpa : paLo ≤ pa) (hsa : saLo ≤ sa) :
    Q pa sa ⊢ ∃ₛ pa' sa' : Nat, ⌜paLo ≤ pa' ∧ saLo ≤ sa'⌝ ∗ Q pa' sa' := by
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  exact pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl

private theorem mallocng_bytes_merge {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (dqSlice : Dfrac) (physMin slotsMin stackCap : Nat)
    (hst : 208 + prostDecodeSubStack m ≤ stackCap) (hprost : ProtocolProstPrimitives onExit pl ctx m)
    (s : Nat × Nat) (curLen : Nat) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr restPtr : BitVec 64) (oldBs rest : List (BitVec 8))
    (hrest_lt : rest.length + 1 ≤ curLen) (hrest_cap : rest.length ≤ FILE_CAP)
    (hs_inv : physMin + prostLoopPhys curLen ≤ s.1 ∧ slotsMin + prostLoopSlots curLen ≤ s.2) :
    AbiCallOk onExit (pl.atomAddr CodecsProstSpecs.prostBytesMergeVecAtom.id) ctx
      (pkrBytesMergeSpec m.Heap m.Block (fun p _ bs => RustVecU8Own m.Block p .full bs)
        (fun p _ bs => RustVecU8Own m.Block p .full bs) (fun st => m.Heap st.1 st.2)
        (fun st n => physMin + prostLoopPhys n ≤ st.1 ∧ slotsMin + prostLoopSlots n ≤ st.2)
        (stackCap - 208) physMin slotsMin wt vecPtr bufPtrPtr slicePtr restPtr dqSlice oldBs rest s) := by
  obtain ⟨hsp_le, hmax_le⟩ := prostBytesMergeStepPhys_le (by unfold FILE_CAP at hrest_cap; omega)
  have hst_bm : 224 + CodecsProstSpecs.prostBytesMergeSubStack m ≤ stackCap - 208 := by
    have hb := (prostDecodeSubStack_bounds m).2.2.1; omega
  refine AbiCallOk.conseq hst_bm
    (fun _ => by
      dsimp only [pkrBytesMergeSpec, prostBytesMergeVecSpec]
      apply pure_sepConj_elim_left; rintro ⟨h0, h1, h2⟩
      exact pure_sepConj_intro_left ⟨h0, h1, h2, by unfold FILE_CAP at hrest_cap; omega, hmax_le,
        by unfold prostLoopPhys at hs_inv; omega, by unfold prostLoopSlots at hs_inv; omega⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [pkrBytesMergeSpec, prostBytesMergeVecSpec]
      cases hm_eq : mergeBytes wt rest with
      | some p =>
        obtain ⟨valBs, nextBs⟩ := p; dsimp only
        obtain ⟨_, hnext_lt, _⟩ := mergeBytes_some_suffix hm_eq
        refine sepExists_elim fun pa => sepExists_elim fun sa => pure_sepConj_elim_left fun ⟨hx0, hpa, hsa⟩ => ?_
        refine Entails.trans ?_ (sepExists_intro _ (pa, sa))
        exact pure_sepConj_intro_left ⟨hx0, ⟨by unfold prostLoopPhys at hs_inv ⊢; omega,
          by unfold prostLoopSlots at hs_inv ⊢; omega⟩, fun _ _ => rfl⟩ Entails.rfl
      | none =>
        dsimp only
        refine sepExists_elim fun pa => sepExists_elim fun sa => pure_sepConj_elim_left fun ⟨hpa, hsa⟩ => ?_
        refine Entails.trans ?_ (sepExists_intro _ pa); refine Entails.trans ?_ (sepExists_intro _ sa)
        refine pure_sepConj_intro_left ⟨?_, ?_⟩ Entails.rfl <;> (unfold prostLoopPhys prostLoopSlots at hs_inv; omega))
    (hprost.bytes_merge_vec_ok wt vecPtr bufPtrPtr slicePtr restPtr dqSlice oldBs rest s.1 s.2)

private noncomputable def pkrMallocngBackend {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (dqSlice : Dfrac) (physMin slotsMin stackCap : Nat)
    (hst : 208 + prostDecodeSubStack m ≤ stackCap)
    (hspqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    PkrLoopBackend ctx m dqSlice physMin slotsMin stackCap where
  State := Nat × Nat
  Inv := fun s n => physMin + prostLoopPhys n ≤ s.1 ∧ slotsMin + prostLoopSlots n ≤ s.2
  inv_shrink := fun hs hle => by unfold prostLoopPhys prostLoopSlots at hs ⊢; exact ⟨by omega, by omega⟩
  Heap := fun s => m.Heap s.1 s.2
  Field1Own := fun p _ bs => RustVecU8Own m.Block p .full bs
  Field2Own := fun p _ bs => RustVecU8Own m.Block p .full bs
  field1_to_own := fun _ _ _ => Entails.rfl
  field2_to_own := fun _ _ _ => Entails.rfl
  exit_ok_heap := fun s hs => by
    refine pack_ex_budget ?_ ?_ <;> (unfold prostLoopPhys prostLoopSlots at hs; omega)
  exit_err_heap := fun s _ _ hs => by
    refine pack_ex_budget ?_ ?_ <;> (unfold prostLoopPhys prostLoopSlots at hs; omega)
  bytes_merge_1 := mallocng_bytes_merge m dqSlice physMin slotsMin stackCap hst hprost
  bytes_merge_2 := mallocng_bytes_merge m dqSlice physMin slotsMin stackCap hst hprost
  int32_merge := fun s _ wt valPtr bufPtrPtr slicePtr restPtr oldVal rest _ hcap hinv => by
    have hc72 := prostCost72_bounds
    refine AbiCallOk.conseq (by dsimp only [pkrInt32MergeSpec, prostInt32MergeSpec]; have hb := (prostDecodeSubStack_bounds m).2.1; omega)
      (fun _ => by
        dsimp only [pkrInt32MergeSpec, prostInt32MergeSpec]; apply pure_sepConj_elim_left; rintro ⟨h0, h1, h2, h3⟩
        exact pure_sepConj_intro_left ⟨h0, h1, h2, h3, by unfold FILE_CAP at hcap; omega,
          by unfold prostLoopPhys at hinv; omega, by unfold prostLoopSlots at hinv; omega⟩ Entails.rfl)
      (fun _ _ => by
        dsimp only [pkrInt32MergeSpec, prostInt32MergeSpec]
        cases mergeVarintField wt rest with
        | some p => obtain ⟨_, _⟩ := p; exact Entails.rfl
        | none =>
          dsimp only
          refine Entails.trans ?_ (sepExists_intro _ (s.1 - mallocPhysCost 72))
          refine Entails.trans ?_ (sepExists_intro _ (s.2 - mallocSlotsCost 72))
          refine pure_sepConj_intro_left ⟨?_, ?_⟩ Entails.rfl <;> (unfold prostLoopPhys prostLoopSlots at hinv; omega))
      (hprost.int32_merge_ok wt valPtr bufPtrPtr slicePtr restPtr dqSlice oldVal rest s.1 s.2)
  skip_field := fun s _ wt tag32 bufPtrPtr slicePtr restPtr rest _ hcap hinv => by
    have hc72 := prostCost72_bounds
    refine AbiCallOk.conseq (by dsimp only [pkrSkipFieldSpec, prostSkipFieldSpec]; have hb := (prostDecodeSubStack_bounds m).2.2.2.1; omega)
      (fun _ => by
        dsimp only [pkrSkipFieldSpec, prostSkipFieldSpec]; apply pure_sepConj_elim_left; rintro ⟨h0, h1, h2, h3⟩
        exact pure_sepConj_intro_left ⟨h0, h1, h2, h3, by decide, by unfold FILE_CAP at hcap; omega,
          by unfold prostLoopPhys at hinv; omega, by unfold prostLoopSlots at hinv; omega⟩ Entails.rfl)
      (fun _ _ => by
        dsimp only [pkrSkipFieldSpec, prostSkipFieldSpec]
        cases skipField (2 * rest.length + 2) 100 tag32.toNat wt rest with
        | some _ => exact Entails.rfl
        | none =>
          dsimp only
          refine Entails.trans ?_ (sepExists_intro _ (s.1 - mallocPhysCost 72))
          refine Entails.trans ?_ (sepExists_intro _ (s.2 - mallocSlotsCost 72))
          refine pure_sepConj_intro_left ⟨?_, ?_⟩ Entails.rfl <;> (unfold prostLoopPhys prostLoopSlots at hinv; omega))
      (hprost.skip_field_ok wt tag32 100 bufPtrPtr slicePtr restPtr dqSlice rest s.1 s.2)
  decode_varint_slice := fun s _ sretPtr curPtr curBs _ _ hcap hcond hinv => by
    have hc72 := prostCost72_bounds
    refine AbiCallOk.conseq (by dsimp only [pkrDecodeVarintSliceSpec, decodeVarintSliceSpec]; have hb := (prostDecodeSubStack_bounds m).1; omega)
      (fun _ => by
        dsimp only [pkrDecodeVarintSliceSpec, decodeVarintSliceSpec]
        apply pure_sepConj_elim_left; rintro ⟨h0, h1, h2, h3, h4⟩
        exact pure_sepConj_intro_left ⟨h0, h1, h2, hcond, by unfold FILE_CAP at hcap; omega, h3, h4,
          by unfold prostLoopPhys at hinv; omega, by unfold prostLoopSlots at hinv; omega⟩ Entails.rfl)
      (fun _ _ => by
        dsimp only [pkrDecodeVarintSliceSpec, decodeVarintSliceSpec]
        cases decodeVarint curBs with
        | some p => obtain ⟨_, _⟩ := p; exact Entails.rfl
        | none =>
          dsimp only
          refine sepExists_elim fun boxPtr => sepExists_elim fun pad8 => pure_sepConj_elim_left fun hpad8 => ?_
          refine Entails.trans ?_ (sepExists_intro _ boxPtr); refine Entails.trans ?_ (sepExists_intro _ pad8)
          refine Entails.trans ?_ (sepExists_intro _ (s.1 - mallocPhysCost 72))
          refine Entails.trans ?_ (sepExists_intro _ (s.2 - mallocSlotsCost 72))
          exact pure_sepConj_intro_left ⟨hpad8, by unfold prostLoopPhys at hinv; omega,
            by unfold prostLoopSlots at hinv; omega⟩ Entails.rfl)
      (hprost.decode_varint_slice_ok sretPtr curPtr dqSlice curBs s.1 s.2)
  decode_varint_slow := fun s _ outerPtr slicePtr curPtr curBs _ _ hcap hinv => by
    have hc72 := prostCost72_bounds
    refine AbiCallOk.conseq (by dsimp only [pkrDecodeVarintSlowSpec, decodeVarintSlowCallSpec]; have hb := (prostDecodeSubStack_bounds m).2.2.2.2.1; omega)
      (fun _ => by
        dsimp only [pkrDecodeVarintSlowSpec, decodeVarintSlowCallSpec]; apply pure_sepConj_elim_left; rintro ⟨h0, h1⟩
        exact pure_sepConj_intro_left ⟨h0, by unfold FILE_CAP at hcap; omega, h1⟩
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (pure_sepConj_intro_left ⟨by unfold prostLoopPhys at hinv; omega,
              by unfold prostLoopSlots at hinv; omega⟩ Entails.rfl)))))
      (fun _ _ => by
        dsimp only [pkrDecodeVarintSlowSpec, decodeVarintSlowCallSpec, DecodeVarintSlowPost]
        cases varintSlow curBs with
        | some p =>
          obtain ⟨_, _⟩ := p; dsimp only
          exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (pure_sepConj_elim_left fun _ => Entails.rfl))))
        | none =>
          dsimp only; rw [← Carbon.sepConj_assoc, ← Carbon.sepConj_assoc]
          refine entails_pull_exists fun padBs => ?_
          rw [Carbon.sepConj_comm, Carbon.sepConj_assoc]
          refine pure_sepConj_elim_left fun ⟨hx0, hpad⟩ => ?_
          refine Entails.trans ?_ (sepExists_intro _ padBs)
          refine Entails.trans ?_ (sepExists_intro _ (s.1 - mallocPhysCost 72))
          refine Entails.trans ?_ (sepExists_intro _ (s.2 - mallocSlotsCost 72))
          exact pure_sepConj_intro_left ⟨hx0, hpad, by unfold prostLoopPhys at hinv; omega,
            by unfold prostLoopSlots at hinv; omega⟩ (by sep_perm))
      (hspqr.decode_varint_slow_ok outerPtr slicePtr curPtr .full dqSlice curBs s.1 s.2)

theorem pre_key_record_deserialize_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpn : DECODE_SPK_PHYS ≤ physNeed) (hsn : DECODE_SPK_SLOTS ≤ slotsNeed)
    (hst : 208 + prostDecodeSubStack m ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hspqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr preKeyRecordDeserializeAtom.id) ctx
      (preKeyRecordDeserializeSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  let B := pkrMallocngBackend m dqSlice (physAvail - physNeed) (slotsAvail - slotsNeed) stackNeed hst hspqr hprost
  refine pre_key_record_deserialize_gen_atom_ok B sretPtr slicePtr bs hst ?_ hpl halloc hcodecs hrt hm hwire
  intro sp0 hsp208_bd hpa_need hsa_need hbs_cap
  have hv_empty : ∀ p : BitVec 64, p.toNat + 24 ≤ 2 ^ 64 →
      (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗ ptsToU64 (p + 16#64) .full 0#64) ⊢
      RustVecU8Own m.Block p .full [] := fun p hp24 => by
    unfold RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 1#64)
    simp only [↓reduceIte, List.length_nil]
    exact pure_sepConj_intro_left ⟨hp24, by decide, by decide, by decide, by decide⟩ (by sep_cancel)
  have hv1 := hv_empty (sp0 + 48#64) (pkr_sp0_off_bd hsp208_bd (by decide))
  have hv2 := hv_empty (sp0 + 72#64) (pkr_sp0_off_bd hsp208_bd (by decide))
  rw [show (sp0 + 48#64) + 8#64 = sp0 + 56#64 by rw [BitVec.add_assoc]; rfl,
      show (sp0 + 48#64) + 16#64 = sp0 + 64#64 by rw [BitVec.add_assoc]; rfl] at hv1
  rw [show (sp0 + 72#64) + 8#64 = sp0 + 80#64 by rw [BitVec.add_assoc]; rfl,
      show (sp0 + 72#64) + 16#64 = sp0 + 88#64 by rw [BitVec.add_assoc]; rfl] at hv2
  obtain ⟨hlp_phys, hlp_slots⟩ := prostLoop_le_budget hbs_cap
  refine Entails.trans ?_ (sepExists_intro _ (physAvail, slotsAvail))
  refine pure_sepConj_intro_left
    ⟨by unfold DECODE_SPK_PHYS CodecsPreKey1.IO_STEP_PHYS FILE_CAP at hpn; omega,
     by unfold DECODE_SPK_SLOTS CodecsPreKey1.IO_STEP_SLOTS FILE_CAP at hsn; omega⟩ ?_
  dsimp only [B, pkrMallocngBackend]; sep_rw [hv1]; sep_rw [hv2]; sep_frame

theorem pre_key_record_deserialize_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpn : DECODE_SPK_PHYS ≤ physNeed) (hsn : DECODE_SPK_SLOTS ≤ slotsNeed)
    (hst : 208 + prostDecodeSubStack m ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hspqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.symAddr preKeyRecordDeserializeSym) ctx
      (preKeyRecordDeserializeSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show preKeyRecordDeserializeSym =
      "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord11deserialize" from rfl,
    hpl.sym_43]
  exact pre_key_record_deserialize_atom_ok m sretPtr slicePtr dqSlice bs
    physAvail slotsAvail physNeed slotsNeed stackNeed hpn hsn hst hpl halloc hcodecs hrt hm hwire hspqr hprost

/-- Specialization of `pre_key_record_deserialize_sym_ok` to concrete `[EXTDEPS-CONTRACT-SYNC-2+3]`
budgets (`DECODE_SPK_PHYS`, `DECODE_SPK_SLOTS`, and `32768 + max(64, malloc/realloc/free)`). -/
theorem pre_key_record_deserialize_sym_32k_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hspqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.symAddr preKeyRecordDeserializeSym) ctx
      (preKeyRecordDeserializeSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail DECODE_SPK_PHYS DECODE_SPK_SLOTS
        (32768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)))) :=
  pre_key_record_deserialize_sym_ok m sretPtr slicePtr dqSlice bs
    physAvail slotsAvail DECODE_SPK_PHYS DECODE_SPK_SLOTS _
    (Nat.le_refl _) (Nat.le_refl _) (by unfold prostDecodeSubStack; omega)
    hpl halloc hcodecs hrt hm hwire hspqr hprost

end LibsignalBinary.Proofs.Protocol.CodecsPreKey
