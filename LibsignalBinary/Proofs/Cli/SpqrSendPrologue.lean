/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.Cli.SpqrSendReloc
import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates
import LibsignalBinary.Proofs.Cli.SpqrSendArmsSimple
import LibsignalBinary.Proofs.Cli.SpqrSendPrologueBase
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight

/-!
# Prologue, `decode_state`, `States::from_pb`, & Jump-Table Dispatch (`Cli.SpqrSendPrologue`)

Verifies `0x0000..0x0174` and `0x036c..0x039c` of `spqrSendCoinsAtom` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendPrologue

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs StackBelow regsOwn
  ptsTo ptsToU64 ptsToUninit Reaches pers_dup sepConj_assoc sepConj_mono_right
  sepExists_intro sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_elim_left
  ptsToUninit_add stackBelow_alloc)
open Carbon.ABI.Rust (symBrTableUnitTac)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem V1State PqRatchetState States
  spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith spqrDecodeState)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Generated.Cli (libsignal_cli_ratchet_cst16_off30Atom)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsAtom spqrSendCoinsJtAtom
  CliSpqrSendPlacement CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (OptChainPBOwn OptVersionNegotiationPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (nicheMinus2Word nicheMinus3Word V1StatePBOwn
  OptPqRatchetInnerPBOwn PqRatchetStatePBOwn PqRatchetStateResultOwn StatesOwn StatesResultOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (spqrSendCoinsSpec CliSpqrSendBudgets CliSpqrSendExtDeps)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (send_of_decodeState_error send_of_inner_none
  send_of_statesFromPb_err not_statesFromPb_panic_of_no_panic topStateTight_v1Pb_exists_tight)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (relocatable_optChainPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (statesTagWord StatesBodyOwn
  relocatable_statesBodyOwn statesOwn_iff_tag_and_body relocatable_optPqRatchetInnerPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (SimdCalleeSaved simdCalleeSaved_refl
  simdCalleeSaved_of_call SavedCalleeRegsOwn SendExitPost SendExitPostOnce SendEpilogueAt121c SendDropChainAt1204
  armEntryOffset SendArmEntry send_epilogue_121c_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendArmsSimple (arm_ctx_send_code arm_ctx_memcpy_ok arm_simd_eq
  arm_mat arm_forget arm_merge arm_absorb ptsTo_split2 ptsTo_join2)
open LibsignalBinary.Proofs.Cli.SpqrSendPrologueBase (ctx_send_jt ctx_cst16_off30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 reaches_with_roData
  stackBelow_sp_bound spqrErrorOwn_to_chunks pack_err_sendResultOwn OptVnRest optVnOwn_to_split optVnOwn_of_split
  v1StatePBOwn_peek_head statesTagWord_ne_minus1 cmn2_bne_of_ne cmn3_bne_of_ne cmn1_beq_false_of_ne
  sle_one_eq_not_slt_one pack_savedCalleeRegs pack_empty_sendResultOwn finish_vn_to_1204)

private theorem with_sret_err_slots' {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P R : SepProp} (sretPtr : BitVec 64) {post : BitVec 64 → SepProp}
    (hpull : P ⊢ ptsToUninit sretPtr 72 ∗ R := by sep_cancel; exact Entails.rfl)
    (hk : ∀ r0 r1 r2 r3 : List (BitVec 8),
      r0.length = 8 → r1.length = 16 → r2.length = 8 → r3.length = 40 →
      Reaches onExit pc (ctx ∗ (ptsTo sretPtr .full r0 ∗ ptsTo (sretPtr + 8#64) .full r1 ∗
        ptsTo (sretPtr + 24#64) .full r2 ∗ ptsTo (sretPtr + 32#64) .full r3 ∗ R)) post) :
    Reaches onExit pc (ctx ∗ P) post := by
  have hsplit : ptsToUninit sretPtr 72 = (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 16 ∗
      ptsToUninit (sretPtr + 24#64) 8 ∗ ptsToUninit (sretPtr + 32#64) 40) := by
    rw [ptsToUninit_add (m := 32) (n := 40) (by decide), ptsToUninit_add (m := 24) (n := 8) (by decide),
      ptsToUninit_add (m := 8) (n := 16) (by decide)]; simp only [sepConj_assoc]
  refine Reaches.mono_pre (Carbon.sepConj_mono_right ctx (Entails.trans hpull (by rw [hsplit]; exact Entails.rfl))) ?_
  refine arm_mat sretPtr 8 (hk := fun r0 hr0 => ?_); refine arm_mat (sretPtr + 8#64) 16 (hk := fun r1 hr1 => ?_)
  refine arm_mat (sretPtr + 24#64) 8 (hk := fun r2 hr2 => ?_); refine arm_mat (sretPtr + 32#64) 40 (hk := fun r3 hr3 => ?_)
  exact Reaches.mono_pre (by sep_perm) (hk r0 r1 r2 r3 hr0 hr1 hr2 hr3)

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

attribute [local irreducible] CliSpqrSendLoadedCtx SpqrOnceStorageInv
set_option maxRecDepth 100000

set_option maxHeartbeats 350000 in
private theorem step_from_pb_ok_00fc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {sretPtr stateHdrPtr nextPtr : BitVec 64} {dqState dqTape : Dfrac}
    {stateBs tape : List (BitVec 8)} {physAvail slotsAvail physNeed slotsNeed calleeStack : Nat}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    {armChainEncPhys armChainEncSlots pa2 sa2 : Nat} {rb0 rb : MachineRegs}
    {stPb : PqRatchetState} {v1Pb : V1State} {st0 : States spqrPolyApi (spqrAuthApi F)}
    {t2 t3 : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsimd : SimdCalleeSaved rb0 rb) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 72 ≤ 2 ^ 64)
    (hdec : spqrDecodeState stateBs = .ok stPb) (hinner : stPb.inner = some (.v1 v1Pb))
    (hfpb : States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .ok st0)
    (hterm : SpqrSendOwn.SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape))
    (hnp : CryptoVerification.LibsignalSpqrV1.sendPanicsPureB
      (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) = false)
    (harm_pa : armChainEncPhys ≤ pa2) (harm_sa : armChainEncSlots ≤ sa2)
    (hrem_pa : physAvail - physNeed ≤ pa2 - armChainEncPhys) (hrem_sa : slotsAvail - slotsNeed ≤ sa2 - armChainEncSlots)
    (ht2 : t2.length = 16) (ht3 : t3.length = 8) (hrb_sp : rb.sp = rb0.sp - 0x1f80#64) (hrb_x19 : rb.x19 = sretPtr)
    (hrb_x21 : rb.x21 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hrb_x26 : rb.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hrb_x29 : rb.x29 = rb0.sp - 0x60#64)
    (hcont_arm : ∀ rb', Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + armEntryOffset st0)
      (ctx ∗ SendArmEntry pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed armChainEncPhys armChainEncSlots
        calleeStack rb0 rb' stPb v1Pb st0 ∗ SpqrOnceStorageInv pl) post) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x00fc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x30 ∗
        OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
        OptChainPBOwn m.Block (sp + 0x60#64) .full stPb.chain ∗ ptsToUninit (sp + 0xb0#64) 0x880 ∗
        ptsTo (sp + 0x930#64) .full t2 ∗ ptsTo (sp + 0x940#64) .full t3 ∗
        ptsToUninit (sp + 0x948#64) (0x1260 - 0x948) ∗
        StatesOwn m.Block (sp + 0x1260#64) .full st0 ∗ ptsToUninit (sp + 0x1600#64) 0x920 ∗
        SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗ ptsToUninit sretPtr 72 ∗
        RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗ CoinsState pl dqTape nextPtr tape ∗
        m.Heap pa2 sa2 ∗ SpqrOnceStorageInv pl) post := by
  intro sp; have hcode := arm_ctx_send_code hctx; have hjt := ctx_send_jt hctx
  have hven134 := hpl.no_veneers spqrSendCoinsAtom.id 0x134
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hrb_eq : rb =
      { rb with sp := sp, x19 := sretPtr, x21 := sp + 0x1260#64, x26 := sp + 0x1260#64, x29 := rb0.sp - 0x60#64 } := by
    cases rb; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb_eq]
  have h1260_bnd : (sp + 0x1260#64).toNat + 0x3a0 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have h950_bnd : (sp + 0x950#64).toNat + 0x3a0 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hsplit_st := Entails.trans ((statesOwn_iff_tag_and_body m.Block (sp + 0x1260#64) .full st0 h1260_bnd).1)
    (sepConj_mono_right _ (relocatable_statesBodyOwn m.Block st0 ((sp + 0x1260#64) + 8#64) (by dsimp [sp]; bv_omega)))
  refine Reaches.mono_pre (by
    sep_rw [hsplit_st]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) ?_
  apply Reaches.exists_left; intro bs920; apply Reaches.exists_left; intro H920
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
    ⌜bs920.length = 0x398 ∧ (∀ dst : BitVec 64, dst.toNat + 0x398 ≤ 2 ^ 64 →
      (ptsTo dst .full bs920 ∗ H920) ⊢ StatesBodyOwn m.Block dst .full st0)⌝ ∗ _) ?_
  apply Reaches.pure_left; intro ⟨hbs920, hrec920⟩
  let b0 := bs920.take 16; let b1 := (bs920.drop 16).take 8; let b2 := (bs920.drop 16).drop 8
  have hb0 : b0.length = 16 := by simp [b0, hbs920]
  have hb1 : b1.length = 8 := by simp [b1, hbs920]
  have hb2 : b2.length = 0x380 := by simp [b2, hbs920]
  have hbs920_split : ptsTo ((sp + 0x1260#64) + 8#64) .full bs920 =
      (ptsTo (sp + 0x1268#64) .full b0 ∗ ptsTo (sp + 0x1278#64) .full b1 ∗ ptsTo (sp + 0x1280#64) .full b2) := by
    rw [show (sp + 0x1260#64) + 8#64 = sp + 0x1268#64 by bv_omega]
    have hs1 := ptsTo_split2 (sp + 0x1268#64) bs920 16 904 hbs920 (by dsimp [sp]; bv_omega)
    have hs2 := ptsTo_split2 (sp + 0x1278#64) (bs920.drop 16) 8 896 (by simp [hbs920]) (by dsimp [sp]; bv_omega)
    rw [show (sp + 0x1268#64) + 16#64 = sp + 0x1278#64 by bv_omega] at hs1
    rw [show (sp + 0x1278#64) + 8#64 = sp + 0x1280#64 by bv_omega] at hs2
    dsimp only [b0, b1, b2]; rw [hs1, hs2]
  have huninit_split : ptsToUninit (sp + 0x948#64) (0x1260 - 0x948) =
      (ptsToUninit (sp + 0x948#64) 8 ∗ ptsToUninit (sp + 0x950#64) 8 ∗ ptsToUninit (sp + 0x958#64) 16 ∗
        ptsToUninit (sp + 0x968#64) 8 ∗ ptsToUninit (sp + 0x970#64) 0x380 ∗ ptsToUninit (sp + 0xcf0#64) (0x1260 - 0xcf0)) := by
    rw [ptsToUninit_add (m := 0x3a8) (n := 0x1260 - 0xcf0) (by decide),
      ptsToUninit_add (m := 0x28) (n := 0x380) (by decide), ptsToUninit_add (m := 0x20) (n := 8) (by decide),
      ptsToUninit_add (m := 0x10) (n := 16) (by decide), ptsToUninit_add (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, sepConj_assoc]; rfl
  refine Reaches.mono_pre (by sep_rw [hbs920_split, huninit_split]; exact Entails.rfl) ?_
  refine arm_mat (sp + 0x950#64) 8 (hk := fun d0 _ => ?_); refine arm_mat (sp + 0x958#64) 16 (hk := fun d1 _ => ?_)
  refine arm_mat (sp + 0x968#64) 8 (hk := fun d2 _ => ?_)
  have hcmn1 := cmn1_beq_false_of_ne (statesTagWord_ne_minus1 st0)
  have h970_b : (sp + 0x970#64).toNat + 896 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have h1280_b : (sp + 0x1280#64).toNat + 896 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  sym_steps to 0x134
  sym_call (arm_ctx_memcpy_ok .full b2 hpl hctx)
  have hsimd_mc : SimdCalleeSaved rb0 rb_ret := simdCalleeSaved_of_call (arm_simd_eq hsimd) hcs
  sym_steps to 0x16c
  have hpack_st : (ptsToU64 (sp + 0x950#64) .full (statesTagWord st0) ∗ ptsTo (sp + 0x958#64) .full b0 ∗
      ptsTo (sp + 0x968#64) .full b1 ∗ ptsTo (sp + 0x970#64) .full b2 ∗ H920) ⊢ StatesOwn m.Block (sp + 0x950#64) .full st0 := by
    have hj12 := ptsTo_join2 (sp + 0x968#64) b1 b2 8 896 hb1 hb2 (by dsimp [sp]; bv_omega)
    have hj0 := ptsTo_join2 (sp + 0x958#64) b0 (b1 ++ b2) 16 904 hb0 (by simp [hb1, hb2]) (by dsimp [sp]; bv_omega)
    rw [show (sp + 0x968#64) + 8#64 = sp + 0x970#64 by bv_omega] at hj12
    rw [show (sp + 0x958#64) + 16#64 = sp + 0x968#64 by bv_omega] at hj0
    have hcat : b0 ++ (b1 ++ b2) = bs920 := by dsimp only [b0, b1, b2]; rw [List.take_append_drop, List.take_append_drop]
    have hbody := hrec920 (sp + 0x958#64) (by dsimp [sp]; bv_omega)
    have hiff := (statesOwn_iff_tag_and_body m.Block (sp + 0x950#64) .full st0 h950_bnd).2
    rw [show (sp + 0x950#64) + 8#64 = sp + 0x958#64 by bv_omega] at hiff
    sep_rw [hj12, hj0]; rw [hcat]; sep_rw [hbody]; exact Entails.trans (by sep_perm) hiff
  have hb0_eq : leBytes128 (word128OfBytesLE b0 0) = b0 := by
    rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  rw [← hb0_eq, SpqrSendReloc.bytes_eq_leBytes64 hb1] at hpack_st
  change (ptsTo (sp + 0x950#64) .full (leBytes64 (statesTagWord st0)) ∗ _) ⊢ _ at hpack_st
  refine Reaches.mono_pre (by sep_rw [hpack_st]; exact Entails.rfl) ?_
  rw [hb0_eq, show leBytes64 (word64OfBytesLE b1 0) = b1 from (SpqrSendReloc.bytes_eq_leBytes64 hb1).symm]
  dsimp only [ptsToU64]
  refine arm_absorb (sp + 0xb0#64) (sp + 0x930#64) 0x880 16 hb0 ?_; refine arm_absorb (sp + 0xb0#64) (sp + 0x940#64) 0x890 8 hb1 ?_
  refine arm_merge (sp + 0xb0#64) (sp + 0x948#64) 0x898 8 ?_
  refine arm_absorb (sp + 0xcf0#64) (sp + 0x1260#64) (0x1260 - 0xcf0) 8 rfl ?_
  refine arm_absorb (sp + 0xcf0#64) (sp + 0x1268#64) (0x1268 - 0xcf0) 16 hb0 ?_
  refine arm_absorb (sp + 0xcf0#64) (sp + 0x1278#64) (0x1278 - 0xcf0) 8 hb1 ?_
  refine arm_absorb (sp + 0xcf0#64) (sp + 0x1280#64) (0x1280 - 0xcf0) 0x380 hb2 ?_
  refine arm_merge (sp + 0xcf0#64) (sp + 0x1600#64) (0x1600 - 0xcf0) 0x920 ?_
  refine reaches_with_roData spqrSendCoinsJtAtom (by
    conv_lhs => rw [← sepConj_assoc, pers_dup ctx]
    sep_perm) hjt (fun halJt h48Jt => ?_)
  have hfinish : ∀ rb' : MachineRegs,
      rb'.sp = sp → SimdCalleeSaved rb0 rb' → rb'.x19 = sretPtr →
      rb'.x20 = statesTagWord st0 → rb'.x24 = sp + 0x950#64 → rb'.x25 = sp + 0x550#64 →
      rb'.x26 = sp + 0x1260#64 → rb'.x28 = sp + 0x1060#64 → rb'.x29 = rb0.sp - 0x60#64 →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + armEntryOffset st0)
        ((ctx ∗ regsOwn rb' ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x30 ∗
          OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
          OptChainPBOwn m.Block (sp + 0x60#64) .full stPb.chain ∗
          ptsToUninit (sp + 0xb0#64) (0x950 - 0xb0) ∗ StatesOwn m.Block (sp + 0x950#64) .full st0 ∗
          ptsToUninit (sp + 0xcf0#64) (0x1f20 - 0xcf0) ∗
          SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗ ptsToUninit sretPtr 72 ∗
          RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
          CoinsState pl dqTape nextPtr tape ∗ m.Heap pa2 sa2 ∗ SpqrOnceStorageInv pl) ∗
          ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes) post := by
    intro rb' hsp' hsimd' hx19' hx20' hx24' hx25' hx26' hx28' hx29'
    refine Reaches.mono_pre ?_ (hcont_arm rb')
    unfold SendArmEntry; dsimp only; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Entails.trans ?_ (sepExists_intro _ pa2); refine Entails.trans ?_ (sepExists_intro _ sa2)
    sep_cancel; exact ⟨hsp', hsp0, hsp_bnd, hsimd', hx19', hx20', hx24', hx25', hx26', hx28', hx29',
      hsret_al, hsret_bnd, hdec, hinner, hfpb, hterm, hnp, harm_pa, harm_sa, hrem_pa, hrem_sa⟩
  have hsimd_16c := arm_simd_eq hsimd_mc
  cases st0 with
  | ct1Sampled s =>
    rcases s with ⟨uc, ⟨idx, pts | polys⟩, dec⟩ <;> {
      dsimp only [statesTagWord, armEntryOffset]; sym_br_table; sym_bind_regs rbEnd
      refine Reaches.mono_pre (by sep_cancel)
        (hfinish rbEnd rfl (by dsimp [rbEnd]; exact arm_simd_eq hsimd_16c) rfl rfl rfl rfl rfl rfl rfl)
    }
  | _ =>
    dsimp only [statesTagWord, armEntryOffset]; sym_br_table; sym_bind_regs rbEnd
    refine Reaches.mono_pre (by sep_cancel)
      (hfinish rbEnd rfl (by dsimp [rbEnd]; exact arm_simd_eq hsimd_16c) rfl rfl rfl rfl rfl rfl rfl)

set_option maxHeartbeats 350000 in
private theorem step_decode_ok_009c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    {sretPtr stateHdrPtr nextPtr : BitVec 64} {dqState dqTape : Dfrac}
    {stateBs tape : List (BitVec 8)} {physAvail slotsAvail physNeed slotsNeed calleeStack : Nat}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    {armChainEncPhys armChainEncSlots pa1 sa1 : Nat} {rb0 rb : MachineRegs}
    {stPb : PqRatchetState} {w0 : BitVec 64} {v0 v1 v2 u0 u1 u2 : List (BitVec 8)}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsimd2 : SimdCalleeSaved rb0 rb) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 72 ≤ 2 ^ 64)
    (htight : TopStateTight F K stateBs)
    (hdec : spqrDecodeState stateBs = .ok stPb)
    (hterm : SpqrSendOwn.SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape))
    (hnp : CryptoVerification.LibsignalSpqrV1.sendPanicsPureB
      (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) = false)
    (hphys : B.decodeStatePhys stateBs.length + B.statesFromPbPhys + armChainEncPhys ≤ physNeed)
    (hslots : B.decodeStateSlots stateBs.length + B.statesFromPbSlots + armChainEncSlots ≤ slotsNeed)
    (hpn_le : physNeed ≤ physAvail) (hsn_le : slotsNeed ≤ slotsAvail)
    (hpa1 : physAvail - B.decodeStatePhys stateBs.length ≤ pa1)
    (hsa1 : slotsAvail - B.decodeStateSlots stateBs.length ≤ sa1)
    (hstack_fpb : B.statesFromPbStack ≤ calleeStack) (hstack_free : m.freeStackNeed ≤ calleeStack)
    (hv0 : v0.length = 16) (hv1 : v1.length = 8) (hv2 : v2.length = 16)
    (hu0 : u0.length = 8) (hu1 : u1.length = 16) (hu2 : u2.length = 8)
    (hrb_sp : rb.sp = rb0.sp - 0x1f80#64) (hrb_x19 : rb.x19 = sretPtr)
    (hrb_x20 : rb.x20 = (rb0.sp - 0x1f80#64) + 0x30#64) (hrb_x23 : rb.x23 = w0)
    (hrb_x26 : rb.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hrb_x29 : rb0.sp - 0x60#64 = rb.x29)
    (hcont_drop1204 : ∀ rb' optChain,
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1204#64)
        (ctx ∗ SendDropChainAt1204 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rb' optChain)
        (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0))
    (hcont_arm : ∀ rb' stPb v1Pb st0,
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + armEntryOffset st0)
        (ctx ∗ SendArmEntry pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed armChainEncPhys armChainEncSlots
          calleeStack rb0 rb' stPb v1Pb st0 ∗ SpqrOnceStorageInv pl)
        (SendExitPostOnce pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x009c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x30 ∗
        ptsTo (sp + 0x30#64) .full u0 ∗ ptsTo (sp + 0x38#64) .full u1 ∗ ptsTo (sp + 0x48#64) .full u2 ∗
        ptsTo (sp + 0x50#64) .full v2 ∗ OptVnRest m.Block stPb.versionNegotiation w0 v0 v1 v2 ∗
        OptChainPBOwn m.Block (sp + 0x60#64) .full stPb.chain ∗
        OptPqRatchetInnerPBOwn m.Block (sp + 0xb0#64) .full stPb.inner ∗
        ptsTo (sp + 0x190#64) .full v0 ∗ ptsTo (sp + 0x1a0#64) .full v1 ∗
        ptsToUninit (sp + 0x1a8#64) (0x1f20 - 0x1a8) ∗
        SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗ ptsToUninit sretPtr 72 ∗
        RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape nextPtr tape ∗ m.Heap pa1 sa1 ∗ SpqrOnceStorageInv pl)
      (SendExitPostOnce pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  intro sp
  have hcode := arm_ctx_send_code hctx
  have hvenf8 := hpl.no_veneers spqrSendCoinsAtom.id 0xf8
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hrb_eq : rb = { rb with sp := sp, x19 := sretPtr, x20 := sp + 0x30#64, x23 := w0, x26 := sp + 0x1260#64, x29 := rb0.sp - 0x60#64 } := by
    cases rb; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb_eq]
  have hv0_eq : leBytes128 (word128OfBytesLE v0 0) = v0 := by
    rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  have hv1_eq : leBytes64 (word64OfBytesLE v1 0) = v1 := (SpqrSendReloc.bytes_eq_leBytes64 hv1).symm
  cases hinner : stPb.inner with
  | none =>
    dsimp only [OptPqRatchetInnerPBOwn]
    refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) ?_
    apply Reaches.exists_left; intro tail216
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
      ⌜(sp + 0xb0#64).toNat + 224 ≤ 2 ^ 64 ∧ tail216.length = 216⌝ ∗ _) ?_
    apply Reaches.pure_left; intro ⟨_, htail216⟩
    have hsret_split : ptsToUninit sretPtr 72 = (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 16 ∗
        ptsToUninit (sretPtr + 0x20#64) 8 ∗ ptsToUninit (sretPtr + 0x28#64) 16 ∗ ptsToUninit (sretPtr + 0x38#64) 16) := by
      rw [ptsToUninit_add (m := 0x38) (n := 16) (by decide), ptsToUninit_add (m := 0x28) (n := 16) (by decide),
        ptsToUninit_add (m := 0x20) (n := 8) (by decide), ptsToUninit_add (m := 0x10) (n := 16) (by decide)]
      simp only [sepConj_assoc]
    refine Reaches.mono_pre (by sep_rw [hsret_split]; exact Entails.rfl) ?_
    refine arm_mat sretPtr 16 (hk := fun q0b _ => ?_); refine arm_mat (sretPtr + 0x10#64) 16 (hk := fun q1b _ => ?_)
    refine arm_mat (sretPtr + 0x20#64) 8 (hk := fun q2b _ => ?_); refine arm_mat (sretPtr + 0x28#64) 16 (hk := fun q3b _ => ?_)
    refine arm_mat (sretPtr + 0x38#64) 16 (hk := fun q4b hq4b => ?_)
    refine reaches_with_roData libsignal_cli_ratchet_cst16_off30Atom (by
      conv_lhs => rw [← sepConj_assoc, pers_dup ctx]
      sep_perm) (ctx_cst16_off30 hpl hctx) (fun halCst h48Cst => ?_)
    sym_steps to 0xdc
    have hcst_bytes : leBytes128 (word128OfBytesLE libsignal_cli_ratchet_cst16_off30Atom.bytes 0) =
        leBytes64 0#64 ++ leBytes64 vecNoneNicheWord := by decide
    try rw [hcst_bytes]
    rw [hv0_eq, hv1_eq, show ptsTo (sp + 0x30#64) .full (leBytes64 w0) = ptsToU64 (sp + 0x30#64) .full w0 from rfl]
    obtain ⟨hsend_res, htape_eq, hnext_eq⟩ := send_of_inner_none F K (tape := tape) hdec hinner
    have hcoins_eq : CoinsState pl dqTape nextPtr tape =
        CoinsState pl dqTape (SpqrSendExtDeps.spqrSendNextPtrAfter F K nextPtr stateBs tape)
          (SpqrSendExtSpqrSpecs.spqrSendTapeAfter F K stateBs tape) := by rw [htape_eq, hnext_eq nextPtr]
    refine Reaches.mono_pre (by
      sep_rw [pack_empty_sendResultOwn m.Block sretPtr q4b hsret_bnd hq4b]
      rw [← hsend_res, hcoins_eq]; exact Entails.rfl) ?_
    dsimp only [ptsToU64]
    refine arm_forget (sp + 0xb0#64) 8 rfl ?_; refine arm_absorb (sp + 0xb0#64) ((sp + 0xb0#64) + 8#64) 8 216 htail216 ?_
    refine arm_absorb (sp + 0xb0#64) (sp + 0x190#64) 224 16 hv0 ?_; refine arm_absorb (sp + 0xb0#64) (sp + 0x1a0#64) 240 8 hv1 ?_
    refine arm_merge (sp + 0xb0#64) (sp + 0x1a8#64) 248 (0x1f20 - 0x1a8) ?_
    rw [show ptsTo (sp + 0x30#64) .full (leBytes64 w0) = ptsToU64 (sp + 0x30#64) .full w0 from rfl]
    cases hslt : w0.slt 1#64 with
    | false =>
      have hsle : (1#64 : BitVec 64).sle w0 = true := by rw [sle_one_eq_not_slt_one, hslt]; rfl
      sym_steps to 0x38c; sym_bind_regs rbNext
      exact Reaches.mono_pre (by sep_cancel)
        (Reaches.frame (SpqrOnceStorageInv pl)
          (finish_vn_to_1204 (pa := pa1) (sa := sa1) (rb := rbNext)
            (optVn := stPb.versionNegotiation) (optChain := stPb.chain) (w0 := w0)
            hpl hcode hrt_ctx hm_ctx deps false
            hsp0 hsp_bnd rfl rfl (arm_simd_eq hsimd2) hslt hv0 hv1 hv2
            hstack_free (by omega) (by omega) (fun rb' => hcont_drop1204 rb' stPb.chain)))
    | true =>
      have hsle : (1#64 : BitVec 64).sle w0 = false := by rw [sle_one_eq_not_slt_one, hslt]; rfl
      sym_steps to 0x1204; sym_bind_regs rbNext
      exact Reaches.mono_pre (by sep_cancel)
        (Reaches.frame (SpqrOnceStorageInv pl)
          (finish_vn_to_1204 (pa := pa1) (sa := sa1) (rb := rbNext)
            (optVn := stPb.versionNegotiation) (optChain := stPb.chain) (w0 := w0)
            hpl hcode hrt_ctx hm_ctx deps true
            hsp0 hsp_bnd rfl rfl (arm_simd_eq hsimd2) hslt hv0 hv1 hv2
            hstack_free (by omega) (by omega) (fun rb' => hcont_drop1204 rb' stPb.chain)))
  | some innerPb =>
    cases innerPb with
    | v1 v1Pb =>
      dsimp only [OptPqRatchetInnerPBOwn]
      refine Reaches.mono_pre (by
        sep_rw [v1StatePBOwn_peek_head m.Block (sp + 0xb0#64) v1Pb]
        simp only [sepExists_sepConj_left]; exact Entails.rfl) ?_
      apply Reaches.exists_left; intro wInner; apply Reaches.exists_left; intro Rv1
      refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
        ⌜wInner ≠ nicheMinus3Word ∧
          ((ptsToU64 (sp + 0xb0#64) .full wInner ∗ Rv1) ⊢ V1StatePBOwn m.Block (sp + 0xb0#64) .full v1Pb)⌝ ∗ _) ?_
      apply Reaches.pure_left; intro ⟨hwInner_ne, hrec_v1⟩
      have hcmn3 := cmn3_bne_of_ne hwInner_ne; sym_steps to 0xf8
      rw [hv0_eq, hv1_eq,
        show ptsTo (sp + 0x30#64) .full (leBytes64 w0) = ptsToU64 (sp + 0x30#64) .full w0 from rfl]
      refine Reaches.mono_pre (by sep_rw [hrec_v1]; exact Entails.rfl) ?_
      refine arm_forget (sp + 0x190#64) 16 hv0 ?_; refine arm_absorb (sp + 0x190#64) (sp + 0x1a0#64) 16 8 hv1 ?_
      refine arm_merge (sp + 0x190#64) (sp + 0x1a8#64) 24 (0x1f20 - 0x1a8) ?_
      have hsplit_fpb : ptsToUninit (sp + 0x190#64) (0x1f20 - 0x190) =
          (ptsToUninit (sp + 0x190#64) 0x7a0 ∗ ptsToUninit (sp + 0x930#64) 16 ∗
            ptsToUninit (sp + 0x940#64) 8 ∗ ptsToUninit (sp + 0x948#64) (0x1260 - 0x948) ∗
            ptsToUninit (sp + 0x1260#64) 0x3a0 ∗ ptsToUninit (sp + 0x1600#64) 0x920) := by
        rw [ptsToUninit_add (m := 0x1470) (n := 0x920) (by decide), ptsToUninit_add (m := 0x10d0) (n := 0x3a0) (by decide),
          ptsToUninit_add (m := 0x7b8) (n := 0x1260 - 0x948) (by decide), ptsToUninit_add (m := 0x7b0) (n := 8) (by decide),
          ptsToUninit_add (m := 0x7a0) (n := 16) (by decide)]
        simp only [BitVec.add_assoc, sepConj_assoc]; rfl
      refine Reaches.mono_pre (by sep_rw [hsplit_fpb]; exact Entails.rfl) ?_
      have hfpb_bnds : (sp + 0xb0#64).toNat + 0xe0 ≤ 2 ^ 64 ∧ (sp + 0xb0#64).toNat % 8 = 0 ∧
          (sp + 0x1260#64).toNat + 0x3a0 ≤ 2 ^ 64 ∧ (sp + 0x1260#64).toNat % 8 = 0 := by
        dsimp [sp]; refine ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩
      sym_call (deps.states_from_pb_ok (sp + 0xb0#64) (sp + 0x1260#64) v1Pb pa1 sa1
        (topStateTight_v1Pb_exists_tight htight hdec hinner))
      have hsimd3 : SimdCalleeSaved rb0 rb_ret := simdCalleeSaved_of_call (arm_simd_eq hsimd2) hcs
      refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) ?_
      apply Reaches.exists_left; intro pa2; apply Reaches.exists_left; intro sa2
      refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
        ⌜pa1 - B.statesFromPbPhys ≤ pa2 ∧ sa1 - B.statesFromPbSlots ≤ sa2⌝ ∗ _) ?_
      apply Reaches.pure_left; intro ⟨hpa2, hsa2⟩
      refine arm_merge (sp + 0xb0#64) (sp + 0x190#64) 0xe0 0x7a0 ?_
      refine arm_mat (sp + 0x930#64) 16 (hk := fun t2 ht2 => ?_); refine arm_mat (sp + 0x940#64) 8 (hk := fun t3 ht3 => ?_)
      cases hfpb : States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb with
      | error sErr =>
        cases sErr with
        | panic p => exact False.elim (not_statesFromPb_panic_of_no_panic hdec hinner hnp hfpb)
        | err err =>
          dsimp only [StatesResultOwn]
          refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) ?_
          apply Reaches.exists_left; intro tail896
          refine Reaches.mono_pre (by
            sep_rw [spqrErrorOwn_to_chunks ((sp + 0x1260#64) + 8#64) err]
            simp only [sepExists_sepConj_left]; exact Entails.rfl) ?_
          apply Reaches.exists_left; intro c0; apply Reaches.exists_left; intro c1
          refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
            ⌜(sp + 0x1260#64).toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail896.length = 896⌝ ∗ (⌜c0.length = 16 ∧ c1.length = 8⌝ ∗ _)) ?_
          apply Reaches.pure_left; intro ⟨_, htail896⟩; apply Reaches.pure_left; intro ⟨hc0, hc1⟩
          refine Reaches.mono_pre (by
            rw [show (sp + 0x1260#64) + 8#64 = sp + 0x1268#64 by bv_omega,
              show (sp + 0x1268#64) + 16#64 = sp + 0x1278#64 by bv_omega,
              show (sp + 0x1260#64) + 0x20#64 = sp + 0x1280#64 by bv_omega]; exact Entails.rfl) ?_
          refine with_sret_err_slots' sretPtr (hk := fun r0 r1 r2 r3 _ _ _ hr3 => ?_)
          sym_steps to 0x388; sym_bind_regs rbErr2
          have hc0_eq : leBytes128 (word128OfBytesLE c0 0) = c0 := by
            rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
          have hx9_niche : ptsTo sretPtr .full (leBytes64 rbErr2.x9) = ptsToU64 sretPtr .full vecNoneNicheWord := rfl
          rw [hx9_niche, hc0_eq, show leBytes64 (word64OfBytesLE c1 0) = c1 from (SpqrSendReloc.bytes_eq_leBytes64 hc1).symm]
          obtain ⟨hsend_res, htape_eq, hnext_eq⟩ := send_of_statesFromPb_err F K (tape := tape) hdec hinner hfpb
          have hcoins_eq : CoinsState pl dqTape nextPtr tape =
              CoinsState pl dqTape (SpqrSendExtDeps.spqrSendNextPtrAfter F K nextPtr stateBs tape)
                (SpqrSendExtSpqrSpecs.spqrSendTapeAfter F K stateBs tape) := by rw [htape_eq, hnext_eq nextPtr]
          refine Reaches.mono_pre (by
            sep_rw [pack_err_sendResultOwn m.Block sretPtr err c0 c1 r3 hsret_bnd hc0 hc1 hr3]
            rw [← hsend_res, hcoins_eq]; exact Entails.rfl) ?_
          refine arm_absorb (sp + 0xb0#64) (sp + 0x930#64) 0x880 16 hc0 ?_; refine arm_absorb (sp + 0xb0#64) (sp + 0x940#64) 0x890 8 hc1 ?_
          refine arm_merge (sp + 0xb0#64) (sp + 0x948#64) 0x898 (0x1260 - 0x948) ?_
          refine arm_absorb (bs := leBytes64 vecNoneNicheWord) (sp + 0xb0#64) (sp + 0x1260#64) (0x1260 - 0xb0) 8 rfl
            (hperm := by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
          refine arm_absorb (sp + 0xb0#64) (sp + 0x1268#64) (0x1268 - 0xb0) 16 hc0 ?_
          refine arm_absorb (sp + 0xb0#64) (sp + 0x1278#64) (0x1278 - 0xb0) 8 hc1 ?_
          refine arm_absorb (sp + 0xb0#64) (sp + 0x1280#64) (0x1280 - 0xb0) 896 htail896 ?_
          refine arm_merge (sp + 0xb0#64) (sp + 0x1600#64) (0x1600 - 0xb0) 0x920 ?_
          cases hslt : w0.slt 1#64 with
          | true =>
            sym_steps to 0x1204; sym_bind_regs rbNext
            exact Reaches.mono_pre (by sep_cancel)
              (Reaches.frame (SpqrOnceStorageInv pl)
                (finish_vn_to_1204 (pa := pa2) (sa := sa2) (rb := rbNext)
                  (optVn := stPb.versionNegotiation) (optChain := stPb.chain) (w0 := w0)
                  hpl hcode hrt_ctx hm_ctx deps true
                  hsp0 hsp_bnd rfl rfl (arm_simd_eq hsimd3) hslt hv0 hv1 hv2
                  hstack_free (by omega) (by omega) (fun rb' => hcont_drop1204 rb' stPb.chain)))
          | false =>
            sym_steps to 0x38c; sym_bind_regs rbNext
            exact Reaches.mono_pre (by sep_cancel)
              (Reaches.frame (SpqrOnceStorageInv pl)
                (finish_vn_to_1204 (pa := pa2) (sa := sa2) (rb := rbNext)
                  (optVn := stPb.versionNegotiation) (optChain := stPb.chain) (w0 := w0)
                  hpl hcode hrt_ctx hm_ctx deps false
                  hsp0 hsp_bnd rfl rfl (arm_simd_eq hsimd3) hslt hv0 hv1 hv2
                  hstack_free (by omega) (by omega) (fun rb' => hcont_drop1204 rb' stPb.chain)))
      | ok st0 =>
        dsimp only [StatesResultOwn]; sym_bind_regs rbOk
        have hpack_vn := optVnOwn_of_split m.Block (sp + 0x30#64) stPb.versionNegotiation
          w0 v0 v1 v2 (by dsimp [sp]; bv_omega) hv0 hv1 hv2
        rw [show (sp + 0x30#64) + 8#64 = sp + 0x38#64 by bv_omega,
          show (sp + 0x30#64) + 24#64 = sp + 0x48#64 by bv_omega,
          show (sp + 0x30#64) + 32#64 = sp + 0x50#64 by bv_omega] at hpack_vn
        exact Reaches.mono_pre (by sep_rw [hpack_vn]; sep_perm)
          (step_from_pb_ok_00fc (pa2 := pa2) (sa2 := sa2) (rb := rbOk)
            hpl hctx hsp0 hsp_bnd (arm_simd_eq hsimd3) hsret_al hsret_bnd hdec hinner hfpb
            hterm hnp (by omega) (by omega) (by omega) (by omega) ht2 ht3
            rfl rfl rfl rfl rfl (fun rb' => hcont_arm rb' stPb v1Pb st0))

set_option maxHeartbeats 350000 in
/-- Verifies `0x0000..0x0174` and `0x036c..0x039c` of `spqrSendCoinsAtom`, reducing entry
execution to `send_epilogue_121c_ok`, `SendDropChainAt1204`, and `SendArmEntry` (`0-sorry`). -/
theorem send_prologue_dispatch_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed calleeStack : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (armChainEncPhys armChainEncSlots : Nat) (rb0 : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hphys : B.decodeStatePhys stateBs.length + B.statesFromPbPhys + armChainEncPhys ≤ physNeed)
    (hslots : B.decodeStateSlots stateBs.length + B.statesFromPbSlots + armChainEncSlots ≤ slotsNeed)
    (hstack_dec : B.decodeStateStack ≤ calleeStack) (hstack_fpb : B.statesFromPbStack ≤ calleeStack)
    (hstack_free : m.freeStackNeed ≤ calleeStack)
    (hcont_drop1204 : ∀ rb optChain,
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1204#64)
        (ctx ∗ SendDropChainAt1204 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rb optChain)
        (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0))
    (hcont_arm : ∀ rb stPb v1Pb st0,
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + armEntryOffset st0)
        (ctx ∗ SendArmEntry pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed armChainEncPhys armChainEncSlots
          calleeStack rb0 rb stPb v1Pb st0 ∗ SpqrOnceStorageInv pl)
        (SendExitPostOnce pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0)) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (0x1f80 + calleeStack) ∗
        (spqrSendCoinsSpec pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed (0x1f80 + calleeStack)).pre rb0)
      (SendExitPostOnce pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  have hcode := arm_ctx_send_code hctx; have hven4c := hpl.no_veneers spqrSendCoinsAtom.id 0x4c
  have hven98 := hpl.no_veneers spqrSendCoinsAtom.id 0x98; have hvenf8 := hpl.no_veneers spqrSendCoinsAtom.id 0xf8
  dsimp only [spqrSendCoinsSpec]
  refine Reaches.mono_pre (by
    sep_rw [stackBelow_sp_bound rb0.sp (0x1f80 + calleeStack)]; sep_frame; exact Entails.rfl : _ ⊢
      ⌜0x1f80 + calleeStack ≤ rb0.sp.toNat⌝ ∗
      (⌜rb0.x0 = sretPtr ∧ rb0.x1 = stateHdrPtr ∧ sretPtr.toNat % 8 = 0 ∧
        sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ stateHdrPtr.toNat % 8 = 0 ∧ stateHdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
        stateBs.length ≤ 300000 ∧ TopStateTight F K stateBs ∧
        SpqrSendOwn.SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape) ∧
        CryptoVerification.LibsignalSpqrV1.sendPanicsPureB
          (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) = false ∧
        physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗ _)) ?_
  apply Reaches.pure_left; intro hsp_bnd; apply Reaches.pure_left
  rintro ⟨hx0, hx1, hsret_al, hsret_bnd, hhdr_al, hhdr_bnd, hbs_len, htight, hterm, hnp, hpn_le, hsn_le⟩
  let sp := rb0.sp - 0x1f80#64; let sp1 := rb0.sp - 0x60#64
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have halloc : StackBelow rb0.sp (0x1f80 + calleeStack) ⊢
      StackBelow sp calleeStack ∗ ptsToUninit sp 8 ∗ ptsToUninit (sp + 8#64) 0xf18 ∗
      ptsToUninit (sp + 0xf20#64) 8 ∗ ptsToUninit (sp + 0xf28#64) 0x338 ∗
      ptsToUninit (sp + 0x1260#64) 0x160 ∗ ptsToUninit (sp + 0x13c0#64) 0xb60 ∗
      ptsToUninit sp1 16 ∗ ptsToUninit (sp1 + 16#64) 16 ∗ ptsToUninit (sp1 + 32#64) 16 ∗
      ptsToUninit (sp1 + 48#64) 16 ∗ ptsToUninit (sp1 + 64#64) 16 ∗ ptsToUninit (sp1 + 80#64) 16 := by
    refine Entails.trans (stackBelow_alloc (sp := rb0.sp) (cap := 0x1f80 + calleeStack) (frame := 0x1f80) (by omega)) ?_
    apply pure_sepConj_elim_left; intro _
    rw [show (0x1f80 + calleeStack) - 0x1f80 = calleeStack by omega,
      show rb0.sp - BitVec.ofNat 64 0x1f80 = sp from rfl, ptsToUninit_add (m := 0x1f20) (n := 0x60) (by decide),
      show sp + BitVec.ofNat 64 0x1f20 = sp1 by dsimp [sp, sp1]; bv_omega,
      ptsToUninit_add (m := 0x13c0) (n := 0xb60) (by decide), ptsToUninit_add (m := 0x1260) (n := 0x160) (by decide),
      ptsToUninit_add (m := 0xf28) (n := 0x338) (by decide), ptsToUninit_add (m := 0xf20) (n := 8) (by decide),
      ptsToUninit_add (m := 8) (n := 0xf18) (by decide), ptsToUninit_add (addr := sp1) (m := 80) (n := 16) (by decide),
      ptsToUninit_add (addr := sp1) (m := 64) (n := 16) (by decide), ptsToUninit_add (addr := sp1) (m := 48) (n := 16) (by decide),
      ptsToUninit_add (addr := sp1) (m := 32) (n := 16) (by decide), ptsToUninit_add (addr := sp1) (m := 16) (n := 16) (by decide)]
    sep_perm
  refine Reaches.mono_pre (by sep_rw [halloc]; exact Entails.rfl) ?_
  refine arm_mat sp1 16 (hk := fun sv0 _ => ?_); refine arm_mat (sp1 + 16#64) 16 (hk := fun sv1 _ => ?_)
  refine arm_mat (sp1 + 32#64) 16 (hk := fun sv2 _ => ?_); refine arm_mat (sp1 + 48#64) 16 (hk := fun sv3 _ => ?_)
  refine arm_mat (sp1 + 64#64) 16 (hk := fun sv4 _ => ?_); refine arm_mat (sp1 + 80#64) 16 (hk := fun sv5 _ => ?_)
  refine arm_mat (sp + 0xf20#64) 8 (hk := fun bsP1 _ => ?_); refine arm_mat sp 8 (hk := fun bsP2 _ => ?_)
  have hrb0_regs : regsOwn rb0 = regsOwn { rb0 with x0 := sretPtr, x1 := stateHdrPtr } := by
    cases rb0; dsimp only at hx0 hx1 ⊢; subst hx0 hx1; rfl
  dsimp only [sp, sp1]; rw [hrb0_regs]; sym_steps to 0x4c
  have hsave := pack_savedCalleeRegs (rb0.sp - 0x60#64) rb0
  try rw [show rb0.sp - 96#64 - 4096#64 - 3872#64 = sp by dsimp [sp]; bv_omega]
  rw [show rb0.sp - 0x1f80#64 = sp from rfl]
  refine Reaches.mono_pre (by sep_rw [hsave]; exact Entails.rfl) ?_
  refine arm_forget sp 8 rfl ?_; refine arm_merge sp (sp + 8#64) 8 0xf18 ?_
  refine arm_absorb sp (sp + 0xf20#64) 0xf20 8 rfl ?_; refine arm_merge sp (sp + 0xf28#64) 0xf28 0x338 ?_
  have hdec_bnd : (sp + 0x1260#64).toNat + 0x160 ≤ 2 ^ 64 ∧ (sp + 0x1260#64).toNat % 8 = 0 := by
    dsimp [sp]; constructor <;> bv_omega
  sym_call (deps.decode_state_ok stateHdrPtr (sp + 0x1260#64) dqState stateBs physAvail slotsAvail hbs_len htight)
  have hsimd1 : SimdCalleeSaved rb0 rb_ret :=
    simdCalleeSaved_of_call (by (try dsimp); exact arm_simd_eq (simdCalleeSaved_refl rb0)) hcs
  refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) ?_
  apply Reaches.exists_left; intro pa1; apply Reaches.exists_left; intro sa1
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
    ⌜physAvail - B.decodeStatePhys stateBs.length ≤ pa1 ∧ slotsAvail - B.decodeStateSlots stateBs.length ≤ sa1⌝ ∗ _) ?_
  apply Reaches.pure_left; intro ⟨hpa1, hsa1⟩
  have hsplit_tmp : ptsToUninit sp 0x1260 = (ptsToUninit sp 0x190 ∗ ptsToUninit (sp + 0x190#64) 16 ∗
      ptsToUninit (sp + 0x1a0#64) 8 ∗ ptsToUninit (sp + 0x1a8#64) (0x1260 - 0x1a8)) := by
    rw [ptsToUninit_add (m := 0x1a8) (n := 0x1260 - 0x1a8) (by decide),
      ptsToUninit_add (m := 0x1a0) (n := 8) (by decide), ptsToUninit_add (m := 0x190) (n := 16) (by decide)]
    simp only [sepConj_assoc]
  refine Reaches.mono_pre (by sep_rw [hsplit_tmp]; exact Entails.rfl) ?_
  refine arm_mat (sp + 0x190#64) 16 (hk := fun t0 _ => ?_); refine arm_mat (sp + 0x1a0#64) 8 (hk := fun t1 _ => ?_)
  cases hdec : spqrDecodeState stateBs with
  | error err =>
    dsimp only [PqRatchetStateResultOwn]
    refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) ?_
    apply Reaches.exists_left; intro tail320
    refine Reaches.mono_pre (by
      sep_rw [spqrErrorOwn_to_chunks ((sp + 0x1260#64) + 8#64) err]
      simp only [sepExists_sepConj_left]; exact Entails.rfl) ?_
    apply Reaches.exists_left; intro c0; apply Reaches.exists_left; intro c1
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
      ⌜(sp + 0x1260#64).toNat + 0x160 ≤ 2 ^ 64 ∧ tail320.length = 320⌝ ∗ (⌜c0.length = 16 ∧ c1.length = 8⌝ ∗ _)) ?_
    apply Reaches.pure_left; intro ⟨_, htail320⟩; apply Reaches.pure_left; intro ⟨hc0, hc1⟩
    refine Reaches.mono_pre (by
      rw [show (sp + 0x1260#64) + 8#64 = sp + 0x1268#64 by bv_omega,
        show (sp + 0x1268#64) + 16#64 = sp + 0x1278#64 by bv_omega,
        show (sp + 0x1260#64) + 0x20#64 = sp + 0x1280#64 by bv_omega]; exact Entails.rfl) ?_
    refine with_sret_err_slots' sretPtr (hk := fun r0 r1 r2 r3 _ _ _ hr3 => ?_)
    sym_steps to 0x121c; sym_bind_regs rbErr
    have hc0_eq : leBytes128 (word128OfBytesLE c0 0) = c0 := by
      rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
    have hx9_niche : ptsTo sretPtr .full (leBytes64 rbErr.x9) = ptsToU64 sretPtr .full vecNoneNicheWord := rfl
    rw [hx9_niche, hc0_eq, show leBytes64 (word64OfBytesLE c1 0) = c1 from (SpqrSendReloc.bytes_eq_leBytes64 hc1).symm]
    obtain ⟨hsend_res, htape_eq, hnext_eq⟩ := send_of_decodeState_error F K (tape := tape) hdec
    refine Reaches.mono_pre (by sep_rw [pack_err_sendResultOwn m.Block sretPtr err c0 c1 r3 hsret_bnd hc0 hc1 hr3]; exact Entails.rfl) ?_
    dsimp only [ptsToU64]
    refine arm_absorb sp (sp + 0x190#64) 0x190 16 hc0 ?_; refine arm_absorb sp (sp + 0x1a0#64) 0x1a0 8 hc1 ?_
    refine arm_merge sp (sp + 0x1a8#64) 0x1a8 (0x1260 - 0x1a8) ?_; refine arm_absorb sp (sp + 0x1260#64) 0x1260 8 rfl ?_
    refine arm_absorb sp (sp + 0x1268#64) 0x1268 16 hc0 ?_; refine arm_absorb sp (sp + 0x1278#64) 0x1278 8 hc1 ?_
    refine arm_absorb sp (sp + 0x1280#64) 0x1280 320 htail320 ?_; refine arm_merge sp (sp + 0x13c0#64) 0x13c0 0xb60 ?_
    refine Reaches.mono_pre ?_
      (Reaches.frame (SpqrOnceStorageInv pl)
        (send_epilogue_121c_ok F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rbErr hcode))
    unfold SendEpilogueAt121c; dsimp only; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    rw [hsend_res, htape_eq, hnext_eq nextPtr]
    refine Entails.trans ?_ (sepExists_intro _ pa1); refine Entails.trans ?_ (sepExists_intro _ sa1)
    sep_cancel; exact ⟨rfl, hsp0, hsp_bnd, by dsimp [rbErr]; exact arm_simd_eq hsimd1, by omega, by omega⟩
  | ok stPb =>
    dsimp only [PqRatchetStateResultOwn, PqRatchetStatePBOwn]
    refine Reaches.mono_pre (by
      sep_rw [optVnOwn_to_split m.Block (sp + 0x1260#64) stPb.versionNegotiation (by have := hdec_bnd.1; omega)]
      simp only [sepExists_sepConj_left]; exact Entails.rfl) ?_
    apply Reaches.exists_left; intro w0; apply Reaches.exists_left; intro v0
    apply Reaches.exists_left; intro v1; apply Reaches.exists_left; intro v2
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
      ⌜(sp + 0x1260#64).toNat + 0x160 ≤ 2 ^ 64⌝ ∗
      (⌜w0 ≠ nicheMinus2Word ∧ v0.length = 16 ∧ v1.length = 8 ∧ v2.length = 16⌝ ∗ _)) ?_
    apply Reaches.pure_left; intro _; apply Reaches.pure_left; intro ⟨hw0_ne, hv0, hv1, hv2⟩
    have hrel320 := ((SpqrSendReloc.relocatable_ptsTo v2 hv2).seq
      ((relocatable_optChainPBOwn m.Block stPb.chain).seq (relocatable_optPqRatchetInnerPBOwn m.Block stPb.inner)))
      (sp + 0x1280#64) (by dsimp [sp]; bv_omega)
    dsimp only at hrel320
    refine Reaches.mono_pre (by
      rw [show (sp + 0x1260#64) + 32#64 = sp + 0x1280#64 by bv_omega,
        show (sp + 0x1260#64) + 0x30#64 = (sp + 0x1280#64) + BitVec.ofNat 64 16 by bv_omega,
        show (sp + 0x1260#64) + 0x80#64 = ((sp + 0x1280#64) + BitVec.ofNat 64 16) + BitVec.ofNat 64 80 by bv_omega,
        show (sp + 0x1260#64) + 8#64 = sp + 0x1268#64 by bv_omega,
        show (sp + 0x1260#64) + 24#64 = sp + 0x1278#64 by bv_omega]
      sep_rw [hrel320]; simp only [sepExists_sepConj_left]; exact Entails.rfl) ?_
    apply Reaches.exists_left; intro bs320; apply Reaches.exists_left; intro H320
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
      ⌜bs320.length = 16 + (80 + 224) ∧ (∀ dst : BitVec 64, dst.toNat + (16 + (80 + 224)) ≤ 2 ^ 64 →
        (ptsTo dst .full bs320 ∗ H320) ⊢ ptsTo dst .full v2 ∗ OptChainPBOwn m.Block (dst + BitVec.ofNat 64 16) .full stPb.chain ∗
          OptPqRatchetInnerPBOwn m.Block ((dst + BitVec.ofNat 64 16) + BitVec.ofNat 64 80) .full stPb.inner)⌝ ∗ _) ?_
    apply Reaches.pure_left; intro ⟨hbs320, hrec320⟩
    have hsplit_190 : ptsToUninit sp 0x190 = (ptsToUninit sp 0x30 ∗ ptsToUninit (sp + 0x30#64) 8 ∗
        ptsToUninit (sp + 0x38#64) 16 ∗ ptsToUninit (sp + 0x48#64) 8 ∗ ptsToUninit (sp + 0x50#64) 0x140) := by
      rw [ptsToUninit_add (m := 0x50) (n := 0x140) (by decide), ptsToUninit_add (m := 0x48) (n := 8) (by decide),
        ptsToUninit_add (m := 0x38) (n := 16) (by decide), ptsToUninit_add (m := 0x30) (n := 8) (by decide)]
      simp only [sepConj_assoc]
    refine Reaches.mono_pre (by sep_rw [hsplit_190]; exact Entails.rfl) ?_
    have hcmn2 := cmn2_bne_of_ne hw0_ne
    have h50_b : (sp + 0x50#64).toNat + 320 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
    have h1280_b2 : (sp + 0x1280#64).toNat + 320 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
    have hv0_eq : leBytes128 (word128OfBytesLE v0 0) = v0 := by
      rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
    have hv1_eq : leBytes64 (word64OfBytesLE v1 0) = v1 := (SpqrSendReloc.bytes_eq_leBytes64 hv1).symm
    sym_steps to 0x98; sym_call (arm_ctx_memcpy_ok .full bs320 hpl hctx)
    have hsimd2 : SimdCalleeSaved rb0 rb_ret := simdCalleeSaved_of_call (arm_simd_eq hsimd1) hcs
    have hout320 := hrec320 (sp + 0x50#64) (by dsimp [sp]; bv_omega)
    rw [show (sp + 0x50#64) + BitVec.ofNat 64 16 = sp + 0x60#64 by bv_omega,
      show (sp + 0x60#64) + BitVec.ofNat 64 80 = sp + 0xb0#64 by bv_omega] at hout320
    refine Reaches.mono_pre (by sep_rw [hout320]; exact Entails.rfl) ?_
    dsimp only [ptsToU64]
    refine arm_absorb (sp + 0x1a8#64) (sp + 0x1260#64) (0x1260 - 0x1a8) 8 rfl ?_
    refine arm_absorb (sp + 0x1a8#64) (sp + 0x1268#64) (0x1268 - 0x1a8) 16 hv0 ?_
    refine arm_absorb (sp + 0x1a8#64) (sp + 0x1278#64) (0x1278 - 0x1a8) 8 hv1 ?_
    refine arm_absorb (sp + 0x1a8#64) (sp + 0x1280#64) (0x1280 - 0x1a8) 320 hbs320 ?_
    refine arm_merge (sp + 0x1a8#64) (sp + 0x13c0#64) (0x13c0 - 0x1a8) 0xb60 ?_
    refine arm_mat (sp + 0x30#64) 8 (hk := fun u0 hu0 => ?_); refine arm_mat (sp + 0x38#64) 16 (hk := fun u1 hu1 => ?_)
    refine arm_mat (sp + 0x48#64) 8 (hk := fun u2 hu2 => ?_)
    rw [hv0_eq, hv1_eq]; sym_bind_regs rb9c
    exact Reaches.mono_pre (by sep_perm)
      (step_decode_ok_009c (rb := rb9c) m F K B hpl hctx hrt_ctx hm_ctx deps hsp0 hsp_bnd
        (by dsimp [rb9c]; exact arm_simd_eq hsimd2) hsret_al hsret_bnd htight
        hdec hterm hnp hphys hslots hpn_le hsn_le hpa1 hsa1 hstack_fpb hstack_free
        hv0 hv1 hv2 hu0 hu1 hu2
        rfl rfl rfl rfl rfl rfl
        hcont_drop1204 hcont_arm)

end LibsignalBinary.Proofs.Cli.SpqrSendPrologue
