/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeDrops3
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import GeneratedLean.CliAtoms

/-!
# `message_decrypt_prekey` Stage B Store Tail (`Cli.HandshakeDecryptPrekey3b`)

Proves `mdp_store_session_from_03c0` (`+0x03c0 -> +0x0408 -> +0x0454..+0x0518 / +0x076c -> +0x35bc`
on `Ok`, or `-> +0x04f0 -> +0x0544 -> +0x3558` on `Err`) and re-exports
`HandshakeDecryptPrekey3b1..3b2` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk
  Reaches ReachesAt StackBelow regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepConj_elim_right pure_sepConj_intro_left sepExists_intro sepImp_intro ptsTo_append)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (cst8Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word RustVecU8Own
  RustVecU8SliceOwn RustVecVecU8Own ProtoSessionData SessionStructureOwn
  OptSessionStructureOwn SessionRecordRawOwn)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (addressTextBytes CliAddressRef CliAddressOwn
  PollReadyUnitResultOwn PollReadyVecResultOwn DirOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (storeSessionFutVtAtom dirUpsert)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (storeSessionSpec boxed32Ptr3TraitSpec storeSessionPollSpec
  boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  storeSessionPollSpec_frameX16 storeSessionPollSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl shiftAtomPl_atomAddr_self)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (reaches_bind_framed)
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (pure_eq_emp reaches_mat_uninit
  ofNat64_toNat ofNat64_eq_zero_iff reloc_vecU8)
open LibsignalBinary.Proofs.Cli.HandshakeDrops3 (handshake_drop_glue_session_structure_hrm_ok)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_hrm_ctx reaches_forget_vecHdr24
  reaches_forget_vec_data ofNat64_eq_one_iff ofNat64_sub_one ofNat64_add_one_ne_zero)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (leBytes128_word128_exact
  reaches_blr_call relocHead_speAny)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  reaches_apply_sub sessionStructure_peek_cap)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (MdpSavedRegs SimdV10To15Eq
  simdV10To15Eq_step boxedFut32Ptr3_to_raw vt_slot_store_session)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpArgs MdpArgsValid simdV10To15Eq_upd
  HasCtx reaches_pers_extract reaches_bupd_sub reaches_with_fut_vt sepImp_mp_swap
  liftMdpSymOk liftMdpAtomOk reaches_with_mdpSub mdp_exit_at_35bc)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (MdpArgsBlock uninit_merge
  reaches_forget_at reaches_exit_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 (reaches_forget_argsBlock repack_tail36_3558)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1 (mdpWin025cAtom mdpWin076cAtom
  mdpWin025cAtom_ok mdpWin076cAtom_ok regs_eq_of_fields neg3_add3_ne_zero neg2_add2_ne_zero
  split_vec24_4_16_4 MdpFutDropSite mdp_fut_drop_025c mdp_store_err_free_pt_0544)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  LibsignalBinary.Proofs.Protocol.DropGlue.dropGlueSessionStructureSpec_frameX16
  LibsignalBinary.Proofs.Protocol.DropGlue.dropGlueSessionStructureSpec_frameX30
  boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  storeSessionPollSpec_frameX16 storeSessionPollSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

private theorem reaches_pers_extract_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P Q : SepProp} [SepPersistent ctx] [hd : HasCtx ctx P] {post : BitVec 64 → SepProp}
    (hq : ctx ⊢ Q) (hk : Reaches onExit pc (Q ∗ P) post) : Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hd.dup (sepConj_mono_left P hq)) hk

private theorem reaches_finish_ex {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {Q : MachineRegs → Prop} {R : MachineRegs → SepProp}
    (r : MachineRegs) (hq : Q r) (h : P ⊢ R r) :
    Reaches onExit pc P (fun pc' => ⌜pc' = pc⌝ ∗ ∃ₛ r', ⌜Q r'⌝ ∗ R r') :=
  Reaches.mono_pre (Entails.trans (pure_sepConj_intro_left hq h)
    (sepExists_intro (fun r' => ⌜Q r'⌝ ∗ R r') r)) (Reaches.refl onExit pc _)

/-- Drops one `RustVecU8Own` element at `+0x049c -> +0x0490` inside `mdpWin025cAtom`. -/
private theorem mdp_drop_vec_elem_049c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {rb0 rb : MachineRegs} {spF outerBuf curPtr nVal : BitVec 64} {rem pa sa : Nat}
    {w22v : BitVec 32} {v : List (BitVec 8)}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hfree : m.freeStackNeed ≤ rem)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr)
    (hx21 : rb.x21 = outerBuf) (hw22 : rb.x22.truncate 32 = w22v)
    (hx23 : rb.x23 = nVal) (hx24 : rb.x24 = curPtr + 8#64) (hx27 : rb.x27 = spF + 0x220#64)
    (hsimd : SimdV10To15Eq rb0 rb) :
    ReachesAt onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x049c#64)
      (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0490#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ RustVecU8Own m.Block curPtr .full v ∗ m.Heap pa sa)
      (∃ₛ r1 : MachineRegs,
        ⌜r1.sp = spF ∧ r1.x19 = a.futPtr ∧ r1.x20 = a.pollSretPtr ∧ r1.x21 = outerBuf ∧
          r1.x22.truncate 32 = w22v ∧ r1.x23 = nVal ∧ r1.x24 = curPtr + 8#64 ∧
          r1.x27 = spF + 0x220#64 ∧ SimdV10To15Eq rb0 r1⌝ ∗
        regsOwn r1 ∗ StackBelow spF rem ∗ ptsToUninit curPtr 24 ∗ m.Heap pa sa) := by
  unfold ReachesAt; sym_open_inv [RustVecU8Own]
  refine reaches_with_mdpSub mdpWin025cAtom 0x25c 0x240 hpl hctx mdpWin025cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub hno_ven => ?_
  have _ := hsub
  have hr : rb = { rb with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := outerBuf,
                           x23 := nVal, x24 := curPtr + 8#64, x27 := spF + 0x220#64 } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx23 hx24 hx27 ⊢
    rw [hsp, hx19, hx20, hx21, hx23, hx24, hx27]
  rw [hr]; sym_steps 1; sym_branch hcbz
  · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz
    subst hc0; simp only [↓reduceIte]; sym_bind_regs r1; refine reaches_exit_sub pl ctx 0x0490#64 ?_
    refine reaches_forget_vecHdr24 curPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
    exact reaches_finish_ex r1 ⟨rfl, rfl, rfl, rfl, hw22, rfl, rfl, rfl, simdV10To15Eq_upd hsimd⟩ (by sep_cancel)
  · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz
    simp only [hc_ne, ↓reduceIte]
    refine reaches_forget_vec_data bufPtr cap _ (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_
    sym_steps 2; have _ := hno_ven mdpWin025cAtom.id 0x250; have _ := hsp_al; have _ := hfree
    sym_call (liftMdpSymOk mdpWin025cAtom 0x25c (dealloc_no_refund_in_hrm_ctx m bufPtr cap pa sa hpl hrt hm))
    have hcs := ‹CalleeSavedPreserved _ _›; sym_steps 1; sym_bind_regs r1
    refine reaches_exit_sub pl ctx 0x0490#64 ?_
    refine reaches_forget_vecHdr24 curPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
    exact reaches_finish_ex r1 ⟨rfl, rfl, rfl, rfl, hw22, rfl, rfl, rfl,
      simdV10To15Eq_upd (simdV10To15Eq_step hsimd hcs)⟩ (by sep_cancel)

/-- Drops a non-empty `RustVecU8SliceOwn` (`+0x049c..+0x04b0 -> +0x04f8`) in `mdpWin025cAtom`. -/
private theorem mdp_drop_prev_slice_049c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {rb0 : MachineRegs} {spF outerBuf : BitVec 64} {rem pa sa : Nat} {w22v : BitVec 32}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hfree : m.freeStackNeed ≤ rem)
    (vs : List (List (BitVec 8))) :
    ∀ (v : List (BitVec 8)) (curPtr : BitVec 64) (rb : MachineRegs),
      (v :: vs).length < 2 ^ 63 → curPtr.toNat + 24 * (v :: vs).length ≤ 2 ^ 64 →
      rb.sp = spF → rb.x19 = a.futPtr → rb.x20 = a.pollSretPtr → rb.x21 = outerBuf →
      rb.x22.truncate 32 = w22v → rb.x23 = BitVec.ofNat 64 (v :: vs).length →
      rb.x24 = curPtr + 8#64 → rb.x27 = spF + 0x220#64 → SimdV10To15Eq rb0 rb →
      ReachesAt onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x049c#64)
        (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x04f8#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ RustVecU8SliceOwn m.Block curPtr .full (v :: vs) ∗ m.Heap pa sa)
        (∃ₛ rOut : MachineRegs,
          ⌜rOut.sp = spF ∧ rOut.x19 = a.futPtr ∧ rOut.x20 = a.pollSretPtr ∧ rOut.x21 = outerBuf ∧
            rOut.x22.truncate 32 = w22v ∧ rOut.x27 = spF + 0x220#64 ∧ SimdV10To15Eq rb0 rOut⌝ ∗
          regsOwn rOut ∗ StackBelow spF rem ∗ ptsToUninit curPtr (24 * (v :: vs).length) ∗ m.Heap pa sa) := by
  induction vs with
  | nil =>
    intro v curPtr rb hlen63 hbnd hsp h19 h20 h21 hw22 h23 h24 h27 hsimd
    unfold ReachesAt; dsimp only [RustVecU8SliceOwn, List.length_singleton]; rw [sepConj_emp]
    have _ := hlen63; have _ := hbnd
    refine reaches_pers_extract (Entails.rfl : ctx ⊢ ctx) ?_
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (mdp_drop_vec_elem_049c m a (pa := pa) (sa := sa) hpl hctx hrt hm hsp_al hfree
        hsp h19 h20 h21 hw22 h23 h24 h27 hsimd) ?_
    sym_open_inv as ⟨r1, r_sp, r19, r20, r21, r22, r23, r24, r27, hs1⟩
    refine reaches_with_mdpSub mdpWin025cAtom 0x25c 0x234 hpl hctx mdpWin025cAtom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
    have _ := hsub
    rw [regs_eq_of_fields r1
      { r1 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
                x21 := outerBuf, x23 := 1#64, x24 := curPtr + 8#64, x27 := spF + 0x220#64 }
      (hsp := r_sp) (h19 := r19) (h20 := r20) (h21 := r21) (h23 := r23) (h24 := r24) (h27 := r27)]
    sym_steps 3; sym_bind_regs rOut; refine reaches_exit_sub pl ctx 0x04f8#64 ?_
    rw [Nat.mul_one]
    exact reaches_finish_ex rOut ⟨rfl, rfl, rfl, rfl, r22, rfl, simdV10To15Eq_upd hs1⟩ (by sep_cancel)
  | cons v2 vs2 ih =>
    intro v curPtr rb hlen63 hbnd hsp h19 h20 h21 hw22 h23 h24 h27 hsimd
    unfold ReachesAt
    let nRem := (v2 :: vs2).length
    have hcons : RustVecU8SliceOwn m.Block curPtr .full (v :: v2 :: vs2) =
        (RustVecU8Own m.Block curPtr .full v ∗ RustVecU8SliceOwn m.Block (curPtr + 24#64) .full (v2 :: vs2)) := rfl
    rw [hcons]
    refine reaches_pers_extract (Entails.rfl : ctx ⊢ ctx) ?_
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (mdp_drop_vec_elem_049c m a (pa := pa) (sa := sa) hpl hctx hrt hm hsp_al hfree
        hsp h19 h20 h21 hw22 h23 h24 h27 hsimd) ?_
    sym_open_inv as ⟨r1, r_sp, r19, r20, r21, r22, r23, r24, r27, hs1⟩
    refine reaches_with_mdpSub mdpWin025cAtom 0x25c 0x234 hpl hctx mdpWin025cAtom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
    have _ := hsub
    rw [regs_eq_of_fields r1
      { r1 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
                x21 := outerBuf, x23 := BitVec.ofNat 64 (nRem + 1), x24 := curPtr + 8#64, x27 := spF + 0x220#64 }
      (hsp := r_sp) (h19 := r19) (h20 := r20) (h21 := r21) (h23 := r23) (h24 := r24) (h27 := r27)]
    sym_steps 2; sym_branch hbeq
    · exfalso
      have h1 := (ofNat64_eq_one_iff (n := nRem + 1)
        (by dsimp only [nRem, List.length_cons] at hlen63 ⊢; omega)).mp hbeq
      dsimp only [nRem, List.length_cons] at h1; omega
    · sym_bind_regs r2
      refine reaches_exit_sub pl ctx 0x049c#64 ?_ (hpc := by rw [shiftAtomPl_atomAddr_self]; bv_omega)
      have hx23_2 : r2.x23 = BitVec.ofNat 64 nRem :=
        ofNat64_sub_one (n := nRem + 1) (by omega) (by dsimp only [nRem, List.length_cons] at hlen63 ⊢; omega)
      have hx24_2 : r2.x24 = (curPtr + 24#64) + 8#64 := by dsimp only [r2]; bv_omega
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (ih v2 (curPtr + 24#64) r2 (by dsimp only [List.length_cons] at hlen63 ⊢; omega)
          (by dsimp only [List.length_cons] at hbnd ⊢; bv_omega)
          rfl rfl rfl rfl r22 hx23_2 hx24_2 rfl (simdV10To15Eq_upd hs1)) ?_
      sym_open_inv as ⟨r3, p1, p2, p3, p4, p5, p6, hs3⟩
      have hm_u : (ptsToUninit curPtr 24 ∗ ptsToUninit (curPtr + 24#64) (24 * nRem)) =
          ptsToUninit curPtr (24 * (v :: v2 :: vs2).length) :=
        uninit_merge curPtr 24 (24 * nRem) (24 * (v :: v2 :: vs2).length)
          (by dsimp only [nRem, List.length_cons]; omega)
          (by dsimp only [List.length_cons] at hbnd ⊢; omega)
      sep_rw [hm_u]
      exact reaches_finish_ex r3 ⟨p1, p2, p3, p4, p5, p6, hs3⟩ (by sep_cancel)

set_option maxHeartbeats 400000 in
/-- Steps `+0x03c0..+0x0518 / +0x076c -> +0x35bc` (`store_session` + synchronous `poll` + future drop,
dropping `SessionRecordRawOwn` and returning `Ok(pt)` on `sops.sessEnc = some serBs`, or exiting via
`+0x04f0 -> +0x0544 -> +0x3558` on `sops.sessEnc = none`). -/
theorem mdp_store_session_from_03c0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {dqR : Dfrac}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chSess : DirChanges} {prev : List (List (BitVec 8))} {sd'' : ProtoSessionData}
    {pt : List (BitVec 8)}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (ha : MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 208 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hrn_len : rName.length ≤ 8180)
    (hch_cap : chSess.length ≤ 64)
    (hser_bnd : sops.sessSerBounded prev (some sd''))
    (hpa : mallocPhysCost 32 + sops.sessPollPhys ≤ pa)
    (hsa : mallocSlotsCost 32 + sops.sessPollSlots ≤ sa)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr)
    (hx26 : rb.x26 = (rb0.sp - 0xcf0#64) + 0x380#64)
    (hx27 : rb.x27 = (rb0.sp - 0xcf0#64) + 0x220#64) (hx28 : rb.x28 = a.cxPtr)
    (hsimd : SimdV10To15Eq rb0 rb)
    (herr : sops.sessEnc prev (some sd'') = none →
      ∀ pa' sa', pa - mallocPhysCost 32 - sops.sessPollPhys ≤ pa' →
      sa - mallocSlotsCost 32 - sops.sessPollSlots ≤ sa' →
      (PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
        ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        m.Heap pa' sa') ∗ Frame ⊢ Out)
    (hok : ∀ serBs pa' sa',
      sops.sessEnc prev (some sd'') = some serBs →
      pa - mallocPhysCost 32 - sops.sessPollPhys ≤ pa' →
      sa - mallocSlotsCost 32 - sops.sessPollSlots ≤ sa' →
      (PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗
        ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
          (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
        m.Heap pa' sa') ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x03c0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd'') ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
        RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt ∗
        ptsToUninit (a.futPtr + 0x298#64) 0x28 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0xc80 ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out) := by
  intro spF
  have hsret48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_al : (spF + 0x3f0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_48 : (spF + 0x3f0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  refine reaches_pers_extract (vt_slot_store_session hctx) ?_
  sep_rw [← uninit_merge_off a.futPtr 0x2c1 7 0x510 0x2c8 0x517,
    ← uninit_merge_off a.futPtr 0x2c8 8 0x508 0x2d0 0x510,
    ← uninit_merge_off a.futPtr 0x2d0 8 0x500 0x2d8 0x508,
    ← uninit_merge spF 0x350 0x930 0xc80,
    ← uninit_merge_off spF 0x350 32 0x910 0x370 0x930,
    ← uninit_merge_off spF 0x370 4 0x90c 0x374 0x910,
    ← uninit_merge_off spF 0x374 0x7c 0x890 0x3f0 0x90c,
    ← uninit_merge_off spF 0x3f0 48 0x860 0x420 0x890]
  dsimp only [MdpArgsBlock]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_mdpSub mdpWin025cAtom 0x25c 0x164 hpl hctx mdpWin025cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
                           x26 := spF + 0x380#64, x27 := spF + 0x220#64, x28 := a.cxPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx26 hx27 hx28 ⊢; rw [hsp, hx19, hx20, hx26, hx27, hx28]
  rw [hr]; dsimp only [spF]; sym_steps 4; sym_step; sym_bind_regs rCallT
  have hsimdCT : SimdV10To15Eq rb0 rCallT := simdV10To15Eq_upd hsimd
  refine reaches_blr_call (rb := rCallT) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin025cAtom.id 0x25c).atomAddr mdpWin025cAtom.id + 0x178#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.store_session_ok a.sessionStorePtr a.remoteAddrPtr (a.futPtr + 0xe0#64) pa sa))
    hspF_al rfl (by dsimp [storeSessionSpec, boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rT1 hcsT1 => ?_
  dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt_t1⟩
  have hsimdT1 : SimdV10To15Eq rb0 rT1 := simdV10To15Eq_step hsimdCT hcsT1
  rw [regs_eq_of_fields rT1
    { rT1 with sp := rb0.sp - 0xcf0#64,
               x1 := pl.atomAddr storeSessionFutVtAtom.id,
               x19 := a.futPtr, x20 := a.pollSretPtr, x26 := (rb0.sp - 0xcf0#64) + 0x380#64,
               x27 := (rb0.sp - 0xcf0#64) + 0x220#64, x28 := a.cxPtr }
    (hsp := hcsT1.sp_eq) (h1 := hvt_t1) (h19 := hcsT1.x19_eq) (h20 := hcsT1.x20_eq)
    (h26 := hcsT1.x26_eq) (h27 := hcsT1.x27_eq) (h28 := hcsT1.x28_eq)]
  sym_steps 2; sym_bind_regs r03dc
  refine reaches_exit_sub pl ctx 0x03dc#64 ?_ (hpc := by rw [shiftAtomPl_atomAddr_self]; bv_omega)
  refine reaches_with_fut_vt hs.vt_store_session ?_
  dsimp only [CliAddressOwn]
  sym_open_inv as ⟨pad7R, hrem32, hl7R⟩
  have href_in : (RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗ ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev) ⊢
      CliAddressRef m.Block a.remoteAddrPtr dqR rName rDev := by
    unfold CliAddressRef; rw [pure_eq_emp hrem32, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub href_in (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_mdpSub mdpWin025cAtom 0x25c 0x180 hpl hctx mdpWin025cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub2 _ => ?_
  have _ := hsub2
  sym_steps 3; sym_step; sym_bind_regs rPollT
  have hsimdPT : SimdV10To15Eq rb0 rPollT := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdT1)
  refine reaches_blr_call (rb := rPollT) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin025cAtom.id 0x25c).atomAddr mdpWin025cAtom.id + 0x190#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.poll_store_session_ok ((rb0.sp - 0xcf0#64) + 0x3f0#64) rT1.x0 a.sessionStorePtr
        a.remoteAddrPtr (a.futPtr + 0xe0#64) dqR .full chSess rName rDev prev (some sd'')
        (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)))
    hspF_al rfl (by dsimp [storeSessionPollSpec]; omega)
    (by dsimp only [storeSessionPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3f0_al, h3f0_48, hrn_len, hch_cap, hser_bnd, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rT2 hcsT2 => ?_
  dsimp only [storeSessionPollSpec, CliAddressRef]
  sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩
  have hsimdT2 : SimdV10To15Eq rb0 rT2 := simdV10To15Eq_step hsimdPT hcsT2
  have hadr_repack : (RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
      ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev ∗
      ptsTo (a.remoteAddrPtr + 25#64) dqR pad7R) ⊢
      CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev := by
    dsimp only [CliAddressOwn]
    refine Entails.trans ?_ (sepExists_intro _ pad7R)
    exact pure_sepConj_intro_left ⟨hrem32, hl7R⟩ Entails.rfl
  refine reaches_apply_sub hadr_repack (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_sub
    (boxedFut32Ptr3_to_raw m.Block rT1.x0 a.sessionStorePtr a.remoteAddrPtr (a.futPtr + 0xe0#64) 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  cases hser : sops.sessEnc prev (some sd'') with
  | none =>
    dsimp only; simp only [PollReadyUnitResultOwn, Bool.false_eq_true, ↓reduceIte]
    sep_rw [relocHead_speAny m.Block ((rb0.sp - 0xcf0#64) + 0x3f0#64) a.pollSretPtr hsret48]
    sym_open_inv as ⟨w0, tail40, hw0_pair, ht40⟩
    rcases hw0_pair with ⟨hw0_ne2, hw0_ne3⟩
    rw [regs_eq_of_fields rT2
      { rT2 with sp := rb0.sp - 0xcf0#64, x19 := a.futPtr, x20 := a.pollSretPtr,
                 x26 := (rb0.sp - 0xcf0#64) + 0x380#64, x27 := (rb0.sp - 0xcf0#64) + 0x220#64, x28 := a.cxPtr }
      (hsp := hcsT2.sp_eq) (h19 := hcsT2.x19_eq) (h20 := hcsT2.x20_eq)
      (h26 := hcsT2.x26_eq) (h27 := hcsT2.x27_eq) (h28 := hcsT2.x28_eq)]
    sym_steps 2; sym_branch hbne3; swap
    · exact False.elim (neg3_add3_ne_zero hw0_ne3 (by simpa using hbne3))
    · sym_bind_regs r0408; refine reaches_exit_sub pl ctx 0x0408#64 ?_
      refine Reaches.mono_pre
        (by dsimp only [MdpFutDropSite.dstOff, MdpFutDropSite.futSz, MdpFutDropSite.vtAtom, ptsToU64]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
            sep_frame; exact Entails.rfl)
        (mdp_fut_drop_025c .storeSess m a hs (rb0 := rb0) (rb := r0408) (rem := rem) (pa := pa2) (sa := sa2)
          (futPtr := rT1.x0) (w23 := w0) (tail40 := tail40)
          hpl hctx hm ha hsp0 hf_le (by omega) ht40 rfl rfl rfl rfl rfl rfl rfl
          (simdV10To15Eq_upd hsimdT2) fun r044c f_sp f_19 f_20 f_w22 f_23 f_26 f_27 f_28 f_simd => ?_)
      dsimp only [MdpFutDropSite.exitOff, MdpFutDropSite.dstOff]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_with_mdpSub mdpWin025cAtom 0x25c 0x1f0 hpl hctx mdpWin025cAtom_ok rfl
        (by sep_frame; exact Entails.rfl) fun hsub3 _ => ?_
      have _ := hsub3
      rw [regs_eq_of_fields r044c
        { r044c with sp := rb0.sp - 0xcf0#64, x19 := a.futPtr, x20 := a.pollSretPtr,
                     x23 := w0, x26 := (rb0.sp - 0xcf0#64) + 0x380#64, x27 := (rb0.sp - 0xcf0#64) + 0x220#64, x28 := a.cxPtr }
        (hsp := f_sp) (h19 := f_19) (h20 := f_20) (h23 := f_23) (h26 := f_26) (h27 := f_27) (h28 := f_28)]
      sym_steps 1; sym_branch hbne2; swap
      · exact False.elim (neg2_add2_ne_zero hw0_ne2 (by simpa using hbne2))
      · sym_steps 2; sym_bind_regs r0544; refine reaches_exit_sub pl ctx 0x0544#64 ?_
        sep_rw [uninit_merge_off a.futPtr 0x2c1 7 16 0x2c8 23,
          uninit_merge_off a.futPtr 0x2c1 23 0x500 0x2d8 0x517,
          uninit_merge_off (rb0.sp - 0xcf0#64) 0x374 0x7c 48 0x3f0 0xac,
          uninit_merge_off (rb0.sp - 0xcf0#64) 0x374 0xac 0x860 0x420 0x90c,
          ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x374 12 0x900 0x380 0x90c,
          ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x380 32 0x8e0 0x3a0 0x900,
          ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x3a0 4 0x8dc 0x3a4 0x8e0]
        have hstack_err : (ptsToUninit ((rb0.sp - 0xcf0#64) + 0x350#64) 36 ∗
            (ptsToUninit (rb0.sp - 0xcf0#64) 0x350 ∗
              ptsToUninit ((rb0.sp - 0xcf0#64) + 0x374#64) 12 ∗
              ptsToUninit ((rb0.sp - 0xcf0#64) + 0x3a4#64) 0x8dc)) ⊢
            (ptsToUninit (rb0.sp - 0xcf0#64) 0x380 ∗
              ptsToUninit ((rb0.sp - 0xcf0#64) + 0x3a4#64) 0x8dc) := by
          have hm1 := uninit_merge (rb0.sp - 0xcf0#64) 0x350 36 0x374 (by decide) (by omega)
          have hm2 := uninit_merge (rb0.sp - 0xcf0#64) 0x374 12 0x380 (by decide) (by omega)
          refine Entails.of_eq ?_
          rw [← hm2, ← hm1]; sep_perm
        have hw22_0544 : r0544.x22.truncate 32 = word32OfBytesLE tail40 0 := f_w22
        exact Reaches.mono_pre
          (by dsimp only [MdpArgsBlock, PollReadyVecResultOwn, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
          (mdp_store_err_free_pt_0544 m a hs (rb0 := rb0) (rb := r0544) (rem := rem) (pa := pa2) (sa := sa2)
            (errScratchPtr := (rb0.sp - 0xcf0#64) + 0x350#64) (w0 := w0) (pt := pt) (tail40 := tail40)
            (prev := prev) (curr := some sd'')
            (StackRest := ptsToUninit (rb0.sp - 0xcf0#64) 0x350 ∗
              ptsToUninit ((rb0.sp - 0xcf0#64) + 0x374#64) 12 ∗
              ptsToUninit ((rb0.sp - 0xcf0#64) + 0x3a4#64) 0x8dc)
            (Frame := CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
              DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ Frame)
            hpl hctx hm ha hsp0 hf_le (by omega) ht40 (by bv_omega) hstack_err
            rfl rfl rfl rfl hw22_0544 rfl rfl rfl (simdV10To15Eq_upd f_simd)
            (Entails.trans (by sep_perm) (herr hser pa2 sa2 (by omega) (by omega))))
  | some serBs =>
    dsimp only; simp only [PollReadyUnitResultOwn, ↓reduceIte, resultOkNeg2Word]
    sym_open_inv as ⟨tail40U, _, ht40U⟩
    rw [show ((rb0.sp - 0xcf0#64) + 0x3f0#64) + 8#64 = (rb0.sp - 0xcf0#64) + 0x3f8#64 by bv_omega]
    rw [regs_eq_of_fields rT2
      { rT2 with sp := rb0.sp - 0xcf0#64, x19 := a.futPtr, x20 := a.pollSretPtr,
                 x26 := (rb0.sp - 0xcf0#64) + 0x380#64, x27 := (rb0.sp - 0xcf0#64) + 0x220#64, x28 := a.cxPtr }
      (hsp := hcsT2.sp_eq) (h19 := hcsT2.x19_eq) (h20 := hcsT2.x20_eq)
      (h26 := hcsT2.x26_eq) (h27 := hcsT2.x27_eq) (h28 := hcsT2.x28_eq)]
    sym_steps 3; sym_bind_regs r0408; refine reaches_exit_sub pl ctx 0x0408#64 ?_
    refine Reaches.mono_pre
      (by dsimp only [MdpFutDropSite.dstOff, MdpFutDropSite.futSz, MdpFutDropSite.vtAtom, ptsToU64]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          sep_frame; exact Entails.rfl)
      (mdp_fut_drop_025c .storeSess m a hs (rb0 := rb0) (rb := r0408) (rem := rem) (pa := pa2) (sa := sa2)
        (futPtr := rT1.x0) (w23 := -2#64) (tail40 := tail40U)
        hpl hctx hm ha hsp0 hf_le (by omega) ht40U rfl rfl rfl rfl rfl rfl rfl
        (simdV10To15Eq_upd hsimdT2) fun r044c f_sp f_19 f_20 _ f_23 f_26 f_27 f_28 f_simd => ?_)
    dsimp only [MdpFutDropSite.exitOff, MdpFutDropSite.dstOff]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_forget_ptsTo_len ((rb0.sp - 0xcf0#64) + 0x350#64)
      (bs := leBytes128 (word128OfBytesLE (tail40U.drop 4) 0) ++ leBytes128 (word128OfBytesLE (tail40U.drop 20) 0))
      32 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x370#64) 4 ?_
    sep_rw [uninit_merge_off a.futPtr 0x2c1 7 16 0x2c8 23,
      uninit_merge_off a.futPtr 0x2c1 23 0x500 0x2d8 0x517,
      uninit_merge (rb0.sp - 0xcf0#64) 0x350 32 0x370,
      uninit_merge (rb0.sp - 0xcf0#64) 0x370 4 0x374,
      uninit_merge_off (rb0.sp - 0xcf0#64) 0x374 0x7c 48 0x3f0 0xac,
      uninit_merge_off (rb0.sp - 0xcf0#64) 0x374 0xac 0x860 0x420 0x90c,
      ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x374 12 0x900 0x380 0x90c,
      uninit_merge (rb0.sp - 0xcf0#64) 0x374 12 0x380,
      ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x380 16 0x8f0 0x390 0x900,
      ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x390 4 0x8ec 0x394 0x8f0,
      ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x394 16 0x8dc 0x3a4 0x8ec,
      reloc_vecU8 m.Block .full pt (a.futPtr + 0x280#64) (a.pollSretPtr + 8#64) (by bv_omega)]
    sym_open_inv as ⟨vecBs24, hvec24⟩
    sep_rw [split_vec24_4_16_4 (a.futPtr + 0x280#64) hvec24]
    dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
    rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]
    sym_open_inv as ⟨_⟩
    sep_rw [sessionStructure_peek_cap (block := m.Block) (a.futPtr + 0xf8#64) sd'']
    sym_open_inv as ⟨ssCap, ssRest, hss63⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_with_mdpSub mdpWin025cAtom 0x25c 0x1f0 hpl hctx mdpWin025cAtom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hsub3 hven3 => ?_
    have _ := hsub3; have _ := hven3 mdpWin025cAtom.id 0x220
    have hf8_al : (a.futPtr + 0xf8#64).toNat % 8 = 0 := by rcases ha with ⟨_, _, _, _, h16, _, _⟩; bv_omega
    have hf8_nz : a.futPtr + 0xf8#64 ≠ 0#64 := by bv_omega
    have _ := hspF_al; have _ := hrem; have _ := hf8_al; have _ := hf8_nz
    rw [regs_eq_of_fields r044c
      { r044c with sp := rb0.sp - 0xcf0#64, x19 := a.futPtr, x20 := a.pollSretPtr,
                   x23 := -2#64, x26 := (rb0.sp - 0xcf0#64) + 0x380#64, x27 := (rb0.sp - 0xcf0#64) + 0x220#64, x28 := a.cxPtr }
      (hsp := f_sp) (h19 := f_19) (h20 := f_20) (h23 := f_23) (h26 := f_26) (h27 := f_27) (h28 := f_28)]
    sym_steps 11; sym_branch hcmn_ss
    · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hss63) hcmn_ss)
    · have hrestore_ss : (ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest ∗
          ((ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest) -∗
            SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd'')) ⊢
          SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd'' := by
        rw [← sepConj_assoc]; exact sepImp_mp_swap _ _
      refine reaches_apply_sub hrestore_ss (by sep_frame; exact Entails.rfl) ?_
      sym_call (liftMdpAtomOk mdpWin025cAtom 0x25c
        (handshake_drop_glue_session_structure_hrm_ok m (a.futPtr + 0xf8#64) sd'' pa2 sa2 hpl hctx hs.runtimeCtx hm))
      have hcsSS := ‹CalleeSavedPreserved _ _›
      sym_bind_regs r0480; refine reaches_exit_sub pl ctx 0x0480#64 ?_
      have hw22_0480 : r0480.x22.truncate 32 = word32OfBytesLE vecBs24 0 := by
        dsimp only [r0480]; simp
      have hsimd0480 : SimdV10To15Eq rb0 r0480 :=
        simdV10To15Eq_upd (simdV10To15Eq_step f_simd hcsSS)
      refine reaches_forget_argsBlock (a.futPtr + 0x70#64) a (by bv_omega)
        (by dsimp only [MdpArgsBlock, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_at (a.futPtr + 0x280#64) 4 ?_
      refine reaches_forget_at (a.futPtr + 0x284#64) 16 ?_
      refine reaches_forget_at (a.futPtr + 0x294#64) 4 ?_
      sep_rw [uninit_merge a.futPtr 0x70 0x70 0xe0,
        uninit_merge_off a.futPtr 0xf8 344 0x30 0x250 0x188,
        uninit_merge_off a.futPtr 0xf8 0x188 4 0x280 0x18c,
        uninit_merge_off a.futPtr 0xf8 0x18c 16 0x284 0x19c,
        uninit_merge_off a.futPtr 0xf8 0x19c 4 0x294 0x1a0,
        uninit_merge_off a.futPtr 0xf8 0x1a0 0x28 0x298 0x1c8]
      -- Drop `RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full prev` (`+0x0480 -> +0x35bc`)
      have hprev_all : ReachesAt onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0480#64)
          (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x35bc#64)
          (ctx ∗ regsOwn r0480 ∗ StackBelow (rb0.sp - 0xcf0#64) rem ∗
            RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full prev ∗ m.Heap pa2 sa2)
          (∃ₛ r35bc : MachineRegs,
            ⌜r35bc.sp = rb0.sp - 0xcf0#64 ∧ r35bc.x19 = a.futPtr ∧ r35bc.x20 = a.pollSretPtr ∧
              r35bc.x22.truncate 32 = word32OfBytesLE vecBs24 0 ∧ r35bc.x23 = resultOkNeg2Word ∧
              r35bc.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 ∧ SimdV10To15Eq rb0 r35bc⌝ ∗
            regsOwn r35bc ∗ StackBelow (rb0.sp - 0xcf0#64) rem ∗
            ptsToUninit (a.futPtr + 0xe0#64) 24 ∗ m.Heap pa2 sa2) := by
        unfold ReachesAt; sym_open_inv [RustVecVecU8Own]
        have hsl : ReachesAt onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0480#64)
            (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x04f8#64)
            (ctx ∗ regsOwn r0480 ∗ StackBelow (rb0.sp - 0xcf0#64) rem ∗
              ptsToU64 ((a.futPtr + 0xe0#64) + 8#64) .full bufPtr ∗
              ptsToU64 ((a.futPtr + 0xe0#64) + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
              (if cap = 0 then emp else RustVecU8SliceOwn m.Block bufPtr .full prev ∗
                ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * prev.length)) (24 * (cap - prev.length)) ∗
                m.Block bufPtr (24 * cap)) ∗ m.Heap pa2 sa2)
            (∃ₛ rF8 : MachineRegs,
              ⌜rF8.sp = rb0.sp - 0xcf0#64 ∧ rF8.x19 = a.futPtr ∧ rF8.x20 = a.pollSretPtr ∧
                rF8.x21 = bufPtr ∧ rF8.x22.truncate 32 = word32OfBytesLE vecBs24 0 ∧
                rF8.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 ∧ SimdV10To15Eq rb0 rF8⌝ ∗
              regsOwn rF8 ∗ StackBelow (rb0.sp - 0xcf0#64) rem ∗
              ptsToU64 ((a.futPtr + 0xe0#64) + 8#64) .full bufPtr ∗
              ptsToU64 ((a.futPtr + 0xe0#64) + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
              (if cap = 0 then emp else ptsToUninit bufPtr (24 * cap) ∗ m.Block bufPtr (24 * cap)) ∗
              m.Heap pa2 sa2) := by
          unfold ReachesAt
          rw [show (a.futPtr + 0xe0#64) + 8#64 = a.futPtr + 0xe8#64 by bv_omega,
              show (a.futPtr + 0xe0#64) + 16#64 = a.futPtr + 0xf0#64 by bv_omega]
          refine reaches_with_mdpSub mdpWin025cAtom 0x25c 0x224 hpl hctx mdpWin025cAtom_ok rfl
            (by sep_frame; exact Entails.rfl) fun hsub4 _ => ?_
          have _ := hsub4
          rw [regs_eq_of_fields r0480
            { r0480 with sp := rb0.sp - 0xcf0#64, x19 := a.futPtr,
                         x20 := a.pollSretPtr, x27 := (rb0.sp - 0xcf0#64) + 0x220#64 }
            (hsp := rfl) (h19 := rfl) (h20 := rfl) (h27 := rfl)]
          cases prev with
          | nil =>
            dsimp only [List.length_nil, RustVecU8SliceOwn]; sym_steps 2; sym_bind_regs rF8
            refine reaches_exit_sub pl ctx 0x04f8#64 ?_
            by_cases hc0 : cap = 0
            · subst hc0; simp only [↓reduceIte]
              exact reaches_finish_ex rF8 ⟨rfl, rfl, rfl, rfl, hw22_0480, rfl, simdV10To15Eq_upd hsimd0480⟩
                (by sep_cancel)
            · simp only [hc0, ↓reduceIte, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, emp_sepConj]
              exact reaches_finish_ex rF8 ⟨rfl, rfl, rfl, rfl, hw22_0480, rfl, simdV10To15Eq_upd hsimd0480⟩
                (by sep_cancel)
          | cons v vs =>
            have hcons_len : (v :: vs).length = vs.length + 1 := rfl
            have hc_ne : cap ≠ 0 := by omega
            simp only [hc_ne, ↓reduceIte]; sym_steps 1; sym_branch hcbz0
            · exfalso; have := (ofNat64_eq_zero_iff (by omega)).mp hcbz0; omega
            · sym_steps 2; sym_bind_regs rLoop
              refine reaches_exit_sub pl ctx 0x049c#64 ?_ (hpc := by rw [shiftAtomPl_atomAddr_self]; bv_omega)
              refine reaches_pers_extract (Entails.rfl : ctx ⊢ ctx) ?_
              refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
                (mdp_drop_prev_slice_049c m a (pa := pa2) (sa := sa2) hpl hctx hs.runtimeCtx hm
                  hspF_al (by omega) vs v bufPtr rLoop (by omega) (by omega)
                  rfl rfl rfl rfl hw22_0480 rfl rfl rfl (simdV10To15Eq_upd hsimd0480)) ?_
              sym_open_inv as ⟨rF8, p1, p2, p3, p4, p5, p6, hsF8⟩
              have hm_b : (ptsToUninit bufPtr (24 * (v :: vs).length) ∗
                  ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (v :: vs).length)) (24 * (cap - (v :: vs).length))) =
                  ptsToUninit bufPtr (24 * cap) :=
                uninit_merge bufPtr (24 * (v :: vs).length) (24 * (cap - (v :: vs).length)) (24 * cap)
                  (by omega) (by omega)
              sep_rw [hm_b]
              exact reaches_finish_ex rF8 ⟨p1, p2, p3, p4, p5, p6, hsF8⟩ (by sep_cancel)
        refine reaches_pers_extract (Entails.rfl : ctx ⊢ ctx) ?_
        refine reaches_bind_framed (by simp only [↓reduceIte]; sep_frame; exact Entails.rfl) hsl ?_
        sym_open_inv as ⟨rF8, q_sp, q19, q20, q21, q22, q27, hsF8⟩
        refine reaches_with_mdpSub mdpWin025cAtom 0x25c 0x29c hpl hctx mdpWin025cAtom_ok rfl
          (by sep_frame; exact Entails.rfl) fun hsub5 hven5 => ?_
        have _ := hsub5; have _ := hven5 mdpWin025cAtom.id 0x2b4
        rw [regs_eq_of_fields rF8
          { rF8 with sp := rb0.sp - 0xcf0#64, x19 := a.futPtr,
                     x20 := a.pollSretPtr, x21 := bufPtr, x27 := (rb0.sp - 0xcf0#64) + 0x220#64 }
          (hsp := q_sp) (h19 := q19) (h20 := q20) (h21 := q21) (h27 := q27)]
        sym_steps 1; sym_branch hcbzC
        · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzC
          subst hc0; simp only [↓reduceIte]; sym_bind_regs r076c
          refine reaches_exit_sub pl ctx 0x076c#64 ?_
          refine reaches_with_mdpSub mdpWin076cAtom 0x076c 0x00 hpl hctx mdpWin076cAtom_ok rfl
            (by sep_frame; exact Entails.rfl) fun hsub6 _ => ?_
          have _ := hsub6
          sym_steps 2; sym_bind_regs r35bc; refine reaches_exit_sub pl ctx 0x35bc#64 ?_
          refine reaches_forget_vecHdr24 (a.futPtr + 0xe0#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
          exact reaches_finish_ex r35bc
            ⟨rfl, rfl, rfl, q22, rfl, rfl, simdV10To15Eq_upd (simdV10To15Eq_upd hsF8)⟩ (by sep_cancel)
        · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbzC
          simp only [hc_ne, ↓reduceIte]; sym_steps 4
          have hmul24 : ((BitVec.ofNat 64 cap + (BitVec.ofNat 64 cap <<< 1)) <<< 3) =
              BitVec.ofNat 64 (24 * cap) := by
            have hc1 : (BitVec.ofNat 64 cap).toNat = cap := ofNat64_toNat (by omega)
            have hc24 : (BitVec.ofNat 64 (24 * cap)).toNat = 24 * cap := ofNat64_toNat (by omega)
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, hc1, hc24, Nat.shiftLeft_eq, Nat.reducePow]; omega
          rw [hmul24]
          sym_call (liftMdpSymOk mdpWin025cAtom 0x25c
            (dealloc_no_refund_in_hrm_ctx m bufPtr (24 * cap) pa2 sa2 hpl hs.runtimeCtx hm))
          have hcsVec := ‹CalleeSavedPreserved _ _›
          sym_steps 2; sym_bind_regs r35bc; refine reaches_exit_sub pl ctx 0x35bc#64 ?_
          refine reaches_forget_vecHdr24 (a.futPtr + 0xe0#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
          exact reaches_finish_ex r35bc
            ⟨rfl, rfl, rfl, q22, rfl, rfl,
              simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsF8) hcsVec)⟩ (by sep_cancel)
      refine reaches_pers_extract_any (Entails.rfl : ctx ⊢ ctx) ?_
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hprev_all ?_
      sym_open_inv as ⟨r35bc, u_sp, u19, u20, u22, u23, u27, u_simd⟩
      refine reaches_mat_uninit ((rb0.sp - 0xcf0#64) + 0x394#64) 16 (by sep_frame; exact Entails.rfl)
        fun tail16 ht16 => ?_
      let tail40 := vecBs24 ++ tail16
      have ht40 : tail40.length = 40 := by simp [tail40, hvec24, ht16]
      have hw0_eq : word32OfBytesLE vecBs24 0 = word32OfBytesLE tail40 0 := by
        have e1 : leBytes32 (word32OfBytesLE vecBs24 0) = vecBs24.take 4 := by
          rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero]
        have e2 : leBytes32 (word32OfBytesLE tail40 0) = tail40.take 4 := by
          rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero]
        have et : vecBs24.take 4 = tail40.take 4 := by
          dsimp only [tail40]; rw [List.take_append_of_le_length (by omega)]
        simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using
          congrArg (fun l => word32OfBytesLE l 0) (e1.trans (et.trans e2.symm))
      have hw4_eq : word128OfBytesLE (vecBs24.drop 4) 0 = word128OfBytesLE (tail40.drop 4) 0 := by
        have e1 : leBytes128 (word128OfBytesLE (vecBs24.drop 4) 0) = (vecBs24.drop 4).take 16 := by
          rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hvec24]), List.drop_zero]
        have e2 : leBytes128 (word128OfBytesLE (tail40.drop 4) 0) = (tail40.drop 4).take 16 := by
          rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [ht40]), List.drop_zero]
        have et : (vecBs24.drop 4).take 16 = (tail40.drop 4).take 16 := by
          dsimp only [tail40]
          rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hvec24])]
        simpa [AtomSep.Pure.word128OfBytesLE_leBytes128] using
          congrArg (fun l => word128OfBytesLE l 0) (e1.trans (et.trans e2.symm))
      have hw20_eq : word32OfBytesLE (vecBs24.drop 20) 0 = word32OfBytesLE (tail40.drop 20) 0 := by
        have e1 : leBytes32 (word32OfBytesLE (vecBs24.drop 20) 0) = (vecBs24.drop 20).take 4 := by
          rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [hvec24]), List.drop_zero]
        have e2 : leBytes32 (word32OfBytesLE (tail40.drop 20) 0) = (tail40.drop 20).take 4 := by
          rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [ht40]), List.drop_zero]
        have et : (vecBs24.drop 20).take 4 = (tail40.drop 20).take 4 := by
          dsimp only [tail40]
          rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hvec24])]
        simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using
          congrArg (fun l => word32OfBytesLE l 0) (e1.trans (et.trans e2.symm))
      have ht16_u128 : ptsTo ((rb0.sp - 0xcf0#64) + 0x394#64) .full tail16 =
          ptsToU128 ((rb0.sp - 0xcf0#64) + 0x394#64) .full (word128OfBytesLE (tail40.drop 24) 0) := by
        have hd24 : tail40.drop 24 = tail16 := by simp [tail40, hvec24]
        dsimp only [ptsToU128]; rw [hd24, leBytes128_word128_exact ht16]
      have hrepack36 := repack_tail36_3558 ((rb0.sp - 0xcf0#64) + 0x380#64) ht40
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrepack36
      rw [hw4_eq, hw20_eq]
      sep_rw [ht16_u128, hrepack36,
        uninit_merge_off a.futPtr 0xe0 24 0x1c8 0xf8 0x1e0,
        uninit_merge a.futPtr 0xe0 0x1e0 0x2c0]
      have hwand_ok : ((ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
          RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt)) ⊢
          ((ptsToU64 a.pollSretPtr .full resultOkNeg2Word ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40) -∗
            PollReadyVecResultOwn m.Block a.pollSretPtr (some pt)) := by
        refine sepImp_intro ?_; dsimp only [PollReadyVecResultOwn]
        have hsp_t40 : ptsTo (a.pollSretPtr + 8#64) .full tail40 =
            (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 ∗ ptsTo (a.pollSretPtr + 32#64) .full tail16) := by
          dsimp only [tail40]
          rw [ptsTo_append (addr := a.pollSretPtr + 8#64) (by simp [hvec24, ht16]), hvec24,
              show (a.pollSretPtr + 8#64) + BitVec.ofNat 64 24 = a.pollSretPtr + 32#64 by bv_omega]
        rw [hsp_t40]
        refine Entails.trans ?_ (sepExists_intro _ tail16)
        refine pure_sepConj_intro_left ⟨hsret48, ht16⟩ ?_
        have hstep : ((ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
            RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt) ∗
            (ptsToU64 a.pollSretPtr .full resultOkNeg2Word ∗
              (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 ∗ ptsTo (a.pollSretPtr + 32#64) .full tail16))) ⊢
            (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 ∗
              (ptsTo (a.pollSretPtr + 8#64) .full vecBs24 -∗
                RustVecU8Own m.Block (a.pollSretPtr + 8#64) .full pt)) ∗
            (ptsToU64 a.pollSretPtr .full resultOkNeg2Word ∗ ptsTo (a.pollSretPtr + 32#64) .full tail16) := by
          sep_perm
        exact Entails.trans hstep (Entails.trans (sepConj_mono_left _ (sepImp_mp_swap _ _)) (by sep_perm))
      refine reaches_apply_sub hwand_ok (by sep_frame; exact Entails.rfl) ?_
      rw [hw0_eq] at u22
      exact Reaches.mono_pre (by sep_cancel)
        (mdp_exit_at_35bc m a (rb := r35bc) (optPt := some pt)
          (Frame := CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
            DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
              (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
            m.Heap pa2 sa2 ∗ Frame)
          hpl hctx ha hsp0 hf_le ht40 u_sp u19 u20 u27 u23 u22 u_simd
          (Entails.trans (by sep_perm) (hok serBs pa2 sa2 hser (by omega) (by omega))))

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b
