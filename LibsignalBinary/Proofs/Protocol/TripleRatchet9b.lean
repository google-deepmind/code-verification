/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet7 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet9a -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild1

/-!
# `OutgoingTripleRatchet::from_session_state` Pre-Take Chain-Key Validation (`Protocol.TripleRatchet9b`, `P118`)

Proves `otr_sk_ok_0a0` (`+0x0a0 .. +0x0f0`), validating `ch.chainKey = some ckData` and
`ckData.key.length = 32` before `mem::take(&mut state.pq_ratchet_state)` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet9b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp
  SepPersistent Entails Reaches regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsToUninit_add sepExists_intro emp_sepConj)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.LibsignalSession (PublicKey)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym ProtocolPlacementCore
  ProtocolCoreCtx ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own
  VecProtoMessageKeyOwn ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn
  OptProtoChainOwn ProtoSessionData SessionStructureOwn OutgoingTripleRatchetResultOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.CoreCurve (curveKeyPairDecode)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_forget_ptsTo
  reaches_merge_uninit ofNat64_add_one_ne_zero SimdCsEq)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (list_len32_expand
  zext64_trunc8 trunc32_zext64 trunc16_zext64 le16_w16 le32_w32 le64_w64
  vec_slice_borrow)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (otrFromSessionStateAtom)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (protoChainKeyDecode protoSenderChainDecode
  sessionStateRemoteIkExactSpec otrExtract otrSessionAfter otrFromStackNeed OtrSavedStack
  reaches_forget_ptsTo_merge otr_err_tail_1e0)
open LibsignalBinary.Proofs.Protocol.TripleRatchet7 (sessionStateRemoteIkSym)
open LibsignalBinary.Proofs.Protocol.TripleRatchet9a (OtrSessRest session_otr_close otr_take_pq_0f0)
open LibsignalBinary.Generated.Protocol (cst16_off120Atom cst16_off120AtomId)

local macro "merge_uninit_at" p:term:max p2:term:max m:term:max n:term:max : tactic =>
  `(tactic|
    refine reaches_merge_uninit $p $m $n (by decide)
      (by rw [show $p + BitVec.ofNat 64 $m = $p2 by bv_omega]; sep_frame; exact Entails.rfl) ?_)

local macro "forget_ptsTo_merge" p:term:max p2:term:max m:term:max n:term:max : tactic =>
  `(tactic|
    refine reaches_forget_ptsTo_merge $p $p2 $m $n (by bv_omega) (by decide) ?_
      (by sep_frame; exact Entails.rfl) ?_ <;> [simp; skip])

private theorem otr_cleanup_1e0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sd : ProtoSessionData) (srPk : PublicKey)
    (pad9f sk1 sk2 sk3 sk4 sk5 sk6 sr23 sr24 sr25 sr26 sr27 sr28 sr29 sr30 sr31 : BitVec 8)
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat)
    (rb0 r1e0 : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl)
    (hcst120 : ctx ⊢ ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes)
    (hsret_al : rb0.x8.toNat % 8 = 0) (hsret200 : rb0.x8.toNat + 200 ≤ 2 ^ 64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 384 ≤ rb0.sp.toNat)
    (hstack_req : otrFromStackNeed m ≤ reqStack)
    (e_sp : r1e0.sp = rb0.sp - 384#64) (e_19 : r1e0.x19 = rb0.x8)
    (hsimd : SimdCsEq rb0 r1e0) :
    let sp := rb0.sp - 384#64
    Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x1e0#64)
      (ctx ∗ regsOwn r1e0 ∗ StackBelow sp (reqStack - 384) ∗
        ptsToUninit sp 128 ∗
        ptsTo (sp + 0x80#64) .full [sk1, sk2, sk3, sk4] ∗
        ptsTo (sp + 0x84#64) .full [sk5, sk6] ∗
        ptsToUninit (sp + 0x86#64) 2 ∗
        ptsTo (sp + 0x88#64) .full [sr23, sr24, sr25, sr26, sr27, sr28, sr29, sr30] ∗
        ptsTo (sp + 0x90#64) .full [sr31] ∗
        ptsToUninit (sp + 0x91#64) 7 ∗
        ptsTo (sp + 0x98#64) .full ((srPk.bytes.toList.take 7) ++ [pad9f]) ∗
        ptsToUninit (sp + 0xa0#64) 32 ∗
        ptsTo (sp + 0xc0#64) .full [sr23, sr24, sr25, sr26, sr27, sr28, sr29, sr30] ∗
        ptsTo (sp + 0xc8#64) .full [sr31] ∗
        ptsToUninit (sp + 0xc9#64) 87 ∗
        OtrSavedStack sp rb0 ∗ ptsToUninit rb0.x8 200 ∗
        SessionStructureOwn m.Block rb0.x0 .full sd ∗ m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          OutgoingTripleRatchetResultOwn m.Block rb0.x8 .full
            (.error (.invalidSessionStructure .missingSenderChain)) ∗
          SessionStructureOwn m.Block rb0.x0 .full sd ∗
          m.Heap pa sa)) := by
  intro sp
  have _ : sp.toNat + 384 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  forget_ptsTo_merge (sp + 0xc8#64) (sp + 0xc9#64) 1 87
  forget_ptsTo_merge (sp + 0xc0#64) (sp + 0xc8#64) 8 88
  merge_uninit_at (sp + 0xa0#64) (sp + 0xc0#64) 32 96
  refine reaches_forget_ptsTo (sp + 0x98#64) 8
    (by sep_frame; exact Entails.rfl) (by simp [srPk.bytes.toList_length]) ?_
  merge_uninit_at (sp + 0x98#64) (sp + 0xa0#64) 8 128
  merge_uninit_at (sp + 0x91#64) (sp + 0x98#64) 7 136
  forget_ptsTo_merge (sp + 0x90#64) (sp + 0x91#64) 1 143
  forget_ptsTo_merge (sp + 0x88#64) (sp + 0x90#64) 8 144
  merge_uninit_at (sp + 0x86#64) (sp + 0x88#64) 2 152
  forget_ptsTo_merge (sp + 0x84#64) (sp + 0x86#64) 2 154
  forget_ptsTo_merge (sp + 0x80#64) (sp + 0x84#64) 4 156
  refine reaches_merge_uninit sp 128 160 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_frame)
    (otr_err_tail_1e0 m sd .missingSenderChain reqStack physAvail slotsAvail physNeed slotsNeed
      rb0 r1e0 hcode hcst120 hsret_al hsret200 hsp_al hsp_bound
      (by unfold otrFromStackNeed at hstack_req; omega) e_sp e_19 hsimd)

private theorem otr_repack_sess (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sd : ProtoSessionData) (ch : ProtoChainData)
    (hsd344 : ptr.toNat + 344 ≤ 2 ^ 64) (hsc_eq : sd.senderChain = some ch) :
    (RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
      RustVecU8Own block (ptr + 0x90#64) .full ch.senderRatchetKey ∗
      RustVecU8Own block (ptr + 0xa8#64) .full ch.senderRatchetKeyPrivate ∗
      VecProtoMessageKeyOwn block (ptr + 0xc0#64) .full ch.messageKeys ∗
      OptProtoChainKeyOwn block (ptr + 0xd8#64) .full ch.chainKey ∗
      ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
      OtrSessRest block ptr sd) ⊢
    SessionStructureOwn block ptr .full sd := by
  refine Entails.trans ?_ (session_otr_close block ptr sd sd.pqRatchetState hsd344)
  rw [hsc_eq]; dsimp only [OptProtoChainOwn, ProtoChainOwn]
  rw [pure_eq_emp (by bv_omega : (ptr + 0x90#64).toNat + 104 ≤ 2 ^ 64), emp_sepConj]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame

set_option maxHeartbeats 240000 in
private theorem otr_sk_ok_0a0_none {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sd : ProtoSessionData)
    (ch : ProtoChainData) (srPk : PublicKey) (pad9f : BitVec 8)
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat)
    (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl)
    (hcst120 : ctx ⊢ ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes)
    (hsret_al : rb0.x8.toNat % 8 = 0) (hsret200 : rb0.x8.toNat + 200 ≤ 2 ^ 64)
    (hsd344 : rb0.x0.toNat + 344 ≤ 2 ^ 64)
    (hsc_eq : sd.senderChain = some ch) (hck_opt : ch.chainKey = none)
    (hsk32 : ch.senderRatchetKeyPrivate.length = 32)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 384 ≤ rb0.sp.toNat)
    (hstack_req : otrFromStackNeed m ≤ reqStack)
    (e_sp : rb.sp = rb0.sp - 384#64) (e_29 : rb.x29 = rb0.sp - 384#64 + 0x120#64)
    (e_19 : rb.x19 = rb0.x8) (e_20 : rb.x20 = rb0.x0)
    (e_23 : rb.x23 = word64OfBytesLE (srPk.bytes.toList.drop 15) 0)
    (e_24 : rb.x24 = word64OfBytesLE (srPk.bytes.toList.drop 7) 0)
    (hsimd : SimdCsEq rb0 rb) :
    let sp := rb0.sp - 384#64
    Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0xa0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (reqStack - 384) ∗
        ptsToUninit sp 152 ∗
        ptsTo (sp + 0x98#64) .full ((srPk.bytes.toList.take 7) ++ [pad9f]) ∗
        ptsToUninit (sp + 0xa0#64) 32 ∗
        ptsTo (sp + 0xc0#64) .full (srPk.bytes.toList.drop 23 |>.take 8) ∗
        ptsTo (sp + 0xc8#64) .full (srPk.bytes.toList.drop 31 |>.take 1) ∗
        ptsToUninit (sp + 0xc9#64) 87 ∗
        OtrSavedStack sp rb0 ∗ ptsToUninit rb0.x8 200 ∗
        RustVecU8Own m.Block (rb0.x0 + 0x78#64) .full sd.pqRatchetState ∗
        RustVecU8Own m.Block (rb0.x0 + 0x90#64) .full ch.senderRatchetKey ∗
        RustVecU8Own m.Block (rb0.x0 + 0xa8#64) .full ch.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyOwn m.Block (rb0.x0 + 0xc0#64) .full ch.messageKeys ∗
        OptProtoChainKeyOwn m.Block (rb0.x0 + 0xd8#64) .full ch.chainKey ∗
        ptsToU32 (rb0.x0 + 0x148#64) .full sd.sessionVersion ∗
        OtrSessRest m.Block rb0.x0 sd ∗ m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          OutgoingTripleRatchetResultOwn m.Block rb0.x8 .full (otrExtract sd) ∗
          SessionStructureOwn m.Block rb0.x0 .full (otrSessionAfter sd) ∗
          m.Heap pa sa)) := by
  intro sp
  have _ : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have _ : sp.toNat + 384 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hnone_dec : sd.senderChain.bind protoSenderChainDecode = none := by
    simp [hsc_eq, protoSenderChainDecode, hck_opt, protoChainKeyDecode]
    cases curveKeyPairDecode ch.senderRatchetKey ch.senderRatchetKeyPrivate <;> rfl
  have hextr : otrExtract sd = .error (.invalidSessionStructure .missingSenderChain) := by
    simp [otrExtract, hnone_dec]
  have hafter : otrSessionAfter sd = sd := by simp [otrSessionAfter, hnone_dec]
  rw [hextr, hafter]
  conv in (RustVecU8Own m.Block (rb0.x0 + 0x90#64) .full _) => dsimp only [RustVecU8Own]
  sym_open_inv as ⟨capSr, bufSr, hsrHdr24, hsrLe, hsr63, hsrNe, hsrBnd⟩
  conv in (RustVecU8Own m.Block (rb0.x0 + 0xa8#64) .full _) => dsimp only [RustVecU8Own]
  sym_open_inv as ⟨capSk, bufSk, hskHdr24, hskLe, hsk63, hskNe, hskBnd⟩
  obtain ⟨hbufSk_eq, hbufSk_bnd⟩ := vec_slice_borrow (block := m.Block) (dq := .full) hskLe hskBnd
  simp only [↓reduceIte] at hbufSk_eq
  conv => arg 3; simp only [↓reduceIte]; rw [hbufSk_eq]
  rw [hsk32] at hbufSk_bnd
  rcases list_len32_expand hsk32 with
    ⟨sk0, sk1, sk2, sk3, sk4, sk5, sk6, sk7, sk8, sk9, sk10, sk11, sk12, sk13, sk14, sk15,
     sk16, sk17, sk18, sk19, sk20, sk21, sk22, sk23, sk24, sk25, sk26, sk27, sk28, sk29, sk30, sk31, hsk_eq⟩
  rcases list_len32_expand srPk.bytes.toList_length with
    ⟨sr0, sr1, sr2, sr3, sr4, sr5, sr6, sr7, sr8, sr9, sr10, sr11, sr12, sr13, sr14, sr15,
     sr16, sr17, sr18, sr19, sr20, sr21, sr22, sr23, sr24, sr25, sr26, sr27, sr28, sr29, sr30, sr31, hsr_eq⟩
  have hsplit152 : ptsToUninit sp 152 =
      (ptsToUninit sp 128 ∗ ptsToUninit (sp + 0x80#64) 4 ∗ ptsToUninit (sp + 0x84#64) 2 ∗
        ptsToUninit (sp + 0x86#64) 2 ∗ ptsToUninit (sp + 0x88#64) 8 ∗
        ptsToUninit (sp + 0x90#64) 1 ∗ ptsToUninit (sp + 0x91#64) 7) := by
    rw [ptsToUninit_add (addr := sp) (m := 128) (n := 24) (by decide),
        ptsToUninit_add (addr := sp + 128#64) (m := 4) (n := 20) (by decide),
        ptsToUninit_add (addr := sp + 128#64 + 4#64) (m := 2) (n := 18) (by decide),
        ptsToUninit_add (addr := sp + 128#64 + 4#64 + 2#64) (m := 2) (n := 16) (by decide),
        ptsToUninit_add (addr := sp + 128#64 + 4#64 + 2#64 + 2#64) (m := 8) (n := 8) (by decide),
        ptsToUninit_add (addr := sp + 128#64 + 4#64 + 2#64 + 2#64 + 8#64) (m := 1) (n := 7) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsplit152]
  have hrepack_sr_sk :
      (ptsTo (rb0.x0 + 0x90#64) .full (leBytes64 (BitVec.ofNat 64 capSr)) ∗
        ptsTo (rb0.x0 + 0x98#64) .full (leBytes64 bufSr) ∗
        ptsTo (rb0.x0 + 0xa0#64) .full (leBytes64 (BitVec.ofNat 64 ch.senderRatchetKey.length)) ∗
        (if capSr = 0 then emp
         else ptsTo bufSr .full ch.senderRatchetKey ∗
           (ptsToUninit (bufSr + BitVec.ofNat 64 ch.senderRatchetKey.length)
              (capSr - ch.senderRatchetKey.length) ∗ m.Block bufSr capSr)) ∗
        ptsTo (rb0.x0 + 0xa8#64) .full (leBytes64 (BitVec.ofNat 64 capSk)) ∗
        ptsTo (rb0.x0 + 0xb0#64) .full (leBytes64 bufSk) ∗
        ptsTo (rb0.x0 + 0xb8#64) .full (leBytes64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length)) ∗
        ptsTo bufSk .full ch.senderRatchetKeyPrivate ∗
        (if capSk = 0 then emp
         else ptsToUninit (bufSk + BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length)
           (capSk - ch.senderRatchetKeyPrivate.length) ∗ m.Block bufSk capSk)) ⊢
      (RustVecU8Own m.Block (rb0.x0 + 0x90#64) .full ch.senderRatchetKey ∗
        RustVecU8Own m.Block (rb0.x0 + 0xa8#64) .full ch.senderRatchetKeyPrivate) := by
    dsimp only [RustVecU8Own, ptsToU64]
    refine Entails.trans ?_ (Carbon.sepConj_mono_left _ (sepExists_intro _ capSr))
    refine Entails.trans ?_ (Carbon.sepConj_mono_left _ (sepExists_intro _ bufSr))
    refine Entails.trans ?_ (Carbon.sepConj_mono_right _ (sepExists_intro _ capSk))
    refine Entails.trans ?_ (Carbon.sepConj_mono_right _ (sepExists_intro _ bufSk))
    simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
    rw [pure_eq_emp ⟨hsrHdr24, hsrLe, hsr63, hsrNe, hsrBnd⟩, emp_sepConj,
        pure_eq_emp ⟨hskHdr24, hskLe, hsk63, hskNe, hskBnd⟩, emp_sepConj, hbufSk_eq]
    sep_frame
  rw [show (rb0.x0 + 0x90#64) + 8#64 = rb0.x0 + 0x98#64 by bv_omega,
      show (rb0.x0 + 0x90#64) + 16#64 = rb0.x0 + 0xa0#64 by bv_omega,
      show (rb0.x0 + 0xa8#64) + 8#64 = rb0.x0 + 0xb0#64 by bv_omega,
      show (rb0.x0 + 0xa8#64) + 16#64 = rb0.x0 + 0xb8#64 by bv_omega]
  have hr : rb =
      { rb with sp := sp, x29 := sp + 0x120#64, x19 := rb0.x8, x20 := rb0.x0
                x23 := word64OfBytesLE (srPk.bytes.toList.drop 15) 0
                x24 := word64OfBytesLE (srPk.bytes.toList.drop 7) 0 } := by
    cases rb; dsimp only at e_sp e_29 e_19 e_20 e_23 e_24 ⊢
    rw [e_sp, e_29, e_19, e_20, e_23, e_24]
  rw [hr, hck_opt]
  conv in (OptProtoChainKeyOwn m.Block (rb0.x0 + 0xd8#64) .full _) =>
    dsimp only [OptProtoChainKeyOwn]
  sym_open_inv as ⟨tail24_ck, hck32_bnd, htail24_ck⟩
  conv in (ptsTo bufSk .full _) => rw [hsk_eq]
  conv in (ptsTo (sp + 0xc0#64) .full _) => rw [hsr_eq]; dsimp only [List.drop, List.take]
  conv in (ptsTo (sp + 0xc8#64) .full _) => rw [hsr_eq]; dsimp only [List.drop, List.take]
  conv => arg 3; dsimp only [ptsToU64]
  sym_steps to 0xe0
  sym_branch heq_ck
  sym_steps to 0x1e0
  dsimp only [Carbon.Pure.readSlice, List.drop, List.take]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, zext64_trunc8, trunc16_zext64,
    le16_w16, le32_w32, le64_w64]
  conv in (ptsTo bufSk .full _) => rw [← hsk_eq]
  have hrep_none :
      (ptsTo (rb0.x0 + 0xd8#64) .full (leBytes64 vecNoneNicheWord) ∗
        ptsTo (rb0.x0 + 0xe0#64) .full tail24_ck) ⊢
      OptProtoChainKeyOwn m.Block (rb0.x0 + 0xd8#64) .full ch.chainKey := by
    rw [hck_opt]; dsimp only [OptProtoChainKeyOwn, ptsToU64]
    refine Entails.trans ?_ (sepExists_intro _ tail24_ck)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨hck32_bnd, htail24_ck⟩, emp_sepConj]; sep_frame
  sep_rw [hrep_none]
  sep_rw [hrepack_sr_sk]
  sep_rw [otr_repack_sess m.Block rb0.x0 sd ch hsd344 hsc_eq]
  sym_bind_regs r1e0
  exact Reaches.mono_pre (by sep_frame)
    (otr_cleanup_1e0 m sd srPk pad9f sk1 sk2 sk3 sk4 sk5 sk6
      sr23 sr24 sr25 sr26 sr27 sr28 sr29 sr30 sr31
      reqStack physAvail slotsAvail physNeed slotsNeed rb0 r1e0
      hcode hcst120 hsret_al hsret200 hsp_al hsp_bound hstack_req rfl rfl hsimd)

set_option maxHeartbeats 280000 in
private theorem otr_sk_ok_0a0_some {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sd : ProtoSessionData)
    (ch : ProtoChainData) (ckData : ProtoChainKeyData) (srPk : PublicKey) (pad9f : BitVec 8)
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat)
    (rb0 rb : MachineRegs)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hcst120 : ctx ⊢ ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIk : ∀ sretPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkExactSpec pl m.Block sretPtr rb0.x0 .full
          (otrSessionAfter sd) 176))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hsret_al : rb0.x8.toNat % 8 = 0) (hsret200 : rb0.x8.toNat + 200 ≤ 2 ^ 64)
    (hsd344 : rb0.x0.toNat + 344 ≤ 2 ^ 64)
    (hsc_eq : sd.senderChain = some ch) (hdes : PublicKey.deserialize ch.senderRatchetKey = .ok srPk)
    (hck_opt : ch.chainKey = some ckData)
    (hsk32 : ch.senderRatchetKeyPrivate.length = 32)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 384 ≤ rb0.sp.toNat)
    (hstack_req : otrFromStackNeed m ≤ reqStack)
    (e_sp : rb.sp = rb0.sp - 384#64) (e_29 : rb.x29 = rb0.sp - 384#64 + 0x120#64)
    (e_19 : rb.x19 = rb0.x8) (e_20 : rb.x20 = rb0.x0)
    (e_23 : rb.x23 = word64OfBytesLE (srPk.bytes.toList.drop 15) 0)
    (e_24 : rb.x24 = word64OfBytesLE (srPk.bytes.toList.drop 7) 0)
    (hsimd : SimdCsEq rb0 rb) :
    let sp := rb0.sp - 384#64
    Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0xa0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (reqStack - 384) ∗
        ptsToUninit sp 152 ∗
        ptsTo (sp + 0x98#64) .full ((srPk.bytes.toList.take 7) ++ [pad9f]) ∗
        ptsToUninit (sp + 0xa0#64) 32 ∗
        ptsTo (sp + 0xc0#64) .full (srPk.bytes.toList.drop 23 |>.take 8) ∗
        ptsTo (sp + 0xc8#64) .full (srPk.bytes.toList.drop 31 |>.take 1) ∗
        ptsToUninit (sp + 0xc9#64) 87 ∗
        OtrSavedStack sp rb0 ∗ ptsToUninit rb0.x8 200 ∗
        RustVecU8Own m.Block (rb0.x0 + 0x78#64) .full sd.pqRatchetState ∗
        RustVecU8Own m.Block (rb0.x0 + 0x90#64) .full ch.senderRatchetKey ∗
        RustVecU8Own m.Block (rb0.x0 + 0xa8#64) .full ch.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyOwn m.Block (rb0.x0 + 0xc0#64) .full ch.messageKeys ∗
        OptProtoChainKeyOwn m.Block (rb0.x0 + 0xd8#64) .full ch.chainKey ∗
        ptsToU32 (rb0.x0 + 0x148#64) .full sd.sessionVersion ∗
        OtrSessRest m.Block rb0.x0 sd ∗ m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          OutgoingTripleRatchetResultOwn m.Block rb0.x8 .full (otrExtract sd) ∗
          SessionStructureOwn m.Block rb0.x0 .full (otrSessionAfter sd) ∗
          m.Heap pa sa)) := by
  intro sp
  have _ : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have _ : sp.toNat + 384 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  conv in (RustVecU8Own m.Block (rb0.x0 + 0x90#64) .full _) => dsimp only [RustVecU8Own]
  sym_open_inv as ⟨capSr, bufSr, hsrHdr24, hsrLe, hsr63, hsrNe, hsrBnd⟩
  conv in (RustVecU8Own m.Block (rb0.x0 + 0xa8#64) .full _) => dsimp only [RustVecU8Own]
  sym_open_inv as ⟨capSk, bufSk, hskHdr24, hskLe, hsk63, hskNe, hskBnd⟩
  obtain ⟨hbufSk_eq, hbufSk_bnd⟩ := vec_slice_borrow (block := m.Block) (dq := .full) hskLe hskBnd
  simp only [↓reduceIte] at hbufSk_eq
  conv => arg 3; simp only [↓reduceIte]; rw [hbufSk_eq]
  rw [hsk32] at hbufSk_bnd
  rcases list_len32_expand hsk32 with
    ⟨sk0, sk1, sk2, sk3, sk4, sk5, sk6, sk7, sk8, sk9, sk10, sk11, sk12, sk13, sk14, sk15,
     sk16, sk17, sk18, sk19, sk20, sk21, sk22, sk23, sk24, sk25, sk26, sk27, sk28, sk29, sk30, sk31, hsk_eq⟩
  rcases list_len32_expand srPk.bytes.toList_length with
    ⟨sr0, sr1, sr2, sr3, sr4, sr5, sr6, sr7, sr8, sr9, sr10, sr11, sr12, sr13, sr14, sr15,
     sr16, sr17, sr18, sr19, sr20, sr21, sr22, sr23, sr24, sr25, sr26, sr27, sr28, sr29, sr30, sr31, hsr_eq⟩
  have hsplit152 : ptsToUninit sp 152 =
      (ptsToUninit sp 128 ∗ ptsToUninit (sp + 0x80#64) 4 ∗ ptsToUninit (sp + 0x84#64) 2 ∗
        ptsToUninit (sp + 0x86#64) 2 ∗ ptsToUninit (sp + 0x88#64) 8 ∗
        ptsToUninit (sp + 0x90#64) 1 ∗ ptsToUninit (sp + 0x91#64) 7) := by
    rw [ptsToUninit_add (addr := sp) (m := 128) (n := 24) (by decide),
        ptsToUninit_add (addr := sp + 128#64) (m := 4) (n := 20) (by decide),
        ptsToUninit_add (addr := sp + 128#64 + 4#64) (m := 2) (n := 18) (by decide),
        ptsToUninit_add (addr := sp + 128#64 + 4#64 + 2#64) (m := 2) (n := 16) (by decide),
        ptsToUninit_add (addr := sp + 128#64 + 4#64 + 2#64 + 2#64) (m := 8) (n := 8) (by decide),
        ptsToUninit_add (addr := sp + 128#64 + 4#64 + 2#64 + 2#64 + 8#64) (m := 1) (n := 7) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsplit152]
  have hrepack_sr_sk :
      (ptsTo (rb0.x0 + 0x90#64) .full (leBytes64 (BitVec.ofNat 64 capSr)) ∗
        ptsTo (rb0.x0 + 0x98#64) .full (leBytes64 bufSr) ∗
        ptsTo (rb0.x0 + 0xa0#64) .full (leBytes64 (BitVec.ofNat 64 ch.senderRatchetKey.length)) ∗
        (if capSr = 0 then emp
         else ptsTo bufSr .full ch.senderRatchetKey ∗
           (ptsToUninit (bufSr + BitVec.ofNat 64 ch.senderRatchetKey.length)
              (capSr - ch.senderRatchetKey.length) ∗ m.Block bufSr capSr)) ∗
        ptsTo (rb0.x0 + 0xa8#64) .full (leBytes64 (BitVec.ofNat 64 capSk)) ∗
        ptsTo (rb0.x0 + 0xb0#64) .full (leBytes64 bufSk) ∗
        ptsTo (rb0.x0 + 0xb8#64) .full (leBytes64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length)) ∗
        ptsTo bufSk .full ch.senderRatchetKeyPrivate ∗
        (if capSk = 0 then emp
         else ptsToUninit (bufSk + BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length)
           (capSk - ch.senderRatchetKeyPrivate.length) ∗ m.Block bufSk capSk)) ⊢
      (RustVecU8Own m.Block (rb0.x0 + 0x90#64) .full ch.senderRatchetKey ∗
        RustVecU8Own m.Block (rb0.x0 + 0xa8#64) .full ch.senderRatchetKeyPrivate) := by
    dsimp only [RustVecU8Own, ptsToU64]
    refine Entails.trans ?_ (Carbon.sepConj_mono_left _ (sepExists_intro _ capSr))
    refine Entails.trans ?_ (Carbon.sepConj_mono_left _ (sepExists_intro _ bufSr))
    refine Entails.trans ?_ (Carbon.sepConj_mono_right _ (sepExists_intro _ capSk))
    refine Entails.trans ?_ (Carbon.sepConj_mono_right _ (sepExists_intro _ bufSk))
    simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
    rw [pure_eq_emp ⟨hsrHdr24, hsrLe, hsr63, hsrNe, hsrBnd⟩, emp_sepConj,
        pure_eq_emp ⟨hskHdr24, hskLe, hsk63, hskNe, hskBnd⟩, emp_sepConj, hbufSk_eq]
    sep_frame
  rw [show (rb0.x0 + 0x90#64) + 8#64 = rb0.x0 + 0x98#64 by bv_omega,
      show (rb0.x0 + 0x90#64) + 16#64 = rb0.x0 + 0xa0#64 by bv_omega,
      show (rb0.x0 + 0xa8#64) + 8#64 = rb0.x0 + 0xb0#64 by bv_omega,
      show (rb0.x0 + 0xa8#64) + 16#64 = rb0.x0 + 0xb8#64 by bv_omega]
  have hr : rb =
      { rb with sp := sp, x29 := sp + 0x120#64, x19 := rb0.x8, x20 := rb0.x0
                x23 := word64OfBytesLE (srPk.bytes.toList.drop 15) 0
                x24 := word64OfBytesLE (srPk.bytes.toList.drop 7) 0 } := by
    cases rb; dsimp only at e_sp e_29 e_19 e_20 e_23 e_24 ⊢
    rw [e_sp, e_29, e_19, e_20, e_23, e_24]
  rw [hr, hck_opt]
  conv in (OptProtoChainKeyOwn m.Block (rb0.x0 + 0xd8#64) .full _) =>
    dsimp only [OptProtoChainKeyOwn]
  sym_open_inv as ⟨padCk, hckOpt32, hpadCk⟩
  conv in (RustVecU8Own m.Block (rb0.x0 + 0xd8#64) .full _) => dsimp only [RustVecU8Own]
  sym_open_inv as ⟨capCk, bufCk, hckHdr24, hckLe, hck63, hckNe, hckBnd⟩
  rw [show (rb0.x0 + 0xd8#64) + 8#64 = rb0.x0 + 0xe0#64 by bv_omega,
      show (rb0.x0 + 0xd8#64) + 16#64 = rb0.x0 + 0xe8#64 by bv_omega,
      show (rb0.x0 + 0xd8#64) + 24#64 = rb0.x0 + 0xf0#64 by bv_omega,
      show (rb0.x0 + 0xd8#64) + 28#64 = rb0.x0 + 0xf4#64 by bv_omega]
  conv in (ptsTo bufSk .full _) => rw [hsk_eq]
  conv in (ptsTo (sp + 0xc0#64) .full _) => rw [hsr_eq]; dsimp only [List.drop, List.take]
  conv in (ptsTo (sp + 0xc8#64) .full _) => rw [hsr_eq]; dsimp only [List.drop, List.take]
  conv => arg 3; dsimp only [ptsToU64]
  sym_steps to 0xe0
  sym_branch heq_ck
  · exfalso
    rw [ofNat64_add_one_ne_zero hck63] at heq_ck
    cases heq_ck
  · sym_steps to 0xec
    dsimp only [Carbon.Pure.readSlice, List.drop, List.take]
    simp only [zext64_trunc8, trunc16_zext64, le16_w16, le32_w32, le64_w64]
    conv in (ptsTo bufSk .full _) => rw [← hsk_eq]
    have hrep_some :
        (ptsTo (rb0.x0 + 0xd8#64) .full (leBytes64 (BitVec.ofNat 64 capCk)) ∗
          ptsTo (rb0.x0 + 0xe0#64) .full (leBytes64 bufCk) ∗
          ptsTo (rb0.x0 + 0xe8#64) .full (leBytes64 (BitVec.ofNat 64 ckData.key.length)) ∗
          (if capCk = 0 then emp
           else ptsTo bufCk .full ckData.key ∗
             (ptsToUninit (bufCk + BitVec.ofNat 64 ckData.key.length) (capCk - ckData.key.length) ∗
               m.Block bufCk capCk)) ∗
          ptsToU32 (rb0.x0 + 0xf0#64) .full ckData.index ∗
          ptsTo (rb0.x0 + 0xf4#64) .full padCk) ⊢
        OptProtoChainKeyOwn m.Block (rb0.x0 + 0xd8#64) .full (some ckData) := by
      dsimp only [OptProtoChainKeyOwn, RustVecU8Own, ptsToU64]
      refine Entails.trans ?_ (sepExists_intro _ padCk)
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [pure_eq_emp ⟨hckOpt32, hpadCk⟩, emp_sepConj]
      refine Entails.trans ?_ (Carbon.sepConj_mono_left _ (sepExists_intro _ capCk))
      refine Entails.trans ?_ (Carbon.sepConj_mono_left _ (sepExists_intro _ bufCk))
      simp only [↓reduceIte]
      rw [pure_eq_emp ⟨hckHdr24, hckLe, hck63, hckNe, hckBnd⟩, emp_sepConj]
      sep_frame
    sep_rw [hrep_some]
    sep_rw [hrepack_sr_sk]
    by_cases hck32 : ckData.key.length = 32
    · sym_branch hne_ck
      · exfalso
        rw [hck32] at hne_ck
        exact absurd hne_ck (by decide)
      · forget_ptsTo_merge (sp + 0xc8#64) (sp + 0xc9#64) 1 87
        forget_ptsTo_merge (sp + 0xc0#64) (sp + 0xc8#64) 8 88
        merge_uninit_at (sp + 0xa0#64) (sp + 0xc0#64) 32 96
        have h80_eq : [sk1, sk2, sk3, sk4] = (ch.senderRatchetKeyPrivate.drop 1 |>.take 4) := by
          rw [hsk_eq]; rfl
        have h84_eq : [sk5, sk6] = (ch.senderRatchetKeyPrivate.drop 5 |>.take 2) := by
          rw [hsk_eq]; rfl
        have h88_eq : [sr23, sr24, sr25, sr26, sr27, sr28, sr29, sr30] =
            (srPk.bytes.toList.drop 23 |>.take 8) := by rw [hsr_eq]; rfl
        have h90_eq : [sr31] = (srPk.bytes.toList.drop 31 |>.take 1) := by rw [hsr_eq]; rfl
        rw [h80_eq, h84_eq, h88_eq, h90_eq]
        have hsc_dec : sd.senderChain.bind protoSenderChainDecode =
            some ⟨⟨srPk, ⟨⟨VerifiedLibraries.Common.clampScalarBytes ch.senderRatchetKeyPrivate,
              by simp [VerifiedLibraries.Common.clampScalarBytes, hsk32]⟩⟩⟩,
             ⟨CryptoGames.HKDF.bytesToKey32 ckData.key, ckData.index⟩⟩ := by
          simp [hsc_eq, protoSenderChainDecode, curveKeyPairDecode, hdes, hsk32,
            hck_opt, protoChainKeyDecode, hck32]
        have hafter_ok : otrSessionAfter sd = { sd with pqRatchetState := [] } := by
          simp [otrSessionAfter, hsc_dec]
        sym_bind_regs r0f0
        exact Reaches.mono_pre (by sep_frame)
          (otr_take_pq_0f0 m sd ch ckData srPk pad9f
            reqStack physAvail slotsAvail physNeed slotsNeed rb0 r0f0
            hpl hcode hcore hdrop hlog hcst120 hrt hm (fun sretPtr => hafter_ok ▸ hRemoteIk sretPtr)
            hlog_align hlog_bnd hsret_al hsret200 hsd344 hsc_eq hdes hsk32 hck_opt hck32
            hsp_al hsp_bound hstack_req
            rfl rfl rfl rfl
            (by dsimp only [r0f0]; rw [hsk_eq]; rfl)
            (by dsimp only [r0f0]; rw [hsk_eq]; rfl)
            rfl rfl
            (by dsimp only [r0f0]; rw [hsk_eq]; rfl)
            (by dsimp only [r0f0]; rw [hsk_eq]; rfl)
            (by dsimp only [r0f0]; rw [hsk_eq]; rfl)
            hsimd)
    · have hnone_dec : sd.senderChain.bind protoSenderChainDecode = none := by
        simp [hsc_eq, protoSenderChainDecode, hck_opt, protoChainKeyDecode, hck32]
        cases curveKeyPairDecode ch.senderRatchetKey ch.senderRatchetKeyPrivate <;> rfl
      have hextr : otrExtract sd = .error (.invalidSessionStructure .missingSenderChain) := by
        simp [otrExtract, hnone_dec]
      have hafter : otrSessionAfter sd = sd := by simp [otrSessionAfter, hnone_dec]
      rw [hextr, hafter]
      sym_branch hne_ck
      · sym_steps to 0x1e0
        rw [← hck_opt]
        sep_rw [otr_repack_sess m.Block rb0.x0 sd ch hsd344 hsc_eq]
        sym_bind_regs r1e0
        exact Reaches.mono_pre (by sep_frame)
          (otr_cleanup_1e0 m sd srPk pad9f sk1 sk2 sk3 sk4 sk5 sk6
            sr23 sr24 sr25 sr26 sr27 sr28 sr29 sr30 sr31
            reqStack physAvail slotsAvail physNeed slotsNeed rb0 r1e0
            hcode hcst120 hsret_al hsret200 hsp_al hsp_bound hstack_req rfl rfl hsimd)
      · exfalso
        apply hck32
        simp only [bne_eq_false_iff_eq] at hne_ck
        have ht := congrArg BitVec.toNat hne_ck
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ckData.key.length < 2 ^ 64)] at ht
        exact ht

theorem otr_sk_ok_0a0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sd : ProtoSessionData)
    (ch : ProtoChainData) (srPk : PublicKey) (pad9f : BitVec 8)
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat)
    (rb0 rb : MachineRegs)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hcst120 : ctx ⊢ ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIk : ∀ sretPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkExactSpec pl m.Block sretPtr rb0.x0 .full
          (otrSessionAfter sd) 176))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hsret_al : rb0.x8.toNat % 8 = 0) (hsret200 : rb0.x8.toNat + 200 ≤ 2 ^ 64)
    (hsd344 : rb0.x0.toNat + 344 ≤ 2 ^ 64)
    (hsc_eq : sd.senderChain = some ch) (hdes : PublicKey.deserialize ch.senderRatchetKey = .ok srPk)
    (hsk32 : ch.senderRatchetKeyPrivate.length = 32)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 384 ≤ rb0.sp.toNat)
    (hstack_req : otrFromStackNeed m ≤ reqStack)
    (e_sp : rb.sp = rb0.sp - 384#64) (e_29 : rb.x29 = rb0.sp - 384#64 + 0x120#64)
    (e_19 : rb.x19 = rb0.x8) (e_20 : rb.x20 = rb0.x0)
    (e_23 : rb.x23 = word64OfBytesLE (srPk.bytes.toList.drop 15) 0)
    (e_24 : rb.x24 = word64OfBytesLE (srPk.bytes.toList.drop 7) 0)
    (hsimd : SimdCsEq rb0 rb) :
    let sp := rb0.sp - 384#64
    Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0xa0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (reqStack - 384) ∗
        ptsToUninit sp 152 ∗
        ptsTo (sp + 0x98#64) .full ((srPk.bytes.toList.take 7) ++ [pad9f]) ∗
        ptsToUninit (sp + 0xa0#64) 32 ∗
        ptsTo (sp + 0xc0#64) .full (srPk.bytes.toList.drop 23 |>.take 8) ∗
        ptsTo (sp + 0xc8#64) .full (srPk.bytes.toList.drop 31 |>.take 1) ∗
        ptsToUninit (sp + 0xc9#64) 87 ∗
        OtrSavedStack sp rb0 ∗ ptsToUninit rb0.x8 200 ∗
        RustVecU8Own m.Block (rb0.x0 + 0x78#64) .full sd.pqRatchetState ∗
        RustVecU8Own m.Block (rb0.x0 + 0x90#64) .full ch.senderRatchetKey ∗
        RustVecU8Own m.Block (rb0.x0 + 0xa8#64) .full ch.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyOwn m.Block (rb0.x0 + 0xc0#64) .full ch.messageKeys ∗
        OptProtoChainKeyOwn m.Block (rb0.x0 + 0xd8#64) .full ch.chainKey ∗
        ptsToU32 (rb0.x0 + 0x148#64) .full sd.sessionVersion ∗
        OtrSessRest m.Block rb0.x0 sd ∗ m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          OutgoingTripleRatchetResultOwn m.Block rb0.x8 .full (otrExtract sd) ∗
          SessionStructureOwn m.Block rb0.x0 .full (otrSessionAfter sd) ∗
          m.Heap pa sa)) := by
  cases hck_opt : ch.chainKey with
  | none =>
    rw [← hck_opt]
    exact otr_sk_ok_0a0_none m sd ch srPk pad9f reqStack physAvail slotsAvail physNeed slotsNeed
      rb0 rb hcode hcst120 hsret_al hsret200 hsd344 hsc_eq hck_opt hsk32 hsp_al hsp_bound hstack_req
      e_sp e_29 e_19 e_20 e_23 e_24 hsimd
  | some ckData =>
    rw [← hck_opt]
    exact otr_sk_ok_0a0_some m sd ch ckData srPk pad9f reqStack physAvail slotsAvail physNeed slotsNeed
      rb0 rb hpl hcode hcore hdrop hlog hcst120 hrt hm hRemoteIk hlog_align hlog_bnd hsret_al hsret200
      hsd344 hsc_eq hdes hck_opt hsk32 hsp_al hsp_bound hstack_req e_sp e_29 e_19 e_20 e_23 e_24 hsimd

end LibsignalBinary.Proofs.Protocol.TripleRatchet9b
