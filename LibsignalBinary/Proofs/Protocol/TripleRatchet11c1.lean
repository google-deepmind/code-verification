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
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet7 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet10a -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.Protocol.TripleRatchet5
import LibsignalBinary.Proofs.Protocol.TripleRatchet8a
import LibsignalBinary.Proofs.Protocol.TripleRatchet10
import LibsignalBinary.Proofs.Protocol.TripleRatchet11b

/-!
# `TripleRatchet::from_session_state` Remote-IK Dispatch `+0x3b0` (`Protocol.TripleRatchet11c1`, `P117`)

Proves the framed `+0x3b0` error and `Ok(None)` steps (`tr_step_rem_err_3b0`,
`tr_step_ok_3b0_to_3f0`, `tr_step_rem_none_3f0`) and the `+0x3b0` remote-identity dispatch
(`tr_after_rem_ik_3b0`) for `P117` (`TripleRatchet::from_session_state`, `0x268954`, `hpl.sym_38`)
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet11c1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp
  SepPersistent Entails Reaches regsOwn emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  ptsToUninit_add ptsTo_append sepExists_intro emp_sepConj)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (PublicKey IdentityKey SenderChain RatchetState
  TripleRatchet SignalProtocolError)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord isSpeCopyTag
  ProtoChainData VecProtoChainOwn ProtoSessionData SessionStructureOwn
  OptSenderChainAt TripleRatchetResultOwn)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp
  reaches_forget_ptsTo reaches_merge_uninit ptsToU64_pair_eq
  SimdCsEq simdCsEq_v8_15 simdCsEq_step)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (
  zext64_trunc8 trunc32_zext64 le32_w32 le64_w64)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (trFromSessionStateAtom)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (protoRemoteIkDecode
  RemoteIkExactResultOwn sessionStateRemoteIkExactSpec
  sessionStateRemoteIkExactSpec_frameX16 sessionStateRemoteIkExactSpec_frameX30
  reaches_forget_ptsTo_merge)
open LibsignalBinary.Proofs.Protocol.TripleRatchet5 (join_ptsTo_u8_u8_tail)
open LibsignalBinary.Proofs.Protocol.TripleRatchet7 (sessionStateRemoteIkSym)
open LibsignalBinary.Proofs.Protocol.TripleRatchet8a (session_remote_len_lt)
open LibsignalBinary.Proofs.Protocol.TripleRatchet10a (protoReceiverChainDecode?
  ProtoReceiverChainsWf trMaxForwardJumps TrFromSavedStack)
open LibsignalBinary.Proofs.Protocol.TripleRatchet10 (tr_cleanup_5fc)
open LibsignalBinary.Proofs.Protocol.TripleRatchet11b (tr_remote_some_3f0)
open LibsignalBinary.Generated.Protocol (cst16_off120Atom cst16_off3a0AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom)

attribute [local simp]
  sessionStateRemoteIkExactSpec_frameX16 sessionStateRemoteIkExactSpec_frameX30

local macro "forget_ptsTo_merge" p:term:max p2:term:max m:term:max n:term:max : tactic =>
  `(tactic|
    refine reaches_forget_ptsTo_merge $p $p2 $m $n (by bv_omega) (by decide) ?_
      (by sep_frame; exact Entails.rfl) ?_ <;> [simp; skip])

local macro "merge_uninit_at" p:term:max p2:term:max m:term:max n:term:max : tactic =>
  `(tactic|
    refine reaches_merge_uninit $p $m $n (by decide)
      (by rw [show $p + BitVec.ofNat 64 $m = $p2 by bv_omega]; sep_frame; exact Entails.rfl) ?_)

private theorem reaches_add_ws_len {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {P R : SepProp} {off : Nat} {val bs : List (BitVec 8)} {n : Nat}
    {post : BitVec 64 → SepProp}
    (_hperm : P ⊢ ptsTo addr .full (Carbon.Pure.writeSlice bs off val) ∗ R)
    (hlen : bs.length = n) (hbnd : off + val.length ≤ n)
    (hk : (Carbon.Pure.writeSlice bs off val).length = n → Reaches onExit pc P post) :
    Reaches onExit pc P post :=
  hk (by rw [Carbon.Pure.writeSlice_length (by omega)]; exact hlen)

/-! ## 1. Framed `+0x3b0` Error & `Ok(None)` Steps (`<= 30` Insns) -/

set_option maxHeartbeats 360000 in
private theorem tr_step_rem_err_3b0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (sp sretPtr : BitVec 64) (pqCap : Nat) (remErr : SignalProtocolError)
    (dead : SepProp) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl)
    (hcst3a0 : ctx ⊢ ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes)
    (hsret_al : sretPtr.toNat % 8 = 0)
    (e_sp : rb.sp = sp) (e_29 : rb.x29 = sp + 0x190#64)
    (e_19 : rb.x19 = sretPtr) (e_20 : rb.x20 = BitVec.ofNat 64 pqCap)
    (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r5fc : MachineRegs,
      r5fc.sp = sp → r5fc.x19 = sretPtr → r5fc.x20 = BitVec.ofNat 64 pqCap →
      r5fc.simd.v0 = word128OfBytesLE cst16_off120Atom.bytes 0 →
      SimdCsEq rb0 r5fc →
      Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x5fc#64)
        (ctx ∗ regsOwn r5fc ∗ ptsToUninit (sp + 0x40#64) 336 ∗
          ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 40 ∗
          ptsToUninit (sretPtr + 0x38#64) 208 ∗ dead) post) :
    Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x3b0#64)
      (ctx ∗ regsOwn rb ∗
        ptsToUninit (sp + 0x40#64) 272 ∗
        RemoteIkExactResultOwn pl (sp + 0x150#64) .full (.error remErr) ∗
        ptsToUninit (sp + 0x188#64) 8 ∗
        ptsToUninit sretPtr 264 ∗ dead) post := by
  have hr : rb = { rb with sp := sp, x29 := sp + 0x190#64, x19 := sretPtr, x20 := BitVec.ofNat 64 pqCap } := by
    cases rb; dsimp only at e_sp e_29 e_19 e_20 ⊢; rw [e_sp, e_29, e_19, e_20]
  rw [hr]
  conv => arg 3; dsimp only [RemoteIkExactResultOwn]
  sym_open_inv as ⟨pad7_r, tail32_r, _, hpad7_r, htail32_r⟩
  have hpair_rem := ptsToU64_pair_eq (sp + 0x158#64)
    (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id) 27#64
  rw [show (sp + 0x150#64) + 8#64 = sp + 0x158#64 by bv_omega,
      show (sp + 0x150#64) + 16#64 = sp + 0x160#64 by bv_omega,
      show (sp + 0x150#64) + 24#64 = sp + 0x168#64 by bv_omega]
  rw [show (sp + 0x158#64) + 8#64 = sp + 0x160#64 by bv_omega] at hpair_rem
  sep_rw [Entails.of_eq hpair_rem]
  rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 248) (by decide),
      ptsToUninit_add (addr := sretPtr + 16#64) (m := 40) (n := 208) (by decide),
      ptsToUninit_add (addr := sretPtr + 16#64) (m := 16) (n := 24) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x3c4
  apply Carbon.Reaches.with_ctx_ptsTo_discarded hcst3a0
  sym_step
  apply Carbon.Reaches.drop_discarded_after_regs
  sym_steps to 0x5fc
  forget_ptsTo_merge (sretPtr + 0x10#64) (sretPtr + 0x20#64) 16 24
  refine reaches_forget_ptsTo (sp + 0x168#64) 32 (by sep_frame; exact Entails.rfl) htail32_r ?_
  forget_ptsTo_merge (sp + 0x158#64) (sp + 0x168#64) 16 32
  refine reaches_forget_ptsTo ((sp + 0x150#64) + 1#64) 7 (by sep_frame; exact Entails.rfl) hpad7_r ?_
  refine reaches_forget_ptsTo (sp + 0x150#64) 1 (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) rfl ?_
  merge_uninit_at (sp + 0x150#64) ((sp + 0x150#64) + 1#64) 1 7
  merge_uninit_at (sp + 0x150#64) (sp + 0x158#64) 8 48
  merge_uninit_at (sp + 0x150#64) (sp + 0x188#64) 56 8
  merge_uninit_at (sp + 0x40#64) (sp + 0x150#64) 272 64
  sym_bind_regs r5fc
  exact Reaches.mono_pre (by sep_frame)
    (hk r5fc rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

set_option maxHeartbeats 360000 in
private theorem tr_step_ok_3b0_to_3f0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (sp : BitVec 64) (optRem : Option IdentityKey) (dead : SepProp)
    (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl)
    (e_sp : rb.sp = sp) (e_29 : rb.x29 = sp + 0x190#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r3f0 : MachineRegs,
      r3f0.sp = sp → r3f0.x29 = sp + 0x190#64 →
      r3f0.x19 = rb.x19 → r3f0.x20 = rb.x20 → r3f0.x21 = rb.x21 → r3f0.x22 = rb.x22 →
      r3f0.x23 = rb.x23 → r3f0.x24 = rb.x24 → r3f0.x25 = rb.x25 → r3f0.x26 = rb.x26 →
      r3f0.x27 = rb.x27 → r3f0.x28 = rb.x28 →
      SimdCsEq rb0 r3f0 →
      Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x3f0#64)
        (ctx ∗ regsOwn r3f0 ∗ RemoteIkExactResultOwn pl (sp + 0x150#64) .full (.ok optRem) ∗ dead)
        post) :
    Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x3b0#64)
      (ctx ∗ regsOwn rb ∗ RemoteIkExactResultOwn pl (sp + 0x150#64) .full (.ok optRem) ∗ dead)
      post := by
  have hr : rb = { rb with sp := sp, x29 := sp + 0x190#64 } := by
    cases rb; dsimp only at e_sp e_29 ⊢; rw [e_sp, e_29]
  rw [hr]
  cases optRem with
  | none =>
    conv => arg 3; dsimp only [RemoteIkExactResultOwn, ptsToU8]
    sym_open_inv as ⟨pad54, hb56, hpad54⟩
    sym_steps to 0x3b8; sym_branch _hne
    sym_bind_regs r3f0
    refine Reaches.mono_pre ?_
      (hk r3f0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))
    dsimp only [RemoteIkExactResultOwn, ptsToU8]
    refine Entails.trans ?_
      (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_left _
        (sepExists_intro _ pad54))))
    rw [pure_eq_emp ⟨hb56, hpad54⟩, emp_sepConj]
    sep_frame
  | some _ =>
    conv => arg 3; dsimp only [RemoteIkExactResultOwn, ptsToU8]
    sym_open_inv as ⟨pad22, hb56, hpad22⟩
    sym_steps to 0x3b8; sym_branch _hne
    sym_bind_regs r3f0
    refine Reaches.mono_pre ?_
      (hk r3f0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))
    dsimp only [RemoteIkExactResultOwn, ptsToU8]
    refine Entails.trans ?_
      (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_left _
        (sepExists_intro _ pad22))))
    rw [pure_eq_emp ⟨hb56, hpad22⟩, emp_sepConj]
    sep_frame

set_option maxHeartbeats 360000 in
private theorem tr_step_rem_none_3f0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (sp sretPtr : BitVec 64) (pqCap : Nat) (dead : SepProp) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl)
    (hcst3a0 : ctx ⊢ ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes)
    (hsret_al : sretPtr.toNat % 8 = 0)
    (e_sp : rb.sp = sp) (e_29 : rb.x29 = sp + 0x190#64)
    (e_19 : rb.x19 = sretPtr) (e_20 : rb.x20 = BitVec.ofNat 64 pqCap)
    (e_22 : rb.x22 = sp + 0x150#64) (e_23 : rb.x23 = sp + 0x138#64)
    (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r5fc : MachineRegs,
      r5fc.sp = sp → r5fc.x19 = sretPtr → r5fc.x20 = BitVec.ofNat 64 pqCap →
      r5fc.simd.v0 = word128OfBytesLE cst16_off120Atom.bytes 0 →
      SimdCsEq rb0 r5fc →
      Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x5fc#64)
        (ctx ∗ regsOwn r5fc ∗ ptsToUninit (sp + 0x40#64) 336 ∗
          ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 40 ∗
          ptsToUninit (sretPtr + 0x38#64) 208 ∗ dead) post) :
    Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x3f0#64)
      (ctx ∗ regsOwn rb ∗
        ptsToUninit (sp + 0x40#64) 272 ∗
        RemoteIkExactResultOwn pl (sp + 0x150#64) .full (.ok none) ∗
        ptsToUninit (sp + 0x188#64) 8 ∗
        ptsToUninit sretPtr 264 ∗ dead) post := by
  have hr : rb =
      { rb with
        sp := sp, x29 := sp + 0x190#64, x19 := sretPtr, x20 := BitVec.ofNat 64 pqCap
        x22 := sp + 0x150#64, x23 := sp + 0x138#64 } := by
    cases rb; dsimp only at e_sp e_29 e_19 e_20 e_22 e_23 ⊢
    rw [e_sp, e_29, e_19, e_20, e_22, e_23]
  rw [hr]
  conv => arg 3; dsimp only [RemoteIkExactResultOwn]
  sym_open_inv as ⟨pad54, hb56, hpad54⟩
  have hjoin56 := join_ptsTo_u8_u8_tail (sp + 0x150#64) 0#8 0#8 pad54 (by omega)
  have h56_0 : (0#8 :: 0#8 :: pad54).length = 56 := by simp [hpad54]
  sep_rw [Entails.of_eq hjoin56]
  have hsplit272 : ptsToUninit (sp + 0x40#64) 272 =
      (ptsToUninit (sp + 0x40#64) 168 ∗ ptsToUninit (sp + 0xe8#64) 4 ∗
        ptsToUninit (sp + 0xec#64) 2 ∗ ptsToUninit (sp + 0xee#64) 26 ∗
        ptsToUninit (sp + 0x108#64) 4 ∗ ptsToUninit (sp + 0x10c#64) 2 ∗
        ptsToUninit (sp + 0x10e#64) 18 ∗ ptsToUninit (sp + 0x120#64) 4 ∗
        ptsToUninit (sp + 0x124#64) 20 ∗ ptsToUninit (sp + 0x138#64) 8 ∗
        ptsToUninit (sp + 0x140#64) 2 ∗ ptsToUninit (sp + 0x142#64) 14) := by
    rw [ptsToUninit_add (addr := sp + 0x40#64) (m := 168) (n := 104) (by decide),
        ptsToUninit_add (addr := sp + 0x40#64 + 168#64) (m := 4) (n := 100) (by decide),
        ptsToUninit_add (addr := sp + 0x40#64 + 168#64 + 4#64) (m := 2) (n := 98) (by decide),
        ptsToUninit_add (addr := sp + 0x40#64 + 168#64 + 4#64 + 2#64) (m := 26) (n := 72) (by decide),
        ptsToUninit_add (addr := sp + 0x40#64 + 168#64 + 4#64 + 2#64 + 26#64) (m := 4) (n := 68) (by decide),
        ptsToUninit_add (addr := sp + 0x40#64 + 168#64 + 4#64 + 2#64 + 26#64 + 4#64) (m := 2) (n := 66) (by decide),
        ptsToUninit_add (addr := sp + 0x40#64 + 168#64 + 4#64 + 2#64 + 26#64 + 4#64 + 2#64) (m := 18) (n := 48) (by decide),
        ptsToUninit_add (addr := sp + 0x40#64 + 168#64 + 4#64 + 2#64 + 26#64 + 4#64 + 2#64 + 18#64) (m := 4) (n := 44) (by decide),
        ptsToUninit_add (addr := sp + 0x40#64 + 168#64 + 4#64 + 2#64 + 26#64 + 4#64 + 2#64 + 18#64 + 4#64) (m := 20) (n := 24) (by decide),
        ptsToUninit_add (addr := sp + 0x40#64 + 168#64 + 4#64 + 2#64 + 26#64 + 4#64 + 2#64 + 18#64 + 4#64 + 20#64) (m := 8) (n := 16) (by decide),
        ptsToUninit_add (addr := sp + 0x40#64 + 168#64 + 4#64 + 2#64 + 26#64 + 4#64 + 2#64 + 18#64 + 4#64 + 20#64 + 8#64) (m := 2) (n := 14) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hsret264 : ptsToUninit sretPtr 264 =
      (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 4 ∗
        ptsToUninit (sretPtr + 0x14#64) 2 ∗ ptsToUninit (sretPtr + 0x16#64) 8 ∗
        ptsToUninit (sretPtr + 0x1e#64) 8 ∗ ptsToUninit (sretPtr + 0x26#64) 18 ∗
        ptsToUninit (sretPtr + 0x38#64) 208) := by
    rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 248) (by decide),
        ptsToUninit_add (addr := sretPtr + 16#64) (m := 4) (n := 244) (by decide),
        ptsToUninit_add (addr := sretPtr + 16#64 + 4#64) (m := 2) (n := 242) (by decide),
        ptsToUninit_add (addr := sretPtr + 16#64 + 4#64 + 2#64) (m := 8) (n := 234) (by decide),
        ptsToUninit_add (addr := sretPtr + 16#64 + 4#64 + 2#64 + 8#64) (m := 8) (n := 226) (by decide),
        ptsToUninit_add (addr := sretPtr + 16#64 + 4#64 + 2#64 + 8#64 + 8#64) (m := 18) (n := 208) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsplit272, hsret264]
  sym_steps to 0x420
  refine reaches_add_ws_len (addr := sp + 0x150#64)
    (by sep_frame; exact Entails.rfl) h56_0 (by simp) fun h56_1 => ?_
  sym_steps to 0x438
  refine reaches_add_ws_len (addr := sp + 0x150#64)
    (by sep_frame; exact Entails.rfl) h56_1 (by simp) fun h56_2 => ?_
  sym_branch _htbz
  sym_steps to 0x5f0
  apply Carbon.Reaches.with_ctx_ptsTo_discarded hcst3a0
  sym_step
  apply Carbon.Reaches.drop_discarded_after_regs
  sym_steps to 0x5fc
  forget_ptsTo_merge (sretPtr + 0x1e#64) (sretPtr + 0x26#64) 8 18
  forget_ptsTo_merge (sretPtr + 0x16#64) (sretPtr + 0x1e#64) 8 26
  forget_ptsTo_merge (sretPtr + 0x14#64) (sretPtr + 0x16#64) 2 34
  forget_ptsTo_merge (sretPtr + 0x10#64) (sretPtr + 0x14#64) 4 36
  refine reaches_forget_ptsTo (sp + 0x150#64) 56 (by sep_frame; exact Entails.rfl) h56_2 ?_
  merge_uninit_at (sp + 0x150#64) (sp + 0x188#64) 56 8
  merge_uninit_at (sp + 0x142#64) (sp + 0x150#64) 14 64
  forget_ptsTo_merge (sp + 0x140#64) (sp + 0x142#64) 2 78
  forget_ptsTo_merge (sp + 0x138#64) (sp + 0x140#64) 8 80
  merge_uninit_at (sp + 0x124#64) (sp + 0x138#64) 20 88
  forget_ptsTo_merge (sp + 0x120#64) (sp + 0x124#64) 4 108
  merge_uninit_at (sp + 0x10e#64) (sp + 0x120#64) 18 112
  forget_ptsTo_merge (sp + 0x10c#64) (sp + 0x10e#64) 2 130
  forget_ptsTo_merge (sp + 0x108#64) (sp + 0x10c#64) 4 132
  merge_uninit_at (sp + 0xee#64) (sp + 0x108#64) 26 136
  forget_ptsTo_merge (sp + 0xec#64) (sp + 0xee#64) 2 162
  forget_ptsTo_merge (sp + 0xe8#64) (sp + 0xec#64) 4 164
  merge_uninit_at (sp + 0x40#64) (sp + 0xe8#64) 168 168
  sym_bind_regs r5fc
  exact Reaches.mono_pre (by sep_frame)
    (hk r5fc rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

/-! ## 2. `+0x3b0` Remote-IK Dispatch (`tr_after_rem_ik_3b0`) -/

private theorem collapse_3b0_stack_err (sp : BitVec 64) (pqBuf : BitVec 64) (pqLen : Nat)
    (lk : List (BitVec 8)) (rsTail152 : List (BitVec 8))
    (hlk : lk.length = 32) (hrs152 : rsTail152.length = 152) :
    (ptsToUninit sp 12 ∗
      ptsTo (sp + 0x0c#64) .full [lk.getD 6 0#8, 0#8, 0#8, 0#8] ∗
      ptsTo (sp + 0x10#64) .full (lk.drop 15 |>.take 8) ∗
      ptsTo (sp + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 pqLen) ++ leBytes64 pqBuf) ∗
      ptsTo (sp + 0x40#64) .full rsTail152 ∗
      ptsTo (sp + 0xd8#64) .full (lk.drop 23 |>.take 8) ∗
      ptsTo (sp + 0xe0#64) .full (lk.drop 31 |>.take 1) ∗
      ptsToUninit (sp + 0xe1#64) 111) ⊢
    |==> (ptsToUninit sp 32 ∗
      ptsToU64 (sp + 0x20#64) .full pqBuf ∗
      ptsToUninit (sp + 0x40#64) 272) := by
  have hpq_split :
      ptsTo (sp + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 pqLen) ++ leBytes64 pqBuf) =
      (ptsTo (sp + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 pqLen)) ∗
        ptsToU64 (sp + 0x20#64) .full pqBuf) := by
    have hp := (ptsToU64_pair_eq (sp + 0x18#64) (BitVec.ofNat 64 pqLen) pqBuf).symm
    rwa [show (sp + 0x18#64) + 8#64 = sp + 0x20#64 by bv_omega] at hp
  rw [hpq_split]
  have u0c := Carbon.ptsTo_uninit_of_full (sp + 0x0c#64) [lk.getD 6 0#8, 0#8, 0#8, 0#8]
  have u10 := Carbon.ptsTo_uninit_of_full (sp + 0x10#64) (lk.drop 15 |>.take 8)
  have u18 := Carbon.ptsTo_uninit_of_full (sp + 0x18#64) (leBytes64 (BitVec.ofNat 64 pqLen))
  have u40 := Carbon.ptsTo_uninit_of_full (sp + 0x40#64) rsTail152
  have ud8 := Carbon.ptsTo_uninit_of_full (sp + 0xd8#64) (lk.drop 23 |>.take 8)
  have ue0 := Carbon.ptsTo_uninit_of_full (sp + 0xe0#64) (lk.drop 31 |>.take 1)
  sep_rw [u0c]; sep_rw [u10]; sep_rw [u18]; sep_rw [u40]; sep_rw [ud8]; sep_rw [ue0]
  have l10 : (lk.drop 15 |>.take 8).length = 8 := by simp [hlk]
  have ld8 : (lk.drop 23 |>.take 8).length = 8 := by simp [hlk]
  have le0 : (lk.drop 31 |>.take 1).length = 1 := by simp [hlk]
  rw [l10, ld8, le0, hrs152,
    show ([lk.getD 6 0#8, 0#8, 0#8, 0#8] : List (BitVec 8)).length = 4 from rfl,
    show (leBytes64 (BitVec.ofNat 64 pqLen)).length = 8 from rfl]
  have hj32 : ptsToUninit sp 32 =
      (ptsToUninit sp 12 ∗ ptsToUninit (sp + 0x0c#64) 4 ∗
        ptsToUninit (sp + 0x10#64) 8 ∗ ptsToUninit (sp + 0x18#64) 8) := by
    rw [ptsToUninit_add (addr := sp) (m := 12) (n := 20) (by decide),
        ptsToUninit_add (addr := sp + 12#64) (m := 4) (n := 16) (by decide),
        ptsToUninit_add (addr := sp + 12#64 + 4#64) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hj272 : ptsToUninit (sp + 0x40#64) 272 =
      (ptsToUninit (sp + 0x40#64) 152 ∗ ptsToUninit (sp + 0xd8#64) 8 ∗
        ptsToUninit (sp + 0xe0#64) 1 ∗ ptsToUninit (sp + 0xe1#64) 111) := by
    rw [ptsToUninit_add (addr := sp + 0x40#64) (m := 152) (n := 120) (by decide),
        ptsToUninit_add (addr := sp + 0x40#64 + 152#64) (m := 8) (n := 112) (by decide),
        ptsToUninit_add (addr := sp + 0x40#64 + 152#64 + 8#64) (m := 1) (n := 111) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hj32, hj272]
  refine Entails.trans ?_ (Carbon.bupd_intro _)
  sep_frame

set_option maxHeartbeats 360000 in
theorem tr_after_rem_ik_3b0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sdAfter : ProtoSessionData)
    (chs : List ProtoChainData) (optSc : Option SenderChain)
    (scBytes104 rkBytes pad4 pqBs : List (BitVec 8))
    (prev : BitVec 32) (selfSession : Bool)
    (pqCap : Nat) (pqBuf : BitVec 64)
    (localPk : PublicKey)
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat)
    (rb0 rb : MachineRegs)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcst3a0 : ctx ⊢ ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsret_al : rb0.x8.toNat % 8 = 0) (hsret264 : rb0.x8.toNat + 264 ≤ 2 ^ 64)
    (hrcs_cond : (∃ tr, ((match protoRemoteIkDecode sdAfter.remoteIdentityPublic with
      | .error _ => .error (.invalidSessionStructure .missingRemoteIdentity)
      | .ok none => .error (.invalidSessionStructure .missingRemoteIdentity)
      | .ok (some remoteIk) =>
        .ok ⟨⟨bytesToKey32 rkBytes, optSc, chs.filterMap protoReceiverChainDecode?, prev,
              trMaxForwardJumps selfSession⟩,
             pqBs, ⟨localPk⟩, remoteIk⟩ :
        Except SignalProtocolError (TripleRatchet (List (BitVec 8))))) = .ok tr) →
      ProtoReceiverChainsWf chs)
    (hsc104 : scBytes104.length = 104)
    (hpack_sc : ptsTo (rb0.x8 + 0x18#64) .full scBytes104 ⊢
      OptSenderChainAt (rb0.x8 + 0x18#64) .full optSc)
    (hrk32 : rkBytes.length = 32) (hpad4 : pad4.length = 4)
    (hpqLe : pqBs.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63)
    (hpqNe : pqBuf ≠ 0#64) (hpqBnd : pqBuf.toNat + pqCap ≤ 2 ^ 64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 496 ≤ rb0.sp.toNat)
    (hstack_req : 496 + (96 + m.freeStackNeed) ≤ reqStack)
    (e_sp : rb.sp = rb0.sp - 496#64) (e_29 : rb.x29 = rb0.sp - 496#64 + 0x190#64)
    (e_19 : rb.x19 = rb0.x8) (e_20 : rb.x20 = BitVec.ofNat 64 pqCap)
    (e_21 : rb.x21 = BitVec.zeroExtend 64 (localPk.bytes.toList.getD 7 0#8))
    (e_22 : rb.x22 = rb0.sp - 496#64 + 0x150#64)
    (e_23 : rb.x23 = rb0.sp - 496#64 + 0x138#64)
    (e_24 : rb.x24 = BitVec.zeroExtend 64 (word16OfBytesLE (localPk.bytes.toList.drop 13) 0))
    (e_25 : rb.x25 = BitVec.zeroExtend 64 (word32OfBytesLE localPk.bytes.toList 0))
    (e_26 : rb.x26 = BitVec.zeroExtend 64 (localPk.bytes.toList.getD 8 0#8))
    (e_27 : rb.x27 = BitVec.zeroExtend 64 (word16OfBytesLE (localPk.bytes.toList.drop 4) 0))
    (e_28 : rb.x28 = BitVec.zeroExtend 64 (word32OfBytesLE (localPk.bytes.toList.drop 9) 0))
    (hsimd : SimdCsEq rb0 rb) :
    let sp := rb0.sp - 496#64
    let rsTail152 := scBytes104 ++
      (rkBytes ++ (leBytes64 (BitVec.ofNat 64 (trMaxForwardJumps selfSession)) ++
        (leBytes32 prev ++ pad4)))
    let rs : RatchetState :=
      ⟨bytesToKey32 rkBytes, optSc, chs.filterMap protoReceiverChainDecode?, prev,
        trMaxForwardJumps selfSession⟩
    let resRem : Except SignalProtocolError (TripleRatchet (List (BitVec 8))) :=
      match protoRemoteIkDecode sdAfter.remoteIdentityPublic with
      | .error _ => .error (.invalidSessionStructure .missingRemoteIdentity)
      | .ok none => .error (.invalidSessionStructure .missingRemoteIdentity)
      | .ok (some remoteIk) => .ok ⟨rs, pqBs, ⟨localPk⟩, remoteIk⟩
    Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x3b0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (reqStack - 496) ∗
        ptsToUninit sp 12 ∗
        ptsTo (sp + 0x0c#64) .full [localPk.bytes.toList.getD 6 0#8, 0#8, 0#8, 0#8] ∗
        ptsTo (sp + 0x10#64) .full (localPk.bytes.toList.drop 15 |>.take 8) ∗
        ptsTo (sp + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 pqBs.length) ++ leBytes64 pqBuf) ∗
        VecProtoChainOwn m.Block (sp + 0x28#64) .full chs ∗
        ptsTo (sp + 0x40#64) .full rsTail152 ∗
        ptsTo (sp + 0xd8#64) .full (localPk.bytes.toList.drop 23 |>.take 8) ∗
        ptsTo (sp + 0xe0#64) .full (localPk.bytes.toList.drop 31 |>.take 1) ∗
        ptsToUninit (sp + 0xe1#64) 111 ∗
        RemoteIkExactResultOwn pl (sp + 0x150#64) .full
          (protoRemoteIkDecode sdAfter.remoteIdentityPublic) ∗
        ptsToUninit (sp + 0x188#64) 8 ∗
        TrFromSavedStack sp rb0 ∗
        ptsToUninit rb0.x8 264 ∗
        (if pqCap = 0 then emp
         else ptsTo pqBuf .full pqBs ∗
           ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
           m.Block pqBuf pqCap) ∗
        SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
        m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          TripleRatchetResultOwn m.Block rb0.x8 .full resRem ∗
          SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
          m.Heap pa sa)) := by
  intro sp rsTail152 rs resRem
  have hrs152 : rsTail152.length = 152 := by simp [rsTail152, hsc104, hrk32, hpad4]
  have hlk32 : localPk.bytes.toList.length = 32 := localPk.bytes.toList_length
  let deadErr : SepProp :=
    StackBelow sp (reqStack - 496) ∗
    ptsToUninit sp 32 ∗
    ptsToU64 (sp + 0x20#64) .full pqBuf ∗
    VecProtoChainOwn m.Block (sp + 0x28#64) .full chs ∗
    TrFromSavedStack sp rb0 ∗
    (if pqCap = 0 then emp
     else ptsTo pqBuf .full pqBs ∗
       ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
       m.Block pqBuf pqCap) ∗
    SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
    m.Heap physAvail slotsAvail
  cases hrem : protoRemoteIkDecode sdAfter.remoteIdentityPublic with
  | error remErr =>
    have hres : resRem = .error (.invalidSessionStructure .missingRemoteIdentity) := by
      dsimp only [resRem]; rw [hrem]
    rw [hres]
    refine Reaches.bupd_left
      (Entails.trans (by sep_frame; exact Entails.rfl)
        (Entails.trans (Carbon.sepConj_mono_left _
          (collapse_3b0_stack_err sp pqBuf pqBs.length localPk.bytes.toList rsTail152 hlk32 hrs152))
          (Carbon.bupd_frame_r _ _))) ?_
    refine Reaches.mono_pre (by dsimp only [deadErr]; sep_frame)
      (tr_step_rem_err_3b0 sp rb0.x8 pqCap remErr deadErr rb0 rb hcode hcst3a0 hsret_al
        e_sp e_29 e_19 e_20 hsimd fun r5fc s_sp s_19 s_20 s_v0 hsimd5fc => ?_)
    dsimp only [deadErr]
    exact Reaches.mono_pre (by sep_frame)
      (tr_cleanup_5fc m sdAfter chs .missingRemoteIdentity pqCap pqBuf pqBs
        reqStack physAvail slotsAvail physNeed slotsNeed rb0 r5fc
        hpl hcode hdrop hrt hm hsret264 hpqLe hpq63 hpqNe hsp_al hsp_bound hstack_req
        s_sp s_19 s_20 s_v0 hsimd5fc)
  | ok optRem =>
    let deadOk : SepProp :=
      StackBelow sp (reqStack - 496) ∗
      ptsToUninit sp 12 ∗
      ptsTo (sp + 0x0c#64) .full [localPk.bytes.toList.getD 6 0#8, 0#8, 0#8, 0#8] ∗
      ptsTo (sp + 0x10#64) .full (localPk.bytes.toList.drop 15 |>.take 8) ∗
      ptsTo (sp + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 pqBs.length) ++ leBytes64 pqBuf) ∗
      VecProtoChainOwn m.Block (sp + 0x28#64) .full chs ∗
      ptsTo (sp + 0x40#64) .full rsTail152 ∗
      ptsTo (sp + 0xd8#64) .full (localPk.bytes.toList.drop 23 |>.take 8) ∗
      ptsTo (sp + 0xe0#64) .full (localPk.bytes.toList.drop 31 |>.take 1) ∗
      ptsToUninit (sp + 0xe1#64) 111 ∗
      ptsToUninit (sp + 0x188#64) 8 ∗
      TrFromSavedStack sp rb0 ∗
      ptsToUninit rb0.x8 264 ∗
      (if pqCap = 0 then emp
       else ptsTo pqBuf .full pqBs ∗
         ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
         m.Block pqBuf pqCap) ∗
      SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
      m.Heap physAvail slotsAvail
    refine Reaches.mono_pre (by dsimp only [deadOk]; sep_frame)
      (tr_step_ok_3b0_to_3f0 sp optRem deadOk rb0 rb hcode e_sp e_29 hsimd
        fun r3f0 s_sp s_29 s_19 s_20 s_21 s_22 s_23 s_24 s_25 s_26 s_27 s_28 hsimd3f0 => ?_)
    dsimp only [deadOk]
    cases optRem with
    | none =>
      have hres : resRem = .error (.invalidSessionStructure .missingRemoteIdentity) := by
        dsimp only [resRem]; rw [hrem]
      rw [hres]
      refine Reaches.bupd_left
        (Entails.trans (by sep_frame; exact Entails.rfl)
          (Entails.trans (Carbon.sepConj_mono_left _
            (collapse_3b0_stack_err sp pqBuf pqBs.length localPk.bytes.toList rsTail152 hlk32 hrs152))
            (Carbon.bupd_frame_r _ _))) ?_
      refine Reaches.mono_pre (by dsimp only [deadErr]; sep_frame)
        (tr_step_rem_none_3f0 sp rb0.x8 pqCap deadErr rb0 r3f0 hcode hcst3a0 hsret_al
          s_sp s_29 (s_19.trans e_19) (s_20.trans e_20) (s_22.trans e_22) (s_23.trans e_23) hsimd3f0
          fun r5fc c_sp c_19 c_20 c_v0 hsimd5fc => ?_)
      dsimp only [deadErr]
      exact Reaches.mono_pre (by sep_frame)
        (tr_cleanup_5fc m sdAfter chs .missingRemoteIdentity pqCap pqBuf pqBs
          reqStack physAvail slotsAvail physNeed slotsNeed rb0 r5fc
          hpl hcode hdrop hrt hm hsret264 hpqLe hpq63 hpqNe hsp_al hsp_bound hstack_req
          c_sp c_19 c_20 c_v0 hsimd5fc)
    | some remoteIk =>
      have hres : resRem = .ok ⟨rs, pqBs, ⟨localPk⟩, remoteIk⟩ := by
        dsimp only [resRem]; rw [hrem]
      rw [hres]
      have hrcs : ProtoReceiverChainsWf chs := by
        apply hrcs_cond; rw [hrem]; exact ⟨_, rfl⟩
      exact Reaches.mono_pre (by sep_frame)
        (tr_remote_some_3f0 m sdAfter chs optSc scBytes104 rkBytes pad4 pqBs
          prev selfSession pqCap pqBuf localPk remoteIk
          reqStack physAvail slotsAvail physNeed slotsNeed rb0 r3f0
          hpl hcode hdrop hsret_al hsret264 hrcs hsc104 hpack_sc hrk32 hpad4
          hpqLe hpq63 hpqNe hpqBnd hsp_al hsp_bound (by omega)
          s_sp s_29 (s_19.trans e_19) (s_20.trans e_20) (s_21.trans e_21)
          (s_23.trans e_23) (s_24.trans e_24) (s_25.trans e_25) (s_26.trans e_26)
          (s_27.trans e_27) (s_28.trans e_28) hsimd3f0)


end LibsignalBinary.Proofs.Protocol.TripleRatchet11c1
