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
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet7 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.Protocol.TripleRatchet5

/-!
# `OutgoingTripleRatchet::from_session_state` Local-IK `Ok` Spill & Remote-IK Dispatch (`Protocol.TripleRatchet8a`, `P118`)

Proves `otr_post_take_local_ok` (`+0x224 .. +0x2d8`, spilling `localPk` to the stack and
dispatching `SessionState::remote_identity_key` across all 3 outcomes) for `P118`
(`OutgoingTripleRatchet::from_session_state`, `0x263f50`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet8a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp
  SepPersistent Entails Reaches regsOwn emp ptsTo ptsToU8 ptsToUninit
  ptsToUninit_add ptsTo_append sepExists_intro emp_sepConj)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (PublicKey IdentityKey SenderChain OutgoingTripleRatchet
  SignalProtocolError)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own ProtoSessionData
  SessionStructureOwn PublicKeyAt OutgoingTripleRatchetResultOwn)
open LibsignalBinary.Proofs.Protocol.CoreCurve (CurvePubKeyResultOwn)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp
  reaches_forget_ptsTo reaches_merge_uninit ptsToU64_pair_eq
  SimdCsEq simdCsEq_v8_15 simdCsEq_step)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (list_len32_expand
  zext64_trunc8 le64_w64 w64_off8)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (otrFromSessionStateAtom)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (protoRemoteIkDecode
  RemoteIkExactResultOwn sessionStateRemoteIkExactSpec
  sessionStateRemoteIkExactSpec_frameX16 sessionStateRemoteIkExactSpec_frameX30
  OtrSavedStack reaches_forget_ptsTo_merge otr_err_dealloc_50c)
open LibsignalBinary.Proofs.Protocol.TripleRatchet5 (le32_zext8 le32_zext16_w16
  le64_zext8 le64_zext16_w16 le64_zext32_w32
  otr_remote_none_2d8 OtrSpillStack)
open LibsignalBinary.Proofs.Protocol.TripleRatchet7 (sessionStateRemoteIkSym otr_remote_some_2d8
  collapse_spill_stack)
open LibsignalBinary.Generated.Protocol (cst16_off120Atom cst16_off120AtomId)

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

/-! ## 1. Pure Length Extraction & Framed `+0x224 .. +0x294` Spill Helper -/

theorem rustVecU8Own_len_lt {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} :
    RustVecU8Own block p dq bs ⊢ ⌜bs.length < 2 ^ 63⌝ ∗ RustVecU8Own block p dq bs := by
  dsimp only [RustVecU8Own]
  apply Carbon.sepExists_elim; intro cap
  apply Carbon.sepExists_elim; intro bufPtr
  apply Carbon.pure_sepConj_elim_left; intro ⟨h1, hle, h63, h4, h5⟩
  rw [pure_eq_emp (by omega : bs.length < 2 ^ 63), emp_sepConj]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  rw [pure_eq_emp ⟨h1, hle, h63, h4, h5⟩, emp_sepConj]; exact Entails.rfl

theorem session_remote_len_lt {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {dq : Dfrac} {sd : ProtoSessionData} :
    SessionStructureOwn block p dq sd ⊢
      ⌜sd.remoteIdentityPublic.length < 2 ^ 63⌝ ∗ SessionStructureOwn block p dq sd := by
  dsimp only [SessionStructureOwn]
  sep_rw [rustVecU8Own_len_lt (p := p + 0x18#64) (bs := sd.remoteIdentityPublic)]
  sep_frame

private def DeadLocal224 (rest : SepProp) : SepProp := rest

set_option maxHeartbeats 240000 in
private theorem step_224_to_294 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb0 rTryOk : MachineRegs) (reqStack : Nat)
    (lk0 lk1 lk2 lk3 lk4 lk5 lk6 lk7 lk8 lk9 lk10 lk11 lk12 lk13 lk14 lk15
      lk16 lk17 lk18 lk19 lk20 lk21 lk22 lk23 lk24 lk25 lk26 lk27 lk28 lk29 lk30 lk31 : BitVec 8)
    (pad7_try : List (BitVec 8)) (dead : SepProp) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl)
    (hpad7 : pad7_try.length = 7)
    (hsp_al : rb0.sp.toNat % 16 = 0) (_hsp_bound : 384 ≤ rb0.sp.toNat)
    (t_sp : rTryOk.sp = rb0.sp - 384#64) (t_29 : rTryOk.x29 = rb0.sp - 384#64 + 0x120#64)
    (t_19 : rTryOk.x19 = rb0.x8) (t_20 : rTryOk.x20 = rb0.x0)
    (hk : ∀ r294 : MachineRegs,
      r294.sp = rb0.sp - 384#64 → r294.x29 = rb0.sp - 384#64 + 0x120#64 →
      r294.x19 = rb0.x8 → r294.x20 = rb0.x0 →
      r294.x0 = rb0.x0 → r294.x8 = rb0.sp - 384#64 + 0xe8#64 →
      r294.x21 = rTryOk.x21 → r294.x22 = rTryOk.x22 →
      r294.x23 = rTryOk.x23 → r294.x24 = rTryOk.x24 →
      r294.x25 = rTryOk.x25 → r294.x26 = rTryOk.x26 →
      r294.x27 = rTryOk.x27 → r294.x28 = rTryOk.x28 →
      r294.simd = rTryOk.simd →
      Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x294#64)
        (ctx ∗ regsOwn r294 ∗ StackBelow (rb0.sp - 384#64) (reqStack - 384) ∗
          ptsToUninit (rb0.sp - 384#64) 8 ∗
          ptsTo (rb0.sp - 384#64 + 0x08#64) .full [lk9, lk10, lk11, lk12, 0#8, 0#8, 0#8, 0#8] ∗
          ptsTo (rb0.sp - 384#64 + 0x10#64) .full [lk13, lk14, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
          ptsTo (rb0.sp - 384#64 + 0x18#64) .full [lk7, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
          ptsTo (rb0.sp - 384#64 + 0x20#64) .full [lk0, lk1, lk2, lk3, 0#8, 0#8, 0#8, 0#8] ∗
          ptsTo (rb0.sp - 384#64 + 0x28#64) .full [lk4, lk5, 0#8, 0#8] ∗
          ptsToUninit (rb0.sp - 384#64 + 0x2c#64) 4 ∗
          ptsTo (rb0.sp - 384#64 + 0x30#64) .full [lk6, 0#8, 0#8, 0#8] ∗
          ptsToUninit (rb0.sp - 384#64 + 0x34#64) 4 ∗
          ptsTo (rb0.sp - 384#64 + 0x38#64) .full [lk8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
          ptsTo (rb0.sp - 384#64 + 0x40#64) .full [lk15, lk16, lk17, lk18, lk19, lk20, lk21, lk22] ∗
          ptsTo (rb0.sp - 384#64 + 0xa0#64) .full [lk23, lk24, lk25, lk26, lk27, lk28, lk29, lk30] ∗
          ptsTo (rb0.sp - 384#64 + 0xa8#64) .full [lk31] ∗
          ptsToUninit (rb0.sp - 384#64 + 0xa9#64) 7 ∗
          ptsToUninit (rb0.sp - 384#64 + 0xb0#64) 40 ∗
          ptsToUninit (rb0.sp - 384#64 + 0xe8#64) 56 ∗
          dead)
        post) :
    Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x224#64)
      (ctx ∗ regsOwn rTryOk ∗ StackBelow (rb0.sp - 384#64) (reqStack - 384) ∗
        ptsToUninit (rb0.sp - 384#64) 72 ∗
        ptsToUninit (rb0.sp - 384#64 + 0xa0#64) 56 ∗
        ptsTo (rb0.sp - 384#64 + 0xe8#64) .full
          [0#8, lk0, lk1, lk2, lk3, lk4, lk5, lk6, lk7, lk8, lk9, lk10, lk11, lk12, lk13, lk14, lk15,
           lk16, lk17, lk18, lk19, lk20, lk21, lk22, lk23, lk24, lk25, lk26, lk27, lk28, lk29, lk30, lk31] ∗
        ptsTo (rb0.sp - 384#64 + 0x109#64) .full pad7_try ∗
        ptsToUninit (rb0.sp - 384#64 + 0x110#64) 16 ∗
        dead)
      post := by
  have hrTryOk : rTryOk =
      { rTryOk with
        sp := rb0.sp - 384#64, x29 := rb0.sp - 384#64 + 0x120#64
        x19 := rb0.x8, x20 := rb0.x0 } := by
    cases rTryOk; dsimp only at t_sp t_29 t_19 t_20 ⊢; rw [t_sp, t_29, t_19, t_20]
  rw [hrTryOk]
  sym_steps to 0x294
  rw [show rb0.sp - 384#64 + 0x120#64 - 0x38#64 = rb0.sp - 384#64 + 0xe8#64 by bv_omega]
  refine reaches_forget_ptsTo (rb0.sp - 384#64 + 0xe8#64) 33 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (rb0.sp - 384#64 + 0x109#64) 7 (by sep_frame; exact Entails.rfl) hpad7 ?_
  merge_uninit_at (rb0.sp - 384#64 + 0xe8#64) (rb0.sp - 384#64 + 0x109#64) 33 7
  merge_uninit_at (rb0.sp - 384#64 + 0xe8#64) (rb0.sp - 384#64 + 0x110#64) 40 16
  have hsplit_10 : ∀ a b : BitVec 64,
      ptsTo (rb0.sp - 384#64 + 0x10#64) .full (leBytes64 a ++ leBytes64 b) =
      (ptsTo (rb0.sp - 384#64 + 0x10#64) .full (leBytes64 a) ∗
        ptsTo (rb0.sp - 384#64 + 0x18#64) .full (leBytes64 b)) := fun a b => by
    have hp := ptsTo_append (addr := rb0.sp - 384#64 + 0x10#64) (dq := .full)
      (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)
    rwa [show (leBytes64 a).length = 8 from rfl,
      show (rb0.sp - 384#64 + 0x10#64) + BitVec.ofNat 64 8 = rb0.sp - 384#64 + 0x18#64 by bv_omega] at hp
  have hsplit_38 : ∀ a b : BitVec 64,
      ptsTo (rb0.sp - 384#64 + 0x38#64) .full (leBytes64 a ++ leBytes64 b) =
      (ptsTo (rb0.sp - 384#64 + 0x38#64) .full (leBytes64 a) ∗
        ptsTo (rb0.sp - 384#64 + 0x40#64) .full (leBytes64 b)) := fun a b => by
    have hp := ptsTo_append (addr := rb0.sp - 384#64 + 0x38#64) (dq := .full)
      (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)
    rwa [show (leBytes64 a).length = 8 from rfl,
      show (rb0.sp - 384#64 + 0x38#64) + BitVec.ofNat 64 8 = rb0.sp - 384#64 + 0x40#64 by bv_omega] at hp
  simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]
  rw [hsplit_10, hsplit_38, ptsToUninit_add (addr := rb0.sp - 384#64 + 0xa9#64) (m := 7) (n := 40) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hle32_8 : ∀ b : BitVec 8, leBytes32 (BitVec.zeroExtend 32 b) = [b, 0#8, 0#8, 0#8] := fun b => by
    rw [← le32_zext8 b]; exact congrArg leBytes32 (by bv_omega)
  have hle32_16 : ∀ b0 b1 : BitVec 8,
      leBytes32 (BitVec.zeroExtend 32 (word16OfBytesLE [b0, b1] 0)) = [b0, b1, 0#8, 0#8] := fun b0 b1 => by
    rw [← le32_zext16_w16 b0 b1 []]; exact congrArg leBytes32 (by bv_omega)
  dsimp only [Carbon.Pure.readSlice, List.drop, List.take, List.getD,
    List.getElem?_cons_zero, Option.getD_some]
  simp only [zext64_trunc8, hle32_8, hle32_16,
    le64_zext8, le64_zext16_w16, le64_zext32_w32, le64_w64, w64_off8]
  sym_bind_regs r294
  exact Reaches.mono_pre (by sep_frame)
    (hk r294 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by cases rTryOk.simd; rfl))

/-! ## 2. Local-IK `Ok` Dispatch (`otr_post_take_local_ok`) -/

set_option maxHeartbeats 240000 in
private theorem step_ok_298_to_2d8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (sp : BitVec 64) (optRem : Option IdentityKey) (dead : SepProp)
    (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl)
    (e_sp : rb.sp = sp) (e_29 : rb.x29 = sp + 0x120#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r2d8 : MachineRegs,
      r2d8.sp = sp → r2d8.x29 = sp + 0x120#64 →
      r2d8.x19 = rb.x19 → r2d8.x20 = rb.x20 →
      r2d8.x21 = rb.x21 → r2d8.x22 = rb.x22 → r2d8.x23 = rb.x23 → r2d8.x24 = rb.x24 →
      r2d8.x25 = rb.x25 → r2d8.x26 = rb.x26 → r2d8.x27 = rb.x27 → r2d8.x28 = rb.x28 →
      SimdCsEq rb0 r2d8 →
      Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x2d8#64)
        (ctx ∗ regsOwn r2d8 ∗ RemoteIkExactResultOwn pl (sp + 0xe8#64) .full (.ok optRem) ∗ dead)
        post) :
    Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x298#64)
      (ctx ∗ regsOwn rb ∗ RemoteIkExactResultOwn pl (sp + 0xe8#64) .full (.ok optRem) ∗ dead)
      post := by
  have hr : rb = { rb with sp := sp, x29 := sp + 0x120#64 } := by
    cases rb; dsimp only at e_sp e_29 ⊢; rw [e_sp, e_29]
  rw [hr]
  cases optRem with
  | none =>
    dsimp only [RemoteIkExactResultOwn, ptsToU8]
    sym_open_inv as ⟨pad54, hb56, hpad54⟩
    sym_steps to 0x2a0
    sym_branch hne
    sym_bind_regs r2d8
    refine Reaches.mono_pre ?_
      (hk r2d8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))
    dsimp only [RemoteIkExactResultOwn, ptsToU8]
    refine Entails.trans ?_
      (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_left _
        (sepExists_intro _ pad54))))
    rw [pure_eq_emp ⟨hb56, hpad54⟩, emp_sepConj]
    sep_frame
  | some _ =>
    dsimp only [RemoteIkExactResultOwn, ptsToU8]
    sym_open_inv as ⟨pad22, hb56, hpad22⟩
    sym_steps to 0x2a0
    sym_branch hne
    sym_bind_regs r2d8
    refine Reaches.mono_pre ?_
      (hk r2d8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))
    dsimp only [RemoteIkExactResultOwn, ptsToU8]
    refine Entails.trans ?_
      (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_left _
        (sepExists_intro _ pad22))))
    rw [pure_eq_emp ⟨hb56, hpad22⟩, emp_sepConj]
    sep_frame

set_option maxHeartbeats 240000 in
private theorem step_err_298_to_50c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (sp sretPtr pqBuf : BitVec 64) (pqCap : Nat) (remErr : SignalProtocolError)
    (dead : SepProp) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl)
    (hcst120 : ctx ⊢ ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes)
    (hsp_al : sp.toNat % 16 = 0)
    (e_sp : rb.sp = sp) (e_29 : rb.x29 = sp + 0x120#64) (e_19 : rb.x19 = sretPtr)
    (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r50c : MachineRegs,
      r50c.sp = sp → r50c.x19 = sretPtr →
      r50c.x0 = pqBuf → r50c.x1 = BitVec.ofNat 64 pqCap →
      r50c.simd.v0 = word128OfBytesLE cst16_off120Atom.bytes 0 →
      SimdCsEq rb0 r50c →
      Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x50c#64)
        (ctx ∗ regsOwn r50c ∗ ptsToUninit sp 288 ∗
          ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 40 ∗
          ptsToUninit (sretPtr + 0x38#64) 144 ∗ dead) post) :
    Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x298#64)
      (ctx ∗ regsOwn rb ∗
        ptsToUninit sp 112 ∗
        ptsTo (sp + 0x70#64) .full (leBytes64 pqBuf ++ leBytes64 (BitVec.ofNat 64 pqCap)) ∗
        ptsToUninit (sp + 0x80#64) 104 ∗
        RemoteIkExactResultOwn pl (sp + 0xe8#64) .full (.error remErr) ∗
        ptsToUninit sretPtr 200 ∗ dead) post := by
  have hr : rb = { rb with sp := sp, x29 := sp + 0x120#64, x19 := sretPtr } := by
    cases rb; dsimp only at e_sp e_29 e_19 ⊢; rw [e_sp, e_29, e_19]
  rw [hr]
  dsimp only [RemoteIkExactResultOwn]
  sym_open_inv as ⟨pad7_r, tail32_r, _, hpad7_r, htail32_r⟩
  have hpair_rem := (ptsToU64_pair_eq (sp + 0xf0#64)
    (pl.atomAddr LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id) 27#64)
  rw [show (sp + 0xe8#64) + 8#64 = sp + 0xf0#64 by bv_omega,
      show (sp + 0xe8#64) + 16#64 = sp + 0xf8#64 by bv_omega,
      show (sp + 0xe8#64) + 24#64 = sp + 0x100#64 by bv_omega]
  rw [show (sp + 0xf0#64) + 8#64 = sp + 0xf8#64 by bv_omega] at hpair_rem
  sep_rw [Entails.of_eq hpair_rem]
  have hsplit200 : ptsToUninit sretPtr 200 =
      (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 40 ∗
        ptsToUninit (sretPtr + 0x38#64) 144) := by
    rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 184) (by decide),
        ptsToUninit_add (addr := sretPtr + 16#64) (m := 40) (n := 144) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsplit200]
  sym_steps to 0x2ac
  apply Carbon.Reaches.with_ctx_ptsTo_discarded hcst120
  sym_step
  apply Carbon.Reaches.drop_discarded_after_regs
  sym_steps to 0x50c
  forget_ptsTo_merge (sretPtr + 0x10#64) (sretPtr + 0x20#64) 16 24
  refine reaches_forget_ptsTo (sp + 0xe8#64) 1
    (by (try dsimp only [ptsToU8]); sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (sp + 0xe8#64 + 1#64) 7
    (by sep_frame; exact Entails.rfl) hpad7_r ?_
  refine reaches_forget_ptsTo (sp + 0xf0#64) 16
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (sp + 0x100#64) 32
    (by sep_frame; exact Entails.rfl) htail32_r ?_
  merge_uninit_at (sp + 0xe8#64) (sp + 0xe8#64 + 1#64) 1 7
  merge_uninit_at (sp + 0xe8#64) (sp + 0xf0#64) 8 16
  merge_uninit_at (sp + 0xe8#64) (sp + 0x100#64) 24 32
  merge_uninit_at (sp + 0x80#64) (sp + 0xe8#64) 104 56
  forget_ptsTo_merge (sp + 0x70#64) (sp + 0x80#64) 16 160
  refine reaches_merge_uninit sp 112 176 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs r50c
  exact Reaches.mono_pre (by sep_frame)
    (hk r50c rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

set_option maxHeartbeats 240000 in
theorem otr_post_take_local_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sdAfter : ProtoSessionData)
    (srPk localPk : PublicKey) (skBytes ckBytes : List (BitVec 8)) (ckIdx ver : BitVec 32)
    (pad9f : BitVec 8) (pqCap : Nat) (pqBuf : BitVec 64) (pqBs : List (BitVec 8))
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat)
    (rb0 rTryOk : MachineRegs)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcst120 : ctx ⊢ ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIk : ∀ sretPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkExactSpec pl m.Block sretPtr rb0.x0 .full sdAfter 176))
    (hsret_al : rb0.x8.toNat % 8 = 0) (hsret200 : rb0.x8.toNat + 200 ≤ 2 ^ 64)
    (hsd344 : rb0.x0.toNat + 344 ≤ 2 ^ 64)
    (hsk32 : skBytes.length = 32) (hck32 : ckBytes.length = 32)
    (hpqLe : pqBs.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63)
    (hpqNe : pqBuf ≠ 0#64) (hpqBnd : pqBuf.toNat + pqCap ≤ 2 ^ 64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 384 ≤ rb0.sp.toNat)
    (hstack_req : 384 + max 176 m.freeStackNeed ≤ reqStack)
    (t_sp : rTryOk.sp = rb0.sp - 384#64) (t_29 : rTryOk.x29 = rb0.sp - 384#64 + 0x120#64)
    (t_19 : rTryOk.x19 = rb0.x8) (t_20 : rTryOk.x20 = rb0.x0)
    (t_21 : rTryOk.x21 = BitVec.zeroExtend 64 (skBytes.getD 31 0#8))
    (t_22 : rTryOk.x22 = BitVec.zeroExtend 64 (skBytes.getD 0 0#8))
    (t_23 : rTryOk.x23 = word64OfBytesLE (srPk.bytes.toList.drop 15) 0)
    (t_24 : rTryOk.x24 = word64OfBytesLE (srPk.bytes.toList.drop 7) 0)
    (t_25 : rTryOk.x25 = word64OfBytesLE (ckBytes.drop 7) 0)
    (t_26 : rTryOk.x26 = word64OfBytesLE (skBytes.drop 7) 0)
    (t_27 : rTryOk.x27 = word64OfBytesLE (skBytes.drop 15) 0)
    (t_28 : rTryOk.x28 = word64OfBytesLE (skBytes.drop 23) 0)
    (hsimd_try : SimdCsEq rb0 rTryOk) :
    let sc : SenderChain :=
      ⟨⟨srPk, ⟨⟨clampScalarBytes skBytes, by simp [clampScalarBytes, hsk32]⟩⟩⟩,
       ⟨bytesToKey32 ckBytes, ckIdx⟩⟩
    let resRem : Except SignalProtocolError (OutgoingTripleRatchet (List (BitVec 8))) :=
      match protoRemoteIkDecode sdAfter.remoteIdentityPublic with
      | .error _ => .error (.invalidSessionStructure .missingRemoteIdentity)
      | .ok none => .error (.invalidSessionStructure .missingRemoteIdentity)
      | .ok (some remoteIk) =>
        .ok ⟨sc.ratchetKey, sc.chainKey, sdAfter.previousCounter, pqBs,
          BitVec.ofNat 8 ver.toNat, ⟨localPk⟩, remoteIk⟩
    Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x224#64)
      (ctx ∗ regsOwn rTryOk ∗ StackBelow (rb0.sp - 384#64) (reqStack - 384) ∗
        ptsToUninit (rb0.sp - 384#64) 72 ∗
        ptsTo (rb0.sp - 384#64 + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 pqBs.length)) ∗
        ptsTo (rb0.sp - 384#64 + 0x50#64) .full (ckBytes.drop 4 |>.take 8) ∗
        ptsToUninit (rb0.sp - 384#64 + 0x58#64) 4 ∗
        ptsTo (rb0.sp - 384#64 + 0x5c#64) .full (ckBytes.take 4) ∗
        ptsTo (rb0.sp - 384#64 + 0x60#64) .full [BitVec.ofNat 8 ver.toNat, 0#8, 0#8, 0#8] ∗
        ptsTo (rb0.sp - 384#64 + 0x64#64) .full (leBytes32 ckIdx) ∗
        ptsTo (rb0.sp - 384#64 + 0x68#64) .full (ckBytes.drop 15 |>.take 8) ∗
        ptsTo (rb0.sp - 384#64 + 0x70#64) .full (leBytes64 pqBuf ++ leBytes64 (BitVec.ofNat 64 pqCap)) ∗
        ptsTo (rb0.sp - 384#64 + 0x80#64) .full (skBytes.drop 1 |>.take 4) ∗
        ptsTo (rb0.sp - 384#64 + 0x84#64) .full (skBytes.drop 5 |>.take 2) ∗
        ptsToUninit (rb0.sp - 384#64 + 0x86#64) 2 ∗
        ptsTo (rb0.sp - 384#64 + 0x88#64) .full (srPk.bytes.toList.drop 23 |>.take 8) ∗
        ptsTo (rb0.sp - 384#64 + 0x90#64) .full (srPk.bytes.toList.drop 31 |>.take 1) ∗
        ptsToUninit (rb0.sp - 384#64 + 0x91#64) 7 ∗
        ptsTo (rb0.sp - 384#64 + 0x98#64) .full ((srPk.bytes.toList.take 7) ++ [pad9f]) ∗
        ptsToUninit (rb0.sp - 384#64 + 0xa0#64) 56 ∗
        ptsTo (rb0.sp - 384#64 + 0xd8#64) .full (ckBytes.drop 23 |>.take 8) ∗
        ptsTo (rb0.sp - 384#64 + 0xe0#64) .full (ckBytes.drop 31 |>.take 1) ∗
        ptsToUninit (rb0.sp - 384#64 + 0xe1#64) 7 ∗
        CurvePubKeyResultOwn (rb0.sp - 384#64 + 0xe8#64) .full (.ok localPk) ∗
        ptsToUninit (rb0.sp - 384#64 + 0x110#64) 16 ∗
        OtrSavedStack (rb0.sp - 384#64) rb0 ∗
        ptsToUninit rb0.x8 200 ∗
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
          OutgoingTripleRatchetResultOwn m.Block rb0.x8 .full resRem ∗
          SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
          m.Heap pa sa)) := by
  intro sc resRem
  have _ := hsd344
  sep_rw [session_remote_len_lt (block := m.Block) (p := rb0.x0) (sd := sdAfter)]
  have hv294 := hpl.no_veneers otrFromSessionStateAtom.id 0x294
  have hsr32 : srPk.bytes.toList.length = 32 := srPk.bytes.toList_length
  dsimp only [CurvePubKeyResultOwn, PublicKeyAt]
  sym_open_inv as ⟨pad7_try, hrem63, _, hpad7_try, _⟩
  rcases list_len32_expand localPk.bytes.toList_length with
    ⟨lk0, lk1, lk2, lk3, lk4, lk5, lk6, lk7, lk8, lk9, lk10, lk11, lk12, lk13, lk14, lk15,
     lk16, lk17, lk18, lk19, lk20, lk21, lk22, lk23, lk24, lk25, lk26, lk27, lk28, lk29, lk30, lk31, hlk_eq⟩
  rw [hlk_eq]
  have hin33 : (ptsToU8 (rb0.sp - 384#64 + 0xe8#64) .full 0#8 ∗
      ptsTo (rb0.sp - 384#64 + 0xe8#64 + 1#64) .full
        [lk0, lk1, lk2, lk3, lk4, lk5, lk6, lk7, lk8, lk9, lk10, lk11, lk12, lk13, lk14, lk15,
         lk16, lk17, lk18, lk19, lk20, lk21, lk22, lk23, lk24, lk25, lk26, lk27, lk28, lk29, lk30, lk31]) =
      ptsTo (rb0.sp - 384#64 + 0xe8#64) .full
        [0#8, lk0, lk1, lk2, lk3, lk4, lk5, lk6, lk7, lk8, lk9, lk10, lk11, lk12, lk13, lk14, lk15,
         lk16, lk17, lk18, lk19, lk20, lk21, lk22, lk23, lk24, lk25, lk26, lk27, lk28, lk29, lk30, lk31] := by
    dsimp only [ptsToU8]; change _ = ptsTo _ .full ([0#8] ++ _)
    rw [ptsTo_append (by simp)]; rfl
  sep_rw [Entails.of_eq hin33]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  let deadF : SepProp :=
    ptsTo (rb0.sp - 384#64 + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 pqBs.length)) ∗
    ptsTo (rb0.sp - 384#64 + 0x50#64) .full (ckBytes.drop 4 |>.take 8) ∗
    ptsToUninit (rb0.sp - 384#64 + 0x58#64) 4 ∗
    ptsTo (rb0.sp - 384#64 + 0x5c#64) .full (ckBytes.take 4) ∗
    ptsTo (rb0.sp - 384#64 + 0x60#64) .full [BitVec.ofNat 8 ver.toNat, 0#8, 0#8, 0#8] ∗
    ptsTo (rb0.sp - 384#64 + 0x64#64) .full (leBytes32 ckIdx) ∗
    ptsTo (rb0.sp - 384#64 + 0x68#64) .full (ckBytes.drop 15 |>.take 8) ∗
    ptsTo (rb0.sp - 384#64 + 0x70#64) .full (leBytes64 pqBuf ++ leBytes64 (BitVec.ofNat 64 pqCap)) ∗
    ptsTo (rb0.sp - 384#64 + 0x80#64) .full (skBytes.drop 1 |>.take 4) ∗
    ptsTo (rb0.sp - 384#64 + 0x84#64) .full (skBytes.drop 5 |>.take 2) ∗
    ptsToUninit (rb0.sp - 384#64 + 0x86#64) 2 ∗
    ptsTo (rb0.sp - 384#64 + 0x88#64) .full (srPk.bytes.toList.drop 23 |>.take 8) ∗
    ptsTo (rb0.sp - 384#64 + 0x90#64) .full (srPk.bytes.toList.drop 31 |>.take 1) ∗
    ptsToUninit (rb0.sp - 384#64 + 0x91#64) 7 ∗
    ptsTo (rb0.sp - 384#64 + 0x98#64) .full ((srPk.bytes.toList.take 7) ++ [pad9f]) ∗
    ptsTo (rb0.sp - 384#64 + 0xd8#64) .full (ckBytes.drop 23 |>.take 8) ∗
    ptsTo (rb0.sp - 384#64 + 0xe0#64) .full (ckBytes.drop 31 |>.take 1) ∗
    ptsToUninit (rb0.sp - 384#64 + 0xe1#64) 7 ∗
    OtrSavedStack (rb0.sp - 384#64) rb0 ∗
    ptsToUninit rb0.x8 200 ∗
    (if pqCap = 0 then emp
     else ptsTo pqBuf .full pqBs ∗
       ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
       m.Block pqBuf pqCap) ∗
    SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
    m.Heap physAvail slotsAvail
  refine Reaches.mono_pre (by dsimp only [DeadLocal224, deadF]; sep_frame)
    (step_224_to_294 rb0 rTryOk reqStack
      lk0 lk1 lk2 lk3 lk4 lk5 lk6 lk7 lk8 lk9 lk10 lk11 lk12 lk13 lk14 lk15
      lk16 lk17 lk18 lk19 lk20 lk21 lk22 lk23 lk24 lk25 lk26 lk27 lk28 lk29 lk30 lk31
      pad7_try (DeadLocal224 deadF) _ hcode hpad7_try hsp_al hsp_bound t_sp t_29 t_19 t_20
      fun r294 s_sp s_29 s_19 s_20 s_0 s_8 s_21 s_22 s_23 s_24 s_25 s_26 s_27 s_28 s_simd => ?_)
  dsimp only [DeadLocal224, deadF]
  have hsPreRem : SimdCsEq rb0 r294 := by
    dsimp only [SimdCsEq] at hsimd_try ⊢; rw [s_simd]; exact simdCsEq_v8_15 hsimd_try
  have hspill_pack :
      (ptsToUninit (rb0.sp - 384#64) 8 ∗
        ptsTo (rb0.sp - 384#64 + 0x08#64) .full [lk9, lk10, lk11, lk12, 0#8, 0#8, 0#8, 0#8] ∗
        ptsTo (rb0.sp - 384#64 + 0x10#64) .full [lk13, lk14, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
        ptsTo (rb0.sp - 384#64 + 0x18#64) .full [lk7, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
        ptsTo (rb0.sp - 384#64 + 0x20#64) .full [lk0, lk1, lk2, lk3, 0#8, 0#8, 0#8, 0#8] ∗
        ptsTo (rb0.sp - 384#64 + 0x28#64) .full [lk4, lk5, 0#8, 0#8] ∗
        ptsToUninit (rb0.sp - 384#64 + 0x2c#64) 4 ∗
        ptsTo (rb0.sp - 384#64 + 0x30#64) .full [lk6, 0#8, 0#8, 0#8] ∗
        ptsToUninit (rb0.sp - 384#64 + 0x34#64) 4 ∗
        ptsTo (rb0.sp - 384#64 + 0x38#64) .full [lk8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
        ptsTo (rb0.sp - 384#64 + 0x40#64) .full [lk15, lk16, lk17, lk18, lk19, lk20, lk21, lk22] ∗
        ptsTo (rb0.sp - 384#64 + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 pqBs.length)) ∗
        ptsTo (rb0.sp - 384#64 + 0x50#64) .full (ckBytes.drop 4 |>.take 8) ∗
        ptsToUninit (rb0.sp - 384#64 + 0x58#64) 4 ∗
        ptsTo (rb0.sp - 384#64 + 0x5c#64) .full (ckBytes.take 4) ∗
        ptsTo (rb0.sp - 384#64 + 0x60#64) .full [BitVec.ofNat 8 ver.toNat, 0#8, 0#8, 0#8] ∗
        ptsTo (rb0.sp - 384#64 + 0x64#64) .full (leBytes32 ckIdx) ∗
        ptsTo (rb0.sp - 384#64 + 0x68#64) .full (ckBytes.drop 15 |>.take 8) ∗
        ptsTo (rb0.sp - 384#64 + 0x70#64) .full (leBytes64 pqBuf ++ leBytes64 (BitVec.ofNat 64 pqCap)) ∗
        ptsTo (rb0.sp - 384#64 + 0x80#64) .full (skBytes.drop 1 |>.take 4) ∗
        ptsTo (rb0.sp - 384#64 + 0x84#64) .full (skBytes.drop 5 |>.take 2) ∗
        ptsToUninit (rb0.sp - 384#64 + 0x86#64) 2 ∗
        ptsTo (rb0.sp - 384#64 + 0x88#64) .full (srPk.bytes.toList.drop 23 |>.take 8) ∗
        ptsTo (rb0.sp - 384#64 + 0x90#64) .full (srPk.bytes.toList.drop 31 |>.take 1) ∗
        ptsToUninit (rb0.sp - 384#64 + 0x91#64) 7 ∗
        ptsTo (rb0.sp - 384#64 + 0x98#64) .full ((srPk.bytes.toList.take 7) ++ [pad9f]) ∗
        ptsTo (rb0.sp - 384#64 + 0xa0#64) .full [lk23, lk24, lk25, lk26, lk27, lk28, lk29, lk30] ∗
        ptsTo (rb0.sp - 384#64 + 0xa8#64) .full [lk31] ∗
        ptsToUninit (rb0.sp - 384#64 + 0xa9#64) 7 ∗
        ptsToUninit (rb0.sp - 384#64 + 0xb0#64) 40 ∗
        ptsTo (rb0.sp - 384#64 + 0xd8#64) .full (ckBytes.drop 23 |>.take 8) ∗
        ptsTo (rb0.sp - 384#64 + 0xe0#64) .full (ckBytes.drop 31 |>.take 1) ∗
        ptsToUninit (rb0.sp - 384#64 + 0xe1#64) 7) ⊢
      OtrSpillStack (rb0.sp - 384#64) srPk.bytes.toList skBytes localPk.bytes.toList ckBytes
        pqBuf pqBs.length pqCap ckIdx (BitVec.ofNat 8 ver.toNat) pad9f := by
    rw [hlk_eq, ptsToUninit_add (addr := rb0.sp - 384#64 + 0xb0#64) (m := 16) (n := 24) (by decide)]
    dsimp only [OtrSpillStack, List.drop, List.take, List.cons_append, List.nil_append]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_frame
  sep_rw [hspill_pack]
  have hsret56_al : (rb0.sp - 384#64 + 0xe8#64).toNat % 8 = 0 := by bv_omega
  have hsret56_bnd : (rb0.sp - 384#64 + 0xe8#64).toNat + 56 ≤ 2 ^ 64 := by bv_omega
  have hr294 : r294 =
      { r294 with
        sp := rb0.sp - 384#64, x29 := rb0.sp - 384#64 + 0x120#64
        x19 := rb0.x8, x20 := rb0.x0, x0 := rb0.x0, x8 := rb0.sp - 384#64 + 0xe8#64 } := by
    cases r294; dsimp only at s_sp s_29 s_19 s_20 s_0 s_8 ⊢
    rw [s_sp, s_29, s_19, s_20, s_0, s_8]
  rw [hr294]
  sym_call (hRemoteIk (rb0.sp - 384#64 + 0xe8#64))
  have hsimd_rem := simdCsEq_step hsPreRem ‹CalleeSavedPreserved _ _›
  have hrem_fold :
      (if sdAfter.remoteIdentityPublic.isEmpty then .ok none
       else (DefsSpecsHkdf.decodeIdentityKey sdAfter.remoteIdentityPublic).map some) =
      protoRemoteIkDecode sdAfter.remoteIdentityPublic := rfl
  rw [hrem_fold]
  dsimp only [resRem]
  cases hrem : protoRemoteIkDecode sdAfter.remoteIdentityPublic with
  | error remErr =>
    refine Reaches.bupd_left
      (Entails.trans (by sep_frame; exact Entails.rfl)
        (Entails.trans (Carbon.sepConj_mono_left _ (collapse_spill_stack (rb0.sp - 384#64)
          srPk.bytes.toList skBytes localPk.bytes.toList ckBytes pqBuf pqBs.length pqCap
          ckIdx (BitVec.ofNat 8 ver.toNat) pad9f hsr32 hsk32 localPk.bytes.toList_length hck32))
          (Carbon.bupd_frame_r _ _))) ?_
    sym_bind_regs rRemErr
    let deadErr : SepProp :=
      StackBelow (rb0.sp - 384#64) (reqStack - 384) ∗
      OtrSavedStack (rb0.sp - 384#64) rb0 ∗
      (if pqCap = 0 then emp
       else ptsTo pqBuf .full pqBs ∗
         ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
         m.Block pqBuf pqCap) ∗
      SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
      m.Heap physAvail slotsAvail
    refine Reaches.mono_pre (by dsimp only [deadErr]; sep_frame)
      (step_err_298_to_50c (rb0.sp - 384#64) rb0.x8 pqBuf pqCap remErr deadErr rb0 rRemErr
        hcode hcst120 (by bv_omega) rfl rfl rfl (simdCsEq_v8_15 hsimd_rem)
        fun rEnd e_sp e_19 e_0 e_1 e_v0 hsimdEnd => ?_)
    dsimp only [deadErr]
    exact Reaches.mono_pre (by sep_frame)
      (otr_err_dealloc_50c m sdAfter .missingRemoteIdentity pqCap pqBuf pqBs
        reqStack physAvail slotsAvail physNeed slotsNeed rb0 rEnd
        hpl hcode hrt hm hsret200 hpqLe hpq63 hpqNe hsp_al hsp_bound (by omega)
        e_sp e_19 e_0 e_1 e_v0 hsimdEnd)
  | ok optRem =>
    sym_bind_regs rRemOk
    let deadOk : SepProp :=
      StackBelow (rb0.sp - 384#64) (reqStack - 384) ∗
      OtrSpillStack (rb0.sp - 384#64)
        srPk.bytes.toList skBytes localPk.bytes.toList ckBytes
        pqBuf pqBs.length pqCap ckIdx (BitVec.ofNat 8 ver.toNat) pad9f ∗
      OtrSavedStack (rb0.sp - 384#64) rb0 ∗
      ptsToUninit rb0.x8 200 ∗
      (if pqCap = 0 then emp
       else ptsTo pqBuf .full pqBs ∗
         ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
         m.Block pqBuf pqCap) ∗
      SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
      m.Heap physAvail slotsAvail
    refine Reaches.mono_pre (by dsimp only [deadOk]; sep_frame)
      (step_ok_298_to_2d8 (rb0.sp - 384#64) optRem deadOk rb0 rRemOk hcode
        rfl rfl (simdCsEq_v8_15 hsimd_rem)
        fun r2d8 d_sp d_29 d_19 d_20 d_21 d_22 d_23 d_24 d_25 d_26 d_27 d_28 hsimd2d8 => ?_)
    dsimp only [deadOk]
    cases optRem with
    | none =>
      refine Reaches.bupd_left
        (Entails.trans (by sep_frame; exact Entails.rfl)
          (Entails.trans (Carbon.sepConj_mono_left _ (collapse_spill_stack (rb0.sp - 384#64)
            srPk.bytes.toList skBytes localPk.bytes.toList ckBytes pqBuf pqBs.length pqCap
            ckIdx (BitVec.ofNat 8 ver.toNat) pad9f hsr32 hsk32 localPk.bytes.toList_length hck32))
            (Carbon.bupd_frame_r _ _))) ?_
      exact Reaches.mono_pre (by sep_frame)
        (otr_remote_none_2d8 m sdAfter .missingRemoteIdentity pqCap pqBuf pqBs
          reqStack physAvail slotsAvail physNeed slotsNeed rb0 r2d8
          hpl hcode hcst120 hrt hm hsret_al hsret200 hpqLe hpq63 hpqNe
          hsp_al hsp_bound (by omega)
          d_sp d_29 d_19 hsimd2d8)
    | some remoteIk =>
      exact Reaches.mono_pre (by sep_frame)
        (otr_remote_some_2d8 m sdAfter srPk localPk remoteIk skBytes ckBytes
          ckIdx (BitVec.ofNat 8 ver.toNat) pad9f pqCap pqBuf pqBs
          reqStack physAvail slotsAvail physNeed slotsNeed rb0 r2d8
          hpl hcode hdrop hsret_al hsret200 hsk32 hck32 hpqLe hpq63 hpqNe hpqBnd
          hsp_al hsp_bound (by omega)
          d_sp d_29 d_19 d_20
          (d_21.trans (s_21.trans t_21))
          (d_22.trans (s_22.trans t_22))
          (d_23.trans (s_23.trans t_23))
          (d_24.trans (s_24.trans t_24))
          (d_25.trans (s_25.trans t_25))
          (d_26.trans (s_26.trans t_26))
          (d_27.trans (s_27.trans t_27))
          (d_28.trans (s_28.trans t_28))
          hsimd2d8)

end LibsignalBinary.Proofs.Protocol.TripleRatchet8a
