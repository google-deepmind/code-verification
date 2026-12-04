/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# `SessionState::remote_identity_key` (`Protocol.SessionBuild3`, `P066`)

Proves `0-sorry` `AbiCallOk` contracts for [LibsignalBinary](../../../README.md):
- `session_state_remote_ik_exact_atom_ok` / `session_state_remote_ik_exact_sym_ok`: unconditional
  `56`-byte hardware envelope (`Result<Option<IdentityKey>, InvalidSessionError>`).
- `session_state_remote_ik_atom_ok` / `session_state_remote_ik_sym_ok`: `DefsSpecsHkdf.sessionStateRemoteIkSpec`
  (`rfl`-identical to `Cli.ExtDepsProtocol2.sessionStateRemoteIkSpec`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionBuild3

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches
  CalleeSavedPreserved StackBelow CodeAtomLoaded regsOwn emp ptsTo ptsToU8 ptsToU32
  ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add sepExists_intro sepConj_assoc
  emp_sepConj pure_sepConj_intro_left bupd_intro
)
open Carbon.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (PublicKey IdentityKey SignalProtocolError)
open LibsignalBinary.Proofs.Protocol.Placement (
  maxLogLevelFilterSym ProtocolPlacementCore ProtocolAllocDropCtx ProtocolCoreCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord isSpeCopyTag RustVecU8Own PublicKeyAt IdentityKeyAt ProtoSessionData
  SessionStructureOwn VecProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  decodeIdentityKey RemoteIkResultOwn sessionRemoteIkAtom sessionStateRemoteIkSpec
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (CurvePubKeyResultOwn public_key_try_from_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_mat_uninit reaches_forget_ptsTo reaches_merge_uninit ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (
  sessionStateRemoteIkSym list_len8_expand list_len32_expand trunc8_zero zext64_trunc8
  trunc32_zext64 trunc16_zext64 le16_w16 le32_w32 le64_w64 w64_off8 deser_cases
  vec_slice_borrow drop_glue_spe_copy_le27_atom_ok
)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_310AtomId
)

/-! ## 1. Exact Envelope Spec & `P066` `SessionState::remote_identity_key` (`0x265ae8`, `101i`) -/

/-- Exact `56`-byte hardware envelope of `SessionState::remote_identity_key`
(`Result<Option<IdentityKey>, InvalidSessionError>`). -/
@[expose] def RemoteIkExactResultOwn (pl : LinkPlacement)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except SignalProtocolError (Option IdentityKey)) : SepProp :=
  match res with
  | .ok none =>
    ∃ₛ pad54 : List (BitVec 8), ⌜sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad54.length = 54⌝ ∗
      ptsToU8 sretPtr dq 0#8 ∗ ptsToU8 (sretPtr + 1#64) dq 0#8 ∗ ptsTo (sretPtr + 2#64) dq pad54
  | .ok (some ik) =>
    ∃ₛ pad22 : List (BitVec 8), ⌜sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad22.length = 22⌝ ∗
      ptsToU8 sretPtr dq 0#8 ∗ ptsToU8 (sretPtr + 1#64) dq 1#8 ∗
      IdentityKeyAt (sretPtr + 2#64) dq ik ∗ ptsTo (sretPtr + 0x22#64) dq pad22
  | .error _ =>
    ∃ₛ pad7 tail32 : List (BitVec 8),
      ⌜sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail32.length = 32⌝ ∗
      ptsToU8 sretPtr dq 1#8 ∗ ptsTo (sretPtr + 1#64) dq pad7 ∗
      ptsToU64 (sretPtr + 8#64) dq (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id) ∗
      ptsToU64 (sretPtr + 16#64) dq 27#64 ∗ ptsTo (sretPtr + 24#64) dq tail32

@[expose] def sessionStateRemoteIkExactSpec (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = selfPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 56 ≤ 2 ^ 64 ∧
      sd.remoteIdentityPublic.length < 2 ^ 63⌝ ∗
    ptsToUninit sretPtr 56 ∗ SessionStructureOwn block selfPtr dq sd
  post := fun _ _ =>
    let res : Except SignalProtocolError (Option IdentityKey) :=
      if sd.remoteIdentityPublic.isEmpty then .ok none
      else (decodeIdentityKey sd.remoteIdentityPublic).map some
    RemoteIkExactResultOwn pl sretPtr .full res ∗
    SessionStructureOwn block selfPtr dq sd

@[simp] theorem sessionStateRemoteIkExactSpec_frameX16 (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp) (sretPtr selfPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (sn : Nat) :
    (sessionStateRemoteIkExactSpec pl block sretPtr selfPtr dq sd sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sessionStateRemoteIkExactSpec_frameX30 (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp) (sretPtr selfPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (sn : Nat) :
    (sessionStateRemoteIkExactSpec pl block sretPtr selfPtr dq sd sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem le16_256 :
    Arm64.leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 256#64))) = [0#8, 1#8] := by decide
private theorem le16_zero : Arm64.leBytes16 (BitVec.truncate 16 0#64) = [0#8, 0#8] := by decide

private theorem zext8_and_imm_trunc8 (b : BitVec 8) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b &&& 1095216660735#64))) = b := by
  revert b; decide

private theorem zext8_and255_trunc8 (b : BitVec 8) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b)) &&& 255#64))) = b := by
  revert b; decide

private theorem zext8_and255_trunc8' (b : BitVec 8) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b) &&& 255#32)) = b := by
  revert b; decide

local macro "norm_slice" : tactic => `(tactic|
  (try conv in (ptsTo _ .full (Carbon.Pure.writeSlice _ _ _)) =>
    arg 3
    (conv =>
      arg 3
      dsimp only [Carbon.Pure.readSlice, List.drop, List.take]
      (try simp only [trunc8_zero, trunc32_zext64, trunc16_zext64, zext64_trunc8,
        zext8_and_imm_trunc8, zext8_and255_trunc8, zext8_and255_trunc8', le16_256, le16_zero,
        w64_off8, le16_w16, le32_w32, le64_w64, List.cons_append, List.nil_append]))
    dsimp only [Carbon.Pure.writeSlice, List.length_cons, List.length_nil,
      List.drop, List.take, List.cons_append, List.nil_append]))

private theorem reaches_push_past_ctx_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A ctx R rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ R ∗ A ∗ rest) post) :
    Reaches onExit pc (A ∗ ctx ∗ R ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) hk

private theorem reaches_push3_past_ctx_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C ctx R rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ R ∗ A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ctx ∗ R ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) hk

private theorem reaches_push4_past_ctx_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D ctx R rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ R ∗ A ∗ B ∗ C ∗ D ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ ctx ∗ R ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) hk

private theorem remote_ik_err_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (rb rb1 : MachineRegs) (reqStack : Nat)
    (dq : Dfrac) (sd : ProtoSessionData) (err : SignalProtocolError)
    (tag : Nat) (mid24 : List (BitVec 8)) (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionRemoteIkAtom pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bnd : 144 ≤ rb.sp.toNat) (hstack : 176 ≤ reqStack)
    (hsret56 : rb.x8.toNat + 56 ≤ 2 ^ 64) (hrb1_sp : rb1.sp = rb.sp - 144#64)
    (hrb1_x29 : rb1.x29 = rb.sp - 144#64 + 112#64) (hrb1_x19 : rb1.x19 = rb.x8)
    (hrb1_x9 : rb1.x9 = speTagBaseWord + BitVec.ofNat 64 tag)
    (hx20 : rb1.x20 = rb.x20) (hx21 : rb1.x21 = rb.x21) (hx22 : rb1.x22 = rb.x22)
    (hx23 : rb1.x23 = rb.x23) (hx24 : rb1.x24 = rb.x24) (hx25 : rb1.x25 = rb.x25)
    (hx26 : rb1.x26 = rb.x26) (hx27 : rb1.x27 = rb.x27) (hx28 : rb1.x28 = rb.x28)
    (hd8 : BitVec.truncate 64 rb1.simd.v8 = BitVec.truncate 64 rb.simd.v8)
    (hd9 : BitVec.truncate 64 rb1.simd.v9 = BitVec.truncate 64 rb.simd.v9)
    (hd10 : BitVec.truncate 64 rb1.simd.v10 = BitVec.truncate 64 rb.simd.v10)
    (hd11 : BitVec.truncate 64 rb1.simd.v11 = BitVec.truncate 64 rb.simd.v11)
    (hd12 : BitVec.truncate 64 rb1.simd.v12 = BitVec.truncate 64 rb.simd.v12)
    (hd13 : BitVec.truncate 64 rb1.simd.v13 = BitVec.truncate 64 rb.simd.v13)
    (hd14 : BitVec.truncate 64 rb1.simd.v14 = BitVec.truncate 64 rb.simd.v14)
    (hd15 : BitVec.truncate 64 rb1.simd.v15 = BitVec.truncate 64 rb.simd.v15)
    (htag : tag ≤ 27 ∧ isSpeCopyTag tag = true) (hmid24 : mid24.length = 24) :
    Reaches onExit (pl.atomAddr sessionRemoteIkAtom.id + 0x14c#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb.sp - 144#64) (reqStack - 144) ∗
       ptsToUninit (rb.sp - 144#64) 8 ∗ ptsToUninit (rb.sp - 144#64 + 8#64) 56 ∗
       ptsToUninit (rb.sp - 144#64 + 64#64) 16 ∗ ptsTo (rb.sp - 144#64 + 80#64) .full mid24 ∗
       ptsToUninit (rb.sp - 144#64 + 104#64) 8 ∗
       ptsTo (rb.sp - 144#64 + 112#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
       ptsTo (rb.sp - 144#64 + 128#64) .full (leBytes64 rb.x19) ∗
       ptsToUninit (rb.sp - 144#64 + 136#64) 8 ∗ ptsToUninit rb.x8 56 ∗
       SessionStructureOwn block rb.x0 dq sd)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp reqStack ∗
        (RemoteIkExactResultOwn pl rb.x8 .full (.error err) ∗
         SessionStructureOwn block rb.x0 dq sd)) := by
  have hv168 := hpl.no_veneers sessionRemoteIkAtom.id 0x168
  have hrb1_eta : rb1 = { rb1 with
      sp := rb.sp - 144#64, x29 := rb.sp - 144#64 + 112#64,
      x19 := rb.x8, x9 := speTagBaseWord + BitVec.ofNat 64 tag } := by
    cases rb1; simp_all
  conv in (regsOwn rb1) => rw [hrb1_eta]
  rw [ptsToUninit_add (addr := rb.sp - 144#64 + 8#64) (m := 40) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_merge_uninit (rb.sp - 144#64 + 48#64) 16 16 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hmid_split : ptsTo (rb.sp - 144#64 + 80#64) .full mid24 =
      (ptsTo (rb.sp - 144#64 + 80#64) .full (mid24.take 8) ∗
       ptsTo (rb.sp - 144#64 + 88#64) .full (mid24.drop 8)) := by
    conv_lhs => rw [← List.take_append_drop 8 mid24]
    have h := ptsTo_append (addr := rb.sp - 144#64 + 80#64) (dq := .full)
      (bs1 := mid24.take 8) (bs2 := mid24.drop 8) (by simp [hmid24])
    rwa [show (mid24.take 8).length = 8 by simp [hmid24],
      show (rb.sp - 144#64 + 80#64) + BitVec.ofNat 64 8 = rb.sp - 144#64 + 88#64 by bv_omega] at h
  sep_rw [Entails.of_eq hmid_split]
  refine reaches_forget_ptsTo (rb.sp - 144#64 + 80#64) 8 (by sep_frame; exact Entails.rfl) (by simp [hmid24]) ?_
  refine reaches_merge_uninit (rb.sp - 144#64 + 48#64) 32 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_mat_uninit (rb.sp - 144#64 + 48#64) 40 (by sep_frame; exact Entails.rfl) fun buf40 hbuf40 => ?_
  refine reaches_mat_uninit (rb.sp - 144#64 + 104#64) 8 (by sep_frame; exact Entails.rfl) fun tail8 htail8 => ?_
  rcases list_len32_expand (bs := buf40.take 32) (by simp [hbuf40]) with
    ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
     a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, ha32⟩
  rcases list_len8_expand (bs := buf40.drop 32) (by simp [hbuf40]) with
    ⟨a32, a33, a34, a35, a36, a37, a38, a39, ha8⟩
  have hbuf40_eq : buf40 =
      [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
       a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31,
       a32, a33, a34, a35, a36, a37, a38, a39] := by
    rw [← List.take_append_drop 32 buf40, ha32, ha8]; rfl
  rw [hbuf40_eq]
  sym_steps to 0x158
  sym_bind_regs rbS
  rcases list_len8_expand (bs := leBytes64 rbS.x8) (by simp) with ⟨w0, w1, w2, w3, w4, w5, w6, w7, hw8⟩
  dsimp only [rbS] at hw8
  rcases list_len8_expand (bs := leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) (by simp) with
    ⟨t0, t1, t2, t3, t4, t5, t6, t7, ht8⟩
  sym_chunk_steps (latch := false) to 0x15c
  conv in (ptsTo (rb.sp - 144#64 + 48#64) .full _) =>
    arg 3; simp only [hw8, Carbon.Pure.writeSlice, List.length_cons, List.length_nil,
      List.take, List.drop, List.cons_append, List.nil_append]
  sym_chunk_steps (latch := false) to 0x164
  conv in (ptsTo (rb.sp - 144#64 + 48#64) .full _) =>
    arg 3; simp only [ht8, hw8, Carbon.Pure.writeSlice, List.length_cons, List.length_nil,
      List.take, List.drop, List.cons_append, List.nil_append]
  sym_chunk_steps (latch := false) to 0x168; norm_slice
  rw [show rb.sp - 144#64 + 112#64 - 48#64 = rb.sp - 144#64 + 64#64 by bv_omega]
  have h40_split : ptsTo (rb.sp - 144#64 + 48#64) .full
      [w0, w1, w2, w3, w4, w5, w6, w7, a8, a9, a10, a11, a12, a13, a14, a15,
       t0, t1, t2, t3, t4, t5, t6, t7, w0, w1, w2, w3, w4, w5, w6, w7,
       a8, a9, a10, a11, a12, a13, a14, a39] =
      (ptsTo (rb.sp - 144#64 + 48#64) .full
        [w0, w1, w2, w3, w4, w5, w6, w7, a8, a9, a10, a11, a12, a13, a14, a15] ∗
       ptsToU64 (rb.sp - 144#64 + 64#64) .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
       ptsTo (rb.sp - 144#64 + 72#64) .full
        [w0, w1, w2, w3, w4, w5, w6, w7, a8, a9, a10, a11, a12, a13, a14, a39]) := by
    dsimp only [ptsToU64]; rw [ht8]
    change ptsTo (rb.sp - 144#64 + 48#64) .full
      ([w0, w1, w2, w3, w4, w5, w6, w7, a8, a9, a10, a11, a12, a13, a14, a15] ++
       ([t0, t1, t2, t3, t4, t5, t6, t7] ++
        [w0, w1, w2, w3, w4, w5, w6, w7, a8, a9, a10, a11, a12, a13, a14, a39])) = _
    rw [ptsTo_append (by simp), List.length_cons]
    dsimp only [List.length_cons, List.length_nil]
    rw [show rb.sp - 144#64 + 48#64 + BitVec.ofNat 64 16 = rb.sp - 144#64 + 64#64 by bv_omega,
        ptsTo_append (by simp)]
    dsimp only [List.length_cons, List.length_nil]
    rw [show rb.sp - 144#64 + 64#64 + BitVec.ofNat 64 8 = rb.sp - 144#64 + 72#64 by bv_omega]
  sep_rw [Entails.of_eq h40_split]
  have hpl40_merge :
      (ptsTo (rb.sp - 144#64 + 72#64) .full
        [w0, w1, w2, w3, w4, w5, w6, w7, a8, a9, a10, a11, a12, a13, a14, a39] ∗
       ptsTo (rb.sp - 144#64 + 88#64) .full (mid24.drop 8) ∗
       ptsTo (rb.sp - 144#64 + 104#64) .full tail8) =
      ptsTo (rb.sp - 144#64 + 72#64) .full
        ([w0, w1, w2, w3, w4, w5, w6, w7, a8, a9, a10, a11, a12, a13, a14, a39] ++
         (mid24.drop 8 ++ tail8)) := by
    have hd16 : (mid24.drop 8).length = 16 := by simp [hmid24]
    have h2 : (ptsTo (rb.sp - 144#64 + 88#64) .full (mid24.drop 8) ∗
        ptsTo (rb.sp - 144#64 + 104#64) .full tail8) =
        ptsTo (rb.sp - 144#64 + 88#64) .full (mid24.drop 8 ++ tail8) := by
      have h := (ptsTo_append (addr := rb.sp - 144#64 + 88#64) (dq := .full)
        (bs1 := mid24.drop 8) (bs2 := tail8) (by simp [hd16, htail8])).symm
      rwa [hd16, show (rb.sp - 144#64 + 88#64) + BitVec.ofNat 64 16 = rb.sp - 144#64 + 104#64 by bv_omega] at h
    rw [h2]
    have h1 := (ptsTo_append (addr := rb.sp - 144#64 + 72#64) (dq := .full)
      (bs1 := [w0, w1, w2, w3, w4, w5, w6, w7, a8, a9, a10, a11, a12, a13, a14, a39])
      (bs2 := mid24.drop 8 ++ tail8) (by simp [hd16, htail8])).symm
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using h1
  sep_rw [Entails.of_eq hpl40_merge]
  apply reaches_push3_past_ctx_regs
  obtain ⟨htag_le, htag_copy⟩ := htag
  let pl40 := [w0, w1, w2, w3, w4, w5, w6, w7, a8, a9, a10, a11, a12, a13, a14, a39] ++
    (mid24.drop 8 ++ tail8)
  have hdrop_pre : (rb.sp - 144#64 + 64#64).toNat + 48 ≤ 2 ^ 64 ∧ tag ≤ 27 ∧ isSpeCopyTag tag = true ∧
      pl40.length = 40 :=
    ⟨by bv_omega, htag_le, htag_copy, by simp [pl40, hmid24, htail8]⟩
  sym_call (drop_glue_spe_copy_le27_atom_ok (rb.sp - 144#64 + 64#64) tag pl40 hdrop)
  refine reaches_forget_ptsTo (rb.sp - 144#64 + 48#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit (rb.sp - 144#64 + 8#64) 40 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  rw [ptsToUninit_add (addr := rb.sp - 144#64 + 64#64) (m := 40) (n := 8) (by decide)]
  rw [ptsToUninit_add (addr := rb.x8) (m := 1) (n := 55) (by decide),
      ptsToUninit_add (addr := rb.x8 + 1#64) (m := 7) (n := 48) (by decide),
      ptsToUninit_add (addr := rb.x8 + 1#64 + 7#64) (m := 16) (n := 32) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_mat_uninit (rb.x8 + 1#64) 7 (by sep_frame; exact Entails.rfl) fun outPad7 houtPad7 => ?_
  refine reaches_mat_uninit (rb.x8 + 24#64) 32 (by sep_frame; exact Entails.rfl) fun outTail32 houtTail32 => ?_
  have hcs_ret := ‹CalleeSavedPreserved _ _›
  sym_steps
  stack_frame join (rb.sp - 144#64)
  sym_stack_free
  have fx20 := hcs_ret.x20_eq.trans hx20; have fx21 := hcs_ret.x21_eq.trans hx21
  have fx22 := hcs_ret.x22_eq.trans hx22; have fx23 := hcs_ret.x23_eq.trans hx23
  have fx24 := hcs_ret.x24_eq.trans hx24; have fx25 := hcs_ret.x25_eq.trans hx25
  have fx26 := hcs_ret.x26_eq.trans hx26; have fx27 := hcs_ret.x27_eq.trans hx27
  have fx28 := hcs_ret.x28_eq.trans hx28
  have fd8 : BitVec.truncate 64 _ = BitVec.truncate 64 rb.simd.v8 := hcs_ret.d8_eq.trans hd8
  have fd9 : BitVec.truncate 64 _ = BitVec.truncate 64 rb.simd.v9 := hcs_ret.d9_eq.trans hd9
  have fd10 : BitVec.truncate 64 _ = BitVec.truncate 64 rb.simd.v10 := hcs_ret.d10_eq.trans hd10
  have fd11 : BitVec.truncate 64 _ = BitVec.truncate 64 rb.simd.v11 := hcs_ret.d11_eq.trans hd11
  have fd12 : BitVec.truncate 64 _ = BitVec.truncate 64 rb.simd.v12 := hcs_ret.d12_eq.trans hd12
  have fd13 : BitVec.truncate 64 _ = BitVec.truncate 64 rb.simd.v13 := hcs_ret.d13_eq.trans hd13
  have fd14 : BitVec.truncate 64 _ = BitVec.truncate 64 rb.simd.v14 := hcs_ret.d14_eq.trans hd14
  have fd15 : BitVec.truncate 64 _ = BitVec.truncate 64 rb.simd.v15 := hcs_ret.d15_eq.trans hd15
  sym_ret
  refine Entails.trans ?_ (bupd_intro _)
  dsimp only [RemoteIkExactResultOwn]
  refine Entails.trans ?_ (sepExists_intro (fun p7 => ∃ₛ t32, _) outPad7)
  refine Entails.trans ?_ (sepExists_intro _ outTail32)
  have hid310 : lanon_c518ed943afc4d1f65a73b0e5cb56628_310AtomId =
      lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id := by decide
  rw [hid310]
  have hstp_out : ptsTo (rb.x8 + 8#64) .full
      (leBytes64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id) ++ leBytes64 27#64) =
      (ptsToU64 (rb.x8 + 8#64) .full (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id) ∗
       ptsToU64 (rb.x8 + 16#64) .full 27#64) := by
    dsimp only [ptsToU64]
    have h := ptsTo_append (addr := rb.x8 + 8#64) (dq := .full)
      (bs1 := leBytes64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id))
      (bs2 := leBytes64 27#64) (by simp)
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using h
  have h1b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 := rfl
  have h27w : BitVec.zeroExtend 64 (BitVec.truncate 32 27#64) = 27#64 := rfl
  (try simp only [h1b, h27w, hstp_out])
  rw [pure_eq_emp ⟨by omega, houtPad7, houtTail32⟩, emp_sepConj]
  sep_cancel

set_option maxHeartbeats 400000 in
private theorem remote_ik_ok_some_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (rb rb1 : MachineRegs) (reqStack : Nat)
    (dq : Dfrac) (sd : ProtoSessionData) (pk : PublicKey)
    (hcode : ctx ⊢ CodeAtomLoaded sessionRemoteIkAtom pl)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bnd : 144 ≤ rb.sp.toNat) (hstack176 : 176 ≤ reqStack)
    (hsretAl : rb.x8.toNat % 8 = 0) (hsret56 : rb.x8.toNat + 56 ≤ 2 ^ 64)
    (hrb1_sp : rb1.sp = rb.sp - 144#64)
    (hrb1_x29 : rb1.x29 = rb.sp - 144#64 + 112#64)
    (hrb1_x19 : rb1.x19 = rb.x8)
    (hcs : CalleeSavedPreserved
      { rb with sp := rb.sp - 144#64, x29 := rb.sp - 144#64 + 112#64, x19 := rb.x8 } rb1) :
    Reaches onExit (pl.atomAddr sessionRemoteIkAtom.id + 0x28#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb.sp - 144#64) (reqStack - 144) ∗
       ptsToUninit (rb.sp - 144#64) 8 ∗
       ptsToUninit (rb.sp - 144#64 + 8#64) 56 ∗
       CurvePubKeyResultOwn (rb.sp - 144#64 + 64#64) .full (.ok pk) ∗
       ptsToUninit (rb.sp - 144#64 + 104#64) 8 ∗
       ptsTo (rb.sp - 144#64 + 112#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
       ptsTo (rb.sp - 144#64 + 128#64) .full (leBytes64 rb.x19) ∗
       ptsToUninit (rb.sp - 144#64 + 136#64) 8 ∗
       ptsToUninit rb.x8 56 ∗
       SessionStructureOwn block rb.x0 dq sd)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp reqStack ∗
        (RemoteIkExactResultOwn pl rb.x8 .full (.ok (some ⟨pk⟩)) ∗
         SessionStructureOwn block rb.x0 dq sd)) := by
  have hrb1_eta : rb1 = { rb1 with
      sp := rb.sp - 144#64, x29 := rb.sp - 144#64 + 112#64, x19 := rb.x8 } := by
    cases rb1; subst_vars; rfl
  conv in (regsOwn rb1) => rw [hrb1_eta]
  dsimp only [CurvePubKeyResultOwn, RemoteIkExactResultOwn, IdentityKeyAt, PublicKeyAt]
  sym_open_inv as ⟨pad7, _, hpad7, _⟩
  rcases list_len32_expand pk.bytes.toList_length with
    ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
     p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, hpk_eq⟩
  rw [hpk_eq,
      ptsToUninit_add (addr := rb.x8) (m := 2) (n := 54) (by decide),
      ptsToUninit_add (addr := rb.x8 + 2#64) (m := 7) (n := 47) (by decide),
      ptsToUninit_add (addr := rb.x8 + 2#64 + 7#64) (m := 8) (n := 39) (by decide),
      ptsToUninit_add (addr := rb.x8 + 2#64 + 7#64 + 8#64) (m := 8) (n := 31) (by decide),
      ptsToUninit_add (addr := rb.x8 + 2#64 + 7#64 + 8#64 + 8#64) (m := 8) (n := 23) (by decide),
      ptsToUninit_add (addr := rb.x8 + 2#64 + 7#64 + 8#64 + 8#64 + 8#64) (m := 1) (n := 22) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hin33 : (ptsToU8 (rb.sp - 144#64 + 64#64) .full 0#8 ∗
      ptsTo (rb.sp - 144#64 + 64#64 + 1#64) .full
        [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
         p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31]) =
      ptsTo (rb.sp - 144#64 + 64#64) .full
        [0#8, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
         p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31] := by
    dsimp only [ptsToU8]; change _ = ptsTo _ .full ([0#8] ++ _)
    rw [ptsTo_append (by simp)]; rfl
  sep_rw [Entails.of_eq hin33]
  rw [ptsToUninit_add (addr := rb.sp - 144#64 + 8#64) (m := 8) (n := 48) (by decide),
      ptsToUninit_add (addr := rb.sp - 144#64 + 8#64 + 8#64) (m := 8) (n := 40) (by decide),
      ptsToUninit_add (addr := rb.sp - 144#64 + 8#64 + 8#64 + 8#64) (m := 1) (n := 39) (by decide),
      ptsToUninit_add (addr := rb.sp - 144#64 + 8#64 + 8#64 + 8#64 + 1#64) (m := 7) (n := 32) (by decide),
      ptsToUninit_add (addr := rb.sp - 144#64 + 8#64 + 8#64 + 8#64 + 1#64 + 7#64) (m := 8) (n := 24) (by decide),
      ptsToUninit_add (addr := rb.sp - 144#64 + 8#64 + 8#64 + 8#64 + 1#64 + 7#64 + 8#64) (m := 1) (n := 23) (by decide),
      ptsToUninit_add (addr := rb.sp - 144#64 + 8#64 + 8#64 + 8#64 + 1#64 + 7#64 + 8#64 + 1#64) (m := 7) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_mat_uninit (rb.sp - 144#64 + 8#64) 8 (by sep_frame; exact Entails.rfl) fun sc8 hsc8 => ?_
  rcases list_len8_expand hsc8 with ⟨s0, s1, s2, s3, s4, s5, s6, s7, rfl⟩
  refine reaches_mat_uninit (rb.sp - 144#64 + 48#64) 16 (by sep_frame; exact Entails.rfl) fun sc16 hsc16 => ?_
  rcases list_len8_expand (bs := sc16.take 8) (by simp [hsc16]) with
    ⟨t0, t1, t2, t3, t4, t5, t6, t7, ht8⟩
  rcases list_len8_expand (bs := sc16.drop 8) (by simp [hsc16]) with
    ⟨t8, t9, t10, t11, t12, t13, t14, t15, ht16⟩
  have hsc16_eq : sc16 =
      [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15] := by
    rw [← List.take_append_drop 8 sc16, ht8, ht16]; rfl
  rw [hsc16_eq]
  refine reaches_mat_uninit (rb.sp - 144#64 + 136#64) 8 (by sep_frame; exact Entails.rfl) fun hi8 hhi8 => ?_
  rcases list_len8_expand hhi8 with ⟨h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩
  refine reaches_mat_uninit (rb.x8 + 34#64) 22 (by sep_frame; exact Entails.rfl) fun pad22 hpad22 => ?_
  refine reaches_mat_uninit (rb.x8 + 2#64) 7 (by sep_frame; exact Entails.rfl) fun out7 hout7 => ?_
  rcases out7 with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, _ | ⟨o4, _ | ⟨o5, _ | ⟨o6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hout7; done)
  apply reaches_push4_past_ctx_regs
  apply reaches_push_past_ctx_regs
  apply reaches_push_past_ctx_regs
  rw [show rb.sp - 144#64 + 64#64 = (rb.sp - 144#64 + 112#64) - 48#64 by bv_omega]
  sym_steps to 0x60
  rw [show (rb.sp - 144#64 + 112#64) - 48#64 = rb.sp - 144#64 + 64#64 by bv_omega]
  sym_chunk_steps (latch := false) to 0x78; norm_slice
  sym_chunk_steps (latch := false) to 0x80; norm_slice
  sym_chunk_steps (latch := false) to 0x88; norm_slice
  sym_chunk_steps (latch := false) to 0x94; norm_slice
  sym_chunk_steps (latch := false) to 0x9c; norm_slice
  sym_chunk_steps (latch := false) to 0xa0; norm_slice
  sym_chunk_steps (latch := false) to 0xa8; norm_slice
  sym_chunk_steps (latch := false) to 0xc8; norm_slice
  sym_chunk_steps (latch := false) to 0xd0; norm_slice
  sym_chunk_steps (latch := false) to 0xd4; norm_slice
  sym_chunk_steps (latch := false) to 0xdc; norm_slice
  sym_chunk_steps (latch := false) to 0xf8
  refine reaches_forget_ptsTo (rb.sp - 144#64 + 97#64) 7 (by sep_frame; exact Entails.rfl) hpad7 ?_
  apply reaches_push_past_ctx_regs
  have fx20 := hcs.x20_eq; have fx21 := hcs.x21_eq; have fx22 := hcs.x22_eq
  have fx23 := hcs.x23_eq; have fx24 := hcs.x24_eq; have fx25 := hcs.x25_eq
  have fx26 := hcs.x26_eq; have fx27 := hcs.x27_eq; have fx28 := hcs.x28_eq
  have fd8 : BitVec.truncate 64 _ = BitVec.truncate 64 rb.simd.v8 := hcs.d8_eq
  have fd9 : BitVec.truncate 64 _ = BitVec.truncate 64 rb.simd.v9 := hcs.d9_eq
  have fd10 : BitVec.truncate 64 _ = BitVec.truncate 64 rb.simd.v10 := hcs.d10_eq
  have fd11 : BitVec.truncate 64 _ = BitVec.truncate 64 rb.simd.v11 := hcs.d11_eq
  have fd12 : BitVec.truncate 64 _ = BitVec.truncate 64 rb.simd.v12 := hcs.d12_eq
  have fd13 : BitVec.truncate 64 _ = BitVec.truncate 64 rb.simd.v13 := hcs.d13_eq
  have fd14 : BitVec.truncate 64 _ = BitVec.truncate 64 rb.simd.v14 := hcs.d14_eq
  have fd15 : BitVec.truncate 64 _ = BitVec.truncate 64 rb.simd.v15 := hcs.d15_eq
  sym_steps
  stack_frame join (rb.sp - 144#64)
  sym_stack_free
  sym_ret
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans ?_ (sepExists_intro _ pad22)
  dsimp only [Carbon.Pure.readSlice, List.drop, List.take]
  simp only [le16_256, le64_w64, zext64_trunc8, zext8_and_imm_trunc8]
  have h01 : ptsTo rb.x8 .full [0#8, 1#8] =
      (ptsToU8 rb.x8 .full 0#8 ∗ ptsToU8 (rb.x8 + 1#64) .full 1#8) := by
    dsimp only [ptsToU8]; change ptsTo _ .full ([0#8] ++ [1#8]) = _
    rw [ptsTo_append (by simp)]; rfl
  have hpk_join :
      (ptsTo (rb.x8 + 2#64) .full [p0, p1, p2, p3, p4, p5, p6] ∗
       ptsTo (rb.x8 + 9#64) .full [p7, p8, p9, p10, p11, p12, p13, p14] ∗
       ptsTo (rb.x8 + 17#64) .full [p15, p16, p17, p18, p19, p20, p21, p22] ∗
       ptsTo (rb.x8 + 25#64) .full [p23, p24, p25, p26, p27, p28, p29, p30] ∗
       ptsTo (rb.x8 + 33#64) .full [p31]) ⊢
      ptsTo (rb.x8 + 2#64) .full
        [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
         p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31] := by
    have j4 := (ptsTo_append (addr := rb.x8 + 25#64) (dq := .full)
      (bs1 := [p23, p24, p25, p26, p27, p28, p29, p30]) (bs2 := [p31]) (by simp)).symm
    have j3 := (ptsTo_append (addr := rb.x8 + 17#64) (dq := .full)
      (bs1 := [p15, p16, p17, p18, p19, p20, p21, p22])
      (bs2 := [p23, p24, p25, p26, p27, p28, p29, p30, p31]) (by simp)).symm
    have j2 := (ptsTo_append (addr := rb.x8 + 9#64) (dq := .full)
      (bs1 := [p7, p8, p9, p10, p11, p12, p13, p14])
      (bs2 := [p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31]) (by simp)).symm
    have j1 := (ptsTo_append (addr := rb.x8 + 2#64) (dq := .full)
      (bs1 := [p0, p1, p2, p3, p4, p5, p6])
      (bs2 := [p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22,
               p23, p24, p25, p26, p27, p28, p29, p30, p31]) (by simp)).symm
    dsimp only [List.length_cons, List.length_nil] at j4 j3 j2 j1
    simp only [BitVec.add_assoc, List.cons_append, List.nil_append] at j4 j3 j2 j1
    sep_rw [Entails.of_eq j4]; sep_rw [Entails.of_eq j3]
    sep_rw [Entails.of_eq j2]; sep_rw [Entails.of_eq j1]; sep_perm
  rw [h01]; sep_rw [hpk_join]
  sep_cancel <;> bv_omega

set_option maxHeartbeats 400000 in
theorem session_state_remote_ik_exact_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 176 ≤ stackNeed := by omega)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr sessionRemoteIkAtom.id) ctx
      (sessionStateRemoteIkExactSpec pl block sretPtr selfPtr dq sd stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded sessionRemoteIkAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel)
  have hv24 := hpl.no_veneers sessionRemoteIkAtom.id 0x24
  intro rb reqStack hsp hstack_ge
  dsimp only [sessionStateRemoteIkExactSpec] at hstack_ge
  have hstack176 : 176 ≤ reqStack := Nat.le_trans hsn hstack_ge
  dsimp only [sessionStateRemoteIkExactSpec]
  refine Reaches.mono_pre (by dsimp only [SessionStructureOwn]; exact Entails.rfl) ?_
  sym_open_inv as ⟨hx8, hx0, hsretAl, hsret56, hlen63, hself344⟩
  subst hx8 hx0
  conv in (RustVecU8Own block (rb.x0 + 0x18#64) dq sd.remoteIdentityPublic) => dsimp only [RustVecU8Own]
  sym_open_inv as ⟨capR, bufR, hh24, hleR, hc63R, hneR, hbndR⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  obtain ⟨hbuf_eq, hslice_bnd⟩ := vec_slice_borrow (block := block) (dq := dq) hleR hbndR
  sep_rw [Entails.of_eq hbuf_eq]
  have hrepack_self :
      (RustVecU8Own block rb.x0 dq sd.localIdentityPublic ∗
       ptsToU64 (rb.x0 + 0x18#64) dq (BitVec.ofNat 64 capR) ∗ ptsToU64 (rb.x0 + 0x20#64) dq bufR ∗
       ptsToU64 (rb.x0 + 0x28#64) dq (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
       ptsTo bufR dq sd.remoteIdentityPublic ∗
       (if capR = 0 then emp else if dq = .full then
          ptsToUninit (bufR + BitVec.ofNat 64 sd.remoteIdentityPublic.length) (capR - sd.remoteIdentityPublic.length) ∗
          block bufR capR else emp) ∗
       RustVecU8Own block (rb.x0 + 0x30#64) dq sd.rootKey ∗
       VecProtoChainOwn block (rb.x0 + 0x48#64) dq sd.receiverChains ∗
       RustVecU8Own block (rb.x0 + 0x60#64) dq sd.aliceBaseKey ∗
       RustVecU8Own block (rb.x0 + 0x78#64) dq sd.pqRatchetState ∗
       OptProtoChainOwn block (rb.x0 + 0x90#64) dq sd.senderChain ∗
       OptPendingPreKeyOwn block (rb.x0 + 0xf8#64) dq sd.pendingPreKey ∗
       OptPendingKyberOwn block (rb.x0 + 0x128#64) dq sd.pendingKyberPreKey ∗
       ptsToU32 (rb.x0 + 0x148#64) dq sd.sessionVersion ∗ ptsToU32 (rb.x0 + 0x14c#64) dq sd.previousCounter ∗
       ptsToU32 (rb.x0 + 0x150#64) dq sd.remoteRegistrationId ∗ ptsToU32 (rb.x0 + 0x154#64) dq sd.localRegistrationId) ⊢
      SessionStructureOwn block rb.x0 dq sd := by
    dsimp only [SessionStructureOwn]
    rw [pure_eq_emp hself344, emp_sepConj]
    have hv : (ptsToU64 (rb.x0 + 0x18#64) dq (BitVec.ofNat 64 capR) ∗ ptsToU64 (rb.x0 + 0x20#64) dq bufR ∗
        ptsToU64 (rb.x0 + 0x28#64) dq (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
        ptsTo bufR dq sd.remoteIdentityPublic ∗
        (if capR = 0 then emp else if dq = .full then
           ptsToUninit (bufR + BitVec.ofNat 64 sd.remoteIdentityPublic.length) (capR - sd.remoteIdentityPublic.length) ∗
           block bufR capR else emp)) ⊢ RustVecU8Own block (rb.x0 + 0x18#64) dq sd.remoteIdentityPublic := by
      dsimp only [RustVecU8Own]
      refine Entails.trans ?_ (sepExists_intro _ capR)
      refine Entails.trans ?_ (sepExists_intro _ bufR)
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [hbuf_eq, pure_eq_emp ⟨hh24, hleR, hc63R, hneR, hbndR⟩, emp_sepConj]; sep_perm
    sep_rw [hv]; sep_perm
  sym_stack_alloc 144
  stack_frame split (rb.sp - 144#64) [8, 56, 40, 8, 16, 8, 8]
  sym_steps to 0x18
  sym_branch hcbz
  · -- Empty `sd.remoteIdentityPublic` -> `.ok none`
    have hlen0 : sd.remoteIdentityPublic.length = 0 :=
      (ofNat64_eq_zero_iff (by omega)).mp hcbz
    have hempty : sd.remoteIdentityPublic.isEmpty = true :=
      List.isEmpty_iff.mpr (List.eq_nil_of_length_eq_zero hlen0)
    simp only [hempty, ↓reduceIte]
    sep_rw [hrepack_self]
    rw [ptsToUninit_add (addr := rb.x8) (m := 2) (n := 54) (by decide)]
    refine reaches_mat_uninit (rb.x8 + 2#64) 54 (by sep_frame; exact Entails.rfl) fun pad54 hpad54 => ?_
    sym_steps
    stack_frame join (rb.sp - 144#64)
    sym_stack_free
    sym_ret
    refine Entails.trans ?_ (bupd_intro _)
    dsimp only [RemoteIkExactResultOwn]
    refine Entails.trans ?_ (sepExists_intro _ pad54)
    have h00 : ptsTo rb.x8 .full (leBytes16 (BitVec.truncate 16 0#64)) =
        (ptsToU8 rb.x8 .full 0#8 ∗ ptsToU8 (rb.x8 + 1#64) .full 0#8) := by
      rw [le16_zero]; dsimp only [ptsToU8]; change ptsTo _ .full ([0#8] ++ [0#8]) = _
      rw [ptsTo_append (by simp)]; rfl
    rw [h00]
    sep_cancel
  · -- Non-empty `sd.remoteIdentityPublic`
    have hlen_ne : sd.remoteIdentityPublic.length ≠ 0 := fun h0 => by simp [h0] at hcbz
    have hnot_empty : sd.remoteIdentityPublic.isEmpty = false := by
      cases h : sd.remoteIdentityPublic <;> simp_all
    simp only [hnot_empty, Bool.false_eq_true, ↓reduceIte]
    sym_steps to 0x24
    rw [show rb.sp - 144#64 + 112#64 - 48#64 = rb.sp - 144#64 + 64#64 by bv_omega]
    have hsp40 : (rb.sp - 144#64 + 64#64).toNat + 40 ≤ 2 ^ 64 := by bv_omega
    sym_call (public_key_try_from_sym_ok (rb.sp - 144#64 + 64#64) bufR dq sd.remoteIdentityPublic
      hpl hcore hlog hlog_align hlog_bnd)
    have hcs_try := ‹CalleeSavedPreserved _ _›
    sep_rw [hrepack_self]
    apply reaches_push_past_ctx_regs
    rcases deser_cases sd.remoteIdentityPublic with ⟨pk, hdes⟩ | hdes | ⟨t, hdes⟩ | ⟨n, hdes⟩
    · -- `.ok pk` -> `.ok (some ⟨pk⟩)`
      have hdec_ok : (decodeIdentityKey sd.remoteIdentityPublic).map some = .ok (some ⟨pk⟩) := by
        simp [decodeIdentityKey, hdes]; rfl
      rw [hdes, hdec_ok]
      sym_bind_regs rbOk
      exact Reaches.mono_pre (by sep_perm) (remote_ik_ok_some_tail block rb rbOk reqStack dq sd pk
        hcode hsp ‹144 ≤ rb.sp.toNat› hstack176 hsretAl hsret56 rfl rfl rfl
        { d8_eq := hcs_try.d8_eq, d9_eq := hcs_try.d9_eq, d10_eq := hcs_try.d10_eq,
          d11_eq := hcs_try.d11_eq, d12_eq := hcs_try.d12_eq, d13_eq := hcs_try.d13_eq,
          d14_eq := hcs_try.d14_eq, d15_eq := hcs_try.d15_eq })
    · -- `.error .noKeyTypeIdentifier` (`tag = 7`)
      have hdec_err : (decodeIdentityKey sd.remoteIdentityPublic).map some = .error .noKeyTypeIdentifier := by
        simp [decodeIdentityKey, hdes]; rfl
      rw [hdes, hdec_err]; dsimp only [CurvePubKeyResultOwn]
      sym_open_inv as ⟨pad7, tail24, _, hpad7, htail24⟩
      have hle0 : ptsToU64 (rb.sp - 144#64 + 64#64 + 8#64) .full 0#64 =
          ptsTo (rb.sp - 144#64 + 72#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by
        have h0 : leBytes64 0#64 = [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by decide
        simp [ptsToU64, h0, BitVec.add_assoc, BitVec.reduceAdd]
      sep_rw [Entails.of_eq hle0]
      apply reaches_push_past_ctx_regs
      rw [show rb.sp - 144#64 + 64#64 = (rb.sp - 144#64 + 112#64) - 48#64 by bv_omega,
          show rb.sp - 144#64 + 72#64 = (rb.sp - 144#64 + 112#64) - 40#64 by bv_omega]
      sym_steps to 0x14c
      rw [show (rb.sp - 144#64 + 112#64) - 48#64 = rb.sp - 144#64 + 64#64 by bv_omega,
          show (rb.sp - 144#64 + 112#64) - 40#64 = rb.sp - 144#64 + 72#64 by bv_omega]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_forget_ptsTo (rb.sp - 144#64 + 64#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_forget_ptsTo (rb.sp - 144#64 + 65#64) 7 (by sep_frame; exact Entails.rfl) hpad7 ?_
      refine reaches_forget_ptsTo (rb.sp - 144#64 + 72#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_merge_uninit (rb.sp - 144#64 + 64#64) 1 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (rb.sp - 144#64 + 64#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbErr
      refine Reaches.mono_pre (by sep_perm) (remote_ik_err_tail block rb rbErr reqStack dq sd
        .noKeyTypeIdentifier 7 tail24 hpl hcode hdrop hsp ‹144 ≤ rb.sp.toNat› hstack176 hsret56
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hcs_try.d8_eq hcs_try.d9_eq hcs_try.d10_eq hcs_try.d11_eq
        hcs_try.d12_eq hcs_try.d13_eq hcs_try.d14_eq hcs_try.d15_eq
        ⟨by decide, by decide⟩ htail24)
    · -- `.error (.badKeyType t)` (`tag = 8`)
      have hdec_err : (decodeIdentityKey sd.remoteIdentityPublic).map some = .error (.badKeyType t) := by
        simp [decodeIdentityKey, hdes]; rfl
      rw [hdes, hdec_err]; dsimp only [CurvePubKeyResultOwn]
      sym_open_inv as ⟨pad7, tail30, _, hpad7, htail30⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have h89 : ptsTo (rb.sp - 144#64 + 72#64) .full [1#8, t] =
          (ptsToU8 (rb.sp - 144#64 + 72#64) .full 1#8 ∗ ptsToU8 (rb.sp - 144#64 + 73#64) .full t) := by
        change ptsTo _ .full ([1#8] ++ [t]) = _
        rw [ptsTo_append (by simp)]; simp [BitVec.add_assoc, BitVec.reduceAdd]; rfl
      have hsplit30 : ptsTo (rb.sp - 144#64 + 74#64) .full tail30 =
          (ptsTo (rb.sp - 144#64 + 74#64) .full (tail30.take 6) ∗
           ptsTo (rb.sp - 144#64 + 80#64) .full (tail30.drop 6)) := by
        conv_lhs => rw [← List.take_append_drop 6 tail30]
        have h := ptsTo_append (addr := rb.sp - 144#64 + 74#64) (dq := .full)
          (bs1 := tail30.take 6) (bs2 := tail30.drop 6) (by simp [htail30])
        rwa [show (tail30.take 6).length = 6 by simp [htail30],
          show (rb.sp - 144#64 + 74#64) + BitVec.ofNat 64 6 = rb.sp - 144#64 + 80#64 by bv_omega] at h
      sep_rw [Entails.of_eq h89]; sep_rw [Entails.of_eq hsplit30]
      apply reaches_push4_past_ctx_regs
      rw [show rb.sp - 144#64 + 64#64 = (rb.sp - 144#64 + 112#64) - 48#64 by bv_omega,
          show rb.sp - 144#64 + 72#64 = (rb.sp - 144#64 + 112#64) - 40#64 by bv_omega,
          show rb.sp - 144#64 + 73#64 = (rb.sp - 144#64 + 112#64) - 39#64 by bv_omega]
      sym_steps to 0x14c
      rw [show (rb.sp - 144#64 + 112#64) - 48#64 = rb.sp - 144#64 + 64#64 by bv_omega,
          show (rb.sp - 144#64 + 112#64) - 40#64 = rb.sp - 144#64 + 72#64 by bv_omega,
          show (rb.sp - 144#64 + 112#64) - 39#64 = rb.sp - 144#64 + 73#64 by bv_omega]
      refine reaches_forget_ptsTo (rb.sp - 144#64 + 64#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_forget_ptsTo (rb.sp - 144#64 + 65#64) 7 (by sep_frame; exact Entails.rfl) hpad7 ?_
      refine reaches_forget_ptsTo (rb.sp - 144#64 + 72#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_forget_ptsTo (rb.sp - 144#64 + 73#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_forget_ptsTo (rb.sp - 144#64 + 74#64) 6 (by sep_frame; exact Entails.rfl) (by simp [htail30]) ?_
      refine reaches_merge_uninit (rb.sp - 144#64 + 64#64) 1 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (rb.sp - 144#64 + 64#64) 8 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (rb.sp - 144#64 + 64#64) 9 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (rb.sp - 144#64 + 64#64) 10 6 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbErr
      refine Reaches.mono_pre (by sep_perm) (remote_ik_err_tail block rb rbErr reqStack dq sd
        (.badKeyType t) 8 (tail30.drop 6) hpl hcode hdrop hsp ‹144 ≤ rb.sp.toNat› hstack176 hsret56
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hcs_try.d8_eq hcs_try.d9_eq hcs_try.d10_eq hcs_try.d11_eq
        hcs_try.d12_eq hcs_try.d13_eq hcs_try.d14_eq hcs_try.d15_eq
        ⟨by decide, by decide⟩ (by simp [htail30]))
    · -- `.error (.badKeyLength n)` (`tag = 9`)
      have hdec_err : (decodeIdentityKey sd.remoteIdentityPublic).map some = .error (.badKeyLength n) := by
        simp [decodeIdentityKey, hdes]; rfl
      rw [hdes, hdec_err]; dsimp only [CurvePubKeyResultOwn]
      sym_open_inv as ⟨pad7, tail16, _, hpad7, htail16⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have h2_8 : ptsToU64 (rb.sp - 144#64 + 72#64) .full 2#64 =
          (ptsToU8 (rb.sp - 144#64 + 72#64) .full 2#8 ∗
           ptsToU8 (rb.sp - 144#64 + 73#64) .full 0#8 ∗
           ptsTo (rb.sp - 144#64 + 74#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by
        have h2 : leBytes64 2#64 = [2#8] ++ ([0#8] ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by decide
        dsimp only [ptsToU64, ptsToU8]; rw [h2, ptsTo_append (by simp), List.length_singleton,
          ptsTo_append (by simp), List.length_singleton]
        simp [BitVec.add_assoc, BitVec.reduceAdd]
      sep_rw [Entails.of_eq h2_8]
      apply reaches_push3_past_ctx_regs
      rw [show rb.sp - 144#64 + 64#64 = (rb.sp - 144#64 + 112#64) - 48#64 by bv_omega,
          show rb.sp - 144#64 + 72#64 = (rb.sp - 144#64 + 112#64) - 40#64 by bv_omega,
          show rb.sp - 144#64 + 80#64 = (rb.sp - 144#64 + 112#64) - 32#64 by bv_omega]
      sym_steps to 0x14c
      rw [show (rb.sp - 144#64 + 112#64) - 48#64 = rb.sp - 144#64 + 64#64 by bv_omega,
          show (rb.sp - 144#64 + 112#64) - 40#64 = rb.sp - 144#64 + 72#64 by bv_omega,
          show (rb.sp - 144#64 + 112#64) - 32#64 = rb.sp - 144#64 + 80#64 by bv_omega]
      have hmid24_eq : (ptsToU64 (rb.sp - 144#64 + 80#64) .full (BitVec.ofNat 64 n) ∗
          ptsTo (rb.sp - 144#64 + 88#64) .full tail16) =
          ptsTo (rb.sp - 144#64 + 80#64) .full (leBytes64 (BitVec.ofNat 64 n) ++ tail16) := by
        dsimp only [ptsToU64]
        have h := (ptsTo_append (addr := rb.sp - 144#64 + 80#64) (dq := .full)
          (bs1 := leBytes64 (BitVec.ofNat 64 n)) (bs2 := tail16) (by simp [htail16])).symm
        rwa [show (leBytes64 (BitVec.ofNat 64 n)).length = 8 by simp,
          show (rb.sp - 144#64 + 80#64) + BitVec.ofNat 64 8 = rb.sp - 144#64 + 88#64 by bv_omega] at h
      sep_rw [Entails.of_eq hmid24_eq]
      refine reaches_forget_ptsTo (rb.sp - 144#64 + 64#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_forget_ptsTo (rb.sp - 144#64 + 65#64) 7 (by sep_frame; exact Entails.rfl) hpad7 ?_
      refine reaches_forget_ptsTo (rb.sp - 144#64 + 72#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_forget_ptsTo (rb.sp - 144#64 + 73#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_forget_ptsTo (rb.sp - 144#64 + 74#64) 6 (by sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_merge_uninit (rb.sp - 144#64 + 64#64) 1 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (rb.sp - 144#64 + 64#64) 8 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (rb.sp - 144#64 + 64#64) 9 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (rb.sp - 144#64 + 64#64) 10 6 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbErr
      refine Reaches.mono_pre (by sep_perm) (remote_ik_err_tail block rb rbErr reqStack dq sd
        (.badKeyLength n) 9 (leBytes64 (BitVec.ofNat 64 n) ++ tail16)
        hpl hcode hdrop hsp ‹144 ≤ rb.sp.toNat› hstack176 hsret56
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hcs_try.d8_eq hcs_try.d9_eq hcs_try.d10_eq hcs_try.d11_eq
        hcs_try.d12_eq hcs_try.d13_eq hcs_try.d14_eq hcs_try.d15_eq
        ⟨by decide, by decide⟩ (by simp [htail16]))

theorem session_state_remote_ik_exact_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hsn : 176 ≤ stackNeed := by omega)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
      (sessionStateRemoteIkExactSpec pl block sretPtr selfPtr dq sd stackNeed) := by
  rw [show pl.symAddr sessionStateRemoteIkSym = _ from hpl.sym_09]
  exact session_state_remote_ik_exact_atom_ok block sretPtr selfPtr dq sd stackNeed
    hpl hcore hsess hdrop hlog hsn hlog_align hlog_bnd

theorem session_state_remote_ik_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hok : sd.remoteIdentityPublic.isEmpty = true ∨ ∃ ik, decodeIdentityKey sd.remoteIdentityPublic = .ok ik)
    (hsretAl : sretPtr.toNat % 8 = 0) (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 176 ≤ stackNeed := by omega)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr sessionRemoteIkAtom.id) ctx
      (sessionStateRemoteIkSpec block sretPtr selfPtr dq sd stackNeed) := by
  have hex := session_state_remote_ik_exact_atom_ok (onExit := onExit) block sretPtr selfPtr dq sd stackNeed
    hpl hcore hsess hdrop hlog hsn hlog_align hlog_bnd
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hex rb cap hsp hcap))
  · dsimp only [sessionStateRemoteIkSpec, sessionStateRemoteIkExactSpec]
    sep_cancel; rcases ‹_ ∧ _› with ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, hsretAl, h3, h4⟩
  · intro pc'; dsimp only [sessionStateRemoteIkSpec, sessionStateRemoteIkExactSpec]
    rcases hok with hemp | ⟨ik, hik⟩
    · simp only [hemp, ↓reduceIte]; dsimp only [RemoteIkExactResultOwn, RemoteIkResultOwn]; exact Entails.rfl
    · cases hemp : sd.remoteIdentityPublic.isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte, hik, Except.map]
        dsimp only [RemoteIkExactResultOwn, RemoteIkResultOwn]; exact Entails.rfl
      · simp only [↓reduceIte]; dsimp only [RemoteIkExactResultOwn, RemoteIkResultOwn]; exact Entails.rfl

theorem session_state_remote_ik_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hok : sd.remoteIdentityPublic.isEmpty = true ∨ ∃ ik, decodeIdentityKey sd.remoteIdentityPublic = .ok ik)
    (hsretAl : sretPtr.toNat % 8 = 0) (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 176 ≤ stackNeed := by omega)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
      (sessionStateRemoteIkSpec block sretPtr selfPtr dq sd stackNeed) := by
  rw [show pl.symAddr sessionStateRemoteIkSym = _ from hpl.sym_09]
  exact session_state_remote_ik_atom_ok block sretPtr selfPtr dq sd stackNeed
    hok hsretAl hpl hcore hsess hdrop hlog hsn hlog_align hlog_bnd

end LibsignalBinary.Proofs.Protocol.SessionBuild3
