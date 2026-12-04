/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild1 -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# `SessionState::local_identity_key` (`Protocol.SessionBuild2`, `P069`)

Proves `0-sorry` `AbiCallOk` contracts for [LibsignalBinary](../../../README.md):
- `session_state_local_ik_exact_atom_ok` / `session_state_local_ik_exact_sym_ok`: unconditional
  `56`-byte hardware envelope (`Result<IdentityKey, InvalidSessionError>`).
- `session_state_local_ik_atom_ok` / `session_state_local_ik_sym_ok`: `rfl`-identical to
  `Cli.ExtDepsProtocol2.sessionStateLocalIkSpec`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionBuild2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiCallOk Reaches
  CalleeSavedPreserved StackBelow CodeAtomLoaded
  regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add
  sepExists_intro sepConj_assoc emp_sepConj
  pure_sepConj_intro_left bupd_intro
)
open Carbon.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (SignalProtocolError)
open LibsignalBinary.Proofs.Protocol.Placement (
  maxLogLevelFilterSym ProtocolPlacementCore
  ProtocolAllocDropCtx ProtocolCoreCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord isSpeCopyTag
  RustVecU8Own PublicKeyAt IdentityKeyAt
  ProtoSessionData SessionStructureOwn VecProtoChainOwn
  OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  decodeIdentityKey LocalIkResultOwn
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  CurvePubKeyResultOwn public_key_try_from_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_mat_uninit reaches_forget_ptsTo reaches_merge_uninit
)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (
  sessionLocalIkAtom sessionStateLocalIkSym
  sessionStateLocalIkSpec LocalIkExactResultOwn sessionStateLocalIkExactSpec
  list_len8_expand list_len32_expand
  trunc8_zero zext64_trunc8 trunc32_zext64 trunc16_zext64
  le16_w16 le32_w32 le64_w64 w64_off8
  deser_cases vec_slice_borrow
  drop_glue_spe_copy_le27_atom_ok
)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_308Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_308AtomId
)

/-! ## 1. `P069` `SessionState::local_identity_key` (`0x2659d8`, `68i`) -/

local macro "norm_slice" : tactic => `(tactic|
  (try conv in (ptsTo _ .full (Carbon.Pure.writeSlice _ _ _)) =>
    arg 3
    (conv =>
      arg 3
      dsimp only [Carbon.Pure.readSlice, List.drop, List.take]
      (try simp only [trunc8_zero, trunc32_zext64, trunc16_zext64, zext64_trunc8,
        w64_off8, le16_w16, le32_w32, le64_w64, List.cons_append, List.nil_append]))
    dsimp only [Carbon.Pure.writeSlice, List.length_cons, List.length_nil,
      List.drop, List.take, List.cons_append, List.nil_append]))

private theorem reaches_push_past_ctx_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A ctx R rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ R ∗ A ∗ rest) post) :
    Reaches onExit pc (A ∗ ctx ∗ R ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) hk

private theorem local_ik_err_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (rb rb1 : MachineRegs) (reqStack : Nat)
    (dq : Dfrac) (sd : ProtoSessionData) (err : SignalProtocolError)
    (tag : Nat) (mid24 : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionLocalIkAtom pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bnd : 80 ≤ rb.sp.toNat) (hstack : 112 ≤ reqStack)
    (hsret56 : rb.x8.toNat + 56 ≤ 2 ^ 64)
    (hrb1_sp : rb1.sp = rb.sp - 80#64)
    (hrb1_x29 : rb1.x29 = rb.sp - 80#64 + 48#64)
    (hrb1_x19 : rb1.x19 = rb.x8)
    (hrb1_x10 : rb1.x10 = speTagBaseWord + BitVec.ofNat 64 tag)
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
    Reaches onExit (pl.atomAddr sessionLocalIkAtom.id + 0xd4#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb.sp - 80#64) (reqStack - 80) ∗
       ptsToUninit (rb.sp - 80#64) 16 ∗
       ptsTo (rb.sp - 80#64 + 16#64) .full mid24 ∗
       ptsToUninit (rb.sp - 80#64 + 40#64) 8 ∗
       ptsTo (rb.sp - 80#64 + 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
       ptsTo (rb.sp - 80#64 + 64#64) .full (leBytes64 rb.x19) ∗
       ptsToUninit (rb.sp - 80#64 + 72#64) 8 ∗
       ptsToUninit rb.x8 56 ∗
       SessionStructureOwn block rb.x0 dq sd)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp reqStack ∗
        (LocalIkExactResultOwn pl rb.x8 .full (.error err) ∗
         SessionStructureOwn block rb.x0 dq sd)) := by
  have hve4 := hpl.no_veneers sessionLocalIkAtom.id 0xe4
  have hrb1_eta : rb1 = { rb1 with
      sp := rb.sp - 80#64, x29 := rb.sp - 80#64 + 48#64,
      x19 := rb.x8, x10 := speTagBaseWord + BitVec.ofNat 64 tag } := by
    cases rb1; simp_all
  conv in (regsOwn rb1) => rw [hrb1_eta]
  refine reaches_mat_uninit (rb.sp - 80#64 + 40#64) 8 (by sep_frame; exact Entails.rfl) fun tail8 htail8 => ?_
  sym_steps to 0xe4
  have hstp16 : ∀ a b : BitVec 64,
      ptsTo (rb.sp - 80#64) .full (leBytes64 a ++ leBytes64 b) =
        (ptsToU64 (rb.sp - 80#64) .full a ∗ ptsToU64 (rb.sp - 80#64 + 8#64) .full b) :=
    fun a b => ptsTo_append (addr := rb.sp - 80#64) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)
  rw [hstp16]
  simp only [sepConj_assoc]
  have hpl40_merge : ∀ b : BitVec 64,
      (ptsToU64 (rb.sp - 80#64 + 8#64) .full b ∗
       ptsTo (rb.sp - 80#64 + 16#64) .full mid24 ∗
       ptsTo (rb.sp - 80#64 + 40#64) .full tail8) =
      ptsTo (rb.sp - 80#64 + 8#64) .full (leBytes64 b ++ (mid24 ++ tail8)) := by
    intro b; dsimp only [ptsToU64]
    have h2 : (ptsTo (rb.sp - 80#64 + 16#64) .full mid24 ∗ ptsTo (rb.sp - 80#64 + 40#64) .full tail8) =
        ptsTo (rb.sp - 80#64 + 16#64) .full (mid24 ++ tail8) := by
      have h := (ptsTo_append (addr := rb.sp - 80#64 + 16#64) (dq := .full)
        (bs1 := mid24) (bs2 := tail8) (by simp [hmid24, htail8])).symm
      rwa [hmid24, show (rb.sp - 80#64 + 16#64) + BitVec.ofNat 64 24 = rb.sp - 80#64 + 40#64 by bv_omega] at h
    rw [h2]
    have h1 := (ptsTo_append (addr := rb.sp - 80#64 + 8#64) (dq := .full)
      (bs1 := leBytes64 b) (bs2 := mid24 ++ tail8) (by simp [hmid24, htail8])).symm
    rwa [show (leBytes64 b).length = 8 by simp,
      show (rb.sp - 80#64 + 8#64) + BitVec.ofNat 64 8 = rb.sp - 80#64 + 16#64 by bv_omega] at h1
  sep_rw [Entails.of_eq (hpl40_merge (rb1.x9 ||| rb1.x8 &&& 255#64))]
  apply reaches_push_past_ctx_regs
  obtain ⟨htag_le, htag_copy⟩ := htag
  have hdrop_pre : (rb.sp - 80#64).toNat + 48 ≤ 2 ^ 64 ∧ tag ≤ 27 ∧ isSpeCopyTag tag = true ∧
      (leBytes64 (rb1.x9 ||| rb1.x8 &&& 255#64) ++ (mid24 ++ tail8)).length = 40 :=
    ⟨by bv_omega, htag_le, htag_copy, by simp [hmid24, htail8]⟩
  sym_call (drop_glue_spe_copy_le27_atom_ok (rb.sp - 80#64) tag
    (leBytes64 (rb1.x9 ||| rb1.x8 &&& 255#64) ++ (mid24 ++ tail8)) hdrop)
  rw [ptsToUninit_add (addr := rb.sp - 80#64) (m := 40) (n := 8) (by decide)]
  rw [ptsToUninit_add (addr := rb.x8) (m := 1) (n := 55) (by decide),
      ptsToUninit_add (addr := rb.x8 + 1#64) (m := 7) (n := 48) (by decide),
      ptsToUninit_add (addr := rb.x8 + 1#64 + 7#64) (m := 16) (n := 32) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_mat_uninit (rb.x8 + 1#64) 7 (by sep_frame; exact Entails.rfl) fun outPad7 houtPad7 => ?_
  refine reaches_mat_uninit (rb.x8 + 24#64) 32 (by sep_frame; exact Entails.rfl) fun outTail32 houtTail32 => ?_
  have hcs_ret := ‹CalleeSavedPreserved _ _›
  sym_steps
  stack_frame join (rb.sp - 80#64)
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
  dsimp only [LocalIkExactResultOwn]
  refine Entails.trans ?_ (sepExists_intro (fun p7 => ∃ₛ t32, _) outPad7)
  refine Entails.trans ?_ (sepExists_intro _ outTail32)
  have hid308 : lanon_c518ed943afc4d1f65a73b0e5cb56628_308AtomId =
      lanon_c518ed943afc4d1f65a73b0e5cb56628_308Atom.id := by decide
  rw [hid308]
  have hstp_out : ptsTo (rb.x8 + 8#64) .full
      (leBytes64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_308Atom.id) ++ leBytes64 26#64) =
      (ptsToU64 (rb.x8 + 8#64) .full (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_308Atom.id) ∗
       ptsToU64 (rb.x8 + 16#64) .full 26#64) := by
    dsimp only [ptsToU64]
    have h := ptsTo_append (addr := rb.x8 + 8#64) (dq := .full)
      (bs1 := leBytes64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_308Atom.id))
      (bs2 := leBytes64 26#64) (by simp)
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using h
  have h1b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 := rfl
  have h26w : BitVec.zeroExtend 64 (BitVec.truncate 32 26#64) = 26#64 := rfl
  (try simp only [h1b, h26w, hstp_out])
  rw [pure_eq_emp ⟨by omega, houtPad7, houtTail32⟩, emp_sepConj]
  sep_cancel

set_option maxHeartbeats 400000 in
theorem session_state_local_ik_exact_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 112 ≤ stackNeed := by omega)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr sessionLocalIkAtom.id) ctx
      (sessionStateLocalIkExactSpec pl block sretPtr selfPtr dq sd stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded sessionLocalIkAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel)
  have hv20 := hpl.no_veneers sessionLocalIkAtom.id 0x20
  intro rb reqStack hsp hstack_ge
  dsimp only [sessionStateLocalIkExactSpec] at hstack_ge
  have hstack112 : 112 ≤ reqStack := Nat.le_trans hsn hstack_ge
  dsimp only [sessionStateLocalIkExactSpec]
  refine Reaches.mono_pre (by dsimp only [SessionStructureOwn]; exact Entails.rfl) ?_
  sym_open_inv as ⟨hx8, hx0, hsretAl, hsret56, hlen63, hself344⟩
  subst hx8 hx0
  conv in (RustVecU8Own block rb.x0 dq sd.localIdentityPublic) => dsimp only [RustVecU8Own]
  sym_open_inv as ⟨capL, bufL, hh24, hleL, hc63L, hneL, hbndL⟩
  obtain ⟨hbuf_eq, hslice_bnd⟩ := vec_slice_borrow (block := block) (dq := dq) hleL hbndL
  sep_rw [Entails.of_eq hbuf_eq]
  have hrepack_self :
      (ptsToU64 rb.x0 dq (BitVec.ofNat 64 capL) ∗
       ptsToU64 (rb.x0 + 8#64) dq bufL ∗
       ptsToU64 (rb.x0 + 16#64) dq (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
       ptsTo bufL dq sd.localIdentityPublic ∗
       (if capL = 0 then emp
        else if dq = .full then
          ptsToUninit (bufL + BitVec.ofNat 64 sd.localIdentityPublic.length) (capL - sd.localIdentityPublic.length) ∗
          block bufL capL
        else emp) ∗
       RustVecU8Own block (rb.x0 + 0x18#64) dq sd.remoteIdentityPublic ∗
       RustVecU8Own block (rb.x0 + 0x30#64) dq sd.rootKey ∗
       VecProtoChainOwn block (rb.x0 + 0x48#64) dq sd.receiverChains ∗
       RustVecU8Own block (rb.x0 + 0x60#64) dq sd.aliceBaseKey ∗
       RustVecU8Own block (rb.x0 + 0x78#64) dq sd.pqRatchetState ∗
       OptProtoChainOwn block (rb.x0 + 0x90#64) dq sd.senderChain ∗
       OptPendingPreKeyOwn block (rb.x0 + 0xf8#64) dq sd.pendingPreKey ∗
       OptPendingKyberOwn block (rb.x0 + 0x128#64) dq sd.pendingKyberPreKey ∗
       ptsToU32 (rb.x0 + 0x148#64) dq sd.sessionVersion ∗
       ptsToU32 (rb.x0 + 0x14c#64) dq sd.previousCounter ∗
       ptsToU32 (rb.x0 + 0x150#64) dq sd.remoteRegistrationId ∗
       ptsToU32 (rb.x0 + 0x154#64) dq sd.localRegistrationId) ⊢
      SessionStructureOwn block rb.x0 dq sd := by
    dsimp only [SessionStructureOwn]
    rw [pure_eq_emp hself344, emp_sepConj]
    have hv : (ptsToU64 rb.x0 dq (BitVec.ofNat 64 capL) ∗
        ptsToU64 (rb.x0 + 8#64) dq bufL ∗
        ptsToU64 (rb.x0 + 16#64) dq (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        ptsTo bufL dq sd.localIdentityPublic ∗
        (if capL = 0 then emp
         else if dq = .full then
           ptsToUninit (bufL + BitVec.ofNat 64 sd.localIdentityPublic.length) (capL - sd.localIdentityPublic.length) ∗
           block bufL capL
         else emp)) ⊢ RustVecU8Own block rb.x0 dq sd.localIdentityPublic := by
      dsimp only [RustVecU8Own]
      refine Entails.trans ?_ (sepExists_intro _ capL)
      refine Entails.trans ?_ (sepExists_intro _ bufL)
      rw [hbuf_eq, pure_eq_emp ⟨hh24, hleL, hc63L, hneL, hbndL⟩, emp_sepConj]; sep_perm
    sep_rw [hv]; sep_perm
  sym_stack_alloc 80
  stack_frame split (rb.sp - 80#64) [40, 8, 16, 8, 8]
  sym_steps to 0x20
  have hsp40 : (rb.sp - 80#64).toNat + 40 ≤ 2 ^ 64 := by bv_omega
  sym_call (public_key_try_from_sym_ok (rb.sp - 80#64) bufL dq sd.localIdentityPublic
    hpl hcore hlog hlog_align hlog_bnd)
  have hcs_try := ‹CalleeSavedPreserved _ _›
  sep_rw [hrepack_self]
  rcases deser_cases sd.localIdentityPublic with ⟨pk, hdes⟩ | hdes | ⟨t, hdes⟩ | ⟨n, hdes⟩
  · -- `.ok pk`
    have hdec_ok : decodeIdentityKey sd.localIdentityPublic = .ok ⟨pk⟩ := by
      simp [decodeIdentityKey, hdes]; rfl
    rw [hdes, hdec_ok]
    dsimp only [CurvePubKeyResultOwn, LocalIkExactResultOwn, IdentityKeyAt, PublicKeyAt]
    sym_open_inv as ⟨pad7, _, hpad7, _⟩
    rcases list_len32_expand pk.bytes.toList_length with
      ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
       p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, hpk_eq⟩
    rw [hpk_eq, ptsToUninit_add (addr := rb.x8) (m := 33) (n := 23) (by decide)]
    have hin33 : (ptsToU8 (rb.sp - 80#64) .full 0#8 ∗
        ptsTo (rb.sp - 80#64 + 1#64) .full
          [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
           p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31]) =
        ptsTo (rb.sp - 80#64) .full
          [0#8, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
           p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31] := by
      dsimp only [ptsToU8]; change _ = ptsTo _ .full ([0#8] ++ _)
      rw [ptsTo_append (by simp)]; rfl
    sep_rw [Entails.of_eq hin33]
    refine reaches_mat_uninit (rb.sp - 80#64 + 72#64) 8 (by sep_frame; exact Entails.rfl) fun sc8 hsc8 => ?_
    rcases list_len8_expand hsc8 with ⟨s0, s1, s2, s3, s4, s5, s6, s7, rfl⟩
    refine reaches_mat_uninit (rb.x8 + 33#64) 23 (by sep_frame; exact Entails.rfl) fun pad23 hpad23 => ?_
    refine reaches_mat_uninit rb.x8 33 (by sep_frame; exact Entails.rfl) fun out33 hout33 => ?_
    rcases out33 with _ | ⟨oz, out32⟩; · simp at hout33
    rcases list_len32_expand (bs := out32) (by simp at hout33; omega) with
      ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15,
       o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31, rfl⟩
    sym_steps to 0x4c
    sym_chunk_steps (latch := false) to 0x54; norm_slice
    sym_chunk_steps (latch := false) to 0x64; norm_slice
    sym_chunk_steps (latch := false) to 0x68; norm_slice
    sym_chunk_steps (latch := false) to 0x6c; norm_slice
    sym_chunk_steps (latch := false) to 0x74; norm_slice
    sym_chunk_steps (latch := false) to 0x78; norm_slice
    sym_chunk_steps (latch := false) to 0x7c; norm_slice
    sym_chunk_steps (latch := false) to 0x80; norm_slice
    sym_chunk_steps (latch := false) to 0x84; norm_slice
    (try dsimp only)
    have hout33_eq : ptsTo rb.x8 .full
        [0#8, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
         p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31] =
        (ptsToU8 rb.x8 .full 0#8 ∗ ptsTo (rb.x8 + 1#64) .full
          [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
           p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31]) := by
      dsimp only [ptsToU8]; change ptsTo _ .full ([0#8] ++ _) = _
      rw [ptsTo_append (by simp)]; rfl
    dsimp only at hout33_eq
    sep_rw [Entails.of_eq hout33_eq]
    refine reaches_forget_ptsTo (rb.sp - 80#64) 33 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_forget_ptsTo (rb.sp - 80#64 + 33#64) 7 (by sep_frame; exact Entails.rfl) hpad7 ?_
    refine reaches_merge_uninit (rb.sp - 80#64) 33 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (rb.sp - 80#64 + 72#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
    sym_steps
    stack_frame join (rb.sp - 80#64)
    sym_stack_free
    sym_ret
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ pad23)
    sep_cancel <;> bv_omega
  · -- `.error .noKeyTypeIdentifier` (`tag = 7`)
    have hdec_err : decodeIdentityKey sd.localIdentityPublic = .error .noKeyTypeIdentifier := by
      simp [decodeIdentityKey, hdes]; rfl
    rw [hdes, hdec_err]; dsimp only [CurvePubKeyResultOwn]
    sym_open_inv as ⟨pad7, tail24, _, hpad7, htail24⟩
    have hle0 : ptsToU64 (rb.sp - 80#64 + 8#64) .full 0#64 =
        ptsTo (rb.sp - 80#64 + 8#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by
      have h0 : leBytes64 0#64 = [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by decide
      simp [ptsToU64, h0]
    sep_rw [Entails.of_eq hle0]
    sym_steps to 0xd4
    refine reaches_forget_ptsTo (rb.sp - 80#64) 1 (by (try dsimp only [ptsToU8]); sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_forget_ptsTo (rb.sp - 80#64 + 1#64) 7 (by sep_frame; exact Entails.rfl) hpad7 ?_
    refine reaches_forget_ptsTo (rb.sp - 80#64 + 8#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_merge_uninit (rb.sp - 80#64) 1 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb.sp - 80#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbErr
    refine Reaches.mono_pre (by sep_perm) (local_ik_err_tail block rb rbErr reqStack dq sd
      .noKeyTypeIdentifier 7 tail24 hpl hcode hdrop hsp ‹80 ≤ rb.sp.toNat› hstack112 hsret56
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hcs_try.d8_eq hcs_try.d9_eq hcs_try.d10_eq hcs_try.d11_eq
      hcs_try.d12_eq hcs_try.d13_eq hcs_try.d14_eq hcs_try.d15_eq
      ⟨by decide, by decide⟩ htail24)
  · -- `.error (.badKeyType t)` (`tag = 8`)
    have hdec_err : decodeIdentityKey sd.localIdentityPublic = .error (.badKeyType t) := by
      simp [decodeIdentityKey, hdes]; rfl
    rw [hdes, hdec_err]; dsimp only [CurvePubKeyResultOwn]
    sym_open_inv as ⟨pad7, tail30, _, hpad7, htail30⟩
    have h89 : ptsTo (rb.sp - 80#64 + 8#64) .full [1#8, t] =
        (ptsToU8 (rb.sp - 80#64 + 8#64) .full 1#8 ∗ ptsToU8 (rb.sp - 80#64 + 9#64) .full t) := by
      change ptsTo _ .full ([1#8] ++ [t]) = _
      rw [ptsTo_append (by simp)]; simp [BitVec.add_assoc, BitVec.reduceAdd]; rfl
    have hsplit30 : ptsTo (rb.sp - 80#64 + 10#64) .full tail30 =
        (ptsTo (rb.sp - 80#64 + 10#64) .full (tail30.take 6) ∗
         ptsTo (rb.sp - 80#64 + 16#64) .full (tail30.drop 6)) := by
      conv_lhs => rw [← List.take_append_drop 6 tail30]
      have h := ptsTo_append (addr := rb.sp - 80#64 + 10#64) (dq := .full)
        (bs1 := tail30.take 6) (bs2 := tail30.drop 6) (by simp [htail30])
      rwa [show (tail30.take 6).length = 6 by simp [htail30],
        show (rb.sp - 80#64 + 10#64) + BitVec.ofNat 64 6 = rb.sp - 80#64 + 16#64 by bv_omega] at h
    sep_rw [Entails.of_eq h89]; sep_rw [Entails.of_eq hsplit30]
    sym_steps to 0xd4
    refine reaches_forget_ptsTo (rb.sp - 80#64) 1 (by (try dsimp only [ptsToU8]); sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_forget_ptsTo (rb.sp - 80#64 + 1#64) 7 (by sep_frame; exact Entails.rfl) hpad7 ?_
    refine reaches_forget_ptsTo (rb.sp - 80#64 + 8#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_forget_ptsTo (rb.sp - 80#64 + 9#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_forget_ptsTo (rb.sp - 80#64 + 10#64) 6 (by sep_frame; exact Entails.rfl) (by simp [htail30]) ?_
    refine reaches_merge_uninit (rb.sp - 80#64) 1 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb.sp - 80#64) 8 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb.sp - 80#64) 9 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb.sp - 80#64) 10 6 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbErr
    refine Reaches.mono_pre (by sep_perm) (local_ik_err_tail block rb rbErr reqStack dq sd
      (.badKeyType t) 8 (tail30.drop 6) hpl hcode hdrop hsp ‹80 ≤ rb.sp.toNat› hstack112 hsret56
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hcs_try.d8_eq hcs_try.d9_eq hcs_try.d10_eq hcs_try.d11_eq
      hcs_try.d12_eq hcs_try.d13_eq hcs_try.d14_eq hcs_try.d15_eq
      ⟨by decide, by decide⟩ (by simp [htail30]))
  · -- `.error (.badKeyLength n)` (`tag = 9`)
    have hdec_err : decodeIdentityKey sd.localIdentityPublic = .error (.badKeyLength n) := by
      simp [decodeIdentityKey, hdes]; rfl
    rw [hdes, hdec_err]; dsimp only [CurvePubKeyResultOwn]
    sym_open_inv as ⟨pad7, tail16, _, hpad7, htail16⟩
    have h2_8 : ptsToU64 (rb.sp - 80#64 + 8#64) .full 2#64 =
        (ptsToU8 (rb.sp - 80#64 + 8#64) .full 2#8 ∗
         ptsToU8 (rb.sp - 80#64 + 9#64) .full 0#8 ∗
         ptsTo (rb.sp - 80#64 + 10#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by
      have h2 : leBytes64 2#64 = [2#8] ++ ([0#8] ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by decide
      dsimp only [ptsToU64, ptsToU8]; rw [h2, ptsTo_append (by simp), List.length_singleton,
        ptsTo_append (by simp), List.length_singleton]
      simp [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq h2_8]
    sym_steps to 0xd4
    have hmid24_eq : (ptsToU64 (rb.sp - 80#64 + 16#64) .full (BitVec.ofNat 64 n) ∗
        ptsTo (rb.sp - 80#64 + 24#64) .full tail16) =
        ptsTo (rb.sp - 80#64 + 16#64) .full (leBytes64 (BitVec.ofNat 64 n) ++ tail16) := by
      dsimp only [ptsToU64]
      have h := (ptsTo_append (addr := rb.sp - 80#64 + 16#64) (dq := .full)
        (bs1 := leBytes64 (BitVec.ofNat 64 n)) (bs2 := tail16) (by simp [htail16])).symm
      rwa [show (leBytes64 (BitVec.ofNat 64 n)).length = 8 by simp,
        show (rb.sp - 80#64 + 16#64) + BitVec.ofNat 64 8 = rb.sp - 80#64 + 24#64 by bv_omega] at h
    sep_rw [Entails.of_eq hmid24_eq]
    refine reaches_forget_ptsTo (rb.sp - 80#64) 1 (by (try dsimp only [ptsToU8]); sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_forget_ptsTo (rb.sp - 80#64 + 1#64) 7 (by sep_frame; exact Entails.rfl) hpad7 ?_
    refine reaches_forget_ptsTo (rb.sp - 80#64 + 8#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_forget_ptsTo (rb.sp - 80#64 + 9#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_forget_ptsTo (rb.sp - 80#64 + 10#64) 6 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_merge_uninit (rb.sp - 80#64) 1 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb.sp - 80#64) 8 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb.sp - 80#64) 9 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb.sp - 80#64) 10 6 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbErr
    refine Reaches.mono_pre (by sep_perm) (local_ik_err_tail block rb rbErr reqStack dq sd
      (.badKeyLength n) 9 (leBytes64 (BitVec.ofNat 64 n) ++ tail16)
      hpl hcode hdrop hsp ‹80 ≤ rb.sp.toNat› hstack112 hsret56
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hcs_try.d8_eq hcs_try.d9_eq hcs_try.d10_eq hcs_try.d11_eq
      hcs_try.d12_eq hcs_try.d13_eq hcs_try.d14_eq hcs_try.d15_eq
      ⟨by decide, by decide⟩ (by simp [htail16]))

theorem session_state_local_ik_exact_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 112 ≤ stackNeed := by omega)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr sessionStateLocalIkSym) ctx
      (sessionStateLocalIkExactSpec pl block sretPtr selfPtr dq sd stackNeed) := by
  rw [show pl.symAddr sessionStateLocalIkSym = _ from hpl.sym_08]
  exact session_state_local_ik_exact_atom_ok block sretPtr selfPtr dq sd stackNeed
    hpl hcore hsess hdrop hlog hsn hlog_align hlog_bnd

theorem session_state_local_ik_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hok : ∃ ik, decodeIdentityKey sd.localIdentityPublic = .ok ik)
    (hsretAl : sretPtr.toNat % 8 = 0)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 112 ≤ stackNeed := by omega)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr sessionLocalIkAtom.id) ctx
      (sessionStateLocalIkSpec block sretPtr selfPtr dq sd stackNeed) := by
  rcases hok with ⟨ik, hik⟩
  have hex := session_state_local_ik_exact_atom_ok (onExit := onExit) block sretPtr selfPtr dq sd stackNeed
    hpl hcore hsess hdrop hlog hsn hlog_align hlog_bnd
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hex rb cap hsp hcap))
  · dsimp only [sessionStateLocalIkSpec, sessionStateLocalIkExactSpec]
    sep_cancel
    rcases ‹_ ∧ _› with ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, hsretAl, h3, h4⟩
  · intro pc'; dsimp only [sessionStateLocalIkSpec, sessionStateLocalIkExactSpec]
    rw [hik]; dsimp only [LocalIkExactResultOwn, LocalIkResultOwn]; exact Entails.rfl

theorem session_state_local_ik_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hok : ∃ ik, decodeIdentityKey sd.localIdentityPublic = .ok ik)
    (hsretAl : sretPtr.toNat % 8 = 0)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 112 ≤ stackNeed := by omega)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr sessionStateLocalIkSym) ctx
      (sessionStateLocalIkSpec block sretPtr selfPtr dq sd stackNeed) := by
  rw [show pl.symAddr sessionStateLocalIkSym = _ from hpl.sym_08]
  exact session_state_local_ik_atom_ok block sretPtr selfPtr dq sd stackNeed
    hok hsretAl hpl hcore hsess hdrop hlog hsn hlog_align hlog_bnd

end LibsignalBinary.Proofs.Protocol.SessionBuild2
