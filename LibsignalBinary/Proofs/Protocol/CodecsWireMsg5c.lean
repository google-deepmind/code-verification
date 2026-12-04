/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmacInit -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims

/-!
# `SignalMessage::new` Output Assembly & Cleanup Epilogue (`+0x578..+0x628`, `Protocol.CodecsWireMsg5c`)

Defines `smNewStackNeed` (`6144 + max mallocStackNeed freeStackNeed`), shared packing helpers, and
proves the `0-sorry` symbolic execution `sm_new_epilogue_from_578_ok` assembling the 120-byte
`SignalMessageResultOwn` at `sretPtr` and freeing temporary buffers (including the `+0x608` tail
jump `b ___rust_dealloc`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option linter.unusedTactic false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches
  CalleeSavedPreserved CodeAtomLoaded StackBelow emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64
  ptsToUninit ptsTo_append ptsToUninit_add sepConj_mono_right
  sepExists sepExists_intro sepExists_mono pure_sepConj_intro_left pure_sepConj_elim_left)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress PublicKey IdentityKey SignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord
  RustBoxSliceOwn OptBoxSliceOwn RustVecU8Own PublicKeyAt
  SignalMessageOwn SignalMessageResultOwn)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (bytes32_chunks2 reaches_bupd_frame
  ptsTo_demote_eq ptsTo_merge_at reachesAt_reg bind_reaches_frame' Simd8Eq simd_ch csp_of_keep)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (signalMessageNewAtom
  signalMessageNewPhysNeed signalMessageNewSlotsNeed)

attribute [local simp] freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30

private theorem cmn1_false_of_lt63 {n : Nat} (hlt : n < 2 ^ 63) :
    (BitVec.ofNat 64 n + 1#64 == 0#64) = false := by
  rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]; intro heq
  have ht := congrArg BitVec.toNat heq
  have hlt64 : n < 2 ^ 64 := by omega
  have hlt64' : n + 1 < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64,
      show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt hlt64', show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
  omega

/-- Concrete stack budget for `P032` `SignalMessage::new` (`416`-byte frame + `compute_mac`'s
`496 + max 4640 (max (32 + mallocStackNeed) freeStackNeed)` ≤ `6144 + max mallocStackNeed freeStackNeed`). -/
@[expose] def smNewStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  6144 + Nat.max m.mallocStackNeed m.freeStackNeed

/-! ## 1. Framing, Tail-Call, & Ownership Packing Helpers -/

private class HasRegsOwn (S : SepProp) (r : outParam MachineRegs) : Prop where
private instance (r : MachineRegs) : HasRegsOwn (regsOwn r) r := ⟨⟩
private instance (priority := 100) {A B : SepProp} {r : MachineRegs} [HasRegsOwn A r] :
    HasRegsOwn (A ∗ B) r := ⟨⟩
private instance (priority := 50) {A B : SepProp} {r : MachineRegs} [HasRegsOwn B r] :
    HasRegsOwn (A ∗ B) r := ⟨⟩

private theorem with_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Q : SepProp} {r : MachineRegs} [HasRegsOwn Q r] {post : BitVec 64 → SepProp}
    (hk : let _ := r; Reaches onExit pc Q post) :
    Reaches onExit pc Q post := hk

theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hf : R ⊢ ⌜False⌝) :
    Reaches onExit pc R post :=
  Reaches.mono_pre (Entails.trans hf (Carbon.false_elim (⌜False⌝ ∗ emp))) (Reaches.pure_left False.elim)

private theorem reaches_mat_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ pad : List (BitVec 8), pad.length = len → Reaches onExit pc (ptsTo addr .full pad ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.materialize_uninit addr len hk)

private def freeNoRefundSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req pa sa sn : Nat) : AbiSpec where
  stackNeed := sn
  pre := fun rb => ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap pa sa
  post := fun _ _ => heap pa sa

@[local simp] private theorem freeNoRefundSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) :
    (freeNoRefundSpec heap block ptr req pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[local simp] private theorem freeNoRefundSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) :
    (freeNoRefundSpec heap block ptr req pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem dealloc_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (req pa sa : Nat)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq (spec := freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)
  dsimp only [freeBlockBudgetSpec, freeNoRefundSpec]
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

private theorem reaches_of_abiCallOk_frame {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx F P₀ P : SepProp} {spec : AbiSpec} (rb0 rb : MachineRegs) {cap : Nat}
    {Q : MachineRegs → SepProp}
    (hok : AbiCallOk onExit entry ctx spec)
    (hperm : P₀ ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb0.sp cap ∗ P)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_eq : rb.sp = rb0.sp) (hx30_eq : rb.x30 = rb0.x30)
    (hcs0 : CalleeSavedPreserved rb0 rb)
    (hneed : spec.stackNeed ≤ cap)
    (hpre : P ⊢ spec.pre rb ∗ F)
    (hpost : ∀ rb', CalleeSavedPreserved rb rb' → spec.post rb rb' ∗ F ⊢ Q rb') :
    Reaches onExit entry P₀
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗ Q rb') := by
  have hf := (AbiCallOk.frame F hok) rb cap hsp hneed
  dsimp only [AbiSpec.frame] at hf
  rw [hsp_eq, hx30_eq] at hf
  refine Reaches.mono_pre (Entails.trans hperm
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hpre)))) ?_
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' => ?_)) hf
  refine pure_sepConj_elim_left fun hcs =>
    pure_sepConj_intro_left (CalleeSavedPreserved.trans hcs0 hcs) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (hpost rb' hcs))

theorem u64_pair_eq (addr v0 v1 : BitVec 64) (_hb : addr.toNat + 16 ≤ 2 ^ 64) :
    (ptsToU64 addr .full v0 ∗ ptsToU64 (addr + 8#64) .full v1) =
      ptsTo addr .full (leBytes64 v0 ++ leBytes64 v1) := by
  unfold ptsToU64
  conv_rhs => rw [ptsTo_append (by simp [Carbon.Pure.leBytes64_length]), Carbon.Pure.leBytes64_length]

theorem u32_pair_eq (addr : BitVec 64) (v0 v1 : BitVec 32) (_hb : addr.toNat + 8 ≤ 2 ^ 64) :
    (ptsToU32 addr .full v0 ∗ ptsToU32 (addr + 4#64) .full v1) =
      ptsTo addr .full (leBytes32 v0 ++ leBytes32 v1) := by
  unfold ptsToU32
  conv_rhs => rw [ptsTo_append (by simp [Carbon.Pure.leBytes32_length]), Carbon.Pure.leBytes32_length]

theorem demote_u64_3 (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit p 24 := by
  unfold ptsToU64
  have hm16 : (ptsTo (p + 8#64) .full (leBytes64 w1) ∗ ptsTo (p + 16#64) .full (leBytes64 w2)) =
      ptsTo (p + 8#64) .full (leBytes64 w1 ++ leBytes64 w2) := by
    conv_rhs => rw [ptsTo_append (by simp [Carbon.Pure.leBytes64_length]), Carbon.Pure.leBytes64_length]
    rw [show (p + 8#64) + 8#64 = p + 16#64 by bv_omega]
  have hm24 : (ptsTo p .full (leBytes64 w0) ∗ ptsTo (p + 8#64) .full (leBytes64 w1 ++ leBytes64 w2)) =
      ptsTo p .full (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)) := by
    conv_rhs => rw [ptsTo_append (by simp [Carbon.Pure.leBytes64_length]), Carbon.Pure.leBytes64_length]
  rw [hm16, hm24]; exact ptsTo_demote_eq p _ (by simp [Carbon.Pure.leBytes64_length])

theorem demote_u64_tail (p w : BitVec 64) (tail : List (BitVec 8)) (n : Nat)
    (htail : tail.length + 8 = n) (_hn : n ≤ 2 ^ 64 := by decide) :
    (ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full tail) ⊢ |==> ptsToUninit p n := by
  unfold ptsToU64
  have hm : (ptsTo p .full (leBytes64 w) ∗ ptsTo (p + 8#64) .full tail) =
      ptsTo p .full (leBytes64 w ++ tail) := by
    conv_rhs => rw [ptsTo_append (by simp [Carbon.Pure.leBytes64_length]; omega), Carbon.Pure.leBytes64_length]
  rw [hm]; exact ptsTo_demote_eq p _ (by simp [Carbon.Pure.leBytes64_length]; omega)

private theorem uninit_120_split (p : BitVec 64) (_hb : p.toNat + 120 ≤ 2 ^ 64) :
    ptsToUninit p 120 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
       ptsToUninit (p + 48#64) 8 ∗ ptsToUninit (p + 56#64) 16 ∗ ptsToUninit (p + 72#64) 16 ∗
       ptsToUninit (p + 88#64) 16 ∗ ptsToUninit (p + 104#64) 8 ∗
       ptsToUninit (p + 112#64) 1 ∗ ptsToUninit (p + 113#64) 7) := by
  rw [ptsToUninit_add (addr := p) (m := 16) (n := 104) (by omega),
      ptsToUninit_add (addr := p + 16#64) (m := 16) (n := 88) (by bv_omega),
      ptsToUninit_add (addr := p + 16#64 + 16#64) (m := 16) (n := 72) (by bv_omega),
      ptsToUninit_add (addr := p + 16#64 + 16#64 + 16#64) (m := 8) (n := 64) (by bv_omega),
      ptsToUninit_add (addr := p + 16#64 + 16#64 + 16#64 + 8#64) (m := 16) (n := 48) (by bv_omega),
      ptsToUninit_add (addr := p + 16#64 + 16#64 + 16#64 + 8#64 + 16#64) (m := 16) (n := 32) (by bv_omega),
      ptsToUninit_add (addr := p + 16#64 + 16#64 + 16#64 + 8#64 + 16#64 + 16#64) (m := 16) (n := 16) (by bv_omega),
      ptsToUninit_add (addr := p + 16#64 + 16#64 + 16#64 + 8#64 + 16#64 + 16#64 + 16#64) (m := 8) (n := 8) (by bv_omega),
      ptsToUninit_add (addr := p + 16#64 + 16#64 + 16#64 + 8#64 + 16#64 + 16#64 + 16#64 + 8#64) (m := 1) (n := 7) (by bv_omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem pack_pq_vec (block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64)
    (pqMsg : List (BitVec 8))
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (h63 : pqMsg.length < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + pqMsg.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 pqMsg.length) ∗
      ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
      if pqMsg.length = 0 then emp else ptsTo bufPtr .full pqMsg ∗ block bufPtr pqMsg.length) ⊢
    RustVecU8Own block hdrPtr .full pqMsg := by
  dsimp only [RustVecU8Own]
  refine Entails.trans ?_ (sepExists_intro _ pqMsg.length)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hhdr, Nat.le_refl _, h63, hne, hbnd⟩ ?_
  by_cases hz : pqMsg.length = 0
  · simp only [hz, ↓reduceIte]; sep_cancel
  · simp only [hz, ↓reduceIte, Nat.sub_self, Carbon.ptsToUninit_zero, Carbon.emp_sepConj]; sep_cancel

private theorem pack_box_slice (block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64)
    (bs : List (BitVec 8))
    (hhdr : hdrPtr.toNat + 16 ≤ 2 ^ 64) (h63 : bs.length < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full bufPtr ∗
      ptsToU64 (hdrPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      if bs.length = 0 then emp else ptsTo bufPtr .full bs ∗ block bufPtr bs.length) ⊢
    RustBoxSliceOwn block hdrPtr .full bs := by
  dsimp only [RustBoxSliceOwn]
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hhdr, h63, hne, hbnd⟩ ?_
  by_cases hz : bs.length = 0 <;> simp only [hz, ↓reduceIte] <;> sep_cancel

/-- Address payload at `+0x578` of `SignalMessage::new` (`Option<Box<[u8]>>` words `w0, w1`). -/
@[expose] def AddrOutPayload (block : BitVec 64 → Nat → SepProp) (w0 w1 : BitVec 64)
    (opt : Option (List (BitVec 8))) : SepProp :=
  match opt with
  | none => ⌜w0 = 0#64⌝
  | some bs =>
    ⌜bs.length = 36 ∧ w0 ≠ 0#64 ∧ w0.toNat + 36 ≤ 2 ^ 64 ∧ w1 = 36#64⌝ ∗
    ptsTo w0 .full bs ∗ block w0 36

private theorem pack_opt_addrs (block : BitVec 64 → Nat → SepProp) (hdrPtr w0 w1 : BitVec 64)
    (opt : Option (List (BitVec 8))) (hhdr : hdrPtr.toNat + 16 ≤ 2 ^ 64) :
    (ptsTo hdrPtr .full (leBytes64 w0 ++ leBytes64 w1) ∗ AddrOutPayload block w0 w1 opt) ⊢
    OptBoxSliceOwn block hdrPtr .full opt := by
  rw [← u64_pair_eq hdrPtr w0 w1 hhdr]
  cases opt with
  | none =>
    dsimp only [AddrOutPayload, OptBoxSliceOwn, ptsToU64]
    refine Entails.trans (Entails.of_eq (by sep_perm : _ =
        ⌜w0 = 0#64⌝ ∗ (ptsTo hdrPtr .full (leBytes64 w0) ∗ ptsTo (hdrPtr + 8#64) .full (leBytes64 w1)))) ?_
    refine pure_sepConj_elim_left fun hw0 => ?_; subst hw0
    refine Entails.trans ?_ (sepExists_intro _ (leBytes64 w1))
    exact pure_sepConj_intro_left ⟨hhdr, Carbon.Pure.leBytes64_length w1⟩ (by sep_cancel)
  | some bs =>
    dsimp only [AddrOutPayload, OptBoxSliceOwn]
    rw [Carbon.sepConj_assoc]
    refine Entails.trans (Entails.of_eq (by sep_perm : _ =
        ⌜bs.length = 36 ∧ w0 ≠ 0#64 ∧ w0.toNat + 36 ≤ 2 ^ 64 ∧ w1 = 36#64⌝ ∗
          (ptsToU64 hdrPtr .full w0 ∗ ptsToU64 (hdrPtr + 8#64) .full w1 ∗
            ptsTo w0 .full bs ∗ block w0 36))) ?_
    refine pure_sepConj_elim_left fun ⟨h36, hne, hbnd, hw1⟩ => ?_
    subst hw1
    have h63 : bs.length < 2 ^ 63 := by omega
    have hp := pack_box_slice block hdrPtr w0 bs hhdr h63 hne (by rw [h36]; exact hbnd)
    rw [h36] at hp; simp only [show ¬(36 = 0) by decide, ↓reduceIte] at hp
    exact hp

/-! ## 2. `+0x578..+0x628` `SignalMessageResultOwn` Assembly & Cleanup Epilogue -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- Executes `+0x578..+0x628` of `P032` `SignalMessage::new` (`0-sorry`). -/
theorem sm_new_epilogue_from_578_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (ver : BitVec 8) (macKey : BitVec 256) (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (srkPtr ctPtr localIkPtr remoteIkPtr macKeyPtr pqMsgPtr
      outPtr ctBoxPtr pqVecPtr addrW0 addrW1 rkPtr ctTmpPtr pqTmpPtr : BitVec 64)
    (dqSrk : Dfrac) (pa sa physAvail slotsAvail : Nat) (restPost : SepProp) (rb r578 : MachineRegs)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded signalMessageNewAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp : rb.sp.toNat % 16 = 0) (h416 : 416 ≤ rb.sp.toNat)
    (hsret120 : rb.x8.toNat + 120 ≤ 2 ^ 64)
    (hct63 : ct.length < 2 ^ 63) (hpq63 : pqMsg.length < 2 ^ 63)
    (hser63 : (SignalMessage.new F protoSignalCodec ver macKey serializedAddrs srk counter prevCounter
      ct localIk remoteIk pqMsg).serialized.length < 2 ^ 63)
    (hserPos : 0 < (SignalMessage.new F protoSignalCodec ver macKey serializedAddrs srk counter prevCounter
      ct localIk remoteIk pqMsg).serialized.length)
    (houtNe : outPtr ≠ 0#64)
    (houtBnd : outPtr.toNat + (SignalMessage.new F protoSignalCodec ver macKey serializedAddrs srk
      counter prevCounter ct localIk remoteIk pqMsg).serialized.length ≤ 2 ^ 64)
    (hctBoxNe : ctBoxPtr ≠ 0#64) (hctBoxBnd : ctBoxPtr.toNat + ct.length ≤ 2 ^ 64)
    (hpqVecNe : pqVecPtr ≠ 0#64) (hpqVecBnd : pqVecPtr.toNat + pqMsg.length ≤ 2 ^ 64)
    (hrkNe : rkPtr ≠ 0#64) (hctTmpNe : ctTmpPtr ≠ 0#64) (hpqTmpNe : pqMsg.length ≠ 0 → pqTmpPtr ≠ 0#64)
    (hpa : physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ pa)
    (hsa : slotsAvail - signalMessageNewSlotsNeed ≤ sa)
    (hr_sp : r578.sp = rb.sp - 416#64) (hr_fp : r578.x29 = (rb.sp - 416#64) + 320#64)
    (hr_0 : r578.x0 = addrW0) (hr_19 : r578.x19 = BitVec.ofNat 64 ct.length)
    (hr_20 : r578.x20 = addrW1) (hr_21 : r578.x21 = 33#64)
    (hr_23 : r578.x23 = pqVecPtr) (hr_24 : r578.x24 = rb.x8)
    (hr_25 : r578.x25 = ctBoxPtr) (hr_26 : r578.x26 = outPtr)
    (hr_27 : r578.x27 = BitVec.ofNat 64 pqMsg.length)
    (hr_28 : r578.x28 = BitVec.ofNat 64 (SignalMessage.new F protoSignalCodec ver macKey
      serializedAddrs srk counter prevCounter ct localIk remoteIk pqMsg).serialized.length)
    (hsimd578 : Simd8Eq r578 rb) :
    let sp := rb.sp - 416#64
    let stackRem := smNewStackNeed m - 416
    let sm := SignalMessage.new F protoSignalCodec ver macKey serializedAddrs srk
      counter prevCounter ct localIk remoteIk pqMsg
    Reaches onExit (pl.atomAddr signalMessageNewAtom.id + 0x578#64)
      (ctx ∗ regsOwn r578 ∗ StackBelow sp stackRem ∗
        ptsToUninit rb.x8 120 ∗ PublicKeyAt srkPtr dqSrk srk ∗
        ptsTo outPtr .full sm.serialized ∗ m.Block outPtr sm.serialized.length ∗
        (if ct.length = 0 then emp else ptsTo ctBoxPtr .full ct ∗ m.Block ctBoxPtr ct.length) ∗
        (if pqMsg.length = 0 then emp else ptsTo pqVecPtr .full pqMsg ∗ m.Block pqVecPtr pqMsg.length) ∗
        AddrOutPayload m.Block addrW0 addrW1 serializedAddrs ∗
        ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
        (if ct.length = 0 then emp else ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length) ∗
        (if pqMsg.length = 0 then emp else ptsTo pqTmpPtr .full pqMsg ∗ m.Block pqTmpPtr pqMsg.length) ∗
        ptsToUninit sp 8 ∗ ptsToU64 (sp + 8#64) .full rkPtr ∗ ptsToU64 (sp + 16#64) .full ctPtr ∗
        ptsToU64 (sp + 24#64) .full pqTmpPtr ∗
        ptsTo (sp + 32#64) .full (leBytes32 counter ++ leBytes32 prevCounter) ∗
        ptsToU64 (sp + 40#64) .full srkPtr ∗
        ptsTo (sp + 48#64) .full (leBytes64 localIkPtr ++ leBytes64 remoteIkPtr) ∗
        ptsToU64 (sp + 64#64) .full macKeyPtr ∗ ptsToU64 (sp + 72#64) .full ctTmpPtr ∗
        ptsToUninit (sp + 80#64) 4 ∗ ptsToU32 (sp + 84#64) .full (ver.zeroExtend 32) ∗
        ptsToU64 (sp + 88#64) .full pqMsgPtr ∗
        ptsToU64 (sp + 96#64) .full (if pqMsg.isEmpty then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length) ∗
        ptsToUninit (sp + 104#64) 216 ∗
        ptsTo (sp + 320#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (sp + 336#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
        ptsTo (sp + 352#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
        ptsTo (sp + 368#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
        ptsTo (sp + 384#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo (sp + 400#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        restPost ∗ m.Heap pa sa)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (smNewStackNeed m) ∗
        (∃ₛ pa' sa' : Nat,
          ⌜physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ pa' ∧
            slotsAvail - signalMessageNewSlotsNeed ≤ sa'⌝ ∗
          SignalMessageResultOwn m.Block rb.x8 .full (.ok (sm, serializedAddrs)) ∗
          PublicKeyAt srkPtr dqSrk srk ∗ restPost ∗ m.Heap pa' sa')) := by
  dsimp only []
  have v5bc := hpl.no_veneers signalMessageNewAtom.id 0x5bc
  have v5d4 := hpl.no_veneers signalMessageNewAtom.id 0x5d4
  have v608 := hpl.no_veneers signalMessageNewAtom.id 0x608
  have hsp_lt := rb.sp.isLt
  have hsp16 : (rb.sp - 416#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h416)]
    change (rb.sp.toNat - 416) % 16 = 0; omega
  have hfree_rem : m.freeStackNeed ≤ smNewStackNeed m - 416 := by
    unfold smNewStackNeed; simp only [Nat.max_def]; repeat (split <;> try omega)
  have hfree_full : m.freeStackNeed ≤ smNewStackNeed m := by
    unfold smNewStackNeed; simp only [Nat.max_def]; repeat (split <;> try omega)
  have h416_need : 416 ≤ smNewStackNeed m := by unfold smNewStackNeed; omega
  let sm := SignalMessage.new F protoSignalCodec ver macKey serializedAddrs srk
    counter prevCounter ct localIk remoteIk pqMsg
  have hr578 : r578 = { r578 with
      sp := rb.sp - 416#64, x29 := (rb.sp - 416#64) + 320#64,
      x0 := addrW0, x19 := BitVec.ofNat 64 ct.length, x20 := addrW1, x21 := 33#64,
      x23 := pqVecPtr, x24 := rb.x8, x25 := ctBoxPtr, x26 := outPtr,
      x27 := BitVec.ofNat 64 pqMsg.length, x28 := BitVec.ofNat 64 sm.serialized.length } := by
    cases r578
    subst hr_sp hr_fp hr_0 hr_19 hr_20 hr_21 hr_23 hr_24 hr_25 hr_26 hr_27 hr_28; rfl
  conv in (regsOwn r578) => rw [hr578]
  rw [uninit_120_split rb.x8 hsret120]
  refine reaches_mat_uninit (rb.x8 + 113#64) 7 (by sep_cancel; exact Entails.rfl) fun pad7 hpad7 => ?_
  sep_rw [show PublicKeyAt srkPtr dqSrk srk ⊢ _ by unfold PublicKeyAt; exact Entails.rfl]
  sym_open_inv as ⟨hsrk32⟩
  have hsrkBs32 : srk.bytes.toList.length = 32 := srk.bytes.toList_length
  have hsrkSplit : ptsTo srkPtr dqSrk srk.bytes.toList =
      (ptsTo srkPtr dqSrk (leBytes128 (word128OfBytesLE srk.bytes.toList 0)) ∗
        ptsTo (srkPtr + 16#64) dqSrk (leBytes128 (word128OfBytesLE srk.bytes.toList 16))) := by
    conv_lhs => rw [bytes32_chunks2 srk.bytes.toList hsrkBs32]
    rw [ptsTo_append (by simp [Carbon.Pure.leBytes128_length]), Carbon.Pure.leBytes128_length]
  sep_rw [Entails.of_eq hsrkSplit]
  dsimp only [ptsToU32, ptsToU64]; sym_block to 0x5ac
  have hsrkOut : (ptsTo (rb.x8 + 56#64) .full (leBytes128 (word128OfBytesLE srk.bytes.toList 0)) ∗
        ptsTo (rb.x8 + 72#64) .full (leBytes128 (word128OfBytesLE srk.bytes.toList 16))) ⊢
      PublicKeyAt (rb.x8 + 56#64) .full srk := by
    rw [show rb.x8 + 72#64 = (rb.x8 + 56#64) + 16#64 by bv_omega,
        ptsTo_merge_at (rb.x8 + 56#64) .full _ _ 16 (Carbon.Pure.leBytes128_length _)
          (by rw [Carbon.Pure.leBytes128_length]; bv_omega),
        ← bytes32_chunks2 srk.bytes.toList hsrkBs32]
    exact pure_sepConj_intro_left (by bv_omega) Entails.rfl
  have hsrkRefold : (ptsTo srkPtr dqSrk (leBytes128 (word128OfBytesLE srk.bytes.toList 0)) ∗
        ptsTo (srkPtr + 16#64) dqSrk (leBytes128 (word128OfBytesLE srk.bytes.toList 16))) ⊢
      PublicKeyAt srkPtr dqSrk srk := by
    rw [← hsrkSplit]; exact pure_sepConj_intro_left hsrk32 Entails.rfl
  rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 ver) = ver by ext i _; simp]
  sep_rw [hsrkRefold, hsrkOut,
    pack_opt_addrs m.Block (rb.x8 + 88#64) addrW0 addrW1 serializedAddrs (by bv_omega),
    ← u64_pair_eq rb.x8 (BitVec.ofNat 64 pqMsg.length) pqVecPtr (by bv_omega),
    ← u64_pair_eq (rb.x8 + 16#64) (BitVec.ofNat 64 pqMsg.length) ctBoxPtr (by bv_omega),
    ← u64_pair_eq (rb.x8 + 32#64) (BitVec.ofNat 64 ct.length) outPtr (by bv_omega),
    ← u32_pair_eq (rb.x8 + 104#64) counter prevCounter (by bv_omega)]
  rw [show (rb.x8 + 16#64) + 8#64 = rb.x8 + 24#64 by bv_omega,
      show (rb.x8 + 32#64) + 8#64 = rb.x8 + 40#64 by bv_omega,
      show rb.x8 + 32#64 = (rb.x8 + 24#64) + 8#64 by bv_omega,
      show rb.x8 + 48#64 = (rb.x8 + 40#64) + 8#64 by bv_omega,
      show (rb.x8 + 104#64) + 4#64 = rb.x8 + 108#64 by bv_omega]
  have hpSer := pack_box_slice m.Block (rb.x8 + 40#64) outPtr sm.serialized
    (by bv_omega) hser63 houtNe houtBnd
  simp only [show ¬(sm.serialized.length = 0) by dsimp only [sm]; omega, ↓reduceIte] at hpSer
  dsimp only [ptsToU64] at hpSer
  have hpCt := pack_box_slice m.Block (rb.x8 + 24#64) ctBoxPtr ct (by bv_omega) hct63 hctBoxNe hctBoxBnd
  dsimp only [ptsToU64] at hpCt
  have hpPq := pack_pq_vec m.Block rb.x8 pqVecPtr pqMsg (by bv_omega) hpq63 hpqVecNe hpqVecBnd
  dsimp only [ptsToU64] at hpPq
  sep_rw [hpPq, hpCt, hpSer]
  have hsmRes : (RustVecU8Own m.Block rb.x8 .full pqMsg ∗
      RustBoxSliceOwn m.Block (rb.x8 + 24#64) .full ct ∗
      RustBoxSliceOwn m.Block (rb.x8 + 40#64) .full sm.serialized ∗
      PublicKeyAt (rb.x8 + 56#64) .full srk ∗
      OptBoxSliceOwn m.Block (rb.x8 + 88#64) .full serializedAddrs ∗
      ptsToU32 (rb.x8 + 104#64) .full counter ∗
      ptsToU32 (rb.x8 + 108#64) .full prevCounter ∗
      ptsTo (rb.x8 + 112#64) .full [ver] ∗
      ptsTo (rb.x8 + 113#64) .full pad7) ⊢
      SignalMessageResultOwn m.Block rb.x8 .full (.ok (sm, serializedAddrs)) := by
    dsimp only [SignalMessageResultOwn, SignalMessageOwn, sm, SignalMessage.new, ptsToU8, ptsToU32]
    refine Entails.trans ?_ (sepExists_intro _ pad7)
    refine pure_sepConj_intro_left ⟨hsret120, hpad7⟩ ?_; sep_cancel
  dsimp only [ptsToU32] at hsmRes; sep_rw [hsmRes]
  sym_branch; sym_block to 0x5bc
  refine reaches_bupd_frame (ptsTo_demote_eq rkPtr srk.serialize
    (show srk.serialize.length = 33 by simp [PublicKey.serialize, hsrkBs32])) (by sep_perm) ?_
  sym_call (dealloc_no_refund_ok m rkPtr 33 pa sa hpl hrt hm)
  have hsimd := simd_ch hcs hsimd578
  let mid5d8 : SepProp := ∃ₛ r5d8 : MachineRegs,
    ⌜r5d8.sp = rb.sp - 416#64 ∧ r5d8.x20 = pqTmpPtr ∧ Simd8Eq r5d8 rb⌝ ∗
    ctx ∗ regsOwn r5d8 ∗ StackBelow (rb.sp - 416#64) (smNewStackNeed m - 416) ∗
    SignalMessageResultOwn m.Block rb.x8 .full (.ok (sm, serializedAddrs)) ∗
    PublicKeyAt srkPtr dqSrk srk ∗
    (if pqMsg.length = 0 then emp else ptsTo pqTmpPtr .full pqMsg ∗ m.Block pqTmpPtr pqMsg.length) ∗
    ptsToUninit (rb.sp - 416#64) 8 ∗
    ptsTo ((rb.sp - 416#64) + 8#64) .full (leBytes64 rkPtr) ∗
    ptsTo ((rb.sp - 416#64) + 16#64) .full (leBytes64 ctPtr) ∗
    ptsTo ((rb.sp - 416#64) + 24#64) .full (leBytes64 pqTmpPtr) ∗
    ptsTo ((rb.sp - 416#64) + 32#64) .full (leBytes32 counter ++ leBytes32 prevCounter) ∗
    ptsTo ((rb.sp - 416#64) + 40#64) .full (leBytes64 srkPtr) ∗
    ptsTo ((rb.sp - 416#64) + 48#64) .full (leBytes64 localIkPtr ++ leBytes64 remoteIkPtr) ∗
    ptsTo ((rb.sp - 416#64) + 64#64) .full (leBytes64 macKeyPtr) ∗
    ptsTo ((rb.sp - 416#64) + 72#64) .full (leBytes64 ctTmpPtr) ∗
    ptsToUninit ((rb.sp - 416#64) + 80#64) 4 ∗
    ptsTo ((rb.sp - 416#64) + 84#64) .full (leBytes32 (ver.zeroExtend 32)) ∗
    ptsTo ((rb.sp - 416#64) + 88#64) .full (leBytes64 pqMsgPtr) ∗
    ptsTo ((rb.sp - 416#64) + 96#64) .full
      (leBytes64 (if pqMsg.isEmpty then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length)) ∗
    ptsToUninit ((rb.sp - 416#64) + 104#64) 216 ∗
    ptsTo ((rb.sp - 416#64) + 320#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
    ptsTo ((rb.sp - 416#64) + 336#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
    ptsTo ((rb.sp - 416#64) + 352#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
    ptsTo ((rb.sp - 416#64) + 368#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
    ptsTo ((rb.sp - 416#64) + 384#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
    ptsTo ((rb.sp - 416#64) + 400#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
    restPost ∗ m.Heap pa sa
  refine bind_reaches_frame' (pl.atomAddr signalMessageNewAtom.id + 0x5d8#64) emp mid5d8
    (Carbon.emp_sepConj _).symm ?_ ?_
  · dsimp only [mid5d8]
    by_cases hct0 : ct.length = 0
    · simp only [hct0, ↓reduceIte]; sym_block to 0x5c8; sym_branch
      apply reachesAt_reg
      · exact ⟨rfl, rfl, hsimd⟩
      · sep_frame
    · have hctBvNe : BitVec.ofNat 64 ct.length ≠ 0#64 := by
        intro heq; have ht := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            show (0#64 : BitVec 64).toNat = 0 from rfl] at ht; exact hct0 ht
      simp only [hct0, ↓reduceIte]; sym_block to 0x5c8; sym_branch hcbzCt
      · exfalso; simp only [beq_iff_eq] at hcbzCt; exact hctBvNe hcbzCt
      · sym_block to 0x5d4
        refine reaches_bupd_frame (ptsTo_demote_eq ctTmpPtr ct rfl) (by sep_perm) ?_
        sym_call (dealloc_no_refund_ok m ctTmpPtr ct.length pa sa hpl hrt hm)
        have hsimd := simd_ch hcs hsimd
        apply reachesAt_reg
        · exact ⟨rfl, rfl, hsimd⟩
        · sep_frame
  · dsimp only [mid5d8]
    refine Reaches.conseq (Entails.of_eq (Carbon.sepConj_emp _)) (fun _ => Entails.rfl) ?_
    refine Reaches.exists_left fun r5d8 => ?_
    refine Reaches.pure_left fun ⟨h5d8_sp, h5d8_20, hsimd5d8⟩ => ?_
    have hr5d8 : r5d8 = { r5d8 with sp := rb.sp - 416#64, x20 := pqTmpPtr } := by
      cases r5d8; subst h5d8_sp h5d8_20; rfl
    conv in (regsOwn r5d8) => rw [hr5d8]
    cases hpqE : pqMsg.isEmpty
    · have hpqNe0 : pqMsg.length ≠ 0 := by cases pqMsg with | nil => simp at hpqE | cons _ _ => simp
      simp only [Bool.false_eq_true, hpqNe0, ↓reduceIte]; sym_block to 0x5e0; sym_branch hcmnPq
      · exfalso; exact Bool.false_ne_true (cmn1_false_of_lt63 hpq63 ▸ hcmnPq)
      · sym_block to 0x608; stack_frame join (rb.sp - 416#64); sym_stack_free
        refine reaches_bupd_frame (ptsTo_demote_eq pqTmpPtr pqMsg rfl) (by sep_perm) ?_
        sym_jump; apply with_regs; intro r608
        refine reaches_of_abiCallOk_frame rb r608
          (dealloc_no_refund_ok m pqTmpPtr pqMsg.length pa sa hpl hrt hm)
          (by sep_cancel; exact Entails.rfl) (by dsimp only [r608]; exact hsp) rfl rfl
          (csp_of_keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd5d8)
          hfree_full
          (by dsimp only [freeNoRefundSpec, r608]
              rw [Carbon.sepConj_assoc]
              refine pure_sepConj_intro_left ⟨rfl, hpqTmpNe hpqNe0⟩ ?_
              sep_cancel; exact Entails.rfl)
          fun rb' _ => ?_
        dsimp only [freeNoRefundSpec]
        refine Entails.trans ?_ (sepExists_intro _ pa)
        refine Entails.trans ?_ (sepExists_intro _ sa)
        refine pure_sepConj_intro_left ⟨hpa, hsa⟩ ?_; sep_frame
    · have hpqLen0 : pqMsg.length = 0 := by cases pqMsg with | nil => rfl | cons _ _ => simp at hpqE
      rw [hpqLen0] at hpa
      simp only [hpqLen0, ↓reduceIte]; sym_block to 0x5e0; sym_branch; sym_block
      stack_frame join (rb.sp - 416#64); sym_stack_free
      apply reachesAt_reg
      · exact csp_of_keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd5d8
      · sep_cancel
        refine Entails.trans ?_ (sepExists_intro _ pa)
        refine Entails.trans ?_ (sepExists_intro _ sa)
        refine pure_sepConj_intro_left ⟨hpa, hsa⟩ ?_; sep_frame

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c
