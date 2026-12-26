/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2e -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2f -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionMutators1

/-!
# `RatchetState::consume_message_key` `MAX_MESSAGE_KEYS` Tail Drop (`Protocol.DoubleRatchet2g`)

Proves the `+0x428 .. +0x4a4` `MAX_MESSAGE_KEYS = 2000` tail-element check and optional
4-buffer `Vec<u8>` deallocation in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.DoubleRatchet2g

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent
  Entails Reaches ReachesAt regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add sepExists_intro emp_sepConj
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (MessageKeyGenerator ReceiverChain maxMessageKeys)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_forget_ptsTo
  ptsToU64_pair_eq ofNat64_eq_zero_iff ofNat64_add_one_ne_zero
  SimdCsEq simdCsEq_step simdCsEq_v8_15
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (
  reaches_bind_framed dealloc_no_refund_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (ratchetConsumeMessageKeyAtom)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (
  growCredits OptVecBlock protoMessageKeySliceOwn_split reaches_vec_payload_to_optBlock
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2e (PrependPost)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2f (VecProtoMessageKeyCapOwn)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

private theorem pack_mk_hdr104 (curPtr : BitVec 64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 64) (q16 : List (BitVec 8))
    (w11 : BitVec 64) (kCtr : BitVec 32) (padMk : List (BitVec 8))
    (_hbnd : curPtr.toNat + 104 ≤ 2 ^ 64) (hq16 : q16.length = 16) (hpad : padMk.length = 4) :
    ∃ hdr104 : List (BitVec 8), hdr104.length = 104 ∧
      (ptsToU64 curPtr .full w0 ∗ ptsToU64 (curPtr + 8#64) .full w1 ∗
        ptsToU64 (curPtr + 16#64) .full w2 ∗ ptsToU64 (curPtr + 24#64) .full w3 ∗
        ptsToU64 (curPtr + 32#64) .full w4 ∗ ptsToU64 (curPtr + 40#64) .full w5 ∗
        ptsToU64 (curPtr + 48#64) .full w6 ∗ ptsToU64 (curPtr + 56#64) .full w7 ∗
        ptsToU64 (curPtr + 64#64) .full w8 ∗ ptsTo (curPtr + 72#64) .full q16 ∗
        ptsToU64 (curPtr + 88#64) .full w11 ∗ ptsToU32 (curPtr + 96#64) .full kCtr ∗
        ptsTo (curPtr + 100#64) .full padMk) =
      ptsTo curPtr .full hdr104 := by
  have m (p1 p2 : BitVec 64) (b1 b2 : List (BitVec 8))
      (hp : p1 + BitVec.ofNat 64 b1.length = p2) (hl : b1.length + b2.length ≤ 104) :
      (ptsTo p1 .full b1 ∗ ptsTo p2 .full b2) = ptsTo p1 .full (b1 ++ b2) := by
    have ha := ptsTo_append (addr := p1) (dq := .full) (bs1 := b1) (bs2 := b2) (by omega)
    rw [hp] at ha; exact ha.symm
  dsimp only [ptsToU64, ptsToU32]
  refine ⟨leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes64 w3 ++
    (leBytes64 w4 ++ (leBytes64 w5 ++ (leBytes64 w6 ++ (leBytes64 w7 ++
      (leBytes64 w8 ++ (q16 ++ (leBytes64 w11 ++ (leBytes32 kCtr ++ padMk))))))))))),
    by simp [hq16, hpad], ?_⟩
  rw [m (curPtr + 96#64) (curPtr + 100#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hpad]),
      m (curPtr + 88#64) (curPtr + 96#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hpad]),
      m (curPtr + 72#64) (curPtr + 88#64) _ _ (by simp [hq16, BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 64#64) (curPtr + 72#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 56#64) (curPtr + 64#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 48#64) (curPtr + 56#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 40#64) (curPtr + 48#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 32#64) (curPtr + 40#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 24#64) (curPtr + 32#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 16#64) (curPtr + 24#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 8#64) (curPtr + 16#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m curPtr (curPtr + 8#64) _ _ (by simp) (by simp [hq16, hpad])]

private theorem reaches_at_here {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Q : SepProp} (h : P ⊢ Q) : Reaches onExit pc P (fun pc' => ⌜pc' = pc⌝ ∗ Q) :=
  Reaches.mono_pre h (Reaches.refl onExit pc Q)

set_option maxRecDepth 8192 in
private theorem trim_dealloc_c_454 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (rb0 rIn : MachineRegs)
    (spF lastPtr cBuf : BitVec 64) (cCap pa sa stackRem : Nat)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hstack : m.freeStackNeed ≤ stackRem)
    (hc63 : cCap < 2 ^ 63) (hcNe : cBuf ≠ 0#64)
    (hsp : rIn.sp = spF) (hx8 : rIn.x8 = lastPtr) (hx1 : rIn.x1 = BitVec.ofNat 64 cCap)
    (hsimd : SimdCsEq rb0 rIn) :
    ReachesAt onExit
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x454#64)
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x464#64)
      (ctx ∗ regsOwn rIn ∗ StackBelow spF stackRem ∗
        ptsToU64 (lastPtr + 8#64) .full cBuf ∗ OptVecBlock m.Block cCap cBuf ∗ m.Heap pa sa)
      (∃ₛ rOut : MachineRegs,
        ⌜rOut.sp = spF ∧ rOut.x29 = rIn.x29 ∧ rOut.x19 = rIn.x19 ∧ rOut.x20 = rIn.x20 ∧
          rOut.x21 = rIn.x21 ∧ rOut.x22 = rIn.x22 ∧ rOut.x23 = rIn.x23 ∧ rOut.x24 = rIn.x24 ∧
          rOut.x25 = rIn.x25 ∧ rOut.x26 = rIn.x26 ∧ rOut.x27 = rIn.x27 ∧ rOut.x28 = rIn.x28 ∧
          SimdCsEq rb0 rOut⌝ ∗
        regsOwn rOut ∗ StackBelow spF stackRem ∗ ptsToU64 (lastPtr + 8#64) .full cBuf ∗ m.Heap pa sa) := by
  unfold ReachesAt OptVecBlock
  have hven := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x460
  have hrIn : rIn = { rIn with sp := spF, x8 := lastPtr, x1 := BitVec.ofNat 64 cCap } := by
    cases rIn; dsimp only at *; rw [hsp, hx8, hx1]
  rw [hrIn]
  by_cases hc0 : cCap = 0
  · subst hc0; simp only [↓reduceIte, emp_sepConj]
    sym_steps to 0x464; sym_bind_regs rOut
    refine reaches_at_here (Entails.trans ?_ (sepExists_intro _ rOut))
    dsimp only [rOut]
    rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdCsEq_v8_15 hsimd⟩, emp_sepConj]
    sep_frame
  · simp only [hc0, ↓reduceIte]
    sym_branch hcbz
    · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hcbz) hc0
    · sym_steps to 0x460
      sym_call (dealloc_no_refund_in_runtime_ctx m cBuf cCap pa sa hpl hrt hm)
      have hs' := simdCsEq_step (simdCsEq_v8_15 hsimd) ‹CalleeSavedPreserved _ _›
      sym_bind_regs rOut
      refine reaches_at_here (Entails.trans ?_ (sepExists_intro _ rOut))
      dsimp only [rOut]
      rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdCsEq_v8_15 hs'⟩, emp_sepConj]
      sep_frame

set_option maxRecDepth 8192 in
private theorem trim_dealloc_m_464 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (rb0 rIn : MachineRegs)
    (spF mBuf : BitVec 64) (mCap pa sa stackRem : Nat)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hstack : m.freeStackNeed ≤ stackRem)
    (hm63 : mCap < 2 ^ 63) (hmNe : mBuf ≠ 0#64)
    (hsp : rIn.sp = spF) (hx27 : rIn.x27 = BitVec.ofNat 64 mCap) (hx28 : rIn.x28 = mBuf)
    (hsimd : SimdCsEq rb0 rIn) :
    ReachesAt onExit
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x464#64)
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x478#64)
      (ctx ∗ regsOwn rIn ∗ StackBelow spF stackRem ∗ OptVecBlock m.Block mCap mBuf ∗ m.Heap pa sa)
      (∃ₛ rOut : MachineRegs,
        ⌜rOut.sp = spF ∧ rOut.x29 = rIn.x29 ∧ rOut.x19 = rIn.x19 ∧ rOut.x20 = rIn.x20 ∧
          rOut.x21 = rIn.x21 ∧ rOut.x22 = rIn.x22 ∧ rOut.x23 = rIn.x23 ∧ rOut.x24 = rIn.x24 ∧
          rOut.x25 = rIn.x25 ∧ rOut.x26 = rIn.x26 ∧ SimdCsEq rb0 rOut⌝ ∗
        regsOwn rOut ∗ StackBelow spF stackRem ∗ m.Heap pa sa) := by
  unfold ReachesAt OptVecBlock
  have hven := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x474
  have hrIn : rIn = { rIn with sp := spF, x27 := BitVec.ofNat 64 mCap, x28 := mBuf } := by
    cases rIn; dsimp only at *; rw [hsp, hx27, hx28]
  rw [hrIn]
  by_cases hm0 : mCap = 0
  · subst hm0; simp only [↓reduceIte, emp_sepConj]
    sym_steps to 0x478; sym_bind_regs rOut
    refine reaches_at_here (Entails.trans ?_ (sepExists_intro _ rOut))
    dsimp only [rOut]
    rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdCsEq_v8_15 hsimd⟩, emp_sepConj]
    sep_frame
  · simp only [hm0, ↓reduceIte]
    sym_branch hcbz
    · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hcbz) hm0
    · sym_steps to 0x474
      sym_call (dealloc_no_refund_in_runtime_ctx m mBuf mCap pa sa hpl hrt hm)
      have hs' := simdCsEq_step (simdCsEq_v8_15 hsimd) ‹CalleeSavedPreserved _ _›
      sym_bind_regs rOut
      refine reaches_at_here (Entails.trans ?_ (sepExists_intro _ rOut))
      dsimp only [rOut]
      rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdCsEq_v8_15 hs'⟩, emp_sepConj]
      sep_frame

set_option maxRecDepth 8192 in
private theorem trim_dealloc_i_478 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (rb0 rIn : MachineRegs)
    (spF iBuf : BitVec 64) (iCap pa sa stackRem : Nat)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hstack : m.freeStackNeed ≤ stackRem)
    (hi63 : iCap < 2 ^ 63) (hiNe : iBuf ≠ 0#64)
    (hsp : rIn.sp = spF) (hx25 : rIn.x25 = BitVec.ofNat 64 iCap) (hx26 : rIn.x26 = iBuf)
    (hsimd : SimdCsEq rb0 rIn) :
    ReachesAt onExit
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x478#64)
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x48c#64)
      (ctx ∗ regsOwn rIn ∗ StackBelow spF stackRem ∗ OptVecBlock m.Block iCap iBuf ∗ m.Heap pa sa)
      (∃ₛ rOut : MachineRegs,
        ⌜rOut.sp = spF ∧ rOut.x29 = rIn.x29 ∧ rOut.x19 = rIn.x19 ∧ rOut.x20 = rIn.x20 ∧
          rOut.x21 = rIn.x21 ∧ rOut.x22 = rIn.x22 ∧ rOut.x23 = rIn.x23 ∧ rOut.x24 = rIn.x24 ∧
          SimdCsEq rb0 rOut⌝ ∗
        regsOwn rOut ∗ StackBelow spF stackRem ∗ m.Heap pa sa) := by
  unfold ReachesAt OptVecBlock
  have hven := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x488
  have hrIn : rIn = { rIn with sp := spF, x25 := BitVec.ofNat 64 iCap, x26 := iBuf } := by
    cases rIn; dsimp only at *; rw [hsp, hx25, hx26]
  rw [hrIn]
  by_cases hi0 : iCap = 0
  · subst hi0; simp only [↓reduceIte, emp_sepConj]
    sym_steps to 0x48c; sym_bind_regs rOut
    refine reaches_at_here (Entails.trans ?_ (sepExists_intro _ rOut))
    dsimp only [rOut]
    rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdCsEq_v8_15 hsimd⟩, emp_sepConj]
    sep_frame
  · simp only [hi0, ↓reduceIte]
    sym_branch hcbz
    · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hcbz) hi0
    · sym_steps to 0x488
      sym_call (dealloc_no_refund_in_runtime_ctx m iBuf iCap pa sa hpl hrt hm)
      have hs' := simdCsEq_step (simdCsEq_v8_15 hsimd) ‹CalleeSavedPreserved _ _›
      sym_bind_regs rOut
      refine reaches_at_here (Entails.trans ?_ (sepExists_intro _ rOut))
      dsimp only [rOut]
      rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdCsEq_v8_15 hs'⟩, emp_sepConj]
      sep_frame

set_option maxRecDepth 8192 in
private theorem trim_dealloc_s_48c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (rb0 rIn : MachineRegs)
    (spF sBuf : BitVec 64) (sCap pa sa stackRem : Nat)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hstack : m.freeStackNeed ≤ stackRem)
    (hs63 : sCap < 2 ^ 63) (hsNe : sBuf ≠ 0#64)
    (hsp : rIn.sp = spF) (hfp : rIn.x29 = spF + 384#64)
    (hx20 : rIn.x20 = BitVec.ofNat 64 sCap) (hx24 : rIn.x24 = sBuf)
    (hsimd : SimdCsEq rb0 rIn) :
    ReachesAt onExit
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x48c#64)
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x4a4#64)
      (ctx ∗ regsOwn rIn ∗ StackBelow spF stackRem ∗ OptVecBlock m.Block sCap sBuf ∗ m.Heap pa sa)
      (∃ₛ rOut : MachineRegs,
        ⌜rOut.sp = spF ∧ rOut.x29 = spF + 384#64 ∧ rOut.x19 = rIn.x19 ∧
          rOut.x21 = rIn.x21 ∧ rOut.x22 = rIn.x22 ∧ rOut.x23 = rIn.x23 ∧
          rOut.x27 = spF + 256#64 ∧ SimdCsEq rb0 rOut⌝ ∗
        regsOwn rOut ∗ StackBelow spF stackRem ∗ m.Heap pa sa) := by
  unfold ReachesAt OptVecBlock
  have hven := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x4a0
  have ho256 : (spF + 384#64) - 128#64 = spF + 256#64 := by bv_omega
  have hrIn : rIn = { rIn with sp := spF, x29 := spF + 384#64, x20 := BitVec.ofNat 64 sCap, x24 := sBuf } := by
    cases rIn; dsimp only at *; rw [hsp, hfp, hx20, hx24]
  rw [hrIn]
  by_cases hs0 : sCap = 0
  · subst hs0; simp only [↓reduceIte, emp_sepConj]
    sym_steps to 0x4a4; sym_bind_regs rOut
    refine reaches_at_here (Entails.trans ?_ (sepExists_intro _ rOut))
    dsimp only [rOut]
    rw [ho256, pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdCsEq_v8_15 hsimd⟩, emp_sepConj]
    sep_frame
  · simp only [hs0, ↓reduceIte]
    sym_steps to 0x490
    sym_branch hcbz
    · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hcbz) hs0
    · sym_steps to 0x4a0
      sym_call (dealloc_no_refund_in_runtime_ctx m sBuf sCap pa sa hpl hrt hm)
      have hs' := simdCsEq_step (simdCsEq_v8_15 hsimd) ‹CalleeSavedPreserved _ _›
      sym_bind_regs rOut
      refine reaches_at_here (Entails.trans ?_ (sepExists_intro _ rOut))
      dsimp only [rOut]
      rw [ho256, pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdCsEq_v8_15 hs'⟩, emp_sepConj]
      sep_frame

/-- Postcondition at `+0x4a4` after optional `MAX_MESSAGE_KEYS` tail truncation. -/
@[expose] def TrimPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rb0 rIn : MachineRegs)
    (spF elemPtr : BitVec 64) (ch : ReceiverChain) (kNew : MessageKeyGenerator)
    (mkCap pa sa stackRem : Nat) : SepProp :=
  ∃ₛ rOut : MachineRegs, ∃ₛ mkCap' pa' sa' : Nat,
    ⌜rOut.sp = spF ∧ rOut.x29 = spF + 384#64 ∧ rOut.x19 = 1#64 ∧
      rOut.x21 = rIn.x21 ∧ rOut.x22 = rIn.x22 ∧ rOut.x23 = rIn.x23 ∧
      rOut.x27 = spF + 256#64 ∧ SimdCsEq rb0 rOut ∧
      growCredits mkCap' ≤ growCredits mkCap ∧
      pa - (growCredits mkCap - growCredits mkCap') * 1081344 ≤ pa' ∧
      sa - (growCredits mkCap - growCredits mkCap') * 36 ≤ sa'⌝ ∗
    regsOwn rOut ∗ StackBelow spF stackRem ∗
    ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
    VecProtoMessageKeyCapOwn m.Block (elemPtr + 48#64) .full mkCap'
      (((kNew :: ch.messageKeys).take maxMessageKeys).map .ofGenerator) ∗
    m.Heap pa' sa'

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8192 in
/-- Full `+0x428 .. +0x4a4` `MAX_MESSAGE_KEYS = 2000` tail check and optional drop. -/
theorem mk_vec_trim_2000_428 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rb0 rIn : MachineRegs)
    (spF elemPtr : BitVec 64) (ch : ReceiverChain) (kNew : MessageKeyGenerator)
    (mkCap pa sa stackRem : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0)
    (hstack_free : m.freeStackNeed ≤ stackRem)
    (helem104 : elemPtr.toNat + 104 ≤ 2 ^ 64)
    (hlen2000 : ch.messageKeys.length ≤ maxMessageKeys)
    (hx27_in : rIn.x27 = spF + 256#64) :
    ReachesAt onExit
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x428#64)
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x4a4#64)
      (ctx ∗ PrependPost m rb0 rIn spF elemPtr ch kNew mkCap pa sa stackRem)
      (TrimPost m rb0 rIn spF elemPtr ch kNew mkCap pa sa stackRem) := by
  unfold ReachesAt PrependPost
  generalize hpost_eq : TrimPost m rb0 rIn spF elemPtr ch kNew mkCap pa sa stackRem = postGoal
  have h2000 : maxMessageKeys = 2000 := rfl
  rw [h2000] at hlen2000
  have hv24 : (elemPtr + 48#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  sym_open_inv as ⟨r0, mkCap', mkBuf', pa', sa',
    hsp0, hfp0, hx19_0, hx21_0, hx22_0, hx23_0, hx25_0, hx26_0, hx27_0, hpst0, hsimd0,
    hmkNz0, hmkLe', hmk63', hmk104_63', hbufNz, hbufAl, hbufBnd, hcred, hpa', hsa'⟩
  have hr0 : r0 =
    { r0 with
      sp := spF, x29 := spF + 384#64, x25 := elemPtr,
      x26 := BitVec.ofNat 64 ch.messageKeys.length,
      pstate := AtomSep.subPState (BitVec.ofNat 64 ch.messageKeys.length) 1999#64 } := by
    cases r0; dsimp only at *; rw [hsp0, hfp0, hx25_0, hx26_0, hpst0]
  rw [hr0]
  sym_steps to 0x428
  sym_branch hls
  · have hle1999 : ch.messageKeys.length ≤ 1999 := by
      simp only [decide_eq_true_eq] at hls; bv_omega
    have htake : (kNew :: ch.messageKeys).take maxMessageKeys = kNew :: ch.messageKeys :=
      List.take_of_length_le (by simp [h2000]; omega)
    sym_bind_regs r4a4
    rw [← hpost_eq]; dsimp only [TrimPost]
    refine reaches_at_here (Entails.trans ?_ (sepExists_intro _ r4a4))
    refine Entails.trans ?_ (sepExists_intro _ mkCap')
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    dsimp only [r4a4]
    rw [hx19_0, hx21_0, hx22_0, hx23_0, hx27_0, hx27_in, htake]
    rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdCsEq_v8_15 hsimd0, hcred, hpa', hsa'⟩, emp_sepConj]
    have hv_pack :
        (ptsToU64 (elemPtr + 48#64) .full (BitVec.ofNat 64 mkCap') ∗
          ptsToU64 (elemPtr + 56#64) .full mkBuf' ∗
          ptsToU64 (elemPtr + 64#64) .full (BitVec.ofNat 64 (ch.messageKeys.length + 1)) ∗
          ProtoMessageKeySliceOwn m.Block mkBuf' .full ((kNew :: ch.messageKeys).map .ofGenerator) ∗
          ptsToUninit (mkBuf' + BitVec.ofNat 64 (104 * (ch.messageKeys.length + 1)))
            (104 * (mkCap' - (ch.messageKeys.length + 1))) ∗
          m.Block mkBuf' (104 * mkCap')) ⊢
        VecProtoMessageKeyCapOwn m.Block (elemPtr + 48#64) .full mkCap'
          ((kNew :: ch.messageKeys).map .ofGenerator) := by
      dsimp only [VecProtoMessageKeyCapOwn]
      refine Entails.trans ?_ (sepExists_intro _ mkBuf')
      simp only [hmkNz0, ↓reduceIte, List.length_map, List.length_cons, BitVec.add_assoc, BitVec.reduceAdd]
      rw [pure_eq_emp ⟨by simpa [BitVec.add_assoc] using hv24, hmkLe', hmk63', hmk104_63', hbufNz, hbufAl, hbufBnd⟩, emp_sepConj]
      sep_frame
    sep_rw [hv_pack]; sep_frame
  · have hgt1999 : 1999 < ch.messageKeys.length := by
      simp only [decide_eq_false_iff_not] at hls
      by_contra hle; apply hls; bv_omega
    have heq2000 : ch.messageKeys.length = 2000 := by omega
    have hall_len : (kNew :: ch.messageKeys).length = 2001 := by simp [heq2000]
    obtain ⟨kLast, hk2000⟩ : ∃ kLast, (kNew :: ch.messageKeys)[2000]? = some kLast :=
      Option.isSome_iff_exists.mp (by simp [hall_len])
    have hmap2000 : ((kNew :: ch.messageKeys).map ProtoMessageKeyData.ofGenerator)[2000]? =
        some (.ofGenerator kLast) := by
      rw [List.getElem?_map, hk2000]; rfl
    have hsplit := protoMessageKeySliceOwn_split m.Block .full
      ((kNew :: ch.messageKeys).map .ofGenerator) mkBuf' 2000 (.ofGenerator kLast) hmap2000
    have hdrop_nil : ((kNew :: ch.messageKeys).map ProtoMessageKeyData.ofGenerator).drop 2001 = [] :=
      List.drop_eq_nil_of_le (by rw [List.length_map, hall_len])
    have htake_eq : ((kNew :: ch.messageKeys).map ProtoMessageKeyData.ofGenerator).take 2000 =
        ((kNew :: ch.messageKeys).take maxMessageKeys).map .ofGenerator := by
      rw [← List.map_take, h2000]
    rw [htake_eq, hdrop_nil] at hsplit
    dsimp only [ProtoMessageKeySliceOwn] at hsplit
    sep_rw [Entails.of_eq hsplit]
    generalize hlast_eq : mkBuf' + BitVec.ofNat 64 (104 * 2000) = lastPtr
    dsimp only [ProtoMessageKeyOwn, ProtoMessageKeyData.ofGenerator, RustVecU8Own]
    sym_open_inv as ⟨padMk, cCap, cBuf, mCap, mBuf, iCap, iBuf, sCap, sBuf,
      hlast104, hpadMk, _, _, hc63, hcNe, _, _, _, hm63, hmNe, _, _, _, hi63, hiNe, _, _, hsLe, hs63, hsNe, _⟩
    refine reaches_vec_payload_to_optBlock m.Block cCap cBuf [] (Nat.zero_le _) hc63 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_vec_payload_to_optBlock m.Block mCap mBuf [] (Nat.zero_le _) hm63 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_vec_payload_to_optBlock m.Block iCap iBuf [] (Nat.zero_le _) hi63 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_vec_payload_to_optBlock m.Block sCap sBuf kLast.seed hsLe hs63 (by sep_frame; exact Entails.rfl) ?_
    have hp24 := ptsToU64_pair_eq (lastPtr + 24#64) (BitVec.ofNat 64 mCap) mBuf
    have hp48 := ptsToU64_pair_eq (lastPtr + 48#64) (BitVec.ofNat 64 iCap) iBuf
    have hp72 := ptsToU64_pair_eq (lastPtr + 72#64) (BitVec.ofNat 64 sCap) sBuf
    simp only [BitVec.add_assoc, BitVec.reduceAdd, List.length_nil] at hp24 hp48 hp72 ⊢
    sep_rw [Entails.of_eq hp24, Entails.of_eq hp48, Entails.of_eq hp72]
    generalize hq16 : leBytes64 (BitVec.ofNat 64 sCap) ++ leBytes64 sBuf = q16
    have hq16_len : q16.length = 16 := by rw [← hq16]; simp
    have hmadd : mkBuf' + BitVec.ofNat 64 ch.messageKeys.length *
        BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) = lastPtr := by
      rw [heq2000, ← hlast_eq]; rfl
    sym_steps to 0x444
    sym_branch hcmn1
    · rw [hmadd] at *; exact absurd hcmn1 (by simp [ofNat64_add_one_ne_zero hc63])
    · rw [hmadd]
      sym_steps to 0x454; sym_bind_regs r454
      have hx27_m : r454.x27 = BitVec.ofNat 64 mCap := by simp [r454]
      have hx28_m : r454.x28 = mBuf := by simp [r454]
      have hx25_i : r454.x25 = BitVec.ofNat 64 iCap := by simp [r454]
      have hx26_i : r454.x26 = iBuf := by simp [r454]
      have hx20_s : r454.x20 = BitVec.ofNat 64 sCap := by
        dsimp only [r454]; rw [← hq16]; simp
      have hx24_s : r454.x24 = sBuf := by
        dsimp only [r454]; rw [← hq16]; simp
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (trim_dealloc_c_454 m rb0 r454 spF lastPtr cBuf cCap pa' sa' stackRem
          hpl hcode hrt hm hsp_al hstack_free hc63 hcNe rfl rfl rfl (simdCsEq_v8_15 hsimd0)) ?_
      sym_open_inv as ⟨r1, h1_sp, h1_29, h1_19, h1_20, h1_21, h1_22, h1_23, h1_24, h1_25, h1_26, h1_27, h1_28, hs1⟩
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (trim_dealloc_m_464 m rb0 r1 spF mBuf mCap pa' sa' stackRem
          hpl hcode hrt hm hsp_al hstack_free hm63 hmNe h1_sp (h1_27.trans hx27_m) (h1_28.trans hx28_m) hs1) ?_
      sym_open_inv as ⟨r2, h2_sp, h2_29, h2_19, h2_20, h2_21, h2_22, h2_23, h2_24, h2_25, h2_26, hs2⟩
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (trim_dealloc_i_478 m rb0 r2 spF iBuf iCap pa' sa' stackRem
          hpl hcode hrt hm hsp_al hstack_free hi63 hiNe h2_sp (h2_25.trans (h1_25.trans hx25_i))
          (h2_26.trans (h1_26.trans hx26_i)) hs2) ?_
      sym_open_inv as ⟨r3, h3_sp, h3_29, h3_19, h3_20, h3_21, h3_22, h3_23, h3_24, hs3⟩
      have hfp3 : r3.x29 = spF + 384#64 := h3_29.trans (h2_29.trans h1_29)
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (trim_dealloc_s_48c m rb0 r3 spF sBuf sCap pa' sa' stackRem
          hpl hcode hrt hm hsp_al hstack_free hs63 hsNe h3_sp hfp3
          (h3_20.trans (h2_20.trans (h1_20.trans hx20_s)))
          (h3_24.trans (h2_24.trans (h1_24.trans hx24_s))) hs3) ?_
      sym_open_inv as ⟨r4, h4_sp, h4_29, h4_19, h4_21, h4_22, h4_23, h4_27, hs4⟩
      sep_rw [Entails.of_eq hp24.symm, Entails.of_eq hp48.symm]
      obtain ⟨hdr104, hhdr104, hhdr_eq⟩ := pack_mk_hdr104 lastPtr
        (BitVec.ofNat 64 cCap) cBuf 0#64 (BitVec.ofNat 64 mCap) mBuf 0#64
        (BitVec.ofNat 64 iCap) iBuf 0#64 q16 (BitVec.ofNat 64 kLast.seed.length) kLast.counter padMk
        hlast104 hq16_len hpadMk
      sep_rw [Entails.of_eq hhdr_eq]
      refine reaches_forget_ptsTo lastPtr 104 (by sep_frame; exact Entails.rfl) hhdr104 ?_
      subst hlast_eq
      have hu_merge :
          (ptsToUninit (mkBuf' + BitVec.ofNat 64 (104 * 2000)) 104 ∗
            ptsToUninit (mkBuf' + BitVec.ofNat 64 (104 * (ch.messageKeys.length + 1)))
              (104 * (mkCap' - (ch.messageKeys.length + 1)))) =
          ptsToUninit (mkBuf' + BitVec.ofNat 64 (104 * 2000)) (104 * (mkCap' - 2000)) := by
        rw [heq2000]
        have hu := (ptsToUninit_add (addr := mkBuf' + BitVec.ofNat 64 (104 * 2000))
          (m := 104) (n := 104 * (mkCap' - 2001)) (by omega)).symm
        have hp_a : (mkBuf' + BitVec.ofNat 64 (104 * 2000)) + 104#64 =
            mkBuf' + BitVec.ofNat 64 (104 * 2001) := by bv_omega
        have hn_a : 104 + 104 * (mkCap' - 2001) = 104 * (mkCap' - 2000) := by omega
        rw [hp_a, hn_a] at hu; exact hu
      sep_rw [Entails.of_eq hu_merge]
      have htake_len : (((kNew :: ch.messageKeys).take maxMessageKeys).map ProtoMessageKeyData.ofGenerator).length =
          2000 := by rw [List.length_map, List.length_take, hall_len, h2000]; decide
      rw [← hpost_eq]; dsimp only [TrimPost]
      refine reaches_at_here (Entails.trans ?_ (sepExists_intro _ r4))
      refine Entails.trans ?_ (sepExists_intro _ mkCap')
      refine Entails.trans ?_ (sepExists_intro _ pa')
      refine Entails.trans ?_ (sepExists_intro _ sa')
      have e19 : r4.x19 = 1#64 := h4_19.trans (h3_19.trans (h2_19.trans (h1_19.trans hx19_0)))
      have e21 : r4.x21 = rIn.x21 := h4_21.trans (h3_21.trans (h2_21.trans (h1_21.trans hx21_0)))
      have e22 : r4.x22 = rIn.x22 := h4_22.trans (h3_22.trans (h2_22.trans (h1_22.trans hx22_0)))
      have e23 : r4.x23 = rIn.x23 := h4_23.trans (h3_23.trans (h2_23.trans (h1_23.trans hx23_0)))
      rw [pure_eq_emp ⟨h4_sp, h4_29, e19, e21, e22, e23, h4_27, hs4, hcred, hpa', hsa'⟩, emp_sepConj]
      have hv_pack :
          (ptsToU64 (elemPtr + 48#64) .full (BitVec.ofNat 64 mkCap') ∗
            ptsToU64 (elemPtr + 56#64) .full mkBuf' ∗
            ptsToU64 (elemPtr + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
            ProtoMessageKeySliceOwn m.Block mkBuf' .full
              (((kNew :: ch.messageKeys).take maxMessageKeys).map .ofGenerator) ∗
            ptsToUninit (mkBuf' + BitVec.ofNat 64 (104 * 2000)) (104 * (mkCap' - 2000)) ∗
            m.Block mkBuf' (104 * mkCap')) ⊢
          VecProtoMessageKeyCapOwn m.Block (elemPtr + 48#64) .full mkCap'
            (((kNew :: ch.messageKeys).take maxMessageKeys).map .ofGenerator) := by
        dsimp only [VecProtoMessageKeyCapOwn]
        refine Entails.trans ?_ (sepExists_intro _ mkBuf')
        rw [htake_len, heq2000]
        simp only [hmkNz0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
        rw [pure_eq_emp ⟨by simpa [BitVec.add_assoc] using hv24, by omega, hmk63', hmk104_63', hbufNz, hbufAl, hbufBnd⟩, emp_sepConj]
        sep_frame
      sep_rw [hv_pack]; sep_frame

end LibsignalBinary.Proofs.Protocol.DoubleRatchet2g
