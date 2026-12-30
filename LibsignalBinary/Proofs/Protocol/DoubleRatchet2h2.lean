/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmac -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.ConsumeMessageKey.ModelProofs.AdvanceAndFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2h -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2i -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Runtime.PanicFmt
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.SessionMutators1

/-!
# `RatchetState::consume_message_key` Post-Loop Tail & Entry Helpers (`Protocol.DoubleRatchet2h2`)

Proves `consume_post_loop_at_50c` (`+0x50c .. +0x610` -> `+0x7b0`), log-filter skip
`reach_344_from_288` (`+0x288 .. +0x344`), and stack-frame merge helpers for `P109` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.DoubleRatchet2h2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent
  Entails Reaches ReachesAt regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsToUninit_add sepExists_intro
  pure_sepConj_intro_left sepConj_assoc emp_sepConj sepConj_mono_left sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  divergeSpec divergeSpec_frameX16 divergeSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.HMAC (hmacWith keyToBytes32)
open CryptoGames.Ratchet (chainHmac messageKeySeed chainKeySeed)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey ChainKey MessageKeyGenerator ReceiverChain RatchetState
  SignalProtocolError
)
open CryptoVerification.SessionModel.AdvanceAndFrame (step1)
open LibsignalBinary.Proofs.Runtime.Defs (panicWithHookSym optionExpectFailedSym panicConstAddSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  PublicKeyAt ChainKeyAt RustVecU8Own VecProtoMessageKeyOwn
  ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn
  ProtoChainSliceOwn VecProtoChainOwn RatchetStateOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (hmacWith_length)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (
  hmacSha256Atom hmacSha256Spec hmacSha256Spec_frameX16 hmacSha256Spec_frameX30
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1a (
  MessageKeyGenVal MessageKeyGenValOwn keyToBytes32_bytesToKey32_of_len32
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_contradict_false reaches_mat_uninit
  reaches_forget_ptsTo reaches_merge_uninit reaches_strip_alloc_pure
  ptsToU64_pair_eq alloc_u8_pure SimdCsEq simdCsEq_v8_15
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (
  reaches_bind_framed leBytes128_pair_of_len32
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (
  findRecvChainIdxAtom ratchetConsumeMessageKeyAtom
  ConsumeMessageKeyResultOwn FindIdxRetRegs findReceiverChainIndexSpec
  findReceiverChainIndexSpec_frameX16 findReceiverChainIndexSpec_frameX30
  protoChainSliceOwn_split findIdx_lt_length
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (
  ConsumeSavedRegs consume_epilogue_7b0 protoChainSliceOwn_set pack_ratchetState_full
  vecProtoChain_payload_split
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2h (
  optionExpectAtSpec optionExpectAtSpec_frameX16 optionExpectAtSpec_frameX30 optionExpectAt_of_hook
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (
  panicConstAtSpec panicConstAtSpec_frameX16 panicConstAtSpec_frameX30 panicConstAddAt_of_hook
  simdCsEq_after_call pack_vec32_full merge_post_stack_384 drop_old_opt_ck_590
)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom
)

attribute [local simp]
  hmacSha256Spec_frameX16 hmacSha256Spec_frameX30
  findReceiverChainIndexSpec_frameX16 findReceiverChainIndexSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  divergeSpec_frameX16 divergeSpec_frameX30
  optionExpectAtSpec_frameX16 optionExpectAtSpec_frameX30
  panicConstAtSpec_frameX16 panicConstAtSpec_frameX30

private theorem req_32_le_max : 32 ≤ MAX_MALLOC_REQ := by decide

attribute [local irreducible] MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost

/-! ## 1. Post-Loop Tail `+0x50c .. +0x610` -> `+0x7b0` -/

private theorem consume_post_loop_5d4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (rb0 r5d4 : MachineRegs) (sretPtr ckPtr : BitVec 64) (ckc : ChainKey)
    (pa sa stackRem : Nat) (rsOwn ekOwn R : SepProp)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hhmac : ∀ paH saH outPtr keyPtr dataPtr dqKey dqData key data,
      AbiCallOk onExit (pl.atomAddr hmacSha256Atom.id) ctx
        (hmacSha256Spec F (m.Heap paH saH) outPtr keyPtr dataPtr dqKey dqData key data))
    (hsp_bound : 480 ≤ rb0.sp.toNat)
    (hsp_al : (rb0.sp - 480#64).toNat % 16 = 0)
    (hstack_hmac : 5120 ≤ stackRem)
    (hstack_alloc : m.mallocStackNeed ≤ stackRem)
    (hpa2 : 2 * mallocPhysCost 32 ≤ pa) (hsa2 : 2 * mallocSlotsCost 32 ≤ sa)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hckBnd : ckPtr.toNat + 36 ≤ 2 ^ 64)
    (hsp : r5d4.sp = rb0.sp - 480#64)
    (hfp : r5d4.x29 = (rb0.sp - 480#64) + 384#64)
    (hx0 : r5d4.x0 = (rb0.sp - 480#64) + 256#64)
    (hx1 : r5d4.x1 = ckPtr)
    (hx2 : r5d4.x2 = BitVec.ofNat 64 (keyToBytes32 ckc.key).length)
    (hx3 : r5d4.x3 = (rb0.sp - 480#64) + 160#64)
    (hx4 : r5d4.x4 = 1#64)
    (hx19 : r5d4.x19 = 1#64)
    (hx21 : r5d4.x21 = ckPtr)
    (hx27 : r5d4.x27 = (rb0.sp - 480#64) + 256#64)
    (hsimd : SimdCsEq rb0 r5d4) :
    let spF := rb0.sp - 480#64
    Reaches onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x5d4#64)
      (ctx ∗ regsOwn r5d4 ∗ StackBelow spF stackRem ∗
        ptsToUninit sretPtr 0x58 ∗
        ptsToUninit spF 88 ∗ ptsToU64 (spF + 88#64) .full sretPtr ∗
        ptsToUninit (spF + 96#64) 64 ∗
        ptsTo (spF + 160#64) .full [0x01#8] ∗ ptsToUninit (spF + 161#64) 31 ∗
        ptsToUninit (spF + 192#64) 64 ∗ ptsToUninit (spF + 256#64) 32 ∗
        ptsToUninit (spF + 288#64) 96 ∗ ConsumeSavedRegs spF rb0 ∗
        rsOwn ∗ ekOwn ∗
        ptsTo ckPtr .full (keyToBytes32 ckc.key) ∗
        ptsToU32 (ckPtr + 32#64) .full ckc.index ∗
        m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗ R)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (480 + stackRem) ∗
          (ConsumeMessageKeyResultOwn m.Block sretPtr .full (.ok (.seed (ckc.messageKeys F))) ∗
            rsOwn ∗ ekOwn ∗
            ptsToUninit ckPtr 36 ∗
            m.Heap (pa - 2 * mallocPhysCost 32) (sa - 2 * mallocSlotsCost 32) ∗ R)) := by
  intro spF
  have hsp_lt := rb0.sp.isLt
  have hf_bnd : spF.toNat + 384 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hkey32 : (keyToBytes32 ckc.key).length = 32 := by simp [keyToBytes32]
  have hh2_p1 : (spF + 256#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hh2_p2 : ckPtr.toNat + (keyToBytes32 ckc.key).length ≤ 2 ^ 64 := by rw [hkey32]; omega
  have hh2_p3 : (keyToBytes32 ckc.key).length < 2 ^ 60 := by rw [hkey32]; decide
  have hh2_p4 : (spF + 160#64).toNat + ([0x01#8] : List (BitVec 8)).length ≤ 2 ^ 64 := by
    simp only [List.length_cons, List.length_nil]; bv_omega
  have hh2_p5 : ([0x01#8] : List (BitVec 8)).length < 2 ^ 59 := by decide
  have hsret8_bnd : (sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hven5d4 := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x5d4
  have hven5dc := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x5dc
  have hven5e8 := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x5e8
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hr5d4 : r5d4 = { r5d4 with
      sp := spF, x29 := spF + 384#64, x0 := spF + 256#64, x1 := ckPtr,
      x2 := BitVec.ofNat 64 (keyToBytes32 ckc.key).length,
      x3 := spF + 160#64, x4 := 1#64, x19 := 1#64, x21 := ckPtr, x27 := spF + 256#64 } := by
    cases r5d4; dsimp only at *; rw [hsp, hfp, hx0, hx1, hx2, hx3, hx4, hx19, hx21, hx27]
  rw [hr5d4]
  sym_call (hhmac (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)
    (spF + 256#64) ckPtr (spF + 160#64) Dfrac.full Dfrac.full
    (keyToBytes32 ckc.key) [0x01#8])
  have hs6 := simdCsEq_after_call ‹CalleeSavedPreserved _ _› hsimd
  sym_steps to 0x5dc
  sym_call hshim
  have hs7 := simdCsEq_after_call ‹CalleeSavedPreserved _ _› hs6
  sym_steps to 0x5e8
  have hpa_rem : mallocPhysCost 32 ≤ pa - mallocPhysCost 32 := by
    rw [Nat.two_mul] at hpa2; omega
  have hsa_rem : mallocSlotsCost 32 ≤ sa - mallocSlotsCost 32 := by
    rw [Nat.two_mul] at hsa2; omega
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa - mallocPhysCost 32)
    (sa := sa - mallocSlotsCost 32) (n := 32) (by decide) req_32_le_max hpa_rem hsa_rem
  sym_call (rust_alloc_in_runtime_ctx m (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)
    hpl.runtime hrt hm)
  have hs8 := simdCsEq_after_call ‹CalleeSavedPreserved _ _› hs7
  sym_branch hbr_oom2
  · simp only [beq_iff_eq] at hbr_oom2
    simp only [hbr_oom2, ne_eq, not_true_eq_false, false_and]
    exact reaches_contradict_false (by sep_cancel)
  · let retSeedBuf := (‹MachineRegs›).x0
    rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 from rfl]
    refine reaches_strip_alloc_pure (o := retSeedBuf) (n := 32)
      (by sep_frame; exact Entails.rfl) fun hretNe _ hretBnd => ?_
    have hseed32 : (hmacWith F (keyToBytes32 ckc.key) [0x01#8]).length = 32 :=
      hmacWith_length F (keyToBytes32 ckc.key) [0x01#8]
    rw [ptsToUninit_add (addr := sretPtr) (m := 4) (n := 84) (by decide),
        ptsToUninit_add (addr := sretPtr + 4#64) (m := 4) (n := 80) (by decide),
        ptsToUninit_add (addr := (sretPtr + 4#64) + 4#64) (m := 16) (n := 64) (by decide),
        ptsToUninit_add (addr := ((sretPtr + 4#64) + 4#64) + 16#64) (m := 8) (n := 56) (by decide),
        ptsToUninit_add (addr := (((sretPtr + 4#64) + 4#64) + 16#64) + 8#64) (m := 4) (n := 52) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_mat_uninit (sretPtr + 4#64) 4 (by sep_frame; exact Entails.rfl)
      fun pad4 hpad4 => ?_
    refine reaches_mat_uninit (sretPtr + 36#64) 52 (by sep_frame; exact Entails.rfl)
      fun tail52 htail52 => ?_
    sym_steps to 0x7b0
    rw [leBytes128_pair_of_len32 hseed32,
        Nat.sub_sub pa, ← Nat.two_mul (mallocPhysCost 32),
        Nat.sub_sub sa, ← Nat.two_mul (mallocSlotsCost 32)]
    refine reaches_forget_ptsTo ckPtr 32 (by sep_frame; exact Entails.rfl) hkey32 ?_
    refine reaches_forget_ptsTo (ckPtr + 32#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_merge_uninit ckPtr 32 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 88#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (spF + 160#64) 1 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (spF + 256#64) 32 (by sep_frame; exact Entails.rfl) hseed32 ?_
    sep_rw [Entails.of_eq (merge_post_stack_384 spF)]
    have hpack_sret :
        (ptsToU32 sretPtr .full
            (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) ∗
          ptsTo (sretPtr + 4#64) .full pad4 ∗
          ptsTo (sretPtr + 8#64) .full
            (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)) ++
              leBytes64 retSeedBuf) ∗
          ptsToU64 (sretPtr + 24#64) .full
            (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)) ∗
          ptsToU32 (sretPtr + 32#64) .full ckc.index ∗
          ptsTo (sretPtr + 36#64) .full tail52 ∗
          ptsTo retSeedBuf .full (hmacWith F (keyToBytes32 ckc.key) [0x01#8]) ∗
          m.Block retSeedBuf 32) ⊢
        ConsumeMessageKeyResultOwn m.Block sretPtr .full (.ok (.seed (ckc.messageKeys F))) := by
      rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#32 from rfl,
          show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 from rfl]
      have hv := pack_vec32_full m (sretPtr + 8#64) retSeedBuf
        (hmacWith F (keyToBytes32 ckc.key) [0x01#8]) hsret8_bnd hseed32 hretNe hretBnd
      rw [show (sretPtr + 8#64) + 16#64 = sretPtr + 24#64 by
        simp only [BitVec.add_assoc, BitVec.reduceAdd]] at hv
      dsimp only [ConsumeMessageKeyResultOwn, MessageKeyGenValOwn,
        ChainKey.messageKeys, chainHmac, messageKeySeed]
      change _ ⊢ ∃ₛ p4 t52 : List (BitVec 8),
        ⌜sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 88 ≤ 2 ^ 64 ∧
          p4.length = 4 ∧ t52.length = 52⌝ ∗
        ptsToU32 sretPtr .full 1#32 ∗ ptsTo (sretPtr + 4#64) .full p4 ∗
        RustVecU8Own m.Block (sretPtr + 8#64) .full
          (hmacWith F (keyToBytes32 ckc.key) [0x01#8]) ∗
        ptsToU32 (sretPtr + 32#64) .full ckc.index ∗ ptsTo (sretPtr + 36#64) .full t52
      refine Entails.trans ?_ (sepExists_intro _ pad4)
      refine Entails.trans ?_ (sepExists_intro _ tail52)
      rw [pure_eq_emp ⟨hsret_al, hsret_bnd, hpad4, htail52⟩, emp_sepConj]
      sep_rw [hv]; sep_frame
    sep_rw [hpack_sret]
    sym_bind_regs rbE
    exact Reaches.mono_pre (by sep_frame)
      (consume_epilogue_7b0 rb0 rbE stackRem
        (ConsumeMessageKeyResultOwn m.Block sretPtr .full (.ok (.seed (ckc.messageKeys F))) ∗
          rsOwn ∗ ekOwn ∗
          ptsToUninit ckPtr 36 ∗
          m.Heap (pa - 2 * mallocPhysCost 32) (sa - 2 * mallocSlotsCost 32) ∗ R)
        hcode hsp_bound hsp_al rfl (simdCsEq_v8_15 hs8))

set_option maxHeartbeats 400000 in
/-- Post-loop tail `+0x50c .. +0x610` -> `+0x7b0` parameterized by `panicConstAtSpec` and
`optionExpectAtSpec`. -/
theorem consume_post_loop_at_50c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (abortPre : SepProp)
    (rb0 r50c : MachineRegs) (sretPtr rsPtr theirEkPtr ckPtr : BitVec 64)
    (dqEk : Dfrac) (rsMid : RatchetState) (theirEk : PublicKey) (ckc : ChainKey)
    (resOut : Except SignalProtocolError MessageKeyGenerator × RatchetState)
    (pa sa panicStack stackRem : Nat) (R : SepProp)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hhmac : ∀ paH saH outPtr keyPtr dataPtr dqKey dqData key data,
      AbiCallOk onExit (pl.atomAddr hmacSha256Atom.id) ctx
        (hmacSha256Spec F (m.Heap paH saH) outPtr keyPtr dataPtr dqKey dqData key data))
    (hfindIdx : ∀ bufPtr dqRs rcs,
      AbiCallOk onExit (pl.atomAddr findRecvChainIdxAtom.id) ctx
        (findReceiverChainIndexSpec m.Block bufPtr theirEkPtr dqRs dqEk rcs theirEk))
    (hp_ovf : ckc.index = BitVec.allOnes 32 → resOut.1 = .error .panic)
    (hp_none : rsMid.findReceiverChainIndex theirEk = none → resOut.1 = .error .panic)
    (hadd_ovf : resOut.1 = .error .panic →
      AbiCallOk onExit (pl.symAddr panicConstAddSym) ctx
        (panicConstAtSpec (208 + panicStack)
          (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom.id) abortPre))
    (hexpect_293 : resOut.1 = .error .panic →
      AbiCallOk onExit (pl.symAddr optionExpectFailedSym) ctx
        (optionExpectAtSpec m.Heap (240 + panicStack)
          (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom.id) 52
          (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom.id) pa sa abortPre))
    (hresOut : ∀ ci chMid, ckc.index ≠ BitVec.allOnes 32 →
      rsMid.findReceiverChainIndex theirEk = some ci → rsMid.receiverChains[ci]? = some chMid →
      resOut = (.ok (ckc.messageKeys F),
        { rsMid with receiverChains := rsMid.receiverChains.set ci { chMid with chainKey := some (step1 F ckc) } }))
    (hsp_bound : 480 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 480#64).toNat % 16 = 0)
    (hstack_hmac : 5120 ≤ stackRem) (hstack_alloc : m.mallocStackNeed ≤ stackRem)
    (hstack_free : m.freeStackNeed ≤ stackRem) (hstack_panic : 240 + panicStack ≤ stackRem)
    (hpa2 : 2 * mallocPhysCost 32 ≤ pa) (hsa2 : 2 * mallocSlotsCost 32 ≤ sa)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hsp : r50c.sp = rb0.sp - 480#64) (hfp : r50c.x29 = (rb0.sp - 480#64) + 384#64)
    (hx21 : r50c.x21 = ckPtr) (hx23 : r50c.x23 = rsPtr)
    (hx26 : r50c.x26 = theirEkPtr) (hx27 : r50c.x27 = (rb0.sp - 480#64) + 256#64)
    (hw28 : r50c.x28.truncate 32 = ckc.index) (hsimd : SimdCsEq rb0 r50c) :
    let spF := rb0.sp - 480#64
    Reaches onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x50c#64)
      (ctx ∗ regsOwn r50c ∗ StackBelow spF stackRem ∗ ptsToUninit sretPtr 0x58 ∗
        ptsToUninit spF 88 ∗ ptsToU64 (spF + 88#64) .full sretPtr ∗
        ptsToUninit (spF + 96#64) 64 ∗ ptsToUninit (spF + 160#64) 32 ∗
        ptsToUninit (spF + 192#64) 64 ∗ ptsToUninit (spF + 256#64) 32 ∗
        ptsToUninit (spF + 288#64) 96 ∗ ConsumeSavedRegs spF rb0 ∗
        RatchetStateOwn m.Block rsPtr .full rsMid ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗
        ChainKeyAt ckPtr .full ckc ∗ m.Heap pa sa ∗
        (if resOut.1 = .error .panic then abortPre else emp) ∗ R)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (480 + stackRem) ∗
          (ConsumeMessageKeyResultOwn m.Block sretPtr .full (resOut.1.map MessageKeyGenVal.seed) ∗
            RatchetStateOwn m.Block rsPtr .full resOut.2 ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗
            ptsToUninit ckPtr 36 ∗ m.Heap (pa - 2 * mallocPhysCost 32) (sa - 2 * mallocSlotsCost 32) ∗ R)) := by
  intro spF
  have hsp_lt := rb0.sp.isLt
  have hf_bnd : spF.toNat + 384 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfp_sub : (spF + 384#64) - 128#64 = spF + 256#64 := by bv_omega
  have hven528 := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x528
  have hven54c := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x54c
  have hven55c := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x55c
  have hven568 := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x568
  have hven9cc := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x9cc
  have hven9e4 := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x9e4
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  dsimp only [ChainKeyAt]; sym_open_inv as ⟨hckBnd⟩
  have hsp160 : ptsToUninit (spF + 160#64) 32 =
      (ptsToUninit (spF + 160#64) 1 ∗ ptsToUninit (spF + 161#64) 31) := by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using
      ptsToUninit_add (addr := spF + 160#64) (m := 1) (n := 31) (by decide)
  sep_rw [Entails.of_eq hsp160]
  have hr0 : r50c = { r50c with
      sp := spF, x29 := spF + 384#64, x21 := ckPtr,
      x23 := rsPtr, x26 := theirEkPtr, x27 := spF + 256#64 } := by
    cases r50c; dsimp only at *; rw [hsp, hfp, hx21, hx23, hx26, hx27]
  rw [hr0]
  sym_steps to 0x528
  have hkey32 : (keyToBytes32 ckc.key).length = 32 := by simp [keyToBytes32]
  rw [hfp_sub, show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)) = 0x02#8 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) =
        BitVec.ofNat 64 (keyToBytes32 ckc.key).length by rw [hkey32]; rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
  have hh_p1 : (spF + 256#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hh_p2 : ckPtr.toNat + (keyToBytes32 ckc.key).length ≤ 2 ^ 64 := by rw [hkey32]; omega
  have hh_p3 : (keyToBytes32 ckc.key).length < 2 ^ 60 := by rw [hkey32]; decide
  have hh_p4 : (spF + 160#64).toNat + ([0x02#8] : List (BitVec 8)).length ≤ 2 ^ 64 := by simp; bv_omega
  have hh_p5 : ([0x02#8] : List (BitVec 8)).length < 2 ^ 59 := by decide
  sym_call (hhmac pa sa (spF + 256#64) ckPtr (spF + 160#64) Dfrac.full Dfrac.full (keyToBytes32 ckc.key) [0x02#8])
  have hs1 := simdCsEq_after_call ‹CalleeSavedPreserved _ _› hsimd
  refine reaches_forget_ptsTo (spF + 160#64) 1 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit (spF + 160#64) 1 31 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x530
  sym_branch hovf
  · have h_all : ckc.index = BitVec.allOnes 32 := by
      rw [hw28] at hovf; revert hovf; simp only [beq_iff_eq]; intro h
      change ckc.index = 0xffffffff#32; bv_omega
    have hp_err : resOut.1 = .error .panic := hp_ovf h_all
    simp only [hp_err, ↓reduceIte]
    sym_steps to 0x9e4
    have hpan_sn : 208 + panicStack ≤ stackRem := by omega
    sym_call (hadd_ovf hp_err)
    exact reaches_contradict_false (by sep_cancel)
  · have h_ne_all : ckc.index ≠ BitVec.allOnes 32 := by
      intro hall; rw [hw28, hall] at hovf; revert hovf; decide
    generalize hQ : (fun pc' : BitVec 64 => _) = Q
    dsimp only [RatchetStateOwn, VecProtoChainOwn]
    subst hQ
    sym_open_inv as ⟨padRs, rcCap, rcBuf, hrs176, hpadRs, hrs24, hrcLe, hrc63, hrc104_63, hrcNz, hrcAl, hrcBnd⟩
    rw [List.length_map] at hrcLe ⊢
    sep_rw [Entails.of_eq (vecProtoChain_payload_split m.Block rcBuf rcCap rsMid.receiverChains hrcLe),
      Entails.of_eq (ptsToU64_pair_eq (rsPtr + 8#64) rcBuf (BitVec.ofNat 64 rsMid.receiverChains.length))]
    have hbs2_32 : (hmacWith F (keyToBytes32 ckc.key) [0x02#8]).length = 32 :=
      hmacWith_length F (keyToBytes32 ckc.key) [0x02#8]
    sym_steps to 0x54c
    rw [leBytes128_pair_of_len32 hbs2_32]
    have hf_p1 : 104 * rsMid.receiverChains.length < 2 ^ 63 := by omega
    have hf_p2 : rsMid.receiverChains.length = 0 ∨
        rcBuf.toNat + 104 * rsMid.receiverChains.length ≤ 2 ^ 64 := by
      by_cases h0 : rcCap = 0
      · left; omega
      · right; omega
    sym_call (hfindIdx rcBuf Dfrac.full rsMid.receiverChains)
    have hs2 := simdCsEq_after_call ‹CalleeSavedPreserved _ _› hs1
    sym_open_inv as ⟨hret_find⟩
    have hfind_eq : rsMid.receiverChains.findIdx? (fun c => c.senderRatchetKey == theirEk) =
        rsMid.findReceiverChainIndex theirEk := rfl
    rw [hfind_eq] at hret_find
    cases hci_opt : rsMid.findReceiverChainIndex theirEk with
    | none =>
      have hp_err : resOut.1 = .error .panic := hp_none hci_opt
      simp only [hp_err, ↓reduceIte]
      rw [hci_opt] at hret_find; dsimp only [FindIdxRetRegs] at hret_find
      sym_steps to 0x554; sym_branch hne1
      · sym_steps to 0x9cc
        sym_call (hexpect_293 hp_err)
        exact reaches_contradict_false (by sep_cancel)
      · exfalso; rw [hret_find] at hne1; simp at hne1
    | some ci =>
      rw [hci_opt] at hret_find; obtain ⟨hx0_1, hx1_ci⟩ := hret_find
      have hci_lt : ci < rsMid.receiverChains.length := findIdx_lt_length hci_opt
      obtain ⟨chMid, hchMid⟩ : ∃ chMid, rsMid.receiverChains[ci]? = some chMid :=
        Option.isSome_iff_exists.mp (by simp [hci_lt])
      rw [hresOut ci chMid h_ne_all hci_opt hchMid]
      simp only [reduceCtorEq, ↓reduceIte, emp_sepConj, Except.map]
      have hrcCap_ne0 : ¬ rcCap = 0 := by omega
      simp only [hrcCap_ne0, ↓reduceIte]
      sym_steps to 0x554; sym_branch hne1
      · exfalso; rw [hx0_1] at hne1; simp at hne1
      · sym_steps to 0x55c
        sym_call hshim
        have hs3 := simdCsEq_after_call ‹CalleeSavedPreserved _ _› hs2
        sym_steps to 0x568
        have hpa_1 : mallocPhysCost 32 ≤ pa := by rw [Nat.two_mul] at hpa2; omega
        have hsa_1 : mallocSlotsCost 32 ≤ sa := by rw [Nat.two_mul] at hsa2; omega
        obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa) (sa := sa)
          (n := 32) (by decide) req_32_le_max hpa_1 hsa_1
        sym_call (rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm)
        have hs4 := simdCsEq_after_call ‹CalleeSavedPreserved _ _› hs3
        sym_branch hbr_oom1
        · simp only [beq_iff_eq] at hbr_oom1
          simp only [hbr_oom1, ne_eq, not_true_eq_false, false_and]
          exact reaches_contradict_false (by sep_cancel)
        · let newCkBuf := (‹MachineRegs›).x0
          rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 from rfl]
          refine reaches_strip_alloc_pure (o := newCkBuf) (n := 32)
            (by sep_frame; exact Entails.rfl) fun hnewCkNe _ hnewCkBnd => ?_
          sym_steps to 0x580; sym_branch hhs_ci
          · exfalso; rw [hx1_ci] at hhs_ci
            have hlen_lt : rsMid.receiverChains.length < 2 ^ 63 := by omega
            simp only [decide_eq_true_eq] at hhs_ci; bv_omega
          · rw [leBytes128_pair_of_len32 hbs2_32]
            have hmap_ch : (rsMid.receiverChains.map ProtoChainData.ofReceiverChain)[ci]? =
                some (.ofReceiverChain chMid) := by simp [hchMid]
            sep_rw [Entails.of_eq (protoChainSliceOwn_split m.Block Dfrac.full
              (rsMid.receiverChains.map ProtoChainData.ofReceiverChain) rcBuf ci
              (.ofReceiverChain chMid) hmap_ch)]
            dsimp only [ProtoChainOwn, ProtoChainData.ofReceiverChain]
            sym_open_inv as ⟨helem104⟩
            set elemPtr := rcBuf + BitVec.ofNat 64 (104 * ci)
            change elemPtr.toNat + 104 ≤ 2 ^ 64 at helem104
            have helemAl : elemPtr.toNat % 8 = 0 := by
              have hci104 : 104 * ci < 2 ^ 63 := by omega
              clear * - hrcAl hci104; dsimp only [elemPtr]; bv_omega
            have helem72_24 : (elemPtr + 72#64).toNat + 24 ≤ 2 ^ 64 := by
              clear * - helem104; bv_omega
            have helem72_32 : (elemPtr + 72#64).toNat + 32 ≤ 2 ^ 64 := by
              clear * - helem104; bv_omega
            sym_steps to 0x590; sym_bind_regs r590
            have hx19_590 : r590.x19 = elemPtr := by
              dsimp only [r590, elemPtr]; rw [hx1_ci]; congr 1
              apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
              change (ci % 2 ^ 64 * 104) % 2 ^ 64 = (104 * ci) % 2 ^ 64; omega
            have hw20_590 : r590.x20.truncate 32 = (step1 F ckc).index := by
              dsimp only [r590, step1]; rw [hw28]; simp
            refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
              (drop_old_opt_ck_590 m rb0 r590 spF elemPtr (chMid.chainKey.map .ofChainKey)
                (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) stackRem
                hpl hcode hrt hm hsp_al hstack_free helemAl helem104
                rfl rfl hx19_590 (simdCsEq_v8_15 hs4)) ?_
            sym_open_inv as ⟨r5a8, h5_sp, h5_fp, h5_19, h5_20, h5_21, h5_22, h5_27, hs5⟩
            have hx21_5 : r5a8.x21 = ckPtr := h5_21
            have hx22_5 : r5a8.x22 = newCkBuf := h5_22
            have hx27_5 : r5a8.x27 = spF + 256#64 := h5_27
            have hw20_5 : r5a8.x20.truncate 32 = (step1 F ckc).index := by
              rw [h5_20]; exact hw20_590
            clear h5_20 h5_21 h5_22 h5_27 hx19_590 hw20_590 r590
            refine reaches_forget_ptsTo (spF + 160#64) 32 (by sep_frame; exact Entails.rfl) hbs2_32 ?_
            refine reaches_forget_ptsTo (spF + 256#64) 32 (by sep_frame; exact Entails.rfl) hbs2_32 ?_
            sep_rw [Entails.of_eq hsp160]
            rw [ptsToUninit_add (addr := elemPtr + 72#64) (m := 16) (n := 16) (by decide),
                ptsToUninit_add (addr := (elemPtr + 72#64) + 16#64) (m := 8) (n := 8) (by decide),
                ptsToUninit_add (addr := ((elemPtr + 72#64) + 16#64) + 8#64) (m := 4) (n := 4) (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
            refine reaches_mat_uninit (elemPtr + 100#64) 4 (by sep_frame; exact Entails.rfl)
              fun padCk hpadCk => ?_
            have hr5 : r5a8 = { r5a8 with
                sp := spF, x29 := spF + 384#64, x19 := elemPtr,
                x21 := ckPtr, x22 := newCkBuf, x27 := spF + 256#64 } := by
              cases r5a8; dsimp only at *; rw [h5_sp, h5_fp, h5_19, hx21_5, hx22_5, hx27_5]
            rw [hr5]
            sym_steps to 0x5d4
            have hpack_optCk :
                (ptsTo (elemPtr + 72#64) .full
                    (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)) ++ leBytes64 newCkBuf) ∗
                  ptsToU64 (elemPtr + 88#64) .full (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)) ∗
                  ptsToU32 (elemPtr + 96#64) .full (r5a8.x20.truncate 32) ∗
                  ptsTo (elemPtr + 100#64) .full padCk ∗
                  ptsTo newCkBuf .full (hmacWith F (keyToBytes32 ckc.key) [0x02#8]) ∗
                  m.Block newCkBuf 32) ⊢
                OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full
                  (some (.ofChainKey (step1 F ckc))) := by
              rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 from rfl, hw20_5]
              have hkey_step : keyToBytes32 (step1 F ckc).key =
                  hmacWith F (keyToBytes32 ckc.key) [0x02#8] := by
                dsimp only [step1, chainHmac]; exact keyToBytes32_bytesToKey32_of_len32 hbs2_32
              have hv := pack_vec32_full m (elemPtr + 72#64) newCkBuf
                (keyToBytes32 (step1 F ckc).key) helem72_24 (by simp [keyToBytes32])
                hnewCkNe hnewCkBnd
              rw [hkey_step,
                  show (elemPtr + 72#64) + 16#64 = elemPtr + 88#64 by
                    simp only [BitVec.add_assoc, BitVec.reduceAdd]] at hv
              dsimp only [OptProtoChainKeyOwn, ProtoChainKeyData.ofChainKey]
              refine Entails.trans ?_ (sepExists_intro _ padCk)
              rw [pure_eq_emp ⟨helem72_32, hpadCk⟩, emp_sepConj, hkey_step,
                  show (elemPtr + 72#64) + 24#64 = elemPtr + 96#64 by
                    simp only [BitVec.add_assoc, BitVec.reduceAdd],
                  show (elemPtr + 72#64) + 28#64 = elemPtr + 100#64 by
                    simp only [BitVec.add_assoc, BitVec.reduceAdd]]
              sep_rw [hv]; sep_frame
            sep_rw [hpack_optCk]
            have hpack_elem :
                (RustVecU8Own m.Block elemPtr .full chMid.senderRatchetKey.serialize ∗
                  RustVecU8Own m.Block (elemPtr + 24#64) .full [] ∗
                  VecProtoMessageKeyOwn m.Block (elemPtr + 48#64) .full
                    (chMid.messageKeys.map .ofGenerator) ∗
                  OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full
                    (some (.ofChainKey (step1 F ckc)))) ⊢
                ProtoChainOwn m.Block elemPtr .full
                  (.ofReceiverChain { chMid with chainKey := some (step1 F ckc) }) :=
              pure_sepConj_intro_left helem104 Entails.rfl
            sep_rw [hpack_elem]
            have hset_slice := protoChainSliceOwn_set m.Block Dfrac.full
              (rsMid.receiverChains.map ProtoChainData.ofReceiverChain) rcBuf ci
              (.ofReceiverChain { chMid with chainKey := some (step1 F ckc) })
              (by simp [hci_lt])
            rw [← List.map_set] at hset_slice
            sep_rw [Entails.of_eq hset_slice,
              Entails.of_eq (ptsToU64_pair_eq (rsPtr + 8#64) rcBuf
                (BitVec.ofNat 64 rsMid.receiverChains.length)).symm]
            set rsUpd : RatchetState :=
              { rsMid with
                receiverChains := rsMid.receiverChains.set ci
                  { chMid with chainKey := some (step1 F ckc) } }
            have hpack_rs := pack_ratchetState_full m.Block rsPtr rsUpd padRs rcCap rcBuf
              hrs176 hpadRs hrs24 (by dsimp only [rsUpd]; rw [List.length_set]; exact hrcLe)
              hrc63 hrc104_63 hrcNz hrcAl hrcBnd
            dsimp only [rsUpd] at hpack_rs
            rw [List.length_set] at hpack_rs
            simp only [hrcCap_ne0, ↓reduceIte] at hpack_rs
            sep_rw [hpack_rs]
            rw [hfp_sub,
                show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 0x01#8 from rfl,
                show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) =
                  BitVec.ofNat 64 (keyToBytes32 ckc.key).length by rw [hkey32]; rfl,
                show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
            sym_bind_regs r5d4
            exact Reaches.mono_pre (by sep_frame)
              (consume_post_loop_5d4 m F rb0 r5d4 sretPtr ckPtr ckc pa sa stackRem
                (RatchetStateOwn m.Block rsPtr .full rsUpd)
                (PublicKeyAt theirEkPtr dqEk theirEk) R
                hpl hcode hrt hm hhmac hsp_bound hsp_al hstack_hmac hstack_alloc
                hpa2 hsa2 hsret_al hsret_bnd hckBnd
                rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hs5)

/-! ## 2. Entry Log-Filter Skip, Stack Merges, & Too-Far Model Helper -/

theorem reach_344_from_288 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb0 r0 : MachineRegs) (spF ckPtr : BitVec 64)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsp : r0.sp = spF) (hfp : r0.x29 = spF + 384#64)
    (hx2 : r0.x2 = ckPtr) (hsimd : SimdCsEq rb0 r0) :
    ReachesAt onExit
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x288#64)
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x344#64)
      (ctx ∗ regsOwn r0)
      (∃ₛ r1 : MachineRegs,
        ⌜r1.sp = spF ∧ r1.x29 = spF + 384#64 ∧ r1.x21 = ckPtr ∧
          r1.x22 = r0.x22 ∧ r1.x23 = r0.x23 ∧ r1.x26 = r0.x26 ∧
          r1.x27 = r0.x27 ∧ r1.x20 = r0.x20 ∧ r1.x28 = r0.x28 ∧ SimdCsEq rb0 r1⌝ ∗
        regsOwn r1) := by
  unfold ReachesAt
  have hdup_log : ctx ⊢ ctx ∗ ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 :=
    Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right ctx hlog)
  refine Reaches.mono_pre (sepConj_mono_left _ hdup_log) ?_
  have hr0 : r0 = { r0 with sp := spF, x29 := spF + 384#64, x2 := ckPtr } := by
    cases r0; dsimp only at *; rw [hsp, hfp, hx2]
  rw [hr0]
  sym_steps to 0x294; sym_branch hls25k
  · sym_bind_regs r1
    refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
    refine Entails.trans ?_ (sepExists_intro _ r1)
    rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩, emp_sepConj]
    sep_cancel
  · sym_steps to 0x2a4; sym_branch hlo_log
    sym_bind_regs r1
    refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
    refine Entails.trans ?_ (sepExists_intro _ r1)
    rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩, emp_sepConj]
    sep_cancel

theorem split_entry_frame_480 (spF : BitVec 64) :
    ptsToUninit spF 480 =
      (ptsToUninit spF 124 ∗ ptsToUninit (spF + 124#64) 4 ∗
        ptsToUninit (spF + 128#64) 16 ∗ ptsToUninit (spF + 144#64) 4 ∗
        ptsToUninit (spF + 148#64) 4 ∗ ptsToUninit (spF + 152#64) 8 ∗
        ptsToUninit (spF + 160#64) 224 ∗
        ptsToUninit (spF + 0x180#64) 16 ∗ ptsToUninit (spF + 0x190#64) 16 ∗
        ptsToUninit (spF + 0x1a0#64) 16 ∗ ptsToUninit (spF + 0x1b0#64) 16 ∗
        ptsToUninit (spF + 0x1c0#64) 16 ∗ ptsToUninit (spF + 0x1d0#64) 16) := by
  have s1 := ptsToUninit_add (addr := spF) (m := 124) (n := 356) (by decide)
  have s2 := ptsToUninit_add (addr := spF + 124#64) (m := 4) (n := 352) (by decide)
  have s3 := ptsToUninit_add (addr := spF + 128#64) (m := 16) (n := 336) (by decide)
  have s4 := ptsToUninit_add (addr := spF + 144#64) (m := 4) (n := 332) (by decide)
  have s5 := ptsToUninit_add (addr := spF + 148#64) (m := 4) (n := 328) (by decide)
  have s6 := ptsToUninit_add (addr := spF + 152#64) (m := 8) (n := 320) (by decide)
  have s7 := ptsToUninit_add (addr := spF + 160#64) (m := 224) (n := 96) (by decide)
  have s8 := ptsToUninit_add (addr := spF + 384#64) (m := 16) (n := 80) (by decide)
  have s9 := ptsToUninit_add (addr := spF + 400#64) (m := 16) (n := 64) (by decide)
  have s10 := ptsToUninit_add (addr := spF + 416#64) (m := 16) (n := 48) (by decide)
  have s11 := ptsToUninit_add (addr := spF + 432#64) (m := 16) (n := 32) (by decide)
  have s12 := ptsToUninit_add (addr := spF + 448#64) (m := 16) (n := 16) (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12
  rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12]

theorem split_288_stack (spF : BitVec 64) :
    (ptsToUninit spF 124 ∗
      ptsToUninit (spF + 128#64) 16 ∗ ptsToUninit (spF + 144#64) 4 ∗
      ptsToUninit (spF + 148#64) 4 ∗ ptsToUninit (spF + 152#64) 8 ∗
      ptsToUninit (spF + 160#64) 224) =
    (ptsToUninit spF 88 ∗ ptsToUninit (spF + 88#64) 8 ∗
      ptsToUninit (spF + 96#64) 16 ∗ ptsToUninit (spF + 112#64) 12 ∗
      ptsToUninit (spF + 128#64) 32 ∗
      ptsToUninit (spF + 160#64) 32 ∗ ptsToUninit (spF + 192#64) 64 ∗
      ptsToUninit (spF + 256#64) 32 ∗ ptsToUninit (spF + 288#64) 96) := by
  have m1 := ptsToUninit_add (addr := spF + 148#64) (m := 4) (n := 8) (by decide)
  have m2 := ptsToUninit_add (addr := spF + 144#64) (m := 4) (n := 12) (by decide)
  have m3 := ptsToUninit_add (addr := spF + 128#64) (m := 16) (n := 16) (by decide)
  have a1 := ptsToUninit_add (addr := spF) (m := 88) (n := 36) (by decide)
  have a2 := ptsToUninit_add (addr := spF + 88#64) (m := 8) (n := 28) (by decide)
  have a3 := ptsToUninit_add (addr := spF + 96#64) (m := 16) (n := 12) (by decide)
  have b1 := ptsToUninit_add (addr := spF + 160#64) (m := 32) (n := 192) (by decide)
  have b2 := ptsToUninit_add (addr := spF + 192#64) (m := 64) (n := 128) (by decide)
  have b3 := ptsToUninit_add (addr := spF + 256#64) (m := 32) (n := 96) (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd] at m1 m2 m3 a1 a2 a3 b1 b2 b3
  rw [b1, b2, b3, a1, a2, a3]
  simp only [sepConj_assoc]
  rw [← sepConj_assoc (ptsToUninit (spF + 148#64) 4) (ptsToUninit (spF + 152#64) 8), ← m1,
      ← sepConj_assoc (ptsToUninit (spF + 144#64) 4) (ptsToUninit (spF + 148#64) 12), ← m2,
      ← sepConj_assoc (ptsToUninit (spF + 128#64) 16) (ptsToUninit (spF + 144#64) 16), ← m3]

theorem merge_96_to_160 (spF : BitVec 64) :
    (ptsToUninit (spF + 96#64) 16 ∗ ptsToUninit (spF + 112#64) 12 ∗
      ptsToUninit (spF + 124#64) 4 ∗ ptsToUninit (spF + 128#64) 32) =
    ptsToUninit (spF + 96#64) 64 := by
  have j1 := ptsToUninit_add (addr := spF + 124#64) (m := 4) (n := 32) (by decide)
  have j2 := ptsToUninit_add (addr := spF + 112#64) (m := 12) (n := 36) (by decide)
  have j3 := ptsToUninit_add (addr := spF + 96#64) (m := 16) (n := 48) (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd] at j1 j2 j3
  rw [← j1, ← j2, ← j3]

end LibsignalBinary.Proofs.Protocol.DoubleRatchet2h2
