/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic.ABI
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkHdrSent -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import GeneratedLean.VDec.SpqrV5ChunkedRecvEkSimp1Decomp
import GeneratedLean.VDec.SpqrV5ChunkedRecvEkSimp2Decomp
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `send_ek` Simple Chunked Receive Transitions (`ChunkedRecvEkSimple`)

Proves `0-sorry` `AbiCallOk` contracts for the three non-MAC-verifying `send_ek` chunked receive
transitions in [LibsignalBinary](../../../README.md) via ProofLib V5 (`v0.92.0`):
1. `KeysSampled::recv_ct1_chunk` (`keys_sampled_recv_ct1_chunk_ok`, via
   `GeneratedLean.VDec.SpqrV5ChunkedRecvEkSimp2Decomp`),
2. `HeaderSent::recv_ct1_chunk` (`header_sent_recv_ct1_chunk_ok`, re-exported from `ChunkedRecvEkHdrSent`),
3. `Ct1Received::recv_ct2_chunk` (`ct1_recv_recv_ct2_chunk_ok`, via
   `GeneratedLean.VDec.SpqrV5ChunkedRecvEkSimp1Decomp`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvEkSimple
open scoped LibsignalBinary.Proofs.Common.FastSep

export LibsignalBinary.Proofs.Spqr.ChunkedRecvEkHdrSent (
  hdrSentPhysNeed hdrSentSlotsNeed hdrSentStackNeed header_sent_recv_ct1_chunk_ok
)

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  regsOwn StackBelow Reaches tpidrOwn sepConj_assoc sepConj_comm sepConj_emp emp_sepConj sepConj_mono
  sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right sepExists_intro sepExists_elim
  sepExists_mono sepExists_sepConj_left sepOr_elim sepImp_intro pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro bupd_mono bupd_frame_r pers_dup ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSig FnSpecAt atomVeneersLoaded_of_relocs)
open ProofLib.V4 (Val AllocaId AllocaSlot SymId CallConvId CallConv V4Fn V4CallSpec wpFnTerm wpBlockTerm wpOps wpTerm envGetList)
open ProofLib.V4.Tactics (wpTerm_tailCall_erased)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx Arm64AtomHints Arm64AtomCalleeDesc Arm64AbiLowerSoundTermTpidrWithEnv FrameChunksAbLayout
  checkArm64Atom callConvToCallSig? readCallConvArgs readCallConvRets allocaRes aapcs64SretCallSig frameChunksAb
  arm64V4Arch arm64AtomBridge_abiLowerSoundTermTpidrWith_tailAlloc V4CallSpec.toCallSpec V4CallSpec.withTailAlloca
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec wpOps_call_mkV4GprSpec_void_erased wpOps_call_mkV4GprSpec_ret64_erased)
open ProofLib.Arm64.V5 (mkV4SretSpec aapcs64GprVals bupd_pair)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (ErrnoOwn memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Epoch Chunk Point Poly PolyEncoder PolyDecoder EncodingError MlKem spqrPolyApi spqrAuthApi)
open GeneratedLean.VDec.SpqrV5ChunkedRecvEkSimp1Decomp (
  spqrChunkedRecvEkSimp1_cc spqrChunkedRecvEkSimp1_ccEntries spqrChunkedRecvEkSimp1_ccTable
  spqrChunkedRecvEkSimp1_hints spqrChunkedRecvEkSimp1_l1 spqrChunkedRecvEkSimp1_l2
)
open GeneratedLean.VDec.SpqrV5ChunkedRecvEkSimp2Decomp (
  spqrChunkedRecvEkSimp2_cc spqrChunkedRecvEkSimp2_ccEntries spqrChunkedRecvEkSimp2_ccTable
  spqrChunkedRecvEkSimp2_hints spqrChunkedRecvEkSimp2_l1 spqrChunkedRecvEkSimp2_l2
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn AuthenticatorOwn ChunkOwn PolyEncoderOwn PolyDecoderOwn PointSliceOwn PolySliceOwn
  spqrPolyDecoderAddChunkSym spqrPolyEncoderEncodeBytesSym
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound relocatable_spqrByteVecOwn relocatable_authenticatorOwn
  relocatable_polyEncoderOwn relocatable_polyDecoderOwn ptsToUninit_split2
)
open LibsignalBinary.Proofs.Spqr.PolyBase (PolyDecoderWf PolyEncoderEncodeResOwn reclaim_byteVec_buf)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedHeaderSentOwn UnchunkedEkSentOwn UnchunkedEkSentCt1ReceivedOwn
  ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn ChunkedEkSentCt1ReceivedOwn dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx DecoderRecvWf keysSampledRecvCt1ChunkAtom ct1RecvRecvCt2ChunkAtom dropGluePoly16Atom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps freeBlockNoRefundSpec polyEncoderEncodeBytesCallSpec polyDecoderAddChunkCallSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (keysSampledRecvCt1ChunkSpec ct1RecvRecvCt2ChunkSpec)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase (
  emptyPolyDecoder emptyPolyDecoder_wf unpack_keysSampled_ok unpack_ct1Recv_ok ptsToUninit_393_slots
  relocatable_auth_dk_ct1 ptsTo_48_split ptsTo_48_split_add ptsTo_96_split ptsTo_96_split_add
  polyEncoder_prepare_drop merge_self_1f8 polyEncoder_expose_word0 leBytes64_eq_self leBytes128_eq_self
  ptsTo_24_to_16_8 ptsToU64_48_emptyPolyDecoderOwn cap_eq_zero_of_bv
)

/-! ## 1. Resource Budgets & Local Helpers -/

@[expose] def keysSampledPhysNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F)) : Nat :=
  deps.addChunkPhysNeed + deps.encodeBytesPhysNeed s.uc.ek.length

@[expose] def keysSampledSlotsNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F)) : Nat :=
  deps.addChunkSlotsNeed + deps.encodeBytesSlotsNeed s.uc.ek.length

@[expose] def keysSampledStackNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  Nat.max (0x3d0 + Nat.max deps.addChunkSN (Nat.max deps.encodeBytesSN deps.deallocSN))
    deps.dropPoly16SN

@[expose] def ct1RecvPhysNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  deps.addChunkPhysNeed

@[expose] def ct1RecvSlotsNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  deps.addChunkSlotsNeed

@[expose] def ct1RecvStackNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  Nat.max (0x1c0 + deps.addChunkSN) deps.dropPoly16SN

private theorem heap_dup_tpidr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pa sa : Nat) :
    m.Heap pa sa ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ m.Heap pa sa := by
  rw [m.heap_eq_errno_sep]
  have herr : ErrnoOwn ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ ErrnoOwn := by
    unfold ErrnoOwn; refine sepExists_elim fun tp => sepExists_elim fun e => ?_
    refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup (tpidrOwn .discarded tp)))) ?_
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_right (tpidrOwn .discarded tp)
      (Entails.trans (sepExists_intro (fun e' => tpidrOwn .discarded tp ∗ AtomSep.ptsToU32 (tp - 0xa4#64) .full e') e)
        (sepExists_intro (fun t' => ∃ₛ e' : BitVec 32, tpidrOwn .discarded t' ∗ AtomSep.ptsToU32 (t' - 0xa4#64) .full e') tp)))
      (sepExists_intro (fun t => tpidrOwn .discarded t ∗ _) tp))
  exact Entails.trans (sepConj_mono_left _ herr)
    (Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_mono fun _ => by sep_perm))

private theorem sepExists_pull_right {α : Type} (A : SepProp) (f : α → SepProp) :
    (A ∗ ∃ₛ x : α, f x) ⊢ ∃ₛ x : α, (A ∗ f x) := by
  rw [sepConj_comm, sepExists_sepConj_left]; exact sepExists_mono fun _ => Entails.of_eq (sepConj_comm _ _)

private theorem elim_ex2_pure {α β : Type} {f : α → β → Prop} {g : α → β → SepProp} {R Q : SepProp}
    (h : ∀ a b, f a b → (g a b ∗ R) ⊢ Q) : ((∃ₛ a, ∃ₛ b, ⌜f a b⌝ ∗ g a b) ∗ R) ⊢ Q := by
  rw [sepExists_sepConj_left]; refine sepExists_elim fun a => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun b => ?_
  rw [sepConj_assoc]; exact pure_sepConj_elim_left (h a b)

private theorem abiCallOk_of_tpidrWithEnv_preTpidr {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {abiSpec : AbiSpec} {postFn : MachineRegs → List Val → SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hLower : Arm64AbiLowerSoundTermTpidrWithEnv onExit entry ctx envCtx cc stackNeed .sysv abPred fn)
    (hPreTp : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, postFn rb (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hWp : ∀ (tp : BitVec 64) (rb : MachineRegs) (ab : AllocaId → BitVec 64), abPred ab →
      (abiSpec.pre rb ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ postFn rb rets))
          (fun rets => |==> postFn rb rets) (fun o _ => onExit o) (readCallConvArgs cc rb)) :
    AbiCallOk onExit entry ctx abiSpec .sysv := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap
  have hPull : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ abiSpec.pre rb) ⊢
      ∃ₛ tp : BitVec 64, (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ abiSpec.pre rb) ∗ tpidrOwn .discarded tp :=
    Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPreTp rb))))
      (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_pull_right _ _)))
        (Entails.trans (sepConj_mono_right _ (sepExists_pull_right _ _))
          (Entails.trans (sepExists_pull_right _ _) (sepExists_mono fun _ => by sep_perm))))
  refine Reaches.mono_pre hPull (Reaches.exists_left fun tp => ?_)
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap (postFn rb) (postFn rb) hsp (Nat.le_trans hStack hcap)
  exact Reaches.conseq
    (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepImp_intro (Entails.trans (hWp tp rb ab hAb) (ProofLib.V4.uninitBupd_intro arm64V4Arch.logic _)))))))
    (fun _ => Entails.trans (sepConj_elim_left _ _) (sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepOr_elim (hPost rb rb') (hPost rb rb'))))))) hReach

private theorem spqrByteVecOwn_unpack_flat (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block hdrPtr .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo bufPtr .full bs ∗
        (if cap = 0 then emp else ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap) := by
  unfold SpqrByteVecOwn; refine sepExists_elim fun cap => sepExists_elim fun bufPtr => pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (pure_sepConj_intro_left hp Entails.rfl)
  by_cases hc : cap = 0
  · subst hc; have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hbs
    simp only [↓reduceIte, ptsTo_nil, sepConj_emp]; exact Entails.rfl
  · simp only [hc, ↓reduceIte]; sep_perm

/-! ## 2. Shared V5 Callee Specs -/

private def addChunkV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac) (dec dec' : PolyDecoder) (chunk : Chunk)
    (pa sa physNeed slotsNeed : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 2 0
    (fun xs => ⌜xs = [selfPtr, chunkPtr] ∧ dec.addChunk chunk = .ok dec' ∧ PolyDecoderWf dec ∧
        selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ chunkPtr.toNat + 34 ≤ 2 ^ 64 ∧
        physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗ PolyDecoderOwn block selfPtr .full dec ∗ ChunkOwn chunkPtr dqChunk chunk ∗ heap pa sa)
    (fun _ _ => ∃ₛ pa' : Nat, ∃ₛ sa' : Nat, ⌜pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa' ∧ PolyDecoderWf dec' ∧
        dec'.ptsNeeded = dec.ptsNeeded⌝ ∗ PolyDecoderOwn block selfPtr .full dec' ∗ ChunkOwn chunkPtr dqChunk chunk ∗ heap pa' sa')

private def encodeBytesV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr srcPtr : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (res : Except EncodingError PolyEncoder) (pa sa physNeed slotsNeed : Nat) : V4CallSpec SepProp :=
  mkV4SretSpec 2 2
    (fun sret xs => ⌜sret = outPtr ∧ xs = [srcPtr, BitVec.ofNat 64 bs.length] ∧ PolyEncoder.encodeBytes bs = .ok res ∧
        outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64 ∧
        srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
      ptsToUninit outPtr 0x190 ∗ ptsTo srcPtr dqSrc bs ∗ heap pa sa)
    (fun _ _ => ∃ₛ pa' : Nat, ∃ₛ sa' : Nat, ⌜pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
      PolyEncoderEncodeResOwn block outPtr res ∗ ptsTo srcPtr dqSrc bs ∗ heap pa' sa')

private def memcpyV4Spec (ccId : CallConvId) (dq : Dfrac) (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 3 1
    (fun xs => ∃ₛ dst : BitVec 64, ∃ₛ src : BitVec 64, ∃ₛ n : BitVec 64,
      ⌜xs = [dst, src, n] ∧ bs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst n.toNat ∗ ptsTo src dq bs)
    (fun xs rs => ∃ₛ dst : BitVec 64, ∃ₛ src : BitVec 64, ∃ₛ n : BitVec 64,
      ⌜xs = [dst, src, n] ∧ rs = [dst]⌝ ∗ ptsTo dst .full bs ∗ ptsTo src dq bs)

private def deallocV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 4 3 0
    (fun xs => ⌜xs = [ptr, BitVec.ofNat 64 req, 1#64] ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap pa sa)
    (fun _ _ => heap pa sa)

private def dropPoly16V4Spec (ccId : CallConvId) (heap : Nat → Nat → SepProp)
    (ptr : BitVec 64) (own : SepProp) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 1 0
    (fun xs => ⌜xs = [ptr] ∧ ptr.toNat + 0x180 ≤ 2 ^ 64⌝ ∗ own ∗ heap pa sa)
    (fun _ _ => ∃ₛ pa' : Nat, ⌜pa ≤ pa'⌝ ∗ ptsToUninit ptr 0x180 ∗ heap pa' sa)

private theorem addChunkV4Spec_fnSpecAt {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (p c : BitVec 64) (dq : Dfrac) (d d' : PolyDecoder) (ch : Chunk) (pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr spqrPolyDecoderAddChunkSym)
      (V4CallSpec.toCallSpec (CallSig.c 2 0 deps.addChunkSN .sysv)
        (addChunkV4Spec m.Heap m.Block p c dq d d' ch pa sa deps.addChunkPhysNeed deps.addChunkSlotsNeed)) :=
  FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => by
    dsimp only [polyDecoderAddChunkCallSpec]
    refine pure_sepConj_elim_left fun ⟨hxs, h2, h3, h4, h5, h6, h7, h8⟩ => ?_
    simp only [aapcs64GprVals, List.cons.injEq, and_true] at hxs
    exact pure_sepConj_intro_left ⟨hxs.1, hxs.2, h2, h3, h4, h5, h6, h7, h8⟩ Entails.rfl)
    (fun _ _ => Entails.rfl) (deps.poly_add_chunk_ok p c dq d d' ch pa sa)

private theorem encodeBytesV4Spec_fnSpecAt {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (o s : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (res : Except EncodingError PolyEncoder) (pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr spqrPolyEncoderEncodeBytesSym)
      (V4CallSpec.toCallSpec (aapcs64SretCallSig 2 deps.encodeBytesSN .sysv)
        (encodeBytesV4Spec m.Heap m.Block o s dq bs res pa sa (deps.encodeBytesPhysNeed bs.length) (deps.encodeBytesSlotsNeed bs.length))) :=
  FnSpecAt.ofAbiCallOk_sret (Nat.le_refl _) (fun _ => by
    dsimp only [polyEncoderEncodeBytesCallSpec]
    refine pure_sepConj_elim_left fun ⟨h1, hxs, h3, h4, h5, h6, h7, h8, h9⟩ => ?_
    simp only [aapcs64GprVals, List.cons.injEq, and_true] at hxs
    exact pure_sepConj_intro_left ⟨h1, hxs.1, hxs.2, h3, h4, h5, h6, h7, h8, h9⟩ Entails.rfl)
    (fun _ _ => Entails.rfl) (deps.poly_encode_bytes_ok o s dq bs res pa sa)

private theorem memcpyV4Spec_fnSpecAt {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (ccId : CallConvId) (dq : Dfrac) (bs : List (BitVec 8)) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy") (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) (memcpyV4Spec ccId dq bs)) :=
  FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => by
    dsimp only [memcpyUninitSpec]
    refine sepExists_elim fun _ => sepExists_elim fun _ => sepExists_elim fun _ => pure_sepConj_elim_left fun ⟨hxs, h1, h2, h3⟩ => ?_
    simp only [aapcs64GprVals, List.cons.injEq, and_true] at hxs; rcases hxs with ⟨rfl, rfl, rfl⟩
    exact pure_sepConj_intro_left ⟨h1, h2, h3⟩ Entails.rfl)
    (fun rb rb' => by
      dsimp only [memcpyUninitSpec, aapcs64GprVals]
      refine Entails.trans (Q := ⌜rb'.x0 = rb.x0⌝ ∗ ptsTo rb.x0 .full bs ∗ ptsTo rb.x1 dq bs) (by sep_perm)
        (pure_sepConj_elim_left fun hret => ?_)
      refine Entails.trans ?_ (sepExists_intro _ rb.x0); refine Entails.trans ?_ (sepExists_intro _ rb.x1)
      refine Entails.trans ?_ (sepExists_intro _ rb.x2)
      exact pure_sepConj_intro_left ⟨rfl, by simp [hret]⟩ Entails.rfl)
    (deps.memcpy_ok dq bs)

private theorem deallocV4Spec_fnSpecAt {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (ptr : BitVec 64) (req pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr rustDeallocSym)
      (V4CallSpec.toCallSpec (CallSig.c 3 0 deps.deallocSN .sysv) (deallocV4Spec m.Heap m.Block ptr req pa sa)) :=
  FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => by
    dsimp only [freeBlockNoRefundSpec]; refine pure_sepConj_elim_left fun ⟨hxs, hne⟩ => ?_
    simp only [aapcs64GprVals, List.cons.injEq, and_true] at hxs
    exact pure_sepConj_intro_left ⟨hxs.1, hne⟩ Entails.rfl)
    (fun _ _ => Entails.rfl) (deps.dealloc_no_refund_ok ptr req pa sa)

private def dropPoly16TailPred {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64)
    (ccId : CallConvId) (spec : V4CallSpec SepProp) : Prop :=
  (∃ (ptr : BitVec 64) (pts : List Point) (pa sa : Nat), pts.length = 16 ∧
    spec = V4CallSpec.withTailAlloca allocas ab (dropPoly16V4Spec ccId m.Heap ptr (PointSliceOwn m.Block ptr .full pts) pa sa)) ∨
  (∃ (ptr : BitVec 64) (polys : List Poly) (pa sa : Nat), polys.length = 16 ∧
    spec = V4CallSpec.withTailAlloca allocas ab (dropPoly16V4Spec ccId m.Heap ptr (PolySliceOwn m.Block ptr .full polys) pa sa))

private theorem dropPoly16TailPred_of_ex {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64)
    (ccId : CallConvId) (ptr : BitVec 64) (own : SepProp) (pa sa : Nat)
    (h : (∃ pts, pts.length = 16 ∧ own = PointSliceOwn m.Block ptr .full pts) ∨
         (∃ polys, polys.length = 16 ∧ own = PolySliceOwn m.Block ptr .full polys)) :
    dropPoly16TailPred m allocas ab ccId (V4CallSpec.withTailAlloca allocas ab (dropPoly16V4Spec ccId m.Heap ptr own pa sa)) := by
  rcases h with ⟨pts, h16, rfl⟩ | ⟨polys, h16, rfl⟩
  · exact Or.inl ⟨ptr, pts, pa, sa, h16, rfl⟩
  · exact Or.inr ⟨ptr, polys, pa, sa, h16, rfl⟩

private theorem dropPoly16_tailAlloc_ok {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64)
    (ccId : CallConvId) {spec : V4CallSpec SepProp} (hCall : dropPoly16TailPred m allocas ab ccId spec) :
    ∃ base : V4CallSpec SepProp,
      (∀ args, spec.pre args ⊢ |==> (allocaRes allocas ab ∗ base.pre args)) ∧
      (∀ args rets, base.post args rets ⊢ spec.post args rets) ∧
      (ctx ⊢ FnSpecAt onExit (pl.atomAddr dropGluePoly16Atom.id)
        (V4CallSpec.toCallSpec (CallSig.c 1 0 deps.dropPoly16SN .sysv) base)) := by
  have mkFn : ∀ ptr own pa sa,
      AbiCallOk onExit (pl.atomAddr dropGluePoly16Atom.id) ctx (dropGlueSpec m.Heap ptr 0x180 own pa sa deps.dropPoly16SN) →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr dropGluePoly16Atom.id)
        (V4CallSpec.toCallSpec (CallSig.c 1 0 deps.dropPoly16SN .sysv) (dropPoly16V4Spec ccId m.Heap ptr own pa sa)) :=
    fun ptr own pa sa hok => FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => by
      dsimp only [dropGlueSpec]; refine pure_sepConj_elim_left fun ⟨hxs, hbnd⟩ => ?_
      simp only [aapcs64GprVals, List.cons.injEq, and_true] at hxs
      exact pure_sepConj_intro_left ⟨hxs, hbnd⟩ Entails.rfl) (fun _ _ => Entails.rfl) hok
  rcases hCall with ⟨ptr, pts, pa, sa, h16, rfl⟩ | ⟨ptr, polys, pa, sa, h16, rfl⟩
  · exact ⟨dropPoly16V4Spec ccId m.Heap ptr _ pa sa, fun _ => bupd_frame_r _ _, fun _ _ => Entails.rfl,
      mkFn ptr _ pa sa (deps.drop_poly16_pts_ok ptr pts pa sa h16)⟩
  · exact ⟨dropPoly16V4Spec ccId m.Heap ptr _ pa sa, fun _ => bupd_frame_r _ _, fun _ _ => Entails.rfl,
      mkFn ptr _ pa sa (deps.drop_poly16_polys_ok ptr polys pa sa h16)⟩

private theorem atomVeneers_of_reloc_all {ctx : SepProp} {pl : LinkPlacement}
    (atom : AtomSep.ObjLink.CodeAtom) (offs : List Nat)
    (hall : (atom.relocs.all fun x => !(x.kind == .call26 || x.kind == .jump26) || decide (x.offset ∈ offs)) = true)
    (hven : ∀ off ∈ offs, pl.veneerAt atom.id off = none) :
    ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded atom pl := by
  refine Entails.trans (Entails.of_eq (emp_sepConj ctx).symm)
    (Entails.trans (sepConj_mono_left _ (atomVeneersLoaded_of_relocs fun r hr hk => ?_)) (sepConj_elim_left _ _))
  have hr' := List.all_eq_true.mp hall r hr
  have hck : (r.kind == .call26 || r.kind == .jump26) = true := by rcases hk with h | h <;> simp [h]
  simp only [hck, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hr'; exact hven r.offset hr'

/-! ## 3. `Ct1Received::recv_ct2_chunk` & `KeysSampled::recv_ct1_chunk` Lowering -/

private def simp1Hints : Arm64AtomHints :=
  { spqrChunkedRecvEkSimp1_hints with
    callees := spqrChunkedRecvEkSimp1_hints.callees.filter (·.sym != 2),
    tailAllocCallees := spqrChunkedRecvEkSimp1_hints.callees.filter (·.sym == 2) }

private theorem simp1_atom_ok :
    checkArm64Atom ct1RecvRecvCt2ChunkAtom spqrChunkedRecvEkSimp1_ccTable simp1Hints spqrChunkedRecvEkSimp1_l1 = true := by
  decide +kernel

private theorem simp1_relocs_ok :
    (ct1RecvRecvCt2ChunkAtom.relocs.all fun x =>
      !(x.kind == .call26 || x.kind == .jump26) || decide (x.offset ∈ [0xa4, 0xd4, 0xec, 0x108])) = true := by
  decide +kernel

private def simp1EnvCtx {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (ab : AllocaId → BitVec 64) : Arm64EnvCtx where
  symAddr _ := 0#64
  callConvs := spqrChunkedRecvEkSimp1_ccTable
  calls sym ccId spec :=
    match sym, ccId with
    | 0, 1 => ∃ p c dq d d' ch pa sa,
        spec = addChunkV4Spec m.Heap m.Block p c dq d d' ch pa sa deps.addChunkPhysNeed deps.addChunkSlotsNeed
    | 1, 2 => ∃ dq bs, spec = memcpyV4Spec 2 dq bs
    | 2, 3 => dropPoly16TailPred m spqrChunkedRecvEkSimp1_l1.allocas ab 3 spec
    | _, _ => False
  callsInd _ _ _ := False

private theorem simp1_lower {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    {m : MallocngIface onExit pl} (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m) :
    Arm64AbiLowerSoundTermTpidrWithEnv onExit (pl.atomAddr ct1RecvRecvCt2ChunkAtom.id) ctx
      (simp1EnvCtx deps) spqrChunkedRecvEkSimp1_cc (448 + max deps.addChunkSN (deps.dropPoly16SN - 448)) .sysv
      (FrameChunksAbLayout 448 simp1Hints.chunks) spqrChunkedRecvEkSimp1_l2 := by
  let maxCS := max deps.addChunkSN (deps.dropPoly16SN - 448)
  refine Arm64AbiLowerSoundTermTpidrWithEnv.of_refines (fnHi := spqrChunkedRecvEkSimp1_l2)
    (fnLo := spqrChunkedRecvEkSimp1_l1) (hPers := hPers) rfl (Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers spqrChunkedRecvEkSimp1_l1
      ProofLib.V4.L2.L2Hints.default (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermTpidrWith_tailAlloc onExit ct1RecvRecvCt2ChunkAtom pl ctx
      spqrChunkedRecvEkSimp1_ccTable spqrChunkedRecvEkSimp1_cc simp1Hints spqrChunkedRecvEkSimp1_l1
      (simp1EnvCtx deps) maxCS (fun d => if d.sym == 0 then deps.addChunkSN else 0) (fun _ => deps.dropPoly16SN)
      (hcc := rfl) (hPres := fun _ h => h) (hCode := Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel))
      (hVen := atomVeneers_of_reloc_all ct1RecvRecvCt2ChunkAtom _ simp1_relocs_ok hpl.ven_ct1_recv) (hChk := simp1_atom_ok)
      (hStackLe := by
        intro d hd; simp only [simp1Hints, spqrChunkedRecvEkSimp1_hints, List.filter] at hd
        rcases List.mem_cons.mp hd with rfl | hd
        · change deps.addChunkSN ≤ maxCS; omega
        · rcases List.mem_cons.mp hd with rfl | hd
          · change 0 ≤ maxCS; omega
          · cases hd)
      (hTailAllocStackLe := by
        intro d hd; simp only [simp1Hints, spqrChunkedRecvEkSimp1_hints, List.filter] at hd
        rcases List.mem_cons.mp hd with rfl | hd
        · dsimp only [simp1Hints, spqrChunkedRecvEkSimp1_hints, maxCS]; omega
        · cases hd)
      (hCalls := by
        intro ab desc calleeCc sig spec _ hd hCc hSig hCall
        simp only [simp1Hints, spqrChunkedRecvEkSimp1_hints, List.filter] at hd
        rcases List.mem_cons.mp hd with rfl | hd
        · dsimp only [spqrChunkedRecvEkSimp1_ccTable, spqrChunkedRecvEkSimp1_ccEntries] at hCc; cases hCc
          dsimp only [callConvToCallSig?] at hSig; cases hSig; dsimp only [simp1EnvCtx] at hCall
          rcases hCall with ⟨p, c, dq, d, d', ch, pa, sa, rfl⟩
          exact ⟨rfl, by rw [LinkPlacement.resolveTarget_sym_zero]; exact addChunkV4Spec_fnSpecAt deps p c dq d d' ch pa sa⟩
        · rcases List.mem_cons.mp hd with rfl | hd
          · dsimp only [spqrChunkedRecvEkSimp1_ccTable, spqrChunkedRecvEkSimp1_ccEntries] at hCc; cases hCc
            dsimp only [callConvToCallSig?] at hSig; cases hSig; dsimp only [simp1EnvCtx] at hCall
            rcases hCall with ⟨dq, bs, rfl⟩
            exact ⟨rfl, by rw [LinkPlacement.resolveTarget_sym_zero]; exact memcpyV4Spec_fnSpecAt deps 2 dq bs⟩
          · cases hd)
      (hTailAllocCalls := by
        intro ab desc calleeCc sig spec _ hd hCc hSig hCall
        simp only [simp1Hints, spqrChunkedRecvEkSimp1_hints, List.filter] at hd
        rcases List.mem_cons.mp hd with rfl | hd
        · dsimp only [spqrChunkedRecvEkSimp1_ccTable, spqrChunkedRecvEkSimp1_ccEntries] at hCc; cases hCc
          dsimp only [callConvToCallSig?] at hSig; cases hSig; rw [LinkPlacement.resolveTarget_atom_zero]
          exact ⟨rfl, dropPoly16_tailAlloc_ok deps spqrChunkedRecvEkSimp1_l1.allocas ab 3 hCall⟩
        · cases hd)
      (hNoPlainTailAlloca := Or.inr (Or.inl rfl)))

private def simp2Hints : Arm64AtomHints :=
  { spqrChunkedRecvEkSimp2_hints with
    callees := spqrChunkedRecvEkSimp2_hints.callees.filter (·.sym != 4),
    tailAllocCallees := spqrChunkedRecvEkSimp2_hints.callees.filter (·.sym == 4) }

private theorem simp2_atom_ok :
    checkArm64Atom keysSampledRecvCt1ChunkAtom spqrChunkedRecvEkSimp2_ccTable simp2Hints spqrChunkedRecvEkSimp2_l1 = true := by
  decide +kernel

private theorem simp2_relocs_ok :
    (keysSampledRecvCt1ChunkAtom.relocs.all fun x => !(x.kind == .call26 || x.kind == .jump26) ||
      decide (x.offset ∈ [0xb4, 0xe8, 0x104, 0x114, 0x140, 0x160, 0x17c, 0x1a8])) = true := by decide +kernel

private def simp2EnvCtx {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (ab : AllocaId → BitVec 64) : Arm64EnvCtx where
  symAddr s := if s == 5 then match spqrChunkedRecvEkSimp2_hints.syms with | d :: _ => pl.resolveTarget d.target d.addend | [] => 0#64 else 0#64
  callConvs := spqrChunkedRecvEkSimp2_ccTable
  calls sym ccId spec :=
    match sym, ccId with
    | 0, 1 => ∃ p c dq d d' ch pa sa, spec = addChunkV4Spec m.Heap m.Block p c dq d d' ch pa sa deps.addChunkPhysNeed deps.addChunkSlotsNeed
    | 1, 2 => ∃ o s dq bs r pa sa, spec = encodeBytesV4Spec m.Heap m.Block o s dq bs r pa sa (deps.encodeBytesPhysNeed bs.length) (deps.encodeBytesSlotsNeed bs.length)
    | 2, 3 => ∃ dq bs, spec = memcpyV4Spec 3 dq bs
    | 3, 4 => ∃ ptr req pa sa, spec = deallocV4Spec m.Heap m.Block ptr req pa sa
    | 4, 5 => dropPoly16TailPred m spqrChunkedRecvEkSimp2_l1.allocas ab 5 spec
    | _, _ => False
  callsInd _ _ _ := False

private theorem simp2_lower {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    {m : MallocngIface onExit pl} (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m) :
    Arm64AbiLowerSoundTermTpidrWithEnv onExit (pl.atomAddr keysSampledRecvCt1ChunkAtom.id) ctx
      (simp2EnvCtx deps) spqrChunkedRecvEkSimp2_cc
      (976 + max (max deps.addChunkSN (max deps.encodeBytesSN deps.deallocSN)) (deps.dropPoly16SN - 976)) .sysv
      (FrameChunksAbLayout 976 simp2Hints.chunks) spqrChunkedRecvEkSimp2_l2 := by
  let maxCS := max (max deps.addChunkSN (max deps.encodeBytesSN deps.deallocSN)) (deps.dropPoly16SN - 976)
  refine Arm64AbiLowerSoundTermTpidrWithEnv.of_refines (fnHi := spqrChunkedRecvEkSimp2_l2)
    (fnLo := spqrChunkedRecvEkSimp2_l1) (hPers := hPers) rfl (Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers spqrChunkedRecvEkSimp2_l1
      ProofLib.V4.L2.L2Hints.default (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermTpidrWith_tailAlloc onExit keysSampledRecvCt1ChunkAtom pl ctx
      spqrChunkedRecvEkSimp2_ccTable spqrChunkedRecvEkSimp2_cc simp2Hints spqrChunkedRecvEkSimp2_l1
      (simp2EnvCtx deps) maxCS
      (fun d => if d.sym == 0 then deps.addChunkSN else if d.sym == 1 then deps.encodeBytesSN else if d.sym == 3 then deps.deallocSN else 0)
      (fun _ => deps.dropPoly16SN) (hcc := rfl) (hPres := fun _ h => h)
      (hCode := Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel))
      (hVen := atomVeneers_of_reloc_all keysSampledRecvCt1ChunkAtom _ simp2_relocs_ok hpl.ven_keys_sampled) (hChk := simp2_atom_ok)
      (hStackLe := by
        intro d hd; simp only [simp2Hints, spqrChunkedRecvEkSimp2_hints, List.filter] at hd
        rcases List.mem_cons.mp hd with rfl | hd; · change deps.addChunkSN ≤ maxCS; omega
        rcases List.mem_cons.mp hd with rfl | hd; · change deps.encodeBytesSN ≤ maxCS; omega
        rcases List.mem_cons.mp hd with rfl | hd; · change 0 ≤ maxCS; omega
        rcases List.mem_cons.mp hd with rfl | hd; · change deps.deallocSN ≤ maxCS; omega
        rcases List.mem_cons.mp hd with rfl | hd; · change 0 ≤ maxCS; omega
        cases hd)
      (hTailAllocStackLe := by
        intro d hd; simp only [simp2Hints, spqrChunkedRecvEkSimp2_hints, List.filter] at hd
        rcases List.mem_cons.mp hd with rfl | hd
        · dsimp only [simp2Hints, spqrChunkedRecvEkSimp2_hints, maxCS]; omega
        · cases hd)
      (hCalls := by
        intro ab desc calleeCc sig spec _ hd hCc hSig hCall
        simp only [simp2Hints, spqrChunkedRecvEkSimp2_hints, List.filter] at hd
        rcases List.mem_cons.mp hd with rfl | hd
        · dsimp only [spqrChunkedRecvEkSimp2_ccTable, spqrChunkedRecvEkSimp2_ccEntries] at hCc; cases hCc
          dsimp only [callConvToCallSig?] at hSig; cases hSig; dsimp only [simp2EnvCtx] at hCall
          rcases hCall with ⟨p, c, dq, d, d', ch, pa, sa, rfl⟩
          exact ⟨rfl, by rw [LinkPlacement.resolveTarget_sym_zero]; exact addChunkV4Spec_fnSpecAt deps p c dq d d' ch pa sa⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · dsimp only [spqrChunkedRecvEkSimp2_ccTable, spqrChunkedRecvEkSimp2_ccEntries] at hCc; cases hCc
          dsimp only [callConvToCallSig?] at hSig; cases hSig; dsimp only [simp2EnvCtx] at hCall
          rcases hCall with ⟨o, s, dq, bs, r, pa, sa, rfl⟩
          exact ⟨rfl, by rw [LinkPlacement.resolveTarget_sym_zero]; exact encodeBytesV4Spec_fnSpecAt deps o s dq bs r pa sa⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · dsimp only [spqrChunkedRecvEkSimp2_ccTable, spqrChunkedRecvEkSimp2_ccEntries] at hCc; cases hCc
          dsimp only [callConvToCallSig?] at hSig; cases hSig; dsimp only [simp2EnvCtx] at hCall
          rcases hCall with ⟨dq, bs, rfl⟩
          exact ⟨rfl, by rw [LinkPlacement.resolveTarget_sym_zero]; exact memcpyV4Spec_fnSpecAt deps 3 dq bs⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · dsimp only [spqrChunkedRecvEkSimp2_ccTable, spqrChunkedRecvEkSimp2_ccEntries] at hCc; cases hCc
          dsimp only [callConvToCallSig?] at hSig; cases hSig; dsimp only [simp2EnvCtx] at hCall
          rcases hCall with ⟨ptr, req, pa, sa, rfl⟩
          exact ⟨rfl, by rw [LinkPlacement.resolveTarget_sym_zero]; exact deallocV4Spec_fnSpecAt deps ptr req pa sa⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · dsimp only [simp2EnvCtx] at hCall; exact False.elim hCall
        cases hd)
      (hTailAllocCalls := by
        intro ab desc calleeCc sig spec _ hd hCc hSig hCall
        simp only [simp2Hints, spqrChunkedRecvEkSimp2_hints, List.filter] at hd
        rcases List.mem_cons.mp hd with rfl | hd
        · dsimp only [spqrChunkedRecvEkSimp2_ccTable, spqrChunkedRecvEkSimp2_ccEntries] at hCc; cases hCc
          dsimp only [callConvToCallSig?] at hSig; cases hSig; rw [LinkPlacement.resolveTarget_atom_zero]
          exact ⟨rfl, dropPoly16_tailAlloc_ok deps spqrChunkedRecvEkSimp2_l1.allocas ab 5 hCall⟩
        · cases hd)
      (hSyms := by
        intro ab desc _ hd; simp only [simp2Hints, spqrChunkedRecvEkSimp2_hints] at hd
        rcases List.mem_cons.mp hd with rfl | hd
        · dsimp only [simp2EnvCtx, spqrChunkedRecvEkSimp2_hints]; rfl
        · cases hd)
      (hNoPlainTailAlloca := Or.inr (Or.inl rfl)))

/-! ## 5. Main Theorems -/

private theorem ptsTo_encodeLE_w64 (p v : BitVec 64) : ptsTo p .full (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 p .full v := rfl
private theorem ptsTo_leBytes64 (p v : BitVec 64) : ptsTo p .full (leBytes64 v) = ptsToU64 p .full v := rfl
private theorem ptsTo_encodeLE_w8 (p : BitVec 64) (v : BitVec 8) : ptsTo p .full (Val.encodeLE .w8 (.int .w8 v)) = ptsToU8 p .full v := rfl
private theorem ptsTo_encodeLE_w128 (p : BitVec 64) (v : BitVec 128) : ptsTo p .full (Val.encodeLE .w128 (.v128 v)) = ptsTo p .full (leBytes128 v) := rfl

private theorem wpOps_cons_load_materialize_uninit {envCtx : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : ProofLib.V4.MemW} {addr : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    (uAddr : BitVec 64) (uLen : Nat) (R : SepProp)
    (h : ∀ bs : List (BitVec 8), bs.length = uLen →
      (ptsTo uAddr .full bs ∗ R) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addr :: rest) env k) :
    (ptsToUninit uAddr uLen ∗ R) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addr :: rest) env k :=
  ProofLib.V4.wpOp_load_materialize_uninit arm64V4Arch envCtx cfg ab onExit w addr env
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) uAddr uLen R h

private theorem wpOps_cons_load_bupd {envCtx : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : ProofLib.V4.MemW} {addr : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {P Q : SepProp} (hUpd : P ⊢ |==> Q)
    (hCont : Q ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addr :: rest) env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addr :: rest) env k :=
  Entails.trans hUpd (Entails.trans (bupd_mono hCont)
    (ProofLib.Arm64.V5.instElimBupdArm64WpOpsLoad envCtx cfg ab onExit w addr rest env k).elim_bupd)

private theorem polyEncoder_prepare_drop_ex (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (enc : spqrPolyApi.PolyEncoder) :
    PolyEncoderOwn block p .full enc ⊢
      |==> (∃ₛ own : SepProp,
        ⌜(∃ pts, pts.length = 16 ∧ own = PointSliceOwn block (p + 8#64) .full pts) ∨
         (∃ polys, polys.length = 16 ∧ own = PolySliceOwn block (p + 8#64) .full polys)⌝ ∗
        ptsToUninit p 8 ∗ ptsToUninit (p + 0x188#64) 8 ∗ own) := by
  refine Entails.trans (polyEncoder_prepare_drop block p enc) (bupd_mono ?_)
  cases enc.s with
  | points pts =>
    dsimp only; refine Entails.trans (Q := ⌜pts.length = 16⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left fun h16 => ?_)
    refine Entails.trans ?_ (sepExists_intro _ (PointSliceOwn block (p + 8#64) .full pts))
    exact pure_sepConj_intro_left (Or.inl ⟨pts, h16, rfl⟩) (by sep_perm)
  | polys polys =>
    dsimp only; refine Entails.trans (Q := ⌜polys.length = 16⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left fun h16 => ?_)
    refine Entails.trans ?_ (sepExists_intro _ (PolySliceOwn block (p + 8#64) .full polys))
    exact pure_sepConj_intro_left (Or.inr ⟨polys, h16, rfl⟩) (by sep_perm)

private theorem ptsToUninit_393_u64_slots (p : BitVec 64) :
    ptsToUninit p 393 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8 ∗
       ptsToUninit (p + 40#64) 8 ∗ ptsToUninit (p + 48#64) 8 ∗ ptsToUninit (p + 56#64) 8 ∗ ptsToUninit (p + 64#64) 8 ∗ ptsToUninit (p + 72#64) 8 ∗
       ptsToUninit (p + 80#64) 8 ∗ ptsToUninit (p + 88#64) 8 ∗ ptsToUninit (p + 96#64) 8 ∗ ptsToUninit (p + 104#64) 8 ∗ ptsToUninit (p + 112#64) 8 ∗
       ptsToUninit (p + 120#64) 8 ∗ ptsToUninit (p + 128#64) 8 ∗ ptsToUninit (p + 136#64) 8 ∗ ptsToUninit (p + 144#64) 8 ∗ ptsToUninit (p + 152#64) 8 ∗
       ptsToUninit (p + 160#64) 8 ∗ ptsToUninit (p + 168#64) 8 ∗ ptsToUninit (p + 176#64) 8 ∗ ptsToUninit (p + 184#64) 8 ∗ ptsToUninit (p + 192#64) 8 ∗
       ptsToUninit (p + 200#64) 8 ∗ ptsToUninit (p + 208#64) 8 ∗ ptsToUninit (p + 216#64) 8 ∗ ptsToUninit (p + 224#64) 8 ∗ ptsToUninit (p + 232#64) 8 ∗
       ptsToUninit (p + 240#64) 8 ∗ ptsToUninit (p + 248#64) 8 ∗ ptsToUninit (p + 256#64) 8 ∗ ptsToUninit (p + 264#64) 8 ∗ ptsToUninit (p + 272#64) 8 ∗
       ptsToUninit (p + 280#64) 8 ∗ ptsToUninit (p + 288#64) 8 ∗ ptsToUninit (p + 296#64) 8 ∗ ptsToUninit (p + 304#64) 8 ∗ ptsToUninit (p + 312#64) 8 ∗
       ptsToUninit (p + 320#64) 8 ∗ ptsToUninit (p + 328#64) 8 ∗ ptsToUninit (p + 336#64) 8 ∗ ptsToUninit (p + 344#64) 8 ∗ ptsToUninit (p + 352#64) 8 ∗
       ptsToUninit (p + 360#64) 8 ∗ ptsToUninit (p + 368#64) 8 ∗ ptsToUninit (p + 376#64) 8 ∗ ptsToUninit (p + 384#64) 8 ∗ ptsToUninit (p + 392#64) 1) := by
  have h16 : ∀ q : BitVec 64, ptsToUninit q 16 = (ptsToUninit q 8 ∗ ptsToUninit (q + 8#64) 8) := fun q => ptsToUninit_split2 q 8 8 (by decide)
  rw [ptsToUninit_393_slots p]; simp only [h16, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem ek_buf_reclaim_or_nil {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (bufPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hle : bs.length ≤ cap) (h63 : cap < 2 ^ 63) :
    (ptsTo bufPtr .full bs ∗ (if cap = 0 then emp else ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ m.Block bufPtr cap)) ⊢
    |==> (if cap = 0 then emp else ptsToUninit bufPtr cap ∗ m.Block bufPtr cap) := by
  by_cases hc : cap = 0
  · subst hc; have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hbs
    simp only [↓reduceIte, ptsTo_nil, sepConj_emp]; exact bupd_intro emp
  · simp only [hc, ↓reduceIte]; exact reclaim_byteVec_buf m hle h63

private theorem abiPre_dup_tpidr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (A : SepProp) (pa sa : Nat) :
    (A ∗ m.Heap pa sa) ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ (A ∗ m.Heap pa sa) :=
  Entails.trans (sepConj_mono_right A (heap_dup_tpidr m pa sa)) (Entails.trans (sepExists_pull_right A _) (sepExists_mono fun _ => by sep_perm))

private theorem abiPre_dup_tpidr5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (A B C D : SepProp) (pa sa : Nat) :
    (A ∗ B ∗ C ∗ D ∗ m.Heap pa sa) ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ (A ∗ B ∗ C ∗ D ∗ m.Heap pa sa) :=
  Entails.trans (by sep_perm) (Entails.trans (abiPre_dup_tpidr m (A ∗ B ∗ C ∗ D) pa sa) (sepExists_mono fun _ => by sep_perm))

private theorem abiPre_dup_tpidr6 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (A B C D E : SepProp) (pa sa : Nat) :
    (A ∗ B ∗ C ∗ D ∗ E ∗ m.Heap pa sa) ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ (A ∗ B ∗ C ∗ D ∗ E ∗ m.Heap pa sa) :=
  Entails.trans (by sep_perm) (Entails.trans (abiPre_dup_tpidr m (A ∗ B ∗ C ∗ D ∗ E) pa sa) (sepExists_mono fun _ => by sep_perm))

private theorem wpOps_call_memcpy400 {envCtx : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {P F : SepProp} (dst src : BitVec 64) (bs : List (BitVec 8))
    (hCall : envCtx.calls sym cc (memcpyV4Spec cc .full bs))
    (hArgs : envGetList env argVars = [.int .w64 dst, .int .w64 src, .int .w64 400#64])
    (hlen : bs.length = 400) (hdst : dst.toNat + 400 ≤ 2 ^ 64) (hsrc : src.toNat + 400 ≤ 2 ^ 64)
    (hPre : P ⊢ (ptsToUninit dst 400 ∗ ptsTo src .full bs) ∗ F)
    (hCont : ∀ rv : BitVec 64, ((ptsTo dst .full bs ∗ ptsTo src .full bs) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 rv :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine wpOps_call_mkV4GprSpec_ret64_erased (sym := sym) (cc := cc) (nArgs := 3)
    (argBvs := [dst, src, 400#64]) (F := F) (hCall := hCall) (hArgs := hArgs) (hLen := rfl)
    (hPre := Entails.trans hPre (sepConj_mono_left _ (by
      refine Entails.trans ?_ (sepExists_intro _ dst); refine Entails.trans ?_ (sepExists_intro _ src)
      refine Entails.trans ?_ (sepExists_intro _ 400#64)
      exact pure_sepConj_intro_left ⟨rfl, by simp [hlen], by simpa using hdst, by simpa using hsrc⟩ Entails.rfl))) fun rv => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun _ => elim_ex2_pure fun _ _ ⟨hMc, _⟩ => ?_
  simp only [List.cons.injEq, and_true] at hMc; rcases hMc with ⟨rfl, rfl, rfl⟩; exact hCont rv

private theorem wpTerm_tailCall_dropPoly16 {envCtx : Arm64EnvCtx} {bid : ProofLib.V4.BlockId}
    {jump : ProofLib.V4.BlockId → List Val → SepProp} {post : List Val → SepProp}
    {sym : SymId} {cc : CallConvId} {argVars : List ProofLib.V4.VarId} {env : List Val}
    {allocas : List AllocaSlot} {ab : AllocaId → BitVec 64} {heap : Nat → Nat → SepProp}
    {P alSrc selfUcSrc outAndChunk dropOwn : SepProp} {selfPtr : BitVec 64} {pa sa : Nat} {tailQ : Nat → SepProp}
    (hArgs : envGetList env argVars = [.int .w64 (selfPtr + 8#64)])
    (hCall : envCtx.calls sym cc (V4CallSpec.withTailAlloca allocas ab (dropPoly16V4Spec cc heap (selfPtr + 8#64) dropOwn pa sa)))
    (hSelf8 : (selfPtr + 8#64).toNat + 0x180 ≤ 2 ^ 64)
    (hReclaimAl : alSrc ⊢ |==> allocaRes allocas ab) (hSelfUc : selfUcSrc ⊢ |==> ptsToUninit (selfPtr + 0x190#64) 0x68)
    (hPre : P ⊢ (alSrc ∗ dropOwn ∗ heap pa sa) ∗ (ptsToUninit selfPtr 8 ∗ ptsToUninit (selfPtr + 0x188#64) 8 ∗ selfUcSrc ∗ outAndChunk))
    (hPost : ∀ pa' : Nat, pa ≤ pa' → (ptsToUninit selfPtr 0x1f8 ∗ outAndChunk ∗ heap pa' sa) ⊢ tailQ pa') :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post (fun _ => |==> ∃ₛ pa', tailQ pa')
      (ProofLib.V4.Term.tailCall sym cc argVars) env := by
  refine wpTerm_tailCall_erased (A := arm64V4Arch)
    (spec := V4CallSpec.withTailAlloca allocas ab (dropPoly16V4Spec cc heap (selfPtr + 8#64) dropOwn pa sa))
    (F := ptsToUninit selfPtr 8 ∗ ptsToUninit (selfPtr + 0x188#64) 8 ∗ selfUcSrc ∗ outAndChunk) hCall
    (by
      rw [hArgs]; change _ ⊢ ((|==> allocaRes allocas ab) ∗ (dropPoly16V4Spec cc heap (selfPtr + 8#64) dropOwn pa sa).pre [.int .w64 (selfPtr + 8#64)]) ∗ _
      refine Entails.trans hPre (sepConj_mono_left _ (sepConj_mono hReclaimAl ?_))
      dsimp only [dropPoly16V4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
      exact pure_sepConj_intro_left ⟨rfl, hSelf8⟩ Entails.rfl)
    fun retVals => by
      rw [hArgs]
      cases retVals with
      | cons _ _ => change (⌜False⌝ ∗ _) ⊢ _; exact pure_sepConj_elim_left False.elim
      | nil =>
        change ((∃ₛ pa' : Nat, ⌜pa ≤ pa'⌝ ∗ ptsToUninit (selfPtr + 8#64) 384 ∗ heap pa' sa) ∗ _) ⊢ _
        rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hpa' => ?_
        refine Entails.trans (Q := selfUcSrc ∗ (ptsToUninit selfPtr 8 ∗ ptsToUninit (selfPtr + 8#64) 384 ∗
            ptsToUninit (selfPtr + 0x188#64) 8 ∗ outAndChunk ∗ heap pa' sa)) (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _ hSelfUc) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
        refine Entails.trans (Entails.trans ?_ (hPost pa' hpa')) (sepExists_intro _ pa')
        rw [← merge_self_1f8 selfPtr]; sep_perm

private theorem ptsTo_leBytes128_uninit (p : BitVec 64) (v : BitVec 128) :
    ptsTo p .full (leBytes128 v) ⊢ |==> ptsToUninit p 16 := by
  have hlen : (leBytes128 v).length = 16 := by simp [leBytes128]
  simpa only [hlen] using ptsTo_uninit_of_full p (leBytes128 v)

private theorem ptsTo_24_split (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 24) :
    ptsTo p .full bs = (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗ ptsToU64 (p + 16#64) .full (word64OfBytesLE bs 16)) := by
  rw [ptsTo_24_to_16_8 p bs h]
  have h1 : leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by
    have : word128OfBytesLE bs 0 = word128OfBytesLE (bs.take 16) 0 := by
      simp only [word128OfBytesLE, word64OfBytesLE, word32OfBytesLE, List.getD_eq_getElem?_getD, List.getElem?_take]; simp
    rw [this]; exact leBytes128_eq_self _ (by simp [h])
  have h2 : leBytes64 (word64OfBytesLE bs 16) = bs.drop 16 := by
    have : word64OfBytesLE bs 16 = word64OfBytesLE (bs.drop 16) 0 := by
      simp only [word64OfBytesLE, word32OfBytesLE, List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [this]; exact leBytes64_eq_self _ (by simp [h])
  rw [h1]; change _ = (_ ∗ ptsTo (p + 16#64) .full (leBytes64 (word64OfBytesLE bs 16))); rw [h2]

private theorem simp1_ab_props {ab : AllocaId → BitVec 64} (hAb : FrameChunksAbLayout 448 simp1Hints.chunks ab) :
    (ab 0).toNat % 8 = 0 ∧ ab 0 + 424#64 = ab 1 := by
  rcases hAb with ⟨sp0, hsp0, rfl⟩
  have h0 : frameChunksAb sp0 448 simp1Hints.chunks 0 = sp0 + BitVec.ofInt 64 (-448) := rfl
  have h1 : frameChunksAb sp0 448 simp1Hints.chunks 1 = sp0 + BitVec.ofInt 64 (-24) := rfl
  rw [h0, h1]; exact ⟨by bv_omega, by bv_omega⟩

private theorem simp2_ab_props {ab : AllocaId → BitVec 64} (hAb : FrameChunksAbLayout 976 simp2Hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  rcases hAb with ⟨sp0, hsp0, rfl⟩
  have h0 : frameChunksAb sp0 976 simp2Hints.chunks 0 = sp0 + BitVec.ofInt 64 (-976) := rfl
  rw [h0]; bv_omega

/-- `AbiCallOk` for `Ct1Received::recv_ct2_chunk` (`ct1RecvRecvCt2ChunkAtom`). -/
theorem ct1_recv_recv_ct2_chunk_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F))
    (epoch : Epoch) (chunk : Chunk)
    (res : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr ct1RecvRecvCt2ChunkAtom.id) ctx
      (ct1RecvRecvCt2ChunkSpec F m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
        self epoch chunk res physAvail slotsAvail
        (ct1RecvPhysNeed deps) (ct1RecvSlotsNeed deps) (ct1RecvStackNeed deps)) := by
  refine abiCallOk_of_tpidrWithEnv_preTpidr
    (hStack := by dsimp only [ct1RecvRecvCt2ChunkSpec, ct1RecvStackNeed]; simp only [max_def]; repeat (split <;> try omega))
    (hLower := simp1_lower hpl hctx deps)
    (hPreTp := fun rb => by dsimp only [ct1RecvRecvCt2ChunkSpec]; exact abiPre_dup_tpidr5 m _ _ _ _ physAvail slotsAvail)
    (postFn := fun rb _ => (ct1RecvRecvCt2ChunkSpec F m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
        self epoch chunk res physAvail slotsAvail (ct1RecvPhysNeed deps) (ct1RecvSlotsNeed deps) (ct1RecvStackNeed deps)).post rb rb)
    (hPost := fun _ _ => Entails.rfl) fun tp rb ab hAb => ?_
  obtain ⟨hab0_al8, hab1_eq⟩ := simp1_ab_props hAb
  have hAlEq : allocaRes spqrChunkedRecvEkSimp1_l2.allocas ab =
      (⌜(ab 0).toNat + 400 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 400 ∗ ⌜(ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 1) 8 ∗ emp) := rfl
  refine Entails.trans (sepConj_mono_right _ (Entails.of_eq hAlEq)) ?_
  refine Entails.trans (Q := ⌜(ab 0).toNat + 400 ≤ 2 ^ 64⌝ ∗ ⌜(ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗
      ((ct1RecvRecvCt2ChunkSpec F m.Heap m.Block outPtr selfPtr chunkPtr dqChunk self epoch chunk res
        physAvail slotsAvail (ct1RecvPhysNeed deps) (ct1RecvSlotsNeed deps) (ct1RecvStackNeed deps)).pre rb ∗
       ptsToUninit (ab 0) 400 ∗ ptsToUninit (ab 1) 8)) (by sep_perm) ?_
  refine pure_sepConj_elim_left fun hab0_bnd => pure_sepConj_elim_left fun hab1_bnd => ?_
  have hArgsEq : readCallConvArgs spqrChunkedRecvEkSimp1_cc rb =
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3] := rfl
  rw [hArgsEq]
  dsimp only [ct1RecvRecvCt2ChunkSpec, ct1RecvPhysNeed, ct1RecvSlotsNeed, ct1RecvStackNeed]
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hok, hout_al, hout_bnd, hself_al, hself_bnd, hchk_bnd, hpa, hsa⟩ => ?_
  obtain ⟨hep, dec1, hadd, hres⟩ := unpack_ct1Recv_ok hok
  subst hres hx0 hx1 hx3; rcases self with ⟨⟨epSelf, auth, dk, ct1⟩, sendingEk⟩
  dsimp only [spqrPolyApi, spqrAuthApi] at *; have hep_x2 : epSelf = rb.x2 := hep.symm.trans hx2.symm
  subst hx2; subst hep_x2
  unfold ChunkedCt1ReceivedOwn ChunkedEkSentCt1ReceivedOwn UnchunkedEkSentCt1ReceivedOwn
  dsimp only [spqrPolyApi, spqrAuthApi]
  refine Entails.trans (Q := ⌜rb.x1.toNat + 0x1f8 ≤ 2 ^ 64⌝ ∗ ⌜(rb.x1 + 0x190#64).toNat + 0x68 ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun huc_bnd => ?_)
  refine Entails.trans (Q := (AuthenticatorOwn m.Block (rb.x1 + 0x190#64) .full auth ∗
      SpqrByteVecOwn m.Block ((rb.x1 + 0x190#64) + 0x30#64) .full dk ∗
      SpqrByteVecOwn m.Block ((rb.x1 + 0x190#64) + 0x48#64) .full ct1) ∗ _) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ (relocatable_auth_dk_ct1 (F := F) m.Block ⟨rb.x2, auth, dk, ct1⟩
      (rb.x1 + 0x190#64) (by omega))) (elim_ex2_pure fun uc96Bs Huc96 ⟨huc96_len, huc96_rec⟩ => ?_)
  dsimp only at huc96_rec; simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [← hab1_eq]
  rw [ptsToUninit_split2 (ab 0) 393 7 (by decide)]
  -- Block 0: prepare `sendingEk` drop + materialize `pad7`, finish epoch check
  let f0 : SepProp := (ptsTo (rb.x1 + 400#64) .full uc96Bs ∗ Huc96) ∗ ptsToUninit rb.x0 504 ∗
      ChunkOwn rb.x3 dqChunk chunk ∗ m.Heap physAvail slotsAvail ∗ ptsToUninit (ab 0) 393
  refine Entails.trans (Q := PolyEncoderOwn m.Block rb.x1 .full sendingEk ∗ ptsToUninit (ab 0 + 393#64) 7 ∗
      ptsToU64 (rb.x1 + 496#64) .full rb.x2 ∗ ptsToUninit (ab 0 + 424#64) 8 ∗ f0) (by dsimp only [f0]; sep_perm) ?_
  generalize hF0 : f0 = F0
  prog_enter; prog_pure_n 3
  refine wpOps_cons_load_bupd
    (Entails.trans (sepConj_mono_left _ (polyEncoder_prepare_drop_ex m.Block rb.x1 sendingEk)) (bupd_frame_r _ _)) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun dropOwn => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hDropOwn => ?_
  refine Entails.trans (Q := ptsToUninit (ab 0 + 393#64) 7 ∗ _) (by sep_perm) ?_
  refine wpOps_cons_load_materialize_uninit (ab 0 + 393#64) 7 _ fun pad7 hpad7 => ?_
  prog_steps_block; change _ ⊢ if _ then _ else _
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- Block 1: initialize `emptyPolyDecoder 80` in `ab 0` (393 bytes) with frame `F1`, then `add_chunk`
  subst hF0; dsimp only [f0]
  let f1 : SepProp := ptsTo (ab 0 + 393#64) .full pad7 ∗ ptsTo (ab 0 + 424#64) .full (Val.encodeLE .w64 (.int .w64 rb.x2)) ∗
      ptsToU64 (rb.x1 + 496#64) .full rb.x2 ∗ (ptsTo (rb.x1 + 400#64) .full uc96Bs ∗ Huc96) ∗
      ptsToUninit rb.x0 504 ∗ ptsToUninit rb.x1 8 ∗ ptsToUninit (rb.x1 + 0x188#64) 8 ∗ dropOwn ∗
      ChunkOwn rb.x3 dqChunk chunk ∗ m.Heap physAvail slotsAvail
  refine Entails.trans (Q := ptsToUninit (ab 0) 393 ∗ f1) (by dsimp only [f1]; sep_perm) ?_
  generalize hF1 : f1 = F1
  rw [ptsToUninit_393_u64_slots (ab 0)]
  prog_enter; prog_steps_block 200
  simp only [ptsTo_encodeLE_w64, ptsTo_encodeLE_w8]; subst hF1; dsimp only [f1]
  refine wpOps_call_mkV4GprSpec_void_erased (sym := 0) (cc := 1) (nArgs := 2) (argBvs := [ab 0, rb.x3])
    (F := ptsToU64 (ab 0 + 424#64) .full rb.x2 ∗ ptsToU64 (rb.x1 + 496#64) .full rb.x2 ∗
      (ptsTo (rb.x1 + 400#64) .full uc96Bs ∗ Huc96) ∗ ptsToUninit rb.x0 504 ∗
      ptsToUninit rb.x1 8 ∗ ptsToUninit (rb.x1 + 0x188#64) 8 ∗ dropOwn)
    (hCall := ⟨ab 0, rb.x3, dqChunk, emptyPolyDecoder 80, dec1, chunk, physAvail, slotsAvail, rfl⟩)
    (hArgs := rfl) (hLen := rfl)
    (hPre := by
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨rfl, hadd, emptyPolyDecoder_wf 80, hab0_al8, hab0_bnd, hchk_bnd, hpa, hsa⟩ Entails.rfl))
      exact Entails.trans (by sep_perm) (sepConj_mono_left _ (sepConj_mono_left _
        (ptsToU64_48_emptyPolyDecoderOwn m.Block (ab 0) 80 pad7 hab0_bnd (by decide) hpad7)))) ?_
  refine elim_ex2_pure fun pa1 sa1 ⟨hpa1, hsa1, hwf_dec1, hpts_eq⟩ => ?_
  have hd_wf1 : DecoderRecvWf dec1 := ⟨hwf_dec1, by rw [hpts_eq]; decide⟩
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_left _ (relocatable_polyDecoderOwn m.Block dec1 (ab 0) hab0_bnd))
    (elim_ex2_pure fun decBs Hdec ⟨hdec_len, hdec_rec⟩ => ?_)
  dsimp only at hdec_rec
  have hSplitOut : ptsToUninit rb.x0 504 =
      (((ptsToUninit rb.x0 16 ∗ ptsToUninit (rb.x0 + 16#64) 16 ∗ ptsToUninit (rb.x0 + 32#64) 16 ∗
         ptsToUninit (rb.x0 + 48#64) 16 ∗ ptsToUninit (rb.x0 + 64#64) 16 ∗ ptsToUninit (rb.x0 + 80#64) 16) ∗
        ptsToUninit (rb.x0 + 96#64) 8) ∗ ptsToUninit (rb.x0 + 104#64) 400) := by
    rw [ptsToUninit_split2 rb.x0 0x68 0x190 (by decide), ptsToUninit_split2 rb.x0 96 8 (by decide),
        ptsToUninit_split2 rb.x0 16 80 (by decide), ptsToUninit_split2 (rb.x0 + 16#64) 16 64 (by decide),
        ptsToUninit_split2 (rb.x0 + 16#64 + 16#64) 16 48 (by decide), ptsToUninit_split2 (rb.x0 + 16#64 + 16#64 + 16#64) 16 32 (by decide),
        ptsToUninit_split2 (rb.x0 + 16#64 + 16#64 + 16#64 + 16#64) 16 16 (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hSplitOut, ptsTo_96_split_add rb.x1 0x190#64 huc96_len]; simp only [BitVec.reduceAdd]
  prog_steps_block 80; simp only [ptsTo_encodeLE_w128, ptsTo_leBytes64]
  have hout_dec_bnd : (rb.x0 + 104#64).toNat + 400 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 0x68) (n2 := 0x190) hout_bnd
  refine wpOps_call_memcpy400 (sym := 1) (cc := 2) (rb.x0 + 104#64) (ab 0) decBs ⟨.full, decBs, rfl⟩
    rfl hdec_len hout_dec_bnd hab0_bnd
    (F := ptsTo rb.x0 .full uc96Bs ∗ ptsTo (rb.x1 + 400#64) .full uc96Bs ∗
      ptsToU64 (rb.x0 + 96#64) .full rb.x2 ∗ Hdec ∗ ChunkOwn rb.x3 dqChunk chunk ∗ m.Heap pa1 sa1 ∗
      ptsToU64 (ab 0 + 424#64) .full rb.x2 ∗ ptsToU64 (rb.x1 + 496#64) .full rb.x2 ∗
      Huc96 ∗ ptsToUninit rb.x1 8 ∗ ptsToUninit (rb.x1 + 0x188#64) 8 ∗ dropOwn)
    (by rw [ptsTo_96_split rb.x0 huc96_len, ptsTo_96_split_add rb.x1 0x190#64 huc96_len]; sep_perm) fun _ => ?_
  prog_steps_block 10
  have hReclaimAl : (ptsTo (ab 0) .full decBs ∗ ptsToU64 (ab 0 + 424#64) .full rb.x2) ⊢ |==> allocaRes spqrChunkedRecvEkSimp1_l1.allocas ab := by
    have h1 : ptsTo (ab 0) .full decBs ⊢ |==> ptsToUninit (ab 0) 400 := by simpa only [hdec_len] using ptsTo_uninit_of_full (ab 0) decBs
    have h2 : ptsToU64 (ab 0 + 424#64) .full rb.x2 ⊢ |==> ptsToUninit (ab 1) 8 := by rw [hab1_eq]; exact ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 1) rb.x2
    refine Entails.trans (bupd_pair h1 h2) (bupd_mono ?_)
    change _ ⊢ (⌜(ab 0).toNat + 400 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 400 ∗ ⌜(ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 1) 8 ∗ emp)
    exact Entails.trans (sepConj_mono_right _ (Entails.of_eq (sepConj_emp _).symm))
      (pure_sepConj_intro_left hab0_bnd (sepConj_mono_right _ (pure_sepConj_intro_left hab1_bnd Entails.rfl)))
  have hself_uc_uninit : (ptsTo (rb.x1 + 0x190#64) .full uc96Bs ∗ ptsToU64 (rb.x1 + 0x1f0#64) .full rb.x2) ⊢ |==> ptsToUninit (rb.x1 + 0x190#64) 0x68 := by
    have h1 : ptsTo (rb.x1 + 0x190#64) .full uc96Bs ⊢ |==> ptsToUninit (rb.x1 + 0x190#64) 96 := by simpa only [huc96_len] using ptsTo_uninit_of_full _ uc96Bs
    have h2 : ptsToU64 (rb.x1 + 0x1f0#64) .full rb.x2 ⊢ |==> ptsToUninit ((rb.x1 + 0x190#64) + 96#64) 8 := by
      rw [show rb.x1 + 0x1f0#64 = (rb.x1 + 0x190#64) + 96#64 by bv_omega]; exact ProofLib.Arm64.V5.ptsToU64_to_uninit _ rb.x2
    exact Entails.trans (bupd_pair h1 h2) (bupd_mono (Entails.of_eq (ptsToUninit_split2 (rb.x1 + 0x190#64) 96 8 (by decide)).symm))
  refine Entails.trans (Q := (ptsTo rb.x0 .full uc96Bs ∗ Huc96) ∗ (ptsTo (rb.x0 + 104#64) .full decBs ∗ Hdec) ∗ _) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono (huc96_rec rb.x0 (by omega)) (sepConj_mono_left _ (hdec_rec (rb.x0 + 104#64) hout_dec_bnd))) ?_
  refine wpTerm_tailCall_dropPoly16 (sym := 2) (cc := 3) (selfPtr := rb.x1) rfl
    (dropPoly16TailPred_of_ex m spqrChunkedRecvEkSimp1_l1.allocas ab 3 (rb.x1 + 8#64) dropOwn pa1 sa1 hDropOwn)
    (add_ofNat_bound (ptr := rb.x1) (n1 := 8) (n2 := 0x180) (by omega)) hReclaimAl hself_uc_uninit
    (outAndChunk := AuthenticatorOwn m.Block rb.x0 .full auth ∗ SpqrByteVecOwn m.Block (rb.x0 + 48#64) .full dk ∗
      SpqrByteVecOwn m.Block (rb.x0 + 72#64) .full ct1 ∗ ptsToU64 (rb.x0 + 96#64) .full rb.x2 ∗
      PolyDecoderOwn m.Block (rb.x0 + 104#64) .full dec1 ∗ ChunkOwn rb.x3 dqChunk chunk)
    (by sep_perm) fun pa2 hpa2 => ?_
  refine Entails.trans ?_ (sepExists_intro _ sa1)
  refine pure_sepConj_intro_left ⟨by omega, by omega, hd_wf1⟩ (Entails.trans ?_
    (sepConj_mono_left _ (pure_sepConj_intro_left hout_bnd (sepConj_mono_left _ (pure_sepConj_intro_left (by omega) Entails.rfl)))))
  sep_perm

/-- `AbiCallOk` for `KeysSampled::recv_ct1_chunk` (`keysSampledRecvCt1ChunkAtom`). -/
theorem keys_sampled_recv_ct1_chunk_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F))
    (epoch : Epoch) (chunk : Chunk)
    (res : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr keysSampledRecvCt1ChunkAtom.id) ctx
      (keysSampledRecvCt1ChunkSpec F m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
        self epoch chunk res physAvail slotsAvail
        (keysSampledPhysNeed deps self) (keysSampledSlotsNeed deps self) (keysSampledStackNeed deps)) := by
  refine abiCallOk_of_tpidrWithEnv_preTpidr
    (hStack := by dsimp only [keysSampledRecvCt1ChunkSpec, keysSampledStackNeed]; simp only [max_def]; repeat (split <;> try omega))
    (hLower := simp2_lower hpl hctx deps)
    (hPreTp := fun rb => by dsimp only [keysSampledRecvCt1ChunkSpec]; exact abiPre_dup_tpidr6 m _ _ _ _ _ physAvail slotsAvail)
    (postFn := fun rb _ => (keysSampledRecvCt1ChunkSpec F m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
        self epoch chunk res physAvail slotsAvail
        (keysSampledPhysNeed deps self) (keysSampledSlotsNeed deps self) (keysSampledStackNeed deps)).post rb rb)
    (hPost := fun _ _ => Entails.rfl) fun tp rb ab hAb => ?_
  have hab0_al16 : (ab 0).toNat % 16 = 0 := simp2_ab_props hAb
  have hAlEq : allocaRes spqrChunkedRecvEkSimp2_l2.allocas ab =
      (⌜(ab 0).toNat + 896 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 896 ∗ emp) := rfl
  refine Entails.trans (sepConj_mono_right _ (Entails.of_eq hAlEq)) ?_
  refine Entails.trans (Q := ⌜(ab 0).toNat + 896 ≤ 2 ^ 64⌝ ∗
      ((keysSampledRecvCt1ChunkSpec F m.Heap m.Block outPtr selfPtr chunkPtr dqChunk self epoch chunk res
        physAvail slotsAvail (keysSampledPhysNeed deps self) (keysSampledSlotsNeed deps self)
        (keysSampledStackNeed deps)).pre rb ∗ ptsToUninit (ab 0) 896)) (by sep_perm) ?_
  refine pure_sepConj_elim_left fun hab0_bnd => ?_
  have hArgsEq : readCallConvArgs spqrChunkedRecvEkSimp2_cc rb =
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3] := rfl
  rw [hArgsEq]
  dsimp only [keysSampledRecvCt1ChunkSpec, keysSampledPhysNeed, keysSampledSlotsNeed, keysSampledStackNeed]
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left
    fun ⟨hx0, hx1, hx2, hx3, hok, hout_al, hout_bnd, hself_al, hself_bnd, hchk_bnd, hpa, hsa⟩ => ?_
  obtain ⟨hep, dec1, sendingEk, hadd, henc, hek_len_le, hres⟩ := unpack_keysSampled_ok hok
  subst hres hx0 hx1 hx3; rcases self with ⟨⟨epSelf, auth, ek, dk⟩, sendingHdr⟩
  dsimp only [spqrPolyApi, spqrAuthApi] at *; have hep_x2 : epSelf = rb.x2 := hep.symm.trans hx2.symm
  subst hx2; subst hep_x2
  unfold UnchunkedHeaderSentOwn ChunkedHeaderSentOwn UnchunkedEkSentOwn
  dsimp only [spqrPolyApi, spqrAuthApi]
  refine Entails.trans (Q := ⌜(rb.x1 + 0x190#64).toNat + 0x68 ≤ 2 ^ 64⌝ ∗ _) (by sep_perm)
    (pure_sepConj_elim_left fun huc_bnd => ?_)
  -- Relocate `auth` and `dk`, unpack `ek`
  have hauth_bnd : (rb.x1 + 0x190#64).toNat + 48 ≤ 2 ^ 64 := by omega
  have hdk_bnd : (rb.x1 + 0x190#64 + 0x48#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 0x48) (n2 := 24) (by omega)
  refine Entails.trans (Q := AuthenticatorOwn m.Block (rb.x1 + 0x190#64) .full auth ∗ _) (by sep_perm)
    (Entails.trans (sepConj_mono_left _ (relocatable_authenticatorOwn m.Block auth (rb.x1 + 0x190#64) hauth_bnd))
      (elim_ex2_pure fun authBs Hauth ⟨hauth_len, hauth_rec⟩ => ?_))
  refine Entails.trans (Q := SpqrByteVecOwn m.Block ((rb.x1 + 0x190#64) + 0x30#64) .full ek ∗ _) (by sep_perm)
    (Entails.trans (sepConj_mono_left _ (spqrByteVecOwn_unpack_flat m.Block _ ek))
      (elim_ex2_pure fun ekCap ekPtr ⟨_, hek_le, hek_63, hek_ne0, hek_buf_bnd⟩ => ?_))
  refine Entails.trans (Q := SpqrByteVecOwn m.Block ((rb.x1 + 0x190#64) + 0x48#64) .full dk ∗ _) (by sep_perm)
    (Entails.trans (sepConj_mono_left _ (relocatable_spqrByteVecOwn m.Block dk _ hdk_bnd))
      (elim_ex2_pure fun dkBs Hdk ⟨hdk_len, hdk_rec⟩ => ?_))
  dsimp only at hauth_rec hdk_rec; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Split `ab 0` (896B): 8 + 8 + 393 + 7 + 400 + 16 + 16 + 16 + 16 + 8 + 8
  have hSplitAb : ptsToUninit (ab 0) 896 =
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 393 ∗ ptsToUninit (ab 0 + 409#64) 7 ∗
       ptsToUninit (ab 0 + 416#64) 400 ∗ ptsToUninit (ab 0 + 816#64) 16 ∗ ptsToUninit (ab 0 + 832#64) 16 ∗
       ptsToUninit (ab 0 + 848#64) 16 ∗ ptsToUninit (ab 0 + 864#64) 16 ∗ ptsToUninit (ab 0 + 880#64) 8 ∗ ptsToUninit (ab 0 + 888#64) 8) := by
    rw [ptsToUninit_split2 (ab 0) 8 888 (by decide), ptsToUninit_split2 (ab 0 + 8#64) 8 880 (by decide),
        ptsToUninit_split2 (ab 0 + 8#64 + 8#64) 393 487 (by decide), ptsToUninit_split2 (ab 0 + 8#64 + 8#64 + 393#64) 7 480 (by decide),
        ptsToUninit_split2 (ab 0 + 8#64 + 8#64 + 393#64 + 7#64) 400 80 (by decide),
        ptsToUninit_split2 (ab 0 + 8#64 + 8#64 + 393#64 + 7#64 + 400#64) 16 64 (by decide),
        ptsToUninit_split2 (ab 0 + 8#64 + 8#64 + 393#64 + 7#64 + 400#64 + 16#64) 16 48 (by decide),
        ptsToUninit_split2 (ab 0 + 8#64 + 8#64 + 393#64 + 7#64 + 400#64 + 16#64 + 16#64) 16 32 (by decide),
        ptsToUninit_split2 (ab 0 + 8#64 + 8#64 + 393#64 + 7#64 + 400#64 + 16#64 + 16#64 + 16#64) 16 16 (by decide),
        ptsToUninit_split2 (ab 0 + 8#64 + 8#64 + 393#64 + 7#64 + 400#64 + 16#64 + 16#64 + 16#64 + 16#64) 8 8 (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hSplitAb]
  -- Block 0: prepare `sendingHdr` drop + materialize `pad7` at `ab 0 + 409`, store `epoch` at `ab 0 + 8`
  let rest0 : SepProp :=
    ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 416#64) 400 ∗ ptsToUninit (ab 0 + 816#64) 16 ∗
    ptsToUninit (ab 0 + 832#64) 16 ∗ ptsToUninit (ab 0 + 848#64) 16 ∗ ptsToUninit (ab 0 + 864#64) 16 ∗
    ptsToUninit (ab 0 + 880#64) 8 ∗ ptsToUninit (ab 0 + 888#64) 8 ∗
    ptsTo (rb.x1 + 400#64) .full authBs ∗ Hauth ∗ ptsTo (rb.x1 + 472#64) .full dkBs ∗ Hdk ∗
    ptsToU64 (rb.x1 + 448#64) .full (BitVec.ofNat 64 ekCap) ∗ ptsToU64 (rb.x1 + 456#64) .full ekPtr ∗
    ptsToU64 (rb.x1 + 464#64) .full (BitVec.ofNat 64 ek.length) ∗ ptsTo ekPtr .full ek ∗
    (if ekCap = 0 then emp else ptsToUninit (ekPtr + BitVec.ofNat 64 ek.length) (ekCap - ek.length) ∗ m.Block ekPtr ekCap) ∗
    ptsToUninit rb.x0 0x370
  let f0 : SepProp := ptsToUninit (ab 0 + 16#64) 393 ∗ rest0 ∗ ChunkOwn rb.x3 dqChunk chunk ∗ m.Heap physAvail slotsAvail
  refine Entails.trans (Q := PolyEncoderOwn m.Block rb.x1 .full sendingHdr ∗ ptsToUninit (ab 0 + 409#64) 7 ∗
      ptsToU64 (rb.x1 + 496#64) .full rb.x2 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ f0) (by dsimp only [f0, rest0]; sep_perm) ?_
  generalize hF0 : f0 = F0
  prog_enter; prog_pure_n 3
  refine wpOps_cons_load_bupd
    (Entails.trans (sepConj_mono_left _ (polyEncoder_prepare_drop_ex m.Block rb.x1 sendingHdr)) (bupd_frame_r _ _)) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun dropOwn => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hDropOwn => ?_
  refine Entails.trans (Q := ptsToUninit (ab 0 + 409#64) 7 ∗ _) (by sep_perm) ?_
  refine wpOps_cons_load_materialize_uninit (ab 0 + 409#64) 7 _ fun pad7 hpad7 => ?_
  prog_steps_block; change _ ⊢ if _ then _ else _
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- Block 1A: init `emptyPolyDecoder 480` at `ab 0 + 16` with frame `F1`, then call `add_chunk`
  subst hF0; dsimp only [f0]
  let f1 : SepProp := ptsTo (ab 0 + 409#64) .full pad7 ∗ ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (.int .w64 rb.x2)) ∗
      ptsToU64 (rb.x1 + 496#64) .full rb.x2 ∗ rest0 ∗ ptsToUninit rb.x1 8 ∗ ptsToUninit (rb.x1 + 0x188#64) 8 ∗
      dropOwn ∗ ChunkOwn rb.x3 dqChunk chunk ∗ m.Heap physAvail slotsAvail
  refine Entails.trans (Q := ptsToUninit (ab 0 + 16#64) 393 ∗ f1) (by dsimp only [f1]; sep_perm) ?_
  generalize hF1 : f1 = F1
  rw [ptsToUninit_393_u64_slots (ab 0 + 16#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter; prog_steps_block 200
  simp only [ptsTo_encodeLE_w64, ptsTo_encodeLE_w8]; subst hF1; dsimp only [f1]
  have hab16_al8 : (ab 0 + 16#64).toNat % 8 = 0 := by bv_omega
  have hab16_bnd : (ab 0 + 16#64).toNat + 0x190 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 16) (n2 := 400) (by omega)
  have hPackDec := ptsToU64_48_emptyPolyDecoderOwn m.Block (ab 0 + 16#64) 480 pad7 hab16_bnd (by decide) hpad7
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hPackDec
  refine wpOps_call_mkV4GprSpec_void_erased (sym := 0) (cc := 1) (nArgs := 2) (argBvs := [ab 0 + 16#64, rb.x3])
    (F := ptsToU64 (ab 0 + 8#64) .full rb.x2 ∗ ptsToU64 (rb.x1 + 496#64) .full rb.x2 ∗
      rest0 ∗ ptsToUninit rb.x1 8 ∗ ptsToUninit (rb.x1 + 0x188#64) 8 ∗ dropOwn)
    (hCall := ⟨ab 0 + 16#64, rb.x3, dqChunk, emptyPolyDecoder 480, dec1, chunk, physAvail, slotsAvail, rfl⟩)
    (hArgs := rfl) (hLen := rfl)
    (hPre := by
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨rfl, hadd, emptyPolyDecoder_wf 480, hab16_al8, hab16_bnd, hchk_bnd, by omega, by omega⟩ Entails.rfl))
      exact Entails.trans (by sep_perm) (sepConj_mono_left _ (sepConj_mono_left _ hPackDec))) ?_
  refine elim_ex2_pure fun pa1 sa1 ⟨hpa1, hsa1, hwf_dec1, hpts_eq⟩ => ?_
  have hd_wf1 : DecoderRecvWf dec1 := ⟨hwf_dec1, by rw [hpts_eq]; decide⟩
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_left _ (relocatable_polyDecoderOwn m.Block dec1 (ab 0 + 16#64) hab16_bnd))
    (elim_ex2_pure fun decBs Hdec ⟨hdec_len, hdec_rec⟩ => ?_)
  dsimp only at hdec_rec
  -- Block 1B: copy `auth`/`dk` to scratch `ab 0 + 816..888` and call `encode_bytes`
  dsimp only [rest0]
  rw [ptsTo_48_split_add rb.x1 0x190#64 hauth_len, ptsTo_24_split (rb.x1 + 472#64) hdk_len]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block 80; simp only [ptsTo_encodeLE_w128, ptsTo_encodeLE_w64]
  have hab416_al8 : (ab 0 + 416#64).toNat % 8 = 0 := by bv_omega
  have hab416_bnd : (ab 0 + 416#64).toNat + 0x190 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 416) (n2 := 400) (by omega)
  let scratchAD : SepProp :=
    ptsTo (ab 0 + 816#64) .full (leBytes128 (word128OfBytesLE authBs 0)) ∗
    ptsTo (ab 0 + 832#64) .full (leBytes128 (word128OfBytesLE authBs 16)) ∗
    ptsTo (ab 0 + 848#64) .full (leBytes128 (word128OfBytesLE authBs 32)) ∗
    ptsTo (ab 0 + 864#64) .full (leBytes128 (word128OfBytesLE dkBs 0)) ∗
    ptsToU64 (ab 0 + 880#64) .full (word64OfBytesLE dkBs 16)
  let selfUcSplit : SepProp :=
    (ptsTo (rb.x1 + 400#64) .full (leBytes128 (word128OfBytesLE authBs 0)) ∗
     ptsTo (rb.x1 + 416#64) .full (leBytes128 (word128OfBytesLE authBs 16)) ∗
     ptsTo (rb.x1 + 432#64) .full (leBytes128 (word128OfBytesLE authBs 32))) ∗
    ptsToU64 (rb.x1 + 448#64) .full (BitVec.ofNat 64 ekCap) ∗ ptsToU64 (rb.x1 + 456#64) .full ekPtr ∗
    ptsToU64 (rb.x1 + 464#64) .full (BitVec.ofNat 64 ek.length) ∗
    (ptsTo (rb.x1 + 472#64) .full (leBytes128 (word128OfBytesLE dkBs 0)) ∗
     ptsToU64 (rb.x1 + 488#64) .full (word64OfBytesLE dkBs 16)) ∗ ptsToU64 (rb.x1 + 496#64) .full rb.x2
  let staticFrame : SepProp :=
    Hauth ∗ Hdk ∗ Hdec ∗ ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full rb.x2 ∗
    ptsToUninit (ab 0 + 888#64) 8 ∗ ptsToUninit rb.x1 8 ∗ ptsToUninit (rb.x1 + 0x188#64) 8 ∗
    dropOwn ∗ ChunkOwn rb.x3 dqChunk chunk
  refine wpOps_call_mkV4GprSpec_void_erased (sym := 1) (cc := 2) (nArgs := 3)
    (argBvs := [ekPtr, BitVec.ofNat 64 ek.length, ab 0 + 416#64])
    (F := scratchAD ∗ selfUcSplit ∗ ptsTo (ab 0 + 16#64) .full decBs ∗ staticFrame ∗
      (if ekCap = 0 then emp else ptsToUninit (ekPtr + BitVec.ofNat 64 ek.length) (ekCap - ek.length) ∗ m.Block ekPtr ekCap) ∗
      ptsToUninit rb.x0 0x370)
    (hCall := ⟨ab 0 + 416#64, ekPtr, .full, ek, .ok sendingEk, pa1, sa1, rfl⟩) (hArgs := rfl) (hLen := rfl)
    (hPre := by
      refine Entails.trans (Q := (ptsToUninit (ab 0 + 416#64) 0x190 ∗ ptsTo ekPtr .full ek ∗ m.Heap pa1 sa1) ∗ _)
        (by dsimp only [scratchAD, selfUcSplit, staticFrame]; sep_perm) (sepConj_mono_left _ ?_)
      exact pure_sepConj_intro_left ⟨rfl, rfl, henc, hab416_al8, hab416_bnd, by omega, by omega, by omega, by omega⟩ Entails.rfl) ?_
  dsimp only [List.reverse, List.reverseAux]
  refine elim_ex2_pure fun pa2 sa2 ⟨hpa2, hsa2⟩ => ?_
  dsimp only [PolyEncoderEncodeResOwn]
  -- Step 1 pure op to `Op.load .w64`, reclaim `ek` buffer, expose `w0 ≠ 2`, branch to Block 2
  prog_pure_n 1
  refine Entails.trans (Q := (ptsTo ekPtr .full ek ∗
      (if ekCap = 0 then emp else ptsToUninit (ekPtr + BitVec.ofNat 64 ek.length) (ekCap - ek.length) ∗ m.Block ekPtr ekCap)) ∗ _)
    (by sep_perm) ?_
  refine wpOps_cons_load_bupd (Entails.trans (sepConj_mono_left _ (ek_buf_reclaim_or_nil m ekPtr ek ekCap hek_le hek_63)) (bupd_frame_r _ _)) ?_
  refine Entails.trans (Q := PolyEncoderOwn m.Block (ab 0 + 416#64) .full sendingEk ∗ _) (by sep_perm)
    (Entails.trans (sepConj_mono_left _ (polyEncoder_expose_word0 m.Block (ab 0 + 416#64) sendingEk))
      (elim_ex2_pure fun w0 EncRest ⟨hw0_ne2, hEncFold⟩ => ?_))
  prog_steps_block 30; change _ ⊢ if _ then _ else _
  simp only [beq_eq_false_iff_ne.mpr hw0_ne2, Bool.false_eq_true, ↓reduceIte]
  -- Block 2: fold & relocate `sendingEk`, split `rb.x0` (`0x370`), two `memcpy`s + auth/dk/epoch stores
  refine Entails.trans (Q := (ptsToU64 (ab 0 + 416#64) .full w0 ∗ EncRest) ∗ _) (by sep_perm)
    (Entails.trans (sepConj_mono_left _ hEncFold)
      (Entails.trans (sepConj_mono_left _ (relocatable_polyEncoderOwn m.Block sendingEk (ab 0 + 416#64) hab416_bnd))
        (elim_ex2_pure fun encBs Henc ⟨henc_len, henc_rec⟩ => ?_)))
  dsimp only at henc_rec
  have hSplitOut : ptsToUninit rb.x0 0x370 =
      (ptsToUninit rb.x0 400 ∗ ptsToUninit (rb.x0 + 400#64) 16 ∗ ptsToUninit (rb.x0 + 416#64) 16 ∗ ptsToUninit (rb.x0 + 432#64) 16 ∗
       ptsToUninit (rb.x0 + 448#64) 16 ∗ ptsToUninit (rb.x0 + 464#64) 8 ∗ ptsToUninit (rb.x0 + 472#64) 8 ∗ ptsToUninit (rb.x0 + 480#64) 400) := by
    rw [ptsToUninit_split2 rb.x0 400 480 (by decide), ptsToUninit_split2 (rb.x0 + 400#64) 16 464 (by decide),
        ptsToUninit_split2 (rb.x0 + 400#64 + 16#64) 16 448 (by decide), ptsToUninit_split2 (rb.x0 + 400#64 + 16#64 + 16#64) 16 432 (by decide),
        ptsToUninit_split2 (rb.x0 + 400#64 + 16#64 + 16#64 + 16#64) 16 416 (by decide),
        ptsToUninit_split2 (rb.x0 + 400#64 + 16#64 + 16#64 + 16#64 + 16#64) 8 408 (by decide),
        ptsToUninit_split2 (rb.x0 + 400#64 + 16#64 + 16#64 + 16#64 + 16#64 + 8#64) 8 400 (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hSplitOut]
  let ekDealloc : SepProp := if ekCap = 0 then emp else ptsToUninit ekPtr ekCap ∗ m.Block ekPtr ekCap
  let outMid : SepProp := ptsToUninit (rb.x0 + 400#64) 16 ∗ ptsToUninit (rb.x0 + 416#64) 16 ∗
    ptsToUninit (rb.x0 + 432#64) 16 ∗ ptsToUninit (rb.x0 + 448#64) 16 ∗ ptsToUninit (rb.x0 + 464#64) 8 ∗ ptsToUninit (rb.x0 + 472#64) 8
  prog_enter; prog_steps_block 20
  refine wpOps_call_memcpy400 (sym := 2) (cc := 3) rb.x0 (ab 0 + 416#64) encBs ⟨.full, encBs, rfl⟩
    rfl henc_len (by omega) hab416_bnd
    (F := outMid ∗ ptsToUninit (rb.x0 + 480#64) 400 ∗ ptsTo (ab 0 + 16#64) .full decBs ∗ Henc ∗
      scratchAD ∗ selfUcSplit ∗ staticFrame ∗ ekDealloc ∗ m.Heap pa2 sa2)
    (by dsimp only [outMid, ekDealloc]; sep_perm) fun _ => ?_
  prog_steps_block 20
  have hout_dec_bnd : (rb.x0 + 480#64).toNat + 400 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 0x1e0) (n2 := 0x190) hout_bnd
  refine wpOps_call_memcpy400 (sym := 2) (cc := 3) (rb.x0 + 480#64) (ab 0 + 16#64) decBs ⟨.full, decBs, rfl⟩
    rfl hdec_len hout_dec_bnd hab16_bnd
    (F := ptsTo rb.x0 .full encBs ∗ ptsTo (ab 0 + 416#64) .full encBs ∗ outMid ∗
      Henc ∗ scratchAD ∗ selfUcSplit ∗ staticFrame ∗ ekDealloc ∗ m.Heap pa2 sa2)
    (by sep_perm) fun _ => ?_
  dsimp only [outMid, scratchAD]
  prog_steps_block 60; simp only [ptsTo_encodeLE_w128, ptsTo_leBytes64]
  -- Shared Block 4: reconstruct `ChunkedHeaderSentOwn`, reclaim `ab 0` (896B), tail-call `dropGluePoly16Atom`
  let b4Base : SepProp :=
    ptsTo rb.x0 .full encBs ∗ Henc ∗ ptsTo (rb.x0 + 480#64) .full decBs ∗
    ptsTo (rb.x0 + 400#64) .full (leBytes128 (word128OfBytesLE authBs 0)) ∗
    ptsTo (rb.x0 + 416#64) .full (leBytes128 (word128OfBytesLE authBs 16)) ∗
    ptsTo (rb.x0 + 432#64) .full (leBytes128 (word128OfBytesLE authBs 32)) ∗
    ptsTo (rb.x0 + 448#64) .full (leBytes128 (word128OfBytesLE dkBs 0)) ∗
    ptsToU64 (rb.x0 + 464#64) .full (word64OfBytesLE dkBs 16) ∗ ptsToU64 (rb.x0 + 472#64) .full rb.x2 ∗
    ptsTo (ab 0 + 16#64) .full decBs ∗ ptsTo (ab 0 + 416#64) .full encBs ∗ scratchAD ∗ selfUcSplit ∗ staticFrame
  let postQ : SepProp :=
    ∃ₛ physAfter, ∃ₛ slotsAfter,
      ⌜physAvail - (deps.addChunkPhysNeed + deps.encodeBytesPhysNeed ek.length) ≤ physAfter ∧
        slotsAvail - (deps.addChunkSlotsNeed + deps.encodeBytesSlotsNeed ek.length) ≤ slotsAfter ∧ DecoderRecvWf dec1⌝ ∗
      (⌜rb.x0.toNat + 0x370 ≤ 2 ^ 64⌝ ∗ PolyEncoderOwn m.Block rb.x0 .full sendingEk ∗
        (⌜(rb.x0 + 0x190#64).toNat + 0x50 ≤ 2 ^ 64⌝ ∗ AuthenticatorOwn m.Block (rb.x0 + 0x190#64) .full auth ∗
          SpqrByteVecOwn m.Block (rb.x0 + 448#64) .full dk ∗ ptsToU64 (rb.x0 + 472#64) .full rb.x2) ∗
        PolyDecoderOwn m.Block (rb.x0 + 0x1e0#64) .full dec1) ∗
      ptsToUninit rb.x1 0x1f8 ∗ ChunkOwn rb.x3 dqChunk chunk ∗ m.Heap physAfter slotsAfter
  have hB4 : (b4Base ∗ m.Heap pa2 sa2) ⊢
      wpBlockTerm arm64V4Arch .erased (simp2EnvCtx deps ab) { tlsBase := tp } spqrChunkedRecvEkSimp2_l2 ab
        (fun _ => |==> (allocaRes spqrChunkedRecvEkSimp2_l2.allocas ab ∗ postQ))
        (fun _ => |==> postQ) (fun o _ => onExit o) 4 [.int .w64 rb.x1] := by
    dsimp only [b4Base, scratchAD, selfUcSplit, staticFrame, postQ]
    prog_enter; prog_steps_block 10
    have hMergeOutA := (ptsTo_48_split_add rb.x0 0x190#64 hauth_len).symm
    have hMergeOutD := (ptsTo_24_split (rb.x0 + 448#64) hdk_len).symm
    have hMergeSelfA := (ptsTo_48_split_add rb.x1 0x190#64 hauth_len).symm
    have hMergeSelfD := (ptsTo_24_split (rb.x1 + 472#64) hdk_len).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hMergeOutA hMergeOutD hMergeSelfA hMergeSelfD
    have hReclaimAl : (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full rb.x2 ∗ ptsTo (ab 0 + 16#64) .full decBs ∗
        ptsTo (ab 0 + 416#64) .full encBs ∗ scratchAD ∗ ptsToUninit (ab 0 + 888#64) 8) ⊢ |==> allocaRes spqrChunkedRecvEkSimp2_l1.allocas ab := by
      dsimp only [scratchAD]
      have u2 : ptsTo (ab 0 + 16#64) .full decBs ⊢ |==> ptsToUninit (ab 0 + 16#64) 400 := by simpa only [hdec_len] using ptsTo_uninit_of_full _ decBs
      have u3 : ptsTo (ab 0 + 416#64) .full encBs ⊢ |==> ptsToUninit (ab 0 + 416#64) 400 := by simpa only [henc_len] using ptsTo_uninit_of_full _ encBs
      refine Entails.trans (bupd_pair (bupd_intro _) (bupd_pair (ProofLib.Arm64.V5.ptsToU64_to_uninit _ _)
        (bupd_pair u2 (bupd_pair u3 (bupd_pair (bupd_pair (ptsTo_leBytes128_uninit _ _) (bupd_pair (ptsTo_leBytes128_uninit _ _)
          (bupd_pair (ptsTo_leBytes128_uninit _ _) (bupd_pair (ptsTo_leBytes128_uninit _ _) (ProofLib.Arm64.V5.ptsToU64_to_uninit _ _)))))
          (bupd_intro _)))))) (bupd_mono ?_)
      change _ ⊢ (⌜(ab 0).toNat + 896 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 896 ∗ emp)
      refine pure_sepConj_intro_left hab0_bnd (Entails.trans ?_ (Entails.of_eq (sepConj_emp _).symm))
      rw [hSplitAb, ptsToUninit_split2 (ab 0 + 16#64) 393 7 (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    have hSelfUcUninit : (ptsTo (rb.x1 + 400#64) .full authBs ∗ ptsToU64 (rb.x1 + 448#64) .full (BitVec.ofNat 64 ekCap) ∗
        ptsToU64 (rb.x1 + 456#64) .full ekPtr ∗ ptsToU64 (rb.x1 + 464#64) .full (BitVec.ofNat 64 ek.length) ∗
        ptsTo (rb.x1 + 472#64) .full dkBs ∗ ptsToU64 (rb.x1 + 496#64) .full rb.x2) ⊢ |==> ptsToUninit (rb.x1 + 0x190#64) 0x68 := by
      have uA : ptsTo (rb.x1 + 400#64) .full authBs ⊢ |==> ptsToUninit (rb.x1 + 400#64) 48 := by simpa only [hauth_len] using ptsTo_uninit_of_full _ authBs
      have uD : ptsTo (rb.x1 + 472#64) .full dkBs ⊢ |==> ptsToUninit (rb.x1 + 472#64) 24 := by simpa only [hdk_len] using ptsTo_uninit_of_full _ dkBs
      refine Entails.trans (bupd_pair uA (bupd_pair (ProofLib.Arm64.V5.ptsToU64_to_uninit _ _) (bupd_pair (ProofLib.Arm64.V5.ptsToU64_to_uninit _ _)
        (bupd_pair (ProofLib.Arm64.V5.ptsToU64_to_uninit _ _) (bupd_pair uD (ProofLib.Arm64.V5.ptsToU64_to_uninit _ _)))))) (bupd_mono ?_)
      have hM : ptsToUninit (rb.x1 + 0x190#64) 0x68 =
          (ptsToUninit (rb.x1 + 400#64) 48 ∗ ptsToUninit (rb.x1 + 448#64) 8 ∗ ptsToUninit (rb.x1 + 456#64) 8 ∗
           ptsToUninit (rb.x1 + 464#64) 8 ∗ ptsToUninit (rb.x1 + 472#64) 24 ∗ ptsToUninit (rb.x1 + 496#64) 8) := by
        rw [ptsToUninit_split2 (rb.x1 + 0x190#64) 48 56 (by decide), ptsToUninit_split2 (rb.x1 + 0x190#64 + 48#64) 8 48 (by decide),
            ptsToUninit_split2 (rb.x1 + 0x190#64 + 48#64 + 8#64) 8 40 (by decide), ptsToUninit_split2 (rb.x1 + 0x190#64 + 48#64 + 8#64 + 8#64) 8 32 (by decide),
            ptsToUninit_split2 (rb.x1 + 0x190#64 + 48#64 + 8#64 + 8#64 + 8#64) 24 8 (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [hM]; sep_perm
    have hout_400_bnd : (rb.x0 + 0x190#64).toNat + 0x50 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 0x190) (n2 := 0x50) (by omega)
    have hout_448_bnd : (rb.x0 + 448#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 448) (n2 := 24) (by omega)
    refine Entails.trans (Q := (ptsTo rb.x0 .full encBs ∗ Henc) ∗ (ptsTo (rb.x0 + 400#64) .full authBs ∗ Hauth) ∗
        (ptsTo (rb.x0 + 448#64) .full dkBs ∗ Hdk) ∗ (ptsTo (rb.x0 + 480#64) .full decBs ∗ Hdec) ∗
        ptsTo (rb.x1 + 400#64) .full authBs ∗ ptsTo (rb.x1 + 472#64) .full dkBs ∗ _)
      (by rw [← hMergeOutA, ← hMergeOutD, ← hMergeSelfA, ← hMergeSelfD]; sep_perm) ?_
    refine Entails.trans (sepConj_mono (henc_rec rb.x0 (by omega))
        (sepConj_mono (hauth_rec (rb.x0 + 400#64) (by omega))
          (sepConj_mono (hdk_rec (rb.x0 + 448#64) hout_448_bnd)
            (sepConj_mono_left _ (hdec_rec (rb.x0 + 480#64) hout_dec_bnd))))) ?_
    refine wpTerm_tailCall_dropPoly16 (sym := 4) (cc := 5) (selfPtr := rb.x1) rfl
      (dropPoly16TailPred_of_ex m spqrChunkedRecvEkSimp2_l1.allocas ab 5 (rb.x1 + 8#64) dropOwn pa2 sa2 hDropOwn)
      (add_ofNat_bound (ptr := rb.x1) (n1 := 8) (n2 := 0x180) (by omega)) hReclaimAl hSelfUcUninit
      (outAndChunk := PolyEncoderOwn m.Block rb.x0 .full sendingEk ∗ AuthenticatorOwn m.Block (rb.x0 + 400#64) .full auth ∗
        SpqrByteVecOwn m.Block (rb.x0 + 448#64) .full dk ∗ ptsToU64 (rb.x0 + 472#64) .full rb.x2 ∗
        PolyDecoderOwn m.Block (rb.x0 + 480#64) .full dec1 ∗ ChunkOwn rb.x3 dqChunk chunk)
      (by dsimp only [scratchAD]; sep_perm) fun pa3 hpa3 => ?_
    refine Entails.trans ?_ (sepExists_intro _ sa2)
    refine pure_sepConj_intro_left ⟨by omega, by omega, hd_wf1⟩ (Entails.trans ?_
      (sepConj_mono_left _ (pure_sepConj_intro_left hout_bnd (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hout_400_bnd Entails.rfl))))))
    sep_perm
  -- Branch on `ekCap == 0` -> Block 4 (true) or Block 3 (`rustDealloc`, then Block 4)
  change _ ⊢ if _ then _ else _
  by_cases hcap : ekCap = 0
  · simp only [hcap, beq_self_eq_true, ↓reduceIte]
    dsimp only [ekDealloc]; simp only [hcap, ↓reduceIte, emp_sepConj]
    exact Entails.trans (by dsimp only [b4Base, scratchAD]; sep_perm) hB4
  · have hbv : (BitVec.ofNat 64 ekCap == 0#64) = false :=
      beq_eq_false_iff_ne.mpr (fun h => hcap (cap_eq_zero_of_bv hek_63 h))
    simp only [hbv, Bool.false_eq_true, ↓reduceIte]
    dsimp only [ekDealloc]; simp only [hcap, ↓reduceIte]
    prog_enter; prog_steps_block 20
    refine wpOps_call_mkV4GprSpec_void_erased (sym := 3) (cc := 4) (nArgs := 3)
      (argBvs := [ekPtr, BitVec.ofNat 64 ekCap, 1#64]) (F := b4Base)
      (hCall := ⟨ekPtr, ekCap, pa2, sa2, rfl⟩) (hArgs := rfl) (hLen := rfl)
      (hPre := by
        refine Entails.trans (Q := (ptsToUninit ekPtr ekCap ∗ m.Block ekPtr ekCap ∗ m.Heap pa2 sa2) ∗ b4Base)
          (by dsimp only [b4Base, scratchAD]; sep_perm)
          (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hek_ne0⟩ Entails.rfl))) ?_
    exact Entails.trans (by sep_perm) hB4

end LibsignalBinary.Proofs.Spqr.ChunkedRecvEkSimple
