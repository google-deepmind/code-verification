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
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SmallDeserPool3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1f

/-!
# `libsignal_cli_handshake` `prost::message::merge<Chain>` Contract (`Cli.HandshakeDecryptPrekeyPrev1`)

Wraps `HandshakeDecryptPrekeyPrev1f.handshake_chain_merge_encode_ok` over `HandshakeSmallPool`'s
`DeserPoolHeap` to prove `handshake_chain_merge_fresh_ok` (`handshakeChainMergeFreshSpec`) for
`handshakeMessageMergeChainAtom` (`484i`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 regsOwn StackBelow Reaches
  sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_elim sepExists_mono
  sepExists_sepConj_left pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalProtoCodec (encodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  OptProtoChainKeyOwn ProtoChainData ProtoChainOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeMessageMergeChainAtom)
open LibsignalBinary.Proofs.Cli.SmallDeserPool3 (DESER_POOL_WARMUP_PHYS DESER_POOL_WARMUP_SLOTS)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (CliProstBufCursorOwn)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPool)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  encodeChainRaw chainInnerDecodePhys chainInnerDecodeSlots chainDecodePhys chainDecodeSlots
  ProtoChainSmall64Bounded
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c (
  chainMergeSubStack chainMergeSubStack_congr
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1f (handshake_chain_merge_encode_ok)

attribute [local irreducible] mallocPhysCost mallocSlotsCost CliHrmLoadedCtx RuntimeLoadedCtx

@[expose] def EmptyProtoChainHdrOwn (block : BitVec 64 → Nat → SepProp) (chainPtr : BitVec 64) : SepProp :=
  ⌜chainPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
  ptsToU64 chainPtr .full 0#64 ∗
  ptsToU64 (chainPtr + 8#64) .full 1#64 ∗
  ptsToU64 (chainPtr + 16#64) .full 0#64 ∗
  ptsToU64 (chainPtr + 24#64) .full 0#64 ∗
  ptsToU64 (chainPtr + 32#64) .full 1#64 ∗
  ptsToU64 (chainPtr + 40#64) .full 0#64 ∗
  ptsToU64 (chainPtr + 48#64) .full 0#64 ∗
  ptsToU64 (chainPtr + 56#64) .full 8#64 ∗
  ptsToU64 (chainPtr + 64#64) .full 0#64 ∗
  OptProtoChainKeyOwn block (chainPtr + 72#64) .full none

@[expose] def handshakeChainMergeFreshSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (rest : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 240 + chainMergeSubStack m pops
  pre := fun rb =>
    let body := encodeChainRaw ch
    let vBs := encodeVarint (BitVec.ofNat 64 body.length)
    let bs := vBs ++ (body ++ rest)
    ⌜rb.x0.truncate 8 = 2#8 ∧
      rb.x1 = chainPtr ∧ rb.x2 = bufPtrPtr ∧
      chainPtr.toNat % 8 = 0 ∧ chainPtr.toNat + 104 ≤ 2 ^ 64 ∧
      body.length ≤ 2 ^ 24 ∧ ProtoChainSmall64Bounded ch ∧
      bs.length < 2 ^ 62 ∧
      mallocPhysCost 72 + chainDecodePhys pops ch ≤ physAvail ∧
      mallocSlotsCost 72 + chainDecodeSlots pops ch ≤ slotsAvail⌝ ∗
    EmptyProtoChainHdrOwn m.Block chainPtr ∗
    CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗
    m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    let body := encodeChainRaw ch
    let vBs := encodeVarint (BitVec.ofNat 64 body.length)
    let bs := vBs ++ (body ++ rest)
    ∃ₛ pa sa : Nat,
      ⌜rb'.x0 = 0#64 ∧
        physAvail - chainDecodePhys pops ch ≤ pa ∧
        slotsAvail - chainDecodeSlots pops ch ≤ sa⌝ ∗
      ProtoChainOwn m.Block chainPtr .full ch ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (vBs.length + body.length)) rest ∗
      ptsTo dataPtr dq bs ∗
      m.Heap pa sa

#derive_abi_frames handshakeChainMergeFreshSpec

theorem handshake_chain_merge_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {K : MlKem}
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (pops : CliProtocolModelOps)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (rest : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hrt : RuntimeSatisfiesModule pl)
    {abortPre : SepProp} (pext : CliExtProtocol onExit pl ctx m F K pops abortPre) :
    AbiCallOk onExit (pl.atomAddr handshakeMessageMergeChainAtom.id) ctx
      (handshakeChainMergeFreshSpec m pops chainPtr bufPtrPtr slicePtr dataPtr dq ch rest
        physAvail slotsAvail) := by
  rcases hpool with ⟨_, hpFor⟩
  rcases hpFor.deser_pool with
    ⟨DeserIface, hblk, hctx_d, hmsn, hrsn, hfsn, h64, henter_d, hexit_d, hwire_d, halloc64⟩
  intro rb cap hsp hcap
  dsimp only [handshakeChainMergeFreshSpec] at hcap ⊢
  let body := encodeChainRaw ch
  let vBs := encodeVarint (BitVec.ofNat 64 body.length)
  let bs := vBs ++ (body ++ rest)
  let restPre := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
    EmptyProtoChainHdrOwn m.Block chainPtr ∗
    CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs
  have hpre_split : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (⌜rb.x0.truncate 8 = 2#8 ∧ rb.x1 = chainPtr ∧ rb.x2 = bufPtrPtr ∧
        chainPtr.toNat % 8 = 0 ∧ chainPtr.toNat + 104 ≤ 2 ^ 64 ∧
        body.length ≤ 2 ^ 24 ∧ ProtoChainSmall64Bounded ch ∧ bs.length < 2 ^ 62 ∧
        mallocPhysCost 72 + chainDecodePhys pops ch ≤ physAvail ∧
        mallocSlotsCost 72 + chainDecodeSlots pops ch ≤ slotsAvail⌝ ∗
        EmptyProtoChainHdrOwn m.Block chainPtr ∗
        CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
        ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail)) ⊢
      ⌜rb.x0.truncate 8 = 2#8 ∧ rb.x1 = chainPtr ∧ rb.x2 = bufPtrPtr ∧
        chainPtr.toNat % 8 = 0 ∧ chainPtr.toNat + 104 ≤ 2 ^ 64 ∧
        body.length ≤ 2 ^ 24 ∧ ProtoChainSmall64Bounded ch ∧ bs.length < 2 ^ 62 ∧
        mallocPhysCost 72 + chainDecodePhys pops ch ≤ physAvail ∧
        mallocSlotsCost 72 + chainDecodeSlots pops ch ≤ slotsAvail⌝ ∗
      (m.Heap physAvail slotsAvail ∗ restPre) := by
    dsimp only [restPre]; sep_perm
  refine Reaches.mono_pre hpre_split (Reaches.pure_left fun hpre => ?_)
  rcases hpre with ⟨hx0, hx1, hx2, hch_al, hch104, hbody24, hch_bd, hbs62, hpa, hsa⟩
  have hpa_eq : DESER_POOL_WARMUP_PHYS + (physAvail - DESER_POOL_WARMUP_PHYS) = physAvail := by
    dsimp only [DESER_POOL_WARMUP_PHYS, chainDecodePhys] at hpa ⊢; omega
  have hsa_eq : DESER_POOL_WARMUP_SLOTS + (slotsAvail - DESER_POOL_WARMUP_SLOTS) = slotsAvail := by
    dsimp only [DESER_POOL_WARMUP_SLOTS, chainDecodeSlots] at hsa ⊢; omega
  have henter := henter_d (physAvail - DESER_POOL_WARMUP_PHYS) (slotsAvail - DESER_POOL_WARMUP_SLOTS)
  rw [hpa_eq, hsa_eq] at henter
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_left restPre henter) (Entails.of_eq (sepExists_sepConj_left _ restPre)))
    (Reaches.exists_left fun gid0 => ?_)
  let m' := DeserIface gid0
  have hsub_eq : chainMergeSubStack m' pops = chainMergeSubStack m pops :=
    chainMergeSubStack_congr m' m pops (hmsn gid0) (hrsn gid0) (hfsn gid0)
  have hcall := handshake_chain_merge_encode_ok m' pops chainPtr bufPtrPtr slicePtr dataPtr dq ch rest
    (physAvail - DESER_POOL_WARMUP_PHYS) (slotsAvail - DESER_POOL_WARMUP_SLOTS)
    hpl hctx hrt_ctx hrt (hwire_d gid0 pext.wire) (halloc64 gid0)
    (pext.decode_varint_slow_iface_ok m' (hctx_d gid0) (h64 gid0))
    (pext.grow_one_mk_iface_ok m' (hctx_d gid0))
    rb cap hsp (by dsimp only; rw [hsub_eq]; exact hcap)
  refine Reaches.conseq ?_ ?_ hcall
  · dsimp only [restPre, body, vBs, bs]
    have hpure' : rb.x0.truncate 8 = 2#8 ∧ rb.x1 = chainPtr ∧ rb.x2 = bufPtrPtr ∧
        chainPtr.toNat % 8 = 0 ∧ chainPtr.toNat + 104 ≤ 2 ^ 64 ∧
        (encodeChainRaw ch).length ≤ 2 ^ 24 ∧ ProtoChainSmall64Bounded ch ∧
        (encodeVarint (BitVec.ofNat 64 (encodeChainRaw ch).length) ++ (encodeChainRaw ch ++ rest)).length < 2 ^ 62 ∧
        mallocPhysCost 72 + chainInnerDecodePhys ch ≤ physAvail - DESER_POOL_WARMUP_PHYS ∧
        mallocSlotsCost 72 + chainInnerDecodeSlots ch ≤ slotsAvail - DESER_POOL_WARMUP_SLOTS :=
      ⟨hx0, hx1, hx2, hch_al, hch104, hbody24, hch_bd, hbs62,
        by dsimp only [DESER_POOL_WARMUP_PHYS, chainDecodePhys] at hpa ⊢; omega,
        by dsimp only [DESER_POOL_WARMUP_SLOTS, chainDecodeSlots] at hsa ⊢; omega⟩
    refine Entails.trans (pure_sepConj_intro_left hpure' Entails.rfl) ?_
    unfold EmptyProtoChainHdrOwn
    rw [show m'.Block = m.Block from hblk gid0]
    sep_frame
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [body, vBs, bs]
    refine sepExists_elim fun pa' => sepExists_elim fun sa' =>
      pure_sepConj_elim_left fun ⟨hr0, hpa', hsa'⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    rw [show m'.Block = m.Block from hblk gid0]
    sep_rw [hexit_d gid0 pa' sa']
    refine pure_sepConj_intro_left
      ⟨hr0, by dsimp only [DESER_POOL_WARMUP_PHYS, chainDecodePhys] at hpa' ⊢; omega,
        by dsimp only [DESER_POOL_WARMUP_SLOTS, chainDecodeSlots] at hsa' ⊢; omega⟩ ?_
    sep_frame

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1
