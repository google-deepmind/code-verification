/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc3a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.PoolAlloc2a
import ProofLib.Arm64.ABI.FrameAuto

/-!
# Pooled `SessionRecord::serialize` (`P060`) in `128 MiB / 16,384 Slots` (`Protocol.PoolAlloc3`)

Part of [LibsignalBinary](../../../README.md).

Proves `amortizedSerializePhysCost prev curr ≤ 134217728` (`128 MiB`) and
`amortizedSerializeSlotsCost64 prev curr ≤ 16384` under `PoolSerializeBounded prev curr`
(`[SHARD3-SYNC-7-ACK]`), and discharges `session_record_serialize_pool_sym_ok` (`rfl`-matching
`Cli.StoresSpecs.sessionRecordSerializeSpec`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc3

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac GName Entails AbiSpec AbiCallOk ptsToUninit
  sepExists_intro pure_sepConj_intro_left pure_sepConj_elim_left)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (MallocngPlacement MallocngIface mkMallocngIfaceGib2)
open VerifiedLibraries.Mallocng.Pure (MMAP_THRESHOLD mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx
  ProtocolSessionCoreCtx)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolSessionSerializeCtx ProtocolSessionSerializeCoreCtx protocolSessionSerializeCtx_to_core
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own ProtoMessageKeyData ProtoChainData
  ProtoSessionData SessionStructureOwn SessionRecordRawOwn ResultNeg2AnyErrOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProtocolProstPrimitives)
open LibsignalBinary.Proofs.Protocol.AllocGrow (vecSliceClonePhysCost vecSliceCloneSlotsCost
  vecVecU8ClonePhysCost vecVecU8CloneSlotsCost)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (vecU8ClonePhysCost vecU8CloneSlotsCost
  optChainKeyClonePhysCost optChainKeyCloneSlotsCost
  optPendingPreKeyClonePhysCost optPendingPreKeyCloneSlotsCost
  optPendingKyberClonePhysCost optPendingKyberCloneSlotsCost SessionStructureCloneBounded)
open LibsignalBinary.Proofs.Protocol.SessionClone1 (protoChainCloneAtom protoChainCloneCostSpec)
open LibsignalBinary.Proofs.Protocol.SessionClone2 (sessionStructureCloneAtom chainSliceCost)
open LibsignalBinary.Proofs.Protocol.SessionClone (optChainCost vecChainCost
  sessionStructureCloneCostSpec session_structure_clone_gen_ok)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (FILE_CAP)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (encodeRecordStructure sessEnc)
open LibsignalBinary.Proofs.Protocol.SessionEncode5a (sessionRecordSerializeAtom
  sessionRecordSerializeSym prevBodySum encodeRecordStructure_length
  SessionRecordSerializeBounded outVecPhysCost outVecSlotsCost sessionRecordSerializeStackNeed)
open LibsignalBinary.Proofs.Protocol.SessionEncode5b (optSessCost)
open LibsignalBinary.Proofs.Protocol.SessionEncode (sessionRecordSerializeCostSpec
  session_record_serialize_exact_gen_atom_ok sessionRecordSerializeBudgetSpec
  sessionRecordSerializeStackNeed_le_max session_record_serialize_budget_of_cost_ok)
open LibsignalBinary.Proofs.Protocol.PoolAlloc1 (amortizedAllocPhys
  CLONE_WARMUP_PHYS CLONE_WARMUP_SLOTS)
open LibsignalBinary.Proofs.Protocol.PoolAlloc2a (amortizedAllocSlots64 proc_pageAlignUp_eq)
open LibsignalBinary.Proofs.Protocol.PoolAlloc2 (CodecCloneHeap64 enter_codecCloneHeap64
  exit_codecCloneHeap64 rust_alloc_std64_cloneHeap_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3a (amortizedVecClonePhys amortizedVecCloneSlots
  amortizedMkClonePhys amortizedMkCloneSlots amortizedMkSliceClonePhys amortizedMkSliceCloneSlots
  amortizedVecMkClonePhys amortizedVecMkCloneSlots
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots
  amortizedOptChainClonePhys amortizedOptChainCloneSlots
  amortizedChainSliceClonePhys amortizedChainSliceCloneSlots
  amortizedVecChainClonePhys amortizedVecChainCloneSlots
  amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost
  amortizedOptSessionClonePhys amortizedOptSessionCloneSlots
  amortizedVecCloneSlots64 amortizedMkCloneSlots64 amortizedMkSliceCloneSlots64
  amortizedVecMkCloneSlots64 amortizedProtoChainCloneSlots64 amortizedOptChainCloneSlots64
  amortizedChainSliceCloneSlots64 amortizedVecChainCloneSlots64 amortizedSessionCloneSlotsCost64
  amortized_proto_chain_clone_cloneHeap_ok)

export PoolAlloc3a (amortizedVecClonePhys amortizedVecCloneSlots amortizedMkClonePhys
  amortizedMkCloneSlots amortizedMkSliceClonePhys)
export PoolAlloc3a (amortizedMkSliceCloneSlots amortizedVecMkClonePhys amortizedVecMkCloneSlots
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots)
export PoolAlloc3a (amortizedOptChainClonePhys amortizedOptChainCloneSlots
  amortizedChainSliceClonePhys amortizedChainSliceCloneSlots amortizedVecChainClonePhys)
export PoolAlloc3a (amortizedVecChainCloneSlots amortizedSessionClonePhysCost
  amortizedSessionCloneSlotsCost amortizedOptSessionClonePhys amortizedOptSessionCloneSlots)
export PoolAlloc3a (amortizedProtoChainCloneSpec amortizedSessionCloneSlotsCost64
  amortized_proto_chain_clone_gen_ok amortized_proto_chain_clone_cloneHeap_ok)

/-! ## 0. Amortized `SessionStructure::clone` & `SessionRecord::serialize` Contracts -/

/-- Amortized `SessionStructure::clone` specification on `m.Heap` charging
`CLONE_WARMUP_PHYS + amortizedSessionClonePhysCost sd` and
`CLONE_WARMUP_SLOTS + amortizedSessionCloneSlotsCost64 sd` (`4/64 = 1/16` VMA slot per `≤ 64`-B `MessageKey` Vec). -/
@[expose] def amortizedSessionStructureCloneSpec (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (physAvail slotsAvail allocStackNeed : Nat) (chainStack : Nat := 208) : AbiSpec :=
  sessionStructureCloneCostSpec heap dstBlock srcBlock
    (fun sd => CLONE_WARMUP_PHYS + amortizedSessionClonePhysCost sd)
    (fun sd => CLONE_WARMUP_SLOTS + amortizedSessionCloneSlotsCost64 sd)
    sretPtr srcPtr dq sd physAvail slotsAvail allocStackNeed chainStack

private theorem optChainCost_amPhys (opt : Option ProtoChainData) :
    optChainCost amortizedProtoChainClonePhys opt = amortizedOptChainClonePhys opt := by
  cases opt <;> rfl

private theorem optChainCost_amSlots64 (opt : Option ProtoChainData) :
    optChainCost amortizedProtoChainCloneSlots64 opt = amortizedOptChainCloneSlots64 opt := by
  cases opt <;> rfl

private theorem chainSliceCost_amPhys : ∀ chs,
    chainSliceCost amortizedProtoChainClonePhys chs = amortizedChainSliceClonePhys chs
  | [] => rfl
  | ch :: chs => by simp [chainSliceCost, amortizedChainSliceClonePhys, chainSliceCost_amPhys chs]

private theorem chainSliceCost_amSlots64 : ∀ chs,
    chainSliceCost amortizedProtoChainCloneSlots64 chs = amortizedChainSliceCloneSlots64 chs
  | [] => rfl
  | ch :: chs => by simp [chainSliceCost, amortizedChainSliceCloneSlots64, chainSliceCost_amSlots64 chs]

private theorem vecChainCost_amPhys (chs : List ProtoChainData) :
    vecChainCost mallocPhysCost amortizedProtoChainClonePhys chs = amortizedVecChainClonePhys chs := by
  by_cases h0 : chs.length = 0 <;> simp [vecChainCost, amortizedVecChainClonePhys, chainSliceCost_amPhys, h0]

private theorem vecChainCost_amSlots64 (chs : List ProtoChainData) :
    vecChainCost (fun n => 64 * mallocSlotsCost n) amortizedProtoChainCloneSlots64 chs =
      amortizedVecChainCloneSlots64 chs := by
  by_cases h0 : chs.length = 0 <;>
    simp [vecChainCost, amortizedVecChainCloneSlots64, chainSliceCost_amSlots64, h0]

theorem amortized_session_structure_clone_of_chain_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {chainStack : Nat}
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionSerializeCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hchain : ∀ (pa5 sa5 : Nat) (sret src : BitVec 64) (ch : ProtoChainData) (pa sa : Nat),
      let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) ctx
        (protoChainCloneCostSpec (CodecCloneHeap64 γ pl pa5 sa5) m.Block srcBlock
          amortizedProtoChainClonePhys amortizedProtoChainCloneSlots64
          sret src dq ch pa sa m.mallocStackNeed chainStack))
    (hcs_ge : 208 ≤ chainStack := by decide) :
    let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    AbiCallOk onExit (pl.atomAddr sessionStructureCloneAtom.id) ctx
      (amortizedSessionStructureCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq sd
        physAvail slotsAvail m.mallocStackNeed chainStack) := by
  intro m
  let chPhys0 := amortizedOptChainClonePhys sd.senderChain + amortizedVecChainClonePhys sd.receiverChains
  let chSlots0 := amortizedOptChainCloneSlots64 sd.senderChain + amortizedVecChainCloneSlots64 sd.receiverChains
  let pa3 := physAvail - vecU8ClonePhysCost sd.localIdentityPublic -
    vecU8ClonePhysCost sd.remoteIdentityPublic - vecU8ClonePhysCost sd.rootKey
  let sa3 := slotsAvail - vecU8CloneSlotsCost sd.localIdentityPublic -
    vecU8CloneSlotsCost sd.remoteIdentityPublic - vecU8CloneSlotsCost sd.rootKey
  let pa5 := pa3 - (CLONE_WARMUP_PHYS + chPhys0)
  let sa5 := sa3 - (CLONE_WARMUP_SLOTS + (chSlots0 + 63) / 64)
  exact session_structure_clone_gen_ok m srcBlock sretPtr srcPtr dq sd physAvail slotsAvail
    (fun sd => CLONE_WARMUP_PHYS + amortizedSessionClonePhysCost sd)
    (fun sd => CLONE_WARMUP_SLOTS + amortizedSessionCloneSlotsCost64 sd)
    (CodecCloneHeap64 γ pl pa5 sa5) mallocPhysCost (fun n => 64 * mallocSlotsCost n)
    amortizedProtoChainClonePhys amortizedProtoChainCloneSlots64
    chPhys0 chSlots0 pa5 sa5 hpl hctx hrt hm
    (fun pa sa => rust_alloc_std64_cloneHeap_in_runtime_ctx hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ hpl.runtime hrt hm pa5 sa5 pa sa)
    (hchain pa5 sa5)
    (by dsimp only [amortizedSessionClonePhysCost]; omega)
    (by dsimp only [amortizedSessionCloneSlotsCost64]; omega)
    (fun _ => by rw [optChainCost_amPhys, vecChainCost_amPhys])
    (fun _ => by rw [optChainCost_amSlots64, vecChainCost_amSlots64])
    (fun h => by dsimp only [pa5, pa3, chPhys0, amortizedSessionClonePhysCost] at h ⊢; omega)
    (fun h => by dsimp only [sa5, sa3, chSlots0, amortizedSessionCloneSlotsCost64] at h ⊢; omega)
    (fun h => by dsimp only [pa5, pa3, chPhys0, amortizedSessionClonePhysCost] at h ⊢; omega)
    (fun h => by dsimp only [sa5, sa3, chSlots0, amortizedSessionCloneSlotsCost64] at h ⊢; omega)
    (fun hpa hsa => by
      have hp_eq : pa3 = pa5 + CLONE_WARMUP_PHYS + chPhys0 := by
        dsimp only [pa5, pa3, chPhys0, amortizedSessionClonePhysCost] at hpa ⊢; omega
      have hs_eq : sa3 = sa5 + CLONE_WARMUP_SLOTS + (chSlots0 + 63) / 64 := by
        dsimp only [sa5, sa3, chSlots0, amortizedSessionCloneSlotsCost64] at hsa ⊢; omega
      change VerifiedLibraries.Mallocng.MallocngHeapPAt .gib2 VerifiedLibraries.Mallocng.Gib2IfacePred γ pl pa3 sa3 ⊢ _
      rw [hp_eq, hs_eq]
      exact enter_codecCloneHeap64 γ pl pa5 sa5 chPhys0 chSlots0)
    (fun _ _ => by
      rw [optChainCost_amPhys, vecChainCost_amPhys, optChainCost_amSlots64, vecChainCost_amSlots64]
      have hzP : chPhys0 - amortizedOptChainClonePhys sd.senderChain -
          amortizedVecChainClonePhys sd.receiverChains = 0 := by dsimp only [chPhys0]; omega
      have hzS : chSlots0 - amortizedOptChainCloneSlots64 sd.senderChain -
          amortizedVecChainCloneSlots64 sd.receiverChains = 0 := by dsimp only [chSlots0]; omega
      rw [hzP, hzS]
      exact exit_codecCloneHeap64 γ pl pa5 sa5 0 0)
    hcs_ge

theorem amortized_session_structure_clone_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionSerializeCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    AbiCallOk onExit (pl.atomAddr sessionStructureCloneAtom.id) ctx
      (amortizedSessionStructureCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq sd
        physAvail slotsAvail m.mallocStackNeed) :=
  amortized_session_structure_clone_of_chain_ok (chainStack := 208) hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ srcBlock sretPtr srcPtr dq sd physAvail slotsAvail hpl
    (Entails.trans hctx protocolSessionSerializeCtx_to_core) hrt hm
    (fun pa5 sa5 sret src ch pa sa => amortized_proto_chain_clone_cloneHeap_ok hplM muslDeps auxvPtr
      pairs randPtr rand16 secureByte γ pa5 sa5 srcBlock sret src dq ch pa sa hpl hctx hrt hm)

@[expose] def optAmortizedSessionClonePhys : Option ProtoSessionData → Nat
  | none => 0
  | some sd => CLONE_WARMUP_PHYS + amortizedSessionClonePhysCost sd

@[expose] def optAmortizedSessionCloneSlots64 : Option ProtoSessionData → Nat
  | none => 0
  | some sd => CLONE_WARMUP_SLOTS + amortizedSessionCloneSlotsCost64 sd

@[expose] def amortizedSerializePhysCost (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) : Nat :=
  optAmortizedSessionClonePhys curr + vecVecU8ClonePhysCost prev +
    outVecPhysCost (encodeRecordStructure prev curr).length

@[expose] def amortizedSerializeSlotsCost64 (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) : Nat :=
  optAmortizedSessionCloneSlots64 curr + vecVecU8CloneSlotsCost prev +
    outVecSlotsCost (encodeRecordStructure prev curr).length

@[expose] def sessionRecordSerializeAmortizedExactSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : VerifiedLibraries.Mallocng.MallocngIface onExit pl)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := sessionRecordSerializeStackNeed m
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = recPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      SessionRecordSerializeBounded prev curr ∧
      amortizedSerializePhysCost prev curr ≤ physAvail ∧
      amortizedSerializeSlotsCost64 prev curr ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (sessEnc prev curr) ∗
    SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
    m.Heap (physAvail - amortizedSerializePhysCost prev curr)
      (slotsAvail - amortizedSerializeSlotsCost64 prev curr)

private theorem optSessCost_amPhys (curr : Option ProtoSessionData) :
    optSessCost (fun sd => CLONE_WARMUP_PHYS + amortizedSessionClonePhysCost sd) curr =
      optAmortizedSessionClonePhys curr := by
  cases curr <;> rfl

private theorem optSessCost_amSlots64 (curr : Option ProtoSessionData) :
    optSessCost (fun sd => CLONE_WARMUP_SLOTS + amortizedSessionCloneSlotsCost64 sd) curr =
      optAmortizedSessionCloneSlots64 curr := by
  cases curr <;> rfl

theorem session_record_serialize_amortized_exact_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hser : ctx ⊢ ProtocolSessionSerializeCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hext : ProtocolProstPrimitives onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ)) :
    let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    AbiCallOk onExit (pl.atomAddr sessionRecordSerializeAtom.id) ctx
      (sessionRecordSerializeAmortizedExactSpec m sretPtr recPtr dqRec prev curr
        physAvail slotsAvail) := by
  intro m
  have h := session_record_serialize_exact_gen_atom_ok m
    (fun sd => CLONE_WARMUP_PHYS + amortizedSessionClonePhysCost sd)
    (fun sd => CLONE_WARMUP_SLOTS + amortizedSessionCloneSlotsCost64 sd)
    sretPtr recPtr dqRec prev curr physAvail slotsAvail
    hpl halloc hcodecs hsess (Entails.trans hser protocolSessionSerializeCtx_to_core) hrt hm hext
    (fun sret src sd pa sa => amortized_session_structure_clone_atom_ok hplM muslDeps auxvPtr pairs
      randPtr rand16 secureByte γ m.Block sret src dqRec sd pa sa hpl hser hrt hm)
  have heq : sessionRecordSerializeCostSpec m
      (fun sd => CLONE_WARMUP_PHYS + amortizedSessionClonePhysCost sd)
      (fun sd => CLONE_WARMUP_SLOTS + amortizedSessionCloneSlotsCost64 sd)
      sretPtr recPtr dqRec prev curr physAvail slotsAvail =
      sessionRecordSerializeAmortizedExactSpec m sretPtr recPtr dqRec prev curr
        physAvail slotsAvail := by
    dsimp only [sessionRecordSerializeCostSpec, sessionRecordSerializeAmortizedExactSpec,
      amortizedSerializePhysCost, amortizedSerializeSlotsCost64]
    rw [optSessCost_amPhys, optSessCost_amSlots64]
  exact heq ▸ h

theorem session_record_serialize_amortized_budget_of_chain_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {chainStack : Nat}
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (physNeed slotsNeed stackNeed : Nat)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat)
    (hbnd : SessionRecordSerializeBounded prev curr)
    (hphys : amortizedSerializePhysCost prev curr ≤ physNeed)
    (hslots : amortizedSerializeSlotsCost64 prev curr ≤ slotsNeed)
    (hstack : sessionRecordSerializeStackNeed
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) chainStack ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hserCore : ctx ⊢ ProtocolSessionSerializeCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hext : ProtocolProstPrimitives onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
    (hchain : ∀ (pa5 sa5 : Nat) (sret src : BitVec 64) (ch : ProtoChainData) (pa sa : Nat),
      let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) ctx
        (protoChainCloneCostSpec (CodecCloneHeap64 γ pl pa5 sa5) m.Block m.Block
          amortizedProtoChainClonePhys amortizedProtoChainCloneSlots64
          sret src dqRec ch pa sa m.mallocStackNeed chainStack))
    (hcs_ge : 208 ≤ chainStack := by decide) :
    let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    AbiCallOk onExit (pl.symAddr sessionRecordSerializeSym) ctx
      (sessionRecordSerializeBudgetSpec m sessEnc physNeed slotsNeed stackNeed
        sretPtr recPtr dqRec prev curr physAvail slotsAvail) := by
  intro m
  rw [sessionRecordSerializeSym, hpl.sym_34]
  exact session_record_serialize_budget_of_cost_ok hbnd
    (by dsimp only [amortizedSerializePhysCost] at hphys; rwa [optSessCost_amPhys])
    (by dsimp only [amortizedSerializeSlotsCost64] at hslots; rwa [optSessCost_amSlots64]) hstack
    (session_record_serialize_exact_gen_atom_ok m
      (fun sd => CLONE_WARMUP_PHYS + amortizedSessionClonePhysCost sd)
      (fun sd => CLONE_WARMUP_SLOTS + amortizedSessionCloneSlotsCost64 sd)
      sretPtr recPtr dqRec prev curr physAvail slotsAvail hpl halloc hcodecs hsess hserCore hrt hm hext
      (fun sret src sd pa sa => amortized_session_structure_clone_of_chain_ok hplM muslDeps auxvPtr
        pairs randPtr rand16 secureByte γ m.Block sret src dqRec sd pa sa hpl hserCore hrt hm
        hchain hcs_ge)
      hcs_ge)

theorem session_record_serialize_amortized_budget_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (physNeed slotsNeed stackNeed : Nat)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat)
    (hbnd : SessionRecordSerializeBounded prev curr)
    (hphys : amortizedSerializePhysCost prev curr ≤ physNeed)
    (hslots : amortizedSerializeSlotsCost64 prev curr ≤ slotsNeed)
    (hstack : sessionRecordSerializeStackNeed
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hser : ctx ⊢ ProtocolSessionSerializeCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hext : ProtocolProstPrimitives onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ)) :
    let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    AbiCallOk onExit (pl.symAddr sessionRecordSerializeSym) ctx
      (sessionRecordSerializeBudgetSpec m sessEnc physNeed slotsNeed stackNeed
        sretPtr recPtr dqRec prev curr physAvail slotsAvail) :=
  session_record_serialize_amortized_budget_of_chain_sym_ok (chainStack := 208) hplM muslDeps
    auxvPtr pairs randPtr rand16 secureByte γ physNeed slotsNeed stackNeed sretPtr recPtr dqRec
    prev curr physAvail slotsAvail hbnd hphys hslots hstack hpl halloc hcodecs hsess
    (Entails.trans hser protocolSessionSerializeCtx_to_core) hrt hm hext
    (fun pa5 sa5 sret src ch pa sa => amortized_proto_chain_clone_cloneHeap_ok hplM muslDeps auxvPtr
      pairs randPtr rand16 secureByte γ pa5 sa5 _ sret src dqRec ch pa sa hpl hser hrt hm)

/-! ## 1. Pooled Codec Budget Constants (`109 MiB` / `12,960` VMA Slots) & Size Guard -/

/-- Pooled per-call physical-memory budget (`109 MiB` = `114,294,784` B). -/
@[expose] def CODEC_POOL_PHYS : Nat := 114294784

/-- Pooled per-call VMA-slot budget (`12,960` slots). -/
@[expose] def CODEC_POOL_SLOTS : Nat := 12960

/-- Boundedness guard for pooled `SessionRecord::serialize` (`[SHARD3-SYNC-7-ACK]`). -/
@[expose] def PoolSerializeBounded (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) : Prop :=
  SessionRecordSerializeBounded prev curr ∧
  prev.length ≤ 64 ∧
  (∀ v ∈ prev, v.length ≤ FILE_CAP) ∧
  (encodeRecordStructure prev curr).length ≤ 2 * FILE_CAP ∧
  (∀ sd, curr = some sd → amortizedSessionClonePhysCost sd ≤ 33554432)

/-! ## 2. Arithmetic Cost-vs-Slot & `[SHARD3-SYNC-7-ACK]` `128 MiB` Bounds -/

private theorem pageAlignUp_bounds (n : Nat) :
    n ≤ Arm64.Process.pageAlignUp n ∧ Arm64.Process.pageAlignUp n ≤ n + 4095 := by
  rw [proc_pageAlignUp_eq]
  omega

private theorem mallocPhysCost_le_req_add_1081344 (req : Nat) :
    mallocPhysCost req ≤ req + 1081344 := by
  unfold mallocPhysCost MMAP_THRESHOLD
  by_cases hlt : req < 131052
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    have hp := (pageAlignUp_bounds (req + 20)).2
    omega

private theorem mallocSlotsCost_le_32 (req : Nat) : mallocSlotsCost req ≤ 32 := by
  unfold mallocSlotsCost; split <;> omega

private theorem mallocSlotsCost_4096_le_phys {req : Nat} (h1 : 1 ≤ req) :
    4096 * mallocSlotsCost req ≤ mallocPhysCost req := by
  unfold mallocSlotsCost mallocPhysCost MMAP_THRESHOLD
  by_cases hlt : req < 131052
  · simp only [hlt, ↓reduceIte, Nat.min_def]; split <;> omega
  · simp only [hlt, ↓reduceIte]
    have hp := (pageAlignUp_bounds (req + 20)).1
    omega

private theorem vecU8CloneSlots_4096_le_phys (bs : List (BitVec 8)) :
    4096 * vecU8CloneSlotsCost bs ≤ vecU8ClonePhysCost bs := by
  unfold vecU8CloneSlotsCost vecU8ClonePhysCost
  by_cases h0 : bs.length = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    exact mallocSlotsCost_4096_le_phys (by omega)

private theorem optCkCloneSlots_4096_le_phys :
    ∀ opt, 4096 * optChainKeyCloneSlotsCost opt ≤ optChainKeyClonePhysCost opt
  | none => Nat.le_refl 0
  | some ck => vecU8CloneSlots_4096_le_phys ck.key

private theorem optPpkCloneSlots_4096_le_phys :
    ∀ opt, 4096 * optPendingPreKeyCloneSlotsCost opt ≤ optPendingPreKeyClonePhysCost opt
  | none => Nat.le_refl 0
  | some ppk => vecU8CloneSlots_4096_le_phys ppk.baseKey

private theorem optPkbCloneSlots_4096_le_phys :
    ∀ opt, 4096 * optPendingKyberCloneSlotsCost opt ≤ optPendingKyberClonePhysCost opt
  | none => Nat.le_refl 0
  | some pkb => vecU8CloneSlots_4096_le_phys pkb.ciphertext

private theorem amortizedVecSlots64_64_le_phys (bs : List (BitVec 8)) :
    64 * amortizedVecCloneSlots64 bs ≤ amortizedVecClonePhys bs := by
  unfold amortizedVecCloneSlots64 amortizedAllocSlots64 amortizedVecClonePhys
  by_cases h0 : bs.length = 0
  · simp [h0]
  · by_cases h64 : bs.length ≤ 64
    · simp [h0, h64]
    · simp only [h0, h64, ↓reduceIte]
      have hm := mallocSlotsCost_4096_le_phys (req := bs.length) (by omega)
      omega

private theorem amortizedMkSlots64_64_le_phys (mk : ProtoMessageKeyData) :
    64 * amortizedMkCloneSlots64 mk ≤ amortizedMkClonePhys mk := by
  have h1 := amortizedVecSlots64_64_le_phys mk.cipherKey
  have h2 := amortizedVecSlots64_64_le_phys mk.macKey
  have h3 := amortizedVecSlots64_64_le_phys mk.iv
  have h4 := amortizedVecSlots64_64_le_phys mk.seed
  unfold amortizedMkCloneSlots64 amortizedMkClonePhys; omega

private theorem amortizedMkSliceSlots64_64_le_phys :
    ∀ mks : List ProtoMessageKeyData,
      64 * amortizedMkSliceCloneSlots64 mks ≤ amortizedMkSliceClonePhys mks
  | [] => Nat.le_refl 0
  | mk :: mks => by
    have h1 := amortizedMkSlots64_64_le_phys mk
    have h2 := amortizedMkSliceSlots64_64_le_phys mks
    unfold amortizedMkSliceCloneSlots64 amortizedMkSliceClonePhys; omega

private theorem amortizedVecMkSlots64_64_le_phys (mks : List ProtoMessageKeyData) :
    64 * amortizedVecMkCloneSlots64 mks ≤ amortizedVecMkClonePhys mks := by
  unfold amortizedVecMkCloneSlots64 amortizedVecMkClonePhys
  by_cases h0 : mks.length = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hm := mallocSlotsCost_4096_le_phys (req := 104 * mks.length) (by omega)
    have hs := amortizedMkSliceSlots64_64_le_phys mks
    omega

private theorem amortizedChainSlots64_64_le_phys (ch : ProtoChainData) :
    64 * amortizedProtoChainCloneSlots64 ch ≤ amortizedProtoChainClonePhys ch := by
  have h1 := vecU8CloneSlots_4096_le_phys ch.senderRatchetKey
  have h2 := vecU8CloneSlots_4096_le_phys ch.senderRatchetKeyPrivate
  have h3 := optCkCloneSlots_4096_le_phys ch.chainKey
  have h4 := amortizedVecMkSlots64_64_le_phys ch.messageKeys
  unfold amortizedProtoChainCloneSlots64 amortizedProtoChainClonePhys; omega

private theorem amortizedOptChainSlots64_64_le_phys :
    ∀ opt : Option ProtoChainData,
      64 * amortizedOptChainCloneSlots64 opt ≤ amortizedOptChainClonePhys opt
  | none => Nat.le_refl 0
  | some ch => amortizedChainSlots64_64_le_phys ch

private theorem amortizedChainSliceSlots64_64_le_phys :
    ∀ chs : List ProtoChainData,
      64 * amortizedChainSliceCloneSlots64 chs ≤ amortizedChainSliceClonePhys chs
  | [] => Nat.le_refl 0
  | ch :: chs => by
    have h1 := amortizedChainSlots64_64_le_phys ch
    have h2 := amortizedChainSliceSlots64_64_le_phys chs
    unfold amortizedChainSliceCloneSlots64 amortizedChainSliceClonePhys; omega

private theorem amortizedVecChainSlots64_64_le_phys (chs : List ProtoChainData) :
    64 * amortizedVecChainCloneSlots64 chs ≤ amortizedVecChainClonePhys chs := by
  unfold amortizedVecChainCloneSlots64 amortizedVecChainClonePhys
  by_cases h0 : chs.length = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hm := mallocSlotsCost_4096_le_phys (req := 104 * chs.length) (by omega)
    have hs := amortizedChainSliceSlots64_64_le_phys chs
    omega

theorem amortizedSessionCloneSlotsCost64_le_of_phys (sd : ProtoSessionData) :
    amortizedSessionCloneSlotsCost64 sd ≤ amortizedSessionClonePhysCost sd / 4096 + 1 := by
  have hL := vecU8CloneSlots_4096_le_phys sd.localIdentityPublic
  have hR := vecU8CloneSlots_4096_le_phys sd.remoteIdentityPublic
  have hRt := vecU8CloneSlots_4096_le_phys sd.rootKey
  have hSc := amortizedOptChainSlots64_64_le_phys sd.senderChain
  have hRc := amortizedVecChainSlots64_64_le_phys sd.receiverChains
  have hPk := optPpkCloneSlots_4096_le_phys sd.pendingPreKey
  have hKb := optPkbCloneSlots_4096_le_phys sd.pendingKyberPreKey
  have hAl := vecU8CloneSlots_4096_le_phys sd.aliceBaseKey
  have hPq := vecU8CloneSlots_4096_le_phys sd.pqRatchetState
  unfold amortizedSessionCloneSlotsCost64 amortizedSessionClonePhysCost
  omega

private theorem vecSliceClonePhys_le_prevBodySum :
    ∀ prev : List (List (BitVec 8)),
      vecSliceClonePhysCost prev ≤ prevBodySum prev + 1081344 * prev.length
  | [] => Nat.le_refl 0
  | v :: vs => by
    have ih := vecSliceClonePhys_le_prevBodySum vs
    have hv := mallocPhysCost_le_req_add_1081344 v.length
    unfold vecSliceClonePhysCost prevBodySum
    simp only [List.length_cons]
    split <;> omega

private theorem vecSliceCloneSlots_le :
    ∀ prev : List (List (BitVec 8)), vecSliceCloneSlotsCost prev ≤ 32 * prev.length
  | [] => Nat.le_refl 0
  | v :: vs => by
    have ih := vecSliceCloneSlots_le vs
    have hv := mallocSlotsCost_le_32 v.length
    unfold vecSliceCloneSlotsCost
    simp only [List.length_cons]
    split <;> omega

theorem amortizedSerialize_pool_bounds {prev : List (List (BitVec 8))}
    {curr : Option ProtoSessionData} (hbnd : PoolSerializeBounded prev curr) :
    amortizedSerializePhysCost prev curr ≤ CODEC_POOL_PHYS ∧
    amortizedSerializeSlotsCost64 prev curr ≤ CODEC_POOL_SLOTS := by
  obtain ⟨_, hprev64, _, hencCap, hcurrCap⟩ := hbnd
  have hencEq := encodeRecordStructure_length prev curr
  have hpSum : prevBodySum prev ≤ 2 * FILE_CAP := by omega
  have hprevSliceP := vecSliceClonePhys_le_prevBodySum prev
  have hprevSliceS := vecSliceCloneSlots_le prev
  have hprevP : vecVecU8ClonePhysCost prev ≤ 73605120 := by
    unfold vecVecU8ClonePhysCost
    by_cases h0 : prev.length = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have h24lt : 24 * prev.length < MMAP_THRESHOLD := by unfold MMAP_THRESHOLD; omega
      have h24p : mallocPhysCost (24 * prev.length) ≤ 204800 := by
        unfold mallocPhysCost; simp only [h24lt, ↓reduceIte, Nat.min_def]; split <;> omega
      unfold FILE_CAP at hpSum; omega
  have hprevS : vecVecU8CloneSlotsCost prev ≤ 2080 := by
    unfold vecVecU8CloneSlotsCost
    by_cases h0 : prev.length = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hs24 := mallocSlotsCost_le_32 (24 * prev.length)
      omega
  have houtP : outVecPhysCost (encodeRecordStructure prev curr).length ≤ 5275648 := by
    unfold outVecPhysCost
    by_cases h0 : (encodeRecordStructure prev curr).length = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hm := mallocPhysCost_le_req_add_1081344 (encodeRecordStructure prev curr).length
      unfold FILE_CAP at hencCap; omega
  have houtS : outVecSlotsCost (encodeRecordStructure prev curr).length ≤ 32 := by
    unfold outVecSlotsCost; split
    · omega
    · exact mallocSlotsCost_le_32 _
  have hcurrBounds : optAmortizedSessionClonePhys curr ≤ 34865152 ∧
      optAmortizedSessionCloneSlots64 curr ≤ 8305 := by
    cases curr with
    | none => simp [optAmortizedSessionClonePhys, optAmortizedSessionCloneSlots64]
    | some sd =>
      have hcp := hcurrCap sd rfl
      have hcs := amortizedSessionCloneSlotsCost64_le_of_phys sd
      dsimp only [optAmortizedSessionClonePhys, optAmortizedSessionCloneSlots64,
        CLONE_WARMUP_PHYS, CLONE_WARMUP_SLOTS]
      exact ⟨by omega, by omega⟩
  unfold amortizedSerializePhysCost amortizedSerializeSlotsCost64 CODEC_POOL_PHYS CODEC_POOL_SLOTS
  exact ⟨by omega, by omega⟩

/-! ## 3. Pooled `sessionRecordSerializeSpec` (`rfl`-Identical to `Cli.StoresSpecs`) & Theorem -/

/-- `SessionRecord::serialize(sretPtr @ x8 : 48 B, recPtr @ x0)`
(`100%` `rfl`-identical to `Cli.StoresSpecs.sessionRecordSerializeSpec`). -/
@[expose] def sessionRecordSerializePoolSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (enc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8)))
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail codecPhys codecSlots : Nat) : AbiSpec where
  stackNeed := 32768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = recPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      codecPhys ≤ physAvail ∧ codecSlots ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗ SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - codecPhys ≤ pa ∧ slotsAvail - codecSlots ≤ sa⌝ ∗
      ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (enc prev curr) ∗
      SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
      m.Heap pa sa

#derive_abi_frames sessionRecordSerializePoolSpec

theorem session_record_serialize_pool_of_chain_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {chainStack : Nat}
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail codecPhys codecSlots : Nat)
    (hbnd : PoolSerializeBounded prev curr)
    (hcp : CODEC_POOL_PHYS ≤ codecPhys) (hcs : CODEC_POOL_SLOTS ≤ codecSlots)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hserCore : ctx ⊢ ProtocolSessionSerializeCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hext : ProtocolProstPrimitives onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
    (hchain : ∀ (pa5 sa5 : Nat) (sret src : BitVec 64) (ch : ProtoChainData) (pa sa : Nat),
      let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) ctx
        (protoChainCloneCostSpec (CodecCloneHeap64 γ pl pa5 sa5) m.Block m.Block
          amortizedProtoChainClonePhys amortizedProtoChainCloneSlots64
          sret src dqRec ch pa sa m.mallocStackNeed chainStack))
    (hcs_ge : 208 ≤ chainStack := by decide)
    (hcs_le : 1248 + chainStack ≤ 32768 := by decide) :
    let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    AbiCallOk onExit (pl.symAddr sessionRecordSerializeSym) ctx
      (sessionRecordSerializePoolSpec m sessEnc sretPtr recPtr dqRec prev curr
        physAvail slotsAvail codecPhys codecSlots) := by
  intro m
  obtain ⟨hp_le, hs_le⟩ := amortizedSerialize_pool_bounds hbnd
  have hst := sessionRecordSerializeStackNeed_le_max m 32768 (chainStack := chainStack) hcs_le
  exact session_record_serialize_amortized_budget_of_chain_sym_ok hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ codecPhys codecSlots
    (32768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)))
    sretPtr recPtr dqRec prev curr physAvail slotsAvail
    hbnd.1 (Nat.le_trans hp_le hcp) (Nat.le_trans hs_le hcs) hst
    hpl halloc hcodecs hsess hserCore hrt hm hext hchain hcs_ge

theorem session_record_serialize_pool_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail codecPhys codecSlots : Nat)
    (hbnd : PoolSerializeBounded prev curr)
    (hcp : CODEC_POOL_PHYS ≤ codecPhys) (hcs : CODEC_POOL_SLOTS ≤ codecSlots)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hser : ctx ⊢ ProtocolSessionSerializeCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hext : ProtocolProstPrimitives onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ)) :
    let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    AbiCallOk onExit (pl.symAddr sessionRecordSerializeSym) ctx
      (sessionRecordSerializePoolSpec m sessEnc sretPtr recPtr dqRec prev curr
        physAvail slotsAvail codecPhys codecSlots) := by
  intro m
  obtain ⟨hp_le, hs_le⟩ := amortizedSerialize_pool_bounds hbnd
  have hst := sessionRecordSerializeStackNeed_le_max m 32768 (chainStack := 208) (by decide)
  exact session_record_serialize_amortized_budget_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ codecPhys codecSlots
    (32768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)))
    sretPtr recPtr dqRec prev curr physAvail slotsAvail
    hbnd.1 (Nat.le_trans hp_le hcp) (Nat.le_trans hs_le hcs) hst
    hpl halloc hcodecs hsess hser hrt hm hext

end LibsignalBinary.Proofs.Protocol.PoolAlloc3
