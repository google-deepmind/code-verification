/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd
import LibsignalBinary.Specifications.RecordCodecs.Proto
import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Common.PoolPotentialCore
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.PoolAlloc1
import LibsignalBinary.Proofs.Protocol.PoolAlloc2a
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet1a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b1
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b2
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5d
import LibsignalBinary.Proofs.Protocol.PoolAlloc5d1
import LibsignalBinary.Proofs.Protocol.PoolAlloc5d2
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.CodecsProst1
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a
import LibsignalBinary.Proofs.Protocol.SessionClone0
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoV5Core03Decomp
import GeneratedLean.VDec.ProtoV5Core05Decomp
import GeneratedLean.VDec.ProtoV5Keygen01Decomp

/-!
# `IdentityKeyPair::serialize` Pooled Proof (`Protocol.KeygenIdentitySer`, ProofLib V5)

Proves `identity_key_pair_serialize_deser_of_codecsCore_atom_ok`,
`identity_key_pair_serialize_deser_atom_ok`, `identity_key_pair_serialize_deser_of_codecsCore_sym_ok`,
and `identity_key_pair_serialize_deser_sym_ok` for `IdentityKeyPair::serialize` (`256` insns)
returning `Box<[u8]>` in `(x0, x1)` over full-range `.gib2` `DeserHeap0` via ProofLib V5
(`GeneratedLean.VDec.ProtoV5Keygen01Decomp`, Tier-0 `MidProg`):
1. Establishes a tight slotted `DeserHeap0` allocator lemma for `req = 69` (`sc ∈ {4, 5}`,
   `dP ≤ 119`, `dS ≤ 371 ≤ 375`) so all `5` heap allocations (`33, 33, 32, 32, 69` B) fit within
   `(ID_KP_SER_POOL_PHYS, ID_KP_SER_POOL_SLOTS6400) = (2048, 2048)` (`1920 ≤ 2048`, `1875 ≤ 2048`),
   lifted to `__rust_alloc` via `PoolPotentialCore.rust_alloc_of_malloc_open_ok`.
2. Proves the pooled `PublicKey::serialize` and `PrivateKey::serialize` helper contracts directly
   in V5 from `ProtoV5Core03Decomp` and `ProtoV5Core05Decomp`.
3. Steps `protoKeygen01_l2` with `prog_steps` / `prog_ext_call!` against those helpers,
   `CodecsProst1`, `PoolAlloc5c1a`, `SessionClone0.memcpy_in_rt`, and zero-loss `__rust_dealloc`,
   freeing all four temporary buffers and reclaiming the 32B stack alloca via `prog_reclaim`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.KeygenIdentitySer

open Arm64 (USER_VA_LIMIT leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac GName Entails AbiSpec AbiCallOk CodeAtomLoaded
  emp ptsTo ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add ptsToUninit_zero
  sepExists_intro sepConj_mono pure_sepConj_intro_left bupd_intro)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (SymId Val)
open ProofLib.Arm64.V4 (Arm64EnvCtx FrameChunksAbLayout)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked mkV4SretSpec
  arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr
  arm64ExtSound_withCallFam_abiCallOk_gpr arm64ExtSound_withCallFam_sret
  arm64ProgLinked_empty abiCallOk_of_wpProgCall_gpr abiCallOk_of_wpProgCall_sret_first)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt memcpyUninitSpec)
open VerifiedLibraries.Mallocng (MallocngIface MallocngPlacement MallocngDepsIfaceAt MallocngBlock
  Gib2IfacePred SlottedSizeClassChoice SlottedOpenStepAt maxMallocReqAt maxMallocReqAt_gib2
  mkMallocngIfaceGib2 freeBlockBudgetSpec mallocOpenPoolStepSpecAt malloc_open_pool_step_sym_ok_at
  inv_groupId_nodup mallocngStateInv_group_props)
open VerifiedLibraries.Mallocng.Pure (MallocngState GroupDesc MallocngStateInv MMAP_THRESHOLD
  mallocPhysCost mallocSlotsCost ctz32Pure heapPhysUsed mappedGroupCount heapSlotsUsed
  commitUserAllocState)
open VerifiedLibraries.RustStd (rustAllocSym rustDeallocSym rustNoAllocShimSym rustNoAllocShimSpec)
open CryptoGames.LibsignalSession (PublicKey IdentityKey PrivateKey djbType)
open CryptoVerification.RecordCodecs (IdentityKeyPairStructure encodeProto3BytesField)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open LibsignalBinary.Generated.Protocol (
  rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom
  rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Common.PoolPotentialCore (rust_alloc_of_malloc_open_ok)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCarvedCtx ProtocolCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own PublicKeyAt IdentityKeyAt PrivateKeyAt IdentityKeyPairAt)
open LibsignalBinary.Proofs.Protocol.CoreCurve (BoxSliceRegsOwn publicKeySerializeSym privateKeySerializeSym)
open LibsignalBinary.Proofs.Protocol.PoolAlloc1 (freeMetaSupply gib2IfacePred_slotted)
open LibsignalBinary.Proofs.Protocol.PoolAlloc2a (zeroMaskNoFree_of_inv filter_map_set_eq_cond)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet1a (isNewRootAt newRootPhysAt)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (DESER_WARMUP_PHYS DESER_WARMUP_SLOTS64 poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400 sumBelow_congr
  newRootCountAt newMedPhysSum newOtherPhysSum newMedCountSum newOtherCountSum leafPaid_bounds_fin
  capsPaidPhys capsPaidS6400 DeserPoolPredCore DeserPoolPred deserPoolPredCore_pe_se_floor)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b1 (SlotChildSound mem_eq_of_gid inv_to_slotChildSound slotChildSound_pullback_commit)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b2 (oldParentClosed_of_newSlotNewChild)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserPoolHeap DeserHeap0 mkDeserPoolIface deserHeap0_mono
  deserPoolHeap_absorb mkDeserPoolIface_ctx mkDeserPoolIface_heap mkDeserPoolIface_block
  mkDeserPoolIface_freeStackNeed)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (mallocCost_le_floor_add_pool rdlAllocDeserReqSpec rust_alloc_deserHeap0_sym_ok)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (DeserPoolBPred deserPoolPred_pe_se_floor)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d1 (allocSlotStepTrace_deser_step)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d2 (BumpDelta commitUserAlloc_deser_bump)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (prostEncodeVarintVecAtom VecU8CapOwn prostEncodeVarintCapSpec)
open LibsignalBinary.Proofs.Protocol.CodecsProst1 (prost_encode_varint_cap_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (encodeBytesField_eq_spqr vecU8CapOwn_open_copy)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (memcpy_in_rt)
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (
  identityKeyPairSerializeSym identityKeyPairSerializeAtom ProtocolKeygenPlacement ProtocolKeygenLoadedCtx
  ID_KP_SER_POOL_PHYS ID_KP_SER_POOL_SLOTS6400 publicKeySerializeDeserSpec privateKeySerializeDeserSpec
  identityKeyPairSerializeDeserSpec)
open GeneratedLean.VDec.ProtoV5Core03Decomp (protoCore03_ccTable protoCore03_hints protoCore03_l2 protoCore03_lowerSoundWith)
open GeneratedLean.VDec.ProtoV5Core05Decomp (protoCore05_cc protoCore05_ccTable protoCore05_hints protoCore05_l2 protoCore05_lowerSoundWith)
open GeneratedLean.VDec.ProtoV5Keygen01Decomp (protoKeygen01_ccTable protoKeygen01_hints protoKeygen01_l2 protoKeygen01_lowerSoundWith)

/-! ## 1. Tight `req = 69` Slotted `DeserHeap0` Allocator (`(384, 375)`) & Zero-Loss Dealloc -/

private theorem bump_le_384_375_of_69 {sc dP dS : Nat}
    (hch : SlottedSizeClassChoice 69 sc) (hb : BumpDelta sc dP dS) :
    dP ≤ 384 ∧ dS ≤ 375 := by
  have hsc5 : sc ≤ 5 := by
    have h4 : VerifiedLibraries.Mallocng.Pure.sizeToClass 69 = 4 := by decide
    rcases hch with rfl | ⟨_, _, _, rfl⟩ <;> omega
  rcases hb with ⟨rfl, rfl⟩ | ⟨h7, _, _⟩ | ⟨h19, _, _⟩ | ⟨h15, _, _⟩ |
    ⟨t, ht7, hsc20, _, _, hk_pos, rfl, rfl⟩
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · omega
  · omega
  · omega
  · obtain ⟨_, _, _, _, hb5, _, _⟩ := leafPaid_bounds_fin ⟨sc, hsc20⟩ ⟨t, ht7⟩ hk_pos
    obtain ⟨hp, hs⟩ := hb5 hsc5
    dsimp only at hp hs
    exact ⟨by omega, by omega⟩

private theorem deserPoolPred_alloc_slotted_69 {gid0 ma0 m0 remPhys remSlots6400 : Nat}
    {st st'' : MallocngState} {pe se physRem slotsRem : Nat}
    (hp_rem : 384 ≤ remPhys) (hs_rem : 375 ≤ remSlots6400)
    (hinv : MallocngStateInv st)
    (hP : DeserPoolPred gid0 ma0 m0 remPhys remSlots6400 st 0 pe 0 se)
    (hstep : SlottedOpenStepAt .gib2 false 69 pe se st st'' physRem slotsRem) :
    DeserPoolPred gid0 ma0 m0 (remPhys - 384) (remSlots6400 - 375)
      st'' 0 physRem 0 slotsRem := by
  have h1 : 1 ≤ 69 := by decide
  have hlt : 69 < MMAP_THRESHOLD := by decide
  have hstep' := hstep
  obtain ⟨hgid0, hma0, hm0, hmb0, hop0, hwf0,
    tagOf0, ru, cuL, cu15, cu19, m63Paid, htwf0, hcaps0, hmc0, hp0, hs0⟩ := hP.1
  obtain ⟨hinv'', _, _, _, sc, gPos, st', hgPos, off, hsc48, hch, hpostOk, hextra, _, _, hst''⟩ := hstep
  have hgid_le : st.nextGroupId ≤ st'.nextGroupId := hextra.2.2.2.2.1
  have hgrel := hextra.2.2.2.2.2.1
  obtain ⟨hphys_std, hslots_std, _, hphys_tr, hslots_tr, htr⟩ := hextra.2.2.2.2.2.2
  obtain ⟨_, hidx, hdr3, hsl_free, hg_sc, _⟩ := hpostOk.slot_free_props hsc48
  obtain ⟨_, him0, hnc0⟩ := inv_to_slotChildSound hinv hop0
  let g := st'.groups[gPos]'hgPos
  let g' : GroupDesc := { g with
    availMask := VerifiedLibraries.Mallocng.Pure.popLowestBit32 g.availMask
    slots := g.slots.set (ctz32Pure g.availMask) (.userAlloc st'.nextAllocId 69 off) }
  have hsnd'' : SlotChildSound st'' := by
    have hnd'' := inv_groupId_nodup hinv''
    have hgw'' := (mallocngStateInv_group_props hinv'').1
    refine ⟨hnd'', fun pg hpg k hk cgid r o heq => ?_,
      fun p1 hp1 p2 hp2 k1 hk1 k2 hk2 cgid r1 o1 r2 o2 e1 e2 => ?_⟩
    · have hsl := (hgw'' pg hpg).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k hk
      dsimp only at hsl; rw [heq] at hsl
      obtain ⟨cg, hcg, hid, hsc, hmp, _, _⟩ := hsl.2.2.2.2; exact ⟨cg, hcg, hid, hsc, hmp⟩
    · have s1 := (hgw'' p1 hp1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k1 hk1
      have s2 := (hgw'' p2 hp2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k2 hk2
      dsimp only at s1 s2; rw [e1] at s1; rw [e2] at s2
      obtain ⟨c1, hc1, id1, _, _, ps1, _⟩ := s1.2.2.2.2
      obtain ⟨c2, hc2, id2, _, _, ps2, _⟩ := s2.2.2.2.2
      have heq_c := mem_eq_of_gid hnd'' hc1 hc2 (id1.trans id2.symm)
      subst heq_c; rw [ps1] at ps2; injection ps2 with hpair; injection hpair with hp_eq hk_eq
      exact ⟨hp_eq, hk_eq⟩
  have hsnd_c : SlotChildSound (commitUserAllocState st' gPos g') := by
    dsimp only [g', g]; rwa [← hst'']
  have hsnd1 := slotChildSound_pullback_commit (g' := g') hgPos hidx
    (fun cgid r o heq => by rw [hsl_free] at heq; nomatch heq) rfl rfl rfl rfl hsnd_c
  have hnew_gid : ∀ g1 ∈ st'.groups,
      (∀ g0 ∈ st.groups, g1.groupId ≠ g0.groupId ∨ g1.mapPages ≠ g0.mapPages) →
      gid0 ≤ g1.groupId := fun g1 hg1 hnot => by
    rcases hgrel.1 g1 hg1 with ⟨g0, hg0, e1, _, _, e4, _⟩ | ⟨hge, _⟩
    · rcases hnot g0 hg0 with h1' | h4'
      · exact absurd e1 h1'
      · exact absurd e4 h4'
    · omega
  obtain ⟨hma1, hold1, hmb1, hwf1, hnc1, ⟨tagOf1, htwf1, hcaps1⟩, hmc1, hpb_eq, hmc_eq⟩ :=
    allocSlotStepTrace_deser_step gid0 ma0 m0 hsc48 htr (zeroMaskNoFree_of_inv hinv)
      hma0 hm0 hmb0 hwf0 hnc0 him0 htwf0 hcaps0 hmc0 hsnd1 hnew_gid
  obtain ⟨hwf'', hnc'', htwf'', ru', cuL', cu15', cu19', dP, dS, hcaps'', hmc'', hcP, hcS, hbd⟩ :=
    commitUserAlloc_deser_bump (off := off) (req := 69) hgPos hidx hsl_free hg_sc hsc48
      hwf1 hnc1 htwf1 hcaps1 hmc1
  rw [← hst''] at hwf'' hnc'' htwf'' hcaps'' hmc''
  obtain ⟨hdP_le, hdS_le⟩ := bump_le_384_375_of_69 hch hbd
  have hop'' : LibsignalBinary.Proofs.Protocol.PoolAlloc5b.OldParentClosed gid0 st'' :=
    oldParentClosed_of_newSlotNewChild hinv'' hnc''
  have hold'' : (st''.groups.filter (fun x => decide (x.groupId < gid0))).length ≤ m0 := by
    rw [hst'']; dsimp only [commitUserAllocState]
    have hs := congrArg List.length (filter_map_set_eq_cond st'.groups hgPos g'
      (fun x => decide (x.groupId < gid0)) (fun _ => ()) rfl (fun _ => rfl))
    simp only [List.length_map] at hs; rw [hs]; exact hold1
  have hrp : ∀ r, newRootPhysAt gid0 r st'' = newRootPhysAt gid0 r st' := fun r => by
    unfold newRootPhysAt; rw [hst'']; dsimp only [commitUserAllocState]
    exact congrArg List.sum (filter_map_set_eq_cond st'.groups hgPos g'
      (isNewRootAt gid0 r) GroupDesc.physBytes rfl (fun _ => rfl))
  have hrc : ∀ r, newRootCountAt gid0 r st'' = newRootCountAt gid0 r st' := fun r => by
    unfold newRootCountAt; rw [hst'']; dsimp only [commitUserAllocState]
    have hs := congrArg List.length (filter_map_set_eq_cond st'.groups hgPos g'
      (isNewRootAt gid0 r) (fun _ => ()) rfl (fun _ => rfl))
    simp only [List.length_map] at hs; exact hs
  have hmp'' : newMedPhysSum gid0 st'' = newMedPhysSum gid0 st' := by
    unfold newMedPhysSum; rw [hrp 15, hrp 19, hrp 23]
  have hop_sum'' : newOtherPhysSum gid0 st'' = newOtherPhysSum gid0 st' :=
    sumBelow_congr 48 fun r _ => by split <;> first | exact hrp r | rfl
  have hmcs'' : newMedCountSum gid0 st'' = newMedCountSum gid0 st' := by
    unfold newMedCountSum; rw [hrc 15, hrc 19, hrc 23]
  have hocs'' : newOtherCountSum gid0 st'' = newOtherCountSum gid0 st' :=
    sumBelow_congr 48 fun r _ => by split <;> first | exact hrc r | rfl
  have hmeta'' : st''.metaAreas = st'.metaAreas ∧ st''.groups.length = st'.groups.length ∧
      freeMetaSupply st'' = freeMetaSupply st' ∧ st''.nextGroupId = st'.nextGroupId := by
    rw [hst'']; dsimp only [commitUserAllocState]; exact ⟨rfl, List.length_set, rfl, rfl⟩
  unfold heapPhysUsed at hphys_tr; unfold heapSlotsUsed at hslots_tr
  have hp_fin : DESER_WARMUP_PHYS + (remPhys - 384) + capsPaidPhys ru' cuL' cu15' cu19' m63Paid ≤
      physRem + newMedPhysSum gid0 st'' + newOtherPhysSum gid0 st'' + 4096 * (st''.metaAreas.length - ma0) := by
    rw [hcP, hmp'', hop_sum'', hmeta''.1]
    generalize DESER_WARMUP_PHYS = W at hp0 ⊢; generalize capsPaidPhys ru cuL cu15 cu19 m63Paid = CP at hp0 ⊢
    generalize newMedPhysSum gid0 st = MP0 at hp0 hpb_eq; generalize newOtherPhysSum gid0 st = OP0 at hp0 hpb_eq
    generalize newMedPhysSum gid0 st' = MP1 at hpb_eq ⊢; generalize newOtherPhysSum gid0 st' = OP1 at hpb_eq ⊢
    generalize (st.groups.map GroupDesc.physBytes).sum = PB0 at hpb_eq hphys_tr
    generalize (st'.groups.map GroupDesc.physBytes).sum = PB1 at hpb_eq hphys_tr
    generalize st.metaAreas.length = MA0 at hma0 hp0 hphys_tr; generalize st'.metaAreas.length = MA1 at hma1 hphys_tr ⊢
    clear * - hp_rem hdP_le hma0 hma1 hp0 hpb_eq hphys_tr; omega
  have hs_fin : 100 * DESER_WARMUP_SLOTS64 + (remSlots6400 - 375) + capsPaidS6400 ru' cuL' cu15' cu19' m63Paid ≤
      6400 * slotsRem + 12800 * newMedCountSum gid0 st'' + 12800 * newOtherCountSum gid0 st'' +
        12800 * (st''.metaAreas.length - ma0) := by
    rw [hcS, hmcs'', hocs'', hmeta''.1]
    generalize DESER_WARMUP_SLOTS64 = WS at hs0 ⊢; generalize capsPaidS6400 ru cuL cu15 cu19 m63Paid = CS at hs0 ⊢
    generalize newMedCountSum gid0 st = MC0 at hs0 hmc_eq; generalize newOtherCountSum gid0 st = OC0 at hs0 hmc_eq
    generalize newMedCountSum gid0 st' = MC1 at hmc_eq ⊢; generalize newOtherCountSum gid0 st' = OC1 at hmc_eq ⊢
    generalize mappedGroupCount st = MG0 at hmc_eq hslots_tr; generalize mappedGroupCount st' = MG1 at hmc_eq hslots_tr
    generalize st.metaAreas.length = MA0 at hma0 hs0 hslots_tr; generalize st'.metaAreas.length = MA1 at hma1 hslots_tr ⊢
    clear * - hs_rem hdS_le hma0 hma1 hs0 hmc_eq hslots_tr; omega
  have hcore : DeserPoolPredCore gid0 ma0 m0 (remPhys - 384) (remSlots6400 - 375)
      st'' 0 physRem 0 slotsRem :=
    ⟨by omega, by rw [hmeta''.1]; exact hma1, hold'',
      by rw [hmeta''.1, hmeta''.2.1, hmeta''.2.2.1]; exact hmb1,
      hop'', hwf'', tagOf1, ru', cuL', cu15', cu19', m63Paid, htwf'', hcaps'', hmc'', hp_fin, hs_fin⟩
  have hpe := (deserPoolPredCore_pe_se_floor hP.1).1
  have hmc_cost : mallocPhysCost 69 ≤ 1081344 := by decide
  have hgib : Gib2IfacePred st (mallocPhysCost 69) (pe - mallocPhysCost 69) 0 se := by
    have := hP.2; unfold Gib2IfacePred at *; omega
  have hgib' := gib2IfacePred_slotted h1 hlt (Nat.le_refl _) hgib
    (by simpa [show mallocPhysCost 69 + (pe - mallocPhysCost 69) = pe by omega] using hstep')
  exact ⟨hcore, by simpa [Gib2IfacePred] using hgib'⟩

private theorem malloc_deserHeap0_69_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hp_rem : 384 ≤ remPhys) (hs_rem : 375 ≤ remSlots6400) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocOpenPoolStepSpecAt .gib2 (· = 69)
        (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
        (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - 384) (remSlots6400 - 375))
        (MallocngBlock γ) 4880) := by
  let P0 := DeserPoolBPred gid0 ma0 m0 0 0 (paFloor + remPhys) (6400 * saFloor + remSlots6400)
  let Q0 := DeserPoolBPred gid0 ma0 m0 0 0
    (paFloor + (remPhys - 384)) (6400 * saFloor + (remSlots6400 - 375))
  refine malloc_open_pool_step_sym_ok_at (vg := .gib2) (P := P0) (Q := Q0)
    (reqCond := (· = 69)) (γ := γ) hplM
    (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps) hm ?_ ?_ ?_
    (hmeta_guard := fun _ _ _ _ _ _ _ _ _ _ => trivial)
    (hva_guard := by intros; trivial)
  · intro st pe se r hr1 _ hreq_eq _ hP
    subst hreq_eq
    obtain ⟨hpe, hse⟩ := deserPoolPred_pe_se_floor hP
    obtain ⟨hmp, hms⟩ := mallocCost_le_floor_add_pool hr1
    have h69p : poolAllocPhys 69 = 384 := by decide
    exact ⟨by omega, by omega⟩
  · intro st st'' pe se r physRem slotsRem _ _ hreq_eq hinv _ hP hstep
    subst hreq_eq
    have h1 := deserPoolPred_alloc_slotted_69
      (show 384 ≤ paFloor + remPhys by omega)
      (show 375 ≤ 6400 * saFloor + remSlots6400 by omega)
      hinv (by simpa [P0, DeserPoolBPred] using hP) hstep
    simpa [Q0, DeserPoolBPred,
      show paFloor + remPhys - 384 = paFloor + (remPhys - 384) by omega,
      show 6400 * saFloor + remSlots6400 - 375 = 6400 * saFloor + (remSlots6400 - 375) by omega] using h1
  · intro _ _ _ _ _ r _ _ hge _ hreq_eq
    subst hreq_eq; exfalso; unfold MMAP_THRESHOLD at hge; omega

private def rustAlloc69DeserSpec (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 4880
  pre := fun rb =>
    ⌜rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat ∧ rb.x0.toNat = 69⌝ ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun rb rb' =>
    let req := rb.x0.toNat; let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - 384) (remSlots6400 - 375)

private theorem rust_alloc_deserHeap0_69_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpa : 384 ≤ remPhys) (hsa : 375 ≤ remSlots6400) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rustAlloc69DeserSpec γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) :=
  rust_alloc_of_malloc_open_ok hplR hrt (reqCond := (· = 69))
    (hreq_max := fun r hr => by subst hr; rw [maxMallocReqAt_gib2]; omega)
    (heapIn := DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
    (heapOut := fun _ => DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - 384) (remSlots6400 - 375))
    (block := MallocngBlock γ) (sn := 4880) fun r hr => by
      subst hr
      refine AbiCallOk.conseq
        (spec := mallocOpenPoolStepSpecAt .gib2 (· = 69)
          (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
          (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - 384) (remSlots6400 - 375))
          (MallocngBlock γ) 4880)
        (Nat.le_refl _) (fun rb => by
          dsimp only [mallocOpenPoolStepSpecAt]
          exact AtomSep.pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ => pure_sepConj_intro_left ⟨h1, h2, h3.1⟩ Entails.rfl)
        (fun _ _ => Entails.rfl)
        (malloc_deserHeap0_69_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hm
          gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 hpa hsa)

private def rustDeallocDeserSpec (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 1680
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗
    ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

private theorem rust_dealloc_deserHeap0_of_iface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mPool : MallocngIface onExit pl) (γ : GName)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hmPool : ctx ⊢ mPool.Ctx)
    (ptr : BitVec 64) (req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hHeap : mPool.Heap = DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor 0 0 remPhys remSlots6400)
    (hBlock : mPool.Block = MallocngBlock γ)
    (hFreeStk : mPool.freeStackNeed = 1680) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (rustDeallocDeserSpec γ pl ptr req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hraw := rust_dealloc_block_in_runtime_ctx mPool ptr req 0 0 hplR hrt hmPool
  refine AbiCallOk.conseq (spec := freeBlockBudgetSpec mPool.Heap mPool.Block ptr req 0 0 mPool.freeStackNeed)
    (by rw [hFreeStk]; exact Nat.le_refl _)
    (fun _ => by dsimp only [freeBlockBudgetSpec, rustDeallocDeserSpec, DeserHeap0]; rw [hHeap, hBlock]; exact Entails.rfl)
    (fun _ _ => ?_) hraw
  dsimp only [freeBlockBudgetSpec, rustDeallocDeserSpec]
  rw [hHeap]
  exact deserPoolHeap_absorb γ pl (Nat.zero_le _) (Nat.zero_le _)

private theorem rust_dealloc_deserHeap0_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (ptr : BitVec 64) (req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (rustDeallocDeserSpec γ pl ptr req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) :=
  rust_dealloc_deserHeap0_of_iface
    (mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 ma0 m0 paFloor saFloor 0 0 remPhys remSlots6400)
    γ hplR hrt
    ((mkDeserPoolIface_ctx hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 ma0 m0 paFloor saFloor 0 0 remPhys remSlots6400).symm ▸ hm)
    ptr req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
    (mkDeserPoolIface_heap hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 ma0 m0 paFloor saFloor 0 0 remPhys remSlots6400)
    (mkDeserPoolIface_block hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 ma0 m0 paFloor saFloor 0 0 remPhys remSlots6400)
    (mkDeserPoolIface_freeStackNeed hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 ma0 m0 paFloor saFloor 0 0 remPhys remSlots6400)

/-! ## 2. Pure Helpers & V5 Pooled `PublicKey::serialize` / `PrivateKey::serialize` -/

private theorem idKpEncode_eq (ik : IdentityKey) (sk : PrivateKey) :
    IdentityKeyPairStructure.encode ⟨ik.publicKey.serialize, sk.bytes.toList⟩ =
      ([0x0a#8] ++ encodeVarint 33#64) ++ ik.publicKey.serialize ++
        [0x12#8] ++ encodeVarint 32#64 ++ sk.bytes.toList := by
  have hpk_len : ik.publicKey.serialize.length = 33 := by
    simp [PublicKey.serialize, ik.publicKey.bytes.toList_length]
  have hsk_len : sk.bytes.toList.length = 32 := sk.bytes.toList_length
  have hpk_ne : ik.publicKey.serialize ≠ [] := fun h => by simp [h] at hpk_len
  have hsk_ne : sk.bytes.toList ≠ [] := fun h => by simp [h] at hsk_len
  unfold IdentityKeyPairStructure.encode encodeProto3BytesField
  simp only [hpk_ne, hsk_ne, ↓reduceIte]
  rw [encodeBytesField_eq_spqr (tag := 1) (tagByte := 0x0a#8) (by decide),
      encodeBytesField_eq_spqr (tag := 2) (tagByte := 0x12#8) (by decide),
      hpk_len, hsk_len]
  simp only [List.append_assoc]

private theorem ptsTo_split_32 (addr : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)}
    (hlen : bs.length = 32) (_hbnd : addr.toNat + 32 ≤ 2 ^ 64) :
    ptsTo addr dq bs =
      (ptsTo addr dq (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (addr + 16#64) dq (leBytes128 (word128OfBytesLE bs 16))) := by
  have hlo : leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]; simp
  have hhi : leBytes128 (word128OfBytesLE bs 16) = bs.drop 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.take_of_length_le (by simp [hlen])]
  rw [hlo, hhi]
  have h := ptsTo_append (addr := addr) (dq := dq) (bs1 := bs.take 16) (bs2 := bs.drop 16)
    (by simp [hlen])
  rw [List.take_append_drop, List.length_take, hlen] at h
  exact h

private def idSerHeap (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor remP remS : Nat) : SepProp :=
  DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP remS

private def deserAllocV4Pre (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor : Nat) : Nat × Nat × Nat → List (BitVec 64) → SepProp
  | (req, remP, remS), [x0, x1] =>
      ⌜x0.toNat = req ∧ 1 ≤ req ∧ req ≤ 2 ^ 30 ∧ x1.toNat ≤ 16 ∧ x1.toNat ≤ req ∧
        poolAllocPhys req ≤ remP ∧ poolAllocSlots6400 req ≤ remS⌝ ∗
      idSerHeap γ pl gid0 ma0 m0 paFloor saFloor remP remS
  | _, _ => ⌜False⌝

private def deserAllocV4Post (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor : Nat) :
    Nat × Nat × Nat → List (BitVec 64) → List (BitVec 64) → SepProp
  | (req, remP, remS), _, [r0] =>
      ⌜r0 ≠ 0#64 ∧ r0.toNat % 16 = 0 ∧
        r0.toNat + req ≤ USER_VA_LIMIT ∧ r0.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToUninit r0 req ∗ MallocngBlock γ r0 req ∗
      idSerHeap γ pl gid0 ma0 m0 paFloor saFloor
        (remP - poolAllocPhys req) (remS - poolAllocSlots6400 req)
  | _, _, _ => ⌜False⌝

private theorem public_key_serialize_deser_sym_ok_priv
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx
      (publicKeySerializeDeserSpec γ pl pkPtr dqPk pk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [show pl.symAddr publicKeySerializeSym = _ from hplP.sym_25]
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hplP.no_veneers _))
  let symAddr : SymId → BitVec 64
    | 3 => pl.atomAddr rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom.id
    | s => match protoCore03_hints.callees.find? (·.sym == s) with
           | some d => pl.resolveTarget d.target d.addend | none => 0#64
  let stackOf : SymId → Nat | 3 => protoCore03_hints.frameSize + 4880 | _ => 4880
  let ext := ((Arm64EnvCtx.empty symAddr protoCore03_ccTable)
    |>.withCall 0 1 (mkV4GprSpec 1 0 0 (fun _ => emp) (fun _ _ => emp)))
    |>.withCall 1 2 (mkV4GprSpec 2 2 1
        (deserAllocV4Pre γ pl gid0 ma0 m0 paFloor saFloor (33, remPhys, remSlots6400))
        (deserAllocV4Post γ pl gid0 ma0 m0 paFloor saFloor (33, remPhys, remSlots6400)))
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    refine arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 2) (nRets := 1)
      (abiSpec := rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paFloor saFloor 33 remPhys remSlots6400)
      ?_ rfl (Nat.le_refl 4880) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (by simpa [symAddr, protoCore03_hints, rustAllocSym, Arm64EnvCtx.empty] using
            rust_alloc_deserHeap0_sym_ok (onExit := onExit) hplM muslDeps auxvPtr pairs randPtr
              rand16 secureByte γ hplR hrt hm gid0 ma0 m0 paFloor saFloor 33 remPhys remSlots6400)
    exact arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 0) (nRets := 0) (abiSpec := rustNoAllocShimSpec)
      (arm64ExtSound_empty _ _ _) rfl (by decide) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (by simpa [symAddr, protoCore03_hints, rustNoAllocShimSym, Arm64EnvCtx.empty] using
            rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplR hrt)
  let prog : MidProg := MidProg.add MidProg.empty 3
    { fn := protoCore03_l2, cc := 0, abPred := FrameChunksAbLayout protoCore03_hints.frameSize protoCore03_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv := by
    refine (arm64ProgLinked_empty hExt).add rfl ?_
    intro envCtx _ _ _ hCalls
    refine protoCore03_lowerSoundWith onExit pl ctx envCtx 4880 (fun _ => 4880) hcode hven (fun _ _ => Nat.le_refl _) ?_
    intro desc calleeCc sig spec hmem hCc' hSig' hCall
    simp only [protoCore03_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact ⟨rfl, by simpa [ext, symAddr, protoCore03_hints, Arm64EnvCtx.empty] using hCalls 0 1 calleeCc sig spec hCc' hSig' hCall⟩
    · exact ⟨rfl, by simpa [ext, symAddr, protoCore03_hints, Arm64EnvCtx.empty] using hCalls 1 2 calleeCc sig spec hCc' hSig' hCall⟩
    · exact ⟨rfl, by simpa [ext, symAddr, protoCore03_hints, Arm64EnvCtx.empty] using hCalls 2 3 calleeCc sig spec hCc' hSig' hCall⟩
  let preFn : List (BitVec 64) → SepProp
    | [x0] => ⌜x0 = pkPtr ∧ poolAllocPhys 33 ≤ remPhys ∧ poolAllocSlots6400 33 ≤ remSlots6400⌝ ∗
        PublicKeyAt pkPtr dqPk pk ∗ idSerHeap γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp
    | _, [r0, r1] => PublicKeyAt pkPtr dqPk pk ∗ BoxSliceRegsOwn (MallocngBlock γ) r0 r1 pk.serialize ∗
        idSerHeap γ pl gid0 ma0 m0 paFloor saFloor (remPhys - poolAllocPhys 33) (remSlots6400 - poolAllocSlots6400 33)
    | _, _ => ⌜False⌝
  refine abiCallOk_of_wpProgCall_gpr (sym := 3) (ccId := 0) (nArgs := 1) (nRets := 2) (tp := 0#64)
    hLinked rfl (Nat.le_refl _) preFn postFn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hlen
  match xs with
  | [x0] =>
      dsimp only [preFn, postFn, PublicKeyAt]; prog_inline; intro ab _
      ipm enter as [_, [pure hpre, [pure hpk32, hpk], hheap]]; ipm exit
      rcases hpre with ⟨hx0, hphys, hslots⟩; subst x0
      prog_steps_block; prog_ext_call! => _; prog_steps_block; prog_ext_call! => bufPtr
      ipm enter as [[pure hbuf, hbu, hblk, hheap], _, _, hpk]; ipm exit
      rcases hbuf with ⟨hbuf_ne, _, _, hbuf_bnd⟩
      have hpk_len : pk.bytes.toList.length = 32 := pk.bytes.toList_length
      have huninit33 : ptsToUninit bufPtr 33 =
          (ptsToUninit bufPtr 1 ∗ ptsToUninit (bufPtr + 1#64) 16 ∗ ptsToUninit (bufPtr + 17#64) 16) := by
        rw [ptsToUninit_add (addr := bufPtr) (m := 1) (n := 32) (by decide),
            ptsToUninit_add (addr := bufPtr + 1#64) (m := 16) (n := 16) (by decide)]; simp only [BitVec.add_assoc]; rfl
      rw [huninit33, ptsTo_split_32 pkPtr dqPk hpk_len hpk32]
      prog_steps_block; prog_branch_false; prog_steps_block
      dsimp only [Val.encodeLE, ProofLib.Arm64.V4.Bridges.matchGprList, BoxSliceRegsOwn]
      have hser_len : pk.serialize.length = 33 := by simp [PublicKey.serialize, hpk_len]
      have hjoin_ser :
          (ptsTo bufPtr .full [5#8] ∗ ptsTo (bufPtr + 1#64) .full (leBytes128 (word128OfBytesLE pk.bytes.toList 0)) ∗
           ptsTo (bufPtr + 17#64) .full (leBytes128 (word128OfBytesLE pk.bytes.toList 16))) =
          ptsTo bufPtr .full pk.serialize := by
        have h32 := ptsTo_split_32 (bufPtr + 1#64) .full hpk_len (by bv_omega)
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h32
        have hser : pk.serialize = [5#8] ++ pk.bytes.toList := by simp [PublicKey.serialize, djbType]
        rw [hser, ptsTo_append (by simp [hpk_len]), List.length_singleton, h32]
      simp only [hser_len, show ¬(33 = 0) by decide, ↓reduceIte]
      sep_apply hjoin_ser; ipm enter; ipm frame!; exact ⟨hbuf_ne, by omega⟩

private theorem private_key_serialize_deser_sym_ok_priv
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr skPtr : BitVec 64) (dqSk : Dfrac) (sk : PrivateKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr privateKeySerializeSym) ctx
      (privateKeySerializeDeserSpec γ pl sretPtr skPtr dqSk sk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [show pl.symAddr privateKeySerializeSym = _ from hplP.sym_37]
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hplP.no_veneers _))
  let symAddr : SymId → BitVec 64
    | 3 => pl.atomAddr rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom.id
    | s => match protoCore05_hints.callees.find? (·.sym == s) with
           | some d => pl.resolveTarget d.target d.addend | none => 0#64
  let stackOf : SymId → Nat | 3 => protoCore05_hints.frameSize + 4880 | _ => 4880
  let ext := ((Arm64EnvCtx.empty symAddr protoCore05_ccTable)
    |>.withCall 0 1 (mkV4GprSpec 1 0 0 (fun _ => emp) (fun _ _ => emp)))
    |>.withCall 1 2 (mkV4GprSpec 2 2 1
        (deserAllocV4Pre γ pl gid0 ma0 m0 paFloor saFloor (32, remPhys, remSlots6400))
        (deserAllocV4Post γ pl gid0 ma0 m0 paFloor saFloor (32, remPhys, remSlots6400)))
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    refine arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 2) (nRets := 1)
      (abiSpec := rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paFloor saFloor 32 remPhys remSlots6400)
      ?_ rfl (Nat.le_refl 4880) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (by simpa [symAddr, protoCore05_hints, rustAllocSym, Arm64EnvCtx.empty] using
            rust_alloc_deserHeap0_sym_ok (onExit := onExit) hplM muslDeps auxvPtr pairs randPtr
              rand16 secureByte γ hplR hrt hm gid0 ma0 m0 paFloor saFloor 32 remPhys remSlots6400)
    exact arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 0) (nRets := 0) (abiSpec := rustNoAllocShimSpec)
      (arm64ExtSound_empty _ _ _) rfl (by decide) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (by simpa [symAddr, protoCore05_hints, rustNoAllocShimSym, Arm64EnvCtx.empty] using
            rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplR hrt)
  let prog : MidProg := MidProg.add MidProg.empty 3
    { fn := protoCore05_l2, cc := 0, abPred := FrameChunksAbLayout protoCore05_hints.frameSize protoCore05_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv := by
    refine (arm64ProgLinked_empty hExt).add rfl ?_
    intro envCtx _ _ _ hCalls
    refine protoCore05_lowerSoundWith onExit pl ctx envCtx 4880 (fun _ => 4880) hcode hven (fun _ _ => Nat.le_refl _) ?_
    intro desc calleeCc sig spec hmem hCc' hSig' hCall
    simp only [protoCore05_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact ⟨rfl, by simpa [ext, symAddr, protoCore05_hints, Arm64EnvCtx.empty] using hCalls 0 1 calleeCc sig spec hCc' hSig' hCall⟩
    · exact ⟨rfl, by simpa [ext, symAddr, protoCore05_hints, Arm64EnvCtx.empty] using hCalls 1 2 calleeCc sig spec hCc' hSig' hCall⟩
    · exact ⟨rfl, by simpa [ext, symAddr, protoCore05_hints, Arm64EnvCtx.empty] using hCalls 2 3 calleeCc sig spec hCc' hSig' hCall⟩
  let preFn : BitVec 64 → List (BitVec 64) → SepProp
    | x8, [x0] => ⌜x8 = sretPtr ∧ x0 = skPtr ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
          poolAllocPhys 32 ≤ remPhys ∧ poolAllocSlots6400 32 ≤ remSlots6400⌝ ∗
        ptsToUninit sretPtr 24 ∗ PrivateKeyAt skPtr dqSk sk ∗
        idSerHeap γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
    | _, _ => ⌜False⌝
  let postFn : BitVec 64 → List (BitVec 64) → SepProp
    | _, _ => PrivateKeyAt skPtr dqSk sk ∗ RustVecU8Own (MallocngBlock γ) sretPtr .full sk.bytes.toList ∗
        idSerHeap γ pl gid0 ma0 m0 paFloor saFloor (remPhys - poolAllocPhys 32) (remSlots6400 - poolAllocSlots6400 32)
  refine abiCallOk_of_wpProgCall_sret_first (sym := 3) (ccId := 0) (cc := protoCore05_cc) (nArgs := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _) preFn postFn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro sret' xs hlen
  match xs with
  | [x0] =>
      dsimp only [preFn, postFn, PrivateKeyAt]; prog_inline; intro ab _
      ipm enter as [_, [pure hpre, hsret, [pure hsk32, hsk], hheap]]; ipm exit
      rcases hpre with ⟨hx8, hx0, hsret24, hphys, hslots⟩; subst sret' x0
      prog_steps_block; prog_ext_call! => _; prog_steps_block; prog_ext_call! => bufPtr
      ipm enter as [[pure hbuf, hbu, hblk, hheap], _, _, hsret, hsk]; ipm exit
      rcases hbuf with ⟨hbuf_ne, _, _, hbuf_bnd⟩
      have hsk_len : sk.bytes.toList.length = 32 := sk.bytes.toList_length
      have hsret_split : ptsToUninit sretPtr 24 =
          (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 16#64) 8) := by
        rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 16) (by decide),
            ptsToUninit_add (addr := sretPtr + 8#64) (m := 8) (n := 8) (by decide)]; simp only [BitVec.add_assoc]; rfl
      rw [hsret_split, ptsToUninit_add (addr := bufPtr) (m := 16) (n := 16) (by decide), ptsTo_split_32 skPtr dqSk hsk_len hsk32]
      prog_steps_block; prog_branch_false; prog_steps_block
      dsimp only [Val.encodeLE, ProofLib.Arm64.V4.Bridges.matchGprList, RustVecU8Own]
      refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepConj_mono (sepExists_intro _ 32) Entails.rfl))
      refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepConj_mono (sepExists_intro _ bufPtr) Entails.rfl))
      simp only [hsk_len, show ¬(32 = 0) by decide, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
      rw [ptsTo_split_32 bufPtr .full hsk_len (by omega)]; dsimp only [ptsToU64]
      ipm enter; ipm frame!; exact ⟨by omega, hbuf_ne, by omega⟩

/-! ## 3. Main `IdentityKeyPair::serialize` Theorems (`C03`) -/

private def idSerSymId : SymId := 12

private def idSerStackOf : SymId → Nat
  | 12 => protoKeygen01_hints.frameSize + 4960
  | _  => 4960

private def idSerSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 12 => pl.atomAddr identityKeyPairSerializeAtom.id
  | s  =>
    match protoKeygen01_hints.callees.find? (·.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none =>
      match protoKeygen01_hints.syms.find? (·.sym == s) with
      | some d => pl.resolveTarget d.target d.addend
      | none => 0#64

private def idSerProg : MidProg :=
  MidProg.add MidProg.empty idSerSymId
    { fn := protoKeygen01_l2
      cc := 0
      abPred := FrameChunksAbLayout protoKeygen01_hints.frameSize protoKeygen01_hints.chunks }

private theorem withCall_self_eq (ctx : Arm64EnvCtx) (s : SymId) (c : ProofLib.V4.CallConvId)
    (sp : ProofLib.V4.V4CallSpec SepProp) : (ctx.withCall s c sp).calls s c sp :=
  Or.inl ⟨rfl, rfl, rfl⟩

private def idSerExt (γ : GName) (pl : LinkPlacement)
    (selfPtr : BitVec 64) (dqSelf : Dfrac) (ik : IdentityKey) (sk : PrivateKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : Arm64EnvCtx :=
  Arm64EnvCtx.empty (idSerSymAddr pl) protoKeygen01_ccTable
    |>.withCall 0 1 (mkV4GprSpec 1 1 2
        (fun | [x0] => ⌜x0 = selfPtr ∧ poolAllocPhys 33 ≤ remPhys ∧ poolAllocSlots6400 33 ≤ remSlots6400⌝ ∗
                PublicKeyAt selfPtr dqSelf ik.publicKey ∗ idSerHeap γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
             | _ => ⌜False⌝)
        (fun | _, [r0, r1] => PublicKeyAt selfPtr dqSelf ik.publicKey ∗
                BoxSliceRegsOwn (MallocngBlock γ) r0 r1 ik.publicKey.serialize ∗
                idSerHeap γ pl gid0 ma0 m0 paFloor saFloor (remPhys - poolAllocPhys 33) (remSlots6400 - poolAllocSlots6400 33)
             | _, _ => ⌜False⌝))
    |>.withCall 2 3 (mkV4GprSpec 3 0 0 (fun _ => emp) (fun _ _ => emp))
    |>.withCallFam 3 4 (fun (p : Nat × Nat × Nat) => mkV4GprSpec 4 2 1
        (deserAllocV4Pre γ pl gid0 ma0 m0 paFloor saFloor p)
        (deserAllocV4Post γ pl gid0 ma0 m0 paFloor saFloor p))
    |>.withCallFam 3 4 (fun (p : Subtype fun q : Nat × Nat => 384 ≤ q.1 ∧ 375 ≤ q.2) => mkV4GprSpec 4 2 1
        (fun | [x0, x1] => ⌜x1.toNat ≤ 16 ∧ x1.toNat ≤ x0.toNat ∧ x0.toNat = 69⌝ ∗
                idSerHeap γ pl gid0 ma0 m0 paFloor saFloor p.1.1 p.1.2
             | _ => ⌜False⌝)
        (fun | [x0, _], [r0] =>
                let req := x0.toNat
                ⌜r0 ≠ 0#64 ∧ r0.toNat % 16 = 0 ∧ r0.toNat + req ≤ USER_VA_LIMIT ∧ r0.toNat + req ≤ 2 ^ 64⌝ ∗
                ptsToUninit r0 req ∗ MallocngBlock γ r0 req ∗
                idSerHeap γ pl gid0 ma0 m0 paFloor saFloor (p.1.1 - 384) (p.1.2 - 375)
             | _, _ => ⌜False⌝))
    |>.withCallFam 4 5 (fun ((n, bs) : Nat × List (BitVec 8)) => mkV4GprSpec 5 3 1
        (fun | [x0, x1, x2] => ⌜x2.toNat = n ∧ bs.length = n ∧ x0.toNat + n ≤ 2 ^ 64 ∧ x1.toNat + n ≤ 2 ^ 64⌝ ∗
                ptsToUninit x0 n ∗ ptsTo x1 .full bs
             | _ => ⌜False⌝)
        (fun | [x0, x1, _], [r0] => ptsTo x0 .full bs ∗ ptsTo x1 .full bs ∗ ⌜r0 = x0⌝
             | _, _ => ⌜False⌝))
    |>.withCallFam 5 6 (fun ((sretPtr, remP, remS) : BitVec 64 × Nat × Nat) => mkV4SretSpec 6 1
        (fun | x8, [x0] => ⌜x8 = sretPtr ∧ x0 = selfPtr + 32#64 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
                  poolAllocPhys 32 ≤ remP ∧ poolAllocSlots6400 32 ≤ remS⌝ ∗
                ptsToUninit sretPtr 24 ∗ PrivateKeyAt (selfPtr + 32#64) dqSelf sk ∗
                idSerHeap γ pl gid0 ma0 m0 paFloor saFloor remP remS
             | _, _ => ⌜False⌝)
        (fun _ _ => PrivateKeyAt (selfPtr + 32#64) dqSelf sk ∗
            RustVecU8Own (MallocngBlock γ) sretPtr .full sk.bytes.toList ∗
            idSerHeap γ pl gid0 ma0 m0 paFloor saFloor (remP - poolAllocPhys 32) (remS - poolAllocSlots6400 32)))
    |>.withCallFam 6 7 (fun ((ptr, req, remP, remS) : BitVec 64 × Nat × Nat × Nat) => mkV4GprSpec 7 3 0
        (fun | [x0, _, _] => ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
                idSerHeap γ pl gid0 ma0 m0 paFloor saFloor remP remS
             | _ => ⌜False⌝)
        (fun _ _ => idSerHeap γ pl gid0 ma0 m0 paFloor saFloor remP remS ∗ emp))
    |>.withCallFam 7 4 (fun ((val, vecPtr, bufPtr, cap, bs) : BitVec 64 × BitVec 64 × BitVec 64 × Nat × List (BitVec 8)) =>
        mkV4GprSpec 4 2 1
          (fun | [x0, x1] => ⌜x0 = val ∧ x1 = vecPtr ∧ bs.length + (encodeVarint val).length ≤ cap⌝ ∗
                  VecU8CapOwn vecPtr bufPtr cap bs
               | _ => ⌜False⌝)
          (fun _ _ => VecU8CapOwn vecPtr bufPtr cap (bs ++ encodeVarint val) ∗ emp))

private theorem idSerProg_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ LibsignalBinary.Proofs.Protocol.CodecsCoreCtx.ProtocolCodecsCoreNoTryFromCtx pl)
    (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (selfPtr : BitVec 64) (dqSelf : Dfrac) (ik : IdentityKey) (sk : PrivateKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    Arm64ProgLinked onExit ctx idSerProg
      (idSerExt γ pl selfPtr dqSelf ik sk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      idSerStackOf .sysv := by
  have hExt : Arm64ExtSound onExit ctx
      (idSerExt γ pl selfPtr dqSelf ik sk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      idSerStackOf .sysv := by
    dsimp only [idSerExt]
    refine arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 2) (nRets := 1)
      (abiSpec := fun ⟨val, vecPtr, bufPtr, cap, bs⟩ => prostEncodeVarintCapSpec val vecPtr bufPtr cap bs)
      ?_ rfl (fun _ => show 48 ≤ 4960 by omega) (fun _ _ => Entails.rfl)
      (fun _ _ _ => by dsimp only [prostEncodeVarintCapSpec]; sep_perm)
      (fun ⟨val, vecPtr, bufPtr, cap, bs⟩ => by
        have hok := prost_encode_varint_cap_atom_ok (onExit := onExit) val vecPtr bufPtr cap bs hcodecs
        have hid : prostEncodeVarintVecAtom.id =
            LibsignalBinary.Generated.Protocol.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId := rfl
        rw [hid] at hok
        simpa [idSerSymAddr, protoKeygen01_hints, Arm64EnvCtx.empty, AtomSep.ObjLink.LinkPlacement.resolveTarget, BitVec.add_zero] using hok)
    refine arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 3) (nRets := 0)
      (abiSpec := fun ⟨ptr, req, remP, remS⟩ => rustDeallocDeserSpec γ pl ptr req gid0 ma0 m0 paFloor saFloor remP remS)
      ?_ rfl (fun _ => show 1680 ≤ 4960 by omega) (fun _ _ => Entails.rfl)
      (fun _ _ _ => by dsimp only [rustDeallocDeserSpec, idSerHeap]; sep_perm)
      (fun ⟨ptr, req, remP, remS⟩ => by
        simpa [idSerSymAddr, protoKeygen01_hints, rustDeallocSym, Arm64EnvCtx.empty] using
          rust_dealloc_deserHeap0_sym_ok (onExit := onExit) hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hplR hrt hm ptr req gid0 ma0 m0 paFloor saFloor remP remS)
    refine arm64ExtSound_withCallFam_sret (nArgs := 1)
      (abiSpec := fun ⟨sretPtr, remP, remS⟩ => privateKeySerializeDeserSpec γ pl sretPtr (selfPtr + 32#64) dqSelf sk gid0 ma0 m0 paFloor saFloor remP remS)
      ?_ rfl (fun _ => show 32 + 4880 ≤ 4960 by omega) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun ⟨sretPtr, remP, remS⟩ => by
        simpa [idSerSymAddr, protoKeygen01_hints, privateKeySerializeSym, Arm64EnvCtx.empty] using
          private_key_serialize_deser_sym_ok_priv (onExit := onExit) hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hplR hplP hcore hrt hm sretPtr (selfPtr + 32#64) dqSelf sk gid0 ma0 m0 paFloor saFloor remP remS)
    refine arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 3) (nRets := 1)
      (abiSpec := fun ⟨_, bs⟩ => memcpyUninitSpec .full bs) ?_ rfl (fun _ => show 0 ≤ 4960 by omega)
      (fun ⟨n, bs⟩ rb => by
        change (⌜rb.x2.toNat = n ∧ bs.length = n ∧ rb.x0.toNat + n ≤ 2 ^ 64 ∧ rb.x1.toNat + n ≤ 2 ^ 64⌝ ∗ ptsToUninit rb.x0 n ∗ ptsTo rb.x1 .full bs) ⊢ _
        dsimp only [memcpyUninitSpec]; ipm enter as [pure h, hu, hbs]; rcases h with ⟨hxeq, hbl, h0, h1⟩; subst hxeq; ipm frame!)
      (fun _ _ _ => Entails.rfl)
      (fun ⟨_, bs⟩ => by simpa [idSerSymAddr, protoKeygen01_hints, Arm64EnvCtx.empty] using memcpy_in_rt (onExit := onExit) .full bs hplP hrt)
    refine arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 2) (nRets := 1)
      (abiSpec := fun ⟨⟨remP, remS⟩, _⟩ => rustAlloc69DeserSpec γ pl gid0 ma0 m0 paFloor saFloor remP remS)
      ?_ rfl (fun _ => show 4880 ≤ 4960 by omega) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun ⟨⟨remP, remS⟩, hpa, hsa⟩ => by
        simpa [idSerSymAddr, protoKeygen01_hints, rustAllocSym, Arm64EnvCtx.empty] using
          rust_alloc_deserHeap0_69_sym_ok (onExit := onExit) hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hplR hrt hm gid0 ma0 m0 paFloor saFloor remP remS hpa hsa)
    refine arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 2) (nRets := 1)
      (abiSpec := fun ⟨req, remP, remS⟩ => rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paFloor saFloor req remP remS)
      ?_ rfl (fun _ => show 4880 ≤ 4960 by omega) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun ⟨req, remP, remS⟩ => by
        simpa [idSerSymAddr, protoKeygen01_hints, rustAllocSym, Arm64EnvCtx.empty] using
          rust_alloc_deserHeap0_sym_ok (onExit := onExit) hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hplR hrt hm gid0 ma0 m0 paFloor saFloor req remP remS)
    refine arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 0) (nRets := 0) (abiSpec := rustNoAllocShimSpec)
      ?_ rfl (show 0 ≤ 4960 by omega) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (by simpa [idSerSymAddr, protoKeygen01_hints, rustNoAllocShimSym, Arm64EnvCtx.empty] using rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplR hrt)
    exact arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 1) (nRets := 2)
      (abiSpec := publicKeySerializeDeserSpec γ pl selfPtr dqSelf ik.publicKey gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (arm64ExtSound_empty _ _ _) rfl (show 32 + 4880 ≤ 4960 by omega) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (by simpa [idSerSymAddr, protoKeygen01_hints, publicKeySerializeSym, Arm64EnvCtx.empty] using
            public_key_serialize_deser_sym_ok_priv (onExit := onExit) hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hplR hplP hcore hrt hm selfPtr dqSelf ik.publicKey gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairSerializeAtom pl :=
    Entails.trans hctxK (by unfold ProtocolKeygenLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded identityKeyPairSerializeAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hplK.no_veneers _))
  refine (arm64ProgLinked_empty hExt).add rfl ?_
  intro envCtx hSym _ _ hCalls
  refine protoKeygen01_lowerSoundWith onExit pl ctx envCtx 4960 (fun _ => 4960) hcode hven (fun _ _ => Nat.le_refl _) ?_ ?_
  · intro desc calleeCc sig spec hmem hCc' hSig' hCall
    have hprops : pl.isUndefWeakTarget desc.target = false ∧ idSerSymAddr pl desc.sym = pl.resolveTarget desc.target desc.addend ∧
        idSerStackOf desc.sym = 4960 ∧ desc.flavor = .sysv := by
      simp only [protoKeygen01_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩
    rcases hprops with ⟨hnd, haddr, hstk, hflav⟩
    refine ⟨hnd, ?_⟩
    simpa [idSerExt, Arm64EnvCtx.empty, haddr] using
      hCalls desc.sym desc.ccId calleeCc sig spec (by simpa [idSerExt, Arm64EnvCtx.empty] using hCc') (by rw [hstk]; rwa [hflav] at hSig') hCall
  · intro desc hmem; rw [hSym]
    simp only [protoKeygen01_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with rfl; rfl

private theorem ptsTo_append_at {addr : BitVec 64} {bs1 bs2 : List (BitVec 8)} {n : Nat}
    (hn : bs1.length = n) (h64 : bs1.length + bs2.length ≤ 2 ^ 64) :
    (ptsTo addr .full bs1 ∗ ptsTo (addr + BitVec.ofNat 64 n) .full bs2) = ptsTo addr .full (bs1 ++ bs2) := by
  have h := ptsTo_append (addr := addr) (dq := .full) (bs1 := bs1) (bs2 := bs2) h64
  rw [hn] at h; exact h.symm

set_option maxHeartbeats 400000 in
/-- Pooled `IdentityKeyPair::serialize` atom contract on `DeserHeap0` (`C03`), taking
`ProtocolCoreCtx` and `ProtocolCodecsCoreNoTryFromCtx` directly without requiring the 4 `SignalMessage`
atoms. -/
theorem identity_key_pair_serialize_deser_of_codecsCore_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ LibsignalBinary.Proofs.Protocol.CodecsCoreCtx.ProtocolCodecsCoreNoTryFromCtx pl)
    (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (selfPtr : BitVec 64) (dqSelf : Dfrac) (ik : IdentityKey) (sk : PrivateKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr identityKeyPairSerializeAtom.id) ctx
      (identityKeyPairSerializeDeserSpec γ pl selfPtr dqSelf ik sk
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hLinked := idSerProg_linked hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplR hplP hplK hcore hcodecs hctxK hrt hm selfPtr dqSelf ik sk
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  have hC_pubSer : (idSerExt γ pl selfPtr dqSelf ik sk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).calls 0 1 _ :=
    Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Or.inr (withCall_self_eq _ _ _ _)))))))
  have hC_shim : (idSerExt γ pl selfPtr dqSelf ik sk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).calls 2 3 _ :=
    Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (withCall_self_eq _ _ _ _))))))
  have hC_alloc (p : Nat × Nat × Nat) : (idSerExt γ pl selfPtr dqSelf ik sk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).calls 3 4 _ :=
    Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ p)))))
  have hC_alloc69 (p : Subtype fun q : Nat × Nat => 384 ≤ q.1 ∧ 375 ≤ q.2) : (idSerExt γ pl selfPtr dqSelf ik sk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).calls 3 4 _ :=
    Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ p))))
  have hC_memcpy (p : Nat × List (BitVec 8)) : (idSerExt γ pl selfPtr dqSelf ik sk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).calls 4 5 _ :=
    Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ p)))
  have hC_privSer (p : BitVec 64 × Nat × Nat) : (idSerExt γ pl selfPtr dqSelf ik sk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).calls 5 6 _ :=
    Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ p))
  have hC_dealloc (p : BitVec 64 × Nat × Nat × Nat) : (idSerExt γ pl selfPtr dqSelf ik sk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).calls 6 7 _ :=
    Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ p)
  have hC_varint (p : BitVec 64 × BitVec 64 × BitVec 64 × Nat × List (BitVec 8)) : (idSerExt γ pl selfPtr dqSelf ik sk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).calls 7 4 _ :=
    Arm64EnvCtx.withCallFam_self _ _ _ _ p
  let heap := idSerHeap γ pl gid0 ma0 m0 paFloor saFloor
  let preFn : List (BitVec 64) → SepProp
    | [x0] => ⌜x0 = selfPtr ∧ ID_KP_SER_POOL_PHYS ≤ remPhys ∧ ID_KP_SER_POOL_SLOTS6400 ≤ remSlots6400⌝ ∗
        IdentityKeyPairAt selfPtr dqSelf ik sk ∗ heap remPhys remSlots6400
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp
    | _, [r0, r1] => IdentityKeyPairAt selfPtr dqSelf ik sk ∗
        BoxSliceRegsOwn (MallocngBlock γ) r0 r1
          (IdentityKeyPairStructure.encode ⟨ik.publicKey.serialize, sk.bytes.toList⟩) ∗
        heap (remPhys - ID_KP_SER_POOL_PHYS) (remSlots6400 - ID_KP_SER_POOL_SLOTS6400)
    | _, _ => ⌜False⌝
  refine abiCallOk_of_wpProgCall_gpr (sym := idSerSymId) (ccId := 0) (nArgs := 1) (nRets := 2)
    (tp := 0#64) hLinked rfl (show 112 + 4960 ≤ 128 + 4960 by omega) preFn postFn
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hlen
  match xs with
  | [x0] =>
      dsimp only [preFn, postFn, IdentityKeyPairAt, IdentityKeyAt]
      prog_inline; intro ab _
      prog_alloca_split (ab 0) into [8, 24]
      ipm enter as [[_, [pure hpre, [pure hself64, hpk, hsk], hheap]], [pure hab32, hab0, hab8]]; ipm exit
      rcases hpre with ⟨hx0, hremP, hremS⟩; subst x0
      have hpk_ser_len : ik.publicKey.serialize.length = 33 := by
        simp [PublicKey.serialize, ik.publicKey.bytes.toList_length]
      have hsk_len : sk.bytes.toList.length = 32 := sk.bytes.toList_length
      have ⟨hp33, hs33, hp32, hs32, hkpP, hkpS⟩ :
          poolAllocPhys 33 = 384 ∧ poolAllocSlots6400 33 = 375 ∧ poolAllocPhys 32 = 384 ∧
          poolAllocSlots6400 32 = 375 ∧ ID_KP_SER_POOL_PHYS = 2048 ∧ ID_KP_SER_POOL_SLOTS6400 = 2048 := by decide
      have hsp8_24 : (ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
      have elim_bupd : ∀ {P Q : SepProp} [AtomSep.IPM.ElimBupd Q], (P ⊢ |==> Q) → (P ⊢ Q) :=
        fun {_ Q} _ h => Entails.trans h (AtomSep.IPM.ElimBupd.elim_bupd (L := AtomSep.IPM.instIpmLogicAtomSep) (Q := Q))
      -- 1. Call `PublicKey::serialize(&self.identity_key)`.
      prog_steps_block; prog_ext_call! hC_pubSer => (pub1Ptr, pub1Len)
      · exact ⟨rfl, by omega, by omega⟩
      dsimp only [BoxSliceRegsOwn]; simp only [hpk_ser_len, show ¬(33 = 0) by decide, ↓reduceIte]
      ipm enter as [[hpk, [pure hpub1, hpub1bs, hpub1blk], hheap], hrest]; ipm exit
      rcases hpub1 with ⟨_, hpub1_ne, hpub1_bnd, hpub1_len⟩; subst pub1Len
      -- 2. Clone `pub1` (`33` B) into `pub2`.
      prog_steps; prog_ext_call! hC_shim => _; prog_steps
      prog_ext_call! (hC_alloc (33, remPhys - poolAllocPhys 33, remSlots6400 - poolAllocSlots6400 33)) => pub2Ptr
      · exact ⟨by decide, by decide, by decide, by decide, by decide, by omega, by omega⟩
      ipm enter as [[pure hpub2, hpub2u, hpub2blk, hheap], hrest]; ipm exit
      rcases hpub2 with ⟨hpub2_ne, _, _, hpub2_bnd⟩
      prog_steps; prog_branch_false; prog_steps
      prog_ext_call! (hC_memcpy (33, ik.publicKey.serialize)) => _mc1
      -- 3. Call `PrivateKey::serialize(&self.private_key)` with `sret := ab 0 + 8#64`.
      prog_steps
      prog_ext_call! (hC_privSer (ab 0 + 8#64, remPhys - poolAllocPhys 33 - poolAllocPhys 33,
        remSlots6400 - poolAllocSlots6400 33 - poolAllocSlots6400 33)) => _
      · exact ⟨rfl, rfl, hsp8_24, by omega, by omega⟩
      -- 4. Unpack `priv1` `Vec<u8>` at `ab 0 + 8#64` and clone `priv1` (`32` B) into `priv2`.
      dsimp only [RustVecU8Own]
      ipm enter as [[hsk, exists priv1Cap, exists priv1Ptr, [pure hpriv1, hc0, hc1, hc2, hpriv1buf], hheap], hrest]; ipm exit
      rcases hpriv1 with ⟨_, hpriv1_le, hpriv1_63, hpriv1_ne, hpriv1_bnd⟩
      have hpriv1_cap_pos : priv1Cap ≠ 0 := by omega
      simp only [hpriv1_cap_pos, eq_self, ↓reduceIte, hsk_len, BitVec.add_assoc, BitVec.reduceAdd]
      prog_steps; prog_ext_call! hC_shim => _; prog_steps
      prog_ext_call! (hC_alloc (32, remPhys - poolAllocPhys 33 - poolAllocPhys 33 - poolAllocPhys 32,
        remSlots6400 - poolAllocSlots6400 33 - poolAllocSlots6400 33 - poolAllocSlots6400 32)) => priv2Ptr
      · exact ⟨by decide, by decide, by decide, by decide, by decide, by omega, by omega⟩
      ipm enter as [[pure hpriv2, hpriv2u, hpriv2blk, hheap], hrest]; ipm exit
      rcases hpriv2 with ⟨hpriv2_ne, _, _, hpriv2_bnd⟩
      prog_steps; prog_branch_false; prog_steps
      prog_ext_call! (hC_memcpy (32, sk.bytes.toList)) => _mc2
      · exact ⟨rfl, hsk_len, hpriv2_bnd, by omega⟩
      -- 5. Dealloc `priv1Ptr` (`priv1Cap`) and `pub1Ptr` (`33` B).
      have hcap_ne64 : BitVec.ofNat 64 priv1Cap ≠ 0#64 := by
        intro h; have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact hpriv1_cap_pos ht
      prog_steps; prog_branch_false; prog_steps
      refine elim_bupd ?_; sep_apply AtomSep.stackFrame_ptsTo_to_uninit_len (addr := priv1Ptr) (bs := sk.bytes.toList) (len := 32) hsk_len; refine Entails.trans ?_ (bupd_intro _)
      sep_apply AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails
        (a1 := priv1Ptr) (a2 := priv1Ptr + 32#64) (n1 := 32) (n2 := priv1Cap - 32) (outCap := priv1Cap) rfl (by omega)
      let r4P := remPhys - poolAllocPhys 33 - poolAllocPhys 33 - poolAllocPhys 32 - poolAllocPhys 32
      let r4S := remSlots6400 - poolAllocSlots6400 33 - poolAllocSlots6400 33 - poolAllocSlots6400 32 - poolAllocSlots6400 32
      prog_ext_call! (hC_dealloc (priv1Ptr, priv1Cap, r4P, r4S)) => _
      prog_steps
      refine elim_bupd ?_; sep_apply AtomSep.stackFrame_ptsTo_to_uninit_len (addr := pub1Ptr) (bs := ik.publicKey.serialize) (len := 33) hpk_ser_len; refine Entails.trans ?_ (bupd_intro _)
      prog_ext_call! (hC_dealloc (pub1Ptr, 33, r4P, r4S)) => _
      -- 6. Compute `encoded_len = 69` and allocate output buffer (`69` B, tight `(384, 375)`).
      prog_steps
      rw [show (32#64 + (5#64 + 5#64 <<< 3 + 73#64) >>> 6 + 1#64 : BitVec 64) = 34#64 by decide,
          show (33#64 + (5#64 + 5#64 <<< 3 + 73#64) >>> 6 + 1#64 : BitVec 64) = 35#64 by decide,
          show ProofLib.V4.evalOvfPred ProofLib.V4.OvfPred.addU ProofLib.V4.W.w64 34#64 35#64 = false by decide]
      simp only [Bool.false_eq_true, ↓reduceIte, BitVec.reduceAdd]
      prog_steps; prog_ext_call! hC_shim => _; prog_steps
      prog_ext_call! (hC_alloc69 ⟨(r4P, r4S), by omega, by omega⟩) => outBufPtr
      ipm enter as [[pure hout, houtU, houtBlk, hheap], hrest]; ipm exit
      rcases hout with ⟨hout_ne, _, _, hout_bnd⟩
      have hout_bnd : outBufPtr.toNat + 69 ≤ 2 ^ 64 := by simpa using hout_bnd
      rw [show (69#64 : BitVec 64).toNat = 69 from rfl, ptsToUninit_add (addr := outBufPtr) (m := 1) (n := 68) (by decide)]
      prog_steps; prog_branch_false; prog_steps
      -- 7. Encode Field 1 (`0x0a`, `varint 33`, `pub33`).
      have hvec1 :
          (ptsToU64 (ab 0 + 8#64) .full 69#64 ∗ ptsToU64 (ab 0 + 16#64) .full outBufPtr ∗
           ptsToU64 (ab 0 + 24#64) .full 1#64 ∗ ptsTo outBufPtr .full [0x0a#8] ∗ ptsToUninit (outBufPtr + 1#64) 68) ⊢
          VecU8CapOwn (ab 0 + 8#64) outBufPtr 69 [0x0a#8] := by
        unfold VecU8CapOwn
        refine pure_sepConj_intro_left ⟨hsp8_24, by decide, by decide, by decide, hout_ne, hout_bnd⟩ ?_
        simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
      sep_apply hvec1
      prog_ext_call! (hC_varint (33#64, ab 0 + 8#64, outBufPtr, 69, [0x0a#8])) => _v1
      set acc1a := [0x0a#8] ++ encodeVarint 33#64
      have hacc1a_len : acc1a.length = 2 := by decide
      sep_apply vecU8CapOwn_open_copy (ab 0 + 8#64) outBufPtr 69 33 acc1a (by omega)
      rw [hacc1a_len]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_steps; prog_ext_call! (hC_memcpy (33, ik.publicKey.serialize)) => _mc3
      · exact ⟨by decide, hpk_ser_len, by bv_omega, hpub2_bnd⟩
      -- 8. Encode Field 2 (`0x12`, `varint 32`, `priv32`).
      rw [show (69 - (2 + 33) : Nat) = 1 + 33 from rfl, ptsToUninit_add (addr := outBufPtr + 35#64) (m := 1) (n := 33) (by decide)]
      prog_steps
      set acc1 := acc1a ++ ik.publicKey.serialize
      have hacc1_len : acc1.length = 35 := by simp [acc1, hacc1a_len, hpk_ser_len]
      have hvec2 :
          (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 69) ∗ ptsToU64 (ab 0 + 16#64) .full outBufPtr ∗
           ptsToU64 (ab 0 + 24#64) .full 36#64 ∗ ptsTo outBufPtr .full acc1a ∗
           ptsTo (outBufPtr + 2#64) .full ik.publicKey.serialize ∗ ptsTo (outBufPtr + 35#64) .full [0x12#8] ∗
           ptsToUninit (outBufPtr + 35#64 + 1#64) 33) ⊢
          VecU8CapOwn (ab 0 + 8#64) outBufPtr 69 (acc1 ++ [0x12#8]) := by
        unfold VecU8CapOwn
        have hlen36 : (acc1 ++ [0x12#8]).length = 36 := by simp [hacc1_len]
        have h36 : outBufPtr + 35#64 + 1#64 = outBufPtr + BitVec.ofNat 64 36 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]
        refine pure_sepConj_intro_left ⟨hsp8_24, by rw [hlen36]; decide, by decide, by decide, hout_ne, hout_bnd⟩ ?_
        rw [hlen36, ← ptsTo_append_at hacc1_len (by simp [hacc1_len]),
            ← ptsTo_append_at hacc1a_len (by omega), ← h36]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
      sep_apply hvec2
      prog_ext_call! (hC_varint (32#64, ab 0 + 8#64, outBufPtr, 69, acc1 ++ [0x12#8])) => _v2
      · exact ⟨rfl, rfl, by
          have hvl : (encodeVarint 32#64).length = 1 := by decide
          simp only [List.length_append, List.length_singleton, hacc1_len, hvl]; decide⟩
      set acc2a := (acc1 ++ [0x12#8]) ++ encodeVarint 32#64
      have hacc2a_len : acc2a.length = 37 := by
        have hvl : (encodeVarint 32#64).length = 1 := by decide
        simp [acc2a, hacc1_len, hvl]
      sep_apply vecU8CapOwn_open_copy (ab 0 + 8#64) outBufPtr 69 32 acc2a (by omega)
      rw [hacc2a_len]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_steps; prog_ext_call! (hC_memcpy (32, sk.bytes.toList)) => _mc4
      · exact ⟨by decide, hsk_len, by bv_omega, hpriv2_bnd⟩
      -- 9. Skip shrink (`cap == len == 69`), free `pub2` & `priv2`, reclaim stack alloca, and return `(outBufPtr, 69)`.
      prog_steps
      refine elim_bupd ?_; sep_apply AtomSep.stackFrame_ptsTo_to_uninit_len (addr := pub2Ptr) (bs := ik.publicKey.serialize) (len := 33) hpk_ser_len; refine Entails.trans ?_ (bupd_intro _)
      prog_ext_call! (hC_dealloc (pub2Ptr, 33, r4P - 384, r4S - 375)) => _
      prog_steps
      refine elim_bupd ?_; sep_apply AtomSep.stackFrame_ptsTo_to_uninit_len (addr := priv2Ptr) (bs := sk.bytes.toList) (len := 32) hsk_len; refine Entails.trans ?_ (bupd_intro _)
      prog_ext_call! (hC_dealloc (priv2Ptr, 32, r4P - 384, r4S - 375)) => _
      prog_steps; prog_reclaim
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, BoxSliceRegsOwn]
      set outBytes := acc2a ++ sk.bytes.toList
      have hout_eq : outBytes = IdentityKeyPairStructure.encode ⟨ik.publicKey.serialize, sk.bytes.toList⟩ := by rw [idKpEncode_eq]
      have hout_len : outBytes.length = 69 := by simp [outBytes, hacc2a_len, hsk_len]
      have hheap_wk : heap (r4P - 384) (r4S - 375) ⊢
          heap (remPhys - ID_KP_SER_POOL_PHYS) (remSlots6400 - ID_KP_SER_POOL_SLOTS6400) :=
        deserHeap0_mono γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
          (paFloor := paFloor) (saFloor := saFloor) (by omega) (by omega)
      rw [← hout_eq, hout_len]; simp only [show ¬(69 = 0) by decide, ↓reduceIte, ptsToUninit_zero]
      sep_apply ptsTo_append_at (bs2 := sk.bytes.toList) hacc2a_len (by omega)
      sep_apply hheap_wk
      ipm enter; ipm frame!; exact ⟨hout_ne, by omega⟩

/-- Pooled `IdentityKeyPair::serialize` atom contract on `DeserHeap0` (`C03`). -/
theorem identity_key_pair_serialize_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hctxP : ctx ⊢ ProtocolCarvedCtx pl) (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (selfPtr : BitVec 64) (dqSelf : Dfrac) (ik : IdentityKey) (sk : PrivateKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr identityKeyPairSerializeAtom.id) ctx
      (identityKeyPairSerializeDeserSpec γ pl selfPtr dqSelf ik sk
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) :=
  identity_key_pair_serialize_deser_of_codecsCore_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplR hplP hplK (Entails.trans hctxP ProtocolCarvedCtx.toCore)
    (Entails.trans (Entails.trans hctxP ProtocolCarvedCtx.toCodecs)
      LibsignalBinary.Proofs.Protocol.CodecsCoreCtx.protocolCodecsCtx_to_coreNoTryFrom)
    hctxK hrt hm selfPtr dqSelf ik sk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-- Symbol-addressed `IdentityKeyPair::serialize` contract on `DeserHeap0` (`0-sorry` wrapper
taking `ProtocolCoreCtx` and `ProtocolCodecsCoreNoTryFromCtx` directly). -/
theorem identity_key_pair_serialize_deser_of_codecsCore_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ LibsignalBinary.Proofs.Protocol.CodecsCoreCtx.ProtocolCodecsCoreNoTryFromCtx pl)
    (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (selfPtr : BitVec 64) (dqSelf : Dfrac) (ik : IdentityKey) (sk : PrivateKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr identityKeyPairSerializeSym) ctx
      (identityKeyPairSerializeDeserSpec γ pl selfPtr dqSelf ik sk
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [hplK.sym_id_kp_serialize]
  exact identity_key_pair_serialize_deser_of_codecsCore_atom_ok hplM muslDeps auxvPtr pairs randPtr
    rand16 secureByte γ hplR hplP hplK hcore hcodecs hctxK hrt hm selfPtr dqSelf ik sk
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-- Symbol-addressed `IdentityKeyPair::serialize` contract on `DeserHeap0` (`0-sorry` wrapper). -/
theorem identity_key_pair_serialize_deser_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hctxP : ctx ⊢ ProtocolCarvedCtx pl) (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (selfPtr : BitVec 64) (dqSelf : Dfrac) (ik : IdentityKey) (sk : PrivateKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr identityKeyPairSerializeSym) ctx
      (identityKeyPairSerializeDeserSpec γ pl selfPtr dqSelf ik sk
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [hplK.sym_id_kp_serialize]
  exact identity_key_pair_serialize_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplR hplP hplK hctxP hctxK hrt hm selfPtr dqSelf ik sk
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

end LibsignalBinary.Proofs.Protocol.KeygenIdentitySer
