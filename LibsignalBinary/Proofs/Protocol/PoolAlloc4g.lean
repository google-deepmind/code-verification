/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Spqr.Varint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.CodecsPreKey6
import LibsignalBinary.Proofs.Protocol.CodecsPreKey
import LibsignalBinary.Proofs.Protocol.PoolAlloc4e
import LibsignalBinary.Proofs.Protocol.PoolAlloc4e5
import LibsignalBinary.Proofs.Protocol.PoolAlloc4f

/-!
# Pooled `P043` `PreKeyRecord::deserialize` Top-Level Contracts (`Protocol.PoolAlloc4g`)

Instantiates the unified `CodecsPreKey.pre_key_record_deserialize_gen_atom_ok` with `Deser2State`
to prove `0-sorry` pooled `AbiCallOk` contracts for `P043` (`PreKeyRecord::deserialize`) at
`KEY_CODEC_POOL_PHYS` (`32 MiB`) and `KEY_CODEC_POOL_SLOTS` (`2,048` slots).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc4g

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk AbiSpec Dfrac Entails GName SepPersistent SepProp
  ptsTo ptsToU32 ptsToU64 ptsToUninit sepExists sepExists_elim sepExists_intro
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_mono_right
)
open Carbon.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (
  MallocngIface MallocngPlacement mkMallocngIfaceGib2 MallocngBlock MallocngHeapPAt Gib2IfacePred
  mkMallocngIfaceGib2_mallocStackNeed mkMallocngIfaceGib2_reallocStackNeed
  mkMallocngIfaceGib2_freeStackNeed
)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint skipField mergeBytes)
open CryptoVerification.LibsignalTripleRatchet (varintSlow)
open CryptoVerification.RecordCodecs (PreKeyRecord)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule WireLoadedCtx)
open LibsignalBinary.Proofs.Spqr.Varint (decodeVarintSlowAtom spqrDecodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolAllocDropCtx ProtocolCodecsCtx ProtocolPlacementCore
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire DecodeVarintSlowPost decodeVarintSlowCallSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  mergeVarintField decodeVarintSliceSpec prostInt32MergeSpec prostSkipFieldSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey1 (
  FILE_CAP PreKeyRecordResultOwn preKeyRecordDeserializeSym preKeyRecordDeserializeSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey2 (prostDecodeSubStack prostDecodeSubStack_bounds)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey3 (preKeyRecordDeserializeAtom)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey6 (
  PkrLoopBackend pkrBytesMergeSpec pkrInt32MergeSpec pkrSkipFieldSpec
  pkrDecodeVarintSliceSpec pkrDecodeVarintSlowSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey (pre_key_record_deserialize_gen_atom_ok)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4a (KEY_CODEC_POOL_PHYS KEY_CODEC_POOL_SLOTS)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4e (
  RustVecU8CapOwn rustVecU8CapOwn_to_own pack_rustVecU8CapOwn
  prostBytesMergeDeserSubStack m72_phys_eq
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4e5 (
  prostBytesMergeVecDeserSpec prost_bytes_merge_vec_deser_atom_ok
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4f (
  mergeBytes_some_len_add deserGuardHeap_ok deserGuardHeap_err
  decode_varint_slice_deser_ok prost_int32_merge_deser_ok
  prost_skip_field_deser_ok decode_varint_slow_deser_ok
  Deser2State enter_deser2
)

attribute [local irreducible] prostDecodeSubStack PreKeyRecordResultOwn

/-! ## 1. `Deser2State` Backend Instantiation -/

private theorem entails_pull_exists {α : Type} {P Q : SepProp} {Φ : α → SepProp}
    (h : ∀ a, P ∗ Φ a ⊢ Q) : P ∗ (∃ₛ a, Φ a) ⊢ Q := by
  rw [Carbon.sepConj_comm, Carbon.sepExists_sepConj_left]
  exact sepExists_elim fun a => Entails.trans (by rw [Carbon.sepConj_comm]; exact Entails.rfl) (h a)

private theorem lift_deser_err {γ : GName} {pl : LinkPlacement}
    {physMin slotsMin pLo sLo : Nat} {R : SepProp}
    (hp : pLo ≤ (physMin + 4081344) - mallocPhysCost 72)
    (hs : sLo ≤ (slotsMin + 300) - 32) :
    R ∗ (∃ₛ pa sa : Nat,
      ⌜(physMin + 4081344) - mallocPhysCost 72 ≤ pa ∧ (slotsMin + 300) - 32 ≤ sa⌝ ∗
      MallocngHeapPAt .gib2 Gib2IfacePred γ pl pa sa) ⊢
    ∃ₛ pa sa : Nat, ⌜pLo ≤ pa ∧ sLo ≤ sa⌝ ∗ R ∗ MallocngHeapPAt .gib2 Gib2IfacePred γ pl pa sa := by
  refine entails_pull_exists fun pa => entails_pull_exists fun sa => ?_
  rw [Carbon.sepConj_comm, Carbon.sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hpa, hsa⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by rw [Carbon.sepConj_comm]; exact Entails.rfl)

private structure PkrDeserEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] where
  hplM : MallocngPlacement pl
  muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl
  auxvPtr : BitVec 64
  pairs : List (BitVec 64 × BitVec 64)
  randPtr : BitVec 64
  rand16 : List (BitVec 8)
  secureByte : BitVec 8
  γ : GName
  dqSlice : Dfrac
  physMin : Nat
  slotsMin : Nat
  stackCap : Nat
  hst : 208 + prostDecodeSubStack
    (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) ≤ stackCap
  hpl : ProtocolPlacementCore pl
  halloc : ctx ⊢ ProtocolAllocDropCtx pl
  hcodecs : ctx ⊢ ProtocolCodecsCtx pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl
  hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx
  hwire : ProtocolExtWire onExit pl ctx
    (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ)
  hwireMod : WireSatisfiesModule pl
  hwireCtx : ctx ⊢ WireLoadedCtx pl
  hslowCode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl
  hslowSym : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id
  hslowVen : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none

private abbrev PkrDeserEnv.m {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : PkrDeserEnv (onExit := onExit) (pl := pl) ctx) :
    MallocngIface onExit pl :=
  mkMallocngIfaceGib2 E.hplM E.muslDeps E.auxvPtr E.pairs E.randPtr E.rand16 E.secureByte E.γ

private theorem PkrDeserEnv.m_block {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : PkrDeserEnv (onExit := onExit) (pl := pl) ctx) :
    E.m.Block = MallocngBlock E.γ := rfl

private theorem PkrDeserEnv.m_heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : PkrDeserEnv (onExit := onExit) (pl := pl) ctx) :
    E.m.Heap = MallocngHeapPAt .gib2 Gib2IfacePred E.γ pl := rfl

private theorem PkrDeserEnv.sub_stacks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : PkrDeserEnv (onExit := onExit) (pl := pl) ctx) :
    80 + 32 + 4880 ≤ E.stackCap - 208 ∧ 192 + 4880 ≤ E.stackCap - 208 ∧
    96 * (100 + 1) + 192 + 4880 ≤ E.stackCap - 208 ∧ 96 + 4880 ≤ E.stackCap - 208 := by
  have hb := prostDecodeSubStack_bounds E.m; rw [mkMallocngIfaceGib2_mallocStackNeed] at hb
  have hst := E.hst; change 208 + prostDecodeSubStack E.m ≤ E.stackCap at hst
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem PkrDeserEnv.exit_heap_pack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : PkrDeserEnv (onExit := onExit) (pl := pl) ctx)
    (s : Deser2State) (pLo sLo : Nat) (hp : pLo ≤ E.physMin + 4081344) (hs : sLo ≤ E.slotsMin + 300) :
    s.Heap E.γ pl (E.physMin + 4081344) (E.slotsMin + 300) ⊢
      ∃ₛ pa sa : Nat, ⌜pLo ≤ pa ∧ sLo ≤ sa⌝ ∗ E.m.Heap pa sa := by
  refine Entails.trans (s.exit_heap E.γ pl (E.physMin + 4081344) (E.slotsMin + 300)) ?_
  refine Entails.trans ?_ (sepExists_intro _ ((E.physMin + 4081344) + s.remMp + s.remSlack))
  refine Entails.trans ?_ (sepExists_intro _ ((E.slotsMin + 300) + 2 * s.remMc))
  exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

private theorem pkrDeser_bytes_merge {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (E : PkrDeserEnv (onExit := onExit) (pl := pl) ctx)
    (capOf otherCapOf : Deser2State → Nat) (stepOf : Deser2State → Nat → Deser2State)
    (hstep_ok : ∀ {s : Deser2State} {remBytes len nextLen paFloor saFloor : Nat},
      s.Inv remBytes → len + nextLen + 1 ≤ remBytes → 1085440 ≤ paFloor → 64 ≤ saFloor →
      PoolAlloc4e.BytesMergeDeserBudgetOk (capOf s) len paFloor saFloor
        s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc ∧
      (stepOf s len).Inv nextLen)
    (hcap_eq : ∀ s len, capOf (stepOf s len) = PoolAlloc4e.bmNewCap (capOf s) len)
    (hother_eq : ∀ s len, otherCapOf (stepOf s len) = otherCapOf s)
    (hheap_eq : ∀ s len paFloor saFloor,
      (stepOf s len).Heap E.γ pl paFloor saFloor =
      PoolAlloc4c1.DeserPoolHeap E.γ pl s.gid0 60 1900096 1108 paFloor saFloor
        (PoolAlloc4e.bmRemW s.remW (capOf s) len) (PoolAlloc4e.bmRemCnt s.remCnt (capOf s) len)
        (PoolAlloc4e.bmRemSlack s.remSlack (capOf s) len)
        (PoolAlloc4e.bmLiveMp s.liveMp (capOf s) len) (PoolAlloc4e.bmRemMp s.remMp (capOf s) len)
        (PoolAlloc4e.bmLiveMc s.liveMc (capOf s) len) (PoolAlloc4e.bmRemMc s.remMc (capOf s) len) 0 0)
    (s : Deser2State) (curLen : Nat) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr restPtr : BitVec 64) (oldBs rest : List (BitVec 8))
    (hlt : rest.length + 1 ≤ curLen) (hcap : rest.length ≤ FILE_CAP) (hinv : s.Inv curLen) :
    AbiCallOk onExit (pl.atomAddr CodecsProstSpecs.prostBytesMergeVecAtom.id) ctx
      (pkrBytesMergeSpec E.m.Heap E.m.Block
        (fun p st bs => RustVecU8CapOwn (MallocngBlock E.γ) p .full (capOf st) bs)
        (fun p st bs => RustVecU8CapOwn (MallocngBlock E.γ) p .full (otherCapOf st) bs)
        (fun st => st.Heap E.γ pl (E.physMin + 4081344) (E.slotsMin + 300))
        Deser2State.Inv (E.stackCap - 208) E.physMin E.slotsMin wt
        vecPtr bufPtrPtr slicePtr restPtr E.dqSlice oldBs rest s) := by
  have hm72 := m72_phys_eq
  have hst_bm : 224 + prostBytesMergeDeserSubStack ≤ E.stackCap - 208 := by
    have h0 : 224 + prostBytesMergeDeserSubStack ≤ prostDecodeSubStack E.m := by
      unfold prostDecodeSubStack prostBytesMergeDeserSubStack
      rw [mkMallocngIfaceGib2_mallocStackNeed, mkMallocngIfaceGib2_reallocStackNeed,
          mkMallocngIfaceGib2_freeStackNeed]; decide
    have hst := E.hst; change 208 + prostDecodeSubStack E.m ≤ E.stackCap at hst; omega
  have hs_rest := s.inv_shrink hinv (by omega : rest.length ≤ curLen)
  refine AbiCallOk.conseq hst_bm
    (fun _ => by
      dsimp only [pkrBytesMergeSpec, prostBytesMergeVecDeserSpec, Deser2State.Heap]
      apply pure_sepConj_elim_left; rintro ⟨h0, h1, h2⟩
      exact pure_sepConj_intro_left ⟨h0, h1, h2, by unfold FILE_CAP at hcap; omega, by omega, by omega,
        fun _ _ hm_eq => (hstep_ok hs_rest (mergeBytes_some_len_add hm_eq) (by omega) (by omega)).1⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [pkrBytesMergeSpec, prostBytesMergeVecDeserSpec]; rw [E.m_block, E.m_heap]
      cases hm_eq : mergeBytes wt rest with
      | some p =>
        obtain ⟨valBs, nextBs⟩ := p; dsimp only
        have hinv' := (hstep_ok hs_rest (mergeBytes_some_len_add hm_eq)
          (paFloor := E.physMin + 4081344) (saFloor := E.slotsMin + 300) (by omega) (by omega)).2
        apply pure_sepConj_elim_left; intro hx0
        refine Entails.trans ?_ (sepExists_intro _ (stepOf s valBs.length))
        rw [hcap_eq, hheap_eq]
        exact pure_sepConj_intro_left ⟨hx0, hinv', fun _ _ => by rw [hother_eq]⟩ Entails.rfl
      | none =>
        dsimp only
        refine sepExists_elim fun pa => sepExists_elim fun sa => pure_sepConj_elim_left fun ⟨hpa, hsa⟩ => ?_
        refine Entails.trans ?_ (sepExists_intro _ pa)
        refine Entails.trans ?_ (sepExists_intro _ sa)
        exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl)
    (prost_bytes_merge_vec_deser_atom_ok E.hplM E.muslDeps E.auxvPtr E.pairs E.randPtr E.rand16 E.secureByte E.γ
      wt vecPtr bufPtrPtr slicePtr restPtr E.dqSlice oldBs rest
      (capOf s) s.gid0 60 1900096 1108 (E.physMin + 4081344) (E.slotsMin + 300)
      s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc
      E.hpl E.hcodecs E.halloc E.hrt E.hm E.hwire E.hwireMod E.hwireCtx E.hslowCode E.hslowSym E.hslowVen)

private noncomputable def pkrDeserBackend {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (E : PkrDeserEnv (onExit := onExit) (pl := pl) ctx) :
    PkrLoopBackend ctx E.m E.dqSlice E.physMin E.slotsMin E.stackCap where
  State := Deser2State
  Inv := Deser2State.Inv
  inv_shrink := fun hs hle => Deser2State.inv_shrink hs hle
  Heap := fun s => s.Heap E.γ pl (E.physMin + 4081344) (E.slotsMin + 300)
  Field1Own := fun p s bs => RustVecU8CapOwn (MallocngBlock E.γ) p .full s.c1 bs
  Field2Own := fun p s bs => RustVecU8CapOwn (MallocngBlock E.γ) p .full s.c2 bs
  field1_to_own := fun _ _ _ => rustVecU8CapOwn_to_own
  field2_to_own := fun _ _ _ => rustVecU8CapOwn_to_own
  exit_ok_heap := fun s _ => E.exit_heap_pack s E.physMin E.slotsMin (by omega) (by omega)
  exit_err_heap := fun s _ _ _ => E.exit_heap_pack s (E.physMin + 2200000) (E.slotsMin + 36) (by omega) (by omega)
  bytes_merge_1 := pkrDeser_bytes_merge E Deser2State.c1 Deser2State.c2 Deser2State.step1
    (fun hs ha hp hsa => Deser2State.step1_ok hs ha hp hsa) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  bytes_merge_2 := pkrDeser_bytes_merge E Deser2State.c2 Deser2State.c1 Deser2State.step2
    (fun hs ha hp hsa => Deser2State.step2_ok hs ha hp hsa) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  int32_merge := fun s _ wt valPtr bufPtrPtr slicePtr restPtr oldVal rest _ hcap _ => by
    have hm72 := m72_phys_eq; have hms72 : mallocSlotsCost 72 ≤ 64 := by unfold mallocSlotsCost; decide
    refine AbiCallOk.conseq E.sub_stacks.2.1
      (fun _ => by
        dsimp only [pkrInt32MergeSpec, prostInt32MergeSpec, Deser2State.Heap]; rw [deserGuardHeap_ok]
        apply pure_sepConj_elim_left; rintro ⟨h0, h1, h2, h3⟩
        exact pure_sepConj_intro_left ⟨h0, h1, h2, h3, by unfold FILE_CAP at hcap; omega, Nat.le_refl _, hms72⟩ Entails.rfl)
      (fun _ _ => by
        dsimp only [pkrInt32MergeSpec, prostInt32MergeSpec, Deser2State.Heap]
        cases mergeVarintField wt rest with
        | some p => obtain ⟨_, _⟩ := p; dsimp only; rw [deserGuardHeap_ok]; exact Entails.rfl
        | none =>
          dsimp only; rw [deserGuardHeap_err, E.m_block, E.m_heap]; repeat rw [← Carbon.sepConj_assoc]
          exact Entails.trans (lift_deser_err (pLo := E.physMin + 2200000) (sLo := E.slotsMin + 36) (by omega) (by omega))
            (Carbon.sepExists_mono fun _ => Carbon.sepExists_mono fun _ => by sep_perm))
      (prost_int32_merge_deser_ok E.hplM E.muslDeps E.auxvPtr E.pairs E.randPtr E.rand16 E.secureByte E.γ
        s.gid0 60 1900096 1108 (E.physMin + 4081344) (E.slotsMin + 300)
        s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc
        wt valPtr bufPtrPtr slicePtr restPtr E.dqSlice oldVal rest (by omega) (by omega)
        E.hpl E.hcodecs E.halloc E.hrt E.hm E.hwire E.hwireMod E.hwireCtx E.hslowCode E.hslowSym E.hslowVen)
  skip_field := fun s _ wt tag32 bufPtrPtr slicePtr restPtr rest _ hcap _ => by
    have hm72 := m72_phys_eq; have hms72 : mallocSlotsCost 72 ≤ 64 := by unfold mallocSlotsCost; decide
    refine AbiCallOk.conseq E.sub_stacks.2.2.1
      (fun _ => by
        dsimp only [pkrSkipFieldSpec, prostSkipFieldSpec, Deser2State.Heap]; rw [deserGuardHeap_ok]
        apply pure_sepConj_elim_left; rintro ⟨h0, h1, h2, h3⟩
        exact pure_sepConj_intro_left ⟨h0, h1, h2, h3, by decide, by unfold FILE_CAP at hcap; omega, Nat.le_refl _, hms72⟩ Entails.rfl)
      (fun _ _ => by
        dsimp only [pkrSkipFieldSpec, prostSkipFieldSpec, Deser2State.Heap]
        cases skipField (2 * rest.length + 2) 100 tag32.toNat wt rest with
        | some _ => dsimp only; rw [deserGuardHeap_ok]; exact Entails.rfl
        | none =>
          dsimp only; rw [deserGuardHeap_err, E.m_block, E.m_heap]; repeat rw [← Carbon.sepConj_assoc]
          exact Entails.trans (lift_deser_err (pLo := E.physMin) (sLo := E.slotsMin) (by omega) (by omega))
            (Carbon.sepExists_mono fun _ => Carbon.sepExists_mono fun _ => by sep_perm))
      (prost_skip_field_deser_ok E.hplM E.muslDeps E.auxvPtr E.pairs E.randPtr E.rand16 E.secureByte E.γ
        s.gid0 60 1900096 1108 (E.physMin + 4081344) (E.slotsMin + 300)
        s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc
        wt tag32 100 bufPtrPtr slicePtr restPtr E.dqSlice rest (by omega) (by omega)
        E.hpl E.hcodecs E.halloc E.hrt E.hm E.hwire E.hwireMod E.hwireCtx E.hslowCode E.hslowSym E.hslowVen)
  decode_varint_slice := fun s _ sretPtr curPtr curBs _ _ hcap hcond _ => by
    have hm72 := m72_phys_eq; have hms72 : mallocSlotsCost 72 ≤ 64 := by unfold mallocSlotsCost; decide
    refine AbiCallOk.conseq E.sub_stacks.1
      (fun _ => by
        dsimp only [pkrDecodeVarintSliceSpec, decodeVarintSliceSpec, Deser2State.Heap]; rw [deserGuardHeap_ok]
        apply pure_sepConj_elim_left; rintro ⟨h0, h1, h2, h3, h4⟩
        exact pure_sepConj_intro_left ⟨h0, h1, h2, hcond, by unfold FILE_CAP at hcap; omega, h3, h4, Nat.le_refl _, hms72⟩ Entails.rfl)
      (fun _ _ => by
        dsimp only [pkrDecodeVarintSliceSpec, decodeVarintSliceSpec, Deser2State.Heap]
        cases decodeVarint curBs with
        | some p => obtain ⟨_, _⟩ := p; dsimp only; rw [deserGuardHeap_ok]; exact Entails.rfl
        | none =>
          dsimp only; rw [deserGuardHeap_err, E.m_block, E.m_heap]
          refine sepExists_elim fun boxPtr => sepExists_elim fun pad8 => pure_sepConj_elim_left fun hpad8 => ?_
          refine Entails.trans ?_ (sepExists_intro _ boxPtr)
          refine Entails.trans ?_ (sepExists_intro _ pad8); repeat rw [← Carbon.sepConj_assoc]
          exact Entails.trans (lift_deser_err (pLo := E.physMin) (sLo := E.slotsMin) (by omega) (by omega))
            (Carbon.sepExists_mono fun _ => Carbon.sepExists_mono fun _ =>
              pure_sepConj_elim_left fun ⟨hpa, hsa⟩ => pure_sepConj_intro_left ⟨hpad8, hpa, hsa⟩ (by sep_perm)))
      (decode_varint_slice_deser_ok E.hplM E.muslDeps E.auxvPtr E.pairs E.randPtr E.rand16 E.secureByte E.γ
        s.gid0 60 1900096 1108 (E.physMin + 4081344) (E.slotsMin + 300)
        s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc
        sretPtr curPtr E.dqSlice curBs (by omega) (by omega)
        E.hpl E.hcodecs E.halloc E.hrt E.hm E.hwire E.hwireMod E.hwireCtx E.hslowCode E.hslowSym E.hslowVen)
  decode_varint_slow := fun s _ outerPtr slicePtr curPtr curBs _ _ hcap _ => by
    have hm72 := m72_phys_eq
    refine AbiCallOk.conseq E.sub_stacks.2.2.2
      (fun _ => by
        dsimp only [pkrDecodeVarintSlowSpec, decodeVarintSlowCallSpec, Deser2State.Heap]
        apply pure_sepConj_elim_left; rintro ⟨h0, h1⟩
        exact pure_sepConj_intro_left ⟨h0, by unfold FILE_CAP at hcap; omega, h1⟩ Entails.rfl)
      (fun _ _ => by
        dsimp only [pkrDecodeVarintSlowSpec, decodeVarintSlowCallSpec, DecodeVarintSlowPost, Deser2State.Heap]
        cases varintSlow curBs with
        | some p => obtain ⟨_, _⟩ := p; exact Entails.rfl
        | none =>
          dsimp only; rw [E.m_block, E.m_heap]; repeat rw [← Carbon.sepConj_assoc]
          refine entails_pull_exists fun padBs => ?_
          rw [Carbon.sepConj_comm, Carbon.sepConj_assoc]
          refine pure_sepConj_elim_left fun ⟨hx0, hpad⟩ => ?_
          refine Entails.trans ?_ (sepExists_intro _ padBs); rw [Carbon.sepConj_comm, ← Carbon.sepConj_assoc]
          exact Entails.trans (lift_deser_err (pLo := E.physMin) (sLo := E.slotsMin) (by omega) (by omega))
            (Carbon.sepExists_mono fun _ => Carbon.sepExists_mono fun _ =>
              pure_sepConj_elim_left fun ⟨hpa, hsa⟩ => pure_sepConj_intro_left ⟨hx0, hpad, hpa, hsa⟩ (by sep_perm)))
      (decode_varint_slow_deser_ok E.hplM E.muslDeps E.auxvPtr E.pairs E.randPtr E.rand16 E.secureByte E.γ
        s.gid0 60 1900096 1108 (E.physMin + 4081344) (E.slotsMin + 300)
        s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc
        outerPtr slicePtr curPtr .full E.dqSlice curBs (by omega) (by omega)
        E.hpl E.hcodecs E.halloc E.hrt E.hm E.hwire E.hwireMod E.hwireCtx E.hslowCode E.hslowSym E.hslowVen)

/-! ## 2. Top-Level Pooled `P043` `PreKeyRecord::deserialize` Contracts -/

theorem pre_key_record_deserialize_pool_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpn : KEY_CODEC_POOL_PHYS ≤ physNeed) (hsn : KEY_CODEC_POOL_SLOTS ≤ slotsNeed)
    (hst : 208 + prostDecodeSubStack
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hwire : ProtocolExtWire onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hslowCode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (hslowSym : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id := by decide)
    (hslowVen : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none := by decide) :
    let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    AbiCallOk onExit (pl.atomAddr preKeyRecordDeserializeAtom.id) ctx
      (preKeyRecordDeserializeSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  intro m
  let E : PkrDeserEnv (onExit := onExit) (pl := pl) ctx :=
    ⟨hplM, muslDeps, auxvPtr, pairs, randPtr, rand16, secureByte, γ, dqSlice,
      physAvail - physNeed, slotsAvail - slotsNeed, stackNeed, hst,
      hpl, halloc, hcodecs, hrt, hm, hwire, hwireMod, hwireCtx, hslowCode, hslowSym, hslowVen⟩
  refine pre_key_record_deserialize_gen_atom_ok (pkrDeserBackend E) sretPtr slicePtr bs hst ?_
    hpl halloc hcodecs hrt hm hwire
  intro sp0 hsp208_bd hpa_need hsa_need hbs_cap
  have hv_empty : ∀ p : BitVec 64, p.toNat + 24 ≤ 2 ^ 64 →
      (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗ ptsToU64 (p + 16#64) .full 0#64) ⊢
      RustVecU8CapOwn (MallocngBlock γ) p .full 0 [] := fun p hp24 => by
    simpa using pack_rustVecU8CapOwn (MallocngBlock γ) p 1#64 0 [] hp24
      (Nat.le_refl 0) (by decide) (by decide) (by decide)
  have hv1 := hv_empty (sp0 + 48#64) (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 48 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : sp0.toNat + 48 < 2 ^ 64)]; omega)
  have hv2 := hv_empty (sp0 + 72#64) (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 72 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : sp0.toNat + 72 < 2 ^ 64)]; omega)
  rw [show (sp0 + 48#64) + 8#64 = sp0 + 56#64 by rw [BitVec.add_assoc]; rfl,
      show (sp0 + 48#64) + 16#64 = sp0 + 64#64 by rw [BitVec.add_assoc]; rfl] at hv1
  rw [show (sp0 + 72#64) + 8#64 = sp0 + 80#64 by rw [BitVec.add_assoc]; rfl,
      show (sp0 + 72#64) + 16#64 = sp0 + 88#64 by rw [BitVec.add_assoc]; rfl] at hv2
  have hent := enter_deser2 γ pl (physAvail := physAvail) (slotsAvail := slotsAvail)
    (paFloor := (physAvail - physNeed) + 4081344) (saFloor := (slotsAvail - slotsNeed) + 300)
    (by unfold KEY_CODEC_POOL_PHYS at hpn; omega)
    (by unfold KEY_CODEC_POOL_SLOTS at hsn; omega)
  have hhp : m.Heap physAvail slotsAvail = MallocngHeapPAt .gib2 Gib2IfacePred γ pl physAvail slotsAvail := rfl
  rw [hhp]; sep_rw [hv1]; sep_rw [hv2]; sep_rw [hent]; rw [Carbon.sepExists_sepConj_left]
  refine sepExists_elim fun gid0 => ?_
  refine Entails.trans ?_ (sepExists_intro _ (Deser2State.init gid0))
  refine pure_sepConj_intro_left (Deser2State.init_inv gid0 (by unfold FILE_CAP at hbs_cap; omega)) ?_
  dsimp only [pkrDeserBackend, E, Deser2State.init]; sep_perm

theorem pre_key_record_deserialize_pool_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpn : KEY_CODEC_POOL_PHYS ≤ physNeed) (hsn : KEY_CODEC_POOL_SLOTS ≤ slotsNeed)
    (hst : 208 + prostDecodeSubStack
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hwire : ProtocolExtWire onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hslowCode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (hslowSym : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id := by decide)
    (hslowVen : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none := by decide) :
    let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    AbiCallOk onExit (pl.symAddr preKeyRecordDeserializeSym) ctx
      (preKeyRecordDeserializeSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  intro m
  rw [show preKeyRecordDeserializeSym =
      "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord11deserialize" from rfl,
    hpl.sym_43]
  exact pre_key_record_deserialize_pool_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed stackNeed
    hpn hsn hst hpl halloc hcodecs hrt hm hwire hwireMod hwireCtx hslowCode hslowSym hslowVen

/-- Direct-postcondition `AbiSpec` matching `Cli.StoresSpecs.preKeyRecordDeserializeSpec` at
`stackNeed := 32768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))`
and arbitrary `(physNeed, slotsNeed)`. -/
@[expose] def preKeyRecordDeserializeDirectSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed : Nat) : AbiSpec where
  stackNeed := 32768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length ≤ FILE_CAP ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 56 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    PreKeyRecordResultOwn m.Block sretPtr (PreKeyRecord.deserialize bs) ∗
    ptsTo slicePtr dqSlice bs ∗
    m.Heap (physAvail - physNeed) (slotsAvail - slotsNeed)

@[simp] theorem preKeyRecordDeserializeDirectSpec_frameX16 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (pa sa pn sn : Nat) :
    (preKeyRecordDeserializeDirectSpec m sretPtr slicePtr dq bs pa sa pn sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem preKeyRecordDeserializeDirectSpec_frameX30 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (pa sa pn sn : Nat) :
    (preKeyRecordDeserializeDirectSpec m sretPtr slicePtr dq bs pa sa pn sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem pre_key_record_deserialize_pool_32k_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed : Nat)
    (hpn : KEY_CODEC_POOL_PHYS ≤ physNeed) (hsn : KEY_CODEC_POOL_SLOTS ≤ slotsNeed)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hwire : ProtocolExtWire onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hslowCode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (hslowSym : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id := by decide)
    (hslowVen : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none := by decide) :
    let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    AbiCallOk onExit (pl.symAddr preKeyRecordDeserializeSym) ctx
      (preKeyRecordDeserializeDirectSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail physNeed slotsNeed) := by
  intro m
  have hst : 208 + prostDecodeSubStack m ≤
      32768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) := by
    unfold prostDecodeSubStack; simp only [Nat.max_def]; split <;> split <;> split <;> omega
  have hok := pre_key_record_deserialize_pool_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed _
    hpn hsn hst hpl halloc hcodecs hrt hm hwire hwireMod hwireCtx hslowCode hslowSym hslowVen
  dsimp only at hok
  refine AbiCallOk.conseq
    (spec := preKeyRecordDeserializeSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed _)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_) hok
  dsimp only [preKeyRecordDeserializeSpec, preKeyRecordDeserializeDirectSpec]
  refine sepExists_elim fun pa => sepExists_elim fun sa => pure_sepConj_elim_left fun ⟨hpa, hsa⟩ => ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (m.Heap_mono hpa hsa))

end LibsignalBinary.Proofs.Protocol.PoolAlloc4g
