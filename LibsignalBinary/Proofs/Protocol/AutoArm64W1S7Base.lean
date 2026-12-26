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
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord6d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c3b -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.SessionMerge1
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
import LibsignalBinary.Proofs.Protocol.SessionMerge4a
import LibsignalBinary.Proofs.Protocol.SessionMerge
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c2a

/-!
# Pooled `.gib2` `DeserHeap0` Instances of `ProtoMergeEnv` & `RecordDeserEnv` (`Protocol.AutoArm64W1S7Base`)

Instantiates `AutoArm64W1S7Defs.ProtoMergeEnv` and `SessionRecord6d.RecordDeserEnv` over the
amortized `.gib2` `DeserHeap0` / `DeserErr` pool (`PoolAlloc5c1` / `PoolAlloc5c3`), proving exact
cost alignment with `PoolAlloc5a.recordPoolDecodePhys` / `100 * recordPoolDecodeSlots64`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Base

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent Dfrac Entails
  GName ptsTo ptsToU64 ptsToUninit regsOwn Reaches
  sepConj_comm sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (MallocngPlacement MallocngIface MallocngBlock mkMallocngIfaceGib2)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey mergeBytes)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolSessionCoreCtx ProtocolMergedRoCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn ProstDecodeErr0Own)
open LibsignalBinary.Proofs.Protocol.AllocGrow (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (
  PROTO_LEN_CAP varintErrPhys varintErrSlots emptyMessageKey emptyChain
  mergeInt32 mergeUint64 skipUnknownAt mergeBytes_some_drop
  mergeMessageKeyField mergeChainField
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (
  suffix_of_drop_k drop_chain cursor_chain_ptr ptsTo_split_at_drop
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ProtocolMergeExtDeps)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (
  subDecodeVarintSliceSpec sub_decode_varint_slice_ok
  subDecodeVarintSlowSpec sub_decode_varint_slow_ok
  subInt32MergeSpec sub_int32_merge_ok
  subUint64MergeSpec sub_uint64_merge_ok
  subSkipFieldSpec sub_skip_field_ok
)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (FILE_CAP mergeRecordField)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  genLoopCost genDelimitedCost genLoopCost_congr genDelimitedCost_congr
  exactVecCap ChainCapMode
  uSubDecodeVarintSliceSpec uSubDecodeVarintSlowSpec
  uSubInt32MergeSpec uSubUint64MergeSpec uSubBytesMergeSpec uSubSkipFieldSpec
  uGrow104FreshSpec uGrow104GrowSpec ProtoMergeEnv
)
open LibsignalBinary.Proofs.Protocol.SessionMerge4a (uSessionStructureMergeFieldSpec)
open LibsignalBinary.Proofs.Protocol.SessionMerge (session_structure_merge_field_unified_ok)
open LibsignalBinary.Proofs.Protocol.SessionRecord6d (
  uSsMergeField99Spec uGrow24FreshSpec uGrow24ReallocSpec RecordDeserEnv
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (
  freshVecCap poolAllocPhys bytesMergePoolPhys bytesMergePoolSlots64
  grow104FreshPoolPhys grow104FreshPoolSlots64 grow104AnyPoolPhys grow104AnyPoolSlots64
  grow24AnyPoolPhys grow24AnyPoolSlots64 loopPoolCost delimitedPoolCost
  mkPoolFieldPhys mkPoolFieldSlots64 ckPoolFieldPhys ckPoolFieldSlots64
  chainFreshFieldPhys chainFreshFieldSlots64 chainAnyFieldPhys chainAnyFieldSlots64
  ppkPoolFieldPhys ppkPoolFieldSlots64 pkbPoolFieldPhys pkbPoolFieldSlots64
  ssPoolFieldPhys ssPoolFieldSlots64 recordPoolFieldPhys recordPoolFieldSlots64
  recordPoolDecodePhys recordPoolDecodeSlots64
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (
  poolAllocSlots6400 poolAllocSlots6400_le_100_mul_of_ge127
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (
  DeserHeap0 deserHeap0_mono deserHeap0_lend deserPoolHeap_absorb
  exit_deserPoolHeap exit_deserHeap0 mkDeserPoolIface
  mkDeserPoolIface_block mkDeserPoolIface_heap mkDeserPoolIface_ctx
  mkDeserPoolIface_mallocStackNeed mkDeserPoolIface_reallocStackNeed mkDeserPoolIface_freeStackNeed
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c2a (
  growOneElemPoolFreshSpec growOneElemPoolGrowSpec
  grow_one_chain_pool_fresh_sym_ok grow_one_chain_pool_grow_sym_ok
  grow_one_vec_u8_pool_fresh_sym_ok grow_one_vec_u8_pool_realloc_sym_ok
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c3 (
  DeserErr deserPoolHeap_to_err deserErr_mono deserErr_lend
  mallocPhysCost_128_le varintErr_le prostBytesMergePoolSpec
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c3b (DeserExtDeps prost_bytes_merge_pool_atom_ok)

/-! ## 1. Pure Cost-Model & Tier Arithmetic Helpers -/

private theorem exactVecCap_eq_freshVecCap : ∀ n : Nat, exactVecCap n = freshVecCap n
  | 0 => rfl
  | n + 1 => by simp only [exactVecCap, freshVecCap, exactVecCap_eq_freshVecCap n]

private theorem genLoopCost_scale {S : Type}
    (mf : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    (fc : S → Nat → WireType → List (BitVec 8) → Nat) (k targetRem : Nat) :
    ∀ (fuel : Nat) (st : S) (bs : List (BitVec 8)),
      genLoopCost mf (fun s t w b => k * fc s t w b) 0 targetRem fuel st bs =
        k * loopPoolCost mf fc targetRem fuel st bs
  | 0, _, _ => by simp [genLoopCost, loopPoolCost]
  | fuel + 1, st, bs => by
    simp only [genLoopCost, loopPoolCost]
    split
    · split <;> simp
    · cases decodeKey bs with
      | none => simp
      | some p =>
        rcases p with ⟨⟨tag, wt⟩, bs1⟩; simp only [Nat.zero_add]
        cases mf st tag wt bs1 with
        | none => simp
        | some q =>
          rcases q with ⟨st', bs2⟩; dsimp only
          rw [genLoopCost_scale mf fc k targetRem fuel st' bs2, ← Nat.mul_add]

private theorem genDelimitedCost_scale {S : Type}
    (mf : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    (fc : S → Nat → WireType → List (BitVec 8) → Nat)
    (k : Nat) (wt : WireType) (init : S) (bs : List (BitVec 8)) :
    genDelimitedCost mf (fun s t w b => k * fc s t w b) 0 wt init bs =
      k * delimitedPoolCost mf fc wt init bs := by
  unfold genDelimitedCost delimitedPoolCost; simp only [Nat.zero_add]
  split
  · cases decodeVarint bs with
    | none => simp
    | some p =>
      rcases p with ⟨subLen, bs1⟩; dsimp only
      split
      · simp
      · exact genLoopCost_scale mf fc k _ _ init bs1
  · simp

private theorem genDelimitedCost_eq_pool {S : Type}
    (mf : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    (fc1 fc2 : S → Nat → WireType → List (BitVec 8) → Nat)
    (h : ∀ s t w b, fc1 s t w b = fc2 s t w b) (wt : WireType) (init : S) (bs : List (BitVec 8)) :
    genDelimitedCost mf fc1 0 wt init bs = delimitedPoolCost mf fc2 wt init bs := by
  have h1 : ∀ s t w b, fc1 s t w b = 1 * fc2 s t w b := fun s t w b => by rw [Nat.one_mul, h]
  simpa only [Nat.one_mul] using
    (genDelimitedCost_congr mf h1 0 wt init bs).trans (genDelimitedCost_scale mf fc2 1 wt init bs)

private theorem genDelimitedCost_eq_pool100 {S : Type}
    (mf : S → Nat → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    (fc1 fc2 : S → Nat → WireType → List (BitVec 8) → Nat)
    (h : ∀ s t w b, fc1 s t w b = 100 * fc2 s t w b) (wt : WireType) (init : S) (bs : List (BitVec 8)) :
    genDelimitedCost mf fc1 0 wt init bs = 100 * delimitedPoolCost mf fc2 wt init bs :=
  (genDelimitedCost_congr mf h 0 wt init bs).trans (genDelimitedCost_scale mf fc2 100 wt init bs)

@[expose] def deserTierBP : Nat → Nat | 0 => 2200000 | 1 => 3400000 | _ => 4600000
@[expose] def deserTierBS : Nat → Nat | 0 => 68 | 1 => 104 | _ => 140

@[expose] def grow104ModePoolP : ChainCapMode → Nat → Nat
  | .fresh, n => grow104FreshPoolPhys n | .any, n => grow104AnyPoolPhys n

@[expose] def grow104ModePoolS : ChainCapMode → Nat → Nat
  | .fresh, n => 100 * grow104FreshPoolSlots64 n | .any, n => 100 * grow104AnyPoolSlots64 n

private theorem deserTier_mono {t1 t2 : Nat} (h : t1 ≤ t2) :
    deserTierBP t1 ≤ deserTierBP t2 ∧ deserTierBS t1 ≤ deserTierBS t2 := by
  match t1, t2 with
  | 0, 0 | 0, 1 | 0, _ + 2 | 1, 1 | 1, _ + 2 | _ + 2, _ + 2 => simp only [deserTierBP, deserTierBS]; omega
  | 1, 0 | _ + 2, 0 | _ + 2, 1 => omega

private theorem deserTier_step {t1 t2 : Nat} (hlt : t1 < t2) (ht2 : t2 ≤ 2) :
    deserTierBP t1 + 1200000 ≤ deserTierBP t2 ∧ deserTierBS t1 + 36 ≤ deserTierBS t2 ∧
    deserTierBP t1 + 1200000 ≤ 9400000 ∧ deserTierBS t1 + 36 ≤ 196 := by
  match t1, t2 with
  | 0, 1 | 0, 2 | 1, 2 => decide
  | _, 0 | 0, _ + 3 | 1, 1 | 1, _ + 3 | _ + 2, _ + 1 => omega

private theorem deserTier_le2 (t : Nat) : deserTierBP t ≤ 4600000 ∧ deserTierBS t ≤ 140 := by
  match t with | 0 | 1 | _ + 2 => simp only [deserTierBP, deserTierBS]; omega

private theorem err_cushion_bounds :
    mallocPhysCost 72 + mallocPhysCost 128 ≤ 2400000 ∧ mallocSlotsCost 72 + mallocSlotsCost 128 ≤ 72 ∧
    mallocPhysCost 128 ≤ 1200000 ∧ mallocSlotsCost 128 ≤ 40 := by decide

private theorem grow104_pool_bounds {mode : ChainCapMode} {oldCap : Nat}
    (_h1 : 1 ≤ oldCap) (hfc : oldCap < FILE_CAP)
    (hf : mode = .fresh → oldCap = exactVecCap oldCap) :
    104 * rawVecGrowOneCap oldCap ≤ 2 ^ 30 ∧
    poolAllocPhys (104 * rawVecGrowOneCap oldCap) = grow104ModePoolP mode oldCap ∧
    poolAllocSlots6400 (104 * rawVecGrowOneCap oldCap) = grow104ModePoolS mode oldCap := by
  have hfcap : FILE_CAP = 2097152 := rfl
  have hmax_eq : (2 * oldCap).max 4 = Nat.max 4 (2 * oldCap) := Nat.max_comm (2 * oldCap) 4
  have hge4 : 4 ≤ (2 * oldCap).max 4 := Nat.le_max_right _ _
  have hle_nc : (2 * oldCap).max 4 ≤ 2 * 2097152 := by rw [Nat.max_le]; omega
  have h30 : (2 : Nat) ^ 30 = 1073741824 := rfl
  have hslots := poolAllocSlots6400_le_100_mul_of_ge127
    (show 127 ≤ 104 * rawVecGrowOneCap oldCap by dsimp only [rawVecGrowOneCap]; omega)
  dsimp only [rawVecGrowOneCap] at hslots ⊢
  refine ⟨by omega, ?_, ?_⟩
  · cases mode with
    | any => rw [grow104ModePoolP, grow104AnyPoolPhys, hmax_eq]
    | fresh =>
      have heq := (hf rfl).trans (exactVecCap_eq_freshVecCap oldCap)
      rw [grow104ModePoolP, grow104FreshPoolPhys]
      split
      · rw [hmax_eq]
      · contradiction
  · cases mode with
    | any => rw [hslots, grow104ModePoolS, grow104AnyPoolSlots64, hmax_eq]
    | fresh =>
      have heq := (hf rfl).trans (exactVecCap_eq_freshVecCap oldCap)
      rw [hslots, grow104ModePoolS, grow104FreshPoolSlots64]
      split
      · rw [hmax_eq]
      · contradiction

private theorem grow24_pool_bounds {len : Nat} (hlen : len ≤ FILE_CAP) :
    poolAllocPhys 96 = grow24AnyPoolPhys 0 ∧ poolAllocSlots6400 96 ≤ 100 * grow24AnyPoolSlots64 0 ∧
    (1 ≤ len → 24 * rawVecGrowOneCap len ≤ 2 ^ 30 ∧
      poolAllocPhys (24 * rawVecGrowOneCap len) = grow24AnyPoolPhys len ∧
      poolAllocSlots6400 (24 * rawVecGrowOneCap len) ≤ 100 * grow24AnyPoolSlots64 len) := by
  have hfcap : FILE_CAP = 2097152 := rfl
  refine ⟨rfl, by decide, fun h1 => ?_⟩
  dsimp only [rawVecGrowOneCap, grow24AnyPoolPhys, grow24AnyPoolSlots64]
  have hmax_eq : (2 * len).max 4 = Nat.max 4 (2 * len) := Nat.max_comm (2 * len) 4
  have hle_nc : (2 * len).max 4 ≤ 2 * 2097152 := by rw [Nat.max_le]; omega
  have h30 : (2 : Nat) ^ 30 = 1073741824 := rfl
  refine ⟨by omega, by rw [hmax_eq], ?_⟩
  rw [hmax_eq]
  match len with
  | 0 => omega
  | 1 | 2 => decide
  | n + 3 =>
    have hge127 : 127 ≤ 24 * Nat.max 4 (2 * (n + 3)) := by
      have : 2 * (n + 3) ≤ Nat.max 4 (2 * (n + 3)) := Nat.le_max_right _ _; omega
    exact Nat.le_of_eq (poolAllocSlots6400_le_100_mul_of_ge127 hge127)

/-! ## 2. Consequence & Pooled Combinators -/

private theorem reaches_pre_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {cap : Nat} {P : Prop} {Rest : SepProp}
    {post : BitVec 64 → SepProp}
    (h : P → Reaches onExit pc (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ Rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (⌜P⌝ ∗ Rest)) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left h)

private theorem abiCallOk_conseq_pure {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {s1 s2 : AbiSpec} (hsn : s1.stackNeed ≤ s2.stackNeed)
    (hok : AbiCallOk onExit entry ctx s1)
    (himp : ∀ rb, ∃ φ : Prop, (s2.pre rb ⊢ ⌜φ⌝ ∗ s2.pre rb) ∧
      (φ → (s2.pre rb ⊢ s1.pre rb) ∧ (∀ rb', s1.post rb rb' ⊢ s2.post rb rb'))) :
    AbiCallOk onExit entry ctx s2 := by
  intro rb cap hsp hle
  obtain ⟨φ, hdup, hrest⟩ := himp rb
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hdup)))
      (by sep_perm : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (⌜φ⌝ ∗ s2.pre rb)) ⊢
        ⌜φ⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ s2.pre rb)))
    (Reaches.pure_left fun hφ => ?_)
  obtain ⟨hpre, hpost⟩ := hrest hφ
  exact Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hpre)))
    (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb')))))
    (hok rb cap hsp (Nat.le_trans hsn hle))

private theorem pack_mheap_ex {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {pa1 sa1 pa2 sa2 : Nat} (hp : pa1 ≤ pa2) (hs : sa1 ≤ sa2) :
    m.Heap pa2 sa2 ⊢ ∃ₛ pa sa : Nat, ⌜pa1 ≤ pa ∧ sa1 ≤ sa⌝ ∗ m.Heap pa sa :=
  Entails.trans (pure_sepConj_intro_left ⟨hp, hs⟩ Entails.rfl)
    (Entails.trans (sepExists_intro (fun sa => ⌜pa1 ≤ pa2 ∧ sa1 ≤ sa⌝ ∗ m.Heap pa2 sa) sa2)
      (sepExists_intro (fun pa => ∃ₛ sa : Nat, ⌜pa1 ≤ pa ∧ sa1 ≤ sa⌝ ∗ m.Heap pa sa) pa2))

/-! ## 3. Pooled `ProtoMergeEnv.ofDeserHeap0` & `RecordDeserEnv.ofDeserHeap0` -/

section PoolEnv

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] (hd : DeserExtDeps onExit pl ctx)
  (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
  (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
  (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
  (gid0 ma0 m0 paFloor saFloor : Nat)
  (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
  (hrt : ctx ⊢ RuntimeLoadedCtx pl)
  (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)

private abbrev pIface (bP bS pa sa : Nat) :=
  mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor bP bS pa sa

include hd hplM muslDeps auxvPtr pairs randPtr rand16 secureByte hpl halloc hrt hm in
private theorem enter_err_heap_aux {paCur saCur targetTier : Nat}
    {pc : BitVec 64} {Pre P : SepProp} {post : BitVec 64 → SepProp}
    (hextract : Pre ⊢ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor paCur saCur ∗ P)
    (hk : ∀ (mErr : MallocngIface onExit pl) (paE saE paFloorE saFloorE : Nat),
      mErr.Block = MallocngBlock γ →
      mErr.mallocStackNeed = 4880 → mErr.reallocStackNeed = 4960 → mErr.freeStackNeed = 1680 →
      ProtocolMergeExtDeps onExit pl ctx mErr → (ctx ⊢ mErr.Ctx) →
      paFloorE + mallocPhysCost 72 + mallocPhysCost 128 ≤ paE →
      saFloorE + mallocSlotsCost 72 + mallocSlotsCost 128 ≤ saE →
      (∀ paF saF, paFloorE ≤ paF → saFloorE ≤ saF →
        mErr.Heap paF saF ⊢ DeserErr γ pl gid0 ma0 m0 paFloor saFloor (deserTierBP targetTier) (deserTierBS targetTier)) →
      Reaches onExit pc (P ∗ mErr.Heap paE saE) post) :
    Reaches onExit pc Pre post := by
  have ⟨hvp, hvs⟩ := varintErr_le
  refine Reaches.mono_pre
    (Entails.trans hextract (Entails.trans (sepConj_mono_left _
      (deserHeap0_lend γ pl (bPhys := 2200000) (bSlots := 68) (by decide) (by decide)))
      (Entails.of_eq (sepConj_comm _ _)))) ?_
  exact hk (pIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor 2200000 68 paCur saCur)
    2200000 68 0 0 (mkDeserPoolIface_block ..) (mkDeserPoolIface_mallocStackNeed ..)
    (mkDeserPoolIface_reallocStackNeed ..) (mkDeserPoolIface_freeStackNeed ..)
    (hd.mergeExtDeps hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor 2200000 68 paCur saCur hpl halloc hrt hm)
    (by rw [mkDeserPoolIface_ctx]; exact hm)
    (by unfold varintErrPhys at hvp; omega) (by unfold varintErrSlots at hvs; omega)
    (fun _ _ _ _ => by
      rw [mkDeserPoolIface_heap]
      exact deserPoolHeap_to_err γ pl (deserTier_mono (Nat.zero_le targetTier)).1 (deserTier_mono (Nat.zero_le targetTier)).2)

include hd hplM muslDeps auxvPtr pairs randPtr rand16 secureByte hpl halloc hrt hm in
private theorem enter_err_tier_aux {srcTier targetTier addP addS : Nat}
    (hcapP : deserTierBP srcTier + addP ≤ 9400000) (hcapS : deserTierBS srcTier + addS ≤ 196)
    (hstepP : deserTierBP srcTier + addP ≤ deserTierBP targetTier)
    (hstepS : deserTierBS srcTier + addS ≤ deserTierBS targetTier)
    {pc : BitVec 64} {Pre P : SepProp} {post : BitVec 64 → SepProp}
    (hextract : Pre ⊢ DeserErr γ pl gid0 ma0 m0 paFloor saFloor (deserTierBP srcTier) (deserTierBS srcTier) ∗ P)
    (hk : ∀ (mErr : MallocngIface onExit pl),
      mErr.Block = MallocngBlock γ →
      mErr.mallocStackNeed = 4880 → mErr.reallocStackNeed = 4960 → mErr.freeStackNeed = 1680 →
      ProtocolMergeExtDeps onExit pl ctx mErr → (ctx ⊢ mErr.Ctx) →
      (∀ paF saF, 0 ≤ paF → 0 ≤ saF →
        mErr.Heap paF saF ⊢ DeserErr γ pl gid0 ma0 m0 paFloor saFloor (deserTierBP targetTier) (deserTierBS targetTier)) →
      Reaches onExit pc (P ∗ mErr.Heap addP addS) post) :
    Reaches onExit pc Pre post := by
  refine Reaches.mono_pre (Entails.trans hextract (sepConj_mono_left _
    (deserErr_lend γ pl (maxBP := deserTierBP srcTier) (maxBS := deserTierBS srcTier)
      (addP := addP) (addS := addS) hcapP hcapS))) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bP => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bS => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hbP, hbS⟩ => ?_
  refine Reaches.mono_pre (Entails.of_eq (sepConj_comm _ _)) ?_
  exact hk (pIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor bP bS 0 0)
    (mkDeserPoolIface_block ..) (mkDeserPoolIface_mallocStackNeed ..)
    (mkDeserPoolIface_reallocStackNeed ..) (mkDeserPoolIface_freeStackNeed ..)
    (hd.mergeExtDeps hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor bP bS 0 0 hpl halloc hrt hm)
    (by rw [mkDeserPoolIface_ctx]; exact hm)
    (fun _ _ _ _ => by rw [mkDeserPoolIface_heap]; exact deserPoolHeap_to_err γ pl (by omega) (by omega))

private theorem pool_lend_2200 (pa sa : Nat) :
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor pa sa ⊢
      (pIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor 2200000 68 pa sa).Heap 2200000 68 := by
  rw [mkDeserPoolIface_heap]
  exact deserHeap0_lend γ pl (bPhys := 2200000) (bSlots := 68) (by decide) (by decide)

private theorem pool_absorb_2200 (pa sa : Nat) :
    (pIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor 2200000 68 pa sa).Heap 2200000 68 ⊢
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor pa sa := by
  rw [mkDeserPoolIface_heap]
  exact deserPoolHeap_absorb γ pl (Nat.le_refl 2200000) (Nat.le_refl 68)

private theorem pool_to_err_2200 (pa sa remP remS : Nat) :
    (pIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor 2200000 68 pa sa).Heap remP remS ⊢
      DeserErr γ pl gid0 ma0 m0 paFloor saFloor 2200000 68 := by
  rw [mkDeserPoolIface_heap]
  exact deserPoolHeap_to_err γ pl (Nat.le_refl 2200000) (Nat.le_refl 68)

/-- Instantiates `ProtoMergeEnv` over the `.gib2` pooled `DeserHeap0` / `DeserErr` envelope. -/
def ProtoMergeEnv.ofDeserHeap0 : ProtoMergeEnv onExit pl ctx where
  Heap := DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
  Block := MallocngBlock γ
  ErrHeap := fun t _ _ => DeserErr γ pl gid0 ma0 m0 paFloor saFloor (deserTierBP t) (deserTierBS t)
  mallocStackNeed := 4880
  reallocStackNeed := 4960
  freeStackNeed := 1680
  lenCap := FILE_CAP
  lenCap_le := by decide
  errP := 0
  errS := 0
  errPushP := 0
  errPushS := 0
  err72P := 0
  err72S := 0
  err_sum_eq := ⟨rfl, rfl⟩
  bytesP := bytesMergePoolPhys
  bytesS := fun wt bs => 100 * bytesMergePoolSlots64 wt bs
  grow104P := grow104ModePoolP
  grow104S := grow104ModePoolS
  Heap_mono := fun hp hs => deserHeap0_mono γ pl hp hs
  ErrHeap_mono := fun ht _ _ => deserErr_mono γ pl (deserTier_mono ht).1 (deserTier_mono ht).2
  enter_err72_from_heap := fun _ _ _ _ _ _ _ hextract hk =>
    enter_err_heap_aux hd hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor hpl halloc hrt hm hextract
      fun mErr paE saE paFloorE saFloorE hB hM hR hF hext hmE hpa hsa hpost =>
        hk mErr paE saE paFloorE saFloorE hB hM hR hF hext hmE (by omega) (by omega) hpost
  enter_err_from_heap := fun _ _ _ _ _ _ _ hextract hk =>
    enter_err_heap_aux hd hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor hpl halloc hrt hm hextract hk
  enter_err_from_tier := fun hlt ht2 _ _ _ _ _ _ hextract hk => by
    obtain ⟨hsP, hsS, hcP, hcS⟩ := deserTier_step hlt ht2
    have ⟨h128p, h128s⟩ := mallocPhysCost_128_le
    exact enter_err_tier_aux hd hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor hpl halloc hrt hm
      hcP hcS hsP hsS hextract fun mErr hB hM hR hF hext hmE hpost =>
        hk mErr 1200000 36 0 0 hB hM hR hF hext hmE (by omega) (by omega) hpost
  enter_err_no_alloc := fun {srcTier _ _ _ _ _} hle _ _ _ _ _ _ _ hextract hk => by
    have ⟨hbP, hbS⟩ := deserTier_le2 srcTier; have ⟨hmP, hmS⟩ := deserTier_mono hle
    exact enter_err_tier_aux hd hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor hpl halloc hrt hm
      (by omega) (by omega) (by omega) (by omega) hextract fun mErr hB hM hR hF hext hmE hpost =>
        hk mErr 0 0 0 0 hB hM hR hF hext hmE (Nat.le_refl _) (Nat.le_refl _) hpost
  sub_decode_varint_slice_ok := fun sretPtr dataPtr dq bs cur pa sa => by
    let hp := hd.prostPrimitives hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor 2200000 68 pa sa hpl halloc hrt hm
    obtain ⟨hvp, hvs⟩ := varintErr_le
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
      (sub_decode_varint_slice_ok hp sretPtr dataPtr dq bs cur 2200000 68)
    · dsimp only [subDecodeVarintSliceSpec, uSubDecodeVarintSliceSpec]
      rw [mkDeserPoolIface_mallocStackNeed]
    · dsimp only [uSubDecodeVarintSliceSpec, subDecodeVarintSliceSpec]
      refine pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _⟩ =>
        pure_sepConj_intro_left ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, hvp, hvs⟩ ?_
      sep_rw [pool_lend_2200 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor pa sa]; sep_perm
    · dsimp only [subDecodeVarintSliceSpec, uSubDecodeVarintSliceSpec]; rw [mkDeserPoolIface_block]
      cases decodeVarint cur with
      | some p =>
        rcases p with ⟨_, _⟩; dsimp only
        sep_rw [pool_absorb_2200 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor pa sa]; sep_perm
      | none =>
        dsimp only [deserTierBP, deserTierBS]; refine sepExists_mono fun _ => sepExists_mono fun _ => ?_
        sep_rw [pool_to_err_2200 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor pa sa]; sep_perm
  sub_decode_varint_slow_ok := fun bufPtrPtr slicePtr dataPtr dq bs cur pa sa => by
    let hext := hd.mergeExtDeps hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor 2200000 68 pa sa hpl halloc hrt hm
    obtain ⟨hvp, hvs⟩ := varintErr_le
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
      (sub_decode_varint_slow_ok hext bufPtrPtr slicePtr dataPtr dq bs cur 2200000 68)
    · dsimp only [subDecodeVarintSlowSpec, uSubDecodeVarintSlowSpec]
      rw [mkDeserPoolIface_mallocStackNeed]
    · dsimp only [uSubDecodeVarintSlowSpec, subDecodeVarintSlowSpec]
      refine pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, _, _⟩ =>
        pure_sepConj_intro_left ⟨h0, h1, h2, h3, h4, hvp, hvs⟩ ?_
      sep_rw [pool_lend_2200 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor pa sa]; sep_perm
    · dsimp only [subDecodeVarintSlowSpec, uSubDecodeVarintSlowSpec]; rw [mkDeserPoolIface_block]
      cases decodeVarint cur with
      | some p =>
        rcases p with ⟨_, _⟩; dsimp only
        sep_rw [pool_absorb_2200 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor pa sa]; sep_perm
      | none =>
        dsimp only [deserTierBP, deserTierBS]
        sep_rw [pool_to_err_2200 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor pa sa]; sep_perm
  sub_int32_merge_ok := fun wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs cur pa sa => by
    let hp := hd.prostPrimitives hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor 2200000 68 pa sa hpl halloc hrt hm
    obtain ⟨hvp, hvs⟩ := varintErr_le
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
      (sub_int32_merge_ok hp wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs cur 2200000 68)
    · dsimp only [subInt32MergeSpec, uSubInt32MergeSpec]
      rw [mkDeserPoolIface_mallocStackNeed]
    · dsimp only [uSubInt32MergeSpec, subInt32MergeSpec]
      refine pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, _, _⟩ =>
        pure_sepConj_intro_left ⟨h0, h1, h2, h3, h4, h5, h6, h7, hvp, hvs⟩ ?_
      sep_rw [pool_lend_2200 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor pa sa]; sep_perm
    · dsimp only [subInt32MergeSpec, uSubInt32MergeSpec]; rw [mkDeserPoolIface_block]
      cases mergeInt32 wt cur with
      | some p =>
        rcases p with ⟨_, _⟩; dsimp only
        sep_rw [pool_absorb_2200 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor pa sa]; sep_perm
      | none =>
        dsimp only [deserTierBP, deserTierBS]
        sep_rw [pool_to_err_2200 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor pa sa]; sep_perm
  sub_uint64_merge_ok := fun wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs cur pa sa => by
    let hp := hd.prostPrimitives hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor 2200000 68 pa sa hpl halloc hrt hm
    obtain ⟨hvp, hvs⟩ := varintErr_le
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
      (sub_uint64_merge_ok hp wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs cur 2200000 68)
    · dsimp only [subUint64MergeSpec, uSubUint64MergeSpec]
      rw [mkDeserPoolIface_mallocStackNeed]
    · dsimp only [uSubUint64MergeSpec, subUint64MergeSpec]
      refine pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, _, _⟩ =>
        pure_sepConj_intro_left ⟨h0, h1, h2, h3, h4, h5, h6, h7, hvp, hvs⟩ ?_
      sep_rw [pool_lend_2200 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor pa sa]; sep_perm
    · dsimp only [subUint64MergeSpec, uSubUint64MergeSpec]; rw [mkDeserPoolIface_block]
      cases mergeUint64 wt cur with
      | some p =>
        rcases p with ⟨_, _⟩; dsimp only
        sep_rw [pool_absorb_2200 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor pa sa]; sep_perm
      | none =>
        dsimp only [deserTierBP, deserTierBS]
        sep_rw [pool_to_err_2200 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor pa sa]; sep_perm
  sub_bytes_merge_ok := fun wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa => by
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    let pref := ptsTo dataPtr dq (bs.take (bs.length - cur.length))
    intro rb cap hsp hle
    unfold uSubBytesMergeSpec at hle ⊢; dsimp only at hle ⊢
    refine reaches_pre_pure fun ⟨hx0, hx1, hx2, hcur_le, hdrop, hbs_cap, hbnd, hpa, hsa⟩ => ?_
    have hc_val : PROTO_LEN_CAP = 67108864 := rfl
    have hbs_lt64 : bs.length < 2 ^ 64 := by omega
    have hsplit := ptsTo_split_at_drop (dq := dq) hbnd hcur_le hdrop
    refine Reaches.conseq
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))))
      (AbiCallOk.frame pref
        (prost_bytes_merge_pool_atom_ok hd hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          wt vecPtr bufPtrPtr slicePtr curPtr dq oldBs cur gid0 ma0 m0 paFloor saFloor pa sa hpl halloc hrt hm)
        rb cap hsp (Nat.le_trans (by dsimp [AbiSpec.frame, prostBytesMergePoolSpec, AutoArm64W1S7Defs.uAllocStack]; decide) hle))
    · dsimp only [AbiSpec.frame, prostBytesMergePoolSpec, pref]; rw [hsplit]
      have hp : (RustVecU8Own (MallocngBlock γ) vecPtr .full oldBs ∗ ProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ∗
          (ptsTo dataPtr dq (bs.take (bs.length - cur.length)) ∗ ptsTo curPtr dq cur) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor pa sa) =
        ((RustVecU8Own (MallocngBlock γ) vecPtr .full oldBs ∗ ProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ∗
            ptsTo curPtr dq cur ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor pa sa) ∗ pref) := by sep_perm
      rw [hp]
      exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hx0, hx1, hx2, Nat.le_trans hcur_le hbs_cap, hpa, hsa⟩ Entails.rfl)
    · dsimp only [AbiSpec.frame, prostBytesMergePoolSpec, pref]
      cases hm_res : mergeBytes wt cur with
      | some p =>
        rcases p with ⟨valBs, cur'⟩; dsimp only
        obtain ⟨k, _, hkl, hc'⟩ := mergeBytes_some_drop hm_res
        obtain ⟨hc'_le, hc'_drop⟩ := suffix_of_drop_k hkl hc'
        obtain ⟨hbs'_le, hbs'_drop⟩ := drop_chain hcur_le hdrop hc'_le hc'_drop
        rw [cursor_chain_ptr dataPtr hbs_lt64 hcur_le hc'_le, sepConj_assoc]
        refine pure_sepConj_elim_left fun hr0 => pure_sepConj_intro_left ⟨hr0, hbs'_le, hbs'_drop⟩ ?_
        rw [hsplit]; dsimp only [curPtr]; sep_frame
      | none =>
        dsimp only [deserTierBP, deserTierBS]
        sep_rw [deserErr_mono γ pl (by decide : 1200000 ≤ 2200000) (by decide : 36 ≤ 68)]
        rw [hsplit]; dsimp only [curPtr]; sep_frame
  sub_skip_field_ok := fun wt tag subDepth bufPtrPtr slicePtr dataPtr dq bs cur pa sa => by
    let hp := hd.prostPrimitives hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor 2200000 68 pa sa hpl halloc hrt hm
    obtain ⟨hvp, hvs⟩ := varintErr_le
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
      (sub_skip_field_ok hp wt tag subDepth bufPtrPtr slicePtr dataPtr dq bs cur 2200000 68)
    · dsimp only [subSkipFieldSpec, uSubSkipFieldSpec]
      rw [mkDeserPoolIface_mallocStackNeed]
    · dsimp only [uSubSkipFieldSpec, subSkipFieldSpec]
      refine pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _⟩ =>
        pure_sepConj_intro_left ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hvp, hvs⟩ ?_
      sep_rw [pool_lend_2200 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor pa sa]; sep_perm
    · dsimp only [subSkipFieldSpec, uSubSkipFieldSpec]; rw [mkDeserPoolIface_block]
      cases skipUnknownAt subDepth tag wt cur with
      | some _ =>
        dsimp only
        sep_rw [pool_absorb_2200 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor pa sa]; sep_perm
      | none =>
        dsimp only [deserTierBP, deserTierBS]
        sep_rw [pool_to_err_2200 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor pa sa]; sep_perm
  grow_104_fresh_ok := fun mode selfPtr oldPtr pa sa => by
    have ⟨hgp, hgs⟩ : poolAllocPhys (104 * 4) = grow104ModePoolP mode 0 ∧
        poolAllocSlots6400 (104 * 4) = grow104ModePoolS mode 0 := by cases mode <;> exact ⟨rfl, by decide⟩
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
      (grow_one_chain_pool_fresh_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
        selfPtr oldPtr gid0 ma0 m0 paFloor saFloor pa sa hpl halloc hrt hm)
    · dsimp only [growOneElemPoolFreshSpec, uGrow104FreshSpec]; decide
    · dsimp only [uGrow104FreshSpec, growOneElemPoolFreshSpec]
      refine pure_sepConj_elim_left fun ⟨h0, h1, hp, hs⟩ =>
        pure_sepConj_intro_left ⟨h0, h1, by decide, by decide, hgp ▸ hp, hgs ▸ hs⟩ Entails.rfl
    · dsimp only [growOneElemPoolFreshSpec, uGrow104FreshSpec]; rw [hgp, hgs]; exact Entails.rfl
  grow_104_grow_ok := fun mode selfPtr oldPtr bs oldCap pa sa => by
    refine abiCallOk_conseq_pure
      (by dsimp [growOneElemPoolGrowSpec, uGrow104GrowSpec]; decide)
      (grow_one_chain_pool_grow_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
        selfPtr oldPtr bs oldCap gid0 ma0 m0 paFloor saFloor pa sa hpl halloc hrt hm)
      (fun _ => ⟨1 ≤ oldCap ∧ oldCap < FILE_CAP ∧ (mode = .fresh → oldCap = exactVecCap oldCap),
        pure_sepConj_elim_left fun h =>
          pure_sepConj_intro_left ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩ (pure_sepConj_intro_left h Entails.rfl),
        fun ⟨h1, hfc, hf⟩ => ?_⟩)
    obtain ⟨h30, hgp, hgs⟩ := grow104_pool_bounds h1 hfc hf
    refine ⟨?_, fun _ => by dsimp only [growOneElemPoolGrowSpec, uGrow104GrowSpec]; rw [hgp, hgs]; exact Entails.rfl⟩
    dsimp only [uGrow104GrowSpec, growOneElemPoolGrowSpec]
    exact pure_sepConj_elim_left fun ⟨h0, hsp, _, _, _, hop, hbs, hp, hs⟩ =>
      pure_sepConj_intro_left ⟨h0, hsp, h1, hop, hbs, by decide, h30, hgp ▸ hp, hgs ▸ hs⟩ Entails.rfl

private abbrev E0 := ProtoMergeEnv.ofDeserHeap0 hd hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
  gid0 ma0 m0 paFloor saFloor hpl halloc hrt hm

private theorem ofDeserHeap0_ssFieldP_eq (depth : Nat)
    (sd : ProtoSessionData) (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) :
    (E0 hd hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor hpl halloc hrt hm).ssFieldP depth sd tag wt bs =
      ssPoolFieldPhys depth sd tag wt bs := by
  let E := E0 hd hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor hpl halloc hrt hm
  have hmk : ∀ mk t w b, E.mkFieldP mk t w b = mkPoolFieldPhys mk t w b := fun _ t _ _ => by
    unfold ProtoMergeEnv.mkFieldP mkPoolFieldPhys; match t with | 2 | 3 | 4 | 5 => rfl | 0 | 1 | _ + 6 => rfl
  have hck : ∀ ck t w b, E.ckFieldP ck t w b = ckPoolFieldPhys ck t w b := fun _ t _ _ => by
    unfold ProtoMergeEnv.ckFieldP ckPoolFieldPhys; match t with | 2 => rfl | 0 | 1 | _ + 3 => rfl
  have hch : ∀ mode ch t w b, E.chainFieldP mode depth ch t w b =
      (match mode with | .fresh => chainFreshFieldPhys | .any => chainAnyFieldPhys) depth ch t w b := fun mode ch t w b => by
    cases mode <;> (unfold ProtoMergeEnv.chainFieldP chainFreshFieldPhys chainAnyFieldPhys; match t with
      | 1 | 2 | 0 | _ + 5 => rfl
      | 3 => exact genDelimitedCost_eq_pool _ _ _ hck w _ b
      | 4 => exact congrArg (· + _) (genDelimitedCost_eq_pool _ _ _ hmk w _ b))
  have hppk : ∀ p t w b, E.ppkFieldP p t w b = ppkPoolFieldPhys p t w b := fun _ t _ _ => by
    unfold ProtoMergeEnv.ppkFieldP ppkPoolFieldPhys; match t with | 2 => rfl | 0 | 1 | _ + 3 => rfl
  have hpkb : ∀ p t w b, E.pkbFieldP p t w b = pkbPoolFieldPhys p t w b := fun _ t _ _ => by
    unfold ProtoMergeEnv.pkbFieldP pkbPoolFieldPhys; match t with | 2 => rfl | 0 | 1 | _ + 3 => rfl
  change E.ssFieldP depth sd tag wt bs = _
  unfold ProtoMergeEnv.ssFieldP ProtoMergeEnv.chainMergeP ssPoolFieldPhys
  match tag with
  | 2 | 3 | 4 | 13 | 15 | 0 | 1 | 5 | 8 | 10 | 11 | 12 | _ + 16 => rfl
  | 6 => cases sd.senderChain with
    | none => exact genDelimitedCost_eq_pool _ _ _ (hch .fresh) wt _ bs
    | some _ => exact genDelimitedCost_eq_pool _ _ _ (hch .any) wt _ bs
  | 7 => exact congrArg (· + _) (genDelimitedCost_eq_pool _ _ _ (hch .fresh) wt _ bs)
  | 9 => exact genDelimitedCost_eq_pool _ _ _ hppk wt _ bs
  | 14 => exact genDelimitedCost_eq_pool _ _ _ hpkb wt _ bs

private theorem ofDeserHeap0_ssFieldS_eq (depth : Nat)
    (sd : ProtoSessionData) (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) :
    (E0 hd hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor hpl halloc hrt hm).ssFieldS depth sd tag wt bs =
      100 * ssPoolFieldSlots64 depth sd tag wt bs := by
  let E := E0 hd hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor hpl halloc hrt hm
  have hmk : ∀ mk t w b, E.mkFieldS mk t w b = 100 * mkPoolFieldSlots64 mk t w b := fun _ t _ _ => by
    unfold ProtoMergeEnv.mkFieldS mkPoolFieldSlots64; match t with | 2 | 3 | 4 | 5 => rfl | 0 | 1 | _ + 6 => rfl
  have hck : ∀ ck t w b, E.ckFieldS ck t w b = 100 * ckPoolFieldSlots64 ck t w b := fun _ t _ _ => by
    unfold ProtoMergeEnv.ckFieldS ckPoolFieldSlots64; match t with | 2 => rfl | 0 | 1 | _ + 3 => rfl
  have hch : ∀ mode ch t w b, E.chainFieldS mode depth ch t w b =
      100 * (match mode with | .fresh => chainFreshFieldSlots64 | .any => chainAnyFieldSlots64) depth ch t w b := fun mode ch t w b => by
    cases mode <;> (unfold ProtoMergeEnv.chainFieldS chainFreshFieldSlots64 chainAnyFieldSlots64; match t with
      | 1 | 2 | 0 | _ + 5 => rfl
      | 3 => exact genDelimitedCost_eq_pool100 _ _ _ hck w _ b
      | 4 =>
        have hsub := genDelimitedCost_eq_pool100 (mergeMessageKeyField (depth - 2)) E.mkFieldS mkPoolFieldSlots64 hmk w emptyMessageKey b
        change genDelimitedCost _ E.mkFieldS 0 w _ b + 100 * _ = 100 * (delimitedPoolCost _ mkPoolFieldSlots64 w _ b + _)
        rw [hsub, ← Nat.mul_add])
  have hppk : ∀ p t w b, E.ppkFieldS p t w b = 100 * ppkPoolFieldSlots64 p t w b := fun _ t _ _ => by
    unfold ProtoMergeEnv.ppkFieldS ppkPoolFieldSlots64; match t with | 2 => rfl | 0 | 1 | _ + 3 => rfl
  have hpkb : ∀ p t w b, E.pkbFieldS p t w b = 100 * pkbPoolFieldSlots64 p t w b := fun _ t _ _ => by
    unfold ProtoMergeEnv.pkbFieldS pkbPoolFieldSlots64; match t with | 2 => rfl | 0 | 1 | _ + 3 => rfl
  change E.ssFieldS depth sd tag wt bs = _
  unfold ProtoMergeEnv.ssFieldS ProtoMergeEnv.chainMergeS ssPoolFieldSlots64
  match tag with
  | 2 | 3 | 4 | 13 | 15 | 0 | 1 | 5 | 8 | 10 | 11 | 12 | _ + 16 => rfl
  | 6 => cases sd.senderChain with
    | none => exact genDelimitedCost_eq_pool100 _ _ _ (hch .fresh) wt _ bs
    | some _ => exact genDelimitedCost_eq_pool100 _ _ _ (hch .any) wt _ bs
  | 7 =>
    have hsub := genDelimitedCost_eq_pool100 (mergeChainField depth) (E.chainFieldS .fresh depth) (chainFreshFieldSlots64 depth) (hch .fresh) wt emptyChain bs
    change genDelimitedCost _ (E.chainFieldS .fresh depth) 0 wt _ bs + 100 * grow104AnyPoolSlots64 _ =
      100 * (delimitedPoolCost _ (chainFreshFieldSlots64 depth) wt _ bs + grow104AnyPoolSlots64 _)
    rw [hsub, ← Nat.mul_add]
  | 9 => exact genDelimitedCost_eq_pool100 _ _ _ hppk wt _ bs
  | 14 => exact genDelimitedCost_eq_pool100 _ _ _ hpkb wt _ bs

variable (hext_m : ProtocolMergeExtDeps onExit pl ctx
    (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
  (hsess : ctx ⊢ ProtocolSessionCoreCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl)

/-- Instantiates `RecordDeserEnv` over `.gib2` pooled `DeserHeap0` / `DeserErr`. -/
def RecordDeserEnv.ofDeserHeap0 :
    RecordDeserEnv onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) paFloor saFloor :=
  let E := E0 hd hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor hpl halloc hrt hm
  let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
  { Heap := DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor, ErrHeap := E.ErrHeap
    floorP := 0, floorS := 0, errP := 0, errS := 0, errPushP := 0, errPushS := 0
    err72P := 0, err72S := 0, err_sum_eq := ⟨rfl, rfl⟩
    ssP := E.ssFieldP 99, ssS := E.ssFieldS 99
    bytesP := bytesMergePoolPhys, bytesS := fun wt bs => 100 * bytesMergePoolSlots64 wt bs
    bytes_ge_err72 := fun _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
    grow24P := grow24AnyPoolPhys, grow24S := fun n => 100 * grow24AnyPoolSlots64 n
    hext_m := hext_m
    sub_decode_varint_slice_ok := E.sub_decode_varint_slice_ok
    sub_decode_varint_slow_ok := E.sub_decode_varint_slow_ok
    sub_bytes_merge_ok := E.sub_bytes_merge_ok
    sub_skip_field_ok := E.sub_skip_field_ok
    merge_field_ok := fun tag wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs pa sa => by
      refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
        (session_structure_merge_field_unified_ok E 99 tag wt selfPtr bufPtrPtr slicePtr dataPtr
          dq sd bs pa sa hpl halloc hd.codecs_ctx hsess hro hrt)
      · dsimp only [uSessionStructureMergeFieldSpec, uSsMergeField99Spec]
        rw [E.chainSubStack_eq_of_stacks m 99
          (VerifiedLibraries.Mallocng.mkMallocngIfaceGib2_mallocStackNeed ..)
          (VerifiedLibraries.Mallocng.mkMallocngIfaceGib2_reallocStackNeed ..)
          (VerifiedLibraries.Mallocng.mkMallocngIfaceGib2_freeStackNeed ..)]
      · dsimp only [uSsMergeField99Spec, uSessionStructureMergeFieldSpec]
        exact pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, htg1, htg29, hfc, hss, hpa, hsa⟩ =>
          pure_sepConj_intro_left ⟨h0, h1, h2, h3, h4, htg1, htg29, by decide, by decide, hfc, hss, hpa, hsa⟩ Entails.rfl
      · dsimp only [uSessionStructureMergeFieldSpec, uSsMergeField99Spec]
        cases SessionMerge1a.mergeSessionStructureField 99 sd tag wt bs <;> exact Entails.rfl
    grow_24_fresh_ok := fun selfPtr oldPtr pa sa => by
      obtain ⟨hgp, hgs, _⟩ := grow24_pool_bounds (Nat.zero_le FILE_CAP)
      refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
        (grow_one_vec_u8_pool_fresh_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          selfPtr oldPtr gid0 ma0 m0 paFloor saFloor pa sa hpl.runtime hrt hm)
      · dsimp only [growOneElemPoolFreshSpec, uGrow24FreshSpec]
        rw [VerifiedLibraries.Mallocng.mkMallocngIfaceGib2_mallocStackNeed]
      · dsimp only [uGrow24FreshSpec, growOneElemPoolFreshSpec]
        exact pure_sepConj_elim_left fun ⟨h0, _, _, h16, hp, hs⟩ =>
          pure_sepConj_intro_left ⟨h0, h16, by decide, by decide, hgp ▸ hp, Nat.le_trans hgs hs⟩ Entails.rfl
      · dsimp only [growOneElemPoolFreshSpec, uGrow24FreshSpec]
        refine sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))))
        exact deserHeap0_mono γ pl (by rw [hgp]) (Nat.sub_le_sub_left hgs sa)
    grow_24_realloc_ok := fun selfPtr oldPtr oldCap bs pa sa => by
      refine abiCallOk_conseq_pure
        (by dsimp [growOneElemPoolGrowSpec, uGrow24ReallocSpec]; decide)
        (grow_one_vec_u8_pool_realloc_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          selfPtr oldPtr bs oldCap gid0 ma0 m0 paFloor saFloor pa sa hpl.runtime hrt hm)
        (fun _ => ⟨0 < oldCap ∧ oldCap ≤ FILE_CAP,
          pure_sepConj_elim_left fun h =>
            pure_sepConj_intro_left ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩ (pure_sepConj_intro_left h Entails.rfl),
          fun ⟨hpos, hfc⟩ => ?_⟩)
      obtain ⟨_, _, hgrow⟩ := grow24_pool_bounds hfc; obtain ⟨h30, hgp, hgs⟩ := hgrow hpos
      refine ⟨?_, fun _ => ?_⟩
      · dsimp only [uGrow24ReallocSpec, growOneElemPoolGrowSpec]
        exact pure_sepConj_elim_left fun ⟨h0, _, _, h16, _, _, hop, hbs, hp, hs⟩ =>
          pure_sepConj_intro_left ⟨h0, h16, hpos, hop, hbs, by decide, h30, hgp ▸ hp, Nat.le_trans hgs hs⟩ Entails.rfl
      · dsimp only [growOneElemPoolGrowSpec, uGrow24ReallocSpec]
        refine sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))))
        exact deserHeap0_mono γ pl (by rw [hgp]) (Nat.sub_le_sub_left hgs sa)
    exit_ok := fun _ _ =>
      Entails.trans (exit_deserHeap0 γ pl gid0 ma0 m0 paFloor saFloor _ _)
        (pack_mheap_ex m (Nat.le_refl _) (Nat.le_refl _))
    exit_err_from_heap := fun _ _ =>
      have ⟨h72p, h72s, _, _⟩ := err_cushion_bounds
      Entails.trans (Entails.trans
          (deserHeap0_lend γ pl (bPhys := 2400000) (bSlots := 72) (by decide) (by decide))
          (exit_deserPoolHeap γ pl (by decide) (by decide)))
        (pack_mheap_ex m (by omega) (by omega))
    exit_err_from_tier := fun {t _ _} _ _ _ =>
      have ⟨_, _, h128p, h128s⟩ := err_cushion_bounds
      have ⟨hbp, hbs⟩ := deserTier_le2 t
      Entails.trans (Entails.trans
          (deserErr_lend γ pl (addP := 1200000) (addS := 40) (by omega) (by omega))
          (sepExists_elim fun _ => sepExists_elim fun _ =>
            pure_sepConj_elim_left fun ⟨hbP, hbS⟩ => exit_deserPoolHeap γ pl (by omega) (by omega)))
        (pack_mheap_ex m (by omega) (by omega)) }

theorem ofDeserHeap0_Heap :
    (RecordDeserEnv.ofDeserHeap0 hd hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 ma0 m0 paFloor saFloor hpl halloc hrt hm hext_m hsess hro).Heap =
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor := by rfl

theorem ofDeserHeap0_floorP :
    (RecordDeserEnv.ofDeserHeap0 hd hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 ma0 m0 paFloor saFloor hpl halloc hrt hm hext_m hsess hro).floorP = 0 := by rfl

theorem ofDeserHeap0_floorS :
    (RecordDeserEnv.ofDeserHeap0 hd hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 ma0 m0 paFloor saFloor hpl halloc hrt hm hext_m hsess hro).floorS = 0 := by rfl

theorem ofDeserHeap0_recordDecodeP_eq (bs : List (BitVec 8)) :
    (RecordDeserEnv.ofDeserHeap0 hd hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 ma0 m0 paFloor saFloor hpl halloc hrt hm hext_m hsess hro).recordDecodeP bs =
      recordPoolDecodePhys bs := by
  unfold RecordDeserEnv.recordDecodeP recordPoolDecodePhys
  have h1 := genLoopCost_scale mergeRecordField recordPoolFieldPhys 1 0 (bs.length + 1) ([], none) bs
  simp only [Nat.one_mul] at h1
  refine (genLoopCost_congr mergeRecordField (fun st tag wt b => ?_) 0 0 _ _ bs).trans h1
  unfold RecordDeserEnv.recordFieldP recordPoolFieldPhys; dsimp only [RecordDeserEnv.ofDeserHeap0]
  match tag with
  | 1 =>
    simp only [Nat.add_zero]
    exact genDelimitedCost_eq_pool _ _ _
      (ofDeserHeap0_ssFieldP_eq hd hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor hpl halloc hrt hm 99) wt _ b
  | 2 => simp only [Nat.add_zero]
  | 0 | _ + 3 => rfl

theorem ofDeserHeap0_recordDecodeS_eq (bs : List (BitVec 8)) :
    (RecordDeserEnv.ofDeserHeap0 hd hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 ma0 m0 paFloor saFloor hpl halloc hrt hm hext_m hsess hro).recordDecodeS bs =
      100 * recordPoolDecodeSlots64 bs := by
  unfold RecordDeserEnv.recordDecodeS recordPoolDecodeSlots64
  refine (genLoopCost_congr mergeRecordField (fun st tag wt b => ?_) 0 0 _ _ bs).trans
    (genLoopCost_scale mergeRecordField recordPoolFieldSlots64 100 0 _ _ bs)
  unfold RecordDeserEnv.recordFieldS recordPoolFieldSlots64; dsimp only [RecordDeserEnv.ofDeserHeap0]
  match tag with
  | 1 =>
    simp only [Nat.add_zero]
    exact genDelimitedCost_eq_pool100 _ _ _
      (ofDeserHeap0_ssFieldS_eq hd hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor hpl halloc hrt hm 99) wt _ b
  | 2 =>
    change 100 * bytesMergePoolSlots64 wt b + 100 * grow24AnyPoolSlots64 st.1.length + 0 =
      100 * (bytesMergePoolSlots64 wt b + grow24AnyPoolSlots64 st.1.length); omega
  | 0 | _ + 3 => rfl

end PoolEnv

end LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Base
