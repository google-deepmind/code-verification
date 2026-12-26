/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.SessionClone0
public import LibsignalBinary.Proofs.Protocol.SessionClone1
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import BugInjection.Proofs.Computational.Tier1a.MutantAtoms
import ProofLib.Arm64.V5
import GeneratedLean.VDec.BugV5Bug20MkCloneDecomp
import GeneratedLean.VDec.BugV5Bug20ChainCloneDecomp
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a

/-!
# `Natural/Bug20` `MessageKey::clone` & `Chain::clone` Proofs (`Bug20Clone`)

ProofLib V5 `0-sorry` `AbiCallOk` contracts for the two clone functions affected by
`Natural/Bug20` (where Rust outlines `MessageKey::clone` because both
`consume_message_key` and `Chain::clone` call it):
1. `bug20_mk_clone_ok` on `bug20MkCloneAtom` (`BugV5Bug20MkCloneDecomp`), producing
   both `ProtoMessageKeyTightOwn` (exact capacities `cap = len`) and
   `ProtoMessageKeyOwn`.
2. `bug20_chain_clone_ok` on `bug20ChainCloneAtom` (`BugV5Bug20ChainCloneDecomp`),
   matching `protoChainCloneCostSpec` with stack `352 + allocStackNeed`.

Zero `Protocol*Ctx` or `ProtocolPlacementCore` dependencies.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Tier1a.Bug20Clone

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec CodeAtomLoaded Dfrac Entails SepPersistent
  SepProp emp ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToUninit ptsToUninit_add
  ptsToUninit_zero ptsTo_append ptsTo_uninit_of_full pure_sepConj_elim_left
  pure_sepConj_intro_left sepConj_assoc sepConj_emp sepConj_mono_left
  sepConj_mono_right emp_sepConj sepExists_intro
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rustAllocSym rustNoAllocShimSpec rustNoAllocShimSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  OptProtoChainKeyOwn ProtoChainData ProtoChainKeyData ProtoChainOwn
  ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn RustVecU8Own
  VecProtoMessageKeyOwn vecNoneNicheWord
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  ClonedOptCkParts ClonedVecMkParts ClonedVecParts ProtoChainCloneBounded
  ProtoMessageKeyCloneBounded clonedVecParts_empty clonedVecParts_nonempty
  max_malloc_req_lt_pow63 memcpy_u8_pure mkClonePhysCost mkCloneSlotsCost
  mkSliceClonePhysCost mkSliceCloneSlotsCost ofNat64_add_one_ne_zero
  ofNat64_eq_zero_iff ofNat64_toNat optChainKeyClonePhysCost
  optChainKeyCloneSlotsCost pack_clonedOptCkParts pack_clonedVecMkParts
  pack_clonedVecParts pack_rustVecU8Src protoChainClonePhysCost
  protoChainCloneSlotsCost pure_eq_emp vecMkClonePhysCost vecMkCloneSlotsCost
  vecU8ClonePhysCost vecU8CloneSlotsCost ze64_trunc32
)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  unifiedRdlAllocSpec unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.SessionClone1 (
  chainCost mkCost mkSliceCost optCkCost protoChainCloneCostSpec vecMkCost
  vecU8Cost
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (
  protoMessageKeySliceOwn_append reloc_protoMessageKey
)
open BugInjection.Proofs.Computational.Tier1a.MutantAtoms (
  bug20ChainCloneAtom bug20MkCloneAtom bug20MkCloneRefId
)
open GeneratedLean.VDec.BugV5Bug20MkCloneDecomp (
  bug20MkClone_ccTable bug20MkClone_hints bug20MkClone_l2 bug20MkClone_lowerSoundWith
)
open GeneratedLean.VDec.BugV5Bug20ChainCloneDecomp (
  bug20ChainClone_ccTable bug20ChainClone_hints bug20ChainClone_l2
  bug20ChainClone_lowerSoundWith
)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5

attribute [local simp] unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30

/-! ## 1. Tight-Capacity Ownership Predicates & Specs -/

/-- Exact-capacity (`cap = bs.length`) `Vec<u8>` ownership produced by
`Vec<u8>::clone`. -/
@[expose] def RustVecU8TightOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ∃ₛ outBuf : BitVec 64,
    ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ (bs.length = 0 → outBuf = 1#64)⌝ ∗
    ptsToU64 ptr .full (BitVec.ofNat 64 bs.length) ∗
    ptsToU64 (ptr + 8#64) .full outBuf ∗
    ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    ClonedVecParts block outBuf bs

theorem rustVecU8TightOwn_to_own (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8TightOwn block ptr bs ⊢ RustVecU8Own block ptr .full bs := by
  unfold RustVecU8TightOwn
  refine AtomSep.sepExists_elim fun outBuf =>
    pure_sepConj_elim_left fun ⟨hptr, _⟩ => ?_
  exact pack_clonedVecParts (block := block) (hdrPtr := ptr) (outBuf := outBuf)
    (bs := bs) hptr

/-- Exact-capacity `ProtoMessageKey` ownership produced by `MessageKey::clone`. -/
@[expose] def ProtoMessageKeyTightOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (mk : ProtoMessageKeyData) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜ptr.toNat + 104 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
    RustVecU8TightOwn block ptr mk.cipherKey ∗
    RustVecU8TightOwn block (ptr + 24#64) mk.macKey ∗
    RustVecU8TightOwn block (ptr + 48#64) mk.iv ∗
    RustVecU8TightOwn block (ptr + 72#64) mk.seed ∗
    ptsToU32 (ptr + 96#64) .full mk.index ∗
    ptsTo (ptr + 100#64) .full pad

theorem protoMessageKeyTightOwn_to_own (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (mk : ProtoMessageKeyData) :
    ProtoMessageKeyTightOwn block ptr mk ⊢
      ProtoMessageKeyOwn block ptr .full mk := by
  unfold ProtoMessageKeyTightOwn ProtoMessageKeyOwn
  refine AtomSep.sepExists_elim fun pad =>
    pure_sepConj_elim_left fun ⟨hptr, hpad⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left ⟨hptr, hpad⟩ ?_
  sep_rw [rustVecU8TightOwn_to_own block ptr mk.cipherKey,
    rustVecU8TightOwn_to_own block (ptr + 24#64) mk.macKey,
    rustVecU8TightOwn_to_own block (ptr + 48#64) mk.iv,
    rustVecU8TightOwn_to_own block (ptr + 72#64) mk.seed]
  sep_perm

/-- Generalized-cost `AbiSpec` for `Bug20` `MessageKey::clone` (`x0 = dst`,
`x1 = src`, stack `112 + allocStackNeed`). -/
@[expose] def bug20MkCloneCostSpec (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (allocPhys allocSlots : Nat → Nat)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧
      sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
      ProtoMessageKeyCloneBounded mk ∧
      mkCost allocPhys mk ≤ physAvail ∧
      mkCost allocSlots mk ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 104 ∗
    ProtoMessageKeyOwn srcBlock srcPtr dq mk ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ProtoMessageKeyTightOwn dstBlock sretPtr mk ∗
    ProtoMessageKeyOwn srcBlock srcPtr dq mk ∗
    heap (physAvail - mkCost allocPhys mk) (slotsAvail - mkCost allocSlots mk)

#derive_abi_frames bug20MkCloneCostSpec

/-- Standard-cost `AbiSpec` for `Bug20` `MessageKey::clone`. -/
@[expose] def bug20MkCloneSpec (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec :=
  bug20MkCloneCostSpec heap dstBlock srcBlock mallocPhysCost mallocSlotsCost
    sretPtr srcPtr dq mk physAvail slotsAvail allocStackNeed

#derive_abi_frames bug20MkCloneSpec

/-- Standard-cost `AbiSpec` for `Bug20` `Chain::clone` (stack `352 + allocStackNeed`). -/
@[expose] def bug20ChainCloneSpec (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec :=
  protoChainCloneCostSpec heap dstBlock srcBlock
    protoChainClonePhysCost protoChainCloneSlotsCost
    sretPtr srcPtr dq ch physAvail slotsAvail allocStackNeed 352

#derive_abi_frames bug20ChainCloneSpec

/-! ## Shared V5 Helpers -/

private def allocV5Pre (heap : Nat → Nat → SepProp) (fP fS : Nat → Nat) (p : Nat × Nat) : List (BitVec 64) → SepProp
  | [req, align] => ⌜1 ≤ req.toNat ∧ req.toNat ≤ MAX_MALLOC_REQ ∧ align.toNat ≤ 16 ∧ align.toNat ≤ req.toNat ∧ fP req.toNat ≤ p.1 ∧ fS req.toNat ≤ p.2⌝ ∗ heap p.1 p.2
  | _ => ⌜False⌝

private def allocV5Post (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (fP fS : Nat → Nat) (p : Nat × Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [req, _], [ptr] => ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + req.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit ptr req.toNat ∗ block ptr req.toNat ∗ heap (p.1 - fP req.toNat) (p.2 - fS req.toNat)
  | _, _ => ⌜False⌝

private def memcpyV5Pre (dq : Dfrac) (bs : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [dst, src, n] => ⌜bs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst n.toNat ∗ ptsTo src dq bs
  | _ => ⌜False⌝

private def memcpyV5Post (dq : Dfrac) (bs : List (BitVec 8)) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, src, _], [ret] => ⌜ret = dst⌝ ∗ ptsTo dst .full bs ∗ ptsTo src dq bs
  | _, _ => ⌜False⌝

private theorem elim_pure_left_sep {φ : Prop} {A B Q : SepProp} (h : φ → (A ∗ B ⊢ Q)) :
    ((⌜φ⌝ ∗ A) ∗ B) ⊢ Q := by
  rw [sepConj_assoc]; exact pure_sepConj_elim_left h

private theorem alloc_u8_pure_v5 (fP fS : Nat → Nat) {n pa sa : Nat}
    (hpos : 1 ≤ n) (hmax : n ≤ MAX_MALLOC_REQ) (hpa : fP n ≤ pa) (hsa : fS n ≤ sa) :
    1 ≤ (BitVec.ofNat 64 n).toNat ∧ (BitVec.ofNat 64 n).toNat ≤ MAX_MALLOC_REQ ∧
    (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 n).toNat ∧
    fP (BitVec.ofNat 64 n).toNat ≤ pa ∧ fS (BitVec.ofNat 64 n).toNat ≤ sa := by
  have hlt := max_malloc_req_lt_pow63; rw [ofNat64_toNat (by omega)]
  exact ⟨hpos, hmax, by decide +kernel, hpos, hpa, hsa⟩

private theorem ofNat64_ne_zero {n : Nat} (h0 : n ≠ 0) (hlt : n < 2 ^ 64) : BitVec.ofNat 64 n ≠ 0#64 :=
  fun h => h0 ((ofNat64_eq_zero_iff hlt).mp (beq_iff_eq.mpr h))

private def srcVecBuf (srcBlock : BitVec 64 → Nat → SepProp) (dq : Dfrac) (cap : Nat)
    (buf : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  if cap = 0 then emp else
    ptsTo buf dq bs ∗ if dq = .full then ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ srcBlock buf cap else emp

private theorem pack_rustVecU8Tight (block : BitVec 64 → Nat → SepProp)
    (hdrPtr outBuf : BitVec 64) (bs : List (BitVec 8))
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (h0 : bs.length = 0 → outBuf = 1#64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (hdrPtr + 8#64) .full outBuf ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ClonedVecParts block outBuf bs) ⊢
    RustVecU8TightOwn block hdrPtr bs := by
  unfold RustVecU8TightOwn
  refine Entails.trans ?_ (sepExists_intro _ outBuf)
  exact pure_sepConj_intro_left ⟨hhdr, h0⟩ Entails.rfl

/-! ## 2. Proof of `bug20_mk_clone_ok` (`BugV5Bug20MkCloneDecomp`) -/

private def mkCloneSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rustNoAllocShimSym
  | 1 => pl.symAddr rustAllocSym
  | 2 => pl.symAddr "memcpy"
  | 3 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 4 => pl.atomAddr bug20MkCloneAtom.id
  | _ => 0#64

private def mkCloneStackOf (allocStackNeed : Nat) : SymId → Nat
  | 1 => allocStackNeed
  | 4 => 112 + allocStackNeed
  | _ => 0

private def mkCloneProg : MidProg :=
  MidProg.add MidProg.empty 4
    { fn := bug20MkClone_l2, cc := 0,
      abPred := FrameChunksAbLayout bug20MkClone_hints.frameSize bug20MkClone_hints.chunks }

private def mkCloneExt (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (dstBlock : BitVec 64 → Nat → SepProp) (allocPhys allocSlots : Nat → Nat)
    (dq : Dfrac) : Arm64EnvCtx :=
  (((Arm64EnvCtx.empty (mkCloneSymAddr pl) bug20MkClone_ccTable).withCall 0 1
      (mkV4GprSpec 1 0 0 (fun _ => emp) (fun _ _ => emp))).withCallFam 1 2
      (fun p : Nat × Nat => mkV4GprSpec 2 2 1 (allocV5Pre heap allocPhys allocSlots p)
        (allocV5Post heap dstBlock allocPhys allocSlots p))).withCallFam 2 3
      (fun bs : List (BitVec 8) => mkV4GprSpec 3 3 1 (memcpyV5Pre dq bs) (memcpyV5Post dq bs))

private theorem mkCloneExt_shim {pl : LinkPlacement} {heap : Nat → Nat → SepProp}
    {dstBlock : BitVec 64 → Nat → SepProp} {allocPhys allocSlots : Nat → Nat} {dq : Dfrac} :
    (mkCloneExt pl heap dstBlock allocPhys allocSlots dq).calls 0 1
      (mkV4GprSpec 1 0 0 (fun _ => emp) (fun _ _ => emp)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCall_self _ _ _ _))

private theorem mkCloneExt_alloc {pl : LinkPlacement} {heap : Nat → Nat → SepProp}
    {dstBlock : BitVec 64 → Nat → SepProp} {allocPhys allocSlots : Nat → Nat} {dq : Dfrac}
    (pa sa : Nat) :
    (mkCloneExt pl heap dstBlock allocPhys allocSlots dq).calls 1 2
      (mkV4GprSpec 2 2 1 (allocV5Pre heap allocPhys allocSlots (pa, sa))
        (allocV5Post heap dstBlock allocPhys allocSlots (pa, sa))) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ (pa, sa))

private theorem mkCloneExt_memcpy {pl : LinkPlacement} {heap : Nat → Nat → SepProp}
    {dstBlock : BitVec 64 → Nat → SepProp} {allocPhys allocSlots : Nat → Nat} {dq : Dfrac}
    (bs : List (BitVec 8)) :
    (mkCloneExt pl heap dstBlock allocPhys allocSlots dq).calls 2 3
      (mkV4GprSpec 3 3 1 (memcpyV5Pre dq bs) (memcpyV5Post dq bs)) :=
  Arm64EnvCtx.withCallFam_self _ _ _ _ bs

private def mkClonePost (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (allocPhys allocSlots : Nat → Nat) (sretPtr srcPtr : BitVec 64)
    (dq : Dfrac) (mk : ProtoMessageKeyData) (physAvail slotsAvail : Nat)
    (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rets =>
    |==> (midAllocaRes arm64V4Arch.logic bug20MkClone_l2.allocas ab ∗
      matchGprList 1 rets (fun _ =>
        ProtoMessageKeyTightOwn dstBlock sretPtr mk ∗
        ProtoMessageKeyOwn srcBlock srcPtr dq mk ∗
        heap (physAvail - mkCost allocPhys mk) (slotsAvail - mkCost allocSlots mk)))

private abbrev mkCloneCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (allocPhys allocSlots : Nat → Nat) (sretPtr srcPtr : BitVec 64)
    (dq : Dfrac) (mk : ProtoMessageKeyData) (physAvail slotsAvail : Nat)
    (ab : AllocaId → BitVec 64) : MidBlockCtx arm64V4Arch .erased :=
  { prog := mkCloneProg, ext := mkCloneExt pl heap dstBlock allocPhys allocSlots dq,
    cfg := { tlsBase := 0#64 }, onExit := fun o _ => onExit o, fn := bug20MkClone_l2, ab := ab,
    post := mkClonePost heap dstBlock srcBlock allocPhys allocSlots sretPtr srcPtr dq mk physAvail slotsAvail ab }

section MkCloneV5
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {heap : Nat → Nat → SepProp} {dstBlock srcBlock : BitVec 64 → Nat → SepProp}
  {allocPhys allocSlots : Nat → Nat} {sretPtr srcPtr : BitVec 64} {dq : Dfrac}
  {mk : ProtoMessageKeyData} {physAvail slotsAvail : Nat} {ab : AllocaId → BitVec 64}

private theorem mk_clone_blk13 (habBnd : (ab 0).toNat + 16 ≤ 2 ^ 64)
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (pad4 : List (BitVec 8)) (hpad4 : pad4.length = 4)
    (oC oM oI oS x0d : BitVec 64) (AbRes : SepProp)
    (hRec : AbRes ⊢ |==> ptsToUninit (ab 0) 16)
    (hoc0 : mk.cipherKey.length = 0 → oC = 1#64)
    (hom0 : mk.macKey.length = 0 → oM = 1#64)
    (hoi0 : mk.iv.length = 0 → oI = 1#64)
    (hos0 : mk.seed.length = 0 → oS = 1#64) :
    (ptsToUninit sretPtr 100 ∗ ptsTo (sretPtr + 100#64) .full pad4 ∗ AbRes ∗
     ClonedVecParts dstBlock oC mk.cipherKey ∗ ClonedVecParts dstBlock oM mk.macKey ∗
     ClonedVecParts dstBlock oI mk.iv ∗ ClonedVecParts dstBlock oS mk.seed ∗
     ProtoMessageKeyOwn srcBlock srcPtr dq mk ∗
     heap (physAvail - mkCost allocPhys mk) (slotsAvail - mkCost allocSlots mk)) ⊢
    (mkCloneCtx onExit pl heap dstBlock srcBlock allocPhys allocSlots sretPtr srcPtr dq mk physAvail slotsAvail ab).wpBlk 13
      [.int .w64 x0d, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 mk.cipherKey.length),
       .int .w64 oS, .int .w64 (BitVec.zeroExtend 64 mk.index), .int .w64 oC,
       .int .w64 (BitVec.ofNat 64 mk.macKey.length), .int .w64 (BitVec.ofNat 64 mk.iv.length),
       .int .w64 oM, .int .w64 (BitVec.ofNat 64 mk.seed.length), .int .w64 oI] := by
  prog_alloca_split sretPtr into [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4]
  prog_steps_block
  dsimp only [mkCloneCtx, mkClonePost, matchGprList, Val.encodeLE, Val.as64, Val.asInt]
  rw [show bug20MkClone_l2.allocas = [{ size := 16, align := 16 }] by rfl, midAllocaRes_singleton]
  change _ ⊢ |==> ((⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) ∗ _)
  rw [pure_eq_emp habBnd, emp_sepConj]
  have hp1 := pack_rustVecU8Tight dstBlock sretPtr oC mk.cipherKey (by omega) hoc0
  have hp2 := pack_rustVecU8Tight dstBlock (sretPtr + 24#64) oM mk.macKey (by bv_omega) hom0
  have hp3 := pack_rustVecU8Tight dstBlock (sretPtr + 48#64) oI mk.iv (by bv_omega) hoi0
  have hp4 := pack_rustVecU8Tight dstBlock (sretPtr + 72#64) oS mk.seed (by bv_omega) hos0
  have hpackOut : (RustVecU8TightOwn dstBlock sretPtr mk.cipherKey ∗
      RustVecU8TightOwn dstBlock (sretPtr + 24#64) mk.macKey ∗
      RustVecU8TightOwn dstBlock (sretPtr + 48#64) mk.iv ∗
      RustVecU8TightOwn dstBlock (sretPtr + 72#64) mk.seed ∗
      ptsToU32 (sretPtr + 96#64) .full mk.index ∗ ptsTo (sretPtr + 100#64) .full pad4) ⊢
      ProtoMessageKeyTightOwn dstBlock sretPtr mk := by
    dsimp only [ProtoMessageKeyTightOwn]
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    rw [pure_eq_emp ⟨hsret104, hpad4⟩, emp_sepConj]; sep_perm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp1 hp2 hp3 hp4
  simp only [↓reduceDIte]
  ipm enter as [hs88, hs80, hs72, hs64, hs56, hs48, hs40, hs32, hs24, hs16, hs8, hs0, hs96, hpad, hab, hc1, hc2, hc3, hc4, hsrc, hheap]
  ipm update hAlloca consuming hab by hRec; ipm update intro
  ipm have hv1 consuming [hs0, hs8, hs16, hc1] by hp1
  ipm have hv2 consuming [hs24, hs32, hs40, hc2] by hp2
  ipm have hv3 consuming [hs48, hs56, hs64, hc3] by hp3
  ipm have hv4 consuming [hs72, hs80, hs88, hc4] by hp4
  ipm have hout consuming [hv1, hv2, hv3, hv4, hs96, hpad] by hpackOut
  ipm frame!

private theorem mk_clone_seed {bs : BitVec 64} {cs pa sa : Nat}
    {pad4 : List (BitVec 8)} {oC oM oI x0s : BitVec 64} {SrcRest : SepProp}
    (habBnd : (ab 0).toNat + 16 ≤ 2 ^ 64) (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hpad4 : pad4.length = 4)
    (hmsMax : mk.seed.length ≤ MAX_MALLOC_REQ)
    (hles : mk.seed.length ≤ cs) (hbnds : bs.toNat + cs ≤ 2 ^ 64)
    (hpa : vecU8Cost allocPhys mk.seed ≤ pa) (hsa : vecU8Cost allocSlots mk.seed ≤ sa)
    (hpaF : pa - vecU8Cost allocPhys mk.seed = physAvail - mkCost allocPhys mk)
    (hsaF : sa - vecU8Cost allocSlots mk.seed = slotsAvail - mkCost allocSlots mk)
    (hoc0 : mk.cipherKey.length = 0 → oC = 1#64)
    (hom0 : mk.macKey.length = 0 → oM = 1#64)
    (hoi0 : mk.iv.length = 0 → oI = 1#64)
    (hpackSrc : (ptsToU64 (srcPtr + 80#64) dq bs ∗ srcVecBuf srcBlock dq cs bs mk.seed ∗ SrcRest) ⊢
      ProtoMessageKeyOwn srcBlock srcPtr dq mk) :
    (ptsToUninit sretPtr 100 ∗ ptsTo (sretPtr + 100#64) .full pad4 ∗ ptsToUninit (ab 0) 16 ∗
     ptsToU64 (srcPtr + 80#64) dq bs ∗ srcVecBuf srcBlock dq cs bs mk.seed ∗ SrcRest ∗
     ClonedVecParts dstBlock oC mk.cipherKey ∗ ClonedVecParts dstBlock oM mk.macKey ∗
     ClonedVecParts dstBlock oI mk.iv ∗ heap pa sa) ⊢
    (mkCloneCtx onExit pl heap dstBlock srcBlock allocPhys allocSlots sretPtr srcPtr dq mk physAvail slotsAvail ab).wpBlk
      (if mk.seed.length = 0 then 12 else 7)
      (if mk.seed.length = 0 then
        [.int .w64 x0s, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 mk.cipherKey.length),
         .int .w64 (BitVec.zeroExtend 64 mk.index), .int .w64 oC,
         .int .w64 (BitVec.ofNat 64 mk.macKey.length), .int .w64 (BitVec.ofNat 64 mk.iv.length),
         .int .w64 oM, .int .w64 (BitVec.ofNat 64 mk.seed.length), .int .w64 oI]
       else
        [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 mk.cipherKey.length), .int .w64 srcPtr,
         .int .w64 (BitVec.zeroExtend 64 mk.index), .int .w64 oC,
         .int .w64 (BitVec.ofNat 64 mk.macKey.length), .int .w64 (BitVec.ofNat 64 mk.iv.length),
         .int .w64 oM, .int .w64 (BitVec.ofNat 64 mk.seed.length), .int .w64 oI]) := by
  have hlt63 := max_malloc_req_lt_pow63
  by_cases hs0 : mk.seed.length = 0
  · simp only [hs0, ↓reduceIte]
    have hce : emp ⊢ ClonedVecParts dstBlock 1#64 mk.seed := (List.eq_nil_of_length_eq_zero hs0) ▸ clonedVecParts_empty dstBlock
    have hpE : physAvail - mkCost allocPhys mk = pa := by simp only [vecU8Cost, hs0, ↓reduceIte, Nat.sub_zero] at hpaF; omega
    have hsE : slotsAvail - mkCost allocSlots mk = sa := by simp only [vecU8Cost, hs0, ↓reduceIte, Nat.sub_zero] at hsaF; omega
    prog_steps_block
    have h13 := @mk_clone_blk13 onExit pl heap dstBlock srcBlock allocPhys allocSlots sretPtr srcPtr dq mk physAvail slotsAvail ab
      habBnd hsret104 pad4 hpad4 oC oM oI 1#64 x0s (ptsToUninit (ab 0) 16)
      (AtomSep.bupd_intro _) hoc0 hom0 hoi0 (fun _ => rfl)
    simp only [hs0] at h13
    refine Entails.trans ?_ h13
    rw [hpE, hsE, ← emp_sepConj (heap pa sa)]; sep_rw [hpackSrc, hce]; sep_perm
  · simp only [hs0, ↓reduceIte]; have hcs_ne : cs ≠ 0 := by omega
    prog_alloca_split (ab 0) into [8, 8]
    dsimp only [srcVecBuf]; simp only [hcs_ne, ↓reduceIte]
    prog_steps_block
    prog_ext_call! (mkCloneExt_shim (pl := pl) (heap := heap) (dstBlock := dstBlock) (allocPhys := allocPhys) (allocSlots := allocSlots) (dq := dq)) => _
    prog_steps_block
    prog_ext_call! (mkCloneExt_alloc (pl := pl) (heap := heap) (dstBlock := dstBlock) (allocPhys := allocPhys) (allocSlots := allocSlots) (dq := dq) pa sa) => oS
    · exact alloc_u8_pure_v5 allocPhys allocSlots (by omega) hmsMax
        (by dsimp only [vecU8Cost] at hpa; simp only [hs0, ↓reduceIte] at hpa; omega)
        (by dsimp only [vecU8Cost] at hsa; simp only [hs0, ↓reduceIte] at hsa; omega)
    change BitVec 64 at oS; refine elim_pure_left_sep fun ⟨hosNe, _, _, hosBnd⟩ => ?_
    prog_steps_block; prog_branch; prog_steps_block
    prog_ext_call! (mkCloneExt_memcpy (pl := pl) (heap := heap) (dstBlock := dstBlock) (allocPhys := allocPhys) (allocSlots := allocSlots) (dq := dq) mk.seed) => r0
    · rw [ofNat64_toNat (by omega)] at hosBnd; exact memcpy_u8_pure hmsMax hosBnd (by omega)
    change BitVec 64 at r0; refine elim_pure_left_sep fun _ => ?_
    rw [ofNat64_toNat (by omega)] at hosBnd ⊢
    prog_steps_block
    have hcp := clonedVecParts_nonempty (block := dstBlock) (outBuf := oS) hs0 (by omega) hosNe hosBnd
    have hRec : (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full oC) ⊢ |==> ptsToUninit (ab 0) 16 := by
      ipm enter as [h0, h8]; ipm update u8 consuming h8 by ProofLib.Arm64.V5.ptsToU64_to_uninit
      ipm update intro; ipm exit
      rw [ptsToUninit_add (addr := ab 0) (m := 8) (n := 8) (by decide +kernel)]; sep_cancel
    have hpE : physAvail - mkCost allocPhys mk = pa - allocPhys mk.seed.length := by
      simp only [vecU8Cost, hs0, ↓reduceIte] at hpaF; omega
    have hsE : slotsAvail - mkCost allocSlots mk = sa - allocSlots mk.seed.length := by
      simp only [vecU8Cost, hs0, ↓reduceIte] at hsaF; omega
    refine Entails.trans ?_ (mk_clone_blk13 habBnd hsret104 pad4 hpad4 oC oM oI oS r0
      (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full oC) hRec hoc0 hom0 hoi0 (fun h => absurd h hs0))
    rw [hpE, hsE]
    dsimp only [srcVecBuf] at hpackSrc; simp only [hcs_ne, ↓reduceIte] at hpackSrc
    dsimp only [Val.encodeLE, ptsToU64] at hRec ⊢
    sep_rw [hpackSrc, hcp]; sep_perm

private theorem mk_clone_iv {bi : BitVec 64} {ci pa sa : Nat}
    {oC oM x0i : BitVec 64} {Frame : SepProp}
    (hmiMax : mk.iv.length ≤ MAX_MALLOC_REQ) (hmsMax : mk.seed.length ≤ MAX_MALLOC_REQ)
    (hlei : mk.iv.length ≤ ci) (hbndi : bi.toNat + ci ≤ 2 ^ 64)
    (hpa : vecU8Cost allocPhys mk.iv ≤ pa) (hsa : vecU8Cost allocSlots mk.iv ≤ sa)
    (hseed : ∀ oI x0s, (mk.iv.length = 0 → oI = 1#64) →
      (ptsToU64 (srcPtr + 56#64) dq bi ∗ ptsToU64 (srcPtr + 88#64) dq (BitVec.ofNat 64 mk.seed.length) ∗
       srcVecBuf srcBlock dq ci bi mk.iv ∗ ClonedVecParts dstBlock oI mk.iv ∗
       heap (pa - vecU8Cost allocPhys mk.iv) (sa - vecU8Cost allocSlots mk.iv) ∗ Frame) ⊢
      (mkCloneCtx onExit pl heap dstBlock srcBlock allocPhys allocSlots sretPtr srcPtr dq mk physAvail slotsAvail ab).wpBlk
        (if mk.seed.length = 0 then 12 else 7)
        (if mk.seed.length = 0 then
          [.int .w64 x0s, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 mk.cipherKey.length),
           .int .w64 (BitVec.zeroExtend 64 mk.index), .int .w64 oC,
           .int .w64 (BitVec.ofNat 64 mk.macKey.length), .int .w64 (BitVec.ofNat 64 mk.iv.length),
           .int .w64 oM, .int .w64 (BitVec.ofNat 64 mk.seed.length), .int .w64 oI]
         else
          [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 mk.cipherKey.length), .int .w64 srcPtr,
           .int .w64 (BitVec.zeroExtend 64 mk.index), .int .w64 oC,
           .int .w64 (BitVec.ofNat 64 mk.macKey.length), .int .w64 (BitVec.ofNat 64 mk.iv.length),
           .int .w64 oM, .int .w64 (BitVec.ofNat 64 mk.seed.length), .int .w64 oI])) :
    (ptsToU64 (srcPtr + 56#64) dq bi ∗ ptsToU64 (srcPtr + 88#64) dq (BitVec.ofNat 64 mk.seed.length) ∗
     srcVecBuf srcBlock dq ci bi mk.iv ∗ heap pa sa ∗ Frame) ⊢
    (mkCloneCtx onExit pl heap dstBlock srcBlock allocPhys allocSlots sretPtr srcPtr dq mk physAvail slotsAvail ab).wpBlk
      (if mk.iv.length = 0 then 11 else 5)
      (if mk.iv.length = 0 then
        [.int .w64 x0i, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 mk.cipherKey.length), .int .w64 srcPtr,
         .int .w64 (BitVec.zeroExtend 64 mk.index), .int .w64 oC,
         .int .w64 (BitVec.ofNat 64 mk.macKey.length), .int .w64 (BitVec.ofNat 64 mk.iv.length), .int .w64 oM]
       else
        [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 mk.cipherKey.length), .int .w64 srcPtr,
         .int .w64 (BitVec.zeroExtend 64 mk.index), .int .w64 oC,
         .int .w64 (BitVec.ofNat 64 mk.macKey.length), .int .w64 (BitVec.ofNat 64 mk.iv.length), .int .w64 oM]) := by
  have hlt63 := max_malloc_req_lt_pow63
  by_cases hi0 : mk.iv.length = 0
  · simp only [hi0, ↓reduceIte]
    have hce : emp ⊢ ClonedVecParts dstBlock 1#64 mk.iv := (List.eq_nil_of_length_eq_zero hi0) ▸ clonedVecParts_empty dstBlock
    prog_steps_block
    by_cases hs0 : mk.seed.length = 0
    on_goal 1 => simp only [hs0]
    on_goal 2 => have hne := ofNat64_ne_zero hs0 (by omega)
    all_goals (prog_branch; have hk := hseed 1#64 x0i (fun _ => rfl); simp only [vecU8Cost, hi0, hs0, ↓reduceIte, Nat.sub_zero] at hk ⊢; refine Entails.trans ?_ hk; rw [← emp_sepConj (heap pa sa)]; sep_rw [hce]; sep_perm)
  · simp only [hi0, ↓reduceIte]; have hci_ne : ci ≠ 0 := by omega
    dsimp only [srcVecBuf]; simp only [hci_ne, ↓reduceIte]
    prog_steps_block
    prog_ext_call! (mkCloneExt_shim (pl := pl) (heap := heap) (dstBlock := dstBlock) (allocPhys := allocPhys) (allocSlots := allocSlots) (dq := dq)) => _
    prog_steps_block
    prog_ext_call! (mkCloneExt_alloc (pl := pl) (heap := heap) (dstBlock := dstBlock) (allocPhys := allocPhys) (allocSlots := allocSlots) (dq := dq) pa sa) => oI
    · exact alloc_u8_pure_v5 allocPhys allocSlots (by omega) hmiMax
        (by dsimp only [vecU8Cost] at hpa; simp only [hi0, ↓reduceIte] at hpa; omega)
        (by dsimp only [vecU8Cost] at hsa; simp only [hi0, ↓reduceIte] at hsa; omega)
    change BitVec 64 at oI; refine elim_pure_left_sep fun ⟨hoiNe, _, _, hoiBnd⟩ => ?_
    prog_steps_block; prog_branch; prog_steps_block
    prog_ext_call! (mkCloneExt_memcpy (pl := pl) (heap := heap) (dstBlock := dstBlock) (allocPhys := allocPhys) (allocSlots := allocSlots) (dq := dq) mk.iv) => r0
    · rw [ofNat64_toNat (by omega)] at hoiBnd; exact memcpy_u8_pure hmiMax hoiBnd (by omega)
    change BitVec 64 at r0; refine elim_pure_left_sep fun _ => ?_
    rw [ofNat64_toNat (by omega)] at hoiBnd ⊢; prog_steps_block
    have hcp := clonedVecParts_nonempty (block := dstBlock) (outBuf := oI) hi0 (by omega) hoiNe hoiBnd
    by_cases hs0 : mk.seed.length = 0
    on_goal 1 => simp only [hs0]
    on_goal 2 => have hne := ofNat64_ne_zero hs0 (by omega)
    all_goals (prog_branch; have hk := hseed oI r0 (fun h => absurd h hi0); simp only [vecU8Cost, hi0, hs0, ↓reduceIte] at hk ⊢; refine Entails.trans ?_ hk; dsimp only [srcVecBuf]; simp only [hci_ne, ↓reduceIte]; sep_rw [hcp]; sep_perm)

private theorem mk_clone_mac {bm : BitVec 64} {cm pa sa : Nat}
    {oC x0m : BitVec 64} {Frame : SepProp}
    (hmmMax : mk.macKey.length ≤ MAX_MALLOC_REQ) (hmiMax : mk.iv.length ≤ MAX_MALLOC_REQ)
    (hlem : mk.macKey.length ≤ cm) (hbndm : bm.toNat + cm ≤ 2 ^ 64)
    (hpa : vecU8Cost allocPhys mk.macKey ≤ pa) (hsa : vecU8Cost allocSlots mk.macKey ≤ sa)
    (hiv : ∀ oM x0i, (mk.macKey.length = 0 → oM = 1#64) →
      (ptsToU64 (srcPtr + 32#64) dq bm ∗ ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 mk.iv.length) ∗
       srcVecBuf srcBlock dq cm bm mk.macKey ∗ ClonedVecParts dstBlock oM mk.macKey ∗
       heap (pa - vecU8Cost allocPhys mk.macKey) (sa - vecU8Cost allocSlots mk.macKey) ∗ Frame) ⊢
      (mkCloneCtx onExit pl heap dstBlock srcBlock allocPhys allocSlots sretPtr srcPtr dq mk physAvail slotsAvail ab).wpBlk
        (if mk.iv.length = 0 then 11 else 5)
        (if mk.iv.length = 0 then
          [.int .w64 x0i, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 mk.cipherKey.length), .int .w64 srcPtr,
           .int .w64 (BitVec.zeroExtend 64 mk.index), .int .w64 oC,
           .int .w64 (BitVec.ofNat 64 mk.macKey.length), .int .w64 (BitVec.ofNat 64 mk.iv.length), .int .w64 oM]
         else
          [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 mk.cipherKey.length), .int .w64 srcPtr,
           .int .w64 (BitVec.zeroExtend 64 mk.index), .int .w64 oC,
           .int .w64 (BitVec.ofNat 64 mk.macKey.length), .int .w64 (BitVec.ofNat 64 mk.iv.length), .int .w64 oM])) :
    (ptsToU64 (srcPtr + 32#64) dq bm ∗ ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 mk.iv.length) ∗
     srcVecBuf srcBlock dq cm bm mk.macKey ∗ heap pa sa ∗ Frame) ⊢
    (mkCloneCtx onExit pl heap dstBlock srcBlock allocPhys allocSlots sretPtr srcPtr dq mk physAvail slotsAvail ab).wpBlk
      (if mk.macKey.length = 0 then 10 else 3)
      (if mk.macKey.length = 0 then
        [.int .w64 x0m, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 mk.cipherKey.length), .int .w64 srcPtr,
         .int .w64 (BitVec.zeroExtend 64 mk.index), .int .w64 oC, .int .w64 (BitVec.ofNat 64 mk.macKey.length)]
       else
        [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 mk.cipherKey.length), .int .w64 srcPtr,
         .int .w64 (BitVec.zeroExtend 64 mk.index), .int .w64 oC, .int .w64 (BitVec.ofNat 64 mk.macKey.length)]) := by
  have hlt63 := max_malloc_req_lt_pow63
  by_cases hm0 : mk.macKey.length = 0
  · simp only [hm0, ↓reduceIte]
    have hce : emp ⊢ ClonedVecParts dstBlock 1#64 mk.macKey := (List.eq_nil_of_length_eq_zero hm0) ▸ clonedVecParts_empty dstBlock
    prog_steps_block
    by_cases hi0 : mk.iv.length = 0
    on_goal 1 => simp only [hi0]
    on_goal 2 => have hne := ofNat64_ne_zero hi0 (by omega)
    all_goals (prog_branch; have hk := hiv 1#64 x0m (fun _ => rfl); simp only [vecU8Cost, hm0, hi0, ↓reduceIte, Nat.sub_zero] at hk ⊢; refine Entails.trans ?_ hk; rw [← emp_sepConj (heap pa sa)]; sep_rw [hce]; sep_perm)
  · simp only [hm0, ↓reduceIte]; have hcm_ne : cm ≠ 0 := by omega
    dsimp only [srcVecBuf]; simp only [hcm_ne, ↓reduceIte]
    prog_steps_block
    prog_ext_call! (mkCloneExt_shim (pl := pl) (heap := heap) (dstBlock := dstBlock) (allocPhys := allocPhys) (allocSlots := allocSlots) (dq := dq)) => _
    prog_steps_block
    prog_ext_call! (mkCloneExt_alloc (pl := pl) (heap := heap) (dstBlock := dstBlock) (allocPhys := allocPhys) (allocSlots := allocSlots) (dq := dq) pa sa) => oM
    · exact alloc_u8_pure_v5 allocPhys allocSlots (by omega) hmmMax
        (by dsimp only [vecU8Cost] at hpa; simp only [hm0, ↓reduceIte] at hpa; omega)
        (by dsimp only [vecU8Cost] at hsa; simp only [hm0, ↓reduceIte] at hsa; omega)
    change BitVec 64 at oM; refine elim_pure_left_sep fun ⟨homNe, _, _, homBnd⟩ => ?_
    prog_steps_block; prog_branch; prog_steps_block
    prog_ext_call! (mkCloneExt_memcpy (pl := pl) (heap := heap) (dstBlock := dstBlock) (allocPhys := allocPhys) (allocSlots := allocSlots) (dq := dq) mk.macKey) => r0
    · rw [ofNat64_toNat (by omega)] at homBnd; exact memcpy_u8_pure hmmMax homBnd (by omega)
    change BitVec 64 at r0; refine elim_pure_left_sep fun _ => ?_
    rw [ofNat64_toNat (by omega)] at homBnd ⊢; prog_steps_block
    have hcp := clonedVecParts_nonempty (block := dstBlock) (outBuf := oM) hm0 (by omega) homNe homBnd
    by_cases hi0 : mk.iv.length = 0
    on_goal 1 => simp only [hi0]
    on_goal 2 => have hne := ofNat64_ne_zero hi0 (by omega)
    all_goals (prog_branch; have hk := hiv oM r0 (fun h => absurd h hm0); simp only [vecU8Cost, hm0, hi0, ↓reduceIte] at hk ⊢; refine Entails.trans ?_ hk; dsimp only [srcVecBuf]; simp only [hcm_ne, ↓reduceIte]; sep_rw [hcp]; sep_perm)

end MkCloneV5

theorem bug20_mk_clone_unified_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (allocStackNeed : Nat) (allocPhys allocSlots : Nat → Nat)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData)
    (physAvail slotsAvail : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded bug20MkCloneAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug20MkCloneAtom.id off = none)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap dstBlock MAX_MALLOC_REQ allocPhys allocSlots
        pa sa allocStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx
      rustNoAllocShimSpec)
    (hmemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec dq bs)) :
    AbiCallOk onExit (pl.atomAddr bug20MkCloneAtom.id) ctx
      (bug20MkCloneCostSpec heap dstBlock srcBlock allocPhys allocSlots
        sretPtr srcPtr dq mk physAvail slotsAvail allocStackNeed) := by
  have hven : ctx ⊢ AtomVeneersLoaded bug20MkCloneAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers hnoVen)
  let stackOf := mkCloneStackOf allocStackNeed
  let ext := mkCloneExt pl heap dstBlock allocPhys allocSlots dq
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr (abiSpec := fun bs : List (BitVec 8) => memcpyUninitSpec dq bs)
      (arm64ExtSound_withCallFam_abiCallOk_gpr
        (abiSpec := fun p : Nat × Nat => unifiedRdlAllocSpec heap dstBlock MAX_MALLOC_REQ allocPhys allocSlots p.1 p.2 allocStackNeed)
        (arm64ExtSound_withCall_abiCallOk_gpr (abiSpec := rustNoAllocShimSpec)
          (arm64ExtSound_empty _ _ _) rfl (Nat.zero_le _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim)
        rfl (fun _ => Nat.le_refl _) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (fun p => halloc p.1 p.2))
      rfl (fun _ => Nat.zero_le _) (fun _ _ => Entails.rfl)
      (fun _ _ _ => by simp only [memcpyUninitSpec, memcpyV5Post, aapcs64GprVals]; sep_perm)
      (fun bs => hmemcpy dq bs)
  have hLinked : Arm64ProgLinked onExit ctx mkCloneProg ext stackOf .sysv :=
    (arm64ProgLinked_empty hExt).add (by rfl) fun envCtx _ _ _ hEnvCalls =>
      bug20MkClone_lowerSoundWith onExit pl ctx envCtx allocStackNeed (fun d => stackOf d.sym) hcode hven
        (by intro d hd; simp only [bug20MkClone_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl <;> simp [stackOf, mkCloneStackOf])
        (by intro d calleeCc sig sp hd hLk hSig hCall
            simp only [bug20MkClone_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl <;> refine ⟨rfl, ?_⟩ <;>
              simpa [LinkPlacement.resolveTarget_sym_zero, ext, mkCloneExt, Arm64EnvCtx.empty,
                mkCloneSymAddr, rustNoAllocShimSym, rustAllocSym] using hEnvCalls _ _ calleeCc sig sp hLk hSig hCall)
  let preFn : List (BitVec 64) → SepProp
    | [x0, x1] =>
      ⌜x0 = sretPtr ∧ x1 = srcPtr ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
        ProtoMessageKeyCloneBounded mk ∧ mkCost allocPhys mk ≤ physAvail ∧ mkCost allocSlots mk ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 104 ∗ ProtoMessageKeyOwn srcBlock srcPtr dq mk ∗ heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ =>
    ProtoMessageKeyTightOwn dstBlock sretPtr mk ∗ ProtoMessageKeyOwn srcBlock srcPtr dq mk ∗
    heap (physAvail - mkCost allocPhys mk) (slotsAvail - mkCost allocSlots mk)
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 4) (ccId := 0) (nArgs := 2) (nRets := 1)
    hLinked (by rfl) (Nat.le_refl _) preFn postFn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hxs
  match xs with
  | [x0Val, x1Val] =>
    dsimp only [preFn, List.map]; prog_inline; intro ab _; dsimp only [postFn]
    change _ ⊢ (mkCloneCtx onExit pl heap dstBlock srcBlock allocPhys allocSlots sretPtr srcPtr dq mk physAvail slotsAvail ab).wpFn
      [.int .w64 x0Val, .int .w64 x1Val]
    have hlt63 := max_malloc_req_lt_pow63
    rw [show bug20MkClone_l2.allocas = [{ size := 16, align := 16 }] by rfl, midAllocaRes_singleton]
    refine Entails.trans (AtomSep.sepConj_mono (AtomSep.sepConj_elim_right ctx _) Entails.rfl) ?_
    ipm enter as [[pure hpreP, hsret, hsrc, hhp], [pure habBnd, habU, _]]
    rcases hpreP with ⟨hx0, hx1, hsret104, hmkBnd, hpa0, hsa0⟩; rw [hx0, hx1]
    have ⟨hmcMax, hmmMax, hmiMax, hmsMax⟩ := hmkBnd
    ipm ctx unfold [ProtoMessageKeyOwn, RustVecU8Own]
    ipm have [exists mkPad4, [pure hmkP,
      exists cc, exists bc, [pure hccP, hvc],
      exists cm, exists bm, [pure hcmP, hvm],
      exists ci, exists bi, [pure hciP, hvi],
      exists cs, exists bs, [pure hcsP, hvs],
      hidx, hpadSrc]] from hyp hsrc
    rcases hmkP with ⟨hmk104, hmkPad4⟩
    rcases hccP with ⟨hsc24, hlec, hcc63, hnec, hbndc⟩
    rcases hcmP with ⟨hsm24, hlem, hcm63, hnem, hbndm⟩
    rcases hciP with ⟨hsi24, hlei, hci63, hnei, hbndi⟩
    rcases hcsP with ⟨hss24, hles, hcs63, hnes, hbnds⟩
    ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    have hadd (a b : BitVec 64) : srcPtr + a + b = srcPtr + (a + b) := BitVec.add_assoc _ _ _
    rw [hadd 24#64 8#64, hadd 24#64 16#64, hadd 48#64 8#64, hadd 48#64 16#64, hadd 72#64 8#64, hadd 72#64 16#64]
    simp only [BitVec.reduceAdd]
    prog_alloca_split sretPtr into [100, 4]
    prog_enter; prog_pure_n 2
    prog_materialize (sretPtr + 100#64); intro pad4 hpad4
    let SrcKeep : SepProp :=
      ptsToU64 srcPtr dq (BitVec.ofNat 64 cc) ∗ ptsToU64 (srcPtr + 8#64) dq bc ∗
      ptsToU64 (srcPtr + 16#64) dq (BitVec.ofNat 64 mk.cipherKey.length) ∗ srcVecBuf srcBlock dq cc bc mk.cipherKey ∗
      ptsToU64 (srcPtr + 24#64) dq (BitVec.ofNat 64 cm) ∗ ptsToU64 (srcPtr + 40#64) dq (BitVec.ofNat 64 mk.macKey.length) ∗
      ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 ci) ∗ ptsToU64 (srcPtr + 72#64) dq (BitVec.ofNat 64 cs) ∗
      ptsToU64 (srcPtr + 88#64) dq (BitVec.ofNat 64 mk.seed.length) ∗
      ptsToU32 (srcPtr + 96#64) dq mk.index ∗ ptsTo (srcPtr + 100#64) dq mkPad4
    let SrcAfterC : SepProp :=
      SrcKeep ∗ ptsToU64 (srcPtr + 32#64) dq bm ∗ srcVecBuf srcBlock dq cm bm mk.macKey ∗
      ptsToU64 (srcPtr + 56#64) dq bi ∗ ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 mk.iv.length) ∗
      srcVecBuf srcBlock dq ci bi mk.iv
    have hpackSrc : (ptsToU64 (srcPtr + 80#64) dq bs ∗ srcVecBuf srcBlock dq cs bs mk.seed ∗ SrcAfterC) ⊢
        ProtoMessageKeyOwn srcBlock srcPtr dq mk := by
      dsimp only [SrcAfterC, SrcKeep, srcVecBuf, ProtoMessageKeyOwn]
      refine Entails.trans ?_ (sepExists_intro _ mkPad4)
      rw [pure_eq_emp ⟨hmk104, hmkPad4⟩, emp_sepConj]
      have p1 := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr) (bufPtr := bc) (dq := dq) (cap := cc) (bs := mk.cipherKey) ⟨hsc24, hlec, hcc63, hnec, hbndc⟩
      have p2 := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 24#64) (bufPtr := bm) (dq := dq) (cap := cm) (bs := mk.macKey) ⟨hsm24, hlem, hcm63, hnem, hbndm⟩
      have p3 := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 48#64) (bufPtr := bi) (dq := dq) (cap := ci) (bs := mk.iv) ⟨hsi24, hlei, hci63, hnei, hbndi⟩
      have p4 := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 72#64) (bufPtr := bs) (dq := dq) (cap := cs) (bs := mk.seed) ⟨hss24, hles, hcs63, hnes, hbnds⟩
      rw [hadd 24#64 8#64, hadd 24#64 16#64] at p2; rw [hadd 48#64 8#64, hadd 48#64 16#64] at p3; rw [hadd 72#64 8#64, hadd 72#64 16#64] at p4
      simp only [BitVec.reduceAdd] at p2 p3 p4; sep_rw [p1, p2, p3, p4]; sep_perm
    have hcontMac : ∀ (oC x0m : BitVec 64) (hoc0 : mk.cipherKey.length = 0 → oC = 1#64),
        (ptsToUninit sretPtr 100 ∗ ptsTo (sretPtr + 100#64) .full pad4 ∗ ptsToUninit (ab 0) 16 ∗
         ptsToU64 (srcPtr + 80#64) dq bs ∗ srcVecBuf srcBlock dq cs bs mk.seed ∗ SrcAfterC ∗
         ClonedVecParts dstBlock oC mk.cipherKey ∗
         heap (physAvail - vecU8Cost allocPhys mk.cipherKey) (slotsAvail - vecU8Cost allocSlots mk.cipherKey)) ⊢
        (mkCloneCtx onExit pl heap dstBlock srcBlock allocPhys allocSlots sretPtr srcPtr dq mk physAvail slotsAvail ab).wpBlk
          (if mk.macKey.length = 0 then 10 else 3)
          (if mk.macKey.length = 0 then
            [.int .w64 x0m, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 mk.cipherKey.length), .int .w64 srcPtr,
             .int .w64 (BitVec.zeroExtend 64 mk.index), .int .w64 oC, .int .w64 (BitVec.ofNat 64 mk.macKey.length)]
           else
            [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 mk.cipherKey.length), .int .w64 srcPtr,
             .int .w64 (BitVec.zeroExtend 64 mk.index), .int .w64 oC, .int .w64 (BitVec.ofNat 64 mk.macKey.length)]) := by
      intro oC x0m hoc0
      let pa1 := physAvail - vecU8Cost allocPhys mk.cipherKey
      let sa1 := slotsAvail - vecU8Cost allocSlots mk.cipherKey
      let pa2 := pa1 - vecU8Cost allocPhys mk.macKey
      let sa2 := sa1 - vecU8Cost allocSlots mk.macKey
      let pa3 := pa2 - vecU8Cost allocPhys mk.iv
      let sa3 := sa2 - vecU8Cost allocSlots mk.iv
      let Fmac : SepProp :=
        ptsToUninit sretPtr 100 ∗ ptsTo (sretPtr + 100#64) .full pad4 ∗ ptsToUninit (ab 0) 16 ∗ ClonedVecParts dstBlock oC mk.cipherKey ∗
        SrcKeep ∗ ptsToU64 (srcPtr + 56#64) dq bi ∗ srcVecBuf srcBlock dq ci bi mk.iv ∗
        ptsToU64 (srcPtr + 80#64) dq bs ∗ srcVecBuf srcBlock dq cs bs mk.seed
      refine Entails.trans (by dsimp only [Fmac, SrcAfterC]; sep_perm)
        (mk_clone_mac (pa := pa1) (sa := sa1) (Frame := Fmac) hmmMax hmiMax hlem hbndm
          (by dsimp only [pa1, mkCost] at hpa0 ⊢; omega) (by dsimp only [sa1, mkCost] at hsa0 ⊢; omega)
          fun oM x0i hom0 => by
            let Fiv : SepProp :=
              ptsToUninit sretPtr 100 ∗ ptsTo (sretPtr + 100#64) .full pad4 ∗ ptsToUninit (ab 0) 16 ∗
              ClonedVecParts dstBlock oC mk.cipherKey ∗ ClonedVecParts dstBlock oM mk.macKey ∗
              ptsToU64 srcPtr dq (BitVec.ofNat 64 cc) ∗ ptsToU64 (srcPtr + 8#64) dq bc ∗
              ptsToU64 (srcPtr + 16#64) dq (BitVec.ofNat 64 mk.cipherKey.length) ∗ srcVecBuf srcBlock dq cc bc mk.cipherKey ∗
              ptsToU64 (srcPtr + 24#64) dq (BitVec.ofNat 64 cm) ∗ ptsToU64 (srcPtr + 32#64) dq bm ∗
              ptsToU64 (srcPtr + 40#64) dq (BitVec.ofNat 64 mk.macKey.length) ∗ srcVecBuf srcBlock dq cm bm mk.macKey ∗
              ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 ci) ∗ ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 mk.iv.length) ∗
              ptsToU64 (srcPtr + 72#64) dq (BitVec.ofNat 64 cs) ∗ ptsToU64 (srcPtr + 80#64) dq bs ∗
              srcVecBuf srcBlock dq cs bs mk.seed ∗ ptsToU32 (srcPtr + 96#64) dq mk.index ∗ ptsTo (srcPtr + 100#64) dq mkPad4
            refine Entails.trans (by dsimp only [Fmac, Fiv, SrcKeep]; sep_perm)
              (mk_clone_iv (pa := pa2) (sa := sa2) (Frame := Fiv) hmiMax hmsMax hlei hbndi
                (by dsimp only [pa2, pa1, mkCost] at hpa0 ⊢; omega) (by dsimp only [sa2, sa1, mkCost] at hsa0 ⊢; omega)
                fun oI x0s hoi0 =>
                  Entails.trans (by dsimp only [Fiv, SrcAfterC, SrcKeep, pa3, sa3]; sep_perm)
                    (mk_clone_seed (pa := pa3) (sa := sa3) (SrcRest := SrcAfterC) habBnd hsret104 hpad4 hmsMax hles hbnds
                      (by dsimp only [pa3, pa2, pa1, mkCost] at hpa0 ⊢; omega)
                      (by dsimp only [sa3, sa2, sa1, mkCost] at hsa0 ⊢; omega)
                      (by dsimp only [pa3, pa2, pa1, mkCost]; omega)
                      (by dsimp only [sa3, sa2, sa1, mkCost]; omega)
                      hoc0 hom0 hoi0 hpackSrc)))
    prog_steps_block
    by_cases hc0 : mk.cipherKey.length = 0
    · simp only [hc0]; prog_branch
      have hce : emp ⊢ ClonedVecParts dstBlock 1#64 mk.cipherKey :=
        (List.eq_nil_of_length_eq_zero hc0) ▸ clonedVecParts_empty dstBlock
      prog_steps_block
      by_cases hm0 : mk.macKey.length = 0
      on_goal 1 => simp only [hm0]
      on_goal 2 => have hne := ofNat64_ne_zero hm0 (by omega)
      all_goals (prog_branch; have hk := hcontMac 1#64 sretPtr (fun _ => rfl); simp only [vecU8Cost, hc0, hm0, ↓reduceIte, Nat.sub_zero] at hk ⊢; refine Entails.trans ?_ hk; dsimp only [SrcAfterC, SrcKeep, srcVecBuf]; simp only [hc0, hm0]; rw [← emp_sepConj (heap physAvail slotsAvail)]; sep_rw [hce]; sep_perm)
    · have hneC := ofNat64_ne_zero hc0 (by omega); prog_branch
      have hcc_ne : cc ≠ 0 := by omega
      simp only [hcc_ne, ↓reduceIte]
      prog_steps_block
      prog_ext_call! (mkCloneExt_shim (pl := pl) (heap := heap) (dstBlock := dstBlock) (allocPhys := allocPhys) (allocSlots := allocSlots) (dq := dq)) => _
      prog_steps_block
      prog_ext_call! (mkCloneExt_alloc (pl := pl) (heap := heap) (dstBlock := dstBlock) (allocPhys := allocPhys) (allocSlots := allocSlots) (dq := dq) physAvail slotsAvail) => oC
      · exact alloc_u8_pure_v5 allocPhys allocSlots (by omega) hmcMax
          (by dsimp only [mkCost, vecU8Cost] at hpa0; simp only [hc0, ↓reduceIte] at hpa0; omega)
          (by dsimp only [mkCost, vecU8Cost] at hsa0; simp only [hc0, ↓reduceIte] at hsa0; omega)
      change BitVec 64 at oC; refine elim_pure_left_sep fun ⟨hocNe, _, _, hocBnd⟩ => ?_
      prog_steps_block; prog_branch; prog_steps_block
      prog_ext_call! (mkCloneExt_memcpy (pl := pl) (heap := heap) (dstBlock := dstBlock) (allocPhys := allocPhys) (allocSlots := allocSlots) (dq := dq) mk.cipherKey) => r0
      · rw [ofNat64_toNat (by omega)] at hocBnd; exact memcpy_u8_pure hmcMax hocBnd (by omega)
      change BitVec 64 at r0; refine elim_pure_left_sep fun _ => ?_
      rw [ofNat64_toNat (by omega)] at hocBnd ⊢; prog_steps_block
      have hcp := clonedVecParts_nonempty (block := dstBlock) (outBuf := oC) hc0 (by omega) hocNe hocBnd
      by_cases hm0 : mk.macKey.length = 0
      on_goal 1 => simp only [hm0]
      on_goal 2 => have hne := ofNat64_ne_zero hm0 (by omega)
      all_goals (prog_branch; have hk := hcontMac oC r0 (fun h => absurd h hc0); simp only [vecU8Cost, hc0, hm0, ↓reduceIte] at hk ⊢; refine Entails.trans ?_ hk; dsimp only [SrcAfterC, SrcKeep, srcVecBuf]; simp only [hcc_ne, hm0, ↓reduceIte]; sep_rw [hcp]; sep_perm)
  | [] | [_] | _ :: _ :: _ :: _ => simp at hxs

theorem bug20_mk_clone_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (srcBlock : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData)
    (physAvail slotsAvail : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded bug20MkCloneAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug20MkCloneAtom.id off = none)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx
      rustNoAllocShimSpec)
    (hmemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec dq bs)) :
    AbiCallOk onExit (pl.atomAddr bug20MkCloneAtom.id) ctx
      (bug20MkCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq mk physAvail
        slotsAvail m.mallocStackNeed) :=
  bug20_mk_clone_unified_ok m.Heap m.Block srcBlock m.mallocStackNeed
    mallocPhysCost mallocSlotsCost sretPtr srcPtr dq mk physAvail slotsAvail
    hcode hnoVen halloc hshim hmemcpy

/-! ## 3. Proof of `bug20_chain_clone_ok` (`BugV5Bug20ChainCloneDecomp`) -/

private theorem b20_mkSliceCost_std_phys :
    ∀ mks, mkSliceCost mallocPhysCost mks = mkSliceClonePhysCost mks
  | [] => rfl
  | _ :: rest => by
    simp [mkSliceCost, mkSliceClonePhysCost, mkCost, mkClonePhysCost, vecU8Cost,
      vecU8ClonePhysCost, b20_mkSliceCost_std_phys rest]

private theorem b20_mkSliceCost_std_slots :
    ∀ mks, mkSliceCost mallocSlotsCost mks = mkSliceCloneSlotsCost mks
  | [] => rfl
  | _ :: rest => by
    simp [mkSliceCost, mkSliceCloneSlotsCost, mkCost, mkCloneSlotsCost, vecU8Cost,
      vecU8CloneSlotsCost, b20_mkSliceCost_std_slots rest]

private theorem b20_chainCost_std_phys (ch : ProtoChainData) :
    chainCost mallocPhysCost mallocPhysCost ch = protoChainClonePhysCost ch := by
  dsimp only [chainCost, protoChainClonePhysCost, vecMkCost, vecMkClonePhysCost,
    optCkCost, optChainKeyClonePhysCost]
  rw [b20_mkSliceCost_std_phys]
  cases ch.chainKey <;> simp [vecU8Cost, vecU8ClonePhysCost]

private theorem b20_chainCost_std_slots (ch : ProtoChainData) :
    chainCost mallocSlotsCost mallocSlotsCost ch = protoChainCloneSlotsCost ch := by
  dsimp only [chainCost, protoChainCloneSlotsCost, vecMkCost, vecMkCloneSlotsCost,
    optCkCost, optChainKeyCloneSlotsCost]
  rw [b20_mkSliceCost_std_slots]
  cases ch.chainKey <;> simp [vecU8Cost, vecU8CloneSlotsCost]

private theorem mul_104_bv_v5 {n : Nat} (h : 104 * n < 2 ^ 64) :
    BitVec.ofNat 64 n * 104#64 = BitVec.ofNat 64 (104 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, ofNat64_toNat (by omega), show (104#64 : BitVec 64).toNat = 104 from rfl,
    Nat.mod_eq_of_lt (by omega), ofNat64_toNat h]; omega

private theorem ofNat64_ne_of_ne {a b : Nat} (hne : a ≠ b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun h => by
  have := congrArg BitVec.toNat h; rw [ofNat64_toNat ha, ofNat64_toNat hb] at this; exact hne this

private theorem split_104_6Q_1X (p : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 104) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
        ptsToU128 (p + 16#64) .full (word128OfBytesLE bs 16) ∗
        ptsToU128 (p + 32#64) .full (word128OfBytesLE bs 32) ∗
        ptsToU128 (p + 48#64) .full (word128OfBytesLE bs 48) ∗
        ptsToU128 (p + 64#64) .full (word128OfBytesLE bs 64) ∗
        ptsToU128 (p + 80#64) .full (word128OfBytesLE bs 80) ∗
        ptsToU64 (p + 96#64) .full (word64OfBytesLE bs 96)) := by
  have hle16 : ∀ k, k + 16 ≤ 104 → leBytes128 (word128OfBytesLE bs k) = (bs.drop k).take 16 :=
    fun k hk => AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
  have hle8 : leBytes64 (word64OfBytesLE bs 96) = bs.drop 96 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      List.take_of_length_le (by simp [hlen])]
  have hsplit : bs = (bs.drop 0).take 16 ++ (bs.drop 16).take 16 ++ (bs.drop 32).take 16 ++
      (bs.drop 48).take 16 ++ (bs.drop 64).take 16 ++ (bs.drop 80).take 16 ++ bs.drop 96 := by
    have step : ∀ k, k + 16 ≤ 104 →
        (bs.drop k).take 16 ++ bs.drop (k + 16) = bs.drop k := fun k _ => by
      rw [← List.drop_drop, List.take_append_drop]
    simp only [List.append_assoc, step 80 (by omega), step 64 (by omega),
      step 48 (by omega), step 32 (by omega), step 16 (by omega), List.drop_zero,
      List.take_append_drop]
  unfold ptsToU128 ptsToU64
  rw [hle16 0 (by omega), hle16 16 (by omega), hle16 32 (by omega), hle16 48 (by omega),
    hle16 64 (by omega), hle16 80 (by omega), hle8]
  conv_lhs => rw [hsplit]
  simp only [List.append_assoc]
  have hl16 : ∀ k, k + 16 ≤ 104 → ((bs.drop k).take 16).length = 16 :=
    fun k hk => by simp [hlen]; omega
  repeat (rw [ptsTo_append (by simp [hlen])])
  rw [hl16 0 (by omega), hl16 16 (by omega), hl16 32 (by omega), hl16 48 (by omega),
    hl16 64 (by omega), hl16 80 (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem reloc_mk104_finish (dstBlock : BitVec 64 → Nat → SepProp)
    (src dst : BitVec 64) (mk : ProtoMessageKeyData) (mkBytes : List (BitVec 8))
    (h104 : mkBytes.length = 104) :
    (ptsTo dst .full mkBytes ∗ ptsTo src .full mkBytes ∗
      (ptsTo dst .full mkBytes -∗ ProtoMessageKeyOwn dstBlock dst .full mk)) ⊢
    |==> (ProtoMessageKeyOwn dstBlock dst .full mk ∗ ptsToUninit src 104) := by
  have hdem : ptsTo src .full mkBytes ⊢ |==> ptsToUninit src 104 := by
    rw [← h104]; exact ptsTo_uninit_of_full _ _
  exact Entails.trans (by sep_perm : _ ⊢ (_ ∗ _))
    (Entails.trans (AtomSep.sepConj_mono
      (AtomSep.sepImp_mp_symm (ptsTo dst .full mkBytes) _) hdem)
      (AtomSep.bupd_frame_l _ _))

private theorem ptsTo8_to_ptsToU64 (p : BitVec 64) (bs : List (BitVec 8)) (h8 : bs.length = 8) :
    ptsTo p .full bs = ptsToU64 p .full (word64OfBytesLE bs 0) := by
  unfold ptsToU64
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

private theorem wpOps_undef64 {P_prog : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h : ∀ u : BitVec 64, P ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg onExit)
      .erased ext cfg ab onExit rest (.int .w64 u :: env) k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg onExit)
      .erased ext cfg ab onExit (.undef (.int .w64) :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_undef_erased (A := progArch arm64V4Arch .erased P_prog ext cfg onExit) fun v hv => by
    cases v with
    | int w x => cases w <;> first | exact h x | cases hv
    | v128 _ | bool _ => cases hv

private def opsAbsorbsBupdWithLoad : List Op → Bool
  | .pure _ _ :: rest => opsAbsorbsBupdWithLoad rest
  | .load _ _ :: _ => true
  | .call _ _ _ :: _ => true
  | _ => false

private theorem wpOps_bupd_withLoad {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {ops : List Op} {k : List Val → SepProp}
    (h : opsAbsorbsBupdWithLoad ops = true) (env : List Val) :
    AtomSep.IPM.ElimBupd (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit ops env k) := by
  induction ops generalizing env with
  | nil => simp [opsAbsorbsBupdWithLoad] at h
  | cons op rest ih =>
    cases op with
    | pure pop args =>
      have := ih h (evalCorePureOp (arm64V4Arch.symAddr ext) ab (arm64V4Arch.tlsBase cfg) pop (envGetList env args) :: env)
      exact inferInstance
    | load _ _ => exact inferInstance
    | call _ _ _ => exact inferInstance
    | _ => simp [opsAbsorbsBupdWithLoad] at h

private theorem elimBupd_wpBlockTerm_load {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {blkId : BlockId} {args : List Val}
    (h : (fn.blocks[blkId]?.map (fun b => opsAbsorbsBupdWithLoad b.ops)).getD false = true) :
    AtomSep.IPM.ElimBupd (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg fn ab post tailPost onExit blkId args) := by
  constructor
  have heq := wpBlockTerm_eq_step (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg fn ab post tailPost onExit blkId args
  rw [heq]; dsimp only [wpBlockStep]
  cases hBlk : fn.blocks[blkId]? with
  | none => simp [hBlk] at h
  | some blk =>
    simp only [hBlk, Option.map_some, Option.getD_some] at h
    rw [(progArch arm64V4Arch .erased P ext cfg onExit).emitLeak_erased]
    change (|==> (emp ∗ _)) ⊢ emp ∗ _; rw [emp_sepConj]
    exact (wpOps_bupd_withLoad h args.reverse).elim_bupd

private theorem elimBupd_chain_b14 {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit)
      .erased ext cfg bug20ChainClone_l2 ab post tailPost onExit 14 args) := by
  have h15 : ∀ a, AtomSep.IPM.ElimBupd (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit)
      .erased ext cfg bug20ChainClone_l2 ab post tailPost onExit 15 a) :=
    fun _ => elimBupd_wpBlockTerm_load (by decide +kernel)
  have h16 : ∀ a, AtomSep.IPM.ElimBupd (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit)
      .erased ext cfg bug20ChainClone_l2 ab post tailPost onExit 16 a) :=
    fun _ => elimBupd_wpBlockTerm_load (by decide +kernel)
  constructor
  have heq := wpBlockTerm_eq_step (progArch arm64V4Arch .erased P ext cfg onExit)
    .erased ext cfg bug20ChainClone_l2 ab post tailPost onExit 14 args
  rw [heq]; dsimp only [wpBlockStep]
  have hBlk : bug20ChainClone_l2.blocks[14]? = some (bug20ChainClone_l2.blocks[14]'(by decide +kernel)) := rfl
  rw [hBlk]; dsimp only
  rw [(progArch arm64V4Arch .erased P ext cfg onExit).emitLeak_erased]
  change (|==> (emp ∗ _)) ⊢ emp ∗ _; rw [emp_sepConj]
  have hInst : AtomSep.IPM.ElimBupd (wpOps (progArch arm64V4Arch .erased P ext cfg onExit)
      .erased ext cfg ab onExit (bug20ChainClone_l2.blocks[14]'(by decide +kernel)).ops args.reverse
      (fun env' => wpTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext 14
        (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg bug20ChainClone_l2 ab post tailPost onExit)
        post tailPost (bug20ChainClone_l2.blocks[14]'(by decide +kernel)).term env')) := by
    have hOps : (bug20ChainClone_l2.blocks[14]'(by decide +kernel)).ops =
        [.pure (.cmp .eq .w64) [5, 2]] := rfl
    have hTerm : (bug20ChainClone_l2.blocks[14]'(by decide +kernel)).term =
        .condBr 0 16 [10, 8, 7, 5, 4, 1] 15 [9, 8, 7, 6, 5, 4, 3, 2, 1] := rfl
    rw [hOps, hTerm]
    dsimp only [wpOps, wpOp]
    let env1 := evalCorePureOp (arm64V4Arch.symAddr ext) ab (arm64V4Arch.tlsBase cfg) (.cmp .eq .w64) (envGetList args.reverse [5, 2]) :: args.reverse
    exact ProofLib.Core.V5.instElimBupdWpTermCondBr (A := progArch arm64V4Arch .erased P ext cfg onExit)
      ext 14 _ post tailPost 0 16 [10, 8, 7, 5, 4, 1] 15 [9, 8, 7, 6, 5, 4, 3, 2, 1] env1
      (hT := h16 (envGetList env1 [10, 8, 7, 5, 4, 1]))
      (hE := h15 (envGetList env1 [9, 8, 7, 6, 5, 4, 3, 2, 1]))
  exact hInst.elim_bupd

private def mkCloneV5Pre (heap : Nat → Nat → SepProp) (srcBlock : BitVec 64 → Nat → SepProp)
    (innerPhys innerSlots : Nat → Nat) (dq : Dfrac)
    (p : BitVec 64 × BitVec 64 × ProtoMessageKeyData × Nat × Nat) : List (BitVec 64) → SepProp
  | [x0, x1] =>
    ⌜x0 = p.1 ∧ x1 = p.2.1 ∧ p.1.toNat + 104 ≤ 2 ^ 64 ∧
      ProtoMessageKeyCloneBounded p.2.2.1 ∧
      mkCost innerPhys p.2.2.1 ≤ p.2.2.2.1 ∧ mkCost innerSlots p.2.2.1 ≤ p.2.2.2.2⌝ ∗
    ptsToUninit p.1 104 ∗ ProtoMessageKeyOwn srcBlock p.2.1 dq p.2.2.1 ∗ heap p.2.2.2.1 p.2.2.2.2
  | _ => ⌜False⌝

private def mkCloneV5Post (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (innerPhys innerSlots : Nat → Nat) (dq : Dfrac)
    (p : BitVec 64 × BitVec 64 × ProtoMessageKeyData × Nat × Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp :=
  fun _ _ =>
    ProtoMessageKeyTightOwn dstBlock p.1 p.2.2.1 ∗
    ProtoMessageKeyOwn srcBlock p.2.1 dq p.2.2.1 ∗
    heap (p.2.2.2.1 - mkCost innerPhys p.2.2.1) (p.2.2.2.2 - mkCost innerSlots p.2.2.1)

private def chainCloneSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rustNoAllocShimSym
  | 1 => pl.symAddr rustAllocSym
  | 2 => pl.symAddr "memcpy"
  | 3 => pl.atomAddr bug20MkCloneRefId
  | 4 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 5 => pl.atomAddr bug20ChainCloneAtom.id
  | _ => 0#64

private def chainCloneStackOf (allocStackNeed : Nat) : SymId → Nat
  | 1 => allocStackNeed
  | 3 => 112 + allocStackNeed
  | 5 => 240 + (112 + allocStackNeed)
  | _ => 0

private def chainCloneProg : MidProg :=
  MidProg.add MidProg.empty 5
    { fn := bug20ChainClone_l2, cc := 0,
      abPred := FrameChunksAbLayout bug20ChainClone_hints.frameSize bug20ChainClone_hints.chunks }

private def chainCloneExt (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (outerPhys outerSlots innerPhys innerSlots : Nat → Nat) (dq : Dfrac) : Arm64EnvCtx :=
  ((((Arm64EnvCtx.empty (chainCloneSymAddr pl) bug20ChainClone_ccTable).withCall 0 1
      (mkV4GprSpec 1 0 0 (fun _ => emp) (fun _ _ => emp))).withCallFam 1 2
      (fun p : Nat × Nat => mkV4GprSpec 2 2 1 (allocV5Pre heap outerPhys outerSlots p)
        (allocV5Post heap dstBlock outerPhys outerSlots p))).withCallFam 2 3
      (fun bs : List (BitVec 8) => mkV4GprSpec 3 3 1 (memcpyV5Pre dq bs) (memcpyV5Post dq bs))).withCallFam 3 2
      (fun p : BitVec 64 × BitVec 64 × ProtoMessageKeyData × Nat × Nat =>
        mkV4GprSpec 2 2 1 (mkCloneV5Pre heap srcBlock innerPhys innerSlots dq p)
          (mkCloneV5Post heap dstBlock srcBlock innerPhys innerSlots dq p))

private theorem chainCloneExt_shim {pl : LinkPlacement} {heap : Nat → Nat → SepProp}
    {dstBlock srcBlock : BitVec 64 → Nat → SepProp}
    {outerPhys outerSlots innerPhys innerSlots : Nat → Nat} {dq : Dfrac} :
    (chainCloneExt pl heap dstBlock srcBlock outerPhys outerSlots innerPhys innerSlots dq).calls 0 1
      (mkV4GprSpec 1 0 0 (fun _ => emp) (fun _ _ => emp)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCall_self _ _ _ _)))

private theorem chainCloneExt_alloc {pl : LinkPlacement} {heap : Nat → Nat → SepProp}
    {dstBlock srcBlock : BitVec 64 → Nat → SepProp}
    {outerPhys outerSlots innerPhys innerSlots : Nat → Nat} {dq : Dfrac} (pa sa : Nat) :
    (chainCloneExt pl heap dstBlock srcBlock outerPhys outerSlots innerPhys innerSlots dq).calls 1 2
      (mkV4GprSpec 2 2 1 (allocV5Pre heap outerPhys outerSlots (pa, sa))
        (allocV5Post heap dstBlock outerPhys outerSlots (pa, sa))) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ (pa, sa)))

private theorem chainCloneExt_memcpy {pl : LinkPlacement} {heap : Nat → Nat → SepProp}
    {dstBlock srcBlock : BitVec 64 → Nat → SepProp}
    {outerPhys outerSlots innerPhys innerSlots : Nat → Nat} {dq : Dfrac} (bs : List (BitVec 8)) :
    (chainCloneExt pl heap dstBlock srcBlock outerPhys outerSlots innerPhys innerSlots dq).calls 2 3
      (mkV4GprSpec 3 3 1 (memcpyV5Pre dq bs) (memcpyV5Post dq bs)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ bs)

private theorem chainCloneExt_mkClone {pl : LinkPlacement} {heap : Nat → Nat → SepProp}
    {dstBlock srcBlock : BitVec 64 → Nat → SepProp}
    {outerPhys outerSlots innerPhys innerSlots : Nat → Nat} {dq : Dfrac}
    (sretP srcP : BitVec 64) (mk : ProtoMessageKeyData) (pa sa : Nat) :
    (chainCloneExt pl heap dstBlock srcBlock outerPhys outerSlots innerPhys innerSlots dq).calls 3 2
      (mkV4GprSpec 2 2 1 (mkCloneV5Pre heap srcBlock innerPhys innerSlots dq (sretP, srcP, mk, pa, sa))
        (mkCloneV5Post heap dstBlock srcBlock innerPhys innerSlots dq (sretP, srcP, mk, pa, sa))) :=
  Arm64EnvCtx.withCallFam_self _ _ _ _ (sretP, srcP, mk, pa, sa)

private def chainClonePost (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (outerPhys outerSlots innerPhys innerSlots : Nat → Nat) (sretPtr srcPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rets =>
    |==> (midAllocaRes arm64V4Arch.logic bug20ChainClone_l2.allocas ab ∗
      matchGprList 1 rets (fun _ =>
        ProtoChainOwn dstBlock sretPtr .full ch ∗
        ProtoChainOwn srcBlock srcPtr dq ch ∗
        heap (physAvail - chainCost outerPhys innerPhys ch)
          (slotsAvail - chainCost outerSlots innerSlots ch)))

private abbrev chainCloneCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (outerPhys outerSlots innerPhys innerSlots : Nat → Nat) (sretPtr srcPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (ab : AllocaId → BitVec 64) : MidBlockCtx arm64V4Arch .erased :=
  { prog := chainCloneProg,
    ext := chainCloneExt pl heap dstBlock srcBlock outerPhys outerSlots innerPhys innerSlots dq,
    cfg := { tlsBase := 0#64 }, onExit := fun o _ => onExit o, fn := bug20ChainClone_l2, ab := ab,
    post := chainClonePost heap dstBlock srcBlock outerPhys outerSlots innerPhys innerSlots
      sretPtr srcPtr dq ch physAvail slotsAvail ab }

private def srcChain12 (srcBlock : BitVec 64 → Nat → SepProp) (srcPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (c1 : Nat) (b1 : BitVec 64) (c2 : Nat) (b2 : BitVec 64) : SepProp :=
  ptsToU64 srcPtr dq (BitVec.ofNat 64 c1) ∗ ptsToU64 (srcPtr + 8#64) dq b1 ∗
  ptsToU64 (srcPtr + 16#64) dq (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
  srcVecBuf srcBlock dq c1 b1 ch.senderRatchetKey ∗
  ptsToU64 (srcPtr + 24#64) dq (BitVec.ofNat 64 c2) ∗ ptsToU64 (srcPtr + 32#64) dq b2 ∗
  ptsToU64 (srcPtr + 40#64) dq (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
  srcVecBuf srcBlock dq c2 b2 ch.senderRatchetKeyPrivate

private def srcChainAll (srcBlock : BitVec 64 → Nat → SepProp) (srcPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (c1 : Nat) (b1 : BitVec 64) (c2 : Nat) (b2 : BitVec 64)
    (c3 : Nat) (b3 : BitVec 64) : SepProp :=
  srcChain12 srcBlock srcPtr dq ch c1 b1 c2 b2 ∗
  ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcPtr + 56#64) dq b3 ∗
  ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
  (if c3 = 0 then emp else ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗
    if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗
      srcBlock b3 (104 * c3) else emp) ∗
  OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey

private theorem pack_srcChainAll {srcBlock : BitVec 64 → Nat → SepProp} {srcPtr : BitVec 64}
    {dq : Dfrac} {ch : ProtoChainData} {c1 c2 c3 : Nat} {b1 b2 b3 : BitVec 64}
    (hsrc104 : srcPtr.toNat + 104 ≤ 2 ^ 64)
    (h1 : srcPtr.toNat + 24 ≤ 2 ^ 64 ∧ ch.senderRatchetKey.length ≤ c1 ∧ c1 < 2 ^ 63 ∧ b1 ≠ 0#64 ∧ b1.toNat + c1 ≤ 2 ^ 64)
    (h2 : (srcPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ ch.senderRatchetKeyPrivate.length ≤ c2 ∧ c2 < 2 ^ 63 ∧ b2 ≠ 0#64 ∧ b2.toNat + c2 ≤ 2 ^ 64)
    (h3 : (srcPtr + 48#64).toNat + 24 ≤ 2 ^ 64 ∧ ch.messageKeys.length ≤ c3 ∧ c3 < 2 ^ 63 ∧ 104 * c3 < 2 ^ 63 ∧ b3 ≠ 0#64 ∧ b3.toNat % 8 = 0 ∧ b3.toNat + 104 * c3 ≤ 2 ^ 64) :
    srcChainAll srcBlock srcPtr dq ch c1 b1 c2 b2 c3 b3 ⊢ ProtoChainOwn srcBlock srcPtr dq ch := by
  dsimp only [srcChainAll, srcChain12, srcVecBuf, ProtoChainOwn]; rw [pure_eq_emp hsrc104, emp_sepConj]
  have p1 := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr) (bufPtr := b1) (dq := dq) (cap := c1) (bs := ch.senderRatchetKey) h1
  have p2 := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 24#64) (bufPtr := b2) (dq := dq) (cap := c2) (bs := ch.senderRatchetKeyPrivate) h2
  have p3 : (ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcPtr + 56#64) dq b3 ∗
      ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
      if c3 = 0 then emp else ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗
        if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3) else emp) ⊢
      VecProtoMessageKeyOwn srcBlock (srcPtr + 48#64) dq ch.messageKeys := by
    dsimp only [VecProtoMessageKeyOwn]
    refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) c3)
    refine Entails.trans ?_ (sepExists_intro _ b3)
    rw [pure_eq_emp h3, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at p1 p2; sep_rw [p1, p2, p3]; sep_perm

private theorem unpack_optCk_head (srcBlock : BitVec 64 → Nat → SepProp) (p : BitVec 64) (dq : Dfrac)
    (opt : Option ProtoChainKeyData) :
    OptProtoChainKeyOwn srcBlock p dq opt ⊢
      ∃ₛ wCap : BitVec 64, ∃ₛ Rest : SepProp,
        ⌜((opt.isNone = true ∧ wCap = vecNoneNicheWord) ∨
          (opt.isNone = false ∧ wCap + 1#64 ≠ 0#64 ∧ wCap ≠ vecNoneNicheWord)) ∧
          (ptsToU64 p dq wCap ∗ Rest ⊢ OptProtoChainKeyOwn srcBlock p dq opt)⌝ ∗
        ptsToU64 p dq wCap ∗ Rest := by
  cases opt with
  | none =>
    dsimp only [OptProtoChainKeyOwn]; ipm enter as [exists tail, [pure htp, hcap, htail]]; ipm exit
    refine Entails.trans (AtomSep.sepConj_elim_right _ _) (Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord))
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (p + 8#64) dq tail))
    rw [pure_eq_emp ⟨Or.inl ⟨rfl, rfl⟩, Entails.trans (by rw [pure_eq_emp htp, emp_sepConj]; exact Entails.rfl) (sepExists_intro _ tail)⟩, emp_sepConj]
    exact Entails.rfl
  | some ck =>
    dsimp only [OptProtoChainKeyOwn, RustVecU8Own]
    ipm enter as [exists pad, [pure hckP, [exists cCk, exists bCk, [pure hcCkP, h0, h8, h16, hbuf]], hidx, hpad]]; ipm exit
    have hne1 : BitVec.ofNat 64 cCk + 1#64 ≠ 0#64 := fun h => by
      have := ofNat64_add_one_ne_zero hcCkP.2.2.1; simp [h] at this
    have hneN : BitVec.ofNat 64 cCk ≠ vecNoneNicheWord := fun h => hne1 (by rw [h]; decide +kernel)
    refine Entails.trans (AtomSep.sepConj_elim_right _ _) (Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cCk)))
    refine Entails.trans ?_ (sepExists_intro _ (ptsToU64 (p + 8#64) dq bCk ∗ ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 ck.key.length) ∗ srcVecBuf srcBlock dq cCk bCk ck.key ∗ ptsToU32 (p + 24#64) dq ck.index ∗ ptsTo (p + 28#64) dq pad))
    have hre : (ptsToU64 p dq (BitVec.ofNat 64 cCk) ∗ (ptsToU64 (p + 8#64) dq bCk ∗ ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 ck.key.length) ∗ srcVecBuf srcBlock dq cCk bCk ck.key ∗ ptsToU32 (p + 24#64) dq ck.index ∗ ptsTo (p + 28#64) dq pad)) ⊢ OptProtoChainKeyOwn srcBlock p dq (some ck) := by
      dsimp only [OptProtoChainKeyOwn, srcVecBuf]; refine Entails.trans ?_ (sepExists_intro _ pad); rw [pure_eq_emp hckP, emp_sepConj]
      have pv := pack_rustVecU8Src (block := srcBlock) (ptr := p) (bufPtr := bCk) (dq := dq) (cap := cCk) (bs := ck.key) hcCkP; sep_rw [pv]; sep_perm
    rw [pure_eq_emp ⟨Or.inr ⟨rfl, hne1, hneN⟩, hre⟩, emp_sepConj]; dsimp only [srcVecBuf]; sep_perm

section ChainCloneV5
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {heap : Nat → Nat → SepProp} {dstBlock srcBlock : BitVec 64 → Nat → SepProp}
  {outerPhys outerSlots innerPhys innerSlots : Nat → Nat}
  {sretPtr srcPtr : BitVec 64} {dq : Dfrac} {ch : ProtoChainData}
  {physAvail slotsAvail : Nat} {ab : AllocaId → BitVec 64}

private theorem chain_clone_blk19 (habBnd : (ab 0).toNat + 144 ≤ 2 ^ 64)
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (pad4 : List (BitVec 8)) (hpad4 : pad4.length = 4)
    (o1 o2 oCk wCap wIdx oMks x0d : BitVec 64) (AbRest : SepProp)
    (hRec : (AbRest ∗ ptsToU64 (ab 0 + 32#64) .full oCk) ⊢ |==> ptsToUninit (ab 0) 144) :
    (ptsToUninit sretPtr 100 ∗ ptsTo (sretPtr + 100#64) .full pad4 ∗
     ptsToU64 (ab 0 + 32#64) .full oCk ∗ AbRest ∗
     ClonedVecParts dstBlock o1 ch.senderRatchetKey ∗
     ClonedVecParts dstBlock o2 ch.senderRatchetKeyPrivate ∗
     ClonedOptCkParts dstBlock wCap oCk (wIdx.truncate 32) ch.chainKey ∗
     ClonedVecMkParts dstBlock oMks ch.messageKeys ∗
     ProtoChainOwn srcBlock srcPtr dq ch ∗
     heap (physAvail - chainCost outerPhys innerPhys ch)
       (slotsAvail - chainCost outerSlots innerSlots ch)) ⊢
    (chainCloneCtx onExit pl heap dstBlock srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab).wpBlk 19
      [.int .w64 x0d, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKey.length),
       .int .w64 oMks, .int .w64 o1, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length),
       .int .w64 wCap, .int .w64 o2, .int .w64 wIdx, .int .w64 (BitVec.ofNat 64 ch.messageKeys.length)] := by
  prog_alloca_split sretPtr into [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4]
  prog_steps_block
  dsimp only [chainCloneCtx, chainClonePost, matchGprList, Val.encodeLE, Val.as64, Val.asInt]
  rw [show bug20ChainClone_l2.allocas = [{ size := 144, align := 16 }] by rfl, midAllocaRes_singleton]
  change _ ⊢ |==> ((⌜(ab 0).toNat + 144 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 144 ∗ emp) ∗ _)
  rw [pure_eq_emp habBnd, emp_sepConj]
  have hp1 := pack_clonedVecParts (block := dstBlock) (hdrPtr := sretPtr) (outBuf := o1) (bs := ch.senderRatchetKey) (by omega)
  have hp2 := pack_clonedVecParts (block := dstBlock) (hdrPtr := sretPtr + 24#64) (outBuf := o2) (bs := ch.senderRatchetKeyPrivate) (by bv_omega)
  have hp3 := pack_clonedVecMkParts (block := dstBlock) (hdrPtr := sretPtr + 48#64) (outBuf := oMks) (mks := ch.messageKeys) (by bv_omega)
  have hp4 := pack_clonedOptCkParts (block := dstBlock) (hdrPtr := sretPtr + 72#64) (wCap := wCap) (wBuf := oCk) (wIdx := wIdx.truncate 32) (pad := pad4) (opt := ch.chainKey) (by bv_omega) hpad4
  have hpackOut : (RustVecU8Own dstBlock sretPtr .full ch.senderRatchetKey ∗
      RustVecU8Own dstBlock (sretPtr + 24#64) .full ch.senderRatchetKeyPrivate ∗
      VecProtoMessageKeyOwn dstBlock (sretPtr + 48#64) .full ch.messageKeys ∗
      OptProtoChainKeyOwn dstBlock (sretPtr + 72#64) .full ch.chainKey) ⊢
      ProtoChainOwn dstBlock sretPtr .full ch := by
    dsimp only [ProtoChainOwn]; rw [pure_eq_emp hsret104, emp_sepConj]; sep_perm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp1 hp2 hp3 hp4
  simp only [↓reduceDIte]
  ipm enter as [hs72, hs64, hs56, hs48, hs96, hs88, hs80, hs40, hs32, hs24, hs16, hs8, hs0, hpad, hab32, habR, hc1, hc2, hcCk, hcMks, hsrc, hheap]
  ipm update hAlloca consuming [habR, hab32] by hRec; ipm update intro
  ipm have hv1 consuming [hs0, hs8, hs16, hc1] by hp1
  ipm have hv2 consuming [hs24, hs32, hs40, hc2] by hp2
  ipm have hv3 consuming [hs48, hs56, hs64, hcMks] by hp3
  ipm have hv4 consuming [hs72, hs80, hs88, hs96, hpad, hcCk] by hp4
  ipm have hout consuming [hv1, hv2, hv3, hv4] by hpackOut
  ipm frame!

private theorem chain_clone_mk_loop {outMksBuf b3 wCap : BitVec 64}
    (habBnd : (ab 0).toNat + 144 ≤ 2 ^ 64)
    (hmks104Max : 104 * ch.messageKeys.length ≤ MAX_MALLOC_REQ)
    (homBnd : outMksBuf.toNat + 104 * ch.messageKeys.length ≤ 2 ^ 64)
    (rem : List ProtoMessageKeyData) (done paL saL : Nat) (x0L : BitVec 64) (Frame : SepProp)
    (hsum : done + rem.length = ch.messageKeys.length)
    (hmkBnd : ∀ mk ∈ rem, ProtoMessageKeyCloneBounded mk)
    (hpaL : mkSliceCost innerPhys rem ≤ paL) (hsaL : mkSliceCost innerSlots rem ≤ saL)
    (hpF : paL - mkSliceCost innerPhys rem = physAvail - chainCost outerPhys innerPhys ch)
    (hsF : saL - mkSliceCost innerSlots rem = slotsAvail - chainCost outerSlots innerSlots ch)
    (hcont : ∀ x0e,
      (ptsToUninit (ab 0 + 40#64) 104 ∗
       ProtoMessageKeySliceOwn dstBlock (outMksBuf + BitVec.ofNat 64 (104 * done)) .full rem ∗
       ProtoMessageKeySliceOwn srcBlock (b3 + BitVec.ofNat 64 (104 * done)) dq rem ∗
       heap (physAvail - chainCost outerPhys innerPhys ch)
         (slotsAvail - chainCost outerSlots innerSlots ch) ∗ Frame) ⊢
      (chainCloneCtx onExit pl heap dstBlock srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab).wpBlk 16
        [.int .w64 x0e, .int .w64 sretPtr, .int .w64 outMksBuf,
         .int .w64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length), .int .w64 wCap,
         .int .w64 (BitVec.ofNat 64 ch.messageKeys.length)]) :
    (ptsToUninit (ab 0 + 40#64) 104 ∗
     ptsToUninit (outMksBuf + BitVec.ofNat 64 (104 * done)) (104 * rem.length) ∗
     ProtoMessageKeySliceOwn srcBlock (b3 + BitVec.ofNat 64 (104 * done)) dq rem ∗
     heap paL saL ∗ Frame) ⊢
    (chainCloneCtx onExit pl heap dstBlock srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab).wpBlk 14
      [.int .w64 x0L, .int .w64 (b3 + BitVec.ofNat 64 (104 * done)), .int .w64 sretPtr,
       .int .w64 outMksBuf, .int .w64 (BitVec.ofNat 64 (104 * ch.messageKeys.length)),
       .int .w64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length), .int .w64 wCap,
       .int .w64 (BitVec.ofNat 64 (104 * done)), .int .w64 (BitVec.ofNat 64 rem.length),
       .int .w64 (BitVec.ofNat 64 ch.messageKeys.length)] := by
  have hlt63 := max_malloc_req_lt_pow63
  have hab40 : (ab 0 + 40#64).toNat + 104 ≤ 2 ^ 64 := by bv_omega
  induction rem generalizing done paL saL x0L Frame with
  | nil =>
    simp only [List.length_nil, Nat.add_zero, Nat.mul_zero, mkSliceCost, Nat.sub_zero,
      ProtoMessageKeySliceOwn, ptsToUninit_zero] at hsum hpF hsF hcont ⊢
    subst hpF hsF; prog_steps_block
    rw [hsum]; simp only [beq_self_eq_true, ↓reduceIte]
    exact Entails.trans (by sep_perm) (hcont x0L)
  | cons mk tl ih =>
    have hmkHead : ProtoMessageKeyCloneBounded mk := hmkBnd mk List.mem_cons_self
    have htlBnd : ∀ m ∈ tl, ProtoMessageKeyCloneBounded m := fun m hm => hmkBnd m (List.mem_cons_of_mem _ hm)
    dsimp only [mkSliceCost] at hpaL hsaL hpF hsF
    have hstep_off : ∀ p : BitVec 64, (p + BitVec.ofNat 64 (104 * done)) + 104#64 = p + BitVec.ofNat 64 (104 * (done + 1)) := by
      intro p; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add, Nat.add_comm]
    let srcElem := b3 + BitVec.ofNat 64 (104 * done)
    let outElem := outMksBuf + BitVec.ofNat 64 (104 * done)
    have houtElem104 : outElem.toNat + 104 ≤ 2 ^ 64 := by
      dsimp only [outElem]
      rw [BitVec.toNat_add, ofNat64_toNat (by simp at hsum; omega), Nat.mod_eq_of_lt (by simp at hsum; omega)]
      simp at hsum; omega
    have hsplit_out : ptsToUninit outElem (104 * (mk :: tl).length) =
        (ptsToUninit outElem 104 ∗ ptsToUninit (outMksBuf + BitVec.ofNat 64 (104 * (done + 1))) (104 * tl.length)) := by
      rw [show 104 * (mk :: tl).length = 104 + 104 * tl.length by simp [Nat.mul_add, Nat.add_comm],
        ptsToUninit_add (by simp at hsum; omega), hstep_off]
    have hne_off : BitVec.ofNat 64 (104 * ch.messageKeys.length) ≠ BitVec.ofNat 64 (104 * done) :=
      ofNat64_ne_of_ne (by simp at hsum; omega) (by omega) (by simp at hsum; omega)
    prog_steps_block; prog_branch
    dsimp only [ProtoMessageKeySliceOwn]
    prog_steps_block
    prog_ext_call! (chainCloneExt_mkClone (pl := pl) (heap := heap) (dstBlock := dstBlock) (srcBlock := srcBlock)
      (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots)
      (dq := dq) (ab 0 + 40#64) srcElem mk paL saL) => rMk
    · dsimp only; exact ⟨rfl, rfl, hab40, hmkHead, by omega, by omega⟩
    change BitVec 64 at rMk
    have hreloc := Entails.trans (protoMessageKeyTightOwn_to_own dstBlock (ab 0 + 40#64) mk)
      (reloc_protoMessageKey dstBlock .full mk (ab 0 + 40#64) outElem houtElem104)
    rw [hsplit_out]
    prog_alloca_split outElem into [16, 16, 16, 16, 16, 16, 8]
    ipm enter as [[htight, hsrcMk, hhp], houtAll, htlSrc, hfr]
    ipm have [exists mkBytes, [pure h104, hsrcBytes, hwand]] consuming htight by hreloc
    ipm exit
    rw [split_104_6Q_1X (ab 0 + 40#64) mkBytes h104]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block
    have hlen_lt : (mk :: tl).length < 2 ^ 64 := by simp only [List.length_cons] at hsum ⊢; omega
    have htl_lt : tl.length < 2 ^ 64 := by simp only [List.length_cons] at hsum ⊢; omega
    have hsub1 : BitVec.ofNat 64 (mk :: tl).length - 1#64 = BitVec.ofNat 64 tl.length := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ofNat64_toNat hlen_lt]; simp),
        ofNat64_toNat hlen_lt, ofNat64_toNat htl_lt]; simp
    rw [hsub1]
    have hmergeDst : (ptsTo (outElem + 32#64) .full (leBytes128 (word128OfBytesLE mkBytes 32)) ∗
        ptsTo (outElem + 96#64) .full (leBytes64 (word64OfBytesLE mkBytes 96)) ∗
        ptsTo (outElem + 16#64) .full (leBytes128 (word128OfBytesLE mkBytes 16)) ∗
        ptsTo outElem .full (leBytes128 (word128OfBytesLE mkBytes 0)) ∗
        ptsTo (outElem + 80#64) .full (leBytes128 (word128OfBytesLE mkBytes 80)) ∗
        ptsTo (outElem + 64#64) .full (leBytes128 (word128OfBytesLE mkBytes 64)) ∗
        ptsTo (outElem + 48#64) .full (leBytes128 (word128OfBytesLE mkBytes 48))) ⊢
        ptsTo outElem .full mkBytes := by
      rw [split_104_6Q_1X outElem mkBytes h104]; unfold ptsToU128 ptsToU64; sep_perm
    have hmergeSrc : (ptsToU128 (ab 0 + 40#64) .full (word128OfBytesLE mkBytes 0) ∗
        ptsToU128 (ab 0 + 56#64) .full (word128OfBytesLE mkBytes 16) ∗
        ptsToU128 (ab 0 + 72#64) .full (word128OfBytesLE mkBytes 32) ∗
        ptsToU128 (ab 0 + 88#64) .full (word128OfBytesLE mkBytes 48) ∗
        ptsToU128 (ab 0 + 104#64) .full (word128OfBytesLE mkBytes 64) ∗
        ptsToU128 (ab 0 + 120#64) .full (word128OfBytesLE mkBytes 80) ∗
        ptsToU64 (ab 0 + 136#64) .full (word64OfBytesLE mkBytes 96)) ⊢
        ptsTo (ab 0 + 40#64) .full mkBytes := by
      rw [split_104_6Q_1X (ab 0 + 40#64) mkBytes h104]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    have hfin := reloc_mk104_finish dstBlock (ab 0 + 40#64) outElem mk mkBytes h104
    cases htl : tl with
    | nil =>
      subst htl; prog_branch
      refine Entails.trans ?_ (elimBupd_wpBlockTerm_load (by decide +kernel)).elim_bupd
      rw [show Nat.mul 104 [].length = 0 from rfl, ptsToUninit_zero]
      have hpE : paL - mkCost innerPhys mk = physAvail - chainCost outerPhys innerPhys ch := by
        simp [mkSliceCost] at hpF; omega
      have hsE : saL - mkCost innerSlots mk = slotsAvail - chainCost outerSlots innerSlots ch := by
        simp [mkSliceCost] at hsF; omega
      rw [hpE, hsE]
      ipm enter as [hd32, hd96, hd16, hd0, hd80, hd64, hd48, _, [[[[[hsrcMk, hhp], htlU], htlSrc], hfr], hsrcBytes], hwand]
      ipm have hdstB consuming [hd32, hd96, hd16, hd0, hd80, hd64, hd48] by hmergeDst
      ipm have hsrcB consuming hsrcBytes by hmergeSrc
      ipm update [houtMk, hab40U] consuming [hdstB, hsrcB, hwand] by hfin
      ipm update intro; ipm exit
      refine Entails.trans ?_ (hcont rMk)
      dsimp only [ProtoMessageKeySliceOwn, outElem, srcElem]; sep_perm
    | cons mk2 tl2 =>
      have hne_tl : BitVec.ofNat 64 (mk2 :: tl2).length ≠ 0#64 :=
        ofNat64_ne_zero (by simp) (by rw [← htl]; exact htl_lt)
      prog_branch
      refine Entails.trans ?_ elimBupd_chain_b14.elim_bupd
      rw [← htl]
      have hdone_add : BitVec.ofNat 64 (104 * done) + 104#64 = BitVec.ofNat 64 (104 * (done + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add, Nat.add_comm]
      rw [hdone_add]
      ipm enter as [hd32, hd96, hd16, hd0, hd80, hd64, hd48, _, [[[[[hsrcMk, hhp], htlU], htlSrc], hfr], hsrcBytes], hwand]
      ipm have hdstB consuming [hd32, hd96, hd16, hd0, hd80, hd64, hd48] by hmergeDst
      ipm have hsrcB consuming hsrcBytes by hmergeSrc
      ipm update [houtMk, hab40U] consuming [hdstB, hsrcB, hwand] by hfin
      ipm update intro; ipm exit
      refine Entails.trans ?_ (ih (done + 1) (paL - mkCost innerPhys mk) (saL - mkCost innerSlots mk) rMk
        (ProtoMessageKeyOwn dstBlock outElem .full mk ∗ ProtoMessageKeyOwn srcBlock srcElem dq mk ∗ Frame)
        (by simp at hsum; omega) htlBnd (by omega) (by omega) (by omega) (by omega)
        (fun x0e => Entails.trans (by dsimp only [ProtoMessageKeySliceOwn, outElem, srcElem]; rw [hstep_off outMksBuf, hstep_off b3]; sep_perm) (hcont x0e)))
      dsimp only [outElem, srcElem]; sep_perm

private theorem chain_clone_mks {c1 c2 c3 : Nat} {b1 b2 b3 : BitVec 64}
    (habBnd : (ab 0).toNat + 144 ≤ 2 ^ 64) (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (pad4 : List (BitVec 8)) (hpad4 : pad4.length = 4)
    (hmks104Max : 104 * ch.messageKeys.length ≤ MAX_MALLOC_REQ)
    (hmksAll : ∀ mk ∈ ch.messageKeys, ProtoMessageKeyCloneBounded mk)
    (hpa0 : chainCost outerPhys innerPhys ch ≤ physAvail) (hsa0 : chainCost outerSlots innerSlots ch ≤ slotsAvail)
    (hle3 : ch.messageKeys.length ≤ c3)
    (hpackSrc : srcChainAll srcBlock srcPtr dq ch c1 b1 c2 b2 c3 b3 ⊢ ProtoChainOwn srcBlock srcPtr dq ch)
    (o1 o2 oCk wCap wIdx x0d : BitVec 64) :
    (ptsToUninit sretPtr 100 ∗ ptsTo (sretPtr + 100#64) .full pad4 ∗
     ptsToUninit (ab 0) 32 ∗ ptsToU64 (ab 0 + 32#64) .full oCk ∗ ptsToUninit (ab 0 + 40#64) 104 ∗
     ClonedVecParts dstBlock o1 ch.senderRatchetKey ∗ ClonedVecParts dstBlock o2 ch.senderRatchetKeyPrivate ∗
     ClonedOptCkParts dstBlock wCap oCk (wIdx.truncate 32) ch.chainKey ∗
     srcChainAll srcBlock srcPtr dq ch c1 b1 c2 b2 c3 b3 ∗
     heap (physAvail - vecU8Cost outerPhys ch.senderRatchetKey - vecU8Cost outerPhys ch.senderRatchetKeyPrivate - optCkCost outerPhys ch.chainKey)
          (slotsAvail - vecU8Cost outerSlots ch.senderRatchetKey - vecU8Cost outerSlots ch.senderRatchetKeyPrivate - optCkCost outerSlots ch.chainKey)) ⊢
    (chainCloneCtx onExit pl heap dstBlock srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab).wpBlk
      (if ch.messageKeys.length = 0 then 18 else 12)
      (if ch.messageKeys.length = 0 then
        [.int .w64 x0d, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKey.length),
         .int .w64 o1, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length),
         .int .w64 wCap, .int .w64 o2, .int .w64 wIdx, .int .w64 (BitVec.ofNat 64 ch.messageKeys.length)]
       else
        [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKey.length), .int .w64 srcPtr,
         .int .w64 o1, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length),
         .int .w64 wCap, .int .w64 o2, .int .w64 wIdx, .int .w64 (BitVec.ofNat 64 ch.messageKeys.length)]) := by
  have hlt63 := max_malloc_req_lt_pow63
  let pa3 := physAvail - vecU8Cost outerPhys ch.senderRatchetKey - vecU8Cost outerPhys ch.senderRatchetKeyPrivate - optCkCost outerPhys ch.chainKey
  let sa3 := slotsAvail - vecU8Cost outerSlots ch.senderRatchetKey - vecU8Cost outerSlots ch.senderRatchetKeyPrivate - optCkCost outerSlots ch.chainKey
  by_cases hm0 : ch.messageKeys.length = 0
  · simp only [hm0, ↓reduceIte]
    have hmnil : ch.messageKeys = [] := List.eq_nil_of_length_eq_zero hm0
    have hpf : physAvail - chainCost outerPhys innerPhys ch = pa3 := by dsimp only [pa3, chainCost, vecMkCost]; simp only [hm0, ↓reduceIte]; omega
    have hsf : slotsAvail - chainCost outerSlots innerSlots ch = sa3 := by dsimp only [sa3, chainCost, vecMkCost]; simp only [hm0, ↓reduceIte]; omega
    have hcm : emp ⊢ ClonedVecMkParts dstBlock 8#64 ch.messageKeys := by
      rw [hmnil]; dsimp only [ClonedVecMkParts]
      rw [pure_eq_emp ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, emp_sepConj]
      simp only [List.length_nil, ↓reduceIte]; exact Entails.rfl
    prog_steps_block
    have hRec0 : ((ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 40#64) 104) ∗ ptsToU64 (ab 0 + 32#64) .full oCk) ⊢ |==> ptsToUninit (ab 0) 144 := by
      ipm enter as [[h0, h40], h32]; ipm update h32' consuming h32 by ProofLib.Arm64.V5.ptsToU64_to_uninit
      ipm update intro; ipm exit
      rw [ptsToUninit_add (addr := ab 0) (m := 32) (n := 112) (by decide +kernel),
        ptsToUninit_add (addr := ab 0 + 32#64) (m := 8) (n := 104) (by decide +kernel)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
    have h19 := @chain_clone_blk19 onExit pl heap dstBlock srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab
      habBnd hsret104 pad4 hpad4 o1 o2 oCk wCap wIdx 8#64 x0d _ hRec0
    simp only [hm0] at h19
    refine Entails.trans ?_ h19
    rw [hpf, hsf, ← emp_sepConj (heap pa3 sa3)]; sep_rw [hpackSrc, hcm]; sep_perm
  · simp only [hm0, ↓reduceIte]; have hc3_ne : c3 ≠ 0 := by omega
    prog_alloca_split (ab 0) into [4, 4, 8, 8, 8]
    dsimp only [srcChainAll]; simp only [hc3_ne, ↓reduceIte]
    prog_steps_block
    prog_ext_call! (chainCloneExt_shim (pl := pl) (heap := heap) (dstBlock := dstBlock) (srcBlock := srcBlock) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq)) => _
    prog_steps_block
    prog_ext_call! (chainCloneExt_alloc (pl := pl) (heap := heap) (dstBlock := dstBlock) (srcBlock := srcBlock) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq) pa3 sa3) => outMksBuf
    · rw [mul_104_bv_v5 (by omega), ofNat64_toNat (by omega)]
      exact ⟨by omega, hmks104Max, by decide +kernel, by change 8 ≤ _; omega,
        by dsimp only [pa3, chainCost, vecMkCost] at hpa0 ⊢; simp only [hm0, ↓reduceIte] at hpa0 ⊢; omega,
        by dsimp only [sa3, chainCost, vecMkCost] at hsa0 ⊢; simp only [hm0, ↓reduceIte] at hsa0 ⊢; omega⟩
    rw [mul_104_bv_v5 (by omega), ofNat64_toNat (by omega)]
    change BitVec 64 at outMksBuf
    refine elim_pure_left_sep fun ⟨homNe, homAl16, _, homBnd⟩ => ?_
    prog_steps_block; prog_branch; prog_steps_block
    rw [mul_104_bv_v5 (by omega)]
    have homAl8 : outMksBuf.toNat % 8 = 0 := by omega
    let Spill : SepProp :=
      ptsToUninit sretPtr 100 ∗ ptsTo (sretPtr + 100#64) .full pad4 ∗
      ptsToUninit (ab 0) 4 ∗ ptsToU32 (ab 0 + 4#64) .full (wIdx.truncate 32) ∗
      ptsToU64 (ab 0 + 8#64) .full o2 ∗ ptsToU64 (ab 0 + 16#64) .full o1 ∗
      ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
      ptsToU64 (ab 0 + 32#64) .full oCk ∗
      ClonedVecParts dstBlock o1 ch.senderRatchetKey ∗
      ClonedVecParts dstBlock o2 ch.senderRatchetKeyPrivate ∗
      ClonedOptCkParts dstBlock wCap oCk (wIdx.truncate 32) ch.chainKey ∗
      dstBlock outMksBuf (104 * ch.messageKeys.length) ∗
      srcChain12 srcBlock srcPtr dq ch c1 b1 c2 b2 ∗
      ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcPtr + 56#64) dq b3 ∗
      ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
      (if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3) else emp) ∗
      OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey
    have hblk16 : ∀ x0e : BitVec 64,
        (ptsToUninit (ab 0 + 40#64) 104 ∗
         ProtoMessageKeySliceOwn dstBlock outMksBuf .full ch.messageKeys ∗
         ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗
         heap (physAvail - chainCost outerPhys innerPhys ch)
           (slotsAvail - chainCost outerSlots innerSlots ch) ∗ Spill) ⊢
        (chainCloneCtx onExit pl heap dstBlock srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab).wpBlk 16
          [.int .w64 x0e, .int .w64 sretPtr, .int .w64 outMksBuf,
           .int .w64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length), .int .w64 wCap,
           .int .w64 (BitVec.ofNat 64 ch.messageKeys.length)] := by
      intro x0e; dsimp only [Spill]; prog_steps_block
      have hcm : (ProtoMessageKeySliceOwn dstBlock outMksBuf .full ch.messageKeys ∗
          dstBlock outMksBuf (104 * ch.messageKeys.length)) ⊢ ClonedVecMkParts dstBlock outMksBuf ch.messageKeys := by
        dsimp only [ClonedVecMkParts]
        rw [pure_eq_emp ⟨by omega, by omega, homNe, homAl8, homBnd⟩, emp_sepConj]
        simp only [hm0, ↓reduceIte]; exact Entails.rfl
      have hsrc_re : (srcChain12 srcBlock srcPtr dq ch c1 b1 c2 b2 ∗
          ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcPtr + 56#64) dq b3 ∗
          ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
          ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗
          (if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3) else emp) ∗
          OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey) ⊢ ProtoChainOwn srcBlock srcPtr dq ch := by
        refine Entails.trans ?_ hpackSrc; dsimp only [srcChainAll]; simp only [hc3_ne, ↓reduceIte]; sep_perm
      let Ab16 : SepProp :=
        ptsToUninit (ab 0) 4 ∗ ptsToU32 (ab 0 + 4#64) .full (wIdx.truncate 32) ∗
        ptsToU64 (ab 0 + 8#64) .full o2 ∗ ptsToU64 (ab 0 + 16#64) .full o1 ∗
        ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
        ptsToUninit (ab 0 + 40#64) 104
      have hRecFull : (Ab16 ∗ ptsToU64 (ab 0 + 32#64) .full oCk) ⊢ |==> ptsToUninit (ab 0) 144 := by
        dsimp only [Ab16]
        ipm enter as [[h0, h4, h8, h16, h24, h40], h32]
        ipm update u4 consuming h4 by ProofLib.Arm64.V5.ptsToU32_to_uninit
        ipm update u8 consuming h8 by ProofLib.Arm64.V5.ptsToU64_to_uninit
        ipm update u16 consuming h16 by ProofLib.Arm64.V5.ptsToU64_to_uninit
        ipm update u24 consuming h24 by ProofLib.Arm64.V5.ptsToU64_to_uninit
        ipm update u32 consuming h32 by ProofLib.Arm64.V5.ptsToU64_to_uninit
        ipm update intro; ipm exit
        have hsp (a : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) :
            ptsToUninit a (m + n) = (ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n) := ptsToUninit_add h
        rw [hsp (ab 0) 4 140 (by decide +kernel), hsp _ 4 136 (by decide +kernel),
          hsp _ 8 128 (by decide +kernel), hsp _ 8 120 (by decide +kernel),
          hsp _ 8 112 (by decide +kernel), hsp _ 8 104 (by decide +kernel)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
      refine Entails.trans ?_ (chain_clone_blk19 habBnd hsret104 pad4 hpad4 o1 o2 oCk wCap
        (BitVec.zeroExtend 64 (wIdx.truncate 32)) outMksBuf x0e Ab16 hRecFull)
      dsimp only [Ab16]; rw [ze64_trunc32]; sep_rw [hcm, hsrc_re]; sep_perm
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 (104 * 0) from rfl,
      show b3 = b3 + BitVec.ofNat 64 (104 * 0) by simp]
    refine Entails.trans ?_ (chain_clone_mk_loop (wCap := wCap) habBnd hmks104Max homBnd ch.messageKeys 0
      (pa3 - outerPhys (104 * ch.messageKeys.length)) (sa3 - outerSlots (104 * ch.messageKeys.length))
      outMksBuf Spill (Nat.zero_add _) hmksAll
      (by dsimp only [pa3, chainCost, vecMkCost] at hpa0 ⊢; simp only [hm0, ↓reduceIte] at hpa0 ⊢; omega)
      (by dsimp only [sa3, chainCost, vecMkCost] at hsa0 ⊢; simp only [hm0, ↓reduceIte] at hsa0 ⊢; omega)
      (by dsimp only [pa3, chainCost, vecMkCost]; simp only [hm0, ↓reduceIte]; omega)
      (by dsimp only [sa3, chainCost, vecMkCost]; simp only [hm0, ↓reduceIte]; omega)
      (fun x0e => Entails.trans (by simp only [Nat.mul_zero, BitVec.add_zero]; sep_perm) (hblk16 x0e)))
    dsimp only [Spill, Val.encodeLE, ptsToU64, ptsToU32]; simp only [Nat.mul_zero, BitVec.add_zero]; sep_perm

private theorem chain_clone_ck {c1 c2 c3 : Nat} {b1 b2 b3 : BitVec 64}
    (habBnd : (ab 0).toNat + 144 ≤ 2 ^ 64) (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (pad4 : List (BitVec 8)) (hpad4 : pad4.length = 4)
    (hchBnd : ProtoChainCloneBounded ch) (hpa0 : chainCost outerPhys innerPhys ch ≤ physAvail)
    (hsa0 : chainCost outerSlots innerSlots ch ≤ slotsAvail) (hle3 : ch.messageKeys.length ≤ c3)
    (hpackSrc : srcChainAll srcBlock srcPtr dq ch c1 b1 c2 b2 c3 b3 ⊢ ProtoChainOwn srcBlock srcPtr dq ch)
    (o1 o2 initCk x0p : BitVec 64) :
    (ptsToUninit sretPtr 100 ∗ ptsTo (sretPtr + 100#64) .full pad4 ∗
     ptsToUninit (ab 0) 32 ∗ ptsToU64 (ab 0 + 32#64) .full initCk ∗ ptsToUninit (ab 0 + 40#64) 104 ∗
     ClonedVecParts dstBlock o1 ch.senderRatchetKey ∗ ClonedVecParts dstBlock o2 ch.senderRatchetKeyPrivate ∗
     srcChainAll srcBlock srcPtr dq ch c1 b1 c2 b2 c3 b3 ∗
     heap (physAvail - vecU8Cost outerPhys ch.senderRatchetKey - vecU8Cost outerPhys ch.senderRatchetKeyPrivate)
          (slotsAvail - vecU8Cost outerSlots ch.senderRatchetKey - vecU8Cost outerSlots ch.senderRatchetKeyPrivate)) ⊢
    (chainCloneCtx onExit pl heap dstBlock srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab).wpBlk
      (if ch.chainKey.isNone then 11 else 5)
      [.int .w64 x0p, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKey.length), .int .w64 srcPtr,
       .int .w64 o1, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length), .int .w64 o2] := by
  have hlt63 := max_malloc_req_lt_pow63
  have ⟨_, _, hckBnd, hmks104Max, hmksAll⟩ := hchBnd
  have hMks := @chain_clone_mks onExit pl heap dstBlock srcBlock outerPhys outerSlots innerPhys innerSlots
    sretPtr srcPtr dq ch physAvail slotsAvail ab c1 c2 c3 b1 b2 b3 habBnd hsret104 pad4 hpad4 hmks104Max hmksAll hpa0 hsa0 hle3 hpackSrc
  cases hck : ch.chainKey with
  | none =>
    simp only [Option.isNone_none, ↓reduceIte]; dsimp only [srcChainAll]; prog_enter
    refine wpOps_undef64 fun uIdx => ?_
    prog_steps_block
    have hckE : emp ⊢ ClonedOptCkParts dstBlock vecNoneNicheWord initCk (uIdx.truncate 32) none := by
      dsimp only [ClonedOptCkParts]; rw [pure_eq_emp rfl]; exact Entails.rfl
    by_cases hm0 : ch.messageKeys.length = 0
    on_goal 1 => simp only [hm0]
    on_goal 2 => have hne := ofNat64_ne_zero hm0 (by omega)
    all_goals (prog_branch; have hk := hMks o1 o2 initCk vecNoneNicheWord uIdx x0p; simp only [hm0, hck, optCkCost, Nat.sub_zero, ↓reduceIte] at hk ⊢; refine Entails.trans ?_ hk; dsimp only [srcChainAll]; simp only [hm0, hck, Nat.sub_zero]; rw [← emp_sepConj (heap _ _)]; sep_rw [hckE]; sep_perm)
  | some ck =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]; simp only [hck] at hckBnd; dsimp only [srcChainAll]; rw [hck]
    ipm enter as [hsret, hpad, hab0, hab32, hab40, hc1, hc2, [hsc12, hc3, hb3, hmkl, hmkbuf, hoptCk], hhp]
    ipm ctx unfold [OptProtoChainKeyOwn, RustVecU8Own]
    ipm have [exists ckPad4, [pure hckP, exists cCk, exists bCk, [pure hcCkP, hvCk], hckIdx, hckPad]] from hyp hoptCk
    rcases hckP with ⟨hck32, hckPad4⟩; rcases hcCkP with ⟨hck24, hleCk, hcCk63, hneCk, hbndCk⟩; ipm exit
    have hadd (a b : BitVec 64) : srcPtr + a + b = srcPtr + (a + b) := BitVec.add_assoc _ _ _
    rw [hadd 72#64 8#64, hadd 72#64 16#64, hadd 72#64 24#64, hadd 72#64 28#64]; simp only [BitVec.reduceAdd]
    have hpackCk : (ptsToU64 (srcPtr + 72#64) dq (BitVec.ofNat 64 cCk) ∗ ptsToU64 (srcPtr + 80#64) dq bCk ∗
        ptsToU64 (srcPtr + 88#64) dq (BitVec.ofNat 64 ck.key.length) ∗ srcVecBuf srcBlock dq cCk bCk ck.key ∗
        ptsToU32 (srcPtr + 96#64) dq ck.index ∗ ptsTo (srcPtr + 100#64) dq ckPad4) ⊢
        OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq (some ck) := by
      dsimp only [OptProtoChainKeyOwn, srcVecBuf]; refine Entails.trans ?_ (sepExists_intro _ ckPad4)
      rw [pure_eq_emp ⟨hck32, hckPad4⟩, emp_sepConj]
      have pv := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 72#64) (bufPtr := bCk) (dq := dq) (cap := cCk) (bs := ck.key) ⟨hck24, hleCk, hcCk63, hneCk, hbndCk⟩
      rw [hadd 72#64 8#64, hadd 72#64 16#64] at pv; rw [hadd 72#64 24#64, hadd 72#64 28#64]; simp only [BitVec.reduceAdd] at pv ⊢; sep_rw [pv]; sep_perm
    prog_steps_block
    by_cases hck0 : ck.key.length = 0
    · simp only [hck0]; prog_branch; prog_steps_block
      have hckE : emp ⊢ ClonedOptCkParts dstBlock 0#64 1#64 ((BitVec.zeroExtend 64 ck.index).truncate 32) (some ck) := by
        dsimp only [ClonedOptCkParts]; rw [ze64_trunc32, List.eq_nil_of_length_eq_zero hck0, pure_eq_emp ⟨rfl, rfl⟩, emp_sepConj]
        exact clonedVecParts_empty dstBlock
      by_cases hm0 : ch.messageKeys.length = 0
      on_goal 1 => simp only [hm0]
      on_goal 2 => have hneM := ofNat64_ne_zero hm0 (by omega)
      all_goals (prog_branch; have hk := hMks o1 o2 1#64 0#64 (BitVec.zeroExtend 64 ck.index) x0p; simp only [hm0, hck, optCkCost, vecU8Cost, hck0, Nat.sub_zero, ↓reduceIte] at hk ⊢; refine Entails.trans ?_ hk; dsimp only [srcChainAll, srcVecBuf, Val.encodeLE, ptsToU64] at hpackCk ⊢; simp only [hm0, hck, hck0, Nat.sub_zero] at hpackCk ⊢; rw [← emp_sepConj (heap _ _)]; sep_rw [hpackCk, hckE]; sep_perm)
    · have hneCk0 := ofNat64_ne_zero hck0 (by omega); prog_branch
      have hcCk_ne : cCk ≠ 0 := by omega
      simp only [hcCk_ne, ↓reduceIte]
      let pa2 := physAvail - vecU8Cost outerPhys ch.senderRatchetKey - vecU8Cost outerPhys ch.senderRatchetKeyPrivate
      let sa2 := slotsAvail - vecU8Cost outerSlots ch.senderRatchetKey - vecU8Cost outerSlots ch.senderRatchetKeyPrivate
      prog_steps_block
      prog_ext_call! (chainCloneExt_shim (pl := pl) (heap := heap) (dstBlock := dstBlock) (srcBlock := srcBlock) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq)) => _
      prog_steps_block
      prog_ext_call! (chainCloneExt_alloc (pl := pl) (heap := heap) (dstBlock := dstBlock) (srcBlock := srcBlock) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq) pa2 sa2) => oCk
      · exact alloc_u8_pure_v5 outerPhys outerSlots (by omega) hckBnd
          (by dsimp only [pa2, chainCost, optCkCost, vecU8Cost] at hpa0 ⊢; simp only [hck, hck0, ↓reduceIte] at hpa0 ⊢; omega)
          (by dsimp only [sa2, chainCost, optCkCost, vecU8Cost] at hsa0 ⊢; simp only [hck, hck0, ↓reduceIte] at hsa0 ⊢; omega)
      change BitVec 64 at oCk; refine elim_pure_left_sep fun ⟨hockNe, _, _, hockBnd⟩ => ?_
      prog_steps_block; prog_branch; prog_steps_block
      prog_ext_call! (chainCloneExt_memcpy (pl := pl) (heap := heap) (dstBlock := dstBlock) (srcBlock := srcBlock) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq) ck.key) => r0
      · rw [ofNat64_toNat (by omega)] at hockBnd; exact memcpy_u8_pure hckBnd hockBnd (by omega)
      change BitVec 64 at r0; refine elim_pure_left_sep fun _ => ?_
      rw [ofNat64_toNat (by omega)] at hockBnd ⊢; prog_steps_block
      have hckNE : (ptsTo oCk .full ck.key ∗ dstBlock oCk ck.key.length) ⊢
          ClonedOptCkParts dstBlock (BitVec.ofNat 64 ck.key.length) oCk ((BitVec.zeroExtend 64 ck.index).truncate 32) (some ck) := by
        dsimp only [ClonedOptCkParts]; rw [ze64_trunc32, pure_eq_emp ⟨rfl, rfl⟩, emp_sepConj]
        exact clonedVecParts_nonempty hck0 (by omega) hockNe hockBnd
      by_cases hm0 : ch.messageKeys.length = 0
      · simp only [hm0]; prog_branch; prog_steps_block
        have hk := hMks o1 o2 oCk (BitVec.ofNat 64 ck.key.length) (BitVec.zeroExtend 64 ck.index) r0
        simp only [hm0, hck, optCkCost, vecU8Cost, hck0, ↓reduceIte] at hk ⊢
        refine Entails.trans ?_ hk
        dsimp only [srcChainAll, srcVecBuf, Val.encodeLE, ptsToU64, pa2, sa2] at hpackCk ⊢
        simp only [hm0, hck, Nat.sub_zero]; simp only [hcCk_ne, ↓reduceIte] at hpackCk
        sep_rw [hpackCk, hckNE]; sep_perm
      · have hneM := ofNat64_ne_zero hm0 (by omega); prog_branch
        have hk := hMks o1 o2 oCk (BitVec.ofNat 64 ck.key.length) (BitVec.zeroExtend 64 ck.index) r0
        simp only [hm0, hck, optCkCost, vecU8Cost, hck0, ↓reduceIte] at hk ⊢
        refine Entails.trans ?_ hk
        dsimp only [srcChainAll, srcVecBuf, Val.encodeLE, ptsToU64, pa2, sa2] at hpackCk ⊢
        rw [hck]; simp only [hcCk_ne, ↓reduceIte] at hpackCk
        sep_rw [hpackCk, hckNE]; sep_perm

private theorem chain_clone_srkPriv {c1 c2 c3 : Nat} {b1 b2 b3 : BitVec 64}
    (habBnd : (ab 0).toNat + 144 ≤ 2 ^ 64) (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (pad4 : List (BitVec 8)) (hpad4 : pad4.length = 4)
    (hchBnd : ProtoChainCloneBounded ch) (hpa0 : chainCost outerPhys innerPhys ch ≤ physAvail)
    (hsa0 : chainCost outerSlots innerSlots ch ≤ slotsAvail)
    (hle2 : ch.senderRatchetKeyPrivate.length ≤ c2) (hbnd2 : b2.toNat + c2 ≤ 2 ^ 64)
    (hle3 : ch.messageKeys.length ≤ c3)
    (hpackSrc : srcChainAll srcBlock srcPtr dq ch c1 b1 c2 b2 c3 b3 ⊢ ProtoChainOwn srcBlock srcPtr dq ch)
    (o1 initCk x0p : BitVec 64) :
    (ptsToUninit sretPtr 100 ∗ ptsTo (sretPtr + 100#64) .full pad4 ∗
     ptsToUninit (ab 0) 32 ∗ ptsToU64 (ab 0 + 32#64) .full initCk ∗ ptsToUninit (ab 0 + 40#64) 104 ∗
     ClonedVecParts dstBlock o1 ch.senderRatchetKey ∗
     srcChainAll srcBlock srcPtr dq ch c1 b1 c2 b2 c3 b3 ∗
     heap (physAvail - vecU8Cost outerPhys ch.senderRatchetKey)
          (slotsAvail - vecU8Cost outerSlots ch.senderRatchetKey)) ⊢
    (chainCloneCtx onExit pl heap dstBlock srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab).wpBlk
      (if ch.senderRatchetKeyPrivate.length = 0 then 10 else 3)
      (if ch.senderRatchetKeyPrivate.length = 0 then
        [.int .w64 x0p, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKey.length), .int .w64 srcPtr,
         .int .w64 o1, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length)]
       else
        [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKey.length), .int .w64 srcPtr,
         .int .w64 o1, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length)]) := by
  have hlt63 := max_malloc_req_lt_pow63; have ⟨_, hsrk2Max, _, _, _⟩ := hchBnd
  have hCk := @chain_clone_ck onExit pl heap dstBlock srcBlock outerPhys outerSlots innerPhys innerSlots
    sretPtr srcPtr dq ch physAvail slotsAvail ab c1 c2 c3 b1 b2 b3 habBnd hsret104 pad4 hpad4 hchBnd hpa0 hsa0 hle3 hpackSrc
  by_cases h20 : ch.senderRatchetKeyPrivate.length = 0
  · simp only [h20, ↓reduceIte]
    have hce : emp ⊢ ClonedVecParts dstBlock 1#64 ch.senderRatchetKeyPrivate :=
      (List.eq_nil_of_length_eq_zero h20) ▸ clonedVecParts_empty dstBlock
    dsimp only [srcChainAll]
    ipm enter as [hsret, hpad, hab0, hab32, hab40, hc1, [hsc12, hc3, hb3, hmkl, hmkbuf, hoptCk], hhp]
    ipm have [exists wCap, exists ckRest, [pure hckInfo, hwCap, hckRest]] consuming hoptCk by
      unpack_optCk_head srcBlock (srcPtr + 72#64) dq ch.chainKey
    rcases hckInfo with ⟨hckCase, hre⟩; ipm exit; prog_steps_block
    have hk := hCk o1 1#64 initCk x0p; simp only [vecU8Cost, h20, Nat.sub_zero, ↓reduceIte] at hk ⊢
    rcases hckCase with ⟨hisN, rfl⟩ | ⟨hisN, hne1, hneN⟩ <;> simp only [hisN, Bool.false_eq_true, ↓reduceIte] at hk
    all_goals (prog_branch; refine Entails.trans ?_ hk; dsimp only [srcChainAll]; rw [← emp_sepConj (heap _ _)]; sep_rw [hre, hce]; sep_perm)
  · simp only [h20, ↓reduceIte]; have hc2_ne : c2 ≠ 0 := by omega
    let pa1 := physAvail - vecU8Cost outerPhys ch.senderRatchetKey
    let sa1 := slotsAvail - vecU8Cost outerSlots ch.senderRatchetKey
    dsimp only [srcChainAll, srcChain12, srcVecBuf]; simp only [hc2_ne, ↓reduceIte]
    prog_steps_block
    prog_ext_call! (chainCloneExt_shim (pl := pl) (heap := heap) (dstBlock := dstBlock) (srcBlock := srcBlock) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq)) => _
    prog_steps_block
    prog_ext_call! (chainCloneExt_alloc (pl := pl) (heap := heap) (dstBlock := dstBlock) (srcBlock := srcBlock) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq) pa1 sa1) => o2
    · exact alloc_u8_pure_v5 outerPhys outerSlots (by omega) hsrk2Max
        (by dsimp only [pa1, chainCost, vecU8Cost] at hpa0 ⊢; simp only [h20, ↓reduceIte] at hpa0 ⊢; omega)
        (by dsimp only [sa1, chainCost, vecU8Cost] at hsa0 ⊢; simp only [h20, ↓reduceIte] at hsa0 ⊢; omega)
    change BitVec 64 at o2; refine elim_pure_left_sep fun ⟨ho2Ne, _, _, ho2Bnd⟩ => ?_
    prog_steps_block; prog_branch; prog_steps_block
    prog_ext_call! (chainCloneExt_memcpy (pl := pl) (heap := heap) (dstBlock := dstBlock) (srcBlock := srcBlock) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq) ch.senderRatchetKeyPrivate) => r0
    · rw [ofNat64_toNat (by omega)] at ho2Bnd; exact memcpy_u8_pure hsrk2Max ho2Bnd (by omega)
    change BitVec 64 at r0; refine elim_pure_left_sep fun _ => ?_
    rw [ofNat64_toNat (by omega)] at ho2Bnd ⊢
    have hcp := clonedVecParts_nonempty (block := dstBlock) (outBuf := o2) h20 (by omega) ho2Ne ho2Bnd
    ipm enter as [hmc, hbh, hsh, hsret, hpad, hab0, hab32, hab40, hc1, [hsc12, hc3, hb3, hmkl, hmkbuf, hoptCk]]
    ipm have [exists wCap, exists ckRest, [pure hckInfo, hwCap, hckRest]] consuming hoptCk by
      unpack_optCk_head srcBlock (srcPtr + 72#64) dq ch.chainKey
    rcases hckInfo with ⟨hckCase, hre⟩; ipm exit; prog_steps_block
    have hk := hCk o1 o2 initCk r0; simp only [vecU8Cost, h20, ↓reduceIte] at hk ⊢
    rcases hckCase with ⟨hisN, rfl⟩ | ⟨hisN, hne1, hneN⟩ <;> simp only [hisN, Bool.false_eq_true, ↓reduceIte] at hk
    all_goals (prog_branch; refine Entails.trans ?_ hk; dsimp only [srcChainAll, srcChain12, srcVecBuf, pa1, sa1]; simp only [hc2_ne, ↓reduceIte]; sep_rw [hre, hcp]; sep_perm)

end ChainCloneV5

theorem bug20_chain_clone_unified_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (allocStackNeed : Nat) (outerPhys outerSlots innerPhys innerSlots : Nat → Nat)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (physAvail slotsAvail : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded bug20ChainCloneAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug20ChainCloneAtom.id off = none)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap dstBlock MAX_MALLOC_REQ outerPhys outerSlots
        pa sa allocStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hmemcpy : ∀ bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs))
    (hmkClone : ∀ sretP srcP mk pa sa,
      AbiCallOk onExit (pl.atomAddr bug20MkCloneRefId) ctx
        (bug20MkCloneCostSpec heap dstBlock srcBlock innerPhys innerSlots
          sretP srcP dq mk pa sa allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr bug20ChainCloneAtom.id) ctx
      (protoChainCloneCostSpec heap dstBlock srcBlock
        (chainCost outerPhys innerPhys) (chainCost outerSlots innerSlots)
        sretPtr srcPtr dq ch physAvail slotsAvail allocStackNeed 352) := by
  have hven : ctx ⊢ AtomVeneersLoaded bug20ChainCloneAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers hnoVen)
  let stackOf := chainCloneStackOf allocStackNeed
  let ext := chainCloneExt pl heap dstBlock srcBlock outerPhys outerSlots innerPhys innerSlots dq
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun p : BitVec 64 × BitVec 64 × ProtoMessageKeyData × Nat × Nat =>
        bug20MkCloneCostSpec heap dstBlock srcBlock innerPhys innerSlots p.1 p.2.1 dq p.2.2.1 p.2.2.2.1 p.2.2.2.2 allocStackNeed)
      (arm64ExtSound_withCallFam_abiCallOk_gpr (abiSpec := fun bs : List (BitVec 8) => memcpyUninitSpec dq bs)
        (arm64ExtSound_withCallFam_abiCallOk_gpr
          (abiSpec := fun p : Nat × Nat => unifiedRdlAllocSpec heap dstBlock MAX_MALLOC_REQ outerPhys outerSlots p.1 p.2 allocStackNeed)
          (arm64ExtSound_withCall_abiCallOk_gpr (abiSpec := rustNoAllocShimSpec)
            (arm64ExtSound_empty _ _ _) rfl (Nat.zero_le _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim)
          rfl (fun _ => Nat.le_refl _) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (fun p => halloc p.1 p.2))
        rfl (fun _ => Nat.zero_le _) (fun _ _ => Entails.rfl)
        (fun _ _ _ => by simp only [memcpyUninitSpec, memcpyV5Post, aapcs64GprVals]; sep_perm)
        hmemcpy)
      rfl (fun _ => Nat.le_refl _) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun p => hmkClone p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  have hLinked : Arm64ProgLinked onExit ctx chainCloneProg ext stackOf .sysv :=
    (arm64ProgLinked_empty hExt).add (by rfl) fun envCtx _ _ _ hEnvCalls =>
      bug20ChainClone_lowerSoundWith onExit pl ctx envCtx (112 + allocStackNeed) (fun d => stackOf d.sym) hcode hven
        (by intro d hd; simp only [bug20ChainClone_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp [stackOf, chainCloneStackOf])
        (by intro d calleeCc sig sp hd hLk hSig hCall
            simp only [bug20ChainClone_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl <;> refine ⟨rfl, ?_⟩ <;>
              simpa [LinkPlacement.resolveTarget, ext, chainCloneExt, Arm64EnvCtx.empty,
                chainCloneSymAddr, rustNoAllocShimSym, rustAllocSym, bug20MkCloneRefId,
                MutantAtoms.bug20MkCloneAtomId] using hEnvCalls _ _ calleeCc sig sp hLk hSig hCall)
  let preFn : List (BitVec 64) → SepProp
    | [x0, x1] =>
      ⌜x0 = sretPtr ∧ x1 = srcPtr ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧ ProtoChainCloneBounded ch ∧
        chainCost outerPhys innerPhys ch ≤ physAvail ∧ chainCost outerSlots innerSlots ch ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 104 ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ =>
    ProtoChainOwn dstBlock sretPtr .full ch ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗
    heap (physAvail - chainCost outerPhys innerPhys ch) (slotsAvail - chainCost outerSlots innerSlots ch)
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 5) (ccId := 0) (nArgs := 2) (nRets := 1)
    hLinked (by rfl) (by simp only [protoChainCloneCostSpec, stackOf, chainCloneStackOf]; omega) preFn postFn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hxs
  match xs with
  | [x0Val, x1Val] =>
    dsimp only [preFn, List.map]; prog_inline; intro ab _; dsimp only [postFn]
    change _ ⊢ (chainCloneCtx onExit pl heap dstBlock srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab).wpFn
      [.int .w64 x0Val, .int .w64 x1Val]
    have hlt63 := max_malloc_req_lt_pow63
    rw [show bug20ChainClone_l2.allocas = [{ size := 144, align := 16 }] by rfl, midAllocaRes_singleton]
    refine Entails.trans (AtomSep.sepConj_mono (AtomSep.sepConj_elim_right ctx _) Entails.rfl) ?_
    ipm enter as [[pure hpreP, hsret, hsrc, hhp], [pure habBnd, habU, _]]
    rcases hpreP with ⟨hx0, hx1, hsret104, hchBnd, hpa0, hsa0⟩; rw [hx0, hx1]
    have ⟨hsrk1Max, hsrk2Max, _, _, _⟩ := hchBnd
    ipm ctx unfold [ProtoChainOwn, RustVecU8Own, VecProtoMessageKeyOwn]
    ipm have [pure hsrc104,
      exists c1, exists b1, [pure h1P, hv1],
      exists c2, exists b2, [pure h2P, hv2],
      exists c3, exists b3, [pure h3P, hv3], hoptCk] from hyp hsrc
    ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    have hpackSrc : srcChainAll srcBlock srcPtr dq ch c1 b1 c2 b2 c3 b3 ⊢ ProtoChainOwn srcBlock srcPtr dq ch :=
      pack_srcChainAll hsrc104 h1P h2P h3P
    have hadd (a b : BitVec 64) : srcPtr + a + b = srcPtr + (a + b) := BitVec.add_assoc _ _ _
    rw [hadd 24#64 8#64, hadd 24#64 16#64, hadd 48#64 8#64, hadd 48#64 16#64]; simp only [BitVec.reduceAdd]
    prog_alloca_split sretPtr into [100, 4]
    prog_alloca_split (ab 0) into [32, 8, 104]
    prog_enter; prog_pure_n 2
    prog_materialize (sretPtr + 100#64); intro pad4 hpad4
    prog_materialize (ab 0 + 32#64); intro ckInit8 hckInit8
    rw [ptsTo8_to_ptsToU64 (ab 0 + 32#64) ckInit8 hckInit8]
    let initCk := word64OfBytesLE ckInit8 0
    have hSrk2 := @chain_clone_srkPriv onExit pl heap dstBlock srcBlock outerPhys outerSlots innerPhys innerSlots
      sretPtr srcPtr dq ch physAvail slotsAvail ab c1 c2 c3 b1 b2 b3 habBnd hsret104 pad4 hpad4 hchBnd hpa0 hsa0
      h2P.2.1 h2P.2.2.2.2 h3P.2.1 hpackSrc
    prog_steps_block
    by_cases h10 : ch.senderRatchetKey.length = 0
    · simp only [h10]; prog_branch; prog_steps_block
      have hce : emp ⊢ ClonedVecParts dstBlock 1#64 ch.senderRatchetKey :=
        (List.eq_nil_of_length_eq_zero h10) ▸ clonedVecParts_empty dstBlock
      by_cases h20 : ch.senderRatchetKeyPrivate.length = 0
      on_goal 1 => simp only [h20]
      on_goal 2 => have hne2 := ofNat64_ne_zero h20 (by omega)
      all_goals (prog_branch; have hk := hSrk2 1#64 initCk sretPtr; simp only [h10, h20, vecU8Cost, Nat.sub_zero, ↓reduceIte] at hk ⊢; refine Entails.trans ?_ hk; dsimp only [srcChainAll, srcChain12, srcVecBuf]; simp only [h10, h20, Nat.sub_zero]; rw [← emp_sepConj (heap physAvail slotsAvail)]; sep_rw [hce]; sep_perm)
    · have hne1 := ofNat64_ne_zero h10 (by omega); prog_branch
      have hc1_ne : c1 ≠ 0 := by have := h1P.2.1; omega
      simp only [hc1_ne, ↓reduceIte]
      prog_steps_block
      prog_ext_call! (chainCloneExt_shim (pl := pl) (heap := heap) (dstBlock := dstBlock) (srcBlock := srcBlock) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq)) => _
      prog_steps_block
      prog_ext_call! (chainCloneExt_alloc (pl := pl) (heap := heap) (dstBlock := dstBlock) (srcBlock := srcBlock) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq) physAvail slotsAvail) => o1
      · exact alloc_u8_pure_v5 outerPhys outerSlots (by omega) hsrk1Max
          (by dsimp only [chainCost, vecU8Cost] at hpa0; simp only [h10, ↓reduceIte] at hpa0; omega)
          (by dsimp only [chainCost, vecU8Cost] at hsa0; simp only [h10, ↓reduceIte] at hsa0; omega)
      change BitVec 64 at o1; refine elim_pure_left_sep fun ⟨ho1Ne, _, _, ho1Bnd⟩ => ?_
      prog_steps_block; prog_branch; prog_steps_block
      prog_ext_call! (chainCloneExt_memcpy (pl := pl) (heap := heap) (dstBlock := dstBlock) (srcBlock := srcBlock) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq) ch.senderRatchetKey) => r0
      · rw [ofNat64_toNat (by omega)] at ho1Bnd; exact memcpy_u8_pure hsrk1Max ho1Bnd (by have := h1P.2.2.2.2; omega)
      change BitVec 64 at r0; refine elim_pure_left_sep fun _ => ?_
      rw [ofNat64_toNat (by omega)] at ho1Bnd ⊢; prog_steps_block
      have hcp := clonedVecParts_nonempty (block := dstBlock) (outBuf := o1) h10 (by omega) ho1Ne ho1Bnd
      by_cases h20 : ch.senderRatchetKeyPrivate.length = 0
      on_goal 1 => simp only [h20]
      on_goal 2 => have hne2 := ofNat64_ne_zero h20 (by omega)
      all_goals (prog_branch; have hk := hSrk2 o1 initCk r0; simp only [h10, h20, vecU8Cost, ↓reduceIte] at hk ⊢; refine Entails.trans ?_ hk; dsimp only [srcChainAll, srcChain12, srcVecBuf]; simp only [hc1_ne, h20, Nat.sub_zero, ↓reduceIte]; sep_rw [hcp]; sep_perm)
  | [] | [_] | _ :: _ :: _ :: _ => simp at hxs

theorem bug20_chain_clone_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (physAvail slotsAvail : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded bug20ChainCloneAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug20ChainCloneAtom.id off = none)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hmemcpy : ∀ bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs))
    (hmkClone : ∀ sretP srcP mk pa sa,
      AbiCallOk onExit (pl.atomAddr bug20MkCloneRefId) ctx
        (bug20MkCloneSpec m.Heap m.Block srcBlock sretP srcP dq mk pa sa
          m.mallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr bug20ChainCloneAtom.id) ctx
      (bug20ChainCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq ch
        physAvail slotsAvail m.mallocStackNeed) := by
  have h := bug20_chain_clone_unified_ok m.Heap m.Block srcBlock
    m.mallocStackNeed mallocPhysCost mallocSlotsCost mallocPhysCost
    mallocSlotsCost sretPtr srcPtr dq ch physAvail slotsAvail hcode hnoVen
    halloc hshim hmemcpy hmkClone
  have heq : protoChainCloneCostSpec m.Heap m.Block srcBlock
      (chainCost mallocPhysCost mallocPhysCost) (chainCost mallocSlotsCost mallocSlotsCost)
      sretPtr srcPtr dq ch physAvail slotsAvail m.mallocStackNeed 352 =
      bug20ChainCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq ch
        physAvail slotsAvail m.mallocStackNeed := by
    dsimp only [protoChainCloneCostSpec, bug20ChainCloneSpec]
    rw [b20_chainCost_std_phys, b20_chainCost_std_slots]
  exact heq ▸ h

end BugInjection.Proofs.Computational.Tier1a.Bug20Clone
