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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5RatchetChainCloneDecomp
import LibsignalBinary.Proofs.Common.FastSep

/-!
# Amortized `Chain::clone` Proof (`SmallClonePool2`)

Proves `amortized_chain_clone_raw_ok` (plus `_rd_ok` and `_gen_ok` wrappers) via ProofLib V5
using `GeneratedLean.VDec.CliV5RatchetChainCloneDecomp`.
-/

namespace LibsignalBinary.Proofs.Cli.SmallClonePool2

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent
  Entails sepConj emp sepExists ptsTo ptsToU32 ptsToU64 ptsToUninit Reaches)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustAllocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx CliRatchetDecryptLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own
  ProtoChainKeyData ProtoMessageKeyData ProtoChainData
  ProtoMessageKeyOwn ProtoMessageKeySliceOwn VecProtoMessageKeyOwn OptProtoChainKeyOwn ProtoChainOwn)
open LibsignalBinary.Proofs.Cli.RatchetDefs (chainCloneAtom ctx_chain_clone_code rd_ctx_chain_clone_code
  vecU8ClonePhysCost vecU8CloneSlotsCost optChainKeyClonePhysCost optChainKeyCloneSlotsCost
  amortizedVecClonePhys amortizedVecCloneSlots amortizedMkClonePhys amortizedMkCloneSlots
  amortizedMkSliceClonePhys amortizedMkSliceCloneSlots amortizedVecMkClonePhys amortizedVecMkCloneSlots
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots
  ProtoMessageKeyCloneBounded ProtoChainCloneBounded)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (ClonedVecParts clonedVecParts_empty
  clonedVecParts_nonempty pack_clonedVecParts pack_rustVecU8Src ClonedOptCkParts pack_clonedOptCkParts
  ClonedVecMkParts pack_clonedVecMkParts memcpy_in_rd memcpy_in_hrm
  max_malloc_req_lt_pow63 ofNat64_toNat ofNat64_eq_zero_iff ofNat64_add_one_ne_zero ze64_trunc32
  ite_true_of ite_false_of)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (amortizedReqPhys amortizedReqSlots
  amortizedVecClonePhys_eq_req amortizedVecCloneSlots_eq_req
  rdlAllocAmortizedSpec rdl_alloc_std_of_amortized)
open ProofLib.Core.V5
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open ProofLib.Arm64.V5
open GeneratedLean.VDec.CliV5RatchetChainCloneDecomp (cliRatchetChainClone_l2 cliRatchetChainClone_hints
  cliRatchetChainClone_cc cliRatchetChainClone_ccTable cliRatchetChainClone_lowerSoundWith)

public section

@[expose] def amortizedChainCloneSpec (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec :=
  { stackNeed := 208 + allocStackNeed
    pre := fun rb =>
      ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
        ProtoChainCloneBounded ch ∧ amortizedProtoChainClonePhys ch ≤ physAvail ∧
        amortizedProtoChainCloneSlots ch ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 104 ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap physAvail slotsAvail
    post := fun _ _ =>
      ProtoChainOwn dstBlock sretPtr .full ch ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗
      heap (physAvail - amortizedProtoChainClonePhys ch) (slotsAvail - amortizedProtoChainCloneSlots ch) }

end

/-! ### Private V5 helpers: `bupd`, memory splitting, and callee environment -/

private theorem bupd_u64_to_uninit (p v : BitVec 64) :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 :=
  AtomSep.IPM.ptsToU64_to_uninit p v

private theorem bupd_u32_to_uninit (p : BitVec 64) (v : BitVec 32) :
    ptsToU32 p .full v ⊢ |==> ptsToUninit p 4 :=
  AtomSep.IPM.ptsToU32_to_uninit p v

private theorem bupd_uninit_pair64 (p v0 v1 : BitVec 64) :
    (ptsToU64 p .full v0 ∗ ptsToU64 (p + 8#64) .full v1) ⊢ |==> ptsToUninit p 16 := by
  have h1 : (ptsToU64 p .full v0 ∗ ptsToU64 (p + 8#64) .full v1) ⊢
      (|==> ptsToUninit p 8) ∗ (|==> ptsToUninit (p + 8#64) 8) :=
    AtomSep.sepConj_mono (bupd_u64_to_uninit p v0) (bupd_u64_to_uninit (p + 8#64) v1)
  refine AtomSep.Entails.trans h1 (AtomSep.Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono ?_))
  exact AtomSep.Entails.of_eq (AtomSep.ptsToUninit_split p 8 8 (by omega)).symm

private theorem bupd_uninit_merge {p : BitVec 64} {m n : Nat} (hmn : m + n ≤ 2 ^ 64)
    {P Q : SepProp} (hP : P ⊢ |==> ptsToUninit p m) (hQ : Q ⊢ |==> ptsToUninit (p + BitVec.ofNat 64 m) n) :
    (P ∗ Q) ⊢ |==> ptsToUninit p (m + n) := by
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono hP hQ)
    (AtomSep.Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono ?_))
  exact AtomSep.Entails.of_eq (AtomSep.ptsToUninit_split p m n hmn).symm

private theorem bupd_uninit_ab88 (base : BitVec 64) (v88 v104 : BitVec 64) (v100 : BitVec 32) :
    (ptsToU64 (base + 88#64) .full v88 ∗ ptsToUninit (base + 96#64) 4 ∗
      ptsToU32 (base + 100#64) .full v100 ∗ ptsToU64 (base + 104#64) .full v104) ⊢
      |==> ptsToUninit (base + 88#64) 24 := by
  have h1 : (ptsToU64 (base + 88#64) .full v88 ∗ ptsToUninit (base + 96#64) 4) ⊢
      |==> ptsToUninit (base + 88#64) 12 := by
    have ha : (base + 88#64) + BitVec.ofNat 64 8 = base + 96#64 := by bv_omega
    rw [← ha]; exact bupd_uninit_merge (by omega) (bupd_u64_to_uninit _ _) (AtomSep.bupd_intro _)
  have h2 : (ptsToU32 (base + 100#64) .full v100 ∗ ptsToU64 (base + 104#64) .full v104) ⊢
      |==> ptsToUninit (base + 100#64) 12 := by
    have ha : (base + 100#64) + BitVec.ofNat 64 4 = base + 104#64 := by bv_omega
    rw [← ha]; exact bupd_uninit_merge (by omega) (bupd_u32_to_uninit _ _) (bupd_u64_to_uninit _ _)
  have ha12 : (base + 88#64) + BitVec.ofNat 64 12 = base + 100#64 := by bv_omega
  have h2' : (ptsToU32 (base + 100#64) .full v100 ∗ ptsToU64 (base + 104#64) .full v104) ⊢
      |==> ptsToUninit ((base + 88#64) + BitVec.ofNat 64 12) 12 := by
    rw [ha12]; exact h2
  have hcomb := bupd_uninit_merge (p := base + 88#64) (m := 12) (n := 12) (by omega) h1 h2'
  refine AtomSep.Entails.trans ?_ hcomb
  ipm intro ⟨h88, h96, h100, h104⟩
  ipm frame!

private theorem bupd_uninit_ab0_64 (base : BitVec 64) (v0 v16 v24 v32 v40 v48 v56 : BitVec 64) (v12 : BitVec 32) :
    (ptsToU64 base .full v0 ∗ ptsToUninit (base + 8#64) 4 ∗ ptsToU32 (base + 12#64) .full v12 ∗
      ptsToU64 (base + 16#64) .full v16 ∗ ptsToU64 (base + 24#64) .full v24 ∗
      ptsToU64 (base + 32#64) .full v32 ∗ ptsToU64 (base + 40#64) .full v40 ∗
      ptsToU64 (base + 48#64) .full v48 ∗ ptsToU64 (base + 56#64) .full v56) ⊢
      |==> ptsToUninit base 64 := by
  have h0_12 : (ptsToU64 base .full v0 ∗ ptsToUninit (base + 8#64) 4) ⊢ |==> ptsToUninit base 12 :=
    bupd_uninit_merge (by omega) (bupd_u64_to_uninit _ _) (AtomSep.bupd_intro _)
  have h0_16 : ((ptsToU64 base .full v0 ∗ ptsToUninit (base + 8#64) 4) ∗ ptsToU32 (base + 12#64) .full v12) ⊢
      |==> ptsToUninit base 16 :=
    bupd_uninit_merge (by omega) h0_12 (bupd_u32_to_uninit _ _)
  have h16_32 : (ptsToU64 (base + 16#64) .full v16 ∗ ptsToU64 (base + 24#64) .full v24) ⊢
      |==> ptsToUninit (base + 16#64) 16 := by
    have ha : (base + 16#64) + 8#64 = base + 24#64 := by bv_omega
    rw [← ha]; exact bupd_uninit_pair64 _ _ _
  have h32_48 : (ptsToU64 (base + 32#64) .full v32 ∗ ptsToU64 (base + 40#64) .full v40) ⊢
      |==> ptsToUninit (base + 32#64) 16 := by
    have ha : (base + 32#64) + 8#64 = base + 40#64 := by bv_omega
    rw [← ha]; exact bupd_uninit_pair64 _ _ _
  have h48_64 : (ptsToU64 (base + 48#64) .full v48 ∗ ptsToU64 (base + 56#64) .full v56) ⊢
      |==> ptsToUninit (base + 48#64) 16 := by
    have ha : (base + 48#64) + 8#64 = base + 56#64 := by bv_omega
    rw [← ha]; exact bupd_uninit_pair64 _ _ _
  have h0_32 := bupd_uninit_merge (m := 16) (n := 16) (by omega) h0_16 h16_32
  have h32_64 : ((ptsToU64 (base + 32#64) .full v32 ∗ ptsToU64 (base + 40#64) .full v40) ∗
      (ptsToU64 (base + 48#64) .full v48 ∗ ptsToU64 (base + 56#64) .full v56)) ⊢
      |==> ptsToUninit (base + 32#64) 32 := by
    have ha : (base + 32#64) + BitVec.ofNat 64 16 = base + 48#64 := by bv_omega
    exact bupd_uninit_merge (p := base + 32#64) (m := 16) (n := 16) (by omega) h32_48 (by rw [ha]; exact h48_64)
  have h0_64 : (((ptsToU64 base .full v0 ∗ ptsToUninit (base + 8#64) 4) ∗ ptsToU32 (base + 12#64) .full v12) ∗
      (ptsToU64 (base + 16#64) .full v16 ∗ ptsToU64 (base + 24#64) .full v24)) ∗
      ((ptsToU64 (base + 32#64) .full v32 ∗ ptsToU64 (base + 40#64) .full v40) ∗
      (ptsToU64 (base + 48#64) .full v48 ∗ ptsToU64 (base + 56#64) .full v56)) ⊢
      |==> ptsToUninit base 64 :=
    bupd_uninit_merge (p := base) (m := 32) (n := 32) (by omega) h0_32 h32_64
  refine AtomSep.Entails.trans ?_ h0_64
  ipm intro ⟨h0, h8, h12, h16, h24, h32, h40, h48, h56⟩
  ipm frame!

private theorem bupd_uninit_ab72_40 (base v72 v80 : BitVec 64) :
    (ptsToU64 (base + 72#64) .full v72 ∗ ptsToU64 (base + 80#64) .full v80 ∗
      ptsToUninit (base + 88#64) 24) ⊢ |==> ptsToUninit (base + 72#64) 40 := by
  have h72_88 : (ptsToU64 (base + 72#64) .full v72 ∗ ptsToU64 (base + 80#64) .full v80) ⊢
      |==> ptsToUninit (base + 72#64) 16 := by
    have ha : (base + 72#64) + 8#64 = base + 80#64 := by bv_omega
    rw [← ha]; exact bupd_uninit_pair64 _ _ _
  have ha : (base + 72#64) + BitVec.ofNat 64 16 = base + 88#64 := by bv_omega
  have h := bupd_uninit_merge (p := base + 72#64) (m := 16) (n := 24) (by omega) h72_88
    (by rw [ha]; exact AtomSep.bupd_intro _)
  refine AtomSep.Entails.trans ?_ h
  ipm intro ⟨h72, h80, h88⟩
  ipm frame!

private theorem bupd_uninit_ab_all (base v64 : BitVec 64) :
    (ptsToUninit base 64 ∗ ptsToU64 (base + 64#64) .full v64 ∗ ptsToUninit (base + 72#64) 40) ⊢
      |==> ptsToUninit base 112 := by
  have h64_112 : (ptsToU64 (base + 64#64) .full v64 ∗ ptsToUninit (base + 72#64) 40) ⊢
      |==> ptsToUninit (base + 64#64) 48 := by
    have ha : (base + 64#64) + BitVec.ofNat 64 8 = base + 72#64 := by bv_omega
    rw [← ha]; exact bupd_uninit_merge (by omega) (bupd_u64_to_uninit _ _) (AtomSep.bupd_intro _)
  exact bupd_uninit_merge (p := base) (m := 64) (n := 48) (by omega) (AtomSep.bupd_intro _) h64_112

private theorem protoMessageKeySliceOwn_cons (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (dq : Dfrac) (mk : ProtoMessageKeyData) (mks : List ProtoMessageKeyData) :
    ProtoMessageKeySliceOwn block p dq (mk :: mks) =
      (ProtoMessageKeyOwn block p dq mk ∗ ProtoMessageKeySliceOwn block (p + 104#64) dq mks) := rfl

private theorem protoMessageKeySliceOwn_nil (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (dq : Dfrac) :
    ProtoMessageKeySliceOwn block p dq [] = emp := rfl

private theorem pack_protoMessageKeyOwn {block : BitVec 64 → Nat → SepProp}
    {p o1 o2 o3 o4 : BitVec 64} {mk : ProtoMessageKeyData} {pad : List (BitVec 8)}
    (hp : p.toNat + 104 ≤ 2 ^ 64) (hpad : pad.length = 4) :
    (ptsToU64 p .full (BitVec.ofNat 64 mk.cipherKey.length) ∗
      ptsToU64 (p + 8#64) .full o1 ∗
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 mk.cipherKey.length) ∗
      ClonedVecParts block o1 mk.cipherKey ∗
      ptsToU64 (p + 24#64) .full (BitVec.ofNat 64 mk.macKey.length) ∗
      ptsToU64 (p + 32#64) .full o2 ∗
      ptsToU64 (p + 40#64) .full (BitVec.ofNat 64 mk.macKey.length) ∗
      ClonedVecParts block o2 mk.macKey ∗
      ptsToU64 (p + 48#64) .full (BitVec.ofNat 64 mk.iv.length) ∗
      ptsToU64 (p + 56#64) .full o3 ∗
      ptsToU64 (p + 64#64) .full (BitVec.ofNat 64 mk.iv.length) ∗
      ClonedVecParts block o3 mk.iv ∗
      ptsToU64 (p + 72#64) .full (BitVec.ofNat 64 mk.seed.length) ∗
      ptsToU64 (p + 80#64) .full o4 ∗
      ptsToU64 (p + 88#64) .full (BitVec.ofNat 64 mk.seed.length) ∗
      ClonedVecParts block o4 mk.seed ∗
      ptsToU32 (p + 96#64) .full mk.index ∗ ptsTo (p + 100#64) .full pad) ⊢
      ProtoMessageKeyOwn block p .full mk := by
  have hb0 : p.toNat + 24 ≤ 2 ^ 64 := by omega
  have hb1 : (p + 24#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hb2 : (p + 48#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hb3 : (p + 72#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have h1a : (p + 24#64) + 8#64 = p + 32#64 := by bv_omega
  have h1b : (p + 24#64) + 16#64 = p + 40#64 := by bv_omega
  have h2a : (p + 48#64) + 8#64 = p + 56#64 := by bv_omega
  have h2b : (p + 48#64) + 16#64 = p + 64#64 := by bv_omega
  have h3a : (p + 72#64) + 8#64 = p + 80#64 := by bv_omega
  have h3b : (p + 72#64) + 16#64 = p + 88#64 := by bv_omega
  dsimp only [ProtoMessageKeyOwn]
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ pad)
  ipm intro ⟨a0, a8, a16, hc1, a24, a32, a40, hc2, a48, a56, a64, hc3, a72, a80, a88, hc4, a96, a100⟩
  ipm goal split left []
  · ipm goal pure; exact ⟨hp, hpad⟩
  ipm goal split left [a0, a8, a16, hc1]
  · ipm goal apply by (pack_clonedVecParts (outBuf := o1) hb0); ipm frame!
  ipm goal split left [a24, a32, a40, hc2]
  · ipm goal apply by (pack_clonedVecParts (outBuf := o2) hb1); rw [h1a, h1b]; ipm frame!
  ipm goal split left [a48, a56, a64, hc3]
  · ipm goal apply by (pack_clonedVecParts (outBuf := o3) hb2); rw [h2a, h2b]; ipm frame!
  ipm goal split left [a72, a80, a88, hc4]
  · ipm goal apply by (pack_clonedVecParts (outBuf := o4) hb3); rw [h3a, h3b]; ipm frame!
  ipm frame!

private theorem pack_protoChainOwn {block : BitVec 64 → Nat → SepProp}
    {p o1 o2 outMks wCkCap wCkBuf : BitVec 64} {wCkIdx : BitVec 32} {ch : ProtoChainData} {pad : List (BitVec 8)}
    (hp : p.toNat + 104 ≤ 2 ^ 64) (hpad : pad.length = 4) :
    (ptsToU64 p .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
      ptsToU64 (p + 8#64) .full o1 ∗
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
      ClonedVecParts block o1 ch.senderRatchetKey ∗
      ptsToU64 (p + 24#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
      ptsToU64 (p + 32#64) .full o2 ∗
      ptsToU64 (p + 40#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
      ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗
      ptsToU64 (p + 48#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
      ptsToU64 (p + 56#64) .full outMks ∗
      ptsToU64 (p + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
      ClonedVecMkParts block outMks ch.messageKeys ∗
      ptsToU64 (p + 72#64) .full wCkCap ∗
      ptsToU64 (p + 80#64) .full wCkBuf ∗
      ptsToU64 (p + 88#64) .full wCkCap ∗
      ptsToU32 (p + 96#64) .full wCkIdx ∗
      ptsTo (p + 100#64) .full pad ∗
      ClonedOptCkParts block wCkCap wCkBuf wCkIdx ch.chainKey) ⊢
      ProtoChainOwn block p .full ch := by
  have hb0 : p.toNat + 24 ≤ 2 ^ 64 := by omega
  have hb1 : (p + 24#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hb2 : (p + 48#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hb3 : (p + 72#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have h1a : (p + 24#64) + 8#64 = p + 32#64 := by bv_omega
  have h1b : (p + 24#64) + 16#64 = p + 40#64 := by bv_omega
  have h2a : (p + 48#64) + 8#64 = p + 56#64 := by bv_omega
  have h2b : (p + 48#64) + 16#64 = p + 64#64 := by bv_omega
  have h3a : (p + 72#64) + 8#64 = p + 80#64 := by bv_omega
  have h3b : (p + 72#64) + 16#64 = p + 88#64 := by bv_omega
  have h3c : (p + 72#64) + 24#64 = p + 96#64 := by bv_omega
  have h3d : (p + 72#64) + 28#64 = p + 100#64 := by bv_omega
  dsimp only [ProtoChainOwn]
  ipm intro ⟨a0, a8, a16, hc1, a24, a32, a40, hc2, a48, a56, a64, hc3, a72, a80, a88, a96, a100, hc4⟩
  ipm goal split left []
  · ipm goal pure; exact hp
  ipm goal split left [a0, a8, a16, hc1]
  · ipm goal apply by (pack_clonedVecParts (outBuf := o1) hb0); ipm frame!
  ipm goal split left [a24, a32, a40, hc2]
  · ipm goal apply by (pack_clonedVecParts (outBuf := o2) hb1); rw [h1a, h1b]; ipm frame!
  ipm goal split left [a48, a56, a64, hc3]
  · ipm goal apply by (pack_clonedVecMkParts (outBuf := outMks) hb2); rw [h2a, h2b]; ipm frame!
  ipm goal apply by (pack_clonedOptCkParts (wCap := wCkCap) (wBuf := wCkBuf) (wIdx := wCkIdx) hb3 hpad)
  rw [h3a, h3b, h3c, h3d]
  ipm frame!

/-! ### External callee environment for `cliRatchetChainClone` -/

private def ccSymMain : SymId := 4

private def chainCloneSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rustNoAllocShimSym
  | 1 => pl.symAddr rustAllocSym
  | 2 => pl.symAddr "memcpy"
  | 3 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 4 => pl.atomAddr chainCloneAtom.id
  | _ => 0#64

private def chainCloneStackOf (allocStackNeed : Nat) : SymId → Nat
  | 1 => allocStackNeed
  | 4 => 208 + allocStackNeed
  | _ => 0

private def shimV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 1 0 0 (fun _ => emp) (fun _ _ => emp)

private def handleErrV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 4 2 1 (fun _ => ⌜False⌝) (fun _ _ => emp)

private def allocStdPre (heap : Nat → Nat → SepProp) (p : Nat × Nat) : List (BitVec 64) → SepProp
  | [reqW, alignW] =>
    let req := reqW.toNat
    let align := alignW.toNat
    ⌜1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
      mallocPhysCost req ≤ p.1 ∧ mallocSlotsCost req ≤ p.2⌝ ∗ heap p.1 p.2
  | _ => ⌜False⌝

private def allocStdPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (p : Nat × Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [reqW, _], [ptr] =>
    let req := reqW.toNat
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr req ∗ block ptr req ∗
      heap (p.1 - mallocPhysCost req) (p.2 - mallocSlotsCost req)
  | _, _ => ⌜False⌝

private def allocStdV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (p : Nat × Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 2 1 (allocStdPre heap p) (allocStdPost heap block p)

private def allocAmPre (heap : Nat → Nat → SepProp) (p : Nat × Nat) : List (BitVec 64) → SepProp
  | [reqW, alignW] =>
    let req := reqW.toNat
    let align := alignW.toNat
    ⌜1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
      amortizedReqPhys req ≤ p.1 ∧ amortizedReqSlots req ≤ p.2⌝ ∗ heap p.1 p.2
  | _ => ⌜False⌝

private def allocAmPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (p : Nat × Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [reqW, _], [ptr] =>
    let req := reqW.toNat
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr req ∗ block ptr req ∗
      heap (p.1 - amortizedReqPhys req) (p.2 - amortizedReqSlots req)
  | _, _ => ⌜False⌝

private def allocAmV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (p : Nat × Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 2 1 (allocAmPre heap p) (allocAmPost heap block p)

@[local irreducible] private def MemcpyGuard (n : Nat) (dst src w : BitVec 64) : Prop :=
  n = w.toNat ∧ dst.toNat + w.toNat ≤ 2 ^ 64 ∧ src.toNat + w.toNat ≤ 2 ^ 64

private theorem memcpyGuard_intro {n : Nat} {dst src w : BitVec 64}
    (h1 : n = w.toNat) (h2 : dst.toNat + w.toNat ≤ 2 ^ 64) (h3 : src.toNat + w.toNat ≤ 2 ^ 64) :
    MemcpyGuard n dst src w := by
  unfold MemcpyGuard; exact ⟨h1, h2, h3⟩

private theorem memcpyGuard_elim {n : Nat} {dst src w : BitVec 64} (h : MemcpyGuard n dst src w) :
    n = w.toNat ∧ dst.toNat + w.toNat ≤ 2 ^ 64 ∧ src.toNat + w.toNat ≤ 2 ^ 64 := by
  unfold MemcpyGuard at h; exact h

private def memcpyPre (dq : Dfrac) (bs : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [dst, src, n] =>
    ⌜MemcpyGuard bs.length dst src n⌝ ∗
      ptsToUninit dst n.toNat ∗ ptsTo src dq bs
  | _ => ⌜False⌝

private def memcpyPost (dq : Dfrac) (bs : List (BitVec 8)) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, src, _], [ret] => ptsTo dst .full bs ∗ ptsTo src dq bs ∗ ⌜ret = dst⌝
  | _, _ => ⌜False⌝

private def memcpyV4Spec (dq : Dfrac) (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 3 3 1 (memcpyPre dq bs) (memcpyPost dq bs)

private def chainCloneExt (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) : Arm64EnvCtx :=
  ((((Arm64EnvCtx.empty (chainCloneSymAddr pl) cliRatchetChainClone_ccTable).withCall 0 1 shimV4Spec).withCall 3 4
    handleErrV4Spec).withCallFam 1 2 (allocStdV4Spec heap block)).withCallFam 1 2 (allocAmV4Spec heap block)
    |>.withCallFam 2 3 (memcpyV4Spec dq)

private theorem chainCloneExt_shim (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    (chainCloneExt pl heap block dq).calls 0 1 shimV4Spec :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCall_self _ _ _ _))))

private theorem chainCloneExt_allocStd (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (p : Nat × Nat) :
    (chainCloneExt pl heap block dq).calls 1 2 (allocStdV4Spec heap block p) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ p))

private theorem chainCloneExt_allocAm (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (p : Nat × Nat) :
    (chainCloneExt pl heap block dq).calls 1 2 (allocAmV4Spec heap block p) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ p)

private theorem chainCloneExt_memcpy (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (bs : List (BitVec 8)) :
    (chainCloneExt pl heap block dq).calls 2 3 (memcpyV4Spec dq bs) :=
  Arm64EnvCtx.withCallFam_self _ _ _ _ bs

private theorem chainClone_extSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (allocStackNeed : Nat) (dq : Dfrac)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hmemcpy : ∀ bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs))
    (hmono : ∀ {pa' pa0 sa' sa0 : Nat}, pa' ≤ pa0 → sa' ≤ sa0 → heap pa0 sa0 ⊢ heap pa' sa')
    (halloc_am : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocAmortizedSpec heap block pa sa allocStackNeed)) :
    Arm64ExtSound onExit ctx (chainCloneExt pl heap block dq) (chainCloneStackOf allocStackNeed) .sysv := by
  have hcc1 : cliRatchetChainClone_ccTable.lookup 1 = some (aapcs64CallConv 0 0 0 0 false) := by decide +kernel
  have hcc2 : cliRatchetChainClone_ccTable.lookup 2 = some (aapcs64CallConv 2 1 0 0 false) := by decide +kernel
  have hcc3 : cliRatchetChainClone_ccTable.lookup 3 = some (aapcs64CallConv 3 1 0 0 false) := by decide +kernel
  have hcc4 : cliRatchetChainClone_ccTable.lookup 4 = some (aapcs64CallConv 2 1 0 0 false) := by decide +kernel
  have h0 : Arm64ExtSound onExit ctx (Arm64EnvCtx.empty (chainCloneSymAddr pl) cliRatchetChainClone_ccTable)
      (chainCloneStackOf allocStackNeed) .sysv :=
    arm64ExtSound_empty _ _ _
  have h1 := arm64ExtSound_withCall_abiCallOk_gpr (sym := 0) (ccId := 1) (nArgs := 0) (nRets := 0)
    (abiSpec := rustNoAllocShimSpec) (preFn := fun _ => emp) (postFn := fun _ _ => emp)
    h0 hcc1 (Nat.zero_le _) (fun _ => AtomSep.Entails.refl _) (fun _ _ => AtomSep.Entails.refl _) hshim
  have hErrOk : AbiCallOk onExit (pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error") ctx
      { stackNeed := 0, pre := fun _ => ⌜False⌝, post := fun _ _ => emp } .sysv := by
    rw [AbiCallOk.def_iff]
    intro rb cap _ _
    refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.refl _) (AtomSep.Reaches.false_left onExit _ _)
    dsimp only; ipm intro ⟨_, _, _, hf⟩; ipm goal exact hf
  have h2 := arm64ExtSound_withCall_abiCallOk_gpr (sym := 3) (ccId := 4) (nArgs := 2) (nRets := 1)
    (abiSpec := { stackNeed := 0, pre := fun _ => ⌜False⌝, post := fun _ _ => emp })
    (preFn := fun _ => ⌜False⌝) (postFn := fun _ _ => emp)
    h1 hcc4 (Nat.zero_le _) (fun _ => AtomSep.Entails.refl _) (fun _ _ => AtomSep.Entails.refl _) hErrOk
  have h3 := arm64ExtSound_withCallFam_abiCallOk_gpr (α := Nat × Nat) (sym := 1) (ccId := 2) (nArgs := 2) (nRets := 1)
    (abiSpec := fun p => rdlAllocSpec heap block p.1 p.2 allocStackNeed)
    (preFn := allocStdPre heap) (postFn := allocStdPost heap block)
    h2 hcc2 (fun _ => Nat.le_refl _)
    (fun _ _ => AtomSep.Entails.refl _) (fun _ _ _ => AtomSep.Entails.refl _)
    (fun p => rdl_alloc_std_of_amortized hmono (halloc_am p.1 p.2))
  have h4 := arm64ExtSound_withCallFam_abiCallOk_gpr (α := Nat × Nat) (sym := 1) (ccId := 2) (nArgs := 2) (nRets := 1)
    (abiSpec := fun p => rdlAllocAmortizedSpec heap block p.1 p.2 allocStackNeed)
    (preFn := allocAmPre heap) (postFn := allocAmPost heap block)
    h3 hcc2 (fun _ => Nat.le_refl _)
    (fun _ _ => AtomSep.Entails.refl _) (fun _ _ _ => AtomSep.Entails.refl _)
    (fun p => halloc_am p.1 p.2)
  exact arm64ExtSound_withCallFam_abiCallOk_gpr (α := List (BitVec 8)) (sym := 2) (ccId := 3) (nArgs := 3) (nRets := 1)
    (abiSpec := fun bs => memcpyUninitSpec dq bs)
    (preFn := memcpyPre dq) (postFn := memcpyPost dq)
    h4 hcc3 (fun _ => Nat.zero_le _)
    (fun bs rb => by
      simp only [memcpyPre, memcpyUninitSpec, aapcs64GprVals]
      ipm intro ⟨pure hg, hu, hp⟩
      ipm goal split left []; · ipm goal pure; exact memcpyGuard_elim hg
      ipm frame!)
    (fun _ _ _ => AtomSep.Entails.refl _)
    hmemcpy

private def chainCloneMidFn : MidFn :=
  { cc := 0
    fn := cliRatchetChainClone_l2
    abPred := FrameChunksAbLayout cliRatchetChainClone_hints.frameSize cliRatchetChainClone_hints.chunks }

private def chainCloneProg : MidProg :=
  MidProg.add MidProg.empty ccSymMain chainCloneMidFn

private theorem chainClone_progLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (allocStackNeed : Nat) (dq : Dfrac)
    (hcode : ctx ⊢ CodeAtomLoaded chainCloneAtom pl)
    (hno_ven : ∀ off, pl.veneerAt chainCloneAtom.id off = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hmemcpy : ∀ bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs))
    (hmono : ∀ {pa' pa0 sa' sa0 : Nat}, pa' ≤ pa0 → sa' ≤ sa0 → heap pa0 sa0 ⊢ heap pa' sa')
    (halloc_am : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocAmortizedSpec heap block pa sa allocStackNeed)) :
    Arm64ProgLinked onExit ctx chainCloneProg (chainCloneExt pl heap block dq) (chainCloneStackOf allocStackNeed) .sysv := by
  have hExt := chainClone_extSound heap block allocStackNeed dq hshim hmemcpy hmono halloc_am
  have hcc0 : cliRatchetChainClone_ccTable.lookup 0 = some cliRatchetChainClone_cc := by decide +kernel
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) hcc0 ?_
  intro envCtx hSym _ hConv hEnv
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded chainCloneAtom pl := by
    ipm intro _
    ipm goal apply by (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers hno_ven)
    ipm frame!
  have hSound := cliRatchetChainClone_lowerSoundWith onExit pl ctx envCtx allocStackNeed
    (fun d => chainCloneStackOf allocStackNeed d.sym) hcode hVen
    (by intro d hd; simp only [cliRatchetChainClone_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> simp [chainCloneStackOf])
    (by
      intro desc calleeCc sig spec hmem hLk hSig hCall
      have hLk' : (chainCloneExt pl heap block dq).callConvs.lookup desc.ccId = some calleeCc := hLk
      simp only [cliRatchetChainClone_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, by
          have hFn := hEnv _ _ calleeCc sig spec hLk' hSig hCall
          simpa [chainCloneExt, chainCloneSymAddr, Arm64EnvCtx.empty,
            AtomSep.ObjLink.LinkPlacement.resolveTarget, rustNoAllocShimSym, rustAllocSym] using hFn⟩)
  exact hSound

/-! ### Direct external `memcpy` call stepper (avoids `prog_ext_call!` search depth) -/

private theorem step_memcpy_call
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {pl : LinkPlacement} {heap : ℕ → ℕ → SepProp} {block : BitVec 64 → ℕ → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {F : SepProp}
    {dst src n : BitVec 64}
    (hArgs : envGetList env argVars = [dst, src, n].map (Val.int .w64))
    (hLen : bs.length = n.toNat) (hSrc : src.toNat + n.toNat ≤ 2 ^ 64)
    (hDst : dst.toNat + n.toNat ≤ 2 ^ 64)
    (hCont : ∀ r0 : BitVec 64,
      (ptsTo dst Dfrac.full bs ∗ ptsTo src dq bs ∗ F) ⊢
        wpOps (progArch arm64V4Arch .erased chainCloneProg (chainCloneExt pl heap block dq)
          cfg onExit) .erased (chainCloneExt pl heap block dq)
          cfg ab onExit rest (.int .w64 r0 :: env) k) :
    (ptsToUninit dst n.toNat ∗ ptsTo src dq bs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased chainCloneProg (chainCloneExt pl heap block dq)
        cfg onExit) .erased (chainCloneExt pl heap block dq)
        cfg ab onExit (.call 2 3 argVars :: rest) env k := by
  refine wpProgOps_call_ext (A := arm64V4Arch) (lm := .erased) (F := F)
    (spec := memcpyV4Spec dq bs) rfl (chainCloneExt_memcpy pl heap block dq bs) ?_ ?_
  · dsimp only [memcpyV4Spec, mkV4GprSpec]
    rw [hArgs]
    dsimp only [List.map, matchGprList]
    ipm intro ⟨hu, hs, hfr⟩
    ipm goal split left [hu, hs]
    · ipm goal split left []
      · ipm goal pure; exact memcpyGuard_intro hLen hDst hSrc
      · ipm frame!
    · ipm frame!
  · intro rets
    dsimp only [memcpyV4Spec, mkV4GprSpec]
    rw [hArgs]
    dsimp only [List.map, matchGprList]
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left F matchGprList_1_elim) ?_
    rw [AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun r0 => ?_
    rw [AtomSep.sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun hEq => ?_
    subst hEq
    refine AtomSep.Entails.trans ?_ (hCont r0)
    ipm intro ⟨⟨hdst, hsrc, pure _⟩, hfr⟩
    ipm frame!

private theorem clonedVecParts_nonempty_bv {block : BitVec 64 → Nat → SepProp}
    {o : BitVec 64} {bs : List (BitVec 8)} (hne : bs.length ≠ 0)
    (hlt : bs.length < 2 ^ 63) (ho : o ≠ 0#64) (hbnd : o.toNat + bs.length ≤ 2 ^ 64) :
    (ptsTo o .full bs ∗ block o (BitVec.ofNat 64 bs.length).toNat) ⊢ ClonedVecParts block o bs := by
  rw [ofNat64_toNat (by omega)]
  exact clonedVecParts_nonempty hne hlt ho hbnd

private theorem val_eq_int64 {v : Val} (h : v.ty = .int .w64) : ∃ x : BitVec 64, v = .int .w64 x := by
  cases v with
  | int w x => cases w <;> simp [Val.ty] at h; exact ⟨x, rfl⟩
  | v128 _ => simp [Val.ty] at h
  | bool _ => simp [Val.ty] at h

private theorem strip_alloc_pure_2nd {A P Q R : SepProp} {o : BitVec 64} {n : Nat}
    (hk : o ≠ 0#64 → o.toNat % 16 = 0 → o.toNat + n ≤ 2 ^ 64 → (A ∗ P ∗ Q) ⊢ R) :
    (A ∗ (⌜o ≠ 0#64 ∧ o.toNat % 16 = 0 ∧ o.toNat + n ≤ USER_VA_LIMIT ∧ o.toNat + n ≤ 2 ^ 64⌝ ∗ P) ∗ Q) ⊢ R := by
  refine AtomSep.Entails.trans
    (Q := ⌜o ≠ 0#64 ∧ o.toNat % 16 = 0 ∧ o.toNat + n ≤ USER_VA_LIMIT ∧ o.toNat + n ≤ 2 ^ 64⌝ ∗ (A ∗ P ∗ Q))
    (by
      ipm intro ⟨ha, ⟨pure h, hp⟩, hq⟩
      ipm goal split left []
      · ipm goal pure; exact h
      · ipm frame!) ?_
  exact AtomSep.pure_sepConj_elim_left fun ⟨h1, h2, _, h4⟩ => hk h1 h2 h4

private theorem pack_protoChainOwn_src {block : BitVec 64 → Nat → SepProp}
    {ptr : BitVec 64} {dq : Dfrac} {ch : ProtoChainData} (h104 : ptr.toNat + 104 ≤ 2 ^ 64) :
    (RustVecU8Own block ptr dq ch.senderRatchetKey ∗
      RustVecU8Own block (ptr + 24#64) dq ch.senderRatchetKeyPrivate ∗
      VecProtoMessageKeyOwn block (ptr + 48#64) dq ch.messageKeys ∗
      OptProtoChainKeyOwn block (ptr + 72#64) dq ch.chainKey) ⊢ ProtoChainOwn block ptr dq ch := by
  dsimp only [ProtoChainOwn]
  ipm intro ⟨s1, s2, s3, s4⟩
  ipm goal split left []; · ipm goal pure; exact h104
  ipm frame!

/-! ### Stage WP helpers for `cliRatchetChainClone_l2` -/

private theorem vecU8_cost_zero {bs : List (BitVec 8)} (h : bs.length = 0) :
    vecU8ClonePhysCost bs = 0 ∧ vecU8CloneSlotsCost bs = 0 := by
  simp [vecU8ClonePhysCost, vecU8CloneSlotsCost, h]

private theorem vecU8_cost_pos {bs : List (BitVec 8)} (h : bs.length ≠ 0) :
    vecU8ClonePhysCost bs = mallocPhysCost bs.length ∧ vecU8CloneSlotsCost bs = mallocSlotsCost bs.length := by
  simp [vecU8ClonePhysCost, vecU8CloneSlotsCost, h]

private theorem amVec_cost_zero {bs : List (BitVec 8)} (h : bs.length = 0) :
    amortizedVecClonePhys bs = 0 ∧ amortizedVecCloneSlots bs = 0 := by
  rw [amortizedVecClonePhys_eq_req, amortizedVecCloneSlots_eq_req, h]
  simp [amortizedReqPhys, amortizedReqSlots]

private theorem amVec_cost_pos {bs : List (BitVec 8)} :
    amortizedVecClonePhys bs = amortizedReqPhys bs.length ∧
      amortizedVecCloneSlots bs = amortizedReqSlots bs.length :=
  ⟨amortizedVecClonePhys_eq_req bs, amortizedVecCloneSlots_eq_req bs⟩

private theorem split_uninit_104 (p : BitVec 64) :
    ptsToUninit p 104 ⊢
      ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
      ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 8 ∗
      ptsToUninit (p + 48#64) 8 ∗ ptsToUninit (p + 56#64) 8 ∗ ptsToUninit (p + 64#64) 8 ∗
      ptsToUninit (p + 72#64) 8 ∗ ptsToUninit (p + 80#64) 8 ∗ ptsToUninit (p + 88#64) 8 ∗
      ptsToUninit (p + 96#64) 4 ∗ ptsToUninit (p + 100#64) 4 := by
  have step : ∀ (q : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
      ptsToUninit q (a + b) = (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) :=
    fun q a b h => AtomSep.ptsToUninit_split q a b h
  have h1 : ptsToUninit p 104 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 96) := step _ 8 96 (by omega)
  have h2 : ptsToUninit (p + 8#64) 96 = (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 88) := by
    rw [show p + 16#64 = (p + 8#64) + 8#64 by bv_omega]; exact step _ 8 88 (by omega)
  have h3 : ptsToUninit (p + 16#64) 88 = (ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 80) := by
    rw [show p + 24#64 = (p + 16#64) + 8#64 by bv_omega]; exact step _ 8 80 (by omega)
  have h4 : ptsToUninit (p + 24#64) 80 = (ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 72) := by
    rw [show p + 32#64 = (p + 24#64) + 8#64 by bv_omega]; exact step _ 8 72 (by omega)
  have h5 : ptsToUninit (p + 32#64) 72 = (ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 64) := by
    rw [show p + 40#64 = (p + 32#64) + 8#64 by bv_omega]; exact step _ 8 64 (by omega)
  have h6 : ptsToUninit (p + 40#64) 64 = (ptsToUninit (p + 40#64) 8 ∗ ptsToUninit (p + 48#64) 56) := by
    rw [show p + 48#64 = (p + 40#64) + 8#64 by bv_omega]; exact step _ 8 56 (by omega)
  have h7 : ptsToUninit (p + 48#64) 56 = (ptsToUninit (p + 48#64) 8 ∗ ptsToUninit (p + 56#64) 48) := by
    rw [show p + 56#64 = (p + 48#64) + 8#64 by bv_omega]; exact step _ 8 48 (by omega)
  have h8 : ptsToUninit (p + 56#64) 48 = (ptsToUninit (p + 56#64) 8 ∗ ptsToUninit (p + 64#64) 40) := by
    rw [show p + 64#64 = (p + 56#64) + 8#64 by bv_omega]; exact step _ 8 40 (by omega)
  have h9 : ptsToUninit (p + 64#64) 40 = (ptsToUninit (p + 64#64) 8 ∗ ptsToUninit (p + 72#64) 32) := by
    rw [show p + 72#64 = (p + 64#64) + 8#64 by bv_omega]; exact step _ 8 32 (by omega)
  have h10 : ptsToUninit (p + 72#64) 32 = (ptsToUninit (p + 72#64) 8 ∗ ptsToUninit (p + 80#64) 24) := by
    rw [show p + 80#64 = (p + 72#64) + 8#64 by bv_omega]; exact step _ 8 24 (by omega)
  have h11 : ptsToUninit (p + 80#64) 24 = (ptsToUninit (p + 80#64) 8 ∗ ptsToUninit (p + 88#64) 16) := by
    rw [show p + 88#64 = (p + 80#64) + 8#64 by bv_omega]; exact step _ 8 16 (by omega)
  have h12 : ptsToUninit (p + 88#64) 16 = (ptsToUninit (p + 88#64) 8 ∗ ptsToUninit (p + 96#64) 8) := by
    rw [show p + 96#64 = (p + 88#64) + 8#64 by bv_omega]; exact step _ 8 8 (by omega)
  have h13 : ptsToUninit (p + 96#64) 8 = (ptsToUninit (p + 96#64) 4 ∗ ptsToUninit (p + 100#64) 4) := by
    rw [show p + 100#64 = (p + 96#64) + 4#64 by bv_omega]; exact step _ 4 4 (by omega)
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
  exact AtomSep.Entails.refl _

private theorem chain_clone_b33_wp {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block srcBlock : BitVec 64 → Nat → SepProp}
    {dq : Dfrac} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    {sretPtr srcPtr : BitVec 64} {ch : ProtoChainData} {paF saF : Nat}
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (retV o1 o2 wCkCap wCkIdx64 wCkBuf outMks : BitVec 64)
    {ab0_64 : SepProp} (hab0_64 : ab0_64 ⊢ |==> ptsToUninit (ab 0) 64) :
    let post : List Val → SepProp := fun rets =>
      |==> (ptsToUninit (ab 0) 112 ∗
        matchGprList 1 rets (fun _ =>
          ProtoChainOwn block sretPtr .full ch ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap paF saF))
    (ptsToUninit sretPtr 104 ∗
      ab0_64 ∗
      ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
      ptsToUninit (ab 0 + 72#64) 40 ∗
      ClonedVecParts block o1 ch.senderRatchetKey ∗
      ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗
      ClonedVecMkParts block outMks ch.messageKeys ∗
      ClonedOptCkParts block wCkCap wCkBuf (wCkIdx64.truncate 32) ch.chainKey ∗
      ProtoChainOwn srcBlock srcPtr dq ch ∗
      heap paF saF) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased chainCloneProg (chainCloneExt pl heap block dq) cfg onExit)
        .erased (chainCloneExt pl heap block dq) cfg cliRatchetChainClone_l2 ab post tailPost onExit 33
        [.int .w64 retV, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKey.length),
         .int .w64 (ab 0 + 112#64), .int .w64 o1, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length),
         .int .w64 o2, .int .w64 wCkCap, .int .w64 wCkIdx64, .int .w64 wCkBuf, .int .w64 outMks] := by
  intro post
  have hab64 : (ab 0 + 112#64) + 0xffffffffffffffd0#64 = ab 0 + 64#64 := by bv_omega
  have hs0 : sretPtr + 16#64 + 8#64 = sretPtr + 24#64 := by bv_omega
  have hs1 : sretPtr + 32#64 + 8#64 = sretPtr + 40#64 := by bv_omega
  have hs2 : sretPtr + 48#64 + 8#64 = sretPtr + 56#64 := by bv_omega
  have hs3 : sretPtr + 64#64 + 8#64 = sretPtr + 72#64 := by bv_omega
  have hs4 : sretPtr + 80#64 + 8#64 = sretPtr + 88#64 := by bv_omega
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ (split_uninit_104 sretPtr)) ?_
  prog_enter
  repeat prog_pure
  prog_materialize (sretPtr + 100#64)
  intro pad hpad
  prog_steps_block
  dsimp only [post, matchGprList, Val.encodeLE]
  ipm intro ⟨s72, s64, s56, s48, s96, s88, s80, s40, s32, s24, s16, s8, s0, spad,
    hab0, habm, hab72, hc1, hc2, hcmk, hcck, hsrc, hheap⟩
  ipm have hab0 consuming hab0 by hab0_64
  ipm update hab0 from hyp hab0
  ipm have hab_u consuming [hab0, habm, hab72] by bupd_uninit_ab_all (ab 0) _
  ipm update hab_u from hyp hab_u
  ipm goal apply by (AtomSep.bupd_intro _)
  ipm goal split left [hab_u]; · ipm frame!
  ipm goal split left [s0, s8, s16, hc1, s24, s32, s40, hc2, s48, s56, s64, hcmk, s72, s80, s88, s96, spad, hcck]
  · ipm goal apply by (pack_protoChainOwn (o1 := o1) (o2 := o2) (outMks := outMks)
      (wCkCap := wCkCap) (wCkBuf := wCkBuf) (wCkIdx := wCkIdx64.truncate 32) hsret104 hpad)
    ipm frame!
  · ipm frame!

private theorem chain_clone_b32_wp {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block srcBlock : BitVec 64 → Nat → SepProp}
    {dq : Dfrac} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    {sretPtr srcPtr : BitVec 64} {ch : ProtoChainData} {paF saF : Nat}
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hmks0 : ch.messageKeys.length = 0)
    (retV o1 o2 wCkCap wCkIdx64 wCkBuf : BitVec 64) :
    let post : List Val → SepProp := fun rets =>
      |==> (ptsToUninit (ab 0) 112 ∗
        matchGprList 1 rets (fun _ =>
          ProtoChainOwn block sretPtr .full ch ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap paF saF))
    (ptsToUninit sretPtr 104 ∗
      ptsToUninit (ab 0) 64 ∗
      ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
      ptsToUninit (ab 0 + 72#64) 40 ∗
      ClonedVecParts block o1 ch.senderRatchetKey ∗
      ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗
      ClonedOptCkParts block wCkCap wCkBuf (wCkIdx64.truncate 32) ch.chainKey ∗
      ProtoChainOwn srcBlock srcPtr dq ch ∗
      heap paF saF) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased chainCloneProg (chainCloneExt pl heap block dq) cfg onExit)
        .erased (chainCloneExt pl heap block dq) cfg cliRatchetChainClone_l2 ab post tailPost onExit 32
        [.int .w64 retV, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKey.length),
         .int .w64 (ab 0 + 112#64), .int .w64 o1, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length),
         .int .w64 o2, .int .w64 wCkCap, .int .w64 wCkIdx64, .int .w64 wCkBuf] := by
  intro post
  have hcmk0 : emp ⊢ ClonedVecMkParts block 8#64 ch.messageKeys := by
    dsimp only [ClonedVecMkParts]
    rw [hmks0]
    simp only [Nat.mul_zero, ite_true]
    ipm enter
    ipm goal split left []
    · ipm goal pure
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · ipm frame!
  prog_enter
  prog_steps_block
  ipm intro ⟨hsret, hab0, habm, hab72, hc1, hc2, hcck, hsrc, hheap⟩
  ipm have hcmk by hcmk0
  ipm goal apply by (chain_clone_b33_wp (pl := pl) (heap := heap) (block := block) (srcBlock := srcBlock)
    (dq := dq) (cfg := cfg) (onExit := onExit) (ab := ab) (tailPost := tailPost)
    (sretPtr := sretPtr) (srcPtr := srcPtr) (ch := ch) (paF := paF) (saF := saF)
    hsret104 retV o1 o2 wCkCap wCkIdx64 wCkBuf 8#64 (AtomSep.bupd_intro _))
  ipm frame!

private theorem chain_clone_b30_wp {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block srcBlock : BitVec 64 → Nat → SepProp}
    {dq : Dfrac} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    {sretPtr srcPtr : BitVec 64} {ch : ProtoChainData} {paF saF : Nat}
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (retV o1 o2 wCkCap wCkBuf outMks totBytes : BitVec 64) (wCkIdx : BitVec 32)
    {abScr : SepProp} (habScr : abScr ⊢ |==> ptsToUninit (ab 0 + 88#64) 24) :
    let post : List Val → SepProp := fun rets =>
      |==> (ptsToUninit (ab 0) 112 ∗
        matchGprList 1 rets (fun _ =>
          ProtoChainOwn block sretPtr .full ch ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap paF saF))
    (ptsToUninit sretPtr 104 ∗
      ptsToU64 (ab 0) .full wCkBuf ∗
      ptsToUninit (ab 0 + 8#64) 4 ∗
      ptsToU32 (ab 0 + 12#64) .full wCkIdx ∗
      ptsToU64 (ab 0 + 16#64) .full wCkCap ∗
      ptsToU64 (ab 0 + 24#64) .full o2 ∗
      ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
      ptsToU64 (ab 0 + 40#64) .full o1 ∗
      ptsToU64 (ab 0 + 48#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
      ptsToU64 (ab 0 + 56#64) .full sretPtr ∗
      ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
      ptsToU64 (ab 0 + 72#64) .full outMks ∗
      ptsToU64 (ab 0 + 80#64) .full totBytes ∗
      abScr ∗
      ClonedVecParts block o1 ch.senderRatchetKey ∗
      ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗
      ClonedVecMkParts block outMks ch.messageKeys ∗
      ClonedOptCkParts block wCkCap wCkBuf wCkIdx ch.chainKey ∗
      ProtoChainOwn srcBlock srcPtr dq ch ∗
      heap paF saF) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased chainCloneProg (chainCloneExt pl heap block dq) cfg onExit)
        .erased (chainCloneExt pl heap block dq) cfg cliRatchetChainClone_l2 ab post tailPost onExit 30
        [.int .w64 retV, .int .w64 outMks, .int .w64 (ab 0 + 112#64)] := by
  intro post
  have ha1 : (ab 0 + 48#64) + 8#64 = ab 0 + 56#64 := by bv_omega
  have ha2 : (ab 0 + 32#64) + 8#64 = ab 0 + 40#64 := by bv_omega
  have ha3 : (ab 0 + 16#64) + 8#64 = ab 0 + 24#64 := by bv_omega
  prog_enter
  repeat prog_pure
  ipm intro ⟨hsret, h0, h8, h12, h16, h24, h32, h40, h48, h56, h64, h72, h80, hscr, hc1, hc2, hcmk, hcck, hsrc, hheap⟩
  ipm have hscr consuming hscr by habScr
  ipm update hscr from hyp hscr
  ipm have hab72 consuming [h72, h80, hscr] by bupd_uninit_ab72_40 (ab 0) outMks totBytes
  ipm update hab72 from hyp hab72
  ipm exit
  prog_steps_block
  have hb33 := chain_clone_b33_wp (pl := pl) (heap := heap) (block := block) (srcBlock := srcBlock)
    (dq := dq) (cfg := cfg) (onExit := onExit) (ab := ab) (tailPost := tailPost)
    (sretPtr := sretPtr) (srcPtr := srcPtr) (ch := ch) (paF := paF) (saF := saF)
    hsret104 retV o1 o2 wCkCap (BitVec.zeroExtend 64 wCkIdx) wCkBuf outMks
    (bupd_uninit_ab0_64 (ab 0) wCkBuf wCkCap o2 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length)
      o1 (BitVec.ofNat 64 ch.senderRatchetKey.length) sretPtr wCkIdx)
  rw [ze64_trunc32 wCkIdx] at hb33
  refine AtomSep.Entails.trans ?_ hb33
  ipm intro ⟨_, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsret, h0⟩, h8⟩, h12⟩, h16⟩, h24⟩, h32⟩, h40⟩, h48⟩, h56⟩, h64⟩, hc1⟩, hc2⟩, hcmk⟩, hcck⟩, hsrc⟩, hheap⟩, hab72⟩
  ipm frame!

private theorem pack_rustVecU8Src_off {block : BitVec 64 → Nat → SepProp}
    {ptr p8 p16 bufPtr : BitVec 64} {dq : Dfrac} {cap : Nat} {bs : List (BitVec 8)}
    (h8 : ptr + 8#64 = p8) (h16 : ptr + 16#64 = p16)
    (hp : ptr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 ptr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 p8 dq bufPtr ∗ ptsToU64 p16 dq (BitVec.ofNat 64 bs.length) ∗
      if cap = 0 then emp else ptsTo bufPtr dq bs ∗
        if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp) ⊢
      RustVecU8Own block ptr dq bs := by
  subst h8; subst h16; exact pack_rustVecU8Src hp

private theorem strip_alloc_pure {P Q R : SepProp} {o : BitVec 64} {n : Nat}
    (hk : o ≠ 0#64 → o.toNat % 16 = 0 → o.toNat + n ≤ 2 ^ 64 → (P ∗ Q) ⊢ R) :
    ((⌜o ≠ 0#64 ∧ o.toNat % 16 = 0 ∧ o.toNat + n ≤ USER_VA_LIMIT ∧ o.toNat + n ≤ 2 ^ 64⌝ ∗ P) ∗ Q) ⊢ R := by
  refine AtomSep.Entails.trans (AtomSep.Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) ?_
  exact AtomSep.pure_sepConj_elim_left fun ⟨h1, h2, _, h4⟩ => hk h1 h2 h4

private theorem unpack_rustVecU8Src_off {block : BitVec 64 → Nat → SepProp}
    {ptr p8 p16 : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (h8 : ptr + 8#64 = p8) (h16 : ptr + 16#64 = p16) :
    RustVecU8Own block ptr dq bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 ptr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 p8 dq bufPtr ∗ ptsToU64 p16 dq (BitVec.ofNat 64 bs.length) ∗
        if cap = 0 then emp else ptsTo bufPtr dq bs ∗
          if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp := by
  subst h8; subst h16; exact AtomSep.Entails.refl _

private theorem pack_rustVecU8Src_pos {block : BitVec 64 → Nat → SepProp}
    {ptr p8 p16 bufPtr : BitVec 64} {dq : Dfrac} {cap : Nat} {bs : List (BitVec 8)}
    (h8 : ptr + 8#64 = p8) (h16 : ptr + 16#64 = p16) (hcne : cap ≠ 0)
    (hp : ptr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 ptr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 p8 dq bufPtr ∗ ptsToU64 p16 dq (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr dq bs ∗
      if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp) ⊢
      RustVecU8Own block ptr dq bs := by
  have h := pack_rustVecU8Src_off (block := block) (dq := dq) h8 h16 hp
  rw [ite_false_of hcne] at h
  exact h

private theorem split_uninit_ab88 (base : BitVec 64) :
    ptsToUninit (base + 88#64) 24 ⊢
      ptsToUninit (base + 88#64) 8 ∗ ptsToUninit (base + 96#64) 4 ∗
      ptsToUninit (base + 100#64) 4 ∗ ptsToUninit (base + 104#64) 8 := by
  have step : ∀ (q : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
      ptsToUninit q (a + b) = (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) :=
    fun q a b h => AtomSep.ptsToUninit_split q a b h
  have h1 : ptsToUninit (base + 88#64) 24 = (ptsToUninit (base + 88#64) 8 ∗ ptsToUninit (base + 96#64) 16) := by
    rw [show base + 96#64 = (base + 88#64) + 8#64 by bv_omega]; exact step _ 8 16 (by omega)
  have h2 : ptsToUninit (base + 96#64) 16 = (ptsToUninit (base + 96#64) 4 ∗ ptsToUninit (base + 100#64) 12) := by
    rw [show base + 100#64 = (base + 96#64) + 4#64 by bv_omega]; exact step _ 4 12 (by omega)
  have h3 : ptsToUninit (base + 100#64) 12 = (ptsToUninit (base + 100#64) 4 ∗ ptsToUninit (base + 104#64) 8) := by
    rw [show base + 104#64 = (base + 100#64) + 4#64 by bv_omega]; exact step _ 4 8 (by omega)
  rw [h1, h2, h3]
  exact AtomSep.Entails.refl _

private theorem split_uninit_ab0_64 (base : BitVec 64) :
    ptsToUninit base 64 ⊢
      ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 4 ∗ ptsToUninit (base + 12#64) 4 ∗
      ptsToUninit (base + 16#64) 8 ∗ ptsToUninit (base + 24#64) 8 ∗ ptsToUninit (base + 32#64) 8 ∗
      ptsToUninit (base + 40#64) 8 ∗ ptsToUninit (base + 48#64) 8 ∗ ptsToUninit (base + 56#64) 8 := by
  have step : ∀ (q : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
      ptsToUninit q (a + b) = (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) :=
    fun q a b h => AtomSep.ptsToUninit_split q a b h
  have h1 : ptsToUninit base 64 = (ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 56) := step _ 8 56 (by omega)
  have h2 : ptsToUninit (base + 8#64) 56 = (ptsToUninit (base + 8#64) 4 ∗ ptsToUninit (base + 12#64) 52) := by
    rw [show base + 12#64 = (base + 8#64) + 4#64 by bv_omega]; exact step _ 4 52 (by omega)
  have h3 : ptsToUninit (base + 12#64) 52 = (ptsToUninit (base + 12#64) 4 ∗ ptsToUninit (base + 16#64) 48) := by
    rw [show base + 16#64 = (base + 12#64) + 4#64 by bv_omega]; exact step _ 4 48 (by omega)
  have h4 : ptsToUninit (base + 16#64) 48 = (ptsToUninit (base + 16#64) 8 ∗ ptsToUninit (base + 24#64) 40) := by
    rw [show base + 24#64 = (base + 16#64) + 8#64 by bv_omega]; exact step _ 8 40 (by omega)
  have h5 : ptsToUninit (base + 24#64) 40 = (ptsToUninit (base + 24#64) 8 ∗ ptsToUninit (base + 32#64) 32) := by
    rw [show base + 32#64 = (base + 24#64) + 8#64 by bv_omega]; exact step _ 8 32 (by omega)
  have h6 : ptsToUninit (base + 32#64) 32 = (ptsToUninit (base + 32#64) 8 ∗ ptsToUninit (base + 40#64) 24) := by
    rw [show base + 40#64 = (base + 32#64) + 8#64 by bv_omega]; exact step _ 8 24 (by omega)
  have h7 : ptsToUninit (base + 40#64) 24 = (ptsToUninit (base + 40#64) 8 ∗ ptsToUninit (base + 48#64) 16) := by
    rw [show base + 48#64 = (base + 40#64) + 8#64 by bv_omega]; exact step _ 8 16 (by omega)
  have h8 : ptsToUninit (base + 48#64) 16 = (ptsToUninit (base + 48#64) 8 ∗ ptsToUninit (base + 56#64) 8) := by
    rw [show base + 56#64 = (base + 48#64) + 8#64 by bv_omega]; exact step _ 8 8 (by omega)
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  exact AtomSep.Entails.refl _

private theorem split_uninit_ab72_40 (base : BitVec 64) :
    ptsToUninit (base + 72#64) 40 ⊢
      ptsToUninit (base + 72#64) 8 ∗ ptsToUninit (base + 80#64) 8 ∗ ptsToUninit (base + 88#64) 24 := by
  have step : ∀ (q : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
      ptsToUninit q (a + b) = (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) :=
    fun q a b h => AtomSep.ptsToUninit_split q a b h
  have h1 : ptsToUninit (base + 72#64) 40 = (ptsToUninit (base + 72#64) 8 ∗ ptsToUninit (base + 80#64) 32) := by
    rw [show base + 80#64 = (base + 72#64) + 8#64 by bv_omega]; exact step _ 8 32 (by omega)
  have h2 : ptsToUninit (base + 80#64) 32 = (ptsToUninit (base + 80#64) 8 ∗ ptsToUninit (base + 88#64) 24) := by
    rw [show base + 88#64 = (base + 80#64) + 8#64 by bv_omega]; exact step _ 8 24 (by omega)
  rw [h1, h2]
  exact AtomSep.Entails.refl _

set_option maxHeartbeats 400000 in
private theorem chain_clone_mk_iter_wp {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block srcBlock : BitVec 64 → Nat → SepProp}
    {dq : Dfrac} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (retV outMks u2 srcElemPtr remLen doneBytes : BitVec 64)
    (mk : ProtoMessageKeyData) (pa sa : Nat) (Frame : SepProp)
    (hout104 : (outMks + doneBytes).toNat + 104 ≤ 2 ^ 64)
    (hmkBnd : ProtoMessageKeyCloneBounded mk)
    (hpa : amortizedMkClonePhys mk ≤ pa)
    (hsa : amortizedMkCloneSlots mk ≤ sa)
    (hnext : ∀ (retV' o_mac' : BitVec 64) {abScr' : SepProp},
      (abScr' ⊢ |==> ptsToUninit (ab 0 + 88#64) 24) →
      (ProtoMessageKeyOwn block (outMks + doneBytes) .full mk ∗
        ProtoMessageKeyOwn srcBlock srcElemPtr dq mk ∗
        ptsToU64 (ab 0 + 72#64) .full outMks ∗ abScr' ∗
        heap (pa - amortizedMkClonePhys mk) (sa - amortizedMkCloneSlots mk) ∗ Frame) ⊢
        if remLen == 1#64 then
          wpBlockTerm (progArch arm64V4Arch .erased chainCloneProg (chainCloneExt pl heap block dq) cfg onExit)
            .erased (chainCloneExt pl heap block dq) cfg cliRatchetChainClone_l2 ab post tailPost onExit 30
            [.int .w64 retV', .int .w64 outMks, .int .w64 (ab 0 + 112#64)]
        else
          wpBlockTerm (progArch arm64V4Arch .erased chainCloneProg (chainCloneExt pl heap block dq) cfg onExit)
            .erased (chainCloneExt pl heap block dq) cfg cliRatchetChainClone_l2 ab post tailPost onExit 16
            [.int .w64 retV', .int .w64 outMks, .int .w64 o_mac', .int .w64 (srcElemPtr + 104#64),
             .int .w64 (ab 0 + 112#64), .int .w64 (remLen - 1#64), .int .w64 (doneBytes + 104#64)]) :
    (ptsToUninit (outMks + doneBytes) 104 ∗
      ProtoMessageKeyOwn srcBlock srcElemPtr dq mk ∗
      ptsToU64 (ab 0 + 72#64) .full outMks ∗
      ptsToUninit (ab 0 + 88#64) 24 ∗
      heap pa sa ∗ Frame) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased chainCloneProg (chainCloneExt pl heap block dq) cfg onExit)
        .erased (chainCloneExt pl heap block dq) cfg cliRatchetChainClone_l2 ab post tailPost onExit 17
        [.int .w64 retV, .int .w64 outMks, .int .w64 u2, .int .w64 srcElemPtr,
         .int .w64 (ab 0 + 112#64), .int .w64 remLen, .int .w64 doneBytes] := by
  have hlt63 := max_malloc_req_lt_pow63
  have h1_toNat : (1#64).toNat = 1 := rfl
  obtain ⟨hckMax, hmacMax, hivMax, hsdMax⟩ := hmkBnd
  have hab72 : (ab 0 + 112#64) + 0xffffffffffffffd8#64 = ab 0 + 72#64 := by bv_omega
  have hab88 : (ab 0 + 112#64) + 0xffffffffffffffe8#64 = ab 0 + 88#64 := by bv_omega
  have hab100 : (ab 0 + 112#64) + 0xfffffffffffffff4#64 = ab 0 + 100#64 := by bv_omega
  have hab104 : (ab 0 + 112#64) + 0xfffffffffffffff8#64 = ab 0 + 104#64 := by bv_omega
  set outElem := outMks + doneBytes with houtElem_def
  have he0 : outElem + 16#64 + 8#64 = outElem + 24#64 := by bv_omega
  have he1 : outElem + 32#64 + 8#64 = outElem + 40#64 := by bv_omega
  have he2 : outElem + 48#64 + 8#64 = outElem + 56#64 := by bv_omega
  have he3 : outElem + 64#64 + 8#64 = outElem + 72#64 := by bv_omega
  have he4 : outElem + 80#64 + 8#64 = outElem + 88#64 := by bv_omega
  have hpa_def : amortizedMkClonePhys mk =
      amortizedVecClonePhys mk.cipherKey + amortizedVecClonePhys mk.macKey +
      amortizedVecClonePhys mk.iv + amortizedVecClonePhys mk.seed := rfl
  have hsa_def : amortizedMkCloneSlots mk =
      amortizedVecCloneSlots mk.cipherKey + amortizedVecCloneSlots mk.macKey +
      amortizedVecCloneSlots mk.iv + amortizedVecCloneSlots mk.seed := rfl
  -- Cutpoint 1: B15 (all 4 fields cloned, write 104 B ProtoMessageKeyOwn, branch to B30 / B16)
  have hB15 : ∀ (rv o_ck o_mac o_iv o_seed : BitVec 64),
      (ptsToUninit outElem 104 ∗
        ProtoMessageKeyOwn srcBlock srcElemPtr dq mk ∗
        ptsToU64 (ab 0 + 72#64) .full outMks ∗
        ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 mk.cipherKey.length) ∗
        ptsToUninit (ab 0 + 96#64) 4 ∗
        ptsToU32 (ab 0 + 100#64) .full mk.index ∗
        ptsToU64 (ab 0 + 104#64) .full o_ck ∗
        ClonedVecParts block o_ck mk.cipherKey ∗
        ClonedVecParts block o_mac mk.macKey ∗
        ClonedVecParts block o_iv mk.iv ∗
        ClonedVecParts block o_seed mk.seed ∗
        heap (pa - amortizedMkClonePhys mk) (sa - amortizedMkCloneSlots mk) ∗ Frame) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased chainCloneProg (chainCloneExt pl heap block dq) cfg onExit)
          .erased (chainCloneExt pl heap block dq) cfg cliRatchetChainClone_l2 ab post tailPost onExit 15
          [.int .w64 rv, .int .w64 outMks, .int .w64 o_mac, .int .w64 srcElemPtr,
           .int .w64 (ab 0 + 112#64), .int .w64 o_seed, .int .w64 (BitVec.ofNat 64 mk.iv.length),
           .int .w64 (BitVec.ofNat 64 mk.seed.length), .int .w64 (BitVec.ofNat 64 mk.macKey.length),
           .int .w64 o_iv, .int .w64 remLen, .int .w64 doneBytes] := by
    intro rv o_ck o_mac o_iv o_seed
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ (split_uninit_104 outElem)) ?_
    prog_enter
    repeat prog_pure
    prog_materialize (outElem + 100#64)
    intro pad hpad
    prog_steps_block
    dsimp only [Val.encodeLE, Val.asInt]
    have hfin := hnext rv o_mac (bupd_uninit_ab88 (ab 0) (BitVec.ofNat 64 mk.cipherKey.length) o_ck mk.index)
    wp_erased_split
    · intro h1
      rw [ite_true_of h1] at hfin
      refine AtomSep.Entails.trans ?_ hfin
      ipm intro ⟨e96, e88, e80, e72, e64, e56, e48, e40, e32, e24, e16, e8, e0, epad,
        hsrc, hab72_, hab88_, hab96_, hab100_, hab104_, hc1, hc2, hc3, hc4, hheap, hfr⟩
      ipm goal split left [e0, e8, e16, hc1, e24, e32, e40, hc2, e48, e56, e64, hc3, e72, e80, e88, hc4, e96, epad]
      · ipm goal apply by (pack_protoMessageKeyOwn (o1 := o_ck) (o2 := o_mac) (o3 := o_iv) (o4 := o_seed) hout104 hpad)
        ipm frame!
      · ipm frame!
    · intro h1
      have h1f : ¬((remLen == 1#64) = true) := by simp [h1]
      rw [ite_false_of h1f] at hfin
      refine AtomSep.Entails.trans ?_ hfin
      ipm intro ⟨e96, e88, e80, e72, e64, e56, e48, e40, e32, e24, e16, e8, e0, epad,
        hsrc, hab72_, hab88_, hab96_, hab100_, hab104_, hc1, hc2, hc3, hc4, hheap, hfr⟩
      ipm goal split left [e0, e8, e16, hc1, e24, e32, e40, hc2, e48, e56, e64, hc3, e72, e80, e88, hc4, e96, epad]
      · ipm goal apply by (pack_protoMessageKeyOwn (o1 := o_ck) (o2 := o_mac) (o3 := o_iv) (o4 := o_seed) hout104 hpad)
        ipm frame!
      · ipm frame!
  have hPackSrc : ∀ (srcPad : List (BitVec 8)), srcElemPtr.toNat + 104 ≤ 2 ^ 64 → srcPad.length = 4 →
      (RustVecU8Own srcBlock srcElemPtr dq mk.cipherKey ∗
        RustVecU8Own srcBlock (srcElemPtr + 24#64) dq mk.macKey ∗
        RustVecU8Own srcBlock (srcElemPtr + 48#64) dq mk.iv ∗
        RustVecU8Own srcBlock (srcElemPtr + 72#64) dq mk.seed ∗
        ptsToU32 (srcElemPtr + 96#64) dq mk.index ∗ ptsTo (srcElemPtr + 100#64) dq srcPad) ⊢
      ProtoMessageKeyOwn srcBlock srcElemPtr dq mk := by
    intro srcPad h104 hlen
    dsimp only [ProtoMessageKeyOwn]
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ srcPad)
    ipm intro ⟨v1, v2, v3, v4, hi, hp⟩
    ipm goal split left []; · ipm goal pure; exact ⟨h104, hlen⟩
    ipm frame!
  have h2a : (srcElemPtr + 24#64) + 8#64 = srcElemPtr + 32#64 := by bv_omega
  have h2b : (srcElemPtr + 24#64) + 16#64 = srcElemPtr + 40#64 := by bv_omega
  have h3a : (srcElemPtr + 48#64) + 8#64 = srcElemPtr + 56#64 := by bv_omega
  have h3b : (srcElemPtr + 48#64) + 16#64 = srcElemPtr + 64#64 := by bv_omega
  have h4a : (srcElemPtr + 72#64) + 8#64 = srcElemPtr + 80#64 := by bv_omega
  have h4b : (srcElemPtr + 72#64) + 16#64 = srcElemPtr + 88#64 := by bv_omega
  -- Cutpoint 2: Seed stage (B14 when seed = [], B28 when seed ≠ [])
  have hSeedStage : ∀ (rv o_ck o_mac o_iv u3 : BitVec 64) (srcPad : List (BitVec 8)),
      srcElemPtr.toNat + 104 ≤ 2 ^ 64 → srcPad.length = 4 →
      ∀ (c4 : Nat) (b4 : BitVec 64),
      ((srcElemPtr + 72#64).toNat + 24 ≤ 2 ^ 64 ∧ mk.seed.length ≤ c4 ∧ c4 < 2 ^ 63 ∧
        b4 ≠ 0#64 ∧ b4.toNat + c4 ≤ 2 ^ 64) →
      (ptsToUninit outElem 104 ∗
        RustVecU8Own srcBlock srcElemPtr dq mk.cipherKey ∗
        RustVecU8Own srcBlock (srcElemPtr + 24#64) dq mk.macKey ∗
        RustVecU8Own srcBlock (srcElemPtr + 48#64) dq mk.iv ∗
        ptsToU64 (srcElemPtr + 72#64) dq (BitVec.ofNat 64 c4) ∗
        ptsToU64 (srcElemPtr + 80#64) dq b4 ∗
        ptsToU64 (srcElemPtr + 88#64) dq (BitVec.ofNat 64 mk.seed.length) ∗
        (if c4 = 0 then emp else ptsTo b4 dq mk.seed ∗
          if dq = .full then ptsToUninit (b4 + BitVec.ofNat 64 mk.seed.length) (c4 - mk.seed.length) ∗ srcBlock b4 c4 else emp) ∗
        ptsToU32 (srcElemPtr + 96#64) dq mk.index ∗ ptsTo (srcElemPtr + 100#64) dq srcPad ∗
        ptsToU64 (ab 0 + 72#64) .full outMks ∗
        ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 mk.cipherKey.length) ∗
        ptsToUninit (ab 0 + 96#64) 4 ∗
        ptsToU32 (ab 0 + 100#64) .full mk.index ∗
        ptsToU64 (ab 0 + 104#64) .full o_ck ∗
        ClonedVecParts block o_ck mk.cipherKey ∗
        ClonedVecParts block o_mac mk.macKey ∗
        ClonedVecParts block o_iv mk.iv ∗
        heap (pa - amortizedVecClonePhys mk.cipherKey - amortizedVecClonePhys mk.macKey - amortizedVecClonePhys mk.iv)
             (sa - amortizedVecCloneSlots mk.cipherKey - amortizedVecCloneSlots mk.macKey - amortizedVecCloneSlots mk.iv) ∗
        Frame) ⊢
        if mk.seed.length = 0 then
          wpBlockTerm (progArch arm64V4Arch .erased chainCloneProg (chainCloneExt pl heap block dq) cfg onExit)
            .erased (chainCloneExt pl heap block dq) cfg cliRatchetChainClone_l2 ab post tailPost onExit 14
            [.int .w64 rv, .int .w64 outMks, .int .w64 o_mac, .int .w64 srcElemPtr,
             .int .w64 (ab 0 + 112#64), .int .w64 (BitVec.ofNat 64 mk.iv.length),
             .int .w64 (BitVec.ofNat 64 mk.seed.length), .int .w64 (BitVec.ofNat 64 mk.macKey.length),
             .int .w64 o_iv, .int .w64 remLen, .int .w64 doneBytes]
        else
          wpBlockTerm (progArch arm64V4Arch .erased chainCloneProg (chainCloneExt pl heap block dq) cfg onExit)
            .erased (chainCloneExt pl heap block dq) cfg cliRatchetChainClone_l2 ab post tailPost onExit 28
            [.int .w64 o_mac, .int .w64 srcElemPtr, .int .w64 (ab 0 + 112#64), .int .w64 u3,
             .int .w64 (BitVec.ofNat 64 mk.iv.length), .int .w64 (BitVec.ofNat 64 mk.seed.length),
             .int .w64 (BitVec.ofNat 64 mk.macKey.length), .int .w64 o_iv, .int .w64 remLen, .int .w64 doneBytes] := by
    intro rv o_ck o_mac o_iv u3 srcPad hs104 hspad c4 b4 hp4
    by_cases hs0 : mk.seed.length = 0
    · rw [ite_true_of hs0]
      have hnil : mk.seed = [] := List.eq_nil_of_length_eq_zero hs0
      have ⟨hp0, hss0⟩ := amVec_cost_zero hs0
      have hpa_eq : pa - amortizedVecClonePhys mk.cipherKey - amortizedVecClonePhys mk.macKey - amortizedVecClonePhys mk.iv =
          pa - amortizedMkClonePhys mk := by omega
      have hsa_eq : sa - amortizedVecCloneSlots mk.cipherKey - amortizedVecCloneSlots mk.macKey - amortizedVecCloneSlots mk.iv =
          sa - amortizedMkCloneSlots mk := by omega
      prog_enter; prog_steps_block
      rw [hpa_eq, hsa_eq]
      refine AtomSep.Entails.trans ?_ (hB15 rv o_ck o_mac o_iv 1#64)
      ipm intro ⟨hout, sv1, sv2, sv3, s4c, s4b, s4l, s4d, sidx, spad, hab72_, hab88_, hab96_, hab100_, hab104_, hc1, hc2, hc3, hheap, hfr⟩
      ipm have hsd by (show emp ⊢ ClonedVecParts block 1#64 mk.seed by rw [hnil]; exact clonedVecParts_empty block)
      ipm have sv4 consuming [s4c, s4b, s4l, s4d] by pack_rustVecU8Src_off h4a h4b hp4
      ipm have hsrc consuming [sv1, sv2, sv3, sv4, sidx, spad] by hPackSrc srcPad hs104 hspad
      ipm frame!
    · rw [ite_false_of hs0]
      have hc4ne : c4 ≠ 0 := by omega
      have hlen_toNat : (BitVec.ofNat 64 mk.seed.length).toNat = mk.seed.length := ofNat64_toNat (by omega)
      have ⟨hp_am, hs_am⟩ := amVec_cost_pos (bs := mk.seed)
      set pa3 := pa - amortizedVecClonePhys mk.cipherKey - amortizedVecClonePhys mk.macKey - amortizedVecClonePhys mk.iv
      set sa3 := sa - amortizedVecCloneSlots mk.cipherKey - amortizedVecCloneSlots mk.macKey - amortizedVecCloneSlots mk.iv
      rw [ite_false_of hc4ne]
      prog_enter; prog_steps_block
      prog_ext_call! (chainCloneExt_shim pl heap block dq) => _
      prog_steps_block
      prog_ext_call! (chainCloneExt_allocAm pl heap block dq (pa3, sa3)) => o_seed
      · rw [hlen_toNat]; refine ⟨by omega, by omega, by decide +kernel, by omega, by omega, by omega⟩
      prog_steps_block
      refine strip_alloc_pure fun ho_ne _ ho_bnd => ?_
      rw [beq_false_of_ne ho_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      refine AtomSep.Entails.trans (Q := ptsToUninit o_seed (BitVec.ofNat 64 mk.seed.length).toNat ∗ ptsTo b4 dq mk.seed ∗
        (block o_seed (BitVec.ofNat 64 mk.seed.length).toNat ∗
          heap (pa3 - amortizedReqPhys (BitVec.ofNat 64 mk.seed.length).toNat)
               (sa3 - amortizedReqSlots (BitVec.ofNat 64 mk.seed.length).toNat) ∗
          ptsToUninit outElem 104 ∗ RustVecU8Own srcBlock srcElemPtr dq mk.cipherKey ∗
          RustVecU8Own srcBlock (srcElemPtr + 24#64) dq mk.macKey ∗
          RustVecU8Own srcBlock (srcElemPtr + 48#64) dq mk.iv ∗
          ptsToU64 (srcElemPtr + 72#64) dq (BitVec.ofNat 64 c4) ∗ ptsToU64 (srcElemPtr + 80#64) dq b4 ∗
          ptsToU64 (srcElemPtr + 88#64) dq (BitVec.ofNat 64 mk.seed.length) ∗
          (if dq = .full then ptsToUninit (b4 + BitVec.ofNat 64 mk.seed.length) (c4 - mk.seed.length) ∗ srcBlock b4 c4 else emp) ∗
          ptsToU32 (srcElemPtr + 96#64) dq mk.index ∗ ptsTo (srcElemPtr + 100#64) dq srcPad ∗
          ptsToU64 (ab 0 + 72#64) .full outMks ∗ ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 mk.cipherKey.length) ∗
          ptsToUninit (ab 0 + 96#64) 4 ∗ ptsToU32 (ab 0 + 100#64) .full mk.index ∗
          ptsToU64 (ab 0 + 104#64) .full o_ck ∗ ClonedVecParts block o_ck mk.cipherKey ∗
          ClonedVecParts block o_mac mk.macKey ∗ ClonedVecParts block o_iv mk.iv ∗ Frame))
        (by ipm intro ⟨⟨hu, hblk, hhp⟩, _, hout, sv1, sv2, sv3, s4c, s4b, s4l, ⟨s4p, s4t⟩, sidx, spad, hab72_, hab88_, hab96_, hab100_, hab104_, hc1, hc2, hc3, hfr⟩; ipm frame!) ?_
      refine step_memcpy_call (bs := mk.seed) rfl hlen_toNat.symm (by omega) (by omega) fun mc_ret => ?_
      prog_steps_block
      have hpa_eq : pa3 - amortizedReqPhys (BitVec.ofNat 64 mk.seed.length).toNat = pa - amortizedMkClonePhys mk := by
        rw [hlen_toNat]; omega
      have hsa_eq : sa3 - amortizedReqSlots (BitVec.ofNat 64 mk.seed.length).toNat = sa - amortizedMkCloneSlots mk := by
        rw [hlen_toNat]; omega
      rw [hpa_eq, hsa_eq]
      refine AtomSep.Entails.trans ?_ (hB15 mc_ret o_ck o_mac o_iv o_seed)
      ipm intro ⟨ho_pts, s4pts', ho_blk, hheap, hout, sv1, sv2, sv3, s4c, s4b, s4l, s4tail, sidx, spad, hab72_, hab88_, hab96_, hab100_, hab104_, hc1, hc2, hc3, hfr⟩
      ipm have hsd consuming [ho_pts, ho_blk] by
        clonedVecParts_nonempty_bv hs0 (by omega) ho_ne (by omega)
      ipm have sv4 consuming [s4c, s4b, s4l, s4pts', s4tail] by pack_rustVecU8Src_pos h4a h4b hc4ne hp4
      ipm have hsrc consuming [sv1, sv2, sv3, sv4, sidx, spad] by hPackSrc srcPad hs104 hspad
      ipm frame!
  -- Cutpoint 3: IV stage (B27 when iv = [], B22 when iv ≠ [])
  have hIvStage : ∀ (rv o_ck o_mac : BitVec 64) (srcPad : List (BitVec 8)),
      srcElemPtr.toNat + 104 ≤ 2 ^ 64 → srcPad.length = 4 →
      ∀ (c3 : Nat) (b3 : BitVec 64),
      ((srcElemPtr + 48#64).toNat + 24 ≤ 2 ^ 64 ∧ mk.iv.length ≤ c3 ∧ c3 < 2 ^ 63 ∧
        b3 ≠ 0#64 ∧ b3.toNat + c3 ≤ 2 ^ 64) →
      ∀ (c4 : Nat) (b4 : BitVec 64),
      ((srcElemPtr + 72#64).toNat + 24 ≤ 2 ^ 64 ∧ mk.seed.length ≤ c4 ∧ c4 < 2 ^ 63 ∧
        b4 ≠ 0#64 ∧ b4.toNat + c4 ≤ 2 ^ 64) →
      (ptsToUninit outElem 104 ∗
        RustVecU8Own srcBlock srcElemPtr dq mk.cipherKey ∗
        RustVecU8Own srcBlock (srcElemPtr + 24#64) dq mk.macKey ∗
        ptsToU64 (srcElemPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗
        ptsToU64 (srcElemPtr + 56#64) dq b3 ∗
        ptsToU64 (srcElemPtr + 64#64) dq (BitVec.ofNat 64 mk.iv.length) ∗
        (if c3 = 0 then emp else ptsTo b3 dq mk.iv ∗
          if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 mk.iv.length) (c3 - mk.iv.length) ∗ srcBlock b3 c3 else emp) ∗
        ptsToU64 (srcElemPtr + 72#64) dq (BitVec.ofNat 64 c4) ∗
        ptsToU64 (srcElemPtr + 80#64) dq b4 ∗
        ptsToU64 (srcElemPtr + 88#64) dq (BitVec.ofNat 64 mk.seed.length) ∗
        (if c4 = 0 then emp else ptsTo b4 dq mk.seed ∗
          if dq = .full then ptsToUninit (b4 + BitVec.ofNat 64 mk.seed.length) (c4 - mk.seed.length) ∗ srcBlock b4 c4 else emp) ∗
        ptsToU32 (srcElemPtr + 96#64) dq mk.index ∗ ptsTo (srcElemPtr + 100#64) dq srcPad ∗
        ptsToU64 (ab 0 + 72#64) .full outMks ∗
        ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 mk.cipherKey.length) ∗
        ptsToUninit (ab 0 + 96#64) 4 ∗
        ptsToU32 (ab 0 + 100#64) .full mk.index ∗
        ptsToU64 (ab 0 + 104#64) .full o_ck ∗
        ClonedVecParts block o_ck mk.cipherKey ∗
        ClonedVecParts block o_mac mk.macKey ∗
        heap (pa - amortizedVecClonePhys mk.cipherKey - amortizedVecClonePhys mk.macKey)
             (sa - amortizedVecCloneSlots mk.cipherKey - amortizedVecCloneSlots mk.macKey) ∗
        Frame) ⊢
        if mk.iv.length = 0 then
          wpBlockTerm (progArch arm64V4Arch .erased chainCloneProg (chainCloneExt pl heap block dq) cfg onExit)
            .erased (chainCloneExt pl heap block dq) cfg cliRatchetChainClone_l2 ab post tailPost onExit 27
            [.int .w64 rv, .int .w64 outMks, .int .w64 o_mac, .int .w64 srcElemPtr,
             .int .w64 (ab 0 + 112#64), .int .w64 (BitVec.ofNat 64 mk.cipherKey.length),
             .int .w64 (BitVec.ofNat 64 mk.iv.length), .int .w64 (BitVec.ofNat 64 mk.macKey.length),
             .int .w64 remLen, .int .w64 doneBytes]
        else
          wpBlockTerm (progArch arm64V4Arch .erased chainCloneProg (chainCloneExt pl heap block dq) cfg onExit)
            .erased (chainCloneExt pl heap block dq) cfg cliRatchetChainClone_l2 ab post tailPost onExit 22
            [.int .w64 outMks, .int .w64 o_mac, .int .w64 srcElemPtr, .int .w64 (ab 0 + 112#64),
             .int .w64 (BitVec.ofNat 64 mk.iv.length), .int .w64 (BitVec.zeroExtend 64 mk.index),
             .int .w64 (BitVec.ofNat 64 mk.macKey.length), .int .w64 remLen, .int .w64 doneBytes] := by
    intro rv o_ck o_mac srcPad hs104 hspad c3 b3 hp3 c4 b4 hp4
    by_cases hi0 : mk.iv.length = 0
    · rw [ite_true_of hi0]
      have hnil : mk.iv = [] := List.eq_nil_of_length_eq_zero hi0
      have ⟨hp0, hss0⟩ := amVec_cost_zero hi0
      have hpa_eq : pa - amortizedVecClonePhys mk.cipherKey - amortizedVecClonePhys mk.macKey =
          pa - amortizedVecClonePhys mk.cipherKey - amortizedVecClonePhys mk.macKey - amortizedVecClonePhys mk.iv := by omega
      have hsa_eq : sa - amortizedVecCloneSlots mk.cipherKey - amortizedVecCloneSlots mk.macKey =
          sa - amortizedVecCloneSlots mk.cipherKey - amortizedVecCloneSlots mk.macKey - amortizedVecCloneSlots mk.iv := by omega
      prog_enter; prog_steps_block
      have hsd_iff := ofNat64_eq_zero_iff (n := mk.seed.length) (by omega)
      rw [hpa_eq, hsa_eq]
      wp_erased_split
      · intro hsd_eq
        have hs0 : mk.seed.length = 0 := hsd_iff.mp hsd_eq
        have hS := hSeedStage rv o_ck o_mac 1#64 (BitVec.ofNat 64 mk.cipherKey.length) srcPad hs104 hspad c4 b4 hp4
        rw [ite_true_of hs0] at hS
        refine AtomSep.Entails.trans ?_ hS
        ipm intro ⟨hout, sv1, sv2, s3c, s3b, s3l, s3d, s4c, s4b, s4l, s4d, sidx, spad, hab72_, hab88_, hab96_, hab100_, hab104_, hc1, hc2, hheap, hfr⟩
        ipm have hiv by (show emp ⊢ ClonedVecParts block 1#64 mk.iv by rw [hnil]; exact clonedVecParts_empty block)
        ipm have sv3 consuming [s3c, s3b, s3l, s3d] by pack_rustVecU8Src_off h3a h3b hp3
        ipm frame!
      · intro hsd_ne
        have hs0 : mk.seed.length ≠ 0 := fun h => by have := hsd_iff.mpr h; rw [this] at hsd_ne; cases hsd_ne
        have hS := hSeedStage rv o_ck o_mac 1#64 (BitVec.ofNat 64 mk.cipherKey.length) srcPad hs104 hspad c4 b4 hp4
        rw [ite_false_of hs0] at hS
        refine AtomSep.Entails.trans ?_ hS
        ipm intro ⟨hout, sv1, sv2, s3c, s3b, s3l, s3d, s4c, s4b, s4l, s4d, sidx, spad, hab72_, hab88_, hab96_, hab100_, hab104_, hc1, hc2, hheap, hfr⟩
        ipm have hiv by (show emp ⊢ ClonedVecParts block 1#64 mk.iv by rw [hnil]; exact clonedVecParts_empty block)
        ipm have sv3 consuming [s3c, s3b, s3l, s3d] by pack_rustVecU8Src_off h3a h3b hp3
        ipm frame!
    · rw [ite_false_of hi0]
      have hc3ne : c3 ≠ 0 := by omega
      have hlen_toNat : (BitVec.ofNat 64 mk.iv.length).toNat = mk.iv.length := ofNat64_toNat (by omega)
      have ⟨hp_am, hs_am⟩ := amVec_cost_pos (bs := mk.iv)
      set pa2 := pa - amortizedVecClonePhys mk.cipherKey - amortizedVecClonePhys mk.macKey
      set sa2 := sa - amortizedVecCloneSlots mk.cipherKey - amortizedVecCloneSlots mk.macKey
      rw [ite_false_of hc3ne]
      prog_enter; prog_steps_block
      prog_ext_call! (chainCloneExt_shim pl heap block dq) => _
      prog_steps_block
      prog_ext_call! (chainCloneExt_allocAm pl heap block dq (pa2, sa2)) => o_iv
      · rw [hlen_toNat]; refine ⟨by omega, by omega, by decide +kernel, by omega, by omega, by omega⟩
      prog_steps_block
      refine strip_alloc_pure fun ho_ne _ ho_bnd => ?_
      rw [beq_false_of_ne ho_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      refine AtomSep.Entails.trans (Q := ptsToUninit o_iv (BitVec.ofNat 64 mk.iv.length).toNat ∗ ptsTo b3 dq mk.iv ∗
        (block o_iv (BitVec.ofNat 64 mk.iv.length).toNat ∗
          heap (pa2 - amortizedReqPhys (BitVec.ofNat 64 mk.iv.length).toNat)
               (sa2 - amortizedReqSlots (BitVec.ofNat 64 mk.iv.length).toNat) ∗
          ptsToUninit outElem 104 ∗ RustVecU8Own srcBlock srcElemPtr dq mk.cipherKey ∗
          RustVecU8Own srcBlock (srcElemPtr + 24#64) dq mk.macKey ∗
          ptsToU64 (srcElemPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcElemPtr + 56#64) dq b3 ∗
          ptsToU64 (srcElemPtr + 64#64) dq (BitVec.ofNat 64 mk.iv.length) ∗
          (if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 mk.iv.length) (c3 - mk.iv.length) ∗ srcBlock b3 c3 else emp) ∗
          ptsToU64 (srcElemPtr + 72#64) dq (BitVec.ofNat 64 c4) ∗ ptsToU64 (srcElemPtr + 80#64) dq b4 ∗
          ptsToU64 (srcElemPtr + 88#64) dq (BitVec.ofNat 64 mk.seed.length) ∗
          (if c4 = 0 then emp else ptsTo b4 dq mk.seed ∗
            if dq = .full then ptsToUninit (b4 + BitVec.ofNat 64 mk.seed.length) (c4 - mk.seed.length) ∗ srcBlock b4 c4 else emp) ∗
          ptsToU32 (srcElemPtr + 96#64) dq mk.index ∗ ptsTo (srcElemPtr + 100#64) dq srcPad ∗
          ptsToU64 (ab 0 + 72#64) .full outMks ∗ ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 mk.cipherKey.length) ∗
          ptsToUninit (ab 0 + 96#64) 4 ∗ ptsToU32 (ab 0 + 100#64) .full mk.index ∗
          ptsToU64 (ab 0 + 104#64) .full o_ck ∗ ClonedVecParts block o_ck mk.cipherKey ∗
          ClonedVecParts block o_mac mk.macKey ∗ Frame))
        (by ipm intro ⟨⟨hu, hblk, hhp⟩, _, hout, sv1, sv2, s3c, s3b, s3l, ⟨s3p, s3t⟩, s4c, s4b, s4l, s4d, sidx, spad, hab72_, hab88_, hab96_, hab100_, hab104_, hc1, hc2, hfr⟩; ipm frame!) ?_
      refine step_memcpy_call (bs := mk.iv) rfl hlen_toNat.symm (by omega) (by omega) fun mc_ret => ?_
      prog_steps_block
      have hpa_eq : pa2 - amortizedReqPhys (BitVec.ofNat 64 mk.iv.length).toNat =
          pa - amortizedVecClonePhys mk.cipherKey - amortizedVecClonePhys mk.macKey - amortizedVecClonePhys mk.iv := by
        rw [hlen_toNat]; omega
      have hsa_eq : sa2 - amortizedReqSlots (BitVec.ofNat 64 mk.iv.length).toNat =
          sa - amortizedVecCloneSlots mk.cipherKey - amortizedVecCloneSlots mk.macKey - amortizedVecCloneSlots mk.iv := by
        rw [hlen_toNat]; omega
      rw [hpa_eq, hsa_eq]
      have hsd_iff := ofNat64_eq_zero_iff (n := mk.seed.length) (by omega)
      wp_erased_split
      · intro hsd_ne
        have hs0 : mk.seed.length ≠ 0 := fun h => by
          have h0 := hsd_iff.mpr h; simp [bne, h0] at hsd_ne
        have hS := hSeedStage mc_ret o_ck o_mac o_iv b3 srcPad hs104 hspad c4 b4 hp4
        rw [ite_false_of hs0] at hS
        refine AtomSep.Entails.trans ?_ hS
        ipm intro ⟨ho_pts, s3pts', ho_blk, hheap, hout, sv1, sv2, s3c, s3b, s3l, s3tail, s4c, s4b, s4l, s4d, sidx, spad, hab72_, hab88_, hab96_, hab100_, hab104_, hc1, hc2, hfr⟩
        ipm have hiv consuming [ho_pts, ho_blk] by
          clonedVecParts_nonempty_bv hi0 (by omega) ho_ne (by omega)
        ipm have sv3 consuming [s3c, s3b, s3l, s3pts', s3tail] by pack_rustVecU8Src_pos h3a h3b hc3ne hp3
        ipm frame!
      · intro hsd_eq
        have hs0 : mk.seed.length = 0 := by
          simp only [bne, Bool.not_eq_false'] at hsd_eq; exact hsd_iff.mp hsd_eq
        have hsd_nil : mk.seed = [] := List.eq_nil_of_length_eq_zero hs0
        have ⟨hs_p0, hs_s0⟩ := amVec_cost_zero hs0
        have hpa_f : pa - amortizedVecClonePhys mk.cipherKey - amortizedVecClonePhys mk.macKey -
            amortizedVecClonePhys mk.iv = pa - amortizedMkClonePhys mk := by omega
        have hsa_f : sa - amortizedVecCloneSlots mk.cipherKey - amortizedVecCloneSlots mk.macKey -
            amortizedVecCloneSlots mk.iv = sa - amortizedMkCloneSlots mk := by omega
        prog_enter; prog_steps_block
        rw [hpa_f, hsa_f]
        refine AtomSep.Entails.trans ?_ (hB15 mc_ret o_ck o_mac o_iv 1#64)
        ipm intro ⟨ho_pts, s3pts', ho_blk, hheap, hout, sv1, sv2, s3c, s3b, s3l, s3tail, s4c, s4b, s4l, s4d, sidx, spad, hab72_, hab88_, hab96_, hab100_, hab104_, hc1, hc2, hfr⟩
        ipm have hiv consuming [ho_pts, ho_blk] by
          clonedVecParts_nonempty_bv hi0 (by omega) ho_ne (by omega)
        ipm have hsd by (show emp ⊢ ClonedVecParts block 1#64 mk.seed by rw [hsd_nil]; exact clonedVecParts_empty block)
        ipm have sv3 consuming [s3c, s3b, s3l, s3pts', s3tail] by pack_rustVecU8Src_pos h3a h3b hc3ne hp3
        ipm have sv4 consuming [s4c, s4b, s4l, s4d] by pack_rustVecU8Src_off h4a h4b hp4
        ipm have hsrc consuming [sv1, sv2, sv3, sv4, sidx, spad] by hPackSrc srcPad hs104 hspad
        ipm frame!
  -- Cutpoint 4: MacKey stage (B26 when macKey = [], B20 when macKey ≠ [])
  have hMacStage : ∀ (rv o_ck u2' : BitVec 64) (srcPad : List (BitVec 8)),
      srcElemPtr.toNat + 104 ≤ 2 ^ 64 → srcPad.length = 4 →
      ∀ (c2 : Nat) (b2 : BitVec 64),
      ((srcElemPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ mk.macKey.length ≤ c2 ∧ c2 < 2 ^ 63 ∧
        b2 ≠ 0#64 ∧ b2.toNat + c2 ≤ 2 ^ 64) →
      ∀ (c3 : Nat) (b3 : BitVec 64),
      ((srcElemPtr + 48#64).toNat + 24 ≤ 2 ^ 64 ∧ mk.iv.length ≤ c3 ∧ c3 < 2 ^ 63 ∧
        b3 ≠ 0#64 ∧ b3.toNat + c3 ≤ 2 ^ 64) →
      ∀ (c4 : Nat) (b4 : BitVec 64),
      ((srcElemPtr + 72#64).toNat + 24 ≤ 2 ^ 64 ∧ mk.seed.length ≤ c4 ∧ c4 < 2 ^ 63 ∧
        b4 ≠ 0#64 ∧ b4.toNat + c4 ≤ 2 ^ 64) →
      (ptsToUninit outElem 104 ∗
        RustVecU8Own srcBlock srcElemPtr dq mk.cipherKey ∗
        ptsToU64 (srcElemPtr + 24#64) dq (BitVec.ofNat 64 c2) ∗
        ptsToU64 (srcElemPtr + 32#64) dq b2 ∗
        ptsToU64 (srcElemPtr + 40#64) dq (BitVec.ofNat 64 mk.macKey.length) ∗
        (if c2 = 0 then emp else ptsTo b2 dq mk.macKey ∗
          if dq = .full then ptsToUninit (b2 + BitVec.ofNat 64 mk.macKey.length) (c2 - mk.macKey.length) ∗ srcBlock b2 c2 else emp) ∗
        ptsToU64 (srcElemPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗
        ptsToU64 (srcElemPtr + 56#64) dq b3 ∗
        ptsToU64 (srcElemPtr + 64#64) dq (BitVec.ofNat 64 mk.iv.length) ∗
        (if c3 = 0 then emp else ptsTo b3 dq mk.iv ∗
          if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 mk.iv.length) (c3 - mk.iv.length) ∗ srcBlock b3 c3 else emp) ∗
        ptsToU64 (srcElemPtr + 72#64) dq (BitVec.ofNat 64 c4) ∗
        ptsToU64 (srcElemPtr + 80#64) dq b4 ∗
        ptsToU64 (srcElemPtr + 88#64) dq (BitVec.ofNat 64 mk.seed.length) ∗
        (if c4 = 0 then emp else ptsTo b4 dq mk.seed ∗
          if dq = .full then ptsToUninit (b4 + BitVec.ofNat 64 mk.seed.length) (c4 - mk.seed.length) ∗ srcBlock b4 c4 else emp) ∗
        ptsToU32 (srcElemPtr + 96#64) dq mk.index ∗ ptsTo (srcElemPtr + 100#64) dq srcPad ∗
        ptsToU64 (ab 0 + 72#64) .full outMks ∗
        ptsToUninit (ab 0 + 88#64) 8 ∗
        ptsToUninit (ab 0 + 96#64) 4 ∗
        ptsToUninit (ab 0 + 100#64) 4 ∗
        ptsToU64 (ab 0 + 104#64) .full o_ck ∗
        ClonedVecParts block o_ck mk.cipherKey ∗
        heap (pa - amortizedVecClonePhys mk.cipherKey) (sa - amortizedVecCloneSlots mk.cipherKey) ∗
        Frame) ⊢
        if mk.macKey.length = 0 then
          wpBlockTerm (progArch arm64V4Arch .erased chainCloneProg (chainCloneExt pl heap block dq) cfg onExit)
            .erased (chainCloneExt pl heap block dq) cfg cliRatchetChainClone_l2 ab post tailPost onExit 26
            [.int .w64 rv, .int .w64 outMks, .int .w64 srcElemPtr, .int .w64 (ab 0 + 112#64),
             .int .w64 (BitVec.ofNat 64 mk.cipherKey.length), .int .w64 (BitVec.zeroExtend 64 mk.index),
             .int .w64 (BitVec.ofNat 64 mk.macKey.length), .int .w64 remLen, .int .w64 doneBytes]
        else
          wpBlockTerm (progArch arm64V4Arch .erased chainCloneProg (chainCloneExt pl heap block dq) cfg onExit)
            .erased (chainCloneExt pl heap block dq) cfg cliRatchetChainClone_l2 ab post tailPost onExit 20
            [.int .w64 outMks, .int .w64 u2', .int .w64 srcElemPtr, .int .w64 (ab 0 + 112#64),
             .int .w64 (BitVec.ofNat 64 mk.cipherKey.length), .int .w64 (BitVec.zeroExtend 64 mk.index),
             .int .w64 (BitVec.ofNat 64 mk.macKey.length), .int .w64 remLen, .int .w64 doneBytes] := by
    intro rv o_ck u2' srcPad hs104 hspad c2 b2 hp2 c3 b3 hp3 c4 b4 hp4
    by_cases hm0 : mk.macKey.length = 0
    · rw [ite_true_of hm0]
      have hnil : mk.macKey = [] := List.eq_nil_of_length_eq_zero hm0
      have ⟨hp0, hss0⟩ := amVec_cost_zero hm0
      have hpa_eq : pa - amortizedVecClonePhys mk.cipherKey =
          pa - amortizedVecClonePhys mk.cipherKey - amortizedVecClonePhys mk.macKey := by omega
      have hsa_eq : sa - amortizedVecCloneSlots mk.cipherKey =
          sa - amortizedVecCloneSlots mk.cipherKey - amortizedVecCloneSlots mk.macKey := by omega
      prog_enter; prog_steps_block
      simp only [Val.encodeLE, Val.asInt, ↓reduceDIte]; rw [hpa_eq, hsa_eq]
      have hiv_iff := ofNat64_eq_zero_iff (n := mk.iv.length) (by omega)
      wp_erased_split
      · intro hiv_ne
        have hi0 : mk.iv.length ≠ 0 := fun h => by
          have h0 := hiv_iff.mpr h; simp [bne, h0] at hiv_ne
        have hI := hIvStage rv o_ck 1#64 srcPad hs104 hspad c3 b3 hp3 c4 b4 hp4
        rw [ite_false_of hi0] at hI
        refine AtomSep.Entails.trans ?_ hI
        ipm intro ⟨hab100_, hab88_, hout, sv1, s2c, s2b, s2l, s2d, s3c, s3b, s3l, s3d, s4c, s4b, s4l, s4d, sidx, spad, hab72_, hab96_, hab104_, hc1, hheap, hfr⟩
        ipm have hmac by (show emp ⊢ ClonedVecParts block 1#64 mk.macKey by rw [hnil]; exact clonedVecParts_empty block)
        ipm have sv2 consuming [s2c, s2b, s2l, s2d] by pack_rustVecU8Src_off h2a h2b hp2
        ipm frame!
      · intro hiv_eq
        have hi0 : mk.iv.length = 0 := by
          simp only [bne, Bool.not_eq_false'] at hiv_eq; exact hiv_iff.mp hiv_eq
        have hI := hIvStage rv o_ck 1#64 srcPad hs104 hspad c3 b3 hp3 c4 b4 hp4
        rw [ite_true_of hi0] at hI
        refine AtomSep.Entails.trans ?_ hI
        ipm intro ⟨hab100_, hab88_, hout, sv1, s2c, s2b, s2l, s2d, s3c, s3b, s3l, s3d, s4c, s4b, s4l, s4d, sidx, spad, hab72_, hab96_, hab104_, hc1, hheap, hfr⟩
        ipm have hmac by (show emp ⊢ ClonedVecParts block 1#64 mk.macKey by rw [hnil]; exact clonedVecParts_empty block)
        ipm have sv2 consuming [s2c, s2b, s2l, s2d] by pack_rustVecU8Src_off h2a h2b hp2
        ipm frame!
    · rw [ite_false_of hm0]
      have hc2ne : c2 ≠ 0 := by omega
      have hlen_toNat : (BitVec.ofNat 64 mk.macKey.length).toNat = mk.macKey.length := ofNat64_toNat (by omega)
      have ⟨hp_am, hs_am⟩ := amVec_cost_pos (bs := mk.macKey)
      set pa1 := pa - amortizedVecClonePhys mk.cipherKey
      set sa1 := sa - amortizedVecCloneSlots mk.cipherKey
      rw [ite_false_of hc2ne]
      prog_enter; prog_steps_block
      prog_ext_call! (chainCloneExt_shim pl heap block dq) => _
      prog_steps_block
      prog_ext_call! (chainCloneExt_allocAm pl heap block dq (pa1, sa1)) => o_mac
      · rw [hlen_toNat]; refine ⟨by omega, by omega, by decide +kernel, by omega, by omega, by omega⟩
      prog_steps_block
      refine strip_alloc_pure fun ho_ne _ ho_bnd => ?_
      rw [beq_false_of_ne ho_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      refine AtomSep.Entails.trans (Q := ptsToUninit o_mac (BitVec.ofNat 64 mk.macKey.length).toNat ∗ ptsTo b2 dq mk.macKey ∗
        (block o_mac (BitVec.ofNat 64 mk.macKey.length).toNat ∗
          heap (pa1 - amortizedReqPhys (BitVec.ofNat 64 mk.macKey.length).toNat)
               (sa1 - amortizedReqSlots (BitVec.ofNat 64 mk.macKey.length).toNat) ∗
          ptsToUninit outElem 104 ∗ RustVecU8Own srcBlock srcElemPtr dq mk.cipherKey ∗
          ptsToU64 (srcElemPtr + 24#64) dq (BitVec.ofNat 64 c2) ∗ ptsToU64 (srcElemPtr + 32#64) dq b2 ∗
          ptsToU64 (srcElemPtr + 40#64) dq (BitVec.ofNat 64 mk.macKey.length) ∗
          (if dq = .full then ptsToUninit (b2 + BitVec.ofNat 64 mk.macKey.length) (c2 - mk.macKey.length) ∗ srcBlock b2 c2 else emp) ∗
          ptsToU64 (srcElemPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcElemPtr + 56#64) dq b3 ∗
          ptsToU64 (srcElemPtr + 64#64) dq (BitVec.ofNat 64 mk.iv.length) ∗
          (if c3 = 0 then emp else ptsTo b3 dq mk.iv ∗
            if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 mk.iv.length) (c3 - mk.iv.length) ∗ srcBlock b3 c3 else emp) ∗
          ptsToU64 (srcElemPtr + 72#64) dq (BitVec.ofNat 64 c4) ∗ ptsToU64 (srcElemPtr + 80#64) dq b4 ∗
          ptsToU64 (srcElemPtr + 88#64) dq (BitVec.ofNat 64 mk.seed.length) ∗
          (if c4 = 0 then emp else ptsTo b4 dq mk.seed ∗
            if dq = .full then ptsToUninit (b4 + BitVec.ofNat 64 mk.seed.length) (c4 - mk.seed.length) ∗ srcBlock b4 c4 else emp) ∗
          ptsToU32 (srcElemPtr + 96#64) dq mk.index ∗ ptsTo (srcElemPtr + 100#64) dq srcPad ∗
          ptsToU64 (ab 0 + 72#64) .full outMks ∗ ptsToUninit (ab 0 + 88#64) 8 ∗
          ptsToUninit (ab 0 + 96#64) 4 ∗ ptsToUninit (ab 0 + 100#64) 4 ∗
          ptsToU64 (ab 0 + 104#64) .full o_ck ∗ ClonedVecParts block o_ck mk.cipherKey ∗ Frame))
        (by ipm intro ⟨⟨hu, hblk, hhp⟩, _, hout, sv1, s2c, s2b, s2l, ⟨s2p, s2t⟩, s3c, s3b, s3l, s3d, s4c, s4b, s4l, s4d, sidx, spad, hab72_, hab88_, hab96_, hab100_, hab104_, hc1, hfr⟩; ipm frame!) ?_
      refine step_memcpy_call (bs := mk.macKey) rfl hlen_toNat.symm (by omega) (by omega) fun mc_ret => ?_
      prog_steps_block
      simp only [Val.encodeLE, Val.asInt, ↓reduceDIte]
      have hpa_eq : pa1 - amortizedReqPhys (BitVec.ofNat 64 mk.macKey.length).toNat =
          pa - amortizedVecClonePhys mk.cipherKey - amortizedVecClonePhys mk.macKey := by
        rw [hlen_toNat]; omega
      have hsa_eq : sa1 - amortizedReqSlots (BitVec.ofNat 64 mk.macKey.length).toNat =
          sa - amortizedVecCloneSlots mk.cipherKey - amortizedVecCloneSlots mk.macKey := by
        rw [hlen_toNat]; omega
      rw [hpa_eq, hsa_eq]
      have hiv_iff := ofNat64_eq_zero_iff (n := mk.iv.length) (by omega)
      wp_erased_split
      · intro hiv_eq
        have hi0 : mk.iv.length = 0 := hiv_iff.mp hiv_eq
        have hI := hIvStage mc_ret o_ck o_mac srcPad hs104 hspad c3 b3 hp3 c4 b4 hp4
        rw [ite_true_of hi0] at hI
        refine AtomSep.Entails.trans ?_ hI
        ipm intro ⟨hab100_, hab88_, ho_pts, s2pts', ho_blk, hheap, hout, sv1, s2c, s2b, s2l, s2tail, s3c, s3b, s3l, s3d, s4c, s4b, s4l, s4d, sidx, spad, hab72_, hab96_, hab104_, hc1, hfr⟩
        ipm have hmac consuming [ho_pts, ho_blk] by
          clonedVecParts_nonempty_bv hm0 (by omega) ho_ne (by omega)
        ipm have sv2 consuming [s2c, s2b, s2l, s2pts', s2tail] by pack_rustVecU8Src_pos h2a h2b hc2ne hp2
        ipm frame!
      · intro hiv_ne
        have hi0 : mk.iv.length ≠ 0 := fun h => by have := hiv_iff.mpr h; rw [this] at hiv_ne; cases hiv_ne
        have hI := hIvStage mc_ret o_ck o_mac srcPad hs104 hspad c3 b3 hp3 c4 b4 hp4
        rw [ite_false_of hi0] at hI
        refine AtomSep.Entails.trans ?_ hI
        ipm intro ⟨hab100_, hab88_, ho_pts, s2pts', ho_blk, hheap, hout, sv1, s2c, s2b, s2l, s2tail, s3c, s3b, s3l, s3d, s4c, s4b, s4l, s4d, sidx, spad, hab72_, hab96_, hab104_, hc1, hfr⟩
        ipm have hmac consuming [ho_pts, ho_blk] by
          clonedVecParts_nonempty_bv hm0 (by omega) ho_ne (by omega)
        ipm have sv2 consuming [s2c, s2b, s2l, s2pts', s2tail] by pack_rustVecU8Src_pos h2a h2b hc2ne hp2
        ipm frame!
  -- Entry B17: unpack src mk + ab88 once (right-associated, zero `ipm exit`!)
  have hUnpackAll : (ptsToUninit outElem 104 ∗ ProtoMessageKeyOwn srcBlock srcElemPtr dq mk ∗
      ptsToU64 (ab 0 + 72#64) .full outMks ∗ ptsToUninit (ab 0 + 88#64) 24 ∗ heap pa sa ∗ Frame) ⊢
      ∃ₛ srcPad : List (BitVec 8), ∃ₛ c1 : Nat, ∃ₛ b1 : BitVec 64, ∃ₛ c2 : Nat, ∃ₛ b2 : BitVec 64,
      ∃ₛ c3 : Nat, ∃ₛ b3 : BitVec 64, ∃ₛ c4 : Nat, ∃ₛ b4 : BitVec 64,
      ⌜(srcElemPtr.toNat + 104 ≤ 2 ^ 64 ∧ srcPad.length = 4) ∧
        (srcElemPtr.toNat + 24 ≤ 2 ^ 64 ∧ mk.cipherKey.length ≤ c1 ∧ c1 < 2 ^ 63 ∧ b1 ≠ 0#64 ∧ b1.toNat + c1 ≤ 2 ^ 64) ∧
        ((srcElemPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ mk.macKey.length ≤ c2 ∧ c2 < 2 ^ 63 ∧ b2 ≠ 0#64 ∧ b2.toNat + c2 ≤ 2 ^ 64) ∧
        ((srcElemPtr + 48#64).toNat + 24 ≤ 2 ^ 64 ∧ mk.iv.length ≤ c3 ∧ c3 < 2 ^ 63 ∧ b3 ≠ 0#64 ∧ b3.toNat + c3 ≤ 2 ^ 64) ∧
        ((srcElemPtr + 72#64).toNat + 24 ≤ 2 ^ 64 ∧ mk.seed.length ≤ c4 ∧ c4 < 2 ^ 63 ∧ b4 ≠ 0#64 ∧ b4.toNat + c4 ≤ 2 ^ 64)⌝ ∗
      (ptsToUninit outElem 104 ∗
        ptsToU64 srcElemPtr dq (BitVec.ofNat 64 c1) ∗ ptsToU64 (srcElemPtr + 8#64) dq b1 ∗
        ptsToU64 (srcElemPtr + 16#64) dq (BitVec.ofNat 64 mk.cipherKey.length) ∗
        (if c1 = 0 then emp else ptsTo b1 dq mk.cipherKey ∗
          if dq = .full then ptsToUninit (b1 + BitVec.ofNat 64 mk.cipherKey.length) (c1 - mk.cipherKey.length) ∗ srcBlock b1 c1 else emp) ∗
        ptsToU64 (srcElemPtr + 24#64) dq (BitVec.ofNat 64 c2) ∗ ptsToU64 (srcElemPtr + 32#64) dq b2 ∗
        ptsToU64 (srcElemPtr + 40#64) dq (BitVec.ofNat 64 mk.macKey.length) ∗
        (if c2 = 0 then emp else ptsTo b2 dq mk.macKey ∗
          if dq = .full then ptsToUninit (b2 + BitVec.ofNat 64 mk.macKey.length) (c2 - mk.macKey.length) ∗ srcBlock b2 c2 else emp) ∗
        ptsToU64 (srcElemPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcElemPtr + 56#64) dq b3 ∗
        ptsToU64 (srcElemPtr + 64#64) dq (BitVec.ofNat 64 mk.iv.length) ∗
        (if c3 = 0 then emp else ptsTo b3 dq mk.iv ∗
          if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 mk.iv.length) (c3 - mk.iv.length) ∗ srcBlock b3 c3 else emp) ∗
        ptsToU64 (srcElemPtr + 72#64) dq (BitVec.ofNat 64 c4) ∗ ptsToU64 (srcElemPtr + 80#64) dq b4 ∗
        ptsToU64 (srcElemPtr + 88#64) dq (BitVec.ofNat 64 mk.seed.length) ∗
        (if c4 = 0 then emp else ptsTo b4 dq mk.seed ∗
          if dq = .full then ptsToUninit (b4 + BitVec.ofNat 64 mk.seed.length) (c4 - mk.seed.length) ∗ srcBlock b4 c4 else emp) ∗
        ptsToU32 (srcElemPtr + 96#64) dq mk.index ∗ ptsTo (srcElemPtr + 100#64) dq srcPad ∗
        ptsToU64 (ab 0 + 72#64) .full outMks ∗
        ptsToUninit (ab 0 + 88#64) 8 ∗ ptsToUninit (ab 0 + 96#64) 4 ∗
        ptsToUninit (ab 0 + 100#64) 4 ∗ ptsToUninit (ab 0 + 104#64) 8 ∗
        heap pa sa ∗ Frame) := by
    ipm intro ⟨hout, hsrc, hab72_, hab88_24, hheap, hfr⟩
    ipm have ⟨hab88_, hab96_, hab100_, hab104_⟩ consuming hab88_24 by split_uninit_ab88 (ab 0)
    ipm have ⟨srcPad, pure hsrcP, sv1, sv2, sv3, sv4, sidx, spad⟩ consuming hsrc by
      (AtomSep.Entails.refl (ProtoMessageKeyOwn srcBlock srcElemPtr dq mk))
    ipm have ⟨c1, b1, pure hp1, s1c, s1b, s1l, s1d⟩ consuming sv1 by
      (AtomSep.Entails.refl (RustVecU8Own srcBlock srcElemPtr dq mk.cipherKey))
    ipm have ⟨c2, b2, pure hp2, s2c, s2b, s2l, s2d⟩ consuming sv2 by unpack_rustVecU8Src_off h2a h2b
    ipm have ⟨c3, b3, pure hp3, s3c, s3b, s3l, s3d⟩ consuming sv3 by unpack_rustVecU8Src_off h3a h3b
    ipm have ⟨c4, b4, pure hp4, s4c, s4b, s4l, s4d⟩ consuming sv4 by unpack_rustVecU8Src_off h4a h4b
    ipm goal exists srcPad; ipm goal exists c1; ipm goal exists b1
    ipm goal exists c2; ipm goal exists b2; ipm goal exists c3; ipm goal exists b3
    ipm goal exists c4; ipm goal exists b4
    ipm goal split left []; · ipm goal pure; exact ⟨hsrcP, hp1, hp2, hp3, hp4⟩
    ipm frame!
  refine AtomSep.Entails.trans hUnpackAll ?_
  refine AtomSep.sepExists_elim fun srcPad => AtomSep.sepExists_elim fun c1 =>
    AtomSep.sepExists_elim fun b1 => AtomSep.sepExists_elim fun c2 =>
    AtomSep.sepExists_elim fun b2 => AtomSep.sepExists_elim fun c3 =>
    AtomSep.sepExists_elim fun b3 => AtomSep.sepExists_elim fun c4 =>
    AtomSep.sepExists_elim fun b4 =>
    AtomSep.pure_sepConj_elim_left fun ⟨⟨hs104, hspad⟩, hp1, hp2, hp3, hp4⟩ => ?_
  prog_enter; prog_steps_block
  have hck_iff := ofNat64_eq_zero_iff (n := mk.cipherKey.length) (by omega)
  have hmac_iff := ofNat64_eq_zero_iff (n := mk.macKey.length) (by omega)
  wp_erased_split
  · intro hck_eq
    have hc0 : mk.cipherKey.length = 0 := hck_iff.mp hck_eq
    have hnil : mk.cipherKey = [] := List.eq_nil_of_length_eq_zero hc0
    have ⟨hp0, hss0⟩ := amVec_cost_zero hc0
    have hpa_eq : pa = pa - amortizedVecClonePhys mk.cipherKey := by omega
    have hsa_eq : sa = sa - amortizedVecCloneSlots mk.cipherKey := by omega
    prog_enter; prog_steps_block
    dsimp only [Val.encodeLE, Val.asInt]; rw [hpa_eq, hsa_eq]
    wp_erased_split
    · intro hmac_ne
      have hm0 : mk.macKey.length ≠ 0 := fun h => by
        have h0 := hmac_iff.mpr h; simp [bne, h0] at hmac_ne
      have hM := hMacStage retV 1#64 u2 srcPad hs104 hspad c2 b2 hp2 c3 b3 hp3 c4 b4 hp4
      rw [ite_false_of hm0] at hM
      refine AtomSep.Entails.trans ?_ hM
      ipm intro ⟨hab104_, hout, s1c, s1b, s1l, s1d, s2c, s2b, s2l, s2d, s3c, s3b, s3l, s3d, s4c, s4b, s4l, s4d, sidx, spad, hab72_, hab88_, hab96_, hab100_, hheap, hfr⟩
      ipm have hck by (show emp ⊢ ClonedVecParts block 1#64 mk.cipherKey by rw [hnil]; exact clonedVecParts_empty block)
      ipm have sv1 consuming [s1c, s1b, s1l, s1d] by pack_rustVecU8Src hp1
      ipm frame!
    · intro hmac_eq
      have hm0 : mk.macKey.length = 0 := by
        simp only [bne, Bool.not_eq_false'] at hmac_eq; exact hmac_iff.mp hmac_eq
      have hM := hMacStage retV 1#64 u2 srcPad hs104 hspad c2 b2 hp2 c3 b3 hp3 c4 b4 hp4
      rw [ite_true_of hm0] at hM
      refine AtomSep.Entails.trans ?_ hM
      ipm intro ⟨hab104_, hout, s1c, s1b, s1l, s1d, s2c, s2b, s2l, s2d, s3c, s3b, s3l, s3d, s4c, s4b, s4l, s4d, sidx, spad, hab72_, hab88_, hab96_, hab100_, hheap, hfr⟩
      ipm have hck by (show emp ⊢ ClonedVecParts block 1#64 mk.cipherKey by rw [hnil]; exact clonedVecParts_empty block)
      ipm have sv1 consuming [s1c, s1b, s1l, s1d] by pack_rustVecU8Src hp1
      ipm frame!
  · intro hck_ne
    have hc0 : mk.cipherKey.length ≠ 0 := fun h => by have := hck_iff.mpr h; rw [this] at hck_ne; cases hck_ne
    have hc1ne : c1 ≠ 0 := by omega
    have hlen_toNat : (BitVec.ofNat 64 mk.cipherKey.length).toNat = mk.cipherKey.length := ofNat64_toNat (by omega)
    have ⟨hp_am, hs_am⟩ := amVec_cost_pos (bs := mk.cipherKey)
    rw [ite_false_of hc1ne]
    prog_enter; prog_steps_block
    prog_ext_call! (chainCloneExt_shim pl heap block dq) => _
    prog_steps_block
    prog_ext_call! (chainCloneExt_allocAm pl heap block dq (pa, sa)) => o_ck
    · rw [hlen_toNat]; refine ⟨by omega, by omega, by decide +kernel, by omega, by omega, by omega⟩
    prog_steps_block
    refine strip_alloc_pure fun ho_ne _ ho_bnd => ?_
    rw [beq_false_of_ne ho_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    refine AtomSep.Entails.trans (Q := ptsToUninit o_ck (BitVec.ofNat 64 mk.cipherKey.length).toNat ∗ ptsTo b1 dq mk.cipherKey ∗
      (block o_ck (BitVec.ofNat 64 mk.cipherKey.length).toNat ∗
        heap (pa - amortizedReqPhys (BitVec.ofNat 64 mk.cipherKey.length).toNat)
             (sa - amortizedReqSlots (BitVec.ofNat 64 mk.cipherKey.length).toNat) ∗
        ptsToUninit outElem 104 ∗
        ptsToU64 srcElemPtr dq (BitVec.ofNat 64 c1) ∗ ptsToU64 (srcElemPtr + 8#64) dq b1 ∗
        ptsToU64 (srcElemPtr + 16#64) dq (BitVec.ofNat 64 mk.cipherKey.length) ∗
        (if dq = .full then ptsToUninit (b1 + BitVec.ofNat 64 mk.cipherKey.length) (c1 - mk.cipherKey.length) ∗ srcBlock b1 c1 else emp) ∗
        ptsToU64 (srcElemPtr + 24#64) dq (BitVec.ofNat 64 c2) ∗ ptsToU64 (srcElemPtr + 32#64) dq b2 ∗
        ptsToU64 (srcElemPtr + 40#64) dq (BitVec.ofNat 64 mk.macKey.length) ∗
        (if c2 = 0 then emp else ptsTo b2 dq mk.macKey ∗
          if dq = .full then ptsToUninit (b2 + BitVec.ofNat 64 mk.macKey.length) (c2 - mk.macKey.length) ∗ srcBlock b2 c2 else emp) ∗
        ptsToU64 (srcElemPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcElemPtr + 56#64) dq b3 ∗
        ptsToU64 (srcElemPtr + 64#64) dq (BitVec.ofNat 64 mk.iv.length) ∗
        (if c3 = 0 then emp else ptsTo b3 dq mk.iv ∗
          if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 mk.iv.length) (c3 - mk.iv.length) ∗ srcBlock b3 c3 else emp) ∗
        ptsToU64 (srcElemPtr + 72#64) dq (BitVec.ofNat 64 c4) ∗ ptsToU64 (srcElemPtr + 80#64) dq b4 ∗
        ptsToU64 (srcElemPtr + 88#64) dq (BitVec.ofNat 64 mk.seed.length) ∗
        (if c4 = 0 then emp else ptsTo b4 dq mk.seed ∗
          if dq = .full then ptsToUninit (b4 + BitVec.ofNat 64 mk.seed.length) (c4 - mk.seed.length) ∗ srcBlock b4 c4 else emp) ∗
        ptsToU32 (srcElemPtr + 96#64) dq mk.index ∗ ptsTo (srcElemPtr + 100#64) dq srcPad ∗
        ptsToU64 (ab 0 + 72#64) .full outMks ∗ ptsToUninit (ab 0 + 88#64) 8 ∗
        ptsToUninit (ab 0 + 96#64) 4 ∗ ptsToUninit (ab 0 + 100#64) 4 ∗
        ptsToUninit (ab 0 + 104#64) 8 ∗ Frame))
      (by ipm intro ⟨⟨hu, hblk, hhp⟩, _, hout, s1c, s1b, s1l, ⟨s1p, s1t⟩, s2c, s2b, s2l, s2d, s3c, s3b, s3l, s3d, s4c, s4b, s4l, s4d, sidx, spad, hab72_, hab88_, hab96_, hab100_, hab104_, hfr⟩; ipm frame!) ?_
    refine step_memcpy_call (bs := mk.cipherKey) rfl hlen_toNat.symm (by omega) (by omega) fun mc_ret => ?_
    prog_steps_block
    dsimp only [Val.encodeLE, Val.asInt]
    have hpa_eq : pa - amortizedReqPhys (BitVec.ofNat 64 mk.cipherKey.length).toNat =
        pa - amortizedVecClonePhys mk.cipherKey := by rw [hlen_toNat]; omega
    have hsa_eq : sa - amortizedReqSlots (BitVec.ofNat 64 mk.cipherKey.length).toNat =
        sa - amortizedVecCloneSlots mk.cipherKey := by rw [hlen_toNat]; omega
    rw [hpa_eq, hsa_eq]
    wp_erased_split
    · intro hmac_eq
      have hm0 : mk.macKey.length = 0 := hmac_iff.mp hmac_eq
      have hM := hMacStage mc_ret o_ck u2 srcPad hs104 hspad c2 b2 hp2 c3 b3 hp3 c4 b4 hp4
      rw [ite_true_of hm0] at hM
      refine AtomSep.Entails.trans ?_ hM
      ipm intro ⟨hab104_, ho_pts, s1pts', ho_blk, hheap, hout, s1c, s1b, s1l, s1tail, s2c, s2b, s2l, s2d, s3c, s3b, s3l, s3d, s4c, s4b, s4l, s4d, sidx, spad, hab72_, hab88_, hab96_, hab100_, hfr⟩
      ipm have hck consuming [ho_pts, ho_blk] by
        clonedVecParts_nonempty_bv hc0 (by omega) ho_ne (by omega)
      ipm have sv1 consuming [s1c, s1b, s1l, s1pts', s1tail] by pack_rustVecU8Src_pos rfl rfl hc1ne hp1
      ipm frame!
    · intro hmac_ne
      have hm0 : mk.macKey.length ≠ 0 := fun h => by have := hmac_iff.mpr h; rw [this] at hmac_ne; cases hmac_ne
      have hM := hMacStage mc_ret o_ck u2 srcPad hs104 hspad c2 b2 hp2 c3 b3 hp3 c4 b4 hp4
      rw [ite_false_of hm0] at hM
      refine AtomSep.Entails.trans ?_ hM
      ipm intro ⟨hab104_, ho_pts, s1pts', ho_blk, hheap, hout, s1c, s1b, s1l, s1tail, s2c, s2b, s2l, s2d, s3c, s3b, s3l, s3d, s4c, s4b, s4l, s4d, sidx, spad, hab72_, hab88_, hab96_, hab100_, hfr⟩
      ipm have hck consuming [ho_pts, ho_blk] by
        clonedVecParts_nonempty_bv hc0 (by omega) ho_ne (by omega)
      ipm have sv1 consuming [s1c, s1b, s1l, s1pts', s1tail] by pack_rustVecU8Src_pos rfl rfl hc1ne hp1
      ipm frame!

/-- Loop induction for `B16 → B17..B15 → B16 / B30` cloning a nonempty suffix `rem` of `messageKeys`. -/
private theorem chain_clone_mk_loop_wp
    {pl : LinkPlacement} {heap : Nat → Nat → SepProp} {block srcBlock : BitVec 64 → Nat → SepProp}
    {dq : Dfrac} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {outMks : BitVec 64} {totalLen : Nat}
    (htotal : 104 * totalLen < 2 ^ 63)
    (houtTot : outMks.toNat + 104 * totalLen ≤ 2 ^ 64) :
    ∀ (rem : List ProtoMessageKeyData) (doneCount : Nat)
      (retV u2 srcElem : BitVec 64) (pa sa : Nat) (abScr Frame : SepProp),
    rem ≠ [] →
    doneCount + rem.length = totalLen →
    (∀ mk ∈ rem, ProtoMessageKeyCloneBounded mk) →
    amortizedMkSliceClonePhys rem ≤ pa →
    amortizedMkSliceCloneSlots rem ≤ sa →
    (abScr ⊢ |==> ptsToUninit (ab 0 + 88#64) 24) →
    (∀ (retV' : BitVec 64) {abScr' : SepProp},
      (abScr' ⊢ |==> ptsToUninit (ab 0 + 88#64) 24) →
      (ProtoMessageKeySliceOwn block (outMks + BitVec.ofNat 64 (104 * doneCount)) .full rem ∗
        ProtoMessageKeySliceOwn srcBlock srcElem dq rem ∗
        ptsToU64 (ab 0 + 72#64) .full outMks ∗
        ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (104 * totalLen)) ∗
        abScr' ∗
        heap (pa - amortizedMkSliceClonePhys rem) (sa - amortizedMkSliceCloneSlots rem) ∗ Frame) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased chainCloneProg (chainCloneExt pl heap block dq) cfg onExit)
        .erased (chainCloneExt pl heap block dq) cfg cliRatchetChainClone_l2 ab post tailPost onExit 30
        [.int .w64 retV', .int .w64 outMks, .int .w64 (ab 0 + 112#64)]) →
    (ptsToUninit (outMks + BitVec.ofNat 64 (104 * doneCount)) (104 * rem.length) ∗
      ProtoMessageKeySliceOwn srcBlock srcElem dq rem ∗
      ptsToU64 (ab 0 + 72#64) .full outMks ∗
      ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (104 * totalLen)) ∗
      abScr ∗ heap pa sa ∗ Frame) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased chainCloneProg (chainCloneExt pl heap block dq) cfg onExit)
      .erased (chainCloneExt pl heap block dq) cfg cliRatchetChainClone_l2 ab post tailPost onExit 16
      [.int .w64 retV, .int .w64 outMks, .int .w64 u2, .int .w64 srcElem,
       .int .w64 (ab 0 + 112#64), .int .w64 (BitVec.ofNat 64 rem.length),
       .int .w64 (BitVec.ofNat 64 (104 * doneCount))] := by
  intro rem
  induction rem with
  | nil => intro _ _ _ _ _ _ _ _ hne; exact (hne rfl).elim
  | cons mk rest ih =>
    intro doneCount retV u2 srcElem pa sa abScr Frame _ hsum hbdd hpa hsa habScr hB30
    have hab80 : ab 0 + 112#64 + 18446744073709551584#64 = ab 0 + 80#64 := by bv_omega
    have hdone_lt : 104 * doneCount < 104 * totalLen := by simp only [List.length_cons] at hsum; omega
    have hne_tot : BitVec.ofNat 64 (104 * totalLen) ≠ BitVec.ofNat 64 (104 * doneCount) := by
      intro h; have := congrArg BitVec.toNat h
      rw [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at this; omega
    have hmkBdd : ProtoMessageKeyCloneBounded mk := hbdd mk List.mem_cons_self
    have hrestBdd : ∀ m ∈ rest, ProtoMessageKeyCloneBounded m :=
      fun m hm => hbdd m (List.mem_cons_of_mem mk hm)
    have hpa_split : amortizedMkSliceClonePhys (mk :: rest) =
        amortizedMkClonePhys mk + amortizedMkSliceClonePhys rest := rfl
    have hsa_split : amortizedMkSliceCloneSlots (mk :: rest) =
        amortizedMkCloneSlots mk + amortizedMkSliceCloneSlots rest := rfl
    have hout_elem_toNat : (outMks + BitVec.ofNat 64 (104 * doneCount)).toNat =
        outMks.toNat + 104 * doneCount := by
      have h1 : (BitVec.ofNat 64 (104 * doneCount)).toNat = 104 * doneCount := ofNat64_toNat (by omega)
      rw [BitVec.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
    have hout104 : (outMks + BitVec.ofNat 64 (104 * doneCount)).toNat + 104 ≤ 2 ^ 64 := by
      simp only [List.length_cons] at hsum; omega
    prog_enter
    repeat prog_pure
    ipm intro ⟨houtAll, hsrcAll, hab72_, hab80_, hscr, hheap, hfr⟩
    ipm have hscr consuming hscr by habScr
    ipm update hscr from hyp hscr
    ipm exit
    prog_steps_block
    rw [beq_false_of_ne hne_tot]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hsplit_len : 104 * (mk :: rest).length = 104 + 104 * rest.length := by
      simp only [List.length_cons]; omega
    have hsplit_uninit :
        ptsToUninit (outMks + BitVec.ofNat 64 (104 * doneCount)) (104 * (mk :: rest).length) ⊢
          ptsToUninit (outMks + BitVec.ofNat 64 (104 * doneCount)) 104 ∗
          ptsToUninit (outMks + BitVec.ofNat 64 (104 * doneCount) + 104#64) (104 * rest.length) := by
      rw [hsplit_len, AtomSep.ptsToUninit_split (outMks + BitVec.ofNat 64 (104 * doneCount)) 104 (104 * rest.length) (by omega)]
      exact AtomSep.Entails.refl _
    have hIter := chain_clone_mk_iter_wp (pl := pl) (heap := heap) (block := block) (srcBlock := srcBlock)
      (dq := dq) (cfg := cfg) (onExit := onExit) (ab := ab) (post := post) (tailPost := tailPost)
      (retV := retV) (outMks := outMks) (u2 := u2) (srcElemPtr := srcElem)
      (remLen := BitVec.ofNat 64 (mk :: rest).length)
      (doneBytes := BitVec.ofNat 64 (104 * doneCount))
      (mk := mk) (pa := pa) (sa := sa)
      (Frame := ptsToUninit (outMks + BitVec.ofNat 64 (104 * doneCount) + 104#64) (104 * rest.length) ∗
        ProtoMessageKeySliceOwn srcBlock (srcElem + 104#64) dq rest ∗
        ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (104 * totalLen)) ∗ Frame)
      hout104 hmkBdd (by omega) (by omega) (by
        intro retV' o_mac' abScr' habScr'
        cases rest with
        | nil =>
          have heq1 : (BitVec.ofNat 64 ([mk].length) == 1#64) = true := by
            simp only [List.length_cons, List.length_nil]; decide +kernel
          rw [heq1]; simp only [↓reduceIte]
          have hpa_end : pa - amortizedMkClonePhys mk = pa - amortizedMkSliceClonePhys [mk] := by
            simp [amortizedMkSliceClonePhys]
          have hsa_end : sa - amortizedMkCloneSlots mk = sa - amortizedMkSliceCloneSlots [mk] := by
            simp [amortizedMkSliceCloneSlots]
          rw [hpa_end, hsa_end]
          refine AtomSep.Entails.trans ?_ (hB30 retV' habScr')
          ipm intro ⟨houtMk, hsrcMk, hab72', habScr_, hhp, houtNil, hsrcNil, hab80', hfr'⟩
          ipm have hOutSlice consuming houtMk by (show ProtoMessageKeyOwn block (outMks + BitVec.ofNat 64 (104 * doneCount)) .full mk ⊢
              ProtoMessageKeySliceOwn block (outMks + BitVec.ofNat 64 (104 * doneCount)) .full [mk] by
            rw [protoMessageKeySliceOwn_cons, protoMessageKeySliceOwn_nil, AtomSep.sepConj_emp]; exact AtomSep.Entails.refl _)
          ipm have hSrcSlice consuming hsrcMk by (show ProtoMessageKeyOwn srcBlock srcElem dq mk ⊢
              ProtoMessageKeySliceOwn srcBlock srcElem dq [mk] by
            rw [protoMessageKeySliceOwn_cons, protoMessageKeySliceOwn_nil, AtomSep.sepConj_emp]; exact AtomSep.Entails.refl _)
          ipm frame!
        | cons mk' rest' =>
          have hne1 : BitVec.ofNat 64 (mk :: mk' :: rest').length ≠ 1#64 := by
            intro h; have := congrArg BitVec.toNat h
            simp only [List.length_cons] at this hsum
            rw [ofNat64_toNat (by omega)] at this; change rest'.length + 1 + 1 = 1 at this; omega
          rw [beq_false_of_ne hne1]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hrem_sub : BitVec.ofNat 64 (mk :: mk' :: rest').length - 1#64 =
              BitVec.ofNat 64 (mk' :: rest').length := by
            apply BitVec.eq_of_toNat_eq
            simp only [List.length_cons, BitVec.toNat_sub, BitVec.toNat_ofNat] at hsum ⊢
            omega
          have hdone_add : BitVec.ofNat 64 (104 * doneCount) + 104#64 =
              BitVec.ofNat 64 (104 * (doneCount + 1)) := by
            apply BitVec.eq_of_toNat_eq
            simp only [List.length_cons, BitVec.toNat_add, BitVec.toNat_ofNat] at hsum ⊢
            omega
          have hout_next : outMks + BitVec.ofNat 64 (104 * doneCount) + 104#64 =
              outMks + BitVec.ofNat 64 (104 * (doneCount + 1)) := by
            rw [BitVec.add_assoc, hdone_add]
          rw [hrem_sub, hdone_add]
          have hIH := ih (doneCount + 1) retV' o_mac' (srcElem + 104#64)
            (pa - amortizedMkClonePhys mk) (sa - amortizedMkCloneSlots mk) abScr'
            (ProtoMessageKeyOwn block (outMks + BitVec.ofNat 64 (104 * doneCount)) .full mk ∗
             ProtoMessageKeyOwn srcBlock srcElem dq mk ∗ Frame)
            (List.cons_ne_nil _ _) (by simp only [List.length_cons] at hsum ⊢; omega)
            hrestBdd (by omega) (by omega) habScr' (by
              intro retV'' abScr'' habScr''
              have hpa_f : pa - amortizedMkClonePhys mk - amortizedMkSliceClonePhys (mk' :: rest') =
                  pa - amortizedMkSliceClonePhys (mk :: mk' :: rest') := by
                simp only [amortizedMkSliceClonePhys]; omega
              have hsa_f : sa - amortizedMkCloneSlots mk - amortizedMkSliceCloneSlots (mk' :: rest') =
                  sa - amortizedMkSliceCloneSlots (mk :: mk' :: rest') := by
                simp only [amortizedMkSliceCloneSlots]; omega
              rw [hpa_f, hsa_f]
              refine AtomSep.Entails.trans ?_ (hB30 retV'' habScr'')
              ipm intro ⟨houtTail, hsrcTail, hab72'', hab80'', habScr_, hhp'', houtHd, hsrcHd, hfr''⟩
              ipm have hOutAll consuming [houtHd, houtTail] by (show
                  ProtoMessageKeyOwn block (outMks + BitVec.ofNat 64 (104 * doneCount)) .full mk ∗
                  ProtoMessageKeySliceOwn block (outMks + BitVec.ofNat 64 (104 * (doneCount + 1))) .full (mk' :: rest') ⊢
                  ProtoMessageKeySliceOwn block (outMks + BitVec.ofNat 64 (104 * doneCount)) .full (mk :: mk' :: rest') by
                rw [protoMessageKeySliceOwn_cons (mks := mk' :: rest'), hout_next]; exact AtomSep.Entails.refl _)
              ipm have hSrcAll consuming [hsrcHd, hsrcTail] by (show
                  ProtoMessageKeyOwn srcBlock srcElem dq mk ∗
                  ProtoMessageKeySliceOwn srcBlock (srcElem + 104#64) dq (mk' :: rest') ⊢
                  ProtoMessageKeySliceOwn srcBlock srcElem dq (mk :: mk' :: rest') by
                rw [protoMessageKeySliceOwn_cons]; exact AtomSep.Entails.refl _)
              ipm frame!)
          refine AtomSep.Entails.trans ?_ hIH
          rw [hout_next]
          ipm intro ⟨houtHd, hsrcHd, hab72', habScr_, hhp', houtTail, hsrcTail, hab80', hfr'⟩
          ipm frame!)
    refine AtomSep.Entails.trans ?_ hIter
    ipm intro ⟨_, ⟨⟨⟨⟨⟨⟨houtAll, hsrcAll⟩, hab72_⟩, hab80_⟩, hheap⟩, hfr⟩, hscr⟩⟩
    ipm have ⟨houtHd, houtTail⟩ consuming houtAll by hsplit_uninit
    ipm have ⟨hsrcHd, hsrcTail⟩ consuming hsrcAll by (show
        ProtoMessageKeySliceOwn srcBlock srcElem dq (mk :: rest) ⊢
        ProtoMessageKeyOwn srcBlock srcElem dq mk ∗ ProtoMessageKeySliceOwn srcBlock (srcElem + 104#64) dq rest by
      rw [protoMessageKeySliceOwn_cons]; exact AtomSep.Entails.refl _)
    ipm frame!

/-- Stage 4 (`B12 → B13 → B16 → B30 → B33`): nonempty `messageKeys` allocation and clone loop. -/
private theorem chain_clone_b12_wp
    {pl : LinkPlacement} {heap : Nat → Nat → SepProp} {block srcBlock : BitVec 64 → Nat → SepProp}
    {dq : Dfrac} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    {sretPtr srcPtr : BitVec 64} {ch : ProtoChainData} {pa3 sa3 paF saF : Nat}
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hsrc104 : srcPtr.toNat + 104 ≤ 2 ^ 64)
    (hbdd : ProtoChainCloneBounded ch)
    (hmks_ne : ch.messageKeys.length ≠ 0)
    (hpa3 : amortizedVecMkClonePhys ch.messageKeys ≤ pa3)
    (hsa3 : amortizedVecMkCloneSlots ch.messageKeys ≤ sa3)
    (hpaF : pa3 - amortizedVecMkClonePhys ch.messageKeys = paF)
    (hsaF : sa3 - amortizedVecMkCloneSlots ch.messageKeys = saF)
    (c3 : Nat) (b3 : BitVec 64)
    (hp3 : (srcPtr + 48#64).toNat + 24 ≤ 2 ^ 64 ∧ ch.messageKeys.length ≤ c3 ∧ c3 < 2 ^ 63 ∧
      104 * c3 < 2 ^ 63 ∧ b3 ≠ 0#64 ∧ b3.toNat % 8 = 0 ∧ b3.toNat + 104 * c3 ≤ 2 ^ 64)
    (o1 o2 wCkCap wCkIdx64 wCkBuf : BitVec 64) :
    let post : List Val → SepProp := fun rets =>
      |==> (ptsToUninit (ab 0) 112 ∗
        matchGprList 1 rets (fun _ =>
          ProtoChainOwn block sretPtr .full ch ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap paF saF))
    (ptsToUninit sretPtr 104 ∗
      ptsToUninit (ab 0) 64 ∗
      ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
      ptsToUninit (ab 0 + 72#64) 40 ∗
      ClonedVecParts block o1 ch.senderRatchetKey ∗
      ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗
      ClonedOptCkParts block wCkCap wCkBuf (wCkIdx64.truncate 32) ch.chainKey ∗
      RustVecU8Own srcBlock srcPtr dq ch.senderRatchetKey ∗
      RustVecU8Own srcBlock (srcPtr + 24#64) dq ch.senderRatchetKeyPrivate ∗
      ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗
      ptsToU64 (srcPtr + 56#64) dq b3 ∗
      ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
      (if c3 = 0 then emp else ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗
        if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗
          srcBlock b3 (104 * c3) else emp) ∗
      OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey ∗
      heap pa3 sa3) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased chainCloneProg (chainCloneExt pl heap block dq) cfg onExit)
        .erased (chainCloneExt pl heap block dq) cfg cliRatchetChainClone_l2 ab post tailPost onExit 12
        [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKey.length), .int .w64 srcPtr,
         .int .w64 (ab 0 + 112#64), .int .w64 o1, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length),
         .int .w64 o2, .int .w64 wCkCap, .int .w64 (BitVec.ofNat 64 ch.messageKeys.length),
         .int .w64 wCkIdx64, .int .w64 wCkBuf] := by
  intro post
  have hlt63 : MAX_MALLOC_REQ < 2 ^ 63 := max_malloc_req_lt_pow63
  have ⟨_, _, _, hmksMax, hmksBdd⟩ := hbdd
  have hc3ne : c3 ≠ 0 := by omega
  have hmks_list_ne : ch.messageKeys ≠ [] := List.ne_nil_of_length_pos (Nat.pos_of_ne_zero hmks_ne)
  have hpa_def : amortizedVecMkClonePhys ch.messageKeys =
      mallocPhysCost (104 * ch.messageKeys.length) + amortizedMkSliceClonePhys ch.messageKeys := by
    simp [amortizedVecMkClonePhys, hmks_ne]
  have hsa_def : amortizedVecMkCloneSlots ch.messageKeys =
      mallocSlotsCost (104 * ch.messageKeys.length) + amortizedMkSliceCloneSlots ch.messageKeys := by
    simp [amortizedVecMkCloneSlots, hmks_ne]
  have hab24 : ab 0 + 16#64 + 8#64 = ab 0 + 24#64 := by bv_omega
  have hab40 : ab 0 + 32#64 + 8#64 = ab 0 + 40#64 := by bv_omega
  have hab56 : ab 0 + 48#64 + 8#64 = ab 0 + 56#64 := by bv_omega
  have hab72 : ab 0 + 112#64 + 18446744073709551576#64 = ab 0 + 72#64 := by bv_omega
  have hab80 : ab 0 + 112#64 + 18446744073709551584#64 = ab 0 + 80#64 := by bv_omega
  have hmul_bv : BitVec.ofNat 64 ch.messageKeys.length * 104#64 = BitVec.ofNat 64 (104 * ch.messageKeys.length) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  have hmul_zero_add : (0#64 : BitVec 64) + BitVec.ofNat 64 ch.messageKeys.length * 104#64 =
      BitVec.ofNat 64 (104 * ch.messageKeys.length) := by
    rw [BitVec.zero_add, hmul_bv]
  have hmul_toNat : (BitVec.ofNat 64 (104 * ch.messageKeys.length)).toNat = 104 * ch.messageKeys.length :=
    ofNat64_toNat (by omega)
  have h8_toNat : (8#64 : BitVec 64).toNat = 8 := rfl
  have hSplitAb :
      (ptsToUninit sretPtr 104 ∗ ptsToUninit (ab 0) 64 ∗
        ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
        ptsToUninit (ab 0 + 72#64) 40 ∗
        ClonedVecParts block o1 ch.senderRatchetKey ∗ ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗
        ClonedOptCkParts block wCkCap wCkBuf (wCkIdx64.truncate 32) ch.chainKey ∗
        RustVecU8Own srcBlock srcPtr dq ch.senderRatchetKey ∗
        RustVecU8Own srcBlock (srcPtr + 24#64) dq ch.senderRatchetKeyPrivate ∗
        ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcPtr + 56#64) dq b3 ∗
        ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
        (if c3 = 0 then emp else ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗
          if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗
            srcBlock b3 (104 * c3) else emp) ∗
        OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey ∗ heap pa3 sa3) ⊢
      (ptsToUninit sretPtr 104 ∗
        ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 4 ∗ ptsToUninit (ab 0 + 12#64) 4 ∗
        ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
        ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
        ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
        ptsToUninit (ab 0 + 72#64) 8 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 24 ∗
        ClonedVecParts block o1 ch.senderRatchetKey ∗ ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗
        ClonedOptCkParts block wCkCap wCkBuf (wCkIdx64.truncate 32) ch.chainKey ∗
        RustVecU8Own srcBlock srcPtr dq ch.senderRatchetKey ∗
        RustVecU8Own srcBlock (srcPtr + 24#64) dq ch.senderRatchetKeyPrivate ∗
        ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcPtr + 56#64) dq b3 ∗
        ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
        ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗
        (if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗
          srcBlock b3 (104 * c3) else emp) ∗
        OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey ∗ heap pa3 sa3) := by
    rw [ite_false_of hc3ne]
    ipm intro ⟨hsret, hab0, h64, hab72_, hc1, hc2, hcck, sv1, sv2, s3c, s3b, s3l, ⟨s3s, s3t⟩, sck, hhp⟩
    ipm have ⟨a0, a8, a12, a16, a24, a32, a40, a48, a56⟩ consuming hab0 by split_uninit_ab0_64 (ab 0)
    ipm have ⟨a72, a80, a88⟩ consuming hab72_ by split_uninit_ab72_40 (ab 0)
    ipm frame!
  refine AtomSep.Entails.trans hSplitAb ?_
  prog_enter
  prog_steps_block
  prog_ext_call! (chainCloneExt_shim pl heap block dq) => _
  prog_steps_block
  prog_ext_call! (chainCloneExt_allocStd pl heap block dq (pa3, sa3)) => outMks
  · rw [hmul_bv, hmul_toNat, h8_toNat]
    refine ⟨by omega, by omega, by decide +kernel, by omega, by omega, by omega⟩
  prog_steps_block
  refine strip_alloc_pure_2nd fun ho_ne ho_al ho_bnd => ?_
  rw [beq_false_of_ne ho_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_enter
  prog_steps_block
  rw [hmul_bv, hmul_toNat] at ho_bnd ⊢
  simp only [Val.encodeLE]
  have hout0 : outMks = outMks + BitVec.ofNat 64 (104 * 0) := by simp
  have hpackSrcMks :
      (ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcPtr + 56#64) dq b3 ∗
        ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
        ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗
        (if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗
          srcBlock b3 (104 * c3) else emp)) ⊢
      VecProtoMessageKeyOwn srcBlock (srcPtr + 48#64) dq ch.messageKeys := by
    have h48a : srcPtr + 48#64 + 8#64 = srcPtr + 56#64 := by bv_omega
    have h48b : srcPtr + 48#64 + 16#64 = srcPtr + 64#64 := by bv_omega
    dsimp only [VecProtoMessageKeyOwn]
    ipm intro ⟨hc, hb, hl, hs, ht⟩
    ipm goal exists c3; ipm goal exists b3
    ipm goal split left []; · ipm goal pure; exact hp3
    rw [h48a, h48b, ite_false_of hc3ne]
    ipm frame!
  have hcmk_pack :
      (ProtoMessageKeySliceOwn block outMks .full ch.messageKeys ∗ block outMks (104 * ch.messageKeys.length)) ⊢
      ClonedVecMkParts block outMks ch.messageKeys := by
    dsimp only [ClonedVecMkParts]; rw [ite_false_of hmks_ne]
    ipm intro ⟨hs, hb⟩
    ipm goal split left []
    · ipm goal pure; exact ⟨by omega, by omega, ho_ne, by omega, ho_bnd⟩
    · ipm frame!
  have hLoop := chain_clone_mk_loop_wp (pl := pl) (heap := heap) (block := block) (srcBlock := srcBlock)
    (dq := dq) (cfg := cfg) (onExit := onExit) (ab := ab) (post := post) (tailPost := tailPost)
    (outMks := outMks) (totalLen := ch.messageKeys.length) (by omega) ho_bnd
    ch.messageKeys 0 outMks (BitVec.ofNat 64 ch.senderRatchetKey.length) b3
    (pa3 - mallocPhysCost (104 * ch.messageKeys.length))
    (sa3 - mallocSlotsCost (104 * ch.messageKeys.length))
    (ptsToUninit (ab 0 + 88#64) 24)
    (ptsToUninit sretPtr 104 ∗
      ptsToU64 (ab 0) .full wCkBuf ∗ ptsToUninit (ab 0 + 8#64) 4 ∗
      ptsToU32 (ab 0 + 12#64) .full (wCkIdx64.truncate 32) ∗
      ptsToU64 (ab 0 + 16#64) .full wCkCap ∗ ptsToU64 (ab 0 + 24#64) .full o2 ∗
      ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
      ptsToU64 (ab 0 + 40#64) .full o1 ∗
      ptsToU64 (ab 0 + 48#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
      ptsToU64 (ab 0 + 56#64) .full sretPtr ∗
      ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
      block outMks (104 * ch.messageKeys.length) ∗
      ClonedVecParts block o1 ch.senderRatchetKey ∗ ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗
      ClonedOptCkParts block wCkCap wCkBuf (wCkIdx64.truncate 32) ch.chainKey ∗
      RustVecU8Own srcBlock srcPtr dq ch.senderRatchetKey ∗
      RustVecU8Own srcBlock (srcPtr + 24#64) dq ch.senderRatchetKeyPrivate ∗
      ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcPtr + 56#64) dq b3 ∗
      ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
      (if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗
        srcBlock b3 (104 * c3) else emp) ∗
      OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey)
    hmks_list_ne (by omega) hmksBdd (by omega) (by omega) (AtomSep.bupd_intro _) (by
      intro retV' abScr' habScr'
      have hpa_f : pa3 - mallocPhysCost (104 * ch.messageKeys.length) - amortizedMkSliceClonePhys ch.messageKeys = paF := by omega
      have hsa_f : sa3 - mallocSlotsCost (104 * ch.messageKeys.length) - amortizedMkSliceCloneSlots ch.messageKeys = saF := by omega
      rw [hpa_f, hsa_f, ← hout0]
      refine AtomSep.Entails.trans ?_
        (chain_clone_b30_wp (pl := pl) (heap := heap) (block := block) (srcBlock := srcBlock)
          (dq := dq) (cfg := cfg) (onExit := onExit) (ab := ab) (tailPost := tailPost)
          (sretPtr := sretPtr) (srcPtr := srcPtr) (ch := ch) (paF := paF) (saF := saF)
          hsret104 retV' o1 o2 wCkCap wCkBuf outMks (BitVec.ofNat 64 (104 * ch.messageKeys.length))
          (wCkIdx64.truncate 32) habScr')
      ipm intro ⟨hOutSlice, hSrcSlice, h72, h80, hscr, hhp, hsret, h0, h8, h12, h16, h24, h32, h40, h48, h56, h64, hblk, hc1, hc2, hcck, sv1, sv2, s3c, s3b, s3l, s3t, sck⟩
      ipm have hcmk consuming [hOutSlice, hblk] by hcmk_pack
      ipm have sv3 consuming [s3c, s3b, s3l, hSrcSlice, s3t] by hpackSrcMks
      ipm have hsrc consuming [sv1, sv2, sv3, sck] by pack_protoChainOwn_src hsrc104
      ipm frame!)
  refine AtomSep.Entails.trans ?_ hLoop
  rw [← hout0]
  ipm intro ⟨h80, h72, ⟨hout, hblk, hhp⟩, _, h56, h48, h40, h32, h24, h16, h12, h0, hsret, h8, h64, h88, hc1, hc2, hcck, sv1, sv2, s3c, s3b, s3l, hSrcSlice, s3t, sck⟩
  ipm frame!

/-- Stage 3 (`B5` when `some ck`, `B11` when `none`): clone optional `chainKey` then dispatch to `B32` or `B12`. -/
private theorem chain_clone_b5_b11_wp
    {pl : LinkPlacement} {heap : Nat → Nat → SepProp} {block srcBlock : BitVec 64 → Nat → SepProp}
    {dq : Dfrac} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    {sretPtr srcPtr : BitVec 64} {ch : ProtoChainData} {pa2 sa2 paF saF : Nat}
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hsrc104 : srcPtr.toNat + 104 ≤ 2 ^ 64)
    (hbdd : ProtoChainCloneBounded ch)
    (hpa2 : optChainKeyClonePhysCost ch.chainKey + amortizedVecMkClonePhys ch.messageKeys ≤ pa2)
    (hsa2 : optChainKeyCloneSlotsCost ch.chainKey + amortizedVecMkCloneSlots ch.messageKeys ≤ sa2)
    (hpaF : pa2 - optChainKeyClonePhysCost ch.chainKey - amortizedVecMkClonePhys ch.messageKeys = paF)
    (hsaF : sa2 - optChainKeyCloneSlotsCost ch.chainKey - amortizedVecMkCloneSlots ch.messageKeys = saF)
    (u0 o1 o2 : BitVec 64) :
    let post : List Val → SepProp := fun rets =>
      |==> (ptsToUninit (ab 0) 112 ∗
        matchGprList 1 rets (fun _ =>
          ProtoChainOwn block sretPtr .full ch ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap paF saF))
    (ptsToUninit sretPtr 104 ∗
      ptsToUninit (ab 0) 112 ∗
      ClonedVecParts block o1 ch.senderRatchetKey ∗
      ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗
      RustVecU8Own srcBlock srcPtr dq ch.senderRatchetKey ∗
      RustVecU8Own srcBlock (srcPtr + 24#64) dq ch.senderRatchetKeyPrivate ∗
      VecProtoMessageKeyOwn srcBlock (srcPtr + 48#64) dq ch.messageKeys ∗
      OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey ∗
      heap pa2 sa2) ⊢
      match ch.chainKey with
      | none =>
        wpBlockTerm (progArch arm64V4Arch .erased chainCloneProg (chainCloneExt pl heap block dq) cfg onExit)
          .erased (chainCloneExt pl heap block dq) cfg cliRatchetChainClone_l2 ab post tailPost onExit 11
          [.int .w64 u0, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKey.length),
           .int .w64 srcPtr, .int .w64 (ab 0 + 112#64), .int .w64 o1,
           .int .w64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length), .int .w64 o2]
      | some _ =>
        wpBlockTerm (progArch arm64V4Arch .erased chainCloneProg (chainCloneExt pl heap block dq) cfg onExit)
          .erased (chainCloneExt pl heap block dq) cfg cliRatchetChainClone_l2 ab post tailPost onExit 5
          [.int .w64 u0, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKey.length),
           .int .w64 srcPtr, .int .w64 (ab 0 + 112#64), .int .w64 o1,
           .int .w64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length), .int .w64 o2] := by
  intro post
  have hlt63 : MAX_MALLOC_REQ < 2 ^ 63 := max_malloc_req_lt_pow63
  have hab64 : ab 0 + 112#64 + 18446744073709551568#64 = ab 0 + 64#64 := by bv_omega
  have h48a : srcPtr + 48#64 + 8#64 = srcPtr + 56#64 := by bv_omega
  have h48b : srcPtr + 48#64 + 16#64 = srcPtr + 64#64 := by bv_omega
  have hUnpackMks :
      (ptsToUninit sretPtr 104 ∗ ptsToUninit (ab 0) 112 ∗
        ClonedVecParts block o1 ch.senderRatchetKey ∗ ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗
        RustVecU8Own srcBlock srcPtr dq ch.senderRatchetKey ∗
        RustVecU8Own srcBlock (srcPtr + 24#64) dq ch.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyOwn srcBlock (srcPtr + 48#64) dq ch.messageKeys ∗
        OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey ∗ heap pa2 sa2) ⊢
      ∃ₛ c3 : Nat, ∃ₛ b3 : BitVec 64,
        ⌜(srcPtr + 48#64).toNat + 24 ≤ 2 ^ 64 ∧ ch.messageKeys.length ≤ c3 ∧ c3 < 2 ^ 63 ∧
          104 * c3 < 2 ^ 63 ∧ b3 ≠ 0#64 ∧ b3.toNat % 8 = 0 ∧ b3.toNat + 104 * c3 ≤ 2 ^ 64⌝ ∗
        (ptsToUninit sretPtr 104 ∗ ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
          ptsToUninit (ab 0 + 72#64) 40 ∗
          ClonedVecParts block o1 ch.senderRatchetKey ∗ ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗
          RustVecU8Own srcBlock srcPtr dq ch.senderRatchetKey ∗
          RustVecU8Own srcBlock (srcPtr + 24#64) dq ch.senderRatchetKeyPrivate ∗
          ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcPtr + 56#64) dq b3 ∗
          ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
          (if c3 = 0 then emp else ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗
            if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗
              srcBlock b3 (104 * c3) else emp) ∗
          OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey ∗ heap pa2 sa2) := by
    ipm intro ⟨hsret, habAll, hc1, hc2, sv1, sv2, sv3, sck, hhp⟩
    ipm have ⟨hab0, hab64_, hab72_⟩ consuming habAll by (show
        ptsToUninit (ab 0) 112 ⊢ ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 40 by
      have ha1 : ab 0 + 64#64 + 8#64 = ab 0 + 72#64 := by bv_omega
      ipm intro h
      ipm have ⟨h1, h2⟩ consuming h by AtomSep.ptsToUninit_split (ab 0) 64 48
      ipm have ⟨h2a, h2b⟩ consuming h2 by AtomSep.ptsToUninit_split (ab 0 + 64#64) 8 40
      rw [ha1]; ipm frame!)
    ipm have ⟨c3, b3, pure hp3, s3c, s3b, s3l, s3d⟩ consuming sv3 by
      (AtomSep.Entails.refl (VecProtoMessageKeyOwn srcBlock (srcPtr + 48#64) dq ch.messageKeys))
    rw [h48a, h48b]
    ipm goal exists c3; ipm goal exists b3
    ipm goal split left []; · ipm goal pure; exact hp3
    ipm frame!
  refine AtomSep.Entails.trans hUnpackMks ?_
  refine AtomSep.sepExists_elim fun c3 => AtomSep.sepExists_elim fun b3 =>
    AtomSep.pure_sepConj_elim_left fun hp3 => ?_
  have hpackMks :
      (ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcPtr + 56#64) dq b3 ∗
        ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
        (if c3 = 0 then emp else ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗
          if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗
            srcBlock b3 (104 * c3) else emp)) ⊢
      VecProtoMessageKeyOwn srcBlock (srcPtr + 48#64) dq ch.messageKeys := by
    dsimp only [VecProtoMessageKeyOwn]
    ipm intro ⟨hc, hb, hl, hd⟩
    ipm goal exists c3; ipm goal exists b3
    ipm goal split left []; · ipm goal pure; exact hp3
    rw [h48a, h48b]; ipm frame!
  have hmks_iff := ofNat64_eq_zero_iff (n := ch.messageKeys.length) (by omega)
  cases hck : ch.chainKey with
  | none =>
    have hck_p0 : optChainKeyClonePhysCost ch.chainKey = 0 := by simp [hck, optChainKeyClonePhysCost]
    have hck_s0 : optChainKeyCloneSlotsCost ch.chainKey = 0 := by simp [hck, optChainKeyCloneSlotsCost]
    prog_enter
    prog_steps_block
    rename_i v1 hv1 v2 hv2
    obtain ⟨wCkIdx64, rfl⟩ := val_eq_int64 hv1
    obtain ⟨wCkBuf, rfl⟩ := val_eq_int64 hv2
    wp_erased_split
    · intro hmks_eq
      have hm0 : ch.messageKeys.length = 0 := hmks_iff.mp hmks_eq
      have hvec_p0 : amortizedVecMkClonePhys ch.messageKeys = 0 := by simp [amortizedVecMkClonePhys, hm0]
      have hvec_s0 : amortizedVecMkCloneSlots ch.messageKeys = 0 := by simp [amortizedVecMkCloneSlots, hm0]
      have hpa_eq : pa2 = paF := by omega
      have hsa_eq : sa2 = saF := by omega
      rw [hpa_eq, hsa_eq, ← hck]
      refine AtomSep.Entails.trans ?_
        (chain_clone_b32_wp (pl := pl) (heap := heap) (block := block) (srcBlock := srcBlock)
          (dq := dq) (cfg := cfg) (onExit := onExit) (ab := ab) (tailPost := tailPost)
          (sretPtr := sretPtr) (srcPtr := srcPtr) (ch := ch) (paF := paF) (saF := saF)
          hsret104 hm0 u0 o1 o2 vecNoneNicheWord wCkIdx64 wCkBuf)
      ipm intro ⟨hab64_, hsret, hab0, hab72_, hc1, hc2, sv1, sv2, s3c, s3b, s3l, s3d, sck, hhp⟩
      ipm have hcck by (show emp ⊢ ClonedOptCkParts block vecNoneNicheWord wCkBuf (wCkIdx64.truncate 32) ch.chainKey by
        rw [hck]; dsimp only [ClonedOptCkParts]; ipm enter; ipm goal pure; rfl)
      ipm have sv3 consuming [s3c, s3b, s3l, s3d] by hpackMks
      ipm have hsrc consuming [sv1, sv2, sv3, sck] by pack_protoChainOwn_src hsrc104
      ipm frame!
    · intro hmks_ne_b
      have hm_ne : ch.messageKeys.length ≠ 0 := fun h => by
        have := hmks_iff.mpr h; rw [this] at hmks_ne_b; cases hmks_ne_b
      rw [← hck]
      refine AtomSep.Entails.trans ?_
        (chain_clone_b12_wp (pl := pl) (heap := heap) (block := block) (srcBlock := srcBlock)
          (dq := dq) (cfg := cfg) (onExit := onExit) (ab := ab) (tailPost := tailPost)
          (sretPtr := sretPtr) (srcPtr := srcPtr) (ch := ch) (pa3 := pa2) (sa3 := sa2) (paF := paF) (saF := saF)
          hsret104 hsrc104 hbdd hm_ne (by omega) (by omega) (by omega) (by omega)
          c3 b3 hp3 o1 o2 vecNoneNicheWord wCkIdx64 wCkBuf)
      ipm intro ⟨hab64_, hsret, hab0, hab72_, hc1, hc2, sv1, sv2, s3c, s3b, s3l, s3d, sck, hhp⟩
      ipm have hcck by (show emp ⊢ ClonedOptCkParts block vecNoneNicheWord wCkBuf (wCkIdx64.truncate 32) ch.chainKey by
        rw [hck]; dsimp only [ClonedOptCkParts]; ipm enter; ipm goal pure; rfl)
      ipm frame!
  | some ck =>
    have hckMax : ck.key.length ≤ MAX_MALLOC_REQ := by
      have ⟨_, _, h, _, _⟩ := hbdd; rw [hck] at h; exact h
    have hck_p : optChainKeyClonePhysCost ch.chainKey = vecU8ClonePhysCost ck.key := by
      simp [hck, optChainKeyClonePhysCost]
    have hck_s : optChainKeyCloneSlotsCost ch.chainKey = vecU8CloneSlotsCost ck.key := by
      simp [hck, optChainKeyCloneSlotsCost]
    have h72a : srcPtr + 72#64 + 8#64 = srcPtr + 80#64 := by bv_omega
    have h72b : srcPtr + 72#64 + 16#64 = srcPtr + 88#64 := by bv_omega
    have h72c : srcPtr + 72#64 + 24#64 = srcPtr + 96#64 := by bv_omega
    have h72d : srcPtr + 72#64 + 28#64 = srcPtr + 100#64 := by bv_omega
    have hUnpackCk :
        (ptsToUninit sretPtr 104 ∗ ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
          ptsToUninit (ab 0 + 72#64) 40 ∗
          ClonedVecParts block o1 ch.senderRatchetKey ∗ ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗
          RustVecU8Own srcBlock srcPtr dq ch.senderRatchetKey ∗
          RustVecU8Own srcBlock (srcPtr + 24#64) dq ch.senderRatchetKeyPrivate ∗
          ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcPtr + 56#64) dq b3 ∗
          ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
          (if c3 = 0 then emp else ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗
            if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗
              srcBlock b3 (104 * c3) else emp) ∗
          OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey ∗ heap pa2 sa2) ⊢
        ∃ₛ ckPad : List (BitVec 8), ∃ₛ cCk : Nat, ∃ₛ bCk : BitVec 64,
          ⌜((srcPtr + 72#64).toNat + 32 ≤ 2 ^ 64 ∧ ckPad.length = 4) ∧
            ((srcPtr + 72#64).toNat + 24 ≤ 2 ^ 64 ∧ ck.key.length ≤ cCk ∧ cCk < 2 ^ 63 ∧
              bCk ≠ 0#64 ∧ bCk.toNat + cCk ≤ 2 ^ 64)⌝ ∗
          (ptsToUninit sretPtr 104 ∗ ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
            ptsToUninit (ab 0 + 72#64) 40 ∗
            ClonedVecParts block o1 ch.senderRatchetKey ∗ ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗
            RustVecU8Own srcBlock srcPtr dq ch.senderRatchetKey ∗
            RustVecU8Own srcBlock (srcPtr + 24#64) dq ch.senderRatchetKeyPrivate ∗
            ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcPtr + 56#64) dq b3 ∗
            ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
            (if c3 = 0 then emp else ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗
              if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗
                srcBlock b3 (104 * c3) else emp) ∗
            ptsToU64 (srcPtr + 72#64) dq (BitVec.ofNat 64 cCk) ∗ ptsToU64 (srcPtr + 80#64) dq bCk ∗
            ptsToU64 (srcPtr + 88#64) dq (BitVec.ofNat 64 ck.key.length) ∗
            (if cCk = 0 then emp else ptsTo bCk dq ck.key ∗
              if dq = .full then ptsToUninit (bCk + BitVec.ofNat 64 ck.key.length) (cCk - ck.key.length) ∗
                srcBlock bCk cCk else emp) ∗
            ptsToU32 (srcPtr + 96#64) dq ck.index ∗ ptsTo (srcPtr + 100#64) dq ckPad ∗ heap pa2 sa2) := by
      rw [hck]
      ipm intro ⟨hsret, hab0, hab64_, hab72_, hc1, hc2, sv1, sv2, s3c, s3b, s3l, s3d, sck, hhp⟩
      ipm have ⟨ckPad, pure hckP, svCk, sCkIdx, sCkPad⟩ consuming sck by
        (AtomSep.Entails.refl (OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq (some ck)))
      ipm have ⟨cCk, bCk, pure hpCk, sCkC, sCkB, sCkL, sCkD⟩ consuming svCk by
        unpack_rustVecU8Src_off h72a h72b
      rw [h72c, h72d]
      ipm goal exists ckPad; ipm goal exists cCk; ipm goal exists bCk
      ipm goal split left []; · ipm goal pure; exact ⟨hckP, hpCk⟩
      ipm frame!
    rw [hck] at hUnpackCk
    refine AtomSep.Entails.trans hUnpackCk ?_
    refine AtomSep.sepExists_elim fun ckPad => AtomSep.sepExists_elim fun cCk =>
      AtomSep.sepExists_elim fun bCk =>
      AtomSep.pure_sepConj_elim_left fun ⟨hckP, hpCk⟩ => ?_
    have hpackCk :
        (RustVecU8Own srcBlock (srcPtr + 72#64) dq ck.key ∗
          ptsToU32 (srcPtr + 96#64) dq ck.index ∗ ptsTo (srcPtr + 100#64) dq ckPad) ⊢
        OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey := by
      rw [hck]; dsimp only [OptProtoChainKeyOwn]
      ipm intro ⟨sv, sidx, spad⟩
      ipm goal exists ckPad
      ipm goal split left []; · ipm goal pure; exact hckP
      rw [h72c, h72d]; ipm frame!
    have hck_iff := ofNat64_eq_zero_iff (n := ck.key.length) (by omega)
    prog_enter
    prog_steps_block
    wp_erased_split
    · intro hck_eq
      have hck0 : ck.key.length = 0 := hck_iff.mp hck_eq
      have hck_nil : ck.key = [] := List.eq_nil_of_length_eq_zero hck0
      have ⟨hp0, hs0⟩ := vecU8_cost_zero hck0
      prog_enter
      prog_steps_block
      wp_erased_split
      · intro hmks_ne_b
        have hm_ne : ch.messageKeys.length ≠ 0 := fun h => by
          have h0 := hmks_iff.mpr h; simp [bne, h0] at hmks_ne_b
        refine AtomSep.Entails.trans ?_
          (chain_clone_b12_wp (pl := pl) (heap := heap) (block := block) (srcBlock := srcBlock)
            (dq := dq) (cfg := cfg) (onExit := onExit) (ab := ab) (tailPost := tailPost)
            (sretPtr := sretPtr) (srcPtr := srcPtr) (ch := ch) (pa3 := pa2) (sa3 := sa2) (paF := paF) (saF := saF)
            hsret104 hsrc104 hbdd hm_ne (by omega) (by omega) (by omega) (by omega)
            c3 b3 hp3 o1 o2 (BitVec.ofNat 64 ck.key.length) (BitVec.zeroExtend 64 ck.index) 1#64)
        ipm intro ⟨hab64_, hsret, hab0, hab72_, hc1, hc2, sv1, sv2, s3c, s3b, s3l, s3d, sCkC, sCkB, sCkL, sCkD, sCkIdx, sCkPad, hhp⟩
        ipm have hcck by (show emp ⊢ ClonedOptCkParts block (BitVec.ofNat 64 ck.key.length) 1#64
            ((BitVec.zeroExtend 64 ck.index).truncate 32) ch.chainKey by
          rw [hck, ze64_trunc32]; dsimp only [ClonedOptCkParts]; rw [hck_nil]
          ipm enter; ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl⟩
          · ipm goal apply by (clonedVecParts_empty block); ipm frame!)
        ipm have svCk consuming [sCkC, sCkB, sCkL, sCkD] by pack_rustVecU8Src_off h72a h72b hpCk
        ipm have sck consuming [svCk, sCkIdx, sCkPad] by hpackCk
        ipm frame!
      · intro hmks_eq
        have hm0 : ch.messageKeys.length = 0 := by
          simp only [bne, Bool.not_eq_false'] at hmks_eq; exact hmks_iff.mp hmks_eq
        have hvec_p0 : amortizedVecMkClonePhys ch.messageKeys = 0 := by simp [amortizedVecMkClonePhys, hm0]
        have hvec_s0 : amortizedVecMkCloneSlots ch.messageKeys = 0 := by simp [amortizedVecMkCloneSlots, hm0]
        have hpa_eq : pa2 = paF := by omega
        have hsa_eq : sa2 = saF := by omega
        rw [hpa_eq, hsa_eq]
        refine AtomSep.Entails.trans ?_
          (chain_clone_b32_wp (pl := pl) (heap := heap) (block := block) (srcBlock := srcBlock)
            (dq := dq) (cfg := cfg) (onExit := onExit) (ab := ab) (tailPost := tailPost)
            (sretPtr := sretPtr) (srcPtr := srcPtr) (ch := ch) (paF := paF) (saF := saF)
            hsret104 hm0 u0 o1 o2 (BitVec.ofNat 64 ck.key.length) (BitVec.zeroExtend 64 ck.index) 1#64)
        ipm intro ⟨hab64_, hsret, hab0, hab72_, hc1, hc2, sv1, sv2, s3c, s3b, s3l, s3d, sCkC, sCkB, sCkL, sCkD, sCkIdx, sCkPad, hhp⟩
        ipm have hcck by (show emp ⊢ ClonedOptCkParts block (BitVec.ofNat 64 ck.key.length) 1#64
            ((BitVec.zeroExtend 64 ck.index).truncate 32) ch.chainKey by
          rw [hck, ze64_trunc32]; dsimp only [ClonedOptCkParts]; rw [hck_nil]
          ipm enter; ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl⟩
          · ipm goal apply by (clonedVecParts_empty block); ipm frame!)
        ipm have svCk consuming [sCkC, sCkB, sCkL, sCkD] by pack_rustVecU8Src_off h72a h72b hpCk
        ipm have sck consuming [svCk, sCkIdx, sCkPad] by hpackCk
        ipm have sv3 consuming [s3c, s3b, s3l, s3d] by hpackMks
        ipm have hsrc consuming [sv1, sv2, sv3, sck] by pack_protoChainOwn_src hsrc104
        ipm frame!
    · intro hck_ne
      have hck0 : ck.key.length ≠ 0 := fun h => by
        have := hck_iff.mpr h; rw [this] at hck_ne; cases hck_ne
      have hcCkNe : cCk ≠ 0 := by omega
      have hlen_toNat : (BitVec.ofNat 64 ck.key.length).toNat = ck.key.length := ofNat64_toNat (by omega)
      have h1_toNat : (1#64 : BitVec 64).toNat = 1 := rfl
      have ⟨hp_pos, hs_pos⟩ := vecU8_cost_pos hck0
      rw [ite_false_of hcCkNe]
      prog_enter
      prog_steps_block
      prog_ext_call! (chainCloneExt_shim pl heap block dq) => _
      prog_steps_block
      prog_ext_call! (chainCloneExt_allocStd pl heap block dq (pa2, sa2)) => o3
      · rw [hlen_toNat, h1_toNat]
        refine ⟨by omega, by omega, by decide +kernel, by omega, by omega, by omega⟩
      prog_steps_block
      refine strip_alloc_pure fun ho_ne _ ho_bnd => ?_
      rw [beq_false_of_ne ho_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_enter
      prog_steps_block
      refine AtomSep.Entails.trans (Q := ptsToUninit o3 (BitVec.ofNat 64 ck.key.length).toNat ∗ ptsTo bCk dq ck.key ∗
        (block o3 (BitVec.ofNat 64 ck.key.length).toNat ∗
          heap (pa2 - mallocPhysCost (BitVec.ofNat 64 ck.key.length).toNat)
               (sa2 - mallocSlotsCost (BitVec.ofNat 64 ck.key.length).toNat) ∗
          ptsToUninit sretPtr 104 ∗ ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
          ptsToUninit (ab 0 + 72#64) 40 ∗
          ClonedVecParts block o1 ch.senderRatchetKey ∗ ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗
          RustVecU8Own srcBlock srcPtr dq ch.senderRatchetKey ∗
          RustVecU8Own srcBlock (srcPtr + 24#64) dq ch.senderRatchetKeyPrivate ∗
          ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcPtr + 56#64) dq b3 ∗
          ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
          (if c3 = 0 then emp else ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗
            if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗
              srcBlock b3 (104 * c3) else emp) ∗
          ptsToU64 (srcPtr + 72#64) dq (BitVec.ofNat 64 cCk) ∗ ptsToU64 (srcPtr + 80#64) dq bCk ∗
          ptsToU64 (srcPtr + 88#64) dq (BitVec.ofNat 64 ck.key.length) ∗
          (if dq = .full then ptsToUninit (bCk + BitVec.ofNat 64 ck.key.length) (cCk - ck.key.length) ∗
            srcBlock bCk cCk else emp) ∗
          ptsToU32 (srcPtr + 96#64) dq ck.index ∗ ptsTo (srcPtr + 100#64) dq ckPad))
        (by ipm intro ⟨⟨hu, hblk, hhp⟩, _, hsret, hab0, hab64_, hab72_, hc1, hc2, sv1, sv2, s3c, s3b, s3l, s3d, sCkC, sCkB, sCkL, ⟨sCkP, sCkT⟩, sCkIdx, sCkPad⟩; ipm frame!) ?_
      refine step_memcpy_call (bs := ck.key) rfl hlen_toNat.symm (by omega) (by omega) fun mc_ret => ?_
      prog_steps_block
      have hpa_eq : pa2 - mallocPhysCost (BitVec.ofNat 64 ck.key.length).toNat =
          pa2 - optChainKeyClonePhysCost ch.chainKey := by rw [hlen_toNat]; omega
      have hsa_eq : sa2 - mallocSlotsCost (BitVec.ofNat 64 ck.key.length).toNat =
          sa2 - optChainKeyCloneSlotsCost ch.chainKey := by rw [hlen_toNat]; omega
      rw [hpa_eq, hsa_eq]
      have hClonedCk : (ptsTo o3 .full ck.key ∗ block o3 (BitVec.ofNat 64 ck.key.length).toNat) ⊢
          ClonedOptCkParts block (BitVec.ofNat 64 ck.key.length) o3
            ((BitVec.zeroExtend 64 ck.index).truncate 32) ch.chainKey := by
        rw [hck, ze64_trunc32]; dsimp only [ClonedOptCkParts]
        ipm intro ⟨hp, hb⟩
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl⟩
        · ipm goal apply by (clonedVecParts_nonempty_bv hck0 (by omega) ho_ne (by omega)); ipm frame!
      wp_erased_split
      · intro hmks_ne_b
        have hm_ne : ch.messageKeys.length ≠ 0 := fun h => by
          have h0 := hmks_iff.mpr h; simp [bne, h0] at hmks_ne_b
        refine AtomSep.Entails.trans ?_
          (chain_clone_b12_wp (pl := pl) (heap := heap) (block := block) (srcBlock := srcBlock)
            (dq := dq) (cfg := cfg) (onExit := onExit) (ab := ab) (tailPost := tailPost)
            (sretPtr := sretPtr) (srcPtr := srcPtr) (ch := ch)
            (pa3 := pa2 - optChainKeyClonePhysCost ch.chainKey)
            (sa3 := sa2 - optChainKeyCloneSlotsCost ch.chainKey) (paF := paF) (saF := saF)
            hsret104 hsrc104 hbdd hm_ne (by omega) (by omega) hpaF hsaF
            c3 b3 hp3 o1 o2 (BitVec.ofNat 64 ck.key.length) (BitVec.zeroExtend 64 ck.index) o3)
        ipm intro ⟨hab64_, ho_pts, sCkP', ho_blk, hhp, hsret, hab0, hab72_, hc1, hc2, sv1, sv2, s3c, s3b, s3l, s3d, sCkC, sCkB, sCkL, sCkT, sCkIdx, sCkPad⟩
        ipm have hcck consuming [ho_pts, ho_blk] by hClonedCk
        ipm have svCk consuming [sCkC, sCkB, sCkL, sCkP', sCkT] by pack_rustVecU8Src_pos h72a h72b hcCkNe hpCk
        ipm have sck consuming [svCk, sCkIdx, sCkPad] by hpackCk
        ipm frame!
      · intro hmks_eq
        have hm0 : ch.messageKeys.length = 0 := by
          simp only [bne, Bool.not_eq_false'] at hmks_eq; exact hmks_iff.mp hmks_eq
        have hvec_p0 : amortizedVecMkClonePhys ch.messageKeys = 0 := by simp [amortizedVecMkClonePhys, hm0]
        have hvec_s0 : amortizedVecMkCloneSlots ch.messageKeys = 0 := by simp [amortizedVecMkCloneSlots, hm0]
        have hpa_f : pa2 - optChainKeyClonePhysCost ch.chainKey = paF := by omega
        have hsa_f : sa2 - optChainKeyCloneSlotsCost ch.chainKey = saF := by omega
        rw [hpa_f, hsa_f]
        prog_enter
        prog_steps_block
        have hcmk0 : emp ⊢ ClonedVecMkParts block 8#64 ch.messageKeys := by
          dsimp only [ClonedVecMkParts]; rw [hm0]; simp only [Nat.mul_zero, ite_true]
          ipm enter; ipm goal split left []
          · ipm goal pure; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
          · ipm frame!
        refine AtomSep.Entails.trans ?_
          (chain_clone_b33_wp (pl := pl) (heap := heap) (block := block) (srcBlock := srcBlock)
            (dq := dq) (cfg := cfg) (onExit := onExit) (ab := ab) (tailPost := tailPost)
            (sretPtr := sretPtr) (srcPtr := srcPtr) (ch := ch) (paF := paF) (saF := saF)
            hsret104 mc_ret o1 o2 (BitVec.ofNat 64 ck.key.length) (BitVec.zeroExtend 64 ck.index) o3 8#64
            (AtomSep.bupd_intro _))
        ipm intro ⟨hab64_, ho_pts, sCkP', ho_blk, hhp, hsret, hab0, hab72_, hc1, hc2, sv1, sv2, s3c, s3b, s3l, s3d, sCkC, sCkB, sCkL, sCkT, sCkIdx, sCkPad⟩
        ipm have hcck consuming [ho_pts, ho_blk] by hClonedCk
        ipm have hcmk by hcmk0
        ipm have svCk consuming [sCkC, sCkB, sCkL, sCkP', sCkT] by pack_rustVecU8Src_pos h72a h72b hcCkNe hpCk
        ipm have sck consuming [svCk, sCkIdx, sCkPad] by hpackCk
        ipm have sv3 consuming [s3c, s3b, s3l, s3d] by hpackMks
        ipm have hsrc consuming [sv1, sv2, sv3, sck] by pack_protoChainOwn_src hsrc104
        ipm frame!

/-- Whole-function V5 WP for `Chain::clone` (`ccSymMain`, entry `B0` through `B33`). -/
private theorem chain_clone_wp
    {pl : LinkPlacement} {heap : Nat → Nat → SepProp} {block srcBlock : BitVec 64 → Nat → SepProp}
    {dq : Dfrac} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {sretPtr srcPtr : BitVec 64} {ch : ProtoChainData} {physAvail slotsAvail : Nat}
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hbdd : ProtoChainCloneBounded ch)
    (hpa : amortizedProtoChainClonePhys ch ≤ physAvail)
    (hsa : amortizedProtoChainCloneSlots ch ≤ slotsAvail) :
    (ptsToUninit sretPtr 104 ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap physAvail slotsAvail) ⊢
      wpProgCall arm64V4Arch .erased chainCloneProg (chainCloneExt pl heap block dq) cfg onExit ccSymMain 0
        [.int .w64 sretPtr, .int .w64 srcPtr]
        (fun rets => matchGprList 1 rets (fun _ =>
          ProtoChainOwn block sretPtr .full ch ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗
          heap (physAvail - amortizedProtoChainClonePhys ch) (slotsAvail - amortizedProtoChainCloneSlots ch))) := by
  have hlt63 : MAX_MALLOC_REQ < 2 ^ 63 := max_malloc_req_lt_pow63
  have ⟨hsrkMax, hsrkpMax, _, _, _⟩ := hbdd
  have hpa_def : amortizedProtoChainClonePhys ch =
      vecU8ClonePhysCost ch.senderRatchetKey + vecU8ClonePhysCost ch.senderRatchetKeyPrivate +
      optChainKeyClonePhysCost ch.chainKey + amortizedVecMkClonePhys ch.messageKeys := rfl
  have hsa_def : amortizedProtoChainCloneSlots ch =
      vecU8CloneSlotsCost ch.senderRatchetKey + vecU8CloneSlotsCost ch.senderRatchetKeyPrivate +
      optChainKeyCloneSlotsCost ch.chainKey + amortizedVecMkCloneSlots ch.messageKeys := rfl
  have h1_toNat : (1#64 : BitVec 64).toNat = 1 := rfl
  have h24a : srcPtr + 24#64 + 8#64 = srcPtr + 32#64 := by bv_omega
  have h24b : srcPtr + 24#64 + 16#64 = srcPtr + 40#64 := by bv_omega
  prog_inline
  intro ab _
  dsimp only [chainCloneMidFn]
  have hMidEq : midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliRatchetChainClone_l2.allocas ab =
      (⌜(ab 0).toNat + 112 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 112) := by
    have hSz : cliRatchetChainClone_l2.allocas.map (·.size) = [112] := by decide +kernel
    cases hA : cliRatchetChainClone_l2.allocas with
    | nil => simp [hA] at hSz
    | cons d tl =>
      cases tl with
      | nil =>
        simp only [hA, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hSz
        rw [midAllocaRes_singleton, hSz]
        change (⌜(ab 0).toNat + 112 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 112 ∗ emp) = _
        rw [AtomSep.sepConj_emp]
      | cons _ _ => simp [hA] at hSz
  rw [hMidEq]
  have hExtractBnd :
      ((ptsToUninit sretPtr 104 ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap physAvail slotsAvail) ∗
        (⌜(ab 0).toNat + 112 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 112)) ⊢
      ⌜(ab 0).toNat + 112 ≤ 2 ^ 64⌝ ∗
      ((ptsToUninit sretPtr 104 ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap physAvail slotsAvail) ∗
        ptsToUninit (ab 0) 112) := by
    ipm intro ⟨h1, ⟨pure hb, h2⟩⟩
    ipm goal split left []
    · ipm goal pure; exact hb
    · ipm frame!
  refine AtomSep.Entails.trans hExtractBnd (AtomSep.pure_sepConj_elim_left fun habBnd => ?_)
  have hpureAb : (⌜(ab 0).toNat + 112 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 112 : SepProp) = ptsToUninit (ab 0) 112 := by
    apply AtomSep.Entails.antisymm
    · ipm intro ⟨pure _, h⟩; ipm frame!
    · ipm intro h; ipm goal split left []; · ipm goal pure; exact habBnd
      · ipm frame!
  rw [hpureAb]
  set paF := physAvail - amortizedProtoChainClonePhys ch
  set saF := slotsAvail - amortizedProtoChainCloneSlots ch
  set post : List Val → SepProp := fun rets =>
    |==> (ptsToUninit (ab 0) 112 ∗
      matchGprList 1 rets (fun _ =>
        ProtoChainOwn block sretPtr .full ch ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap paF saF))
  -- Helper: dispatch B4/B10's `(ld(src+72) + 1 == 0)` check into `chain_clone_b5_b11_wp`.
  have hCheckCkEq : ∀ (u0 o1 o2 : BitVec 64) (src104 : srcPtr.toNat + 104 ≤ 2 ^ 64) (pa2 sa2 : Nat),
      optChainKeyClonePhysCost ch.chainKey + amortizedVecMkClonePhys ch.messageKeys ≤ pa2 →
      optChainKeyCloneSlotsCost ch.chainKey + amortizedVecMkCloneSlots ch.messageKeys ≤ sa2 →
      pa2 - optChainKeyClonePhysCost ch.chainKey - amortizedVecMkClonePhys ch.messageKeys = paF →
      sa2 - optChainKeyCloneSlotsCost ch.chainKey - amortizedVecMkCloneSlots ch.messageKeys = saF →
      ∀ (w0 : BitVec 64),
      ((match ch.chainKey with | none => w0 = vecNoneNicheWord | some _ => w0 + 1#64 ≠ 0#64)) →
      (ptsToUninit sretPtr 104 ∗ ptsToUninit (ab 0) 112 ∗
        ClonedVecParts block o1 ch.senderRatchetKey ∗ ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗
        RustVecU8Own srcBlock srcPtr dq ch.senderRatchetKey ∗
        RustVecU8Own srcBlock (srcPtr + 24#64) dq ch.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyOwn srcBlock (srcPtr + 48#64) dq ch.messageKeys ∗
        OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey ∗ heap pa2 sa2) ⊢
      (if (w0 + 1#64 == 0#64) = true then
          wpBlockTerm (progArch arm64V4Arch .erased chainCloneProg (chainCloneExt pl heap block dq) cfg onExit)
            .erased (chainCloneExt pl heap block dq) cfg cliRatchetChainClone_l2 ab post
            (fun rets => |==> (ptsToUninit (ab 0) 112 ∗ matchGprList 1 rets (fun _ =>
              ProtoChainOwn block sretPtr .full ch ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap paF saF)))
            onExit 11
            [.int .w64 u0, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKey.length),
             .int .w64 srcPtr, .int .w64 (ab 0 + 112#64), .int .w64 o1,
             .int .w64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length), .int .w64 o2]
        else
          wpBlockTerm (progArch arm64V4Arch .erased chainCloneProg (chainCloneExt pl heap block dq) cfg onExit)
            .erased (chainCloneExt pl heap block dq) cfg cliRatchetChainClone_l2 ab post
            (fun rets => |==> (ptsToUninit (ab 0) 112 ∗ matchGprList 1 rets (fun _ =>
              ProtoChainOwn block sretPtr .full ch ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap paF saF)))
            onExit 5
            [.int .w64 u0, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKey.length),
             .int .w64 srcPtr, .int .w64 (ab 0 + 112#64), .int .w64 o1,
             .int .w64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length), .int .w64 o2]) := by
    intro u0 o1 o2 hsrc104 pa2 sa2 hpa2 hsa2 hpa2F hsa2F w0 hw0
    have hNext := chain_clone_b5_b11_wp (pl := pl) (heap := heap) (block := block) (srcBlock := srcBlock)
      (dq := dq) (cfg := cfg) (onExit := onExit) (ab := ab) (tailPost := post)
      (sretPtr := sretPtr) (srcPtr := srcPtr) (ch := ch) (pa2 := pa2) (sa2 := sa2) (paF := paF) (saF := saF)
      hsret104 hsrc104 hbdd hpa2 hsa2 hpa2F hsa2F u0 o1 o2
    cases hck : ch.chainKey with
    | none =>
      rw [hck] at hw0 hNext
      subst hw0
      have h0 : (vecNoneNicheWord + 1#64 == 0#64) = true := by decide +kernel
      rw [h0]; simp only [↓reduceIte]; exact hNext
    | some ck =>
      rw [hck] at hw0 hNext
      rw [beq_false_of_ne hw0]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hNext
  -- Helper: peek at `srcPtr + 72#64` (first u64 of `OptProtoChainKeyOwn`) so B4/B10 can load it.
  have hPeekCkWord :
      OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey ⊢
      ∃ₛ w0 : BitVec 64, ∃ₛ rest : SepProp,
        ⌜(match ch.chainKey with | none => w0 = vecNoneNicheWord | some _ => w0 + 1#64 ≠ 0#64) ∧
          ((ptsToU64 (srcPtr + 72#64) dq w0 ∗ rest) ⊢ OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey)⌝ ∗
        ptsToU64 (srcPtr + 72#64) dq w0 ∗ rest := by
    cases hck : ch.chainKey with
    | none =>
      ipm intro sck
      ipm have ⟨tail, pure ht, hw, htl⟩ consuming sck by
        (AtomSep.Entails.refl (OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq none))
      ipm goal exists vecNoneNicheWord
      ipm goal exists (ptsTo (srcPtr + 72#64 + 8#64) dq tail)
      ipm goal split left []
      · ipm goal pure
        refine ⟨rfl, ?_⟩
        dsimp only [OptProtoChainKeyOwn]
        ipm intro ⟨hw', htl'⟩; ipm goal exists tail; ipm goal split left []; · ipm goal pure; exact ht
        · ipm frame!
      · ipm frame!
    | some ck =>
      ipm intro sck
      ipm have ⟨pad, pure hp, sv, sidx, spad⟩ consuming sck by
        (AtomSep.Entails.refl (OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq (some ck)))
      ipm have ⟨cCk, bCk, pure hpCk, sC, sB, sL, sD⟩ consuming sv by
        (AtomSep.Entails.refl (RustVecU8Own srcBlock (srcPtr + 72#64) dq ck.key))
      ipm goal exists (BitVec.ofNat 64 cCk)
      ipm goal exists (ptsToU64 (srcPtr + 72#64 + 8#64) dq bCk ∗
        ptsToU64 (srcPtr + 72#64 + 16#64) dq (BitVec.ofNat 64 ck.key.length) ∗
        (if cCk = 0 then emp else ptsTo bCk dq ck.key ∗
          if dq = .full then ptsToUninit (bCk + BitVec.ofNat 64 ck.key.length) (cCk - ck.key.length) ∗
            srcBlock bCk cCk else emp) ∗
        ptsToU32 (srcPtr + 72#64 + 24#64) dq ck.index ∗ ptsTo (srcPtr + 72#64 + 28#64) dq pad)
      ipm goal split left []
      · ipm goal pure
        refine ⟨(fun h => by have h0 := ofNat64_add_one_ne_zero hpCk.2.2.1; rw [h] at h0; cases h0), ?_⟩
        dsimp only [OptProtoChainKeyOwn]
        ipm intro ⟨sC', sB', sL', sD', sidx', spad'⟩
        ipm goal exists pad; ipm goal split left []; · ipm goal pure; exact hp
        ipm have sv' consuming [sC', sB', sL', sD'] by pack_rustVecU8Src hpCk
        ipm frame!
      · ipm frame!
  -- Stage 2 cutpoint: B10 when `srkp = []`, B3 when `srkp ≠ []`.
  have hStage2 : ∀ (u0 o1 u1 u2 : BitVec 64) (hsrc104 : srcPtr.toNat + 104 ≤ 2 ^ 64)
      (c2 : Nat) (b2 : BitVec 64),
      ((srcPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ ch.senderRatchetKeyPrivate.length ≤ c2 ∧ c2 < 2 ^ 63 ∧
        b2 ≠ 0#64 ∧ b2.toNat + c2 ≤ 2 ^ 64) →
      (ptsToUninit sretPtr 104 ∗ ptsToUninit (ab 0) 112 ∗
        ClonedVecParts block o1 ch.senderRatchetKey ∗
        RustVecU8Own srcBlock srcPtr dq ch.senderRatchetKey ∗
        ptsToU64 (srcPtr + 24#64) dq (BitVec.ofNat 64 c2) ∗
        ptsToU64 (srcPtr + 32#64) dq b2 ∗
        ptsToU64 (srcPtr + 40#64) dq (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
        (if c2 = 0 then emp else ptsTo b2 dq ch.senderRatchetKeyPrivate ∗
          if dq = .full then ptsToUninit (b2 + BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length)
            (c2 - ch.senderRatchetKeyPrivate.length) ∗ srcBlock b2 c2 else emp) ∗
        VecProtoMessageKeyOwn srcBlock (srcPtr + 48#64) dq ch.messageKeys ∗
        OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey ∗
        heap (physAvail - vecU8ClonePhysCost ch.senderRatchetKey)
             (slotsAvail - vecU8CloneSlotsCost ch.senderRatchetKey)) ⊢
      if ch.senderRatchetKeyPrivate.length = 0 then
        wpBlockTerm (progArch arm64V4Arch .erased chainCloneProg (chainCloneExt pl heap block dq) cfg onExit)
          .erased (chainCloneExt pl heap block dq) cfg cliRatchetChainClone_l2 ab post post onExit 10
          [.int .w64 u0, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKey.length),
           .int .w64 srcPtr, .int .w64 (ab 0 + 112#64), .int .w64 o1,
           .int .w64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length)]
      else
        wpBlockTerm (progArch arm64V4Arch .erased chainCloneProg (chainCloneExt pl heap block dq) cfg onExit)
          .erased (chainCloneExt pl heap block dq) cfg cliRatchetChainClone_l2 ab post post onExit 3
          [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKey.length), .int .w64 srcPtr,
           .int .w64 (ab 0 + 112#64), .int .w64 o1,
           .int .w64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length), .int .w64 u1, .int .w64 u2] := by
    intro u0 o1 u1 u2 hsrc104 c2 b2 hp2
    set pa1 := physAvail - vecU8ClonePhysCost ch.senderRatchetKey
    set sa1 := slotsAvail - vecU8CloneSlotsCost ch.senderRatchetKey
    by_cases h20 : ch.senderRatchetKeyPrivate.length = 0
    · rw [ite_true_of h20]
      have hnil2 : ch.senderRatchetKeyPrivate = [] := List.eq_nil_of_length_eq_zero h20
      have ⟨hp0, hs0⟩ := vecU8_cost_zero h20
      have hUnp :
          (ptsToUninit sretPtr 104 ∗ ptsToUninit (ab 0) 112 ∗ ClonedVecParts block o1 ch.senderRatchetKey ∗
            RustVecU8Own srcBlock srcPtr dq ch.senderRatchetKey ∗
            ptsToU64 (srcPtr + 24#64) dq (BitVec.ofNat 64 c2) ∗ ptsToU64 (srcPtr + 32#64) dq b2 ∗
            ptsToU64 (srcPtr + 40#64) dq (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
            (if c2 = 0 then emp else ptsTo b2 dq ch.senderRatchetKeyPrivate ∗
              if dq = .full then ptsToUninit (b2 + BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length)
                (c2 - ch.senderRatchetKeyPrivate.length) ∗ srcBlock b2 c2 else emp) ∗
            VecProtoMessageKeyOwn srcBlock (srcPtr + 48#64) dq ch.messageKeys ∗
            OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey ∗ heap pa1 sa1) ⊢
          ∃ₛ w0 : BitVec 64, ∃ₛ ckRest : SepProp,
            ⌜(match ch.chainKey with | none => w0 = vecNoneNicheWord | some _ => w0 + 1#64 ≠ 0#64) ∧
              ((ptsToU64 (srcPtr + 72#64) dq w0 ∗ ckRest) ⊢ OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey)⌝ ∗
            (ptsToUninit sretPtr 104 ∗ ptsToUninit (ab 0) 112 ∗ ClonedVecParts block o1 ch.senderRatchetKey ∗
              RustVecU8Own srcBlock srcPtr dq ch.senderRatchetKey ∗
              RustVecU8Own srcBlock (srcPtr + 24#64) dq ch.senderRatchetKeyPrivate ∗
              VecProtoMessageKeyOwn srcBlock (srcPtr + 48#64) dq ch.messageKeys ∗
              ptsToU64 (srcPtr + 72#64) dq w0 ∗ ckRest ∗ heap pa1 sa1) := by
        ipm intro ⟨hsret, hab, hc1, sv1, s2c, s2b, s2l, s2d, sv3, sck, hhp⟩
        ipm have sv2 consuming [s2c, s2b, s2l, s2d] by pack_rustVecU8Src_off h24a h24b hp2
        ipm have ⟨w0, ckRest, pure hckW, hw0, hckR⟩ consuming sck by hPeekCkWord
        ipm goal exists w0; ipm goal exists ckRest
        ipm goal split left []; · ipm goal pure; exact hckW
        ipm frame!
      refine AtomSep.Entails.trans hUnp ?_
      refine AtomSep.sepExists_elim fun w0 => AtomSep.sepExists_elim fun ckRest =>
        AtomSep.pure_sepConj_elim_left fun ⟨hw0, hrepackCk⟩ => ?_
      prog_enter
      prog_steps_block
      have hNext := chain_clone_b5_b11_wp (pl := pl) (heap := heap) (block := block) (srcBlock := srcBlock)
        (dq := dq) (cfg := cfg) (onExit := onExit) (ab := ab) (tailPost := post)
        (sretPtr := sretPtr) (srcPtr := srcPtr) (ch := ch) (pa2 := pa1) (sa2 := sa1) (paF := paF) (saF := saF)
        hsret104 hsrc104 hbdd (by omega) (by omega) (by omega) (by omega) u0 o1 1#64
      cases hck : ch.chainKey with
      | none =>
        rw [hck] at hw0 hNext hrepackCk; subst hw0
        have hb : (vecNoneNicheWord + 1#64 != 0#64) = false := by decide +kernel
        rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
        refine AtomSep.Entails.trans ?_ hNext
        ipm intro ⟨hsret, hab, hc1, sv1, sv2, sv3, hw0_, hckR, hhp⟩
        ipm have hc2 by (show emp ⊢ ClonedVecParts block 1#64 ch.senderRatchetKeyPrivate by
          rw [hnil2]; exact clonedVecParts_empty block)
        ipm have sck consuming [hw0_, hckR] by hrepackCk
        ipm frame!
      | some ck =>
        rw [hck] at hw0 hNext hrepackCk
        have hb : (w0 + 1#64 != 0#64) = true := by simp [bne, beq_false_of_ne hw0]
        rw [hb]; simp only [↓reduceIte]
        refine AtomSep.Entails.trans ?_ hNext
        ipm intro ⟨hsret, hab, hc1, sv1, sv2, sv3, hw0_, hckR, hhp⟩
        ipm have hc2 by (show emp ⊢ ClonedVecParts block 1#64 ch.senderRatchetKeyPrivate by
          rw [hnil2]; exact clonedVecParts_empty block)
        ipm have sck consuming [hw0_, hckR] by hrepackCk
        ipm frame!
    · rw [ite_false_of h20]
      have hc2ne : c2 ≠ 0 := by omega
      have hlen_toNat : (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length).toNat = ch.senderRatchetKeyPrivate.length :=
        ofNat64_toNat (by omega)
      have ⟨hp_pos, hs_pos⟩ := vecU8_cost_pos h20
      rw [ite_false_of hc2ne]
      prog_enter
      prog_steps_block
      prog_ext_call! (chainCloneExt_shim pl heap block dq) => _
      prog_steps_block
      prog_ext_call! (chainCloneExt_allocStd pl heap block dq (pa1, sa1)) => o2
      · rw [hlen_toNat, h1_toNat]
        refine ⟨by omega, by omega, by decide +kernel, by omega, by omega, by omega⟩
      prog_steps_block
      refine strip_alloc_pure fun ho_ne _ ho_bnd => ?_
      rw [beq_false_of_ne ho_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_enter
      prog_steps_block
      refine AtomSep.Entails.trans (Q := ptsToUninit o2 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length).toNat ∗
        ptsTo b2 dq ch.senderRatchetKeyPrivate ∗
        (block o2 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length).toNat ∗
          heap (pa1 - mallocPhysCost (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length).toNat)
               (sa1 - mallocSlotsCost (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length).toNat) ∗
          ptsToUninit sretPtr 104 ∗ ptsToUninit (ab 0) 112 ∗
          ClonedVecParts block o1 ch.senderRatchetKey ∗
          RustVecU8Own srcBlock srcPtr dq ch.senderRatchetKey ∗
          ptsToU64 (srcPtr + 24#64) dq (BitVec.ofNat 64 c2) ∗ ptsToU64 (srcPtr + 32#64) dq b2 ∗
          ptsToU64 (srcPtr + 40#64) dq (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
          (if dq = .full then ptsToUninit (b2 + BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length)
            (c2 - ch.senderRatchetKeyPrivate.length) ∗ srcBlock b2 c2 else emp) ∗
          VecProtoMessageKeyOwn srcBlock (srcPtr + 48#64) dq ch.messageKeys ∗
          OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey))
        (by ipm intro ⟨⟨hu, hblk, hhp⟩, _, hsret, hab, hc1, sv1, s2c, s2b, s2l, ⟨s2p, s2t⟩, sv3, sck⟩; ipm frame!) ?_
      refine step_memcpy_call (bs := ch.senderRatchetKeyPrivate) rfl hlen_toNat.symm (by omega) (by omega) fun mc_ret => ?_
      have hUnpCk :
          (ptsTo o2 .full ch.senderRatchetKeyPrivate ∗ ptsTo b2 dq ch.senderRatchetKeyPrivate ∗
            block o2 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length).toNat ∗
            heap (pa1 - mallocPhysCost (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length).toNat)
                 (sa1 - mallocSlotsCost (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length).toNat) ∗
            ptsToUninit sretPtr 104 ∗ ptsToUninit (ab 0) 112 ∗
            ClonedVecParts block o1 ch.senderRatchetKey ∗
            RustVecU8Own srcBlock srcPtr dq ch.senderRatchetKey ∗
            ptsToU64 (srcPtr + 24#64) dq (BitVec.ofNat 64 c2) ∗ ptsToU64 (srcPtr + 32#64) dq b2 ∗
            ptsToU64 (srcPtr + 40#64) dq (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
            (if dq = .full then ptsToUninit (b2 + BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length)
              (c2 - ch.senderRatchetKeyPrivate.length) ∗ srcBlock b2 c2 else emp) ∗
            VecProtoMessageKeyOwn srcBlock (srcPtr + 48#64) dq ch.messageKeys ∗
            OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey) ⊢
          ∃ₛ w0 : BitVec 64, ∃ₛ ckRest : SepProp,
            ⌜(match ch.chainKey with | none => w0 = vecNoneNicheWord | some _ => w0 + 1#64 ≠ 0#64) ∧
              ((ptsToU64 (srcPtr + 72#64) dq w0 ∗ ckRest) ⊢ OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey)⌝ ∗
            (ptsToUninit sretPtr 104 ∗ ptsToUninit (ab 0) 112 ∗
              ClonedVecParts block o1 ch.senderRatchetKey ∗ ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗
              RustVecU8Own srcBlock srcPtr dq ch.senderRatchetKey ∗
              RustVecU8Own srcBlock (srcPtr + 24#64) dq ch.senderRatchetKeyPrivate ∗
              VecProtoMessageKeyOwn srcBlock (srcPtr + 48#64) dq ch.messageKeys ∗
              ptsToU64 (srcPtr + 72#64) dq w0 ∗ ckRest ∗
              heap (pa1 - vecU8ClonePhysCost ch.senderRatchetKeyPrivate)
                   (sa1 - vecU8CloneSlotsCost ch.senderRatchetKeyPrivate)) := by
        have hpa_e : pa1 - mallocPhysCost (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length).toNat =
            pa1 - vecU8ClonePhysCost ch.senderRatchetKeyPrivate := by rw [hlen_toNat]; omega
        have hsa_e : sa1 - mallocSlotsCost (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length).toNat =
            sa1 - vecU8CloneSlotsCost ch.senderRatchetKeyPrivate := by rw [hlen_toNat]; omega
        rw [hpa_e, hsa_e]
        ipm intro ⟨ho_pts, s2pts', ho_blk, hhp, hsret, hab, hc1, sv1, s2c, s2b, s2l, s2t, sv3, sck⟩
        ipm have hc2 consuming [ho_pts, ho_blk] by
          clonedVecParts_nonempty_bv h20 (by omega) ho_ne (by omega)
        ipm have sv2 consuming [s2c, s2b, s2l, s2pts', s2t] by pack_rustVecU8Src_pos h24a h24b hc2ne hp2
        ipm have ⟨w0, ckRest, pure hckW, hw0, hckR⟩ consuming sck by hPeekCkWord
        ipm goal exists w0; ipm goal exists ckRest
        ipm goal split left []; · ipm goal pure; exact hckW
        ipm frame!
      refine AtomSep.Entails.trans hUnpCk ?_
      refine AtomSep.sepExists_elim fun w0 => AtomSep.sepExists_elim fun ckRest =>
        AtomSep.pure_sepConj_elim_left fun ⟨hw0, hrepackCk⟩ => ?_
      prog_steps_block
      refine AtomSep.Entails.trans ?_
        (hCheckCkEq mc_ret o1 o2 hsrc104
          (pa1 - vecU8ClonePhysCost ch.senderRatchetKeyPrivate)
          (sa1 - vecU8CloneSlotsCost ch.senderRatchetKeyPrivate)
          (by omega) (by omega) (by omega) (by omega) w0 hw0)
      ipm intro ⟨hsret, hab, hc1, hc2, sv1, sv2, sv3, hw0_, hckR, hhp⟩
      ipm have sck consuming [hw0_, hckR] by hrepackCk
      ipm frame!
  -- Entry B0: unpack `ProtoChainOwn` (srk + srkp) and dispatch to B9 (srk = []) or B1→B2 (srk ≠ []).
  have hUnpackEntry :
      ((ptsToUninit sretPtr 104 ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap physAvail slotsAvail) ∗
        ptsToUninit (ab 0) 112) ⊢
      ∃ₛ c1 : Nat, ∃ₛ b1 : BitVec 64, ∃ₛ c2 : Nat, ∃ₛ b2 : BitVec 64,
        ⌜srcPtr.toNat + 104 ≤ 2 ^ 64 ∧
          (srcPtr.toNat + 24 ≤ 2 ^ 64 ∧ ch.senderRatchetKey.length ≤ c1 ∧ c1 < 2 ^ 63 ∧
            b1 ≠ 0#64 ∧ b1.toNat + c1 ≤ 2 ^ 64) ∧
          ((srcPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ ch.senderRatchetKeyPrivate.length ≤ c2 ∧ c2 < 2 ^ 63 ∧
            b2 ≠ 0#64 ∧ b2.toNat + c2 ≤ 2 ^ 64)⌝ ∗
        (ptsToUninit sretPtr 104 ∗ ptsToUninit (ab 0) 112 ∗
          ptsToU64 srcPtr dq (BitVec.ofNat 64 c1) ∗ ptsToU64 (srcPtr + 8#64) dq b1 ∗
          ptsToU64 (srcPtr + 16#64) dq (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
          (if c1 = 0 then emp else ptsTo b1 dq ch.senderRatchetKey ∗
            if dq = .full then ptsToUninit (b1 + BitVec.ofNat 64 ch.senderRatchetKey.length)
              (c1 - ch.senderRatchetKey.length) ∗ srcBlock b1 c1 else emp) ∗
          ptsToU64 (srcPtr + 24#64) dq (BitVec.ofNat 64 c2) ∗ ptsToU64 (srcPtr + 32#64) dq b2 ∗
          ptsToU64 (srcPtr + 40#64) dq (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
          (if c2 = 0 then emp else ptsTo b2 dq ch.senderRatchetKeyPrivate ∗
            if dq = .full then ptsToUninit (b2 + BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length)
              (c2 - ch.senderRatchetKeyPrivate.length) ∗ srcBlock b2 c2 else emp) ∗
          VecProtoMessageKeyOwn srcBlock (srcPtr + 48#64) dq ch.messageKeys ∗
          OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey ∗ heap physAvail slotsAvail) := by
    ipm intro ⟨⟨hsret, hsrc, hhp⟩, hab⟩
    ipm have ⟨pure hsrc104, sv1, sv2, sv3, sck⟩ consuming hsrc by
      (AtomSep.Entails.refl (ProtoChainOwn srcBlock srcPtr dq ch))
    ipm have ⟨c1, b1, pure hp1, s1c, s1b, s1l, s1d⟩ consuming sv1 by
      (AtomSep.Entails.refl (RustVecU8Own srcBlock srcPtr dq ch.senderRatchetKey))
    ipm have ⟨c2, b2, pure hp2, s2c, s2b, s2l, s2d⟩ consuming sv2 by
      unpack_rustVecU8Src_off h24a h24b
    ipm goal exists c1; ipm goal exists b1; ipm goal exists c2; ipm goal exists b2
    ipm goal split left []; · ipm goal pure; exact ⟨hsrc104, hp1, hp2⟩
    ipm frame!
  refine AtomSep.Entails.trans hUnpackEntry ?_
  refine AtomSep.sepExists_elim fun c1 => AtomSep.sepExists_elim fun b1 =>
    AtomSep.sepExists_elim fun c2 => AtomSep.sepExists_elim fun b2 =>
    AtomSep.pure_sepConj_elim_left fun ⟨hsrc104, hp1, hp2⟩ => ?_
  have h1_iff := ofNat64_eq_zero_iff (n := ch.senderRatchetKey.length) (by omega)
  have h2_iff := ofNat64_eq_zero_iff (n := ch.senderRatchetKeyPrivate.length) (by omega)
  prog_enter
  prog_steps_block
  wp_erased_split
  · intro h1_eq
    have h10 : ch.senderRatchetKey.length = 0 := h1_iff.mp h1_eq
    have hnil1 : ch.senderRatchetKey = [] := List.eq_nil_of_length_eq_zero h10
    have ⟨hp0, hs0⟩ := vecU8_cost_zero h10
    have hpa_e : physAvail = physAvail - vecU8ClonePhysCost ch.senderRatchetKey := by omega
    have hsa_e : slotsAvail = slotsAvail - vecU8CloneSlotsCost ch.senderRatchetKey := by omega
    prog_enter
    prog_steps_block
    rename_i v1 hv1 v2 hv2
    obtain ⟨u1, rfl⟩ := val_eq_int64 hv1
    obtain ⟨u2, rfl⟩ := val_eq_int64 hv2
    rw [hpa_e, hsa_e]
    wp_erased_split
    · intro h2_ne
      have h20 : ch.senderRatchetKeyPrivate.length ≠ 0 := fun h => by
        have h0 := h2_iff.mpr h; simp [bne, h0] at h2_ne
      have hS := hStage2 sretPtr 1#64 u1 u2 hsrc104 c2 b2 hp2
      rw [ite_false_of h20] at hS
      refine AtomSep.Entails.trans ?_ hS
      ipm intro ⟨hsret, hab, s1c, s1b, s1l, s1d, s2c, s2b, s2l, s2d, sv3, sck, hhp⟩
      ipm have hc1 by (show emp ⊢ ClonedVecParts block 1#64 ch.senderRatchetKey by
        rw [hnil1]; exact clonedVecParts_empty block)
      ipm have sv1 consuming [s1c, s1b, s1l, s1d] by pack_rustVecU8Src hp1
      ipm frame!
    · intro h2_eq
      have h20 : ch.senderRatchetKeyPrivate.length = 0 := by
        simp only [bne, Bool.not_eq_false'] at h2_eq; exact h2_iff.mp h2_eq
      have hS := hStage2 sretPtr 1#64 u1 u2 hsrc104 c2 b2 hp2
      rw [ite_true_of h20] at hS
      refine AtomSep.Entails.trans ?_ hS
      ipm intro ⟨hsret, hab, s1c, s1b, s1l, s1d, s2c, s2b, s2l, s2d, sv3, sck, hhp⟩
      ipm have hc1 by (show emp ⊢ ClonedVecParts block 1#64 ch.senderRatchetKey by
        rw [hnil1]; exact clonedVecParts_empty block)
      ipm have sv1 consuming [s1c, s1b, s1l, s1d] by pack_rustVecU8Src hp1
      ipm frame!
  · intro h1_ne
    have h10 : ch.senderRatchetKey.length ≠ 0 := fun h => by
      have := h1_iff.mpr h; rw [this] at h1_ne; cases h1_ne
    have hc1ne : c1 ≠ 0 := by omega
    have hlen_toNat : (BitVec.ofNat 64 ch.senderRatchetKey.length).toNat = ch.senderRatchetKey.length :=
      ofNat64_toNat (by omega)
    have ⟨hp_pos, hs_pos⟩ := vecU8_cost_pos h10
    rw [ite_false_of hc1ne]
    prog_enter
    prog_steps_block
    prog_ext_call! (chainCloneExt_shim pl heap block dq) => _
    prog_steps_block
    prog_ext_call! (chainCloneExt_allocStd pl heap block dq (physAvail, slotsAvail)) => o1
    · rw [hlen_toNat, h1_toNat]
      refine ⟨by omega, by omega, by decide +kernel, by omega, by omega, by omega⟩
    prog_steps_block
    refine strip_alloc_pure fun ho_ne _ ho_bnd => ?_
    rw [beq_false_of_ne ho_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_enter
    prog_steps_block
    rename_i v1 hv1 v2 hv2
    obtain ⟨u1, rfl⟩ := val_eq_int64 hv1
    obtain ⟨u2, rfl⟩ := val_eq_int64 hv2
    refine AtomSep.Entails.trans (Q := ptsToUninit o1 (BitVec.ofNat 64 ch.senderRatchetKey.length).toNat ∗
      ptsTo b1 dq ch.senderRatchetKey ∗
      (block o1 (BitVec.ofNat 64 ch.senderRatchetKey.length).toNat ∗
        heap (physAvail - mallocPhysCost (BitVec.ofNat 64 ch.senderRatchetKey.length).toNat)
             (slotsAvail - mallocSlotsCost (BitVec.ofNat 64 ch.senderRatchetKey.length).toNat) ∗
        ptsToUninit sretPtr 104 ∗ ptsToUninit (ab 0) 112 ∗
        ptsToU64 srcPtr dq (BitVec.ofNat 64 c1) ∗ ptsToU64 (srcPtr + 8#64) dq b1 ∗
        ptsToU64 (srcPtr + 16#64) dq (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
        (if dq = .full then ptsToUninit (b1 + BitVec.ofNat 64 ch.senderRatchetKey.length)
          (c1 - ch.senderRatchetKey.length) ∗ srcBlock b1 c1 else emp) ∗
        ptsToU64 (srcPtr + 24#64) dq (BitVec.ofNat 64 c2) ∗ ptsToU64 (srcPtr + 32#64) dq b2 ∗
        ptsToU64 (srcPtr + 40#64) dq (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
        (if c2 = 0 then emp else ptsTo b2 dq ch.senderRatchetKeyPrivate ∗
          if dq = .full then ptsToUninit (b2 + BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length)
            (c2 - ch.senderRatchetKeyPrivate.length) ∗ srcBlock b2 c2 else emp) ∗
        VecProtoMessageKeyOwn srcBlock (srcPtr + 48#64) dq ch.messageKeys ∗
        OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey))
      (by ipm intro ⟨⟨hu, hblk, hhp⟩, _, hsret, hab, s1c, s1b, s1l, ⟨s1p, s1t⟩, s2c, s2b, s2l, s2d, sv3, sck⟩; ipm frame!) ?_
    refine step_memcpy_call (bs := ch.senderRatchetKey) rfl hlen_toNat.symm (by omega) (by omega) fun mc_ret => ?_
    prog_steps_block
    have hpa_e : physAvail - mallocPhysCost (BitVec.ofNat 64 ch.senderRatchetKey.length).toNat =
        physAvail - vecU8ClonePhysCost ch.senderRatchetKey := by rw [hlen_toNat]; omega
    have hsa_e : slotsAvail - mallocSlotsCost (BitVec.ofNat 64 ch.senderRatchetKey.length).toNat =
        slotsAvail - vecU8CloneSlotsCost ch.senderRatchetKey := by rw [hlen_toNat]; omega
    rw [hpa_e, hsa_e]
    wp_erased_split
    · intro h2_eq
      have h20 : ch.senderRatchetKeyPrivate.length = 0 := h2_iff.mp h2_eq
      have hS := hStage2 mc_ret o1 u1 u2 hsrc104 c2 b2 hp2
      rw [ite_true_of h20] at hS
      refine AtomSep.Entails.trans ?_ hS
      ipm intro ⟨ho_pts, s1pts', ho_blk, hhp, hsret, hab, s1c, s1b, s1l, s1t, s2c, s2b, s2l, s2d, sv3, sck⟩
      ipm have hc1 consuming [ho_pts, ho_blk] by
        clonedVecParts_nonempty_bv h10 (by omega) ho_ne (by omega)
      ipm have sv1 consuming [s1c, s1b, s1l, s1pts', s1t] by pack_rustVecU8Src_pos rfl rfl hc1ne hp1
      ipm frame!
    · intro h2_ne
      have h20 : ch.senderRatchetKeyPrivate.length ≠ 0 := fun h => by
        have := h2_iff.mpr h; rw [this] at h2_ne; cases h2_ne
      have hS := hStage2 mc_ret o1 u1 u2 hsrc104 c2 b2 hp2
      rw [ite_false_of h20] at hS
      refine AtomSep.Entails.trans ?_ hS
      ipm intro ⟨ho_pts, s1pts', ho_blk, hhp, hsret, hab, s1c, s1b, s1l, s1t, s2c, s2b, s2l, s2d, sv3, sck⟩
      ipm have hc1 consuming [ho_pts, ho_blk] by
        clonedVecParts_nonempty_bv h10 (by omega) ho_ne (by omega)
      ipm have sv1 consuming [s1c, s1b, s1l, s1pts', s1t] by pack_rustVecU8Src_pos rfl rfl hc1ne hp1
      ipm frame!

public section

theorem amortized_chain_clone_raw_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (allocStackNeed : Nat)
    (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded chainCloneAtom pl)
    (hno_ven : ∀ off, pl.veneerAt chainCloneAtom.id off = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hmemcpy : ∀ bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs))
    (hmono : ∀ {pa' pa0 sa' sa0 : Nat}, pa' ≤ pa0 → sa' ≤ sa0 → heap pa0 sa0 ⊢ heap pa' sa')
    (halloc_am : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocAmortizedSpec heap block pa sa allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr chainCloneAtom.id) ctx
      (amortizedChainCloneSpec heap block srcBlock sretPtr srcPtr dq ch physAvail slotsAvail allocStackNeed) := by
  have hLinked := chainClone_progLinked heap block allocStackNeed dq hcode hno_ven hshim hmemcpy hmono halloc_am
  have hcc0 : (chainCloneExt pl heap block dq).callConvs.lookup 0 = some (aapcs64CallConv 2 1 0 0 false) := by
    change cliRatchetChainClone_ccTable.lookup 0 = some (aapcs64CallConv 2 1 0 0 false)
    decide +kernel
  have hOk := abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := ccSymMain) (ccId := 0) (nArgs := 2) (nRets := 1)
    (abiSpec := amortizedChainCloneSpec heap block srcBlock sretPtr srcPtr dq ch physAvail slotsAvail allocStackNeed)
    hLinked hcc0 (by change 208 + allocStackNeed ≤ 208 + allocStackNeed; exact Nat.le_refl _)
    (fun xs =>
      ⌜xs = [sretPtr, srcPtr] ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧ ProtoChainCloneBounded ch ∧
        amortizedProtoChainClonePhys ch ≤ physAvail ∧ amortizedProtoChainCloneSlots ch ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 104 ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap physAvail slotsAvail)
    (fun _ _ =>
      ProtoChainOwn block sretPtr .full ch ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗
      heap (physAvail - amortizedProtoChainClonePhys ch) (slotsAvail - amortizedProtoChainCloneSlots ch))
    (by
      intro rb; dsimp only [amortizedChainCloneSpec, aapcs64GprVals]
      ipm intro ⟨pure h, hsret, hsrc, hhp⟩
      rcases h with ⟨hx0, hx1, hs104, hbdd, hpa, hsa⟩
      ipm goal split left []; · ipm goal pure; exact ⟨by simp only [hx0, hx1], hs104, hbdd, hpa, hsa⟩
      ipm frame!)
    (by intro _ _; exact AtomSep.Entails.refl _)
    (by
      intro xs _
      refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right ctx _) ?_
      refine AtomSep.pure_sepConj_elim_left fun ⟨hxs, hs104, hbdd, hpa, hsa⟩ => ?_
      subst hxs
      exact chain_clone_wp hs104 hbdd hpa hsa)
  simpa [chainCloneExt, chainCloneSymAddr, Arm64EnvCtx.empty, ccSymMain] using hOk

theorem amortized_chain_clone_rd_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (allocStackNeed : Nat)
    (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hmono : ∀ {pa' pa0 sa' sa0 : Nat}, pa' ≤ pa0 → sa' ≤ sa0 → heap pa0 sa0 ⊢ heap pa' sa')
    (halloc_am : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocAmortizedSpec heap block pa sa allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr chainCloneAtom.id) ctx
      (amortizedChainCloneSpec heap block srcBlock sretPtr srcPtr dq ch physAvail slotsAvail allocStackNeed) :=
  amortized_chain_clone_raw_ok heap block allocStackNeed srcBlock sretPtr srcPtr dq ch physAvail slotsAvail
    (rd_ctx_chain_clone_code hctx) (hpl.no_veneers chainCloneAtom.id)
    (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt) (fun bs => memcpy_in_rd dq bs hpl hctx) hmono halloc_am

theorem amortized_chain_clone_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (allocStackNeed : Nat)
    (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hmono : ∀ {pa' pa0 sa' sa0 : Nat}, pa' ≤ pa0 → sa' ≤ sa0 → heap pa0 sa0 ⊢ heap pa' sa')
    (halloc_am : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocAmortizedSpec heap block pa sa allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr chainCloneAtom.id) ctx
      (amortizedChainCloneSpec heap block srcBlock sretPtr srcPtr dq ch physAvail slotsAvail allocStackNeed) :=
  amortized_chain_clone_raw_ok heap block allocStackNeed srcBlock sretPtr srcPtr dq ch physAvail slotsAvail
    (ctx_chain_clone_code hctx) (hpl.no_veneers chainCloneAtom.id)
    (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt) (fun bs => memcpy_in_hrm dq bs hpl hctx) hmono halloc_am

end

end LibsignalBinary.Proofs.Cli.SmallClonePool2
