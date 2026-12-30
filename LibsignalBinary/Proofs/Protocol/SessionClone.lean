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
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.AllocShims
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoV5SessionStructCloneDecomp
import LibsignalBinary.Proofs.Common.FastSep

/-! # `<SessionStructure as Clone>::clone` (`Protocol.SessionClone`) — ProofLib V5 `0-sorry` `AbiCallOk` contracts -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionClone

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs SepProp SepPersistent Entails emp ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add ptsToUninit_zero sepExists_intro sepExists_elim pure_sepConj_elim_left sepConj_assoc emp_sepConj sepConj_emp)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers FnSpecAt)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustAllocSym rustNoAllocShimSym rustNoAllocShimSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (unifiedRdlAllocSpec unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolSessionSerializeCtx ProtocolSessionSerializeCoreCtx protocolSessionSerializeCtx_to_core
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own VecProtoMessageKeyOwn OptProtoChainKeyOwn ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn OptProtoChainOwn ProtoPendingPreKeyData OptPendingPreKeyOwn ProtoPendingKyberData OptPendingKyberOwn ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp ofNat64_toNat ofNat64_eq_zero_iff reloc_protoChain vecU8ClonePhysCost vecU8CloneSlotsCost protoChainClonePhysCost protoChainCloneSlotsCost optChainClonePhysCost optChainCloneSlotsCost vecChainClonePhysCost vecChainCloneSlotsCost optPendingPreKeyClonePhysCost optPendingPreKeyCloneSlotsCost optPendingKyberClonePhysCost optPendingKyberCloneSlotsCost sessionStructureClonePhysCost sessionStructureCloneSlotsCost ProtoChainCloneBounded SessionStructureCloneBounded ClonedVecParts max_malloc_req_lt_pow63 clonedVecParts_empty clonedVecParts_nonempty pack_clonedVecParts pack_rustVecU8Src memcpy_u8_pure memcpy_in_rt ClonedVecChainParts pack_clonedVecChainParts ze64_trunc32)
open LibsignalBinary.Proofs.Protocol.SessionClone1 (protoChainCloneAtom protoChainCloneSym protoChainCloneSpec protoChainCloneSpec_frameX16 protoChainCloneSpec_frameX30 protoChainCloneCostSpec protoChainCloneCostSpec_frameX16 protoChainCloneCostSpec_frameX30 proto_chain_clone_atom_ok proto_chain_clone_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone2 (sessionStructureCloneAtom sessionStructureCloneSym chainSliceCost chainSliceCost_std_phys chainSliceCost_std_slots leBytes128_slice leBytes64_slice preKeyIdBytes optPreKeyId_eq_ptsTo)
open ProofLib.V4 (Val AllocaId SymId CallConvId V4CallSpec wpBlockTerm wpFnTerm)
open ProofLib.Arm64.V4 (Arm64EnvCtx Arm64CallCfg arm64V4Arch aapcs64CallConv FrameChunksAbLayout frameChunksAb)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg MidFn MidBlockCtx wpProgCall midAllocaRes)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr arm64ExtSound_withCallFam_abiCallOk_gpr arm64ProgLinked_empty arm64ProgLinked_add abiCallOk_of_wpProgCall_gpr aapcs64GprVals matchGprList)
open GeneratedLean.VDec.ProtoV5SessionStructCloneDecomp (protoSessionStructClone_cc protoSessionStructClone_ccTable protoSessionStructClone_hints protoSessionStructClone_l2 protoSessionStructClone_lowerSoundWith)

attribute [local simp] unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30 protoChainCloneCostSpec_frameX16 protoChainCloneCostSpec_frameX30

export LibsignalBinary.Proofs.Protocol.SessionClone0 (ProtoMessageKeyCloneBounded ProtoChainCloneBounded SessionStructureCloneBounded protoChainClonePhysCost protoChainCloneSlotsCost)
export LibsignalBinary.Proofs.Protocol.SessionClone0 (sessionStructureClonePhysCost sessionStructureCloneSlotsCost vecU8ClonePhysCost vecU8CloneSlotsCost)
export LibsignalBinary.Proofs.Protocol.SessionClone1 (protoChainCloneAtom protoChainCloneSym protoChainCloneSpec protoChainCloneSpec_frameX16 protoChainCloneSpec_frameX30)
export LibsignalBinary.Proofs.Protocol.SessionClone1 (proto_chain_clone_atom_ok proto_chain_clone_sym_ok)
export LibsignalBinary.Proofs.Protocol.SessionClone2 (sessionStructureCloneAtom sessionStructureCloneSym)

@[expose] def optChainCost (f : ProtoChainData → Nat) : Option ProtoChainData → Nat
  | none => 0
  | some ch => f ch
@[expose] def vecChainCost (rcBufF : Nat → Nat) (chF : ProtoChainData → Nat) (chs : List ProtoChainData) : Nat :=
  if chs.length = 0 then 0 else rcBufF (104 * chs.length) + chainSliceCost chF chs

@[expose] def sessionStructureCloneCostSpec (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (ssPhys ssSlots : ProtoSessionData → Nat)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (physAvail slotsAvail allocStackNeed : Nat) (chainStack : Nat := 208) : AbiSpec :=
  { stackNeed := (448 + chainStack) + allocStackNeed, pre := fun rb => ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧ SessionStructureCloneBounded sd ∧ ssPhys sd ≤ physAvail ∧ ssSlots sd ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 344 ∗ SessionStructureOwn srcBlock srcPtr dq sd ∗ heap physAvail slotsAvail, post := fun _ _ => SessionStructureOwn dstBlock sretPtr .full sd ∗ SessionStructureOwn srcBlock srcPtr dq sd ∗
      heap (physAvail - ssPhys sd) (slotsAvail - ssSlots sd) }
#derive_abi_frames sessionStructureCloneCostSpec

@[expose] def sessionStructureCloneSpec (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec :=
  { stackNeed := 656 + allocStackNeed, pre := fun rb => ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧ SessionStructureCloneBounded sd ∧ sessionStructureClonePhysCost sd ≤ physAvail ∧ sessionStructureCloneSlotsCost sd ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 344 ∗ SessionStructureOwn srcBlock srcPtr dq sd ∗ heap physAvail slotsAvail, post := fun _ _ => SessionStructureOwn dstBlock sretPtr .full sd ∗ SessionStructureOwn srcBlock srcPtr dq sd ∗
      heap (physAvail - sessionStructureClonePhysCost sd) (slotsAvail - sessionStructureCloneSlotsCost sd) }

/-! ## 1. Private Layout, Relocation, & Splitting Helpers -/

private theorem forget_ptsTo (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    ptsTo a .full bs ⊢ |==> ptsToUninit a n := h ▸ AtomSep.ptsTo_uninit_of_full a bs
private theorem forget_u64 (a v : BitVec 64) : ptsToU64 a .full v ⊢ |==> ptsToUninit a 8 :=
  forget_ptsTo a (leBytes64 v) 8 (by simp)
private theorem forget_u32 (a : BitVec 64) (v : BitVec 32) : ptsToU32 a .full v ⊢ |==> ptsToUninit a 4 :=
  forget_ptsTo a (leBytes32 v) 4 (by simp)
private theorem forget_16 (a : BitVec 64) (v : BitVec 128) : ptsTo a .full (leBytes128 v) ⊢ |==> ptsToUninit a 16 :=
  forget_ptsTo a (leBytes128 v) 16 (by simp)

private theorem ptsTo_eq_u64 (a : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 8) :
    ptsTo a .full bs = ptsToU64 a .full (word64OfBytesLE bs 0) := by
  dsimp only [ptsToU64]; rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
private theorem ptsTo_eq_u32 (a : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 4) :
    ptsTo a .full bs = ptsToU32 a .full (word32OfBytesLE bs 0) := by
  dsimp only [ptsToU32]; rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

private theorem ofNat64_add_one_ne_zero {x : Nat} (h63 : x < 2 ^ 63) :
    BitVec.ofNat 64 x + 1#64 ≠ 0#64 := by
  intro h; have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega

private theorem ofNat64_ne_zero {n : Nat} (hlt : n < 2 ^ 64) (hne : n ≠ 0) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro h; have := congrArg BitVec.toNat h; rw [ofNat64_toNat hlt] at this; exact hne this

private theorem mul_104_bv {n : Nat} (h : 104 * n < 2 ^ 64) :
    BitVec.ofNat 64 n * 104#64 = BitVec.ofNat 64 (104 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 104 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : n * 104 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 104 * n < 2 ^ 64), Nat.mul_comm]

private theorem val_ty_w64 {v : Val} (h : v.ty = .int .w64) : ∃ x : BitVec 64, v = .int .w64 x := by
  cases v with
  | int w x => cases w <;> first | exact ⟨x, rfl⟩ | simp [ProofLib.V4.Val.ty] at h
  | _ => simp [ProofLib.V4.Val.ty] at h

private theorem alloc_u8_pure (pf sf : Nat → Nat) {n pa sa : Nat}
    (hpos : 1 ≤ n) (hmax : n ≤ MAX_MALLOC_REQ) (hpa : pf n ≤ pa) (hsa : sf n ≤ sa) :
    1 ≤ (BitVec.ofNat 64 n).toNat ∧ (BitVec.ofNat 64 n).toNat ≤ MAX_MALLOC_REQ ∧
      (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 n).toNat ∧
      pf (BitVec.ofNat 64 n).toNat ≤ pa ∧ sf (BitVec.ofNat 64 n).toNat ≤ sa := by
  have hlt := max_malloc_req_lt_pow63
  rw [ofNat64_toNat (by omega)]; exact ⟨hpos, hmax, by decide +kernel, by change 1 ≤ _; omega, hpa, hsa⟩

private theorem frameChunks_ab1_eq {ab : AllocaId → BitVec 64}
    (h : FrameChunksAbLayout 448 protoSessionStructClone_hints.chunks ab) :
    ab 1 = ab 0 + 344#64 := by
  obtain ⟨sp0, _, rfl⟩ := h
  change sp0 + (-104#64) = (sp0 + (-448#64)) + 344#64
  bv_omega

private theorem optPpk_to_bytes (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (ppk : ProtoPendingPreKeyData) :
    OptPendingPreKeyOwn block ptr dq (some ppk) ⊢ ∃ₛ padOpt : List (BitVec 8), ∃ₛ padEnd : List (BitVec 8),
      ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4 ∧ (match ppk.preKeyId with | none => padOpt.length = 4 | some _ => padOpt.length = 0)⌝ ∗
      RustVecU8Own block ptr dq ppk.baseKey ∗ ptsTo (ptr + 24#64) dq (preKeyIdBytes ppk.preKeyId padOpt) ∗ ptsToU64 (ptr + 32#64) dq ppk.timestamp ∗ ptsToU32 (ptr + 40#64) dq ppk.signedPreKeyId ∗ ptsTo (ptr + 44#64) dq padEnd := by
  dsimp only [OptPendingPreKeyOwn]; refine sepExists_elim fun padEnd => pure_sepConj_elim_left fun ⟨h1, h2⟩ => ?_
  cases ppk.preKeyId with
  | none =>
    dsimp only; simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
    refine sepExists_elim fun padId => Entails.trans (by sep_perm : _ ⊢ ⌜padId.length = 4⌝ ∗ (ptsToU32 (ptr + 24#64) dq 0#32 ∗ ptsTo (ptr + 28#64) dq padId) ∗ RustVecU8Own block ptr dq ppk.baseKey ∗ ptsToU64 (ptr + 32#64) dq ppk.timestamp ∗ ptsToU32 (ptr + 40#64) dq ppk.signedPreKeyId ∗ ptsTo (ptr + 44#64) dq padEnd)
      (pure_sepConj_elim_left fun h4 => ?_)
    have h := optPreKeyId_eq_ptsTo (ptr + 24#64) dq none padId h4; dsimp only at h; rw [show (ptr + 24#64) + 4#64 = ptr + 28#64 by bv_omega] at h
    refine Entails.trans ?_ (sepExists_intro (fun po => ∃ₛ pe, _) padId); refine Entails.trans ?_ (sepExists_intro _ padEnd); rw [pure_eq_emp ⟨h1, h2, h4⟩, emp_sepConj, h]; sep_perm
  | some id =>
    dsimp only; have h := optPreKeyId_eq_ptsTo (ptr + 24#64) dq (some id) [] rfl; dsimp only at h; rw [show (ptr + 24#64) + 4#64 = ptr + 28#64 by bv_omega] at h
    refine Entails.trans ?_ (sepExists_intro (fun po => ∃ₛ pe, _) []); refine Entails.trans ?_ (sepExists_intro _ padEnd); rw [pure_eq_emp ⟨h1, h2, rfl⟩, emp_sepConj]; sep_rw [Entails.of_eq h]; sep_perm

private theorem optPpk_of_bytes (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (ppk : ProtoPendingPreKeyData)
    (padOpt padEnd : List (BitVec 8)) (h1 : ptr.toNat + 48 ≤ 2 ^ 64) (h2 : padEnd.length = 4) (h3 : match ppk.preKeyId with | none => padOpt.length = 4 | some _ => padOpt.length = 0) :
    (RustVecU8Own block ptr dq ppk.baseKey ∗ ptsTo (ptr + 24#64) dq (preKeyIdBytes ppk.preKeyId padOpt) ∗ ptsToU64 (ptr + 32#64) dq ppk.timestamp ∗ ptsToU32 (ptr + 40#64) dq ppk.signedPreKeyId ∗ ptsTo (ptr + 44#64) dq padEnd) ⊢
    OptPendingPreKeyOwn block ptr dq (some ppk) := by
  dsimp only [OptPendingPreKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ padEnd); rw [pure_eq_emp ⟨h1, h2⟩, emp_sepConj]
  revert h3; cases ppk.preKeyId <;> intro h3
  · dsimp only at h3 ⊢; have h := (optPreKeyId_eq_ptsTo (ptr + 24#64) dq none padOpt h3).symm; dsimp only at h; rw [h, show (ptr + 24#64) + 4#64 = ptr + 28#64 by bv_omega]
    have hid_pack : (ptsToU32 (ptr + 24#64) dq 0#32 ∗ ptsTo (ptr + 28#64) dq padOpt) ⊢ (∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗ ptsToU32 (ptr + 24#64) dq 0#32 ∗ ptsTo (ptr + 28#64) dq padId) := by
      refine Entails.trans ?_ (sepExists_intro _ padOpt); rw [pure_eq_emp h3, emp_sepConj]; exact Entails.rfl
    sep_rw [hid_pack]; sep_perm
  · rename_i id; dsimp only at h3 ⊢; have h := (optPreKeyId_eq_ptsTo (ptr + 24#64) dq (some id) padOpt h3).symm; dsimp only at h; rw [h, show (ptr + 24#64) + 4#64 = ptr + 28#64 by bv_omega]; sep_perm

private def ClonedOptScParts (block : BitVec 64 → Nat → SepProp) (dstScPtr wSc0 : BitVec 64)
    (q70 q80 q90 qa0 qb0 qc0 : BitVec 128) : Option ProtoChainData → SepProp
  | none => ⌜wSc0 = vecNoneNicheWord⌝
  | some sc => ∃ₛ bsSc : List (BitVec 8),
      ⌜bsSc.length = 104 ∧ leBytes64 wSc0 = (bsSc.drop 0).take 8 ∧
        leBytes128 q70 = (bsSc.drop 8).take 16 ∧ leBytes128 q80 = (bsSc.drop 24).take 16 ∧
        leBytes128 q90 = (bsSc.drop 40).take 16 ∧ leBytes128 qa0 = (bsSc.drop 56).take 16 ∧
        leBytes128 qb0 = (bsSc.drop 72).take 16 ∧ leBytes128 qc0 = (bsSc.drop 88).take 16⌝ ∗
      (ptsTo dstScPtr .full bsSc -∗ ProtoChainOwn block dstScPtr .full sc)

private def ClonedOptPpkParts (block : BitVec 64 → Nat → SepProp) (wCap wBuf wTs : BitVec 64)
    (wOpt0 wOpt1 wSpk : BitVec 32) : Option ProtoPendingPreKeyData → SepProp
  | none => ⌜wCap = vecNoneNicheWord⌝
  | some ppk => ⌜wCap = BitVec.ofNat 64 ppk.baseKey.length ∧ wTs = ppk.timestamp ∧ wSpk = ppk.signedPreKeyId⌝ ∗
      ClonedVecParts block wBuf ppk.baseKey ∗
      ∃ₛ padOpt : List (BitVec 8), ⌜(match ppk.preKeyId with | none => padOpt.length = 4 | some _ => padOpt.length = 0) ∧
        leBytes32 wOpt0 ++ leBytes32 wOpt1 = preKeyIdBytes ppk.preKeyId padOpt⌝

private def ClonedOptPkbParts (block : BitVec 64 → Nat → SepProp) (wCap wBuf : BitVec 64)
    (wId : BitVec 32) : Option ProtoPendingKyberData → SepProp
  | none => ⌜wCap = vecNoneNicheWord⌝
  | some pkb => ⌜wCap = BitVec.ofNat 64 pkb.ciphertext.length ∧ wId = pkb.preKeyId⌝ ∗ ClonedVecParts block wBuf pkb.ciphertext

private theorem pack_clonedOptScParts (block : BitVec 64 → Nat → SepProp) (dst wSc0 : BitVec 64)
    (q70 q80 q90 qa0 qb0 qc0 : BitVec 128) (opt : Option ProtoChainData) (hdst : dst.toNat + 104 ≤ 2 ^ 64) :
    (ptsToU64 dst .full wSc0 ∗ ptsTo (dst + 8#64) .full (leBytes128 q70) ∗ ptsTo (dst + 24#64) .full (leBytes128 q80) ∗
      ptsTo (dst + 40#64) .full (leBytes128 q90) ∗ ptsTo (dst + 56#64) .full (leBytes128 qa0) ∗
      ptsTo (dst + 72#64) .full (leBytes128 qb0) ∗ ptsTo (dst + 88#64) .full (leBytes128 qc0) ∗
      ClonedOptScParts block dst wSc0 q70 q80 q90 qa0 qb0 qc0 opt) ⊢
    OptProtoChainOwn block dst .full opt := by
  cases opt with
  | none =>
    dsimp only [ClonedOptScParts, OptProtoChainOwn]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜wSc0 = vecNoneNicheWord⌝ ∗ _) (pure_sepConj_elim_left fun hw => ?_)
    subst hw
    let tail := leBytes128 q70 ++ leBytes128 q80 ++ leBytes128 q90 ++ leBytes128 qa0 ++ leBytes128 qb0 ++ leBytes128 qc0
    have hjoin : (ptsTo (dst + 8#64) .full (leBytes128 q70) ∗ ptsTo (dst + 24#64) .full (leBytes128 q80) ∗
        ptsTo (dst + 40#64) .full (leBytes128 q90) ∗ ptsTo (dst + 56#64) .full (leBytes128 qa0) ∗
        ptsTo (dst + 72#64) .full (leBytes128 qb0) ∗ ptsTo (dst + 88#64) .full (leBytes128 qc0)) = ptsTo (dst + 8#64) .full tail := by
      dsimp only [tail]; repeat (rw [ptsTo_append (by simp)]; simp only [List.length_append, AtomSep.Pure.leBytes128_length, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc])
    refine Entails.trans ?_ (sepExists_intro (fun tail => ⌜dst.toNat + 104 ≤ 2 ^ 64 ∧ tail.length = 96⌝ ∗ ptsToU64 dst .full vecNoneNicheWord ∗ ptsTo (dst + 8#64) .full tail) tail)
    rw [pure_eq_emp (P := dst.toNat + 104 ≤ 2 ^ 64 ∧ tail.length = 96) ⟨hdst, by simp [tail]⟩, emp_sepConj, ← hjoin]; sep_perm
  | some sc =>
    dsimp only [ClonedOptScParts, OptProtoChainOwn]
    simp only [AtomSep.sepExists_sepConj_right]
    refine sepExists_elim fun bsSc => Entails.trans (by sep_perm : _ ⊢ ⌜bsSc.length = 104 ∧ leBytes64 wSc0 = (bsSc.drop 0).take 8 ∧ leBytes128 q70 = (bsSc.drop 8).take 16 ∧ leBytes128 q80 = (bsSc.drop 24).take 16 ∧ leBytes128 q90 = (bsSc.drop 40).take 16 ∧ leBytes128 qa0 = (bsSc.drop 56).take 16 ∧ leBytes128 qb0 = (bsSc.drop 72).take 16 ∧ leBytes128 qc0 = (bsSc.drop 88).take 16⌝ ∗ (ptsToU64 dst .full wSc0 ∗ ptsTo (dst + 8#64) .full (leBytes128 q70) ∗ ptsTo (dst + 24#64) .full (leBytes128 q80) ∗ ptsTo (dst + 40#64) .full (leBytes128 q90) ∗ ptsTo (dst + 56#64) .full (leBytes128 qa0) ∗ ptsTo (dst + 72#64) .full (leBytes128 qb0) ∗ ptsTo (dst + 88#64) .full (leBytes128 qc0) ∗ (ptsTo dst .full bsSc -∗ ProtoChainOwn block dst .full sc))) (pure_sepConj_elim_left fun ⟨hlen, h0, h8, h24, h40, h56, h72, h88⟩ => ?_)
    have hbs : leBytes64 wSc0 ++ leBytes128 q70 ++ leBytes128 q80 ++ leBytes128 q90 ++ leBytes128 qa0 ++ leBytes128 qb0 ++ leBytes128 qc0 = bsSc := by
      rw [h0, h8, h24, h40, h56, h72, h88]
      repeat (rw [SessionClone2.drop_take_merge]; simp only [Nat.reduceAdd])
      rw [List.drop_zero]; exact List.take_of_length_le (by omega)
    have hjoin : (ptsToU64 dst .full wSc0 ∗ ptsTo (dst + 8#64) .full (leBytes128 q70) ∗ ptsTo (dst + 24#64) .full (leBytes128 q80) ∗
        ptsTo (dst + 40#64) .full (leBytes128 q90) ∗ ptsTo (dst + 56#64) .full (leBytes128 qa0) ∗
        ptsTo (dst + 72#64) .full (leBytes128 qb0) ∗ ptsTo (dst + 88#64) .full (leBytes128 qc0)) = ptsTo dst .full bsSc := by
      rw [← hbs]; dsimp only [ptsToU64]
      repeat (rw [ptsTo_append (by simp)]; simp only [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes128_length, Nat.reduceAdd, sepConj_assoc])
    refine Entails.trans (by rw [← hjoin]; sep_perm : _ ⊢ ptsTo dst .full bsSc ∗ (ptsTo dst .full bsSc -∗ ProtoChainOwn block dst .full sc)) (AtomSep.sepImp_mp_symm _ _)

private theorem pack_clonedOptPpkParts (block : BitVec 64 → Nat → SepProp) (dst wCap wBuf wTs : BitVec 64)
    (wOpt0 wOpt1 wSpk : BitVec 32) (padEnd : List (BitVec 8)) (opt : Option ProtoPendingPreKeyData)
    (hdst : dst.toNat + 48 ≤ 2 ^ 64) (hpad : padEnd.length = 4) :
    (ptsToU64 dst .full wCap ∗ ptsToU64 (dst + 8#64) .full wBuf ∗ ptsToU64 (dst + 16#64) .full wCap ∗
      ptsToU32 (dst + 24#64) .full wOpt0 ∗ ptsToU32 (dst + 28#64) .full wOpt1 ∗
      ptsToU64 (dst + 32#64) .full wTs ∗ ptsToU32 (dst + 40#64) .full wSpk ∗ ptsTo (dst + 44#64) .full padEnd ∗
      ClonedOptPpkParts block wCap wBuf wTs wOpt0 wOpt1 wSpk opt) ⊢
    OptPendingPreKeyOwn block dst .full opt := by
  cases opt with
  | none =>
    dsimp only [ClonedOptPpkParts, OptPendingPreKeyOwn]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜wCap = vecNoneNicheWord⌝ ∗ _) (pure_sepConj_elim_left fun hw => ?_)
    subst hw
    let tail := leBytes64 wBuf ++ leBytes64 vecNoneNicheWord ++ leBytes32 wOpt0 ++ leBytes32 wOpt1 ++ leBytes64 wTs ++ leBytes32 wSpk ++ padEnd
    have hjoin : (ptsToU64 (dst + 8#64) .full wBuf ∗ ptsToU64 (dst + 16#64) .full vecNoneNicheWord ∗
        ptsToU32 (dst + 24#64) .full wOpt0 ∗ ptsToU32 (dst + 28#64) .full wOpt1 ∗
        ptsToU64 (dst + 32#64) .full wTs ∗ ptsToU32 (dst + 40#64) .full wSpk ∗ ptsTo (dst + 44#64) .full padEnd) = ptsTo (dst + 8#64) .full tail := by
      dsimp only [tail, ptsToU64, ptsToU32]
      repeat (rw [ptsTo_append (by simp [hpad])]; simp only [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc])
    refine Entails.trans ?_ (sepExists_intro (fun tail => ⌜dst.toNat + 48 ≤ 2 ^ 64 ∧ tail.length = 40⌝ ∗ ptsToU64 dst .full vecNoneNicheWord ∗ ptsTo (dst + 8#64) .full tail) tail)
    rw [pure_eq_emp (P := dst.toNat + 48 ≤ 2 ^ 64 ∧ tail.length = 40) ⟨hdst, by simp [tail, hpad]⟩, emp_sepConj, ← hjoin]; sep_perm
  | some ppk =>
    dsimp only [ClonedOptPpkParts]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜wCap = BitVec.ofNat 64 ppk.baseKey.length ∧ wTs = ppk.timestamp ∧ wSpk = ppk.signedPreKeyId⌝ ∗ _) (pure_sepConj_elim_left fun ⟨hwC, hwT, hwS⟩ => ?_)
    subst hwC hwT hwS
    simp only [AtomSep.sepExists_sepConj_right]
    refine sepExists_elim fun padOpt => Entails.trans (by sep_perm : _ ⊢ ⌜(match ppk.preKeyId with | none => padOpt.length = 4 | some _ => padOpt.length = 0) ∧ leBytes32 wOpt0 ++ leBytes32 wOpt1 = preKeyIdBytes ppk.preKeyId padOpt⌝ ∗ (ptsToU64 dst .full (BitVec.ofNat 64 ppk.baseKey.length) ∗ ptsToU64 (dst + 8#64) .full wBuf ∗ ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 ppk.baseKey.length) ∗ ptsToU32 (dst + 24#64) .full wOpt0 ∗ ptsToU32 (dst + 28#64) .full wOpt1 ∗ ptsToU64 (dst + 32#64) .full ppk.timestamp ∗ ptsToU32 (dst + 40#64) .full ppk.signedPreKeyId ∗ ptsTo (dst + 44#64) .full padEnd ∗ ClonedVecParts block wBuf ppk.baseKey)) (pure_sepConj_elim_left fun ⟨hpo, hbytes⟩ => ?_)
    have hopt : (ptsToU32 (dst + 24#64) .full wOpt0 ∗ ptsToU32 (dst + 28#64) .full wOpt1) = ptsTo (dst + 24#64) .full (preKeyIdBytes ppk.preKeyId padOpt) := by
      rw [← hbytes]; dsimp only [ptsToU32]; rw [ptsTo_append (by simp)]; simp only [AtomSep.Pure.leBytes32_length, BitVec.add_assoc, BitVec.reduceAdd]
    have hv := pack_clonedVecParts (block := block) (hdrPtr := dst) (outBuf := wBuf) (bs := ppk.baseKey) (by omega)
    refine Entails.trans ?_ (optPpk_of_bytes block dst .full ppk padOpt padEnd hdst hpad hpo)
    rw [← hopt]; sep_rw [hv]; sep_perm

private theorem pack_clonedOptPkbParts (block : BitVec 64 → Nat → SepProp) (dst wCap wBuf : BitVec 64)
    (wId : BitVec 32) (padEnd : List (BitVec 8)) (opt : Option ProtoPendingKyberData)
    (hdst : dst.toNat + 32 ≤ 2 ^ 64) (hpad : padEnd.length = 4) :
    (ptsToU64 dst .full wCap ∗ ptsToU64 (dst + 8#64) .full wBuf ∗ ptsToU64 (dst + 16#64) .full wCap ∗
      ptsToU32 (dst + 24#64) .full wId ∗ ptsTo (dst + 28#64) .full padEnd ∗
      ClonedOptPkbParts block wCap wBuf wId opt) ⊢
    OptPendingKyberOwn block dst .full opt := by
  cases opt with
  | none =>
    dsimp only [ClonedOptPkbParts, OptPendingKyberOwn]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜wCap = vecNoneNicheWord⌝ ∗ _) (pure_sepConj_elim_left fun hw => ?_)
    subst hw
    let tail := leBytes64 wBuf ++ leBytes64 vecNoneNicheWord ++ leBytes32 wId ++ padEnd
    have hjoin : (ptsToU64 (dst + 8#64) .full wBuf ∗ ptsToU64 (dst + 16#64) .full vecNoneNicheWord ∗
        ptsToU32 (dst + 24#64) .full wId ∗ ptsTo (dst + 28#64) .full padEnd) = ptsTo (dst + 8#64) .full tail := by
      dsimp only [tail, ptsToU64, ptsToU32]
      repeat (rw [ptsTo_append (by simp [hpad])]; simp only [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc])
    refine Entails.trans ?_ (sepExists_intro (fun tail => ⌜dst.toNat + 32 ≤ 2 ^ 64 ∧ tail.length = 24⌝ ∗ ptsToU64 dst .full vecNoneNicheWord ∗ ptsTo (dst + 8#64) .full tail) tail)
    rw [pure_eq_emp (P := dst.toNat + 32 ≤ 2 ^ 64 ∧ tail.length = 24) ⟨hdst, by simp [tail, hpad]⟩, emp_sepConj, ← hjoin]; sep_perm
  | some pkb =>
    dsimp only [ClonedOptPkbParts, OptPendingKyberOwn]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜wCap = BitVec.ofNat 64 pkb.ciphertext.length ∧ wId = pkb.preKeyId⌝ ∗ _) (pure_sepConj_elim_left fun ⟨hwC, hwI⟩ => ?_)
    subst hwC hwI
    refine Entails.trans ?_ (sepExists_intro (fun pad => ⌜dst.toNat + 32 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗ RustVecU8Own block dst .full pkb.ciphertext ∗ ptsToU32 (dst + 24#64) .full pkb.preKeyId ∗ ptsTo (dst + 28#64) .full pad) padEnd)
    rw [pure_eq_emp (P := dst.toNat + 32 ≤ 2 ^ 64 ∧ padEnd.length = 4) ⟨hdst, hpad⟩, emp_sepConj]
    have hv := pack_clonedVecParts (block := block) (hdrPtr := dst) (outBuf := wBuf) (bs := pkb.ciphertext) (by omega); sep_rw [hv]; sep_perm

private theorem split_104_b11 (a : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 104) :
    ptsTo a .full bs =
      (ptsToU64 a .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0) ∗
       ptsTo (a + 8#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 8 16) 0)) ∗
       ptsTo (a + 24#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 24 16) 0)) ∗
       ptsTo (a + 40#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 40 16) 0)) ∗
       ptsTo (a + 56#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 56 16) 0)) ∗
       ptsTo (a + 72#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 72 16) 0)) ∗
       ptsTo (a + 88#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 88 16) 0))) := by
  dsimp only [ptsToU64]
  rw [SessionClone2.leBytes64_slice bs 0 (by omega), SessionClone2.leBytes128_slice bs 8 (by omega),
      SessionClone2.leBytes128_slice bs 24 (by omega), SessionClone2.leBytes128_slice bs 40 (by omega),
      SessionClone2.leBytes128_slice bs 56 (by omega), SessionClone2.leBytes128_slice bs 72 (by omega),
      SessionClone2.leBytes128_slice bs 88 (by omega)]
  have hcat : (bs.drop 0).take 8 ++ (bs.drop 8).take 16 ++ (bs.drop 24).take 16 ++
      (bs.drop 40).take 16 ++ (bs.drop 56).take 16 ++ (bs.drop 72).take 16 ++ (bs.drop 88).take 16 = bs := by
    repeat (rw [SessionClone2.drop_take_merge]; simp only [Nat.reduceAdd])
    rw [List.drop_zero]; exact List.take_of_length_le (by omega)
  have hl : ∀ off k, off + k ≤ 104 → ((bs.drop off).take k).length = k := fun off k hk => by simp [h]; omega
  conv_lhs => rw [← hcat]
  repeat (rw [ptsTo_append (by simp [hl 8 16 (by decide +kernel), hl 24 16 (by decide +kernel), hl 40 16 (by decide +kernel), hl 56 16 (by decide +kernel), hl 72 16 (by decide +kernel), hl 88 16 (by decide +kernel)])]; simp only [List.length_append, hl 0 8 (by decide +kernel), hl 8 16 (by decide +kernel), hl 24 16 (by decide +kernel), hl 40 16 (by decide +kernel), hl 56 16 (by decide +kernel), hl 72 16 (by decide +kernel), Nat.reduceAdd])
  simp only [sepConj_assoc]

private theorem split_104_b15 (a : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 104) :
    ptsTo a .full bs =
      (ptsTo a .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 0 16) 0)) ∗
       ptsTo (a + 16#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 16 16) 0)) ∗
       ptsTo (a + 32#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 32 16) 0)) ∗
       ptsTo (a + 48#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 48 16) 0)) ∗
       ptsTo (a + 64#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 64 16) 0)) ∗
       ptsTo (a + 80#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 80 16) 0)) ∗
       ptsToU64 (a + 96#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 96 8) 0)) := by
  dsimp only [ptsToU64]
  rw [SessionClone2.leBytes128_slice bs 0 (by omega), SessionClone2.leBytes128_slice bs 16 (by omega),
      SessionClone2.leBytes128_slice bs 32 (by omega), SessionClone2.leBytes128_slice bs 48 (by omega),
      SessionClone2.leBytes128_slice bs 64 (by omega), SessionClone2.leBytes128_slice bs 80 (by omega),
      SessionClone2.leBytes64_slice bs 96 (by omega)]
  have hcat : (bs.drop 0).take 16 ++ (bs.drop 16).take 16 ++ (bs.drop 32).take 16 ++
      (bs.drop 48).take 16 ++ (bs.drop 64).take 16 ++ (bs.drop 80).take 16 ++ (bs.drop 96).take 8 = bs := by
    repeat (rw [SessionClone2.drop_take_merge]; simp only [Nat.reduceAdd])
    rw [List.drop_zero]; exact List.take_of_length_le (by omega)
  have hl : ∀ off k, off + k ≤ 104 → ((bs.drop off).take k).length = k := fun off k hk => by simp [h]; omega
  conv_lhs => rw [← hcat]
  repeat (rw [ptsTo_append (by simp [hl 16 16 (by decide +kernel), hl 32 16 (by decide +kernel), hl 48 16 (by decide +kernel), hl 64 16 (by decide +kernel), hl 80 16 (by decide +kernel), hl 96 8 (by decide +kernel)])]; simp only [List.length_append, hl 0 16 (by decide +kernel), hl 16 16 (by decide +kernel), hl 32 16 (by decide +kernel), hl 48 16 (by decide +kernel), hl 64 16 (by decide +kernel), hl 80 16 (by decide +kernel), Nat.reduceAdd])
  simp only [sepConj_assoc]

/-! ## 2. ProofLib V5 External Callee Specs & Linking -/

private theorem ccTable_lookup_0 :
    protoSessionStructClone_ccTable.lookup 0 = some (aapcs64CallConv 2 1 0 0 false) := by decide +kernel
private theorem ccTable_lookup_0_cc :
    protoSessionStructClone_ccTable.lookup 0 = some protoSessionStructClone_cc := by decide +kernel
private theorem ccTable_lookup_1 :
    protoSessionStructClone_ccTable.lookup 1 = some (aapcs64CallConv 0 0 0 0 false) := by decide +kernel
private theorem ccTable_lookup_2 :
    protoSessionStructClone_ccTable.lookup 2 = some (aapcs64CallConv 2 1 0 0 false) := by decide +kernel
private theorem ccTable_lookup_3 :
    protoSessionStructClone_ccTable.lookup 3 = some (aapcs64CallConv 3 1 0 0 false) := by decide +kernel

private abbrev allocPreFn (heap : Nat → Nat → SepProp) (allocPhys allocSlots : Nat → Nat) (pa sa : Nat) :
    List (BitVec 64) → SepProp
  | [sz, al] =>
      ⌜1 ≤ sz.toNat ∧ sz.toNat ≤ MAX_MALLOC_REQ ∧ al.toNat ≤ 16 ∧ al.toNat ≤ sz.toNat ∧
        allocPhys sz.toNat ≤ pa ∧ allocSlots sz.toNat ≤ sa⌝ ∗ heap pa sa
  | _ => ⌜False⌝

private abbrev allocPostFn (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (allocPhys allocSlots : Nat → Nat) (pa sa : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [sz, _], [ptr] =>
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + sz.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + sz.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr sz.toNat ∗ block ptr sz.toNat ∗ heap (pa - allocPhys sz.toNat) (sa - allocSlots sz.toNat)
  | _, _ => ⌜False⌝

private abbrev memcpyPreFn (dq : Dfrac) (bs : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [dst, src, n] =>
      ⌜bs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst n.toNat ∗ ptsTo src dq bs
  | _ => ⌜False⌝

private abbrev memcpyPostFn (dq : Dfrac) (bs : List (BitVec 8)) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, src, _], [ret] => ⌜ret = dst⌝ ∗ ptsTo dst .full bs ∗ ptsTo src dq bs
  | _, _ => ⌜False⌝

private abbrev chainPreFn (heap : Nat → Nat → SepProp) (srcBlock : BitVec 64 → Nat → SepProp)
    (chPhys chSlots : ProtoChainData → Nat) (sretP srcP : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (pa sa : Nat) : List (BitVec 64) → SepProp
  | [x0, x1] =>
      ⌜x0 = sretP ∧ x1 = srcP ∧ sretP.toNat + 104 ≤ 2 ^ 64 ∧ ProtoChainCloneBounded ch ∧
        chPhys ch ≤ pa ∧ chSlots ch ≤ sa⌝ ∗
      ptsToUninit sretP 104 ∗ ProtoChainOwn srcBlock srcP dq ch ∗ heap pa sa
  | _ => ⌜False⌝

private abbrev chainPostFn (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (chPhys chSlots : ProtoChainData → Nat) (sretP srcP : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (pa sa : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp :=
  fun _ _ =>
    ProtoChainOwn dstBlock sretP .full ch ∗ ProtoChainOwn srcBlock srcP dq ch ∗
    heap (pa - chPhys ch) (sa - chSlots ch)

private def noAllocV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 1 0 0 (fun _ => emp) (fun _ _ => emp)

private def allocV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (allocPhys allocSlots : Nat → Nat) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 2 1 (allocPreFn heap allocPhys allocSlots pa sa) (allocPostFn heap block allocPhys allocSlots pa sa)

private def memcpyV4Spec (dq : Dfrac) (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 3 3 1 (memcpyPreFn dq bs) (memcpyPostFn dq bs)

private def chainCloneV4Spec (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (chPhys chSlots : ProtoChainData → Nat) (sretP srcP : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 2 1 (chainPreFn heap srcBlock chPhys chSlots sretP srcP dq ch pa sa)
    (chainPostFn heap dstBlock srcBlock chPhys chSlots sretP srcP dq ch pa sa)

private def cloneBaseExt (pl : LinkPlacement) : Arm64EnvCtx :=
  { symAddr := fun
      | 0 => pl.symAddr rustNoAllocShimSym
      | 1 => pl.symAddr rustAllocSym
      | 2 => pl.symAddr "memcpy"
      | 3 => pl.atomAddr protoChainCloneAtom.id
      | 4 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
      | 5 => pl.atomAddr sessionStructureCloneAtom.id
      | _ => 0#64
    callConvs := protoSessionStructClone_ccTable
    calls := fun _ _ _ => False
    callsInd := fun _ _ _ => False }

private def cloneExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (chainHeap : Nat → Nat → SepProp) (rcBufPhys rcBufSlots : Nat → Nat)
    (chPhys chSlots : ProtoChainData → Nat) : Arm64EnvCtx :=
  (((((cloneBaseExt pl).withCall 0 1 noAllocV4Spec)
    |>.withCallFam 1 2 (fun p : Nat × Nat => allocV4Spec m.Heap m.Block mallocPhysCost mallocSlotsCost p.1 p.2))
    |>.withCallFam 1 2 (fun p : Nat × Nat => allocV4Spec chainHeap m.Block rcBufPhys rcBufSlots p.1 p.2))
    |>.withCallFam 2 3 (fun bs : List (BitVec 8) => memcpyV4Spec dq bs))
    |>.withCallFam 3 2 (fun x : BitVec 64 × BitVec 64 × ProtoChainData × Nat × Nat =>
      chainCloneV4Spec chainHeap m.Block srcBlock chPhys chSlots x.1 x.2.1 dq x.2.2.1 x.2.2.2.1 x.2.2.2.2)

private def cloneStackOf (allocStackNeed chainStack : Nat) : SymId → Nat
  | 0 => 0
  | 1 => allocStackNeed
  | 2 => 0
  | 3 => chainStack + allocStackNeed
  | 5 => 448 + (chainStack + allocStackNeed)
  | _ => 0

private def cloneProg : MidProg :=
  MidProg.add MidProg.empty 5
    { fn := protoSessionStructClone_l2
      cc := 0
      abPred := FrameChunksAbLayout protoSessionStructClone_hints.frameSize protoSessionStructClone_hints.chunks }

private theorem cloneExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {chainStack : Nat} (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (chainHeap : Nat → Nat → SepProp) (rcBufPhys rcBufSlots : Nat → Nat) (chPhys chSlots : ProtoChainData → Nat)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrcAlloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (unifiedRdlAllocSpec chainHeap m.Block MAX_MALLOC_REQ rcBufPhys rcBufSlots pa sa m.mallocStackNeed))
    (hchain : ∀ (sretPtr srcPtr : BitVec 64) (ch : ProtoChainData) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) ctx
        (protoChainCloneCostSpec chainHeap m.Block srcBlock chPhys chSlots sretPtr srcPtr dq ch pa sa m.mallocStackNeed chainStack)) :
    Arm64ExtSound onExit ctx (cloneExt m srcBlock dq chainHeap rcBufPhys rcBufSlots chPhys chSlots)
      (cloneStackOf m.mallocStackNeed chainStack) .sysv := by
  have h0 : Arm64ExtSound onExit ctx (cloneBaseExt pl) (cloneStackOf m.mallocStackNeed chainStack) .sysv :=
    fun _ _ _ _ _ h => False.elim h
  have h1 := arm64ExtSound_withCall_abiCallOk_gpr (sym := 0) (ccId := 1) (nArgs := 0) (nRets := 0)
    (abiSpec := rustNoAllocShimSpec) (preFn := fun _ => emp) (postFn := fun _ _ => emp)
    h0 ccTable_lookup_1 (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt)
  have h2 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 1) (ccId := 2) (nArgs := 2) (nRets := 1)
    (abiSpec := fun p : Nat × Nat => unifiedRdlAllocSpec m.Heap m.Block MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost p.1 p.2 m.mallocStackNeed)
    (preFn := fun p => allocPreFn m.Heap mallocPhysCost mallocSlotsCost p.1 p.2)
    (postFn := fun p => allocPostFn m.Heap m.Block mallocPhysCost mallocSlotsCost p.1 p.2)
    h1 ccTable_lookup_2 (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => rust_alloc_in_runtime_ctx m p.1 p.2 hpl.runtime hrt hm)
  have h3 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 1) (ccId := 2) (nArgs := 2) (nRets := 1)
    (abiSpec := fun p : Nat × Nat => unifiedRdlAllocSpec chainHeap m.Block MAX_MALLOC_REQ rcBufPhys rcBufSlots p.1 p.2 m.mallocStackNeed)
    (preFn := fun p => allocPreFn chainHeap rcBufPhys rcBufSlots p.1 p.2)
    (postFn := fun p => allocPostFn chainHeap m.Block rcBufPhys rcBufSlots p.1 p.2)
    h2 ccTable_lookup_2 (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => hrcAlloc p.1 p.2)
  have h4 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 2) (ccId := 3) (nArgs := 3) (nRets := 1)
    (abiSpec := fun bs : List (BitVec 8) => memcpyUninitSpec dq bs)
    (preFn := fun bs => memcpyPreFn dq bs) (postFn := fun bs => memcpyPostFn dq bs)
    h3 ccTable_lookup_3 (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.rfl) (fun bs rb0 rb1 => by
      change (ptsTo rb0.x0 .full bs ∗ ptsTo rb0.x1 dq bs ∗ ⌜rb1.x0 = rb0.x0⌝) ⊢
        (⌜rb1.x0 = rb0.x0⌝ ∗ ptsTo rb0.x0 .full bs ∗ ptsTo rb0.x1 dq bs)
      sep_perm)
    (fun bs => memcpy_in_rt dq bs hpl hrt)
  exact arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 3) (ccId := 2) (nArgs := 2) (nRets := 1)
    (abiSpec := fun x : BitVec 64 × BitVec 64 × ProtoChainData × Nat × Nat =>
      protoChainCloneCostSpec chainHeap m.Block srcBlock chPhys chSlots x.1 x.2.1 dq x.2.2.1 x.2.2.2.1 x.2.2.2.2 m.mallocStackNeed chainStack)
    (preFn := fun x => chainPreFn chainHeap srcBlock chPhys chSlots x.1 x.2.1 dq x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (postFn := fun x => chainPostFn chainHeap m.Block srcBlock chPhys chSlots x.1 x.2.1 dq x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    h4 ccTable_lookup_2 (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun x => hchain x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)

private theorem cloneProg_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {chainStack : Nat} (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (chainHeap : Nat → Nat → SepProp) (rcBufPhys rcBufSlots : Nat → Nat) (chPhys chSlots : ProtoChainData → Nat)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionSerializeCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrcAlloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (unifiedRdlAllocSpec chainHeap m.Block MAX_MALLOC_REQ rcBufPhys rcBufSlots pa sa m.mallocStackNeed))
    (hchain : ∀ (sretPtr srcPtr : BitVec 64) (ch : ProtoChainData) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) ctx
        (protoChainCloneCostSpec chainHeap m.Block srcBlock chPhys chSlots sretPtr srcPtr dq ch pa sa m.mallocStackNeed chainStack)) :
    Arm64ProgLinked onExit ctx cloneProg
      (cloneExt m srcBlock dq chainHeap rcBufPhys rcBufSlots chPhys chSlots)
      (cloneStackOf m.mallocStackNeed chainStack) .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded sessionStructureCloneAtom pl :=
    Entails.trans hctx (by unfold ProtocolSessionSerializeCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded sessionStructureCloneAtom pl := by
    have h0 := atomVeneersLoaded_of_noVeneers (atom := sessionStructureCloneAtom) (pl := pl) (hpl.no_veneers sessionStructureCloneAtom.id)
    exact Entails.trans (by sep_cancel : ctx ⊢ emp) h0
  refine arm64ProgLinked_add (arm64ProgLinked_empty (cloneExt_sound m srcBlock dq chainHeap rcBufPhys rcBufSlots chPhys chSlots hpl hrt hm hrcAlloc hchain))
    (cc := protoSessionStructClone_cc) ccTable_lookup_0_cc ?_
  intro envCtx hSym hInd hConv hEnv
  refine protoSessionStructClone_lowerSoundWith onExit pl ctx envCtx
    (chainStack + m.mallocStackNeed) (fun d => cloneStackOf m.mallocStackNeed chainStack d.sym)
    hcode hven ?_ ?_
  · intro d hd
    dsimp only [protoSessionStructClone_hints] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> (simp only [cloneStackOf]; omega)
  · intro desc calleeCc sig spec hd hLk hSig hCall
    dsimp only [protoSessionStructClone_hints] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, by simpa [cloneExt, cloneBaseExt, rustNoAllocShimSym] using hEnv 0 1 calleeCc sig spec hLk hSig hCall⟩
    · exact ⟨rfl, by simpa [cloneExt, cloneBaseExt, rustAllocSym] using hEnv 1 2 calleeCc sig spec hLk hSig hCall⟩
    · exact ⟨rfl, by simpa [cloneExt, cloneBaseExt] using hEnv 2 3 calleeCc sig spec hLk hSig hCall⟩
    · exact ⟨rfl, by
        have h := hEnv 3 2 calleeCc sig spec hLk hSig hCall
        simp only [cloneExt, cloneBaseExt, ProofLib.Arm64.V4.Arm64EnvCtx.withCall_symAddr,
          ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_symAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget,
          AtomSep.ObjLink.LinkPlacement.targetBase] at h ⊢
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl]
        simp only [BitVec.add_zero]
        exact h⟩
    · exact ⟨rfl, by simpa [cloneExt, cloneBaseExt] using hEnv 4 4 calleeCc sig spec hLk hSig hCall⟩

/-! ## 3. Staged ProofLib V5 Body (`CloneEnv` & Stages 7 → 0) -/

private structure CloneEnv where
  onExit : ProcessOutcome → Prop
  pl : LinkPlacement
  ctx : SepProp
  chainStack : Nat
  m : MallocngIface onExit pl
  srcBlock : BitVec 64 → Nat → SepProp
  sretPtr : BitVec 64
  srcPtr : BitVec 64
  dq : Dfrac
  sd : ProtoSessionData
  physAvail : Nat
  slotsAvail : Nat
  ssPhys : ProtoSessionData → Nat
  ssSlots : ProtoSessionData → Nat
  chainHeap : Nat → Nat → SepProp
  rcBufPhys : Nat → Nat
  rcBufSlots : Nat → Nat
  chPhys : ProtoChainData → Nat
  chSlots : ProtoChainData → Nat
  chPhys0 : Nat
  chSlots0 : Nat
  pa5 : Nat
  sa5 : Nat
  ab : AllocaId → BitVec 64
  cL : Nat
  bL : BitVec 64
  cR : Nat
  bR : BitVec 64
  cRt : Nat
  bRt : BitVec 64
  cChs : Nat
  bChs : BitVec 64
  cA : Nat
  bA : BitVec 64
  cP : Nat
  bP : BitVec 64
  hsret344 : sretPtr.toNat + 344 ≤ 2 ^ 64
  hsrc344 : srcPtr.toNat + 344 ≤ 2 ^ 64
  hab0_336 : (ab 0).toNat + 336 ≤ 2 ^ 64
  hab1_eq : ab 1 = ab 0 + 344#64
  hab1_8 : (ab 1).toNat + 8 ≤ 2 ^ 64
  hlocMax : sd.localIdentityPublic.length ≤ MAX_MALLOC_REQ
  hremMax : sd.remoteIdentityPublic.length ≤ MAX_MALLOC_REQ
  hrootMax : sd.rootKey.length ≤ MAX_MALLOC_REQ
  hscBnd : match sd.senderChain with | none => True | some sc => ProtoChainCloneBounded sc
  hchs104Max : 104 * sd.receiverChains.length ≤ MAX_MALLOC_REQ
  hchsAll : ∀ c ∈ sd.receiverChains, ProtoChainCloneBounded c
  hppkMax : match sd.pendingPreKey with | none => True | some ppk => ppk.baseKey.length ≤ MAX_MALLOC_REQ
  hpkbMax : match sd.pendingKyberPreKey with | none => True | some pkb => pkb.ciphertext.length ≤ MAX_MALLOC_REQ
  haliceMax : sd.aliceBaseKey.length ≤ MAX_MALLOC_REQ
  hpqMax : sd.pqRatchetState.length ≤ MAX_MALLOC_REQ
  hpa0 : ssPhys sd ≤ physAvail
  hsa0 : ssSlots sd ≤ slotsAvail
  hpre_le_p : vecU8ClonePhysCost sd.localIdentityPublic + vecU8ClonePhysCost sd.remoteIdentityPublic + vecU8ClonePhysCost sd.rootKey ≤ ssPhys sd
  hpre_le_s : vecU8CloneSlotsCost sd.localIdentityPublic + vecU8CloneSlotsCost sd.remoteIdentityPublic + vecU8CloneSlotsCost sd.rootKey ≤ ssSlots sd
  hch_le_p : optChainCost chPhys sd.senderChain + vecChainCost rcBufPhys chPhys sd.receiverChains ≤ chPhys0
  hch_le_s : optChainCost chSlots sd.senderChain + vecChainCost rcBufSlots chSlots sd.receiverChains ≤ chSlots0
  hpa5_le : optPendingPreKeyClonePhysCost sd.pendingPreKey + optPendingKyberClonePhysCost sd.pendingKyberPreKey + vecU8ClonePhysCost sd.aliceBaseKey + vecU8ClonePhysCost sd.pqRatchetState ≤ pa5
  hsa5_le : optPendingPreKeyCloneSlotsCost sd.pendingPreKey + optPendingKyberCloneSlotsCost sd.pendingKyberPreKey + vecU8CloneSlotsCost sd.aliceBaseKey + vecU8CloneSlotsCost sd.pqRatchetState ≤ sa5
  hpa5_cost : pa5 - optPendingPreKeyClonePhysCost sd.pendingPreKey - optPendingKyberClonePhysCost sd.pendingKyberPreKey - vecU8ClonePhysCost sd.aliceBaseKey - vecU8ClonePhysCost sd.pqRatchetState = physAvail - ssPhys sd
  hsa5_cost : sa5 - optPendingPreKeyCloneSlotsCost sd.pendingPreKey - optPendingKyberCloneSlotsCost sd.pendingKyberPreKey - vecU8CloneSlotsCost sd.aliceBaseKey - vecU8CloneSlotsCost sd.pqRatchetState = slotsAvail - ssSlots sd
  henter : m.Heap (physAvail - vecU8ClonePhysCost sd.localIdentityPublic - vecU8ClonePhysCost sd.remoteIdentityPublic - vecU8ClonePhysCost sd.rootKey)
                  (slotsAvail - vecU8CloneSlotsCost sd.localIdentityPublic - vecU8CloneSlotsCost sd.remoteIdentityPublic - vecU8CloneSlotsCost sd.rootKey) ⊢ chainHeap chPhys0 chSlots0
  hexit : chainHeap (chPhys0 - optChainCost chPhys sd.senderChain - vecChainCost rcBufPhys chPhys sd.receiverChains)
                    (chSlots0 - optChainCost chSlots sd.senderChain - vecChainCost rcBufSlots chSlots sd.receiverChains) ⊢ m.Heap pa5 sa5
  hsL24 : srcPtr.toNat + 24 ≤ 2 ^ 64
  hleL : sd.localIdentityPublic.length ≤ cL
  hcL63 : cL < 2 ^ 63
  hneL : bL ≠ 0#64
  hbndL : bL.toNat + cL ≤ 2 ^ 64
  hsR24 : (srcPtr + 24#64).toNat + 24 ≤ 2 ^ 64
  hleR : sd.remoteIdentityPublic.length ≤ cR
  hcR63 : cR < 2 ^ 63
  hneR : bR ≠ 0#64
  hbndR : bR.toNat + cR ≤ 2 ^ 64
  hsRt24 : (srcPtr + 48#64).toNat + 24 ≤ 2 ^ 64
  hleRt : sd.rootKey.length ≤ cRt
  hcRt63 : cRt < 2 ^ 63
  hneRt : bRt ≠ 0#64
  hbndRt : bRt.toNat + cRt ≤ 2 ^ 64
  hsChs24 : (srcPtr + 72#64).toNat + 24 ≤ 2 ^ 64
  hleChs : sd.receiverChains.length ≤ cChs
  hcChs63 : cChs < 2 ^ 63
  h104Chs : 104 * cChs < 2 ^ 63
  hneChs : bChs ≠ 0#64
  halChs : bChs.toNat % 8 = 0
  hbndChs : bChs.toNat + 104 * cChs ≤ 2 ^ 64
  hsA24 : (srcPtr + 96#64).toNat + 24 ≤ 2 ^ 64
  hleA : sd.aliceBaseKey.length ≤ cA
  hcA63 : cA < 2 ^ 63
  hneA : bA ≠ 0#64
  hbndA : bA.toNat + cA ≤ 2 ^ 64
  hsP24 : (srcPtr + 120#64).toNat + 24 ≤ 2 ^ 64
  hleP : sd.pqRatchetState.length ≤ cP
  hcP63 : cP < 2 ^ 63
  hneP : bP ≠ 0#64
  hbndP : bP.toNat + cP ≤ 2 ^ 64

private abbrev CloneEnv.ext (E : CloneEnv) : Arm64EnvCtx :=
  cloneExt E.m E.srcBlock E.dq E.chainHeap E.rcBufPhys E.rcBufSlots E.chPhys E.chSlots

private abbrev CloneEnv.post (E : CloneEnv) : List Val → SepProp :=
  fun rets =>
    |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep protoSessionStructClone_l2.allocas E.ab ∗
      matchGprList 1 rets (fun _ =>
        SessionStructureOwn E.m.Block E.sretPtr .full E.sd ∗
        SessionStructureOwn E.srcBlock E.srcPtr E.dq E.sd ∗
        E.m.Heap (E.physAvail - E.ssPhys E.sd) (E.slotsAvail - E.ssSlots E.sd)))

private abbrev CloneEnv.wpBlk (E : CloneEnv) (blk : Nat) (args : List Val) : SepProp :=
  wpBlockTerm
    (ProofLib.Core.V5.progArch arm64V4Arch .erased cloneProg E.ext { tlsBase := 0#64 } (fun o _ => E.onExit o))
    .erased E.ext { tlsBase := 0#64 } protoSessionStructClone_l2 E.ab E.post E.post (fun o _ => E.onExit o) blk args

private theorem CloneEnv.hCallNoAlloc (E : CloneEnv) : E.ext.calls 0 1 noAllocV4Spec :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
private theorem CloneEnv.hCallAllocStd (E : CloneEnv) (pa sa : Nat) :
    E.ext.calls 1 2 (allocV4Spec E.m.Heap E.m.Block mallocPhysCost mallocSlotsCost pa sa) :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, (pa, sa), rfl⟩)))
private theorem CloneEnv.hCallAllocChain (E : CloneEnv) (pa sa : Nat) :
    E.ext.calls 1 2 (allocV4Spec E.chainHeap E.m.Block E.rcBufPhys E.rcBufSlots pa sa) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, rfl, (pa, sa), rfl⟩))
private theorem CloneEnv.hCallMemcpy (E : CloneEnv) (bs : List (BitVec 8)) :
    E.ext.calls 2 3 (memcpyV4Spec E.dq bs) :=
  Or.inr (Or.inl ⟨rfl, rfl, bs, rfl⟩)
private theorem CloneEnv.hCallChain (E : CloneEnv) (sretP srcP : BitVec 64) (ch : ProtoChainData) (pa sa : Nat) :
    E.ext.calls 3 2 (chainCloneV4Spec E.chainHeap E.m.Block E.srcBlock E.chPhys E.chSlots sretP srcP E.dq ch pa sa) :=
  Or.inl ⟨rfl, rfl, (sretP, srcP, ch, pa, sa), rfl⟩

private def CloneEnv.pa1 (E : CloneEnv) : Nat := E.physAvail - vecU8ClonePhysCost E.sd.localIdentityPublic
private def CloneEnv.sa1 (E : CloneEnv) : Nat := E.slotsAvail - vecU8CloneSlotsCost E.sd.localIdentityPublic
private def CloneEnv.pa2 (E : CloneEnv) : Nat := E.pa1 - vecU8ClonePhysCost E.sd.remoteIdentityPublic
private def CloneEnv.sa2 (E : CloneEnv) : Nat := E.sa1 - vecU8CloneSlotsCost E.sd.remoteIdentityPublic
private def CloneEnv.chPhys1 (E : CloneEnv) : Nat := E.chPhys0 - optChainCost E.chPhys E.sd.senderChain
private def CloneEnv.chSlots1 (E : CloneEnv) : Nat := E.chSlots0 - optChainCost E.chSlots E.sd.senderChain
private def CloneEnv.pa6 (E : CloneEnv) : Nat := E.pa5 - optPendingPreKeyClonePhysCost E.sd.pendingPreKey
private def CloneEnv.sa6 (E : CloneEnv) : Nat := E.sa5 - optPendingPreKeyCloneSlotsCost E.sd.pendingPreKey
private def CloneEnv.pa7 (E : CloneEnv) : Nat := E.pa6 - optPendingKyberClonePhysCost E.sd.pendingKyberPreKey
private def CloneEnv.sa7 (E : CloneEnv) : Nat := E.sa6 - optPendingKyberCloneSlotsCost E.sd.pendingKyberPreKey
private def CloneEnv.pa8 (E : CloneEnv) : Nat := E.pa7 - vecU8ClonePhysCost E.sd.aliceBaseKey
private def CloneEnv.sa8 (E : CloneEnv) : Nat := E.sa7 - vecU8CloneSlotsCost E.sd.aliceBaseKey
private def CloneEnv.paEnd (E : CloneEnv) : Nat := E.physAvail - E.ssPhys E.sd
private def CloneEnv.saEnd (E : CloneEnv) : Nat := E.slotsAvail - E.ssSlots E.sd
private def CloneEnv.regWord (E : CloneEnv) : BitVec 64 :=
  word64OfBytesLE (leBytes32 E.sd.remoteRegistrationId ++ leBytes32 E.sd.localRegistrationId) 0

private theorem reg_ptsTo_eq (p : BitVec 64) (d : Dfrac) (rem loc : BitVec 32) :
    (ptsToU32 (p + 336#64) d rem ∗ ptsToU32 (p + 340#64) d loc) =
    ptsTo (p + 336#64) d (leBytes32 rem ++ leBytes32 loc) := by
  dsimp only [ptsToU32]; rw [ptsTo_append (by simp)]; simp [BitVec.add_assoc]

private def CloneEnv.SrcEarly (E : CloneEnv) : SepProp :=
  ptsToU64 E.srcPtr E.dq (BitVec.ofNat 64 E.cL) ∗ ptsToU64 (E.srcPtr + 8#64) E.dq E.bL ∗ ptsToU64 (E.srcPtr + 16#64) E.dq (BitVec.ofNat 64 E.sd.localIdentityPublic.length) ∗
    (if E.cL = 0 then emp else ptsTo E.bL E.dq E.sd.localIdentityPublic ∗ if E.dq = .full then ptsToUninit (E.bL + BitVec.ofNat 64 E.sd.localIdentityPublic.length) (E.cL - E.sd.localIdentityPublic.length) ∗ E.srcBlock E.bL E.cL else emp) ∗
  ptsToU64 (E.srcPtr + 24#64) E.dq (BitVec.ofNat 64 E.cR) ∗ ptsToU64 (E.srcPtr + 32#64) E.dq E.bR ∗ ptsToU64 (E.srcPtr + 40#64) E.dq (BitVec.ofNat 64 E.sd.remoteIdentityPublic.length) ∗
    (if E.cR = 0 then emp else ptsTo E.bR E.dq E.sd.remoteIdentityPublic ∗ if E.dq = .full then ptsToUninit (E.bR + BitVec.ofNat 64 E.sd.remoteIdentityPublic.length) (E.cR - E.sd.remoteIdentityPublic.length) ∗ E.srcBlock E.bR E.cR else emp) ∗
  ptsToU64 (E.srcPtr + 48#64) E.dq (BitVec.ofNat 64 E.cRt) ∗ ptsToU64 (E.srcPtr + 56#64) E.dq E.bRt ∗ ptsToU64 (E.srcPtr + 64#64) E.dq (BitVec.ofNat 64 E.sd.rootKey.length) ∗
    (if E.cRt = 0 then emp else ptsTo E.bRt E.dq E.sd.rootKey ∗ if E.dq = .full then ptsToUninit (E.bRt + BitVec.ofNat 64 E.sd.rootKey.length) (E.cRt - E.sd.rootKey.length) ∗ E.srcBlock E.bRt E.cRt else emp) ∗
  ptsToU32 (E.srcPtr + 328#64) E.dq E.sd.sessionVersion ∗ ptsToU32 (E.srcPtr + 332#64) E.dq E.sd.previousCounter

private def CloneEnv.SrcMid (E : CloneEnv) : SepProp :=
  ptsToU64 (E.srcPtr + 72#64) E.dq (BitVec.ofNat 64 E.cChs) ∗ ptsToU64 (E.srcPtr + 80#64) E.dq E.bChs ∗ ptsToU64 (E.srcPtr + 88#64) E.dq (BitVec.ofNat 64 E.sd.receiverChains.length) ∗
    (if E.cChs = 0 then emp else ProtoChainSliceOwn E.srcBlock E.bChs E.dq E.sd.receiverChains ∗ if E.dq = .full then ptsToUninit (E.bChs + BitVec.ofNat 64 (104 * E.sd.receiverChains.length)) (104 * (E.cChs - E.sd.receiverChains.length)) ∗ E.srcBlock E.bChs (104 * E.cChs) else emp) ∗
  OptProtoChainOwn E.srcBlock (E.srcPtr + 144#64) E.dq E.sd.senderChain

private def CloneEnv.SrcLate (E : CloneEnv) : SepProp :=
  ptsToU64 (E.srcPtr + 96#64) E.dq (BitVec.ofNat 64 E.cA) ∗ ptsToU64 (E.srcPtr + 104#64) E.dq E.bA ∗ ptsToU64 (E.srcPtr + 112#64) E.dq (BitVec.ofNat 64 E.sd.aliceBaseKey.length) ∗
    (if E.cA = 0 then emp else ptsTo E.bA E.dq E.sd.aliceBaseKey ∗ if E.dq = .full then ptsToUninit (E.bA + BitVec.ofNat 64 E.sd.aliceBaseKey.length) (E.cA - E.sd.aliceBaseKey.length) ∗ E.srcBlock E.bA E.cA else emp) ∗
  ptsToU64 (E.srcPtr + 120#64) E.dq (BitVec.ofNat 64 E.cP) ∗ ptsToU64 (E.srcPtr + 128#64) E.dq E.bP ∗ ptsToU64 (E.srcPtr + 136#64) E.dq (BitVec.ofNat 64 E.sd.pqRatchetState.length) ∗
    (if E.cP = 0 then emp else ptsTo E.bP E.dq E.sd.pqRatchetState ∗ if E.dq = .full then ptsToUninit (E.bP + BitVec.ofNat 64 E.sd.pqRatchetState.length) (E.cP - E.sd.pqRatchetState.length) ∗ E.srcBlock E.bP E.cP else emp) ∗
  OptPendingPreKeyOwn E.srcBlock (E.srcPtr + 248#64) E.dq E.sd.pendingPreKey ∗ OptPendingKyberOwn E.srcBlock (E.srcPtr + 296#64) E.dq E.sd.pendingKyberPreKey ∗
  ptsTo (E.srcPtr + 336#64) E.dq (leBytes32 E.sd.remoteRegistrationId ++ leBytes32 E.sd.localRegistrationId)

private theorem CloneEnv.packSrc (E : CloneEnv) :
    (E.SrcEarly ∗ E.SrcMid ∗ E.SrcLate) ⊢ SessionStructureOwn E.srcBlock E.srcPtr E.dq E.sd := by
  dsimp only [SessionStructureOwn, CloneEnv.SrcEarly, CloneEnv.SrcMid, CloneEnv.SrcLate]
  rw [pure_eq_emp E.hsrc344, emp_sepConj]
  have pL := pack_rustVecU8Src (block := E.srcBlock) (ptr := E.srcPtr) (bufPtr := E.bL) (dq := E.dq) (cap := E.cL) (bs := E.sd.localIdentityPublic) ⟨E.hsL24, E.hleL, E.hcL63, E.hneL, E.hbndL⟩
  have pR := pack_rustVecU8Src (block := E.srcBlock) (ptr := E.srcPtr + 24#64) (bufPtr := E.bR) (dq := E.dq) (cap := E.cR) (bs := E.sd.remoteIdentityPublic) ⟨E.hsR24, E.hleR, E.hcR63, E.hneR, E.hbndR⟩
  have pRt := pack_rustVecU8Src (block := E.srcBlock) (ptr := E.srcPtr + 48#64) (bufPtr := E.bRt) (dq := E.dq) (cap := E.cRt) (bs := E.sd.rootKey) ⟨E.hsRt24, E.hleRt, E.hcRt63, E.hneRt, E.hbndRt⟩
  have pA := pack_rustVecU8Src (block := E.srcBlock) (ptr := E.srcPtr + 96#64) (bufPtr := E.bA) (dq := E.dq) (cap := E.cA) (bs := E.sd.aliceBaseKey) ⟨E.hsA24, E.hleA, E.hcA63, E.hneA, E.hbndA⟩
  have pP := pack_rustVecU8Src (block := E.srcBlock) (ptr := E.srcPtr + 120#64) (bufPtr := E.bP) (dq := E.dq) (cap := E.cP) (bs := E.sd.pqRatchetState) ⟨E.hsP24, E.hleP, E.hcP63, E.hneP, E.hbndP⟩
  have pChs : (ptsToU64 (E.srcPtr + 72#64) E.dq (BitVec.ofNat 64 E.cChs) ∗ ptsToU64 (E.srcPtr + 80#64) E.dq E.bChs ∗ ptsToU64 (E.srcPtr + 88#64) E.dq (BitVec.ofNat 64 E.sd.receiverChains.length) ∗
      (if E.cChs = 0 then emp else ProtoChainSliceOwn E.srcBlock E.bChs E.dq E.sd.receiverChains ∗ if E.dq = .full then ptsToUninit (E.bChs + BitVec.ofNat 64 (104 * E.sd.receiverChains.length)) (104 * (E.cChs - E.sd.receiverChains.length)) ∗ E.srcBlock E.bChs (104 * E.cChs) else emp)) ⊢
      VecProtoChainOwn E.srcBlock (E.srcPtr + 72#64) E.dq E.sd.receiverChains := by
    dsimp only [VecProtoChainOwn]; refine Entails.trans ?_ (sepExists_intro _ E.cChs); refine Entails.trans ?_ (sepExists_intro _ E.bChs)
    rw [pure_eq_emp ⟨E.hsChs24, E.hleChs, E.hcChs63, E.h104Chs, E.hneChs, E.halChs, E.hbndChs⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at pL pR pRt pA pP
  rw [← reg_ptsTo_eq E.srcPtr E.dq E.sd.remoteRegistrationId E.sd.localRegistrationId]; sep_rw [pL, pR, pRt, pA, pP, pChs]; sep_perm

private def CloneEnv.AbUnused (E : CloneEnv) : SepProp :=
  ptsToUninit (E.ab 0) 8 ∗ ptsToUninit (E.ab 0 + 56#64) 4 ∗ ptsToUninit (E.ab 0 + 104#64) 4 ∗
  ptsToUninit (E.ab 0 + 208#64) 8 ∗ ptsToUninit (E.ab 0 + 216#64) 104 ∗ ptsToUninit (E.ab 0 + 320#64) 16

private def CloneEnv.AbEarly (E : CloneEnv) (oLoc oRem oRoot : BitVec 64) : SepProp :=
  ptsToU64 (E.ab 0 + 344#64) .full (BitVec.ofNat 64 E.sd.localIdentityPublic.length) ∗
  ptsToU32 (E.ab 0 + 60#64) .full E.sd.previousCounter ∗ ptsToU64 (E.ab 0 + 64#64) .full oRoot ∗
  ptsToU64 (E.ab 0 + 72#64) .full (BitVec.ofNat 64 E.sd.rootKey.length) ∗
  ptsToU64 (E.ab 0 + 80#64) .full oRem ∗ ptsToU64 (E.ab 0 + 88#64) .full (BitVec.ofNat 64 E.sd.remoteIdentityPublic.length) ∗
  ptsToU64 (E.ab 0 + 96#64) .full oLoc ∗ ptsToU32 (E.ab 0 + 108#64) .full E.sd.sessionVersion

private def CloneEnv.AbSc (E : CloneEnv) (wSc0 : BitVec 64) (q70 q80 q90 qa0 qb0 qc0 : BitVec 128) : SepProp :=
  ptsToU64 (E.ab 0 + 48#64) .full wSc0 ∗ ptsTo (E.ab 0 + 112#64) .full (leBytes128 q70) ∗
  ptsTo (E.ab 0 + 128#64) .full (leBytes128 q80) ∗ ptsTo (E.ab 0 + 144#64) .full (leBytes128 q90) ∗
  ptsTo (E.ab 0 + 160#64) .full (leBytes128 qa0) ∗ ptsTo (E.ab 0 + 176#64) .full (leBytes128 qb0) ∗
  ptsTo (E.ab 0 + 192#64) .full (leBytes128 qc0)

private def CloneEnv.AbPpk (E : CloneEnv) (wPpkTs wPpkBuf : BitVec 64) (wPpkSpk : BitVec 32) : SepProp :=
  ptsToU64 (E.ab 0 + 16#64) .full wPpkTs ∗ ptsToU64 (E.ab 0 + 24#64) .full wPpkBuf ∗ ptsToU32 (E.ab 0 + 36#64) .full wPpkSpk

private def CloneEnv.AbPkb (E : CloneEnv) (wKbCap wKbBuf : BitVec 64) (wKbId : BitVec 32) : SepProp :=
  ptsToU64 (E.ab 0 + 8#64) .full wKbBuf ∗ ptsToU32 (E.ab 0 + 32#64) .full wKbId ∗ ptsToU64 (E.ab 0 + 40#64) .full wKbCap

private def CloneEnv.ClonedEarly (E : CloneEnv) (oLoc oRem oRoot oChs wSc0 : BitVec 64) (q70 q80 q90 qa0 qb0 qc0 : BitVec 128) : SepProp :=
  ClonedVecParts E.m.Block oLoc E.sd.localIdentityPublic ∗ ClonedVecParts E.m.Block oRem E.sd.remoteIdentityPublic ∗
  ClonedVecParts E.m.Block oRoot E.sd.rootKey ∗ ClonedVecChainParts E.m.Block oChs E.sd.receiverChains ∗
  ClonedOptScParts E.m.Block (E.sretPtr + 144#64) wSc0 q70 q80 q90 qa0 qb0 qc0 E.sd.senderChain

private theorem materialize_wpOps_load {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w : ProofLib.V4.MemW} {addrVar : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {Pre F : SepProp} (addr : BitVec 64) (len : Nat)
    (hPull : Pre ⊢ ptsToUninit addr len ∗ F)
    (hCont : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ F) ⊢
        ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit)
          .erased ext cfg ab onExit (.load w addrVar :: rest) env k) :
    Pre ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit)
        .erased ext cfg ab onExit (.load w addrVar :: rest) env k :=
  Entails.trans hPull
    ((ProofLib.Arm64.V5.instElimUninitArm64ProgWpOpsLoad P ext cfg ab onExit w addrVar rest env k).elim_uninit
      addr len F hCont)

private theorem split_uninit_ab0_v5 (a : BitVec 64) :
    ptsToUninit a 336 =
      (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 8 ∗ ptsToUninit (a + 16#64) 8 ∗ ptsToUninit (a + 24#64) 8 ∗
       ptsToUninit (a + 32#64) 4 ∗ ptsToUninit (a + 36#64) 4 ∗ ptsToUninit (a + 40#64) 8 ∗ ptsToUninit (a + 48#64) 8 ∗
       ptsToUninit (a + 56#64) 4 ∗ ptsToUninit (a + 60#64) 4 ∗ ptsToUninit (a + 64#64) 8 ∗ ptsToUninit (a + 72#64) 8 ∗
       ptsToUninit (a + 80#64) 8 ∗ ptsToUninit (a + 88#64) 8 ∗ ptsToUninit (a + 96#64) 8 ∗ ptsToUninit (a + 104#64) 4 ∗
       ptsToUninit (a + 108#64) 4 ∗ ptsToUninit (a + 112#64) 16 ∗ ptsToUninit (a + 128#64) 16 ∗ ptsToUninit (a + 144#64) 16 ∗
       ptsToUninit (a + 160#64) 16 ∗ ptsToUninit (a + 176#64) 16 ∗ ptsToUninit (a + 192#64) 16 ∗ ptsToUninit (a + 208#64) 8 ∗
       ptsToUninit (a + 216#64) 104 ∗ ptsToUninit (a + 320#64) 16) := by
  have h1 : ∀ (p : BitVec 64) (m n : Nat), m + n ≤ 2 ^ 64 → ptsToUninit p (m + n) = ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n :=
    fun p m n h => ptsToUninit_add (addr := p) (m := m) (n := n) h
  rw [show (336 : Nat) = 8 + 328 from rfl, h1 _ _ _ (by decide +kernel), show (328 : Nat) = 8 + 320 from rfl, h1 _ _ _ (by decide +kernel),
    show (320 : Nat) = 8 + 312 from rfl, h1 _ _ _ (by decide +kernel), show (312 : Nat) = 8 + 304 from rfl, h1 _ _ _ (by decide +kernel),
    show (304 : Nat) = 4 + 300 from rfl, h1 _ _ _ (by decide +kernel), show (300 : Nat) = 4 + 296 from rfl, h1 _ _ _ (by decide +kernel),
    show (296 : Nat) = 8 + 288 from rfl, h1 _ _ _ (by decide +kernel), show (288 : Nat) = 8 + 280 from rfl, h1 _ _ _ (by decide +kernel),
    show (280 : Nat) = 4 + 276 from rfl, h1 _ _ _ (by decide +kernel), show (276 : Nat) = 4 + 272 from rfl, h1 _ _ _ (by decide +kernel),
    show (272 : Nat) = 8 + 264 from rfl, h1 _ _ _ (by decide +kernel), show (264 : Nat) = 8 + 256 from rfl, h1 _ _ _ (by decide +kernel),
    show (256 : Nat) = 8 + 248 from rfl, h1 _ _ _ (by decide +kernel), show (248 : Nat) = 8 + 240 from rfl, h1 _ _ _ (by decide +kernel),
    show (240 : Nat) = 8 + 232 from rfl, h1 _ _ _ (by decide +kernel), show (232 : Nat) = 4 + 228 from rfl, h1 _ _ _ (by decide +kernel),
    show (228 : Nat) = 4 + 224 from rfl, h1 _ _ _ (by decide +kernel), show (224 : Nat) = 16 + 208 from rfl, h1 _ _ _ (by decide +kernel),
    show (208 : Nat) = 16 + 192 from rfl, h1 _ _ _ (by decide +kernel), show (192 : Nat) = 16 + 176 from rfl, h1 _ _ _ (by decide +kernel),
    show (176 : Nat) = 16 + 160 from rfl, h1 _ _ _ (by decide +kernel), show (160 : Nat) = 16 + 144 from rfl, h1 _ _ _ (by decide +kernel),
    show (144 : Nat) = 16 + 128 from rfl, h1 _ _ _ (by decide +kernel), show (128 : Nat) = 8 + 120 from rfl, h1 _ _ _ (by decide +kernel),
    show (120 : Nat) = 104 + 16 from rfl, h1 _ _ _ (by decide +kernel)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem CloneEnv.reclaim_allocas (E : CloneEnv)
    (oLoc oRem oRoot wSc0 wPpkTs wPpkBuf wKbCap wKbBuf : BitVec 64)
    (wPpkSpk wKbId : BitVec 32) (q70 q80 q90 qa0 qb0 qc0 : BitVec 128) :
    (E.AbUnused ∗ E.AbEarly oLoc oRem oRoot ∗ E.AbSc wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
     E.AbPpk wPpkTs wPpkBuf wPpkSpk ∗ E.AbPkb wKbCap wKbBuf wKbId) ⊢
    |==> midAllocaRes AtomSep.IPM.instIpmLogicAtomSep protoSessionStructClone_l2.allocas E.ab := by
  have hAlloc : midAllocaRes AtomSep.IPM.instIpmLogicAtomSep protoSessionStructClone_l2.allocas E.ab =
      (⌜(E.ab 0).toNat + 336 ≤ 2 ^ 64⌝ ∗ ptsToUninit (E.ab 0) 336 ∗ ⌜(E.ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit (E.ab 1) 8 ∗ emp) := by
    have ha : protoSessionStructClone_l2.allocas = [{ size := 336, align := 16 }, { size := 8, align := 8 }] := by decide +kernel
    rw [ha]; rfl
  rw [hAlloc, pure_eq_emp E.hab0_336, pure_eq_emp E.hab1_8, emp_sepConj, emp_sepConj, sepConj_emp, split_uninit_ab0_v5 (E.ab 0)]
  dsimp only [CloneEnv.AbUnused, CloneEnv.AbEarly, CloneEnv.AbSc, CloneEnv.AbPpk, CloneEnv.AbPkb]
  rw [← E.hab1_eq]
  sep_rw [forget_u64 (E.ab 1) (BitVec.ofNat 64 E.sd.localIdentityPublic.length), forget_u64 (E.ab 0 + 8#64) wKbBuf,
    forget_u64 (E.ab 0 + 16#64) wPpkTs, forget_u64 (E.ab 0 + 24#64) wPpkBuf, forget_u32 (E.ab 0 + 32#64) wKbId,
    forget_u32 (E.ab 0 + 36#64) wPpkSpk, forget_u64 (E.ab 0 + 40#64) wKbCap, forget_u64 (E.ab 0 + 48#64) wSc0,
    forget_u32 (E.ab 0 + 60#64) E.sd.previousCounter, forget_u64 (E.ab 0 + 64#64) oRoot,
    forget_u64 (E.ab 0 + 72#64) (BitVec.ofNat 64 E.sd.rootKey.length), forget_u64 (E.ab 0 + 80#64) oRem,
    forget_u64 (E.ab 0 + 88#64) (BitVec.ofNat 64 E.sd.remoteIdentityPublic.length), forget_u64 (E.ab 0 + 96#64) oLoc,
    forget_u32 (E.ab 0 + 108#64) E.sd.sessionVersion, forget_16 (E.ab 0 + 112#64) q70, forget_16 (E.ab 0 + 128#64) q80,
    forget_16 (E.ab 0 + 144#64) q90, forget_16 (E.ab 0 + 160#64) qa0, forget_16 (E.ab 0 + 176#64) qb0, forget_16 (E.ab 0 + 192#64) qc0]
  exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)

private theorem stage7_b37 (E : CloneEnv)
    (oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wKbCap wKbBuf oA oP wOpt0 wOpt1 x0e : BitVec 64)
    (wPpkSpk wKbId : BitVec 32) (q70 q80 q90 qa0 qb0 qc0 v8 : BitVec 128) (P0 : SepProp)
    (hP0 : P0 ⊢ |==> ptsToUninit (E.ab 0) 8)
    (hv8 : v8.truncate 64 = E.regWord) :
    (ptsToUninit E.sretPtr 344 ∗ P0 ∗
     ptsToUninit (E.ab 0 + 56#64) 4 ∗ ptsToUninit (E.ab 0 + 104#64) 4 ∗
     ptsToUninit (E.ab 0 + 208#64) 8 ∗ ptsToUninit (E.ab 0 + 216#64) 104 ∗ ptsToUninit (E.ab 0 + 320#64) 16 ∗
     E.AbEarly oLoc oRem oRoot ∗ E.AbSc wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
     E.AbPpk wPpkTs wPpkBuf wPpkSpk ∗ E.AbPkb wKbCap wKbBuf wKbId ∗
     E.ClonedEarly oLoc oRem oRoot oChs wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
     ClonedOptPpkParts E.m.Block wPpkCap wPpkBuf wPpkTs (wOpt0.truncate 32) (wOpt1.truncate 32) wPpkSpk E.sd.pendingPreKey ∗
     ClonedOptPkbParts E.m.Block wKbCap wKbBuf wKbId E.sd.pendingKyberPreKey ∗
     ClonedVecParts E.m.Block oA E.sd.aliceBaseKey ∗ ClonedVecParts E.m.Block oP E.sd.pqRatchetState ∗
     E.SrcEarly ∗ E.SrcMid ∗ E.SrcLate ∗ E.m.Heap E.paEnd E.saEnd) ⊢
    E.wpBlk 37
      [.int .w64 x0e, .int .w64 E.sretPtr, .int .w64 (BitVec.ofNat 64 E.sd.aliceBaseKey.length),
       .int .w64 (BitVec.ofNat 64 E.sd.pqRatchetState.length), .int .w64 oP, .int .w64 (E.ab 0 + 352#64),
       .int .w64 wOpt0, .int .w64 wOpt1, .int .w64 oChs, .int .w64 wPpkCap, .int .w64 oA,
       .int .w64 (BitVec.ofNat 64 E.sd.receiverChains.length), .v128 v8] := by
  dsimp only [CloneEnv.AbEarly, CloneEnv.AbSc, CloneEnv.AbPpk, CloneEnv.AbPkb]
  prog_alloca_split E.sretPtr into [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 16, 16, 16, 16, 16, 16, 8, 8, 8, 4, 4, 8, 4, 4, 8, 8, 8, 4, 4, 4, 4, 8]
  prog_enter
  prog_pure_n 1
  refine materialize_wpOps_load (E.sretPtr + 292#64) 4 (by sep_perm) fun ppkPad4 hppkPad4 => ?_
  refine materialize_wpOps_load (E.sretPtr + 324#64) 4 (by sep_perm) fun kbPad4 hkbPad4 => ?_
  prog_steps_block
  dsimp only [CloneEnv.ClonedEarly, CloneEnv.paEnd, CloneEnv.saEnd, CloneEnv.post, ProofLib.V4.Val.encodeLE, matchGprList]
  rw [hv8]
  have hreg : leBytes64 E.regWord = leBytes32 E.sd.remoteRegistrationId ++ leBytes32 E.sd.localRegistrationId := by
    dsimp only [CloneEnv.regWord]; rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp), List.drop_zero, List.take_of_length_le (by simp)]
  have hL := pack_clonedVecParts (block := E.m.Block) (hdrPtr := E.sretPtr) (outBuf := oLoc) (bs := E.sd.localIdentityPublic) (by have := E.hsret344; omega)
  have hR := pack_clonedVecParts (block := E.m.Block) (hdrPtr := E.sretPtr + 24#64) (outBuf := oRem) (bs := E.sd.remoteIdentityPublic) (by have := E.hsret344; bv_omega)
  have hRt := pack_clonedVecParts (block := E.m.Block) (hdrPtr := E.sretPtr + 48#64) (outBuf := oRoot) (bs := E.sd.rootKey) (by have := E.hsret344; bv_omega)
  have hChs := pack_clonedVecChainParts (block := E.m.Block) (hdrPtr := E.sretPtr + 72#64) (outBuf := oChs) (chs := E.sd.receiverChains) (by have := E.hsret344; bv_omega)
  have hA := pack_clonedVecParts (block := E.m.Block) (hdrPtr := E.sretPtr + 96#64) (outBuf := oA) (bs := E.sd.aliceBaseKey) (by have := E.hsret344; bv_omega)
  have hP := pack_clonedVecParts (block := E.m.Block) (hdrPtr := E.sretPtr + 120#64) (outBuf := oP) (bs := E.sd.pqRatchetState) (by have := E.hsret344; bv_omega)
  have hSc := pack_clonedOptScParts E.m.Block (E.sretPtr + 144#64) wSc0 q70 q80 q90 qa0 qb0 qc0 E.sd.senderChain (by have := E.hsret344; bv_omega)
  have hPpk := pack_clonedOptPpkParts E.m.Block (E.sretPtr + 248#64) wPpkCap wPpkBuf wPpkTs (wOpt0.truncate 32) (wOpt1.truncate 32) wPpkSpk ppkPad4 E.sd.pendingPreKey (by have := E.hsret344; bv_omega) hppkPad4
  have hPkb := pack_clonedOptPkbParts E.m.Block (E.sretPtr + 296#64) wKbCap wKbBuf wKbId kbPad4 E.sd.pendingKyberPreKey (by have := E.hsret344; bv_omega) hkbPad4
  have hpackDst : (RustVecU8Own E.m.Block E.sretPtr .full E.sd.localIdentityPublic ∗ RustVecU8Own E.m.Block (E.sretPtr + 24#64) .full E.sd.remoteIdentityPublic ∗ RustVecU8Own E.m.Block (E.sretPtr + 48#64) .full E.sd.rootKey ∗ VecProtoChainOwn E.m.Block (E.sretPtr + 72#64) .full E.sd.receiverChains ∗ RustVecU8Own E.m.Block (E.sretPtr + 96#64) .full E.sd.aliceBaseKey ∗ RustVecU8Own E.m.Block (E.sretPtr + 120#64) .full E.sd.pqRatchetState ∗ OptProtoChainOwn E.m.Block (E.sretPtr + 144#64) .full E.sd.senderChain ∗ OptPendingPreKeyOwn E.m.Block (E.sretPtr + 248#64) .full E.sd.pendingPreKey ∗ OptPendingKyberOwn E.m.Block (E.sretPtr + 296#64) .full E.sd.pendingKyberPreKey ∗ ptsToU32 (E.sretPtr + 328#64) .full E.sd.sessionVersion ∗ ptsToU32 (E.sretPtr + 332#64) .full E.sd.previousCounter ∗ ptsTo (E.sretPtr + 336#64) .full (leBytes32 E.sd.remoteRegistrationId ++ leBytes32 E.sd.localRegistrationId)) ⊢ SessionStructureOwn E.m.Block E.sretPtr .full E.sd := by
    dsimp only [SessionStructureOwn]; rw [pure_eq_emp E.hsret344, emp_sepConj, ← reg_ptsTo_eq E.sretPtr .full]; sep_perm
  have hRec := E.reclaim_allocas oLoc oRem oRoot wSc0 wPpkTs wPpkBuf wKbCap wKbBuf wPpkSpk wKbId q70 q80 q90 qa0 qb0 qc0
  dsimp only [CloneEnv.AbUnused, CloneEnv.AbEarly, CloneEnv.AbSc, CloneEnv.AbPpk, CloneEnv.AbPkb] at hRec
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64, ptsToU32] at hL hR hRt hChs hA hP hSc hPpk hPkb hpackDst hRec ⊢
  rw [hreg]
  sep_rw [hP0, E.packSrc, hL, hR, hRt, hChs, hA, hP, hSc, hPpk, hPkb, hpackDst, hRec]
  exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)

private theorem stage6_pq (E : CloneEnv)
    (oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wKbCap wKbBuf oA wOpt0 wOpt1 x0p : BitVec 64)
    (wPpkSpk wKbId : BitVec 32) (q70 q80 q90 qa0 qb0 qc0 v8 : BitVec 128)
    (hv8 : v8.truncate 64 = E.regWord) :
    (ptsToUninit E.sretPtr 344 ∗ E.AbUnused ∗ E.AbEarly oLoc oRem oRoot ∗ E.AbSc wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
     E.AbPpk wPpkTs wPpkBuf wPpkSpk ∗ E.AbPkb wKbCap wKbBuf wKbId ∗
     E.ClonedEarly oLoc oRem oRoot oChs wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
     ClonedOptPpkParts E.m.Block wPpkCap wPpkBuf wPpkTs (wOpt0.truncate 32) (wOpt1.truncate 32) wPpkSpk E.sd.pendingPreKey ∗
     ClonedOptPkbParts E.m.Block wKbCap wKbBuf wKbId E.sd.pendingKyberPreKey ∗
     ClonedVecParts E.m.Block oA E.sd.aliceBaseKey ∗ E.SrcEarly ∗ E.SrcMid ∗ E.SrcLate ∗ E.m.Heap E.pa8 E.sa8) ⊢
    E.wpBlk (if E.sd.pqRatchetState.length = 0 then 36 else 32)
      (if E.sd.pqRatchetState.length = 0
       then [.int .w64 x0p, .int .w64 E.sretPtr, .int .w64 (BitVec.ofNat 64 E.sd.aliceBaseKey.length),
             .int .w64 (BitVec.ofNat 64 E.sd.pqRatchetState.length), .int .w64 (E.ab 0 + 352#64),
             .int .w64 wOpt0, .int .w64 wOpt1, .int .w64 oChs, .int .w64 wPpkCap, .int .w64 oA,
             .int .w64 (BitVec.ofNat 64 E.sd.receiverChains.length), .v128 v8]
       else [.int .w64 E.sretPtr, .int .w64 (BitVec.ofNat 64 E.sd.aliceBaseKey.length),
             .int .w64 (BitVec.ofNat 64 E.sd.pqRatchetState.length), .int .w64 E.srcPtr, .int .w64 (E.ab 0 + 352#64),
             .int .w64 wOpt0, .int .w64 wOpt1, .int .w64 oChs, .int .w64 wPpkCap, .int .w64 oA,
             .int .w64 (BitVec.ofNat 64 E.sd.receiverChains.length), .v128 v8]) := by
  have hlt63 := max_malloc_req_lt_pow63
  by_cases hp0 : E.sd.pqRatchetState.length = 0
  · simp only [hp0, ↓reduceIte]
    have hpnil : E.sd.pqRatchetState = [] := List.eq_nil_of_length_eq_zero hp0
    have hpE : E.paEnd = E.pa8 := by
      have hc := E.hpa5_cost; rw [show vecU8ClonePhysCost E.sd.pqRatchetState = 0 by simp [vecU8ClonePhysCost, hp0]] at hc
      dsimp only [CloneEnv.pa8, CloneEnv.pa7, CloneEnv.pa6, CloneEnv.paEnd]; omega
    have hsE : E.saEnd = E.sa8 := by
      have hc := E.hsa5_cost; rw [show vecU8CloneSlotsCost E.sd.pqRatchetState = 0 by simp [vecU8CloneSlotsCost, hp0]] at hc
      dsimp only [CloneEnv.sa8, CloneEnv.sa7, CloneEnv.sa6, CloneEnv.saEnd]; omega
    have hce : emp ⊢ ClonedVecParts E.m.Block 1#64 E.sd.pqRatchetState := hpnil ▸ clonedVecParts_empty E.m.Block
    prog_enter; prog_steps_block
    have hk := stage7_b37 E oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wKbCap wKbBuf oA 1#64 wOpt0 wOpt1 x0p wPpkSpk wKbId q70 q80 q90 qa0 qb0 qc0 v8 (ptsToUninit (E.ab 0) 8) (AtomSep.bupd_intro _) hv8
    simp only [hp0] at hk
    refine Entails.trans ?_ hk
    dsimp only [CloneEnv.AbUnused]; rw [hpE, hsE, ← emp_sepConj (E.m.Heap E.pa8 E.sa8)]; sep_rw [hce]; sep_perm
  · simp only [hp0, ↓reduceIte]
    have hcP_ne : E.cP ≠ 0 := by have := E.hleP; omega
    dsimp only [CloneEnv.AbUnused, CloneEnv.SrcLate]; simp only [hcP_ne, ↓reduceIte]
    prog_enter; prog_steps_block
    prog_ext_call! E.hCallNoAlloc => _
    prog_steps_block
    rename_i v8_1 hv8_1
    prog_ext_call! (E.hCallAllocStd E.pa8 E.sa8) => oP
    · exact alloc_u8_pure mallocPhysCost mallocSlotsCost (by omega) E.hpqMax
        (by have hl := E.hpa5_le; rw [show vecU8ClonePhysCost E.sd.pqRatchetState = mallocPhysCost E.sd.pqRatchetState.length by simp [vecU8ClonePhysCost, hp0]] at hl; dsimp only [CloneEnv.pa8, CloneEnv.pa7, CloneEnv.pa6]; omega)
        (by have hl := E.hsa5_le; rw [show vecU8CloneSlotsCost E.sd.pqRatchetState = mallocSlotsCost E.sd.pqRatchetState.length by simp [vecU8CloneSlotsCost, hp0]] at hl; dsimp only [CloneEnv.sa8, CloneEnv.sa7, CloneEnv.sa6]; omega)
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hopNe, _, _, hopBnd⟩ => ?_
    prog_steps_block
    rename_i v8_2 hv8_2
    prog_branch
    prog_enter; prog_steps_block
    prog_ext_call! (E.hCallMemcpy E.sd.pqRatchetState) => r0
    · rw [ofNat64_toNat (by have := E.hpqMax; omega)] at hopBnd ⊢
      exact ⟨rfl, hopBnd, by have := E.hbndP; have := E.hleP; omega⟩
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
    rw [ofNat64_toNat (by have := E.hpqMax; omega)] at hopBnd ⊢
    prog_steps_block
    rename_i v8_3 hv8_3
    have hpE : E.paEnd = E.pa8 - mallocPhysCost E.sd.pqRatchetState.length := by
      have hc := E.hpa5_cost; rw [show vecU8ClonePhysCost E.sd.pqRatchetState = mallocPhysCost E.sd.pqRatchetState.length by simp [vecU8ClonePhysCost, hp0]] at hc
      dsimp only [CloneEnv.pa8, CloneEnv.pa7, CloneEnv.pa6, CloneEnv.paEnd]; omega
    have hsE : E.saEnd = E.sa8 - mallocSlotsCost E.sd.pqRatchetState.length := by
      have hc := E.hsa5_cost; rw [show vecU8CloneSlotsCost E.sd.pqRatchetState = mallocSlotsCost E.sd.pqRatchetState.length by simp [vecU8CloneSlotsCost, hp0]] at hc
      dsimp only [CloneEnv.sa8, CloneEnv.sa7, CloneEnv.sa6, CloneEnv.saEnd]; omega
    have hcp := clonedVecParts_nonempty (block := E.m.Block) (outBuf := oP) hp0 (by have := E.hpqMax; omega) hopNe hopBnd
    have htr3 : v8_3.truncate 64 = E.regWord := by rw [hv8_3, hv8_2, hv8_1, hv8]
    have hfg0 : ptsTo (E.ab 0) .full (leBytes64 oA) ⊢ |==> ptsToUninit (E.ab 0) 8 := forget_u64 (E.ab 0) oA
    refine Entails.trans ?_ (stage7_b37 E oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wKbCap wKbBuf oA oP
      _ _ r0 wPpkSpk wKbId q70 q80 q90 qa0 qb0 qc0 v8_3 _ hfg0 htr3)
    dsimp only [CloneEnv.SrcLate]; simp only [ze64_trunc32, hcP_ne, ↓reduceIte, hpE, hsE]
    sep_rw [hcp]; sep_perm

private theorem stage5_alice (E : CloneEnv)
    (oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wKbCap wKbBuf wOpt0 wOpt1 x0a u0 : BitVec 64)
    (wPpkSpk wKbId : BitVec 32) (q70 q80 q90 qa0 qb0 qc0 v8 : BitVec 128)
    (hv8 : v8.truncate 64 = E.regWord) :
    (ptsToUninit E.sretPtr 344 ∗ E.AbUnused ∗ E.AbEarly oLoc oRem oRoot ∗ E.AbSc wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
     E.AbPpk wPpkTs wPpkBuf wPpkSpk ∗ E.AbPkb wKbCap wKbBuf wKbId ∗
     E.ClonedEarly oLoc oRem oRoot oChs wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
     ClonedOptPpkParts E.m.Block wPpkCap wPpkBuf wPpkTs (wOpt0.truncate 32) (wOpt1.truncate 32) wPpkSpk E.sd.pendingPreKey ∗
     ClonedOptPkbParts E.m.Block wKbCap wKbBuf wKbId E.sd.pendingKyberPreKey ∗
     E.SrcEarly ∗ E.SrcMid ∗ E.SrcLate ∗ E.m.Heap E.pa7 E.sa7) ⊢
    E.wpBlk (if E.sd.aliceBaseKey.length = 0 then 35 else 30)
      (if E.sd.aliceBaseKey.length = 0
       then [.int .w64 x0a, .int .w64 E.sretPtr, .int .w64 (BitVec.ofNat 64 E.sd.aliceBaseKey.length),
             .int .w64 E.srcPtr, .int .w64 (E.ab 0 + 352#64), .int .w64 wOpt0, .int .w64 wOpt1,
             .int .w64 oChs, .int .w64 wPpkCap, .int .w64 (BitVec.ofNat 64 E.sd.receiverChains.length), .v128 v8]
       else [.int .w64 E.sretPtr, .int .w64 (BitVec.ofNat 64 E.sd.aliceBaseKey.length),
             .int .w64 E.srcPtr, .int .w64 (E.ab 0 + 352#64), .int .w64 wOpt0, .int .w64 wOpt1,
             .int .w64 oChs, .int .w64 wPpkCap, .int .w64 u0, .int .w64 (BitVec.ofNat 64 E.sd.receiverChains.length), .v128 v8]) := by
  have hlt63 := max_malloc_req_lt_pow63
  by_cases ha0 : E.sd.aliceBaseKey.length = 0
  · simp only [ha0, ↓reduceIte]
    have hanil : E.sd.aliceBaseKey = [] := List.eq_nil_of_length_eq_zero ha0
    have hp8 : E.pa8 = E.pa7 := by simp [CloneEnv.pa8, vecU8ClonePhysCost, ha0]
    have hs8 : E.sa8 = E.sa7 := by simp [CloneEnv.sa8, vecU8CloneSlotsCost, ha0]
    have hce : emp ⊢ ClonedVecParts E.m.Block 1#64 E.sd.aliceBaseKey := hanil ▸ clonedVecParts_empty E.m.Block
    dsimp only [CloneEnv.SrcLate]; prog_enter; prog_steps_block
    by_cases hp0 : E.sd.pqRatchetState.length = 0
    · simp only [hp0]; prog_branch
      have hk := stage6_pq E oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wKbCap wKbBuf 1#64 wOpt0 wOpt1 x0a wPpkSpk wKbId q70 q80 q90 qa0 qb0 qc0 v8 hv8
      simp only [hp0, ha0, ↓reduceIte] at hk ⊢
      refine Entails.trans ?_ hk
      dsimp only [CloneEnv.SrcLate]; rw [hp8, hs8, ← emp_sepConj (E.m.Heap E.pa7 E.sa7)]; simp only [ha0, hp0]; sep_rw [hce]; sep_perm
    · have hp0_bv : BitVec.ofNat 64 E.sd.pqRatchetState.length ≠ 0#64 := ofNat64_ne_zero (by have := E.hpqMax; omega) hp0
      prog_branch
      have hk := stage6_pq E oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wKbCap wKbBuf 1#64 wOpt0 wOpt1 x0a wPpkSpk wKbId q70 q80 q90 qa0 qb0 qc0 v8 hv8
      simp only [hp0, ha0, ↓reduceIte] at hk ⊢
      refine Entails.trans ?_ hk
      dsimp only [CloneEnv.SrcLate]; rw [hp8, hs8, ← emp_sepConj (E.m.Heap E.pa7 E.sa7)]; simp only [ha0]; sep_rw [hce]; sep_perm
  · simp only [ha0, ↓reduceIte]
    have hcA_ne : E.cA ≠ 0 := by have := E.hleA; omega
    dsimp only [CloneEnv.SrcLate]; simp only [hcA_ne, ↓reduceIte]
    prog_enter; prog_steps_block
    prog_ext_call! E.hCallNoAlloc => _
    prog_steps_block
    rename_i v8_1 hv8_1
    prog_ext_call! (E.hCallAllocStd E.pa7 E.sa7) => oA
    · exact alloc_u8_pure mallocPhysCost mallocSlotsCost (by omega) E.haliceMax
        (by have hl := E.hpa5_le; rw [show vecU8ClonePhysCost E.sd.aliceBaseKey = mallocPhysCost E.sd.aliceBaseKey.length by simp [vecU8ClonePhysCost, ha0]] at hl; dsimp only [CloneEnv.pa7, CloneEnv.pa6]; omega)
        (by have hl := E.hsa5_le; rw [show vecU8CloneSlotsCost E.sd.aliceBaseKey = mallocSlotsCost E.sd.aliceBaseKey.length by simp [vecU8CloneSlotsCost, ha0]] at hl; dsimp only [CloneEnv.sa7, CloneEnv.sa6]; omega)
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hoaNe, _, _, hoaBnd⟩ => ?_
    prog_steps_block
    rename_i v8_2 hv8_2
    prog_branch
    prog_enter; prog_steps_block
    prog_ext_call! (E.hCallMemcpy E.sd.aliceBaseKey) => r0
    · rw [ofNat64_toNat (by have := E.haliceMax; omega)] at hoaBnd ⊢
      exact ⟨rfl, hoaBnd, by have := E.hbndA; have := E.hleA; omega⟩
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
    rw [ofNat64_toNat (by have := E.haliceMax; omega)] at hoaBnd ⊢
    prog_steps_block
    rename_i v8_3 hv8_3
    have hp8 : E.pa8 = E.pa7 - mallocPhysCost E.sd.aliceBaseKey.length := by simp [CloneEnv.pa8, vecU8ClonePhysCost, ha0]
    have hs8 : E.sa8 = E.sa7 - mallocSlotsCost E.sd.aliceBaseKey.length := by simp [CloneEnv.sa8, vecU8CloneSlotsCost, ha0]
    have hcp := clonedVecParts_nonempty (block := E.m.Block) (outBuf := oA) ha0 (by have := E.haliceMax; omega) hoaNe hoaBnd
    have htr3 : v8_3.truncate 64 = E.regWord := by rw [hv8_3, hv8_2, hv8_1, hv8]
    by_cases hp0 : E.sd.pqRatchetState.length = 0
    · simp only [hp0]; prog_branch
      have hk := stage6_pq E oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wKbCap wKbBuf oA wOpt0 wOpt1 r0 wPpkSpk wKbId q70 q80 q90 qa0 qb0 qc0 v8_3 htr3
      simp only [hp0, ↓reduceIte] at hk ⊢
      refine Entails.trans ?_ hk
      dsimp only [CloneEnv.SrcLate]; simp only [hcA_ne, hp0, ↓reduceIte, hp8, hs8]; sep_rw [hcp]; sep_perm
    · have hp0_bv : BitVec.ofNat 64 E.sd.pqRatchetState.length ≠ 0#64 := ofNat64_ne_zero (by have := E.hpqMax; omega) hp0
      prog_branch
      have hk := stage6_pq E oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wKbCap wKbBuf oA wOpt0 wOpt1 r0 wPpkSpk wKbId q70 q80 q90 qa0 qb0 qc0 v8_3 htr3
      simp only [hp0, ↓reduceIte] at hk
      refine Entails.trans ?_ hk
      dsimp only [CloneEnv.SrcLate]; simp only [hcA_ne, ↓reduceIte, hp8, hs8]; sep_rw [hcp]; sep_perm

private theorem CloneEnv.reg_src_eq (E : CloneEnv) :
    ptsTo (E.srcPtr + 336#64) E.dq (leBytes32 E.sd.remoteRegistrationId ++ leBytes32 E.sd.localRegistrationId) =
    ptsToU64 (E.srcPtr + 336#64) E.dq E.regWord := by
  dsimp only [ptsToU64, CloneEnv.regWord]
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp), List.drop_zero, List.take_of_length_le (by simp)]

private theorem stage4_pkb_none_tail (E : CloneEnv)
    (oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs iKbBuf wOpt0 wOpt1 x0k u0 : BitVec 64)
    (wPpkSpk iKbId : BitVec 32) (q70 q80 q90 qa0 qb0 qc0 : BitVec 128) :
    (ptsToUninit E.sretPtr 344 ∗ E.AbUnused ∗ E.AbEarly oLoc oRem oRoot ∗ E.AbSc wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
     E.AbPpk wPpkTs wPpkBuf wPpkSpk ∗ E.AbPkb vecNoneNicheWord iKbBuf iKbId ∗
     E.ClonedEarly oLoc oRem oRoot oChs wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
     ClonedOptPpkParts E.m.Block wPpkCap wPpkBuf wPpkTs (wOpt0.truncate 32) (wOpt1.truncate 32) wPpkSpk E.sd.pendingPreKey ∗
     ClonedOptPkbParts E.m.Block vecNoneNicheWord iKbBuf iKbId E.sd.pendingKyberPreKey ∗
     E.SrcEarly ∗ E.SrcMid ∗ E.SrcLate ∗ E.m.Heap E.pa7 E.sa7) ⊢
    if (BitVec.ofNat 64 E.sd.aliceBaseKey.length != 0#64) = true then
      E.wpBlk 30 [.int .w64 E.sretPtr, .int .w64 (BitVec.ofNat 64 E.sd.aliceBaseKey.length),
        .int .w64 E.srcPtr, .int .w64 (E.ab 0 + 352#64), .int .w64 wOpt0, .int .w64 wOpt1,
        .int .w64 oChs, .int .w64 wPpkCap, .int .w64 u0,
        .int .w64 (BitVec.ofNat 64 E.sd.receiverChains.length), .v128 (BitVec.zeroExtend 128 E.regWord)]
    else
      E.wpBlk 24 [.int .w64 x0k, .int .w64 E.sretPtr, .int .w64 (BitVec.ofNat 64 E.sd.aliceBaseKey.length),
        .int .w64 E.srcPtr, .int .w64 (E.ab 0 + 352#64), .int .w64 wOpt0, .int .w64 wOpt1,
        .int .w64 oChs, .int .w64 wPpkCap, .int .w64 (BitVec.ofNat 64 E.sd.receiverChains.length),
        .v128 (BitVec.zeroExtend 128 E.regWord)] := by
  have hreg_tr : (E.regWord.zeroExtend 128).truncate 64 = E.regWord := by
    simp [BitVec.truncate, BitVec.zeroExtend]
  have hlt63 := max_malloc_req_lt_pow63
  by_cases ha0 : E.sd.aliceBaseKey.length = 0
  · simp only [ha0]; prog_branch
    prog_enter; prog_term
    have hk := stage5_alice E oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs vecNoneNicheWord iKbBuf wOpt0 wOpt1 x0k u0 wPpkSpk iKbId q70 q80 q90 qa0 qb0 qc0 _ hreg_tr
    simp only [ha0, ↓reduceIte] at hk ⊢; exact hk
  · have ha0_bv : BitVec.ofNat 64 E.sd.aliceBaseKey.length ≠ 0#64 := ofNat64_ne_zero (by have := E.haliceMax; omega) ha0
    prog_branch
    have hk := stage5_alice E oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs vecNoneNicheWord iKbBuf wOpt0 wOpt1 x0k u0 wPpkSpk iKbId q70 q80 q90 qa0 qb0 qc0 _ hreg_tr
    simp only [ha0, ↓reduceIte] at hk ⊢; exact hk

private theorem stage4_pkb_none (E : CloneEnv)
    (oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wOpt0 wOpt1 x0k u0 : BitVec 64)
    (wPpkSpk : BitVec 32) (q70 q80 q90 qa0 qb0 qc0 : BitVec 128)
    (hkb : E.sd.pendingKyberPreKey = none) :
    (ptsToUninit E.sretPtr 344 ∗ E.AbUnused ∗ E.AbEarly oLoc oRem oRoot ∗ E.AbSc wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
     E.AbPpk wPpkTs wPpkBuf wPpkSpk ∗
     ptsToUninit (E.ab 0 + 8#64) 8 ∗ ptsToUninit (E.ab 0 + 32#64) 4 ∗ ptsToUninit (E.ab 0 + 40#64) 8 ∗
     E.ClonedEarly oLoc oRem oRoot oChs wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
     ClonedOptPpkParts E.m.Block wPpkCap wPpkBuf wPpkTs (wOpt0.truncate 32) (wOpt1.truncate 32) wPpkSpk E.sd.pendingPreKey ∗
     E.SrcEarly ∗ E.SrcMid ∗ E.SrcLate ∗ E.m.Heap E.pa6 E.sa6) ⊢
    E.wpBlk 23 [.int .w64 x0k, .int .w64 E.sretPtr, .int .w64 E.srcPtr, .int .w64 (E.ab 0 + 352#64),
      .int .w64 wOpt0, .int .w64 wOpt1, .int .w64 oChs, .int .w64 wPpkCap, .int .w64 u0,
      .int .w64 (BitVec.ofNat 64 E.sd.receiverChains.length), .int .w64 vecNoneNicheWord] := by
  have hp7 : E.pa7 = E.pa6 := by simp [CloneEnv.pa7, optPendingKyberClonePhysCost, hkb]
  have hs7 : E.sa7 = E.sa6 := by simp [CloneEnv.sa7, optPendingKyberCloneSlotsCost, hkb]
  dsimp only [CloneEnv.SrcLate]; rw [E.reg_src_eq]
  prog_enter; prog_pure; prog_store; prog_pure; prog_pure
  refine materialize_wpOps_load (E.ab 0 + 8#64) 8 (by sep_perm) fun bKbBuf hbKbBuf => ?_
  refine materialize_wpOps_load (E.ab 0 + 32#64) 4 (by sep_perm) fun bKbId hbKbId => ?_
  let iKbBuf := word64OfBytesLE bKbBuf 0; let iKbId := word32OfBytesLE bKbId 0
  rw [ptsTo_eq_u64 _ _ hbKbBuf, ptsTo_eq_u32 _ _ hbKbId]
  have hkb_n : emp ⊢ ClonedOptPkbParts E.m.Block vecNoneNicheWord iKbBuf iKbId E.sd.pendingKyberPreKey := by
    rw [hkb]; dsimp only [ClonedOptPkbParts]; rw [pure_eq_emp rfl]; exact Entails.rfl
  prog_steps_block
  refine Entails.trans ?_ (stage4_pkb_none_tail E oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs iKbBuf wOpt0 wOpt1 x0k u0 wPpkSpk iKbId q70 q80 q90 qa0 qb0 qc0)
  dsimp only [CloneEnv.AbPkb, CloneEnv.SrcLate, ProofLib.V4.Val.encodeLE]
  rw [E.reg_src_eq, hp7, hs7, ← emp_sepConj (E.m.Heap E.pa6 E.sa6)]; simp only [ptsToU64]; sep_rw [hkb_n]; sep_perm

private theorem stage4_pkb_some (E : CloneEnv)
    (oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wOpt0 wOpt1 x0k uVer u0 : BitVec 64)
    (wPpkSpk : BitVec 32) (q70 q80 q90 qa0 qb0 qc0 : BitVec 128)
    (pkb : ProtoPendingKyberData) (hkb : E.sd.pendingKyberPreKey = some pkb) :
    (ptsToUninit E.sretPtr 344 ∗ E.AbUnused ∗ E.AbEarly oLoc oRem oRoot ∗ E.AbSc wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
     E.AbPpk wPpkTs wPpkBuf wPpkSpk ∗
     ptsToUninit (E.ab 0 + 8#64) 8 ∗ ptsToUninit (E.ab 0 + 32#64) 4 ∗ ptsToUninit (E.ab 0 + 40#64) 8 ∗
     E.ClonedEarly oLoc oRem oRoot oChs wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
     ClonedOptPpkParts E.m.Block wPpkCap wPpkBuf wPpkTs (wOpt0.truncate 32) (wOpt1.truncate 32) wPpkSpk E.sd.pendingPreKey ∗
     E.SrcEarly ∗ E.SrcMid ∗ E.SrcLate ∗ E.m.Heap E.pa6 E.sa6) ⊢
    E.wpBlk 27 [.int .w64 x0k, .int .w64 E.sretPtr, .int .w64 uVer, .int .w64 E.srcPtr, .int .w64 (E.ab 0 + 352#64),
      .int .w64 wOpt0, .int .w64 wOpt1, .int .w64 oChs, .int .w64 wPpkCap, .int .w64 u0,
      .int .w64 (BitVec.ofNat 64 E.sd.receiverChains.length)] := by
  have hlt63 := max_malloc_req_lt_pow63
  have hreg_tr : (E.regWord.zeroExtend 128).truncate 64 = E.regWord := by
    simp [BitVec.truncate, BitVec.zeroExtend]
  have hpkbMax' : pkb.ciphertext.length ≤ MAX_MALLOC_REQ := by have := E.hpkbMax; simpa [hkb] using this
  dsimp only [CloneEnv.SrcLate]; rw [hkb, E.reg_src_eq]; dsimp only [OptPendingKyberOwn, RustVecU8Own]
  simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun kbPad => sepExists_elim fun cKb => sepExists_elim fun bKb => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(E.srcPtr + 296#64).toNat + 32 ≤ 2 ^ 64 ∧ kbPad.length = 4⌝ ∗ _) (pure_sepConj_elim_left fun ⟨hsKb32, hkbPad⟩ => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(E.srcPtr + 296#64).toNat + 24 ≤ 2 ^ 64 ∧ pkb.ciphertext.length ≤ cKb ∧ cKb < 2 ^ 63 ∧ bKb ≠ 0#64 ∧ bKb.toNat + cKb ≤ 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun ⟨hsKb24, hleKb, hcKb63, hneKb, hbndKb⟩ => ?_)
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hpackKb : (ptsToU64 (E.srcPtr + 296#64) E.dq (BitVec.ofNat 64 cKb) ∗ ptsToU64 (E.srcPtr + 304#64) E.dq bKb ∗ ptsToU64 (E.srcPtr + 312#64) E.dq (BitVec.ofNat 64 pkb.ciphertext.length) ∗ (if cKb = 0 then emp else ptsTo bKb E.dq pkb.ciphertext ∗ if E.dq = .full then ptsToUninit (bKb + BitVec.ofNat 64 pkb.ciphertext.length) (cKb - pkb.ciphertext.length) ∗ E.srcBlock bKb cKb else emp) ∗ ptsToU32 (E.srcPtr + 320#64) E.dq pkb.preKeyId ∗ ptsTo (E.srcPtr + 324#64) E.dq kbPad) ⊢ OptPendingKyberOwn E.srcBlock (E.srcPtr + 296#64) E.dq (some pkb) := by
    dsimp only [OptPendingKyberOwn]; refine Entails.trans ?_ (sepExists_intro _ kbPad); rw [pure_eq_emp ⟨hsKb32, hkbPad⟩, emp_sepConj]
    have pk := pack_rustVecU8Src (block := E.srcBlock) (ptr := E.srcPtr + 296#64) (bufPtr := bKb) (dq := E.dq) (cap := cKb) (bs := pkb.ciphertext) ⟨hsKb24, hleKb, hcKb63, hneKb, hbndKb⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at pk; sep_rw [pk]; sep_perm
  prog_enter; prog_steps_block
  by_cases hkb0 : pkb.ciphertext.length = 0
  · simp only [hkb0]; prog_branch
    have hkbnil : pkb.ciphertext = [] := List.eq_nil_of_length_eq_zero hkb0
    have hp7 : E.pa7 = E.pa6 := by simp [CloneEnv.pa7, optPendingKyberClonePhysCost, vecU8ClonePhysCost, hkb, hkb0]
    have hs7 : E.sa7 = E.sa6 := by simp [CloneEnv.sa7, optPendingKyberCloneSlotsCost, vecU8CloneSlotsCost, hkb, hkb0]
    have hkb_e : emp ⊢ ClonedOptPkbParts E.m.Block 0#64 1#64 pkb.preKeyId E.sd.pendingKyberPreKey := by
      rw [hkb]; dsimp only [ClonedOptPkbParts]; rw [pure_eq_emp ⟨by simp [hkb0], rfl⟩, emp_sepConj, hkbnil]; exact clonedVecParts_empty E.m.Block
    prog_enter; prog_steps_block
    refine Entails.trans (Q :=
      ptsToUninit E.sretPtr 344 ∗ E.AbUnused ∗ E.AbEarly oLoc oRem oRoot ∗ E.AbSc wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
      E.AbPpk wPpkTs wPpkBuf wPpkSpk ∗ E.AbPkb 0#64 1#64 pkb.preKeyId ∗
      E.ClonedEarly oLoc oRem oRoot oChs wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
      ClonedOptPpkParts E.m.Block wPpkCap wPpkBuf wPpkTs (wOpt0.truncate 32) (wOpt1.truncate 32) wPpkSpk E.sd.pendingPreKey ∗
      ClonedOptPkbParts E.m.Block 0#64 1#64 pkb.preKeyId E.sd.pendingKyberPreKey ∗
      E.SrcEarly ∗ E.SrcMid ∗ E.SrcLate ∗ E.m.Heap E.pa7 E.sa7) ?_ ?_
    · dsimp only [CloneEnv.AbPkb, CloneEnv.SrcLate, ProofLib.V4.Val.encodeLE]
      rw [E.reg_src_eq, hkb, hp7, hs7, ← emp_sepConj (E.m.Heap E.pa6 E.sa6)]
      simp only [hkb0, ptsToU64, ptsToU32] at hpackKb ⊢
      sep_rw [hpackKb, hkb_e]; simp only [hkb]; sep_perm
    · by_cases ha0 : E.sd.aliceBaseKey.length = 0
      · simp only [ha0]; prog_branch
        have hk := stage5_alice E oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs 0#64 1#64 wOpt0 wOpt1 x0k u0 wPpkSpk pkb.preKeyId q70 q80 q90 qa0 qb0 qc0 _ hreg_tr
        simp only [ha0, ↓reduceIte] at hk ⊢; exact hk
      · have ha0_bv : BitVec.ofNat 64 E.sd.aliceBaseKey.length ≠ 0#64 := ofNat64_ne_zero (by have := E.haliceMax; omega) ha0
        prog_branch
        have hk := stage5_alice E oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs 0#64 1#64 wOpt0 wOpt1 x0k u0 wPpkSpk pkb.preKeyId q70 q80 q90 qa0 qb0 qc0 _ hreg_tr
        simp only [ha0, ↓reduceIte] at hk ⊢; exact hk
  · have hkb0_bv : BitVec.ofNat 64 pkb.ciphertext.length ≠ 0#64 := ofNat64_ne_zero (by omega) hkb0
    prog_branch
    have hcKb_ne : cKb ≠ 0 := by omega
    simp only [hcKb_ne, ↓reduceIte] at hpackKb ⊢
    prog_enter; prog_steps_block
    prog_ext_call! E.hCallNoAlloc => _
    prog_steps_block
    prog_ext_call! (E.hCallAllocStd E.pa6 E.sa6) => oKb
    · exact alloc_u8_pure mallocPhysCost mallocSlotsCost (by omega) hpkbMax'
        (by have hl := E.hpa5_le; rw [show optPendingKyberClonePhysCost E.sd.pendingKyberPreKey = mallocPhysCost pkb.ciphertext.length by simp [optPendingKyberClonePhysCost, vecU8ClonePhysCost, hkb, hkb0]] at hl; dsimp only [CloneEnv.pa6]; omega)
        (by have hl := E.hsa5_le; rw [show optPendingKyberCloneSlotsCost E.sd.pendingKyberPreKey = mallocSlotsCost pkb.ciphertext.length by simp [optPendingKyberCloneSlotsCost, vecU8CloneSlotsCost, hkb, hkb0]] at hl; dsimp only [CloneEnv.sa6]; omega)
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hokbNe, _, _, hokbBnd⟩ => ?_
    prog_steps_block; prog_branch
    prog_enter; prog_steps_block
    prog_ext_call! (E.hCallMemcpy pkb.ciphertext) => r0
    · rw [ofNat64_toNat (by omega)] at hokbBnd ⊢; exact ⟨rfl, hokbBnd, by omega⟩
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
    rw [ofNat64_toNat (by omega)] at hokbBnd ⊢
    prog_steps_block
    have hp7 : E.pa7 = E.pa6 - mallocPhysCost pkb.ciphertext.length := by simp [CloneEnv.pa7, optPendingKyberClonePhysCost, vecU8ClonePhysCost, hkb, hkb0]
    have hs7 : E.sa7 = E.sa6 - mallocSlotsCost pkb.ciphertext.length := by simp [CloneEnv.sa7, optPendingKyberCloneSlotsCost, vecU8CloneSlotsCost, hkb, hkb0]
    have hkb_p : (ptsTo oKb .full pkb.ciphertext ∗ E.m.Block oKb pkb.ciphertext.length) ⊢ ClonedOptPkbParts E.m.Block (BitVec.ofNat 64 pkb.ciphertext.length) oKb pkb.preKeyId E.sd.pendingKyberPreKey := by
      rw [hkb]; dsimp only [ClonedOptPkbParts]; rw [pure_eq_emp ⟨rfl, rfl⟩, emp_sepConj]; exact clonedVecParts_nonempty hkb0 (by omega) hokbNe hokbBnd
    refine Entails.trans (Q :=
      ptsToUninit E.sretPtr 344 ∗ E.AbUnused ∗ E.AbEarly oLoc oRem oRoot ∗ E.AbSc wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
      E.AbPpk wPpkTs wPpkBuf wPpkSpk ∗ E.AbPkb (BitVec.ofNat 64 pkb.ciphertext.length) oKb pkb.preKeyId ∗
      E.ClonedEarly oLoc oRem oRoot oChs wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
      ClonedOptPpkParts E.m.Block wPpkCap wPpkBuf wPpkTs (wOpt0.truncate 32) (wOpt1.truncate 32) wPpkSpk E.sd.pendingPreKey ∗
      ClonedOptPkbParts E.m.Block (BitVec.ofNat 64 pkb.ciphertext.length) oKb pkb.preKeyId E.sd.pendingKyberPreKey ∗
      E.SrcEarly ∗ E.SrcMid ∗ E.SrcLate ∗ E.m.Heap E.pa7 E.sa7) ?_ ?_
    · dsimp only [CloneEnv.AbPkb, CloneEnv.SrcLate, ProofLib.V4.Val.encodeLE]
      rw [E.reg_src_eq]; simp only [hkb, hp7, hs7, ptsToU64, ptsToU32] at hpackKb ⊢
      sep_rw [hpackKb, hkb_p]; simp only [hkb]; sep_perm
    · by_cases ha0 : E.sd.aliceBaseKey.length = 0
      · simp only [ha0]; prog_branch
        have hk := stage5_alice E oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs (BitVec.ofNat 64 pkb.ciphertext.length) oKb wOpt0 wOpt1 r0 bKb wPpkSpk pkb.preKeyId q70 q80 q90 qa0 qb0 qc0 _ hreg_tr
        simp only [ha0, ↓reduceIte] at hk ⊢; exact hk
      · have ha0_bv : BitVec.ofNat 64 E.sd.aliceBaseKey.length ≠ 0#64 := ofNat64_ne_zero (by have := E.haliceMax; omega) ha0
        prog_branch
        have hk := stage5_alice E oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs (BitVec.ofNat 64 pkb.ciphertext.length) oKb wOpt0 wOpt1 r0 bKb wPpkSpk pkb.preKeyId q70 q80 q90 qa0 qb0 qc0 _ hreg_tr
        simp only [ha0, ↓reduceIte] at hk; exact hk

private theorem stage4_pkb (E : CloneEnv)
    (oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wOpt0 wOpt1 x0k uVer u0 : BitVec 64)
    (wPpkSpk : BitVec 32) (q70 q80 q90 qa0 qb0 qc0 : BitVec 128) :
    (ptsToUninit E.sretPtr 344 ∗ E.AbUnused ∗ E.AbEarly oLoc oRem oRoot ∗ E.AbSc wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
     E.AbPpk wPpkTs wPpkBuf wPpkSpk ∗
     ptsToUninit (E.ab 0 + 8#64) 8 ∗ ptsToUninit (E.ab 0 + 32#64) 4 ∗ ptsToUninit (E.ab 0 + 40#64) 8 ∗
     E.ClonedEarly oLoc oRem oRoot oChs wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
     ClonedOptPpkParts E.m.Block wPpkCap wPpkBuf wPpkTs (wOpt0.truncate 32) (wOpt1.truncate 32) wPpkSpk E.sd.pendingPreKey ∗
     E.SrcEarly ∗ E.SrcMid ∗ E.SrcLate ∗ E.m.Heap E.pa6 E.sa6) ⊢
    E.wpBlk (match E.sd.pendingKyberPreKey with | none => 23 | some _ => 27)
      (match E.sd.pendingKyberPreKey with
       | none => [.int .w64 x0k, .int .w64 E.sretPtr, .int .w64 E.srcPtr, .int .w64 (E.ab 0 + 352#64),
                  .int .w64 wOpt0, .int .w64 wOpt1, .int .w64 oChs, .int .w64 wPpkCap, .int .w64 u0,
                  .int .w64 (BitVec.ofNat 64 E.sd.receiverChains.length), .int .w64 vecNoneNicheWord]
       | some _ => [.int .w64 x0k, .int .w64 E.sretPtr, .int .w64 uVer, .int .w64 E.srcPtr, .int .w64 (E.ab 0 + 352#64),
                    .int .w64 wOpt0, .int .w64 wOpt1, .int .w64 oChs, .int .w64 wPpkCap, .int .w64 u0,
                    .int .w64 (BitVec.ofNat 64 E.sd.receiverChains.length)]) := by
  cases hkb : E.sd.pendingKyberPreKey with
  | none => exact stage4_pkb_none E oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wOpt0 wOpt1 x0k u0 wPpkSpk q70 q80 q90 qa0 qb0 qc0 hkb
  | some pkb => exact stage4_pkb_some E oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wOpt0 wOpt1 x0k uVer u0 wPpkSpk q70 q80 q90 qa0 qb0 qc0 pkb hkb

private theorem stage3b_kb_niche (E : CloneEnv)
    (oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wOpt0 wOpt1 x0b uVer u0 : BitVec 64)
    (wPpkSpk : BitVec 32) (q70 q80 q90 qa0 qb0 qc0 : BitVec 128) (isB26 : Bool) :
    (ptsToUninit E.sretPtr 344 ∗ E.AbUnused ∗ E.AbEarly oLoc oRem oRoot ∗ E.AbSc wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
     (if isB26 then ptsToUninit (E.ab 0 + 16#64) 8 ∗ ptsToU64 (E.ab 0 + 24#64) .full wPpkBuf ∗ ptsToU32 (E.ab 0 + 36#64) .full wPpkSpk else E.AbPpk wPpkTs wPpkBuf wPpkSpk) ∗
     ptsToUninit (E.ab 0 + 8#64) 8 ∗ ptsToUninit (E.ab 0 + 32#64) 4 ∗ ptsToUninit (E.ab 0 + 40#64) 8 ∗
     E.ClonedEarly oLoc oRem oRoot oChs wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
     (if isB26 then (∃ₛ padOpt padEnd : List (BitVec 8), ⌜(match E.sd.pendingPreKey with | none => False | some ppk => wPpkCap = BitVec.ofNat 64 ppk.baseKey.length ∧ wPpkSpk = ppk.signedPreKeyId ∧ (E.srcPtr + 248#64).toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4 ∧ (match ppk.preKeyId with | none => padOpt.length = 4 | some _ => padOpt.length = 0) ∧ leBytes32 (wOpt0.truncate 32) ++ leBytes32 (wOpt1.truncate 32) = preKeyIdBytes ppk.preKeyId padOpt)⌝ ∗
       match E.sd.pendingPreKey with | none => emp | some ppk => ClonedVecParts E.m.Block wPpkBuf ppk.baseKey ∗ RustVecU8Own E.srcBlock (E.srcPtr + 248#64) E.dq ppk.baseKey ∗ ptsTo ((E.srcPtr + 248#64) + 24#64) E.dq (preKeyIdBytes ppk.preKeyId padOpt) ∗ ptsToU64 ((E.srcPtr + 248#64) + 32#64) E.dq ppk.timestamp ∗ ptsToU32 ((E.srcPtr + 248#64) + 40#64) E.dq ppk.signedPreKeyId ∗ ptsTo ((E.srcPtr + 248#64) + 44#64) E.dq padEnd)
      else ClonedOptPpkParts E.m.Block vecNoneNicheWord wPpkBuf wPpkTs (wOpt0.truncate 32) (wOpt1.truncate 32) wPpkSpk E.sd.pendingPreKey ∗ OptPendingPreKeyOwn E.srcBlock (E.srcPtr + 248#64) E.dq E.sd.pendingPreKey) ∗
     E.SrcEarly ∗ E.SrcMid ∗
     ptsToU64 (E.srcPtr + 96#64) E.dq (BitVec.ofNat 64 E.cA) ∗ ptsToU64 (E.srcPtr + 104#64) E.dq E.bA ∗ ptsToU64 (E.srcPtr + 112#64) E.dq (BitVec.ofNat 64 E.sd.aliceBaseKey.length) ∗ (if E.cA = 0 then emp else ptsTo E.bA E.dq E.sd.aliceBaseKey ∗ if E.dq = .full then ptsToUninit (E.bA + BitVec.ofNat 64 E.sd.aliceBaseKey.length) (E.cA - E.sd.aliceBaseKey.length) ∗ E.srcBlock E.bA E.cA else emp) ∗
     ptsToU64 (E.srcPtr + 120#64) E.dq (BitVec.ofNat 64 E.cP) ∗ ptsToU64 (E.srcPtr + 128#64) E.dq E.bP ∗ ptsToU64 (E.srcPtr + 136#64) E.dq (BitVec.ofNat 64 E.sd.pqRatchetState.length) ∗ (if E.cP = 0 then emp else ptsTo E.bP E.dq E.sd.pqRatchetState ∗ if E.dq = .full then ptsToUninit (E.bP + BitVec.ofNat 64 E.sd.pqRatchetState.length) (E.cP - E.sd.pqRatchetState.length) ∗ E.srcBlock E.bP E.cP else emp) ∗
     OptPendingKyberOwn E.srcBlock (E.srcPtr + 296#64) E.dq E.sd.pendingKyberPreKey ∗ ptsTo (E.srcPtr + 336#64) E.dq (leBytes32 E.sd.remoteRegistrationId ++ leBytes32 E.sd.localRegistrationId) ∗ E.m.Heap E.pa6 E.sa6) ⊢
    E.wpBlk (if isB26 then 26 else 22)
      (if isB26
       then [.int .w64 x0b, .int .w64 E.sretPtr, .int .w64 uVer, .int .w64 E.srcPtr, .int .w64 (E.ab 0 + 352#64),
             .int .w64 wOpt0, .int .w64 wOpt1, .int .w64 oChs, .int .w64 wPpkCap, .int .w64 u0,
             .int .w64 (BitVec.ofNat 64 E.sd.receiverChains.length)]
       else [.int .w64 x0b, .int .w64 E.sretPtr, .int .w64 uVer, .int .w64 E.srcPtr, .int .w64 (E.ab 0 + 352#64),
             .int .w64 wOpt0, .int .w64 wOpt1, .int .w64 oChs, .int .w64 u0,
             .int .w64 (BitVec.ofNat 64 E.sd.receiverChains.length)]) := by
  cases hkb : E.sd.pendingKyberPreKey with
  | none =>
    dsimp only [OptPendingKyberOwn]; simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
    refine sepExists_elim fun kbTail => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(E.srcPtr + 296#64).toNat + 32 ≤ 2 ^ 64 ∧ kbTail.length = 24⌝ ∗ _) (pure_sepConj_elim_left fun ⟨hsKb32, hkbTail⟩ => ?_)
    have hpk : (ptsToU64 (E.srcPtr + 296#64) E.dq vecNoneNicheWord ∗ ptsTo (E.srcPtr + 296#64 + 8#64) E.dq kbTail) ⊢ OptPendingKyberOwn E.srcBlock (E.srcPtr + 296#64) E.dq none := by
      dsimp only [OptPendingKyberOwn]; refine Entails.trans ?_ (sepExists_intro _ kbTail); rw [pure_eq_emp ⟨hsKb32, hkbTail⟩, emp_sepConj]; sep_perm
    cases isB26
    · simp only [Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block; prog_branch
      have hk := stage4_pkb E oLoc oRem oRoot oChs wSc0 vecNoneNicheWord wPpkBuf wPpkTs wOpt0 wOpt1 x0b uVer u0 wPpkSpk q70 q80 q90 qa0 qb0 qc0
      simp only [hkb] at hk; refine Entails.trans ?_ hk; dsimp only [CloneEnv.SrcLate]; rw [hkb]; sep_rw [hpk]; sep_perm
    · simp only [↓reduceIte, AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
      refine sepExists_elim fun padOpt => sepExists_elim fun padEnd => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ⌜(match E.sd.pendingPreKey with | none => False | some ppk => wPpkCap = BitVec.ofNat 64 ppk.baseKey.length ∧ wPpkSpk = ppk.signedPreKeyId ∧ (E.srcPtr + 248#64).toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4 ∧ (match ppk.preKeyId with | none => padOpt.length = 4 | some _ => padOpt.length = 0) ∧ leBytes32 (wOpt0.truncate 32) ++ leBytes32 (wOpt1.truncate 32) = preKeyIdBytes ppk.preKeyId padOpt)⌝ ∗ _) (pure_sepConj_elim_left fun hppk_inv => ?_)
      cases hppk : E.sd.pendingPreKey with
      | none => rw [hppk] at hppk_inv; exact hppk_inv.elim
      | some ppk =>
        rw [hppk] at hppk_inv; obtain ⟨hwC, hwS, hsPk48, hpadEnd, hpadOpt, hbytes⟩ := hppk_inv
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        have hpackPpkSrc := optPpk_of_bytes E.srcBlock (E.srcPtr + 248#64) E.dq ppk padOpt padEnd hsPk48 hpadEnd hpadOpt
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpackPpkSrc
        have hppk_cl : ClonedVecParts E.m.Block wPpkBuf ppk.baseKey ⊢ ClonedOptPpkParts E.m.Block wPpkCap wPpkBuf ppk.timestamp (wOpt0.truncate 32) (wOpt1.truncate 32) wPpkSpk E.sd.pendingPreKey := by
          rw [hppk]; dsimp only [ClonedOptPpkParts]; rw [pure_eq_emp ⟨hwC, rfl, hwS⟩, emp_sepConj]
          refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl (sepExists_intro _ padOpt)); rw [pure_eq_emp ⟨hpadOpt, hbytes⟩, sepConj_emp]; exact Entails.rfl
        prog_enter; prog_steps_block; prog_branch
        have hk := stage4_pkb E oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf ppk.timestamp wOpt0 wOpt1 x0b uVer u0 wPpkSpk q70 q80 q90 qa0 qb0 qc0
        simp only [hkb] at hk; refine Entails.trans ?_ hk
        dsimp only [CloneEnv.AbPpk, CloneEnv.SrcLate, ProofLib.V4.Val.encodeLE]; rw [hppk, hkb]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64, ptsToU32] at hpackPpkSrc hpk ⊢; sep_rw [hpackPpkSrc, hpk, hppk_cl]; simp only [hppk]; sep_perm
  | some pkb =>
    dsimp only [OptPendingKyberOwn]
    have hunf_kb : RustVecU8Own E.srcBlock (E.srcPtr + 296#64) E.dq pkb.ciphertext = (∃ₛ cap bufPtr, ⌜(E.srcPtr + 296#64).toNat + 24 ≤ 2 ^ 64 ∧ pkb.ciphertext.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗ ptsToU64 (E.srcPtr + 296#64) E.dq (BitVec.ofNat 64 cap) ∗ ptsToU64 ((E.srcPtr + 296#64) + 8#64) E.dq bufPtr ∗ ptsToU64 ((E.srcPtr + 296#64) + 16#64) E.dq (BitVec.ofNat 64 pkb.ciphertext.length) ∗ if cap = 0 then emp else ptsTo bufPtr E.dq pkb.ciphertext ∗ if E.dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 pkb.ciphertext.length) (cap - pkb.ciphertext.length) ∗ E.srcBlock bufPtr cap else emp) := rfl
    rw [hunf_kb]; simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
    refine sepExists_elim fun kbPad => sepExists_elim fun cKb => sepExists_elim fun bKb => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(E.srcPtr + 296#64).toNat + 32 ≤ 2 ^ 64 ∧ kbPad.length = 4⌝ ∗ _) (pure_sepConj_elim_left fun ⟨hsKb32, hkbPad⟩ => ?_)
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(E.srcPtr + 296#64).toNat + 24 ≤ 2 ^ 64 ∧ pkb.ciphertext.length ≤ cKb ∧ cKb < 2 ^ 63 ∧ bKb ≠ 0#64 ∧ bKb.toNat + cKb ≤ 2 ^ 64⌝ ∗ _) (pure_sepConj_elim_left fun ⟨hsKb24, hleKb, hcKb63, hneKb, hbndKb⟩ => ?_)
    have hne1 := ofNat64_add_one_ne_zero hcKb63
    have hpk : (ptsToU64 (E.srcPtr + 296#64) E.dq (BitVec.ofNat 64 cKb) ∗ ptsToU64 ((E.srcPtr + 296#64) + 8#64) E.dq bKb ∗ ptsToU64 ((E.srcPtr + 296#64) + 16#64) E.dq (BitVec.ofNat 64 pkb.ciphertext.length) ∗ (if cKb = 0 then emp else ptsTo bKb E.dq pkb.ciphertext ∗ if E.dq = .full then ptsToUninit (bKb + BitVec.ofNat 64 pkb.ciphertext.length) (cKb - pkb.ciphertext.length) ∗ E.srcBlock bKb cKb else emp) ∗ ptsToU32 ((E.srcPtr + 296#64) + 24#64) E.dq pkb.preKeyId ∗ ptsTo ((E.srcPtr + 296#64) + 28#64) E.dq kbPad) ⊢ OptPendingKyberOwn E.srcBlock (E.srcPtr + 296#64) E.dq (some pkb) := by
      dsimp only [OptPendingKyberOwn]; refine Entails.trans ?_ (sepExists_intro _ kbPad); rw [pure_eq_emp ⟨hsKb32, hkbPad⟩, emp_sepConj]
      sep_rw [pack_rustVecU8Src (block := E.srcBlock) (ptr := E.srcPtr + 296#64) (bufPtr := bKb) (dq := E.dq) (cap := cKb) (bs := pkb.ciphertext) ⟨hsKb24, hleKb, hcKb63, hneKb, hbndKb⟩]; sep_perm
    cases isB26
    · simp only [Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block; prog_branch
      have hk := stage4_pkb E oLoc oRem oRoot oChs wSc0 vecNoneNicheWord wPpkBuf wPpkTs wOpt0 wOpt1 x0b uVer u0 wPpkSpk q70 q80 q90 qa0 qb0 qc0
      simp only [hkb] at hk; refine Entails.trans ?_ hk; dsimp only [CloneEnv.SrcLate]; rw [hkb]; sep_rw [hpk]; sep_perm
    · simp only [↓reduceIte, AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
      refine sepExists_elim fun padOpt => sepExists_elim fun padEnd => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ⌜(match E.sd.pendingPreKey with | none => False | some ppk => wPpkCap = BitVec.ofNat 64 ppk.baseKey.length ∧ wPpkSpk = ppk.signedPreKeyId ∧ (E.srcPtr + 248#64).toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4 ∧ (match ppk.preKeyId with | none => padOpt.length = 4 | some _ => padOpt.length = 0) ∧ leBytes32 (wOpt0.truncate 32) ++ leBytes32 (wOpt1.truncate 32) = preKeyIdBytes ppk.preKeyId padOpt)⌝ ∗ _) (pure_sepConj_elim_left fun hppk_inv => ?_)
      cases hppk : E.sd.pendingPreKey with
      | none => rw [hppk] at hppk_inv; exact hppk_inv.elim
      | some ppk =>
        rw [hppk] at hppk_inv; obtain ⟨hwC, hwS, hsPk48, hpadEnd, hpadOpt, hbytes⟩ := hppk_inv
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        have hpackPpkSrc := optPpk_of_bytes E.srcBlock (E.srcPtr + 248#64) E.dq ppk padOpt padEnd hsPk48 hpadEnd hpadOpt
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpackPpkSrc
        have hppk_cl : ClonedVecParts E.m.Block wPpkBuf ppk.baseKey ⊢ ClonedOptPpkParts E.m.Block wPpkCap wPpkBuf ppk.timestamp (wOpt0.truncate 32) (wOpt1.truncate 32) wPpkSpk E.sd.pendingPreKey := by
          rw [hppk]; dsimp only [ClonedOptPpkParts]; rw [pure_eq_emp ⟨hwC, rfl, hwS⟩, emp_sepConj]
          refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl (sepExists_intro _ padOpt)); rw [pure_eq_emp ⟨hpadOpt, hbytes⟩, sepConj_emp]; exact Entails.rfl
        prog_enter; prog_steps_block; prog_branch
        have hk := stage4_pkb E oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf ppk.timestamp wOpt0 wOpt1 x0b uVer u0 wPpkSpk q70 q80 q90 qa0 qb0 qc0
        simp only [hkb] at hk; refine Entails.trans ?_ hk
        dsimp only [CloneEnv.AbPpk, CloneEnv.SrcLate, ProofLib.V4.Val.encodeLE]; rw [hppk, hkb]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64, ptsToU32] at hpackPpkSrc hpk ⊢; sep_rw [hpackPpkSrc, hpk, hppk_cl]; simp only [hppk]; sep_perm

private theorem stage3a_ppk (E : CloneEnv)
    (oLoc oRem oRoot oChs wSc0 wOpt0 wOpt1 x0p uVer u0 : BitVec 64)
    (q70 q80 q90 qa0 qb0 qc0 : BitVec 128) (isB21 : Bool) (hoChs8 : isB21 = true → oChs = 8#64) :
    (ptsToUninit E.sretPtr 344 ∗ E.AbUnused ∗ E.AbEarly oLoc oRem oRoot ∗ E.AbSc wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
     ptsToUninit (E.ab 0 + 8#64) 8 ∗ ptsToUninit (E.ab 0 + 16#64) 8 ∗ ptsToUninit (E.ab 0 + 24#64) 8 ∗
     ptsToUninit (E.ab 0 + 32#64) 4 ∗ ptsToUninit (E.ab 0 + 36#64) 4 ∗ ptsToUninit (E.ab 0 + 40#64) 8 ∗
     E.ClonedEarly oLoc oRem oRoot oChs wSc0 q70 q80 q90 qa0 qb0 qc0 ∗ E.SrcEarly ∗ E.SrcMid ∗ E.SrcLate ∗ E.m.Heap E.pa5 E.sa5) ⊢
    E.wpBlk (if isB21 then 21 else 16)
      (if isB21
       then [.int .w64 x0p, .int .w64 E.sretPtr, .int .w64 uVer, .int .w64 E.srcPtr, .int .w64 (E.ab 0 + 352#64),
             .int .w64 wOpt0, .int .w64 wOpt1, .int .w64 u0, .int .w64 (BitVec.ofNat 64 E.sd.receiverChains.length)]
       else [.int .w64 x0p, .int .w64 E.sretPtr, .int .w64 uVer, .int .w64 E.srcPtr, .int .w64 (E.ab 0 + 352#64),
             .int .w64 wOpt0, .int .w64 wOpt1, .int .w64 oChs, .int .w64 u0,
             .int .w64 (BitVec.ofNat 64 E.sd.receiverChains.length)]) := by
  have hlt63 := max_malloc_req_lt_pow63
  have hblk17 : ∀ ppk, E.sd.pendingPreKey = some ppk →
      (ptsToUninit E.sretPtr 344 ∗ E.AbUnused ∗ E.AbEarly oLoc oRem oRoot ∗ E.AbSc wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
       ptsToUninit (E.ab 0 + 8#64) 8 ∗ ptsToUninit (E.ab 0 + 16#64) 8 ∗ ptsToUninit (E.ab 0 + 24#64) 8 ∗
       ptsToUninit (E.ab 0 + 32#64) 4 ∗ ptsToUninit (E.ab 0 + 36#64) 4 ∗ ptsToUninit (E.ab 0 + 40#64) 8 ∗
       E.ClonedEarly oLoc oRem oRoot oChs wSc0 q70 q80 q90 qa0 qb0 qc0 ∗ E.SrcEarly ∗ E.SrcMid ∗ E.SrcLate ∗ E.m.Heap E.pa5 E.sa5) ⊢
      E.wpBlk 17 [.int .w64 x0p, .int .w64 E.sretPtr, .int .w64 uVer, .int .w64 E.srcPtr, .int .w64 (E.ab 0 + 352#64),
        .int .w64 oChs, .int .w64 u0, .int .w64 (BitVec.ofNat 64 E.sd.receiverChains.length)] := by
    intro ppk hppk
    have hppkMax' : ppk.baseKey.length ≤ MAX_MALLOC_REQ := by have := E.hppkMax; simpa [hppk] using this
    dsimp only [CloneEnv.SrcLate]; rw [hppk]
    sep_rw [optPpk_to_bytes E.srcBlock (E.srcPtr + 248#64) E.dq ppk]
    simp only [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun padOpt => sepExists_elim fun padEnd => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(E.srcPtr + 248#64).toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4 ∧ (match ppk.preKeyId with | none => padOpt.length = 4 | some _ => padOpt.length = 0)⌝ ∗ _)
      (pure_sepConj_elim_left fun ⟨hsPk48, hpadEnd, hpadOpt⟩ => ?_)
    dsimp only [RustVecU8Own]; simp only [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun cPk => sepExists_elim fun bPk => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(E.srcPtr + 248#64).toNat + 24 ≤ 2 ^ 64 ∧ ppk.baseKey.length ≤ cPk ∧ cPk < 2 ^ 63 ∧ bPk ≠ 0#64 ∧ bPk.toNat + cPk ≤ 2 ^ 64⌝ ∗ _)
      (pure_sepConj_elim_left fun ⟨hsPk24, hlePk, hcPk63, hnePk, hbndPk⟩ => ?_)
    have hpreKey8 : (preKeyIdBytes ppk.preKeyId padOpt).length = 8 := by cases hpkid : ppk.preKeyId <;> simp [hpkid] at hpadOpt <;> simp [preKeyIdBytes, hpadOpt]
    let w0 := word32OfBytesLE ((preKeyIdBytes ppk.preKeyId padOpt).take 4) 0
    let w1 := word32OfBytesLE ((preKeyIdBytes ppk.preKeyId padOpt).drop 4) 0
    have hbytes : leBytes32 w0 ++ leBytes32 w1 = preKeyIdBytes ppk.preKeyId padOpt := by
      have h1 : leBytes32 w0 = (preKeyIdBytes ppk.preKeyId padOpt).take 4 := by
        dsimp only [w0]; rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [hpreKey8]), List.drop_zero, List.take_take, Nat.min_self]
      have h2 : leBytes32 w1 = (preKeyIdBytes ppk.preKeyId padOpt).drop 4 := by
        dsimp only [w1]; rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [hpreKey8]), List.drop_zero, List.take_of_length_le (by simp [hpreKey8])]
      rw [h1, h2, List.take_append_drop]
    have hsplit_id : ptsTo ((E.srcPtr + 248#64) + 24#64) E.dq (preKeyIdBytes ppk.preKeyId padOpt) =
        (ptsToU32 (E.srcPtr + 272#64) E.dq w0 ∗ ptsToU32 (E.srcPtr + 276#64) E.dq w1) := by
      rw [← hbytes]; dsimp only [ptsToU32]; rw [ptsTo_append (by simp)]
      simp only [AtomSep.Pure.leBytes32_length, BitVec.add_assoc, BitVec.reduceAdd]
    rw [hsplit_id]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hpackVpk : (ptsToU64 (E.srcPtr + 248#64) E.dq (BitVec.ofNat 64 cPk) ∗ ptsToU64 (E.srcPtr + 256#64) E.dq bPk ∗ ptsToU64 (E.srcPtr + 264#64) E.dq (BitVec.ofNat 64 ppk.baseKey.length) ∗ (if cPk = 0 then emp else ptsTo bPk E.dq ppk.baseKey ∗ if E.dq = .full then ptsToUninit (bPk + BitVec.ofNat 64 ppk.baseKey.length) (cPk - ppk.baseKey.length) ∗ E.srcBlock bPk cPk else emp)) ⊢ RustVecU8Own E.srcBlock (E.srcPtr + 248#64) E.dq ppk.baseKey := by
      have pk := pack_rustVecU8Src (block := E.srcBlock) (ptr := E.srcPtr + 248#64) (bufPtr := bPk) (dq := E.dq) (cap := cPk) (bs := ppk.baseKey) ⟨hsPk24, hlePk, hcPk63, hnePk, hbndPk⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at pk; exact pk
    have hpack_mid : ∀ oBuf wCap', wCap' = BitVec.ofNat 64 ppk.baseKey.length →
        (ClonedVecParts E.m.Block oBuf ppk.baseKey ∗ RustVecU8Own E.srcBlock (E.srcPtr + 248#64) E.dq ppk.baseKey ∗ ptsTo ((E.srcPtr + 248#64) + 24#64) E.dq (preKeyIdBytes ppk.preKeyId padOpt) ∗ ptsToU64 ((E.srcPtr + 248#64) + 32#64) E.dq ppk.timestamp ∗ ptsToU32 ((E.srcPtr + 248#64) + 40#64) E.dq ppk.signedPreKeyId ∗ ptsTo ((E.srcPtr + 248#64) + 44#64) E.dq padEnd) ⊢
        (∃ₛ po pe : List (BitVec 8), ⌜wCap' = BitVec.ofNat 64 ppk.baseKey.length ∧ ppk.signedPreKeyId = ppk.signedPreKeyId ∧ (E.srcPtr + 248#64).toNat + 48 ≤ 2 ^ 64 ∧ pe.length = 4 ∧ (match ppk.preKeyId with | none => po.length = 4 | some _ => po.length = 0) ∧ leBytes32 w0 ++ leBytes32 w1 = preKeyIdBytes ppk.preKeyId po⌝ ∗ ClonedVecParts E.m.Block oBuf ppk.baseKey ∗ RustVecU8Own E.srcBlock (E.srcPtr + 248#64) E.dq ppk.baseKey ∗ ptsTo ((E.srcPtr + 248#64) + 24#64) E.dq (preKeyIdBytes ppk.preKeyId po) ∗ ptsToU64 ((E.srcPtr + 248#64) + 32#64) E.dq ppk.timestamp ∗ ptsToU32 ((E.srcPtr + 248#64) + 40#64) E.dq ppk.signedPreKeyId ∗ ptsTo ((E.srcPtr + 248#64) + 44#64) E.dq pe) := fun oBuf wCap' hwC => by
      refine Entails.trans ?_ (sepExists_intro _ padOpt); refine Entails.trans ?_ (sepExists_intro _ padEnd); rw [pure_eq_emp ⟨hwC, rfl, hsPk48, hpadEnd, hpadOpt, hbytes⟩, emp_sepConj]; exact Entails.rfl
    prog_enter; prog_steps_block
    by_cases hpk0 : ppk.baseKey.length = 0
    · simp only [hpk0]; prog_branch
      have hp6 : E.pa6 = E.pa5 := by simp [CloneEnv.pa6, optPendingPreKeyClonePhysCost, vecU8ClonePhysCost, hppk, hpk0]
      have hs6 : E.sa6 = E.sa5 := by simp [CloneEnv.sa6, optPendingPreKeyCloneSlotsCost, vecU8CloneSlotsCost, hppk, hpk0]
      have hce : emp ⊢ ClonedVecParts E.m.Block 1#64 ppk.baseKey := List.eq_nil_of_length_eq_zero hpk0 ▸ clonedVecParts_empty E.m.Block
      prog_enter; prog_steps_block
      have hk := stage3b_kb_niche E oLoc oRem oRoot oChs wSc0 (BitVec.ofNat 64 ppk.baseKey.length) 1#64 0#64 (BitVec.zeroExtend 64 w0) (BitVec.zeroExtend 64 w1) x0p uVer u0 ppk.signedPreKeyId q70 q80 q90 qa0 qb0 qc0 true
      have hm := hpack_mid 1#64 (BitVec.ofNat 64 ppk.baseKey.length) rfl
      simp only [↓reduceIte, hppk, ze64_trunc32, hpk0] at hk hm ⊢
      refine Entails.trans ?_ hk; rw [hp6, hs6, ← emp_sepConj (E.m.Heap E.pa5 E.sa5)]
      dsimp only [ProofLib.V4.Val.encodeLE]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, hpk0, ptsToU64, ptsToU32] at hsplit_id hpackVpk hm ⊢
      sep_rw [Entails.of_eq hsplit_id.symm, hpackVpk, hce, hm]; sep_perm
    · have hpk0_bv : BitVec.ofNat 64 ppk.baseKey.length ≠ 0#64 := ofNat64_ne_zero (by omega) hpk0
      prog_branch
      have hcPk_ne : cPk ≠ 0 := by omega
      simp only [hcPk_ne, ↓reduceIte] at hpackVpk ⊢
      prog_enter; prog_steps_block
      prog_ext_call! E.hCallNoAlloc => _
      prog_steps_block
      prog_ext_call! (E.hCallAllocStd E.pa5 E.sa5) => oPk
      · exact alloc_u8_pure mallocPhysCost mallocSlotsCost (by omega) hppkMax'
          (by have hl := E.hpa5_le; rw [show optPendingPreKeyClonePhysCost E.sd.pendingPreKey = mallocPhysCost ppk.baseKey.length by simp [optPendingPreKeyClonePhysCost, vecU8ClonePhysCost, hppk, hpk0]] at hl; omega)
          (by have hl := E.hsa5_le; rw [show optPendingPreKeyCloneSlotsCost E.sd.pendingPreKey = mallocSlotsCost ppk.baseKey.length by simp [optPendingPreKeyCloneSlotsCost, vecU8CloneSlotsCost, hppk, hpk0]] at hl; omega)
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hopkNe, _, _, hopkBnd⟩ => ?_
      prog_steps_block; prog_branch
      prog_enter; prog_steps_block
      prog_ext_call! (E.hCallMemcpy ppk.baseKey) => r0
      · rw [ofNat64_toNat (by omega)] at hopkBnd ⊢; exact ⟨rfl, hopkBnd, by omega⟩
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
      rw [ofNat64_toNat (by omega)] at hopkBnd ⊢
      dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
      have hp6 : E.pa6 = E.pa5 - mallocPhysCost ppk.baseKey.length := by simp [CloneEnv.pa6, optPendingPreKeyClonePhysCost, vecU8ClonePhysCost, hppk, hpk0]
      have hs6 : E.sa6 = E.sa5 - mallocSlotsCost ppk.baseKey.length := by simp [CloneEnv.sa6, optPendingPreKeyCloneSlotsCost, vecU8CloneSlotsCost, hppk, hpk0]
      have hcp := clonedVecParts_nonempty (block := E.m.Block) (outBuf := oPk) hpk0 (by omega) hopkNe hopkBnd
      have hk := stage3b_kb_niche E oLoc oRem oRoot oChs wSc0 (BitVec.ofNat 64 ppk.baseKey.length) oPk 0#64 (BitVec.zeroExtend 64 w0) (BitVec.zeroExtend 64 w1) r0 uVer bPk ppk.signedPreKeyId q70 q80 q90 qa0 qb0 qc0 true
      have hm := hpack_mid oPk (BitVec.ofNat 64 ppk.baseKey.length) rfl
      simp only [↓reduceIte, hppk, ze64_trunc32] at hk
      refine Entails.trans ?_ hk; rw [hp6, hs6]; dsimp only [ProofLib.V4.Val.encodeLE]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64, ptsToU32] at hsplit_id hpackVpk hm ⊢
      sep_rw [Entails.of_eq hsplit_id.symm, hpackVpk, hcp, hm]; sep_perm
  cases hppk : E.sd.pendingPreKey with
  | none =>
    have hp6 : E.pa6 = E.pa5 := by simp [CloneEnv.pa6, optPendingPreKeyClonePhysCost, hppk]
    have hs6 : E.sa6 = E.sa5 := by simp [CloneEnv.sa6, optPendingPreKeyCloneSlotsCost, hppk]
    dsimp only [CloneEnv.SrcLate]; rw [hppk]; dsimp only [OptPendingPreKeyOwn]
    simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
    refine sepExists_elim fun pkTail => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(E.srcPtr + 248#64).toNat + 48 ≤ 2 ^ 64 ∧ pkTail.length = 40⌝ ∗ _) (pure_sepConj_elim_left fun ⟨hsPk48, hpkTail⟩ => ?_)
    have hpackN : (ptsToU64 (E.srcPtr + 248#64) E.dq vecNoneNicheWord ∗ ptsTo ((E.srcPtr + 248#64) + 8#64) E.dq pkTail) ⊢ OptPendingPreKeyOwn E.srcBlock (E.srcPtr + 248#64) E.dq none := by
      dsimp only [OptPendingPreKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ pkTail); rw [pure_eq_emp ⟨hsPk48, hpkTail⟩, emp_sepConj]; sep_perm
    cases isB21 <;> (
      first | simp only [↓reduceIte] | simp only [Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_pure; prog_pure
      refine materialize_wpOps_load (E.ab 0 + 16#64) 8 (by sep_perm) fun bPpkTs hbPpkTs => ?_
      refine materialize_wpOps_load (E.ab 0 + 24#64) 8 (by sep_perm) fun bPpkBuf hbPpkBuf => ?_
      refine materialize_wpOps_load (E.ab 0 + 36#64) 4 (by sep_perm) fun bPpkSpk hbPpkSpk => ?_
      let iPpkTs := word64OfBytesLE bPpkTs 0; let iPpkBuf := word64OfBytesLE bPpkBuf 0; let iPpkSpk := word32OfBytesLE bPpkSpk 0
      rw [ptsTo_eq_u64 _ _ hbPpkTs, ptsTo_eq_u64 _ _ hbPpkBuf, ptsTo_eq_u32 _ _ hbPpkSpk]
      have hppk_n : emp ⊢ ClonedOptPpkParts E.m.Block vecNoneNicheWord iPpkBuf iPpkTs (wOpt0.truncate 32) (wOpt1.truncate 32) iPpkSpk E.sd.pendingPreKey := by
        rw [hppk]; dsimp only [ClonedOptPpkParts]; rw [pure_eq_emp rfl]; exact Entails.rfl
      prog_steps_block; prog_branch
      try (conv_rhs => rw [← hoChs8 rfl])
      have hk := stage3b_kb_niche E oLoc oRem oRoot oChs wSc0 vecNoneNicheWord iPpkBuf iPpkTs wOpt0 wOpt1 x0p uVer u0 iPpkSpk q70 q80 q90 qa0 qb0 qc0 false
      simp only [Bool.false_eq_true, ↓reduceIte] at hk; refine Entails.trans ?_ hk
      dsimp only [CloneEnv.AbPpk]; rw [hppk, hp6, hs6, ← emp_sepConj (E.m.Heap E.pa5 E.sa5)]; sep_rw [hpackN, hppk_n]; simp only [hppk]; sep_perm)
  | some ppk =>
    dsimp only [CloneEnv.SrcLate]; rw [hppk]; sep_rw [optPpk_to_bytes E.srcBlock (E.srcPtr + 248#64) E.dq ppk]
    simp only [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun padOpt => sepExists_elim fun padEnd => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(E.srcPtr + 248#64).toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4 ∧ (match ppk.preKeyId with | none => padOpt.length = 4 | some _ => padOpt.length = 0)⌝ ∗ _)
      (pure_sepConj_elim_left fun ⟨hsPk48, hpadEnd, hpadOpt⟩ => ?_)
    dsimp only [RustVecU8Own]; simp only [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun cPk => sepExists_elim fun bPk => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(E.srcPtr + 248#64).toNat + 24 ≤ 2 ^ 64 ∧ ppk.baseKey.length ≤ cPk ∧ cPk < 2 ^ 63 ∧ bPk ≠ 0#64 ∧ bPk.toNat + cPk ≤ 2 ^ 64⌝ ∗ _)
      (pure_sepConj_elim_left fun ⟨hsPk24, hlePk, hcPk63, hnePk, hbndPk⟩ => ?_)
    have hpackPpk : (ptsToU64 (E.srcPtr + 248#64) E.dq (BitVec.ofNat 64 cPk) ∗ ptsToU64 ((E.srcPtr + 248#64) + 8#64) E.dq bPk ∗ ptsToU64 ((E.srcPtr + 248#64) + 16#64) E.dq (BitVec.ofNat 64 ppk.baseKey.length) ∗ (if cPk = 0 then emp else ptsTo bPk E.dq ppk.baseKey ∗ if E.dq = .full then ptsToUninit (bPk + BitVec.ofNat 64 ppk.baseKey.length) (cPk - ppk.baseKey.length) ∗ E.srcBlock bPk cPk else emp) ∗ ptsTo ((E.srcPtr + 248#64) + 24#64) E.dq (preKeyIdBytes ppk.preKeyId padOpt) ∗ ptsToU64 ((E.srcPtr + 248#64) + 32#64) E.dq ppk.timestamp ∗ ptsToU32 ((E.srcPtr + 248#64) + 40#64) E.dq ppk.signedPreKeyId ∗ ptsTo ((E.srcPtr + 248#64) + 44#64) E.dq padEnd) ⊢ OptPendingPreKeyOwn E.srcBlock (E.srcPtr + 248#64) E.dq (some ppk) := by
      have pk := pack_rustVecU8Src (block := E.srcBlock) (ptr := E.srcPtr + 248#64) (bufPtr := bPk) (dq := E.dq) (cap := cPk) (bs := ppk.baseKey) ⟨hsPk24, hlePk, hcPk63, hnePk, hbndPk⟩
      refine Entails.trans ?_ (optPpk_of_bytes E.srcBlock (E.srcPtr + 248#64) E.dq ppk padOpt padEnd hsPk48 hpadEnd hpadOpt); sep_rw [pk]; sep_perm
    have hne1 := ofNat64_add_one_ne_zero hcPk63
    cases isB21 <;> (
      first | (simp only [↓reduceIte]; have h8 := hoChs8 rfl; subst h8) | simp only [Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block; prog_branch
      refine Entails.trans ?_ (hblk17 ppk hppk); dsimp only [CloneEnv.SrcLate]; rw [hppk]; sep_rw [hpackPpk]; sep_perm)

private theorem forget_wpOps_store {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w : ProofLib.V4.MemW} {addrVar valVar : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {Pre F : SepProp} (addr : BitVec 64) (bs : List (BitVec 8))
    (hPull : Pre ⊢ ptsTo addr .full bs ∗ F)
    (hCont : (ptsToUninit addr bs.length ∗ F) ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit)
        .erased ext cfg ab onExit (.store w addrVar valVar :: rest) env k) :
    Pre ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit)
        .erased ext cfg ab onExit (.store w addrVar valVar :: rest) env k :=
  Entails.trans hPull (Entails.trans (AtomSep.sepConj_mono (forget_ptsTo addr bs bs.length rfl) Entails.rfl)
    (Entails.trans (AtomSep.bupd_frame_r _ _)
      (Entails.trans (AtomSep.bupd_mono hCont)
        (ProofLib.Arm64.V5.instElimBupdArm64WpOpsStore P ext cfg ab onExit w addrVar valVar rest env k).elim_bupd)))

private theorem split_uninit_104_b15 (a : BitVec 64) :
    ptsToUninit a 104 =
      (ptsToUninit a 16 ∗ ptsToUninit (a + 16#64) 16 ∗ ptsToUninit (a + 32#64) 16 ∗
       ptsToUninit (a + 48#64) 16 ∗ ptsToUninit (a + 64#64) 16 ∗ ptsToUninit (a + 80#64) 16 ∗
       ptsToUninit (a + 96#64) 8) := by
  have h1 : ∀ (p : BitVec 64) (m n : Nat), m + n ≤ 2 ^ 64 →
      ptsToUninit p (m + n) = ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n :=
    fun p m n h => ptsToUninit_add (addr := p) (m := m) (n := n) h
  rw [show (104 : Nat) = 16 + 88 from rfl, h1 _ _ _ (by decide +kernel),
      show (88 : Nat) = 16 + 72 from rfl, h1 _ _ _ (by decide +kernel),
      show (72 : Nat) = 16 + 56 from rfl, h1 _ _ _ (by decide +kernel),
      show (56 : Nat) = 16 + 40 from rfl, h1 _ _ _ (by decide +kernel),
      show (40 : Nat) = 16 + 24 from rfl, h1 _ _ _ (by decide +kernel),
      show (24 : Nat) = 16 + 8 from rfl, h1 _ _ _ (by decide +kernel)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem protoChainSliceOwn_append_v5 (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (xs ys : List ProtoChainData) (p : BitVec 64), 104 * xs.length < 2 ^ 64 →
      ProtoChainSliceOwn block p dq (xs ++ ys) =
        (ProtoChainSliceOwn block p dq xs ∗ ProtoChainSliceOwn block (p + BitVec.ofNat 64 (104 * xs.length)) dq ys)
  | [], ys, p, _ => by simp [ProtoChainSliceOwn]
  | x :: xs, ys, p, h => by
      simp only [List.cons_append, ProtoChainSliceOwn, List.length_cons] at h ⊢
      rw [protoChainSliceOwn_append_v5 block dq xs ys (p + 104#64) (by omega), sepConj_assoc, BitVec.add_assoc,
        show (104#64 : BitVec 64) + BitVec.ofNat 64 (104 * xs.length) = BitVec.ofNat 64 (104 * (xs.length + 1)) by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]

private theorem chainSliceCost_append_v5 (f : ProtoChainData → Nat) :
    ∀ (xs ys : List ProtoChainData), chainSliceCost f (xs ++ ys) = chainSliceCost f xs + chainSliceCost f ys
  | [], _ => by simp [chainSliceCost]
  | _ :: xs, ys => by simp [chainSliceCost, chainSliceCost_append_v5 f xs ys, Nat.add_assoc]

private theorem stage2_rc_loop (E : CloneEnv)
    (oLoc oRem oRoot wSc0 outRcBuf : BitVec 64)
    (q70 q80 q90 qa0 qb0 qc0 : BitVec 128)
    (hrcNe : E.sd.receiverChains.length ≠ 0) (hcChs_ne : E.cChs ≠ 0)
    (houtNe : outRcBuf ≠ 0#64) (houtAl : outRcBuf.toNat % 8 = 0)
    (houtBnd : outRcBuf.toNat + 104 * E.sd.receiverChains.length ≤ 2 ^ 64) :
    ∀ (rem done : List ProtoChainData) (x0L : BitVec 64),
      done ++ rem = E.sd.receiverChains →
      (ptsToUninit E.sretPtr 344 ∗ E.AbUnused ∗ E.AbEarly oLoc oRem oRoot ∗ E.AbSc wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
       ptsToUninit (E.ab 0 + 8#64) 8 ∗ ptsToUninit (E.ab 0 + 16#64) 8 ∗ ptsToUninit (E.ab 0 + 24#64) 8 ∗
       ptsToUninit (E.ab 0 + 32#64) 4 ∗ ptsToUninit (E.ab 0 + 36#64) 4 ∗ ptsToUninit (E.ab 0 + 40#64) 8 ∗
       ClonedVecParts E.m.Block oLoc E.sd.localIdentityPublic ∗ ClonedVecParts E.m.Block oRem E.sd.remoteIdentityPublic ∗
       ClonedVecParts E.m.Block oRoot E.sd.rootKey ∗
       ClonedOptScParts E.m.Block (E.sretPtr + 144#64) wSc0 q70 q80 q90 qa0 qb0 qc0 E.sd.senderChain ∗
       E.m.Block outRcBuf (104 * E.sd.receiverChains.length) ∗
       ProtoChainSliceOwn E.m.Block outRcBuf .full done ∗
       ptsToUninit (outRcBuf + BitVec.ofNat 64 (104 * done.length)) (104 * rem.length) ∗
       E.SrcEarly ∗
       ptsToU64 (E.srcPtr + 72#64) E.dq (BitVec.ofNat 64 E.cChs) ∗ ptsToU64 (E.srcPtr + 80#64) E.dq E.bChs ∗
       ptsToU64 (E.srcPtr + 88#64) E.dq (BitVec.ofNat 64 E.sd.receiverChains.length) ∗
       ProtoChainSliceOwn E.srcBlock E.bChs E.dq done ∗
       ProtoChainSliceOwn E.srcBlock (E.bChs + BitVec.ofNat 64 (104 * done.length)) E.dq rem ∗
       (if E.dq = .full then ptsToUninit (E.bChs + BitVec.ofNat 64 (104 * E.sd.receiverChains.length)) (104 * (E.cChs - E.sd.receiverChains.length)) ∗ E.srcBlock E.bChs (104 * E.cChs) else emp) ∗
       OptProtoChainOwn E.srcBlock (E.srcPtr + 144#64) E.dq E.sd.senderChain ∗
       E.SrcLate ∗
       E.chainHeap (E.chPhys1 - E.rcBufPhys (104 * E.sd.receiverChains.length) - chainSliceCost E.chPhys done)
                   (E.chSlots1 - E.rcBufSlots (104 * E.sd.receiverChains.length) - chainSliceCost E.chSlots done)) ⊢
      E.wpBlk 14
        [.int .w64 x0L, .int .w64 (E.bChs + BitVec.ofNat 64 (104 * done.length)), .int .w64 E.sretPtr,
         .int .w64 (E.ab 0 + 216#64), .int .w64 (BitVec.ofNat 64 (104 * E.sd.receiverChains.length)),
         .int .w64 E.srcPtr, .int .w64 (E.ab 0 + 352#64), .int .w64 (BitVec.ofNat 64 rem.length),
         .int .w64 (E.bChs + BitVec.ofNat 64 (104 * done.length)), .int .w64 outRcBuf,
         .int .w64 (BitVec.ofNat 64 (104 * done.length)), .int .w64 (BitVec.ofNat 64 E.sd.receiverChains.length)] := by
  have hlt63 := max_malloc_req_lt_pow63
  have hmax104 := E.hchs104Max
  have hfinish : ∀ (done : List ProtoChainData) (x0f r0f : BitVec 64),
      done = E.sd.receiverChains →
      (ptsToUninit E.sretPtr 344 ∗ E.AbUnused ∗ E.AbEarly oLoc oRem oRoot ∗ E.AbSc wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
       ptsToUninit (E.ab 0 + 8#64) 8 ∗ ptsToUninit (E.ab 0 + 16#64) 8 ∗ ptsToUninit (E.ab 0 + 24#64) 8 ∗
       ptsToUninit (E.ab 0 + 32#64) 4 ∗ ptsToUninit (E.ab 0 + 36#64) 4 ∗ ptsToUninit (E.ab 0 + 40#64) 8 ∗
       ClonedVecParts E.m.Block oLoc E.sd.localIdentityPublic ∗ ClonedVecParts E.m.Block oRem E.sd.remoteIdentityPublic ∗
       ClonedVecParts E.m.Block oRoot E.sd.rootKey ∗
       ClonedOptScParts E.m.Block (E.sretPtr + 144#64) wSc0 q70 q80 q90 qa0 qb0 qc0 E.sd.senderChain ∗
       E.m.Block outRcBuf (104 * E.sd.receiverChains.length) ∗
       ProtoChainSliceOwn E.m.Block outRcBuf .full done ∗
       E.SrcEarly ∗
       ptsToU64 (E.srcPtr + 72#64) E.dq (BitVec.ofNat 64 E.cChs) ∗ ptsToU64 (E.srcPtr + 80#64) E.dq E.bChs ∗
       ptsToU64 (E.srcPtr + 88#64) E.dq (BitVec.ofNat 64 E.sd.receiverChains.length) ∗
       ProtoChainSliceOwn E.srcBlock E.bChs E.dq done ∗
       (if E.dq = .full then ptsToUninit (E.bChs + BitVec.ofNat 64 (104 * E.sd.receiverChains.length)) (104 * (E.cChs - E.sd.receiverChains.length)) ∗ E.srcBlock E.bChs (104 * E.cChs) else emp) ∗
       OptProtoChainOwn E.srcBlock (E.srcPtr + 144#64) E.dq E.sd.senderChain ∗
       E.SrcLate ∗
       E.chainHeap (E.chPhys1 - E.rcBufPhys (104 * E.sd.receiverChains.length) - chainSliceCost E.chPhys done)
                   (E.chSlots1 - E.rcBufSlots (104 * E.sd.receiverChains.length) - chainSliceCost E.chSlots done)) ⊢
      E.wpBlk 16
        [.int .w64 x0f, .int .w64 E.sretPtr, .int .w64 (BitVec.ofNat 64 (104 * E.sd.receiverChains.length)),
         .int .w64 E.srcPtr, .int .w64 (E.ab 0 + 352#64), .int .w64 0#64, .int .w64 r0f, .int .w64 outRcBuf,
         .int .w64 (BitVec.ofNat 64 (104 * E.sd.receiverChains.length)), .int .w64 (BitVec.ofNat 64 E.sd.receiverChains.length)] := by
    intro done x0f r0f hdone; subst hdone
    have hcvc : (ProtoChainSliceOwn E.m.Block outRcBuf .full E.sd.receiverChains ∗ E.m.Block outRcBuf (104 * E.sd.receiverChains.length)) ⊢
        ClonedVecChainParts E.m.Block outRcBuf E.sd.receiverChains := by
      dsimp only [ClonedVecChainParts]; simp only [hrcNe, ↓reduceIte]
      rw [pure_eq_emp ⟨by omega, by omega, houtNe, houtAl, houtBnd⟩, emp_sepConj]; sep_perm
    have hp_eq : E.chPhys1 - E.rcBufPhys (104 * E.sd.receiverChains.length) - chainSliceCost E.chPhys E.sd.receiverChains =
        E.chPhys0 - optChainCost E.chPhys E.sd.senderChain - vecChainCost E.rcBufPhys E.chPhys E.sd.receiverChains := by
      dsimp only [CloneEnv.chPhys1, vecChainCost]; simp only [hrcNe, ↓reduceIte]; omega
    have hs_eq : E.chSlots1 - E.rcBufSlots (104 * E.sd.receiverChains.length) - chainSliceCost E.chSlots E.sd.receiverChains =
        E.chSlots0 - optChainCost E.chSlots E.sd.senderChain - vecChainCost E.rcBufSlots E.chSlots E.sd.receiverChains := by
      dsimp only [CloneEnv.chSlots1, vecChainCost]; simp only [hrcNe, ↓reduceIte]; omega
    have hk := stage3a_ppk E oLoc oRem oRoot outRcBuf wSc0 0#64 r0f x0f (BitVec.ofNat 64 (104 * E.sd.receiverChains.length)) (BitVec.ofNat 64 (104 * E.sd.receiverChains.length)) q70 q80 q90 qa0 qb0 qc0 false (by intro h; cases h)
    simp only [Bool.false_eq_true, ↓reduceIte] at hk
    refine Entails.trans ?_ hk
    rw [hp_eq, hs_eq]; dsimp only [CloneEnv.ClonedEarly, CloneEnv.SrcMid]; simp only [hcChs_ne, ↓reduceIte]
    sep_rw [hcvc, E.hexit]; sep_perm
  intro rem
  induction rem with
  | nil =>
    intro done x0L hsplit
    have hdone : done = E.sd.receiverChains := by simpa using hsplit
    subst hdone
    prog_enter; prog_steps_block; simp only [beq_self_eq_true, ↓reduceIte]
    refine Entails.trans ?_ (hfinish E.sd.receiverChains x0L _ rfl)
    simp only [List.length_nil, Nat.mul_zero, ProtoChainSliceOwn, ptsToUninit_zero]; sep_perm
  | cons ch rest ih =>
    intro done x0L hsplit
    have hlen_eq : done.length + (rest.length + 1) = E.sd.receiverChains.length := by
      have := congrArg List.length hsplit; simp at this; omega
    have hsub_ne : BitVec.ofNat 64 (104 * E.sd.receiverChains.length) - BitVec.ofNat 64 (104 * done.length) ≠ 0#64 := by
      have hdiff : BitVec.ofNat 64 (104 * E.sd.receiverChains.length) - BitVec.ofNat 64 (104 * done.length) =
          BitVec.ofNat 64 (104 * (rest.length + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      rw [hdiff]; exact ofNat64_ne_zero (by omega) (by omega)
    have hch_mem : ch ∈ E.sd.receiverChains := by rw [← hsplit]; simp
    have hchBnd : ProtoChainCloneBounded ch := E.hchsAll ch hch_mem
    have hcost_p : E.chPhys ch ≤ E.chPhys1 - E.rcBufPhys (104 * E.sd.receiverChains.length) - chainSliceCost E.chPhys done := by
      have h1 := E.hch_le_p
      have h2 : chainSliceCost E.chPhys E.sd.receiverChains = chainSliceCost E.chPhys done + E.chPhys ch + chainSliceCost E.chPhys rest := by
        rw [← hsplit, chainSliceCost_append_v5]; simp [chainSliceCost, Nat.add_assoc]
      dsimp only [CloneEnv.chPhys1, vecChainCost] at h1 ⊢; simp only [hrcNe, ↓reduceIte] at h1; omega
    have hcost_s : E.chSlots ch ≤ E.chSlots1 - E.rcBufSlots (104 * E.sd.receiverChains.length) - chainSliceCost E.chSlots done := by
      have h1 := E.hch_le_s
      have h2 : chainSliceCost E.chSlots E.sd.receiverChains = chainSliceCost E.chSlots done + E.chSlots ch + chainSliceCost E.chSlots rest := by
        rw [← hsplit, chainSliceCost_append_v5]; simp [chainSliceCost, Nat.add_assoc]
      dsimp only [CloneEnv.chSlots1, vecChainCost] at h1 ⊢; simp only [hrcNe, ↓reduceIte] at h1; omega
    have hab216_104 : (E.ab 0 + 216#64).toNat + 104 ≤ 2 ^ 64 := by
      have h0 := E.hab0_336; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
    have houtElem_104 : (outRcBuf + BitVec.ofNat 64 (104 * done.length)).toNat + 104 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, ofNat64_toNat (by omega)]; omega
    have hsplit_uninit : ptsToUninit (outRcBuf + BitVec.ofNat 64 (104 * done.length)) (104 * (rest.length + 1)) =
        (ptsToUninit (outRcBuf + BitVec.ofNat 64 (104 * done.length)) 104 ∗
         ptsToUninit ((outRcBuf + BitVec.ofNat 64 (104 * done.length)) + 104#64) (104 * rest.length)) := by
      rw [show 104 * (rest.length + 1) = 104 + 104 * rest.length by omega]
      exact ptsToUninit_add (by omega)
    have hadd_104 : ∀ p : BitVec 64, p + BitVec.ofNat 64 (104 * done.length) + 104#64 = p + BitVec.ofNat 64 (104 * (done.length + 1)) := by
      intro p; rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    prog_enter; prog_steps_block; prog_branch
    dsimp only [CloneEnv.AbUnused, ProtoChainSliceOwn]
    prog_enter; prog_steps_block
    prog_ext_call! (E.hCallChain (E.ab 0 + 216#64) (E.bChs + BitVec.ofNat 64 (104 * done.length)) ch
      (E.chPhys1 - E.rcBufPhys (104 * E.sd.receiverChains.length) - chainSliceCost E.chPhys done)
      (E.chSlots1 - E.rcBufSlots (104 * E.sd.receiverChains.length) - chainSliceCost E.chSlots done)) => r0c
    sep_rw [reloc_protoChain E.m.Block .full ch (E.ab 0 + 216#64) (outRcBuf + BitVec.ofNat 64 (104 * done.length)) houtElem_104]
    simp only [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun bsCh => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜bsCh.length = 104⌝ ∗ _) (pure_sepConj_elim_left fun hbsCh => ?_)
    simp only [List.length_cons]
    have hsp15 := split_104_b15 (E.ab 0 + 216#64) bsCh hbsCh
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp15
    rw [hsp15, hsplit_uninit, split_uninit_104_b15]
    -- Step through loads & first 6 stores, leaving the final .store .w128 to absorb forget_ptsTo!
    (repeat prog_pure); prog_load; (repeat prog_pure); prog_load; (repeat prog_pure); prog_load; (repeat prog_pure); prog_load
    (repeat prog_pure); prog_load; (repeat prog_pure); prog_store; (repeat prog_pure); prog_store
    (repeat prog_pure); prog_load; (repeat prog_pure); prog_load
    (repeat prog_pure); prog_store; prog_store; (repeat prog_pure); prog_store; (repeat prog_pure); prog_store; (repeat prog_pure)
    -- Repack ab 0 + 216 bytes and forget into ptsToUninit (ab 0 + 216) 104 before the final .store
    sep_rw [Entails.of_eq hsp15.symm]
    refine forget_wpOps_store (E.ab 0 + 216#64) bsCh Entails.rfl ?_
    rw [hbsCh]
    prog_steps_block
    -- Reassemble bsCh at outElem into ProtoChainOwn
    let outElem := outRcBuf + BitVec.ofNat 64 (104 * done.length)
    have hch_own :
        (ptsTo outElem .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bsCh 0 16) 0)) ∗
         ptsTo (outElem + 16#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bsCh 16 16) 0)) ∗
         ptsTo (outElem + 32#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bsCh 32 16) 0)) ∗
         ptsTo (outElem + 48#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bsCh 48 16) 0)) ∗
         ptsTo (outElem + 64#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bsCh 64 16) 0)) ∗
         ptsTo (outElem + 80#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bsCh 80 16) 0)) ∗
         ptsTo (outElem + 96#64) .full (leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice bsCh 96 8) 0)) ∗
         (ptsTo outElem .full bsCh -∗ ProtoChainOwn E.m.Block outElem .full ch)) ⊢
        ProtoChainOwn E.m.Block outElem .full ch := by
      have hj := split_104_b15 outElem bsCh hbsCh; dsimp only [ptsToU64] at hj
      refine Entails.trans (by rw [hj]; sep_perm : _ ⊢ ptsTo outElem .full bsCh ∗ (ptsTo outElem .full bsCh -∗ ProtoChainOwn E.m.Block outElem .full ch)) (AtomSep.sepImp_mp_symm _ _)
    have hdone_app : ProtoChainSliceOwn E.m.Block outRcBuf .full (done ++ [ch]) =
        (ProtoChainSliceOwn E.m.Block outRcBuf .full done ∗ ProtoChainOwn E.m.Block (outRcBuf + BitVec.ofNat 64 (104 * done.length)) .full ch) := by
      rw [protoChainSliceOwn_append_v5 E.m.Block .full done [ch] outRcBuf (by omega)]; simp [ProtoChainSliceOwn]
    have hsrc_app : ProtoChainSliceOwn E.srcBlock E.bChs E.dq (done ++ [ch]) =
        (ProtoChainSliceOwn E.srcBlock E.bChs E.dq done ∗ ProtoChainOwn E.srcBlock (E.bChs + BitVec.ofNat 64 (104 * done.length)) E.dq ch) := by
      rw [protoChainSliceOwn_append_v5 E.srcBlock E.dq done [ch] E.bChs (by omega)]; simp [ProtoChainSliceOwn]
    have hcost_p' : E.chPhys1 - E.rcBufPhys (104 * E.sd.receiverChains.length) - chainSliceCost E.chPhys done - E.chPhys ch =
        E.chPhys1 - E.rcBufPhys (104 * E.sd.receiverChains.length) - chainSliceCost E.chPhys (done ++ [ch]) := by
      rw [chainSliceCost_append_v5]; simp [chainSliceCost]; omega
    have hcost_s' : E.chSlots1 - E.rcBufSlots (104 * E.sd.receiverChains.length) - chainSliceCost E.chSlots done - E.chSlots ch =
        E.chSlots1 - E.rcBufSlots (104 * E.sd.receiverChains.length) - chainSliceCost E.chSlots (done ++ [ch]) := by
      rw [chainSliceCost_append_v5]; simp [chainSliceCost]; omega
    have hsub1 : BitVec.ofNat 64 (rest.length + 1) - 1#64 = BitVec.ofNat 64 rest.length := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hdone104 : BitVec.ofNat 64 (104 * done.length) + 104#64 = BitVec.ofNat 64 (104 * (done.length + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    cases rest with
    | nil =>
      simp only [List.length_nil] at hsub1 ⊢
      rw [hsub1]; prog_branch
      have hdone_eq : done ++ [ch] = E.sd.receiverChains := by simpa using hsplit
      have h104_eq : BitVec.ofNat 64 (104 * (done.length + 1)) = BitVec.ofNat 64 (104 * E.sd.receiverChains.length) := by
        rw [← hdone_eq]; simp
      have hk := hfinish (done ++ [ch]) r0c (E.bChs + BitVec.ofNat 64 (104 * done.length) + 104#64) hdone_eq
      rw [hdone104, h104_eq]; refine Entails.trans ?_ hk
      dsimp only [CloneEnv.AbUnused, ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.as64]
      rw [hdone_app, hsrc_app, ← hcost_p', ← hcost_s']
      simp only [Nat.mul_zero, ProtoChainSliceOwn, ptsToUninit_zero]
      sep_rw [hch_own]; sep_perm
    | cons ch' rest' =>
      simp only [List.length_cons] at hlen_eq
      have hrem_ne : BitVec.ofNat 64 (rest'.length + 1) ≠ 0#64 := ofNat64_ne_zero (by omega) (by omega)
      rw [hsub1]; prog_branch
      have hsplit' : (done ++ [ch]) ++ (ch' :: rest') = E.sd.receiverChains := by simpa [List.append_assoc] using hsplit
      have hk := ih (done ++ [ch]) r0c hsplit'
      simp only [List.length_append, List.length_singleton] at hk
      rw [hadd_104 E.bChs, hdone104]
      refine Entails.trans ?_ hk
      dsimp only [CloneEnv.AbUnused, ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.as64]
      rw [hdone_app, hsrc_app, ← hcost_p', ← hcost_s', hadd_104 outRcBuf]
      sep_rw [hch_own]; sep_perm

private theorem stage2_rc (E : CloneEnv)
    (oLoc oRem oRoot wSc0 wOpt0 wOpt1 x0r uVer u0 : BitVec 64)
    (q70 q80 q90 qa0 qb0 qc0 : BitVec 128) :
    (ptsToUninit E.sretPtr 344 ∗ E.AbUnused ∗ E.AbEarly oLoc oRem oRoot ∗ E.AbSc wSc0 q70 q80 q90 qa0 qb0 qc0 ∗
     ptsToUninit (E.ab 0 + 8#64) 8 ∗ ptsToUninit (E.ab 0 + 16#64) 8 ∗ ptsToUninit (E.ab 0 + 24#64) 8 ∗
     ptsToUninit (E.ab 0 + 32#64) 4 ∗ ptsToUninit (E.ab 0 + 36#64) 4 ∗ ptsToUninit (E.ab 0 + 40#64) 8 ∗
     ClonedVecParts E.m.Block oLoc E.sd.localIdentityPublic ∗ ClonedVecParts E.m.Block oRem E.sd.remoteIdentityPublic ∗
     ClonedVecParts E.m.Block oRoot E.sd.rootKey ∗
     ClonedOptScParts E.m.Block (E.sretPtr + 144#64) wSc0 q70 q80 q90 qa0 qb0 qc0 E.sd.senderChain ∗
     E.SrcEarly ∗ E.SrcMid ∗ E.SrcLate ∗ E.chainHeap E.chPhys1 E.chSlots1) ⊢
    E.wpBlk (if E.sd.receiverChains.length = 0 then 21 else 12)
      (if E.sd.receiverChains.length = 0
       then [.int .w64 x0r, .int .w64 E.sretPtr, .int .w64 uVer, .int .w64 E.srcPtr, .int .w64 (E.ab 0 + 352#64),
             .int .w64 wOpt0, .int .w64 wOpt1, .int .w64 u0, .int .w64 (BitVec.ofNat 64 E.sd.receiverChains.length)]
       else [.int .w64 E.sretPtr, .int .w64 (E.ab 0 + 216#64), .int .w64 uVer, .int .w64 E.srcPtr,
             .int .w64 (E.ab 0 + 352#64), .int .w64 (BitVec.ofNat 64 E.sd.receiverChains.length)]) := by
  have hlt63 := max_malloc_req_lt_pow63
  by_cases hrc0 : E.sd.receiverChains.length = 0
  · simp only [hrc0, ↓reduceIte]
    have hnil : E.sd.receiverChains = [] := List.eq_nil_of_length_eq_zero hrc0
    have hcvc : emp ⊢ ClonedVecChainParts E.m.Block 8#64 E.sd.receiverChains := by
      rw [hnil]; dsimp only [ClonedVecChainParts]; simp only [List.length_nil, ↓reduceIte]
      rw [pure_eq_emp (by decide +kernel), emp_sepConj]; exact Entails.rfl
    have hp_eq : E.chPhys1 = E.chPhys0 - optChainCost E.chPhys E.sd.senderChain - vecChainCost E.rcBufPhys E.chPhys E.sd.receiverChains := by
      simp [CloneEnv.chPhys1, vecChainCost, hnil]
    have hs_eq : E.chSlots1 = E.chSlots0 - optChainCost E.chSlots E.sd.senderChain - vecChainCost E.rcBufSlots E.chSlots E.sd.receiverChains := by
      simp [CloneEnv.chSlots1, vecChainCost, hnil]
    have hk := stage3a_ppk E oLoc oRem oRoot 8#64 wSc0 wOpt0 wOpt1 x0r uVer u0 q70 q80 q90 qa0 qb0 qc0 true (fun _ => rfl)
    simp only [↓reduceIte, hrc0] at hk ⊢
    refine Entails.trans ?_ hk
    rw [hp_eq, hs_eq, ← emp_sepConj (E.chainHeap _ _)]; dsimp only [CloneEnv.ClonedEarly]
    sep_rw [hcvc, E.hexit]; sep_perm
  · simp only [hrc0, ↓reduceIte]
    have hcChs_ne : E.cChs ≠ 0 := by have := E.hleChs; omega
    have hmax104 := E.hchs104Max
    have hmul104 : BitVec.ofNat 64 E.sd.receiverChains.length * 104#64 =
        BitVec.ofNat 64 (104 * E.sd.receiverChains.length) := by
      simpa using mul_104_bv (n := E.sd.receiverChains.length) (by omega)
    dsimp only [CloneEnv.SrcMid]; simp only [hcChs_ne, ↓reduceIte]
    prog_enter; prog_steps_block
    prog_ext_call! E.hCallNoAlloc => _
    prog_steps_block
    rw [hmul104]
    prog_ext_call! (E.hCallAllocChain E.chPhys1 E.chSlots1) => outRcBuf
    · have hp := E.hch_le_p; have hs := E.hch_le_s
      dsimp only [CloneEnv.chPhys1, CloneEnv.chSlots1, vecChainCost] at hp hs ⊢
      simp only [hrc0, ↓reduceIte] at hp hs
      rw [ofNat64_toNat (by omega)]
      exact ⟨by omega, hmax104, by decide +kernel, by simp; omega, by omega, by omega⟩
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨houtNe, houtAl16, _, houtBnd⟩ => ?_
    prog_steps_block; prog_branch
    prog_enter; prog_steps_block
    rw [ofNat64_toNat (by omega)] at houtBnd ⊢
    rw [hmul104]
    have houtAl : outRcBuf.toNat % 8 = 0 := by omega
    have hk := stage2_rc_loop E oLoc oRem oRoot wSc0 outRcBuf q70 q80 q90 qa0 qb0 qc0 hrc0 hcChs_ne houtNe houtAl houtBnd E.sd.receiverChains [] outRcBuf rfl
    simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, ProtoChainSliceOwn, chainSliceCost, Nat.sub_zero] at hk
    refine Entails.trans ?_ hk; sep_perm

private theorem stage1_sc (E : CloneEnv)
    (oLoc oRem oRoot x0_10 u0 : BitVec 64) :
    (ptsToUninit E.sretPtr 344 ∗ E.AbUnused ∗
     ptsToU64 (E.ab 0 + 344#64) .full (BitVec.ofNat 64 E.sd.localIdentityPublic.length) ∗
     ptsToUninit (E.ab 0 + 60#64) 4 ∗ ptsToU64 (E.ab 0 + 64#64) .full oRoot ∗
     ptsToUninit (E.ab 0 + 72#64) 8 ∗ ptsToUninit (E.ab 0 + 80#64) 8 ∗
     ptsToUninit (E.ab 0 + 88#64) 8 ∗ ptsToUninit (E.ab 0 + 96#64) 8 ∗ ptsToUninit (E.ab 0 + 108#64) 4 ∗
     ptsToUninit (E.ab 0 + 48#64) 8 ∗ ptsToUninit (E.ab 0 + 112#64) 16 ∗ ptsToUninit (E.ab 0 + 128#64) 16 ∗
     ptsToUninit (E.ab 0 + 144#64) 16 ∗ ptsToUninit (E.ab 0 + 160#64) 16 ∗ ptsToUninit (E.ab 0 + 176#64) 16 ∗
     ptsToUninit (E.ab 0 + 192#64) 16 ∗
     ptsToUninit (E.ab 0 + 8#64) 8 ∗ ptsToUninit (E.ab 0 + 16#64) 8 ∗ ptsToUninit (E.ab 0 + 24#64) 8 ∗
     ptsToUninit (E.ab 0 + 32#64) 4 ∗ ptsToUninit (E.ab 0 + 36#64) 4 ∗ ptsToUninit (E.ab 0 + 40#64) 8 ∗
     ClonedVecParts E.m.Block oLoc E.sd.localIdentityPublic ∗ ClonedVecParts E.m.Block oRem E.sd.remoteIdentityPublic ∗
     ClonedVecParts E.m.Block oRoot E.sd.rootKey ∗
     E.SrcEarly ∗ E.SrcMid ∗ E.SrcLate ∗ E.chainHeap E.chPhys0 E.chSlots0) ⊢
    E.wpBlk 10
      [.int .w64 x0_10, .int .w64 E.sretPtr, .int .w64 (BitVec.zeroExtend 64 E.sd.sessionVersion),
       .int .w64 E.srcPtr, .int .w64 (E.ab 0 + 352#64), .int .w64 oLoc,
       .int .w64 (BitVec.ofNat 64 E.sd.remoteIdentityPublic.length),
       .int .w64 (BitVec.ofNat 64 E.sd.rootKey.length), .int .w64 u0, .int .w64 oRem] := by
  have hlt63 := max_malloc_req_lt_pow63
  have hsc104_dst : (E.sretPtr + 144#64).toNat + 104 ≤ 2 ^ 64 := by
    have h0 := E.hsret344; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  have hab216_104 : (E.ab 0 + 216#64).toNat + 104 ≤ 2 ^ 64 := by
    have h0 := E.hab0_336; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  cases hsc : E.sd.senderChain with
  | none =>
    have hp1 : E.chPhys1 = E.chPhys0 := by simp [CloneEnv.chPhys1, optChainCost, hsc]
    have hs1 : E.chSlots1 = E.chSlots0 := by simp [CloneEnv.chSlots1, optChainCost, hsc]
    dsimp only [CloneEnv.SrcEarly, CloneEnv.SrcMid]; rw [hsc]; dsimp only [OptProtoChainOwn]
    simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
    refine sepExists_elim fun scTail => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(E.srcPtr + 144#64).toNat + 104 ≤ 2 ^ 64 ∧ scTail.length = 96⌝ ∗ _)
      (pure_sepConj_elim_left fun ⟨hsSc104, hscTail⟩ => ?_)
    have hpackSc : (ptsToU64 (E.srcPtr + 144#64) E.dq vecNoneNicheWord ∗ ptsTo ((E.srcPtr + 144#64) + 8#64) E.dq scTail) ⊢ OptProtoChainOwn E.srcBlock (E.srcPtr + 144#64) E.dq none := by
      dsimp only [OptProtoChainOwn]; refine Entails.trans ?_ (sepExists_intro _ scTail); rw [pure_eq_emp ⟨hsSc104, hscTail⟩, emp_sepConj]; sep_perm
    prog_enter; prog_steps_block; prog_branch
    -- B20: store wSc0, then materialize ab 0 + 112..192 right before .load of rcLen
    prog_enter; prog_pure; prog_store; prog_pure; prog_pure
    refine materialize_wpOps_load (E.ab 0 + 112#64) 16 (by sep_perm) fun b70 hb70 => ?_
    refine materialize_wpOps_load (E.ab 0 + 128#64) 16 (by sep_perm) fun b80 hb80 => ?_
    refine materialize_wpOps_load (E.ab 0 + 144#64) 16 (by sep_perm) fun b90 hb90 => ?_
    refine materialize_wpOps_load (E.ab 0 + 160#64) 16 (by sep_perm) fun ba0 hba0 => ?_
    refine materialize_wpOps_load (E.ab 0 + 176#64) 16 (by sep_perm) fun bb0 hbb0 => ?_
    refine materialize_wpOps_load (E.ab 0 + 192#64) 16 (by sep_perm) fun bc0 hbc0 => ?_
    let q70 := word128OfBytesLE b70 0; let q80 := word128OfBytesLE b80 0; let q90 := word128OfBytesLE b90 0
    let qa0 := word128OfBytesLE ba0 0; let qb0 := word128OfBytesLE bb0 0; let qc0 := word128OfBytesLE bc0 0
    have h128 : ∀ (a : BitVec 64) (bs : List (BitVec 8)), bs.length = 16 → ptsTo a .full bs = ptsTo a .full (leBytes128 (word128OfBytesLE bs 0)) := fun a bs hl => by
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
    rw [h128 _ b70 hb70, h128 _ b80 hb80, h128 _ b90 hb90, h128 _ ba0 hba0, h128 _ bb0 hbb0, h128 _ bc0 hbc0]
    have hsc_n : emp ⊢ ClonedOptScParts E.m.Block (E.sretPtr + 144#64) vecNoneNicheWord q70 q80 q90 qa0 qb0 qc0 E.sd.senderChain := by
      rw [hsc]; dsimp only [ClonedOptScParts]; rw [pure_eq_emp rfl]; exact Entails.rfl
    prog_steps_block
    by_cases hrc0 : E.sd.receiverChains.length = 0
    · simp only [hrc0]; prog_branch
      have hk := stage2_rc E oLoc oRem oRoot vecNoneNicheWord oLoc (BitVec.ofNat 64 E.sd.remoteIdentityPublic.length) x0_10 (BitVec.zeroExtend 64 E.sd.sessionVersion) u0 q70 q80 q90 qa0 qb0 qc0
      simp only [hrc0, ↓reduceIte] at hk ⊢
      refine Entails.trans ?_ hk
      dsimp only [CloneEnv.AbEarly, CloneEnv.AbSc, CloneEnv.SrcEarly, CloneEnv.SrcMid, ProofLib.V4.Val.encodeLE]
      rw [hsc, hp1, hs1, ← emp_sepConj (E.chainHeap E.chPhys0 E.chSlots0)]
      simp only [hrc0, ptsToU64, ptsToU32] at hpackSc ⊢
      sep_rw [hpackSc, hsc_n]; simp only [hsc]; sep_perm
    · have hrc0_bv : BitVec.ofNat 64 E.sd.receiverChains.length ≠ 0#64 := ofNat64_ne_zero (by have := E.hchs104Max; omega) hrc0
      prog_branch
      have hk := stage2_rc E oLoc oRem oRoot vecNoneNicheWord oLoc (BitVec.ofNat 64 E.sd.remoteIdentityPublic.length) x0_10 (BitVec.zeroExtend 64 E.sd.sessionVersion) u0 q70 q80 q90 qa0 qb0 qc0
      simp only [hrc0, ↓reduceIte] at hk ⊢
      refine Entails.trans ?_ hk
      dsimp only [CloneEnv.AbEarly, CloneEnv.AbSc, CloneEnv.SrcEarly, CloneEnv.SrcMid, ProofLib.V4.Val.encodeLE]
      rw [hsc, hp1, hs1, ← emp_sepConj (E.chainHeap E.chPhys0 E.chSlots0)]
      simp only [ptsToU64, ptsToU32] at hpackSc ⊢
      sep_rw [hpackSc, hsc_n]; simp only [hsc]; sep_perm
  | some sc =>
    have hscBnd' : ProtoChainCloneBounded sc := by have := E.hscBnd; simpa [hsc] using this
    have hp1 : E.chPhys1 = E.chPhys0 - E.chPhys sc := by simp [CloneEnv.chPhys1, optChainCost, hsc]
    have hs1 : E.chSlots1 = E.chSlots0 - E.chSlots sc := by simp [CloneEnv.chSlots1, optChainCost, hsc]
    have hcp_le : E.chPhys sc ≤ E.chPhys0 := by have := E.hch_le_p; simp only [optChainCost, hsc] at this; omega
    have hcs_le : E.chSlots sc ≤ E.chSlots0 := by have := E.hch_le_s; simp only [optChainCost, hsc] at this; omega
    dsimp only [CloneEnv.SrcEarly, CloneEnv.SrcMid]; rw [hsc]
    dsimp only [OptProtoChainOwn, ProtoChainOwn]
    have hunf_srk : RustVecU8Own E.srcBlock (E.srcPtr + 144#64) E.dq sc.senderRatchetKey = (∃ₛ cap bufPtr, ⌜(E.srcPtr + 144#64).toNat + 24 ≤ 2 ^ 64 ∧ sc.senderRatchetKey.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗ ptsToU64 (E.srcPtr + 144#64) E.dq (BitVec.ofNat 64 cap) ∗ ptsToU64 ((E.srcPtr + 144#64) + 8#64) E.dq bufPtr ∗ ptsToU64 ((E.srcPtr + 144#64) + 16#64) E.dq (BitVec.ofNat 64 sc.senderRatchetKey.length) ∗ if cap = 0 then emp else ptsTo bufPtr E.dq sc.senderRatchetKey ∗ if E.dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 sc.senderRatchetKey.length) (cap - sc.senderRatchetKey.length) ∗ E.srcBlock bufPtr cap else emp) := rfl
    rw [hunf_srk]; simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
    refine sepExists_elim fun cSrk => sepExists_elim fun bSrk => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(E.srcPtr + 144#64).toNat + 104 ≤ 2 ^ 64⌝ ∗ _) (pure_sepConj_elim_left fun hsSc104 => ?_)
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(E.srcPtr + 144#64).toNat + 24 ≤ 2 ^ 64 ∧ sc.senderRatchetKey.length ≤ cSrk ∧ cSrk < 2 ^ 63 ∧ bSrk ≠ 0#64 ∧ bSrk.toNat + cSrk ≤ 2 ^ 64⌝ ∗ _)
      (pure_sepConj_elim_left fun ⟨hsSrk24, hleSrk, hcSrk63, hneSrk, hbndSrk⟩ => ?_)
    have hne1 := ofNat64_add_one_ne_zero hcSrk63
    have hpackSc : (ptsToU64 (E.srcPtr + 144#64) E.dq (BitVec.ofNat 64 cSrk) ∗ ptsToU64 ((E.srcPtr + 144#64) + 8#64) E.dq bSrk ∗ ptsToU64 ((E.srcPtr + 144#64) + 16#64) E.dq (BitVec.ofNat 64 sc.senderRatchetKey.length) ∗ (if cSrk = 0 then emp else ptsTo bSrk E.dq sc.senderRatchetKey ∗ if E.dq = .full then ptsToUninit (bSrk + BitVec.ofNat 64 sc.senderRatchetKey.length) (cSrk - sc.senderRatchetKey.length) ∗ E.srcBlock bSrk cSrk else emp) ∗ RustVecU8Own E.srcBlock ((E.srcPtr + 144#64) + 24#64) E.dq sc.senderRatchetKeyPrivate ∗ VecProtoMessageKeyOwn E.srcBlock ((E.srcPtr + 144#64) + 48#64) E.dq sc.messageKeys ∗ OptProtoChainKeyOwn E.srcBlock ((E.srcPtr + 144#64) + 72#64) E.dq sc.chainKey) ⊢ ProtoChainOwn E.srcBlock (E.srcPtr + 144#64) E.dq sc := by
      dsimp only [ProtoChainOwn]; rw [pure_eq_emp hsSc104, emp_sepConj]
      sep_rw [pack_rustVecU8Src (block := E.srcBlock) (ptr := E.srcPtr + 144#64) (bufPtr := bSrk) (dq := E.dq) (cap := cSrk) (bs := sc.senderRatchetKey) ⟨hsSrk24, hleSrk, hcSrk63, hneSrk, hbndSrk⟩]; sep_perm
    prog_enter; prog_steps_block; prog_branch
    -- B11: repack ProtoChainOwn for call 3, then relocate to sretPtr + 144 and copy 104B into ab 0
    sep_rw [hpackSc]
    dsimp only [CloneEnv.AbUnused]
    prog_enter; prog_steps_block
    prog_ext_call! (E.hCallChain (E.ab 0 + 216#64) (E.srcPtr + 144#64) sc E.chPhys0 E.chSlots0) => r0c
    sep_rw [reloc_protoChain E.m.Block .full sc (E.ab 0 + 216#64) (E.sretPtr + 144#64) hsc104_dst]
    simp only [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun bsSc => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜bsSc.length = 104⌝ ∗ _) (pure_sepConj_elim_left fun hbsSc => ?_)
    have hsp11 := split_104_b11 (E.ab 0 + 216#64) bsSc hbsSc
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp11
    rw [hsp11]
    -- Step all 7 loads from ab 0 + 216 and 7 stores to ab 0 + {48, 112..192}, plus load of rcLen, stopping at store of rootLen
    (repeat prog_pure); prog_load; (repeat prog_pure); prog_load; (repeat prog_pure); prog_load; (repeat prog_pure); prog_load
    (repeat prog_pure); prog_store; (repeat prog_pure); prog_store
    (repeat prog_pure); prog_load; (repeat prog_pure); prog_load
    (repeat prog_pure); prog_store; (repeat prog_pure); prog_store; (repeat prog_pure); prog_store
    (repeat prog_pure); prog_load; (repeat prog_pure); prog_store; (repeat prog_pure); prog_store
    (repeat prog_pure); prog_load; (repeat prog_pure)
    -- Now at Op.store .w64 of rootLen to ab 0 + 72; forget ab 0 + 216 into ptsToUninit (ab 0 + 216) 104!
    sep_rw [Entails.of_eq hsp11.symm]
    refine forget_wpOps_store (E.ab 0 + 216#64) bsSc Entails.rfl ?_
    rw [hbsSc]
    prog_steps_block
    let wSc0 := word64OfBytesLE (AtomSep.Pure.readSlice bsSc 0 8) 0
    let q70 := word128OfBytesLE (AtomSep.Pure.readSlice bsSc 8 16) 0
    let q80 := word128OfBytesLE (AtomSep.Pure.readSlice bsSc 24 16) 0
    let q90 := word128OfBytesLE (AtomSep.Pure.readSlice bsSc 40 16) 0
    let qa0 := word128OfBytesLE (AtomSep.Pure.readSlice bsSc 56 16) 0
    let qb0 := word128OfBytesLE (AtomSep.Pure.readSlice bsSc 72 16) 0
    let qc0 := word128OfBytesLE (AtomSep.Pure.readSlice bsSc 88 16) 0
    have hsc_p : (ptsTo (E.sretPtr + 144#64) .full bsSc -∗ ProtoChainOwn E.m.Block (E.sretPtr + 144#64) .full sc) ⊢
        ClonedOptScParts E.m.Block (E.sretPtr + 144#64) wSc0 q70 q80 q90 qa0 qb0 qc0 E.sd.senderChain := by
      rw [hsc]; dsimp only [ClonedOptScParts]; refine Entails.trans ?_ (sepExists_intro _ bsSc)
      rw [pure_eq_emp ⟨hbsSc,
        SessionClone2.leBytes64_slice bsSc 0 (by omega), SessionClone2.leBytes128_slice bsSc 8 (by omega),
        SessionClone2.leBytes128_slice bsSc 24 (by omega), SessionClone2.leBytes128_slice bsSc 40 (by omega),
        SessionClone2.leBytes128_slice bsSc 56 (by omega), SessionClone2.leBytes128_slice bsSc 72 (by omega),
        SessionClone2.leBytes128_slice bsSc 88 (by omega)⟩, emp_sepConj]
      exact Entails.rfl
    by_cases hrc0 : E.sd.receiverChains.length = 0
    · simp only [hrc0]; prog_branch
      have hk := stage2_rc E oLoc oRem oRoot wSc0 oLoc (BitVec.ofNat 64 E.sd.remoteIdentityPublic.length) r0c (BitVec.zeroExtend 64 E.sd.sessionVersion) u0 q70 q80 q90 qa0 qb0 qc0
      simp only [hrc0, ↓reduceIte] at hk ⊢
      refine Entails.trans ?_ hk
      dsimp only [CloneEnv.AbUnused, CloneEnv.AbEarly, CloneEnv.AbSc, CloneEnv.SrcEarly, CloneEnv.SrcMid, OptProtoChainOwn, ProofLib.V4.Val.encodeLE]
      rw [hp1, hs1]; simp only [hsc, hrc0, ptsToU64, ptsToU32]
      sep_rw [hsc_p]; simp only [hsc]; sep_perm
    · have hrc0_bv : BitVec.ofNat 64 E.sd.receiverChains.length ≠ 0#64 := ofNat64_ne_zero (by have := E.hchs104Max; omega) hrc0
      prog_branch
      have hk := stage2_rc E oLoc oRem oRoot wSc0 oLoc (BitVec.ofNat 64 E.sd.remoteIdentityPublic.length) r0c (BitVec.zeroExtend 64 E.sd.sessionVersion) u0 q70 q80 q90 qa0 qb0 qc0
      simp only [hrc0, ↓reduceIte] at hk ⊢
      refine Entails.trans ?_ hk
      dsimp only [CloneEnv.AbUnused, CloneEnv.AbEarly, CloneEnv.AbSc, CloneEnv.SrcEarly, CloneEnv.SrcMid, OptProtoChainOwn, ProofLib.V4.Val.encodeLE]
      rw [hp1, hs1]; simp only [hsc, ptsToU64, ptsToU32]
      sep_rw [hsc_p]; simp only [hsc]; sep_perm

private theorem stage0c_root (E : CloneEnv) (oLoc oRem x0r u0 : BitVec 64) :
    (ptsToUninit E.sretPtr 344 ∗ E.AbUnused ∗
     ptsToU64 (E.ab 0 + 344#64) .full (BitVec.ofNat 64 E.sd.localIdentityPublic.length) ∗
     ptsToUninit (E.ab 0 + 60#64) 4 ∗ ptsToUninit (E.ab 0 + 64#64) 8 ∗
     ptsToUninit (E.ab 0 + 72#64) 8 ∗ ptsToUninit (E.ab 0 + 80#64) 8 ∗
     ptsToUninit (E.ab 0 + 88#64) 8 ∗ ptsToUninit (E.ab 0 + 96#64) 8 ∗ ptsToUninit (E.ab 0 + 108#64) 4 ∗
     ptsToUninit (E.ab 0 + 48#64) 8 ∗ ptsToUninit (E.ab 0 + 112#64) 16 ∗ ptsToUninit (E.ab 0 + 128#64) 16 ∗
     ptsToUninit (E.ab 0 + 144#64) 16 ∗ ptsToUninit (E.ab 0 + 160#64) 16 ∗ ptsToUninit (E.ab 0 + 176#64) 16 ∗
     ptsToUninit (E.ab 0 + 192#64) 16 ∗
     ptsToUninit (E.ab 0 + 8#64) 8 ∗ ptsToUninit (E.ab 0 + 16#64) 8 ∗ ptsToUninit (E.ab 0 + 24#64) 8 ∗
     ptsToUninit (E.ab 0 + 32#64) 4 ∗ ptsToUninit (E.ab 0 + 36#64) 4 ∗ ptsToUninit (E.ab 0 + 40#64) 8 ∗
     ClonedVecParts E.m.Block oLoc E.sd.localIdentityPublic ∗ ClonedVecParts E.m.Block oRem E.sd.remoteIdentityPublic ∗
     E.SrcEarly ∗ E.SrcMid ∗ E.SrcLate ∗ E.m.Heap E.pa2 E.sa2) ⊢
    E.wpBlk (if E.sd.rootKey.length = 0 then 9 else 5)
      (if E.sd.rootKey.length = 0
       then [.int .w64 x0r, .int .w64 E.sretPtr, .int .w64 (BitVec.zeroExtend 64 E.sd.sessionVersion),
             .int .w64 E.srcPtr, .int .w64 (E.ab 0 + 352#64), .int .w64 oLoc,
             .int .w64 (BitVec.ofNat 64 E.sd.remoteIdentityPublic.length),
             .int .w64 (BitVec.ofNat 64 E.sd.rootKey.length), .int .w64 u0, .int .w64 oRem]
       else [.int .w64 E.sretPtr, .int .w64 (BitVec.zeroExtend 64 E.sd.sessionVersion),
             .int .w64 E.srcPtr, .int .w64 (E.ab 0 + 352#64), .int .w64 oLoc,
             .int .w64 (BitVec.ofNat 64 E.sd.remoteIdentityPublic.length),
             .int .w64 (BitVec.ofNat 64 E.sd.rootKey.length), .int .w64 oRem]) := by
  have hlt63 := max_malloc_req_lt_pow63
  by_cases hrt0 : E.sd.rootKey.length = 0
  · simp only [hrt0, ↓reduceIte]
    have hrtnil : E.sd.rootKey = [] := List.eq_nil_of_length_eq_zero hrt0
    have hce : emp ⊢ ClonedVecParts E.m.Block 1#64 E.sd.rootKey := hrtnil ▸ clonedVecParts_empty E.m.Block
    have hp3 : E.pa2 = E.physAvail - vecU8ClonePhysCost E.sd.localIdentityPublic - vecU8ClonePhysCost E.sd.remoteIdentityPublic - vecU8ClonePhysCost E.sd.rootKey := by
      simp [CloneEnv.pa2, CloneEnv.pa1, vecU8ClonePhysCost, hrt0]
    have hs3 : E.sa2 = E.slotsAvail - vecU8CloneSlotsCost E.sd.localIdentityPublic - vecU8CloneSlotsCost E.sd.remoteIdentityPublic - vecU8CloneSlotsCost E.sd.rootKey := by
      simp [CloneEnv.sa2, CloneEnv.sa1, vecU8CloneSlotsCost, hrt0]
    prog_enter; prog_pure; prog_pure; prog_store
    dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
    have hk := stage1_sc E oLoc oRem 1#64 x0r u0
    simp only [hrt0] at hk
    refine Entails.trans ?_ hk
    rw [hp3, hs3, ← emp_sepConj (E.m.Heap _ _)]
    dsimp only [ProofLib.V4.Val.encodeLE]; simp only [ptsToU64]
    sep_rw [hce, E.henter]; sep_perm
  · simp only [hrt0, ↓reduceIte]
    have hcRt_ne : E.cRt ≠ 0 := by have := E.hleRt; omega
    dsimp only [CloneEnv.SrcEarly]; simp only [hcRt_ne, ↓reduceIte]
    prog_enter; prog_steps_block
    prog_ext_call! E.hCallNoAlloc => _
    prog_steps_block
    prog_ext_call! (E.hCallAllocStd E.pa2 E.sa2) => oRoot
    · exact alloc_u8_pure mallocPhysCost mallocSlotsCost (by omega) E.hrootMax
        (by have h1 := E.hpa0; have h2 := E.hpre_le_p; have hc : vecU8ClonePhysCost E.sd.rootKey = mallocPhysCost E.sd.rootKey.length := by simp [vecU8ClonePhysCost, hrt0]
            rw [hc] at h2; dsimp only [CloneEnv.pa2, CloneEnv.pa1]; omega)
        (by have h1 := E.hsa0; have h2 := E.hpre_le_s; have hc : vecU8CloneSlotsCost E.sd.rootKey = mallocSlotsCost E.sd.rootKey.length := by simp [vecU8CloneSlotsCost, hrt0]
            rw [hc] at h2; dsimp only [CloneEnv.sa2, CloneEnv.sa1]; omega)
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨horNe, _, _, horBnd⟩ => ?_
    prog_steps_block; prog_branch
    prog_enter; prog_steps_block
    prog_ext_call! (E.hCallMemcpy E.sd.rootKey) => r0
    · rw [ofNat64_toNat (by have := E.hrootMax; omega)] at horBnd ⊢; exact ⟨rfl, horBnd, by have := E.hleRt; have := E.hbndRt; omega⟩
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
    rw [ofNat64_toNat (by have := E.hrootMax; omega)] at horBnd ⊢
    dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
    have hcp := clonedVecParts_nonempty (block := E.m.Block) (outBuf := oRoot) hrt0 (by have := E.hrootMax; omega) horNe horBnd
    have hp3 : E.pa2 - mallocPhysCost E.sd.rootKey.length = E.physAvail - vecU8ClonePhysCost E.sd.localIdentityPublic - vecU8ClonePhysCost E.sd.remoteIdentityPublic - vecU8ClonePhysCost E.sd.rootKey := by
      simp [CloneEnv.pa2, CloneEnv.pa1, vecU8ClonePhysCost, hrt0]
    have hs3 : E.sa2 - mallocSlotsCost E.sd.rootKey.length = E.slotsAvail - vecU8CloneSlotsCost E.sd.localIdentityPublic - vecU8CloneSlotsCost E.sd.remoteIdentityPublic - vecU8CloneSlotsCost E.sd.rootKey := by
      simp [CloneEnv.sa2, CloneEnv.sa1, vecU8CloneSlotsCost, hrt0]
    have hk := stage1_sc E oLoc oRem oRoot r0 E.bRt
    refine Entails.trans ?_ hk
    rw [hp3, hs3]; dsimp only [CloneEnv.SrcEarly, ProofLib.V4.Val.encodeLE]
    simp only [hcRt_ne, ↓reduceIte, ptsToU64]
    sep_rw [hcp, E.henter]; sep_perm

private theorem stage0b_rem (E : CloneEnv) (oLoc x0m u0 u1 : BitVec 64) :
    (ptsToUninit E.sretPtr 344 ∗ E.AbUnused ∗
     ptsToUninit (E.ab 0 + 344#64) 8 ∗
     ptsToUninit (E.ab 0 + 60#64) 4 ∗ ptsToUninit (E.ab 0 + 64#64) 8 ∗
     ptsToUninit (E.ab 0 + 72#64) 8 ∗ ptsToUninit (E.ab 0 + 80#64) 8 ∗
     ptsToUninit (E.ab 0 + 88#64) 8 ∗ ptsToUninit (E.ab 0 + 96#64) 8 ∗ ptsToUninit (E.ab 0 + 108#64) 4 ∗
     ptsToUninit (E.ab 0 + 48#64) 8 ∗ ptsToUninit (E.ab 0 + 112#64) 16 ∗ ptsToUninit (E.ab 0 + 128#64) 16 ∗
     ptsToUninit (E.ab 0 + 144#64) 16 ∗ ptsToUninit (E.ab 0 + 160#64) 16 ∗ ptsToUninit (E.ab 0 + 176#64) 16 ∗
     ptsToUninit (E.ab 0 + 192#64) 16 ∗
     ptsToUninit (E.ab 0 + 8#64) 8 ∗ ptsToUninit (E.ab 0 + 16#64) 8 ∗ ptsToUninit (E.ab 0 + 24#64) 8 ∗
     ptsToUninit (E.ab 0 + 32#64) 4 ∗ ptsToUninit (E.ab 0 + 36#64) 4 ∗ ptsToUninit (E.ab 0 + 40#64) 8 ∗
     ClonedVecParts E.m.Block oLoc E.sd.localIdentityPublic ∗
     E.SrcEarly ∗ E.SrcMid ∗ E.SrcLate ∗ E.m.Heap E.pa1 E.sa1) ⊢
    E.wpBlk (if E.sd.remoteIdentityPublic.length = 0 then 8 else 3)
      (if E.sd.remoteIdentityPublic.length = 0
       then [.int .w64 x0m, .int .w64 E.sretPtr, .int .w64 (BitVec.ofNat 64 E.sd.localIdentityPublic.length),
             .int .w64 (BitVec.zeroExtend 64 E.sd.sessionVersion), .int .w64 E.srcPtr, .int .w64 (E.ab 0 + 352#64),
             .int .w64 oLoc, .int .w64 (BitVec.ofNat 64 E.sd.remoteIdentityPublic.length), .int .w64 u0]
       else [.int .w64 E.sretPtr, .int .w64 (BitVec.ofNat 64 E.sd.localIdentityPublic.length),
             .int .w64 (BitVec.zeroExtend 64 E.sd.sessionVersion), .int .w64 E.srcPtr, .int .w64 (E.ab 0 + 352#64),
             .int .w64 oLoc, .int .w64 (BitVec.ofNat 64 E.sd.remoteIdentityPublic.length), .int .w64 u0, .int .w64 u1]) := by
  have hlt63 := max_malloc_req_lt_pow63
  by_cases hrem0 : E.sd.remoteIdentityPublic.length = 0
  · simp only [hrem0, ↓reduceIte]
    have hremnil : E.sd.remoteIdentityPublic = [] := List.eq_nil_of_length_eq_zero hrem0
    have hce : emp ⊢ ClonedVecParts E.m.Block 1#64 E.sd.remoteIdentityPublic := hremnil ▸ clonedVecParts_empty E.m.Block
    have hp2 : E.pa2 = E.pa1 := by simp [CloneEnv.pa2, vecU8ClonePhysCost, hrem0]
    have hs2 : E.sa2 = E.sa1 := by simp [CloneEnv.sa2, vecU8CloneSlotsCost, hrem0]
    dsimp only [CloneEnv.SrcEarly]
    prog_enter; prog_steps_block
    by_cases hrt0 : E.sd.rootKey.length = 0
    · simp only [hrt0]; prog_branch
      have hk := stage0c_root E oLoc 1#64 x0m u0
      simp only [hrt0, hrem0, ↓reduceIte] at hk ⊢
      refine Entails.trans ?_ hk
      rw [hp2, hs2, ← emp_sepConj (E.m.Heap E.pa1 E.sa1)]; dsimp only [CloneEnv.SrcEarly, ProofLib.V4.Val.encodeLE]
      simp only [hrt0, hrem0, ptsToU64]; sep_rw [hce]; sep_perm
    · have hrt0_bv : BitVec.ofNat 64 E.sd.rootKey.length ≠ 0#64 := ofNat64_ne_zero (by have := E.hrootMax; omega) hrt0
      prog_branch
      have hk := stage0c_root E oLoc 1#64 x0m u0
      simp only [hrt0, hrem0, ↓reduceIte] at hk ⊢
      refine Entails.trans ?_ hk
      rw [hp2, hs2, ← emp_sepConj (E.m.Heap E.pa1 E.sa1)]; dsimp only [CloneEnv.SrcEarly, ProofLib.V4.Val.encodeLE]
      simp only [hrem0, ptsToU64]; sep_rw [hce]; sep_perm
  · simp only [hrem0, ↓reduceIte]
    have hcR_ne : E.cR ≠ 0 := by have := E.hleR; omega
    dsimp only [CloneEnv.SrcEarly]; simp only [hcR_ne, ↓reduceIte]
    prog_enter; prog_steps_block
    prog_ext_call! E.hCallNoAlloc => _
    prog_steps_block
    prog_ext_call! (E.hCallAllocStd E.pa1 E.sa1) => oRem
    · exact alloc_u8_pure mallocPhysCost mallocSlotsCost (by omega) E.hremMax
        (by have h1 := E.hpa0; have h2 := E.hpre_le_p; have hc : vecU8ClonePhysCost E.sd.remoteIdentityPublic = mallocPhysCost E.sd.remoteIdentityPublic.length := by simp [vecU8ClonePhysCost, hrem0]
            rw [hc] at h2; dsimp only [CloneEnv.pa1]; omega)
        (by have h1 := E.hsa0; have h2 := E.hpre_le_s; have hc : vecU8CloneSlotsCost E.sd.remoteIdentityPublic = mallocSlotsCost E.sd.remoteIdentityPublic.length := by simp [vecU8CloneSlotsCost, hrem0]
            rw [hc] at h2; dsimp only [CloneEnv.sa1]; omega)
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨horemNe, _, _, horemBnd⟩ => ?_
    prog_steps_block; prog_branch
    prog_enter; prog_steps_block
    prog_ext_call! (E.hCallMemcpy E.sd.remoteIdentityPublic) => r0
    · rw [ofNat64_toNat (by have := E.hremMax; omega)] at horemBnd ⊢; exact ⟨rfl, horemBnd, by have := E.hleR; have := E.hbndR; omega⟩
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
    rw [ofNat64_toNat (by have := E.hremMax; omega)] at horemBnd ⊢
    prog_steps_block
    have hcp := clonedVecParts_nonempty (block := E.m.Block) (outBuf := oRem) hrem0 (by have := E.hremMax; omega) horemNe horemBnd
    have hp2 : E.pa2 = E.pa1 - mallocPhysCost E.sd.remoteIdentityPublic.length := by simp [CloneEnv.pa2, vecU8ClonePhysCost, hrem0]
    have hs2 : E.sa2 = E.sa1 - mallocSlotsCost E.sd.remoteIdentityPublic.length := by simp [CloneEnv.sa2, vecU8CloneSlotsCost, hrem0]
    by_cases hrt0 : E.sd.rootKey.length = 0
    · simp only [hrt0]; prog_branch
      have hk := stage0c_root E oLoc oRem r0 E.bR
      simp only [hrt0, ↓reduceIte] at hk ⊢
      refine Entails.trans ?_ hk
      rw [hp2, hs2]; dsimp only [CloneEnv.SrcEarly, ProofLib.V4.Val.encodeLE]
      simp only [hcR_ne, hrt0, ↓reduceIte, ptsToU64]; sep_rw [hcp]; sep_perm
    · have hrt0_bv : BitVec.ofNat 64 E.sd.rootKey.length ≠ 0#64 := ofNat64_ne_zero (by have := E.hrootMax; omega) hrt0
      prog_branch
      have hk := stage0c_root E oLoc oRem r0 E.bR
      simp only [hrt0, ↓reduceIte] at hk ⊢
      refine Entails.trans ?_ hk
      rw [hp2, hs2]; dsimp only [CloneEnv.SrcEarly, ProofLib.V4.Val.encodeLE]
      simp only [hcR_ne, ↓reduceIte, ptsToU64]; sep_rw [hcp]; sep_perm

private theorem stage0a_entry (E : CloneEnv) :
    (ptsToUninit E.sretPtr 344 ∗ E.AbUnused ∗
     ptsToUninit (E.ab 0 + 344#64) 8 ∗
     ptsToUninit (E.ab 0 + 60#64) 4 ∗ ptsToUninit (E.ab 0 + 64#64) 8 ∗
     ptsToUninit (E.ab 0 + 72#64) 8 ∗ ptsToUninit (E.ab 0 + 80#64) 8 ∗
     ptsToUninit (E.ab 0 + 88#64) 8 ∗ ptsToUninit (E.ab 0 + 96#64) 8 ∗ ptsToUninit (E.ab 0 + 108#64) 4 ∗
     ptsToUninit (E.ab 0 + 48#64) 8 ∗ ptsToUninit (E.ab 0 + 112#64) 16 ∗ ptsToUninit (E.ab 0 + 128#64) 16 ∗
     ptsToUninit (E.ab 0 + 144#64) 16 ∗ ptsToUninit (E.ab 0 + 160#64) 16 ∗ ptsToUninit (E.ab 0 + 176#64) 16 ∗
     ptsToUninit (E.ab 0 + 192#64) 16 ∗
     ptsToUninit (E.ab 0 + 8#64) 8 ∗ ptsToUninit (E.ab 0 + 16#64) 8 ∗ ptsToUninit (E.ab 0 + 24#64) 8 ∗
     ptsToUninit (E.ab 0 + 32#64) 4 ∗ ptsToUninit (E.ab 0 + 36#64) 4 ∗ ptsToUninit (E.ab 0 + 40#64) 8 ∗
     E.SrcEarly ∗ E.SrcMid ∗ E.SrcLate ∗ E.m.Heap E.physAvail E.slotsAvail) ⊢
    E.wpBlk 0 [.int .w64 E.sretPtr, .int .w64 E.srcPtr] := by
  have hlt63 := max_malloc_req_lt_pow63
  dsimp only [CloneEnv.SrcEarly]
  prog_enter; prog_steps_block
  by_cases hloc0 : E.sd.localIdentityPublic.length = 0
  · simp only [hloc0]; prog_branch
    have hlocnil : E.sd.localIdentityPublic = [] := List.eq_nil_of_length_eq_zero hloc0
    have hce : emp ⊢ ClonedVecParts E.m.Block 1#64 E.sd.localIdentityPublic := hlocnil ▸ clonedVecParts_empty E.m.Block
    have hp1 : E.pa1 = E.physAvail := by simp [CloneEnv.pa1, vecU8ClonePhysCost, hloc0]
    have hs1 : E.sa1 = E.slotsAvail := by simp [CloneEnv.sa1, vecU8CloneSlotsCost, hloc0]
    prog_enter; prog_steps_block
    rename_i v1 hv1 v2 hv2 v3 hv3
    obtain ⟨x1, rfl⟩ := val_ty_w64 hv1; obtain ⟨x2, rfl⟩ := val_ty_w64 hv2; obtain ⟨x3, rfl⟩ := val_ty_w64 hv3
    by_cases hrem0 : E.sd.remoteIdentityPublic.length = 0
    · simp only [hrem0]; prog_branch
      have hk := stage0b_rem E 1#64 E.sretPtr x1 x2
      simp only [hrem0, hloc0, ↓reduceIte] at hk ⊢
      refine Entails.trans ?_ hk
      rw [hp1, hs1, ← emp_sepConj (E.m.Heap E.physAvail E.slotsAvail)]
      dsimp only [CloneEnv.SrcEarly]; simp only [hrem0, hloc0]; sep_rw [hce]; sep_perm
    · have hrem0_bv : BitVec.ofNat 64 E.sd.remoteIdentityPublic.length ≠ 0#64 := ofNat64_ne_zero (by have := E.hremMax; omega) hrem0
      prog_branch
      have hk := stage0b_rem E 1#64 E.sretPtr x2 x3
      simp only [hrem0, hloc0, ↓reduceIte] at hk ⊢
      refine Entails.trans ?_ hk
      rw [hp1, hs1, ← emp_sepConj (E.m.Heap E.physAvail E.slotsAvail)]
      dsimp only [CloneEnv.SrcEarly]; simp only [hloc0]; sep_rw [hce]; sep_perm
  · have hloc0_bv : BitVec.ofNat 64 E.sd.localIdentityPublic.length ≠ 0#64 := ofNat64_ne_zero (by have := E.hlocMax; omega) hloc0
    prog_branch
    have hcL_ne : E.cL ≠ 0 := by have := E.hleL; omega
    simp only [hcL_ne, ↓reduceIte]
    prog_enter; prog_steps_block
    prog_ext_call! E.hCallNoAlloc => _
    prog_steps_block
    prog_ext_call! (E.hCallAllocStd E.physAvail E.slotsAvail) => oLoc
    · exact alloc_u8_pure mallocPhysCost mallocSlotsCost (by omega) E.hlocMax
        (by have h1 := E.hpa0; have h2 := E.hpre_le_p; have hc : vecU8ClonePhysCost E.sd.localIdentityPublic = mallocPhysCost E.sd.localIdentityPublic.length := by simp [vecU8ClonePhysCost, hloc0]
            rw [hc] at h2; omega)
        (by have h1 := E.hsa0; have h2 := E.hpre_le_s; have hc : vecU8CloneSlotsCost E.sd.localIdentityPublic = mallocSlotsCost E.sd.localIdentityPublic.length := by simp [vecU8CloneSlotsCost, hloc0]
            rw [hc] at h2; omega)
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨holocNe, _, _, holocBnd⟩ => ?_
    prog_steps_block; prog_branch
    prog_enter; prog_steps_block
    rename_i v1 hv1 v2 hv2
    obtain ⟨x1, rfl⟩ := val_ty_w64 hv1; obtain ⟨x2, rfl⟩ := val_ty_w64 hv2
    prog_ext_call! (E.hCallMemcpy E.sd.localIdentityPublic) => r0
    · rw [ofNat64_toNat (by have := E.hlocMax; omega)] at holocBnd ⊢; exact ⟨rfl, holocBnd, by have := E.hleL; have := E.hbndL; omega⟩
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
    rw [ofNat64_toNat (by have := E.hlocMax; omega)] at holocBnd ⊢
    prog_steps_block
    have hcp := clonedVecParts_nonempty (block := E.m.Block) (outBuf := oLoc) hloc0 (by have := E.hlocMax; omega) holocNe holocBnd
    have hp1 : E.pa1 = E.physAvail - mallocPhysCost E.sd.localIdentityPublic.length := by simp [CloneEnv.pa1, vecU8ClonePhysCost, hloc0]
    have hs1 : E.sa1 = E.slotsAvail - mallocSlotsCost E.sd.localIdentityPublic.length := by simp [CloneEnv.sa1, vecU8CloneSlotsCost, hloc0]
    by_cases hrem0 : E.sd.remoteIdentityPublic.length = 0
    · simp only [hrem0]; prog_branch
      have hk := stage0b_rem E oLoc r0 E.bL x2
      simp only [hrem0, ↓reduceIte] at hk ⊢
      refine Entails.trans ?_ hk
      rw [hp1, hs1]; dsimp only [CloneEnv.SrcEarly]; simp only [hcL_ne, hrem0, ↓reduceIte]; sep_rw [hcp]; sep_perm
    · have hrem0_bv : BitVec.ofNat 64 E.sd.remoteIdentityPublic.length ≠ 0#64 := ofNat64_ne_zero (by have := E.hremMax; omega) hrem0
      prog_branch
      have hk := stage0b_rem E oLoc r0 x1 x2
      simp only [hrem0, ↓reduceIte] at hk ⊢
      refine Entails.trans ?_ hk
      rw [hp1, hs1]; dsimp only [CloneEnv.SrcEarly]; simp only [hcL_ne, ↓reduceIte]; sep_rw [hcp]; sep_perm

/-! ## 4. Main ProofLib V5 Proof (`session_structure_clone_gen_ok`) & Top-Level Contracts -/

theorem session_structure_clone_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {chainStack : Nat}
    (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (physAvail slotsAvail : Nat)
    (ssPhys ssSlots : ProtoSessionData → Nat)
    (chainHeap : Nat → Nat → SepProp) (rcBufPhys rcBufSlots : Nat → Nat) (chPhys chSlots : ProtoChainData → Nat)
    (chPhys0 chSlots0 pa5 sa5 : Nat)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionSerializeCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrcAlloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (unifiedRdlAllocSpec chainHeap m.Block MAX_MALLOC_REQ rcBufPhys rcBufSlots pa sa m.mallocStackNeed))
    (hchain : ∀ (sretPtr srcPtr : BitVec 64) (ch : ProtoChainData) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) ctx
        (protoChainCloneCostSpec chainHeap m.Block srcBlock chPhys chSlots sretPtr srcPtr dq ch pa sa m.mallocStackNeed chainStack))
    (hpre_le_p : vecU8ClonePhysCost sd.localIdentityPublic + vecU8ClonePhysCost sd.remoteIdentityPublic + vecU8ClonePhysCost sd.rootKey ≤ ssPhys sd)
    (hpre_le_s : vecU8CloneSlotsCost sd.localIdentityPublic + vecU8CloneSlotsCost sd.remoteIdentityPublic + vecU8CloneSlotsCost sd.rootKey ≤ ssSlots sd)
    (hch_le_p : ssPhys sd ≤ physAvail → optChainCost chPhys sd.senderChain + vecChainCost rcBufPhys chPhys sd.receiverChains ≤ chPhys0)
    (hch_le_s : ssSlots sd ≤ slotsAvail → optChainCost chSlots sd.senderChain + vecChainCost rcBufSlots chSlots sd.receiverChains ≤ chSlots0)
    (hpa5_le : ssPhys sd ≤ physAvail → optPendingPreKeyClonePhysCost sd.pendingPreKey + optPendingKyberClonePhysCost sd.pendingKyberPreKey + vecU8ClonePhysCost sd.aliceBaseKey + vecU8ClonePhysCost sd.pqRatchetState ≤ pa5)
    (hsa5_le : ssSlots sd ≤ slotsAvail → optPendingPreKeyCloneSlotsCost sd.pendingPreKey + optPendingKyberCloneSlotsCost sd.pendingKyberPreKey + vecU8CloneSlotsCost sd.aliceBaseKey + vecU8CloneSlotsCost sd.pqRatchetState ≤ sa5)
    (hpa5_cost : ssPhys sd ≤ physAvail → pa5 - optPendingPreKeyClonePhysCost sd.pendingPreKey - optPendingKyberClonePhysCost sd.pendingKyberPreKey - vecU8ClonePhysCost sd.aliceBaseKey - vecU8ClonePhysCost sd.pqRatchetState = physAvail - ssPhys sd)
    (hsa5_cost : ssSlots sd ≤ slotsAvail → sa5 - optPendingPreKeyCloneSlotsCost sd.pendingPreKey - optPendingKyberCloneSlotsCost sd.pendingKyberPreKey - vecU8CloneSlotsCost sd.aliceBaseKey - vecU8CloneSlotsCost sd.pqRatchetState = slotsAvail - ssSlots sd)
    (henter : ssPhys sd ≤ physAvail → ssSlots sd ≤ slotsAvail →
      m.Heap (physAvail - vecU8ClonePhysCost sd.localIdentityPublic - vecU8ClonePhysCost sd.remoteIdentityPublic - vecU8ClonePhysCost sd.rootKey)
             (slotsAvail - vecU8CloneSlotsCost sd.localIdentityPublic - vecU8CloneSlotsCost sd.remoteIdentityPublic - vecU8CloneSlotsCost sd.rootKey) ⊢
        chainHeap chPhys0 chSlots0)
    (hexit : ssPhys sd ≤ physAvail → ssSlots sd ≤ slotsAvail →
      chainHeap (chPhys0 - optChainCost chPhys sd.senderChain - vecChainCost rcBufPhys chPhys sd.receiverChains)
                (chSlots0 - optChainCost chSlots sd.senderChain - vecChainCost rcBufSlots chSlots sd.receiverChains) ⊢
        m.Heap pa5 sa5)
    (hcs_ge : 208 ≤ chainStack := by decide) :
    AbiCallOk onExit (pl.atomAddr sessionStructureCloneAtom.id) ctx (sessionStructureCloneCostSpec m.Heap m.Block srcBlock ssPhys ssSlots sretPtr srcPtr dq sd physAvail slotsAvail m.mallocStackNeed chainStack) := by
  let _ := hcs_ge
  have hLinked := cloneProg_linked m srcBlock dq chainHeap rcBufPhys rcBufSlots chPhys chSlots hpl hctx hrt hm hrcAlloc hchain
  refine abiCallOk_of_wpProgCall_gpr (sym := 5) (ccId := 0) (nArgs := 2) (nRets := 1) (tp := 0#64)
    (abiSpec := sessionStructureCloneCostSpec m.Heap m.Block srcBlock ssPhys ssSlots sretPtr srcPtr dq sd physAvail slotsAvail m.mallocStackNeed chainStack)
    hLinked ccTable_lookup_0
    (by change 448 + (chainStack + m.mallocStackNeed) ≤ (448 + chainStack) + m.mallocStackNeed; omega)
    (fun xs => match xs with
      | [x0, x1] =>
        ⌜x0 = sretPtr ∧ x1 = srcPtr ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧ SessionStructureCloneBounded sd ∧
          ssPhys sd ≤ physAvail ∧ ssSlots sd ≤ slotsAvail⌝ ∗
        ptsToUninit sretPtr 344 ∗ SessionStructureOwn srcBlock srcPtr dq sd ∗ m.Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ _ =>
      SessionStructureOwn m.Block sretPtr .full sd ∗ SessionStructureOwn srcBlock srcPtr dq sd ∗
      m.Heap (physAvail - ssPhys sd) (slotsAvail - ssSlots sd))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hLen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hLen
  prog_inline
  intro ab habLayout
  have hab1_eq : ab 1 = ab 0 + 344#64 := frameChunks_ab1_eq habLayout
  have hAlloc : midAllocaRes AtomSep.IPM.instIpmLogicAtomSep protoSessionStructClone_l2.allocas ab =
      (⌜(ab 0).toNat + 336 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 336 ∗ ⌜(ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 1) 8 ∗ emp) := by
    have ha : protoSessionStructClone_l2.allocas = [{ size := 336, align := 16 }, { size := 8, align := 8 }] := by decide +kernel
    rw [ha]; rfl
  conv_lhs => rw [hAlloc]
  dsimp only
  refine Entails.trans (AtomSep.sepConj_mono (AtomSep.sepConj_elim_right ctx _) Entails.rfl) ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜x0 = sretPtr ∧ x1 = srcPtr ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧ SessionStructureCloneBounded sd ∧ ssPhys sd ≤ physAvail ∧ ssSlots sd ≤ slotsAvail⌝ ∗ _)
    (pure_sepConj_elim_left fun ⟨hx0, hx1, hsret344, hbnd, hpa0, hsa0⟩ => ?_)
  subst x0 x1
  obtain ⟨hlocMax, hremMax, hrootMax, hscBnd, hchs104Max, hchsAll, hppkMax, hpkbMax, haliceMax, hpqMax⟩ := hbnd
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 336 ≤ 2 ^ 64⌝ ∗ _) (pure_sepConj_elim_left fun hab0_336 => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗ _) (pure_sepConj_elim_left fun hab1_8 => ?_)
  conv_lhs => dsimp only [SessionStructureOwn, RustVecU8Own, VecProtoChainOwn]; simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun cP => sepExists_elim fun bP => sepExists_elim fun cA => sepExists_elim fun bA =>
    sepExists_elim fun cChs => sepExists_elim fun bChs => sepExists_elim fun cRt => sepExists_elim fun bRt =>
    sepExists_elim fun cR => sepExists_elim fun bR => sepExists_elim fun cL => sepExists_elim fun bL => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜srcPtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ _) (pure_sepConj_elim_left fun hsrc344 => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ⌜srcPtr.toNat + 24 ≤ 2 ^ 64 ∧ sd.localIdentityPublic.length ≤ cL ∧ cL < 2 ^ 63 ∧ bL ≠ 0#64 ∧ bL.toNat + cL ≤ 2 ^ 64⌝ ∗ _) (pure_sepConj_elim_left fun ⟨hsL24, hleL, hcL63, hneL, hbndL⟩ => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(srcPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ sd.remoteIdentityPublic.length ≤ cR ∧ cR < 2 ^ 63 ∧ bR ≠ 0#64 ∧ bR.toNat + cR ≤ 2 ^ 64⌝ ∗ _) (pure_sepConj_elim_left fun ⟨hsR24, hleR, hcR63, hneR, hbndR⟩ => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(srcPtr + 48#64).toNat + 24 ≤ 2 ^ 64 ∧ sd.rootKey.length ≤ cRt ∧ cRt < 2 ^ 63 ∧ bRt ≠ 0#64 ∧ bRt.toNat + cRt ≤ 2 ^ 64⌝ ∗ _) (pure_sepConj_elim_left fun ⟨hsRt24, hleRt, hcRt63, hneRt, hbndRt⟩ => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(srcPtr + 72#64).toNat + 24 ≤ 2 ^ 64 ∧ sd.receiverChains.length ≤ cChs ∧ cChs < 2 ^ 63 ∧ 104 * cChs < 2 ^ 63 ∧ bChs ≠ 0#64 ∧ bChs.toNat % 8 = 0 ∧ bChs.toNat + 104 * cChs ≤ 2 ^ 64⌝ ∗ _) (pure_sepConj_elim_left fun ⟨hsChs24, hleChs, hcChs63, h104Chs, hneChs, halChs, hbndChs⟩ => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(srcPtr + 96#64).toNat + 24 ≤ 2 ^ 64 ∧ sd.aliceBaseKey.length ≤ cA ∧ cA < 2 ^ 63 ∧ bA ≠ 0#64 ∧ bA.toNat + cA ≤ 2 ^ 64⌝ ∗ _) (pure_sepConj_elim_left fun ⟨hsA24, hleA, hcA63, hneA, hbndA⟩ => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(srcPtr + 120#64).toNat + 24 ≤ 2 ^ 64 ∧ sd.pqRatchetState.length ≤ cP ∧ cP < 2 ^ 63 ∧ bP ≠ 0#64 ∧ bP.toNat + cP ≤ 2 ^ 64⌝ ∗ _) (pure_sepConj_elim_left fun ⟨hsP24, hleP, hcP63, hneP, hbndP⟩ => ?_)
  let E : CloneEnv := {
    onExit, pl, ctx, chainStack, m, srcBlock, sretPtr, srcPtr, dq, sd, physAvail, slotsAvail, ssPhys, ssSlots,
    chainHeap, rcBufPhys, rcBufSlots, chPhys, chSlots, chPhys0, chSlots0, pa5, sa5, ab,
    cL, bL, cR, bR, cRt, bRt, cChs, bChs, cA, bA, cP, bP,
    hsret344, hsrc344, hab0_336, hab1_eq, hab1_8,
    hlocMax, hremMax, hrootMax, hscBnd, hchs104Max, hchsAll, hppkMax, hpkbMax, haliceMax, hpqMax,
    hpa0, hsa0, hpre_le_p, hpre_le_s,
    hch_le_p := hch_le_p hpa0, hch_le_s := hch_le_s hsa0,
    hpa5_le := hpa5_le hpa0, hsa5_le := hsa5_le hsa0,
    hpa5_cost := hpa5_cost hpa0, hsa5_cost := hsa5_cost hsa0,
    henter := henter hpa0 hsa0, hexit := hexit hpa0 hsa0,
    hsL24, hleL, hcL63, hneL, hbndL, hsR24, hleR, hcR63, hneR, hbndR,
    hsRt24, hleRt, hcRt63, hneRt, hbndRt, hsChs24, hleChs, hcChs63, h104Chs, hneChs, halChs, hbndChs,
    hsA24, hleA, hcA63, hneA, hbndA, hsP24, hleP, hcP63, hneP, hbndP }
  have hmain := stage0a_entry E
  dsimp only [ProofLib.V4.wpFnTerm, List.map]
  refine Entails.trans ?_ hmain
  rw [split_uninit_ab0_v5 (ab 0), hab1_eq]
  dsimp only [E, CloneEnv.AbUnused, CloneEnv.SrcEarly, CloneEnv.SrcMid, CloneEnv.SrcLate]
  rw [← reg_ptsTo_eq srcPtr dq sd.remoteRegistrationId sd.localRegistrationId]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem optChainCost_std_phys (opt : Option ProtoChainData) :
    optChainCost protoChainClonePhysCost opt = optChainClonePhysCost opt := by
  cases opt <;> rfl
private theorem optChainCost_std_slots (opt : Option ProtoChainData) :
    optChainCost protoChainCloneSlotsCost opt = optChainCloneSlotsCost opt := by
  cases opt <;> rfl
private theorem vecChainCost_std_phys (chs : List ProtoChainData) :
    vecChainCost mallocPhysCost protoChainClonePhysCost chs = vecChainClonePhysCost chs := by
  by_cases h0 : chs.length = 0 <;> simp [vecChainCost, vecChainClonePhysCost, chainSliceCost_std_phys, h0]
private theorem vecChainCost_std_slots (chs : List ProtoChainData) :
    vecChainCost mallocSlotsCost protoChainCloneSlotsCost chs = vecChainCloneSlotsCost chs := by
  by_cases h0 : chs.length = 0 <;> simp [vecChainCost, vecChainCloneSlotsCost, chainSliceCost_std_slots, h0]

theorem session_structure_clone_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionSerializeCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr sessionStructureCloneAtom.id) ctx (sessionStructureCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq sd physAvail slotsAvail m.mallocStackNeed) := by
  let pa3 := physAvail - vecU8ClonePhysCost sd.localIdentityPublic - vecU8ClonePhysCost sd.remoteIdentityPublic - vecU8ClonePhysCost sd.rootKey
  let sa3 := slotsAvail - vecU8CloneSlotsCost sd.localIdentityPublic - vecU8CloneSlotsCost sd.remoteIdentityPublic - vecU8CloneSlotsCost sd.rootKey
  let pa5 := pa3 - optChainClonePhysCost sd.senderChain - vecChainClonePhysCost sd.receiverChains
  let sa5 := sa3 - optChainCloneSlotsCost sd.senderChain - vecChainCloneSlotsCost sd.receiverChains
  exact session_structure_clone_gen_ok m srcBlock sretPtr srcPtr dq sd physAvail slotsAvail
    sessionStructureClonePhysCost sessionStructureCloneSlotsCost
    m.Heap mallocPhysCost mallocSlotsCost protoChainClonePhysCost protoChainCloneSlotsCost
    pa3 sa3 pa5 sa5 hpl (Entails.trans hctx protocolSessionSerializeCtx_to_core) hrt hm
    (fun pa sa => rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm)
    (fun sret src ch pa sa => proto_chain_clone_atom_ok m srcBlock sret src dq ch pa sa hpl hctx hrt hm)
    (by dsimp only [sessionStructureClonePhysCost]; omega)
    (by dsimp only [sessionStructureCloneSlotsCost]; omega)
    (fun h => by rw [optChainCost_std_phys, vecChainCost_std_phys]; dsimp only [pa3, sessionStructureClonePhysCost] at h ⊢; omega)
    (fun h => by rw [optChainCost_std_slots, vecChainCost_std_slots]; dsimp only [sa3, sessionStructureCloneSlotsCost] at h ⊢; omega)
    (fun h => by dsimp only [pa5, pa3, sessionStructureClonePhysCost] at h ⊢; omega)
    (fun h => by dsimp only [sa5, sa3, sessionStructureCloneSlotsCost] at h ⊢; omega)
    (fun h => by dsimp only [pa5, pa3, sessionStructureClonePhysCost] at h ⊢; omega)
    (fun h => by dsimp only [sa5, sa3, sessionStructureCloneSlotsCost] at h ⊢; omega)
    (fun _ _ => Entails.rfl)
    (fun _ _ => by rw [optChainCost_std_phys, vecChainCost_std_phys, optChainCost_std_slots, vecChainCost_std_slots]; exact Entails.rfl)

theorem session_structure_clone_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String}
    (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (physAvail slotsAvail : Nat) (hsym : pl.symAddr sym = pl.atomAddr sessionStructureCloneAtom.id)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionSerializeCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr sym) ctx (sessionStructureCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq sd physAvail slotsAvail m.mallocStackNeed) := by
  rw [hsym]; exact session_structure_clone_atom_ok m srcBlock sretPtr srcPtr dq sd physAvail slotsAvail hpl hctx hrt hm

end LibsignalBinary.Proofs.Protocol.SessionClone
