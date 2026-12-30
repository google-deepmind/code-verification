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
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import GeneratedLean.VDec.ProtoV5ChainCloneDecomp
import ProofLib.Arm64.V5
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Common.FastSep

/-! # `<session_structure::Chain as Clone>::clone` (`Protocol.SessionClone1`) — ProofLib V5 `0-sorry` `AbiCallOk` contracts and `.FrameX16` / `.FrameX30` -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionClone1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add ptsToUninit_zero
  sepExists_intro emp_sepConj sepConj_mono_left sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustAllocSym rustNoAllocShimSym rustNoAllocShimSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (unifiedRdlAllocSpec unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30 AllocIface)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolSessionSerializeCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn
  VecProtoMessageKeyOwn ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp ofNat64_toNat ofNat64_eq_zero_iff ofNat64_add_one_ne_zero
  vecU8ClonePhysCost vecU8CloneSlotsCost mkClonePhysCost mkCloneSlotsCost
  mkSliceClonePhysCost mkSliceCloneSlotsCost vecMkClonePhysCost vecMkCloneSlotsCost
  optChainKeyClonePhysCost optChainKeyCloneSlotsCost protoChainClonePhysCost protoChainCloneSlotsCost
  ProtoMessageKeyCloneBounded ProtoChainCloneBounded ClonedVecParts max_malloc_req_lt_pow63
  clonedVecParts_empty clonedVecParts_nonempty pack_clonedVecParts pack_rustVecU8Src
  memcpy_u8_pure memcpy_in_rt ClonedOptCkParts pack_clonedOptCkParts
  ClonedVecMkParts pack_clonedVecMkParts ze64_trunc32
)
open LibsignalBinary.Generated.Protocol (
  rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom
)
open GeneratedLean.VDec.ProtoV5ChainCloneDecomp (
  protoChainClone_cc protoChainClone_ccTable protoChainClone_hints protoChainClone_l2 protoChainClone_lowerSoundWith
)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open scoped LibsignalBinary.Proofs.Common.FastSep

attribute [local simp] unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30

abbrev protoChainCloneAtom :=
  rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom
@[expose] def protoChainCloneSym : String :=
  "_RNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5clone"

@[expose] def vecU8Cost (f : Nat → Nat) (bs : List (BitVec 8)) : Nat := if bs.length = 0 then 0 else f bs.length
@[expose] def mkCost (f : Nat → Nat) (mk : ProtoMessageKeyData) : Nat :=
  vecU8Cost f mk.cipherKey + vecU8Cost f mk.macKey + vecU8Cost f mk.iv + vecU8Cost f mk.seed
@[expose] def mkSliceCost (f : Nat → Nat) : List ProtoMessageKeyData → Nat
  | [] => 0 | mk :: mks => mkCost f mk + mkSliceCost f mks
@[expose] def vecMkCost (outerF innerF : Nat → Nat) (mks : List ProtoMessageKeyData) : Nat :=
  if mks.length = 0 then 0 else outerF (104 * mks.length) + mkSliceCost innerF mks
@[expose] def optCkCost (f : Nat → Nat) : Option ProtoChainKeyData → Nat
  | none => 0 | some ck => vecU8Cost f ck.key
@[expose] def chainCost (outerF innerF : Nat → Nat) (ch : ProtoChainData) : Nat :=
  vecU8Cost outerF ch.senderRatchetKey + vecU8Cost outerF ch.senderRatchetKeyPrivate +
    optCkCost outerF ch.chainKey + vecMkCost outerF innerF ch.messageKeys

@[expose] def protoChainCloneCostSpec (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (chPhys chSlots : ProtoChainData → Nat) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (physAvail slotsAvail allocStackNeed : Nat) (chainStack : Nat := 208) : AbiSpec :=
  { stackNeed := chainStack + allocStackNeed
    pre := fun rb => ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧ ProtoChainCloneBounded ch ∧ chPhys ch ≤ physAvail ∧ chSlots ch ≤ slotsAvail⌝ ∗ ptsToUninit sretPtr 104 ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap physAvail slotsAvail
    post := fun _ _ => ProtoChainOwn dstBlock sretPtr .full ch ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap (physAvail - chPhys ch) (slotsAvail - chSlots ch) }
#derive_abi_frames protoChainCloneCostSpec

@[expose] def protoChainCloneSpec (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec :=
  { stackNeed := 208 + allocStackNeed
    pre := fun rb => ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧ ProtoChainCloneBounded ch ∧ protoChainClonePhysCost ch ≤ physAvail ∧ protoChainCloneSlotsCost ch ≤ slotsAvail⌝ ∗ ptsToUninit sretPtr 104 ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap physAvail slotsAvail
    post := fun _ _ => ProtoChainOwn dstBlock sretPtr .full ch ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap (physAvail - protoChainClonePhysCost ch) (slotsAvail - protoChainCloneSlotsCost ch) }
#derive_abi_frames protoChainCloneSpec

private theorem mkSliceCost_std_phys : ∀ mks, mkSliceCost mallocPhysCost mks = mkSliceClonePhysCost mks
  | [] => rfl | _ :: mks => congrArg (_ + ·) (mkSliceCost_std_phys mks)
private theorem mkSliceCost_std_slots : ∀ mks, mkSliceCost mallocSlotsCost mks = mkSliceCloneSlotsCost mks
  | [] => rfl | _ :: mks => congrArg (_ + ·) (mkSliceCost_std_slots mks)
private theorem chainCost_std_phys (ch : ProtoChainData) : chainCost mallocPhysCost mallocPhysCost ch = protoChainClonePhysCost ch := by
  dsimp only [chainCost, protoChainClonePhysCost, vecMkCost, vecMkClonePhysCost, optCkCost, optChainKeyClonePhysCost]
  cases ch.chainKey <;> simp [vecU8Cost, vecU8ClonePhysCost, mkSliceCost_std_phys]
private theorem chainCost_std_slots (ch : ProtoChainData) : chainCost mallocSlotsCost mallocSlotsCost ch = protoChainCloneSlotsCost ch := by
  dsimp only [chainCost, protoChainCloneSlotsCost, vecMkCost, vecMkCloneSlotsCost, optCkCost, optChainKeyCloneSlotsCost]
  cases ch.chainKey <;> simp [vecU8Cost, vecU8CloneSlotsCost, mkSliceCost_std_slots]

private def cloneSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rustNoAllocShimSym | 1 => pl.symAddr rustAllocSym | 2 => pl.symAddr "memcpy"
  | 3 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" | 4 => pl.atomAddr protoChainCloneAtom.id | _ => 0#64

private def cloneStackOf (allocStackNeed : Nat) : SymId → Nat
  | 1 => allocStackNeed | 4 => 208 + allocStackNeed | _ => 0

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
  rw [AtomSep.sepConj_assoc]; exact AtomSep.pure_sepConj_elim_left h

private theorem reclaim_ab0_full (p v0 v16 v24 v32 v40 v48 v56 v64 v72 v80 : BitVec 64) (v12 : BitVec 32) :
    (ptsToU64 p .full v0 ∗ ptsToUninit (p + 8#64) 4 ∗ ptsToU32 (p + 12#64) .full v12 ∗ ptsToU64 (p + 16#64) .full v16 ∗
     ptsToU64 (p + 24#64) .full v24 ∗ ptsToU64 (p + 32#64) .full v32 ∗ ptsToU64 (p + 40#64) .full v40 ∗ ptsToU64 (p + 48#64) .full v48 ∗
     ptsToU64 (p + 56#64) .full v56 ∗ ptsToU64 (p + 64#64) .full v64 ∗ ptsToU64 (p + 72#64) .full v72 ∗ ptsToU64 (p + 80#64) .full v80 ∗
     ptsToUninit (p + 88#64) 8 ∗ ptsToUninit (p + 96#64) 4 ∗ ptsToUninit (p + 100#64) 4 ∗ ptsToUninit (p + 104#64) 8) ⊢ |==> ptsToUninit p 112 := by
  ipm enter as [h0, h8, h12, h16, h24, h32, h40, h48, h56, h64, h72, h80, h88, h96, h100, h104]
  ipm update u0 consuming h0 by ProofLib.Arm64.V5.ptsToU64_to_uninit; ipm update u12 consuming h12 by ProofLib.Arm64.V5.ptsToU32_to_uninit
  ipm update u16 consuming h16 by ProofLib.Arm64.V5.ptsToU64_to_uninit; ipm update u24 consuming h24 by ProofLib.Arm64.V5.ptsToU64_to_uninit
  ipm update u32 consuming h32 by ProofLib.Arm64.V5.ptsToU64_to_uninit; ipm update u40 consuming h40 by ProofLib.Arm64.V5.ptsToU64_to_uninit
  ipm update u48 consuming h48 by ProofLib.Arm64.V5.ptsToU64_to_uninit; ipm update u56 consuming h56 by ProofLib.Arm64.V5.ptsToU64_to_uninit
  ipm update u64 consuming h64 by ProofLib.Arm64.V5.ptsToU64_to_uninit; ipm update u72 consuming h72 by ProofLib.Arm64.V5.ptsToU64_to_uninit
  ipm update u80 consuming h80 by ProofLib.Arm64.V5.ptsToU64_to_uninit; ipm update intro; ipm exit
  have hsp (a : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) : ptsToUninit a (m + n) = (ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n) := ptsToUninit_add h
  rw [hsp p 8 104 (by decide +kernel), hsp _ 4 100 (by decide +kernel), hsp _ 4 96 (by decide +kernel), hsp _ 8 88 (by decide +kernel),
    hsp _ 8 80 (by decide +kernel), hsp _ 8 72 (by decide +kernel), hsp _ 8 64 (by decide +kernel), hsp _ 8 56 (by decide +kernel),
    hsp _ 8 48 (by decide +kernel), hsp _ 8 40 (by decide +kernel), hsp _ 8 32 (by decide +kernel), hsp _ 8 24 (by decide +kernel),
    hsp _ 8 16 (by decide +kernel), hsp _ 4 12 (by decide +kernel), hsp _ 4 8 (by decide +kernel)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel

private theorem mul_104_bv_v5 {n : Nat} (h : 104 * n < 2 ^ 64) :
    BitVec.ofNat 64 n * 104#64 = BitVec.ofNat 64 (104 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, ofNat64_toNat (by omega), show (104#64 : BitVec 64).toNat = 104 from rfl,
    Nat.mod_eq_of_lt (by omega), ofNat64_toNat h]; omega

private theorem alloc_u8_pure_v5 (fP fS : Nat → Nat) {n pa sa : Nat}
    (hpos : 1 ≤ n) (hmax : n ≤ MAX_MALLOC_REQ) (hpa : fP n ≤ pa) (hsa : fS n ≤ sa) :
    1 ≤ (BitVec.ofNat 64 n).toNat ∧ (BitVec.ofNat 64 n).toNat ≤ MAX_MALLOC_REQ ∧
    (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 n).toNat ∧
    fP (BitVec.ofNat 64 n).toNat ≤ pa ∧ fS (BitVec.ofNat 64 n).toNat ≤ sa := by
  have hlt := max_malloc_req_lt_pow63; rw [ofNat64_toNat (by omega)]
  exact ⟨hpos, hmax, by decide +kernel, hpos, hpa, hsa⟩

private theorem ofNat64_ne_zero {n : Nat} (h0 : n ≠ 0) (hlt : n < 2 ^ 64) : BitVec.ofNat 64 n ≠ 0#64 :=
  fun h => h0 ((ofNat64_eq_zero_iff hlt).mp (beq_iff_eq.mpr h))

private theorem ofNat64_ne_of_ne {a b : Nat} (hne : a ≠ b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun h => by
  have := congrArg BitVec.toNat h; rw [ofNat64_toNat ha, ofNat64_toNat hb] at this; exact hne this

private def srcVecBuf (srcBlock : BitVec 64 → Nat → SepProp) (dq : Dfrac) (cap : Nat)
    (buf : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  if cap = 0 then emp else
    ptsTo buf dq bs ∗ if dq = .full then ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ srcBlock buf cap else emp

private def opsAbsorbsBupdWithLoad : List Op → Bool
  | .pure _ _ :: rest => opsAbsorbsBupdWithLoad rest
  | .load _ _ :: _ => true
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

private theorem wpOps_undef64 {P_prog : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (h : ∀ u : BitVec 64, P ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg onExit) .erased ext cfg ab onExit rest (.int .w64 u :: env) k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg onExit) .erased ext cfg ab onExit (.undef (.int .w64) :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_undef_erased (A := progArch arm64V4Arch .erased P_prog ext cfg onExit) fun v hv => by
    cases v with
    | int w x => cases w <;> first | exact h x | cases hv
    | v128 _ | bool _ => cases hv

private def cloneProg : MidProg :=
  MidProg.add MidProg.empty 4
    { fn := protoChainClone_l2, cc := 0, abPred := FrameChunksAbLayout protoChainClone_hints.frameSize protoChainClone_hints.chunks }

private def cloneExt (pl : LinkPlacement) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outerPhys outerSlots innerPhys innerSlots : Nat → Nat) (dq : Dfrac) : Arm64EnvCtx :=
  ((((Arm64EnvCtx.empty (cloneSymAddr pl) protoChainClone_ccTable).withCall 0 1
      (mkV4GprSpec 1 0 0 (fun _ => emp) (fun _ _ => emp))).withCallFam 1 2
      (fun p : Nat × Nat => mkV4GprSpec 2 2 1 (allocV5Pre heap outerPhys outerSlots p) (allocV5Post heap block outerPhys outerSlots p))).withCallFam 1 2
      (fun p : Nat × Nat => mkV4GprSpec 2 2 1 (allocV5Pre heap innerPhys innerSlots p) (allocV5Post heap block innerPhys innerSlots p))).withCallFam 2 3
      (fun bs : List (BitVec 8) => mkV4GprSpec 3 3 1 (memcpyV5Pre dq bs) (memcpyV5Post dq bs))

private theorem cloneExt_shim {pl : LinkPlacement} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {outerPhys outerSlots innerPhys innerSlots : Nat → Nat} {dq : Dfrac} :
    (cloneExt pl heap block outerPhys outerSlots innerPhys innerSlots dq).calls 0 1 (mkV4GprSpec 1 0 0 (fun _ => emp) (fun _ _ => emp)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCall_self _ _ _ _)))

private theorem cloneExt_outer {pl : LinkPlacement} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {outerPhys outerSlots innerPhys innerSlots : Nat → Nat} {dq : Dfrac} (pa sa : Nat) :
    (cloneExt pl heap block outerPhys outerSlots innerPhys innerSlots dq).calls 1 2
      (mkV4GprSpec 2 2 1 (allocV5Pre heap outerPhys outerSlots (pa, sa)) (allocV5Post heap block outerPhys outerSlots (pa, sa))) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ (pa, sa)))

private theorem cloneExt_inner {pl : LinkPlacement} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {outerPhys outerSlots innerPhys innerSlots : Nat → Nat} {dq : Dfrac} (pa sa : Nat) :
    (cloneExt pl heap block outerPhys outerSlots innerPhys innerSlots dq).calls 1 2
      (mkV4GprSpec 2 2 1 (allocV5Pre heap innerPhys innerSlots (pa, sa)) (allocV5Post heap block innerPhys innerSlots (pa, sa))) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ (pa, sa))

private theorem cloneExt_memcpy {pl : LinkPlacement} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {outerPhys outerSlots innerPhys innerSlots : Nat → Nat} {dq : Dfrac} (bs : List (BitVec 8)) :
    (cloneExt pl heap block outerPhys outerSlots innerPhys innerSlots dq).calls 2 3 (mkV4GprSpec 3 3 1 (memcpyV5Pre dq bs) (memcpyV5Post dq bs)) :=
  Arm64EnvCtx.withCallFam_self _ _ _ _ bs

private def clonePost (heap : Nat → Nat → SepProp) (block srcBlock : BitVec 64 → Nat → SepProp)
    (outerPhys outerSlots innerPhys innerSlots : Nat → Nat) (sretPtr srcPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rets =>
    |==> (midAllocaRes arm64V4Arch.logic protoChainClone_l2.allocas ab ∗
      matchGprList 1 rets (fun _ => ProtoChainOwn block sretPtr .full ch ∗
        ProtoChainOwn srcBlock srcPtr dq ch ∗
        heap (physAvail - chainCost outerPhys innerPhys ch) (slotsAvail - chainCost outerSlots innerSlots ch)))

private abbrev cloneCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block srcBlock : BitVec 64 → Nat → SepProp)
    (outerPhys outerSlots innerPhys innerSlots : Nat → Nat) (sretPtr srcPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) :
    MidBlockCtx arm64V4Arch .erased :=
  { prog := cloneProg, ext := cloneExt pl heap block outerPhys outerSlots innerPhys innerSlots dq,
    cfg := { tlsBase := 0#64 }, onExit := fun o _ => onExit o, fn := protoChainClone_l2, ab := ab,
    post := clonePost heap block srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab }

private def srcChain12 (srcBlock : BitVec 64 → Nat → SepProp) (srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (c1 : Nat) (b1 : BitVec 64) (c2 : Nat) (b2 : BitVec 64) : SepProp :=
  ptsToU64 srcPtr dq (BitVec.ofNat 64 c1) ∗ ptsToU64 (srcPtr + 8#64) dq b1 ∗ ptsToU64 (srcPtr + 16#64) dq (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
  (if c1 = 0 then emp else ptsTo b1 dq ch.senderRatchetKey ∗ if dq = .full then ptsToUninit (b1 + BitVec.ofNat 64 ch.senderRatchetKey.length) (c1 - ch.senderRatchetKey.length) ∗ srcBlock b1 c1 else emp) ∗
  ptsToU64 (srcPtr + 24#64) dq (BitVec.ofNat 64 c2) ∗ ptsToU64 (srcPtr + 32#64) dq b2 ∗ ptsToU64 (srcPtr + 40#64) dq (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
  (if c2 = 0 then emp else ptsTo b2 dq ch.senderRatchetKeyPrivate ∗ if dq = .full then ptsToUninit (b2 + BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) (c2 - ch.senderRatchetKeyPrivate.length) ∗ srcBlock b2 c2 else emp)

private def srcChainAll (srcBlock : BitVec 64 → Nat → SepProp) (srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (c1 : Nat) (b1 : BitVec 64) (c2 : Nat) (b2 : BitVec 64) (c3 : Nat) (b3 : BitVec 64) : SepProp :=
  srcChain12 srcBlock srcPtr dq ch c1 b1 c2 b2 ∗ ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcPtr + 56#64) dq b3 ∗
  ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
  (if c3 = 0 then emp else ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗ if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3) else emp) ∗
  OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey

private theorem pack_srcChainAll {srcBlock : BitVec 64 → Nat → SepProp} {srcPtr : BitVec 64} {dq : Dfrac}
    {ch : ProtoChainData} {c1 c2 c3 : Nat} {b1 b2 b3 : BitVec 64}
    (hsrc104 : srcPtr.toNat + 104 ≤ 2 ^ 64)
    (h1 : srcPtr.toNat + 24 ≤ 2 ^ 64 ∧ ch.senderRatchetKey.length ≤ c1 ∧ c1 < 2 ^ 63 ∧ b1 ≠ 0#64 ∧ b1.toNat + c1 ≤ 2 ^ 64)
    (h2 : (srcPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ ch.senderRatchetKeyPrivate.length ≤ c2 ∧ c2 < 2 ^ 63 ∧ b2 ≠ 0#64 ∧ b2.toNat + c2 ≤ 2 ^ 64)
    (h3 : (srcPtr + 48#64).toNat + 24 ≤ 2 ^ 64 ∧ ch.messageKeys.length ≤ c3 ∧ c3 < 2 ^ 63 ∧ 104 * c3 < 2 ^ 63 ∧ b3 ≠ 0#64 ∧ b3.toNat % 8 = 0 ∧ b3.toNat + 104 * c3 ≤ 2 ^ 64) :
    srcChainAll srcBlock srcPtr dq ch c1 b1 c2 b2 c3 b3 ⊢ ProtoChainOwn srcBlock srcPtr dq ch := by
  dsimp only [srcChainAll, srcChain12, ProtoChainOwn]; rw [pure_eq_emp hsrc104, emp_sepConj]
  have p1 := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr) (bufPtr := b1) (dq := dq) (cap := c1) (bs := ch.senderRatchetKey) h1
  have p2 := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 24#64) (bufPtr := b2) (dq := dq) (cap := c2) (bs := ch.senderRatchetKeyPrivate) h2
  have p3 : (ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcPtr + 56#64) dq b3 ∗ ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗ if c3 = 0 then emp else ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗ if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3) else emp) ⊢ VecProtoMessageKeyOwn srcBlock (srcPtr + 48#64) dq ch.messageKeys := by
    dsimp only [VecProtoMessageKeyOwn]; refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) c3); refine Entails.trans ?_ (sepExists_intro _ b3)
    rw [pure_eq_emp h3, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at p1 p2; sep_rw [p1, p2, p3]; sep_perm

/-! ## Modular Stage Proofs (ProofLib V5 `MidBlockCtx`) -/

section CloneV5
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {heap : Nat → Nat → SepProp} {block srcBlock : BitVec 64 → Nat → SepProp}
  {outerPhys outerSlots innerPhys innerSlots : Nat → Nat}
  {sretPtr srcPtr : BitVec 64} {dq : Dfrac} {ch : ProtoChainData} {physAvail slotsAvail : Nat}
  {ab : AllocaId → BitVec 64}

private theorem clone_blk33 (habBnd : (ab 0).toNat + 112 ≤ 2 ^ 64)
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (o1 o2 oCk wCap wIdx oMks x0d : BitVec 64) (AbRest : SepProp)
    (hRec : (AbRest ∗ ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length)) ⊢ |==> ptsToUninit (ab 0) 112) :
    (ptsToUninit sretPtr 104 ∗ ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗ AbRest ∗
     ClonedVecParts block o1 ch.senderRatchetKey ∗ ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗
     ClonedOptCkParts block wCap oCk (wIdx.truncate 32) ch.chainKey ∗
     ClonedVecMkParts block oMks ch.messageKeys ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗
     heap (physAvail - chainCost outerPhys innerPhys ch) (slotsAvail - chainCost outerSlots innerSlots ch)) ⊢
    (cloneCtx onExit pl heap block srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab).wpBlk 33
      [.int .w64 x0d, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKey.length), .int .w64 (ab 0 + 112#64), .int .w64 o1,
       .int .w64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length), .int .w64 o2, .int .w64 wCap, .int .w64 wIdx, .int .w64 oCk, .int .w64 oMks] := by
  prog_alloca_split sretPtr into [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4, 4]
  prog_enter; prog_pure_n 2
  prog_materialize (sretPtr + 100#64); intro pad4 hpad4
  prog_steps_block
  dsimp only [cloneCtx, clonePost, matchGprList, Val.encodeLE, Val.as64, Val.asInt]
  rw [show protoChainClone_l2.allocas = [{ size := 112, align := 16 }] by rfl, midAllocaRes_singleton]
  change _ ⊢ |==> ((⌜(ab 0).toNat + 112 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 112 ∗ emp) ∗ _)
  rw [pure_eq_emp habBnd, emp_sepConj]
  have hp1 := pack_clonedVecParts (block := block) (hdrPtr := sretPtr) (outBuf := o1) (bs := ch.senderRatchetKey) (by omega)
  have hp2 := pack_clonedVecParts (block := block) (hdrPtr := sretPtr + 24#64) (outBuf := o2) (bs := ch.senderRatchetKeyPrivate) (by bv_omega)
  have hp3 := pack_clonedVecMkParts (block := block) (hdrPtr := sretPtr + 48#64) (outBuf := oMks) (mks := ch.messageKeys) (by bv_omega)
  have hp4 := pack_clonedOptCkParts (block := block) (hdrPtr := sretPtr + 72#64) (wCap := wCap) (wBuf := oCk) (wIdx := wIdx.truncate 32) (pad := pad4) (opt := ch.chainKey) (by bv_omega) hpad4
  have hpackOut : (RustVecU8Own block sretPtr .full ch.senderRatchetKey ∗ RustVecU8Own block (sretPtr + 24#64) .full ch.senderRatchetKeyPrivate ∗ VecProtoMessageKeyOwn block (sretPtr + 48#64) .full ch.messageKeys ∗ OptProtoChainKeyOwn block (sretPtr + 72#64) .full ch.chainKey) ⊢ ProtoChainOwn block sretPtr .full ch := by
    dsimp only [ProtoChainOwn]; rw [pure_eq_emp hsret104, emp_sepConj]; sep_perm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp1 hp2 hp3 hp4
  ipm enter as [hs72, hs64, hs56, hs48, hs96, hs88, hs80, hs40, hs32, hs24, hs16, hs8, hs0, hpad, hab64, habR, hc1, hc2, hcCk, hcMks, hsrc, hheap]
  ipm update hAlloca consuming [habR, hab64] by hRec; ipm update intro
  ipm have hv1 consuming [hs0, hs8, hs16, hc1] by hp1; ipm have hv2 consuming [hs24, hs32, hs40, hc2] by hp2
  ipm have hv3 consuming [hs48, hs56, hs64, hcMks] by hp3; ipm have hv4 consuming [hs72, hs80, hs88, hs96, hpad, hcCk] by hp4
  ipm have hout consuming [hv1, hv2, hv3, hv4] by hpackOut; ipm frame!

private theorem clone_mk_blk15 {outMksBuf b3 : BitVec 64} {done paM4 saM4 : Nat}
    {mk : ProtoMessageKeyData} {tl : List ProtoMessageKeyData} {LoopHdr SrcMk Frame : SepProp}
    (hsum : done + (mk :: tl).length = ch.messageKeys.length)
    (hmks104Max : 104 * ch.messageKeys.length ≤ MAX_MALLOC_REQ)
    (homBnd : outMksBuf.toNat + 104 * ch.messageKeys.length ≤ 2 ^ 64)
    (hpackMk : SrcMk ⊢ ProtoMessageKeyOwn srcBlock (b3 + BitVec.ofNat 64 (104 * done)) dq mk)
    (oC oM oI oS x0_15 : BitVec 64)
    (hExit : tl = [] →
      (LoopHdr ∗ ptsToUninit (ab 0 + 88#64) 8 ∗ ptsToUninit (ab 0 + 100#64) 4 ∗ ptsToUninit (ab 0 + 104#64) 8 ∗
       ProtoMessageKeySliceOwn block (outMksBuf + BitVec.ofNat 64 (104 * done)) .full [mk] ∗
       ProtoMessageKeySliceOwn srcBlock (b3 + BitVec.ofNat 64 (104 * done)) dq [mk] ∗ heap paM4 saM4 ∗ Frame) ⊢
      (cloneCtx onExit pl heap block srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab).wpBlk 30
        [.int .w64 x0_15, .int .w64 outMksBuf, .int .w64 (ab 0 + 112#64)])
    (hNext : tl ≠ [] →
      (LoopHdr ∗ ptsToUninit (ab 0 + 88#64) 8 ∗ ptsToUninit (ab 0 + 100#64) 4 ∗ ptsToUninit (ab 0 + 104#64) 8 ∗
       ptsToUninit (outMksBuf + BitVec.ofNat 64 (104 * (done + 1))) (104 * tl.length) ∗
       ProtoMessageKeySliceOwn srcBlock (b3 + BitVec.ofNat 64 (104 * (done + 1))) dq tl ∗ heap paM4 saM4 ∗
       (ProtoMessageKeyOwn block (outMksBuf + BitVec.ofNat 64 (104 * done)) .full mk ∗
        ProtoMessageKeyOwn srcBlock (b3 + BitVec.ofNat 64 (104 * done)) dq mk ∗ Frame)) ⊢
      (cloneCtx onExit pl heap block srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab).wpBlk 16
        [.int .w64 x0_15, .int .w64 outMksBuf, .int .w64 oM,
         .int .w64 (b3 + BitVec.ofNat 64 (104 * (done + 1))), .int .w64 (ab 0 + 112#64),
         .int .w64 (BitVec.ofNat 64 tl.length), .int .w64 (BitVec.ofNat 64 (104 * (done + 1)))]) :
    (LoopHdr ∗ ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 mk.cipherKey.length) ∗
     ptsToU32 (ab 0 + 100#64) .full mk.index ∗ ptsToU64 (ab 0 + 104#64) .full oC ∗
     ptsToUninit (outMksBuf + BitVec.ofNat 64 (104 * done)) (104 * (mk :: tl).length) ∗
     ClonedVecParts block oC mk.cipherKey ∗ SrcMk ∗
     ProtoMessageKeySliceOwn srcBlock (b3 + BitVec.ofNat 64 (104 * done) + 104#64) dq tl ∗ Frame ∗
     ClonedVecParts block oM mk.macKey ∗ ClonedVecParts block oI mk.iv ∗
     ClonedVecParts block oS mk.seed ∗ heap paM4 saM4) ⊢
    (cloneCtx onExit pl heap block srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab).wpBlk 15
      [.int .w64 x0_15, .int .w64 outMksBuf, .int .w64 oM, .int .w64 (b3 + BitVec.ofNat 64 (104 * done)),
       .int .w64 (ab 0 + 112#64), .int .w64 oS, .int .w64 (BitVec.ofNat 64 mk.iv.length),
       .int .w64 (BitVec.ofNat 64 mk.seed.length), .int .w64 (BitVec.ofNat 64 mk.macKey.length),
       .int .w64 oI, .int .w64 (BitVec.ofNat 64 (mk :: tl).length), .int .w64 (BitVec.ofNat 64 (104 * done))] := by
  have hlt63 := max_malloc_req_lt_pow63
  have hstep_off : ∀ p : BitVec 64, (p + BitVec.ofNat 64 (104 * done)) + 104#64 = p + BitVec.ofNat 64 (104 * (done + 1)) := by
    intro p; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add, Nat.add_comm]
  let outElem := outMksBuf + BitVec.ofNat 64 (104 * done)
  have houtElem104 : outElem.toNat + 104 ≤ 2 ^ 64 := by
    dsimp only [outElem]; rw [BitVec.toNat_add, ofNat64_toNat (by simp at hsum; omega), Nat.mod_eq_of_lt (by simp at hsum; omega)]; simp at hsum; omega
  have hsplit_out : ptsToUninit outElem (104 * (mk :: tl).length) = (ptsToUninit outElem 104 ∗ ptsToUninit (outMksBuf + BitVec.ofNat 64 (104 * (done + 1))) (104 * tl.length)) := by
    rw [show 104 * (mk :: tl).length = 104 + 104 * tl.length by simp [Nat.mul_add, Nat.add_comm], ptsToUninit_add (by simp at hsum; omega), hstep_off]
  rw [hsplit_out]
  prog_alloca_split outElem into [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4, 4]
  prog_enter; prog_pure_n 2
  prog_materialize (outElem + 100#64); intro outPad4 houtPad4
  prog_steps_block
  have hlen_lt : (mk :: tl).length < 2 ^ 64 := by simp only [List.length_cons] at hsum ⊢; omega
  have htl_lt : tl.length < 2 ^ 64 := by simp only [List.length_cons] at hsum ⊢; omega
  have hsub1 : BitVec.ofNat 64 (mk :: tl).length - 1#64 = BitVec.ofNat 64 tl.length := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ofNat64_toNat hlen_lt]; simp), ofNat64_toNat hlen_lt, ofNat64_toNat htl_lt]; simp
  rw [hsub1]
  have hc1 := pack_clonedVecParts (block := block) (hdrPtr := outElem) (outBuf := oC) (bs := mk.cipherKey) (by omega)
  have hc2 := pack_clonedVecParts (block := block) (hdrPtr := outElem + 24#64) (outBuf := oM) (bs := mk.macKey) (by bv_omega)
  have hc3 := pack_clonedVecParts (block := block) (hdrPtr := outElem + 48#64) (outBuf := oI) (bs := mk.iv) (by bv_omega)
  have hc4 := pack_clonedVecParts (block := block) (hdrPtr := outElem + 72#64) (outBuf := oS) (bs := mk.seed) (by bv_omega)
  have hmk_out : (RustVecU8Own block outElem .full mk.cipherKey ∗ RustVecU8Own block (outElem + 24#64) .full mk.macKey ∗ RustVecU8Own block (outElem + 48#64) .full mk.iv ∗ RustVecU8Own block (outElem + 72#64) .full mk.seed ∗ ptsToU32 (outElem + 96#64) .full mk.index ∗ ptsTo (outElem + 100#64) .full outPad4) ⊢ ProtoMessageKeyOwn block outElem .full mk := by
    dsimp only [ProtoMessageKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ outPad4)
    rw [pure_eq_emp ⟨houtElem104, houtPad4⟩, emp_sepConj]; sep_perm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hc1 hc2 hc3 hc4
  have hpackStep :
      (ptsTo (outElem + 96#64) .full (leBytes32 mk.index) ∗ ptsTo (outElem + 88#64) .full (leBytes64 (BitVec.ofNat 64 mk.seed.length)) ∗
       ptsTo (outElem + 80#64) .full (leBytes64 oS) ∗ ptsTo (outElem + 72#64) .full (leBytes64 (BitVec.ofNat 64 mk.seed.length)) ∗
       ptsTo (outElem + 64#64) .full (leBytes64 (BitVec.ofNat 64 mk.iv.length)) ∗ ptsTo (outElem + 56#64) .full (leBytes64 oI) ∗
       ptsTo (outElem + 48#64) .full (leBytes64 (BitVec.ofNat 64 mk.iv.length)) ∗ ptsTo (outElem + 40#64) .full (leBytes64 (BitVec.ofNat 64 mk.macKey.length)) ∗
       ptsTo (outElem + 32#64) .full (leBytes64 oM) ∗ ptsTo (outElem + 24#64) .full (leBytes64 (BitVec.ofNat 64 mk.macKey.length)) ∗
       ptsTo (outElem + 16#64) .full (leBytes64 (BitVec.ofNat 64 mk.cipherKey.length)) ∗ ptsTo (outElem + 8#64) .full (leBytes64 oC) ∗
       ptsTo outElem .full (leBytes64 (BitVec.ofNat 64 mk.cipherKey.length)) ∗ ptsTo (outElem + 100#64) .full outPad4 ∗
       ClonedVecParts block oC mk.cipherKey ∗ ClonedVecParts block oM mk.macKey ∗ ClonedVecParts block oI mk.iv ∗ ClonedVecParts block oS mk.seed) ⊢
      ProtoMessageKeyOwn block outElem .full mk := by
    ipm enter as [h96, h88, h80, h72, h64, h56, h48, h40, h32, h24, h16, h8, h0, hpad, hcc, hcm, hci, hcs]
    ipm have v1 consuming [h0, h8, h16, hcc] by hc1; ipm have v2 consuming [h24, h32, h40, hcm] by hc2
    ipm have v3 consuming [h48, h56, h64, hci] by hc3; ipm have v4 consuming [h72, h80, h88, hcs] by hc4
    ipm have vout consuming [v1, v2, v3, v4, h96, hpad] by hmk_out; ipm goal exact vout
  cases htl : tl with
  | nil =>
    subst htl; prog_branch
    have : ∀ P ext cfg ab post tailPost onExit args,
        AtomSep.IPM.ElimBupd (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg protoChainClone_l2 ab post tailPost onExit 30 args) :=
      fun _ _ _ _ _ _ _ _ => elimBupd_wpBlockTerm_load (by decide +kernel)
    rw [show Nat.mul 104 [].length = 0 from rfl, ptsToUninit_zero]
    ipm enter as [h96, h88, h80, h72, h64, h56, h48, h40, h32, h24, h16, h8, h0, hpad, hHdr, hab88, hab100, hab104, htlU, hcc, hsrcMk, htlSrc, hfr, hcm, hci, hcs, hhp]
    ipm have houtMk consuming [h96, h88, h80, h72, h64, h56, h48, h40, h32, h24, h16, h8, h0, hpad, hcc, hcm, hci, hcs] by hpackStep
    ipm have hsrcMk' consuming hsrcMk by hpackMk
    ipm update u88 consuming hab88 by ProofLib.Arm64.V5.ptsToU64_to_uninit; ipm update u100 consuming hab100 by ProofLib.Arm64.V5.ptsToU32_to_uninit
    ipm update u104 consuming hab104 by ProofLib.Arm64.V5.ptsToU64_to_uninit; ipm exit
    refine Entails.trans ?_ (hExit rfl); dsimp only [ProtoMessageKeySliceOwn, outElem]; sep_perm
  | cons mk2 tl2 =>
    have hne_tl : BitVec.ofNat 64 (mk2 :: tl2).length ≠ 0#64 := ofNat64_ne_zero (by simp) (by rw [← htl]; exact htl_lt)
    prog_branch
    have : ∀ P ext cfg ab post tailPost onExit args, AtomSep.IPM.ElimBupd (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg protoChainClone_l2 ab post tailPost onExit 16 args) :=
      fun _ _ _ _ _ _ _ _ => elimBupd_wpBlockTerm_load (by decide +kernel)
    rw [← htl]
    have hdone_add : BitVec.ofNat 64 (104 * done) + 104#64 = BitVec.ofNat 64 (104 * (done + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add, Nat.add_comm]
    rw [hdone_add, hstep_off b3]
    ipm enter as [h96, h88, h80, h72, h64, h56, h48, h40, h32, h24, h16, h8, h0, hpad, hHdr, hab88, hab100, hab104, htlU, hcc, hsrcMk, htlSrc, hfr, hcm, hci, hcs, hhp]
    ipm have houtMk consuming [h96, h88, h80, h72, h64, h56, h48, h40, h32, h24, h16, h8, h0, hpad, hcc, hcm, hci, hcs] by hpackStep
    ipm have hsrcMk' consuming hsrcMk by hpackMk
    ipm update u88 consuming hab88 by ProofLib.Arm64.V5.ptsToU64_to_uninit; ipm update u100 consuming hab100 by ProofLib.Arm64.V5.ptsToU32_to_uninit
    ipm update u104 consuming hab104 by ProofLib.Arm64.V5.ptsToU64_to_uninit; ipm exit
    refine Entails.trans ?_ (hNext (by rw [htl]; simp)); dsimp only [outElem]; sep_perm

private theorem clone_mk_seed {outMksBuf srcElem bs : BitVec 64} {mk : ProtoMessageKeyData}
    {cs pa sa remLen off104 : Nat} {oM oI x0s x22s : BitVec 64} {Frame : SepProp}
    (hmsMax : mk.seed.length ≤ MAX_MALLOC_REQ) (hles : mk.seed.length ≤ cs) (hbnds : bs.toNat + cs ≤ 2 ^ 64)
    (hpa : vecU8Cost innerPhys mk.seed ≤ pa) (hsa : vecU8Cost innerSlots mk.seed ≤ sa)
    (h15 : ∀ oS x0_15,
      (ptsToU64 (ab 0 + 72#64) .full outMksBuf ∗ ptsToU64 (srcElem + 80#64) dq bs ∗ srcVecBuf srcBlock dq cs bs mk.seed ∗
       ClonedVecParts block oS mk.seed ∗ heap (pa - vecU8Cost innerPhys mk.seed) (sa - vecU8Cost innerSlots mk.seed) ∗ Frame) ⊢
      (cloneCtx onExit pl heap block srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab).wpBlk 15
        [.int .w64 x0_15, .int .w64 outMksBuf, .int .w64 oM, .int .w64 srcElem, .int .w64 (ab 0 + 112#64), .int .w64 oS,
         .int .w64 (BitVec.ofNat 64 mk.iv.length), .int .w64 (BitVec.ofNat 64 mk.seed.length), .int .w64 (BitVec.ofNat 64 mk.macKey.length),
         .int .w64 oI, .int .w64 (BitVec.ofNat 64 remLen), .int .w64 (BitVec.ofNat 64 off104)]) :
    (ptsToU64 (ab 0 + 72#64) .full outMksBuf ∗ ptsToU64 (srcElem + 80#64) dq bs ∗ srcVecBuf srcBlock dq cs bs mk.seed ∗ heap pa sa ∗ Frame) ⊢
    (cloneCtx onExit pl heap block srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab).wpBlk
      (if mk.seed.length = 0 then 14 else 28)
      (if mk.seed.length = 0 then
        [.int .w64 x0s, .int .w64 outMksBuf, .int .w64 oM, .int .w64 srcElem, .int .w64 (ab 0 + 112#64), .int .w64 (BitVec.ofNat 64 mk.iv.length),
         .int .w64 (BitVec.ofNat 64 mk.seed.length), .int .w64 (BitVec.ofNat 64 mk.macKey.length), .int .w64 oI, .int .w64 (BitVec.ofNat 64 remLen), .int .w64 (BitVec.ofNat 64 off104)]
       else
        [.int .w64 oM, .int .w64 srcElem, .int .w64 (ab 0 + 112#64), .int .w64 x22s, .int .w64 (BitVec.ofNat 64 mk.iv.length),
         .int .w64 (BitVec.ofNat 64 mk.seed.length), .int .w64 (BitVec.ofNat 64 mk.macKey.length), .int .w64 oI, .int .w64 (BitVec.ofNat 64 remLen), .int .w64 (BitVec.ofNat 64 off104)]) := by
  have hlt63 := max_malloc_req_lt_pow63
  by_cases hs0 : mk.seed.length = 0
  · simp only [hs0, ↓reduceIte]; have hce : emp ⊢ ClonedVecParts block 1#64 mk.seed := (List.eq_nil_of_length_eq_zero hs0) ▸ clonedVecParts_empty block
    prog_steps_block; have hk := h15 1#64 x0s; simp only [vecU8Cost, hs0, ↓reduceIte, Nat.sub_zero] at hk
    refine Entails.trans ?_ hk; rw [← emp_sepConj (heap pa sa)]; sep_rw [hce]; sep_perm
  · simp only [hs0, ↓reduceIte]; have hcs_ne : cs ≠ 0 := by omega
    dsimp only [srcVecBuf]; simp only [hcs_ne, ↓reduceIte]
    prog_steps_block; prog_ext_call! (cloneExt_shim (pl := pl) (heap := heap) (block := block) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq)) => _; prog_steps_block
    prog_ext_call! (cloneExt_inner (pl := pl) (heap := heap) (block := block) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq) pa sa) => oS
    · exact alloc_u8_pure_v5 innerPhys innerSlots (by omega) hmsMax (by dsimp only [vecU8Cost] at hpa; simp only [hs0, ↓reduceIte] at hpa; omega) (by dsimp only [vecU8Cost] at hsa; simp only [hs0, ↓reduceIte] at hsa; omega)
    change BitVec 64 at oS; refine elim_pure_left_sep fun ⟨hosNe, _, _, hosBnd⟩ => ?_; prog_steps_block; prog_branch; prog_steps_block
    prog_ext_call! (cloneExt_memcpy (pl := pl) (heap := heap) (block := block) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq) mk.seed) => r0
    · rw [ofNat64_toNat (by omega)] at hosBnd; exact memcpy_u8_pure hmsMax hosBnd (by omega)
    change BitVec 64 at r0; refine elim_pure_left_sep fun _ => ?_; rw [ofNat64_toNat (by omega)] at hosBnd ⊢; prog_steps_block
    have hcp := clonedVecParts_nonempty (block := block) (outBuf := oS) hs0 (by omega) hosNe hosBnd
    have hk := h15 oS r0; simp only [vecU8Cost, hs0, ↓reduceIte] at hk
    refine Entails.trans ?_ hk; dsimp only [srcVecBuf]; simp only [hcs_ne, ↓reduceIte]; sep_rw [hcp]; sep_perm

private theorem clone_mk_iv {outMksBuf srcElem bi : BitVec 64} {mk : ProtoMessageKeyData}
    {ci pa sa remLen off104 : Nat} {oM x0i x22i : BitVec 64} {Frame : SepProp}
    (hmiMax : mk.iv.length ≤ MAX_MALLOC_REQ) (hmsMax : mk.seed.length ≤ MAX_MALLOC_REQ)
    (hlei : mk.iv.length ≤ ci) (hbndi : bi.toNat + ci ≤ 2 ^ 64) (hpa : vecU8Cost innerPhys mk.iv ≤ pa) (hsa : vecU8Cost innerSlots mk.iv ≤ sa)
    (hseed : ∀ oI x0s x22s,
      (ptsToU64 (srcElem + 56#64) dq bi ∗ ptsToU64 (srcElem + 88#64) dq (BitVec.ofNat 64 mk.seed.length) ∗ srcVecBuf srcBlock dq ci bi mk.iv ∗
       ClonedVecParts block oI mk.iv ∗ heap (pa - vecU8Cost innerPhys mk.iv) (sa - vecU8Cost innerSlots mk.iv) ∗ Frame) ⊢
      (cloneCtx onExit pl heap block srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab).wpBlk
        (if mk.seed.length = 0 then 14 else 28)
        (if mk.seed.length = 0 then
          [.int .w64 x0s, .int .w64 outMksBuf, .int .w64 oM, .int .w64 srcElem, .int .w64 (ab 0 + 112#64), .int .w64 (BitVec.ofNat 64 mk.iv.length),
           .int .w64 (BitVec.ofNat 64 mk.seed.length), .int .w64 (BitVec.ofNat 64 mk.macKey.length), .int .w64 oI, .int .w64 (BitVec.ofNat 64 remLen), .int .w64 (BitVec.ofNat 64 off104)]
         else
          [.int .w64 oM, .int .w64 srcElem, .int .w64 (ab 0 + 112#64), .int .w64 x22s, .int .w64 (BitVec.ofNat 64 mk.iv.length),
           .int .w64 (BitVec.ofNat 64 mk.seed.length), .int .w64 (BitVec.ofNat 64 mk.macKey.length), .int .w64 oI, .int .w64 (BitVec.ofNat 64 remLen), .int .w64 (BitVec.ofNat 64 off104)])) :
    (ptsToU64 (srcElem + 56#64) dq bi ∗ ptsToU64 (srcElem + 88#64) dq (BitVec.ofNat 64 mk.seed.length) ∗ srcVecBuf srcBlock dq ci bi mk.iv ∗ heap pa sa ∗ Frame) ⊢
    (cloneCtx onExit pl heap block srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab).wpBlk
      (if mk.iv.length = 0 then 27 else 22)
      (if mk.iv.length = 0 then
        [.int .w64 x0i, .int .w64 outMksBuf, .int .w64 oM, .int .w64 srcElem, .int .w64 (ab 0 + 112#64), .int .w64 x22i,
         .int .w64 (BitVec.ofNat 64 mk.iv.length), .int .w64 (BitVec.ofNat 64 mk.macKey.length), .int .w64 (BitVec.ofNat 64 remLen), .int .w64 (BitVec.ofNat 64 off104)]
       else
        [.int .w64 outMksBuf, .int .w64 oM, .int .w64 srcElem, .int .w64 (ab 0 + 112#64), .int .w64 (BitVec.ofNat 64 mk.iv.length),
         .int .w64 (BitVec.zeroExtend 64 mk.index), .int .w64 (BitVec.ofNat 64 mk.macKey.length), .int .w64 (BitVec.ofNat 64 remLen), .int .w64 (BitVec.ofNat 64 off104)]) := by
  have hlt63 := max_malloc_req_lt_pow63
  by_cases hi0 : mk.iv.length = 0
  · simp only [hi0, ↓reduceIte]; have hce : emp ⊢ ClonedVecParts block 1#64 mk.iv := (List.eq_nil_of_length_eq_zero hi0) ▸ clonedVecParts_empty block
    prog_steps_block
    by_cases hs0 : mk.seed.length = 0
    on_goal 1 => simp only [hs0]
    on_goal 2 => have hne := ofNat64_ne_zero hs0 (by omega)
    all_goals (prog_branch; have hk := hseed 1#64 x0i x22i; simp only [vecU8Cost, hi0, hs0, ↓reduceIte, Nat.sub_zero] at hk ⊢; refine Entails.trans ?_ hk; rw [← emp_sepConj (heap pa sa)]; sep_rw [hce]; sep_perm)
  · simp only [hi0, ↓reduceIte]; have hci_ne : ci ≠ 0 := by omega
    dsimp only [srcVecBuf]; simp only [hci_ne, ↓reduceIte]
    prog_steps_block; prog_ext_call! (cloneExt_shim (pl := pl) (heap := heap) (block := block) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq)) => _; prog_steps_block
    prog_ext_call! (cloneExt_inner (pl := pl) (heap := heap) (block := block) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq) pa sa) => oI
    · exact alloc_u8_pure_v5 innerPhys innerSlots (by omega) hmiMax (by dsimp only [vecU8Cost] at hpa; simp only [hi0, ↓reduceIte] at hpa; omega) (by dsimp only [vecU8Cost] at hsa; simp only [hi0, ↓reduceIte] at hsa; omega)
    change BitVec 64 at oI; refine elim_pure_left_sep fun ⟨hoiNe, _, _, hoiBnd⟩ => ?_; prog_steps_block; prog_branch; prog_steps_block
    prog_ext_call! (cloneExt_memcpy (pl := pl) (heap := heap) (block := block) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq) mk.iv) => r0
    · rw [ofNat64_toNat (by omega)] at hoiBnd; exact memcpy_u8_pure hmiMax hoiBnd (by omega)
    change BitVec 64 at r0; refine elim_pure_left_sep fun _ => ?_; rw [ofNat64_toNat (by omega)] at hoiBnd ⊢; prog_steps_block
    have hcp := clonedVecParts_nonempty (block := block) (outBuf := oI) hi0 (by omega) hoiNe hoiBnd
    by_cases hs0 : mk.seed.length = 0
    · simp only [hs0]; prog_branch; prog_steps_block; have hk := hseed oI r0 bi; simp only [vecU8Cost, hi0, hs0, ↓reduceIte] at hk ⊢
      refine Entails.trans ?_ hk; dsimp only [srcVecBuf]; simp only [hci_ne, ↓reduceIte]; sep_rw [hcp]; sep_perm
    · have hne := ofNat64_ne_zero hs0 (by omega); prog_branch; have hk := hseed oI r0 bi; simp only [vecU8Cost, hi0, hs0, ↓reduceIte] at hk
      refine Entails.trans ?_ hk; dsimp only [srcVecBuf]; simp only [hci_ne, ↓reduceIte]; sep_rw [hcp]; sep_perm

private theorem clone_mk_mac {outMksBuf srcElem bm : BitVec 64} {mk : ProtoMessageKeyData}
    {cm pa sa remLen off104 : Nat} {x0m x21m : BitVec 64} {Frame : SepProp}
    (hmmMax : mk.macKey.length ≤ MAX_MALLOC_REQ) (hmiMax : mk.iv.length ≤ MAX_MALLOC_REQ)
    (hlem : mk.macKey.length ≤ cm) (hbndm : bm.toNat + cm ≤ 2 ^ 64) (hpa : vecU8Cost innerPhys mk.macKey ≤ pa) (hsa : vecU8Cost innerSlots mk.macKey ≤ sa)
    (hiv : ∀ oM x0i x22i,
      (ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 mk.cipherKey.length) ∗ ptsToU32 (ab 0 + 100#64) .full mk.index ∗
       ptsToU64 (srcElem + 32#64) dq bm ∗ ptsToU64 (srcElem + 64#64) dq (BitVec.ofNat 64 mk.iv.length) ∗ srcVecBuf srcBlock dq cm bm mk.macKey ∗
       ClonedVecParts block oM mk.macKey ∗ heap (pa - vecU8Cost innerPhys mk.macKey) (sa - vecU8Cost innerSlots mk.macKey) ∗ Frame) ⊢
      (cloneCtx onExit pl heap block srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab).wpBlk
        (if mk.iv.length = 0 then 27 else 22)
        (if mk.iv.length = 0 then
          [.int .w64 x0i, .int .w64 outMksBuf, .int .w64 oM, .int .w64 srcElem, .int .w64 (ab 0 + 112#64), .int .w64 x22i,
           .int .w64 (BitVec.ofNat 64 mk.iv.length), .int .w64 (BitVec.ofNat 64 mk.macKey.length), .int .w64 (BitVec.ofNat 64 remLen), .int .w64 (BitVec.ofNat 64 off104)]
         else
          [.int .w64 outMksBuf, .int .w64 oM, .int .w64 srcElem, .int .w64 (ab 0 + 112#64), .int .w64 (BitVec.ofNat 64 mk.iv.length),
           .int .w64 (BitVec.zeroExtend 64 mk.index), .int .w64 (BitVec.ofNat 64 mk.macKey.length), .int .w64 (BitVec.ofNat 64 remLen), .int .w64 (BitVec.ofNat 64 off104)])) :
    (ptsToUninit (ab 0 + 88#64) 8 ∗ ptsToUninit (ab 0 + 100#64) 4 ∗ ptsToU64 (srcElem + 32#64) dq bm ∗
     ptsToU64 (srcElem + 64#64) dq (BitVec.ofNat 64 mk.iv.length) ∗ srcVecBuf srcBlock dq cm bm mk.macKey ∗ heap pa sa ∗ Frame) ⊢
    (cloneCtx onExit pl heap block srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab).wpBlk
      (if mk.macKey.length = 0 then 26 else 20)
      (if mk.macKey.length = 0 then
        [.int .w64 x0m, .int .w64 outMksBuf, .int .w64 srcElem, .int .w64 (ab 0 + 112#64), .int .w64 (BitVec.ofNat 64 mk.cipherKey.length),
         .int .w64 (BitVec.zeroExtend 64 mk.index), .int .w64 (BitVec.ofNat 64 mk.macKey.length), .int .w64 (BitVec.ofNat 64 remLen), .int .w64 (BitVec.ofNat 64 off104)]
       else
        [.int .w64 outMksBuf, .int .w64 x21m, .int .w64 srcElem, .int .w64 (ab 0 + 112#64), .int .w64 (BitVec.ofNat 64 mk.cipherKey.length),
         .int .w64 (BitVec.zeroExtend 64 mk.index), .int .w64 (BitVec.ofNat 64 mk.macKey.length), .int .w64 (BitVec.ofNat 64 remLen), .int .w64 (BitVec.ofNat 64 off104)]) := by
  have hlt63 := max_malloc_req_lt_pow63
  by_cases hm0' : mk.macKey.length = 0
  · simp only [hm0', ↓reduceIte]; have hce : emp ⊢ ClonedVecParts block 1#64 mk.macKey := (List.eq_nil_of_length_eq_zero hm0') ▸ clonedVecParts_empty block
    prog_steps_block; dsimp only [Val.encodeLE, ptsToU64, ptsToU32]
    by_cases hi0 : mk.iv.length = 0 <;> (first | simp only [hi0] | have hne := ofNat64_ne_zero hi0 (by omega))
    all_goals (prog_branch; have hk := hiv 1#64 x0m (BitVec.ofNat 64 mk.cipherKey.length); simp only [vecU8Cost, hm0', hi0, ↓reduceIte, Nat.sub_zero] at hk ⊢; refine Entails.trans ?_ hk; dsimp only [ptsToU64, ptsToU32]; rw [← emp_sepConj (heap pa sa)]; sep_rw [hce]; sep_perm)
  · simp only [hm0', ↓reduceIte]; have hcm_ne : cm ≠ 0 := by omega
    dsimp only [srcVecBuf]; simp only [hcm_ne, ↓reduceIte]
    prog_steps_block; prog_ext_call! (cloneExt_shim (pl := pl) (heap := heap) (block := block) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq)) => _; prog_steps_block
    prog_ext_call! (cloneExt_inner (pl := pl) (heap := heap) (block := block) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq) pa sa) => oM
    · exact alloc_u8_pure_v5 innerPhys innerSlots (by omega) hmmMax (by dsimp only [vecU8Cost] at hpa; simp only [hm0', ↓reduceIte] at hpa; omega) (by dsimp only [vecU8Cost] at hsa; simp only [hm0', ↓reduceIte] at hsa; omega)
    change BitVec 64 at oM; refine elim_pure_left_sep fun ⟨homNe', _, _, homBnd'⟩ => ?_; prog_steps_block; prog_branch; prog_steps_block
    prog_ext_call! (cloneExt_memcpy (pl := pl) (heap := heap) (block := block) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq) mk.macKey) => r0
    · rw [ofNat64_toNat (by omega)] at homBnd'; exact memcpy_u8_pure hmmMax homBnd' (by omega)
    change BitVec 64 at r0; refine elim_pure_left_sep fun _ => ?_; rw [ofNat64_toNat (by omega)] at homBnd' ⊢; prog_steps_block; dsimp only [Val.encodeLE, ptsToU64, ptsToU32]
    have hcp := clonedVecParts_nonempty (block := block) (outBuf := oM) hm0' (by omega) homNe' homBnd'
    by_cases hi0 : mk.iv.length = 0 <;> (first | simp only [hi0] | have hne := ofNat64_ne_zero hi0 (by omega))
    all_goals (prog_branch; have hk := hiv oM r0 (BitVec.ofNat 64 mk.cipherKey.length); simp only [vecU8Cost, hm0', hi0, ↓reduceIte] at hk ⊢; refine Entails.trans ?_ hk; dsimp only [srcVecBuf, ptsToU64, ptsToU32]; simp only [hcm_ne, ↓reduceIte]; sep_rw [hcp]; sep_perm)

private theorem clone_mk_cipher {outMksBuf srcElem bc : BitVec 64} {mk : ProtoMessageKeyData}
    {cc pa sa remLen off104 : Nat} {x0L x21L : BitVec 64} {Frame : SepProp}
    (hmcMax : mk.cipherKey.length ≤ MAX_MALLOC_REQ) (hmmMax : mk.macKey.length ≤ MAX_MALLOC_REQ)
    (hlec : mk.cipherKey.length ≤ cc) (hbndc : bc.toNat + cc ≤ 2 ^ 64) (hpa : vecU8Cost innerPhys mk.cipherKey ≤ pa) (hsa : vecU8Cost innerSlots mk.cipherKey ≤ sa)
    (hmac : ∀ oC x0m x21m,
      (ptsToU64 (ab 0 + 104#64) .full oC ∗ ptsToU64 (srcElem + 8#64) dq bc ∗ ptsToU64 (srcElem + 16#64) dq (BitVec.ofNat 64 mk.cipherKey.length) ∗
       ptsToU64 (srcElem + 40#64) dq (BitVec.ofNat 64 mk.macKey.length) ∗ ptsToU32 (srcElem + 96#64) dq mk.index ∗ srcVecBuf srcBlock dq cc bc mk.cipherKey ∗
       ClonedVecParts block oC mk.cipherKey ∗ heap (pa - vecU8Cost innerPhys mk.cipherKey) (sa - vecU8Cost innerSlots mk.cipherKey) ∗ Frame) ⊢
      (cloneCtx onExit pl heap block srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab).wpBlk
        (if mk.macKey.length = 0 then 26 else 20)
        (if mk.macKey.length = 0 then
          [.int .w64 x0m, .int .w64 outMksBuf, .int .w64 srcElem, .int .w64 (ab 0 + 112#64), .int .w64 (BitVec.ofNat 64 mk.cipherKey.length),
           .int .w64 (BitVec.zeroExtend 64 mk.index), .int .w64 (BitVec.ofNat 64 mk.macKey.length), .int .w64 (BitVec.ofNat 64 remLen), .int .w64 (BitVec.ofNat 64 off104)]
         else
          [.int .w64 outMksBuf, .int .w64 x21m, .int .w64 srcElem, .int .w64 (ab 0 + 112#64), .int .w64 (BitVec.ofNat 64 mk.cipherKey.length),
           .int .w64 (BitVec.zeroExtend 64 mk.index), .int .w64 (BitVec.ofNat 64 mk.macKey.length), .int .w64 (BitVec.ofNat 64 remLen), .int .w64 (BitVec.ofNat 64 off104)])) :
    (ptsToUninit (ab 0 + 104#64) 8 ∗ ptsToU64 (srcElem + 8#64) dq bc ∗ ptsToU64 (srcElem + 16#64) dq (BitVec.ofNat 64 mk.cipherKey.length) ∗
     ptsToU64 (srcElem + 40#64) dq (BitVec.ofNat 64 mk.macKey.length) ∗ ptsToU32 (srcElem + 96#64) dq mk.index ∗ srcVecBuf srcBlock dq cc bc mk.cipherKey ∗ heap pa sa ∗ Frame) ⊢
    (cloneCtx onExit pl heap block srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab).wpBlk 17
      [.int .w64 x0L, .int .w64 outMksBuf, .int .w64 x21L, .int .w64 srcElem, .int .w64 (ab 0 + 112#64), .int .w64 (BitVec.ofNat 64 remLen), .int .w64 (BitVec.ofNat 64 off104)] := by
  have hlt63 := max_malloc_req_lt_pow63; prog_steps_block
  by_cases hc0 : mk.cipherKey.length = 0
  · simp only [hc0]; prog_branch
    have hce : emp ⊢ ClonedVecParts block 1#64 mk.cipherKey := (List.eq_nil_of_length_eq_zero hc0) ▸ clonedVecParts_empty block
    prog_steps_block; dsimp only [Val.encodeLE, ptsToU64]
    by_cases hm0' : mk.macKey.length = 0 <;> (first | simp only [hm0'] | have hne := ofNat64_ne_zero hm0' (by omega))
    all_goals (prog_branch; have hk := hmac 1#64 x0L x21L; simp only [vecU8Cost, hc0, hm0', ↓reduceIte, Nat.sub_zero] at hk ⊢; refine Entails.trans ?_ hk; dsimp only [ptsToU64]; rw [← emp_sepConj (heap pa sa)]; sep_rw [hce]; sep_perm)
  · have hneC := ofNat64_ne_zero hc0 (by omega); prog_branch
    have hcc_ne : cc ≠ 0 := by omega
    dsimp only [srcVecBuf]; simp only [hcc_ne, ↓reduceIte]
    prog_steps_block; prog_ext_call! (cloneExt_shim (pl := pl) (heap := heap) (block := block) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq)) => _; prog_steps_block
    prog_ext_call! (cloneExt_inner (pl := pl) (heap := heap) (block := block) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq) pa sa) => oC
    · exact alloc_u8_pure_v5 innerPhys innerSlots (by omega) hmcMax (by dsimp only [vecU8Cost] at hpa; simp only [hc0, ↓reduceIte] at hpa; omega) (by dsimp only [vecU8Cost] at hsa; simp only [hc0, ↓reduceIte] at hsa; omega)
    change BitVec 64 at oC; refine elim_pure_left_sep fun ⟨hocNe, _, _, hocBnd⟩ => ?_; prog_steps_block; prog_branch; prog_steps_block
    prog_ext_call! (cloneExt_memcpy (pl := pl) (heap := heap) (block := block) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq) mk.cipherKey) => r0
    · rw [ofNat64_toNat (by omega)] at hocBnd; exact memcpy_u8_pure hmcMax hocBnd (by omega)
    change BitVec 64 at r0; refine elim_pure_left_sep fun _ => ?_; rw [ofNat64_toNat (by omega)] at hocBnd ⊢; prog_steps_block; dsimp only [Val.encodeLE, ptsToU64]
    have hcp := clonedVecParts_nonempty (block := block) (outBuf := oC) hc0 (by omega) hocNe hocBnd
    by_cases hm0' : mk.macKey.length = 0 <;> (first | simp only [hm0'] | have hne := ofNat64_ne_zero hm0' (by omega))
    all_goals (prog_branch; have hk := hmac oC r0 x21L; simp only [vecU8Cost, hc0, hm0', ↓reduceIte] at hk ⊢; refine Entails.trans ?_ hk; dsimp only [srcVecBuf, ptsToU64]; simp only [hcc_ne, ↓reduceIte]; sep_rw [hcp]; sep_perm)

private theorem clone_mk_loop {outMksBuf b3 : BitVec 64}
    (hmks104Max : 104 * ch.messageKeys.length ≤ MAX_MALLOC_REQ)
    (homBnd : outMksBuf.toNat + 104 * ch.messageKeys.length ≤ 2 ^ 64)
    (rem : List ProtoMessageKeyData) (done paL saL : Nat) (x0L x21L : BitVec 64) (Frame : SepProp)
    (hsum : done + rem.length = ch.messageKeys.length)
    (hmkBnd : ∀ mk ∈ rem, ProtoMessageKeyCloneBounded mk)
    (hpaL : mkSliceCost innerPhys rem ≤ paL) (hsaL : mkSliceCost innerSlots rem ≤ saL)
    (hpF : paL - mkSliceCost innerPhys rem = physAvail - chainCost outerPhys innerPhys ch)
    (hsF : saL - mkSliceCost innerSlots rem = slotsAvail - chainCost outerSlots innerSlots ch)
    (hcont : ∀ x0e,
      (ptsToU64 (ab 0 + 72#64) .full outMksBuf ∗ ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (104 * ch.messageKeys.length)) ∗
       ptsToUninit (ab 0 + 88#64) 8 ∗ ptsToUninit (ab 0 + 100#64) 4 ∗ ptsToUninit (ab 0 + 104#64) 8 ∗
       ProtoMessageKeySliceOwn block (outMksBuf + BitVec.ofNat 64 (104 * done)) .full rem ∗
       ProtoMessageKeySliceOwn srcBlock (b3 + BitVec.ofNat 64 (104 * done)) dq rem ∗
       heap (physAvail - chainCost outerPhys innerPhys ch) (slotsAvail - chainCost outerSlots innerSlots ch) ∗ Frame) ⊢
      (cloneCtx onExit pl heap block srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab).wpBlk 30
        [.int .w64 x0e, .int .w64 outMksBuf, .int .w64 (ab 0 + 112#64)]) :
    (ptsToU64 (ab 0 + 72#64) .full outMksBuf ∗ ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (104 * ch.messageKeys.length)) ∗
     ptsToUninit (ab 0 + 88#64) 8 ∗ ptsToUninit (ab 0 + 100#64) 4 ∗ ptsToUninit (ab 0 + 104#64) 8 ∗
     ptsToUninit (outMksBuf + BitVec.ofNat 64 (104 * done)) (104 * rem.length) ∗
     ProtoMessageKeySliceOwn srcBlock (b3 + BitVec.ofNat 64 (104 * done)) dq rem ∗ heap paL saL ∗ Frame) ⊢
    (cloneCtx onExit pl heap block srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab).wpBlk 16
      [.int .w64 x0L, .int .w64 outMksBuf, .int .w64 x21L,
       .int .w64 (b3 + BitVec.ofNat 64 (104 * done)), .int .w64 (ab 0 + 112#64),
       .int .w64 (BitVec.ofNat 64 rem.length), .int .w64 (BitVec.ofNat 64 (104 * done))] := by
  have hlt63 := max_malloc_req_lt_pow63
  let LoopHdr : SepProp := ptsToU64 (ab 0 + 72#64) .full outMksBuf ∗ ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (104 * ch.messageKeys.length))
  induction rem generalizing done paL saL x0L x21L Frame with
  | nil =>
    simp only [List.length_nil, Nat.add_zero, Nat.mul_zero, mkSliceCost, Nat.sub_zero, ProtoMessageKeySliceOwn, ptsToUninit_zero] at hsum hpF hsF hcont ⊢
    subst hpF hsF; prog_steps_block
    rw [hsum]; simp only [beq_self_eq_true, ↓reduceIte]
    exact Entails.trans (by sep_perm) (hcont x0L)
  | cons mk tl ih =>
    have ⟨hmcMax, hmmMax, hmiMax, hmsMax⟩ := hmkBnd mk List.mem_cons_self
    have htlBnd : ∀ m ∈ tl, ProtoMessageKeyCloneBounded m := fun m hm => hmkBnd m (List.mem_cons_of_mem _ hm)
    dsimp only [mkSliceCost, mkCost] at hpaL hsaL hpF hsF
    let paM1 := paL - vecU8Cost innerPhys mk.cipherKey; let saM1 := saL - vecU8Cost innerSlots mk.cipherKey
    let paM2 := paM1 - vecU8Cost innerPhys mk.macKey; let saM2 := saM1 - vecU8Cost innerSlots mk.macKey
    let paM3 := paM2 - vecU8Cost innerPhys mk.iv; let saM3 := saM2 - vecU8Cost innerSlots mk.iv
    let paM4 := paM3 - vecU8Cost innerPhys mk.seed; let saM4 := saM3 - vecU8Cost innerSlots mk.seed
    have hstep_off : ∀ p : BitVec 64, (p + BitVec.ofNat 64 (104 * done)) + 104#64 = p + BitVec.ofNat 64 (104 * (done + 1)) := by
      intro p; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add, Nat.add_comm]
    let srcElem := b3 + BitVec.ofNat 64 (104 * done); let outElem := outMksBuf + BitVec.ofNat 64 (104 * done)
    prog_steps_block
    have hne_off : BitVec.ofNat 64 (104 * ch.messageKeys.length) ≠ BitVec.ofNat 64 (104 * done) :=
      ofNat64_ne_of_ne (by simp at hsum; omega) (by omega) (by simp at hsum; omega)
    prog_branch
    ipm enter as [h72, h80, h88, h100, h104, houtU, hsrcSlice, hhp, hfr]
    ipm ctx unfold [ProtoMessageKeySliceOwn, ProtoMessageKeyOwn, RustVecU8Own]
    ipm have [exists mkPad4, [pure hmkP,
      exists cc, exists bc, [pure hccP, hvc],
      exists cm, exists bm, [pure hcmP, hvm],
      exists ci, exists bi, [pure hciP, hvi],
      exists cs, exists bs, [pure hcsP, hvs],
      hidx, hpadSrc], htlSlice] from hyp hsrcSlice
    rcases hmkP with ⟨hmk104, hmkPad4⟩
    rcases hccP with ⟨hsc24, hlec, hcc63, hnec, hbndc⟩
    rcases hcmP with ⟨hsm24, hlem, hcm63, hnem, hbndm⟩
    rcases hciP with ⟨hsi24, hlei, hci63, hnei, hbndi⟩
    rcases hcsP with ⟨hss24, hles, hcs63, hnes, hbnds⟩
    ipm exit
    have hadd (a b : BitVec 64) : srcElem + a + b = srcElem + (a + b) := BitVec.add_assoc _ _ _
    rw [hadd 24#64 8#64, hadd 24#64 16#64, hadd 48#64 8#64, hadd 48#64 16#64, hadd 72#64 8#64, hadd 72#64 16#64]
    simp only [BitVec.reduceAdd]
    let SrcRest : SepProp :=
      ptsToU64 srcElem dq (BitVec.ofNat 64 cc) ∗ ptsToU64 (srcElem + 8#64) dq bc ∗ ptsToU64 (srcElem + 16#64) dq (BitVec.ofNat 64 mk.cipherKey.length) ∗ srcVecBuf srcBlock dq cc bc mk.cipherKey ∗
      ptsToU64 (srcElem + 24#64) dq (BitVec.ofNat 64 cm) ∗ ptsToU64 (srcElem + 40#64) dq (BitVec.ofNat 64 mk.macKey.length) ∗
      ptsToU64 (srcElem + 48#64) dq (BitVec.ofNat 64 ci) ∗ ptsToU64 (srcElem + 72#64) dq (BitVec.ofNat 64 cs) ∗ ptsToU32 (srcElem + 96#64) dq mk.index ∗ ptsTo (srcElem + 100#64) dq mkPad4
    let SrcMk : SepProp :=
      SrcRest ∗ ptsToU64 (srcElem + 32#64) dq bm ∗ srcVecBuf srcBlock dq cm bm mk.macKey ∗ ptsToU64 (srcElem + 56#64) dq bi ∗
      ptsToU64 (srcElem + 64#64) dq (BitVec.ofNat 64 mk.iv.length) ∗ srcVecBuf srcBlock dq ci bi mk.iv ∗ ptsToU64 (srcElem + 80#64) dq bs ∗
      ptsToU64 (srcElem + 88#64) dq (BitVec.ofNat 64 mk.seed.length) ∗ srcVecBuf srcBlock dq cs bs mk.seed
    have hpackMk : SrcMk ⊢ ProtoMessageKeyOwn srcBlock srcElem dq mk := by
      dsimp only [SrcMk, SrcRest, srcVecBuf, ProtoMessageKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ mkPad4)
      rw [pure_eq_emp ⟨hmk104, hmkPad4⟩, emp_sepConj]
      have p1 := pack_rustVecU8Src (block := srcBlock) (ptr := srcElem) (bufPtr := bc) (dq := dq) (cap := cc) (bs := mk.cipherKey) ⟨hsc24, hlec, hcc63, hnec, hbndc⟩
      have p2 := pack_rustVecU8Src (block := srcBlock) (ptr := srcElem + 24#64) (bufPtr := bm) (dq := dq) (cap := cm) (bs := mk.macKey) ⟨hsm24, hlem, hcm63, hnem, hbndm⟩
      have p3 := pack_rustVecU8Src (block := srcBlock) (ptr := srcElem + 48#64) (bufPtr := bi) (dq := dq) (cap := ci) (bs := mk.iv) ⟨hsi24, hlei, hci63, hnei, hbndi⟩
      have p4 := pack_rustVecU8Src (block := srcBlock) (ptr := srcElem + 72#64) (bufPtr := bs) (dq := dq) (cap := cs) (bs := mk.seed) ⟨hss24, hles, hcs63, hnes, hbnds⟩
      rw [hadd 24#64 8#64, hadd 24#64 16#64] at p2; rw [hadd 48#64 8#64, hadd 48#64 16#64] at p3; rw [hadd 72#64 8#64, hadd 72#64 16#64] at p4
      simp only [BitVec.reduceAdd] at p2 p3 p4; sep_rw [p1, p2, p3, p4]; sep_perm
    let Fcip : SepProp :=
      LoopHdr ∗ ptsToUninit (ab 0 + 88#64) 8 ∗ ptsToUninit (ab 0 + 100#64) 4 ∗ ptsToUninit outElem (104 * (mk :: tl).length) ∗
      ptsToU64 srcElem dq (BitVec.ofNat 64 cc) ∗ ptsToU64 (srcElem + 24#64) dq (BitVec.ofNat 64 cm) ∗ ptsToU64 (srcElem + 32#64) dq bm ∗ srcVecBuf srcBlock dq cm bm mk.macKey ∗
      ptsToU64 (srcElem + 48#64) dq (BitVec.ofNat 64 ci) ∗ ptsToU64 (srcElem + 56#64) dq bi ∗ ptsToU64 (srcElem + 64#64) dq (BitVec.ofNat 64 mk.iv.length) ∗ srcVecBuf srcBlock dq ci bi mk.iv ∗
      ptsToU64 (srcElem + 72#64) dq (BitVec.ofNat 64 cs) ∗ ptsToU64 (srcElem + 80#64) dq bs ∗ ptsToU64 (srcElem + 88#64) dq (BitVec.ofNat 64 mk.seed.length) ∗ srcVecBuf srcBlock dq cs bs mk.seed ∗
      ptsTo (srcElem + 100#64) dq mkPad4 ∗ ProtoMessageKeySliceOwn srcBlock (srcElem + 104#64) dq tl ∗ Frame
    refine Entails.trans (by dsimp only [Fcip, LoopHdr, srcVecBuf, srcElem, outElem]; sep_perm)
      (clone_mk_cipher (pa := paL) (sa := saL) (Frame := Fcip) hmcMax hmmMax hlec hbndc (by omega) (by omega) fun oC x0m x21m => by
      let Fmac : SepProp :=
        LoopHdr ∗ ptsToU64 (ab 0 + 104#64) .full oC ∗ ptsToUninit outElem (104 * (mk :: tl).length) ∗ ClonedVecParts block oC mk.cipherKey ∗
        SrcRest ∗ ptsToU64 (srcElem + 56#64) dq bi ∗ srcVecBuf srcBlock dq ci bi mk.iv ∗ ptsToU64 (srcElem + 80#64) dq bs ∗
        ptsToU64 (srcElem + 88#64) dq (BitVec.ofNat 64 mk.seed.length) ∗ srcVecBuf srcBlock dq cs bs mk.seed ∗ ProtoMessageKeySliceOwn srcBlock (srcElem + 104#64) dq tl ∗ Frame
      refine Entails.trans (by dsimp only [Fcip, Fmac, SrcRest, paM1, saM1]; sep_perm)
        (clone_mk_mac (pa := paM1) (sa := saM1) (Frame := Fmac) hmmMax hmiMax hlem hbndm (by dsimp only [paM1]; omega) (by dsimp only [saM1]; omega) fun oM x0i x22i => by
        let Fiv : SepProp :=
          LoopHdr ∗ ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 mk.cipherKey.length) ∗ ptsToU32 (ab 0 + 100#64) .full mk.index ∗ ptsToU64 (ab 0 + 104#64) .full oC ∗
          ptsToUninit outElem (104 * (mk :: tl).length) ∗ ClonedVecParts block oC mk.cipherKey ∗ ClonedVecParts block oM mk.macKey ∗ SrcRest ∗
          ptsToU64 (srcElem + 32#64) dq bm ∗ ptsToU64 (srcElem + 64#64) dq (BitVec.ofNat 64 mk.iv.length) ∗ srcVecBuf srcBlock dq cm bm mk.macKey ∗
          ptsToU64 (srcElem + 80#64) dq bs ∗ srcVecBuf srcBlock dq cs bs mk.seed ∗ ProtoMessageKeySliceOwn srcBlock (srcElem + 104#64) dq tl ∗ Frame
        refine Entails.trans (by dsimp only [Fmac, Fiv]; sep_perm)
          (clone_mk_iv (pa := paM2) (sa := saM2) (Frame := Fiv) hmiMax hmsMax hlei hbndi (by dsimp only [paM2, paM1]; omega) (by dsimp only [saM2, saM1]; omega) fun oI x0s x22s => by
          let Fseed : SepProp :=
            ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (104 * ch.messageKeys.length)) ∗ ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 mk.cipherKey.length) ∗
            ptsToU32 (ab 0 + 100#64) .full mk.index ∗ ptsToU64 (ab 0 + 104#64) .full oC ∗ ptsToUninit outElem (104 * (mk :: tl).length) ∗
            ClonedVecParts block oC mk.cipherKey ∗ ClonedVecParts block oM mk.macKey ∗ ClonedVecParts block oI mk.iv ∗ SrcRest ∗
            ptsToU64 (srcElem + 32#64) dq bm ∗ srcVecBuf srcBlock dq cm bm mk.macKey ∗ ptsToU64 (srcElem + 56#64) dq bi ∗
            ptsToU64 (srcElem + 64#64) dq (BitVec.ofNat 64 mk.iv.length) ∗ srcVecBuf srcBlock dq ci bi mk.iv ∗ ptsToU64 (srcElem + 88#64) dq (BitVec.ofNat 64 mk.seed.length) ∗
            ProtoMessageKeySliceOwn srcBlock (srcElem + 104#64) dq tl ∗ Frame
          refine Entails.trans (by dsimp only [Fiv, Fseed, LoopHdr]; sep_perm)
            (clone_mk_seed (pa := paM3) (sa := saM3) (Frame := Fseed) hmsMax hles hbnds (by dsimp only [paM3, paM2, paM1]; omega) (by dsimp only [saM3, saM2, saM1]; omega) fun oS x0_15 =>
            Entails.trans (by dsimp only [Fseed, LoopHdr, SrcMk, paM4, paM3, paM2, paM1, saM4, saM3, saM2, saM1]; sep_perm)
              (clone_mk_blk15 (LoopHdr := LoopHdr) (Frame := Frame) (paM4 := paM4) (saM4 := saM4) hsum hmks104Max homBnd hpackMk oC oM oI oS x0_15
                (fun hnil => by
                  subst hnil
                  have hp4 : paM4 = physAvail - chainCost outerPhys innerPhys ch := by simp [paM4, paM3, paM2, paM1, mkSliceCost] at hpF ⊢; omega
                  have hs4 : saM4 = slotsAvail - chainCost outerSlots innerSlots ch := by simp [saM4, saM3, saM2, saM1, mkSliceCost] at hsF ⊢; omega
                  rw [hp4, hs4]; exact Entails.trans (by dsimp only [LoopHdr]; sep_perm) (hcont x0_15))
                (fun _ =>
                  Entails.trans (by dsimp only [LoopHdr]; sep_perm)
                    (ih (done + 1) paM4 saM4 x0_15 oM (ProtoMessageKeyOwn block outElem .full mk ∗ ProtoMessageKeyOwn srcBlock srcElem dq mk ∗ Frame)
                      (by simp at hsum; omega) htlBnd (by dsimp only [paM4, paM3, paM2, paM1]; omega) (by dsimp only [saM4, saM3, saM2, saM1]; omega)
                      (by dsimp only [paM4, paM3, paM2, paM1]; omega) (by dsimp only [saM4, saM3, saM2, saM1]; omega)
                      (fun x0e => Entails.trans (by dsimp only [ProtoMessageKeySliceOwn, outElem, srcElem]; rw [hstep_off outMksBuf, hstep_off b3]; sep_perm) (hcont x0e)))))))))

private theorem clone_blk_mks {c1 c2 c3 : Nat} {b1 b2 b3 : BitVec 64}
    (habBnd : (ab 0).toNat + 112 ≤ 2 ^ 64) (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hmks104Max : 104 * ch.messageKeys.length ≤ MAX_MALLOC_REQ)
    (hmksAll : ∀ mk ∈ ch.messageKeys, ProtoMessageKeyCloneBounded mk)
    (hpa0 : chainCost outerPhys innerPhys ch ≤ physAvail) (hsa0 : chainCost outerSlots innerSlots ch ≤ slotsAvail)
    (hle3 : ch.messageKeys.length ≤ c3)
    (hpackSrc : srcChainAll srcBlock srcPtr dq ch c1 b1 c2 b2 c3 b3 ⊢ ProtoChainOwn srcBlock srcPtr dq ch)
    (o1 o2 oCk wCap wIdx x0d : BitVec 64) :
    (ptsToUninit sretPtr 104 ∗ ptsToUninit (ab 0) 64 ∗
     ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗ ptsToUninit (ab 0 + 72#64) 40 ∗
     ClonedVecParts block o1 ch.senderRatchetKey ∗ ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗
     ClonedOptCkParts block wCap oCk (wIdx.truncate 32) ch.chainKey ∗
     srcChainAll srcBlock srcPtr dq ch c1 b1 c2 b2 c3 b3 ∗
     heap (physAvail - vecU8Cost outerPhys ch.senderRatchetKey - vecU8Cost outerPhys ch.senderRatchetKeyPrivate - optCkCost outerPhys ch.chainKey)
          (slotsAvail - vecU8Cost outerSlots ch.senderRatchetKey - vecU8Cost outerSlots ch.senderRatchetKeyPrivate - optCkCost outerSlots ch.chainKey)) ⊢
    (cloneCtx onExit pl heap block srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab).wpBlk
      (if ch.messageKeys.length = 0 then 32 else 12)
      (if ch.messageKeys.length = 0 then
        [.int .w64 x0d, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKey.length),
         .int .w64 (ab 0 + 112#64), .int .w64 o1, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length),
         .int .w64 o2, .int .w64 wCap, .int .w64 wIdx, .int .w64 oCk]
       else
        [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKey.length), .int .w64 srcPtr,
         .int .w64 (ab 0 + 112#64), .int .w64 o1, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length),
         .int .w64 o2, .int .w64 wCap, .int .w64 (BitVec.ofNat 64 ch.messageKeys.length),
         .int .w64 wIdx, .int .w64 oCk]) := by
  have hlt63 := max_malloc_req_lt_pow63
  let pa3 := physAvail - vecU8Cost outerPhys ch.senderRatchetKey - vecU8Cost outerPhys ch.senderRatchetKeyPrivate - optCkCost outerPhys ch.chainKey
  let sa3 := slotsAvail - vecU8Cost outerSlots ch.senderRatchetKey - vecU8Cost outerSlots ch.senderRatchetKeyPrivate - optCkCost outerSlots ch.chainKey
  by_cases hm0 : ch.messageKeys.length = 0
  · simp only [hm0, ↓reduceIte]
    have hmnil : ch.messageKeys = [] := List.eq_nil_of_length_eq_zero hm0
    have hpf : physAvail - chainCost outerPhys innerPhys ch = pa3 := by dsimp only [pa3, chainCost, vecMkCost]; simp only [hm0, ↓reduceIte]; omega
    have hsf : slotsAvail - chainCost outerSlots innerSlots ch = sa3 := by dsimp only [sa3, chainCost, vecMkCost]; simp only [hm0, ↓reduceIte]; omega
    have hcm : emp ⊢ ClonedVecMkParts block 8#64 ch.messageKeys := by
      rw [hmnil]; dsimp only [ClonedVecMkParts]
      rw [pure_eq_emp ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, emp_sepConj]
      simp only [List.length_nil, ↓reduceIte]; exact Entails.rfl
    prog_steps_block
    have hRec0 : ((ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 72#64) 40) ∗ ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length)) ⊢ |==> ptsToUninit (ab 0) 112 := by
      ipm enter as [[h0, h72], h64]; ipm update h64' consuming h64 by ProofLib.Arm64.V5.ptsToU64_to_uninit; ipm update intro; ipm exit
      rw [ptsToUninit_add (addr := ab 0) (m := 64) (n := 48) (by decide +kernel), ptsToUninit_add (addr := ab 0 + 64#64) (m := 8) (n := 40) (by decide +kernel)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
    refine Entails.trans ?_ (clone_blk33 habBnd hsret104 o1 o2 oCk wCap wIdx 8#64 x0d _ hRec0)
    rw [hpf, hsf, ← emp_sepConj (heap pa3 sa3)]; sep_rw [hpackSrc, hcm]; simp only [hm0]; sep_perm
  · simp only [hm0, ↓reduceIte]; have hc3_ne : c3 ≠ 0 := by omega
    prog_alloca_split (ab 0) into [8, 4, 4, 8, 8, 8, 8, 8, 8]; prog_alloca_split (ab 0 + 72#64) into [8, 8, 8, 4, 4, 8]
    dsimp only [srcChainAll]; simp only [hc3_ne, ↓reduceIte]
    prog_steps_block; prog_ext_call! (cloneExt_shim (pl := pl) (heap := heap) (block := block) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq)) => _; prog_steps_block
    prog_ext_call! (cloneExt_outer (pl := pl) (heap := heap) (block := block) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq) pa3 sa3) => outMksBuf
    · rw [mul_104_bv_v5 (by omega), ofNat64_toNat (by omega)]
      exact ⟨by omega, hmks104Max, by decide +kernel, by change 8 ≤ _; omega,
        by dsimp only [pa3, chainCost, vecMkCost] at hpa0 ⊢; simp only [hm0, ↓reduceIte] at hpa0 ⊢; omega,
        by dsimp only [sa3, chainCost, vecMkCost] at hsa0 ⊢; simp only [hm0, ↓reduceIte] at hsa0 ⊢; omega⟩
    rw [mul_104_bv_v5 (by omega), ofNat64_toNat (by omega)]
    change BitVec 64 at outMksBuf
    refine elim_pure_left_sep fun ⟨homNe, homAl16, _, homBnd⟩ => ?_
    prog_steps_block; prog_branch; prog_steps_block
    rw [mul_104_bv_v5 (by omega)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have homAl8 : outMksBuf.toNat % 8 = 0 := by omega
    let Spill : SepProp :=
      ptsToUninit sretPtr 104 ∗ ptsToU64 (ab 0) .full oCk ∗ ptsToUninit (ab 0 + 8#64) 4 ∗ ptsToU32 (ab 0 + 12#64) .full (wIdx.truncate 32) ∗
      ptsToU64 (ab 0 + 16#64) .full wCap ∗ ptsToU64 (ab 0 + 24#64) .full o2 ∗ ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
      ptsToU64 (ab 0 + 40#64) .full o1 ∗ ptsToU64 (ab 0 + 48#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗ ptsToU64 (ab 0 + 56#64) .full sretPtr ∗
      ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗ ptsToUninit (ab 0 + 96#64) 4 ∗ ClonedVecParts block o1 ch.senderRatchetKey ∗
      ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗ ClonedOptCkParts block wCap oCk (wIdx.truncate 32) ch.chainKey ∗ block outMksBuf (104 * ch.messageKeys.length) ∗
      srcChain12 srcBlock srcPtr dq ch c1 b1 c2 b2 ∗ ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcPtr + 56#64) dq b3 ∗
      ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗ (if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3) else emp) ∗
      OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey
    have hblk30 : ∀ x0e : BitVec 64,
        (ptsToU64 (ab 0 + 72#64) .full outMksBuf ∗ ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (104 * ch.messageKeys.length)) ∗
         ptsToUninit (ab 0 + 88#64) 8 ∗ ptsToUninit (ab 0 + 100#64) 4 ∗ ptsToUninit (ab 0 + 104#64) 8 ∗
         ProtoMessageKeySliceOwn block outMksBuf .full ch.messageKeys ∗ ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗
         heap (physAvail - chainCost outerPhys innerPhys ch) (slotsAvail - chainCost outerSlots innerSlots ch) ∗ Spill) ⊢
        (cloneCtx onExit pl heap block srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab).wpBlk 30 [.int .w64 x0e, .int .w64 outMksBuf, .int .w64 (ab 0 + 112#64)] := by
      intro x0e; dsimp only [Spill]; prog_steps_block
      have hcm : (ProtoMessageKeySliceOwn block outMksBuf .full ch.messageKeys ∗ block outMksBuf (104 * ch.messageKeys.length)) ⊢ ClonedVecMkParts block outMksBuf ch.messageKeys := by
        dsimp only [ClonedVecMkParts]; rw [pure_eq_emp ⟨by omega, by omega, homNe, homAl8, homBnd⟩, emp_sepConj]; simp only [hm0, ↓reduceIte]; exact Entails.rfl
      have hsrc_re : (srcChain12 srcBlock srcPtr dq ch c1 b1 c2 b2 ∗ ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcPtr + 56#64) dq b3 ∗ ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗ ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗ (if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3) else emp) ∗ OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey) ⊢ ProtoChainOwn srcBlock srcPtr dq ch := by
        refine Entails.trans ?_ hpackSrc; dsimp only [srcChainAll]; simp only [hc3_ne, ↓reduceIte]; sep_perm
      have hRecFull := reclaim_ab0_full (ab 0) oCk wCap o2 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) o1 (BitVec.ofNat 64 ch.senderRatchetKey.length) sretPtr (BitVec.ofNat 64 ch.messageKeys.length) outMksBuf (BitVec.ofNat 64 (104 * ch.messageKeys.length)) (wIdx.truncate 32)
      let Ab30 : SepProp :=
        ptsToU64 (ab 0) .full oCk ∗ ptsToUninit (ab 0 + 8#64) 4 ∗ ptsToU32 (ab 0 + 12#64) .full (wIdx.truncate 32) ∗ ptsToU64 (ab 0 + 16#64) .full wCap ∗
        ptsToU64 (ab 0 + 24#64) .full o2 ∗ ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗ ptsToU64 (ab 0 + 40#64) .full o1 ∗
        ptsToU64 (ab 0 + 48#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗ ptsToU64 (ab 0 + 56#64) .full sretPtr ∗ ptsToU64 (ab 0 + 72#64) .full outMksBuf ∗
        ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (104 * ch.messageKeys.length)) ∗ ptsToUninit (ab 0 + 88#64) 8 ∗ ptsToUninit (ab 0 + 96#64) 4 ∗ ptsToUninit (ab 0 + 100#64) 4 ∗ ptsToUninit (ab 0 + 104#64) 8
      refine Entails.trans ?_ (clone_blk33 habBnd hsret104 o1 o2 oCk wCap (BitVec.zeroExtend 64 (wIdx.truncate 32)) outMksBuf x0e Ab30 (Entails.trans (by dsimp only [Ab30]; sep_perm) hRecFull))
      dsimp only [Ab30]; rw [ze64_trunc32]; sep_rw [hcm, hsrc_re]; sep_perm
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 (104 * 0) from rfl, show b3 = b3 + BitVec.ofNat 64 (104 * 0) by simp]
    refine Entails.trans ?_ (clone_mk_loop hmks104Max homBnd ch.messageKeys 0 (pa3 - outerPhys (104 * ch.messageKeys.length)) (sa3 - outerSlots (104 * ch.messageKeys.length))
      outMksBuf (BitVec.ofNat 64 ch.senderRatchetKey.length) Spill (Nat.zero_add _) hmksAll
      (by dsimp only [pa3, chainCost, vecMkCost] at hpa0 ⊢; simp only [hm0, ↓reduceIte] at hpa0 ⊢; omega)
      (by dsimp only [sa3, chainCost, vecMkCost] at hsa0 ⊢; simp only [hm0, ↓reduceIte] at hsa0 ⊢; omega)
      (by dsimp only [pa3, chainCost, vecMkCost]; simp only [hm0, ↓reduceIte]; omega)
      (by dsimp only [sa3, chainCost, vecMkCost]; simp only [hm0, ↓reduceIte]; omega)
      (fun x0e => Entails.trans (by simp only [Nat.mul_zero, BitVec.add_zero]; sep_perm) (hblk30 x0e)))
    dsimp only [Spill]; simp only [Nat.mul_zero, BitVec.add_zero]; sep_perm

private theorem clone_blk_ck {c1 c2 c3 : Nat} {b1 b2 b3 : BitVec 64}
    (habBnd : (ab 0).toNat + 112 ≤ 2 ^ 64) (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hchBnd : ProtoChainCloneBounded ch) (hpa0 : chainCost outerPhys innerPhys ch ≤ physAvail)
    (hsa0 : chainCost outerSlots innerSlots ch ≤ slotsAvail) (hle3 : ch.messageKeys.length ≤ c3)
    (hpackSrc : srcChainAll srcBlock srcPtr dq ch c1 b1 c2 b2 c3 b3 ⊢ ProtoChainOwn srcBlock srcPtr dq ch)
    (o1 o2 x0p : BitVec 64) :
    (ptsToUninit sretPtr 104 ∗ ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 40 ∗
     ClonedVecParts block o1 ch.senderRatchetKey ∗ ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗
     srcChainAll srcBlock srcPtr dq ch c1 b1 c2 b2 c3 b3 ∗
     heap (physAvail - vecU8Cost outerPhys ch.senderRatchetKey - vecU8Cost outerPhys ch.senderRatchetKeyPrivate)
          (slotsAvail - vecU8Cost outerSlots ch.senderRatchetKey - vecU8Cost outerSlots ch.senderRatchetKeyPrivate)) ⊢
    (cloneCtx onExit pl heap block srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab).wpBlk
      (if ch.chainKey.isNone then 11 else 5)
      [.int .w64 x0p, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKey.length), .int .w64 srcPtr,
       .int .w64 (ab 0 + 112#64), .int .w64 o1, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length), .int .w64 o2] := by
  have hlt63 := max_malloc_req_lt_pow63
  have ⟨_, _, hckBnd, hmks104Max, hmksAll⟩ := hchBnd
  have hMks := @clone_blk_mks onExit pl heap block srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab c1 c2 c3 b1 b2 b3 habBnd hsret104 hmks104Max hmksAll hpa0 hsa0 hle3 hpackSrc
  cases hck : ch.chainKey with
  | none =>
    simp only [Option.isNone_none, ↓reduceIte]; dsimp only [srcChainAll]; prog_enter
    refine wpOps_undef64 fun uIdx => wpOps_undef64 fun uCk => ?_
    prog_steps_block; dsimp only [Val.encodeLE, Val.as64]
    have hckE : emp ⊢ ClonedOptCkParts block vecNoneNicheWord uCk (uIdx.truncate 32) none := by
      dsimp only [ClonedOptCkParts]; rw [pure_eq_emp rfl]; exact Entails.rfl
    by_cases hm0 : ch.messageKeys.length = 0
    · simp only [hm0]; prog_branch
      have hk := hMks o1 o2 uCk vecNoneNicheWord uIdx x0p; simp only [hm0, hck, optCkCost, Nat.sub_zero, ↓reduceIte] at hk ⊢
      refine Entails.trans ?_ hk; dsimp only [srcChainAll, ptsToU64]; simp only [hm0, hck, Nat.sub_zero]; rw [← emp_sepConj (heap _ _)]; sep_rw [hckE]; sep_perm
    · have hne := ofNat64_ne_zero hm0 (by omega); prog_branch
      have hk := hMks o1 o2 uCk vecNoneNicheWord uIdx x0p; simp only [hm0, hck, optCkCost, Nat.sub_zero, ↓reduceIte] at hk ⊢
      refine Entails.trans ?_ hk; dsimp only [srcChainAll, ptsToU64]; rw [hck, ← emp_sepConj (heap _ _)]; sep_rw [hckE]; sep_perm
  | some ck =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]; simp only [hck] at hckBnd; dsimp only [srcChainAll]; rw [hck]
    ipm enter as [hsret, hab0, hab64, hab72, hc1, hc2, [hsc12, hc3, hb3, hmkl, hmkbuf, hoptCk], hhp]
    ipm ctx unfold [OptProtoChainKeyOwn, RustVecU8Own]
    ipm have [exists ckPad4, [pure hckP, exists cCk, exists bCk, [pure hcCkP, hvCk], hckIdx, hckPad]] from hyp hoptCk
    rcases hckP with ⟨hck32, hckPad4⟩; rcases hcCkP with ⟨hck24, hleCk, hcCk63, hneCk, hbndCk⟩; ipm exit
    have hadd (a b : BitVec 64) : srcPtr + a + b = srcPtr + (a + b) := BitVec.add_assoc _ _ _
    rw [hadd 72#64 8#64, hadd 72#64 16#64, hadd 72#64 24#64, hadd 72#64 28#64]; simp only [BitVec.reduceAdd]
    have hpackCk : (ptsToU64 (srcPtr + 72#64) dq (BitVec.ofNat 64 cCk) ∗ ptsToU64 (srcPtr + 80#64) dq bCk ∗ ptsToU64 (srcPtr + 88#64) dq (BitVec.ofNat 64 ck.key.length) ∗ srcVecBuf srcBlock dq cCk bCk ck.key ∗ ptsToU32 (srcPtr + 96#64) dq ck.index ∗ ptsTo (srcPtr + 100#64) dq ckPad4) ⊢ OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq (some ck) := by
      dsimp only [OptProtoChainKeyOwn, srcVecBuf]; refine Entails.trans ?_ (sepExists_intro _ ckPad4); rw [pure_eq_emp ⟨hck32, hckPad4⟩, emp_sepConj]
      have pv := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 72#64) (bufPtr := bCk) (dq := dq) (cap := cCk) (bs := ck.key) ⟨hck24, hleCk, hcCk63, hneCk, hbndCk⟩
      rw [hadd 72#64 8#64, hadd 72#64 16#64] at pv; rw [hadd 72#64 24#64, hadd 72#64 28#64]; simp only [BitVec.reduceAdd] at pv ⊢; sep_rw [pv]; sep_perm
    prog_steps_block
    by_cases hck0 : ck.key.length = 0
    · simp only [hck0]; prog_branch; prog_steps_block; dsimp only [Val.encodeLE, Val.as64]
      have hckE : emp ⊢ ClonedOptCkParts block 0#64 1#64 ((BitVec.zeroExtend 64 ck.index).truncate 32) (some ck) := by
        dsimp only [ClonedOptCkParts]; rw [ze64_trunc32, List.eq_nil_of_length_eq_zero hck0, pure_eq_emp ⟨rfl, rfl⟩, emp_sepConj]; exact clonedVecParts_empty block
      by_cases hm0 : ch.messageKeys.length = 0
      · simp only [hm0]; prog_branch
        have hk := hMks o1 o2 1#64 0#64 (BitVec.zeroExtend 64 ck.index) x0p; simp only [hm0, hck, optCkCost, vecU8Cost, hck0, Nat.sub_zero, ↓reduceIte] at hk ⊢
        refine Entails.trans ?_ hk; dsimp only [srcChainAll, srcVecBuf, ptsToU64] at hpackCk ⊢; simp only [hm0, hck, hck0, Nat.sub_zero] at hpackCk ⊢; rw [← emp_sepConj (heap _ _)]; sep_rw [hpackCk, hckE]; sep_perm
      · have hneM := ofNat64_ne_zero hm0 (by omega); prog_branch
        have hk := hMks o1 o2 1#64 0#64 (BitVec.zeroExtend 64 ck.index) x0p; simp only [hm0, hck, optCkCost, vecU8Cost, hck0, Nat.sub_zero, ↓reduceIte] at hk ⊢
        refine Entails.trans ?_ hk; dsimp only [srcChainAll, srcVecBuf, ptsToU64] at hpackCk ⊢; rw [hck, ← emp_sepConj (heap _ _)]; simp only [hck0] at hpackCk ⊢; sep_rw [hpackCk, hckE]; sep_perm
    · have hneCk0 := ofNat64_ne_zero hck0 (by omega); prog_branch
      have hcCk_ne : cCk ≠ 0 := by omega
      simp only [hcCk_ne, ↓reduceIte]
      let pa2 := physAvail - vecU8Cost outerPhys ch.senderRatchetKey - vecU8Cost outerPhys ch.senderRatchetKeyPrivate
      let sa2 := slotsAvail - vecU8Cost outerSlots ch.senderRatchetKey - vecU8Cost outerSlots ch.senderRatchetKeyPrivate
      prog_steps_block; prog_ext_call! (cloneExt_shim (pl := pl) (heap := heap) (block := block) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq)) => _; prog_steps_block
      prog_ext_call! (cloneExt_outer (pl := pl) (heap := heap) (block := block) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq) pa2 sa2) => oCk
      · exact alloc_u8_pure_v5 outerPhys outerSlots (by omega) hckBnd
          (by dsimp only [pa2, chainCost, optCkCost, vecU8Cost] at hpa0 ⊢; simp only [hck, hck0, ↓reduceIte] at hpa0 ⊢; omega)
          (by dsimp only [sa2, chainCost, optCkCost, vecU8Cost] at hsa0 ⊢; simp only [hck, hck0, ↓reduceIte] at hsa0 ⊢; omega)
      change BitVec 64 at oCk; refine elim_pure_left_sep fun ⟨hockNe, _, _, hockBnd⟩ => ?_
      prog_steps_block; prog_branch; prog_steps_block
      prog_ext_call! (cloneExt_memcpy (pl := pl) (heap := heap) (block := block) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq) ck.key) => r0
      · rw [ofNat64_toNat (by omega)] at hockBnd; exact memcpy_u8_pure hckBnd hockBnd (by omega)
      change BitVec 64 at r0; refine elim_pure_left_sep fun _ => ?_
      rw [ofNat64_toNat (by omega)] at hockBnd ⊢; prog_steps_block; dsimp only [Val.encodeLE, Val.as64]
      have hckNE : (ptsTo oCk .full ck.key ∗ block oCk ck.key.length) ⊢ ClonedOptCkParts block (BitVec.ofNat 64 ck.key.length) oCk ((BitVec.zeroExtend 64 ck.index).truncate 32) (some ck) := by
        dsimp only [ClonedOptCkParts]; rw [ze64_trunc32, pure_eq_emp ⟨rfl, rfl⟩, emp_sepConj]; exact clonedVecParts_nonempty hck0 (by omega) hockNe hockBnd
      by_cases hm0 : ch.messageKeys.length = 0
      · simp only [hm0]; prog_branch; prog_steps_block
        have hk := hMks o1 o2 oCk (BitVec.ofNat 64 ck.key.length) (BitVec.zeroExtend 64 ck.index) r0; simp only [hm0, hck, optCkCost, vecU8Cost, hck0, ↓reduceIte] at hk ⊢
        refine Entails.trans ?_ hk; dsimp only [srcChainAll, srcVecBuf, ptsToU64, pa2, sa2] at hpackCk ⊢; simp only [hm0, hck, Nat.sub_zero]; simp only [hcCk_ne, ↓reduceIte] at hpackCk; sep_rw [hpackCk, hckNE]; sep_perm
      · have hneM := ofNat64_ne_zero hm0 (by omega); prog_branch
        have hk := hMks o1 o2 oCk (BitVec.ofNat 64 ck.key.length) (BitVec.zeroExtend 64 ck.index) r0; simp only [hm0, hck, optCkCost, vecU8Cost, hck0, ↓reduceIte] at hk ⊢
        refine Entails.trans ?_ hk; dsimp only [srcChainAll, srcVecBuf, ptsToU64, pa2, sa2] at hpackCk ⊢; rw [hck]; simp only [hcCk_ne, ↓reduceIte] at hpackCk; sep_rw [hpackCk, hckNE]; sep_perm

private theorem unpack_optCk_head (srcBlock : BitVec 64 → Nat → SepProp) (p : BitVec 64) (dq : Dfrac)
    (opt : Option ProtoChainKeyData) :
    OptProtoChainKeyOwn srcBlock p dq opt ⊢
      ∃ₛ wCap : BitVec 64, ∃ₛ Rest : SepProp,
        ⌜((opt.isNone = true ∧ wCap = vecNoneNicheWord) ∨ (opt.isNone = false ∧ wCap + 1#64 ≠ 0#64 ∧ wCap ≠ vecNoneNicheWord)) ∧
          (ptsToU64 p dq wCap ∗ Rest ⊢ OptProtoChainKeyOwn srcBlock p dq opt)⌝ ∗ ptsToU64 p dq wCap ∗ Rest := by
  cases opt with
  | none =>
    dsimp only [OptProtoChainKeyOwn]; ipm enter as [exists tail, [pure htp, hcap, htail]]; ipm exit
    refine Entails.trans (AtomSep.sepConj_elim_right _ _) (Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord))
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (p + 8#64) dq tail))
    rw [pure_eq_emp ⟨Or.inl ⟨rfl, rfl⟩, Entails.trans (by rw [pure_eq_emp htp, emp_sepConj]; exact Entails.rfl) (sepExists_intro _ tail)⟩, emp_sepConj]; exact Entails.rfl
  | some ck =>
    dsimp only [OptProtoChainKeyOwn, RustVecU8Own]
    ipm enter as [exists pad, [pure hckP, [exists cCk, exists bCk, [pure hcCkP, h0, h8, h16, hbuf]], hidx, hpad]]; ipm exit
    have hne1 : BitVec.ofNat 64 cCk + 1#64 ≠ 0#64 := fun h => by have := ofNat64_add_one_ne_zero hcCkP.2.2.1; simp [h] at this
    have hneN : BitVec.ofNat 64 cCk ≠ vecNoneNicheWord := fun h => hne1 (by rw [h]; decide +kernel)
    refine Entails.trans (AtomSep.sepConj_elim_right _ _) (Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cCk)))
    refine Entails.trans ?_ (sepExists_intro _ (ptsToU64 (p + 8#64) dq bCk ∗ ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 ck.key.length) ∗ srcVecBuf srcBlock dq cCk bCk ck.key ∗ ptsToU32 (p + 24#64) dq ck.index ∗ ptsTo (p + 28#64) dq pad))
    have hre : (ptsToU64 p dq (BitVec.ofNat 64 cCk) ∗ (ptsToU64 (p + 8#64) dq bCk ∗ ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 ck.key.length) ∗ srcVecBuf srcBlock dq cCk bCk ck.key ∗ ptsToU32 (p + 24#64) dq ck.index ∗ ptsTo (p + 28#64) dq pad)) ⊢ OptProtoChainKeyOwn srcBlock p dq (some ck) := by
      dsimp only [OptProtoChainKeyOwn, srcVecBuf]; refine Entails.trans ?_ (sepExists_intro _ pad); rw [pure_eq_emp hckP, emp_sepConj]
      have pv := pack_rustVecU8Src (block := srcBlock) (ptr := p) (bufPtr := bCk) (dq := dq) (cap := cCk) (bs := ck.key) hcCkP; sep_rw [pv]; sep_perm
    rw [pure_eq_emp ⟨Or.inr ⟨rfl, hne1, hneN⟩, hre⟩, emp_sepConj]; dsimp only [srcVecBuf]; sep_perm

private theorem clone_blk_srkPriv {c1 c2 c3 : Nat} {b1 b2 b3 : BitVec 64}
    (habBnd : (ab 0).toNat + 112 ≤ 2 ^ 64) (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hchBnd : ProtoChainCloneBounded ch) (hpa0 : chainCost outerPhys innerPhys ch ≤ physAvail)
    (hsa0 : chainCost outerSlots innerSlots ch ≤ slotsAvail) (hle2 : ch.senderRatchetKeyPrivate.length ≤ c2)
    (hbnd2 : b2.toNat + c2 ≤ 2 ^ 64) (hle3 : ch.messageKeys.length ≤ c3)
    (hpackSrc : srcChainAll srcBlock srcPtr dq ch c1 b1 c2 b2 c3 b3 ⊢ ProtoChainOwn srcBlock srcPtr dq ch)
    (o1 x0p u1 u2 : BitVec 64) :
    (ptsToUninit sretPtr 104 ∗ ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 40 ∗
     ClonedVecParts block o1 ch.senderRatchetKey ∗ srcChainAll srcBlock srcPtr dq ch c1 b1 c2 b2 c3 b3 ∗
     heap (physAvail - vecU8Cost outerPhys ch.senderRatchetKey) (slotsAvail - vecU8Cost outerSlots ch.senderRatchetKey)) ⊢
    (cloneCtx onExit pl heap block srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab).wpBlk
      (if ch.senderRatchetKeyPrivate.length = 0 then 10 else 3)
      (if ch.senderRatchetKeyPrivate.length = 0 then
        [.int .w64 x0p, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKey.length), .int .w64 srcPtr,
         .int .w64 (ab 0 + 112#64), .int .w64 o1, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length)]
       else
        [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKey.length), .int .w64 srcPtr,
         .int .w64 (ab 0 + 112#64), .int .w64 o1, .int .w64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length), .int .w64 u1, .int .w64 u2]) := by
  have hlt63 := max_malloc_req_lt_pow63; have ⟨_, hsrk2Max, _, _, _⟩ := hchBnd
  have hCk := @clone_blk_ck onExit pl heap block srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab c1 c2 c3 b1 b2 b3 habBnd hsret104 hchBnd hpa0 hsa0 hle3 hpackSrc
  by_cases h20 : ch.senderRatchetKeyPrivate.length = 0
  · simp only [h20, ↓reduceIte]; have hce : emp ⊢ ClonedVecParts block 1#64 ch.senderRatchetKeyPrivate := (List.eq_nil_of_length_eq_zero h20) ▸ clonedVecParts_empty block
    dsimp only [srcChainAll]; ipm enter as [hsret, hab0, hab64, hab72, hc1, [hsc12, hc3, hb3, hmkl, hmkbuf, hoptCk], hhp]
    ipm have [exists wCap, exists ckRest, [pure hckInfo, hwCap, hckRest]] consuming hoptCk by unpack_optCk_head srcBlock (srcPtr + 72#64) dq ch.chainKey
    rcases hckInfo with ⟨hckCase, hre⟩; ipm exit; prog_steps_block
    have hk := hCk o1 1#64 x0p; simp only [vecU8Cost, h20, Nat.sub_zero, ↓reduceIte] at hk ⊢
    rcases hckCase with ⟨hisN, rfl⟩ | ⟨hisN, hne1, hneN⟩ <;> simp only [hisN, Bool.false_eq_true, ↓reduceIte] at hk
    all_goals (prog_branch; refine Entails.trans ?_ hk; dsimp only [srcChainAll]; rw [← emp_sepConj (heap _ _)]; sep_rw [hre, hce]; sep_perm)
  · simp only [h20, ↓reduceIte]; have hc2_ne : c2 ≠ 0 := by omega
    let pa1 := physAvail - vecU8Cost outerPhys ch.senderRatchetKey; let sa1 := slotsAvail - vecU8Cost outerSlots ch.senderRatchetKey
    dsimp only [srcChainAll, srcChain12]; simp only [hc2_ne, ↓reduceIte]
    prog_steps_block; prog_ext_call! (cloneExt_shim (pl := pl) (heap := heap) (block := block) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq)) => _; prog_steps_block
    prog_ext_call! (cloneExt_outer (pl := pl) (heap := heap) (block := block) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq) pa1 sa1) => o2
    · exact alloc_u8_pure_v5 outerPhys outerSlots (by omega) hsrk2Max (by dsimp only [pa1, chainCost, vecU8Cost] at hpa0 ⊢; simp only [h20, ↓reduceIte] at hpa0 ⊢; omega) (by dsimp only [sa1, chainCost, vecU8Cost] at hsa0 ⊢; simp only [h20, ↓reduceIte] at hsa0 ⊢; omega)
    change BitVec 64 at o2; refine elim_pure_left_sep fun ⟨ho2Ne, _, _, ho2Bnd⟩ => ?_; prog_steps_block; prog_branch; prog_steps_block
    prog_ext_call! (cloneExt_memcpy (pl := pl) (heap := heap) (block := block) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq) ch.senderRatchetKeyPrivate) => r0
    · rw [ofNat64_toNat (by omega)] at ho2Bnd; exact memcpy_u8_pure hsrk2Max ho2Bnd (by omega)
    change BitVec 64 at r0; refine elim_pure_left_sep fun _ => ?_; rw [ofNat64_toNat (by omega)] at ho2Bnd ⊢
    have hcp := clonedVecParts_nonempty (block := block) (outBuf := o2) h20 (by omega) ho2Ne ho2Bnd
    ipm enter as [hmc, hbh, hsh, hsret, hab0, hab64, hab72, hc1, [hsc12, hc3, hb3, hmkl, hmkbuf, hoptCk]]
    ipm have [exists wCap, exists ckRest, [pure hckInfo, hwCap, hckRest]] consuming hoptCk by unpack_optCk_head srcBlock (srcPtr + 72#64) dq ch.chainKey
    rcases hckInfo with ⟨hckCase, hre⟩; ipm exit; prog_steps_block
    have hk := hCk o1 o2 r0; simp only [vecU8Cost, h20, ↓reduceIte] at hk ⊢
    rcases hckCase with ⟨hisN, rfl⟩ | ⟨hisN, hne1, hneN⟩ <;> simp only [hisN, Bool.false_eq_true, ↓reduceIte] at hk
    all_goals (prog_branch; refine Entails.trans ?_ hk; dsimp only [srcChainAll, srcChain12, pa1, sa1]; simp only [hc2_ne, ↓reduceIte]; sep_rw [hre, hcp]; sep_perm)

end CloneV5

/-! ## ProofLib V5 Proof of `<session_structure::Chain as Clone>::clone` -/

theorem proto_chain_clone_unified_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block srcBlock : BitVec 64 → Nat → SepProp) (allocStackNeed : Nat)
    (outerPhys outerSlots innerPhys innerSlots : Nat → Nat)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionSerializeCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hallocOuter : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ outerPhys outerSlots pa sa allocStackNeed))
    (hallocInner : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ innerPhys innerSlots pa sa allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) ctx
      (protoChainCloneCostSpec heap block srcBlock (chainCost outerPhys innerPhys) (chainCost outerSlots innerSlots) sretPtr srcPtr dq ch physAvail slotsAvail allocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded protoChainCloneAtom pl := Entails.trans hctx (by unfold ProtocolSessionSerializeCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded protoChainCloneAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers protoChainCloneAtom.id))
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  let stackOf := cloneStackOf allocStackNeed
  let ext := cloneExt pl heap block outerPhys outerSlots innerPhys innerSlots dq
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr (abiSpec := fun bs : List (BitVec 8) => memcpyUninitSpec dq bs)
      (arm64ExtSound_withCallFam_abiCallOk_gpr (abiSpec := fun p : Nat × Nat => unifiedRdlAllocSpec heap block MAX_MALLOC_REQ innerPhys innerSlots p.1 p.2 allocStackNeed)
        (arm64ExtSound_withCallFam_abiCallOk_gpr (abiSpec := fun p : Nat × Nat => unifiedRdlAllocSpec heap block MAX_MALLOC_REQ outerPhys outerSlots p.1 p.2 allocStackNeed)
          (arm64ExtSound_withCall_abiCallOk_gpr (abiSpec := rustNoAllocShimSpec)
            (arm64ExtSound_empty _ _ _) rfl (Nat.zero_le _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim)
          rfl (fun _ => Nat.le_refl _) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (fun p => hallocOuter p.1 p.2))
        rfl (fun _ => Nat.le_refl _) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (fun p => hallocInner p.1 p.2))
      rfl (fun _ => Nat.zero_le _) (fun _ _ => Entails.rfl)
      (fun _ _ _ => by simp only [memcpyUninitSpec, memcpyV5Post, aapcs64GprVals]; sep_perm)
      (fun bs => memcpy_in_rt dq bs hpl hrt)
  have hLinked : Arm64ProgLinked onExit ctx cloneProg ext stackOf .sysv :=
    (arm64ProgLinked_empty hExt).add (by rfl) fun envCtx _ _ _ hEnvCalls =>
      protoChainClone_lowerSoundWith onExit pl ctx envCtx allocStackNeed (fun d => stackOf d.sym) hcode hven
        (by intro d hd; simp only [protoChainClone_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl <;> simp [stackOf, cloneStackOf])
        (by intro d calleeCc sig sp hd hLk hSig hCall
            simp only [protoChainClone_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl <;> refine ⟨rfl, ?_⟩ <;>
              simpa [LinkPlacement.resolveTarget_sym_zero, ext, cloneExt, Arm64EnvCtx.empty,
                cloneSymAddr, rustNoAllocShimSym, rustAllocSym] using hEnvCalls _ _ calleeCc sig sp hLk hSig hCall)
  let preFn : List (BitVec 64) → SepProp
    | [x0, x1] => ⌜x0 = sretPtr ∧ x1 = srcPtr ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧ ProtoChainCloneBounded ch ∧ chainCost outerPhys innerPhys ch ≤ physAvail ∧ chainCost outerSlots innerSlots ch ≤ slotsAvail⌝ ∗ ptsToUninit sretPtr 104 ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ =>
    ProtoChainOwn block sretPtr .full ch ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗
    heap (physAvail - chainCost outerPhys innerPhys ch) (slotsAvail - chainCost outerSlots innerSlots ch)
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 4) (ccId := 0) (nArgs := 2) (nRets := 1)
    hLinked (by rfl) (Nat.le_refl _) preFn postFn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hxs
  match xs with
  | [x0Val, x1Val] =>
    dsimp only [preFn, List.map]; prog_inline; intro ab _; dsimp only [postFn]
    change _ ⊢ (cloneCtx onExit pl heap block srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab).wpFn [.int .w64 x0Val, .int .w64 x1Val]
    have hlt63 := max_malloc_req_lt_pow63
    rw [show protoChainClone_l2.allocas = [{ size := 112, align := 16 }] by rfl, midAllocaRes_singleton]
    refine Entails.trans (AtomSep.sepConj_mono (AtomSep.sepConj_elim_right ctx _) Entails.rfl) ?_
    ipm enter as [[pure hpreP, hsret, hsrc, hhp], [pure habBnd, habU, _]]
    rcases hpreP with ⟨hx0, hx1, hsret104, hchBnd, hpa0, hsa0⟩; rw [hx0, hx1]; have ⟨hsrk1Max, hsrk2Max, _, _, _⟩ := hchBnd
    ipm ctx unfold [ProtoChainOwn, RustVecU8Own, VecProtoMessageKeyOwn]
    ipm have [pure hsrc104, exists c1, exists b1, [pure h1P, hv1], exists c2, exists b2, [pure h2P, hv2], exists c3, exists b3, [pure h3P, hv3], hoptCk] from hyp hsrc
    ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    have hpackSrc : srcChainAll srcBlock srcPtr dq ch c1 b1 c2 b2 c3 b3 ⊢ ProtoChainOwn srcBlock srcPtr dq ch := pack_srcChainAll hsrc104 h1P h2P h3P
    have hSrk2 := @clone_blk_srkPriv onExit pl heap block srcBlock outerPhys outerSlots innerPhys innerSlots sretPtr srcPtr dq ch physAvail slotsAvail ab c1 c2 c3 b1 b2 b3 habBnd hsret104 hchBnd hpa0 hsa0 h2P.2.1 h2P.2.2.2.2 h3P.2.1 hpackSrc
    have hadd (a b : BitVec 64) : srcPtr + a + b = srcPtr + (a + b) := BitVec.add_assoc _ _ _
    rw [hadd 24#64 8#64, hadd 24#64 16#64, hadd 48#64 8#64, hadd 48#64 16#64]; simp only [BitVec.reduceAdd]
    prog_alloca_split (ab 0) into [64, 8, 40]
    prog_steps_block
    by_cases h10 : ch.senderRatchetKey.length = 0
    · simp only [h10]; prog_branch
      prog_enter; refine wpOps_undef64 fun u1 => wpOps_undef64 fun u2 => ?_; prog_steps_block
      have hce : emp ⊢ ClonedVecParts block 1#64 ch.senderRatchetKey := (List.eq_nil_of_length_eq_zero h10) ▸ clonedVecParts_empty block
      by_cases h20 : ch.senderRatchetKeyPrivate.length = 0
      · simp only [h20]; prog_branch
        have hk := hSrk2 1#64 sretPtr u1 u2
        simp only [h10, h20, vecU8Cost, Nat.sub_zero, ↓reduceIte] at hk ⊢; refine Entails.trans ?_ hk; dsimp only [srcChainAll, srcChain12]; simp only [h10, h20, Nat.sub_zero]; rw [← emp_sepConj (heap physAvail slotsAvail)]; sep_rw [hce]; sep_perm
      · have hne2 := ofNat64_ne_zero h20 (by omega); prog_branch
        have hk := hSrk2 1#64 sretPtr u1 u2
        simp only [h10, h20, vecU8Cost, Nat.sub_zero, ↓reduceIte] at hk ⊢; refine Entails.trans ?_ hk; dsimp only [srcChainAll, srcChain12]; simp only [h10, Nat.sub_zero]; rw [← emp_sepConj (heap physAvail slotsAvail)]; sep_rw [hce]; sep_perm
    · have hne1 := ofNat64_ne_zero h10 (by omega); prog_branch
      have hc1_ne : c1 ≠ 0 := by have := h1P.2.1; omega
      simp only [hc1_ne, ↓reduceIte]
      prog_steps_block; prog_ext_call! (cloneExt_shim (pl := pl) (heap := heap) (block := block) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq)) => _; prog_steps_block
      prog_ext_call! (cloneExt_outer (pl := pl) (heap := heap) (block := block) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq) physAvail slotsAvail) => o1
      · exact alloc_u8_pure_v5 outerPhys outerSlots (by omega) hsrk1Max (by dsimp only [chainCost, vecU8Cost] at hpa0; simp only [h10, ↓reduceIte] at hpa0; omega) (by dsimp only [chainCost, vecU8Cost] at hsa0; simp only [h10, ↓reduceIte] at hsa0; omega)
      change BitVec 64 at o1; refine elim_pure_left_sep fun ⟨ho1Ne, _, _, ho1Bnd⟩ => ?_
      prog_steps_block; prog_branch; prog_enter; refine wpOps_undef64 fun u1 => wpOps_undef64 fun u2 => ?_; prog_steps_block
      prog_ext_call! (cloneExt_memcpy (pl := pl) (heap := heap) (block := block) (outerPhys := outerPhys) (outerSlots := outerSlots) (innerPhys := innerPhys) (innerSlots := innerSlots) (dq := dq) ch.senderRatchetKey) => r0
      · rw [ofNat64_toNat (by omega)] at ho1Bnd; exact memcpy_u8_pure hsrk1Max ho1Bnd (by have := h1P.2.2.2.2; omega)
      change BitVec 64 at r0; refine elim_pure_left_sep fun _ => ?_
      rw [ofNat64_toNat (by omega)] at ho1Bnd ⊢; prog_steps_block
      have hcp := clonedVecParts_nonempty (block := block) (outBuf := o1) h10 (by omega) ho1Ne ho1Bnd
      by_cases h20 : ch.senderRatchetKeyPrivate.length = 0
      · simp only [h20]; prog_branch
        have hk := hSrk2 o1 r0 u1 u2
        simp only [h10, h20, vecU8Cost, ↓reduceIte] at hk ⊢; refine Entails.trans ?_ hk; dsimp only [srcChainAll, srcChain12]; simp only [hc1_ne, h20, Nat.sub_zero, ↓reduceIte]; sep_rw [hcp]; sep_perm
      · have hne2 := ofNat64_ne_zero h20 (by omega); prog_branch
        have hk := hSrk2 o1 r0 u1 u2
        simp only [h10, h20, vecU8Cost, ↓reduceIte] at hk ⊢; refine Entails.trans ?_ hk; dsimp only [srcChainAll, srcChain12]; simp only [hc1_ne, ↓reduceIte]; sep_rw [hcp]; sep_perm
  | [] | [_] | _ :: _ :: _ :: _ => simp at hxs

theorem proto_chain_clone_allocIface_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (A : AllocIface onExit pl ctx) (hmax : A.maxReq = MAX_MALLOC_REQ) (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionSerializeCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) ctx (protoChainCloneCostSpec A.Heap A.Block srcBlock (chainCost A.allocPhys A.allocPhys) (chainCost A.allocSlots A.allocSlots) sretPtr srcPtr dq ch physAvail slotsAvail A.allocStackNeed) :=
  proto_chain_clone_unified_ok A.Heap A.Block srcBlock A.allocStackNeed A.allocPhys A.allocSlots A.allocPhys A.allocSlots sretPtr srcPtr dq ch physAvail slotsAvail hpl hctx hrt (fun pa sa => hmax ▸ A.alloc_ok pa sa) (fun pa sa => hmax ▸ A.alloc_ok pa sa)

theorem proto_chain_clone_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionSerializeCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) ctx (protoChainCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq ch physAvail slotsAvail m.mallocStackNeed) := by
  have h := proto_chain_clone_unified_ok m.Heap m.Block srcBlock m.mallocStackNeed mallocPhysCost mallocSlotsCost mallocPhysCost mallocSlotsCost sretPtr srcPtr dq ch physAvail slotsAvail hpl hctx hrt (fun pa sa => rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm) (fun pa sa => rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm)
  have heq : protoChainCloneCostSpec m.Heap m.Block srcBlock (chainCost mallocPhysCost mallocPhysCost) (chainCost mallocSlotsCost mallocSlotsCost) sretPtr srcPtr dq ch physAvail slotsAvail m.mallocStackNeed = protoChainCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq ch physAvail slotsAvail m.mallocStackNeed := by
    dsimp only [protoChainCloneCostSpec, protoChainCloneSpec]; rw [chainCost_std_phys, chainCost_std_slots]
  exact heq ▸ h

theorem proto_chain_clone_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String}
    (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (hsym : pl.symAddr sym = pl.atomAddr protoChainCloneAtom.id) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionSerializeCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr sym) ctx (protoChainCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq ch physAvail slotsAvail m.mallocStackNeed) := by
  rw [hsym]; exact proto_chain_clone_atom_ok m srcBlock sretPtr srcPtr dq ch physAvail slotsAvail hpl hctx hrt hm

end LibsignalBinary.Proofs.Protocol.SessionClone1
