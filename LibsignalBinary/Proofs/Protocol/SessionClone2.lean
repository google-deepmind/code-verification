/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone1 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims

/-! # `<SessionStructure as Clone>::clone` Loop, Tail, & Epilogue Stages (`Protocol.SessionClone2`) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionClone2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent Entails Reaches regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add ptsToUninit_zero sepExists_intro sepExists_elim sepImp_mp pure_sepConj_elim_left sepConj_assoc emp_sepConj sepConj_emp)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolSessionCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn OptProtoChainOwn ProtoPendingPreKeyData OptPendingPreKeyOwn ProtoPendingKyberData OptPendingKyberOwn ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_contradict_false reaches_mat_uninit reaches_forget_ptsTo reaches_strip_alloc_pure ptsToU64_pair_eq ofNat64_toNat ofNat64_eq_zero_iff SimdCsEq simdCsEq_upd simdCsEq_step reloc_protoChain vecU8ClonePhysCost vecU8CloneSlotsCost protoChainClonePhysCost protoChainCloneSlotsCost chainSliceClonePhysCost chainSliceCloneSlotsCost sessionStructureClonePhysCost sessionStructureCloneSlotsCost ProtoChainCloneBounded ClonedVecParts max_malloc_req_lt_pow63 clonedVecParts_empty clonedVecParts_nonempty pack_clonedVecParts alloc_u8_pure memcpy_u8_pure memcpy_in_rt ClonedVecChainParts pack_clonedVecChainParts ze64_trunc32 ite_true_of ite_false_of)
open LibsignalBinary.Proofs.Protocol.SessionClone1 (protoChainCloneAtom protoChainCloneCostSpec protoChainCloneCostSpec_frameX16 protoChainCloneCostSpec_frameX30 proto_chain_clone_atom_ok)
open LibsignalBinary.Generated.Protocol (rNvXNtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB2_16SessionStructureNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom)

attribute [local simp] protoChainCloneCostSpec_frameX16 protoChainCloneCostSpec_frameX30

abbrev sessionStructureCloneAtom := rNvXNtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB2_16SessionStructureNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom
@[expose] def sessionStructureCloneSym : String := "_RNvXNtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB2_16SessionStructureNtNtCs2kXltWtc1W_4core5clone5Clone5clone"

@[expose] def chainSliceCost (f : ProtoChainData → Nat) : List ProtoChainData → Nat
  | [] => 0
  | ch :: chs => f ch + chainSliceCost f chs

theorem chainSliceCost_std_phys : ∀ chs, chainSliceCost protoChainClonePhysCost chs = chainSliceClonePhysCost chs
  | [] => rfl
  | _ :: chs => congrArg (_ + ·) (chainSliceCost_std_phys chs)

theorem chainSliceCost_std_slots : ∀ chs, chainSliceCost protoChainCloneSlotsCost chs = chainSliceCloneSlotsCost chs
  | [] => rfl
  | _ :: chs => congrArg (_ + ·) (chainSliceCost_std_slots chs)

/-! ## 1. SIMD `v9..v15` Preservation, Slice Recombination, & `SessionStructure` Field Packers -/

theorem reaches_strip_eq {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {a b : BitVec 64} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ⌜a = b⌝ ∗ R) (hk : Reaches onExit pc R post) : Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.pure_left fun _ => hk)

@[expose] def SimdCs9_15 (r0 r : MachineRegs) : Prop :=
  r.simd.v9.truncate 64 = r0.simd.v9.truncate 64 ∧ r.simd.v10.truncate 64 = r0.simd.v10.truncate 64 ∧
    r.simd.v11.truncate 64 = r0.simd.v11.truncate 64 ∧ r.simd.v12.truncate 64 = r0.simd.v12.truncate 64 ∧
    r.simd.v13.truncate 64 = r0.simd.v13.truncate 64 ∧ r.simd.v14.truncate 64 = r0.simd.v14.truncate 64 ∧
    r.simd.v15.truncate 64 = r0.simd.v15.truncate 64

theorem simdCs9_15_of_full {r0 r : MachineRegs} (h : SimdCsEq r0 r) : SimdCs9_15 r0 r := h.2
theorem simdCs9_15_upd {r0 r1 r2 : MachineRegs} (h1 : SimdCs9_15 r0 r1)
    (h9 : r2.simd.v9 = r1.simd.v9 := by rfl) (h10 : r2.simd.v10 = r1.simd.v10 := by rfl)
    (h11 : r2.simd.v11 = r1.simd.v11 := by rfl) (h12 : r2.simd.v12 = r1.simd.v12 := by rfl)
    (h13 : r2.simd.v13 = r1.simd.v13 := by rfl) (h14 : r2.simd.v14 = r1.simd.v14 := by rfl)
    (h15 : r2.simd.v15 = r1.simd.v15 := by rfl) : SimdCs9_15 r0 r2 := by
  dsimp only [SimdCs9_15] at h1 ⊢; rw [h9, h10, h11, h12, h13, h14, h15]; exact h1
theorem simdCs9_15_step {r0 r1 r1' r2 : MachineRegs} (h1 : SimdCs9_15 r0 r1) (h2 : CalleeSavedPreserved r1' r2) (hs : r1.simd = r1'.simd := by rfl) : SimdCs9_15 r0 r2 := by
  dsimp only [SimdCs9_15] at h1 ⊢; rw [hs] at h1
  obtain ⟨e9, e10, e11, e12, e13, e14, e15⟩ := h1; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, d9, d10, d11, d12, d13, d14, d15⟩ := h2
  exact ⟨d9.trans e9, d10.trans e10, d11.trans e11, d12.trans e12, d13.trans e13, d14.trans e14, d15.trans e15⟩
theorem d8_preserved_step {r1 r1' r2 : MachineRegs} {w : BitVec 64} (hd : r1.simd.v8.truncate 64 = w) (hcs : CalleeSavedPreserved r1' r2) (hs : r1.simd = r1'.simd := by rfl) : r2.simd.v8.truncate 64 = w := by
  have h8 := hcs.d8_eq; rw [← hs] at h8; exact h8.trans hd
theorem d8_restore_eq (v : BitVec 128) : (BitVec.zeroExtend 128 (word64OfBytesLE (leBytes64 (v.truncate 64)) 0)).truncate 64 = v.truncate 64 := by simp

theorem leBytes128_pair_of_len32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega), Carbon.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 16) (by omega)]
  have ht : (bs.drop 16).take 16 = bs.drop 16 := List.take_of_length_le (by simp [h])
  rw [List.drop_zero, ht, List.take_append_drop]

theorem leBytes64_pair32 (a b : BitVec 32) :
    leBytes64 (word64OfBytesLE (leBytes32 a ++ leBytes32 b) 0) = leBytes32 a ++ leBytes32 b := by
  rw [Carbon.Pure.leBytes64_word64OfBytesLE (xs := leBytes32 a ++ leBytes32 b) (off := 0) (by simp)]
  exact List.take_of_length_le (by simp)

theorem leBytes128_slice (bs : List (BitVec 8)) (off : Nat) (h : off + 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs off 16) 0) = (bs.drop off).take 16 := by
  dsimp only [Carbon.Pure.readSlice]
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (xs := (bs.drop off).take 16) (off := 0) (by simp; omega)]
  simp [List.take_take]
theorem leBytes64_slice (bs : List (BitVec 8)) (off : Nat) (h : off + 8 ≤ bs.length) :
    leBytes64 (word64OfBytesLE (Carbon.Pure.readSlice bs off 8) 0) = (bs.drop off).take 8 := by
  dsimp only [Carbon.Pure.readSlice]
  rw [Carbon.Pure.leBytes64_word64OfBytesLE (xs := (bs.drop off).take 8) (off := 0) (by simp; omega)]
  simp [List.take_take]
theorem leBytes32_slice (bs : List (BitVec 8)) (off : Nat) (h : off + 4 ≤ bs.length) :
    leBytes32 (word32OfBytesLE (Carbon.Pure.readSlice bs off 4) 0) = (bs.drop off).take 4 := by
  dsimp only [Carbon.Pure.readSlice]
  rw [Carbon.Pure.leBytes32_word32OfBytesLE (xs := (bs.drop off).take 4) (off := 0) (by simp; omega)]
  simp [List.take_take]

theorem drop_take_merge {α : Type _} (bs : List α) (a b c : Nat) :
    (bs.drop a).take b ++ (bs.drop (a + b)).take c = (bs.drop a).take (b + c) := by
  rw [← List.drop_drop, ← List.take_add]

theorem reconstruct_104_rc (bs : List (BitVec 8)) (p : BitVec 64) (hbs : bs.length = 104) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 16) 0) ++ leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 16 16) 0)) ∗
      ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 32 16) 0)) ∗
      ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 48 16) 0) ++ leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 64 16) 0)) ∗
      ptsTo (p + 80#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 80 16) 0)) ∗
      ptsTo (p + 96#64) .full (leBytes64 (word64OfBytesLE (Carbon.Pure.readSlice bs 96 8) 0))) ⊢
    ptsTo p .full bs := by
  rw [leBytes128_slice bs 0 (by omega), leBytes128_slice bs 16 (by omega), leBytes128_slice bs 32 (by omega),
      leBytes128_slice bs 48 (by omega), leBytes128_slice bs 64 (by omega), leBytes128_slice bs 80 (by omega),
      leBytes64_slice bs 96 (by omega)]
  have e0 : (bs.drop 0).take 16 ++ (bs.drop 16).take 16 = (bs.drop 0).take 32 := drop_take_merge bs 0 16 16
  have e48 : (bs.drop 48).take 16 ++ (bs.drop 64).take 16 = (bs.drop 48).take 32 := drop_take_merge bs 48 16 16
  rw [e0, e48]
  have a1 := (ptsTo_append (addr := p) (dq := .full) (bs1 := (bs.drop 0).take 32) (bs2 := (bs.drop 32).take 16) (by simp [hbs])).symm
  rw [show ((bs.drop 0).take 32).length = 32 by simp [hbs], drop_take_merge bs 0 32 16] at a1
  have a2 := (ptsTo_append (addr := p) (dq := .full) (bs1 := (bs.drop 0).take 48) (bs2 := (bs.drop 48).take 32) (by simp [hbs])).symm
  rw [show ((bs.drop 0).take 48).length = 48 by simp [hbs], drop_take_merge bs 0 48 32] at a2
  have a3 := (ptsTo_append (addr := p) (dq := .full) (bs1 := (bs.drop 0).take 80) (bs2 := (bs.drop 80).take 16) (by simp [hbs])).symm
  rw [show ((bs.drop 0).take 80).length = 80 by simp [hbs], drop_take_merge bs 0 80 16] at a3
  have a4 := (ptsTo_append (addr := p) (dq := .full) (bs1 := (bs.drop 0).take 96) (bs2 := (bs.drop 96).take 8) (by simp [hbs])).symm
  rw [show ((bs.drop 0).take 96).length = 96 by simp [hbs], drop_take_merge bs 0 96 8, List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 104)] at a4
  simp only [Nat.reduceAdd] at a1 a2 a3 a4
  sep_rw [Entails.of_eq a1]; sep_rw [Entails.of_eq a2]; sep_rw [Entails.of_eq a3]; sep_rw [Entails.of_eq a4]; exact Entails.rfl

@[expose] def ClonedOptScParts (block : BitVec 64 → Nat → SepProp) (dstSc : BitVec 64)
    (w0 : BitVec 64) (q70 q80 q90 qa0 qb0 qc0 : BitVec 128) (opt : Option ProtoChainData) : SepProp :=
  match opt with
  | none => ⌜w0 = vecNoneNicheWord⌝
  | some ch =>
    ∃ₛ bs : List (BitVec 8),
      ⌜bs.length = 104 ∧ leBytes64 w0 = (bs.drop 0).take 8 ∧ leBytes128 q70 = (bs.drop 8).take 16 ∧
        leBytes128 q80 = (bs.drop 24).take 16 ∧ leBytes128 q90 = (bs.drop 40).take 16 ∧
        leBytes128 qa0 = (bs.drop 56).take 16 ∧ leBytes128 qb0 = (bs.drop 72).take 16 ∧
        leBytes128 qc0 = (bs.drop 88).take 16⌝ ∗
      (ptsTo dstSc .full bs -∗ ProtoChainOwn block dstSc .full ch)

theorem pack_clonedOptScParts {block : BitVec 64 → Nat → SepProp} {dstSc : BitVec 64}
    {w0 : BitVec 64} {q70 q80 q90 qa0 qb0 qc0 : BitVec 128} {opt : Option ProtoChainData} (hdst : dstSc.toNat + 104 ≤ 2 ^ 64) :
    (ptsTo dstSc .full (leBytes64 w0) ∗ ptsTo (dstSc + 8#64) .full (leBytes128 q70) ∗ ptsTo (dstSc + 24#64) .full (leBytes128 q80) ∗ ptsTo (dstSc + 40#64) .full (leBytes128 q90) ∗ ptsTo (dstSc + 56#64) .full (leBytes128 qa0) ∗ ptsTo (dstSc + 72#64) .full (leBytes128 qb0) ∗ ptsTo (dstSc + 88#64) .full (leBytes128 qc0) ∗ ClonedOptScParts block dstSc w0 q70 q80 q90 qa0 qb0 qc0 opt) ⊢
    OptProtoChainOwn block dstSc .full opt := by
  have m96 : (ptsTo (dstSc + 8#64) .full (leBytes128 q70) ∗ ptsTo (dstSc + 24#64) .full (leBytes128 q80) ∗ ptsTo (dstSc + 40#64) .full (leBytes128 q90) ∗ ptsTo (dstSc + 56#64) .full (leBytes128 qa0) ∗ ptsTo (dstSc + 72#64) .full (leBytes128 qb0) ∗ ptsTo (dstSc + 88#64) .full (leBytes128 qc0)) ⊢ ptsTo (dstSc + 8#64) .full (((((leBytes128 q70 ++ leBytes128 q80) ++ leBytes128 q90) ++ leBytes128 qa0) ++ leBytes128 qb0) ++ leBytes128 qc0) := by
    have b1 := (ptsTo_append (addr := dstSc + 8#64) (dq := .full) (bs1 := leBytes128 q70) (bs2 := leBytes128 q80) (by simp)).symm
    have b2 := (ptsTo_append (addr := dstSc + 8#64) (dq := .full) (bs1 := leBytes128 q70 ++ leBytes128 q80) (bs2 := leBytes128 q90) (by simp)).symm
    have b3 := (ptsTo_append (addr := dstSc + 8#64) (dq := .full) (bs1 := (leBytes128 q70 ++ leBytes128 q80) ++ leBytes128 q90) (bs2 := leBytes128 qa0) (by simp)).symm
    have b4 := (ptsTo_append (addr := dstSc + 8#64) (dq := .full) (bs1 := ((leBytes128 q70 ++ leBytes128 q80) ++ leBytes128 q90) ++ leBytes128 qa0) (bs2 := leBytes128 qb0) (by simp)).symm
    have b5 := (ptsTo_append (addr := dstSc + 8#64) (dq := .full) (bs1 := (((leBytes128 q70 ++ leBytes128 q80) ++ leBytes128 q90) ++ leBytes128 qa0) ++ leBytes128 qb0) (bs2 := leBytes128 qc0) (by simp)).symm
    simp only [List.length_append, show ∀ q : BitVec 128, (leBytes128 q).length = 16 by intro; simp, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at b1 b2 b3 b4 b5
    sep_rw [Entails.of_eq b1]; sep_rw [Entails.of_eq b2]; sep_rw [Entails.of_eq b3]; sep_rw [Entails.of_eq b4]; sep_rw [Entails.of_eq b5]; exact Entails.rfl
  sep_rw [m96]
  cases opt with
  | none =>
    dsimp only [ClonedOptScParts, OptProtoChainOwn]
    refine Entails.trans (by sep_frame : _ ⊢ ⌜w0 = vecNoneNicheWord⌝ ∗ ptsTo dstSc .full (leBytes64 w0) ∗ ptsTo (dstSc + 8#64) .full (((((leBytes128 q70 ++ leBytes128 q80) ++ leBytes128 q90) ++ leBytes128 qa0) ++ leBytes128 qb0) ++ leBytes128 qc0)) (pure_sepConj_elim_left fun hw => ?_); subst hw
    refine Entails.trans ?_ (sepExists_intro _ (((((leBytes128 q70 ++ leBytes128 q80) ++ leBytes128 q90) ++ leBytes128 qa0) ++ leBytes128 qb0) ++ leBytes128 qc0))
    rw [pure_eq_emp ⟨hdst, by simp⟩, emp_sepConj]; exact Entails.rfl
  | some ch =>
    dsimp only [ClonedOptScParts, OptProtoChainOwn]
    rw [Carbon.sepExists_sepConj_right, Carbon.sepExists_sepConj_right]
    refine sepExists_elim fun bs => Entails.trans (by sep_frame : _ ⊢ ⌜bs.length = 104 ∧ leBytes64 w0 = (bs.drop 0).take 8 ∧ leBytes128 q70 = (bs.drop 8).take 16 ∧ leBytes128 q80 = (bs.drop 24).take 16 ∧ leBytes128 q90 = (bs.drop 40).take 16 ∧ leBytes128 qa0 = (bs.drop 56).take 16 ∧ leBytes128 qb0 = (bs.drop 72).take 16 ∧ leBytes128 qc0 = (bs.drop 88).take 16⌝ ∗ ptsTo dstSc .full (leBytes64 w0) ∗ ptsTo (dstSc + 8#64) .full (((((leBytes128 q70 ++ leBytes128 q80) ++ leBytes128 q90) ++ leBytes128 qa0) ++ leBytes128 qb0) ++ leBytes128 qc0) ∗ (ptsTo dstSc .full bs -∗ ProtoChainOwn block dstSc .full ch))
      (pure_sepConj_elim_left fun ⟨hbs, ew0, e70, e80, e90, ea0, eb0, ec0⟩ => ?_)
    have b0 := (ptsTo_append (addr := dstSc) (dq := .full) (bs1 := leBytes64 w0) (bs2 := (((((leBytes128 q70 ++ leBytes128 q80) ++ leBytes128 q90) ++ leBytes128 qa0) ++ leBytes128 qb0) ++ leBytes128 qc0)) (by simp)).symm
    rw [show (leBytes64 w0).length = 8 by simp] at b0
    have heq_bs : leBytes64 w0 ++ (((((leBytes128 q70 ++ leBytes128 q80) ++ leBytes128 q90) ++ leBytes128 qa0) ++ leBytes128 qb0) ++ leBytes128 qc0) = bs := by
      simp only [ew0, e70, e80, e90, ea0, eb0, ec0, ← List.append_assoc]
      rw [drop_take_merge bs 0 8 16, drop_take_merge bs 0 24 16, drop_take_merge bs 0 40 16, drop_take_merge bs 0 56 16, drop_take_merge bs 0 72 16, drop_take_merge bs 0 88 16, List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 104)]
    rw [heq_bs] at b0; sep_rw [Entails.of_eq b0]
    have hmp : (ptsTo dstSc .full bs ∗ (ptsTo dstSc .full bs -∗ ProtoChainOwn block dstSc .full ch)) = ((ptsTo dstSc .full bs -∗ ProtoChainOwn block dstSc .full ch) ∗ ptsTo dstSc .full bs) := by sep_perm
    rw [hmp]; exact sepImp_mp _ _

@[expose] def preKeyIdBytes (optId : Option (BitVec 32)) (padOpt : List (BitVec 8)) : List (BitVec 8) :=
  match optId with | none => leBytes32 0#32 ++ padOpt | some id => leBytes32 1#32 ++ leBytes32 id

theorem optPreKeyId_eq_ptsTo (ptr : BitVec 64) (dq : Dfrac) (optId : Option (BitVec 32)) (padOpt : List (BitVec 8))
    (hpad : match optId with | none => padOpt.length = 4 | some _ => padOpt.length = 0) :
    (match optId with
      | none => ptsToU32 ptr dq 0#32 ∗ ptsTo (ptr + 4#64) dq padOpt
      | some id => ptsToU32 ptr dq 1#32 ∗ ptsToU32 (ptr + 4#64) dq id) =
    ptsTo ptr dq (preKeyIdBytes optId padOpt) := by
  cases optId with
  | none =>
    dsimp only [preKeyIdBytes, ptsToU32] at hpad ⊢
    have h := (ptsTo_append (addr := ptr) (dq := dq) (bs1 := leBytes32 0#32) (bs2 := padOpt) (by simp [hpad])).symm
    simpa [show (leBytes32 0#32).length = 4 by simp] using h
  | some id =>
    dsimp only [preKeyIdBytes, ptsToU32]
    have h := (ptsTo_append (addr := ptr) (dq := dq) (bs1 := leBytes32 1#32) (bs2 := leBytes32 id) (by simp)).symm
    simpa [show (leBytes32 1#32).length = 4 by simp] using h

@[expose] def ClonedOptPpkParts (block : BitVec 64 → Nat → SepProp)
    (wCap wBuf : BitVec 64) (wOpt0 wOpt1 : BitVec 32) (wTs : BitVec 64) (wSpk : BitVec 32) (opt : Option ProtoPendingPreKeyData) : SepProp :=
  match opt with
  | none => ⌜wCap = vecNoneNicheWord⌝
  | some p =>
    ∃ₛ padOpt : List (BitVec 8),
      ⌜(match p.preKeyId with | none => padOpt.length = 4 | some _ => padOpt.length = 0) ∧
        wCap = BitVec.ofNat 64 p.baseKey.length ∧ leBytes32 wOpt0 ++ leBytes32 wOpt1 = preKeyIdBytes p.preKeyId padOpt ∧
        wTs = p.timestamp ∧ wSpk = p.signedPreKeyId⌝ ∗ ClonedVecParts block wBuf p.baseKey

theorem pack_clonedOptPpkParts {block : BitVec 64 → Nat → SepProp} {hdrPtr wCap wBuf : BitVec 64}
    {wOpt0 wOpt1 : BitVec 32} {wTs : BitVec 64} {wSpk : BitVec 32} {padEnd : List (BitVec 8)} {opt : Option ProtoPendingPreKeyData}
    (hhdr : hdrPtr.toNat + 48 ≤ 2 ^ 64) (hpadEnd : padEnd.length = 4) :
    (ptsToU64 hdrPtr .full wCap ∗ ptsToU64 (hdrPtr + 8#64) .full wBuf ∗ ptsToU64 (hdrPtr + 16#64) .full wCap ∗
      ptsTo (hdrPtr + 24#64) .full (leBytes32 wOpt0) ∗ ptsTo (hdrPtr + 28#64) .full (leBytes32 wOpt1) ∗
      ptsToU64 (hdrPtr + 32#64) .full wTs ∗ ptsToU32 (hdrPtr + 40#64) .full wSpk ∗ ptsTo (hdrPtr + 44#64) .full padEnd ∗
      ClonedOptPpkParts block wCap wBuf wOpt0 wOpt1 wTs wSpk opt) ⊢ OptPendingPreKeyOwn block hdrPtr .full opt := by
  have mOpt : (ptsTo (hdrPtr + 24#64) .full (leBytes32 wOpt0) ∗ ptsTo (hdrPtr + 28#64) .full (leBytes32 wOpt1)) = ptsTo (hdrPtr + 24#64) .full (leBytes32 wOpt0 ++ leBytes32 wOpt1) := by
    have h := (ptsTo_append (addr := hdrPtr + 24#64) (dq := .full) (bs1 := leBytes32 wOpt0) (bs2 := leBytes32 wOpt1) (by simp)).symm
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using h
  cases opt with
  | none =>
    dsimp only [ClonedOptPpkParts, OptPendingPreKeyOwn]; sep_rw [Entails.of_eq mOpt]
    refine Entails.trans (by sep_frame : _ ⊢ ⌜wCap = vecNoneNicheWord⌝ ∗ ptsToU64 hdrPtr .full wCap ∗ ptsToU64 (hdrPtr + 8#64) .full wBuf ∗ ptsToU64 (hdrPtr + 16#64) .full wCap ∗ ptsTo (hdrPtr + 24#64) .full (leBytes32 wOpt0 ++ leBytes32 wOpt1) ∗ ptsToU64 (hdrPtr + 32#64) .full wTs ∗ ptsToU32 (hdrPtr + 40#64) .full wSpk ∗ ptsTo (hdrPtr + 44#64) .full padEnd) (pure_sepConj_elim_left fun hw => ?_); subst hw
    let bOpt := leBytes32 wOpt0 ++ leBytes32 wOpt1
    have a1 := (ptsTo_append (addr := hdrPtr + 8#64) (dq := .full) (bs1 := leBytes64 wBuf) (bs2 := leBytes64 vecNoneNicheWord) (by simp)).symm
    have a2 := (ptsTo_append (addr := hdrPtr + 8#64) (dq := .full) (bs1 := leBytes64 wBuf ++ leBytes64 vecNoneNicheWord) (bs2 := bOpt) (by simp [bOpt])).symm
    have a3 := (ptsTo_append (addr := hdrPtr + 8#64) (dq := .full) (bs1 := (leBytes64 wBuf ++ leBytes64 vecNoneNicheWord) ++ bOpt) (bs2 := leBytes64 wTs) (by simp [bOpt])).symm
    have a4 := (ptsTo_append (addr := hdrPtr + 8#64) (dq := .full) (bs1 := ((leBytes64 wBuf ++ leBytes64 vecNoneNicheWord) ++ bOpt) ++ leBytes64 wTs) (bs2 := leBytes32 wSpk) (by simp [bOpt])).symm
    have a5 := (ptsTo_append (addr := hdrPtr + 8#64) (dq := .full) (bs1 := (((leBytes64 wBuf ++ leBytes64 vecNoneNicheWord) ++ bOpt) ++ leBytes64 wTs) ++ leBytes32 wSpk) (bs2 := padEnd) (by simp [bOpt, hpadEnd])).symm
    simp only [List.length_append, show (leBytes64 wBuf).length = 8 by simp, show (leBytes64 vecNoneNicheWord).length = 8 by simp, show bOpt.length = 8 by simp [bOpt], show (leBytes64 wTs).length = 8 by simp, show (leBytes32 wSpk).length = 4 by simp, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at a1 a2 a3 a4 a5
    refine Entails.trans ?_ (sepExists_intro _ (((((leBytes64 wBuf ++ leBytes64 vecNoneNicheWord) ++ bOpt) ++ leBytes64 wTs) ++ leBytes32 wSpk) ++ padEnd))
    rw [pure_eq_emp ⟨hhdr, by simp [bOpt, hpadEnd]⟩, emp_sepConj]; sep_rw [Entails.of_eq a1]; sep_rw [Entails.of_eq a2]; sep_rw [Entails.of_eq a3]; sep_rw [Entails.of_eq a4]; sep_rw [Entails.of_eq a5]; sep_frame
  | some p =>
    dsimp only [ClonedOptPpkParts, OptPendingPreKeyOwn]; sep_rw [Entails.of_eq mOpt]
    simp only [Carbon.sepExists_sepConj_right]
    refine sepExists_elim fun padOpt => Entails.trans (by sep_frame : _ ⊢ ⌜(match p.preKeyId with | none => padOpt.length = 4 | some _ => padOpt.length = 0) ∧ wCap = BitVec.ofNat 64 p.baseKey.length ∧ leBytes32 wOpt0 ++ leBytes32 wOpt1 = preKeyIdBytes p.preKeyId padOpt ∧ wTs = p.timestamp ∧ wSpk = p.signedPreKeyId⌝ ∗ (ptsToU64 hdrPtr .full wCap ∗ ptsToU64 (hdrPtr + 8#64) .full wBuf ∗ ptsToU64 (hdrPtr + 16#64) .full wCap ∗ ClonedVecParts block wBuf p.baseKey) ∗ ptsTo (hdrPtr + 24#64) .full (leBytes32 wOpt0 ++ leBytes32 wOpt1) ∗ ptsToU64 (hdrPtr + 32#64) .full wTs ∗ ptsToU32 (hdrPtr + 40#64) .full wSpk ∗ ptsTo (hdrPtr + 44#64) .full padEnd)
      (pure_sepConj_elim_left fun ⟨hpadOpt, eCap, eOpt, eTs, eSpk⟩ => ?_)
    subst eCap eTs eSpk; rw [eOpt]
    refine Entails.trans ?_ (sepExists_intro _ padEnd); rw [pure_eq_emp ⟨hhdr, hpadEnd⟩, emp_sepConj]
    sep_rw [pack_clonedVecParts (by omega : hdrPtr.toNat + 24 ≤ 2 ^ 64)]
    revert hpadOpt; cases p.preKeyId <;> intro hpadOpt
    · dsimp only; rw [← optPreKeyId_eq_ptsTo (hdrPtr + 24#64) .full none padOpt hpadOpt]; dsimp only
      have hid_pack : (ptsToU32 (hdrPtr + 24#64) .full 0#32 ∗ ptsTo ((hdrPtr + 24#64) + 4#64) .full padOpt) ⊢
          (∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗ ptsToU32 (hdrPtr + 24#64) .full 0#32 ∗ ptsTo (hdrPtr + 28#64) .full padId) := by
        refine Entails.trans ?_ (sepExists_intro _ padOpt); rw [pure_eq_emp hpadOpt, emp_sepConj, show (hdrPtr + 24#64) + 4#64 = hdrPtr + 28#64 by bv_omega]; exact Entails.rfl
      sep_rw [hid_pack]; sep_frame
    · rename_i id; dsimp only; rw [← optPreKeyId_eq_ptsTo (hdrPtr + 24#64) .full (some id) padOpt hpadOpt]; dsimp only
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame

@[expose] def ClonedOptPkbParts (block : BitVec 64 → Nat → SepProp) (wCap wBuf : BitVec 64) (wId : BitVec 32) (opt : Option ProtoPendingKyberData) : SepProp :=
  match opt with
  | none => ⌜wCap = vecNoneNicheWord⌝
  | some p => ⌜wCap = BitVec.ofNat 64 p.ciphertext.length ∧ wId = p.preKeyId⌝ ∗ ClonedVecParts block wBuf p.ciphertext

theorem pack_clonedOptPkbParts {block : BitVec 64 → Nat → SepProp} {hdrPtr wCap wBuf : BitVec 64} {wId : BitVec 32} {pad : List (BitVec 8)} {opt : Option ProtoPendingKyberData}
    (hhdr : hdrPtr.toNat + 32 ≤ 2 ^ 64) (hpad : pad.length = 4) :
    (ptsToU64 hdrPtr .full wCap ∗ ptsToU64 (hdrPtr + 8#64) .full wBuf ∗ ptsToU64 (hdrPtr + 16#64) .full wCap ∗ ptsToU32 (hdrPtr + 24#64) .full wId ∗ ptsTo (hdrPtr + 28#64) .full pad ∗ ClonedOptPkbParts block wCap wBuf wId opt) ⊢
    OptPendingKyberOwn block hdrPtr .full opt := by
  cases opt with
  | none =>
    dsimp only [ClonedOptPkbParts, OptPendingKyberOwn]
    have hp : (ptsToU64 hdrPtr .full wCap ∗ ptsToU64 (hdrPtr + 8#64) .full wBuf ∗ ptsToU64 (hdrPtr + 16#64) .full wCap ∗ ptsToU32 (hdrPtr + 24#64) .full wId ∗ ptsTo (hdrPtr + 28#64) .full pad ∗ ⌜wCap = vecNoneNicheWord⌝) = (⌜wCap = vecNoneNicheWord⌝ ∗ ptsToU64 hdrPtr .full wCap ∗ ptsToU64 (hdrPtr + 8#64) .full wBuf ∗ ptsToU64 (hdrPtr + 16#64) .full wCap ∗ ptsToU32 (hdrPtr + 24#64) .full wId ∗ ptsTo (hdrPtr + 28#64) .full pad) := by sep_perm
    rw [hp]; refine pure_sepConj_elim_left fun hw => ?_; subst hw
    have ha1 := (ptsTo_append (addr := hdrPtr + 8#64) (dq := .full) (bs1 := leBytes64 wBuf) (bs2 := leBytes64 vecNoneNicheWord) (by simp)).symm
    have ha2 := (ptsTo_append (addr := hdrPtr + 8#64) (dq := .full) (bs1 := leBytes64 wBuf ++ leBytes64 vecNoneNicheWord) (bs2 := leBytes32 wId) (by simp)).symm
    have ha3 := (ptsTo_append (addr := hdrPtr + 8#64) (dq := .full) (bs1 := (leBytes64 wBuf ++ leBytes64 vecNoneNicheWord) ++ leBytes32 wId) (bs2 := pad) (by simp [hpad])).symm
    simp only [List.length_append, show (leBytes64 wBuf).length = 8 by simp, show (leBytes64 vecNoneNicheWord).length = 8 by simp, show (leBytes32 wId).length = 4 by simp, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at ha1 ha2 ha3
    refine Entails.trans ?_ (sepExists_intro _ (((leBytes64 wBuf ++ leBytes64 vecNoneNicheWord) ++ leBytes32 wId) ++ pad))
    rw [pure_eq_emp ⟨hhdr, by simp [hpad]⟩, emp_sepConj, ← ha3, ← ha2, ← ha1]; sep_frame
  | some p =>
    dsimp only [ClonedOptPkbParts, OptPendingKyberOwn]
    have hp : (ptsToU64 hdrPtr .full wCap ∗ ptsToU64 (hdrPtr + 8#64) .full wBuf ∗ ptsToU64 (hdrPtr + 16#64) .full wCap ∗ ptsToU32 (hdrPtr + 24#64) .full wId ∗ ptsTo (hdrPtr + 28#64) .full pad ∗ (⌜wCap = BitVec.ofNat 64 p.ciphertext.length ∧ wId = p.preKeyId⌝ ∗ ClonedVecParts block wBuf p.ciphertext)) = (⌜wCap = BitVec.ofNat 64 p.ciphertext.length ∧ wId = p.preKeyId⌝ ∗ (ptsToU64 hdrPtr .full wCap ∗ ptsToU64 (hdrPtr + 8#64) .full wBuf ∗ ptsToU64 (hdrPtr + 16#64) .full wCap ∗ ClonedVecParts block wBuf p.ciphertext) ∗ ptsToU32 (hdrPtr + 24#64) .full wId ∗ ptsTo (hdrPtr + 28#64) .full pad) := by sep_perm
    rw [hp]; refine pure_sepConj_elim_left fun ⟨hc, hi⟩ => ?_; subst hc hi
    refine Entails.trans ?_ (sepExists_intro _ pad); rw [pure_eq_emp ⟨hhdr, hpad⟩, emp_sepConj]; sep_rw [pack_clonedVecParts (by omega : hdrPtr.toNat + 24 ≤ 2 ^ 64)]; sep_frame

/-! ## 2. `receiver_chains` Slice-Clone Loop (`clone_rc_loop_gen` & `clone_rc_loop`, `0x18c..0x1dc`) -/

set_option maxHeartbeats 400000 in
theorem clone_rc_loop_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block srcBlock : BitVec 64 → Nat → SepProp) (allocStackNeed : Nat)
    (chPhys chSlots : ProtoChainData → Nat) (dq : Dfrac)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureCloneAtom pl)
    (hchain : ∀ (sretPtr srcPtr : BitVec 64) (ch : ProtoChainData) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) ctx
        (protoChainCloneCostSpec heap block srcBlock chPhys chSlots sretPtr srcPtr dq ch pa sa allocStackNeed))
    (spF sretPtr srcPtr outChsBuf : BitVec 64) (rb0 : MachineRegs) (hsp_al : spF.toNat % 16 = 0) (hsp448 : spF.toNat + 448 ≤ 2 ^ 64) (totalLen : Nat) :
    ∀ (doneBytes : Nat) (rem : List ProtoChainData) (srcElemPtr : BitVec 64) (pa sa : Nat) (rb : MachineRegs) (Frame : SepProp) (finalPost : BitVec 64 → SepProp),
      rem ≠ [] → doneBytes + 104 * rem.length < 2 ^ 63 → outChsBuf.toNat + doneBytes + 104 * rem.length ≤ 2 ^ 64 →
      (∀ ch ∈ rem, ProtoChainCloneBounded ch) → chainSliceCost chPhys rem ≤ pa → chainSliceCost chSlots rem ≤ sa →
      rb.sp = spF → rb.x29 = spF + 352#64 → rb.x21 = spF + 216#64 → rb.x19 = sretPtr → rb.x25 = srcPtr →
      rb.x26 = BitVec.ofNat 64 totalLen → rb.x27 = outChsBuf → rb.x22 = BitVec.ofNat 64 (doneBytes + 104 * rem.length) →
      rb.x20 = BitVec.ofNat 64 doneBytes → rb.x23 = BitVec.ofNat 64 rem.length → rb.x1 = srcElemPtr → SimdCsEq rb0 rb →
      (∀ rb' : MachineRegs, rb'.sp = spF → rb'.x29 = spF + 352#64 → rb'.x21 = spF + 216#64 → rb'.x19 = sretPtr → rb'.x25 = srcPtr → rb'.x26 = BitVec.ofNat 64 totalLen → rb'.x27 = outChsBuf → SimdCsEq rb0 rb' →
        Reaches onExit (pl.atomAddr sessionStructureCloneAtom.id + 0x1e0#64)
          (ctx ∗ regsOwn rb' ∗ StackBelow spF (208 + allocStackNeed) ∗ ProtoChainSliceOwn block (outChsBuf + BitVec.ofNat 64 doneBytes) .full rem ∗ ProtoChainSliceOwn srcBlock srcElemPtr dq rem ∗ ptsToUninit (spF + 216#64) 104 ∗ heap (pa - chainSliceCost chPhys rem) (sa - chainSliceCost chSlots rem) ∗ Frame) finalPost) →
      Reaches onExit (pl.atomAddr sessionStructureCloneAtom.id + 0x18c#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spF (208 + allocStackNeed) ∗ ptsToUninit (outChsBuf + BitVec.ofNat 64 doneBytes) (104 * rem.length) ∗ ProtoChainSliceOwn srcBlock srcElemPtr dq rem ∗ ptsToUninit (spF + 216#64) 104 ∗ heap pa sa ∗ Frame) finalPost
  | _, [], _, _, _, _, _, _, hne, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd rfl hne
  | doneBytes, ch :: chs, srcElemPtr, pa, sa, rb, Frame, finalPost, _, htot63, houtBnd, hallBnd, hpa, hsa, e_sp, e_29, e_21, e_19, e_25, e_26, e_27, e_22, e_20, e_23, e_1, hsimd0, hcont => by
    have hven_c := hpl.no_veneers sessionStructureCloneAtom.id 0x1a4
    have hchBnd : ProtoChainCloneBounded ch := hallBnd ch (List.mem_cons_self ..)
    have hrem63 : (ch :: chs).length < 2 ^ 63 := by simp only [List.length_cons] at htot63 ⊢; omega
    have htot_ne : BitVec.ofNat 64 (doneBytes + 104 * (ch :: chs).length) ≠ BitVec.ofNat 64 doneBytes := by
      intro heq; have ht := congrArg BitVec.toNat heq; rw [ofNat64_toNat (by omega), ofNat64_toNat (by simp only [List.length_cons] at htot63; omega)] at ht; simp only [List.length_cons] at ht; omega
    generalize houtE : outChsBuf + BitVec.ofNat 64 doneBytes = outElemPtr at hcont ⊢
    have houtElem104 : outElemPtr.toNat + 104 ≤ 2 ^ 64 := by
      rw [← houtE, BitVec.toNat_add, ofNat64_toNat (by simp only [List.length_cons] at htot63; omega), Nat.mod_eq_of_lt (by simp only [List.length_cons] at houtBnd; omega)]; simp only [List.length_cons] at houtBnd; omega
    have hcarve104 : ptsToUninit outElemPtr (104 * (ch :: chs).length) = (ptsToUninit outElemPtr 104 ∗ ptsToUninit (outElemPtr + 104#64) (104 * chs.length)) := by
      have htot_out : outElemPtr.toNat + 104 * (ch :: chs).length ≤ 2 ^ 64 := by
        rw [← houtE, BitVec.toNat_add, ofNat64_toNat (by simp only [List.length_cons] at htot63; omega), Nat.mod_eq_of_lt (by simp only [List.length_cons] at houtBnd; omega)]; exact houtBnd
      have := ptsToUninit_add (addr := outElemPtr) (m := 104) (n := 104 * chs.length) (by simp only [List.length_cons] at htot_out; omega)
      simpa [List.length_cons, Nat.mul_add, Nat.add_comm] using this
    have hscratch104 : (spF + 216#64).toNat + 104 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (216#64 : BitVec 64).toNat = 216 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    dsimp only [ProtoChainSliceOwn]; sep_rw [Entails.of_eq hcarve104]
    have hrb_in : rb = { rb with sp := spF, x29 := spF + 352#64, x21 := spF + 216#64, x19 := sretPtr, x25 := srcPtr, x26 := BitVec.ofNat 64 totalLen, x27 := outChsBuf, x22 := BitVec.ofNat 64 (doneBytes + 104 * (ch :: chs).length), x20 := BitVec.ofNat 64 doneBytes, x23 := BitVec.ofNat 64 (ch :: chs).length, x1 := srcElemPtr } := by
      cases rb; dsimp only at e_sp e_29 e_21 e_19 e_25 e_26 e_27 e_22 e_20 e_23 e_1 ⊢; rw [e_sp, e_29, e_21, e_19, e_25, e_26, e_27, e_22, e_20, e_23, e_1]
    rw [hrb_in]; simp only [chainSliceCost] at hpa hsa
    sym_steps to 0x190; sym_branch hbr_eq
    · exfalso; simp only [beq_iff_eq] at hbr_eq; exact htot_ne hbr_eq
    · sym_steps to 0x1a4; rw [houtE, show (spF + 352#64) - 136#64 = spF + 216#64 by bv_omega]
      have hp_ch : chPhys ch ≤ pa := by omega
      have hs_ch : chSlots ch ≤ sa := by omega
      sym_call (hchain (spF + 216#64) srcElemPtr ch pa sa)
      have hsimd1 := simdCsEq_step hsimd0 ‹CalleeSavedPreserved _ _›
      have hrel := reloc_protoChain block .full ch (spF + 216#64) outElemPtr houtElem104
      dsimp only at hrel; sep_rw [hrel]; sym_open_inv as ⟨bsCh, hbsCh, hwandCh⟩
      sym_steps to 0x1dc
      have h48_32 : leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bsCh 48 32) 0) ++ leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bsCh 48 32) 16) =
          leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bsCh 48 16) 0) ++ leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bsCh 64 16) 0) := by
        rw [leBytes128_pair_of_len32 (by simp [Carbon.Pure.readSlice, hbsCh]), leBytes128_slice bsCh 48 (by omega), leBytes128_slice bsCh 64 (by omega), drop_take_merge bsCh 48 16 16]; rfl
      simp only [BitVec.add_assoc, BitVec.reduceAdd, h48_32]
      sep_rw [reconstruct_104_rc bsCh outElemPtr hbsCh]
      have happlyWand : (ptsTo outElemPtr .full bsCh ∗ (ptsTo outElemPtr .full bsCh -∗ ProtoChainOwn block outElemPtr .full ch)) ⊢ ProtoChainOwn block outElemPtr .full ch := by
        have hp : (ptsTo outElemPtr .full bsCh ∗ (ptsTo outElemPtr .full bsCh -∗ ProtoChainOwn block outElemPtr .full ch)) = ((ptsTo outElemPtr .full bsCh -∗ ProtoChainOwn block outElemPtr .full ch) ∗ ptsTo outElemPtr .full bsCh) := by sep_perm
        rw [hp]; exact sepImp_mp _ _
      sep_rw [happlyWand]
      refine reaches_forget_ptsTo (spF + 216#64) 104 (by sep_frame; exact Entails.rfl) hbsCh ?_
      have hlen1 : chs.length + 1 < 2 ^ 64 := by simp only [List.length_cons] at hrem63; omega
      have hsub1 : BitVec.ofNat 64 (chs.length + 1) - 1#64 = BitVec.ofNat 64 chs.length := by
        apply BitVec.eq_of_toNat_eq
        have hle : 1#64 ≤ BitVec.ofNat 64 (chs.length + 1) := by rw [BitVec.le_def, ofNat64_toNat hlen1, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
        rw [BitVec.toNat_sub_of_le hle, ofNat64_toNat hlen1, show (1#64 : BitVec 64).toNat = 1 from rfl, ofNat64_toNat (by omega)]; omega
      have hadd104 : BitVec.ofNat 64 doneBytes + 104#64 = BitVec.ofNat 64 (doneBytes + 104) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, ofNat64_toNat (by simp only [List.length_cons] at htot63; omega), show (104#64 : BitVec 64).toNat = 104 from rfl, Nat.mod_eq_of_lt (by simp only [List.length_cons] at htot63; omega), ofNat64_toNat (by simp only [List.length_cons] at htot63; omega)]
      rw [hsub1, hadd104]
      cases chs with
      | nil =>
        simp only [List.length_nil] at *; sym_branch hbr_done
        sym_bind_regs rbEnd
        refine Reaches.mono_pre ?_ (hcont rbEnd rfl rfl rfl rfl rfl rfl rfl (by obtain ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩ := hsimd1; exact ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩))
        dsimp only [ProtoChainSliceOwn, chainSliceCost]
        simp only [Nat.mul_zero, Nat.add_zero, ptsToUninit_zero]; sep_frame
      | cons ch2 chs2 =>
        sym_branch hbr_done
        · have htot_eq : doneBytes + 104 * (ch :: ch2 :: chs2).length = (doneBytes + 104) + 104 * (ch2 :: chs2).length := by simp only [List.length_cons]; omega
          have hout_next : outElemPtr + 104#64 = outChsBuf + BitVec.ofNat 64 (doneBytes + 104) := by rw [← houtE, BitVec.add_assoc, hadd104]
          rw [htot_eq, hout_next]
          refine Reaches.mono_pre (P' := ctx ∗ regsOwn _ ∗ StackBelow spF (208 + allocStackNeed) ∗ ptsToUninit (outChsBuf + BitVec.ofNat 64 (doneBytes + 104)) (104 * (ch2 :: chs2).length) ∗ ProtoChainSliceOwn srcBlock (srcElemPtr + 104#64) dq (ch2 :: chs2) ∗ ptsToUninit (spF + 216#64) 104 ∗ heap (pa - chPhys ch) (sa - chSlots ch) ∗ (ProtoChainOwn block outElemPtr .full ch ∗ ProtoChainOwn srcBlock srcElemPtr dq ch ∗ Frame))
            (by sep_frame) ?_
          exact clone_rc_loop_gen heap block srcBlock allocStackNeed chPhys chSlots dq hpl hcode hchain spF sretPtr srcPtr outChsBuf rb0 hsp_al hsp448 totalLen (doneBytes + 104) (ch2 :: chs2) (srcElemPtr + 104#64) (pa - chPhys ch) (sa - chSlots ch) _ _ finalPost
            (List.cons_ne_nil _ _) (by omega) (by omega) (fun u hu => hallBnd u (List.mem_cons_of_mem _ hu)) (by omega) (by omega)
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by obtain ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩ := hsimd1; exact ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩)
            (fun rb' a1 a2 a3 a4 a5 a6 a7 hs => Reaches.mono_pre (by rw [← hout_next]; dsimp only [ProtoChainSliceOwn, chainSliceCost]; simp only [Nat.sub_sub]; sep_frame) (hcont rb' a1 a2 a3 a4 a5 a6 a7 hs))
        · exfalso; simp only [bne_eq_false_iff_eq] at hbr_done
          have := (ofNat64_eq_zero_iff (by simp only [List.length_cons] at hrem63 ⊢; omega)).mp (beq_iff_eq.mpr hbr_done); simp at this

/-! ## 3. Epilogue (`0x384..0x450`) & Tail `Vec<u8>` Stage (`alice_base_key` + `pq_ratchet_state`) -/

set_option maxHeartbeats 400000 in
private theorem ss_clone_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (dq : Dfrac) (sd : ProtoSessionData)
    (hcode : ctx ⊢ CodeAtomLoaded sessionStructureCloneAtom pl)
    (rb0 : MachineRegs) (hsp_bound : 448 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 448#64).toNat % 16 = 0) (hsret344 : rb0.x0.toNat + 344 ≤ 2 ^ 64)
    (paEnd saEnd : Nat)
    (SrcFull : SepProp) (hpackSrc : SrcFull ⊢ SessionStructureOwn srcBlock rb0.x1 dq sd)
    (oLoc oRem oRoot oChs oAlice oPq wSc0 wPpkCap wPpkBuf wPpkTs wPkbCap wPkbBuf : BitVec 64)
    (wPpkOpt0 wPpkOpt1 wPpkSpk wPkbId : BitVec 32) (q70 q80 q90 qa0 qb0 qc0 : BitVec 128)
    (rbE : MachineRegs)
    (e_sp : rbE.sp = rb0.sp - 448#64) (e_29 : rbE.x29 = (rb0.sp - 448#64) + 352#64) (e_19 : rbE.x19 = rb0.x0)
    (e_26 : rbE.x26 = BitVec.ofNat 64 sd.receiverChains.length) (e_27 : rbE.x27 = oChs)
    (e_28 : rbE.x28 = wPpkCap) (e_23 : rbE.x23.truncate 32 = wPpkOpt0) (e_24 : rbE.x24.truncate 32 = wPpkOpt1)
    (e_21 : rbE.x21 = BitVec.ofNat 64 sd.aliceBaseKey.length) (e_20 : rbE.x20 = oAlice)
    (e_22 : rbE.x22 = BitVec.ofNat 64 sd.pqRatchetState.length) (e_25 : rbE.x25 = oPq)
    (hd8_reg : rbE.simd.v8.truncate 64 = word64OfBytesLE (leBytes32 sd.remoteRegistrationId ++ leBytes32 sd.localRegistrationId) 0)
    (hsimdE : SimdCs9_15 rb0 rbE) :
    let spF := rb0.sp - 448#64
    Reaches onExit (pl.atomAddr sessionStructureCloneAtom.id + 0x384#64)
      (ctx ∗ regsOwn rbE ∗ StackBelow spF (208 + m.mallocStackNeed) ∗ ptsToUninit rb0.x0 344 ∗
        ClonedVecParts m.Block oLoc sd.localIdentityPublic ∗ ClonedVecParts m.Block oRem sd.remoteIdentityPublic ∗
        ClonedVecParts m.Block oRoot sd.rootKey ∗ ClonedVecChainParts m.Block oChs sd.receiverChains ∗
        ClonedVecParts m.Block oAlice sd.aliceBaseKey ∗ ClonedVecParts m.Block oPq sd.pqRatchetState ∗
        ClonedOptScParts m.Block (rb0.x0 + 0x90#64) wSc0 q70 q80 q90 qa0 qb0 qc0 sd.senderChain ∗
        ClonedOptPpkParts m.Block wPpkCap wPpkBuf wPpkOpt0 wPpkOpt1 wPpkTs wPpkSpk sd.pendingPreKey ∗
        ClonedOptPkbParts m.Block wPkbCap wPkbBuf wPkbId sd.pendingKyberPreKey ∗
        (ptsToUninit spF 8 ∗ ptsTo (spF + 8#64) .full (leBytes64 wPkbBuf) ∗ ptsTo (spF + 16#64) .full (leBytes64 wPpkTs) ∗ ptsTo (spF + 24#64) .full (leBytes64 wPpkBuf) ∗
          ptsTo (spF + 32#64) .full (leBytes32 wPkbId) ∗ ptsTo (spF + 36#64) .full (leBytes32 wPpkSpk) ∗ ptsTo (spF + 40#64) .full (leBytes64 wPkbCap) ∗ ptsTo (spF + 48#64) .full (leBytes64 wSc0) ∗
          ptsToUninit (spF + 56#64) 4 ∗ ptsTo (spF + 60#64) .full (leBytes32 sd.previousCounter) ∗ ptsTo (spF + 64#64) .full (leBytes64 oRoot) ∗ ptsTo (spF + 72#64) .full (leBytes64 (BitVec.ofNat 64 sd.rootKey.length)) ∗
          ptsTo (spF + 80#64) .full (leBytes64 oRem) ∗ ptsTo (spF + 88#64) .full (leBytes64 (BitVec.ofNat 64 sd.remoteIdentityPublic.length)) ∗ ptsTo (spF + 96#64) .full (leBytes64 oLoc) ∗
          ptsToUninit (spF + 104#64) 4 ∗ ptsTo (spF + 108#64) .full (leBytes32 sd.sessionVersion) ∗
          ptsTo (spF + 112#64) .full (leBytes128 q70 ++ leBytes128 q80) ∗ ptsTo (spF + 144#64) .full (leBytes128 q90 ++ leBytes128 qa0) ∗ ptsTo (spF + 176#64) .full (leBytes128 qb0 ++ leBytes128 qc0) ∗
          ptsToUninit (spF + 208#64) 8 ∗ ptsToUninit (spF + 216#64) 104 ∗ ptsToUninit (spF + 320#64) 16 ∗
          ptsTo (spF + 336#64) .full (leBytes64 (rb0.simd.v8.truncate 64)) ∗ ptsTo (spF + 344#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
          ptsTo (spF + 352#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ ptsTo (spF + 368#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗ ptsTo (spF + 384#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
          ptsTo (spF + 400#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗ ptsTo (spF + 416#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗ ptsTo (spF + 432#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ∗
        SrcFull ∗ m.Heap paEnd saEnd)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (656 + m.mallocStackNeed) ∗
        (SessionStructureOwn m.Block rb0.x0 .full sd ∗ SessionStructureOwn srcBlock rb0.x1 dq sd ∗
          m.Heap paEnd saEnd)) := by
  intro spF
  have m10 : (ptsTo (spF + 16#64) .full (leBytes64 wPpkTs) ∗ ptsTo (spF + 24#64) .full (leBytes64 wPpkBuf)) = ptsTo (spF + 16#64) .full (leBytes64 wPpkTs ++ leBytes64 wPpkBuf) := by
    have h := ptsToU64_pair_eq (spF + 16#64) wPpkTs wPpkBuf; simpa [ptsToU64, BitVec.add_assoc, BitVec.reduceAdd] using h
  have m40 : (ptsTo (spF + 64#64) .full (leBytes64 oRoot) ∗ ptsTo (spF + 72#64) .full (leBytes64 (BitVec.ofNat 64 sd.rootKey.length))) = ptsTo (spF + 64#64) .full (leBytes64 oRoot ++ leBytes64 (BitVec.ofNat 64 sd.rootKey.length)) := by
    have h := ptsToU64_pair_eq (spF + 64#64) oRoot (BitVec.ofNat 64 sd.rootKey.length); simpa [ptsToU64, BitVec.add_assoc, BitVec.reduceAdd] using h
  have m50 : (ptsTo (spF + 80#64) .full (leBytes64 oRem) ∗ ptsTo (spF + 88#64) .full (leBytes64 (BitVec.ofNat 64 sd.remoteIdentityPublic.length))) = ptsTo (spF + 80#64) .full (leBytes64 oRem ++ leBytes64 (BitVec.ofNat 64 sd.remoteIdentityPublic.length)) := by
    have h := ptsToU64_pair_eq (spF + 80#64) oRem (BitVec.ofNat 64 sd.remoteIdentityPublic.length); simpa [ptsToU64, BitVec.add_assoc, BitVec.reduceAdd] using h
  sep_rw [Entails.of_eq m10]; sep_rw [Entails.of_eq m40]; sep_rw [Entails.of_eq m50]
  have hrE : rbE = { rbE with sp := spF, x29 := spF + 352#64, x19 := rb0.x0, x26 := BitVec.ofNat 64 sd.receiverChains.length, x27 := oChs, x28 := wPpkCap, x21 := BitVec.ofNat 64 sd.aliceBaseKey.length, x20 := oAlice, x22 := BitVec.ofNat 64 sd.pqRatchetState.length, x25 := oPq } := by
    cases rbE; dsimp only at e_sp e_29 e_19 e_26 e_27 e_28 e_21 e_20 e_22 e_25 ⊢; rw [e_sp, e_29, e_19, e_26, e_27, e_28, e_21, e_20, e_22, e_25]
  rw [hrE]; dsimp only [spF]
  sym_steps; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps; sym_stack_free
  repeat rw [← ptsToU64_pair_eq]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [e_23, e_24, hd8_reg, leBytes64_pair32]
  have hsplitReg : ptsTo (rb0.x0 + 336#64) .full (leBytes32 sd.remoteRegistrationId ++ leBytes32 sd.localRegistrationId) =
      (ptsToU32 (rb0.x0 + 0x150#64) .full sd.remoteRegistrationId ∗ ptsToU32 (rb0.x0 + 0x154#64) .full sd.localRegistrationId) := by
    have h := ptsTo_append (addr := rb0.x0 + 0x150#64) (dq := .full) (bs1 := leBytes32 sd.remoteRegistrationId) (bs2 := leBytes32 sd.localRegistrationId) (by simp)
    simpa [ptsToU32, BitVec.add_assoc, BitVec.reduceAdd] using h
  sep_rw [Entails.of_eq hsplitReg]
  refine reaches_mat_uninit (rb0.x0 + 292#64) 4 (by sep_frame; exact Entails.rfl) fun padPpk hpPpk => ?_
  refine reaches_mat_uninit (rb0.x0 + 324#64) 4 (by sep_frame; exact Entails.rfl) fun padPkb hpPkb => ?_
  have hd8_fin : (BitVec.zeroExtend 128 (word64OfBytesLE (leBytes64 (rb0.simd.v8.truncate 64)) 0)).truncate 64 = rb0.simd.v8.truncate 64 := d8_restore_eq _
  obtain ⟨hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hsimdE
  rw [show 208 + m.mallocStackNeed + 448 = 656 + m.mallocStackNeed by omega]
  sym_ret
  have qLoc := pack_clonedVecParts (block := m.Block) (hdrPtr := rb0.x0) (outBuf := oLoc) (bs := sd.localIdentityPublic) (by omega)
  have qRem := pack_clonedVecParts (block := m.Block) (hdrPtr := rb0.x0 + 0x18#64) (outBuf := oRem) (bs := sd.remoteIdentityPublic) (by rw [BitVec.toNat_add, show (0x18#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega)
  have qRoot := pack_clonedVecParts (block := m.Block) (hdrPtr := rb0.x0 + 0x30#64) (outBuf := oRoot) (bs := sd.rootKey) (by rw [BitVec.toNat_add, show (0x30#64 : BitVec 64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]; omega)
  have qChs := pack_clonedVecChainParts (block := m.Block) (hdrPtr := rb0.x0 + 0x48#64) (outBuf := oChs) (chs := sd.receiverChains) (by rw [BitVec.toNat_add, show (0x48#64 : BitVec 64).toNat = 72 from rfl, Nat.mod_eq_of_lt (by omega)]; omega)
  have qAlice := pack_clonedVecParts (block := m.Block) (hdrPtr := rb0.x0 + 0x60#64) (outBuf := oAlice) (bs := sd.aliceBaseKey) (by rw [BitVec.toNat_add, show (0x60#64 : BitVec 64).toNat = 96 from rfl, Nat.mod_eq_of_lt (by omega)]; omega)
  have qPq := pack_clonedVecParts (block := m.Block) (hdrPtr := rb0.x0 + 0x78#64) (outBuf := oPq) (bs := sd.pqRatchetState) (by rw [BitVec.toNat_add, show (0x78#64 : BitVec 64).toNat = 120 from rfl, Nat.mod_eq_of_lt (by omega)]; omega)
  have qSc := pack_clonedOptScParts (block := m.Block) (dstSc := rb0.x0 + 0x90#64) (w0 := wSc0) (q70 := q70) (q80 := q80) (q90 := q90) (qa0 := qa0) (qb0 := qb0) (qc0 := qc0) (opt := sd.senderChain) (by rw [BitVec.toNat_add, show (0x90#64 : BitVec 64).toNat = 144 from rfl, Nat.mod_eq_of_lt (by omega)]; omega)
  have qPpk := pack_clonedOptPpkParts (block := m.Block) (hdrPtr := rb0.x0 + 0xf8#64) (wCap := wPpkCap) (wBuf := wPpkBuf) (wOpt0 := wPpkOpt0) (wOpt1 := wPpkOpt1) (wTs := wPpkTs) (wSpk := wPpkSpk) (padEnd := padPpk) (opt := sd.pendingPreKey) (by rw [BitVec.toNat_add, show (0xf8#64 : BitVec 64).toNat = 248 from rfl, Nat.mod_eq_of_lt (by omega)]; omega) hpPpk
  have qPkb := pack_clonedOptPkbParts (block := m.Block) (hdrPtr := rb0.x0 + 0x128#64) (wCap := wPkbCap) (wBuf := wPkbBuf) (wId := wPkbId) (pad := padPkb) (opt := sd.pendingKyberPreKey) (by rw [BitVec.toNat_add, show (0x128#64 : BitVec 64).toNat = 296 from rfl, Nat.mod_eq_of_lt (by omega)]; omega) hpPkb
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at qRem qRoot qChs qAlice qPq qSc qPpk qPkb
  dsimp only [ptsToU64, ptsToU32] at qLoc qRem qRoot qChs qAlice qPq qSc qPpk qPkb ⊢
  sep_rw [qLoc]; sep_rw [qRem]; sep_rw [qRoot]; sep_rw [qChs]; sep_rw [qAlice]; sep_rw [qPq]; sep_rw [qSc]; sep_rw [qPpk]; sep_rw [qPkb]
  sep_rw [hpackSrc]
  conv => rhs; pattern (SessionStructureOwn m.Block rb0.x0 .full sd); dsimp only [SessionStructureOwn, ptsToU32]
  rw [pure_eq_emp hsret344, emp_sepConj]; sep_frame

set_option maxHeartbeats 400000 in
theorem ss_clone_tail_vecs_end {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (dq : Dfrac) (sd : ProtoSessionData)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureCloneAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (rb0 : MachineRegs) (hsp_bound : 448 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 448#64).toNat % 16 = 0) (hsret344 : rb0.x0.toNat + 344 ≤ 2 ^ 64)
    (haliceMax : sd.aliceBaseKey.length ≤ MAX_MALLOC_REQ) (hpqMax : sd.pqRatchetState.length ≤ MAX_MALLOC_REQ)
    (paEnd saEnd pa7 sa7 : Nat)
    (hpa7_cost : pa7 - vecU8ClonePhysCost sd.aliceBaseKey - vecU8ClonePhysCost sd.pqRatchetState = paEnd)
    (hsa7_cost : sa7 - vecU8CloneSlotsCost sd.aliceBaseKey - vecU8CloneSlotsCost sd.pqRatchetState = saEnd)
    (hpa7_le : vecU8ClonePhysCost sd.aliceBaseKey + vecU8ClonePhysCost sd.pqRatchetState ≤ pa7)
    (hsa7_le : vecU8CloneSlotsCost sd.aliceBaseKey + vecU8CloneSlotsCost sd.pqRatchetState ≤ sa7)
    (cA cP : Nat) (bA bP : BitVec 64)
    (hleA : sd.aliceBaseKey.length ≤ cA) (hcA63 : cA < 2 ^ 63) (hbndA : bA.toNat + cA ≤ 2 ^ 64)
    (hleP : sd.pqRatchetState.length ≤ cP) (hcP63 : cP < 2 ^ 63) (hbndP : bP.toNat + cP ≤ 2 ^ 64)
    (SrcKeep : SepProp)
    (hpackSrc : (ptsToU64 (rb0.x1 + 96#64) dq (BitVec.ofNat 64 cA) ∗ ptsToU64 (rb0.x1 + 104#64) dq bA ∗ ptsToU64 (rb0.x1 + 112#64) dq (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗ (if cA = 0 then emp else ptsTo bA dq sd.aliceBaseKey ∗ if dq = .full then ptsToUninit (bA + BitVec.ofNat 64 sd.aliceBaseKey.length) (cA - sd.aliceBaseKey.length) ∗ srcBlock bA cA else emp) ∗
      ptsToU64 (rb0.x1 + 120#64) dq (BitVec.ofNat 64 cP) ∗ ptsToU64 (rb0.x1 + 128#64) dq bP ∗ ptsToU64 (rb0.x1 + 136#64) dq (BitVec.ofNat 64 sd.pqRatchetState.length) ∗ (if cP = 0 then emp else ptsTo bP dq sd.pqRatchetState ∗ if dq = .full then ptsToUninit (bP + BitVec.ofNat 64 sd.pqRatchetState.length) (cP - sd.pqRatchetState.length) ∗ srcBlock bP cP else emp) ∗ SrcKeep) ⊢ SessionStructureOwn srcBlock rb0.x1 dq sd)
    (oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs wPkbCap wPkbBuf : BitVec 64)
    (wPpkOpt0 wPpkOpt1 wPpkSpk wPkbId : BitVec 32) (q70 q80 q90 qa0 qb0 qc0 : BitVec 128)
    (rb7 : MachineRegs)
    (e_sp : rb7.sp = rb0.sp - 448#64) (e_29 : rb7.x29 = (rb0.sp - 448#64) + 352#64) (e_19 : rb7.x19 = rb0.x0) (e_25 : rb7.x25 = rb0.x1)
    (e_26 : rb7.x26 = BitVec.ofNat 64 sd.receiverChains.length) (e_27 : rb7.x27 = oChs)
    (e_28 : rb7.x28 = wPpkCap) (e_23 : rb7.x23.truncate 32 = wPpkOpt0) (e_24 : rb7.x24.truncate 32 = wPpkOpt1)
    (e_21 : rb7.x21 = BitVec.ofNat 64 sd.aliceBaseKey.length)
    (hd8_reg : rb7.simd.v8.truncate 64 = word64OfBytesLE (leBytes32 sd.remoteRegistrationId ++ leBytes32 sd.localRegistrationId) 0)
    (hsimd7 : SimdCs9_15 rb0 rb7) :
    let spF := rb0.sp - 448#64
    Reaches onExit (pl.atomAddr sessionStructureCloneAtom.id + if sd.aliceBaseKey.length = 0 then 0x374#64 else 0x2d8#64)
      (ctx ∗ regsOwn rb7 ∗ StackBelow spF (208 + m.mallocStackNeed) ∗ ptsToUninit rb0.x0 344 ∗
        ClonedVecParts m.Block oLoc sd.localIdentityPublic ∗ ClonedVecParts m.Block oRem sd.remoteIdentityPublic ∗
        ClonedVecParts m.Block oRoot sd.rootKey ∗ ClonedVecChainParts m.Block oChs sd.receiverChains ∗
        ClonedOptScParts m.Block (rb0.x0 + 0x90#64) wSc0 q70 q80 q90 qa0 qb0 qc0 sd.senderChain ∗
        ClonedOptPpkParts m.Block wPpkCap wPpkBuf wPpkOpt0 wPpkOpt1 wPpkTs wPpkSpk sd.pendingPreKey ∗
        ClonedOptPkbParts m.Block wPkbCap wPkbBuf wPkbId sd.pendingKyberPreKey ∗
        (ptsToUninit spF 8 ∗ ptsTo (spF + 8#64) .full (leBytes64 wPkbBuf) ∗ ptsTo (spF + 16#64) .full (leBytes64 wPpkTs) ∗ ptsTo (spF + 24#64) .full (leBytes64 wPpkBuf) ∗
          ptsTo (spF + 32#64) .full (leBytes32 wPkbId) ∗ ptsTo (spF + 36#64) .full (leBytes32 wPpkSpk) ∗ ptsTo (spF + 40#64) .full (leBytes64 wPkbCap) ∗ ptsTo (spF + 48#64) .full (leBytes64 wSc0) ∗
          ptsToUninit (spF + 56#64) 4 ∗ ptsTo (spF + 60#64) .full (leBytes32 sd.previousCounter) ∗ ptsTo (spF + 64#64) .full (leBytes64 oRoot) ∗ ptsTo (spF + 72#64) .full (leBytes64 (BitVec.ofNat 64 sd.rootKey.length)) ∗
          ptsTo (spF + 80#64) .full (leBytes64 oRem) ∗ ptsTo (spF + 88#64) .full (leBytes64 (BitVec.ofNat 64 sd.remoteIdentityPublic.length)) ∗ ptsTo (spF + 96#64) .full (leBytes64 oLoc) ∗
          ptsToUninit (spF + 104#64) 4 ∗ ptsTo (spF + 108#64) .full (leBytes32 sd.sessionVersion) ∗
          ptsTo (spF + 112#64) .full (leBytes128 q70 ++ leBytes128 q80) ∗ ptsTo (spF + 144#64) .full (leBytes128 q90 ++ leBytes128 qa0) ∗ ptsTo (spF + 176#64) .full (leBytes128 qb0 ++ leBytes128 qc0) ∗
          ptsToUninit (spF + 208#64) 8 ∗ ptsToUninit (spF + 216#64) 104 ∗ ptsToUninit (spF + 320#64) 16 ∗
          ptsTo (spF + 336#64) .full (leBytes64 (rb0.simd.v8.truncate 64)) ∗ ptsTo (spF + 344#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
          ptsTo (spF + 352#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ ptsTo (spF + 368#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗ ptsTo (spF + 384#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
          ptsTo (spF + 400#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗ ptsTo (spF + 416#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗ ptsTo (spF + 432#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ∗
        (ptsToU64 (rb0.x1 + 96#64) dq (BitVec.ofNat 64 cA) ∗ ptsToU64 (rb0.x1 + 104#64) dq bA ∗ ptsToU64 (rb0.x1 + 112#64) dq (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗ (if cA = 0 then emp else ptsTo bA dq sd.aliceBaseKey ∗ if dq = .full then ptsToUninit (bA + BitVec.ofNat 64 sd.aliceBaseKey.length) (cA - sd.aliceBaseKey.length) ∗ srcBlock bA cA else emp) ∗
          ptsToU64 (rb0.x1 + 120#64) dq (BitVec.ofNat 64 cP) ∗ ptsToU64 (rb0.x1 + 128#64) dq bP ∗ ptsToU64 (rb0.x1 + 136#64) dq (BitVec.ofNat 64 sd.pqRatchetState.length) ∗ (if cP = 0 then emp else ptsTo bP dq sd.pqRatchetState ∗ if dq = .full then ptsToUninit (bP + BitVec.ofNat 64 sd.pqRatchetState.length) (cP - sd.pqRatchetState.length) ∗ srcBlock bP cP else emp) ∗ SrcKeep) ∗
        m.Heap pa7 sa7)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (656 + m.mallocStackNeed) ∗
        (SessionStructureOwn m.Block rb0.x0 .full sd ∗ SessionStructureOwn srcBlock rb0.x1 dq sd ∗
          m.Heap paEnd saEnd)) := by
  intro spF
  have hven_s1 := hpl.no_veneers sessionStructureCloneAtom.id 0x2dc; have hven_a1 := hpl.no_veneers sessionStructureCloneAtom.id 0x2e8; have hven_m1 := hpl.no_veneers sessionStructureCloneAtom.id 0x2fc
  have hven_s2 := hpl.no_veneers sessionStructureCloneAtom.id 0x320; have hven_a2 := hpl.no_veneers sessionStructureCloneAtom.id 0x32c; have hven_m2 := hpl.no_veneers sessionStructureCloneAtom.id 0x340
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hlt63 := max_malloc_req_lt_pow63
  let pa8 := pa7 - vecU8ClonePhysCost sd.aliceBaseKey; let sa8 := sa7 - vecU8CloneSlotsCost sd.aliceBaseKey
  let pa9 := pa8 - vecU8ClonePhysCost sd.pqRatchetState; let sa9 := sa8 - vecU8CloneSlotsCost sd.pqRatchetState
  let StackRest : SepProp :=
    ptsTo (spF + 8#64) .full (leBytes64 wPkbBuf) ∗ ptsTo (spF + 16#64) .full (leBytes64 wPpkTs) ∗ ptsTo (spF + 24#64) .full (leBytes64 wPpkBuf) ∗
    ptsTo (spF + 32#64) .full (leBytes32 wPkbId) ∗ ptsTo (spF + 36#64) .full (leBytes32 wPpkSpk) ∗ ptsTo (spF + 40#64) .full (leBytes64 wPkbCap) ∗ ptsTo (spF + 48#64) .full (leBytes64 wSc0) ∗
    ptsToUninit (spF + 56#64) 4 ∗ ptsTo (spF + 60#64) .full (leBytes32 sd.previousCounter) ∗ ptsTo (spF + 64#64) .full (leBytes64 oRoot) ∗ ptsTo (spF + 72#64) .full (leBytes64 (BitVec.ofNat 64 sd.rootKey.length)) ∗
    ptsTo (spF + 80#64) .full (leBytes64 oRem) ∗ ptsTo (spF + 88#64) .full (leBytes64 (BitVec.ofNat 64 sd.remoteIdentityPublic.length)) ∗ ptsTo (spF + 96#64) .full (leBytes64 oLoc) ∗
    ptsToUninit (spF + 104#64) 4 ∗ ptsTo (spF + 108#64) .full (leBytes32 sd.sessionVersion) ∗
    ptsTo (spF + 112#64) .full (leBytes128 q70 ++ leBytes128 q80) ∗ ptsTo (spF + 144#64) .full (leBytes128 q90 ++ leBytes128 qa0) ∗ ptsTo (spF + 176#64) .full (leBytes128 qb0 ++ leBytes128 qc0) ∗
    ptsToUninit (spF + 208#64) 8 ∗ ptsToUninit (spF + 216#64) 104 ∗ ptsToUninit (spF + 320#64) 16 ∗
    ptsTo (spF + 336#64) .full (leBytes64 (rb0.simd.v8.truncate 64)) ∗ ptsTo (spF + 344#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
    ptsTo (spF + 352#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ ptsTo (spF + 368#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗ ptsTo (spF + 384#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
    ptsTo (spF + 400#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗ ptsTo (spF + 416#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗ ptsTo (spF + 432#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)
  let SrcFull : SepProp :=
    ptsToU64 (rb0.x1 + 96#64) dq (BitVec.ofNat 64 cA) ∗ ptsToU64 (rb0.x1 + 104#64) dq bA ∗ ptsToU64 (rb0.x1 + 112#64) dq (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗ (if cA = 0 then emp else ptsTo bA dq sd.aliceBaseKey ∗ if dq = .full then ptsToUninit (bA + BitVec.ofNat 64 sd.aliceBaseKey.length) (cA - sd.aliceBaseKey.length) ∗ srcBlock bA cA else emp) ∗
    ptsToU64 (rb0.x1 + 120#64) dq (BitVec.ofNat 64 cP) ∗ ptsToU64 (rb0.x1 + 128#64) dq bP ∗ ptsToU64 (rb0.x1 + 136#64) dq (BitVec.ofNat 64 sd.pqRatchetState.length) ∗ (if cP = 0 then emp else ptsTo bP dq sd.pqRatchetState ∗ if dq = .full then ptsToUninit (bP + BitVec.ofNat 64 sd.pqRatchetState.length) (cP - sd.pqRatchetState.length) ∗ srcBlock bP cP else emp) ∗ SrcKeep
  have hpq_stage : ∀ (rb8 : MachineRegs) (oAlice : BitVec 64),
      rb8.sp = spF → rb8.x29 = spF + 352#64 → rb8.x19 = rb0.x0 → rb8.x25 = rb0.x1 →
      rb8.x26 = BitVec.ofNat 64 sd.receiverChains.length → rb8.x27 = oChs →
      rb8.x28 = wPpkCap → rb8.x23.truncate 32 = wPpkOpt0 → rb8.x24.truncate 32 = wPpkOpt1 →
      rb8.x21 = BitVec.ofNat 64 sd.aliceBaseKey.length → rb8.x20 = oAlice → rb8.x22 = BitVec.ofNat 64 sd.pqRatchetState.length →
      rb8.simd.v8.truncate 64 = word64OfBytesLE (leBytes32 sd.remoteRegistrationId ++ leBytes32 sd.localRegistrationId) 0 → SimdCs9_15 rb0 rb8 →
      Reaches onExit (pl.atomAddr sessionStructureCloneAtom.id + if sd.pqRatchetState.length = 0 then 0x380#64 else 0x308#64)
        (ctx ∗ regsOwn rb8 ∗ StackBelow spF (208 + m.mallocStackNeed) ∗ ptsToUninit rb0.x0 344 ∗
          ClonedVecParts m.Block oLoc sd.localIdentityPublic ∗ ClonedVecParts m.Block oRem sd.remoteIdentityPublic ∗
          ClonedVecParts m.Block oRoot sd.rootKey ∗ ClonedVecChainParts m.Block oChs sd.receiverChains ∗
          ClonedVecParts m.Block oAlice sd.aliceBaseKey ∗
          ClonedOptScParts m.Block (rb0.x0 + 0x90#64) wSc0 q70 q80 q90 qa0 qb0 qc0 sd.senderChain ∗
          ClonedOptPpkParts m.Block wPpkCap wPpkBuf wPpkOpt0 wPpkOpt1 wPpkTs wPpkSpk sd.pendingPreKey ∗
          ClonedOptPkbParts m.Block wPkbCap wPkbBuf wPkbId sd.pendingKyberPreKey ∗
          ptsToUninit spF 8 ∗ StackRest ∗ SrcFull ∗ m.Heap pa8 sa8)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (656 + m.mallocStackNeed) ∗
          (SessionStructureOwn m.Block rb0.x0 .full sd ∗ SessionStructureOwn srcBlock rb0.x1 dq sd ∗
            m.Heap paEnd saEnd)) := by
    intro rb8 oAlice s_sp s_29 s_19 s_25 s_26 s_27 s_28 s_23 s_24 s_21 s_20 s_22 hd8_8 hsimd_8
    have hr8 : rb8 = { rb8 with sp := spF, x29 := spF + 352#64, x19 := rb0.x0, x25 := rb0.x1, x26 := BitVec.ofNat 64 sd.receiverChains.length, x27 := oChs, x28 := wPpkCap, x21 := BitVec.ofNat 64 sd.aliceBaseKey.length, x20 := oAlice, x22 := BitVec.ofNat 64 sd.pqRatchetState.length } := by
      cases rb8; dsimp only at s_sp s_29 s_19 s_25 s_26 s_27 s_28 s_21 s_20 s_22 ⊢; rw [s_sp, s_29, s_19, s_25, s_26, s_27, s_28, s_21, s_20, s_22]
    by_cases hp0 : sd.pqRatchetState.length = 0
    · have hp_nil : sd.pqRatchetState = [] := List.eq_nil_of_length_eq_zero hp0
      rw [ite_true_of hp0, hr8]; sym_step; sym_bind_regs rbE
      have hp9 : pa9 = pa8 := by simp [pa9, vecU8ClonePhysCost, hp0]
      have hs9 : sa9 = sa8 := by simp [sa9, vecU8CloneSlotsCost, hp0]
      have hcP_e : emp ⊢ ClonedVecParts m.Block 1#64 sd.pqRatchetState := hp_nil ▸ clonedVecParts_empty m.Block
      have hep := ss_clone_epilogue m srcBlock dq sd hcode rb0 hsp_bound hsp_al hsret344 paEnd saEnd SrcFull hpackSrc oLoc oRem oRoot oChs oAlice 1#64 wSc0 wPpkCap wPpkBuf wPpkTs wPkbCap wPkbBuf wPpkOpt0 wPpkOpt1 wPpkSpk wPkbId q70 q80 q90 qa0 qb0 qc0 rbE rfl rfl rfl rfl rfl rfl s_23 s_24 rfl rfl rfl rfl hd8_8 (simdCs9_15_upd hsimd_8)
      dsimp only at hep
      exact Reaches.mono_pre (by dsimp only [StackRest, spF]; rw [← hpa7_cost, ← hsa7_cost]; change _ ⊢ _; rw [show pa7 - vecU8ClonePhysCost sd.aliceBaseKey - vecU8ClonePhysCost sd.pqRatchetState = pa9 from rfl, show sa7 - vecU8CloneSlotsCost sd.aliceBaseKey - vecU8CloneSlotsCost sd.pqRatchetState = sa9 from rfl, ← hp9, ← hs9, ← emp_sepConj (m.Heap pa9 sa9)]; sep_rw [hcP_e]; sep_frame) hep
    · have hcP_ne : cP ≠ 0 := by omega
      rw [ite_false_of hp0, hr8]; dsimp only [SrcFull]; simp only [hcP_ne, ↓reduceIte]
      sym_steps; sym_call hshim
      have hd8_a := d8_preserved_step hd8_8 ‹CalleeSavedPreserved _ _›; have hs_a := simdCs9_15_step hsimd_8 ‹CalleeSavedPreserved _ _›; sym_steps
      obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa8) (sa := sa8) (by omega : 1 ≤ sd.pqRatchetState.length) hpqMax (by dsimp only [pa8, vecU8ClonePhysCost] at hpa7_le ⊢; simp only [hp0, ↓reduceIte] at hpa7_le ⊢; omega) (by dsimp only [sa8, vecU8CloneSlotsCost] at hsa7_le ⊢; simp only [hp0, ↓reduceIte] at hsa7_le ⊢; omega)
      sym_call (rust_alloc_in_runtime_ctx m pa8 sa8 hpl.runtime hrt hm)
      have hd8_b := d8_preserved_step hd8_a ‹CalleeSavedPreserved _ _›; have hs_b := simdCs9_15_step hs_a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
      · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
      · let oPq := rb_ret.x0; rw [ofNat64_toNat (by omega)]
        refine reaches_strip_alloc_pure (o := oPq) (n := sd.pqRatchetState.length) (by sep_frame; exact Entails.rfl) fun hoPqNe _ hoPqBnd => ?_; sym_steps
        obtain ⟨_, _, _⟩ := memcpy_u8_pure hpqMax hoPqBnd (by omega)
        sym_call (memcpy_in_rt dq sd.pqRatchetState hpl hrt)
        have hd8_c := d8_preserved_step hd8_b ‹CalleeSavedPreserved _ _›; have hs_c := simdCs9_15_step hs_b ‹CalleeSavedPreserved _ _›
        refine reaches_strip_eq (a := rb_ret.x0) (b := oPq) (by sep_frame; exact Entails.rfl) ?_
        sym_steps to 0x384
        refine reaches_forget_ptsTo spF 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
        have hp9 : pa9 = pa8 - mallocPhysCost sd.pqRatchetState.length := by simp [pa9, vecU8ClonePhysCost, hp0]
        have hs9 : sa9 = sa8 - mallocSlotsCost sd.pqRatchetState.length := by simp [sa9, vecU8CloneSlotsCost, hp0]
        have hcP_p := clonedVecParts_nonempty (block := m.Block) (outBuf := oPq) hp0 (by omega) hoPqNe hoPqBnd
        sym_bind_regs rbE
        have e23_fin : rbE.x23.truncate 32 = wPpkOpt0 := by dsimp only [rbE]; simp [s_23]
        have e24_fin : rbE.x24.truncate 32 = wPpkOpt1 := by dsimp only [rbE]; simp [s_24]
        have hep := ss_clone_epilogue m srcBlock dq sd hcode rb0 hsp_bound hsp_al hsret344 paEnd saEnd SrcFull hpackSrc oLoc oRem oRoot oChs oAlice oPq wSc0 wPpkCap wPpkBuf wPpkTs wPkbCap wPkbBuf wPpkOpt0 wPpkOpt1 wPpkSpk wPkbId q70 q80 q90 qa0 qb0 qc0 rbE rfl rfl rfl rfl rfl rfl e23_fin e24_fin rfl rfl rfl rfl hd8_c (simdCs9_15_upd hs_c)
        dsimp only at hep
        exact Reaches.mono_pre (by dsimp only [StackRest, SrcFull, spF]; simp only [hcP_ne, ↓reduceIte]; rw [← hpa7_cost, ← hsa7_cost]; change _ ⊢ _; rw [show pa7 - vecU8ClonePhysCost sd.aliceBaseKey - vecU8ClonePhysCost sd.pqRatchetState = pa9 from rfl, show sa7 - vecU8CloneSlotsCost sd.aliceBaseKey - vecU8CloneSlotsCost sd.pqRatchetState = sa9 from rfl, hp9, hs9]; sep_rw [hcP_p]; sep_frame) hep
  have hr7 : rb7 = { rb7 with sp := spF, x29 := spF + 352#64, x19 := rb0.x0, x25 := rb0.x1, x26 := BitVec.ofNat 64 sd.receiverChains.length, x27 := oChs, x28 := wPpkCap, x21 := BitVec.ofNat 64 sd.aliceBaseKey.length } := by
    cases rb7; dsimp only at e_sp e_29 e_19 e_25 e_26 e_27 e_28 e_21 ⊢; rw [e_sp, e_29, e_19, e_25, e_26, e_27, e_28, e_21]
  by_cases ha0 : sd.aliceBaseKey.length = 0
  · have ha_nil : sd.aliceBaseKey = [] := List.eq_nil_of_length_eq_zero ha0
    rw [ite_true_of ha0, hr7]
    have hp8 : pa8 = pa7 := by simp [pa8, vecU8ClonePhysCost, ha0]
    have hs8 : sa8 = sa7 := by simp [sa8, vecU8CloneSlotsCost, ha0]
    have hcA_e : emp ⊢ ClonedVecParts m.Block 1#64 sd.aliceBaseKey := ha_nil ▸ clonedVecParts_empty m.Block
    sym_steps to 0x37c; sym_branch hbr_pq
    · have hp0 : sd.pqRatchetState.length ≠ 0 := fun h0 => by simp [h0] at hbr_pq
      sym_bind_regs rb8; have hs_pq := hpq_stage rb8 1#64 rfl rfl rfl rfl rfl rfl rfl e_23 e_24 rfl rfl rfl hd8_reg (simdCs9_15_upd hsimd7)
      rw [ite_false_of hp0] at hs_pq
      exact Reaches.mono_pre (by dsimp only [StackRest, SrcFull, spF]; rw [← hp8, ← hs8, ← emp_sepConj (m.Heap pa8 sa8)]; sep_rw [hcA_e]; sep_frame) hs_pq
    · have hp0 : sd.pqRatchetState.length = 0 := by simp only [bne_eq_false_iff_eq] at hbr_pq; exact (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr_pq)
      sym_bind_regs rb8; have hs_pq := hpq_stage rb8 1#64 rfl rfl rfl rfl rfl rfl rfl e_23 e_24 rfl rfl rfl hd8_reg (simdCs9_15_upd hsimd7)
      rw [ite_true_of hp0] at hs_pq
      exact Reaches.mono_pre (by dsimp only [StackRest, SrcFull, spF]; rw [← hp8, ← hs8, ← emp_sepConj (m.Heap pa8 sa8)]; sep_rw [hcA_e]; sep_frame) hs_pq
  · have hcA_ne : cA ≠ 0 := by omega
    rw [ite_false_of ha0, hr7]; simp only [hcA_ne, ↓reduceIte]
    sym_steps; sym_call hshim
    have hd8_a := d8_preserved_step hd8_reg ‹CalleeSavedPreserved _ _›; have hs_a := simdCs9_15_step hsimd7 ‹CalleeSavedPreserved _ _›; sym_steps
    obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa7) (sa := sa7) (by omega : 1 ≤ sd.aliceBaseKey.length) haliceMax (by dsimp only [vecU8ClonePhysCost] at hpa7_le; simp only [ha0, ↓reduceIte] at hpa7_le; omega) (by dsimp only [vecU8CloneSlotsCost] at hsa7_le; simp only [ha0, ↓reduceIte] at hsa7_le; omega)
    sym_call (rust_alloc_in_runtime_ctx m pa7 sa7 hpl.runtime hrt hm)
    have hd8_b := d8_preserved_step hd8_a ‹CalleeSavedPreserved _ _›; have hs_b := simdCs9_15_step hs_a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
    · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
    · let oAlice := rb_ret.x0; rw [ofNat64_toNat (by omega)]
      refine reaches_strip_alloc_pure (o := oAlice) (n := sd.aliceBaseKey.length) (by sep_frame; exact Entails.rfl) fun hoANe _ hoABnd => ?_; sym_steps
      obtain ⟨_, _, _⟩ := memcpy_u8_pure haliceMax hoABnd (by omega)
      sym_call (memcpy_in_rt dq sd.aliceBaseKey hpl hrt)
      have hd8_c := d8_preserved_step hd8_b ‹CalleeSavedPreserved _ _›; have hs_c := simdCs9_15_step hs_b ‹CalleeSavedPreserved _ _›
      refine reaches_strip_eq (a := rb_ret.x0) (b := oAlice) (by sep_frame; exact Entails.rfl) ?_
      have hp8 : pa8 = pa7 - mallocPhysCost sd.aliceBaseKey.length := by simp [pa8, vecU8ClonePhysCost, ha0]
      have hs8 : sa8 = sa7 - mallocSlotsCost sd.aliceBaseKey.length := by simp [sa8, vecU8CloneSlotsCost, ha0]
      have hcA_p := clonedVecParts_nonempty (block := m.Block) (outBuf := oAlice) ha0 (by omega) hoANe hoABnd
      sym_steps to 0x304; sym_branch hbr_pq
      · have hp0 : sd.pqRatchetState.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hbr_pq
        sym_bind_regs rb8; have hs_pq := hpq_stage rb8 oAlice rfl rfl rfl rfl rfl rfl rfl e_23 e_24 rfl rfl rfl hd8_c (simdCs9_15_upd hs_c)
        rw [ite_true_of hp0] at hs_pq
        exact Reaches.mono_pre (by dsimp only [StackRest, SrcFull, spF]; simp only [hcA_ne, ↓reduceIte, hp8, hs8]; sep_rw [hcA_p]; sep_frame) hs_pq
      · have hp0 : sd.pqRatchetState.length ≠ 0 := fun h0 => by simp [h0] at hbr_pq
        sym_bind_regs rb8; have hs_pq := hpq_stage rb8 oAlice rfl rfl rfl rfl rfl rfl rfl e_23 e_24 rfl rfl rfl hd8_c (simdCs9_15_upd hs_c)
        rw [ite_false_of hp0] at hs_pq
        exact Reaches.mono_pre (by dsimp only [StackRest, SrcFull, spF]; simp only [hcA_ne, ↓reduceIte, hp8, hs8]; sep_rw [hcA_p]; sep_frame) hs_pq

end LibsignalBinary.Proofs.Protocol.SessionClone2
