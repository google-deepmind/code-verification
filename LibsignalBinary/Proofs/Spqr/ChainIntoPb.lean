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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.ChainIntoPbLoop -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop
import LibsignalBinary.Proofs.Spqr.ChainIntoPbPure
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.SpqrChainIntoPbDecomp

/-!
# SPQR v1.6.0 `Chain::into_pb` (`LibsignalBinary.Proofs.Spqr.ChainIntoPb`)

Proves the `0-sorry` `AbiCallOk` contract `chain_into_pb_sym_ok` for `spqrChainIntoPbSym`
(`Chain::into_pb(self @ x0, sret @ x8)`) via `ProofLib.VDec`
(`GeneratedLean.VDec.SpqrChainIntoPbDecomp`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainIntoPb

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Entails emp
  ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepExists_intro sepConj_mono_left pure_sepConj_intro_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rdlAllocSpec rustDeallocSym
)
open CryptoVerification.LibsignalSpqrV1 (ChainEpoch Chain)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrChainIntoPbSym SpqrByteVecOwn ChainEpochSliceOwn ChainEpochPBOwn ChainEpochPBSliceOwn
  OptChainParamsPBOwn ChainOwn ChainPBOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainIntoPbAtom dropSliceChainEpochAtom SpqrChainPlacement SpqrChainCodeCtx
  optAllocPhysCost optAllocSlotsCost VecDequeChainEpochWithCapOwn
  vecDequeChainEpochOwn_eq_exists_cap add_ofNat_bound addr_add_nat_add
  chainEpochPBSliceOwn_append
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  freeBlockNoRefundSpec dealloc_no_refund_ok
  dropSliceChainEpochSpec drop_slice_chain_epoch_atom_ok
  lsl7_sub_lsl4 ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Spqr.ChainIntoPbPure (
  intoPb_len_le_max ofNat64_sub ofNat64_add intoPb_umulh_div7
  intoPbMapFn epoch_intoPb_detach
)
open LibsignalBinary.Proofs.Spqr.ChainIntoPbLoop (chainIntoPbSpec)
open GeneratedLean.VDec.SpqrChainIntoPbDecomp (
  spqrChainIntoPbMachCFG spqrChainIntoPbHints spqrChainIntoPbIR
  spqrChainIntoPb_decompiled spqrChainIntoPb_all64 spqrChainIntoPb_relocs_eq
)
open VDec.IR (CalleeEnv IRReaches Val)
open VDec.Lift (
  calleeEnvOfList calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_atom
  abiCallSpec abiCallSpecSret abiCallPostSret
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_ctx
)

private theorem ptsTo_join_norm (p1 p2 p : BitVec 64) (b1 b2 b : List (BitVec 8))
    (h1 : p1 = p) (h2 : p2 = p + BitVec.ofNat 64 b1.length) (hb : b1 ++ b2 = b)
    (hlen : b1.length + b2.length ≤ 2 ^ 64) :
    (ptsTo p1 .full b1 ∗ ptsTo p2 .full b2) ⊢ ptsTo p .full b := by
  subst h1 h2 hb; exact Entails.of_eq (ptsTo_append hlen).symm

private theorem ptsTo_join3_norm (p1 p2 p3 p : BitVec 64) (b1 b2 b3 b : List (BitVec 8))
    (h1 : p1 = p) (h2 : p2 = p + BitVec.ofNat 64 b1.length)
    (h3 : p3 = p + BitVec.ofNat 64 (b1.length + b2.length))
    (hb : b1 ++ b2 ++ b3 = b) (hlen : b1.length + b2.length + b3.length ≤ 2 ^ 64) :
    (ptsTo p1 .full b1 ∗ ptsTo p2 .full b2 ∗ ptsTo p3 .full b3) ⊢ ptsTo p .full b := by
  subst h1 h2 h3 hb
  rw [ptsTo_append (by simp; omega), ptsTo_append (by omega), List.length_append,
    ← addr_add_nat_add p1 b1.length b2.length]; sep_perm

private theorem ptsTo_join4_norm (p1 p2 p3 p4 p : BitVec 64) (b1 b2 b3 b4 b : List (BitVec 8))
    (h1 : p1 = p) (h2 : p2 = p + BitVec.ofNat 64 b1.length)
    (h3 : p3 = p + BitVec.ofNat 64 (b1.length + b2.length))
    (h4 : p4 = p + BitVec.ofNat 64 (b1.length + b2.length + b3.length))
    (hb : b1 ++ b2 ++ b3 ++ b4 = b)
    (hlen : b1.length + b2.length + b3.length + b4.length ≤ 2 ^ 64) :
    (ptsTo p1 .full b1 ∗ ptsTo p2 .full b2 ∗ ptsTo p3 .full b3 ∗ ptsTo p4 .full b4) ⊢ ptsTo p .full b := by
  subst h1 h2 h3 h4 hb
  rw [ptsTo_append (by simp; omega), ptsTo_append (by simp; omega), ptsTo_append (by omega)]
  simp only [List.length_append]
  rw [← addr_add_nat_add p1 (b1.length + b2.length) b3.length,
    ← addr_add_nat_add p1 b1.length b2.length]; sep_perm

private theorem slice_join {bs : List (BitVec 8)} {a m n : Nat} (h : a + m + n ≤ bs.length) :
    List.take m (List.drop a bs) ++ List.take n (List.drop (a + m) bs) = List.take (m + n) (List.drop a bs) := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro i _ _; simp only [List.getElem_append, List.getElem_take, List.getElem_drop,
      List.length_take, List.length_drop]
    split
    · rfl
    · congr 1; omega

private theorem le128_w128_take {bs : List (BitVec 8)} {k : Nat} (h : k + 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (List.take 16 (List.drop k bs)) 0) = List.take 16 (List.drop k bs) := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp; omega), List.drop_zero,
    List.take_of_length_le (by simp)]

private theorem le64_w64_take {bs : List (BitVec 8)} {k : Nat} (h : k + 8 ≤ bs.length) :
    leBytes64 (word64OfBytesLE (List.take 8 (List.drop k bs)) 0) = List.take 8 (List.drop k bs) := by
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp; omega), List.drop_zero,
    List.take_of_length_le (by simp)]

private theorem le32_w32_take {bs : List (BitVec 8)} {k : Nat} (h : k + 4 ≤ bs.length) :
    leBytes32 (word32OfBytesLE (List.take 4 (List.drop k bs)) 0) = List.take 4 (List.drop k bs) := by
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp; omega), List.drop_zero,
    List.take_of_length_le (by simp)]

private theorem condHolds_cc_sub64 (a b : BitVec 64) :
    ConditionHolds CondCode.CC (AtomSep.subPState a b) = decide (a.toNat < b.toNat) := by
  rw [AtomSep.conditionHolds_CC_subPState]; simp [BitVec.lt_def]

private theorem condHolds_hi_sub64 (a b : BitVec 64) :
    ConditionHolds CondCode.HI (AtomSep.subPState a b) = decide (b.toNat < a.toNat) := by
  rw [AtomSep.conditionHolds_HI_subPState]; simp [BitVec.lt_def]

private theorem le64_pack_u32_pair (a b : BitVec 32) :
    leBytes64 (BitVec.zeroExtend 64 a ||| BitVec.zeroExtend 64 b <<< 32) =
    leBytes32 a ++ leBytes32 b := by
  have h1 : ∀ off, off + 8 ≤ 32 →
      BitVec.extractLsb' off 8 (BitVec.zeroExtend 64 a ||| BitVec.zeroExtend 64 b <<< 32) =
      BitVec.extractLsb' off 8 a := fun off ho => by
    apply BitVec.eq_of_getElem_eq; intro j hj
    simp [BitVec.getElem_extractLsb', show off + j < 32 by omega, show off + j < 64 by omega]
  have h2 : ∀ off, off + 8 ≤ 32 →
      BitVec.extractLsb' (32 + off) 8 (BitVec.zeroExtend 64 a ||| BitVec.zeroExtend 64 b <<< 32) =
      BitVec.extractLsb' off 8 b := fun off ho => by
    apply BitVec.eq_of_getElem_eq; intro j hj
    simp [BitVec.getElem_extractLsb', show ¬(32 + off + j < 32) by omega, show 32 ≤ 32 + off + j by omega,
      show 32 + off + j - 32 = off + j by omega, show off + j < 32 by omega, show 32 + off + j < 64 by omega]
  simp only [leBytes64, leBytes32, List.cons_append, List.nil_append,
    h1 0 (by omega), h1 8 (by omega), h1 16 (by omega), h1 24 (by omega),
    h2 0 (by omega), h2 8 (by omega), h2 16 (by omega), h2 24 (by omega)]

private theorem uninit_of_ptsTo {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := h ▸ ptsTo_uninit_of_full p bs

private theorem uninit_chain_self (selfPtr : BitVec 64) (w0 w1 w2 w3 ep0 ep1 : BitVec 64)
    (bsNr bsParams pad : List (BitVec 8)) (dirW : BitVec 32)
    (hnr : bsNr.length = 24) (hp : bsParams.length = 8) (hpad : pad.length = 4) :
    (ptsToU64 selfPtr .full w0 ∗ ptsToU64 (selfPtr + 8#64) .full w1 ∗
      ptsToU64 (selfPtr + 0x10#64) .full w2 ∗ ptsToU64 (selfPtr + 0x18#64) .full w3 ∗
      ptsTo (selfPtr + 0x20#64) .full bsNr ∗
      ptsToU64 (selfPtr + 0x38#64) .full ep0 ∗ ptsToU64 (selfPtr + 0x40#64) .full ep1 ∗
      ptsTo (selfPtr + 0x48#64) .full bsParams ∗
      ptsToU32 (selfPtr + 0x50#64) .full dirW ∗
      ptsTo (selfPtr + 0x54#64) .full pad) ⊢ |==> ptsToUninit selfPtr 0x58 := by
  have heq :
      (ptsToU64 selfPtr .full w0 ∗ ptsToU64 (selfPtr + 8#64) .full w1 ∗
        ptsToU64 (selfPtr + 0x10#64) .full w2 ∗ ptsToU64 (selfPtr + 0x18#64) .full w3 ∗
        ptsTo (selfPtr + 0x20#64) .full bsNr ∗
        ptsToU64 (selfPtr + 0x38#64) .full ep0 ∗ ptsToU64 (selfPtr + 0x40#64) .full ep1 ∗
        ptsTo (selfPtr + 0x48#64) .full bsParams ∗
        ptsToU32 (selfPtr + 0x50#64) .full dirW ∗
        ptsTo (selfPtr + 0x54#64) .full pad) =
      ptsTo selfPtr .full
        (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3 ++ bsNr ++
          leBytes64 ep0 ++ leBytes64 ep1 ++ bsParams ++ leBytes32 dirW ++ pad) := by
    simp only [List.append_assoc]
    rw [ptsTo_append (by simp [hnr, hp, hpad]), show BitVec.ofNat 64 (leBytes64 w0).length = 8#64 from rfl,
      ptsTo_append (by simp [hnr, hp, hpad]), show BitVec.ofNat 64 (leBytes64 w1).length = 8#64 from rfl,
      show selfPtr + 8#64 + 8#64 = selfPtr + 0x10#64 from addr_add_nat_add selfPtr 8 8,
      ptsTo_append (by simp [hnr, hp, hpad]), show BitVec.ofNat 64 (leBytes64 w2).length = 8#64 from rfl,
      show selfPtr + 0x10#64 + 8#64 = selfPtr + 0x18#64 from addr_add_nat_add selfPtr 16 8,
      ptsTo_append (by simp [hnr, hp, hpad]), show BitVec.ofNat 64 (leBytes64 w3).length = 8#64 from rfl,
      show selfPtr + 0x18#64 + 8#64 = selfPtr + 0x20#64 from addr_add_nat_add selfPtr 24 8,
      ptsTo_append (by simp [hnr, hp, hpad]), hnr, show BitVec.ofNat 64 24 = 0x18#64 from rfl,
      show selfPtr + 0x20#64 + 0x18#64 = selfPtr + 0x38#64 from addr_add_nat_add selfPtr 32 24,
      ptsTo_append (by simp [hp, hpad]), show BitVec.ofNat 64 (leBytes64 ep0).length = 8#64 from rfl,
      show selfPtr + 0x38#64 + 8#64 = selfPtr + 0x40#64 from addr_add_nat_add selfPtr 56 8,
      ptsTo_append (by simp [hp, hpad]), show BitVec.ofNat 64 (leBytes64 ep1).length = 8#64 from rfl,
      show selfPtr + 0x40#64 + 8#64 = selfPtr + 0x48#64 from addr_add_nat_add selfPtr 64 8,
      ptsTo_append (by simp [hp, hpad]), hp, show BitVec.ofNat 64 8 = 8#64 from rfl,
      show selfPtr + 0x48#64 + 8#64 = selfPtr + 0x50#64 from addr_add_nat_add selfPtr 72 8,
      ptsTo_append (by simp [hpad]), show BitVec.ofNat 64 (leBytes32 dirW).length = 4#64 from rfl,
      show selfPtr + 0x50#64 + 4#64 = selfPtr + 0x54#64 from addr_add_nat_add selfPtr 80 4]; rfl
  rw [heq]; exact uninit_of_ptsTo (by simp [hnr, hp, hpad])

private theorem uninit_ab0_20 (a : BitVec 64) (d : BitVec 32) (e c : BitVec 64) :
    (ptsToU32 a .full d ∗ ptsToU64 (a + 4#64) .full e ∗ ptsToU64 (a + 12#64) .full c) ⊢
      |==> ptsToUninit a 20 := by
  have heq : (ptsToU32 a .full d ∗ ptsToU64 (a + 4#64) .full e ∗ ptsToU64 (a + 12#64) .full c) =
      ptsTo a .full (leBytes32 d ++ leBytes64 e ++ leBytes64 c) := by
    rw [List.append_assoc, ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes32 d).length = 4#64 from rfl,
      ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 e).length = 8#64 from rfl,
      show a + 4#64 + 8#64 = a + 12#64 from addr_add_nat_add a 4 8]; rfl
  rw [heq]; exact uninit_of_ptsTo (by simp)

private theorem pack_sret_chainPB (block : BitVec 64 → Nat → SepProp)
    (sretPtr newBufPtr : BitVec 64) (ch : Chain) (capNR : Nat) (ptrNR : BitVec 64)
    (hsret_bnd : sretPtr.toNat + 0x50 ≤ 2 ^ 64) (hlen_lt63 : ch.links.length * 112 < 2 ^ 63)
    (hnew_ne : newBufPtr ≠ 0#64) (hnew_al : newBufPtr.toNat % 8 = 0)
    (hnew_bnd : newBufPtr.toNat + ch.links.length * 112 ≤ 2 ^ 64)
    (hnr_le_cap : ch.nextRoot.length ≤ capNR) (hcapNR_lt63 : capNR < 2 ^ 63)
    (hptrNR_ne : ptrNR ≠ 0#64) (hptrNR_bnd : ptrNR.toNat + capNR ≤ 2 ^ 64) :
    (ptsToU64 sretPtr .full (BitVec.ofNat 64 ch.links.length) ∗
      ptsToU64 (sretPtr + 8#64) .full newBufPtr ∗
      ptsToU64 (sretPtr + 0x10#64) .full (BitVec.ofNat 64 ch.links.length) ∗
      ChainEpochPBSliceOwn block newBufPtr .full (ch.links.map intoPbMapFn) ∗
      (if ch.links.length = 0 then emp else block newBufPtr (ch.links.length * 112)) ∗
      ptsToU64 (sretPtr + 0x18#64) .full (BitVec.ofNat 64 capNR) ∗
      ptsToU64 (sretPtr + 0x20#64) .full ptrNR ∗
      ptsToU64 (sretPtr + 0x28#64) .full (BitVec.ofNat 64 ch.nextRoot.length) ∗
      (if capNR = 0 then emp else
        ptsTo ptrNR .full ch.nextRoot ∗
        ptsToUninit (ptrNR + BitVec.ofNat 64 ch.nextRoot.length) (capNR - ch.nextRoot.length) ∗
        block ptrNR capNR) ∗
      ptsToU64 (sretPtr + 0x30#64) .full ch.currentEpoch ∗
      ptsToU64 (sretPtr + 0x38#64) .full ch.sendEpoch ∗
      ptsToU32 (sretPtr + 0x40#64) .full 1#32 ∗
      ptsToU32 (sretPtr + 0x44#64) .full ch.params.maxJump ∗
      ptsToU32 (sretPtr + 0x48#64) .full ch.params.maxOooKeys ∗
      ptsToU32 (sretPtr + 0x4c#64) .full ch.dir.toI32) ⊢
      ChainPBOwn block sretPtr .full ch.intoPb := by
  unfold ChainPBOwn Chain.intoPb
  have h18 : (sretPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 24) (n2 := 24) (by omega)
  have h40 : (sretPtr + 0x40#64).toNat + 12 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 64) (n2 := 12) (by omega)
  have hlinks_eq : ch.links.map (fun l => { send := some l.send.intoPb, recv := some l.recv.intoPb }) =
      ch.links.map intoPbMapFn := rfl
  rw [hlinks_eq]
  apply Entails.trans _ (sepExists_intro _ ch.links.length)
  apply Entails.trans _ (sepExists_intro _ newBufPtr)
  refine pure_sepConj_intro_left ⟨hsret_bnd, by simp, hlen_lt63, hnew_ne, hnew_al, hnew_bnd⟩ ?_
  have hnr :
      (ptsToU64 (sretPtr + 0x18#64) .full (BitVec.ofNat 64 capNR) ∗
        ptsToU64 (sretPtr + 0x20#64) .full ptrNR ∗
        ptsToU64 (sretPtr + 0x28#64) .full (BitVec.ofNat 64 ch.nextRoot.length) ∗
        (if capNR = 0 then emp else
          ptsTo ptrNR .full ch.nextRoot ∗
          ptsToUninit (ptrNR + BitVec.ofNat 64 ch.nextRoot.length) (capNR - ch.nextRoot.length) ∗
          block ptrNR capNR)) ⊢ SpqrByteVecOwn block (sretPtr + 0x18#64) .full ch.nextRoot := by
    unfold SpqrByteVecOwn
    apply Entails.trans _ (sepExists_intro _ capNR); apply Entails.trans _ (sepExists_intro _ ptrNR)
    refine pure_sepConj_intro_left ⟨h18, hnr_le_cap, hcapNR_lt63, hptrNR_ne, hptrNR_bnd⟩ ?_
    simp only [ite_true]
    rw [show sretPtr + 0x18#64 + 8#64 = sretPtr + 0x20#64 from addr_add_nat_add sretPtr 24 8,
      show sretPtr + 0x18#64 + 0x10#64 = sretPtr + 0x28#64 from addr_add_nat_add sretPtr 24 16]; sep_perm
  have hpar :
      (ptsToU32 (sretPtr + 0x40#64) .full 1#32 ∗ ptsToU32 (sretPtr + 0x44#64) .full ch.params.maxJump ∗
        ptsToU32 (sretPtr + 0x48#64) .full ch.params.maxOooKeys) ⊢
      OptChainParamsPBOwn (sretPtr + 0x40#64) .full (some ch.params) := by
    unfold OptChainParamsPBOwn; refine pure_sepConj_intro_left h40 ?_
    rw [show sretPtr + 0x40#64 + 4#64 = sretPtr + 0x44#64 from addr_add_nat_add sretPtr 64 4,
      show sretPtr + 0x40#64 + 8#64 = sretPtr + 0x48#64 from addr_add_nat_add sretPtr 64 8]; sep_perm
  simp only [List.length_map, Nat.sub_self, Nat.zero_mul, ptsToUninit_zero, AtomSep.emp_sepConj, ite_true]
  by_cases h0 : ch.links.length = 0
  · have hnil : ch.links = [] := List.eq_nil_of_length_eq_zero h0
    simp only [hnil, List.length_nil, List.map_nil, ChainEpochPBSliceOwn, ite_true, AtomSep.emp_sepConj]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full newBufPtr ∗
      ptsToU64 (sretPtr + 0x10#64) .full 0#64 ∗
      (ptsToU64 (sretPtr + 0x18#64) .full (BitVec.ofNat 64 capNR) ∗
        ptsToU64 (sretPtr + 0x20#64) .full ptrNR ∗
        ptsToU64 (sretPtr + 0x28#64) .full (BitVec.ofNat 64 ch.nextRoot.length) ∗
        (if capNR = 0 then emp else
          ptsTo ptrNR .full ch.nextRoot ∗
          ptsToUninit (ptrNR + BitVec.ofNat 64 ch.nextRoot.length) (capNR - ch.nextRoot.length) ∗
          block ptrNR capNR)) ∗
      ptsToU64 (sretPtr + 0x30#64) .full ch.currentEpoch ∗
      ptsToU64 (sretPtr + 0x38#64) .full ch.sendEpoch ∗
      (ptsToU32 (sretPtr + 0x40#64) .full 1#32 ∗ ptsToU32 (sretPtr + 0x44#64) .full ch.params.maxJump ∗
        ptsToU32 (sretPtr + 0x48#64) .full ch.params.maxOooKeys) ∗
      ptsToU32 (sretPtr + 0x4c#64) .full ch.dir.toI32) ?_
    exact AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
      (AtomSep.sepConj_mono hnr (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
        (AtomSep.sepConj_mono hpar Entails.rfl))))))
  · simp only [h0, ite_false]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 sretPtr .full (BitVec.ofNat 64 ch.links.length) ∗
      ptsToU64 (sretPtr + 8#64) .full newBufPtr ∗
      ptsToU64 (sretPtr + 0x10#64) .full (BitVec.ofNat 64 ch.links.length) ∗
      (ChainEpochPBSliceOwn block newBufPtr .full (ch.links.map intoPbMapFn) ∗
        block newBufPtr (ch.links.length * 112)) ∗
      (ptsToU64 (sretPtr + 0x18#64) .full (BitVec.ofNat 64 capNR) ∗
        ptsToU64 (sretPtr + 0x20#64) .full ptrNR ∗
        ptsToU64 (sretPtr + 0x28#64) .full (BitVec.ofNat 64 ch.nextRoot.length) ∗
        (if capNR = 0 then emp else
          ptsTo ptrNR .full ch.nextRoot ∗
          ptsToUninit (ptrNR + BitVec.ofNat 64 ch.nextRoot.length) (capNR - ch.nextRoot.length) ∗
          block ptrNR capNR)) ∗
      ptsToU64 (sretPtr + 0x30#64) .full ch.currentEpoch ∗
      ptsToU64 (sretPtr + 0x38#64) .full ch.sendEpoch ∗
      (ptsToU32 (sretPtr + 0x40#64) .full 1#32 ∗ ptsToU32 (sretPtr + 0x44#64) .full ch.params.maxJump ∗
        ptsToU32 (sretPtr + 0x48#64) .full ch.params.maxOooKeys) ∗
      ptsToU32 (sretPtr + 0x4c#64) .full ch.dir.toI32) ?_
    exact AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
      (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono hnr (AtomSep.sepConj_mono Entails.rfl
        (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono hpar Entails.rfl)))))))

/-! ## 1. Shared Epilogue (`B20 -> B21 -> B22 -> ret`) -/

private theorem intoPb_b20_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr sretPtr bufPtr newBufPtr : BitVec 64) (ch : Chain) (padSelf : List (BitVec 8))
    (cap head physAvail slotsAvail allocStackNeed freeStackNeed : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64)
    (hsret_bnd : sretPtr.toNat + 0x50 ≤ 2 ^ 64) (hpadSelf : padSelf.length = 4)
    (hcap_lt63 : cap * 112 < 2 ^ 63) (hlen_lt63 : ch.links.length * 112 < 2 ^ 63)
    (hbuf_ne : bufPtr ≠ 0#64) (hnew_ne : newBufPtr ≠ 0#64) (hnew_al : newBufPtr.toNat % 8 = 0)
    (hnew_bnd : newBufPtr.toNat + ch.links.length * 112 ≤ 2 ^ 64) :
    let callees : CalleeEnv := calleeEnvOfList pl spqrChainIntoPbMachCFG.symSigs [
      fun s => ∃ pa sa, s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed),
      fun s => ∃ ptr req pa sa, s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa freeStackNeed),
      fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
      fun s => ∃ basePtr pa sa, s = abiCallSpec 2 0 (dropSliceChainEpochSpec m.Heap m.Block basePtr [] pa sa freeStackNeed)
    ]
    let tailPost : List Val → SepProp := abiCallPostSret
      (chainIntoPbSpec m.Heap m.Block selfPtr sretPtr ch physAvail slotsAvail allocStackNeed freeStackNeed)
      [.i64 sretPtr, .i64 selfPtr] 0
    let paAfter := physAvail - optAllocPhysCost (112 * ch.links.length)
    let saAfter := slotsAvail - optAllocSlotsCost (112 * ch.links.length)
    IRReaches spqrChainIntoPbIR callees ab
      (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 188 ∗ emp) 20
      [.i64 0#64, .i64 bufPtr, .i64 0#64, .i64 0#64, .i64 selfPtr, .i64 sretPtr,
        .i64 (BitVec.ofNat 64 ch.links.length), .i64 newBufPtr,
        .i64 (BitVec.ofNat 64 ch.links.length), .i64 ch.sendEpoch]
      (ptsToU32 (ab 0) .full ch.dir.toI32 ∗
        ptsToU64 (ab 0 + 4#64) .full ch.currentEpoch ∗
        ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToUninit (ab 0 + 20#64) 4 ∗ ptsToUninit (ab 0 + 24#64) 148 ∗ ptsToUninit (ab 0 + 172#64) 16 ∗
        ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
        ptsToU64 (selfPtr + 0x10#64) .full (BitVec.ofNat 64 head) ∗
        ptsToU64 (selfPtr + 0x18#64) .full (BitVec.ofNat 64 ch.links.length) ∗
        SpqrByteVecOwn m.Block (selfPtr + 0x20#64) .full ch.nextRoot ∗
        ptsToU64 (selfPtr + 0x38#64) .full ch.currentEpoch ∗
        ptsToU64 (selfPtr + 0x40#64) .full ch.sendEpoch ∗
        ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗
        ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys ∗
        ptsToU32 (selfPtr + 0x50#64) .full ch.dir.toI32 ∗
        ptsTo (selfPtr + 0x54#64) .full padSelf ∗ ptsToUninit sretPtr 0x50 ∗
        ChainEpochPBSliceOwn m.Block newBufPtr .full (ch.links.map intoPbMapFn) ∗
        (if ch.links.length = 0 then emp else m.Block newBufPtr (ch.links.length * 112)) ∗
        (if cap = 0 then emp else ptsToUninit bufPtr (cap * 112) ∗ m.Block bufPtr (cap * 112)) ∗
        m.Heap paAfter saAfter ∗ ctx) tailPost := by
  intro callees tailPost paAfter saAfter
  have hB22 : IRReaches spqrChainIntoPbIR callees ab
      (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 188 ∗ emp) 22
      [.i64 selfPtr, .i64 sretPtr, .i64 (BitVec.zeroExtend 64 ch.dir.toI32),
        .i64 (BitVec.ofNat 64 ch.links.length), .i64 newBufPtr,
        .i64 ch.currentEpoch, .i64 (BitVec.ofNat 64 ch.links.length), .i64 ch.sendEpoch]
      (ptsToU32 (ab 0) .full ch.dir.toI32 ∗
        ptsToU64 (ab 0 + 4#64) .full ch.currentEpoch ∗
        ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToUninit (ab 0 + 20#64) 4 ∗ ptsToUninit (ab 0 + 24#64) 148 ∗ ptsToUninit (ab 0 + 172#64) 16 ∗
        ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
        ptsToU64 (selfPtr + 0x10#64) .full (BitVec.ofNat 64 head) ∗
        ptsToU64 (selfPtr + 0x18#64) .full (BitVec.ofNat 64 ch.links.length) ∗
        SpqrByteVecOwn m.Block (selfPtr + 0x20#64) .full ch.nextRoot ∗
        ptsToU64 (selfPtr + 0x38#64) .full ch.currentEpoch ∗
        ptsToU64 (selfPtr + 0x40#64) .full ch.sendEpoch ∗
        ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗
        ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys ∗
        ptsToU32 (selfPtr + 0x50#64) .full ch.dir.toI32 ∗
        ptsTo (selfPtr + 0x54#64) .full padSelf ∗ ptsToUninit sretPtr 0x50 ∗
        ChainEpochPBSliceOwn m.Block newBufPtr .full (ch.links.map intoPbMapFn) ∗
        (if ch.links.length = 0 then emp else m.Block newBufPtr (ch.links.length * 112)) ∗
        m.Heap paAfter saAfter ∗ ctx) tailPost := by
    conv => arg 7; dsimp only [SpqrByteVecOwn]
    ir_exists capNR; ir_exists ptrNR
    ir_pure_left ⟨hnr_hdr_bnd, hnr_le_cap, hcapNR_lt63, hptrNR_ne, hptrNR_bnd⟩
    simp only [ite_true]
    rw [show selfPtr + 0x20#64 + 8#64 = selfPtr + 0x28#64 from addr_add_nat_add selfPtr 32 8,
      show selfPtr + 0x20#64 + 0x10#64 = selfPtr + 0x30#64 from addr_add_nat_add selfPtr 32 16]
    let nrW128 : BitVec 128 := word128OfBytesLE (leBytes64 (BitVec.ofNat 64 capNR) ++ leBytes64 ptrNR) 0
    have hnr16_bytes : leBytes128 nrW128 = leBytes64 (BitVec.ofNat 64 capNR) ++ leBytes64 ptrNR := by
      dsimp only [nrW128]; rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
        List.take_of_length_le (by simp)]
    have hnr16 : (ptsToU64 (selfPtr + 0x20#64) .full (BitVec.ofNat 64 capNR) ∗
        ptsToU64 (selfPtr + 0x28#64) .full ptrNR) = ptsTo (selfPtr + 0x20#64) .full (leBytes128 nrW128) := by
      rw [hnr16_bytes, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length, addr_add_nat_add selfPtr 32 8]; rfl
    let parW : BitVec 64 := word64OfBytesLE (leBytes32 ch.params.maxJump ++ leBytes32 ch.params.maxOooKeys) 0
    have hpar_bytes : leBytes64 parW = leBytes32 ch.params.maxJump ++ leBytes32 ch.params.maxOooKeys := by
      dsimp only [parW]; rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp), List.drop_zero,
        List.take_of_length_le (by simp)]
    have hpar8 : (ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗
        ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys) = ptsToU64 (selfPtr + 0x48#64) .full parW := by
      unfold ptsToU64; rw [hpar_bytes, ptsTo_append (by simp), AtomSep.Pure.leBytes32_length,
        addr_add_nat_add selfPtr 72 4]; rfl
    ir_sep_rw [hnr16, hpar8]
    ir_alloca_split sretPtr [16, 8, 16, 16, 8, 4, 8, 4]
    ir_enter; repeat ir_step_mem
    have hnr_sret : ptsTo (sretPtr + 0x18#64) .full (leBytes128 (word128OfBytesLE (leBytes128 nrW128) 0)) =
        (ptsToU64 (sretPtr + 0x18#64) .full (BitVec.ofNat 64 capNR) ∗ ptsToU64 (sretPtr + 0x20#64) .full ptrNR) := by
      rw [AtomSep.Pure.word128OfBytesLE_leBytes128, hnr16_bytes, ptsTo_append (by simp),
        show BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 capNR)).length = 8#64 from rfl,
        addr_add_nat_add sretPtr 24 8]; rfl
    have hpar_sret : ptsTo (sretPtr + 0x44#64) .full (leBytes64 parW) =
        (ptsToU32 (sretPtr + 0x44#64) .full ch.params.maxJump ∗ ptsToU32 (sretPtr + 0x48#64) .full ch.params.maxOooKeys) := by
      rw [hpar_bytes, ptsTo_append (by simp),
        show BitVec.ofNat 64 (leBytes32 ch.params.maxJump).length = 4#64 from rfl,
        addr_add_nat_add sretPtr 68 4]; rfl
    have hnr_self : (ptsTo (selfPtr + 0x20#64) .full (leBytes128 nrW128) ∗
        ptsToU64 (selfPtr + 0x30#64) .full (BitVec.ofNat 64 ch.nextRoot.length)) =
        ptsTo (selfPtr + 0x20#64) .full (leBytes128 nrW128 ++ leBytes64 (BitVec.ofNat 64 ch.nextRoot.length)) := by
      rw [ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes128 nrW128).length = 0x10#64 from rfl,
        addr_add_nat_add selfPtr 32 16]; rfl
    ir_sep_rw [hnr_sret, hpar_sret, show ptsToU64 (sretPtr + 0x28#64 + 8#64) .full ch.currentEpoch =
      ptsToU64 (sretPtr + 0x30#64) .full ch.currentEpoch from by rw [addr_add_nat_add sretPtr 40 8]]
    rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 ch.dir.toI32) = ch.dir.toI32 by simp]
    ir_sep_apply (pack_sret_chainPB m.Block sretPtr newBufPtr ch capNR ptrNR
      hsret_bnd hlen_lt63 hnew_ne hnew_al hnew_bnd hnr_le_cap hcapNR_lt63 hptrNR_ne hptrNR_bnd)
    ir_sep_rw [hnr_self, show ptsToU64 (selfPtr + 0x48#64) .full parW =
      ptsTo (selfPtr + 0x48#64) .full (leBytes32 ch.params.maxJump ++ leBytes32 ch.params.maxOooKeys) from
        by unfold ptsToU64; rw [hpar_bytes]]
    ir_sep_apply (uninit_chain_self selfPtr (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 head)
      (BitVec.ofNat 64 ch.links.length) ch.currentEpoch ch.sendEpoch
      (leBytes128 nrW128 ++ leBytes64 (BitVec.ofNat 64 ch.nextRoot.length))
      (leBytes32 ch.params.maxJump ++ leBytes32 ch.params.maxOooKeys) padSelf ch.dir.toI32
      (by simp) (by simp) hpadSelf)
    ir_sep_apply (uninit_ab0_20 (ab 0) ch.dir.toI32 ch.currentEpoch (BitVec.ofNat 64 cap))
    ir_alloca_reclaim (ab 0) [20, 4, 148, 16]
    ir_steps
    change _ ⊢ (ptsToUninit selfPtr 88 ∗ ChainPBOwn m.Block sretPtr .full ch.intoPb ∗
      m.Heap paAfter saAfter) ∗ ptsToUninit (ab 0) 188 ∗ emp
    sep_cancel
  ir_enter; ir_steps
  apply VDec.IR.wpOps_call0 (spec := abiCallSpec 2 0
    (dropSliceChainEpochSpec m.Heap m.Block (bufPtr + 0#64 * BitVec.zeroExtend 64 0x70#32) [] paAfter saAfter freeStackNeed))
  · exact ⟨bufPtr + 0#64 * BitVec.zeroExtend 64 0x70#32, paAfter, saAfter, rfl⟩
  · ir_abi_simp; dsimp only [dropSliceChainEpochSpec, ChainEpochSliceOwn]
    exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, by decide, by simp; omega⟩ Entails.rfl))
  ir_abi_simp; dsimp only [VDec.Lift.abiCallPost, dropSliceChainEpochSpec]
  simp only [List.length_nil, Nat.zero_mul, ptsToUninit_zero, AtomSep.emp_sepConj]
  ir_steps
  apply VDec.IR.wpOps_call0 (spec := abiCallSpec 2 0
    (dropSliceChainEpochSpec m.Heap m.Block bufPtr [] paAfter saAfter freeStackNeed))
  · exact ⟨bufPtr, paAfter, saAfter, rfl⟩
  · ir_abi_simp; dsimp only [dropSliceChainEpochSpec, ChainEpochSliceOwn]
    exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, by decide, by simp; omega⟩ Entails.rfl))
  ir_abi_simp; dsimp only [VDec.Lift.abiCallPost, dropSliceChainEpochSpec]
  simp only [List.length_nil, Nat.zero_mul, ptsToUninit_zero, AtomSep.emp_sepConj]
  ir_steps; ir_branch hcap0
  · have hcap_eq0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0
    simp only [hcap_eq0, ite_true, AtomSep.emp_sepConj] at hB22 ⊢
    exact IRReaches.conseq (by sep_perm) hB22
  · have hcap_ne0 : cap ≠ 0 := fun h0 => by simp [h0] at hcap0
    simp only [hcap_ne0, ite_false]
    ir_enter
    apply VDec.IR.wpOps_call0 (spec := abiCallSpec 3 0
      (freeBlockNoRefundSpec m.Heap m.Block bufPtr (cap * 112) paAfter saAfter freeStackNeed))
    · exact ⟨bufPtr, cap * 112, paAfter, saAfter, rfl⟩
    · ir_abi_simp; dsimp only [freeBlockNoRefundSpec]
      exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hbuf_ne⟩ Entails.rfl))
    ir_abi_simp; dsimp only [VDec.Lift.abiCallPost, freeBlockNoRefundSpec]
    ir_steps; exact IRReaches.conseq (by sep_perm) hB22

/-! ## 2. Element-Conversion Loop (`B8 -> B9` and `B11 -> B12`) -/

set_option maxHeartbeats 800000 in
private theorem intoPb_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (callees : CalleeEnv) (ab : VDec.IR.AllocaId → BitVec 64)
    (tailPost : List Val → SepProp) (bid exitBid : VDec.IR.BlockId)
    (hbid : bid = 8 ∧ exitBid = 9 ∨ bid = 11 ∧ exitBid = 12) :
    ∀ (es : List ChainEpoch) (src dst : BitVec 64) (inv : List Val) (R : SepProp),
      es ≠ [] → es.length * 112 < 2 ^ 63 →
      src.toNat + es.length * 112 ≤ 2 ^ 64 → dst.toNat + es.length * 112 ≤ 2 ^ 64 →
      inv.length = 12 →
      IRReaches spqrChainIntoPbIR callees ab
        (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 188 ∗ emp) exitBid inv
        (ptsToUninit (ab 0 + 24#64) 148 ∗ ptsToUninit src (es.length * 112) ∗
          ChainEpochPBSliceOwn m.Block dst .full (es.map intoPbMapFn) ∗ R) tailPost →
      IRReaches spqrChainIntoPbIR callees ab
        (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 188 ∗ emp) bid
        ([.i64 (src + 0x38#64), .i64 (BitVec.ofNat 64 (es.length * 112)), .i64 (dst + 0x34#64)] ++ inv)
        (ptsToUninit (ab 0 + 24#64) 148 ∗ ChainEpochSliceOwn m.Block src .full es ∗
          ptsToUninit dst (es.length * 112) ∗ R) tailPost := by
  intro es
  induction es with
  | nil => intro _ _ _ _ hne; exact absurd rfl hne
  | cons e rest ih =>
    intro src dst inv R _ hlt hsrc hdst hinv hk
    rcases inv with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | ⟨v8, _ | ⟨v9, _ | ⟨v10, _ | ⟨v11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      try simp at hinv
    simp only [ChainEpochSliceOwn, List.length_cons] at hlt hsrc hdst ⊢
    rw [show (rest.length + 1) * 112 = 112 + rest.length * 112 by omega,
      ptsToUninit_add (addr := dst) (m := 112) (n := rest.length * 112) (by omega)]
    ir_sep_apply (epoch_intoPb_detach m.Block src e (by omega))
    ir_exists bsS; ir_exists padS; ir_exists bsR; ir_exists padR; ir_exists H
    ir_pure_left ⟨hbsS, hps, hbsR, hpr, hrec⟩
    ir_alloca_split (ab 0 + 24#64) [4, 16, 16, 16, 16, 8, 16, 8, 16, 8, 16, 8]
    refine IRReaches.materialize_uninit_pre (ab 0 + 24#64) 4 (by sep_perm) fun stk4 hstk4 => ?_
    let srcBs := bsS ++ padS ++ bsR ++ padR
    have hsrc_len : srcBs.length = 112 := by simp [srcBs, hbsS, hps, hbsR, hpr]
    ir_alloca_split dst [16, 16, 16, 4, 16, 32, 8, 4]
    have hstep : ∀ (bid' exitBid' : VDec.IR.BlockId),
        bid' = 8 ∧ exitBid' = 9 ∨ bid' = 11 ∧ exitBid' = 12 →
        (∀ p0_n p1_n p2_n : BitVec 64,
          p0_n = src + 0x70#64 + 0x38#64 → p1_n = BitVec.ofNat 64 (rest.length * 112) →
          p2_n = dst + 0x70#64 + 0x34#64 →
          IRReaches spqrChainIntoPbIR callees ab
            (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 188 ∗ emp)
            (if rest = [] then exitBid' else bid')
            (if rest = [] then [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]
             else [.i64 p0_n, .i64 p1_n, .i64 p2_n, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11])
            (ptsToUninit (ab 0 + 24#64) 148 ∗ ptsToUninit src 112 ∗
              ChainEpochPBOwn m.Block dst .full (intoPbMapFn e) ∗
              ChainEpochSliceOwn m.Block (src + 0x70#64) .full rest ∗
              ptsToUninit (dst + 0x70#64) (rest.length * 112) ∗ R) tailPost) →
        IRReaches spqrChainIntoPbIR callees ab
          (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 188 ∗ emp) bid'
          [.i64 (src + 0x38#64), .i64 (BitVec.ofNat 64 (112 + rest.length * 112)),
            .i64 (dst + 0x34#64), v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]
          (ptsTo src .full srcBs ∗ ptsTo (ab 0 + 24#64) .full stk4 ∗
            ptsToUninit (ab 0 + 28#64) 16 ∗ ptsToUninit (ab 0 + 44#64) 16 ∗
            ptsToUninit (ab 0 + 60#64) 16 ∗ ptsToUninit (ab 0 + 76#64) 16 ∗
            ptsToUninit (ab 0 + 92#64) 8 ∗ ptsToUninit (ab 0 + 100#64) 16 ∗
            ptsToUninit (ab 0 + 116#64) 8 ∗ ptsToUninit (ab 0 + 124#64) 16 ∗
            ptsToUninit (ab 0 + 140#64) 8 ∗ ptsToUninit (ab 0 + 148#64) 16 ∗
            ptsToUninit (ab 0 + 164#64) 8 ∗
            ptsToUninit dst 16 ∗ ptsToUninit (dst + 16#64) 16 ∗ ptsToUninit (dst + 32#64) 16 ∗
            ptsToUninit (dst + 48#64) 4 ∗ ptsToUninit (dst + 52#64) 16 ∗
            ptsToUninit (dst + 68#64) 32 ∗ ptsToUninit (dst + 100#64) 8 ∗
            ptsToUninit (dst + 108#64) 4 ∗ H ∗
            ChainEpochSliceOwn m.Block (src + 0x70#64) .full rest ∗
            ptsToUninit (dst + 0x70#64) (rest.length * 112) ∗ R) tailPost := by
      intro bid' exitBid' hb' hcont
      have hsub_cnt : BitVec.ofNat 64 (112 + rest.length * 112) - 112#64 = BitVec.ofNat 64 (rest.length * 112) := by
        rw [show (112#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl,
          ofNat64_sub (by omega) (by omega)]; congr 1; omega
      have hrest_nil_of_eq : BitVec.ofNat 64 (112 + rest.length * 112) = 112#64 → rest = [] := by
        intro heq; by_contra hne
        have hpos : 0 < rest.length := List.length_pos_of_ne_nil hne
        have h0 : (BitVec.ofNat 64 (112 + rest.length * 112)).toNat = (112#64 : BitVec 64).toNat := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h0
        change 112 + rest.length * 112 = 112 at h0; omega
      let blk := stk4 ++ List.take 48 (List.drop 56 srcBs)
      have hblk_len : blk.length = 52 := by simp [blk, hstk4, hsrc_len]
      let abFull := blk ++ leBytes128 (word128OfBytesLE (List.take 16 srcBs) 0) ++
        List.take 32 (List.drop 16 srcBs) ++ List.take 48 (List.drop 56 srcBs)
      have habFull_len : abFull.length = 148 := by simp [abFull, hblk_len, hsrc_len]
      have hiter_pack :
          (ptsTo (ab 0 + 24#64) .full blk ∗
            ptsTo (ab 0 + 76#64) .full (leBytes128 (word128OfBytesLE (List.take 16 srcBs) 0)) ∗
            ptsTo (ab 0 + 92#64) .full (List.take 32 (List.drop 16 srcBs)) ∗
            ptsTo (ab 0 + 124#64) .full (List.take 48 (List.drop 56 srcBs)) ∗
            ptsTo src .full srcBs ∗
            ptsTo dst .full (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE (List.take 16 srcBs) 0)) 0)) ∗
            ptsTo (dst + 16#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.take 32 (List.drop 16 srcBs))) 0)) ∗
            ptsTo (dst + 32#64) .full (leBytes128 (word128OfBytesLE (List.drop 16 (List.take 32 (List.drop 16 srcBs))) 0)) ∗
            ptsToU32 (dst + 48#64) .full (word32OfBytesLE (List.take 4 (List.drop 48 srcBs)) 0) ∗
            ptsTo (dst + 52#64) .full (leBytes128 (word128OfBytesLE (List.take 16 blk) 0)) ∗
            ptsTo (dst + 68#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 16 blk)) 0)) ∗
            ptsTo (dst + 68#64 + 16#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 32 blk)) 0)) ∗
            ptsToU64 (dst + 100#64) .full (BitVec.zeroExtend 64 (word32OfBytesLE (List.drop 48 blk) 0) |||
              BitVec.zeroExtend 64 (word32OfBytesLE (List.take 4 (List.drop 104 srcBs)) 0) <<< 32)) ⊢
          |==> (ptsToUninit (ab 0 + 24#64) 148 ∗ ptsToUninit src 112 ∗
            ptsTo dst .full bsS ∗ ptsTo (dst + 52#64) .full (stk4 ++ bsR)) := by
        have hab_u : (ptsTo (ab 0 + 24#64) .full blk ∗
            ptsTo (ab 0 + 76#64) .full (leBytes128 (word128OfBytesLE (List.take 16 srcBs) 0)) ∗
            ptsTo (ab 0 + 92#64) .full (List.take 32 (List.drop 16 srcBs)) ∗
            ptsTo (ab 0 + 124#64) .full (List.take 48 (List.drop 56 srcBs))) ⊢ |==> ptsToUninit (ab 0 + 24#64) 148 :=
          Entails.trans (ptsTo_join4_norm (ab 0 + 24#64) (ab 0 + 76#64) (ab 0 + 92#64) (ab 0 + 124#64) (ab 0 + 24#64)
            _ _ _ _ abFull rfl (by simp [hblk_len, BitVec.add_assoc]) (by simp [hblk_len, BitVec.add_assoc])
            (by simp [hblk_len, hsrc_len, BitVec.add_assoc]) rfl (by simp [hblk_len, hsrc_len]))
            (uninit_of_ptsTo habFull_len)
        have hdS : (ptsTo dst .full (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE (List.take 16 srcBs) 0)) 0)) ∗
            ptsTo (dst + 16#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.take 32 (List.drop 16 srcBs))) 0)) ∗
            ptsTo (dst + 32#64) .full (leBytes128 (word128OfBytesLE (List.drop 16 (List.take 32 (List.drop 16 srcBs))) 0)) ∗
            ptsToU32 (dst + 48#64) .full (word32OfBytesLE (List.take 4 (List.drop 48 srcBs)) 0)) ⊢ ptsTo dst .full bsS := by
          unfold ptsToU32
          exact ptsTo_join4_norm dst (dst + 16#64) (dst + 32#64) (dst + 48#64) dst _ _ _ _ bsS
            rfl (by simp) (by simp) (by simp)
            (by
              have ha : leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE (List.take 16 srcBs) 0)) 0) = List.take 16 (List.drop 0 srcBs) := by
                rw [AtomSep.Pure.word128OfBytesLE_leBytes128, ← List.drop_zero (l := srcBs)]
                exact le128_w128_take (bs := srcBs) (k := 0) (by omega)
              have hb : leBytes128 (word128OfBytesLE (List.take 16 (List.take 32 (List.drop 16 srcBs))) 0) = List.take 16 (List.drop 16 srcBs) := by
                rw [List.take_take]; exact le128_w128_take (bs := srcBs) (k := 16) (by omega)
              have hc : leBytes128 (word128OfBytesLE (List.drop 16 (List.take 32 (List.drop 16 srcBs))) 0) = List.take 16 (List.drop 32 srcBs) := by
                rw [List.drop_take, List.drop_drop]; exact le128_w128_take (bs := srcBs) (k := 32) (by omega)
              have hd := le32_w32_take (bs := srcBs) (k := 48) (by omega)
              rw [ha, hb, hc, hd, slice_join (by omega), slice_join (by omega), slice_join (by omega), List.drop_zero]
              simp [srcBs, List.append_assoc, hbsS]) (by simp)
        have hdR : (ptsTo (dst + 52#64) .full (leBytes128 (word128OfBytesLE (List.take 16 blk) 0)) ∗
            ptsTo (dst + 68#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 16 blk)) 0)) ∗
            ptsTo (dst + 68#64 + 16#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 32 blk)) 0)) ∗
            ptsToU64 (dst + 100#64) .full (BitVec.zeroExtend 64 (word32OfBytesLE (List.drop 48 blk) 0) |||
              BitVec.zeroExtend 64 (word32OfBytesLE (List.take 4 (List.drop 104 srcBs)) 0) <<< 32)) ⊢
            ptsTo (dst + 52#64) .full (stk4 ++ bsR) := by
          unfold ptsToU64
          exact ptsTo_join4_norm (dst + 52#64) (dst + 68#64) (dst + 68#64 + 16#64) (dst + 100#64) (dst + 52#64)
            _ _ _ _ (stk4 ++ bsR) rfl (by simp [BitVec.add_assoc]) (by simp [BitVec.add_assoc]) (by simp [BitVec.add_assoc])
            (by
              have ha := le128_w128_take (bs := blk) (k := 0) (by omega)
              have hb := le128_w128_take (bs := blk) (k := 16) (by omega)
              have hc := le128_w128_take (bs := blk) (k := 32) (by omega)
              have hd48 : List.drop 48 blk = List.take 4 (List.drop 48 blk) := (List.take_of_length_le (by simp [hblk_len])).symm
              have hd : leBytes64 (BitVec.zeroExtend 64 (word32OfBytesLE (List.drop 48 blk) 0) |||
                  BitVec.zeroExtend 64 (word32OfBytesLE (List.take 4 (List.drop 104 srcBs)) 0) <<< 32) =
                  List.take 4 (List.drop 48 blk) ++ List.take 4 (List.drop 104 srcBs) := by
                rw [le64_pack_u32_pair, show word32OfBytesLE (List.drop 48 blk) 0 = word32OfBytesLE (List.take 4 (List.drop 48 blk)) 0 from congrArg (word32OfBytesLE · 0) hd48,
                  le32_w32_take (bs := blk) (k := 48) (by omega), le32_w32_take (bs := srcBs) (k := 104) (by omega)]
              simp only [List.drop_zero] at ha
              rw [ha, hb, hc, hd, ← List.append_assoc, show List.take 16 blk = List.take 16 (List.drop 0 blk) from rfl,
                slice_join (by omega), slice_join (by omega), slice_join (by omega),
                List.drop_zero, List.take_of_length_le (by omega)]
              dsimp only [blk]; rw [List.append_assoc, slice_join (by omega)]
              congr 1; dsimp only [srcBs]
              rw [List.append_assoc (bsS ++ padS), List.drop_append_of_le_length (by simp [hbsS, hps]),
                List.drop_eq_nil_of_le (by simp [hbsS, hps]), List.nil_append]
              simp [hbsR]) (by simp)
        refine Entails.trans (Entails.trans (by sep_perm)
          (AtomSep.sepConj_mono (AtomSep.sepConj_mono hab_u (uninit_of_ptsTo (p := src) hsrc_len)) (AtomSep.sepConj_mono hdS hdR))) ?_
        refine Entails.trans (AtomSep.sepConj_mono (AtomSep.bupd_sepConj _ _) Entails.rfl) ?_
        exact Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_perm))
      rcases hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
        ir_enter; ir_steps; simp only [ptsToU64]
        ir_sep_apply (ptsTo_join_norm (ab 0 + 148#64) (ab 0 + 164#64) (ab 0 + 148#64)
          (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 80 srcBs)) 0))
          (leBytes64 (word64OfBytesLE (List.take 8 (List.drop 96 srcBs)) 0))
          (List.take 24 (List.drop 80 srcBs))
          rfl (by simp only [AtomSep.Pure.leBytes128_length]; bv_omega)
          (by rw [le128_w128_take (by omega), le64_w64_take (by omega)]; exact slice_join (by omega)) (by simp))
        ir_steps; simp only [ptsToU64]
        ir_sep_apply (ptsTo_join3_norm (ab 0 + 124#64) (ab 0 + 140#64) (ab 0 + 148#64) (ab 0 + 124#64)
          (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 56 srcBs)) 0))
          (leBytes64 (word64OfBytesLE (List.take 8 (List.drop 72 srcBs)) 0))
          (List.take 24 (List.drop 80 srcBs)) (List.take 48 (List.drop 56 srcBs))
          rfl (by simp only [AtomSep.Pure.leBytes128_length]; bv_omega)
          (by simp only [AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes64_length]; bv_omega)
          (by rw [le128_w128_take (by omega), le64_w64_take (by omega), slice_join (by omega)]; exact slice_join (by omega))
          (by simp; omega))
        ir_steps; simp only [ptsToU64]
        ir_sep_apply (ptsTo_join3_norm (ab 0 + 92#64) (ab 0 + 100#64) (ab 0 + 116#64) (ab 0 + 92#64)
          (leBytes64 (word64OfBytesLE (List.take 8 (List.drop 16 srcBs)) 0))
          (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 24 srcBs)) 0))
          (leBytes64 (word64OfBytesLE (List.take 8 (List.drop 40 srcBs)) 0))
          (List.take 32 (List.drop 16 srcBs))
          rfl (by simp only [AtomSep.Pure.leBytes64_length]; bv_omega)
          (by simp only [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes128_length]; bv_omega)
          (by rw [le64_w64_take (by omega), le128_w128_take (by omega), le64_w64_take (by omega),
                slice_join (by omega)]; exact slice_join (by omega)) (by simp))
        ir_steps
        ir_sep_apply (ptsTo_join4_norm (ab 0 + 24#64) (ab 0 + 28#64) (ab 0 + 44#64) (ab 0 + 60#64) (ab 0 + 24#64)
          stk4
          (leBytes128 (word128OfBytesLE (List.take 16 (List.take 32 (List.take 48 (List.drop 56 srcBs)))) 0))
          (leBytes128 (word128OfBytesLE (List.drop 16 (List.take 32 (List.take 48 (List.drop 56 srcBs)))) 0))
          (leBytes128 (word128OfBytesLE (List.drop 8 (List.take 24 (List.drop 80 srcBs))) 0)) blk
          rfl (by simp [hstk4, BitVec.add_assoc]) (by simp [hstk4, BitVec.add_assoc]) (by simp [hstk4, BitVec.add_assoc])
          (by
            have h56 : leBytes128 (word128OfBytesLE (List.take 16 (List.take 32 (List.take 48 (List.drop 56 srcBs)))) 0) = List.take 16 (List.drop 56 srcBs) := by
              rw [List.take_take, List.take_take]; exact le128_w128_take (by omega)
            have h72 : leBytes128 (word128OfBytesLE (List.drop 16 (List.take 32 (List.take 48 (List.drop 56 srcBs)))) 0) = List.take 16 (List.drop 72 srcBs) := by
              rw [List.take_take, List.drop_take, List.drop_drop]; exact le128_w128_take (by omega)
            have h88 : leBytes128 (word128OfBytesLE (List.drop 8 (List.take 24 (List.drop 80 srcBs))) 0) = List.take 16 (List.drop 88 srcBs) := by
              rw [List.drop_take, List.drop_drop]; exact le128_w128_take (by omega)
            rw [h56, h72, h88, List.append_assoc, List.append_assoc]
            dsimp only [blk]; congr 1; rw [← List.append_assoc, slice_join (by omega), slice_join (by omega)])
          (by simp [hstk4]))
        ir_steps
        ir_branch hne_rest
        · have hrest_ne : rest ≠ [] := fun hnil => by subst hnil; simp at hne_rest
          ir_sep_apply hiter_pack
          refine IRReaches.materialize_uninit_pre (dst + 108#64) 4 (by sep_perm) fun nPadR hnPadR => ?_
          ir_sep_apply (ptsTo_join3_norm dst (dst + 52#64) (dst + 108#64) dst
            bsS (stk4 ++ bsR) nPadR (bsS ++ stk4 ++ bsR ++ nPadR)
            rfl (by simp [hbsS]) (by simp [hbsS, hstk4, hbsR])
            (by simp [List.append_assoc]) (by simp [hbsS, hstk4, hbsR, hnPadR]))
          ir_sep_apply (hrec dst stk4 nPadR (by omega) hstk4 hnPadR)
          have hcr := hcont (src + 56#64 + 112#64) (BitVec.ofNat 64 (112 + rest.length * 112) - 112#64)
            (dst + 52#64 + 112#64) (by bv_omega) hsub_cnt (by bv_omega)
          simp only [hrest_ne, ite_false] at hcr; exact IRReaches.conseq (by sep_perm) hcr
        · have hrest_nil : rest = [] := hrest_nil_of_eq (by simp only [Bool.not_eq_false', beq_iff_eq] at hne_rest; exact hne_rest)
          ir_sep_apply hiter_pack
          refine IRReaches.materialize_uninit_pre (dst + 108#64) 4 (by sep_perm) fun nPadR hnPadR => ?_
          ir_sep_apply (ptsTo_join3_norm dst (dst + 52#64) (dst + 108#64) dst
            bsS (stk4 ++ bsR) nPadR (bsS ++ stk4 ++ bsR ++ nPadR)
            rfl (by simp [hbsS]) (by simp [hbsS, hstk4, hbsR])
            (by simp [List.append_assoc]) (by simp [hbsS, hstk4, hbsR, hnPadR]))
          ir_sep_apply (hrec dst stk4 nPadR (by omega) hstk4 hnPadR)
          have hcr := hcont (src + 0x70#64 + 0x38#64) 0#64 (dst + 0x70#64 + 0x34#64) rfl (by simp [hrest_nil]) rfl
          simp only [hrest_nil, ite_true] at hcr; rw [hrest_nil]; exact IRReaches.conseq (by sep_perm) hcr)
    refine IRReaches.conseq (by sep_perm) (hstep bid exitBid hbid fun p0n p1n p2n hp0 hp1 hp2 => ?_)
    by_cases hr : rest = []
    · subst hr
      simp only [ite_true, List.length_nil, Nat.zero_mul, ChainEpochSliceOwn, ptsToUninit_zero,
        AtomSep.emp_sepConj, List.map_cons, List.map_nil, ChainEpochPBSliceOwn, AtomSep.sepConj_emp] at hk ⊢
      exact IRReaches.conseq (by sep_perm) hk
    · simp only [hr, ite_false]; rw [hp0, hp1, hp2]
      have hih := ih (src + 0x70#64) (dst + 0x70#64) [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]
        (ptsToUninit src 112 ∗ ChainEpochPBOwn m.Block dst .full (intoPbMapFn e) ∗ R)
        hr (by omega) (add_ofNat_bound (n1 := 112) (by omega)) (add_ofNat_bound (n1 := 112) (by omega)) rfl ?_
      · exact IRReaches.conseq (by sep_perm) hih
      · refine IRReaches.conseq ?_ hk
        rw [show ptsToUninit src ((e :: rest).length * 112) =
          (ptsToUninit src 112 ∗ ptsToUninit (src + 0x70#64) (rest.length * 112)) from by
            rw [List.length_cons, show (rest.length + 1) * 112 = 112 + rest.length * 112 by omega]
            exact ptsToUninit_add (by omega)]
        simp only [List.map_cons, ChainEpochPBSliceOwn]; sep_perm

/-! ## 3. Exported `spqrChainIntoPbSym` Contract (`chain_into_pb_sym_ok`) -/

set_option maxHeartbeats 800000 in
/-- Verified `AbiCallOk` contract for `spqrChainIntoPbSym` (`Chain::into_pb`). -/
theorem chain_into_pb_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr sretPtr : BitVec 64) (ch : Chain)
    (physAvail slotsAvail allocStackNeed freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl) (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed)) :
    AbiCallOk onExit (pl.symAddr spqrChainIntoPbSym) ctx
      (chainIntoPbSpec m.Heap m.Block selfPtr sretPtr ch physAvail slotsAvail allocStackNeed freeStackNeed) := by
  rw [hpl.sym_chain_into_pb]
  have hcode : ctx ⊢ CodeAtomLoaded chainIntoPbAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  let mcs := 64 + allocStackNeed + freeStackNeed
  let callees : CalleeEnv := calleeEnvOfList pl spqrChainIntoPbMachCFG.symSigs [
    fun s => ∃ pa sa, s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed),
    fun s => ∃ ptr req pa sa, s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa freeStackNeed),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun s => ∃ basePtr pa sa, s = abiCallSpec 2 0 (dropSliceChainEpochSpec m.Heap m.Block basePtr [] pa sa freeStackNeed)
  ]
  have hcallees : VDec.Lift.CalleeAbiEnv onExit chainIntoPbAtom pl ctx mcs
      spqrChainIntoPbMachCFG.symSigs callees := by
    apply calleeAbiEnv_ofList; intro idx P hget
    match idx with
    | 0 =>
      cases hget
      exact calleeEntryOk_abi (symId := 0) (symName := rustAllocSym) (argCount := 2) (retCount := 1) (sretSyms := []) rfl
        (fun r hr hk ht => by
          dsimp only [chainIntoPbAtom, rustAllocSym] at hr ht; rw [spqrChainIntoPb_relocs_eq] at hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp at hk ht)
          exact hpl.ven_into_pb_alloc)
        fun _ ⟨pa, sa, hs⟩ => ⟨_, hs, {}, by dsimp only [rdlAllocSpec, mcs]; omega, halloc pa sa⟩
    | 1 =>
      cases hget
      exact calleeEntryOk_abi (symId := 1) (symName := rustDeallocSym) (argCount := 3) (retCount := 0) (sretSyms := []) rfl
        (fun r hr hk ht => by
          dsimp only [chainIntoPbAtom, rustDeallocSym] at hr ht; rw [spqrChainIntoPb_relocs_eq] at hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp at hk ht)
          exact hpl.ven_into_pb_dealloc)
        fun _ ⟨ptr, req, pa, sa, hs⟩ => ⟨_, hs, {}, by dsimp only [freeBlockNoRefundSpec, mcs]; omega,
          dealloc_no_refund_ok m ptr req pa sa freeStackNeed hdealloc⟩
    | 2 =>
      cases hget
      exact calleeEntryOk_abi (symId := 2) (symName := rustNoAllocShimSym) (argCount := 0) (retCount := 0) (sretSyms := []) rfl
        (fun r hr hk ht => by
          dsimp only [chainIntoPbAtom, rustNoAllocShimSym] at hr ht; rw [spqrChainIntoPb_relocs_eq] at hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp at hk ht)
          exact hpl.ven_into_pb_shim)
        fun _ hs => ⟨_, hs, {}, by dsimp only [rustNoAllocShimSpec, mcs]; omega, hshim⟩
    | 3 =>
      cases hget
      exact calleeEntryOk_abi_atom (symId := 3) (calleeId := dropSliceChainEpochAtom.id) (argCount := 2) (retCount := 0) (sretSyms := []) rfl
        (fun r hr hk ht => by
          dsimp only [chainIntoPbAtom, dropSliceChainEpochAtom] at hr ht; rw [spqrChainIntoPb_relocs_eq] at hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp at hk ht)
          · exact hpl.ven_into_pb_drop1
          · exact hpl.ven_into_pb_drop2)
        fun _ ⟨basePtr, pa, sa, hs⟩ => ⟨_, hs, {}, by dsimp only [dropSliceChainEpochSpec, mcs]; omega,
          drop_slice_chain_epoch_atom_ok m basePtr [] pa sa freeStackNeed hpl hctx hdealloc⟩
    | _ + 4 => cases hget
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_ctx chainIntoPbAtom
    spqrChainIntoPbMachCFG spqrChainIntoPbHints spqrChainIntoPbIR callees _ 1 0 mcs
    hcode spqrChainIntoPb_decompiled spqrChainIntoPb_all64 rfl rfl rfl
    (by dsimp only [chainIntoPbSpec, mcs, spqrChainIntoPbHints]; omega) {} hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only [mcs]; omega))
  intro ab args hab
  rcases args with _ | ⟨sretArg, _ | ⟨selfArg, _ | _⟩⟩
  · exact IRReaches.conseq (by dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret, Option.elim]; sep_perm) (IRReaches.pure_left False.elim)
  · cases sretArg <;> exact IRReaches.conseq (by dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret, VDec.Lift.packArgsAux, Option.elim]; sep_perm) (IRReaches.pure_left False.elim)
  · cases sretArg <;> try exact IRReaches.conseq (by dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret, VDec.Lift.packArgsAux, Option.elim]; sep_perm) (IRReaches.pure_left False.elim)
    cases selfArg <;> try exact IRReaches.conseq (by dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret, VDec.Lift.packArgsAux, Option.elim]; sep_perm) (IRReaches.pure_left False.elim)
    rename_i sretV selfV
    conv => arg 7; dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret,
      VDec.Lift.packArgsAux, Option.elim, chainIntoPbSpec, spqrChainIntoPbIR, VDec.IR.allocasUninit]
    ir_pure_left ⟨hx0, hx8, hsret_bnd, hmax, hphys, hslots⟩
    change selfV = selfPtr at hx0; change sretV = sretPtr at hx8; subst selfV sretV
    let tailPost : List Val → SepProp := abiCallPostSret
      (chainIntoPbSpec m.Heap m.Block selfPtr sretPtr ch physAvail slotsAvail allocStackNeed freeStackNeed)
      [.i64 sretPtr, .i64 selfPtr] 0
    change IRReaches spqrChainIntoPbIR callees ab
      (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 188 ∗ emp) 0 [.i64 sretPtr, .i64 selfPtr] _ tailPost
    conv => arg 7; dsimp only [ChainOwn]
    ir_exists padSelf; ir_pure_left ⟨hself_bnd, hpadSelf⟩
    rw [vecDequeChainEpochOwn_eq_exists_cap]
    conv => arg 7; dsimp only [VecDequeChainEpochWithCapOwn]
    ir_exists cap; ir_exists head; ir_exists bufPtr
    ir_pure_left ⟨hvd_bnd, hlen_le_cap, hcap_lt63, hcap0_hd, hcap_pos_hd, hbuf_ne, hbuf_al, hbuf_bnd⟩
    have hlen_lt63 : ch.links.length * 112 < 2 ^ 63 := by dsimp only [MAX_MALLOC_REQ] at hmax; omega
    ir_alloca_split (ab 0) [4, 8, 8, 4, 148, 16]
    let paAfter := physAvail - optAllocPhysCost (112 * ch.links.length)
    let saAfter := slotsAvail - optAllocSlotsCost (112 * ch.links.length)
    ir_enter; ir_steps; ir_branch hlen_ok
    · -- B3: spill dir, currentEpoch, cap
      ir_enter; ir_steps; ir_branch hlen0
      · -- B14 -> B15 -> B20 (empty links)
        have hlen_eq0 : ch.links.length = 0 := by
          rw [lsl7_sub_lsl4 hlen_lt63] at hlen0; have := (ofNat64_eq_zero_iff (by omega)).mp hlen0; omega
        have hlinks_nil : ch.links = [] := List.eq_nil_of_length_eq_zero hlen_eq0
        ir_enter; ir_branch hlen_ne0
        · exfalso; simp [hlen_eq0] at hlen_ne0
        · ir_enter
          have hbuf_uninit :
              (if cap = 0 then emp else
                if head + ch.links.length ≤ cap then
                  ChainEpochSliceOwn m.Block (bufPtr + BitVec.ofNat 64 (head * 112)) .full ch.links ∗
                  (if AtomSep.Dfrac.full = .full then
                    ptsToUninit bufPtr (head * 112) ∗
                    ptsToUninit (bufPtr + BitVec.ofNat 64 ((head + ch.links.length) * 112)) ((cap - (head + ch.links.length)) * 112) ∗
                    m.Block bufPtr (cap * 112)
                  else emp)
                else
                  let firstLen := cap - head
                  let wrapLen := ch.links.length - firstLen
                  ChainEpochSliceOwn m.Block (bufPtr + BitVec.ofNat 64 (head * 112)) .full (ch.links.take firstLen) ∗
                  ChainEpochSliceOwn m.Block bufPtr .full (ch.links.drop firstLen) ∗
                  (if AtomSep.Dfrac.full = .full then
                    ptsToUninit (bufPtr + BitVec.ofNat 64 (wrapLen * 112)) ((head - wrapLen) * 112) ∗
                    m.Block bufPtr (cap * 112)
                  else emp)) ⊢
              (if cap = 0 then emp else ptsToUninit bufPtr (cap * 112) ∗ m.Block bufPtr (cap * 112)) := by
            by_cases hc0 : cap = 0
            · simp only [hc0, ite_true]; exact Entails.rfl
            · have hhl : head ≤ cap := by have := hcap_pos_hd (by omega); omega
              simp only [hc0, hlinks_nil, List.length_nil, Nat.add_zero, hhl, ChainEpochSliceOwn,
                ite_true, ite_false, AtomSep.emp_sepConj]
              rw [← AtomSep.sepConj_assoc, ← ptsToUninit_add (by omega),
                show head * 112 + (cap - head) * 112 = cap * 112 by omega]
              exact Entails.rfl
          ir_sep_apply hbuf_uninit
          have h0len : (0#64 : BitVec 64) = BitVec.ofNat 64 ch.links.length := by simp [hlen_eq0]
          have hb20 := intoPb_b20_ok (ctx := ctx) m selfPtr sretPtr bufPtr 8#64 ch padSelf cap head
            physAvail slotsAvail allocStackNeed freeStackNeed ab hsret_bnd hpadSelf hcap_lt63 hlen_lt63
            hbuf_ne (by decide) (by decide) (by simp [hlen_eq0])
          rw [← h0len] at hb20
          refine IRReaches.conseq ?_ hb20
          simp only [hlinks_nil, List.length_nil, List.map_nil, ChainEpochPBSliceOwn, Nat.mul_zero,
            optAllocPhysCost, optAllocSlotsCost, ite_true, Nat.sub_zero, AtomSep.emp_sepConj]
          sep_perm
      · -- B4: len > 0 -> alloc -> B5 -> B6 -> loops -> B20
        have hlen_ne0 : ch.links.length ≠ 0 := fun h0 => by simp [h0] at hlen0
        have hne_nil : ch.links ≠ [] := fun h => hlen_ne0 (by simp [h])
        have hcap_ne0 : cap ≠ 0 := by omega
        have hhd_lt : head < cap := hcap_pos_hd (by omega)
        have hreq_ne0 : 112 * ch.links.length ≠ 0 := by omega
        have hreq_ne0' : ch.links.length * 112 ≠ 0 := by omega
        have hreq_toNat : (BitVec.ofNat 64 (ch.links.length * 112)).toNat = ch.links.length * 112 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [lsl7_sub_lsl4 hlen_lt63]
        ir_enter
        apply VDec.IR.wpOps_call0 (spec := abiCallSpec 0 0 rustNoAllocShimSpec)
        · rfl
        · dsimp only [abiCallSpec, VDec.Lift.abiCallPre, rustNoAllocShimSpec]
          exact Entails.of_eq (AtomSep.emp_sepConj _).symm
        dsimp only [abiCallSpec, VDec.Lift.abiCallPost, rustNoAllocShimSpec]; simp only []; rw [AtomSep.emp_sepConj]
        ir_steps
        apply VDec.IR.wpOps_call1 (spec := abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed))
        · exact ⟨physAvail, slotsAvail, rfl⟩
        · ir_abi_simp; dsimp only [rdlAllocSpec]; rw [hreq_toNat]
          exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left
            ⟨by omega, by dsimp only [MAX_MALLOC_REQ] at hmax ⊢; omega, by decide,
              by change 8 ≤ ch.links.length * 112; omega,
              by simpa [optAllocPhysCost, hreq_ne0, hne_nil, Nat.mul_comm] using hphys,
              by simpa [optAllocSlotsCost, hreq_ne0, hne_nil, Nat.mul_comm] using hslots⟩ Entails.rfl))
        intro newBufPtr
        ir_abi_simp; dsimp only [VDec.Lift.abiCallPost, rdlAllocSpec]
        rw [AtomSep.sepConj_assoc, hreq_toNat]
        ir_pure_left ⟨hnew_ne, hnew_al16, _, hnew_bnd⟩
        have hnew_al8 : newBufPtr.toNat % 8 = 0 := by omega
        ir_steps; ir_branch hnz_nb
        · exfalso; exact hnew_ne (by simpa using hnz_nb)
        · ir_enter; ir_branch hlen0_b5
          · exfalso; exact hlen_ne0 ((ofNat64_eq_zero_iff (by omega)).mp hlen0_b5)
          · ir_enter
            have hcc_hd : ConditionHolds CondCode.CC (AtomSep.subPState (BitVec.ofNat 64 head) (BitVec.ofNat 64 cap)) = true := by
              rw [condHolds_cc_sub64, decide_eq_true_iff]; simp only [BitVec.toNat_ofNat]; omega
            simp only [hcc_hd, ite_true, BitVec.sub_zero]
            rw [ofNat64_sub (by omega) (by omega)]
            have hmul_hd : BitVec.ofNat 64 head * BitVec.zeroExtend 64 0x70#32 - 0#64 * BitVec.zeroExtend 64 0x70#32 =
                BitVec.ofNat 64 (head * 112) := by
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat]
            have hmagic7 : (((9363#64 &&& 18446744069414649855#64 ||| 2454257664#64) &&& 18446462603027808255#64 |||
                80418967650304#64) &&& 281474976710655#64 ||| 2635168731965161472#64 : BitVec 64) = 0x2492492492492493#64 := by decide
            by_cases hwrap : head + ch.links.length ≤ cap
            · -- Non-wrapped case: Loop 1 over all ch.links
              have hhi : ConditionHolds CondCode.HI (AtomSep.subPState (BitVec.ofNat 64 ch.links.length) (BitVec.ofNat 64 (cap - head))) = false := by
                rw [condHolds_hi_sub64, decide_eq_false_iff_not]; simp only [BitVec.toNat_ofNat]; omega
              simp only [hhi, Bool.false_eq_true, ite_false, hcap_ne0, hwrap, ite_true]
              rw [ofNat64_add (by omega)]
              ir_branch hbeq6
              · exfalso; simp only [beq_iff_eq] at hbeq6
                have := congrArg BitVec.toNat hbeq6; simp only [BitVec.toNat_ofNat] at this; omega
              · ir_enter
                have hcsel7 : (if ConditionHolds CondCode.CC (AtomSep.subPState (BitVec.ofNat 64 ch.links.length) (BitVec.ofNat 64 (cap - head))) = true
                    then BitVec.ofNat 64 ch.links.length else BitVec.ofNat 64 (cap - head)) = BitVec.ofNat 64 ch.links.length := by
                  rw [condHolds_cc_sub64]; split
                  · rfl
                  · rename_i h; simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at h; congr 1; omega
                rw [hcsel7, lsl7_sub_lsl4 hlen_lt63, hmul_hd, hmagic7,
                  intoPb_umulh_div7 (by omega) hlen_lt63,
                  show BitVec.ofNat 64 (ch.links.length - 1) + 1#64 = BitVec.ofNat 64 ch.links.length by
                    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ofNat64_add (by omega)]; congr 1; omega,
                  show BitVec.ofNat 64 (head * 112) + bufPtr = bufPtr + BitVec.ofNat 64 (head * 112) from BitVec.add_comm _ _]
                refine IRReaches.conseq (by sep_perm)
                  (intoPb_loop_ok m callees ab tailPost 8 9 (Or.inl ⟨rfl, rfl⟩)
                    ch.links (bufPtr + BitVec.ofNat 64 (head * 112)) newBufPtr _ _
                    hne_nil hlen_lt63 (add_ofNat_bound (n1 := head * 112) (by omega)) hnew_bnd rfl ?_)
                ir_enter; ir_branch hwrap0
                · ir_enter; ir_branch heq16
                  · ir_enter
                    have hmerge_buf : (ptsToUninit bufPtr (head * 112) ∗
                        ptsToUninit (bufPtr + BitVec.ofNat 64 (head * 112)) (ch.links.length * 112) ∗
                        ptsToUninit (bufPtr + BitVec.ofNat 64 ((head + ch.links.length) * 112))
                          ((cap - (head + ch.links.length)) * 112)) = ptsToUninit bufPtr (cap * 112) := by
                      rw [← AtomSep.sepConj_assoc, ← ptsToUninit_add (by omega),
                        show head * 112 + ch.links.length * 112 = (head + ch.links.length) * 112 by omega,
                        ← ptsToUninit_add (by omega),
                        show (head + ch.links.length) * 112 + (cap - (head + ch.links.length)) * 112 = cap * 112 by omega]
                    rw [BitVec.sub_self]
                    refine IRReaches.conseq ?_ (intoPb_b20_ok (ctx := ctx) m selfPtr sretPtr bufPtr newBufPtr ch padSelf cap head
                      physAvail slotsAvail allocStackNeed freeStackNeed ab hsret_bnd hpadSelf hcap_lt63 hlen_lt63
                      hbuf_ne hnew_ne hnew_al8 hnew_bnd)
                    simp only [optAllocPhysCost, optAllocSlotsCost, Nat.mul_comm 112, hreq_ne0', hlen_ne0, hcap_ne0, ite_false]
                    rw [← hmerge_buf]; sep_perm
                  · exfalso; simp at heq16
                · exfalso; simp at hwrap0
            · -- Wrapped case: Loop 1 (take firstLen) + Loop 2 (drop firstLen)
              let firstLen := cap - head; let wrapLen := ch.links.length - firstLen
              have hfirst_pos : 1 ≤ firstLen := by omega
              have hwrap_pos : 1 ≤ wrapLen := by omega
              have hhi : ConditionHolds CondCode.HI (AtomSep.subPState (BitVec.ofNat 64 ch.links.length) (BitVec.ofNat 64 (cap - head))) = true := by
                rw [condHolds_hi_sub64, decide_eq_true_iff]; simp only [BitVec.toNat_ofNat]; omega
              simp only [hhi, ite_true, hcap_ne0, hwrap, ite_false]
              rw [ofNat64_sub (by omega) (by omega), lsl7_sub_lsl4 (by omega)]
              ir_branch hbeq6
              · exfalso; simp only [beq_iff_eq] at hbeq6
                have := congrArg BitVec.toNat hbeq6; simp only [BitVec.toNat_ofNat] at this; omega
              · ir_enter
                have hcsel7 : (if ConditionHolds CondCode.CC (AtomSep.subPState (BitVec.ofNat 64 ch.links.length) (BitVec.ofNat 64 (cap - head))) = true
                    then BitVec.ofNat 64 ch.links.length else BitVec.ofNat 64 (cap - head)) = BitVec.ofNat 64 firstLen := by
                  rw [condHolds_cc_sub64, show decide ((BitVec.ofNat 64 ch.links.length).toNat < (BitVec.ofNat 64 (cap - head)).toNat) = false by
                    simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega]; rfl
                rw [hcsel7, lsl7_sub_lsl4 (by dsimp only [firstLen]; omega), hmul_hd, hmagic7,
                  intoPb_umulh_div7 hfirst_pos (by dsimp only [firstLen]; omega),
                  show BitVec.ofNat 64 (firstLen - 1) + 1#64 = BitVec.ofNat 64 firstLen by
                    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ofNat64_add (by omega)]; congr 1; omega,
                  show BitVec.ofNat 64 (head * 112) + bufPtr = bufPtr + BitVec.ofNat 64 (head * 112) from BitVec.add_comm _ _]
                have htake_len : (List.take firstLen ch.links).length = firstLen := by simp [firstLen]; omega
                have hdrop_len : (List.drop firstLen ch.links).length = wrapLen := by simp [wrapLen, firstLen]
                have htake_ne : List.take firstLen ch.links ≠ [] := fun h => by have := congrArg List.length h; simp [htake_len] at this; omega
                have hdrop_ne : List.drop firstLen ch.links ≠ [] := fun h => by have := congrArg List.length h; simp [hdrop_len] at this; omega
                rw [show ch.links.length * 112 = firstLen * 112 + wrapLen * 112 by dsimp only [firstLen, wrapLen]; omega,
                  ptsToUninit_add (addr := newBufPtr) (m := firstLen * 112) (n := wrapLen * 112) (by omega)]
                have hL1 := fun R => intoPb_loop_ok m callees ab tailPost 8 9 (Or.inl ⟨rfl, rfl⟩)
                  (List.take firstLen ch.links) (bufPtr + BitVec.ofNat 64 (head * 112)) newBufPtr
                  [.i64 (BitVec.ofNat 64 ((ch.links.length - (cap - head)) * 112)),
                   .i64 (BitVec.ofNat 64 firstLen), .i64 (BitVec.ofNat 64 ch.links.length),
                   .i64 bufPtr, .i64 0x2492492492492493#64, .i64 newBufPtr,
                   .i64 (BitVec.ofNat 64 head), .i64 (BitVec.ofNat 64 cap),
                   .i64 selfPtr, .i64 sretPtr, .i64 (BitVec.ofNat 64 ch.links.length), .i64 ch.sendEpoch]
                  R htake_ne (by rw [htake_len]; omega)
                  (add_ofNat_bound (n1 := head * 112) (by rw [htake_len]; dsimp only [firstLen]; omega))
                  (by rw [htake_len]; omega) rfl
                simp only [htake_len] at hL1
                refine IRReaches.conseq (by sep_perm) (hL1 _ ?_)
                ir_enter; ir_branch hwrap0
                · exfalso; have := (ofNat64_eq_zero_iff (by omega)).mp hwrap0; omega
                · ir_enter
                  have hdst2 : newBufPtr + BitVec.ofNat 64 firstLen * BitVec.zeroExtend 64 0x70#32 =
                      newBufPtr + BitVec.ofNat 64 (firstLen * 112) := by
                    congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat]
                  rw [intoPb_umulh_div7 hwrap_pos (by dsimp only [wrapLen]; omega), hdst2,
                    show BitVec.ofNat 64 firstLen + BitVec.ofNat 64 (wrapLen - 1) + 1#64 = BitVec.ofNat 64 ch.links.length by
                      rw [ofNat64_add (by omega), show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ofNat64_add (by omega)]
                      congr 1; dsimp only [firstLen, wrapLen]; omega]
                  have hL2 := fun R => intoPb_loop_ok m callees ab tailPost 11 12 (Or.inr ⟨rfl, rfl⟩)
                    (List.drop firstLen ch.links) bufPtr (newBufPtr + BitVec.ofNat 64 (firstLen * 112))
                    [.i64 (BitVec.ofNat 64 (wrapLen - 1)), .i64 (BitVec.ofNat 64 firstLen),
                     .i64 (BitVec.ofNat 64 ch.links.length), .i64 (BitVec.ofNat 64 head),
                     .i64 (BitVec.ofNat 64 ch.links.length), .i64 newBufPtr,
                     .i64 (BitVec.ofNat 64 cap), .i64 bufPtr, .i64 selfPtr, .i64 sretPtr,
                     .i64 (BitVec.ofNat 64 ch.links.length), .i64 ch.sendEpoch]
                    R hdrop_ne (by rw [hdrop_len]; omega)
                    (by rw [hdrop_len]; dsimp only [firstLen, wrapLen]; omega)
                    (add_ofNat_bound (n1 := firstLen * 112) (by rw [hdrop_len]; dsimp only [firstLen, wrapLen]; omega)) rfl
                  simp only [hdrop_len] at hL2
                  refine IRReaches.conseq (by sep_perm) (hL2 _ ?_)
                  ir_enter; ir_branch hne12
                  · exfalso
                    have hsum12 : BitVec.ofNat 64 (wrapLen - 1) + BitVec.ofNat 64 firstLen + 1#64 = BitVec.ofNat 64 ch.links.length := by
                      rw [ofNat64_add (by omega), show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ofNat64_add (by omega)]
                      congr 1; dsimp only [firstLen, wrapLen]; omega
                    simp [hsum12] at hne12
                  · ir_enter
                    have hsum12 : BitVec.ofNat 64 (wrapLen - 1) + BitVec.ofNat 64 firstLen + 1#64 = BitVec.ofNat 64 ch.links.length := by
                      rw [ofNat64_add (by omega), show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ofNat64_add (by omega)]
                      congr 1; dsimp only [firstLen, wrapLen]; omega
                    have hmerge_pb : (ChainEpochPBSliceOwn m.Block newBufPtr .full ((List.take firstLen ch.links).map intoPbMapFn) ∗
                        ChainEpochPBSliceOwn m.Block (newBufPtr + BitVec.ofNat 64 (firstLen * 112)) .full
                          ((List.drop firstLen ch.links).map intoPbMapFn)) =
                        ChainEpochPBSliceOwn m.Block newBufPtr .full (ch.links.map intoPbMapFn) := by
                      have := chainEpochPBSliceOwn_append m.Block .full
                        ((List.take firstLen ch.links).map intoPbMapFn)
                        ((List.drop firstLen ch.links).map intoPbMapFn) newBufPtr
                      rw [List.length_map, htake_len, ← List.map_append, List.take_append_drop] at this
                      exact this.symm
                    have hmerge_buf : (ptsToUninit bufPtr (wrapLen * 112) ∗
                        ptsToUninit (bufPtr + BitVec.ofNat 64 (wrapLen * 112)) ((head - wrapLen) * 112) ∗
                        ptsToUninit (bufPtr + BitVec.ofNat 64 (head * 112)) (firstLen * 112)) =
                        ptsToUninit bufPtr (cap * 112) := by
                      rw [← AtomSep.sepConj_assoc, ← ptsToUninit_add (by omega),
                        show wrapLen * 112 + (head - wrapLen) * 112 = head * 112 by dsimp only [firstLen, wrapLen]; omega,
                        ← ptsToUninit_add (by omega), show head * 112 + firstLen * 112 = cap * 112 by dsimp only [firstLen]; omega]
                    rw [hsum12, BitVec.sub_self]
                    refine IRReaches.conseq ?_ (intoPb_b20_ok (ctx := ctx) m selfPtr sretPtr bufPtr newBufPtr ch padSelf cap head
                      physAvail slotsAvail allocStackNeed freeStackNeed ab hsret_bnd hpadSelf hcap_lt63 hlen_lt63
                      hbuf_ne hnew_ne hnew_al8 hnew_bnd)
                    simp only [optAllocPhysCost, optAllocSlotsCost, Nat.mul_comm 112, hreq_ne0', hlen_ne0, hcap_ne0, ite_false]
                    rw [← hmerge_pb, ← hmerge_buf, show firstLen * 112 + wrapLen * 112 = ch.links.length * 112 by
                      dsimp only [firstLen, wrapLen]; omega]; sep_perm
    · exfalso
      have hc : (((18724#64 &&& 18446744069414649855#64 ||| 613548032#64) &&& 18446462603027808255#64 |||
          160842230267904#64) &&& 281474976710655#64 ||| 82190693199511552#64 : BitVec 64) = 0x0124924924924924#64 := by decide
      rw [hc] at hlen_ok
      simp only [Bool.not_eq_false', Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
        AtomSep.subPState_c, decide_eq_true_eq] at hlen_ok
      exact hlen_ok.2 (BitVec.le_antisymm (of_decide_eq_true (intoPb_len_le_max hmax)) hlen_ok.1)
  · cases sretArg <;> try exact IRReaches.conseq (by dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret, VDec.Lift.packArgsAux, Option.elim]; sep_perm) (IRReaches.pure_left False.elim)
    cases selfArg <;> exact IRReaches.conseq (by dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret, VDec.Lift.packArgsAux, Option.elim]; sep_perm) (IRReaches.pure_left False.elim)

end LibsignalBinary.Proofs.Spqr.ChainIntoPb
