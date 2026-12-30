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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.ChainIntoPbLoop -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop
import LibsignalBinary.Proofs.Spqr.ChainIntoPbPure
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5ChainIntoPbDecomp
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `Chain::into_pb` (`LibsignalBinary.Proofs.Spqr.ChainIntoPb`)

Proves the `0-sorry` `AbiCallOk` contract `chain_into_pb_sym_ok` for `spqrChainIntoPbSym`
(`Chain::into_pb(self @ x0, sret @ x8)`) via `ProofLib.Arm64.V5`
(`GeneratedLean.VDec.SpqrV5ChainIntoPbDecomp`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainIntoPb

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk MachineRegs SepProp SepPersistent Entails emp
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
open GeneratedLean.VDec.SpqrV5ChainIntoPbDecomp (
  spqrChainIntoPb_cc spqrChainIntoPb_ccTable spqrChainIntoPb_hints spqrChainIntoPb_l1
)
open ProofLib.V4 (AllocaId BlockId CallConv CallConvId CallConvTable SymId V4Fn Val wpBlockTerm)
open ProofLib.Arm64.V4 (
  Arm64AtomCalleeDesc Arm64AtomHints Arm64EnvCtx Arm64Loc AtomLiveVeneersLoaded
  FrameChunksAbLayout Arm64AbiLowerSoundTermNoTpidrWith
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers arm64V4Arch
  atomLiveVeneersLoaded_of_relocs checkArm64Atom checkArm64AtomNoTpidrFast
  checkArm64Atom_of_noTpidrFast fnUsesTlsBase isLiveAtomOffset
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidBlockCtx MidFn MidProg progArch wpProgCall)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked aapcs64GprVals abiCallOk_of_wpProgCall_sret_first
  arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr
  arm64ExtSound_withCallFam_abiCallOk_gpr arm64ProgLinked_empty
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

/-! ## 1. ProofLib V5 Live-Block Bridge & External Call Environment -/

private def spqrChainIntoPbLiveHints : Arm64AtomHints :=
  { spqrChainIntoPb_hints with
    blocks := spqrChainIntoPb_hints.blocks.mapIdx fun i b =>
      if i == 2 then { b with dead := true } else b }

private def spqrChainIntoPbLiveL1 : V4Fn :=
  { spqrChainIntoPb_l1 with
    blocks := spqrChainIntoPb_l1.blocks.mapIdx fun i b =>
      if i == 2 then { b with ops := [], term := .unreachable } else b }

private theorem spqrChainIntoPbLive_atom_noTpidr_fast_ok :
    checkArm64AtomNoTpidrFast chainIntoPbAtom spqrChainIntoPb_ccTable spqrChainIntoPbLiveHints spqrChainIntoPbLiveL1 = true := by
  decide +kernel

private theorem spqrChainIntoPbLive_atom_ok :
    checkArm64Atom chainIntoPbAtom spqrChainIntoPb_ccTable spqrChainIntoPbLiveHints spqrChainIntoPbLiveL1 = true :=
  checkArm64Atom_of_noTpidrFast chainIntoPbAtom spqrChainIntoPb_ccTable spqrChainIntoPbLiveHints spqrChainIntoPbLiveL1
    spqrChainIntoPbLive_atom_noTpidr_fast_ok

private theorem spqrChainIntoPbLive_no_tls :
    fnUsesTlsBase spqrChainIntoPbLiveL1 = false := by
  decide +kernel

private theorem spqrChainIntoPbLive_veneers {pl : LinkPlacement} (hpl : SpqrChainPlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded chainIntoPbAtom spqrChainIntoPbLiveHints pl := by
  have hOff : ∀ r ∈ chainIntoPbAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      (spqrChainIntoPbLiveHints.blocks.any fun b =>
        !b.dead && decide (b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4)) = true →
      r.offset = 0x78 ∨ r.offset = 0x88 ∨ r.offset = 0x348 ∨ r.offset = 0x354 ∨ r.offset = 0x370 := by
    decide +kernel
  refine atomLiveVeneersLoaded_of_relocs fun r hr hkind ⟨b, hb, hnd, hlo, hhi⟩ => ?_
  have hany : (spqrChainIntoPbLiveHints.blocks.any fun b =>
      !b.dead && decide (b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hlo, hhi]⟩
  rcases hOff r hr hkind hany with h | h | h | h | h <;> rw [h]
  · exact hpl.ven_into_pb_shim
  · exact hpl.ven_into_pb_alloc
  · exact hpl.ven_into_pb_drop1
  · exact hpl.ven_into_pb_drop2
  · exact hpl.ven_into_pb_dealloc

private def chainIntoPbSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 1 => pl.symAddr rustNoAllocShimSym
  | 2 => pl.symAddr rustAllocSym
  | 3 => pl.atomAddr dropSliceChainEpochAtom.id
  | 4 => pl.symAddr rustDeallocSym
  | 5 => pl.atomAddr chainIntoPbAtom.id
  | _ => 0#64

private def chainIntoPbStackOf (allocStackNeed freeStackNeed : Nat) : SymId → Nat
  | 0 => 0
  | 1 => 0
  | 2 => allocStackNeed
  | 3 => 64 + freeStackNeed
  | 4 => freeStackNeed
  | 5 => 352 + allocStackNeed + freeStackNeed
  | _ => 0

private def chainIntoPbExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ch : Chain)
    (physAvail slotsAvail allocStackNeed : Nat) : Arm64EnvCtx :=
  let paAfter := physAvail - optAllocPhysCost (112 * ch.links.length)
  let saAfter := slotsAvail - optAllocSlotsCost (112 * ch.links.length)
  let env0 := Arm64EnvCtx.empty (chainIntoPbSymAddr pl) spqrChainIntoPb_ccTable
  let env1 := env0.withCall 1 2 (mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp))
  let env2 := env1.withCall 2 3 (mkV4GprSpec 3 2 1
      (fun xs => match xs with
        | [x0, x1] => (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed).pre
            { (default : MachineRegs) with x0 := x0, x1 := x1 }
        | _ => ⌜False⌝)
      (fun xs rs => match xs, rs with
        | [x0, x1], [r0] => (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed).post
            { (default : MachineRegs) with x0 := x0, x1 := x1 }
            { (default : MachineRegs) with x0 := r0 }
        | _, _ => ⌜False⌝))
  let env3 := env2.withCallFam 3 4 (fun basePtr : BitVec 64 => mkV4GprSpec 4 2 0
      (fun xs => match xs with
        | [x0, x1] => ⌜x0 = basePtr ∧ x1 = 0#64⌝ ∗ m.Heap paAfter saAfter
        | _ => ⌜False⌝)
      (fun _ _ => m.Heap paAfter saAfter))
  env3.withCallFam 4 5 (fun p : BitVec 64 × Nat => mkV4GprSpec 5 3 0
      (fun xs => match xs with
        | [x0, _, _] => ⌜x0 = p.1 ∧ p.1 ≠ 0#64⌝ ∗ ptsToUninit p.1 p.2 ∗ m.Block p.1 p.2 ∗ m.Heap paAfter saAfter
        | _ => ⌜False⌝)
      (fun _ _ => m.Heap paAfter saAfter))

private def chainIntoPbProg : MidProg :=
  MidProg.add MidProg.empty 5 {
    cc := 0
    fn := spqrChainIntoPbLiveL1
    abPred := FrameChunksAbLayout spqrChainIntoPbLiveHints.frameSize spqrChainIntoPbLiveHints.chunks
  }

private theorem chainIntoPbExt_call_shim {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ch : Chain) (physAvail slotsAvail allocStackNeed : Nat) :
    (chainIntoPbExt m ch physAvail slotsAvail allocStackNeed).calls 1 2
      (mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)))

private theorem chainIntoPbExt_call_alloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ch : Chain) (physAvail slotsAvail allocStackNeed : Nat) :
    (chainIntoPbExt m ch physAvail slotsAvail allocStackNeed).calls 2 3
      (mkV4GprSpec 3 2 1
        (fun xs => match xs with
          | [x0, x1] => (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed).pre
              { (default : MachineRegs) with x0 := x0, x1 := x1 }
          | _ => ⌜False⌝)
        (fun xs rs => match xs, rs with
          | [x0, x1], [r0] => (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed).post
              { (default : MachineRegs) with x0 := x0, x1 := x1 }
              { (default : MachineRegs) with x0 := r0 }
          | _, _ => ⌜False⌝)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _))

private theorem chainIntoPbExt_call_drop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ch : Chain) (physAvail slotsAvail allocStackNeed : Nat)
    (basePtr : BitVec 64) :
    let paAfter := physAvail - optAllocPhysCost (112 * ch.links.length)
    let saAfter := slotsAvail - optAllocSlotsCost (112 * ch.links.length)
    (chainIntoPbExt m ch physAvail slotsAvail allocStackNeed).calls 3 4
      (mkV4GprSpec 4 2 0
        (fun xs => match xs with
          | [x0, x1] => ⌜x0 = basePtr ∧ x1 = 0#64⌝ ∗ m.Heap paAfter saAfter
          | _ => ⌜False⌝)
        (fun _ _ => m.Heap paAfter saAfter)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ basePtr)

private theorem chainIntoPbExt_call_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ch : Chain) (physAvail slotsAvail allocStackNeed : Nat)
    (ptr : BitVec 64) (req : Nat) :
    let paAfter := physAvail - optAllocPhysCost (112 * ch.links.length)
    let saAfter := slotsAvail - optAllocSlotsCost (112 * ch.links.length)
    (chainIntoPbExt m ch physAvail slotsAvail allocStackNeed).calls 4 5
      (mkV4GprSpec 5 3 0
        (fun xs => match xs with
          | [x0, _, _] => ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap paAfter saAfter
          | _ => ⌜False⌝)
        (fun _ _ => m.Heap paAfter saAfter)) :=
  Arm64EnvCtx.withCallFam_self _ _ _ _ (ptr, req)

private theorem chainIntoPbExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ch : Chain)
    (physAvail slotsAvail allocStackNeed freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl) (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed)) :
    Arm64ExtSound onExit ctx (chainIntoPbExt m ch physAvail slotsAvail allocStackNeed)
      (chainIntoPbStackOf allocStackNeed freeStackNeed) .sysv := by
  dsimp only [chainIntoPbExt]
  refine arm64ExtSound_withCallFam_abiCallOk_gpr
    (arm64ExtSound_withCallFam_abiCallOk_gpr
      (arm64ExtSound_withCall_abiCallOk_gpr
        (arm64ExtSound_withCall_abiCallOk_gpr
          (arm64ExtSound_empty (chainIntoPbSymAddr pl) spqrChainIntoPb_ccTable
            (chainIntoPbStackOf allocStackNeed freeStackNeed))
          rfl (by simp only [rustNoAllocShimSpec, chainIntoPbStackOf]; omega)
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim)
        rfl (by simp only [rdlAllocSpec, chainIntoPbStackOf]; omega)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (halloc physAvail slotsAvail))
      rfl (fun _ => by simp only [dropSliceChainEpochSpec, chainIntoPbStackOf]; omega)
      (fun basePtr rb => by
        simp only [aapcs64GprVals, dropSliceChainEpochSpec, ChainEpochSliceOwn, List.length_nil,
          Nat.zero_mul, Nat.add_zero, AtomSep.emp_sepConj]
        ipm enter as [pure hP, hH]
        ipm goal split
        · exact ⟨hP.1, hP.2, by decide, by omega⟩
        · ipm goal exact hH)
      (fun basePtr _ _ => by
        dsimp only [dropSliceChainEpochSpec]
        simp only [List.length_nil, Nat.zero_mul, ptsToUninit_zero, AtomSep.emp_sepConj]
        exact Entails.rfl)
      (fun basePtr => drop_slice_chain_epoch_atom_ok m basePtr []
        (physAvail - optAllocPhysCost (112 * ch.links.length))
        (slotsAvail - optAllocSlotsCost (112 * ch.links.length)) freeStackNeed hpl hctx hdealloc))
    rfl (fun _ => by simp only [freeBlockNoRefundSpec, chainIntoPbStackOf]; omega)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => dealloc_no_refund_ok m p.1 p.2
      (physAvail - optAllocPhysCost (112 * ch.links.length))
      (slotsAvail - optAllocSlotsCost (112 * ch.links.length)) freeStackNeed hdealloc)

private theorem chainIntoPbProg_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [hPers : SepPersistent ctx] (m : MallocngIface onExit pl) (ch : Chain)
    (physAvail slotsAvail allocStackNeed freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl) (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed)) :
    Arm64ProgLinked onExit ctx chainIntoPbProg
      (chainIntoPbExt m ch physAvail slotsAvail allocStackNeed)
      (chainIntoPbStackOf allocStackNeed freeStackNeed) .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded chainIntoPbAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hven : ctx ⊢ AtomLiveVeneersLoaded chainIntoPbAtom spqrChainIntoPbLiveHints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (spqrChainIntoPbLive_veneers hpl)
  refine (arm64ProgLinked_empty
    (chainIntoPbExt_sound m ch physAvail slotsAvail allocStackNeed freeStackNeed hpl hctx hshim halloc hdealloc)).add
    (cc := spqrChainIntoPb_cc) rfl fun envCtx hSym hInd hCc hEnvCalls => ?_
  have hLowerL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
    onExit chainIntoPbAtom pl ctx spqrChainIntoPb_ccTable spqrChainIntoPb_cc
    spqrChainIntoPbLiveHints spqrChainIntoPbLiveL1 envCtx
    (64 + allocStackNeed + freeStackNeed)
    (fun d => chainIntoPbStackOf allocStackNeed freeStackNeed d.sym)
    rfl (fun _ h => h) spqrChainIntoPbLive_no_tls hcode hven spqrChainIntoPbLive_atom_ok
    (fun d hd => by
      dsimp only [spqrChainIntoPbLiveHints, spqrChainIntoPb_hints] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [chainIntoPbStackOf]; omega))
    (fun desc calleeCc sig spec hmem hLk hSig hCall => by
      have hTarget : desc.flavor = .sysv ∧ pl.isUndefWeakTarget desc.target = false ∧
          pl.resolveTarget desc.target desc.addend = chainIntoPbSymAddr pl desc.sym := by
        dsimp only [spqrChainIntoPbLiveHints, spqrChainIntoPb_hints] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl
        · exact ⟨rfl, rfl, by simp [chainIntoPbSymAddr]⟩
        · exact ⟨rfl, rfl, by simp [chainIntoPbSymAddr, rustNoAllocShimSym]⟩
        · exact ⟨rfl, rfl, by simp [chainIntoPbSymAddr, rustAllocSym]⟩
        · exact ⟨rfl, rfl, by
            simp only [LinkPlacement.resolveTarget_atom_zero, chainIntoPbSymAddr, dropSliceChainEpochAtom]; rfl⟩
        · exact ⟨rfl, rfl, by simp [chainIntoPbSymAddr, rustDeallocSym]⟩
      rcases hTarget with ⟨hFlav, hWeak, hRes⟩
      rw [hRes]
      refine ⟨hWeak, ?_⟩
      rw [hFlav] at hSig
      exact hEnvCalls desc.sym desc.ccId calleeCc sig spec hLk hSig hCall)
  have hst : spqrChainIntoPbLiveHints.frameSize + (64 + allocStackNeed + freeStackNeed) =
      chainIntoPbStackOf allocStackNeed freeStackNeed 5 := by
    simp only [spqrChainIntoPbLiveHints, spqrChainIntoPb_hints, chainIntoPbStackOf]; omega
  rw [hst] at hLowerL1
  exact hLowerL1

/-! ## 2. Shared Epilogue (`B20 -> B21 -> B22 -> ret`) -/

private theorem materialize_uninit_wpOps_load {P_ : MidProg} {ext : Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w : ProofLib.V4.MemW} {addrVar : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp}
    (uAddr : BitVec 64) (uLen : Nat) (R : SepProp)
    (h : ∀ bs : List (BitVec 8), bs.length = uLen →
      (ptsTo uAddr .full bs ∗ R) ⊢
        ProofLib.V4.wpOps (progArch arm64V4Arch .erased P_ ext cfg onExit) .erased ext cfg ab onExit
          (.load w addrVar :: rest) env k) :
    (ptsToUninit uAddr uLen ∗ R) ⊢
      ProofLib.V4.wpOps (progArch arm64V4Arch .erased P_ ext cfg onExit) .erased ext cfg ab onExit
        (.load w addrVar :: rest) env k := by
  have _ : AtomSep.IPM.ElimUninit
      (ProofLib.V4.wpOps (progArch arm64V4Arch .erased P_ ext cfg onExit) .erased ext cfg ab onExit
        (.load w addrVar :: rest) env k) :=
    ProofLib.Arm64.V5.instElimUninitArm64ProgWpOpsLoad P_ ext cfg ab onExit w addrVar rest env k
  ipm enter as [hU, hR]
  ipm update ⟨bs, [pure hbs, hPts]⟩ from hyp hU
  ipm exit
  exact Entails.trans (by sep_cancel) (h bs hbs)

private theorem bupd_elim_wpOps_load {P_ : MidProg} {ext : Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w : ProofLib.V4.MemW} {addrVar : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp}
    {P : SepProp}
    (h : P ⊢
      ProofLib.V4.wpOps (progArch arm64V4Arch .erased P_ ext cfg onExit) .erased ext cfg ab onExit
        (.load w addrVar :: rest) env k) :
    (|==> P) ⊢
      ProofLib.V4.wpOps (progArch arm64V4Arch .erased P_ ext cfg onExit) .erased ext cfg ab onExit
        (.load w addrVar :: rest) env k := by
  have _ : AtomSep.IPM.ElimBupd
      (ProofLib.V4.wpOps (progArch arm64V4Arch .erased P_ ext cfg onExit) .erased ext cfg ab onExit
        (.load w addrVar :: rest) env k) :=
    ProofLib.Arm64.V5.instElimBupdArm64ProgWpOpsLoad P_ ext cfg ab onExit w addrVar rest env k
  ipm enter as [hP]
  ipm update hP from hyp hP
  ipm exit
  exact Entails.trans (by sep_cancel) h

private theorem intoPb_b20_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (selfPtr sretPtr bufPtr newBufPtr : BitVec 64) (ch : Chain) (padSelf : List (BitVec 8))
    (cap head physAvail slotsAvail allocStackNeed : Nat)
    (ab : AllocaId → BitVec 64)
    (hsret_bnd : sretPtr.toNat + 0x50 ≤ 2 ^ 64) (hpadSelf : padSelf.length = 4)
    (hcap_lt63 : cap * 112 < 2 ^ 63) (hlen_lt63 : ch.links.length * 112 < 2 ^ 63)
    (hbuf_ne : bufPtr ≠ 0#64) (hnew_ne : newBufPtr ≠ 0#64) (hnew_al : newBufPtr.toNat % 8 = 0)
    (hnew_bnd : newBufPtr.toNat + ch.links.length * 112 ≤ 2 ^ 64) :
    let ext := chainIntoPbExt m ch physAvail slotsAvail allocStackNeed
    let paAfter := physAvail - optAllocPhysCost (112 * ch.links.length)
    let saAfter := slotsAvail - optAllocSlotsCost (112 * ch.links.length)
    let post : List Val → SepProp := fun rets =>
      |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep spqrChainIntoPbLiveL1.allocas ab ∗
        ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
          ptsToUninit selfPtr 88 ∗
          ChainPBOwn m.Block sretPtr .full ch.intoPb ∗
          m.Heap paAfter saAfter)
    (|==> (⌜(ab 0).toNat + 192 ≤ 2 ^ 64⌝ ∗
      ptsToUninit (ab 0) 4 ∗
      ptsToU32 (ab 0 + 4#64) .full ch.dir.toI32 ∗
      ptsToU64 (ab 0 + 8#64) .full ch.currentEpoch ∗
      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToUninit (ab 0 + 28#64) 148 ∗ ptsToUninit (ab 0 + 176#64) 16 ∗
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
      m.Heap paAfter saAfter)) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased chainIntoPbProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } spqrChainIntoPbLiveL1 ab post post (fun o _ => onExit o) 20
        [.int .w64 0#64, .int .w64 0#64, .int .w64 selfPtr, .int .w64 sretPtr,
         .int .w64 ch.sendEpoch, .int .w64 bufPtr, .int .w64 newBufPtr,
         .int .w64 (BitVec.ofNat 64 ch.links.length), .int .w64 0#64,
         .int .w64 (BitVec.ofNat 64 ch.links.length)] := by
  intro ext paAfter saAfter post
  have hB22 :
      (⌜(ab 0).toNat + 192 ≤ 2 ^ 64⌝ ∗
        ptsToUninit (ab 0) 4 ∗
        ptsToU32 (ab 0 + 4#64) .full ch.dir.toI32 ∗
        ptsToU64 (ab 0 + 8#64) .full ch.currentEpoch ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToUninit (ab 0 + 28#64) 148 ∗ ptsToUninit (ab 0 + 176#64) 16 ∗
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
        m.Heap paAfter saAfter) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased chainIntoPbProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } spqrChainIntoPbLiveL1 ab post post (fun o _ => onExit o) 22
        [.int .w64 ch.currentEpoch, .int .w64 selfPtr, .int .w64 sretPtr,
         .int .w64 ch.sendEpoch, .int .w64 (BitVec.zeroExtend 64 ch.dir.toI32),
         .int .w64 newBufPtr, .int .w64 (BitVec.ofNat 64 ch.links.length),
         .int .w64 (BitVec.ofNat 64 ch.links.length)] := by
    ipm enter as [hAbBnd, hA0, hA4, hA8, hA16, hA24, hA28, hA176,
      hS0, hS8, hS10, hS18, hNr, hS38, hS40, hS48, hS4c, hS50, hS54, hSret, hPb, hNewBlk, hHeap]
    ipm ctx unfold [SpqrByteVecOwn]
    ipm have ⟨capNR, ⟨ptrNR, [pure hNrP, hNrCap, hNrPtr, hNrLen, hNrBuf]⟩⟩ from hyp hNr
    rcases hNrP with ⟨hnr_hdr_bnd, hnr_le_cap, hcapNR_lt63, hptrNR_ne, hptrNR_bnd⟩
    simp only [ite_true] at *
    ipm exit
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
    sep_rw [hnr16, hpar8]
    prog_alloca_split sretPtr into [8, 8, 8, 16, 8, 8, 8, 4, 8, 4]
    prog_enter
    prog_steps_block
    have hnr_sret : ptsTo (sretPtr + 0x18#64) .full (leBytes128 nrW128) =
        (ptsToU64 (sretPtr + 0x18#64) .full (BitVec.ofNat 64 capNR) ∗ ptsToU64 (sretPtr + 0x20#64) .full ptrNR) := by
      rw [hnr16_bytes, ptsTo_append (by simp),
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
    dsimp only [post, ProofLib.Arm64.V4.Bridges.matchGprList]
    have hpar_trunc : BitVec.truncate 64 (BitVec.zeroExtend 128 parW) = parW := by bv_solve
    simp only [Val.encodeLE, Val.as64, Val.asInt, hpar_trunc]
    sep_rw [hnr_sret, hpar_sret, hnr_self,
      show ptsToU64 (selfPtr + 0x48#64) .full parW =
        ptsTo (selfPtr + 0x48#64) .full (leBytes32 ch.params.maxJump ++ leBytes32 ch.params.maxOooKeys) from by
          unfold ptsToU64; rw [hpar_bytes]]
    sep_apply (pack_sret_chainPB m.Block sretPtr newBufPtr ch capNR ptrNR
      hsret_bnd hlen_lt63 hnew_ne hnew_al hnew_bnd hnr_le_cap hcapNR_lt63 hptrNR_ne hptrNR_bnd)
    have hself_u := uninit_chain_self selfPtr (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 head)
      (BitVec.ofNat 64 ch.links.length) ch.currentEpoch ch.sendEpoch
      (leBytes128 nrW128 ++ leBytes64 (BitVec.ofNat 64 ch.nextRoot.length))
      (leBytes32 ch.params.maxJump ++ leBytes32 ch.params.maxOooKeys) padSelf ch.dir.toI32
      (by simp) (by simp) hpadSelf
    refine Entails.trans (by sep_cancel : _ ⊢
      (⌜(ab 0).toNat + 192 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4 ∗
        ptsToU32 (ab 0 + 4#64) .full ch.dir.toI32 ∗ ptsToU64 (ab 0 + 8#64) .full ch.currentEpoch ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToUninit (ab 0 + 28#64) 148 ∗ ptsToUninit (ab 0 + 176#64) 16) ∗
      ((ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
        ptsToU64 (selfPtr + 0x10#64) .full (BitVec.ofNat 64 head) ∗
        ptsToU64 (selfPtr + 0x18#64) .full (BitVec.ofNat 64 ch.links.length) ∗
        ptsTo (selfPtr + 0x20#64) .full (leBytes128 nrW128 ++ leBytes64 (BitVec.ofNat 64 ch.nextRoot.length)) ∗
        ptsToU64 (selfPtr + 0x38#64) .full ch.currentEpoch ∗ ptsToU64 (selfPtr + 0x40#64) .full ch.sendEpoch ∗
        ptsTo (selfPtr + 0x48#64) .full (leBytes32 ch.params.maxJump ++ leBytes32 ch.params.maxOooKeys) ∗
        ptsToU32 (selfPtr + 0x50#64) .full ch.dir.toI32 ∗ ptsTo (selfPtr + 0x54#64) .full padSelf) ∗
      (ChainPBOwn m.Block sretPtr .full ch.intoPb ∗ m.Heap paAfter saAfter))) ?_
    have hab_u :
        (⌜(ab 0).toNat + 192 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4 ∗
          ptsToU32 (ab 0 + 4#64) .full ch.dir.toI32 ∗ ptsToU64 (ab 0 + 8#64) .full ch.currentEpoch ∗
          ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToUninit (ab 0 + 28#64) 148 ∗ ptsToUninit (ab 0 + 176#64) 16) ⊢
        |==> ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep spqrChainIntoPbLiveL1.allocas ab := by
      have h20 := uninit_ab0_20 (ab 0 + 4#64) ch.dir.toI32 ch.currentEpoch (BitVec.ofNat 64 cap)
      rw [addr_add_nat_add (ab 0) 4 4, addr_add_nat_add (ab 0) 4 12] at h20
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜(ab 0).toNat + 192 ≤ 2 ^ 64⌝ ∗
        (ptsToU32 (ab 0 + 4#64) .full ch.dir.toI32 ∗ ptsToU64 (ab 0 + 8#64) .full ch.currentEpoch ∗
          ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 cap)) ∗
        (ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 24#64) 4 ∗
          ptsToUninit (ab 0 + 28#64) 148 ∗ ptsToUninit (ab 0 + 176#64) 16)) ?_
      refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono h20 Entails.rfl)) ?_
      refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.bupd_frame_r _ _)) ?_
      refine Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
      have hmerge : (ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 4#64) 20 ∗
          ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToUninit (ab 0 + 28#64) 148 ∗
          ptsToUninit (ab 0 + 176#64) 16) = ptsToUninit (ab 0) 192 := by
        rw [← AtomSep.sepConj_assoc, ← ptsToUninit_add (by omega),
          ← AtomSep.sepConj_assoc, ← ptsToUninit_add (by omega),
          ← AtomSep.sepConj_assoc, ← ptsToUninit_add (by omega),
          ← ptsToUninit_add (by omega)]
      have hallocas : spqrChainIntoPbLiveL1.allocas = spqrChainIntoPb_l1.allocas := rfl
      rw [hallocas]
      dsimp only [ProofLib.Core.V5.midAllocaRes, ProofLib.Core.V5.midAllocaResAux,
        AtomSep.IPM.instIpmLogicAtomSep, spqrChainIntoPb_l1]
      rw [← hmerge]; sep_perm
    refine Entails.trans (AtomSep.sepConj_mono hab_u (AtomSep.sepConj_mono hself_u Entails.rfl)) ?_
    refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.bupd_frame_r _ _)) ?_
    exact Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono (by sep_perm))
  prog_enter
  prog_pure
  prog_pure
  prog_pure
  refine bupd_elim_wpOps_load ?_
  prog_steps_block
  prog_ext_call! (chainIntoPbExt_call_drop m ch physAvail slotsAvail allocStackNeed bufPtr) => _
  prog_steps_block
  prog_ext_call! (chainIntoPbExt_call_drop m ch physAvail slotsAvail allocStackNeed bufPtr) => _
  prog_steps_block
  by_cases hcap0 : cap = 0
  · prog_branch_true by simp [hcap0]
    simp only [hcap0, ite_true] at hB22 ⊢
    exact Entails.trans (by sep_perm) hB22
  · prog_branch_false by
      simp only [beq_eq_false_iff_ne]
      intro heq
      exact hcap0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr heq))
    simp only [hcap0, ite_false]
    prog_enter
    prog_steps_block
    rw [lsl7_sub_lsl4 hcap_lt63]
    prog_ext_call! (chainIntoPbExt_call_dealloc m ch physAvail slotsAvail allocStackNeed
      bufPtr (cap * 112)) => _
    prog_term
    exact Entails.trans (by sep_perm) hB22

/-! ## 2b. Slice Conversion Loops (`B8 -> B9` and Loop 2) -/

private theorem bv_not_ule_eq_ult (a b : BitVec 64) : (!(b.ule a)) = a.ult b := by
  by_cases h : a.toNat < b.toNat
  · simp [BitVec.ule, BitVec.ult, h, show ¬ (b.toNat ≤ a.toNat) by omega]
  · simp [BitVec.ule, BitVec.ult, h, show b.toNat ≤ a.toNat by omega]

private theorem bv_ule_and_sub_ne_eq_ult (a b : BitVec 64) :
    (a.ule b && !(b - a == 0#64)) = a.ult b := by
  by_cases h : a.toNat < b.toNat
  · have hne : (b - a == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_sub, show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
      have := a.isLt; have := b.isLt; omega
    simp [BitVec.ule, BitVec.ult, h, show a.toNat ≤ b.toNat by omega, hne]
  · by_cases he : a.toNat = b.toNat
    · have ha : a = b := BitVec.eq_of_toNat_eq he
      subst ha; simp [BitVec.ult]
    · simp [BitVec.ule, BitVec.ult, h, show ¬ (a.toNat ≤ b.toNat) by omega]

private theorem bv_not_ugt_of_ule {a b : BitVec 64} (h : a.ule b = true) :
    (!(b.ule a && !(a - b == 0#64))) = true := by
  rw [bv_ule_and_sub_ne_eq_ult, Bool.not_eq_true']
  rw [BitVec.ule, decide_eq_true_iff] at h
  rw [BitVec.ult, decide_eq_false_iff_not]; omega

private theorem leBytes32_as32_decodeLE (bs : List (BitVec 8)) (hbs : bs.length = 4) :
    leBytes32 (Val.asInt .w32 (Val.decodeLE .w32 bs)) = bs := by
  dsimp only [Val.decodeLE, Val.asInt]
  simp only [↓reduceDIte]
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

private theorem leBytes32_tr32_ze64_decodeLE (bs : List (BitVec 8)) (hbs : bs.length = 4) :
    leBytes32 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (Val.asInt .w32 (Val.decodeLE .w32 bs)))) = bs := by
  dsimp only [Val.decodeLE, Val.asInt]
  simp only [↓reduceDIte]
  rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 (word32OfBytesLE bs 0)) = word32OfBytesLE bs 0 by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]]
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

private theorem ptsTo_join_4_4 (p : BitVec 64) (b1 b2 : List (BitVec 8))
    (h1 : b1.length = 4) (h2 : b2.length = 4) :
    (ptsTo p .full b1 ∗ ptsTo (p + 4#64) .full b2) ⊢ ptsTo p .full (b1 ++ b2) :=
  ptsTo_join_norm p (p + 4#64) p b1 b2 (b1 ++ b2) rfl (by rw [h1]) rfl (by omega)

private theorem bv_sub_112_ne_zero {n : Nat} (hpos : 0 < n) (hlt : (n + 1) * 112 < 2 ^ 63) :
    (!(BitVec.ofNat 64 (112 + n * 112) - 112#64 == 0#64)) = true := by
  have hsub : BitVec.ofNat 64 (112 + n * 112) - 112#64 = BitVec.ofNat 64 (n * 112) := by
    rw [show (112#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl,
      ofNat64_sub (by omega) (by omega)]; congr 1; omega
  rw [hsub, Bool.not_eq_true', beq_eq_false_iff_ne]
  intro heq
  exact (show n * 112 ≠ 0 by omega) ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr heq))

private theorem encodeLE_insertBits_u32_pair (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (b1 b2 : List (BitVec 8)) (hb1 : b1.length = 4) (hb2 : b2.length = 4) :
    Val.encodeLE .w64
      (ProofLib.V4.evalCorePureOp symAddr ab tls (.insertBits .w64 32 32)
        [ProofLib.V4.evalCorePureOp symAddr ab tls (.zext .w32 .w64) [Val.decodeLE .w32 b1],
         ProofLib.V4.evalCorePureOp symAddr ab tls (.zext .w32 .w64) [Val.decodeLE .w32 b2]]) =
    b1 ++ b2 := by
  have hbits : ∀ a b : BitVec 32,
      ((BitVec.zeroExtend 64 a &&& ~~~(((1#64 <<< 32) - 1#64) <<< 32)) |||
        ((BitVec.zeroExtend 64 b &&& ((1#64 <<< 32) - 1#64)) <<< 32)) =
      (BitVec.zeroExtend 64 a ||| BitVec.zeroExtend 64 b <<< 32) := by
    intro a b; bv_solve
  have h1 : leBytes32 (word32OfBytesLE b1 0) = b1 := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (by omega)]
  have h2 : leBytes32 (word32OfBytesLE b2 0) = b2 := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (by omega)]
  simp only [ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.bvInsertBits,
    ProofLib.V4.Val.decodeLE, ProofLib.V4.Val.encodeLE,
    ProofLib.V4.Val.asInt, ProofLib.V4.Val.as64, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, dite_true]
  change leBytes64
      ((BitVec.zeroExtend 64 (word32OfBytesLE b1 0) &&& ~~~(((1#64 <<< 32) - 1#64) <<< 32)) |||
        ((BitVec.zeroExtend 64 (word32OfBytesLE b2 0) &&& ((1#64 <<< 32) - 1#64)) <<< 32)) =
    b1 ++ b2
  rw [hbits, le64_pack_u32_pair, h1, h2]

private theorem intoPb_reslice_152 (a : BitVec 64) (srcBs : List (BitVec 8)) (hsrc_len : srcBs.length = 112) :
    (ptsTo (a + 28#64 + 124#64) .full (List.take 16 (List.drop 80 srcBs)) ∗
      ptsTo (a + 28#64 + 140#64) .full (List.take 8 (List.drop 96 srcBs))) ⊢
    (ptsTo (a + 152#64) .full (List.take 8 (List.drop 80 srcBs)) ∗
      ptsTo (a + 160#64) .full (List.take 16 (List.drop 88 srcBs))) := by
  refine Entails.trans (ptsTo_join_norm (a + 28#64 + 124#64) (a + 28#64 + 140#64) (a + 152#64)
    _ _ (List.take 24 (List.drop 80 srcBs))
    (by bv_solve) (by simp only [List.length_take, List.length_drop, hsrc_len]; bv_solve)
    (slice_join (by omega)) (by simp; omega)) ?_
  rw [← slice_join (a := 80) (m := 8) (n := 16) (by omega), ptsTo_append (by simp; omega)]
  rw [show a + 152#64 + BitVec.ofNat 64 (List.take 8 (List.drop 80 srcBs)).length = a + 160#64 by
    simp only [List.length_take, List.length_drop, hsrc_len]; bv_solve]
  exact Entails.rfl

private theorem intoPb_reslice_128 (a : BitVec 64) (srcBs : List (BitVec 8)) (hsrc_len : srcBs.length = 112) :
    (ptsTo (a + 28#64 + 100#64) .full (List.take 16 (List.drop 56 srcBs)) ∗
      ptsTo (a + 28#64 + 116#64) .full (List.take 8 (List.drop 72 srcBs)) ∗
      ptsTo (a + 152#64) .full (List.take 8 (List.drop 80 srcBs))) ⊢
    (ptsTo (a + 128#64) .full (List.take 16 (List.drop 56 srcBs)) ∗
      ptsTo (a + 144#64) .full (List.take 16 (List.drop 72 srcBs))) := by
  rw [show a + 28#64 + 100#64 = a + 128#64 by bv_solve]
  refine AtomSep.sepConj_mono Entails.rfl ?_
  exact ptsTo_join_norm (a + 28#64 + 116#64) (a + 152#64) (a + 144#64)
    _ _ (List.take 16 (List.drop 72 srcBs))
    (by bv_solve) (by simp only [List.length_take, List.length_drop, hsrc_len]; bv_solve)
    (slice_join (by omega)) (by simp; omega)

private theorem intoPb_reslice_96 (a : BitVec 64) (srcBs : List (BitVec 8)) (hsrc_len : srcBs.length = 112) :
    (ptsTo (a + 28#64 + 68#64) .full (List.take 8 (List.drop 16 srcBs)) ∗
      ptsTo (a + 28#64 + 76#64) .full (List.take 16 (List.drop 24 srcBs)) ∗
      ptsTo (a + 28#64 + 92#64) .full (List.take 8 (List.drop 40 srcBs))) ⊢
    (ptsTo (a + 96#64) .full (List.take 16 (List.drop 16 srcBs)) ∗
      ptsTo (a + 112#64) .full (List.take 16 (List.drop 32 srcBs))) := by
  refine Entails.trans (ptsTo_join3_norm (a + 28#64 + 68#64) (a + 28#64 + 76#64) (a + 28#64 + 92#64)
    (a + 96#64) _ _ _ (List.take 32 (List.drop 16 srcBs))
    (by bv_solve) (by simp only [List.length_take, List.length_drop, hsrc_len]; bv_solve)
    (by simp only [List.length_take, List.length_drop, hsrc_len]; bv_solve)
    (by rw [slice_join (by omega)]; exact slice_join (by omega)) (by simp; omega)) ?_
  rw [← slice_join (a := 16) (m := 16) (n := 16) (by omega), ptsTo_append (by simp; omega)]
  rw [show a + 96#64 + BitVec.ofNat 64 (List.take 16 (List.drop 16 srcBs)).length = a + 112#64 by
    simp only [List.length_take, List.length_drop, hsrc_len]; bv_solve]
  exact Entails.rfl

private theorem intoPb_reslice_28 (a : BitVec 64) (srcBs stk4 blk : List (BitVec 8))
    (hsrc_len : srcBs.length = 112) (hstk4 : stk4.length = 4)
    (hblk : blk = stk4 ++ List.take 48 (List.drop 56 srcBs)) :
    (ptsTo (a + 28#64) .full stk4 ∗
      ptsTo (a + 28#64 + 4#64) .full (List.take 16 (List.drop 56 srcBs)) ∗
      ptsTo (a + 28#64 + 20#64) .full (List.take 16 (List.drop 72 srcBs)) ∗
      ptsTo (a + 28#64 + 36#64) .full (List.take 16 (List.drop 88 srcBs))) ⊢
    (ptsTo (a + 28#64) .full (List.take 16 (List.drop 0 blk)) ∗
      ptsTo (a + 44#64) .full (List.take 16 (List.drop 16 blk)) ∗
      ptsTo (a + 60#64) .full (List.take 16 (List.drop 32 blk)) ∗
      ptsTo (a + 76#64) .full (List.take 4 (List.drop 48 blk))) := by
  subst hblk
  have hblk_len : (stk4 ++ List.take 48 (List.drop 56 srcBs)).length = 52 := by simp [hstk4, hsrc_len]
  refine Entails.trans (ptsTo_join4_norm (a + 28#64) (a + 28#64 + 4#64) (a + 28#64 + 20#64)
    (a + 28#64 + 36#64) (a + 28#64) _ _ _ _ (stk4 ++ List.take 48 (List.drop 56 srcBs))
    rfl (by simp [hstk4])
    (by simp [hstk4, hsrc_len, BitVec.add_assoc])
    (by simp [hstk4, hsrc_len, BitVec.add_assoc])
    (by
      rw [List.append_assoc, List.append_assoc]
      congr 1
      rw [← List.append_assoc, slice_join (by omega), slice_join (by omega)])
    (by simp [hstk4, hsrc_len])) ?_
  set blk := stk4 ++ List.take 48 (List.drop 56 srcBs)
  have hblk_split : blk = List.take 16 (List.drop 0 blk) ++ List.take 16 (List.drop 16 blk) ++
      List.take 16 (List.drop 32 blk) ++ List.take 4 (List.drop 48 blk) := by
    rw [slice_join (by omega), slice_join (by omega), slice_join (by omega), List.drop_zero,
      List.take_of_length_le (by omega)]
  conv_lhs =>
    rw [hblk_split, List.append_assoc, List.append_assoc,
      ptsTo_append (by simp [hblk_len]),
      show a + 28#64 + BitVec.ofNat 64 (List.take 16 (List.drop 0 blk)).length = a + 44#64 by
        simp only [List.length_take, List.length_drop, hblk_len]; bv_solve,
      ptsTo_append (by simp [hblk_len]),
      show a + 44#64 + BitVec.ofNat 64 (List.take 16 (List.drop 16 blk)).length = a + 60#64 by
        simp only [List.length_take, List.length_drop, hblk_len]; bv_solve,
      ptsTo_append (by simp [hblk_len]),
      show a + 60#64 + BitVec.ofNat 64 (List.take 16 (List.drop 32 blk)).length = a + 76#64 by
        simp only [List.length_take, List.length_drop, hblk_len]; bv_solve]
  sep_perm

private theorem intoPb_pack_iter (a src dst : BitVec 64)
    (bsS padS bsR padR stk4 nPadR srcBs blk : List (BitVec 8))
    (hbsS : bsS.length = 52) (hps : padS.length = 4) (hbsR : bsR.length = 52) (hpr : padR.length = 4)
    (hstk4 : stk4.length = 4) (hnPadR : nPadR.length = 4)
    (hsrcBs : srcBs = bsS ++ padS ++ bsR ++ padR)
    (hblk : blk = stk4 ++ List.take 48 (List.drop 56 srcBs)) :
    (ptsTo dst .full (List.take 16 (List.drop 0 srcBs)) ∗
      ptsTo (dst + 16#64) .full (List.take 16 (List.drop 16 srcBs)) ∗
      ptsTo (dst + 32#64) .full (List.take 16 (List.drop 32 srcBs)) ∗
      ptsTo (dst + 48#64) .full (List.take 4 (List.drop 48 srcBs)) ∗
      ptsTo (dst + 52#64) .full (List.take 16 (List.drop 0 blk)) ∗
      ptsTo (dst + 68#64) .full (List.take 16 (List.drop 16 blk)) ∗
      ptsTo (dst + 84#64) .full (List.take 16 (List.drop 32 blk)) ∗
      ptsTo (dst + 100#64) .full (List.take 4 (List.drop 48 blk) ++ List.take 4 (List.drop 104 srcBs)) ∗
      ptsTo (dst + 108#64) .full nPadR ∗
      ptsTo (a + 28#64) .full (List.take 16 (List.drop 0 blk)) ∗
      ptsTo (a + 44#64) .full (List.take 16 (List.drop 16 blk)) ∗
      ptsTo (a + 60#64) .full (List.take 16 (List.drop 32 blk)) ∗
      ptsTo (a + 76#64) .full (List.take 4 (List.drop 48 blk)) ∗
      ptsTo (a + 80#64) .full (List.take 16 (List.drop 0 srcBs)) ∗
      ptsTo (a + 96#64) .full (List.take 16 (List.drop 16 srcBs)) ∗
      ptsTo (a + 112#64) .full (List.take 16 (List.drop 32 srcBs)) ∗
      ptsTo (a + 128#64) .full (List.take 16 (List.drop 56 srcBs)) ∗
      ptsTo (a + 144#64) .full (List.take 16 (List.drop 72 srcBs)) ∗
      ptsTo (a + 160#64) .full (List.take 16 (List.drop 88 srcBs)) ∗
      ptsTo src .full srcBs) ⊢
      |==> (ptsToUninit (a + 28#64) 148 ∗ ptsToUninit src 112 ∗
        ptsTo dst .full (bsS ++ stk4 ++ bsR ++ nPadR)) := by
  subst hblk hsrcBs
  set srcBs := bsS ++ padS ++ bsR ++ padR
  set blk := stk4 ++ List.take 48 (List.drop 56 srcBs)
  have hsrc_len : srcBs.length = 112 := by simp [srcBs, hbsS, hps, hbsR, hpr]
  have hblk_len : blk.length = 52 := by simp [blk, hstk4, hsrc_len]
  have hdS : (ptsTo dst .full (List.take 16 (List.drop 0 srcBs)) ∗
      ptsTo (dst + 16#64) .full (List.take 16 (List.drop 16 srcBs)) ∗
      ptsTo (dst + 32#64) .full (List.take 16 (List.drop 32 srcBs)) ∗
      ptsTo (dst + 48#64) .full (List.take 4 (List.drop 48 srcBs))) ⊢ ptsTo dst .full bsS :=
    ptsTo_join4_norm dst (dst + 16#64) (dst + 32#64) (dst + 48#64) dst _ _ _ _ bsS
      rfl (by simp [hsrc_len]) (by simp [hsrc_len]) (by simp [hsrc_len])
      (by
        rw [slice_join (by omega), slice_join (by omega), slice_join (by omega), List.drop_zero]
        simp [srcBs, List.append_assoc, hbsS])
      (by simp [hsrc_len])
  have hdR : (ptsTo (dst + 52#64) .full (List.take 16 (List.drop 0 blk)) ∗
      ptsTo (dst + 68#64) .full (List.take 16 (List.drop 16 blk)) ∗
      ptsTo (dst + 84#64) .full (List.take 16 (List.drop 32 blk)) ∗
      ptsTo (dst + 100#64) .full (List.take 4 (List.drop 48 blk) ++ List.take 4 (List.drop 104 srcBs))) ⊢
      ptsTo (dst + 52#64) .full (stk4 ++ bsR) :=
    ptsTo_join4_norm (dst + 52#64) (dst + 68#64) (dst + 84#64) (dst + 100#64) (dst + 52#64) _ _ _ _ (stk4 ++ bsR)
      rfl (by simp [hblk_len, BitVec.add_assoc]) (by simp [hblk_len, BitVec.add_assoc])
      (by simp [hblk_len, BitVec.add_assoc])
      (by
        rw [← List.append_assoc, slice_join (by omega), slice_join (by omega), slice_join (by omega),
          List.drop_zero, List.take_of_length_le (by omega)]
        dsimp only [blk]; rw [List.append_assoc, slice_join (by omega)]
        congr 1; dsimp only [srcBs]
        rw [List.append_assoc (bsS ++ padS), List.drop_append_of_le_length (by simp [hbsS, hps]),
          List.drop_eq_nil_of_le (by simp [hbsS, hps]), List.nil_append]
        simp [hbsR])
      (by simp [hblk_len, hsrc_len])
  have hdst_all : (ptsTo dst .full bsS ∗ ptsTo (dst + 52#64) .full (stk4 ++ bsR) ∗ ptsTo (dst + 108#64) .full nPadR) ⊢
      ptsTo dst .full (bsS ++ stk4 ++ bsR ++ nPadR) :=
    ptsTo_join3_norm dst (dst + 52#64) (dst + 108#64) dst bsS (stk4 ++ bsR) nPadR (bsS ++ stk4 ++ bsR ++ nPadR)
      rfl (by simp [hbsS]) (by simp [hbsS, hstk4, hbsR])
      (by simp [List.append_assoc]) (by simp [hbsS, hstk4, hbsR, hnPadR])
  have hab_blk : (ptsTo (a + 28#64) .full (List.take 16 (List.drop 0 blk)) ∗
      ptsTo (a + 44#64) .full (List.take 16 (List.drop 16 blk)) ∗
      ptsTo (a + 60#64) .full (List.take 16 (List.drop 32 blk)) ∗
      ptsTo (a + 76#64) .full (List.take 4 (List.drop 48 blk))) ⊢ ptsTo (a + 28#64) .full blk :=
    ptsTo_join4_norm (a + 28#64) (a + 44#64) (a + 60#64) (a + 76#64) (a + 28#64) _ _ _ _ blk
      rfl (by simp [hblk_len, BitVec.add_assoc]) (by simp [hblk_len, BitVec.add_assoc])
      (by simp [hblk_len, BitVec.add_assoc])
      (by rw [slice_join (by omega), slice_join (by omega), slice_join (by omega), List.drop_zero,
        List.take_of_length_le (by omega)])
      (by simp [hblk_len])
  have hab_mid : (ptsTo (a + 80#64) .full (List.take 16 (List.drop 0 srcBs)) ∗
      ptsTo (a + 96#64) .full (List.take 16 (List.drop 16 srcBs)) ∗
      ptsTo (a + 112#64) .full (List.take 16 (List.drop 32 srcBs))) ⊢
      ptsTo (a + 80#64) .full (List.take 48 (List.drop 0 srcBs)) :=
    ptsTo_join3_norm (a + 80#64) (a + 96#64) (a + 112#64) (a + 80#64) _ _ _ _
      rfl (by simp [hsrc_len, BitVec.add_assoc]) (by simp [hsrc_len, BitVec.add_assoc])
      (by rw [slice_join (by omega), slice_join (by omega)])
      (by simp [hsrc_len])
  have hab_hi : (ptsTo (a + 128#64) .full (List.take 16 (List.drop 56 srcBs)) ∗
      ptsTo (a + 144#64) .full (List.take 16 (List.drop 72 srcBs)) ∗
      ptsTo (a + 160#64) .full (List.take 16 (List.drop 88 srcBs))) ⊢
      ptsTo (a + 128#64) .full (List.take 48 (List.drop 56 srcBs)) :=
    ptsTo_join3_norm (a + 128#64) (a + 144#64) (a + 160#64) (a + 128#64) _ _ _ _
      rfl (by simp [hsrc_len, BitVec.add_assoc]) (by simp [hsrc_len, BitVec.add_assoc])
      (by rw [slice_join (by omega), slice_join (by omega)])
      (by simp [hsrc_len])
  have hab_all : (ptsTo (a + 28#64) .full blk ∗
      ptsTo (a + 80#64) .full (List.take 48 (List.drop 0 srcBs)) ∗
      ptsTo (a + 128#64) .full (List.take 48 (List.drop 56 srcBs))) ⊢ |==> ptsToUninit (a + 28#64) 148 :=
    Entails.trans (ptsTo_join3_norm (a + 28#64) (a + 80#64) (a + 128#64) (a + 28#64)
      blk (List.take 48 (List.drop 0 srcBs)) (List.take 48 (List.drop 56 srcBs))
      (blk ++ List.take 48 (List.drop 0 srcBs) ++ List.take 48 (List.drop 56 srcBs))
      rfl (by simp [hblk_len, BitVec.add_assoc]) (by simp [hblk_len, hsrc_len, BitVec.add_assoc])
      rfl (by simp [hblk_len, hsrc_len]))
      (uninit_of_ptsTo (by simp [hblk_len, hsrc_len]))
  sep_apply hdS; sep_apply hdR; sep_apply hdst_all
  sep_apply hab_blk; sep_apply hab_mid; sep_apply hab_hi
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsTo (a + 28#64) .full blk ∗
        ptsTo (a + 80#64) .full (List.take 48 (List.drop 0 srcBs)) ∗
        ptsTo (a + 128#64) .full (List.take 48 (List.drop 56 srcBs))) ∗
      ptsTo src .full srcBs) ∗
    ptsTo dst .full (bsS ++ stk4 ++ bsR ++ nPadR)) ?_
  refine Entails.trans (AtomSep.sepConj_mono (AtomSep.sepConj_mono hab_all (uninit_of_ptsTo hsrc_len)) Entails.rfl) ?_
  refine Entails.trans (AtomSep.sepConj_mono (AtomSep.bupd_sepConj _ _) Entails.rfl) ?_
  exact Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_perm))

set_option maxHeartbeats 800000 in
private theorem intoPb_loop_b8_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ch : Chain)
    (physAvail slotsAvail allocStackNeed : Nat) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp) :
    let ext := chainIntoPbExt m ch physAvail slotsAvail allocStackNeed
    ∀ (es : List ChainEpoch) (src dst : BitVec 64)
      (v0 v1 v2 v4 v5 v6 v7 v8 v9 v10 v11 v13 : Val) (R : SepProp),
      es ≠ [] → es.length * 112 < 2 ^ 63 →
      src.toNat + es.length * 112 ≤ 2 ^ 64 → dst.toNat + es.length * 112 ≤ 2 ^ 64 →
      ((|==> (ptsToUninit (ab 0 + 28#64) 148 ∗ ptsToUninit src (es.length * 112) ∗
          ChainEpochPBSliceOwn m.Block dst .full (es.map intoPbMapFn) ∗ R)) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased chainIntoPbProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased ext { tlsBase := 0#64 } spqrChainIntoPbLiveL1 ab post post (fun o _ => onExit o) 9
          [v0, v1, v2, .int .w64 (ab 0 + 192#64), v4, v5, v6, v7, v8, v9, v10, v11,
           .int .w64 (ab 0 + 128#64), v13]) →
      (|==> (ptsToUninit (ab 0 + 28#64) 148 ∗ ChainEpochSliceOwn m.Block src .full es ∗
          ptsToUninit dst (es.length * 112) ∗ R)) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased chainIntoPbProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased ext { tlsBase := 0#64 } spqrChainIntoPbLiveL1 ab post post (fun o _ => onExit o) 8
          [v0, v1, v2, .int .w64 (ab 0 + 192#64), v4, v5, v6, v7, v8, v9, v10, v11,
           .int .w64 (ab 0 + 128#64), v13,
           .int .w64 (BitVec.ofNat 64 (es.length * 112)),
           .int .w64 (ab 0 + 128#64), .int .w64 (ab 0 + 80#64), .int .w64 (ab 0 + 28#64),
           .int .w64 (dst + 52#64), .int .w64 (src + 56#64)] := by
  intro ext es
  induction es with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hne; exact absurd rfl hne
  | cons e rest ih =>
    intro src dst v0 v1 v2 v4 v5 v6 v7 v8 v9 v10 v11 v13 R _ hlt hsrc hdst hk
    prog_enter
    prog_pure
    prog_pure
    refine bupd_elim_wpOps_load ?_
    simp only [ChainEpochSliceOwn, List.length_cons] at hlt hsrc hdst ⊢
    rw [show (rest.length + 1) * 112 = 112 + rest.length * 112 by omega,
      ptsToUninit_add (addr := dst) (m := 112) (n := rest.length * 112) (by omega)]
    sep_apply (epoch_intoPb_detach m.Block src e (by omega))
    ipm enter as [hDet, hAb, hDst1, hDstRest, hSrcRest, hR]
    ipm have ⟨bsS, ⟨padS, ⟨bsR, ⟨padR, ⟨H, [pure hDetP, hSrcBytes, hH]⟩⟩⟩⟩⟩ from hyp hDet
    rcases hDetP with ⟨hbsS, hps, hbsR, hpr, hrec⟩
    ipm exit
    prog_alloca_split (ab 0 + 28#64) into [4, 16, 16, 16, 16, 8, 16, 8, 16, 8, 16, 8]
    prog_alloca_split dst into [16, 16, 16, 4, 16, 16, 16, 8, 4]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit (ab 0 + 28#64) 4 ∗ (ptsToUninit (dst + 108#64) 4 ∗ _)) ?_
    refine materialize_uninit_wpOps_load (ab 0 + 28#64) 4 _ fun stk4 hstk4 => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (dst + 108#64) 4 ∗ _) ?_
    refine materialize_uninit_wpOps_load (dst + 108#64) 4 _ fun nPadR hnPadR => ?_
    set srcBs := bsS ++ padS ++ bsR ++ padR
    have hsrc_len : srcBs.length = 112 := by simp [srcBs, hbsS, hps, hbsR, hpr]
    have hdec16 : ∀ k, k + 16 ≤ srcBs.length →
        Val.encodeLE .w128 (Val.decodeLE .w128 (List.take 16 (List.drop k srcBs))) =
        List.take 16 (List.drop k srcBs) := fun k hk =>
      ProofLib.V4.Val.encodeLE_decodeLE .w128 (by simp; omega)
    have hdec8 : ∀ k, k + 8 ≤ srcBs.length →
        Val.encodeLE .w64 (Val.decodeLE .w64 (List.take 8 (List.drop k srcBs))) =
        List.take 8 (List.drop k srcBs) := fun k hk =>
      ProofLib.V4.Val.encodeLE_decodeLE .w64 (by simp; omega)
    have hdec16_id : ∀ bs : List (BitVec 8), bs.length = 16 →
        Val.encodeLE .w128 (Val.decodeLE .w128 (List.take 16 (List.drop 0 bs))) = bs := fun bs hbs => by
      rw [List.drop_zero, List.take_of_length_le (by omega)]
      exact ProofLib.V4.Val.encodeLE_decodeLE .w128 hbs
    prog_steps_block
    simp only [hdec16 80 (by omega), hdec8 96 (by omega), hdec16 24 (by omega), hdec8 40 (by omega),
      hdec16 0 (by omega)]
    sep_apply (intoPb_reslice_152 (ab 0) srcBs hsrc_len)
    have hlen_88 : (List.take 16 (List.drop 88 srcBs)).length = 16 := by simp [hsrc_len]
    prog_steps_block
    simp only [hdec16 56 (by omega), hdec8 72 (by omega), hdec16_id _ hlen_88]
    sep_apply (intoPb_reslice_128 (ab 0) srcBs hsrc_len)
    have hlen_56 : (List.take 16 (List.drop 56 srcBs)).length = 16 := by simp [hsrc_len]
    have hlen_72 : (List.take 16 (List.drop 72 srcBs)).length = 16 := by simp [hsrc_len]
    prog_steps_block
    simp only [hdec8 16 (by omega), hdec16_id _ hlen_72]
    sep_apply (intoPb_reslice_96 (ab 0) srcBs hsrc_len)
    rw [show ab 0 + 28#64 + 52#64 = ab 0 + 80#64 by rw [BitVec.add_assoc]; rfl]
    have hlen_16 : (List.take 16 (List.drop 16 srcBs)).length = 16 := by simp [hsrc_len]
    have hlen_32 : (List.take 16 (List.drop 32 srcBs)).length = 16 := by simp [hsrc_len]
    have hlen_0 : (List.take 16 (List.drop 0 srcBs)).length = 16 := by simp [hsrc_len]
    prog_steps_block
    simp only [hdec16 56 (by omega), hdec16_id _ hlen_16, hdec16_id _ hlen_32, hdec16_id _ hlen_0]
    set blk := stk4 ++ List.take 48 (List.drop 56 srcBs)
    have hblk_len : blk.length = 52 := by simp [blk, hstk4, hsrc_len]
    sep_apply (intoPb_reslice_28 (ab 0) srcBs stk4 blk hsrc_len hstk4 rfl)
    have hlen_b0 : (List.take 16 (List.drop 0 blk)).length = 16 := by simp [hblk_len]
    have hlen_b16 : (List.take 16 (List.drop 16 blk)).length = 16 := by simp [hblk_len]
    have hlen_b32 : (List.take 16 (List.drop 32 blk)).length = 16 := by simp [hblk_len]
    have hlen_b48 : (List.take 4 (List.drop 48 blk)).length = 4 := by simp [hblk_len]
    prog_steps_block
    have hdec4_48 := leBytes32_as32_decodeLE (List.take 4 (List.drop 48 srcBs)) (by simp [hsrc_len])
    have hdec4_104 := leBytes32_as32_decodeLE (List.take 4 (List.drop 104 srcBs)) (by simp [hsrc_len])
    have hdec4_b48 := leBytes32_tr32_ze64_decodeLE (List.take 4 (List.drop 48 blk)) hlen_b48
    dsimp only [Val.asInt] at hdec4_48 hdec4_104 hdec4_b48
    simp only [hdec16_id _ hlen_b0, hdec16_id _ hlen_b16, hdec16_id _ hlen_b32,
      show List.take ProofLib.V4.MemW.w32.bytes (List.drop 0 (List.take 4 (List.drop 48 blk))) =
        List.take 4 (List.drop 48 blk) from by rw [List.drop_zero]; exact List.take_of_length_le (by simp [hlen_b48]),
      hdec4_48, hdec4_104, hdec4_b48]
    sep_apply (ptsTo_join_4_4 (dst + 100#64) (List.take 4 (List.drop 48 blk)) (List.take 4 (List.drop 104 srcBs))
      hlen_b48 (by simp [hsrc_len]))
    have hpack := intoPb_pack_iter (ab 0) src dst bsS padS bsR padR stk4 nPadR srcBs blk
      hbsS hps hbsR hpr hstk4 hnPadR rfl rfl
    by_cases hr : rest = []
    · subst hr
      prog_branch_false by decide
      simp only [List.length_nil, ChainEpochSliceOwn,
        List.map_cons, List.map_nil, ChainEpochPBSliceOwn, AtomSep.emp_sepConj, AtomSep.sepConj_emp] at hk ⊢
      refine Entails.trans ?_ hk
      sep_apply hpack
      sep_apply (hrec dst stk4 nPadR (by omega) hstk4 hnPadR)
      rw [show (Nat.mul 0 111).add 0 = 0 from rfl, ptsToUninit_zero]
      exact Entails.trans (by sep_cancel) (AtomSep.bupd_intro _)
    · have hne_cnt : (!(BitVec.ofNat 64 (112 + rest.length * 112) - 112#64 == 0#64)) = true :=
        bv_sub_112_ne_zero (List.length_pos_of_ne_nil hr) hlt
      prog_branch_true by exact hne_cnt
      have hsub_cnt : BitVec.ofNat 64 (112 + rest.length * 112) - 112#64 =
          BitVec.ofNat 64 (rest.length * 112) := by
        rw [show (112#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl,
          ofNat64_sub (by omega) (by omega)]; congr 1; omega
      rw [hsub_cnt,
        show dst + 164#64 = dst + 112#64 + 52#64 by rw [BitVec.add_assoc]; rfl,
        show src + 168#64 = src + 112#64 + 56#64 by rw [BitVec.add_assoc]; rfl]
      have hih := ih (src + 112#64) (dst + 112#64) v0 v1 v2 v4 v5 v6 v7 v8 v9 v10 v11 v13
        (ptsToUninit src 112 ∗ ChainEpochPBOwn m.Block dst .full (intoPbMapFn e) ∗ R)
        hr (by omega) (add_ofNat_bound (n1 := 112) (by omega)) (add_ofNat_bound (n1 := 112) (by omega)) ?_
      · refine Entails.trans ?_ hih
        sep_apply hpack
        sep_apply (hrec dst stk4 nPadR (by omega) hstk4 hnPadR)
        exact Entails.trans (by sep_cancel) (AtomSep.bupd_intro _)
      · refine Entails.trans ?_ hk
        refine AtomSep.bupd_mono ?_
        rw [show ptsToUninit src ((e :: rest).length * 112) =
            (ptsToUninit src 112 ∗ ptsToUninit (src + 112#64) (rest.length * 112)) from by
          rw [List.length_cons, show (rest.length + 1) * 112 = 112 + rest.length * 112 by omega]
          exact ptsToUninit_add (by omega)]
        simp only [List.map_cons, ChainEpochPBSliceOwn]; sep_perm

set_option maxHeartbeats 800000 in
private theorem intoPb_loop_b11_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ch : Chain)
    (physAvail slotsAvail allocStackNeed : Nat) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp) :
    let ext := chainIntoPbExt m ch physAvail slotsAvail allocStackNeed
    ∀ (es : List ChainEpoch) (src dst : BitVec 64)
      (v0 v1 v2 v4 v5 v6 v7 v8 v9 v10 v13 v19 : Val) (R : SepProp),
      es ≠ [] → es.length * 112 < 2 ^ 63 →
      src.toNat + es.length * 112 ≤ 2 ^ 64 → dst.toNat + es.length * 112 ≤ 2 ^ 64 →
      ((|==> (ptsToUninit (ab 0 + 28#64) 148 ∗ ptsToUninit src (es.length * 112) ∗
          ChainEpochPBSliceOwn m.Block dst .full (es.map intoPbMapFn) ∗ R)) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased chainIntoPbProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased ext { tlsBase := 0#64 } spqrChainIntoPbLiveL1 ab post post (fun o _ => onExit o) 12
          [v0, v1, v2, v4, v5, v6, v7, v8, v9, v10, v13, v19]) →
      (|==> (ptsToUninit (ab 0 + 28#64) 148 ∗ ChainEpochSliceOwn m.Block src .full es ∗
          ptsToUninit dst (es.length * 112) ∗ R)) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased chainIntoPbProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased ext { tlsBase := 0#64 } spqrChainIntoPbLiveL1 ab post post (fun o _ => onExit o) 11
          [v0, v1, v2, .int .w64 (ab 0 + 192#64), v4, v5, v6, v7, v8, v9, v10,
           .int .w64 (BitVec.ofNat 64 (es.length * 112)), .int .w64 (ab 0 + 128#64), v13,
           .int .w64 (ab 0 + 128#64), .int .w64 (ab 0 + 80#64), .int .w64 (ab 0 + 28#64),
           .int .w64 (dst + 52#64), .int .w64 (src + 56#64), v19] := by
  intro ext es
  induction es with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hne; exact absurd rfl hne
  | cons e rest ih =>
    intro src dst v0 v1 v2 v4 v5 v6 v7 v8 v9 v10 v13 v19 R _ hlt hsrc hdst hk
    prog_enter
    prog_pure
    prog_pure
    refine bupd_elim_wpOps_load ?_
    simp only [ChainEpochSliceOwn, List.length_cons] at hlt hsrc hdst ⊢
    rw [show (rest.length + 1) * 112 = 112 + rest.length * 112 by omega,
      ptsToUninit_add (addr := dst) (m := 112) (n := rest.length * 112) (by omega)]
    sep_apply (epoch_intoPb_detach m.Block src e (by omega))
    ipm enter as [hDet, hAb, hDst1, hDstRest, hSrcRest, hR]
    ipm have ⟨bsS, ⟨padS, ⟨bsR, ⟨padR, ⟨H, [pure hDetP, hSrcBytes, hH]⟩⟩⟩⟩⟩ from hyp hDet
    rcases hDetP with ⟨hbsS, hps, hbsR, hpr, hrec⟩
    ipm exit
    prog_alloca_split (ab 0 + 28#64) into [4, 16, 16, 16, 16, 8, 16, 8, 16, 8, 16, 8]
    prog_alloca_split dst into [16, 16, 16, 4, 16, 16, 16, 8, 4]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit (ab 0 + 28#64) 4 ∗ (ptsToUninit (dst + 108#64) 4 ∗ _)) ?_
    refine materialize_uninit_wpOps_load (ab 0 + 28#64) 4 _ fun stk4 hstk4 => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (dst + 108#64) 4 ∗ _) ?_
    refine materialize_uninit_wpOps_load (dst + 108#64) 4 _ fun nPadR hnPadR => ?_
    set srcBs := bsS ++ padS ++ bsR ++ padR
    have hsrc_len : srcBs.length = 112 := by simp [srcBs, hbsS, hps, hbsR, hpr]
    have hdec16 : ∀ k, k + 16 ≤ srcBs.length →
        Val.encodeLE .w128 (Val.decodeLE .w128 (List.take 16 (List.drop k srcBs))) =
        List.take 16 (List.drop k srcBs) := fun k hk =>
      ProofLib.V4.Val.encodeLE_decodeLE .w128 (by simp; omega)
    have hdec8 : ∀ k, k + 8 ≤ srcBs.length →
        Val.encodeLE .w64 (Val.decodeLE .w64 (List.take 8 (List.drop k srcBs))) =
        List.take 8 (List.drop k srcBs) := fun k hk =>
      ProofLib.V4.Val.encodeLE_decodeLE .w64 (by simp; omega)
    have hdec16_id : ∀ bs : List (BitVec 8), bs.length = 16 →
        Val.encodeLE .w128 (Val.decodeLE .w128 (List.take 16 (List.drop 0 bs))) = bs := fun bs hbs => by
      rw [List.drop_zero, List.take_of_length_le (by omega)]
      exact ProofLib.V4.Val.encodeLE_decodeLE .w128 hbs
    prog_steps_block
    simp only [hdec16 80 (by omega), hdec8 96 (by omega), hdec16 24 (by omega), hdec8 40 (by omega),
      hdec16 0 (by omega)]
    sep_apply (intoPb_reslice_152 (ab 0) srcBs hsrc_len)
    have hlen_88 : (List.take 16 (List.drop 88 srcBs)).length = 16 := by simp [hsrc_len]
    prog_steps_block
    simp only [hdec16 56 (by omega), hdec8 72 (by omega), hdec16_id _ hlen_88]
    sep_apply (intoPb_reslice_128 (ab 0) srcBs hsrc_len)
    have hlen_56 : (List.take 16 (List.drop 56 srcBs)).length = 16 := by simp [hsrc_len]
    have hlen_72 : (List.take 16 (List.drop 72 srcBs)).length = 16 := by simp [hsrc_len]
    prog_steps_block
    simp only [hdec8 16 (by omega), hdec16_id _ hlen_72]
    sep_apply (intoPb_reslice_96 (ab 0) srcBs hsrc_len)
    rw [show ab 0 + 28#64 + 52#64 = ab 0 + 80#64 by rw [BitVec.add_assoc]; rfl]
    have hlen_16 : (List.take 16 (List.drop 16 srcBs)).length = 16 := by simp [hsrc_len]
    have hlen_32 : (List.take 16 (List.drop 32 srcBs)).length = 16 := by simp [hsrc_len]
    have hlen_0 : (List.take 16 (List.drop 0 srcBs)).length = 16 := by simp [hsrc_len]
    prog_steps_block
    simp only [hdec16 56 (by omega), hdec16_id _ hlen_16, hdec16_id _ hlen_32, hdec16_id _ hlen_0]
    set blk := stk4 ++ List.take 48 (List.drop 56 srcBs)
    have hblk_len : blk.length = 52 := by simp [blk, hstk4, hsrc_len]
    sep_apply (intoPb_reslice_28 (ab 0) srcBs stk4 blk hsrc_len hstk4 rfl)
    have hlen_b0 : (List.take 16 (List.drop 0 blk)).length = 16 := by simp [hblk_len]
    have hlen_b16 : (List.take 16 (List.drop 16 blk)).length = 16 := by simp [hblk_len]
    have hlen_b32 : (List.take 16 (List.drop 32 blk)).length = 16 := by simp [hblk_len]
    have hlen_b48 : (List.take 4 (List.drop 48 blk)).length = 4 := by simp [hblk_len]
    prog_steps_block
    have hdec4_48 := leBytes32_as32_decodeLE (List.take 4 (List.drop 48 srcBs)) (by simp [hsrc_len])
    have hdec4_104 := leBytes32_as32_decodeLE (List.take 4 (List.drop 104 srcBs)) (by simp [hsrc_len])
    have hdec4_b48 := leBytes32_tr32_ze64_decodeLE (List.take 4 (List.drop 48 blk)) hlen_b48
    dsimp only [Val.asInt] at hdec4_48 hdec4_104 hdec4_b48
    simp only [hdec16_id _ hlen_b0, hdec16_id _ hlen_b16, hdec16_id _ hlen_b32,
      show List.take ProofLib.V4.MemW.w32.bytes (List.drop 0 (List.take 4 (List.drop 48 blk))) =
        List.take 4 (List.drop 48 blk) from by rw [List.drop_zero]; exact List.take_of_length_le (by simp [hlen_b48]),
      hdec4_48, hdec4_104, hdec4_b48]
    sep_apply (ptsTo_join_4_4 (dst + 100#64) (List.take 4 (List.drop 48 blk)) (List.take 4 (List.drop 104 srcBs))
      hlen_b48 (by simp [hsrc_len]))
    have hpack := intoPb_pack_iter (ab 0) src dst bsS padS bsR padR stk4 nPadR srcBs blk
      hbsS hps hbsR hpr hstk4 hnPadR rfl rfl
    by_cases hr : rest = []
    · subst hr
      prog_branch_false by decide
      simp only [List.length_nil, ChainEpochSliceOwn,
        List.map_cons, List.map_nil, ChainEpochPBSliceOwn, AtomSep.emp_sepConj, AtomSep.sepConj_emp] at hk ⊢
      refine Entails.trans ?_ hk
      sep_apply hpack
      sep_apply (hrec dst stk4 nPadR (by omega) hstk4 hnPadR)
      rw [show (Nat.mul 0 111).add 0 = 0 from rfl, ptsToUninit_zero]
      exact Entails.trans (by sep_cancel) (AtomSep.bupd_intro _)
    · have hne_cnt : (!(BitVec.ofNat 64 (112 + rest.length * 112) - 112#64 == 0#64)) = true :=
        bv_sub_112_ne_zero (List.length_pos_of_ne_nil hr) hlt
      prog_branch_true by exact hne_cnt
      have hsub_cnt : BitVec.ofNat 64 (112 + rest.length * 112) - 112#64 =
          BitVec.ofNat 64 (rest.length * 112) := by
        rw [show (112#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl,
          ofNat64_sub (by omega) (by omega)]; congr 1; omega
      rw [hsub_cnt,
        show dst + 164#64 = dst + 112#64 + 52#64 by rw [BitVec.add_assoc]; rfl,
        show src + 168#64 = src + 112#64 + 56#64 by rw [BitVec.add_assoc]; rfl]
      have hih := ih (src + 112#64) (dst + 112#64) v0 v1 v2 v4 v5 v6 v7 v8 v9 v10 v13 v19
        (ptsToUninit src 112 ∗ ChainEpochPBOwn m.Block dst .full (intoPbMapFn e) ∗ R)
        hr (by omega) (add_ofNat_bound (n1 := 112) (by omega)) (add_ofNat_bound (n1 := 112) (by omega)) ?_
      · refine Entails.trans ?_ hih
        sep_apply hpack
        sep_apply (hrec dst stk4 nPadR (by omega) hstk4 hnPadR)
        exact Entails.trans (by sep_cancel) (AtomSep.bupd_intro _)
      · refine Entails.trans ?_ hk
        refine AtomSep.bupd_mono ?_
        rw [show ptsToUninit src ((e :: rest).length * 112) =
            (ptsToUninit src 112 ∗ ptsToUninit (src + 112#64) (rest.length * 112)) from by
          rw [List.length_cons, show (rest.length + 1) * 112 = 112 + rest.length * 112 by omega]
          exact ptsToUninit_add (by omega)]
        simp only [List.map_cons, ChainEpochPBSliceOwn]; sep_perm

/-! ## 3. Exported `spqrChainIntoPbSym` Contract (`chain_into_pb_sym_ok`) -/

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
  have hLinked := chainIntoPbProg_linked m ch physAvail slotsAvail allocStackNeed freeStackNeed
    hpl hctx hshim halloc hdealloc
  refine abiCallOk_of_wpProgCall_sret_first (sym := 5) (ccId := 0) (cc := spqrChainIntoPb_cc)
    (tp := 0#64) (nArgs := 1) hLinked rfl (by simp only [chainIntoPbStackOf, chainIntoPbSpec]; omega)
    (fun sret xs => match xs with
      | [self] =>
        (chainIntoPbSpec m.Heap m.Block selfPtr sretPtr ch physAvail slotsAvail allocStackNeed freeStackNeed).pre
          { (default : MachineRegs) with x8 := sret, x0 := self }
      | _ => ⌜False⌝)
    (fun _ _ =>
      (chainIntoPbSpec m.Heap m.Block selfPtr sretPtr ch physAvail slotsAvail allocStackNeed freeStackNeed).post
        default default)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro sret xs hLen
  match xs with
  | [self] =>
    dsimp only [chainIntoPbSpec, List.map]
    ipm enter as [_, pure hPre, hCh, hSret, hHeap]
    rcases hPre with ⟨rfl, rfl, hsret_bnd, hmax, hphys, hslots⟩
    ipm ctx unfold [ChainOwn]
    ipm have ⟨padSelf, [pure hSelfP, hVd, hNr, hCur, hSend, hMJ, hMO, hDir, hPad]⟩ from hyp hCh
    rcases hSelfP with ⟨hself_bnd, hpadSelf⟩
    ipm have hVdEx consuming hVd by Entails.of_eq (vecDequeChainEpochOwn_eq_exists_cap _ _ _ _)
    ipm have ⟨cap, hVdCap⟩ from hyp hVdEx
    ipm ctx unfold [VecDequeChainEpochWithCapOwn]
    ipm have ⟨head, ⟨bufPtr, [pure hVdP, hCap, hBuf, hHd, hLenField, hElems]⟩⟩ from hyp hVdCap
    rcases hVdP with ⟨hvd_bnd, hlen_le_cap, hcap_lt63, hcap0_hd, hcap_pos_hd, hbuf_ne, hbuf_al, hbuf_bnd⟩
    have hlen_lt63 : ch.links.length * 112 < 2 ^ 63 := by dsimp only [MAX_MALLOC_REQ] at hmax; omega
    ipm exit
    prog_inline
    intro ab _
    prog_alloca_split (ab 0) into [4, 4, 8, 8, 4, 148, 16]
    prog_enter
    prog_steps_block
    have hlen_le : (BitVec.ofNat 64 ch.links.length).ule 82351536043346212#64 = true := by
      simpa [BitVec.ule_iff_le] using intoPb_len_le_max hmax
    prog_branch_true by exact bv_not_ugt_of_ule hlen_le
    rw [lsl7_sub_lsl4 hlen_lt63]
    prog_enter
    prog_steps_block
    by_cases hlen0 : ch.links.length = 0
    · have hlinks_nil : ch.links = [] := List.eq_nil_of_length_eq_zero hlen0
      prog_branch_true by simp [hlen0]
      prog_enter
      prog_steps_block
      prog_branch_false by simp [hlen0]
      prog_enter
      prog_steps_block
      have hbuf_uninit :
          (if cap = 0 then emp else
            if head + ch.links.length ≤ cap then
              ChainEpochSliceOwn m.Block (bufPtr + BitVec.ofNat 64 (head * 112)) .full ch.links ∗
              (if AtomSep.Dfrac.full = .full then
                ptsToUninit bufPtr (head * 112) ∗
                ptsToUninit (bufPtr + BitVec.ofNat 64 ((head + ch.links.length) * 112))
                  ((cap - (head + ch.links.length)) * 112) ∗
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
      sep_apply hbuf_uninit
      have h0len : (0#64 : BitVec 64) = BitVec.ofNat 64 ch.links.length := by simp [hlen0]
      have hb20 := intoPb_b20_ok m self sret bufPtr 8#64 ch padSelf cap head
        physAvail slotsAvail allocStackNeed ab hsret_bnd hpadSelf hcap_lt63 hlen_lt63
        hbuf_ne (by decide) (by decide) (by simp [hlen0])
      rw [← h0len] at hb20
      refine Entails.trans (Entails.trans ?_ (AtomSep.bupd_intro _)) hb20
      simp only [Val.encodeLE, Val.as64, Val.asInt, hlinks_nil, List.length_nil, List.map_nil,
        ChainEpochPBSliceOwn, Nat.mul_zero, optAllocPhysCost, optAllocSlotsCost, ite_true,
        Nat.sub_zero, AtomSep.emp_sepConj]
      sep_cancel
    · have hne_nil : ch.links ≠ [] := fun h => hlen0 (by simp [h])
      have hcap_ne0 : cap ≠ 0 := by omega
      have hhd_lt : head < cap := hcap_pos_hd (by omega)
      have hreq_ne0 : 112 * ch.links.length ≠ 0 := by omega
      have hreq_toNat : (BitVec.ofNat 64 (ch.links.length * 112)).toNat = ch.links.length * 112 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      prog_branch_false by
        simp only [beq_eq_false_iff_ne]
        intro heq
        have := (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr heq)
        omega
      prog_enter
      prog_ext_call! (chainIntoPbExt_call_shim m ch physAvail slotsAvail allocStackNeed) => _
      prog_steps_block
      prog_ext_call! (chainIntoPbExt_call_alloc m ch physAvail slotsAvail allocStackNeed) => newBufPtr
      · rw [hreq_toNat]
        exact ⟨by omega, by dsimp only [MAX_MALLOC_REQ] at hmax ⊢; omega, by simp,
          by change 8 ≤ ch.links.length * 112; omega,
          by simpa [optAllocPhysCost, hreq_ne0, hne_nil, Nat.mul_comm] using hphys,
          by simpa [optAllocSlotsCost, hreq_ne0, hne_nil, Nat.mul_comm] using hslots⟩
      dsimp only [rdlAllocSpec]; rw [hreq_toNat]
      ipm enter as [[pure hNewP, hNewUninit, hNewBlk, hHeapAfter], hRest]
      rcases hNewP with ⟨hnew_ne, hnew_al16, _, hnew_bnd⟩
      have hnew_al8 : newBufPtr.toNat % 8 = 0 := by omega
      clear hphys hslots hmax
      ipm exit
      prog_steps_block
      prog_branch_false by simp [hnew_ne]
      prog_enter
      prog_steps_block
      prog_branch_false by
        simp only [beq_eq_false_iff_ne]
        intro heq
        exact hlen0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr heq))
      prog_enter
      prog_steps_block
      have hhd_lt64 : head < 2 ^ 64 := by omega
      have hcap_lt64 : cap < 2 ^ 64 := by omega
      have hlen_lt64 : ch.links.length < 2 ^ 64 := by omega
      have hult_hd : (BitVec.ofNat 64 head).ult (BitVec.ofNat 64 cap) = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhd_lt64,
          Nat.mod_eq_of_lt hcap_lt64, decide_eq_true_eq]
        exact hhd_lt
      simp only [bv_not_ule_eq_ult, bv_ule_and_sub_ne_eq_ult, hult_hd, ite_true, BitVec.sub_zero]
      rw [ofNat64_sub (Nat.le_of_lt hhd_lt) hcap_lt64]
      have hcap_sub_hd_lt64 : cap - head < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hcap_lt64
      prog_branch_false by
        split
        · rw [beq_eq_false_iff_ne]; intro h
          have h' := congrArg (· + BitVec.ofNat 64 cap) h
          rw [BitVec.sub_add_cancel, BitVec.zero_add] at h'
          have ht := congrArg BitVec.toNat h'
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhd_lt64, Nat.mod_eq_of_lt hcap_lt64] at ht
          exact Nat.ne_of_lt hhd_lt ht
        · rw [beq_eq_false_iff_ne]; intro h
          have h' := congrArg (· + (BitVec.ofNat 64 head + BitVec.ofNat 64 ch.links.length)) h
          rw [BitVec.sub_add_cancel, BitVec.zero_add] at h'
          have h'' := congrArg (· - BitVec.ofNat 64 head) h'
          rw [BitVec.sub_self, BitVec.add_comm, BitVec.add_sub_cancel] at h''
          exact hlen0 ((ofNat64_eq_zero_iff hlen_lt64).mp (beq_iff_eq.mpr h''.symm))
      prog_enter
      prog_steps_block
      simp only [bv_not_ule_eq_ult]
      have hmul_hd : BitVec.ofNat 64 head * 112#64 + bufPtr = bufPtr + BitVec.ofNat 64 (head * 112) := by
        rw [BitVec.add_comm]; congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_mul, BitVec.toNat_ofNat]
      have hmulh : ∀ {n : Nat}, 1 ≤ n → n * 112 < 2 ^ 63 →
          ProofLib.V4.evalBinOp .mulhU .w64 ((BitVec.ofNat 64 (n * 112) - 112#64) >>> 4) 2635249153387078803#64 + 1#64 =
            BitVec.ofNat 64 n := fun {n} hn1 hn => by
        have h := intoPb_umulh_div7 hn1 hn
        have hmul_eq : ∀ x y : BitVec 64,
            ProofLib.V4.evalBinOp .mulhU .w64 x y = ((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64 := by
          intro x y
          apply BitVec.eq_of_toNat_eq
          dsimp only [ProofLib.V4.evalBinOp, BitVec.zeroExtend, BitVec.truncate]
          have hx := x.isLt; have hy := y.isLt
          have hmul : x.toNat * y.toNat < 2 ^ 128 :=
            Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_lt_of_lt hx hy) (by decide)
          have hx128 : x.toNat < 2 ^ 128 := Nat.lt_trans hx (by decide)
          have hy128 : y.toNat < 2 ^ 128 := Nat.lt_trans hy (by decide)
          simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
            BitVec.toNat_mul, Nat.shiftRight_eq_div_pow,
            Nat.mod_eq_of_lt hx128, Nat.mod_eq_of_lt hy128, Nat.mod_eq_of_lt hmul]
        have hn1lt : n - 1 + 1 < 2 ^ 64 := by omega
        rw [hmul_eq, h, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ofNat64_add hn1lt,
          Nat.sub_add_cancel hn1]
      by_cases hwrap : head + ch.links.length ≤ cap
      · have hle_sub : ch.links.length ≤ cap - head := Nat.le_sub_of_add_le' hwrap
        have hult_nw : (BitVec.ofNat 64 (cap - head)).ult (BitVec.ofNat 64 ch.links.length) = false := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_sub_hd_lt64,
            Nat.mod_eq_of_lt hlen_lt64, decide_eq_false_iff_not]
          exact Nat.not_lt.mpr hle_sub
        have hsel_nw : (if (BitVec.ofNat 64 ch.links.length).ult (BitVec.ofNat 64 (cap - head)) = true then
            BitVec.ofNat 64 ch.links.length else BitVec.ofNat 64 (cap - head)) = BitVec.ofNat 64 ch.links.length := by
          split
          · rfl
          · rename_i h
            simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_lt64,
              Nat.mod_eq_of_lt hcap_sub_hd_lt64, decide_eq_true_eq] at h
            exact congrArg (BitVec.ofNat 64) (Nat.le_antisymm (Nat.le_of_not_lt h) hle_sub)
        simp only [hult_nw, Bool.false_eq_true, ite_false, hsel_nw, hcap_ne0, hwrap, ite_true]
        rw [lsl7_sub_lsl4 hlen_lt63, hmul_hd, hmulh (Nat.pos_of_ne_zero hlen0) hlen_lt63]
        refine Entails.trans (Entails.trans (by sep_perm) (AtomSep.bupd_intro _))
          (intoPb_loop_b8_ok m ch physAvail slotsAvail allocStackNeed ab _
            ch.links (bufPtr + BitVec.ofNat 64 (head * 112)) newBufPtr
            _ _ _ _ _ _ _ _ _ _ _ _ _
            hne_nil hlen_lt63 (add_ofNat_bound (n1 := head * 112) (by
              have : (head + ch.links.length) * 112 ≤ cap * 112 := Nat.mul_le_mul_right 112 hwrap
              rw [Nat.add_mul] at this; exact Nat.le_trans (Nat.add_le_add_left this _) hbuf_bnd)) hnew_bnd ?_)
        prog_enter
        prog_steps_block
        prog_enter
        prog_steps_block
        prog_branch_true by simp
        prog_enter
        prog_steps_block
        rw [BitVec.sub_self]
        have hmerge_buf : (ptsToUninit bufPtr (head * 112) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (head * 112)) (ch.links.length * 112) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 ((head + ch.links.length) * 112))
              ((cap - (head + ch.links.length)) * 112)) = ptsToUninit bufPtr (cap * 112) := by
          have h1 : head * 112 + ch.links.length * 112 = (head + ch.links.length) * 112 := (Nat.add_mul head ch.links.length 112).symm
          have h2 : (head + ch.links.length) * 112 + (cap - (head + ch.links.length)) * 112 = cap * 112 := by
            rw [← Nat.add_mul, Nat.add_sub_of_le hwrap]
          have hcap64 : cap * 112 ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_trans hcap_lt63 (by decide))
          rw [← AtomSep.sepConj_assoc, ← ptsToUninit_add (by rw [h1]; exact Nat.le_trans (Nat.mul_le_mul_right 112 hwrap) hcap64),
            h1, ← ptsToUninit_add (by rw [h2]; exact hcap64), h2]
        refine Entails.trans (AtomSep.bupd_mono ?_)
          (intoPb_b20_ok m self sret bufPtr newBufPtr ch padSelf cap head
            physAvail slotsAvail allocStackNeed ab hsret_bnd hpadSelf hcap_lt63 hlen_lt63
            hbuf_ne hnew_ne hnew_al8 hnew_bnd)
        have hreq_ne0' : ch.links.length * 112 ≠ 0 := Nat.mul_ne_zero hlen0 (by decide)
        simp only [optAllocPhysCost, optAllocSlotsCost, Nat.mul_comm 112, hreq_ne0', hlen0, hcap_ne0, ite_false]
        rw [← hmerge_buf]; sep_cancel
      · have hlt_cap : cap < head + ch.links.length := Nat.lt_of_not_le hwrap
        have hfl_lt_len : cap - head < ch.links.length := Nat.sub_lt_left_of_lt_add (Nat.le_of_lt hhd_lt) hlt_cap
        have hult_w1 : (BitVec.ofNat 64 (cap - head)).ult (BitVec.ofNat 64 ch.links.length) = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_sub_hd_lt64,
            Nat.mod_eq_of_lt hlen_lt64, decide_eq_true_eq]
          exact hfl_lt_len
        have hult_w2 : (BitVec.ofNat 64 ch.links.length).ult (BitVec.ofNat 64 (cap - head)) = false := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_lt64,
            Nat.mod_eq_of_lt hcap_sub_hd_lt64, decide_eq_false_iff_not]
          exact Nat.not_lt.mpr (Nat.le_of_lt hfl_lt_len)
        simp only [hult_w1, hult_w2, Bool.false_eq_true, ite_true, ite_false, hcap_ne0, hwrap]
        have hfl_def : ∃ firstLen wrapLen : Nat,
            firstLen = cap - head ∧ wrapLen = ch.links.length - firstLen ∧
            head + firstLen = cap ∧ firstLen + wrapLen = ch.links.length ∧
            1 ≤ firstLen ∧ 1 ≤ wrapLen ∧ wrapLen ≤ head ∧
            firstLen < 2 ^ 64 ∧ wrapLen < 2 ^ 64 ∧
            firstLen * 112 < 2 ^ 63 ∧ wrapLen * 112 < 2 ^ 63 :=
          ⟨cap - head, ch.links.length - (cap - head), rfl, rfl,
            Nat.add_sub_of_le (Nat.le_of_lt hhd_lt), Nat.add_sub_of_le (Nat.le_of_lt hfl_lt_len),
            Nat.sub_pos_of_lt hhd_lt, Nat.sub_pos_of_lt hfl_lt_len,
            by omega,
            hcap_sub_hd_lt64, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlen_lt64,
            Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 112 (Nat.le_of_lt hfl_lt_len)) hlen_lt63,
            Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 112 (Nat.sub_le _ _)) hlen_lt63⟩
        obtain ⟨firstLen, wrapLen, hfl_eq, hwl_eq, hfl_add, hwl_add, hfirst_pos, hwrap_pos, hwl_le_hd,
          hfl_lt64, hwl_lt64, hfl_lt63, hwl_lt63⟩ := hfl_def
        rw [← hfl_eq, ofNat64_sub (by rw [← hwl_add]; exact Nat.le_add_right _ _) hlen_lt64, ← hwl_eq,
          lsl7_sub_lsl4 hfl_lt63, lsl7_sub_lsl4 hwl_lt63, hmul_hd, hmulh hfirst_pos hfl_lt63]
        have htake_len : (List.take firstLen ch.links).length = firstLen :=
          List.length_take_of_le (by rw [← hwl_add]; exact Nat.le_add_right _ _)
        have hdrop_len : (List.drop firstLen ch.links).length = wrapLen := by
          rw [List.length_drop, ← hwl_eq]
        have htake_ne : List.take firstLen ch.links ≠ [] := fun h => by
          have := congrArg List.length h; rw [htake_len] at this; exact Nat.ne_of_gt hfirst_pos this
        have hmul_split : ch.links.length * 112 = firstLen * 112 + wrapLen * 112 := by
          rw [← hwl_add, Nat.add_mul]
        have hlen64_le : ch.links.length * 112 ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_trans hlen_lt63 (by decide))
        rw [hmul_split, ptsToUninit_add (addr := newBufPtr) (m := firstLen * 112) (n := wrapLen * 112) (by rw [← hmul_split]; exact hlen64_le)]
        have hbuf_fl_bnd : (bufPtr + BitVec.ofNat 64 (head * 112)).toNat + firstLen * 112 ≤ 2 ^ 64 :=
          add_ofNat_bound (n1 := head * 112) (by rw [← Nat.add_mul, hfl_add]; exact hbuf_bnd)
        have hnew_fl_bnd : newBufPtr.toNat + firstLen * 112 ≤ 2 ^ 64 :=
          Nat.le_trans (Nat.add_le_add_left (by rw [hmul_split]; exact Nat.le_add_right _ _) _) hnew_bnd
        have hL1 := fun post R => intoPb_loop_b8_ok m ch physAvail slotsAvail allocStackNeed ab post
          (List.take firstLen ch.links) (bufPtr + BitVec.ofNat 64 (head * 112)) newBufPtr
          (.int .w64 (BitVec.ofNat 64 firstLen)) (.int .w64 newBufPtr)
          (.int .w64 (BitVec.ofNat 64 ch.links.length)) (.int .w64 (BitVec.ofNat 64 cap))
          (.int .w64 self) (.int .w64 sret) (.int .w64 ch.sendEpoch)
          (.int .w64 (BitVec.ofNat 64 head)) (.int .w64 bufPtr)
          (.int .w64 (BitVec.ofNat 64 ch.links.length))
          (.int .w64 (BitVec.ofNat 64 (wrapLen * 112))) (.int .w64 2635249153387078803#64)
          R htake_ne (by rw [htake_len]; exact hfl_lt63)
          (by rw [htake_len]; exact hbuf_fl_bnd) (by rw [htake_len]; exact hnew_fl_bnd)
        simp only [htake_len] at hL1
        refine Entails.trans (Entails.trans (by sep_perm) (AtomSep.bupd_intro _)) (hL1 _ _ ?_)
        prog_enter
        prog_steps_block
        prog_branch_false by
          simp only [beq_eq_false_iff_ne]
          intro heq
          have h0 := (ofNat64_eq_zero_iff (Nat.lt_trans hwl_lt63 (by decide))).mp (beq_iff_eq.mpr heq)
          exact Nat.mul_ne_zero (Nat.ne_of_gt hwrap_pos) (by decide) h0
        prog_enter
        prog_steps_block
        have hdst2 : newBufPtr + BitVec.ofNat 64 firstLen * 112#64 =
            newBufPtr + BitVec.ofNat 64 (firstLen * 112) := by
          congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat]
        have hmulh_wrap : ProofLib.V4.evalBinOp .mulhU .w64
            ((BitVec.ofNat 64 (wrapLen * 112) - 112#64) >>> 4) 2635249153387078803#64 =
            BitVec.ofNat 64 (wrapLen - 1) := by
          have h := hmulh hwrap_pos hwl_lt63
          have h1 : BitVec.ofNat 64 wrapLen - 1#64 = BitVec.ofNat 64 (wrapLen - 1) := by
            rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ofNat64_sub hwrap_pos hwl_lt64]
          rw [← h1, ← h, BitVec.add_sub_cancel]
        have hsum12 : BitVec.ofNat 64 firstLen + BitVec.ofNat 64 (wrapLen - 1) + 1#64 =
            BitVec.ofNat 64 ch.links.length := by
          have hsum_eq : firstLen + (wrapLen - 1) + 1 = ch.links.length := by
            rw [Nat.add_assoc, Nat.sub_add_cancel hwrap_pos, hwl_add]
          rw [ofNat64_add (Nat.lt_of_le_of_lt (Nat.le_of_lt (by rw [← hsum_eq]; exact Nat.lt_succ_self _)) hlen_lt64),
            show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
            ofNat64_add (by rw [hsum_eq]; exact hlen_lt64), hsum_eq]
        rw [hdst2, hmulh_wrap, hsum12]
        have hdrop_ne : List.drop firstLen ch.links ≠ [] := fun h => by
          have := congrArg List.length h; rw [hdrop_len] at this; exact Nat.ne_of_gt hwrap_pos this
        have hbuf_wl_bnd : bufPtr.toNat + wrapLen * 112 ≤ 2 ^ 64 :=
          Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 112 (Nat.le_trans hwl_le_hd (Nat.le_of_lt hhd_lt))) _) hbuf_bnd
        have hnew_wl_bnd : (newBufPtr + BitVec.ofNat 64 (firstLen * 112)).toNat + wrapLen * 112 ≤ 2 ^ 64 :=
          add_ofNat_bound (n1 := firstLen * 112) (by rw [← hmul_split]; exact hnew_bnd)
        have hL2 := fun post R => intoPb_loop_b11_ok m ch physAvail slotsAvail allocStackNeed ab post
          (List.drop firstLen ch.links) bufPtr (newBufPtr + BitVec.ofNat 64 (firstLen * 112))
          (.int .w64 (BitVec.ofNat 64 firstLen)) (.int .w64 newBufPtr)
          (.int .w64 (BitVec.ofNat 64 ch.links.length)) (.int .w64 (BitVec.ofNat 64 cap))
          (.int .w64 self) (.int .w64 sret) (.int .w64 ch.sendEpoch)
          (.int .w64 (BitVec.ofNat 64 head)) (.int .w64 bufPtr)
          (.int .w64 (BitVec.ofNat 64 ch.links.length))
          (.int .w64 (BitVec.ofNat 64 (wrapLen - 1))) (.int .w64 (BitVec.ofNat 64 ch.links.length))
          R hdrop_ne (by rw [hdrop_len]; exact hwl_lt63)
          (by rw [hdrop_len]; exact hbuf_wl_bnd) (by rw [hdrop_len]; exact hnew_wl_bnd)
        simp only [hdrop_len] at hL2
        refine Entails.trans (AtomSep.bupd_mono (by sep_perm)) (hL2 _ _ ?_)
        prog_enter
        prog_steps_block
        have hsum12' : BitVec.ofNat 64 (wrapLen - 1) + BitVec.ofNat 64 firstLen + 1#64 =
            BitVec.ofNat 64 ch.links.length := by
          rw [BitVec.add_comm (BitVec.ofNat 64 (wrapLen - 1)), hsum12]
        rw [hsum12', BitVec.sub_self]
        prog_branch_false by simp
        prog_enter
        prog_steps_block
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
          have h1 : wrapLen * 112 + (head - wrapLen) * 112 = head * 112 := by
            rw [← Nat.add_mul, Nat.add_sub_of_le hwl_le_hd]
          have h2 : head * 112 + firstLen * 112 = cap * 112 := by
            rw [← Nat.add_mul, hfl_add]
          have hcap64 : cap * 112 ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_trans hcap_lt63 (by decide))
          rw [← AtomSep.sepConj_assoc,
            ← ptsToUninit_add (by rw [h1]; exact Nat.le_trans (Nat.mul_le_mul_right 112 (Nat.le_of_lt hhd_lt)) hcap64),
            h1, ← ptsToUninit_add (by rw [h2]; exact hcap64), h2]
        refine Entails.trans (AtomSep.bupd_mono ?_)
          (intoPb_b20_ok m self sret bufPtr newBufPtr ch padSelf cap head
            physAvail slotsAvail allocStackNeed ab hsret_bnd hpadSelf hcap_lt63 hlen_lt63
            hbuf_ne hnew_ne hnew_al8 hnew_bnd)
        have hreq_ne0' : ch.links.length * 112 ≠ 0 := Nat.mul_ne_zero hlen0 (by decide)
        simp only [optAllocPhysCost, optAllocSlotsCost, Nat.mul_comm 112, hreq_ne0', hlen0, hcap_ne0, ite_false]
        rw [← hmerge_pb, ← hmerge_buf, hmul_split]
        sep_cancel

end LibsignalBinary.Proofs.Spqr.ChainIntoPb
