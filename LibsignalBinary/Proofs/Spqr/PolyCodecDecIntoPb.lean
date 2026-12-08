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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.PolyDropBase
import LibsignalBinary.Proofs.Spqr.PolyDrop
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.SpqrPolyDecIntoPbDecomp

/-!
# SPQR v1.6.0 `PolyDecoder::into_pb` (`LibsignalBinary.Proofs.Spqr.PolyCodecDecIntoPb`)

Proves the `0-sorry` `AbiCallOk` contract for `spqr::encoding::polynomial::PolyDecoder::into_pb`
(`polyDecoderIntoPbAtom`) via `ProofLib.VDec` (`GeneratedLean.VDec.SpqrPolyDecIntoPbDecomp`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyCodecDecIntoPb

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Entails
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc emp_sepConj sepConj_mono_right sepConj_mono_left
  sepExists_intro pure_sepConj_intro_left bupd_mono bupd_sepConj bupd_intro
  ptsTo_append ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec
)
open CryptoVerification.LibsignalSpqrV1 (Pt SortedSetPt PolyDecoder)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  AllocIface unifiedRdlAllocSpec unifiedRdlDeallocNoRefundSpec
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrFlatVecOwn SpqrByteVecOwn SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  SortedSetPtOwn SortedSetSliceOwn PolyDecoderOwn ProtoPolyDecoderOwn
  ptListLeBytes ptListLeBytes_length
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  polyDecoderIntoPbAtom dropGlueSortedSet16Atom ptListLeBytes_nil ptListLeBytes_cons
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (dealloc_noRefund_of_mallocng)
open LibsignalBinary.Proofs.Spqr.PolyDrop (drop_glue_sorted_set16_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase (
  intoPbCostGen intoPbPhysCost intoPbSlotsCost intoPbPhysCost_eq_gen intoPbSlotsCost_eq_gen
  decIntoPbReqs DecIntoPbPlacement
  leBytes32_rev32_orr_eq_pt_serialize leBytes128_pair64 leBytes64_pair32 leBytes64_u8_pad7
  bv_lsl2_eq bv_lsl2_toNat slot_off24_next outer_split24 outer_slot_bnd24
  k_succ_eq flatMap_ptSerialize_length
)
open GeneratedLean.VDec.SpqrPolyDecIntoPbDecomp (
  spqrPolyDecIntoPbMachCFG spqrPolyDecIntoPbHints spqrPolyDecIntoPbIR
  spqrPolyDecIntoPb_decompiled spqrPolyDecIntoPb_all64
)
open VDec.IR (CalleeEnv IRReaches Val)
open VDec.Lift (
  calleeEnvOfList calleeAbiEnv_5 calleeEntryOk_abi_atOffsets calleeEntryOk_abi_target_atOffsets
  calleeEntryOk_data abiCallSpec irFnOkAlloca_abi2
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca
)

export LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase (
  intoPbPhysCost intoPbSlotsCost decIntoPbReqs DecIntoPbPlacement
)

/-! ## 1. Top-Level `PolyDecoder::into_pb` Contract (`polyDecoderIntoPbAtom`) -/

/-- Parametric AAPCS64/Rust contract for `PolyDecoder::into_pb(self) -> pqrpb::PolynomialDecoder`
(`polyDecoderIntoPbAtom`): `rb.x0 = outPtr`, `rb.x1 = selfPtr`. -/
@[expose] def polyDecoderIntoPbUnifiedSpec
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (outPtr selfPtr : BitVec 64)
    (dec : PolyDecoder) (physAvail slotsAvail allocSN deallocSN : Nat) : AbiSpec where
  stackNeed := 160 + max allocSN (32 + deallocSN)
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧
      outPtr.toNat + 0x28 ≤ 2 ^ 64 ∧
      (∀ s ∈ dec.pts, s.vec.length * 4 ≤ maxReq) ∧
      allocPhys 384 + intoPbCostGen allocPhys (decIntoPbReqs dec.pts) ≤ physAvail ∧
      allocSlots 384 + intoPbCostGen allocSlots (decIntoPbReqs dec.pts) ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x28 ∗
    PolyDecoderOwn Block selfPtr .full dec ∗
    Heap physAvail slotsAvail
  post := fun _ _ =>
    ProtoPolyDecoderOwn Block outPtr .full dec.intoPb ∗
    ptsToUninit selfPtr 0x190 ∗
    Heap (physAvail - (allocPhys 384 + intoPbCostGen allocPhys (decIntoPbReqs dec.pts)))
      (slotsAvail - (allocSlots 384 + intoPbCostGen allocSlots (decIntoPbReqs dec.pts)))

/-- AAPCS64/Rust contract for `PolyDecoder::into_pb(self) -> pqrpb::PolynomialDecoder`
(`polyDecoderIntoPbAtom`): `rb.x0 = outPtr`, `rb.x1 = selfPtr`. -/
@[expose] def polyDecoderIntoPbSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr selfPtr : BitVec 64)
    (dec : PolyDecoder) (physAvail slotsAvail allocSN deallocSN : Nat) : AbiSpec where
  stackNeed := 160 + max allocSN (32 + deallocSN)
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧
      outPtr.toNat + 0x28 ≤ 2 ^ 64 ∧
      (∀ s ∈ dec.pts, s.vec.length * 4 ≤ MAX_MALLOC_REQ) ∧
      mallocPhysCost 384 + intoPbPhysCost (decIntoPbReqs dec.pts) ≤ physAvail ∧
      mallocSlotsCost 384 + intoPbSlotsCost (decIntoPbReqs dec.pts) ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x28 ∗
    PolyDecoderOwn m.Block selfPtr .full dec ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ProtoPolyDecoderOwn m.Block outPtr .full dec.intoPb ∗
    ptsToUninit selfPtr 0x190 ∗
    m.Heap (physAvail - (mallocPhysCost 384 + intoPbPhysCost (decIntoPbReqs dec.pts)))
      (slotsAvail - (mallocSlotsCost 384 + intoPbSlotsCost (decIntoPbReqs dec.pts)))

#derive_abi_frames polyDecoderIntoPbSpec

/-! ## 2. VDec `IRFnOkAlloca` Proof -/

private def drop16Spec (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (sets : List SortedSetPt) (physAvail slotsAvail deallocSN : Nat) :
    AbiSpec where
  stackNeed := 32 + deallocSN
  pre := fun rb =>
    ⌜rb.x0 = basePtr ∧ basePtr.toNat + 384 ≤ 2 ^ 64 ∧ sets.length = 16⌝ ∗
    SortedSetSliceOwn Block basePtr .full sets ∗ Heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit basePtr 384 ∗ Heap physAvail slotsAvail

private def decIntoPbCallees (pl : LinkPlacement)
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (allocSN deallocSN : Nat) : CalleeEnv :=
  calleeEnvOfList pl spqrPolyDecIntoPbMachCFG.symSigs [
    fun s => ∃ phys slots, s = abiCallSpec 2 1 (unifiedRdlAllocSpec Heap Block maxReq allocPhys allocSlots phys slots allocSN),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun _ => False,
    fun s => ∃ basePtr sets phys slots, s = abiCallSpec 1 0 (drop16Spec Heap Block basePtr sets phys slots deallocSN),
    fun _ => False
  ]

local macro "ir_ualloc" Heap:term "," Block:term "," maxReq:term "," aP:term "," aS:term ","
    phys:term "," slots:term "," sn:term "," hpure:term "with" ptr:ident : tactic => `(tactic| (
  apply VDec.IR.wpOps_call1
    (spec := VDec.Lift.abiCallSpec 2 1 (unifiedRdlAllocSpec $Heap $Block $maxReq $aP $aS $phys $slots $sn))
  · exact ⟨$phys, $slots, rfl⟩
  · ir_abi_simp; dsimp only [unifiedRdlAllocSpec]
    exact AtomSep.Entails.trans (by sep_perm)
      (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left $hpure AtomSep.Entails.rfl))
  intro $ptr:ident
  ir_abi_simp; dsimp only [VDec.Lift.abiCallPost, unifiedRdlAllocSpec]
  rw [AtomSep.sepConj_assoc]))

private theorem pt_off_add4 (base : BitVec 64) (j : Nat) :
    base + BitVec.ofNat 64 (j * 4) + 4#64 = base + BitVec.ofNat 64 ((j + 1) * 4) := by
  rw [BitVec.add_assoc, show (j + 1) * 4 = j * 4 + 4 by omega, BitVec.ofNat_add]

private theorem leBytes32_rev32_pt_ir (p : Pt) :
    leBytes32 ((Arm64.rev32_64
      ((((p.y.value.zeroExtend 32).zeroExtend 64).truncate 32 |||
        ((((p.x.value.zeroExtend 32).zeroExtend 64).truncate 32) <<< (16 : Nat))).zeroExtend 64)).truncate 32) =
      Pt.serialize p := by
  have h := leBytes32_rev32_orr_eq_pt_serialize p
  have heq : ((((p.y.value.zeroExtend 32).zeroExtend 64).truncate 32 |||
      ((((p.x.value.zeroExtend 32).zeroExtend 64).truncate 32) <<< (16 : Nat)))) =
      (p.y.value.zeroExtend 64 ||| (p.x.value.zeroExtend 32 <<< 16).zeroExtend 64).truncate 32 := by
    bv_solve
  rw [heq]; exact h

private theorem pack_byte_vec_nil (Block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    (hbnd : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo hdrPtr .full (leBytes128 (1#64 ++ 0#64)) ∗ ptsToU64 (hdrPtr + 16#64) .full 0#64) ⊢
      SpqrByteVecOwn Block hdrPtr .full [] := by
  rw [leBytes128_pair64]
  have hp : ptsTo hdrPtr .full (leBytes64 0#64 ++ leBytes64 1#64) =
      (ptsToU64 hdrPtr .full 0#64 ∗ ptsToU64 (hdrPtr + 8#64) .full 1#64) := by
    unfold ptsToU64; rw [ptsTo_append (by simp)]; rfl
  rw [hp]; unfold SpqrByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 1#64)
  simp only [List.length_nil, ↓reduceIte, AtomSep.sepConj_emp]
  exact pure_sepConj_intro_left ⟨hbnd, Nat.le_refl 0, by decide, by decide, by decide⟩ (by sep_perm)

private theorem pack_byte_vec_pos (Block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (bs : List (BitVec 8))
    (hbnd : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hpos : 0 < bs.length) (h63 : bs.length < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbuf_bnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsTo hdrPtr .full (leBytes128 (bufPtr ++ BitVec.ofNat 64 bs.length)) ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗ Block bufPtr bs.length) ⊢
      SpqrByteVecOwn Block hdrPtr .full bs := by
  rw [leBytes128_pair64]
  have hp : ptsTo hdrPtr .full (leBytes64 (BitVec.ofNat 64 bs.length) ++ leBytes64 bufPtr) =
      (ptsToU64 hdrPtr .full (BitVec.ofNat 64 bs.length) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr) := by
    unfold ptsToU64; rw [ptsTo_append (by simp)]; rfl
  rw [hp]; unfold SpqrByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ bs.length)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [show bs.length ≠ 0 by omega, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj]
  exact pure_sepConj_intro_left ⟨hbnd, Nat.le_refl _, h63, hne, hbuf_bnd⟩ (by sep_perm)

private theorem inner_pt_loop_ir {callees : CalleeEnv} {ab : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (selfPtr outPtr srcBuf innerBuf : BitVec 64) (k : Nat) :
    ∀ (rest : List Pt) (p : Pt) (j : Nat) (R : SepProp),
      (j + rest.length + 1) * 4 < 2 ^ 63 →
      srcBuf.toNat + (j + rest.length + 1) * 4 ≤ 2 ^ 64 →
      innerBuf.toNat + (j + rest.length + 1) * 4 ≤ 2 ^ 64 →
      IRReaches spqrPolyDecIntoPbIR callees ab post 11
        [.i64 (BitVec.ofNat 64 k), .i64 24#64, .i64 selfPtr, .i64 outPtr, .i64 1#64]
        (ptsTo (ab 0 + 0x28#64) .full
            (leBytes64 (BitVec.ofNat 64 ((j + rest.length + 1) * 4)) ++ leBytes64 innerBuf) ∗
          ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 ((j + rest.length + 1) * 4)) ∗
          ptsTo (srcBuf + BitVec.ofNat 64 (j * 4)) .full (ptListLeBytes (p :: rest)) ∗
          ptsTo (innerBuf + BitVec.ofNat 64 (j * 4)) .full ((p :: rest).flatMap Pt.serialize) ∗ R)
        tailPost →
      IRReaches spqrPolyDecIntoPbIR callees ab post 6
        [.i64 (srcBuf + BitVec.ofNat 64 (j * 4) + 2#64), .i64 (BitVec.ofNat 64 (j * 4)),
          .i64 (BitVec.ofNat 64 (rest.length + 1)), .i64 innerBuf,
          .i64 (BitVec.ofNat 64 k), .i64 24#64, .i64 selfPtr, .i64 outPtr, .i64 1#64]
        (ptsTo (ab 0 + 0x28#64) .full
            (leBytes64 (BitVec.ofNat 64 ((j + rest.length + 1) * 4)) ++ leBytes64 innerBuf) ∗
          ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 (j * 4)) ∗
          ptsTo (srcBuf + BitVec.ofNat 64 (j * 4)) .full (ptListLeBytes (p :: rest)) ∗
          ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 4)) ((rest.length + 1) * 4) ∗ R)
        tailPost := by
  intro rest
  induction rest with
  | nil =>
    intro p j R hlt63 hsrc_bnd hdst_bnd hcont
    simp only [List.length_nil, Nat.add_zero] at hlt63 hsrc_bnd hdst_bnd hcont ⊢
    have hsrc_split :
        ptsTo (srcBuf + BitVec.ofNat 64 (j * 4)) .full (ptListLeBytes [p]) =
          (ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 4)) .full p.x.value ∗
            ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 4) + 2#64) .full p.y.value) := by
      rw [ptListLeBytes_cons, ptListLeBytes_nil, List.append_nil]
      unfold ptsToU16; rw [ptsTo_append (by simp)]; rfl
    have hpair :
        ptsTo (ab 0 + 0x28#64) .full
          (leBytes64 (BitVec.ofNat 64 ((j + 1) * 4)) ++ leBytes64 innerBuf) =
        (ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 ((j + 1) * 4)) ∗
          ptsToU64 (ab 0 + 0x30#64) .full innerBuf) := by
      unfold ptsToU64; rw [ptsTo_append (by simp)]; simp only [BitVec.add_assoc]; rfl
    have hnext4 : BitVec.ofNat 64 (j * 4) + 4#64 = BitVec.ofNat 64 ((j + 1) * 4) := by
      rw [show (j + 1) * 4 = j * 4 + 4 by omega, BitVec.ofNat_add]
    ir_enter
    ir_sep_rw [hsrc_split]; ir_sep_rw [hpair]
    simp only [Nat.zero_add, Nat.one_mul]
    ir_steps
    ir_branch_bv hls
    · exfalso
      have hsub : BitVec.ofNat 64 ((j + 1) * 4) - BitVec.ofNat 64 (j * 4) = 4#64 := by
        rw [← hnext4, BitVec.add_comm, BitVec.add_sub_cancel]
      rw [hsub] at hls; exact absurd hls (by decide)
    · ir_enter; ir_steps
      ir_branch_bv hne
      · exfalso; exact absurd hne (by decide)
      · ir_enter
        refine VDec.IR.IRReaches.conseq ?_ hcont
        rw [hpair, hsrc_split, hnext4, show ptsToU32 (innerBuf + BitVec.ofNat 64 (j * 4)) .full _ =
          ptsTo (innerBuf + BitVec.ofNat 64 (j * 4)) .full ([p].flatMap Pt.serialize) by
          unfold ptsToU32; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          congr 1; exact leBytes32_rev32_pt_ir p]
        sep_perm
  | cons p' rest' ih =>
    intro p j R hlt63 hsrc_bnd hdst_bnd hcont
    simp only [List.length_cons] at hlt63 hsrc_bnd hdst_bnd hcont ⊢
    have hidx : (j + 1) + rest'.length + 1 = j + (rest'.length + 1) + 1 := by omega
    have hsrc_split :
        ptsTo (srcBuf + BitVec.ofNat 64 (j * 4)) .full (ptListLeBytes (p :: p' :: rest')) =
          (ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 4)) .full p.x.value ∗
            ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 4) + 2#64) .full p.y.value ∗
            ptsTo (srcBuf + BitVec.ofNat 64 ((j + 1) * 4)) .full (ptListLeBytes (p' :: rest'))) := by
      rw [ptListLeBytes_cons]
      have hlen_rest := ptListLeBytes_length (p' :: rest')
      simp only [List.length_cons] at hlen_rest
      rw [ptsTo_append (by rw [show (leBytes16 p.x.value ++ leBytes16 p.y.value).length = 4 from rfl, hlen_rest]; omega),
        show (leBytes16 p.x.value ++ leBytes16 p.y.value).length = 4 from rfl,
        show BitVec.ofNat 64 4 = 4#64 from rfl, pt_off_add4 srcBuf j]
      unfold ptsToU16; rw [ptsTo_append (by simp), sepConj_assoc]; rfl
    have hdst_split :
        ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 4)) ((rest'.length + 1 + 1) * 4) =
          (ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 4)) 4 ∗
            ptsToUninit (innerBuf + BitVec.ofNat 64 ((j + 1) * 4)) ((rest'.length + 1) * 4)) := by
      rw [show (rest'.length + 1 + 1) * 4 = 4 + (rest'.length + 1) * 4 by omega,
        ptsToUninit_add (by omega : 4 + (rest'.length + 1) * 4 ≤ 2 ^ 64),
        show BitVec.ofNat 64 4 = 4#64 from rfl, pt_off_add4 innerBuf j]
    have hpair :
        ptsTo (ab 0 + 0x28#64) .full
          (leBytes64 (BitVec.ofNat 64 ((j + (rest'.length + 1) + 1) * 4)) ++ leBytes64 innerBuf) =
        (ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 ((j + (rest'.length + 1) + 1) * 4)) ∗
          ptsToU64 (ab 0 + 0x30#64) .full innerBuf) := by
      unfold ptsToU64; rw [ptsTo_append (by simp)]; simp only [BitVec.add_assoc]; rfl
    have hnext4 : BitVec.ofNat 64 (j * 4) + 4#64 = BitVec.ofNat 64 ((j + 1) * 4) := by
      rw [show (j + 1) * 4 = j * 4 + 4 by omega, BitVec.ofNat_add]
    have hsrc4 : srcBuf + BitVec.ofNat 64 (j * 4) + 2#64 + 4#64 =
        srcBuf + BitVec.ofNat 64 ((j + 1) * 4) + 2#64 := by
      rw [BitVec.add_assoc, show (2#64 : BitVec 64) + 4#64 = 4#64 + 2#64 from rfl,
        ← BitVec.add_assoc, pt_off_add4]
    have hsub1 : BitVec.ofNat 64 (rest'.length + 1 + 1) - 1#64 = BitVec.ofNat 64 (rest'.length + 1) := by
      rw [BitVec.ofNat_add, show BitVec.ofNat 64 1 = 1#64 from rfl, BitVec.add_sub_cancel]
    ir_enter
    ir_sep_rw [hsrc_split]; ir_sep_rw [hdst_split]; ir_sep_rw [hpair]
    ir_steps
    ir_branch_bv hls
    · exfalso
      have hsub : BitVec.ofNat 64 ((j + (rest'.length + 1) + 1) * 4) - BitVec.ofNat 64 (j * 4) =
          BitVec.ofNat 64 ((rest'.length + 2) * 4) := by
        rw [show (j + (rest'.length + 1) + 1) * 4 = j * 4 + (rest'.length + 2) * 4 by omega,
          BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 (j * 4)), BitVec.add_sub_cancel]
      rw [hsub] at hls
      simp only [decide_eq_true_eq, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : (rest'.length + 2) * 4 < 2 ^ 64)] at hls
      change (rest'.length + 2) * 4 ≤ 3 at hls; omega
    · ir_enter; ir_steps
      ir_branch_bv hne
      · simp only [hsrc4, hnext4, hsub1]
        refine VDec.IR.IRReaches.conseq ?_
          (ih p' (j + 1)
            (ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 4)) .full p.x.value ∗
              ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 4) + 2#64) .full p.y.value ∗
              ptsTo (innerBuf + BitVec.ofNat 64 (j * 4)) .full (Pt.serialize p) ∗ R)
            (by omega) (by omega) (by omega) ?_)
        · rw [hidx, hpair, show ptsToU32 (innerBuf + BitVec.ofNat 64 (j * 4)) .full _ =
              ptsTo (innerBuf + BitVec.ofNat 64 (j * 4)) .full (Pt.serialize p) by
            unfold ptsToU32; congr 1; exact leBytes32_rev32_pt_ir p]
          sep_perm
        · refine VDec.IR.IRReaches.conseq ?_ hcont
          have hdst_merge :
              (ptsTo (innerBuf + BitVec.ofNat 64 (j * 4)) .full (Pt.serialize p) ∗
                ptsTo (innerBuf + BitVec.ofNat 64 ((j + 1) * 4)) .full ((p' :: rest').flatMap Pt.serialize)) =
              ptsTo (innerBuf + BitVec.ofNat 64 (j * 4)) .full ((p :: p' :: rest').flatMap Pt.serialize) := by
            rw [List.flatMap_cons (x := p)]
            have hl2 := flatMap_ptSerialize_length (p' :: rest')
            simp only [List.length_cons] at hl2
            rw [ptsTo_append (by rw [show (Pt.serialize p).length = 4 from rfl, hl2]; omega),
              show (Pt.serialize p).length = 4 from rfl, show BitVec.ofNat 64 4 = 4#64 from rfl,
              pt_off_add4 innerBuf j]
          rw [hidx, hsrc_split, ← hdst_merge]; sep_perm
      · exfalso
        simp only [bne_eq_false_iff_eq] at hne
        have ht := congrArg BitVec.toNat hne
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rest'.length + 1 + 1 < 2 ^ 64)] at ht
        change rest'.length + 1 + 1 = 1 at ht; omega

/-- One outer-loop iteration (Blocks 3 → {10 | 4→5→6..8} → 11 → 2 → {13 | 3}). -/
private theorem one_bucket_ir {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat)
    {ab : VDec.IR.AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (selfPtr outPtr outerBuf : BitVec 64)
    (hbnd_out : outerBuf.toNat + 384 ≤ 2 ^ 64)
    (s : SortedSetPt) (k phys slots : Nat) (R : SepProp)
    (hk : k < 16) (hmax : s.vec.length * 4 ≤ maxReq)
    (hphys : (if s.vec.length * 4 = 0 then 0 else allocPhys (s.vec.length * 4)) ≤ phys)
    (hslots : (if s.vec.length * 4 = 0 then 0 else allocSlots (s.vec.length * 4)) ≤ slots)
    (hcont :
      let phys' := phys - if s.vec.length * 4 = 0 then 0 else allocPhys (s.vec.length * 4)
      let slots' := slots - if s.vec.length * 4 = 0 then 0 else allocSlots (s.vec.length * 4)
      let Pnext :=
        ptsTo (ab 0) .full (leBytes64 16#64 ++ leBytes64 outerBuf) ∗
        ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 (k + 1)) ∗
        ptsToUninit (ab 0 + 0x28#64) 24 ∗
        SortedSetPtOwn Block (selfPtr + BitVec.ofNat 64 (k * 24)) .full s ∗
        SpqrByteVecOwn Block (outerBuf + BitVec.ofNat 64 (k * 24)) .full (s.vec.flatMap Pt.serialize) ∗
        Heap phys' slots' ∗ R
      if k + 1 = 16 then
        IRReaches spqrPolyDecIntoPbIR
          (decIntoPbCallees pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN)
          ab post 13 [.i64 selfPtr, .i64 outPtr] Pnext tailPost
      else
        IRReaches spqrPolyDecIntoPbIR
          (decIntoPbCallees pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN)
          ab post 3 [.i64 (BitVec.ofNat 64 (k + 1)), .i64 24#64, .i64 selfPtr, .i64 1#64, .i64 outPtr]
          Pnext tailPost) :
    IRReaches spqrPolyDecIntoPbIR
      (decIntoPbCallees pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN)
      ab post 3 [.i64 (BitVec.ofNat 64 k), .i64 24#64, .i64 selfPtr, .i64 1#64, .i64 outPtr]
      (ptsTo (ab 0) .full (leBytes64 16#64 ++ leBytes64 outerBuf) ∗
        ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 k) ∗
        ptsToUninit (ab 0 + 0x28#64) 24 ∗
        SortedSetPtOwn Block (selfPtr + BitVec.ofNat 64 (k * 24)) .full s ∗
        ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24)) 24 ∗
        Heap phys slots ∗ R)
      tailPost := by
  have hpair0 : ptsTo (ab 0) .full (leBytes64 16#64 ++ leBytes64 outerBuf) =
      (ptsToU64 (ab 0) .full 16#64 ∗ ptsToU64 (ab 0 + 8#64) .full outerBuf) := by
    unfold ptsToU64; rw [ptsTo_append (by simp)]; rfl
  have hsplit24 : ptsToUninit (ab 0 + 0x28#64) 24 =
      (ptsToUninit (ab 0 + 0x28#64) 16 ∗ ptsToUninit (ab 0 + 0x38#64) 8) := by
    rw [show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  have hstep11 : ∀ (capB : Nat) (ptrB : BitVec 64) (phys' slots' : Nat) (R' : SepProp),
      ((ptsTo (outerBuf + BitVec.ofNat 64 (k * 24)) .full (leBytes128 (ptrB ++ BitVec.ofNat 64 capB)) ∗
        ptsToU64 (outerBuf + BitVec.ofNat 64 (k * 24) + 16#64) .full (BitVec.ofNat 64 (s.vec.length * 4)) ∗
        R') ⊢ SpqrByteVecOwn Block (outerBuf + BitVec.ofNat 64 (k * 24)) .full (s.vec.flatMap Pt.serialize)) →
      phys' = phys - (if s.vec.length * 4 = 0 then 0 else allocPhys (s.vec.length * 4)) →
      slots' = slots - (if s.vec.length * 4 = 0 then 0 else allocSlots (s.vec.length * 4)) →
      IRReaches spqrPolyDecIntoPbIR
        (decIntoPbCallees pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN)
        ab post 11 [.i64 (BitVec.ofNat 64 k), .i64 24#64, .i64 selfPtr, .i64 outPtr, .i64 1#64]
        (ptsTo (ab 0) .full (leBytes64 16#64 ++ leBytes64 outerBuf) ∗
          ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 k) ∗
          ptsTo (ab 0 + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 capB) ++ leBytes64 ptrB) ∗
          ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 (s.vec.length * 4)) ∗
          SortedSetPtOwn Block (selfPtr + BitVec.ofNat 64 (k * 24)) .full s ∗
          ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24)) 24 ∗
          Heap phys' slots' ∗ R' ∗ R) tailPost := by
    intro capB ptrB phys' slots' R' hpack hp' hs'
    subst hp' hs'
    ir_enter; ir_sep_rw [hpair0]; ir_steps
    ir_branch_bv hne_cap
    · ir_enter
      have hq : ptsTo (ab 0 + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 capB) ++ leBytes64 ptrB) =
          ptsTo (ab 0 + 0x28#64) .full (leBytes128 (ptrB ++ BitVec.ofNat 64 capB)) := by
        rw [leBytes128_pair64]
      have hu24 : ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24)) 24 =
          (ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24)) 16 ∗
            ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24) + 16#64) 8) := by
        rw [show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide)]
      ir_sep_rw [hq]; ir_sep_rw [hu24]
      ir_steps
      simp only [k_succ_eq, AtomSep.Pure.word128OfBytesLE_leBytes128]
      have hrec : (ptsTo (ab 0 + 0x28#64) .full (leBytes128 (ptrB ++ BitVec.ofNat 64 capB)) ∗
          ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 (s.vec.length * 4))) ⊢
          |==> ptsToUninit (ab 0 + 0x28#64) 24 := by
        refine Entails.trans (Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full _ _))
          (Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full _ _)) (bupd_sepConj _ _))) (bupd_mono ?_)
        rw [show (leBytes128 (ptrB ++ BitVec.ofNat 64 capB)).length = 16 from rfl,
          show (leBytes64 (BitVec.ofNat 64 (s.vec.length * 4))).length = 8 from rfl, hsplit24]
        exact Entails.rfl
      ir_branch_bv heq16
      · ir_sep_apply hrec; ir_sep_apply hpack
        simp only [beq_iff_eq] at heq16
        have hk16 : k + 1 = 16 := by
          have ht := congrArg BitVec.toNat heq16
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at ht
          exact ht
        simp only [hk16, ↓reduceIte] at hcont
        refine VDec.IR.IRReaches.conseq ?_ hcont
        rw [hpair0, hk16]; sep_perm
      · ir_sep_apply hrec; ir_sep_apply hpack
        simp only [beq_eq_false_iff_ne] at heq16
        have hkne16 : k + 1 ≠ 16 := fun h => heq16 (by rw [h])
        simp only [hkne16, ↓reduceIte] at hcont
        refine VDec.IR.IRReaches.conseq ?_ hcont
        rw [hpair0]; sep_perm
    · exfalso
      simp only [bne_eq_false_iff_eq] at hne_cap
      have ht := congrArg BitVec.toNat hne_cap
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at ht
      change k = 16 at ht; omega
  refine VDec.IR.IRReaches.conseq (by sep_perm : _ ⊢
      SortedSetPtOwn Block (selfPtr + BitVec.ofNat 64 (k * 24)) .full s ∗
      ptsTo (ab 0) .full (leBytes64 16#64 ++ leBytes64 outerBuf) ∗
      ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 k) ∗
      ptsToUninit (ab 0 + 0x28#64) 24 ∗
      ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24)) 24 ∗
      Heap phys slots ∗ R) ?_
  unfold SortedSetPtOwn SpqrFlatVecOwn
  ir_exists capS; ir_exists bufS
  dsimp only
  ir_pure_left ⟨hss_bnd, hss_mul, hss_le, hss_c63, hss_63, hss_ne, hss_al, hss_buf_bnd⟩
  have hdiv4 : (ptListLeBytes s.vec).length / 4 = s.vec.length := by
    rw [ptListLeBytes_length]; omega
  rw [hdiv4] at hss_mul hss_le ⊢
  have hss_pack :
      (ptsToU64 (selfPtr + BitVec.ofNat 64 (k * 24)) .full (BitVec.ofNat 64 capS) ∗
        ptsToU64 (selfPtr + BitVec.ofNat 64 (k * 24) + 8#64) .full bufS ∗
        ptsToU64 (selfPtr + BitVec.ofNat 64 (k * 24) + 16#64) .full (BitVec.ofNat 64 s.vec.length) ∗
        (if capS = 0 then emp
         else ptsTo bufS .full (ptListLeBytes s.vec) ∗
           ptsToUninit (bufS + BitVec.ofNat 64 (s.vec.length * 4)) ((capS - s.vec.length) * 4) ∗
           Block bufS (capS * 4))) ⊢
      SortedSetPtOwn Block (selfPtr + BitVec.ofNat 64 (k * 24)) .full s := by
    unfold SortedSetPtOwn SpqrFlatVecOwn
    refine Entails.trans ?_ (sepExists_intro _ capS)
    refine Entails.trans ?_ (sepExists_intro _ bufS)
    rw [hdiv4]
    exact pure_sepConj_intro_left ⟨hss_bnd, hss_mul, hss_le, hss_c63, hss_63, hss_ne, hss_al, hss_buf_bnd⟩
      (by simp only [↓reduceIte]; exact Entails.rfl)
  ir_enter; ir_steps
  ir_branch hlen0
  · have hlen_z : s.vec.length = 0 := by
      simp only [beq_iff_eq] at hlen0
      have ht := congrArg BitVec.toNat hlen0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s.vec.length < 2 ^ 64)] at ht
      exact ht
    have hvec : s.vec = [] := List.eq_nil_of_length_eq_zero hlen_z
    ir_enter; ir_sep_rw [hsplit24]; ir_steps
    simp only [↓reduceIte]
    ir_sep_apply hss_pack
    refine VDec.IR.IRReaches.conseq ?_ (hstep11 0 1#64 phys slots emp ?_ ?_ ?_)
    · have hpair01 :
          (ptsToU64 (ab 0 + 0x28#64) .full 0#64 ∗ ptsToU64 (ab 0 + 0x28#64 + 8#64) .full 1#64) =
          ptsTo (ab 0 + 0x28#64) .full (leBytes64 0#64 ++ leBytes64 1#64) := by
        unfold ptsToU64; rw [ptsTo_append (by simp)]; rfl
      simp only [hvec, List.length_nil, Nat.zero_mul, show (0#64 : BitVec 64) <<< 2 = 0#64 from rfl]
      rw [← hpair01]; sep_perm
    · simp only [hvec, List.flatMap_nil, List.length_nil, Nat.zero_mul, AtomSep.sepConj_emp]
      exact pack_byte_vec_nil Block _ (outer_slot_bnd24 hbnd_out hk)
    · simp [hvec]
    · simp [hvec]
  · have hvec_ne : s.vec ≠ [] := fun h => by simp [h] at hlen0
    obtain ⟨p0, rest0, hvec⟩ := List.exists_cons_of_ne_nil hvec_ne
    have hlen4_63 : (p0 :: rest0).length * 4 < 2 ^ 63 := by rw [← hvec]; omega
    have hcap_ne0 : capS ≠ 0 := by rw [hvec, List.length_cons] at hss_le; omega
    simp only [hvec, bv_lsl2_eq hlen4_63]
    ir_enter
    ir_call rustNoAllocShimSpec
    · ir_steps
      ir_ualloc Heap, Block, maxReq, allocPhys, allocSlots, phys, slots, allocSN,
        (by
          simp only [bv_lsl2_toNat hlen4_63, show (BitVec.zeroExtend 64 (1#32 : BitVec 32)).toNat = 1 from rfl]
          rw [hvec] at hmax hphys hslots
          simp only [show ((p0 :: rest0).length * 4 = 0) = False by simp, ↓reduceIte] at hphys hslots
          exact ⟨by simp; omega, hmax, by decide, by simp; omega, hphys, hslots⟩) with innerBuf
      ir_pure_left ⟨hne_in, _, _, hbnd_in⟩
      have hreq_toNat : (BitVec.ofNat 64 ((p0 :: rest0).length * 4)).toNat = (p0 :: rest0).length * 4 :=
        bv_lsl2_toNat hlen4_63
      rw [hreq_toNat] at hbnd_in ⊢
      ir_steps
      ir_branch hcbz_in
      · exfalso; exact hne_in (by simpa using hcbz_in)
      · ir_enter
        ir_sep_rw [hsplit24]; ir_steps
        simp only [hcap_ne0, ↓reduceIte]
        have hdst_bnd : innerBuf.toNat + (0 + rest0.length + 1) * 4 ≤ 2 ^ 64 := by
          simp only [List.length_cons] at hbnd_in; omega
        have hsrc_bnd : bufS.toNat + (0 + rest0.length + 1) * 4 ≤ 2 ^ 64 := by
          rw [hvec] at hss_le; simp only [List.length_cons] at hss_le; omega
        have hpair_in :
            (ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 ((rest0.length + 1) * 4)) ∗
              ptsToU64 (ab 0 + 0x28#64 + 8#64) .full innerBuf) =
            ptsTo (ab 0 + 0x28#64) .full
              (leBytes64 (BitVec.ofNat 64 ((rest0.length + 1) * 4)) ++ leBytes64 innerBuf) := by
          unfold ptsToU64; rw [ptsTo_append (by simp)]; rfl
        have hloop := inner_pt_loop_ir
          (callees := decIntoPbCallees pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN)
          (ab := ab) (post := post) (tailPost := tailPost)
          selfPtr outPtr bufS innerBuf k rest0 p0 0
          (ptsTo (ab 0) .full (leBytes64 16#64 ++ leBytes64 outerBuf) ∗
            ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 k) ∗
            ptsToU64 (selfPtr + BitVec.ofNat 64 (k * 24)) .full (BitVec.ofNat 64 capS) ∗
            ptsToU64 (selfPtr + BitVec.ofNat 64 (k * 24) + 8#64) .full bufS ∗
            ptsToU64 (selfPtr + BitVec.ofNat 64 (k * 24) + 16#64) .full (BitVec.ofNat 64 (p0 :: rest0).length) ∗
            ptsToUninit (bufS + BitVec.ofNat 64 ((p0 :: rest0).length * 4)) ((capS - (p0 :: rest0).length) * 4) ∗
            Block bufS (capS * 4) ∗
            ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24)) 24 ∗
            Block innerBuf ((p0 :: rest0).length * 4) ∗
            Heap (phys - allocPhys ((p0 :: rest0).length * 4))
              (slots - allocSlots ((p0 :: rest0).length * 4)) ∗ R)
          (by simp only [List.length_cons] at hlen4_63; omega) hsrc_bnd hdst_bnd
        simp only [Nat.zero_mul, BitVec.add_zero] at hloop
        refine VDec.IR.IRReaches.conseq ?_ (hloop ?_)
        · simp only [List.length_cons, Nat.zero_add]
          rw [← hpair_in]; sep_perm
        · ir_sep_apply (by
            have h := hss_pack; simp only [hvec, hcap_ne0, ↓reduceIte] at h
            exact h)
          refine VDec.IR.IRReaches.conseq ?_
            (hstep11 ((p0 :: rest0).length * 4) innerBuf
              (phys - allocPhys ((p0 :: rest0).length * 4))
              (slots - allocSlots ((p0 :: rest0).length * 4))
              (ptsTo innerBuf .full ((p0 :: rest0).flatMap Pt.serialize) ∗
                Block innerBuf ((p0 :: rest0).length * 4)) ?_ ?_ ?_)
          · simp only [Nat.zero_add, List.length_cons, hvec]; sep_perm
          · simp only [hvec]
            have hfl := flatMap_ptSerialize_length (p0 :: rest0)
            have h := pack_byte_vec_pos Block (outerBuf + BitVec.ofNat 64 (k * 24)) innerBuf
              ((p0 :: rest0).flatMap Pt.serialize) (outer_slot_bnd24 hbnd_out hk)
              (by rw [hfl]; simp) (by rw [hfl]; exact hlen4_63) hne_in (by rw [hfl]; exact hbnd_in)
            rwa [hfl] at h
          · simp [hvec]
          · simp [hvec]

private theorem outer_bucket_loop_ir {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat)
    {ab : VDec.IR.AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (selfPtr outPtr outerBuf : BitVec 64)
    (hbnd_out : outerBuf.toNat + 384 ≤ 2 ^ 64) :
    ∀ (rest : List SortedSetPt) (s : SortedSetPt) (k phys slots : Nat) (R : SepProp),
      k + rest.length + 1 = 16 →
      (∀ b ∈ (s :: rest), b.vec.length * 4 ≤ maxReq) →
      intoPbCostGen allocPhys (decIntoPbReqs (s :: rest)) ≤ phys →
      intoPbCostGen allocSlots (decIntoPbReqs (s :: rest)) ≤ slots →
      IRReaches spqrPolyDecIntoPbIR
        (decIntoPbCallees pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN)
        ab post 13 [.i64 selfPtr, .i64 outPtr]
        (ptsTo (ab 0) .full (leBytes64 16#64 ++ leBytes64 outerBuf) ∗
          ptsToU64 (ab 0 + 0x10#64) .full 16#64 ∗
          ptsToUninit (ab 0 + 0x28#64) 24 ∗
          SortedSetSliceOwn Block (selfPtr + BitVec.ofNat 64 (k * 24)) .full (s :: rest) ∗
          SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 (k * 24)) .full
            ((s :: rest).map (fun b => b.vec.flatMap Pt.serialize)) ∗
          Heap (phys - intoPbCostGen allocPhys (decIntoPbReqs (s :: rest)))
            (slots - intoPbCostGen allocSlots (decIntoPbReqs (s :: rest))) ∗ R)
        tailPost →
      IRReaches spqrPolyDecIntoPbIR
        (decIntoPbCallees pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN)
        ab post 3 [.i64 (BitVec.ofNat 64 k), .i64 24#64, .i64 selfPtr, .i64 1#64, .i64 outPtr]
        (ptsTo (ab 0) .full (leBytes64 16#64 ++ leBytes64 outerBuf) ∗
          ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 k) ∗
          ptsToUninit (ab 0 + 0x28#64) 24 ∗
          SortedSetSliceOwn Block (selfPtr + BitVec.ofNat 64 (k * 24)) .full (s :: rest) ∗
          ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24)) ((rest.length + 1) * 24) ∗
          Heap phys slots ∗ R)
        tailPost := by
  intro rest
  induction rest with
  | nil =>
    intro s k phys slots R hk16 hmax hphys hslots hcont
    have hk15 : k = 15 := by simp at hk16; omega
    subst hk15
    simp only [List.length_nil, Nat.zero_add, Nat.one_mul, SortedSetSliceOwn, AtomSep.sepConj_emp] at hcont ⊢
    refine one_bucket_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN
      selfPtr outPtr outerBuf hbnd_out s 15 phys slots R (by decide)
      (hmax s (by simp))
      (by dsimp only [decIntoPbReqs, List.map, intoPbCostGen] at hphys; omega)
      (by dsimp only [decIntoPbReqs, List.map, intoPbCostGen] at hslots; omega) ?_
    simp only [↓reduceIte]
    refine VDec.IR.IRReaches.conseq ?_ hcont
    simp only [List.map_cons, List.map_nil, SpqrByteVecSliceOwn, AtomSep.sepConj_emp,
      decIntoPbReqs, intoPbCostGen, Nat.add_zero]
    sep_perm
  | cons s' rest' ih =>
    intro s k phys slots R hk16 hmax hphys hslots hcont
    have hk_lt : k < 15 := by simp at hk16; omega
    have hsplit_out := outer_split24 hbnd_out hk16
    have hs_slice : SortedSetSliceOwn Block (selfPtr + BitVec.ofNat 64 (k * 24)) .full (s :: s' :: rest') =
        (SortedSetPtOwn Block (selfPtr + BitVec.ofNat 64 (k * 24)) .full s ∗
          SortedSetSliceOwn Block (selfPtr + BitVec.ofNat 64 ((k + 1) * 24)) .full (s' :: rest')) := by
      simp only [SortedSetSliceOwn, slot_off24_next]
    have hcostP : intoPbCostGen allocPhys (decIntoPbReqs (s :: s' :: rest')) =
        (if s.vec.length * 4 = 0 then 0 else allocPhys (s.vec.length * 4)) +
          intoPbCostGen allocPhys (decIntoPbReqs (s' :: rest')) := rfl
    have hcostS : intoPbCostGen allocSlots (decIntoPbReqs (s :: s' :: rest')) =
        (if s.vec.length * 4 = 0 then 0 else allocSlots (s.vec.length * 4)) +
          intoPbCostGen allocSlots (decIntoPbReqs (s' :: rest')) := rfl
    rw [hs_slice, hsplit_out]
    refine VDec.IR.IRReaches.conseq (by sep_perm)
      (one_bucket_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN
        selfPtr outPtr outerBuf hbnd_out s k phys slots
        (SortedSetSliceOwn Block (selfPtr + BitVec.ofNat 64 ((k + 1) * 24)) .full (s' :: rest') ∗
          ptsToUninit (outerBuf + BitVec.ofNat 64 ((k + 1) * 24)) ((rest'.length + 1) * 24) ∗ R)
        (by omega) (hmax s (by simp))
        (by rw [hcostP] at hphys; omega) (by rw [hcostS] at hslots; omega) ?_)
    simp only [show k + 1 ≠ 16 by omega, ↓reduceIte]
    refine VDec.IR.IRReaches.conseq (by sep_perm)
      (ih s' (k + 1)
        (phys - if s.vec.length * 4 = 0 then 0 else allocPhys (s.vec.length * 4))
        (slots - if s.vec.length * 4 = 0 then 0 else allocSlots (s.vec.length * 4))
        (SortedSetPtOwn Block (selfPtr + BitVec.ofNat 64 (k * 24)) .full s ∗
          SpqrByteVecOwn Block (outerBuf + BitVec.ofNat 64 (k * 24)) .full (s.vec.flatMap Pt.serialize) ∗ R)
        (by simp at hk16; omega)
        (fun b hb => hmax b (by simp [hb]))
        (by rw [hcostP] at hphys; omega) (by rw [hcostS] at hslots; omega) ?_)
    refine VDec.IR.IRReaches.conseq ?_ hcont
    rw [hs_slice, hcostP, hcostS]
    simp only [List.map_cons, SpqrByteVecSliceOwn, slot_off24_next, Nat.sub_sub]
    sep_perm

set_option maxHeartbeats 400000 in
/-- Atom-level `AbiCallOk` for `PolyDecoder::into_pb` (`polyDecoderIntoPbAtom`). -/
theorem poly_decoder_into_pb_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (outPtr selfPtr : BitVec 64)
    (dec : PolyDecoder) (physAvail slotsAvail allocSN deallocSN : Nat)
    (h384 : 384 ≤ maxReq)
    (hpl : DecIntoPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderIntoPbAtom pl)
    (hcode_drop : ctx ⊢ CodeAtomLoaded dropGlueSortedSet16Atom pl)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ phys slots : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (unifiedRdlAllocSpec Heap Block maxReq allocPhys allocSlots phys slots allocSN))
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (unifiedRdlDeallocNoRefundSpec Heap Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr polyDecoderIntoPbAtom.id) ctx
      (polyDecoderIntoPbUnifiedSpec Heap Block maxReq allocPhys allocSlots
        outPtr selfPtr dec physAvail slotsAvail allocSN deallocSN) := by
  let mcs := max allocSN (32 + deallocSN)
  let callees := decIntoPbCallees pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN
  have hcallees : VDec.Lift.CalleeAbiEnv onExit polyDecoderIntoPbAtom pl ctx mcs
      spqrPolyDecIntoPbMachCFG.symSigs callees :=
    calleeAbiEnv_5
      (calleeEntryOk_abi_atOffsets [0x3c, 0xb0] rfl
        (fun off hoff => hpl.ven_dec_into_pb off (by simp at hoff; rcases hoff with rfl | rfl <;> decide))
        (fun _ ⟨p, s, hs⟩ => ⟨_, hs, {}, Nat.le_max_left _ _, halloc_ok p s⟩))
      (calleeEntryOk_abi_atOffsets [0x30, 0xa4] rfl
        (fun off hoff => hpl.ven_dec_into_pb off (by simp at hoff; rcases hoff with rfl | rfl <;> decide))
        (fun _ hs => ⟨_, hs, {}, Nat.zero_le _, hshim_ok⟩))
      calleeEntryOk_data
      (calleeEntryOk_abi_target_atOffsets [0x15c] rfl
        (fun off hoff => hpl.ven_dec_into_pb off (by simp at hoff; subst hoff; decide))
        (fun _ ⟨bp, sets, p, s, hs⟩ =>
          ⟨drop16Spec Heap Block bp sets p s deallocSN, hs, {}, Nat.le_max_right _ _, by
            dsimp only [AtomSep.ObjLink.LinkPlacement.targetBase, drop16Spec]
            rw [BitVec.add_zero]
            exact drop_glue_sorted_set16_unified_atom_ok Heap Block bp sets p s deallocSN
              hpl.toSpqrDropPlacement hcode_drop hdealloc_ok⟩))
      calleeEntryOk_data
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca
    polyDecoderIntoPbAtom spqrPolyDecIntoPbMachCFG spqrPolyDecIntoPbHints spqrPolyDecIntoPbIR
    callees (polyDecoderIntoPbUnifiedSpec Heap Block maxReq allocPhys allocSlots
      outPtr selfPtr dec physAvail slotsAvail allocSN deallocSN) 2 0 mcs
    hcode spqrPolyDecIntoPb_decompiled spqrPolyDecIntoPb_all64 rfl rfl rfl rfl {} hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by omega))
  apply irFnOkAlloca_abi2
  intro ab a0 a1 _hab
  dsimp only [polyDecoderIntoPbUnifiedSpec, VDec.IR.allocasUninit, spqrPolyDecIntoPbIR]
  ir_pure_left ⟨hx0, hx1, hout_bnd, hmax, hphys, hslots⟩
  subst hx0 hx1
  refine VDec.IR.IRReaches.conseq (by sep_perm : _ ⊢
      PolyDecoderOwn Block a1 .full dec ∗ ptsToUninit a0 0x28 ∗
      Heap physAvail slotsAvail ∗ ptsToUninit (ab 0) 64 ∗ emp) ?_
  unfold PolyDecoderOwn
  ir_exists decPad
  ir_pure_left ⟨hself_bnd, hpts_len16, hptsNeeded64, hdecPad7⟩
  let isCompByte : BitVec 8 := if dec.isComplete then 1#8 else 0#8
  ir_enter; ir_steps
  ir_call rustNoAllocShimSpec
  · ir_steps
    ir_ualloc Heap, Block, maxReq, allocPhys, allocSlots, physAvail, slotsAvail, allocSN,
      (by
        simp only [show (BitVec.zeroExtend 64 (0x180#32 : BitVec 32)).toNat = 384 from rfl,
          show (BitVec.zeroExtend 64 (0x8#32 : BitVec 32)).toNat = 8 from rfl]
        exact ⟨by decide, h384, by decide, by decide, by omega, by omega⟩) with outerBuf
    ir_pure_left ⟨hne_out, hal16_out, _, hbnd_out⟩
    rw [show (BitVec.zeroExtend 64 (0x180#32 : BitVec 32)).toNat = 384 from rfl] at hbnd_out ⊢
    have hal8_out : outerBuf.toNat % 8 = 0 := by omega
    ir_steps
    ir_branch hcbz_out
    · exfalso; exact hne_out (by simpa using hcbz_out)
    · ir_enter
      have halloc_split : ptsToUninit (ab 0) 64 =
          (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 0x10#64) 8 ∗
            ptsToUninit (ab 0 + 0x18#64) 8 ∗ ptsToUninit (ab 0 + 0x20#64) 1 ∗
            ptsToUninit (ab 0 + 0x21#64) 7 ∗ ptsToUninit (ab 0 + 0x28#64) 24) := by
        have h1 : ptsToUninit (ab 0) 64 = ptsToUninit (ab 0) (16 + 48) := rfl
        have h2 : ptsToUninit (ab 0 + 0x10#64) 48 = ptsToUninit (ab 0 + 0x10#64) (8 + 40) := rfl
        have h3 : ptsToUninit (ab 0 + 0x18#64) 40 = ptsToUninit (ab 0 + 0x18#64) (8 + 32) := rfl
        have h4 : ptsToUninit (ab 0 + 0x20#64) 32 = ptsToUninit (ab 0 + 0x20#64) (1 + 31) := rfl
        have h5 : ptsToUninit (ab 0 + 0x21#64) 31 = ptsToUninit (ab 0 + 0x21#64) (7 + 24) := rfl
        rw [h1, ptsToUninit_add (by decide), show BitVec.ofNat 64 16 = 0x10#64 from rfl,
          h2, ptsToUninit_add (by decide),
          show ab 0 + 0x10#64 + BitVec.ofNat 64 8 = ab 0 + 0x18#64 by rw [BitVec.add_assoc]; rfl,
          h3, ptsToUninit_add (by decide),
          show ab 0 + 0x18#64 + BitVec.ofNat 64 8 = ab 0 + 0x20#64 by rw [BitVec.add_assoc]; rfl,
          h4, ptsToUninit_add (by decide),
          show ab 0 + 0x20#64 + BitVec.ofNat 64 1 = ab 0 + 0x21#64 by rw [BitVec.add_assoc]; rfl,
          h5, ptsToUninit_add (by decide),
          show ab 0 + 0x21#64 + BitVec.ofNat 64 7 = ab 0 + 0x28#64 by rw [BitVec.add_assoc]; rfl]
      ir_sep_rw [halloc_split]
      ir_steps
      obtain ⟨s0, rest15, hpts_cons⟩ : ∃ s0 rest15, dec.pts = s0 :: rest15 := by
        cases h : dec.pts with
        | nil => simp [h] at hpts_len16
        | cons x xs => exact ⟨x, xs, rfl⟩
      have hrest15_len : 0 + rest15.length + 1 = 16 := by
        rw [hpts_cons, List.length_cons] at hpts_len16; omega
      have hpair0 :
          (ptsToU64 (ab 0) .full 16#64 ∗ ptsToU64 (ab 0 + 8#64) .full outerBuf) =
          ptsTo (ab 0) .full (leBytes64 16#64 ++ leBytes64 outerBuf) := by
        unfold ptsToU64; rw [ptsTo_append (by simp)]; rfl
      refine VDec.IR.IRReaches.conseq ?_
        (outer_bucket_loop_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN
          a1 a0 outerBuf hbnd_out rest15 s0 0
          (physAvail - allocPhys 384) (slotsAvail - allocSlots 384)
          (ptsToU64 (ab 0 + 0x18#64) .full
              (((BitVec.ofNat 64 dec.ptsNeeded).truncate 32).zeroExtend 64 |||
                ((BitVec.zeroExtend 64 (0x10#32 : BitVec 32)) <<< (32 : Nat))) ∗
            ptsToU8 (ab 0 + 0x20#64) .full isCompByte ∗
            ptsToUninit (ab 0 + 0x21#64) 7 ∗
            ptsToUninit a0 0x28 ∗
            ptsToU64 (a1 + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
            ptsToU8 (a1 + 0x188#64) .full isCompByte ∗
            ptsTo (a1 + 0x189#64) .full decPad ∗
            Block outerBuf 384)
          hrest15_len (by rwa [← hpts_cons])
          (by rw [← hpts_cons]; omega) (by rw [← hpts_cons]; omega) ?_)
      · dsimp only [isCompByte]
        simp only [Nat.zero_mul, BitVec.add_zero, show (rest15.length + 1) * 24 = 384 by omega,
          show BitVec.zeroExtend 64 (0x10#32 : BitVec 32) = 16#64 from rfl,
          show (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (if dec.isComplete then 1#8 else 0#8)))) =
            (if dec.isComplete then 1#8 else 0#8) by bv_solve,
          ← hpts_cons, ← hpair0]
        sep_perm
      · ir_enter
        ir_materialize_uninit (ab 0 + 0x21#64) pad7 hpad7
        obtain ⟨wTail, hwTail⟩ := leBytes64_u8_pad7 isCompByte pad7 hpad7
        have hpts32 : (((BitVec.ofNat 64 dec.ptsNeeded).truncate 32).zeroExtend 64 |||
            ((BitVec.zeroExtend 64 (0x10#32 : BitVec 32)) <<< (32 : Nat))) =
            ((16#32 : BitVec 32) ++ BitVec.ofNat 32 dec.ptsNeeded) := by
          have : (BitVec.ofNat 64 dec.ptsNeeded).truncate 32 = BitVec.ofNat 32 dec.ptsNeeded := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
          rw [this]; bv_solve
        let q0Val : BitVec 128 := outerBuf ++ 16#64
        let q1Val : BitVec 128 := ((16#32 : BitVec 32) ++ BitVec.ofNat 32 dec.ptsNeeded) ++ 16#64
        have hsp_hdr32 :
            (ptsTo (ab 0) .full (leBytes64 16#64 ++ leBytes64 outerBuf) ∗
              ptsToU64 (ab 0 + 0x10#64) .full 16#64 ∗
              ptsToU64 (ab 0 + 0x18#64) .full ((16#32 : BitVec 32) ++ BitVec.ofNat 32 dec.ptsNeeded)) =
            ptsTo (ab 0) .full (leBytes128 q0Val ++ leBytes128 q1Val) := by
          symm; dsimp only [q0Val, q1Val]
          rw [leBytes128_pair64, leBytes128_pair64, ptsTo_append (by simp),
            show (leBytes64 16#64 ++ leBytes64 outerBuf).length = 16 from rfl,
            show BitVec.ofNat 64 16 = 0x10#64 from rfl]
          congr 1; unfold ptsToU64
          rw [ptsTo_append (by simp), show (leBytes64 16#64).length = 8 from rfl, BitVec.add_assoc]; rfl
        have hsp_tail8 :
            (ptsToU8 (ab 0 + 0x20#64) .full isCompByte ∗ ptsTo (ab 0 + 0x21#64) .full pad7) =
            ptsToU64 (ab 0 + 0x20#64) .full wTail := by
          unfold ptsToU64 ptsToU8; rw [← hwTail]
          change _ = ptsTo (ab 0 + 0x20#64) .full ([isCompByte] ++ pad7)
          rw [ptsTo_append (by rw [List.length_singleton, hpad7]; decide), List.length_singleton, BitVec.add_assoc]; rfl
        have hout_split : ptsToUninit a0 0x28 = (ptsToUninit a0 32 ∗ ptsToUninit (a0 + 0x20#64) 8) := by
          rw [show (0x28 : Nat) = 32 + 8 from rfl, ptsToUninit_add (by decide)]
        rw [hpts32, ← hpts_cons]
        simp only [Nat.sub_sub]
        ir_sep_rw [hsp_hdr32]; ir_sep_rw [hsp_tail8]; ir_sep_rw [hout_split]
        ir_steps
        rw [show a1 + BitVec.ofNat 64 (0 * 24) = a1 by simp]
        ir_call (drop16Spec Heap Block a1 dec.pts
          (physAvail - (allocPhys 384 + intoPbCostGen allocPhys (decIntoPbReqs dec.pts)))
          (slotsAvail - (allocSlots 384 + intoPbCostGen allocSlots (decIntoPbReqs dec.pts))) deallocSN)
        · have hab_rec :
              (ptsTo (ab 0) .full (leBytes128 q0Val ++ leBytes128 q1Val) ∗
                ptsToU64 (ab 0 + 0x20#64) .full wTail ∗ ptsToUninit (ab 0 + 0x28#64) 24) ⊢
              |==> ptsToUninit (ab 0) 64 := by
            have h1 : (ptsToU64 (ab 0 + 0x20#64) .full wTail ∗ ptsToUninit (ab 0 + 0x28#64) 24) ⊢
                |==> ptsToUninit (ab 0 + 0x20#64) 32 := by
              refine Entails.trans (Entails.trans
                (sepConj_mono_left _ (ptsTo_uninit_of_full _ _))
                (Entails.trans (sepConj_mono_right _ (bupd_intro _)) (bupd_sepConj _ _))) (bupd_mono ?_)
              have hl : ptsToUninit (ab 0 + 0x20#64) 32 = ptsToUninit (ab 0 + 0x20#64) (8 + 24) := rfl
              rw [show (leBytes64 wTail).length = 8 from rfl, hl, ptsToUninit_add (by decide),
                show ab 0 + 0x20#64 + BitVec.ofNat 64 8 = ab 0 + 0x28#64 by rw [BitVec.add_assoc]; rfl]
              exact Entails.rfl
            refine Entails.trans (Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full _ _))
              (Entails.trans (sepConj_mono_right _ h1) (bupd_sepConj _ _))) (bupd_mono ?_)
            have hl : ptsToUninit (ab 0) 64 = ptsToUninit (ab 0) (32 + 32) := rfl
            rw [show (leBytes128 q0Val ++ leBytes128 q1Val).length = 32 from rfl, hl, ptsToUninit_add (by decide)]
            exact Entails.rfl
          have hself_tail16 :
              (ptsToU64 (a1 + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
                ptsToU8 (a1 + 0x188#64) .full isCompByte ∗
                ptsTo (a1 + 0x189#64) .full decPad) ⊢
              |==> ptsToUninit (a1 + 0x180#64) 16 := by
            obtain ⟨wDecTail, hwDecTail⟩ := leBytes64_u8_pad7 isCompByte decPad hdecPad7
            have h8 : (ptsToU8 (a1 + 0x188#64) .full isCompByte ∗ ptsTo (a1 + 0x189#64) .full decPad) =
                ptsToU64 (a1 + 0x188#64) .full wDecTail := by
              unfold ptsToU64 ptsToU8; rw [← hwDecTail]
              change _ = ptsTo (a1 + 0x188#64) .full ([isCompByte] ++ decPad)
              rw [ptsTo_append (by rw [List.length_singleton, hdecPad7]; decide), List.length_singleton, BitVec.add_assoc]; rfl
            rw [h8]
            refine Entails.trans (Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full _ _))
              (Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full _ _)) (bupd_sepConj _ _))) (bupd_mono ?_)
            have hl : ptsToUninit (a1 + 0x180#64) 16 = ptsToUninit (a1 + 0x180#64) (8 + 8) := rfl
            rw [show (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded)).length = 8 from rfl,
              show (leBytes64 wDecTail).length = 8 from rfl, hl, ptsToUninit_add (by decide)]
            simp only [BitVec.add_assoc]; exact Entails.rfl
          have hproto_fold :
              (ptsTo a0 .full (leBytes128 q0Val) ∗
                ptsTo (a0 + 16#64) .full (leBytes128 q1Val) ∗
                ptsToU64 (a0 + 0x20#64) .full wTail ∗
                SpqrByteVecSliceOwn Block outerBuf .full (dec.pts.map (fun b => b.vec.flatMap Pt.serialize)) ∗
                Block outerBuf 384) ⊢
              ProtoPolyDecoderOwn Block a0 .full dec.intoPb := by
            have hh : (ptsTo a0 .full (leBytes128 q0Val) ∗ ptsTo (a0 + 16#64) .full (leBytes128 q1Val)) =
                (ptsToU64 a0 .full 16#64 ∗ ptsToU64 (a0 + 8#64) .full outerBuf ∗
                  ptsToU64 (a0 + 16#64) .full 16#64 ∗
                  ptsToU32 (a0 + 0x18#64) .full (BitVec.ofNat 32 dec.ptsNeeded) ∗
                  ptsToU32 (a0 + 0x1c#64) .full 16#32) := by
              dsimp only [q0Val, q1Val]
              rw [leBytes128_pair64, leBytes128_pair64, leBytes64_pair32]
              unfold ptsToU64 ptsToU32
              rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
              simp only [BitVec.add_assoc, sepConj_assoc]; rfl
            have ht : ptsToU64 (a0 + 0x20#64) .full wTail =
                (ptsToU8 (a0 + 0x20#64) .full isCompByte ∗ ptsTo (a0 + 0x21#64) .full pad7) := by
              unfold ptsToU64 ptsToU8; rw [← hwTail]
              change ptsTo (a0 + 0x20#64) .full ([isCompByte] ++ pad7) = _
              rw [ptsTo_append (by rw [List.length_singleton, hpad7]; decide), List.length_singleton, BitVec.add_assoc]; rfl
            rw [← sepConj_assoc, hh, ht]; unfold ProtoPolyDecoderOwn PolyDecoder.intoPb SpqrNestedByteVecOwn
            refine Entails.trans ?_ (sepExists_intro _ pad7)
            refine pure_sepConj_intro_left ⟨hout_bnd, hpad7⟩ ?_
            have hnested :
                (ptsToU64 a0 .full 16#64 ∗ ptsToU64 (a0 + 8#64) .full outerBuf ∗
                  ptsToU64 (a0 + 16#64) .full 16#64 ∗
                  SpqrByteVecSliceOwn Block outerBuf .full (dec.pts.map (fun b => b.vec.flatMap Pt.serialize)) ∗
                  Block outerBuf 384) ⊢
                (∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
                  ⌜a0.toNat + 24 ≤ 2 ^ 64 ∧ (dec.pts.map (fun s => s.vec.flatMap Pt.serialize)).length ≤ cap ∧
                    cap * 24 < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 24 ≤ 2 ^ 64⌝ ∗
                  ptsToU64 a0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (a0 + 8#64) .full bufPtr ∗
                  ptsToU64 (a0 + 16#64) .full (BitVec.ofNat 64 (dec.pts.map (fun s => s.vec.flatMap Pt.serialize)).length) ∗
                  (if cap = 0 then emp else SpqrByteVecSliceOwn Block bufPtr .full (dec.pts.map (fun s => s.vec.flatMap Pt.serialize)) ∗
                    (if AtomSep.Dfrac.full = .full then
                      ptsToUninit (bufPtr + BitVec.ofNat 64 ((dec.pts.map (fun s => s.vec.flatMap Pt.serialize)).length * 24))
                        ((cap - (dec.pts.map (fun s => s.vec.flatMap Pt.serialize)).length) * 24) ∗
                      Block bufPtr (cap * 24)
                    else emp))) := by
              refine Entails.trans ?_ (sepExists_intro _ 16)
              refine Entails.trans ?_ (sepExists_intro _ outerBuf)
              simp only [List.length_map, hpts_len16, show (16 : Nat) ≠ 0 by decide, ↓reduceIte,
                Nat.sub_self, Nat.zero_mul, show 16 * 24 = 384 from rfl, ptsToUninit_zero, emp_sepConj]
              exact pure_sepConj_intro_left ⟨by omega, Nat.le_refl 16, by decide, hne_out, hal8_out, hbnd_out⟩ (by sep_perm)
            dsimp only [isCompByte]; sep_rw [hnested]; sep_perm
          rw [List.take_left' (show (leBytes128 q0Val).length = 16 from rfl),
            List.drop_left' (show (leBytes128 q0Val).length = 16 from rfl),
            AtomSep.Pure.word128OfBytesLE_leBytes128, AtomSep.Pure.word128OfBytesLE_leBytes128]
          ir_sep_apply hab_rec
          ir_sep_apply hself_tail16
          rw [show outerBuf + BitVec.ofNat 64 (0 * 24) = outerBuf by simp]
          ir_sep_rw [show ptsTo a0 .full (leBytes128 q0Val ++ leBytes128 q1Val) =
            (ptsTo a0 .full (leBytes128 q0Val) ∗ ptsTo (a0 + 16#64) .full (leBytes128 q1Val)) by
            rw [ptsTo_append (by simp)]; rfl]
          ir_sep_apply hproto_fold
          dsimp only [VDec.IR.wpTerm, VDec.Lift.abiCallPost, polyDecoderIntoPbUnifiedSpec]
          rw [show ptsToUninit a1 0x190 = (ptsToUninit a1 384 ∗ ptsToUninit (a1 + 0x180#64) 16) from
            ptsToUninit_add (by decide : 384 + 16 ≤ 2 ^ 64)]
          exact VDec.IR.wpOps.nil (by dsimp only [VDec.IR.envGetList]; simp only []; sep_perm)
        · exact ⟨rfl, by omega, hpts_len16⟩
  · rfl

/-- `AllocIface`-parameterized `PolyDecoder::into_pb` contract. -/
theorem poly_decoder_into_pb_alloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : AllocIface onExit pl ctx) (outPtr selfPtr : BitVec 64)
    (dec : PolyDecoder) (physAvail slotsAvail : Nat)
    (h384 : 384 ≤ A.maxReq)
    (hpl : DecIntoPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderIntoPbAtom pl)
    (hcode_drop : ctx ⊢ CodeAtomLoaded dropGlueSortedSet16Atom pl)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec) :
    AbiCallOk onExit (pl.atomAddr polyDecoderIntoPbAtom.id) ctx
      (polyDecoderIntoPbUnifiedSpec A.Heap A.Block A.maxReq A.allocPhys A.allocSlots
        outPtr selfPtr dec physAvail slotsAvail A.allocStackNeed A.freeStackNeed) :=
  poly_decoder_into_pb_unified_atom_ok A.Heap A.Block A.maxReq A.allocPhys A.allocSlots
    outPtr selfPtr dec physAvail slotsAvail A.allocStackNeed A.freeStackNeed
    h384 hpl hcode hcode_drop hshim_ok A.alloc_ok A.dealloc_noRefund_ok

/-- Atom-level `AbiCallOk` for `PolyDecoder::into_pb` (`polyDecoderIntoPbAtom`). -/
theorem poly_decoder_into_pb_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr selfPtr : BitVec 64)
    (dec : PolyDecoder) (physAvail slotsAvail allocSN deallocSN : Nat)
    (hpl : DecIntoPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderIntoPbAtom pl)
    (hcode_drop : ctx ⊢ CodeAtomLoaded dropGlueSortedSet16Atom pl)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ phys slots : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block phys slots allocSN))
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr polyDecoderIntoPbAtom.id) ctx
      (polyDecoderIntoPbSpec m outPtr selfPtr dec physAvail slotsAvail allocSN deallocSN) := by
  have h := poly_decoder_into_pb_unified_atom_ok m.Heap m.Block MAX_MALLOC_REQ
    mallocPhysCost mallocSlotsCost outPtr selfPtr dec physAvail slotsAvail allocSN deallocSN
    (by dsimp [MAX_MALLOC_REQ]; decide) hpl hcode hcode_drop hshim_ok halloc_ok
    (dealloc_noRefund_of_mallocng m hdealloc_ok)
  refine AbiCallOk.conseq
    (spec := polyDecoderIntoPbUnifiedSpec m.Heap m.Block MAX_MALLOC_REQ
      mallocPhysCost mallocSlotsCost outPtr selfPtr dec physAvail slotsAvail allocSN deallocSN)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_) h
  · dsimp only [polyDecoderIntoPbSpec, polyDecoderIntoPbUnifiedSpec]
    rw [intoPbPhysCost_eq_gen, intoPbSlotsCost_eq_gen]; exact Entails.rfl
  · dsimp only [polyDecoderIntoPbSpec, polyDecoderIntoPbUnifiedSpec]
    rw [intoPbPhysCost_eq_gen, intoPbSlotsCost_eq_gen]; exact Entails.rfl

end LibsignalBinary.Proofs.Spqr.PolyCodecDecIntoPb
