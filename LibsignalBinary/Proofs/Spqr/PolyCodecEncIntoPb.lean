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
public import LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.PolyDropBase
import LibsignalBinary.Proofs.Spqr.PolyDrop16
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.SpqrPolyEncIntoPbDecomp

/-!
# SPQR v1.6.0 `PolyEncoder::into_pb` (`LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPb`)

Proves the `0-sorry` `AbiCallOk` contract for `spqr::encoding::polynomial::PolyEncoder::into_pb`
(`polyEncoderIntoPbAtom`) via `ProofLib.VDec` (`GeneratedLean.VDec.SpqrPolyEncIntoPbDecomp`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPb

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Entails
  emp ptsTo ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc emp_sepConj sepConj_mono_left sepConj_mono_right
  sepExists_intro pure_sepConj_intro_left bupd_mono bupd_sepConj bupd_intro pers_dup
  ptsTo_append ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec
)
open CryptoVerification.LibsignalSpqrV1 (GF16 Poly Point PolyEncoder)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  AllocIface unifiedRdlAllocSpec unifiedRdlDeallocNoRefundSpec
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrFlatVecOwn SpqrByteVecOwn SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  gf16ListLeBytes gf16ListLeBytes_length PolyEncoderOwn ProtoPolyEncoderOwn
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  polyEncoderIntoPbAtom dropGluePoly16Atom gf16ListLeBytes_nil gf16ListLeBytes_cons
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (
  pair_u32_pad4_to_uninit8 dealloc_noRefund_of_mallocng
)
open LibsignalBinary.Proofs.Spqr.PolyDrop16 (
  dropGlueFlat16UnifiedSpec drop_glue_poly16_unified_atom_ok
)
open LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase (
  intoPbCostGen intoPbPhysCost intoPbSlotsCost intoPbPhysCost_eq_gen intoPbSlotsCost_eq_gen
  leBytes128_pair64 leBytes64_u32_pad4 bv_lsl1_eq bv_lsl1_toNat slot_off24_next
  outer_split24 outer_slot_bnd24 k_succ_eq flatMap_u16ToBeBytes_length
)
open LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbBase (
  encIntoPbReqs EncIntoPbPlacement Gf16VecSliceOwn gf16SerializeBe
  polySliceOwn_eq_gf16VecSliceOwn pointSliceOwn_eq_gf16VecSliceOwn
  flatVecSliceOwn_eq_gf16VecSliceOwn leBytes16_rev16_w32_raw_eq
)
open LibsignalBinary.Generated.Spqr (cst16_off190Atom)
open GeneratedLean.VDec.SpqrPolyEncIntoPbDecomp (
  spqrPolyEncIntoPbMachCFG spqrPolyEncIntoPbHints spqrPolyEncIntoPbIR
  spqrPolyEncIntoPb_decompiled spqrPolyEncIntoPb_all64
)
open VDec.IR (CalleeEnv IRReaches Val)
open VDec.Lift (
  calleeEnvOfList calleeAbiEnv_6 calleeEntryOk_abi_atOffsets calleeEntryOk_abi_target_atOffsets
  calleeEntryOk_data abiCallSpec irFnOkAllocaCtx_abi2
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_ctx
)

export LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbBase (
  encIntoPbReqs EncIntoPbPlacement
)

/-! ## 1. Top-Level `PolyEncoder::into_pb` Contract (`polyEncoderIntoPbAtom`) -/

/-- Parametric AAPCS64/Rust contract for `PolyEncoder::into_pb(self) -> pqrpb::PolynomialEncoder`
(`polyEncoderIntoPbAtom`): `rb.x0 = outPtr`, `rb.x1 = selfPtr`. -/
@[expose] def polyEncoderIntoPbUnifiedSpec
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (outPtr selfPtr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail allocSN deallocSN : Nat) : AbiSpec where
  stackNeed := 224 + max allocSN (32 + deallocSN)
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧
      outPtr.toNat + 0x38 ≤ 2 ^ 64 ∧
      (∀ r ∈ encIntoPbReqs enc, r ≤ maxReq) ∧
      2 * allocPhys 384 + intoPbCostGen allocPhys (encIntoPbReqs enc) ≤ physAvail ∧
      2 * allocSlots 384 + intoPbCostGen allocSlots (encIntoPbReqs enc) ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x38 ∗
    PolyEncoderOwn Block selfPtr .full enc ∗
    Heap physAvail slotsAvail
  post := fun _ _ =>
    ProtoPolyEncoderOwn Block outPtr .full enc.intoPb ∗
    ptsToUninit selfPtr 0x190 ∗
    Heap (physAvail - (2 * allocPhys 384 + intoPbCostGen allocPhys (encIntoPbReqs enc)))
      (slotsAvail - (2 * allocSlots 384 + intoPbCostGen allocSlots (encIntoPbReqs enc)))

/-- AAPCS64/Rust contract for `PolyEncoder::into_pb(self) -> pqrpb::PolynomialEncoder`
(`polyEncoderIntoPbAtom`): `rb.x0 = outPtr`, `rb.x1 = selfPtr`. -/
@[expose] def polyEncoderIntoPbSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr selfPtr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail allocSN deallocSN : Nat) : AbiSpec where
  stackNeed := 224 + max allocSN (32 + deallocSN)
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧
      outPtr.toNat + 0x38 ≤ 2 ^ 64 ∧
      (∀ r ∈ encIntoPbReqs enc, r ≤ MAX_MALLOC_REQ) ∧
      2 * mallocPhysCost 384 + intoPbPhysCost (encIntoPbReqs enc) ≤ physAvail ∧
      2 * mallocSlotsCost 384 + intoPbSlotsCost (encIntoPbReqs enc) ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x38 ∗
    PolyEncoderOwn m.Block selfPtr .full enc ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ProtoPolyEncoderOwn m.Block outPtr .full enc.intoPb ∗
    ptsToUninit selfPtr 0x190 ∗
    m.Heap (physAvail - (2 * mallocPhysCost 384 + intoPbPhysCost (encIntoPbReqs enc)))
      (slotsAvail - (2 * mallocSlotsCost 384 + intoPbSlotsCost (encIntoPbReqs enc)))

#derive_abi_frames polyEncoderIntoPbSpec

/-! ## 2. Shared VDec Helpers, Callees, & Epilogue (Block 28) -/

private def encIntoPbCallees (pl : LinkPlacement)
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (allocSN deallocSN : Nat) : CalleeEnv :=
  calleeEnvOfList pl spqrPolyEncIntoPbMachCFG.symSigs [
    fun s => ∃ phys slots, s = abiCallSpec 2 1 (unifiedRdlAllocSpec Heap Block maxReq allocPhys allocSlots phys slots allocSN),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun _ => False,
    fun s => ∃ bp bss phys slots, s = abiCallSpec 1 0 (dropGlueFlat16UnifiedSpec Heap Block 2 bp bss phys slots deallocSN),
    fun _ => False,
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

private theorem gf16_off_add2 (base : BitVec 64) (j : Nat) :
    base + BitVec.ofNat 64 (j * 2) + 2#64 = base + BitVec.ofNat 64 ((j + 1) * 2) := by
  rw [BitVec.add_assoc, show (j + 1) * 2 = j * 2 + 2 by omega, BitVec.ofNat_add]

private theorem leBytes16_rev16_ir (g : GF16) :
    leBytes16 ((Arm64.rev16_64
      ((((g.value.zeroExtend 32).zeroExtend 64).truncate 32).zeroExtend 64)).truncate 16) =
      CryptoVerification.LibsignalSpqrV1.u16ToBeBytes g.value := by
  have h := leBytes16_rev16_w32_raw_eq g
  have heq : (Arm64.rev16_64
      ((((g.value.zeroExtend 32).zeroExtend 64).truncate 32).zeroExtend 64)).truncate 16 =
      ((((Arm64.rev16_64 (((g.value.zeroExtend 64).truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64).truncate 16) := by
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

private theorem fold_nested_cap16 (Block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (vecs : List (List (BitVec 8)))
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle16 : vecs.length ≤ 16)
    (hne : bufPtr ≠ 0#64) (hal8 : bufPtr.toNat % 8 = 0)
    (hbnd : bufPtr.toNat + 384 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full 16#64 ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 vecs.length) ∗
      SpqrByteVecSliceOwn Block bufPtr .full vecs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((16 - vecs.length) * 24) ∗
      Block bufPtr 384) ⊢
      SpqrNestedByteVecOwn Block hdrPtr .full vecs := by
  unfold SpqrNestedByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ 16)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [show (16 : Nat) ≠ 0 by decide, ↓reduceIte, show 16 * 24 = 384 from rfl]
  exact pure_sepConj_intro_left ⟨hhdr, hle16, by decide, hne, hal8, hbnd⟩ (by sep_perm)

private theorem pair64_eq (p w0 w1 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1) = ptsTo p .full (leBytes64 w0 ++ leBytes64 w1) := by
  unfold ptsToU64; rw [ptsTo_append (by simp)]; rfl

private theorem reclaim_q_u64 (p : BitVec 64) (q : BitVec 128) (w : BitVec 64) :
    (ptsTo p .full (leBytes128 q) ∗ ptsToU64 (p + 16#64) .full w) ⊢ |==> ptsToUninit p 24 := by
  refine Entails.trans (Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full _ _))
    (Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full _ _)) (bupd_sepConj _ _))) (bupd_mono ?_)
  have h24 : ptsToUninit p 24 = ptsToUninit p (16 + 8) := rfl
  rw [show (leBytes128 q).length = 16 from rfl, show (leBytes64 w).length = 8 from rfl,
    h24, ptsToUninit_add (by decide)]
  exact Entails.rfl

private theorem split_uninit24 (p : BitVec 64) :
    ptsToUninit p 24 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8) := by
  have h24 : ptsToUninit p 24 = ptsToUninit p (16 + 8) := rfl
  rw [h24, ptsToUninit_add (by decide)]

private theorem enc_epilogue_ir {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat)
    {ab : VDec.IR.AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    (outPtr selfPtr bufPts bufPolys : BitVec 64) (disc idx : BitVec 32)
    (pad0 pad1 : List (BitVec 8)) (srcXss : List (List GF16))
    (pbPts pbPolys : List (List (BitVec 8))) (postPhys postSlots : Nat)
    (hout_bnd : outPtr.toNat + 0x38 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hpad0 : pad0.length = 4) (hpad1 : pad1.length = 4)
    (hsrc_len16 : srcXss.length = 16) (hpts_le : pbPts.length ≤ 16) (hpolys_le : pbPolys.length ≤ 16)
    (hne_pts : bufPts ≠ 0#64) (hal8_pts : bufPts.toNat % 8 = 0) (hbnd_pts : bufPts.toNat + 384 ≤ 2 ^ 64)
    (hne_polys : bufPolys ≠ 0#64) (hal8_polys : bufPolys.toNat % 8 = 0) (hbnd_polys : bufPolys.toNat + 384 ≤ 2 ^ 64) :
    IRReaches spqrPolyEncIntoPbIR
      (encIntoPbCallees pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN)
      ab (fun rv => (match rv with
        | [] => ProtoPolyEncoderOwn Block outPtr .full { idx := idx, pts := pbPts, polys := pbPolys } ∗
            ptsToUninit selfPtr 0x190 ∗ Heap postPhys postSlots
        | _ => ⌜False⌝) ∗ ptsToUninit (ab 0) 128 ∗ emp)
      28 [.i64 selfPtr, .i64 outPtr]
      (ptsToU64 (ab 0) .full 16#64 ∗ ptsToU64 (ab 0 + 8#64) .full bufPts ∗
        ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 pbPts.length) ∗
        ptsToU64 (ab 0 + 0x18#64) .full 16#64 ∗
        ptsToU64 (ab 0 + 0x20#64) .full bufPolys ∗
        ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 pbPolys.length) ∗
        ptsToU32 (ab 0 + 0x30#64) .full idx ∗ ptsToUninit (ab 0 + 0x34#64) 4 ∗
        ptsToUninit (ab 0 + 0x38#64) 72 ∗
        ptsToUninit outPtr 0x38 ∗
        ptsToU32 selfPtr .full disc ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
        Gf16VecSliceOwn Block (selfPtr + 8#64) srcXss ∗
        ptsToU32 (selfPtr + 0x188#64) .full idx ∗ ptsTo (selfPtr + 0x18c#64) .full pad1 ∗
        SpqrByteVecSliceOwn Block bufPts .full pbPts ∗
        ptsToUninit (bufPts + BitVec.ofNat 64 (pbPts.length * 24)) ((16 - pbPts.length) * 24) ∗
        Block bufPts 384 ∗
        SpqrByteVecSliceOwn Block bufPolys .full pbPolys ∗
        ptsToUninit (bufPolys + BitVec.ofNat 64 (pbPolys.length * 24)) ((16 - pbPolys.length) * 24) ∗
        Block bufPolys 384 ∗
        Heap postPhys postSlots)
      tailPost := by
  ir_enter
  ir_materialize_uninit (ab 0 + 0x34#64) pad4 hpad4
  obtain ⟨wTail, hwTail⟩ := leBytes64_u32_pad4 idx pad4 hpad4
  let q0 : BitVec 128 := bufPts ++ 16#64
  let q1 : BitVec 128 := 16#64 ++ BitVec.ofNat 64 pbPts.length
  let q2 : BitVec 128 := BitVec.ofNat 64 pbPolys.length ++ bufPolys
  have hsp32 : (ptsToU64 (ab 0) .full 16#64 ∗ ptsToU64 (ab 0 + 8#64) .full bufPts ∗
      ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 pbPts.length) ∗ ptsToU64 (ab 0 + 0x18#64) .full 16#64) =
      ptsTo (ab 0) .full (leBytes128 q0 ++ leBytes128 q1) := by
    symm; dsimp only [q0, q1]; rw [leBytes128_pair64, leBytes128_pair64, ptsTo_append (by simp),
      show (leBytes64 16#64 ++ leBytes64 bufPts).length = 16 from rfl,
      show BitVec.ofNat 64 16 = 0x10#64 from rfl, ← pair64_eq, ← pair64_eq]
    simp only [BitVec.add_assoc, sepConj_assoc]; rfl
  have hsp16 : (ptsToU64 (ab 0 + 0x20#64) .full bufPolys ∗
      ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 pbPolys.length)) =
      ptsTo (ab 0 + 0x20#64) .full (leBytes128 q2) := by
    dsimp only [q2]; rw [leBytes128_pair64, ← pair64_eq]; simp only [BitVec.add_assoc]; rfl
  have hsp8 : (ptsToU32 (ab 0 + 0x30#64) .full idx ∗ ptsTo (ab 0 + 0x34#64) .full pad4) =
      ptsToU64 (ab 0 + 0x30#64) .full wTail := by
    unfold ptsToU64 ptsToU32; rw [← hwTail, ptsTo_append (by rw [show (leBytes32 idx).length = 4 from rfl, hpad4]; decide),
      show (leBytes32 idx).length = 4 from rfl, BitVec.add_assoc]; rfl
  have hout_split : ptsToUninit outPtr 0x38 =
      (ptsToUninit outPtr 32 ∗ ptsToUninit (outPtr + 0x20#64) 16 ∗ ptsToUninit (outPtr + 0x30#64) 8) := by
    have h1 : ptsToUninit outPtr 0x38 = ptsToUninit outPtr (32 + 24) := rfl
    have h2 : ptsToUninit (outPtr + 0x20#64) 24 = ptsToUninit (outPtr + 0x20#64) (16 + 8) := rfl
    rw [h1, ptsToUninit_add (by decide), show BitVec.ofNat 64 32 = 0x20#64 from rfl,
      h2, ptsToUninit_add (by decide),
      show outPtr + 0x20#64 + BitVec.ofNat 64 16 = outPtr + 0x30#64 by rw [BitVec.add_assoc]; rfl]
  ir_sep_rw [hsp32]; ir_sep_rw [hsp16]; ir_sep_rw [hsp8]; ir_sep_rw [hout_split]
  ir_sep_rw [(flatVecSliceOwn_eq_gf16VecSliceOwn Block (selfPtr + 8#64) srcXss).symm]
  ir_steps
  ir_call (dropGlueFlat16UnifiedSpec Heap Block 2 (selfPtr + 8#64) (srcXss.map gf16ListLeBytes) postPhys postSlots deallocSN)
  · rw [List.take_left' (show (leBytes128 q0).length = 16 from rfl),
      List.drop_left' (show (leBytes128 q0).length = 16 from rfl),
      AtomSep.Pure.word128OfBytesLE_leBytes128, AtomSep.Pure.word128OfBytesLE_leBytes128,
      AtomSep.Pure.word128OfBytesLE_leBytes128]
    have hab_rec :
        (ptsTo (ab 0) .full (leBytes128 q0 ++ leBytes128 q1) ∗
          ptsTo (ab 0 + 0x20#64) .full (leBytes128 q2) ∗
          ptsToU64 (ab 0 + 0x30#64) .full wTail ∗ ptsToUninit (ab 0 + 0x38#64) 72) ⊢
        |==> ptsToUninit (ab 0) 128 := by
      have h3 : (ptsToU64 (ab 0 + 0x30#64) .full wTail ∗ ptsToUninit (ab 0 + 0x38#64) 72) ⊢
          |==> ptsToUninit (ab 0 + 0x30#64) 80 := by
        refine Entails.trans (Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full _ _))
          (Entails.trans (sepConj_mono_right _ (bupd_intro _)) (bupd_sepConj _ _))) (bupd_mono ?_)
        have hl : ptsToUninit (ab 0 + 0x30#64) 80 = ptsToUninit (ab 0 + 0x30#64) (8 + 72) := rfl
        rw [show (leBytes64 wTail).length = 8 from rfl, hl, ptsToUninit_add (by decide),
          show ab 0 + 0x30#64 + BitVec.ofNat 64 8 = ab 0 + 0x38#64 by rw [BitVec.add_assoc]; rfl]; exact Entails.rfl
      have h2 : (ptsTo (ab 0 + 0x20#64) .full (leBytes128 q2) ∗
          (ptsToU64 (ab 0 + 0x30#64) .full wTail ∗ ptsToUninit (ab 0 + 0x38#64) 72)) ⊢
          |==> ptsToUninit (ab 0 + 0x20#64) 96 := by
        refine Entails.trans (Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full _ _))
          (Entails.trans (sepConj_mono_right _ h3) (bupd_sepConj _ _))) (bupd_mono ?_)
        have hl : ptsToUninit (ab 0 + 0x20#64) 96 = ptsToUninit (ab 0 + 0x20#64) (16 + 80) := rfl
        rw [show (leBytes128 q2).length = 16 from rfl, hl, ptsToUninit_add (by decide),
          show ab 0 + 0x20#64 + BitVec.ofNat 64 16 = ab 0 + 0x30#64 by rw [BitVec.add_assoc]; rfl]; exact Entails.rfl
      refine Entails.trans (Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full _ _))
        (Entails.trans (sepConj_mono_right _ h2) (bupd_sepConj _ _))) (bupd_mono ?_)
      have hl : ptsToUninit (ab 0) 128 = ptsToUninit (ab 0) (32 + 96) := rfl
      rw [show (leBytes128 q0 ++ leBytes128 q1).length = 32 from rfl, hl, ptsToUninit_add (by decide)]; exact Entails.rfl
    have hself_rec :
        (ptsToU32 selfPtr .full disc ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
          ptsToUninit (selfPtr + 8#64) 384 ∗
          ptsToU32 (selfPtr + 0x188#64) .full idx ∗ ptsTo (selfPtr + 0x18c#64) .full pad1) ⊢
        |==> ptsToUninit selfPtr 0x190 := by
      have ha : (ptsToU32 selfPtr .full disc ∗ ptsTo (selfPtr + 4#64) .full pad0) ⊢ |==> ptsToUninit selfPtr 8 :=
        pair_u32_pad4_to_uninit8 selfPtr disc pad0 hpad0 (by omega)
      have hb : (ptsToU32 (selfPtr + 0x188#64) .full idx ∗ ptsTo (selfPtr + 0x18c#64) .full pad1) ⊢
          |==> ptsToUninit (selfPtr + 0x188#64) 8 := by
        simpa [BitVec.add_assoc] using pair_u32_pad4_to_uninit8 (selfPtr + 0x188#64) idx pad1 hpad1
          (by rw [BitVec.toNat_add, show (0x188#64 : BitVec 64).toNat = 392 from rfl,
                Nat.mod_eq_of_lt (by omega)]; omega)
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU32 selfPtr .full disc ∗ ptsTo (selfPtr + 4#64) .full pad0) ∗
        (ptsToUninit (selfPtr + 8#64) 384 ∗
          (ptsToU32 (selfPtr + 0x188#64) .full idx ∗ ptsTo (selfPtr + 0x18c#64) .full pad1))) ?_
      refine Entails.trans (sepConj_mono_left _ ha) (Entails.trans
        (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ (bupd_intro _))
          (Entails.trans (sepConj_mono_right _ hb) (bupd_sepConj _ _))))
        (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)))
      have h1 : ptsToUninit selfPtr 0x190 = ptsToUninit selfPtr (8 + 392) := rfl
      have h2 : ptsToUninit (selfPtr + 8#64) 392 = ptsToUninit (selfPtr + 8#64) (384 + 8) := rfl
      rw [h1, ptsToUninit_add (by decide), show BitVec.ofNat 64 8 = 8#64 from rfl,
        h2, ptsToUninit_add (by decide),
        show selfPtr + 8#64 + BitVec.ofNat 64 384 = selfPtr + 0x188#64 by rw [BitVec.add_assoc]; rfl]; exact Entails.rfl
    have hout_fold :
        (ptsTo outPtr .full (leBytes128 q0) ∗ ptsTo (outPtr + 16#64) .full (leBytes128 q1) ∗
          ptsTo (outPtr + 0x20#64) .full (leBytes128 q2) ∗ ptsToU64 (outPtr + 0x30#64) .full wTail ∗
          SpqrByteVecSliceOwn Block bufPts .full pbPts ∗
          ptsToUninit (bufPts + BitVec.ofNat 64 (pbPts.length * 24)) ((16 - pbPts.length) * 24) ∗
          Block bufPts 384 ∗
          SpqrByteVecSliceOwn Block bufPolys .full pbPolys ∗
          ptsToUninit (bufPolys + BitVec.ofNat 64 (pbPolys.length * 24)) ((16 - pbPolys.length) * 24) ∗
          Block bufPolys 384) ⊢
        ProtoPolyEncoderOwn Block outPtr .full { idx := idx, pts := pbPts, polys := pbPolys } := by
      have hq0 : ptsTo outPtr .full (leBytes128 q0) =
          (ptsToU64 outPtr .full 16#64 ∗ ptsToU64 (outPtr + 8#64) .full bufPts) := by
        dsimp only [q0]; rw [leBytes128_pair64, ← pair64_eq]
      have hq1 : ptsTo (outPtr + 16#64) .full (leBytes128 q1) =
          (ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 pbPts.length) ∗ ptsToU64 (outPtr + 0x18#64) .full 16#64) := by
        dsimp only [q1]; rw [leBytes128_pair64, ← pair64_eq]; simp only [BitVec.add_assoc]; rfl
      have hq2 : ptsTo (outPtr + 0x20#64) .full (leBytes128 q2) =
          (ptsToU64 (outPtr + 0x20#64) .full bufPolys ∗
            ptsToU64 (outPtr + 0x28#64) .full (BitVec.ofNat 64 pbPolys.length)) := by
        dsimp only [q2]; rw [leBytes128_pair64, ← pair64_eq]; simp only [BitVec.add_assoc]; rfl
      have ht : ptsToU64 (outPtr + 0x30#64) .full wTail =
          (ptsToU32 (outPtr + 0x30#64) .full idx ∗ ptsTo (outPtr + 0x34#64) .full pad4) := by
        unfold ptsToU64 ptsToU32; rw [← hwTail,
          ptsTo_append (by rw [show (leBytes32 idx).length = 4 from rfl, hpad4]; decide),
          show (leBytes32 idx).length = 4 from rfl, BitVec.add_assoc]; rfl
      rw [hq0, hq1, hq2, ht]; unfold ProtoPolyEncoderOwn
      refine Entails.trans ?_ (sepExists_intro _ pad4)
      refine pure_sepConj_intro_left ⟨hout_bnd, hpad4⟩ ?_
      have hnp := fold_nested_cap16 Block outPtr bufPts pbPts (by omega) hpts_le hne_pts hal8_pts hbnd_pts
      have hnq := fold_nested_cap16 Block (outPtr + 0x18#64) bufPolys pbPolys
        (by rw [BitVec.toNat_add, show (0x18#64 : BitVec 64).toNat = 24 from rfl,
              Nat.mod_eq_of_lt (by omega)]; omega)
        hpolys_le hne_polys hal8_polys hbnd_polys
      simp only [BitVec.add_assoc] at hnq
      sep_rw [hnp, hnq]; sep_perm
    ir_sep_rw [show ptsTo outPtr .full (leBytes128 q0 ++ leBytes128 q1) =
      (ptsTo outPtr .full (leBytes128 q0) ∗ ptsTo (outPtr + 16#64) .full (leBytes128 q1)) by
      rw [ptsTo_append (by simp)]; rfl]
    ir_sep_apply hab_rec; ir_sep_apply hself_rec; ir_sep_apply hout_fold
    exact VDec.IR.wpOps.nil (by dsimp only [VDec.IR.wpTerm, VDec.IR.envGetList]; sep_perm)
  · exact ⟨rfl, by rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega, by simp [hsrc_len16]⟩

/-! ## 3. Polys Arm Loops (Blocks 8→9→10→12, 5→…→14→4) -/

private theorem polys_inner_gf16_ir {callees : CalleeEnv} {ab : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (selfPtr outPtr baseSlicePtr srcBuf innerBuf : BitVec 64) (k : Nat) :
    ∀ (rest : List GF16) (g : GF16) (j : Nat) (R : SepProp),
      (j + rest.length + 1) * 2 < 2 ^ 63 →
      srcBuf.toNat + (j + rest.length + 1) * 2 ≤ 2 ^ 64 →
      innerBuf.toNat + (j + rest.length + 1) * 2 ≤ 2 ^ 64 →
      IRReaches spqrPolyEncIntoPbIR callees ab post 12
        [.i64 (BitVec.ofNat 64 k), .i64 24#64, .i64 selfPtr, .i64 outPtr, .i64 baseSlicePtr, .i64 1#64]
        (ptsTo (ab 0 + 0x68#64) .full
            (leBytes64 (BitVec.ofNat 64 ((j + rest.length + 1) * 2)) ++ leBytes64 innerBuf) ∗
          ptsToU64 (ab 0 + 0x78#64) .full (BitVec.ofNat 64 ((j + rest.length + 1) * 2)) ∗
          ptsTo (srcBuf + BitVec.ofNat 64 (j * 2)) .full (gf16ListLeBytes (g :: rest)) ∗
          ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full (gf16SerializeBe (g :: rest)) ∗ R)
        tailPost →
      IRReaches spqrPolyEncIntoPbIR callees ab post 8
        [.i64 (srcBuf + BitVec.ofNat 64 (j * 2)), .i64 (BitVec.ofNat 64 (j * 2)),
          .i64 (BitVec.ofNat 64 (rest.length + 1)), .i64 innerBuf,
          .i64 (BitVec.ofNat 64 k), .i64 24#64, .i64 selfPtr, .i64 outPtr, .i64 baseSlicePtr, .i64 1#64]
        (ptsTo (ab 0 + 0x68#64) .full
            (leBytes64 (BitVec.ofNat 64 ((j + rest.length + 1) * 2)) ++ leBytes64 innerBuf) ∗
          ptsToU64 (ab 0 + 0x78#64) .full (BitVec.ofNat 64 (j * 2)) ∗
          ptsTo (srcBuf + BitVec.ofNat 64 (j * 2)) .full (gf16ListLeBytes (g :: rest)) ∗
          ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 2)) ((rest.length + 1) * 2) ∗ R)
        tailPost := by
  intro rest
  induction rest with
  | nil =>
    intro g j R hlt63 hsrc_bnd hdst_bnd hcont
    simp only [List.length_nil, Nat.add_zero] at hlt63 hsrc_bnd hdst_bnd hcont ⊢
    have hsrc : ptsTo (srcBuf + BitVec.ofNat 64 (j * 2)) .full (gf16ListLeBytes [g]) =
        ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 2)) .full g.value := by
      rw [gf16ListLeBytes_cons, gf16ListLeBytes_nil, List.append_nil]; rfl
    have hnext2 : BitVec.ofNat 64 (j * 2) + 2#64 = BitVec.ofNat 64 ((j + 1) * 2) := by
      rw [show (j + 1) * 2 = j * 2 + 2 by omega, BitVec.ofNat_add]
    ir_enter; ir_sep_rw [hsrc]; ir_sep_rw [(pair64_eq (ab 0 + 0x68#64) (BitVec.ofNat 64 ((j + 1) * 2)) innerBuf).symm]
    simp only [Nat.zero_add, Nat.one_mul]; ir_steps
    ir_branch_bv hls
    · exfalso
      have hsub : BitVec.ofNat 64 ((j + 1) * 2) - BitVec.ofNat 64 (j * 2) = 2#64 := by
        rw [← hnext2, BitVec.add_comm, BitVec.add_sub_cancel]
      rw [hsub] at hls; exact absurd hls (by decide)
    · ir_enter; ir_steps
      ir_branch_bv hne
      · exfalso; exact absurd hne (by decide)
      · ir_enter
        refine VDec.IR.IRReaches.conseq ?_ hcont
        rw [← pair64_eq, hsrc, hnext2, show ptsToU16 (innerBuf + BitVec.ofNat 64 (j * 2)) .full _ =
          ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full (gf16SerializeBe [g]) by
          unfold ptsToU16 gf16SerializeBe; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          congr 1; exact leBytes16_rev16_ir g]
        sep_perm
  | cons g' rest' ih =>
    intro g j R hlt63 hsrc_bnd hdst_bnd hcont
    simp only [List.length_cons] at hlt63 hsrc_bnd hdst_bnd hcont ⊢
    have hidx : (j + 1) + rest'.length + 1 = j + (rest'.length + 1) + 1 := by omega
    have hsrc_split : ptsTo (srcBuf + BitVec.ofNat 64 (j * 2)) .full (gf16ListLeBytes (g :: g' :: rest')) =
        (ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 2)) .full g.value ∗
          ptsTo (srcBuf + BitVec.ofNat 64 ((j + 1) * 2)) .full (gf16ListLeBytes (g' :: rest'))) := by
      rw [gf16ListLeBytes_cons]
      have hl := gf16ListLeBytes_length (g' :: rest'); simp only [List.length_cons] at hl
      rw [ptsTo_append (by rw [show (leBytes16 g.value).length = 2 from rfl, hl]; omega),
        show (leBytes16 g.value).length = 2 from rfl, show BitVec.ofNat 64 2 = 2#64 from rfl, gf16_off_add2]; rfl
    have hdst_split : ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 2)) ((rest'.length + 1 + 1) * 2) =
        (ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 2)) 2 ∗
          ptsToUninit (innerBuf + BitVec.ofNat 64 ((j + 1) * 2)) ((rest'.length + 1) * 2)) := by
      rw [show (rest'.length + 1 + 1) * 2 = 2 + (rest'.length + 1) * 2 by omega,
        ptsToUninit_add (by omega : 2 + (rest'.length + 1) * 2 ≤ 2 ^ 64),
        show BitVec.ofNat 64 2 = 2#64 from rfl, gf16_off_add2]
    have hnext2 : BitVec.ofNat 64 (j * 2) + 2#64 = BitVec.ofNat 64 ((j + 1) * 2) := by
      rw [show (j + 1) * 2 = j * 2 + 2 by omega, BitVec.ofNat_add]
    have hsub1 : BitVec.ofNat 64 (rest'.length + 1 + 1) - 1#64 = BitVec.ofNat 64 (rest'.length + 1) := by
      rw [BitVec.ofNat_add, show BitVec.ofNat 64 1 = 1#64 from rfl, BitVec.add_sub_cancel]
    ir_enter; ir_sep_rw [hsrc_split]; ir_sep_rw [hdst_split]
    ir_sep_rw [(pair64_eq (ab 0 + 0x68#64) (BitVec.ofNat 64 ((j + (rest'.length + 1) + 1) * 2)) innerBuf).symm]
    ir_steps
    ir_branch_bv hls
    · exfalso
      have hsub : BitVec.ofNat 64 ((j + (rest'.length + 1) + 1) * 2) - BitVec.ofNat 64 (j * 2) =
          BitVec.ofNat 64 ((rest'.length + 2) * 2) := by
        rw [show (j + (rest'.length + 1) + 1) * 2 = j * 2 + (rest'.length + 2) * 2 by omega,
          BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 (j * 2)), BitVec.add_sub_cancel]
      rw [hsub] at hls
      simp only [decide_eq_true_eq, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : (rest'.length + 2) * 2 < 2 ^ 64)] at hls
      change (rest'.length + 2) * 2 ≤ 1 at hls; omega
    · ir_enter; ir_steps
      ir_branch_bv hne
      · simp only [gf16_off_add2, hnext2, hsub1]
        refine VDec.IR.IRReaches.conseq ?_
          (ih g' (j + 1)
            (ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 2)) .full g.value ∗
              ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full (CryptoVerification.LibsignalSpqrV1.u16ToBeBytes g.value) ∗ R)
            (by omega) (by omega) (by omega) ?_)
        · rw [hidx, ← pair64_eq, show ptsToU16 (innerBuf + BitVec.ofNat 64 (j * 2)) .full _ =
            ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full (CryptoVerification.LibsignalSpqrV1.u16ToBeBytes g.value) by
            unfold ptsToU16; congr 1; exact leBytes16_rev16_ir g]
          sep_perm
        · refine VDec.IR.IRReaches.conseq ?_ hcont
          have hdst_merge :
              (ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full (CryptoVerification.LibsignalSpqrV1.u16ToBeBytes g.value) ∗
                ptsTo (innerBuf + BitVec.ofNat 64 ((j + 1) * 2)) .full (gf16SerializeBe (g' :: rest'))) =
              ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full (gf16SerializeBe (g :: g' :: rest')) := by
            unfold gf16SerializeBe; rw [List.flatMap_cons (x := g)]
            have hl2 := flatMap_u16ToBeBytes_length (g' :: rest'); simp only [List.length_cons] at hl2
            rw [ptsTo_append (by rw [show (CryptoVerification.LibsignalSpqrV1.u16ToBeBytes g.value).length = 2 from rfl, hl2]; omega),
              show (CryptoVerification.LibsignalSpqrV1.u16ToBeBytes g.value).length = 2 from rfl,
              show BitVec.ofNat 64 2 = 2#64 from rfl, gf16_off_add2]
          rw [hidx, hsrc_split, ← hdst_merge]; sep_perm
      · exfalso; simp only [bne_eq_false_iff_eq] at hne
        have ht := congrArg BitVec.toNat hne
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rest'.length + 1 + 1 < 2 ^ 64)] at ht
        change rest'.length + 1 + 1 = 1 at ht; omega

private theorem polys_one_bucket_ir {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat)
    {ab : VDec.IR.AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (selfPtr outPtr baseSlicePtr bufPolys : BitVec 64)
    (hbnd_out : bufPolys.toNat + 384 ≤ 2 ^ 64)
    (xs : List GF16) (k phys slots : Nat) (R : SepProp)
    (hk : k < 16) (hmax : xs.length * 2 ≤ maxReq)
    (hphys : (if xs.length * 2 = 0 then 0 else allocPhys (xs.length * 2)) ≤ phys)
    (hslots : (if xs.length * 2 = 0 then 0 else allocSlots (xs.length * 2)) ≤ slots)
    (hcont :
      let phys' := phys - if xs.length * 2 = 0 then 0 else allocPhys (xs.length * 2)
      let slots' := slots - if xs.length * 2 = 0 then 0 else allocSlots (xs.length * 2)
      let Pnext :=
        ptsToU64 (ab 0 + 0x18#64) .full 16#64 ∗
        ptsToU64 (ab 0 + 0x20#64) .full bufPolys ∗
        ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 (k + 1)) ∗
        ptsToUninit (ab 0 + 0x50#64) 48 ∗
        SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
        SpqrByteVecOwn Block (bufPolys + BitVec.ofNat 64 (k * 24)) .full (gf16SerializeBe xs) ∗
        Heap phys' slots' ∗ R
      if k + 1 = 16 then
        IRReaches spqrPolyEncIntoPbIR
          (encIntoPbCallees pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN)
          ab post 28 [.i64 selfPtr, .i64 outPtr] Pnext tailPost
      else
        IRReaches spqrPolyEncIntoPbIR
          (encIntoPbCallees pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN)
          ab post 5 [.i64 (BitVec.ofNat 64 (k + 1)), .i64 24#64, .i64 baseSlicePtr, .i64 1#64,
            .i64 (BitVec.ofNat 64 (k + 1)), .i64 selfPtr, .i64 outPtr]
          Pnext tailPost) :
    IRReaches spqrPolyEncIntoPbIR
      (encIntoPbCallees pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN)
      ab post 5 [.i64 (BitVec.ofNat 64 k), .i64 24#64, .i64 baseSlicePtr, .i64 1#64,
        .i64 (BitVec.ofNat 64 k), .i64 selfPtr, .i64 outPtr]
      (ptsToU64 (ab 0 + 0x18#64) .full 16#64 ∗
        ptsToU64 (ab 0 + 0x20#64) .full bufPolys ∗
        ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 k) ∗
        ptsToUninit (ab 0 + 0x50#64) 48 ∗
        SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
        ptsToUninit (bufPolys + BitVec.ofNat 64 (k * 24)) 24 ∗
        Heap phys slots ∗ R)
      tailPost := by
  have hsplit48 : ptsToUninit (ab 0 + 0x50#64) 48 =
      (ptsToUninit (ab 0 + 0x50#64) 24 ∗ ptsToUninit (ab 0 + 0x68#64) 24) := by
    have h : ptsToUninit (ab 0 + 0x50#64) 48 = ptsToUninit (ab 0 + 0x50#64) (24 + 24) := rfl
    rw [h, ptsToUninit_add (by decide), show ab 0 + 0x50#64 + BitVec.ofNat 64 24 = ab 0 + 0x68#64 by rw [BitVec.add_assoc]; rfl]
  have hstep14 : ∀ (capB : Nat) (ptrB : BitVec 64) (phys' slots' : Nat) (R' : SepProp),
      ((ptsTo (bufPolys + BitVec.ofNat 64 (k * 24)) .full (leBytes128 (ptrB ++ BitVec.ofNat 64 capB)) ∗
        ptsToU64 (bufPolys + BitVec.ofNat 64 (k * 24) + 16#64) .full (BitVec.ofNat 64 (xs.length * 2)) ∗
        R') ⊢ SpqrByteVecOwn Block (bufPolys + BitVec.ofNat 64 (k * 24)) .full (gf16SerializeBe xs)) →
      phys' = phys - (if xs.length * 2 = 0 then 0 else allocPhys (xs.length * 2)) →
      slots' = slots - (if xs.length * 2 = 0 then 0 else allocSlots (xs.length * 2)) →
      IRReaches spqrPolyEncIntoPbIR
        (encIntoPbCallees pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN)
        ab post 14 [.i64 (BitVec.ofNat 64 k), .i64 (BitVec.ofNat 64 k), .i64 24#64,
          .i64 selfPtr, .i64 outPtr, .i64 baseSlicePtr, .i64 1#64]
        (ptsToU64 (ab 0 + 0x18#64) .full 16#64 ∗ ptsToU64 (ab 0 + 0x20#64) .full bufPolys ∗
          ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 k) ∗
          ptsToUninit (ab 0 + 0x50#64) 24 ∗
          ptsTo (ab 0 + 0x68#64) .full (leBytes64 (BitVec.ofNat 64 capB) ++ leBytes64 ptrB) ∗
          ptsToU64 (ab 0 + 0x78#64) .full (BitVec.ofNat 64 (xs.length * 2)) ∗
          SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
          ptsToUninit (bufPolys + BitVec.ofNat 64 (k * 24)) 24 ∗
          Heap phys' slots' ∗ R' ∗ R) tailPost := by
    intro capB ptrB phys' slots' R' hpack hp' hs'
    subst hp' hs'
    ir_enter
    have hq : ptsTo (ab 0 + 0x68#64) .full (leBytes64 (BitVec.ofNat 64 capB) ++ leBytes64 ptrB) =
        ptsTo (ab 0 + 0x68#64) .full (leBytes128 (ptrB ++ BitVec.ofNat 64 capB)) := by rw [leBytes128_pair64]
    ir_sep_rw [hq]; ir_sep_rw [split_uninit24 (ab 0 + 0x50#64)]
    ir_steps
    simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
    ir_branch_bv hne_cap
    · ir_enter; ir_sep_rw [split_uninit24 (bufPolys + BitVec.ofNat 64 (k * 24))]
      ir_steps
      simp only [k_succ_eq, AtomSep.Pure.word128OfBytesLE_leBytes128]
      have hrec48 : (ptsTo (ab 0 + 0x50#64) .full (leBytes128 (ptrB ++ BitVec.ofNat 64 capB)) ∗
          ptsToU64 (ab 0 + 0x60#64) .full (BitVec.ofNat 64 (xs.length * 2)) ∗
          ptsTo (ab 0 + 0x68#64) .full (leBytes128 (ptrB ++ BitVec.ofNat 64 capB)) ∗
          ptsToU64 (ab 0 + 0x78#64) .full (BitVec.ofNat 64 (xs.length * 2))) ⊢
          |==> ptsToUninit (ab 0 + 0x50#64) 48 := by
        have h1 := reclaim_q_u64 (ab 0 + 0x50#64) (ptrB ++ BitVec.ofNat 64 capB) (BitVec.ofNat 64 (xs.length * 2))
        have h2 := reclaim_q_u64 (ab 0 + 0x68#64) (ptrB ++ BitVec.ofNat 64 capB) (BitVec.ofNat 64 (xs.length * 2))
        simp only [BitVec.add_assoc] at h1 h2
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ h1)
          (Entails.trans (sepConj_mono_right _ h2) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))))
        rw [hsplit48]; exact Entails.rfl
      ir_branch_bv heq16
      · ir_sep_apply hrec48; ir_sep_apply hpack
        simp only [beq_iff_eq] at heq16
        have hk16 : k + 1 = 16 := by
          have ht := congrArg BitVec.toNat heq16
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at ht; exact ht
        simp only [hk16, ↓reduceIte] at hcont
        refine VDec.IR.IRReaches.conseq ?_ hcont; rw [hk16]; sep_perm
      · ir_sep_apply hrec48; ir_sep_apply hpack
        simp only [beq_eq_false_iff_ne] at heq16
        have hkne16 : k + 1 ≠ 16 := fun h => heq16 (by rw [h])
        simp only [hkne16, ↓reduceIte] at hcont
        refine VDec.IR.IRReaches.conseq ?_ hcont; sep_perm
    · exfalso; simp only [bne_eq_false_iff_eq] at hne_cap
      have ht := congrArg BitVec.toNat hne_cap
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at ht
      change k = 16 at ht; omega
  refine VDec.IR.IRReaches.conseq (by sep_perm : _ ⊢
      SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
      ptsToU64 (ab 0 + 0x18#64) .full 16#64 ∗ ptsToU64 (ab 0 + 0x20#64) .full bufPolys ∗
      ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 k) ∗ ptsToUninit (ab 0 + 0x50#64) 48 ∗
      ptsToUninit (bufPolys + BitVec.ofNat 64 (k * 24)) 24 ∗ Heap phys slots ∗ R) ?_
  unfold SpqrFlatVecOwn
  ir_exists capS; ir_exists bufS; dsimp only
  ir_pure_left ⟨hss_bnd, hss_mul, hss_le, hss_c63, hss_63, hss_ne, hss_al, hss_buf_bnd⟩
  have hdiv2 : (gf16ListLeBytes xs).length / 2 = xs.length := by rw [gf16ListLeBytes_length]; omega
  rw [hdiv2] at hss_mul hss_le ⊢
  have hss_pack :
      (ptsToU64 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (BitVec.ofNat 64 capS) ∗
        ptsToU64 (baseSlicePtr + BitVec.ofNat 64 (k * 24) + 8#64) .full bufS ∗
        ptsToU64 (baseSlicePtr + BitVec.ofNat 64 (k * 24) + 16#64) .full (BitVec.ofNat 64 xs.length) ∗
        (if capS = 0 then emp
         else ptsTo bufS .full (gf16ListLeBytes xs) ∗
           ptsToUninit (bufS + BitVec.ofNat 64 (xs.length * 2)) ((capS - xs.length) * 2) ∗
           Block bufS (capS * 2))) ⊢
      SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) := by
    unfold SpqrFlatVecOwn
    refine Entails.trans ?_ (sepExists_intro _ capS)
    refine Entails.trans ?_ (sepExists_intro _ bufS)
    rw [hdiv2]
    exact pure_sepConj_intro_left ⟨hss_bnd, hss_mul, hss_le, hss_c63, hss_63, hss_ne, hss_al, hss_buf_bnd⟩
      (by simp only [↓reduceIte]; exact Entails.rfl)
  ir_enter; ir_steps
  ir_branch hlen0
  · have hlen_z : xs.length = 0 := by
      simp only [beq_iff_eq] at hlen0
      have ht := congrArg BitVec.toNat hlen0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : xs.length < 2 ^ 64)] at ht; exact ht
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero hlen_z
    ir_enter; ir_sep_rw [hsplit48]; ir_sep_rw [split_uninit24 (ab 0 + 0x68#64)]; ir_steps
    simp only [↓reduceIte]; ir_sep_apply hss_pack
    refine VDec.IR.IRReaches.conseq ?_ (hstep14 0 1#64 phys slots emp ?_ ?_ ?_)
    · simp only [hxs, List.length_nil, Nat.zero_mul, show (0#64 : BitVec 64) <<< 1 = 0#64 from rfl]
      rw [← pair64_eq]; sep_perm
    · simp only [hxs, gf16SerializeBe, List.flatMap_nil, List.length_nil, Nat.zero_mul, AtomSep.sepConj_emp]
      exact pack_byte_vec_nil Block _ (outer_slot_bnd24 hbnd_out hk)
    · simp [hxs]
    · simp [hxs]
  · have hxs_ne : xs ≠ [] := fun h => by simp [h] at hlen0
    obtain ⟨g0, rest0, hxs⟩ := List.exists_cons_of_ne_nil hxs_ne
    have hlen2_63 : (g0 :: rest0).length * 2 < 2 ^ 63 := by rw [← hxs]; omega
    have hcap_ne0 : capS ≠ 0 := by rw [hxs, List.length_cons] at hss_le; omega
    simp only [hxs, bv_lsl1_eq hlen2_63]
    ir_enter; ir_steps
    ir_call rustNoAllocShimSpec
    · ir_steps
      ir_ualloc Heap, Block, maxReq, allocPhys, allocSlots, phys, slots, allocSN,
        (by
          simp only [bv_lsl1_toNat hlen2_63, show (BitVec.zeroExtend 64 (1#32 : BitVec 32)).toNat = 1 from rfl]
          rw [hxs] at hmax hphys hslots
          simp only [show ((g0 :: rest0).length * 2 = 0) = False by simp, ↓reduceIte] at hphys hslots
          exact ⟨by simp; omega, hmax, by decide, by simp; omega, hphys, hslots⟩) with innerBuf
      ir_pure_left ⟨hne_in, _, _, hbnd_in⟩
      rw [bv_lsl1_toNat hlen2_63] at hbnd_in ⊢
      ir_steps
      ir_branch hcbz_in
      · exfalso; exact hne_in (by simpa using hcbz_in)
      · ir_enter; ir_sep_rw [hsplit48]; ir_sep_rw [split_uninit24 (ab 0 + 0x68#64)]; ir_steps
        simp only [hcap_ne0, ↓reduceIte]
        have hdst_bnd : innerBuf.toNat + (0 + rest0.length + 1) * 2 ≤ 2 ^ 64 := by simp only [List.length_cons] at hbnd_in; omega
        have hsrc_bnd : bufS.toNat + (0 + rest0.length + 1) * 2 ≤ 2 ^ 64 := by
          rw [hxs] at hss_le; simp only [List.length_cons] at hss_le; omega
        have hloop := polys_inner_gf16_ir
          (callees := encIntoPbCallees pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN)
          (ab := ab) (post := post) (tailPost := tailPost)
          selfPtr outPtr baseSlicePtr bufS innerBuf k rest0 g0 0
          (ptsToU64 (ab 0 + 0x18#64) .full 16#64 ∗ ptsToU64 (ab 0 + 0x20#64) .full bufPolys ∗
            ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 k) ∗ ptsToUninit (ab 0 + 0x50#64) 24 ∗
            ptsToU64 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (BitVec.ofNat 64 capS) ∗
            ptsToU64 (baseSlicePtr + BitVec.ofNat 64 (k * 24) + 8#64) .full bufS ∗
            ptsToU64 (baseSlicePtr + BitVec.ofNat 64 (k * 24) + 16#64) .full (BitVec.ofNat 64 (g0 :: rest0).length) ∗
            ptsToUninit (bufS + BitVec.ofNat 64 ((g0 :: rest0).length * 2)) ((capS - (g0 :: rest0).length) * 2) ∗
            Block bufS (capS * 2) ∗ ptsToUninit (bufPolys + BitVec.ofNat 64 (k * 24)) 24 ∗
            Block innerBuf ((g0 :: rest0).length * 2) ∗
            Heap (phys - allocPhys ((g0 :: rest0).length * 2))
              (slots - allocSlots ((g0 :: rest0).length * 2)) ∗ R)
          (by simp only [List.length_cons] at hlen2_63; omega) hsrc_bnd hdst_bnd
        simp only [Nat.zero_mul, BitVec.add_zero] at hloop
        refine VDec.IR.IRReaches.conseq ?_ (hloop ?_)
        · simp only [List.length_cons, Nat.zero_add]; rw [← pair64_eq]; sep_perm
        · ir_enter; ir_steps
          ir_sep_apply (by have h := hss_pack; simp only [hxs, hcap_ne0, ↓reduceIte] at h; exact h)
          refine VDec.IR.IRReaches.conseq ?_
            (hstep14 ((g0 :: rest0).length * 2) innerBuf
              (phys - allocPhys ((g0 :: rest0).length * 2))
              (slots - allocSlots ((g0 :: rest0).length * 2))
              (ptsTo innerBuf .full (gf16SerializeBe (g0 :: rest0)) ∗
                Block innerBuf ((g0 :: rest0).length * 2)) ?_ ?_ ?_)
          · simp only [Nat.zero_add, List.length_cons, hxs]; sep_perm
          · simp only [hxs]
            have hfl : (gf16SerializeBe (g0 :: rest0)).length = (g0 :: rest0).length * 2 :=
              flatMap_u16ToBeBytes_length (g0 :: rest0)
            have h := pack_byte_vec_pos Block (bufPolys + BitVec.ofNat 64 (k * 24)) innerBuf
              (gf16SerializeBe (g0 :: rest0)) (outer_slot_bnd24 hbnd_out hk)
              (by rw [hfl]; simp) (by rw [hfl]; exact hlen2_63) hne_in (by rw [hfl]; exact hbnd_in)
            rwa [hfl] at h
          · simp [hxs]
          · simp [hxs]

private theorem polys_outer_loop_ir {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat)
    {ab : VDec.IR.AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (selfPtr outPtr baseSlicePtr bufPolys : BitVec 64)
    (hbnd_out : bufPolys.toNat + 384 ≤ 2 ^ 64) :
    ∀ (rest : List (List GF16)) (xs : List GF16) (k phys slots : Nat) (R : SepProp),
      k + rest.length + 1 = 16 →
      (∀ b ∈ (xs :: rest), b.length * 2 ≤ maxReq) →
      intoPbCostGen allocPhys ((xs :: rest).map (fun b => b.length * 2)) ≤ phys →
      intoPbCostGen allocSlots ((xs :: rest).map (fun b => b.length * 2)) ≤ slots →
      IRReaches spqrPolyEncIntoPbIR
        (encIntoPbCallees pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN)
        ab post 28 [.i64 selfPtr, .i64 outPtr]
        (ptsToU64 (ab 0 + 0x18#64) .full 16#64 ∗ ptsToU64 (ab 0 + 0x20#64) .full bufPolys ∗
          ptsToU64 (ab 0 + 0x28#64) .full 16#64 ∗ ptsToUninit (ab 0 + 0x50#64) 48 ∗
          Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 (k * 24)) (xs :: rest) ∗
          SpqrByteVecSliceOwn Block (bufPolys + BitVec.ofNat 64 (k * 24)) .full ((xs :: rest).map gf16SerializeBe) ∗
          Heap (phys - intoPbCostGen allocPhys ((xs :: rest).map (fun b => b.length * 2)))
            (slots - intoPbCostGen allocSlots ((xs :: rest).map (fun b => b.length * 2))) ∗ R)
        tailPost →
      IRReaches spqrPolyEncIntoPbIR
        (encIntoPbCallees pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN)
        ab post 5 [.i64 (BitVec.ofNat 64 k), .i64 24#64, .i64 baseSlicePtr, .i64 1#64,
          .i64 (BitVec.ofNat 64 k), .i64 selfPtr, .i64 outPtr]
        (ptsToU64 (ab 0 + 0x18#64) .full 16#64 ∗ ptsToU64 (ab 0 + 0x20#64) .full bufPolys ∗
          ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 k) ∗ ptsToUninit (ab 0 + 0x50#64) 48 ∗
          Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 (k * 24)) (xs :: rest) ∗
          ptsToUninit (bufPolys + BitVec.ofNat 64 (k * 24)) ((rest.length + 1) * 24) ∗
          Heap phys slots ∗ R)
        tailPost := by
  intro rest
  induction rest with
  | nil =>
    intro xs k phys slots R hk16 hmax hphys hslots hcont
    have hk15 : k = 15 := by simp at hk16; omega
    subst hk15
    simp only [List.length_nil, Nat.zero_add, Nat.one_mul, Gf16VecSliceOwn, AtomSep.sepConj_emp] at hcont ⊢
    refine polys_one_bucket_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN
      selfPtr outPtr baseSlicePtr bufPolys hbnd_out xs 15 phys slots R (by decide)
      (hmax xs (by simp))
      (by dsimp only [List.map, intoPbCostGen] at hphys; omega)
      (by dsimp only [List.map, intoPbCostGen] at hslots; omega) ?_
    simp only [↓reduceIte]
    refine VDec.IR.IRReaches.conseq ?_ hcont
    simp only [List.map_cons, List.map_nil, SpqrByteVecSliceOwn, AtomSep.sepConj_emp, intoPbCostGen, Nat.add_zero]
    sep_perm
  | cons xs' rest' ih =>
    intro xs k phys slots R hk16 hmax hphys hslots hcont
    have hsplit_out := outer_split24 hbnd_out hk16
    have hs_slice : Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 (k * 24)) (xs :: xs' :: rest') =
        (SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
          Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 ((k + 1) * 24)) (xs' :: rest')) := by
      simp only [Gf16VecSliceOwn, slot_off24_next]
    have hcostP : intoPbCostGen allocPhys ((xs :: xs' :: rest').map (fun b => b.length * 2)) =
        (if xs.length * 2 = 0 then 0 else allocPhys (xs.length * 2)) +
          intoPbCostGen allocPhys ((xs' :: rest').map (fun b => b.length * 2)) := rfl
    have hcostS : intoPbCostGen allocSlots ((xs :: xs' :: rest').map (fun b => b.length * 2)) =
        (if xs.length * 2 = 0 then 0 else allocSlots (xs.length * 2)) +
          intoPbCostGen allocSlots ((xs' :: rest').map (fun b => b.length * 2)) := rfl
    rw [hs_slice, hsplit_out]
    refine VDec.IR.IRReaches.conseq (by sep_perm)
      (polys_one_bucket_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN
        selfPtr outPtr baseSlicePtr bufPolys hbnd_out xs k phys slots
        (Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 ((k + 1) * 24)) (xs' :: rest') ∗
          ptsToUninit (bufPolys + BitVec.ofNat 64 ((k + 1) * 24)) ((rest'.length + 1) * 24) ∗ R)
        (by simp at hk16; omega) (hmax xs (by simp))
        (by rw [hcostP] at hphys; omega) (by rw [hcostS] at hslots; omega) ?_)
    simp only [show k + 1 ≠ 16 by simp at hk16; omega, ↓reduceIte]
    refine VDec.IR.IRReaches.conseq (by sep_perm)
      (ih xs' (k + 1)
        (phys - if xs.length * 2 = 0 then 0 else allocPhys (xs.length * 2))
        (slots - if xs.length * 2 = 0 then 0 else allocSlots (xs.length * 2))
        (SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
          SpqrByteVecOwn Block (bufPolys + BitVec.ofNat 64 (k * 24)) .full (gf16SerializeBe xs) ∗ R)
        (by simp at hk16; omega) (fun b hb => hmax b (by simp [hb]))
        (by rw [hcostP] at hphys; omega) (by rw [hcostS] at hslots; omega) ?_)
    refine VDec.IR.IRReaches.conseq ?_ hcont
    rw [hs_slice, hcostP, hcostS]
    simp only [List.map_cons, SpqrByteVecSliceOwn, slot_off24_next, Nat.sub_sub]; sep_perm

/-! ## 4. Pts Arm Loops (Blocks 21→22→23→26, 18→…→26→17) -/

private theorem pts_inner_gf16_ir {callees : CalleeEnv} {ab : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (selfPtr outPtr baseSlicePtr srcBuf innerBuf : BitVec 64) (k : Nat) :
    ∀ (rest : List GF16) (g : GF16) (j : Nat) (R : SepProp),
      (j + rest.length + 1) * 2 < 2 ^ 63 →
      srcBuf.toNat + (j + rest.length + 1) * 2 ≤ 2 ^ 64 →
      innerBuf.toNat + (j + rest.length + 1) * 2 ≤ 2 ^ 64 →
      IRReaches spqrPolyEncIntoPbIR callees ab post 26
        [.i64 (BitVec.ofNat 64 k), .i64 24#64, .i64 selfPtr, .i64 outPtr, .i64 baseSlicePtr, .i64 1#64]
        (ptsTo (ab 0 + 0x38#64) .full
            (leBytes64 (BitVec.ofNat 64 ((j + rest.length + 1) * 2)) ++ leBytes64 innerBuf) ∗
          ptsToU64 (ab 0 + 0x48#64) .full (BitVec.ofNat 64 ((j + rest.length + 1) * 2)) ∗
          ptsTo (srcBuf + BitVec.ofNat 64 (j * 2)) .full (gf16ListLeBytes (g :: rest)) ∗
          ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full (gf16SerializeBe (g :: rest)) ∗ R)
        tailPost →
      IRReaches spqrPolyEncIntoPbIR callees ab post 21
        [.i64 (srcBuf + BitVec.ofNat 64 (j * 2)), .i64 (BitVec.ofNat 64 (j * 2)),
          .i64 innerBuf, .i64 (BitVec.ofNat 64 (rest.length + 1)),
          .i64 (BitVec.ofNat 64 k), .i64 24#64, .i64 selfPtr, .i64 outPtr, .i64 baseSlicePtr, .i64 1#64]
        (ptsTo (ab 0 + 0x38#64) .full
            (leBytes64 (BitVec.ofNat 64 ((j + rest.length + 1) * 2)) ++ leBytes64 innerBuf) ∗
          ptsToU64 (ab 0 + 0x48#64) .full (BitVec.ofNat 64 (j * 2)) ∗
          ptsTo (srcBuf + BitVec.ofNat 64 (j * 2)) .full (gf16ListLeBytes (g :: rest)) ∗
          ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 2)) ((rest.length + 1) * 2) ∗ R)
        tailPost := by
  intro rest
  induction rest with
  | nil =>
    intro g j R hlt63 hsrc_bnd hdst_bnd hcont
    simp only [List.length_nil, Nat.add_zero] at hlt63 hsrc_bnd hdst_bnd hcont ⊢
    have hsrc : ptsTo (srcBuf + BitVec.ofNat 64 (j * 2)) .full (gf16ListLeBytes [g]) =
        ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 2)) .full g.value := by
      rw [gf16ListLeBytes_cons, gf16ListLeBytes_nil, List.append_nil]; rfl
    have hnext2 : BitVec.ofNat 64 (j * 2) + 2#64 = BitVec.ofNat 64 ((j + 1) * 2) := by
      rw [show (j + 1) * 2 = j * 2 + 2 by omega, BitVec.ofNat_add]
    ir_enter; ir_sep_rw [hsrc]; ir_sep_rw [(pair64_eq (ab 0 + 0x38#64) (BitVec.ofNat 64 ((j + 1) * 2)) innerBuf).symm]
    simp only [Nat.zero_add, Nat.one_mul]; ir_steps
    ir_branch_bv hls
    · exfalso
      have hsub : BitVec.ofNat 64 ((j + 1) * 2) - BitVec.ofNat 64 (j * 2) = 2#64 := by
        rw [← hnext2, BitVec.add_comm, BitVec.add_sub_cancel]
      rw [hsub] at hls; exact absurd hls (by decide)
    · ir_enter; ir_steps
      ir_branch_bv hne
      · exfalso; exact absurd hne (by decide)
      · ir_enter
        refine VDec.IR.IRReaches.conseq ?_ hcont
        rw [← pair64_eq, hsrc, hnext2, show ptsToU16 (innerBuf + BitVec.ofNat 64 (j * 2)) .full _ =
          ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full (gf16SerializeBe [g]) by
          unfold ptsToU16 gf16SerializeBe; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          congr 1; exact leBytes16_rev16_ir g]
        sep_perm
  | cons g' rest' ih =>
    intro g j R hlt63 hsrc_bnd hdst_bnd hcont
    simp only [List.length_cons] at hlt63 hsrc_bnd hdst_bnd hcont ⊢
    have hidx : (j + 1) + rest'.length + 1 = j + (rest'.length + 1) + 1 := by omega
    have hsrc_split : ptsTo (srcBuf + BitVec.ofNat 64 (j * 2)) .full (gf16ListLeBytes (g :: g' :: rest')) =
        (ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 2)) .full g.value ∗
          ptsTo (srcBuf + BitVec.ofNat 64 ((j + 1) * 2)) .full (gf16ListLeBytes (g' :: rest'))) := by
      rw [gf16ListLeBytes_cons]
      have hl := gf16ListLeBytes_length (g' :: rest'); simp only [List.length_cons] at hl
      rw [ptsTo_append (by rw [show (leBytes16 g.value).length = 2 from rfl, hl]; omega),
        show (leBytes16 g.value).length = 2 from rfl, show BitVec.ofNat 64 2 = 2#64 from rfl, gf16_off_add2]; rfl
    have hdst_split : ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 2)) ((rest'.length + 1 + 1) * 2) =
        (ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 2)) 2 ∗
          ptsToUninit (innerBuf + BitVec.ofNat 64 ((j + 1) * 2)) ((rest'.length + 1) * 2)) := by
      rw [show (rest'.length + 1 + 1) * 2 = 2 + (rest'.length + 1) * 2 by omega,
        ptsToUninit_add (by omega : 2 + (rest'.length + 1) * 2 ≤ 2 ^ 64),
        show BitVec.ofNat 64 2 = 2#64 from rfl, gf16_off_add2]
    have hnext2 : BitVec.ofNat 64 (j * 2) + 2#64 = BitVec.ofNat 64 ((j + 1) * 2) := by
      rw [show (j + 1) * 2 = j * 2 + 2 by omega, BitVec.ofNat_add]
    have hsub1 : BitVec.ofNat 64 (rest'.length + 1 + 1) - 1#64 = BitVec.ofNat 64 (rest'.length + 1) := by
      rw [BitVec.ofNat_add, show BitVec.ofNat 64 1 = 1#64 from rfl, BitVec.add_sub_cancel]
    ir_enter; ir_sep_rw [hsrc_split]; ir_sep_rw [hdst_split]
    ir_sep_rw [(pair64_eq (ab 0 + 0x38#64) (BitVec.ofNat 64 ((j + (rest'.length + 1) + 1) * 2)) innerBuf).symm]
    ir_steps
    ir_branch_bv hls
    · exfalso
      have hsub : BitVec.ofNat 64 ((j + (rest'.length + 1) + 1) * 2) - BitVec.ofNat 64 (j * 2) =
          BitVec.ofNat 64 ((rest'.length + 2) * 2) := by
        rw [show (j + (rest'.length + 1) + 1) * 2 = j * 2 + (rest'.length + 2) * 2 by omega,
          BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 (j * 2)), BitVec.add_sub_cancel]
      rw [hsub] at hls
      simp only [decide_eq_true_eq, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : (rest'.length + 2) * 2 < 2 ^ 64)] at hls
      change (rest'.length + 2) * 2 ≤ 1 at hls; omega
    · ir_enter; ir_steps
      ir_branch_bv hne
      · simp only [gf16_off_add2, hnext2, hsub1]
        refine VDec.IR.IRReaches.conseq ?_
          (ih g' (j + 1)
            (ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 2)) .full g.value ∗
              ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full (CryptoVerification.LibsignalSpqrV1.u16ToBeBytes g.value) ∗ R)
            (by omega) (by omega) (by omega) ?_)
        · rw [hidx, ← pair64_eq, show ptsToU16 (innerBuf + BitVec.ofNat 64 (j * 2)) .full _ =
            ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full (CryptoVerification.LibsignalSpqrV1.u16ToBeBytes g.value) by
            unfold ptsToU16; congr 1; exact leBytes16_rev16_ir g]
          sep_perm
        · refine VDec.IR.IRReaches.conseq ?_ hcont
          have hdst_merge :
              (ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full (CryptoVerification.LibsignalSpqrV1.u16ToBeBytes g.value) ∗
                ptsTo (innerBuf + BitVec.ofNat 64 ((j + 1) * 2)) .full (gf16SerializeBe (g' :: rest'))) =
              ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full (gf16SerializeBe (g :: g' :: rest')) := by
            unfold gf16SerializeBe; rw [List.flatMap_cons (x := g)]
            have hl2 := flatMap_u16ToBeBytes_length (g' :: rest'); simp only [List.length_cons] at hl2
            rw [ptsTo_append (by rw [show (CryptoVerification.LibsignalSpqrV1.u16ToBeBytes g.value).length = 2 from rfl, hl2]; omega),
              show (CryptoVerification.LibsignalSpqrV1.u16ToBeBytes g.value).length = 2 from rfl,
              show BitVec.ofNat 64 2 = 2#64 from rfl, gf16_off_add2]
          rw [hidx, hsrc_split, ← hdst_merge]; sep_perm
      · exfalso; simp only [bne_eq_false_iff_eq] at hne
        have ht := congrArg BitVec.toNat hne
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rest'.length + 1 + 1 < 2 ^ 64)] at ht
        change rest'.length + 1 + 1 = 1 at ht; omega

private theorem pts_one_bucket_ir {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat)
    {ab : VDec.IR.AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (selfPtr outPtr baseSlicePtr bufPts : BitVec 64)
    (hbnd_out : bufPts.toNat + 384 ≤ 2 ^ 64)
    (xs : List GF16) (k phys slots : Nat) (R : SepProp)
    (hk : k < 16) (hmax : xs.length * 2 ≤ maxReq)
    (hphys : (if xs.length * 2 = 0 then 0 else allocPhys (xs.length * 2)) ≤ phys)
    (hslots : (if xs.length * 2 = 0 then 0 else allocSlots (xs.length * 2)) ≤ slots)
    (hcont :
      let phys' := phys - if xs.length * 2 = 0 then 0 else allocPhys (xs.length * 2)
      let slots' := slots - if xs.length * 2 = 0 then 0 else allocSlots (xs.length * 2)
      let Pnext :=
        ptsToU64 (ab 0) .full 16#64 ∗ ptsToU64 (ab 0 + 8#64) .full bufPts ∗
        ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 (k + 1)) ∗
        ptsToUninit (ab 0 + 0x38#64) 24 ∗
        SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
        SpqrByteVecOwn Block (bufPts + BitVec.ofNat 64 (k * 24)) .full (gf16SerializeBe xs) ∗
        Heap phys' slots' ∗ R
      if k + 1 = 16 then
        IRReaches spqrPolyEncIntoPbIR
          (encIntoPbCallees pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN)
          ab post 28 [.i64 selfPtr, .i64 outPtr] Pnext tailPost
      else
        IRReaches spqrPolyEncIntoPbIR
          (encIntoPbCallees pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN)
          ab post 18 [.i64 (BitVec.ofNat 64 (k + 1)), .i64 24#64, .i64 baseSlicePtr, .i64 1#64,
            .i64 selfPtr, .i64 outPtr]
          Pnext tailPost) :
    IRReaches spqrPolyEncIntoPbIR
      (encIntoPbCallees pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN)
      ab post 18 [.i64 (BitVec.ofNat 64 k), .i64 24#64, .i64 baseSlicePtr, .i64 1#64,
        .i64 selfPtr, .i64 outPtr]
      (ptsToU64 (ab 0) .full 16#64 ∗ ptsToU64 (ab 0 + 8#64) .full bufPts ∗
        ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 k) ∗
        ptsToUninit (ab 0 + 0x38#64) 24 ∗
        SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
        ptsToUninit (bufPts + BitVec.ofNat 64 (k * 24)) 24 ∗
        Heap phys slots ∗ R)
      tailPost := by
  have hstep26 : ∀ (capB : Nat) (ptrB : BitVec 64) (phys' slots' : Nat) (R' : SepProp),
      ((ptsTo (bufPts + BitVec.ofNat 64 (k * 24)) .full (leBytes128 (ptrB ++ BitVec.ofNat 64 capB)) ∗
        ptsToU64 (bufPts + BitVec.ofNat 64 (k * 24) + 16#64) .full (BitVec.ofNat 64 (xs.length * 2)) ∗
        R') ⊢ SpqrByteVecOwn Block (bufPts + BitVec.ofNat 64 (k * 24)) .full (gf16SerializeBe xs)) →
      phys' = phys - (if xs.length * 2 = 0 then 0 else allocPhys (xs.length * 2)) →
      slots' = slots - (if xs.length * 2 = 0 then 0 else allocSlots (xs.length * 2)) →
      IRReaches spqrPolyEncIntoPbIR
        (encIntoPbCallees pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN)
        ab post 26 [.i64 (BitVec.ofNat 64 k), .i64 24#64, .i64 selfPtr, .i64 outPtr, .i64 baseSlicePtr, .i64 1#64]
        (ptsToU64 (ab 0) .full 16#64 ∗ ptsToU64 (ab 0 + 8#64) .full bufPts ∗
          ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 k) ∗
          ptsTo (ab 0 + 0x38#64) .full (leBytes64 (BitVec.ofNat 64 capB) ++ leBytes64 ptrB) ∗
          ptsToU64 (ab 0 + 0x48#64) .full (BitVec.ofNat 64 (xs.length * 2)) ∗
          SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
          ptsToUninit (bufPts + BitVec.ofNat 64 (k * 24)) 24 ∗
          Heap phys' slots' ∗ R' ∗ R) tailPost := by
    intro capB ptrB phys' slots' R' hpack hp' hs'
    subst hp' hs'
    ir_enter; ir_steps
    ir_branch_bv hne_cap
    · ir_enter
      have hq : ptsTo (ab 0 + 0x38#64) .full (leBytes64 (BitVec.ofNat 64 capB) ++ leBytes64 ptrB) =
          ptsTo (ab 0 + 0x38#64) .full (leBytes128 (ptrB ++ BitVec.ofNat 64 capB)) := by rw [leBytes128_pair64]
      ir_sep_rw [hq]; ir_sep_rw [split_uninit24 (bufPts + BitVec.ofNat 64 (k * 24))]
      ir_steps
      simp only [k_succ_eq, AtomSep.Pure.word128OfBytesLE_leBytes128]
      have hrec := reclaim_q_u64 (ab 0 + 0x38#64) (ptrB ++ BitVec.ofNat 64 capB) (BitVec.ofNat 64 (xs.length * 2))
      simp only [BitVec.add_assoc] at hrec
      ir_branch_bv heq16
      · ir_sep_apply hrec; ir_sep_apply hpack
        simp only [beq_iff_eq] at heq16
        have hk16 : k + 1 = 16 := by
          have ht := congrArg BitVec.toNat heq16
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at ht; exact ht
        simp only [hk16, ↓reduceIte] at hcont
        refine VDec.IR.IRReaches.conseq ?_ hcont; rw [hk16]; sep_perm
      · ir_sep_apply hrec; ir_sep_apply hpack
        simp only [beq_eq_false_iff_ne] at heq16
        have hkne16 : k + 1 ≠ 16 := fun h => heq16 (by rw [h])
        simp only [hkne16, ↓reduceIte] at hcont
        refine VDec.IR.IRReaches.conseq ?_ hcont; sep_perm
    · exfalso; simp only [bne_eq_false_iff_eq] at hne_cap
      have ht := congrArg BitVec.toNat hne_cap
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at ht
      change k = 16 at ht; omega
  refine VDec.IR.IRReaches.conseq (by sep_perm : _ ⊢
      SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
      ptsToU64 (ab 0) .full 16#64 ∗ ptsToU64 (ab 0 + 8#64) .full bufPts ∗
      ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 k) ∗ ptsToUninit (ab 0 + 0x38#64) 24 ∗
      ptsToUninit (bufPts + BitVec.ofNat 64 (k * 24)) 24 ∗ Heap phys slots ∗ R) ?_
  unfold SpqrFlatVecOwn
  ir_exists capS; ir_exists bufS; dsimp only
  ir_pure_left ⟨hss_bnd, hss_mul, hss_le, hss_c63, hss_63, hss_ne, hss_al, hss_buf_bnd⟩
  have hdiv2 : (gf16ListLeBytes xs).length / 2 = xs.length := by rw [gf16ListLeBytes_length]; omega
  rw [hdiv2] at hss_mul hss_le ⊢
  have hss_pack :
      (ptsToU64 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (BitVec.ofNat 64 capS) ∗
        ptsToU64 (baseSlicePtr + BitVec.ofNat 64 (k * 24) + 8#64) .full bufS ∗
        ptsToU64 (baseSlicePtr + BitVec.ofNat 64 (k * 24) + 16#64) .full (BitVec.ofNat 64 xs.length) ∗
        (if capS = 0 then emp
         else ptsTo bufS .full (gf16ListLeBytes xs) ∗
           ptsToUninit (bufS + BitVec.ofNat 64 (xs.length * 2)) ((capS - xs.length) * 2) ∗
           Block bufS (capS * 2))) ⊢
      SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) := by
    unfold SpqrFlatVecOwn
    refine Entails.trans ?_ (sepExists_intro _ capS)
    refine Entails.trans ?_ (sepExists_intro _ bufS)
    rw [hdiv2]
    exact pure_sepConj_intro_left ⟨hss_bnd, hss_mul, hss_le, hss_c63, hss_63, hss_ne, hss_al, hss_buf_bnd⟩
      (by simp only [↓reduceIte]; exact Entails.rfl)
  ir_enter; ir_steps
  ir_branch hlen0
  · have hlen_z : xs.length = 0 := by
      simp only [beq_iff_eq] at hlen0
      have ht := congrArg BitVec.toNat hlen0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : xs.length < 2 ^ 64)] at ht; exact ht
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero hlen_z
    ir_enter; ir_sep_rw [split_uninit24 (ab 0 + 0x38#64)]; ir_steps
    simp only [↓reduceIte]; ir_sep_apply hss_pack
    refine VDec.IR.IRReaches.conseq ?_ (hstep26 0 1#64 phys slots emp ?_ ?_ ?_)
    · simp only [hxs, List.length_nil, Nat.zero_mul, show (0#64 : BitVec 64) <<< 1 = 0#64 from rfl]
      rw [← pair64_eq]; sep_perm
    · simp only [hxs, gf16SerializeBe, List.flatMap_nil, List.length_nil, Nat.zero_mul, AtomSep.sepConj_emp]
      exact pack_byte_vec_nil Block _ (outer_slot_bnd24 hbnd_out hk)
    · simp [hxs]
    · simp [hxs]
  · have hxs_ne : xs ≠ [] := fun h => by simp [h] at hlen0
    obtain ⟨g0, rest0, hxs⟩ := List.exists_cons_of_ne_nil hxs_ne
    have hlen2_63 : (g0 :: rest0).length * 2 < 2 ^ 63 := by rw [← hxs]; omega
    have hcap_ne0 : capS ≠ 0 := by rw [hxs, List.length_cons] at hss_le; omega
    simp only [hxs, bv_lsl1_eq hlen2_63]
    ir_enter
    ir_call rustNoAllocShimSpec
    · ir_steps
      ir_ualloc Heap, Block, maxReq, allocPhys, allocSlots, phys, slots, allocSN,
        (by
          simp only [bv_lsl1_toNat hlen2_63, show (BitVec.zeroExtend 64 (1#32 : BitVec 32)).toNat = 1 from rfl]
          rw [hxs] at hmax hphys hslots
          simp only [show ((g0 :: rest0).length * 2 = 0) = False by simp, ↓reduceIte] at hphys hslots
          exact ⟨by simp; omega, hmax, by decide, by simp; omega, hphys, hslots⟩) with innerBuf
      ir_pure_left ⟨hne_in, _, _, hbnd_in⟩
      rw [bv_lsl1_toNat hlen2_63] at hbnd_in ⊢
      ir_steps
      ir_branch hcbz_in
      · exfalso; exact hne_in (by simpa using hcbz_in)
      · ir_enter; ir_sep_rw [split_uninit24 (ab 0 + 0x38#64)]; ir_steps
        simp only [hcap_ne0, ↓reduceIte]
        have hdst_bnd : innerBuf.toNat + (0 + rest0.length + 1) * 2 ≤ 2 ^ 64 := by simp only [List.length_cons] at hbnd_in; omega
        have hsrc_bnd : bufS.toNat + (0 + rest0.length + 1) * 2 ≤ 2 ^ 64 := by
          rw [hxs] at hss_le; simp only [List.length_cons] at hss_le; omega
        have hloop := pts_inner_gf16_ir
          (callees := encIntoPbCallees pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN)
          (ab := ab) (post := post) (tailPost := tailPost)
          selfPtr outPtr baseSlicePtr bufS innerBuf k rest0 g0 0
          (ptsToU64 (ab 0) .full 16#64 ∗ ptsToU64 (ab 0 + 8#64) .full bufPts ∗
            ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 k) ∗
            ptsToU64 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (BitVec.ofNat 64 capS) ∗
            ptsToU64 (baseSlicePtr + BitVec.ofNat 64 (k * 24) + 8#64) .full bufS ∗
            ptsToU64 (baseSlicePtr + BitVec.ofNat 64 (k * 24) + 16#64) .full (BitVec.ofNat 64 (g0 :: rest0).length) ∗
            ptsToUninit (bufS + BitVec.ofNat 64 ((g0 :: rest0).length * 2)) ((capS - (g0 :: rest0).length) * 2) ∗
            Block bufS (capS * 2) ∗ ptsToUninit (bufPts + BitVec.ofNat 64 (k * 24)) 24 ∗
            Block innerBuf ((g0 :: rest0).length * 2) ∗
            Heap (phys - allocPhys ((g0 :: rest0).length * 2))
              (slots - allocSlots ((g0 :: rest0).length * 2)) ∗ R)
          (by simp only [List.length_cons] at hlen2_63; omega) hsrc_bnd hdst_bnd
        simp only [Nat.zero_mul, BitVec.add_zero] at hloop
        refine VDec.IR.IRReaches.conseq ?_ (hloop ?_)
        · simp only [List.length_cons, Nat.zero_add]; rw [← pair64_eq]; sep_perm
        · ir_sep_apply (by have h := hss_pack; simp only [hxs, hcap_ne0, ↓reduceIte] at h; exact h)
          refine VDec.IR.IRReaches.conseq ?_
            (hstep26 ((g0 :: rest0).length * 2) innerBuf
              (phys - allocPhys ((g0 :: rest0).length * 2))
              (slots - allocSlots ((g0 :: rest0).length * 2))
              (ptsTo innerBuf .full (gf16SerializeBe (g0 :: rest0)) ∗
                Block innerBuf ((g0 :: rest0).length * 2)) ?_ ?_ ?_)
          · simp only [Nat.zero_add, List.length_cons, hxs]; sep_perm
          · simp only [hxs]
            have hfl : (gf16SerializeBe (g0 :: rest0)).length = (g0 :: rest0).length * 2 :=
              flatMap_u16ToBeBytes_length (g0 :: rest0)
            have h := pack_byte_vec_pos Block (bufPts + BitVec.ofNat 64 (k * 24)) innerBuf
              (gf16SerializeBe (g0 :: rest0)) (outer_slot_bnd24 hbnd_out hk)
              (by rw [hfl]; simp) (by rw [hfl]; exact hlen2_63) hne_in (by rw [hfl]; exact hbnd_in)
            rwa [hfl] at h
          · simp [hxs]
          · simp [hxs]

private theorem pts_outer_loop_ir {pl : LinkPlacement}
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (allocSN deallocSN : Nat)
    {ab : VDec.IR.AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (selfPtr outPtr baseSlicePtr bufPts : BitVec 64)
    (hbnd_out : bufPts.toNat + 384 ≤ 2 ^ 64) :
    ∀ (rest : List (List GF16)) (xs : List GF16) (k phys slots : Nat) (R : SepProp),
      k + rest.length + 1 = 16 →
      (∀ b ∈ (xs :: rest), b.length * 2 ≤ maxReq) →
      intoPbCostGen allocPhys ((xs :: rest).map (fun b => b.length * 2)) ≤ phys →
      intoPbCostGen allocSlots ((xs :: rest).map (fun b => b.length * 2)) ≤ slots →
      IRReaches spqrPolyEncIntoPbIR
        (encIntoPbCallees pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN)
        ab post 28 [.i64 selfPtr, .i64 outPtr]
        (ptsToU64 (ab 0) .full 16#64 ∗ ptsToU64 (ab 0 + 8#64) .full bufPts ∗
          ptsToU64 (ab 0 + 0x10#64) .full 16#64 ∗ ptsToUninit (ab 0 + 0x38#64) 24 ∗
          Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 (k * 24)) (xs :: rest) ∗
          SpqrByteVecSliceOwn Block (bufPts + BitVec.ofNat 64 (k * 24)) .full ((xs :: rest).map gf16SerializeBe) ∗
          Heap (phys - intoPbCostGen allocPhys ((xs :: rest).map (fun b => b.length * 2)))
            (slots - intoPbCostGen allocSlots ((xs :: rest).map (fun b => b.length * 2))) ∗ R)
        tailPost →
      IRReaches spqrPolyEncIntoPbIR
        (encIntoPbCallees pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN)
        ab post 18 [.i64 (BitVec.ofNat 64 k), .i64 24#64, .i64 baseSlicePtr, .i64 1#64,
          .i64 selfPtr, .i64 outPtr]
        (ptsToU64 (ab 0) .full 16#64 ∗ ptsToU64 (ab 0 + 8#64) .full bufPts ∗
          ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 k) ∗ ptsToUninit (ab 0 + 0x38#64) 24 ∗
          Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 (k * 24)) (xs :: rest) ∗
          ptsToUninit (bufPts + BitVec.ofNat 64 (k * 24)) ((rest.length + 1) * 24) ∗
          Heap phys slots ∗ R)
        tailPost := by
  intro rest
  induction rest with
  | nil =>
    intro xs k phys slots R hk16 hmax hphys hslots hcont
    have hk15 : k = 15 := by simp at hk16; omega
    subst hk15
    simp only [List.length_nil, Nat.zero_add, Nat.one_mul, Gf16VecSliceOwn, AtomSep.sepConj_emp] at hcont ⊢
    refine pts_one_bucket_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN
      selfPtr outPtr baseSlicePtr bufPts hbnd_out xs 15 phys slots R (by decide)
      (hmax xs (by simp))
      (by dsimp only [List.map, intoPbCostGen] at hphys; omega)
      (by dsimp only [List.map, intoPbCostGen] at hslots; omega) ?_
    simp only [↓reduceIte]
    refine VDec.IR.IRReaches.conseq ?_ hcont
    simp only [List.map_cons, List.map_nil, SpqrByteVecSliceOwn, AtomSep.sepConj_emp, intoPbCostGen, Nat.add_zero]
    sep_perm
  | cons xs' rest' ih =>
    intro xs k phys slots R hk16 hmax hphys hslots hcont
    have hsplit_out := outer_split24 hbnd_out hk16
    have hs_slice : Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 (k * 24)) (xs :: xs' :: rest') =
        (SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
          Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 ((k + 1) * 24)) (xs' :: rest')) := by
      simp only [Gf16VecSliceOwn, slot_off24_next]
    have hcostP : intoPbCostGen allocPhys ((xs :: xs' :: rest').map (fun b => b.length * 2)) =
        (if xs.length * 2 = 0 then 0 else allocPhys (xs.length * 2)) +
          intoPbCostGen allocPhys ((xs' :: rest').map (fun b => b.length * 2)) := rfl
    have hcostS : intoPbCostGen allocSlots ((xs :: xs' :: rest').map (fun b => b.length * 2)) =
        (if xs.length * 2 = 0 then 0 else allocSlots (xs.length * 2)) +
          intoPbCostGen allocSlots ((xs' :: rest').map (fun b => b.length * 2)) := rfl
    rw [hs_slice, hsplit_out]
    refine VDec.IR.IRReaches.conseq (by sep_perm)
      (pts_one_bucket_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN
        selfPtr outPtr baseSlicePtr bufPts hbnd_out xs k phys slots
        (Gf16VecSliceOwn Block (baseSlicePtr + BitVec.ofNat 64 ((k + 1) * 24)) (xs' :: rest') ∗
          ptsToUninit (bufPts + BitVec.ofNat 64 ((k + 1) * 24)) ((rest'.length + 1) * 24) ∗ R)
        (by simp at hk16; omega) (hmax xs (by simp))
        (by rw [hcostP] at hphys; omega) (by rw [hcostS] at hslots; omega) ?_)
    simp only [show k + 1 ≠ 16 by simp at hk16; omega, ↓reduceIte]
    refine VDec.IR.IRReaches.conseq (by sep_perm)
      (ih xs' (k + 1)
        (phys - if xs.length * 2 = 0 then 0 else allocPhys (xs.length * 2))
        (slots - if xs.length * 2 = 0 then 0 else allocSlots (xs.length * 2))
        (SpqrFlatVecOwn Block 2 2 (baseSlicePtr + BitVec.ofNat 64 (k * 24)) .full (gf16ListLeBytes xs) ∗
          SpqrByteVecOwn Block (bufPts + BitVec.ofNat 64 (k * 24)) .full (gf16SerializeBe xs) ∗ R)
        (by simp at hk16; omega) (fun b hb => hmax b (by simp [hb]))
        (by rw [hcostP] at hphys; omega) (by rw [hcostS] at hslots; omega) ?_)
    refine VDec.IR.IRReaches.conseq ?_ hcont
    rw [hs_slice, hcostP, hcostS]
    simp only [List.map_cons, SpqrByteVecSliceOwn, slot_off24_next, Nat.sub_sub]; sep_perm

/-! ## 5. Main `PolyEncoder::into_pb` Theorem & Wrappers -/

set_option maxHeartbeats 400000 in
/-- Atom-level `AbiCallOk` for `PolyEncoder::into_pb` (`polyEncoderIntoPbAtom`). -/
theorem poly_encoder_into_pb_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (outPtr selfPtr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail allocSN deallocSN : Nat)
    (h384 : 384 ≤ maxReq)
    (hpl : EncIntoPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderIntoPbAtom pl)
    (hcode_drop : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom pl)
    (hro_190 : ctx ⊢ RODataAtomLoaded cst16_off190Atom pl)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ phys slots : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (unifiedRdlAllocSpec Heap Block maxReq allocPhys allocSlots phys slots allocSN))
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (unifiedRdlDeallocNoRefundSpec Heap Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr polyEncoderIntoPbAtom.id) ctx
      (polyEncoderIntoPbUnifiedSpec Heap Block maxReq allocPhys allocSlots
        outPtr selfPtr enc physAvail slotsAvail allocSN deallocSN) := by
  let mcs := max allocSN (32 + deallocSN)
  let callees := encIntoPbCallees pl Heap Block maxReq allocPhys allocSlots allocSN deallocSN
  have hcallees : VDec.Lift.CalleeAbiEnv onExit polyEncoderIntoPbAtom pl ctx mcs
      spqrPolyEncIntoPbMachCFG.symSigs callees :=
    calleeAbiEnv_6
      (calleeEntryOk_abi_atOffsets [0x38, 0x50, 0xe4, 0x1e8] rfl
        (fun off hoff => hpl.ven_enc_into_pb off (by simp at hoff; rcases hoff with rfl | rfl | rfl | rfl <;> decide))
        (fun _ ⟨p, s, hs⟩ => ⟨_, hs, {}, Nat.le_max_left _ _, halloc_ok p s⟩))
      (calleeEntryOk_abi_atOffsets [0x2c, 0x44, 0xd8, 0x1dc] rfl
        (fun off hoff => hpl.ven_enc_into_pb off (by simp at hoff; rcases hoff with rfl | rfl | rfl | rfl <;> decide))
        (fun _ hs => ⟨_, hs, {}, Nat.zero_le _, hshim_ok⟩))
      calleeEntryOk_data
      (calleeEntryOk_abi_target_atOffsets [0x28c] rfl
        (fun off hoff => hpl.ven_enc_into_pb off (by simp at hoff; subst hoff; decide))
        (fun _ ⟨bp, bss, p, s, hs⟩ =>
          ⟨dropGlueFlat16UnifiedSpec Heap Block 2 bp bss p s deallocSN, hs, {}, Nat.le_max_right _ _, by
            dsimp only [AtomSep.ObjLink.LinkPlacement.targetBase]; rw [BitVec.add_zero]
            exact drop_glue_poly16_unified_atom_ok Heap Block bp bss p s deallocSN
              hpl.toSpqrDropPlacement hcode_drop hdealloc_ok⟩))
      calleeEntryOk_data
      calleeEntryOk_data
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_ctx
    polyEncoderIntoPbAtom spqrPolyEncIntoPbMachCFG spqrPolyEncIntoPbHints spqrPolyEncIntoPbIR
    callees (polyEncoderIntoPbUnifiedSpec Heap Block maxReq allocPhys allocSlots
      outPtr selfPtr enc physAvail slotsAvail allocSN deallocSN) 2 0 mcs
    hcode spqrPolyEncIntoPb_decompiled spqrPolyEncIntoPb_all64 rfl rfl rfl rfl {} hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by omega))
  apply irFnOkAllocaCtx_abi2
  intro ab a0 a1 _hab
  dsimp only [polyEncoderIntoPbUnifiedSpec, VDec.IR.allocasUninit, spqrPolyEncIntoPbIR]
  have hro_pts : ctx ⊢ ptsTo (pl.atomAddr cst16_off190Atom.id) .discarded cst16_off190Atom.bytes :=
    Entails.trans hro_190 (roDataAtomLoaded_noRelocs rfl)
  ir_sep_apply (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hro_pts))
  ir_pure_left ⟨hx0, hx1, hout_bnd, hmax, hphys, hslots⟩
  subst hx0 hx1
  let disc : BitVec 32 := match enc.s with | .points _ => 0#32 | .polys _ => 1#32
  let srcXss : List (List GF16) :=
    match enc.s with | .points pts => pts.map Point.value | .polys polys => polys.map Poly.coefficients
  have hreorg : ∀ P Q R S T : SepProp, ∀ p q : Prop,
      (⌜p⌝ ∗ P ∗ Q ∗ R ∗ (⌜q⌝ ∗ S ∗ T)) = (⌜p ∧ q⌝ ∗ S ∗ P ∗ T ∗ Q ∗ R) := by
    intro P Q R S T p q
    exact AtomSep.Entails.antisymm
      (AtomSep.pure_sepConj_elim_left fun hp =>
        Entails.trans (by sep_perm : (P ∗ Q ∗ R ∗ (⌜q⌝ ∗ S ∗ T)) ⊢ ⌜q⌝ ∗ (S ∗ P ∗ T ∗ Q ∗ R))
          (AtomSep.pure_sepConj_elim_left fun hq => pure_sepConj_intro_left ⟨hp, hq⟩ Entails.rfl))
      (AtomSep.pure_sepConj_elim_left fun ⟨hp, hq⟩ =>
        pure_sepConj_intro_left hp (Entails.trans
          (pure_sepConj_intro_left hq Entails.rfl : _ ⊢ ⌜q⌝ ∗ (S ∗ P ∗ T ∗ Q ∗ R))
          (by sep_perm)))
  have henc_own :
      PolyEncoderOwn Block a1 .full enc =
        ∃ₛ pad0 pad1 : List (BitVec 8),
          ⌜(a1.toNat + 0x190 ≤ 2 ^ 64 ∧ pad0.length = 4 ∧ pad1.length = 4) ∧ srcXss.length = 16⌝ ∗
          ptsToU32 a1 .full disc ∗ ptsTo (a1 + 4#64) .full pad0 ∗
          Gf16VecSliceOwn Block (a1 + 8#64) srcXss ∗
          ptsToU32 (a1 + 0x188#64) .full enc.idx ∗ ptsTo (a1 + 0x18c#64) .full pad1 := by
    unfold PolyEncoderOwn; dsimp only [disc, srcXss]
    cases enc.s with
    | points pts =>
      simp only [pointSliceOwn_eq_gf16VecSliceOwn, List.length_map]
      congr 1; funext pad0; congr 1; funext pad1; exact hreorg _ _ _ _ _ _ _
    | polys polys =>
      simp only [polySliceOwn_eq_gf16VecSliceOwn, List.length_map]
      congr 1; funext pad0; congr 1; funext pad1; exact hreorg _ _ _ _ _ _ _
  refine VDec.IR.IRReaches.conseq (by rw [henc_own]; sep_perm : _ ⊢
      (∃ₛ pad0 pad1 : List (BitVec 8),
        ⌜(a1.toNat + 0x190 ≤ 2 ^ 64 ∧ pad0.length = 4 ∧ pad1.length = 4) ∧ srcXss.length = 16⌝ ∗
        ptsToU32 a1 .full disc ∗ ptsTo (a1 + 4#64) .full pad0 ∗
        Gf16VecSliceOwn Block (a1 + 8#64) srcXss ∗
        ptsToU32 (a1 + 0x188#64) .full enc.idx ∗ ptsTo (a1 + 0x18c#64) .full pad1) ∗
      ptsToUninit a0 0x38 ∗ Heap physAvail slotsAvail ∗ ptsToUninit (ab 0) 128 ∗
      ctx ∗ ptsTo (pl.atomAddr cst16_off190Atom.id) .discarded cst16_off190Atom.bytes) ?_
  ir_exists pad0; ir_exists pad1
  ir_pure_left ⟨⟨hself_bnd, hpad0, hpad1⟩, hsrc_len16⟩
  ir_enter; ir_steps
  ir_call rustNoAllocShimSpec
  · ir_steps
    ir_ualloc Heap, Block, maxReq, allocPhys, allocSlots, physAvail, slotsAvail, allocSN,
      (by simp only [show (BitVec.zeroExtend 64 (0x180#32 : BitVec 32)).toNat = 384 from rfl,
            show (BitVec.zeroExtend 64 (0x8#32 : BitVec 32)).toNat = 8 from rfl]
          exact ⟨by decide, h384, by decide, by decide, by omega, by omega⟩) with bufPts
    ir_pure_left ⟨hne_pts, hal16_pts, _, hbnd_pts⟩
    rw [show (BitVec.zeroExtend 64 (0x180#32 : BitVec 32)).toNat = 384 from rfl] at hbnd_pts ⊢
    have hal8_pts : bufPts.toNat % 8 = 0 := by omega
    ir_steps
    ir_branch hcbz_pts
    · exfalso; exact hne_pts (by simpa using hcbz_pts)
    · ir_enter
      ir_call rustNoAllocShimSpec
      · ir_steps
        ir_ualloc Heap, Block, maxReq, allocPhys, allocSlots,
          (physAvail - allocPhys 384), (slotsAvail - allocSlots 384), allocSN,
          (by simp only [show (BitVec.zeroExtend 64 (0x180#32 : BitVec 32)).toNat = 384 from rfl,
                show (BitVec.zeroExtend 64 (0x8#32 : BitVec 32)).toNat = 8 from rfl]
              exact ⟨by decide, h384, by decide, by decide, by omega, by omega⟩) with bufPolys
        ir_pure_left ⟨hne_polys, hal16_polys, _, hbnd_polys⟩
        rw [show (BitVec.zeroExtend 64 (0x180#32 : BitVec 32)).toNat = 384 from rfl] at hbnd_polys ⊢
        have hal8_polys : bufPolys.toNat % 8 = 0 := by omega
        ir_steps
        ir_branch hcbz_polys
        · exfalso; exact hne_polys (by simpa using hcbz_polys)
        · ir_enter
          have hab_split : ptsToUninit (ab 0) 128 =
              (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 0x10#64) 16 ∗
                ptsToUninit (ab 0 + 0x20#64) 16 ∗ ptsToUninit (ab 0 + 0x30#64) 4 ∗
                ptsToUninit (ab 0 + 0x34#64) 4 ∗ ptsToUninit (ab 0 + 0x38#64) 24 ∗
                ptsToUninit (ab 0 + 0x50#64) 48) := by
            have h1 : ptsToUninit (ab 0) 128 = ptsToUninit (ab 0) (16 + 112) := rfl
            have h2 : ptsToUninit (ab 0 + 0x10#64) 112 = ptsToUninit (ab 0 + 0x10#64) (16 + 96) := rfl
            have h3 : ptsToUninit (ab 0 + 0x20#64) 96 = ptsToUninit (ab 0 + 0x20#64) (16 + 80) := rfl
            have h4 : ptsToUninit (ab 0 + 0x30#64) 80 = ptsToUninit (ab 0 + 0x30#64) (4 + 76) := rfl
            have h5 : ptsToUninit (ab 0 + 0x34#64) 76 = ptsToUninit (ab 0 + 0x34#64) (4 + 72) := rfl
            have h6 : ptsToUninit (ab 0 + 0x38#64) 72 = ptsToUninit (ab 0 + 0x38#64) (24 + 48) := rfl
            rw [h1, ptsToUninit_add (by decide), show BitVec.ofNat 64 16 = 0x10#64 from rfl,
              h2, ptsToUninit_add (by decide), show ab 0 + 0x10#64 + BitVec.ofNat 64 16 = ab 0 + 0x20#64 by rw [BitVec.add_assoc]; rfl,
              h3, ptsToUninit_add (by decide), show ab 0 + 0x20#64 + BitVec.ofNat 64 16 = ab 0 + 0x30#64 by rw [BitVec.add_assoc]; rfl,
              h4, ptsToUninit_add (by decide), show ab 0 + 0x30#64 + BitVec.ofNat 64 4 = ab 0 + 0x34#64 by rw [BitVec.add_assoc]; rfl,
              h5, ptsToUninit_add (by decide), show ab 0 + 0x34#64 + BitVec.ofNat 64 4 = ab 0 + 0x38#64 by rw [BitVec.add_assoc]; rfl,
              h6, ptsToUninit_add (by decide), show ab 0 + 0x38#64 + BitVec.ofNat 64 24 = ab 0 + 0x50#64 by rw [BitVec.add_assoc]; rfl]
          have hq10 : ptsTo (ab 0 + 0x10#64) .full (leBytes128 (word128OfBytesLE cst16_off190Atom.bytes 0)) =
              (ptsToU64 (ab 0 + 0x10#64) .full 0#64 ∗ ptsToU64 (ab 0 + 0x18#64) .full 16#64) := by
            have h190 : leBytes128 (word128OfBytesLE cst16_off190Atom.bytes 0) =
                leBytes128 ((16#64 : BitVec 64) ++ 0#64) := rfl
            rw [h190, leBytes128_pair64, ← pair64_eq]; simp only [BitVec.add_assoc]; rfl
          have huninit72 : (ptsToUninit (ab 0 + 0x38#64) 24 ∗ ptsToUninit (ab 0 + 0x50#64) 48) =
              ptsToUninit (ab 0 + 0x38#64) 72 := by
            symm
            have h6 : ptsToUninit (ab 0 + 0x38#64) 72 = ptsToUninit (ab 0 + 0x38#64) (24 + 48) := rfl
            rw [h6, ptsToUninit_add (by decide), show ab 0 + 0x38#64 + BitVec.ofNat 64 24 = ab 0 + 0x50#64 by rw [BitVec.add_assoc]; rfl]
          obtain ⟨x0, xs15, hxs_cons⟩ : ∃ x0 xs15, srcXss = x0 :: xs15 := by
            cases h : srcXss with | nil => simp [h] at hsrc_len16 | cons a xs => exact ⟨a, xs, rfl⟩
          have hxs15_len : 0 + xs15.length + 1 = 16 := by rw [hxs_cons, List.length_cons] at hsrc_len16; omega
          have hreqs_eq : (x0 :: xs15).map (fun b => b.length * 2) = encIntoPbReqs enc := by
            rw [← hxs_cons]; dsimp only [srcXss, encIntoPbReqs]; cases enc.s <;> simp [List.map_map]
          have hmax_xs : ∀ b ∈ (x0 :: xs15), b.length * 2 ≤ maxReq := fun b hb =>
            hmax (b.length * 2) (by rw [← hreqs_eq]; exact List.mem_map.mpr ⟨b, hb, rfl⟩)
          ir_sep_rw [hab_split]
          ir_steps
          rw [show callees.symAddr 5 = pl.atomAddr cst16_off190Atom.id by
            dsimp only [callees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, spqrPolyEncIntoPbMachCFG,
              AtomSep.ObjLink.LinkPlacement.targetBase, cst16_off190Atom]
            exact BitVec.add_zero _]
          ir_steps
          have hidx_trunc : (enc.idx.zeroExtend 64).truncate 32 = enc.idx := by bv_solve
          rw [show (16 : BitVec 64) = 16#64 from rfl, hq10, hidx_trunc]
          ir_branch hbit
          · cases hs : enc.s with
            | polys polys =>
              have hdisc1 : disc = 1#32 := by simp [disc, hs]
              rw [hdisc1] at hbit; exact absurd hbit (by decide)
            | points pts =>
              have hdisc0 : disc = 0#32 := by simp [disc, hs]
              have hpb_eq : enc.intoPb = { idx := enc.idx, pts := srcXss.map gf16SerializeBe, polys := [] } := by
                dsimp only [srcXss]; simp [PolyEncoder.intoPb, hs, List.map_map, gf16SerializeBe, Function.comp_def]
              rw [hdisc0]
              ir_enter
              refine VDec.IR.IRReaches.conseq ?_
                (pts_outer_loop_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN
                  a1 a0 (a1 + 8#64) bufPts hbnd_pts xs15 x0 0
                  (physAvail - allocPhys 384 - allocPhys 384)
                  (slotsAvail - allocSlots 384 - allocSlots 384)
                  (ptsToU64 (ab 0 + 0x18#64) .full 16#64 ∗ ptsToU64 (ab 0 + 0x20#64) .full bufPolys ∗
                    ptsToU64 (ab 0 + 0x28#64) .full 0#64 ∗ ptsToU32 (ab 0 + 0x30#64) .full enc.idx ∗
                    ptsToUninit (ab 0 + 0x34#64) 4 ∗ ptsToUninit (ab 0 + 0x50#64) 48 ∗
                    ptsToUninit a0 0x38 ∗ ptsToU32 a1 .full 0#32 ∗ ptsTo (a1 + 4#64) .full pad0 ∗
                    ptsToU32 (a1 + 0x188#64) .full enc.idx ∗ ptsTo (a1 + 0x18c#64) .full pad1 ∗
                    ptsToUninit bufPolys 384 ∗ Block bufPts 384 ∗ Block bufPolys 384 ∗
                    ctx ∗ ptsTo (pl.atomAddr cst16_off190Atom.id) .discarded cst16_off190Atom.bytes)
                  hxs15_len hmax_xs (by rw [hreqs_eq]; omega) (by rw [hreqs_eq]; omega) ?_)
              · simp only [Nat.zero_mul, BitVec.add_zero, show (xs15.length + 1) * 24 = 384 by omega,
                  show BitVec.zeroExtend 64 (0x10#32 : BitVec 32) = 16#64 from rfl, ← hxs_cons]
                sep_perm
              · rw [hreqs_eq, ← hxs_cons]
                simp only [Nat.zero_mul, BitVec.add_zero, Nat.sub_sub,
                  show allocPhys 384 + allocPhys 384 = 2 * allocPhys 384 by omega,
                  show allocSlots 384 + allocSlots 384 = 2 * allocSlots 384 by omega]
                have hep := enc_epilogue_ir (pl := pl) Heap Block maxReq allocPhys allocSlots allocSN deallocSN
                  (ab := ab) (tailPost := VDec.Lift.abiCallPost
                    (polyEncoderIntoPbUnifiedSpec Heap Block maxReq allocPhys allocSlots a0 a1 enc physAvail slotsAvail allocSN deallocSN)
                    [.i64 a0, .i64 a1] 0)
                  a0 a1 bufPts bufPolys 0#32 enc.idx pad0 pad1 srcXss
                  (srcXss.map gf16SerializeBe) []
                  (physAvail - (2 * allocPhys 384 + intoPbCostGen allocPhys (encIntoPbReqs enc)))
                  (slotsAvail - (2 * allocSlots 384 + intoPbCostGen allocSlots (encIntoPbReqs enc)))
                  hout_bnd hself_bnd hpad0 hpad1 hsrc_len16 (by simp [hsrc_len16]) (Nat.zero_le 16)
                  hne_pts hal8_pts hbnd_pts hne_polys hal8_polys hbnd_polys
                refine VDec.IR.IRReaches.conseq ?_ (VDec.IR.IRReaches.mono_posts (fun rv => ?_) (fun _ => Entails.rfl) hep)
                · rw [← huninit72]
                  have hl16 : (srcXss.map gf16SerializeBe).length = 16 := by simp [hsrc_len16]
                  rw [hl16]
                  simp only [SpqrByteVecSliceOwn, List.length_nil, Nat.sub_self, Nat.sub_zero,
                    Nat.zero_mul, BitVec.add_zero, ptsToUninit_zero, emp_sepConj, show 16 * 24 = 384 from rfl]
                  sep_cancel
                · cases rv with
                  | nil => rw [hpb_eq]; exact Entails.rfl
                  | cons _ _ => exact Entails.rfl
          · cases hs : enc.s with
            | points pts =>
              have hdisc0 : disc = 0#32 := by simp [disc, hs]
              rw [hdisc0] at hbit; exact absurd hbit (by decide)
            | polys polys =>
              have hdisc1 : disc = 1#32 := by simp [disc, hs]
              have hpb_eq : enc.intoPb = { idx := enc.idx, pts := [], polys := srcXss.map gf16SerializeBe } := by
                dsimp only [srcXss]; simp [PolyEncoder.intoPb, hs, List.map_map, Poly.serialize, gf16SerializeBe]
              rw [hdisc1]
              ir_enter
              refine VDec.IR.IRReaches.conseq ?_
                (polys_outer_loop_ir Heap Block maxReq allocPhys allocSlots allocSN deallocSN
                  a1 a0 (a1 + 8#64) bufPolys hbnd_polys xs15 x0 0
                  (physAvail - allocPhys 384 - allocPhys 384)
                  (slotsAvail - allocSlots 384 - allocSlots 384)
                  (ptsToU64 (ab 0) .full 16#64 ∗ ptsToU64 (ab 0 + 8#64) .full bufPts ∗
                    ptsToU64 (ab 0 + 0x10#64) .full 0#64 ∗ ptsToU32 (ab 0 + 0x30#64) .full enc.idx ∗
                    ptsToUninit (ab 0 + 0x34#64) 4 ∗ ptsToUninit (ab 0 + 0x38#64) 24 ∗
                    ptsToUninit a0 0x38 ∗ ptsToU32 a1 .full 1#32 ∗ ptsTo (a1 + 4#64) .full pad0 ∗
                    ptsToU32 (a1 + 0x188#64) .full enc.idx ∗ ptsTo (a1 + 0x18c#64) .full pad1 ∗
                    ptsToUninit bufPts 384 ∗ Block bufPts 384 ∗ Block bufPolys 384)
                  hxs15_len hmax_xs (by rw [hreqs_eq]; omega) (by rw [hreqs_eq]; omega) ?_)
              · simp only [Nat.zero_mul, BitVec.add_zero, show (xs15.length + 1) * 24 = 384 by omega,
                  show BitVec.zeroExtend 64 (0x10#32 : BitVec 32) = 16#64 from rfl, ← hxs_cons]
                sep_cancel
              · rw [hreqs_eq, ← hxs_cons]
                simp only [Nat.zero_mul, BitVec.add_zero, Nat.sub_sub,
                  show allocPhys 384 + allocPhys 384 = 2 * allocPhys 384 by omega,
                  show allocSlots 384 + allocSlots 384 = 2 * allocSlots 384 by omega]
                have hep := enc_epilogue_ir (pl := pl) Heap Block maxReq allocPhys allocSlots allocSN deallocSN
                  (ab := ab) (tailPost := VDec.Lift.abiCallPost
                    (polyEncoderIntoPbUnifiedSpec Heap Block maxReq allocPhys allocSlots a0 a1 enc physAvail slotsAvail allocSN deallocSN)
                    [.i64 a0, .i64 a1] 0)
                  a0 a1 bufPts bufPolys 1#32 enc.idx pad0 pad1 srcXss
                  [] (srcXss.map gf16SerializeBe)
                  (physAvail - (2 * allocPhys 384 + intoPbCostGen allocPhys (encIntoPbReqs enc)))
                  (slotsAvail - (2 * allocSlots 384 + intoPbCostGen allocSlots (encIntoPbReqs enc)))
                  hout_bnd hself_bnd hpad0 hpad1 hsrc_len16 (Nat.zero_le 16) (by simp [hsrc_len16])
                  hne_pts hal8_pts hbnd_pts hne_polys hal8_polys hbnd_polys
                refine VDec.IR.IRReaches.conseq ?_ (VDec.IR.IRReaches.mono_posts (fun rv => ?_) (fun _ => Entails.rfl) hep)
                · rw [← huninit72]
                  have hl16 : (srcXss.map gf16SerializeBe).length = 16 := by simp [hsrc_len16]
                  rw [hl16]
                  simp only [SpqrByteVecSliceOwn, List.length_nil, Nat.sub_self, Nat.sub_zero,
                    Nat.zero_mul, BitVec.add_zero, ptsToUninit_zero, emp_sepConj, show 16 * 24 = 384 from rfl]
                  sep_perm
                · cases rv with
                  | nil => rw [hpb_eq]; exact Entails.rfl
                  | cons _ _ => exact Entails.rfl
      · rfl
  · rfl

/-- `AllocIface`-parameterized `PolyEncoder::into_pb` contract. -/
theorem poly_encoder_into_pb_alloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : AllocIface onExit pl ctx) (outPtr selfPtr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail : Nat)
    (h384 : 384 ≤ A.maxReq)
    (hpl : EncIntoPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderIntoPbAtom pl)
    (hcode_drop : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom pl)
    (hro_190 : ctx ⊢ RODataAtomLoaded cst16_off190Atom pl)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec) :
    AbiCallOk onExit (pl.atomAddr polyEncoderIntoPbAtom.id) ctx
      (polyEncoderIntoPbUnifiedSpec A.Heap A.Block A.maxReq A.allocPhys A.allocSlots
        outPtr selfPtr enc physAvail slotsAvail A.allocStackNeed A.freeStackNeed) :=
  poly_encoder_into_pb_unified_atom_ok A.Heap A.Block A.maxReq A.allocPhys A.allocSlots
    outPtr selfPtr enc physAvail slotsAvail A.allocStackNeed A.freeStackNeed
    h384 hpl hcode hcode_drop hro_190 hshim_ok A.alloc_ok A.dealloc_noRefund_ok

/-- Atom-level `AbiCallOk` for `PolyEncoder::into_pb` (`polyEncoderIntoPbAtom`). -/
theorem poly_encoder_into_pb_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr selfPtr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail allocSN deallocSN : Nat)
    (hpl : EncIntoPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderIntoPbAtom pl)
    (hcode_drop : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom pl)
    (hro_190 : ctx ⊢ RODataAtomLoaded cst16_off190Atom pl)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ phys slots : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block phys slots allocSN))
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr polyEncoderIntoPbAtom.id) ctx
      (polyEncoderIntoPbSpec m outPtr selfPtr enc physAvail slotsAvail allocSN deallocSN) := by
  have h := poly_encoder_into_pb_unified_atom_ok m.Heap m.Block MAX_MALLOC_REQ
    mallocPhysCost mallocSlotsCost outPtr selfPtr enc physAvail slotsAvail allocSN deallocSN
    (by dsimp [MAX_MALLOC_REQ]; decide) hpl hcode hcode_drop hro_190 hshim_ok halloc_ok
    (dealloc_noRefund_of_mallocng m hdealloc_ok)
  refine AbiCallOk.conseq
    (spec := polyEncoderIntoPbUnifiedSpec m.Heap m.Block MAX_MALLOC_REQ
      mallocPhysCost mallocSlotsCost outPtr selfPtr enc physAvail slotsAvail allocSN deallocSN)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_) h
  · dsimp only [polyEncoderIntoPbSpec, polyEncoderIntoPbUnifiedSpec]
    rw [intoPbPhysCost_eq_gen, intoPbSlotsCost_eq_gen]; exact Entails.rfl
  · dsimp only [polyEncoderIntoPbSpec, polyEncoderIntoPbUnifiedSpec]
    rw [intoPbPhysCost_eq_gen, intoPbSlotsCost_eq_gen]; exact Entails.rfl

end LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPb
