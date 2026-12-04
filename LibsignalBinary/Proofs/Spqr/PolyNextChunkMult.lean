/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.CpuCheck -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.Gf16Reduce
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.PolyInterpPrep
import LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon
import LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops

/-!
# SPQR v1.6.0 `PolyEncoder::next_chunk` Inner `parallel_mult` Loops (`PolyNextChunkMult`)

Proves the inlined `GF16` `parallel_mult` (`0x0b74 .. 0x0f08`, accelerated `PMULL` pair loop +
odd tail with lazy `Once::call`) inside `<PolyEncoder as Encoder>::next_chunk` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkMult

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU8 ptsToU16 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  sepConj_mono sepConj_mono_right bupd_mono bupd_sepConj bupd_frame_r
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (GF16 parallelMult mul2U16)
open CryptoVerification.LibsignalSpqrV1.reduce (reduceByteEntry)
open LibsignalBinary.Proofs.Spqr.Defs (gf16ListLeBytes gf16ListLeBytes_length)
open LibsignalBinary.Proofs.Spqr.CpuCheck (
  storageAtom forceVtableAtom SpqrCpuInitDeps storage_add16_align4
)
open LibsignalBinary.Proofs.Spqr.Gf16Reduce (
  reduceBytesAtom dup_roData_reduceBytes ubfx16_x9_eq zext64_trunc32_xor
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (
  gf16Mul2UnreducedAtom SpqrCpuStorageHwReady SpqrOnceStorageAt SpqrOnceStorageInv
  spqrCpuStorageReadyAt_hw spqrOnceStorageInv_of_ready reaches_pure_4th
  spqrOnceCallUnpackedSpec_frameX16 spqrOnceCallUnpackedSpec_frameX30 spqr_once_call_unpacked_sym_ok
  mul2UnreducedOut gf16Mul2UnreducedSpec_frameX16 gf16Mul2UnreducedSpec_frameX30
  gf16_mul2_unreduced_atom_ok polyReduce_polyMul_comm
  lsr56_unred_eq lsr32_unred_eq trunc32_unred_eq eor_reduce_final_eq
)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyEncoderNextChunkAtom gf16ListLeBytes_cons gf16ListLeBytes_append)
open LibsignalBinary.Proofs.Spqr.PolyInterpPrep (
  SpqrPolyInterpCodeCtx resolveTarget_atom_8 resolveTarget_atom_16 drop_ro_u16_at
  pack_storage_hw_ready lsl1_ofNat_eq reaches_unpack_init reaches_unpack_ready
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (SpqrPolyNextChunkPlacement)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon (bv_add_ofNat_add)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops (reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall (reaches_bupd_from_2nd X29SimdPres reaches_x29SimdPres)
open LibsignalBinary.Generated.Spqr (lanon_ee2a7c9dd87421076c4efda6f1cccc03_234AtomId)

attribute [local simp]
  spqrOnceCallUnpackedSpec_frameX16 spqrOnceCallUnpackedSpec_frameX30
  gf16Mul2UnreducedSpec_frameX16 gf16Mul2UnreducedSpec_frameX30

/-! ## 1. Pure Bit-Reduction & `GF16` Slice-Splitting Helpers -/

private theorem lsr56_eq (a b1 b2 : BitVec 16) :
    mul2UnreducedOut a b1 b2 >>> 56 =
      BitVec.zeroExtend 64 (((CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul b1 a) >>> 24).truncate 8) :=
  lsr56_unred_eq a b1 b2

private theorem lsr32_eq (a b1 b2 : BitVec 16) :
    mul2UnreducedOut a b1 b2 >>> 32 =
      BitVec.zeroExtend 64 (CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul b1 a) :=
  lsr32_unred_eq a b1 b2

private theorem lsr24_unred_low (a b1 b2 : BitVec 16) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (mul2UnreducedOut a b1 b2)) >>> 24)) =
      BitVec.zeroExtend 64 (((CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul b2 a) >>> 24).truncate 8) := by
  rw [trunc32_unred_eq]; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases hk8 : k < 8
  · simp [hk, hk8, show k < 32 by omega, show 24 + k < 32 by omega, show 24 + k < 64 by omega]
  · by_cases hk32 : k < 32
    · rw [BitVec.getLsbD_of_ge _ (24 + k) (by omega)]
      simp [hk, hk8, hk32, show 24 + k < 64 by omega]
    · simp [hk, hk8, hk32]

private theorem trunc16_sext16 (v : BitVec 16) :
    (BitVec.zeroExtend 64 (BitVec.signExtend 32 v)).truncate 16 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp only [hk, show k < 32 by omega, show k < 64 by omega, decide_true, Bool.true_and, ↓reduceIte]

theorem trunc16_zext16 (v : BitVec 16) : (BitVec.zeroExtend 64 v).truncate 16 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.truncate_eq_setWidth, hk]

private theorem trunc16_mov_w (x : BitVec 64) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 x)))).truncate 16 = x.truncate 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.truncate_eq_setWidth, hk, show k < 64 by omega]

private theorem ptsTo_gf16_pair_split (base : BitVec 64) (done cs : List GF16) (b1 b2 : GF16)
    (p : Nat) (hdone : done.length = 2 * p)
    (hbnd : base.toNat + 2 * (done.length + (cs.length + 2)) ≤ 2 ^ 64) :
    ptsTo base .full (gf16ListLeBytes (done ++ b1 :: b2 :: cs)) =
      (ptsTo base .full (gf16ListLeBytes done) ∗
       ptsToU16 (base + BitVec.ofNat 64 (4 * p)) .full b1.value ∗
       ptsToU16 (base + BitVec.ofNat 64 (4 * p + 2)) .full b2.value ∗
       ptsTo (base + BitVec.ofNat 64 (4 * (p + 1))) .full (gf16ListLeBytes cs)) := by
  rw [gf16ListLeBytes_append]
  have hd_len : (gf16ListLeBytes done).length = 4 * p := by
    rw [gf16ListLeBytes_length, hdone]; omega
  have hc_len : (gf16ListLeBytes (b1 :: b2 :: cs)).length = 4 + 2 * cs.length := by
    rw [gf16ListLeBytes_length]; simp; omega
  rw [ptsTo_append (by rw [hd_len, hc_len]; omega), hd_len,
      gf16ListLeBytes_cons, ptsTo_append (by
        rw [show (leBytes16 b1.value).length = 2 from rfl, gf16ListLeBytes_length]; simp; omega),
      show (leBytes16 b1.value).length = 2 from rfl,
      bv_add_ofNat_add base (4 * p) 2,
      gf16ListLeBytes_cons, ptsTo_append (by
        rw [show (leBytes16 b2.value).length = 2 from rfl, gf16ListLeBytes_length]; omega),
      show (leBytes16 b2.value).length = 2 from rfl,
      bv_add_ofNat_add base (4 * p + 2) 2, show 4 * p + 2 + 2 = 4 * (p + 1) by omega]
  simp only [ptsToU16]

theorem ptsTo_gf16_single_split (base : BitVec 64) (done : List GF16) (b : GF16)
    (m : Nat) (hdone : done.length = m) (hbnd : base.toNat + 2 * (m + 1) ≤ 2 ^ 64) :
    ptsTo base .full (gf16ListLeBytes (done ++ [b])) =
      (ptsTo base .full (gf16ListLeBytes done) ∗
       ptsToU16 (base + BitVec.ofNat 64 (2 * m)) .full b.value) := by
  rw [gf16ListLeBytes_append, gf16ListLeBytes_cons, PolyBase.gf16ListLeBytes_nil, List.append_nil]
  have hd_len : (gf16ListLeBytes done).length = 2 * m := by
    rw [gf16ListLeBytes_length, hdone]; omega
  rw [ptsTo_append (by rw [hd_len, show (leBytes16 b.value).length = 2 from rfl]; omega), hd_len]
  rfl

private theorem uninit16_pair_degrade (p1 p2 : BitVec 64) (w1 w2 : BitVec 64) :
    (ptsToU64 p1 .full w1 ∗ ptsToU64 p2 .full w2) ⊢
      |==> (ptsToUninit p1 8 ∗ ptsToUninit p2 8) :=
  Entails.trans (sepConj_mono (ptsTo_uninit_of_full p1 (leBytes64 w1))
    (ptsTo_uninit_of_full p2 (leBytes64 w2))) (bupd_sepConj _ _)

private theorem drop_ro_u16_4th {addr : BitVec 64} {v : BitVec 16} {A B C rest : SepProp} :
    (A ∗ B ∗ C ∗ ptsToU16 addr .discarded v ∗ rest) ⊢ (A ∗ B ∗ C ∗ rest) :=
  sepConj_mono_right A (drop_ro_u16_at (B := C))

private theorem pull_ctx_regs {ctx : SepProp} {rb : MachineRegs} {A B C D E R : SepProp} :
    (A ∗ B ∗ C ∗ D ∗ E ∗ (ctx ∗ regsOwn rb ∗ R)) ⊢
      ctx ∗ regsOwn rb ∗ (A ∗ B ∗ C ∗ D ∗ E ∗ R) := by sep_perm

/-! ## 2. Odd-Element Tail (`0x0e58 .. 0x0f08`) & Accelerated Pair Loop (`0x0d80 .. 0x0f08`) -/

section Loops
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}

set_option maxHeartbeats 800000 in
/-- Odd-element tail (`0x0e58 .. 0x0f08`) multiplying `clonePtr[n - 1]` by `yk`. -/
private theorem mult_odd_tail [SepPersistent ctx]
    {hwcapStackNeed subCap : Nat}
    {lseAddr : BitVec 64} {dqLse : Dfrac} {lseFlag : BitVec 8} {hwcapInv : SepProp}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hctx_interp : ctx ⊢ SpqrPolyInterpCodeCtx pl)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv)
    (sp' clonePtr : BitVec 64) (done : List GF16) (bLast yk : GF16) (n : Nat)
    (rb0 rb : MachineRegs) (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hn1 : 1 ≤ n) (hn_max : n ≤ 65536) (hdone : done.length = n - 1)
    (hsp_align : sp'.toNat % 16 = 0) (hsp_bnd : sp'.toNat + 0x5b0 ≤ 2 ^ 64)
    (honce_sn : 128 + hwcapStackNeed ≤ subCap)
    (hclone_al : clonePtr.toNat % 2 = 0) (hclone_bnd : clonePtr.toNat + 2 * n ≤ 2 ^ 64)
    (hx29_0 : rb0.x29 = sp' + 0x550#64)
    (hsp_c : rb.sp = sp') (hx19 : rb.x19 = BitVec.ofNat 64 (n - 1))
    (hx23 : rb.x23.truncate 16 = yk.value)
    (hx24 : rb.x24 = BitVec.ofNat 64 n) (hx26 : rb.x26 = clonePtr)
    (hx27 : rb.x27 = 24#64) (hpres : X29SimdPres rb0 rb)
    (hk : ∀ rb_out : MachineRegs,
      rb_out.sp = sp' → rb_out.x24 = BitVec.ofNat 64 n → rb_out.x25 = rb.x25 →
      rb_out.x26 = clonePtr → rb_out.x27 = 24#64 → rb_out.x28 = rb.x28 →
      X29SimdPres rb0 rb_out →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xf08)
        (ctx ∗ regsOwn rb_out ∗ StackBelow sp' subCap ∗
         ptsToUninit (sp' + 0x4f0#64) 8 ∗ ptsToUninit (sp' + 0x510#64) 8 ∗
         ptsTo clonePtr .full (gf16ListLeBytes (done ++ parallelMult yk [bLast])) ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ frameR) postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xe58)
      (ctx ∗ regsOwn rb ∗ StackBelow sp' subCap ∗
       ptsToUninit (sp' + 0x4f0#64) 8 ∗ ptsToUninit (sp' + 0x510#64) 8 ∗
       ptsTo clonePtr .full (gf16ListLeBytes (done ++ [bLast])) ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ frameR) postGoal := by
  have hcode_unred : ctx ⊢ CodeAtomLoaded gf16Mul2UnreducedAtom pl :=
    Entails.trans hctx_interp (by unfold SpqrPolyInterpCodeCtx Gf16.Gf16CodeCtx; sep_cancel)
  have hroRed : ctx ⊢ RODataAtomLoaded reduceBytesAtom pl :=
    Entails.trans hctx_interp (by unfold SpqrPolyInterpCodeCtx Gf16.Gf16CodeCtx; sep_cancel)
  have hunred_ok := gf16_mul2_unreduced_atom_ok (onExit := onExit) hcode_unred
  have _v_e84 := hpl.ven_next_chunk 0xe84 (by decide)
  have _v_ee4 := hpl.ven_next_chunk 0xee4 (by decide)
  have hsplit := ptsTo_gf16_single_split clonePtr done bLast (n - 1) hdone (by omega)
  have hlsl_m : (BitVec.ofNat 64 (n - 1)) <<< 1 = BitVec.ofNat 64 (2 * (n - 1)) :=
    lsl1_ofNat_eq (by omega)
  have hred_id : reduceBytesAtom.id = lanon_ee2a7c9dd87421076c4efda6f1cccc03_234AtomId := rfl
  have hjoin_e80 : ∀ rb_m : MachineRegs,
      rb_m.sp = sp' → rb_m.x0.truncate 16 = bLast.value → rb_m.x1.truncate 16 = yk.value →
      rb_m.x19 = BitVec.ofNat 64 (n - 1) → rb_m.x24 = BitVec.ofNat 64 n →
      rb_m.x25 = rb.x25 → rb_m.x26 = clonePtr → rb_m.x27 = 24#64 → rb_m.x28 = rb.x28 →
      X29SimdPres rb0 rb_m →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xe80)
        (ctx ∗ regsOwn rb_m ∗ StackBelow sp' subCap ∗
         ptsToUninit (sp' + 0x4f0#64) 8 ∗ ptsToUninit (sp' + 0x510#64) 8 ∗
         ptsTo clonePtr .full (gf16ListLeBytes done) ∗
         ptsToU16 (clonePtr + BitVec.ofNat 64 (2 * (n - 1))) .full bLast.value ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrCpuStorageHwReady pl ∗ hwcapInv ∗ frameR) postGoal := by
    intro rb_m hsp_m hx0_m hx1_m hx19_m hx24_m hx25_m hx26_m hx27_m hx28_m hpres_m
    have hrb_m : rb_m = { rb_m with
          sp := sp', x19 := BitVec.ofNat 64 (n - 1),
          x24 := BitVec.ofNat 64 n, x25 := rb.x25, x26 := clonePtr, x27 := 24#64, x28 := rb.x28 } := by
      cases rb_m; dsimp only at hsp_m hx19_m hx24_m hx25_m hx26_m hx27_m hx28_m
      subst hsp_m hx19_m hx24_m hx25_m hx26_m hx27_m hx28_m; rfl
    rw [hrb_m] at hx0_m hx1_m ⊢; clear hrb_m
    have hpres_m' : X29SimdPres rb0 _ := hpres_m.congr
    sym_steps to 0xe84
    sym_call hunred_ok
    refine reaches_x29SimdPres hpres_m' ‹CalleeSavedPreserved _ _› fun hpres_u => ?_
    clear ‹CalleeSavedPreserved _ _›
    refine reaches_pure_4th fun ⟨hx0_u, _⟩ => ?_
    have hz0 : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)))).truncate 16 = 0#16 := rfl
    rw [hx0_m, hx1_m, hz0] at hx0_u; rw [hx0_u]
    let p := CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul yk.value bLast.value
    sym_steps to 0xe98
    rw [lsr56_eq bLast.value yk.value 0#16, lsr32_eq bLast.value yk.value 0#16]
    refine Reaches.mono_pre (dup_roData_reduceBytes hroRed ((p >>> 24).truncate 8)) ?_
    sym_steps to 0xea0
    refine Reaches.mono_pre drop_ro_u16_at ?_
    rw [zext64_trunc32_xor p ((reduceByteEntry ((p >>> 24).truncate 8)).zeroExtend 32 <<< 8)]
    sym_steps to 0xea4; rw [ubfx16_x9_eq]
    refine Reaches.mono_pre (dup_roData_reduceBytes hroRed
      (((p ^^^ ((reduceByteEntry ((p >>> 24).truncate 8)).zeroExtend 32 <<< 8)) >>> 16).truncate 8)) ?_
    sym_steps to 0xeac; refine Reaches.mono_pre drop_ro_u16_at ?_
    rw [← hlsl_m]; sym_steps to 0xf08; rw [hlsl_m]
    have hval : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
        (reduceByteEntry (((p ^^^ ((reduceByteEntry ((p >>> 24).truncate 8)).zeroExtend 32 <<< 8)) >>> 16).truncate 8)) ^^^
        BitVec.zeroExtend 64 (p ^^^ ((reduceByteEntry ((p >>> 24).truncate 8)).zeroExtend 32 <<< 8))))).truncate 16 =
        CryptoVerification.LibsignalSpqrV1.unaccelerated.mul bLast.value yk.value :=
      (eor_reduce_final_eq p).trans (polyReduce_polyMul_comm bLast.value yk.value)
    rw [hval]
    have hjoin := (ptsTo_gf16_single_split clonePtr done
      ⟨CryptoVerification.LibsignalSpqrV1.unaccelerated.mul bLast.value yk.value⟩
      (n - 1) hdone (by omega)).symm
    refine reaches_perm_from_2nd (hk _ rfl rfl rfl rfl rfl rfl hpres_u.congr) ?_
    dsimp only [parallelMult]
    sep_rw [hjoin]; sep_rw [spqrOnceStorageInv_of_ready pl]; sep_perm
  have hx29_rb : rb.x29 = sp' + 0x550#64 := hpres.x29.trans hx29_0
  have hrb : rb = { rb with
        sp := sp', x19 := BitVec.ofNat 64 (n - 1), x24 := BitVec.ofNat 64 n,
        x26 := clonePtr, x27 := 24#64, x29 := sp' + 0x550#64 } := by
    cases rb; dsimp only at hsp_c hx19 hx24 hx26 hx27 hx29_rb
    subst hsp_c hx19 hx24 hx26 hx27 hx29_rb; rfl
  rw [hrb] at hx23 hpres ⊢; clear hrb
  have hpres' : X29SimdPres rb0 _ := hpres
  rw [hsplit]; unfold SpqrOnceStorageInv
  simp only [Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_right]
  apply Reaches.exists_left; intro init; cases init
  · -- `init = false`: first-time `Once::call` at `0xee4`
    dsimp only [SpqrOnceStorageAt]
    refine reaches_unpack_init pl hpl.interp.gf16.storage_align (by sep_cancel; exact Entails.rfl)
      fun halign hbnd => ?_
    have halign4 := storage_add16_align4 halign hbnd
    refine Reaches.mono_pre pull_ctx_regs ?_
    conv => arg 3; dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE, storageAtom,
      Carbon.ObjLink.ObjDataAtom.id]
    dsimp only [storageAtom, Carbon.ObjLink.ObjDataAtom.id] at halign4
    sym_steps to 0xe60; rw [resolveTarget_atom_16]; sym_steps to 0xebc
    try rw [resolveTarget_atom_8]
    have hsub40 : (sp' + 0x550#64) - 0x40#64 = sp' + 0x510#64 := by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    have hsub60 : (sp' + 0x550#64) - 0x60#64 = sp' + 0x4f0#64 := by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    sym_steps to 0xedc; try rw [hsub40, hsub60]
    sym_steps to 0xee4
    have hx0_once : (pl.atomAddr storageAtom.id + 8#64) + 8#64 = pl.atomAddr storageAtom.id + 16#64 := by
      rw [BitVec.add_assoc]; rfl
    have honce := spqr_once_call_unpacked_sym_ok (sp' + 0x4f0#64) (sp' + 0x510#64)
      lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv hcpu
    have _hp_once : ((pl.atomAddr storageAtom.id + 8#64) + 8#64) = pl.atomAddr storageAtom.id + 16#64 ∧
        sp' + 0x4f0#64 = sp' + 0x4f0#64 ∧
        pl.atomAddr forceVtableAtom.id = pl.atomAddr forceVtableAtom.id ∧
        (pl.atomAddr storageAtom.id).toNat % 8 = 0 ∧
        (pl.atomAddr storageAtom.id).toNat + 24 ≤ 2 ^ 48 := ⟨hx0_once, rfl, rfl, halign, hbnd⟩
    conv => arg 3; simp only [show (3#32 : BitVec 32) = VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE from rfl]
    sym_call honce
    refine reaches_x29SimdPres hpres' ‹CalleeSavedPreserved _ _› fun hpres_o => ?_
    clear ‹CalleeSavedPreserved _ _›
    rw [spqrCpuStorageReadyAt_hw]
    refine reaches_unpack_ready pl (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
    refine Reaches.mono_pre pull_ctx_regs ?_
    conv => arg 3; dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE, storageAtom,
      Carbon.ObjLink.ObjDataAtom.id]
    sym_steps to 0xef4; rw [← hlsl_m]; sym_steps to 0xe80; rw [hlsl_m]
    have hd16 := uninit16_pair_degrade (sp' + 0x4f0#64) (sp' + 0x510#64) (sp' + 0x510#64) 0#64
    let rest_o : SepProp :=
      StackBelow sp' subCap ∗ ptsTo clonePtr .full (gf16ListLeBytes done) ∗
      ptsToU16 (clonePtr + BitVec.ofNat 64 (2 * (n - 1))) .full bLast.value ∗
      ptsToU8 lseAddr dqLse lseFlag ∗ SpqrCpuStorageHwReady pl ∗ hwcapInv ∗ frameR
    refine reaches_bupd_from_2nd (Q_rest := ptsToUninit (sp' + 0x4f0#64) 8 ∗
        ptsToUninit (sp' + 0x510#64) 8 ∗ rest_o)
      (reaches_perm_from_2nd
        (hjoin_e80 _ rfl (trunc16_zext16 bLast.value) ((trunc16_mov_w rb.x23).trans hx23)
          rfl rfl rfl rfl rfl rfl hpres_o.congr)
        (by dsimp only [rest_o]; sep_perm)) ?_
    have hpk := pack_storage_hw_ready pl halign hbnd
    refine Entails.trans (by sep_rw [hpk]; dsimp only [rest_o]; sep_perm : _ ⊢
      (ptsToU64 (sp' + 0x4f0#64) .full (sp' + 0x510#64) ∗
       ptsToU64 (sp' + 0x510#64) .full 0#64) ∗ rest_o)
      (Entails.trans (sepConj_mono hd16 Entails.rfl)
        (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
  · -- `init = true`: fast path (`SpqrCpuStorageHwReady pl`)
    dsimp only [SpqrOnceStorageAt]
    refine reaches_unpack_ready pl (by sep_cancel; exact Entails.rfl) fun halign hbnd => ?_
    have halign4 := storage_add16_align4 halign hbnd
    refine Reaches.mono_pre pull_ctx_regs ?_
    conv => arg 3; dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE, storageAtom,
      Carbon.ObjLink.ObjDataAtom.id]
    dsimp only [storageAtom, Carbon.ObjLink.ObjDataAtom.id] at halign4
    sym_steps to 0xe60; rw [resolveTarget_atom_16]; sym_steps to 0xe74
    rw [← hlsl_m]; sym_steps to 0xe80; rw [hlsl_m]
    refine reaches_perm_from_2nd
      (hjoin_e80 _ rfl (trunc16_zext16 bLast.value) ((trunc16_mov_w rb.x23).trans hx23)
        rfl rfl rfl rfl rfl rfl hpres'.congr) ?_
    have hpk := pack_storage_hw_ready pl halign hbnd
    sep_rw [hpk]; sep_perm

set_option maxHeartbeats 1200000 in
/-- Accelerated 2-element `mul2_unreduced` loop (`0x0d80 .. 0x0f08`). -/
private theorem mult_pair_loop [SepPersistent ctx]
    {hwcapStackNeed subCap : Nat}
    {lseAddr : BitVec 64} {dqLse : Dfrac} {lseFlag : BitVec 8} {hwcapInv : SepProp}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hctx_interp : ctx ⊢ SpqrPolyInterpCodeCtx pl)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv)
    (sp' ptVecPtr clonePtr kWord : BitVec 64) (yk : GF16) (n : Nat)
    (rb0 : MachineRegs) (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hn_max : n ≤ 65536) (hsp_align : sp'.toNat % 16 = 0) (hsp_bnd : sp'.toNat + 0x5b0 ≤ 2 ^ 64)
    (honce_sn : 128 + hwcapStackNeed ≤ subCap)
    (hclone_al : clonePtr.toNat % 2 = 0) (hclone_bnd : clonePtr.toNat + 2 * n ≤ 2 ^ 64)
    (hx29_0 : rb0.x29 = sp' + 0x550#64) :
    ∀ (rem p : Nat) (done cs : List GF16) (rb : MachineRegs),
      cs.length = rem → 2 ≤ rem → done.length = 2 * p → 2 * p + rem = n →
      rb.sp = sp' → rb.x20 = BitVec.ofNat 64 n → rb.x22 = BitVec.ofNat 64 (2 * p + 2) →
      rb.x23.truncate 16 = yk.value → rb.x24 = clonePtr + BitVec.ofNat 64 (4 * p) →
      rb.x25 = kWord → rb.x26 = clonePtr → X29SimdPres rb0 rb →
      (∀ rb_out : MachineRegs,
        rb_out.sp = sp' → rb_out.x24 = BitVec.ofNat 64 n → rb_out.x25 = kWord →
        rb_out.x26 = clonePtr → rb_out.x27 = 24#64 → rb_out.x28 = ptVecPtr →
        X29SimdPres rb0 rb_out →
        Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xf08)
          (ctx ∗ regsOwn rb_out ∗ StackBelow sp' subCap ∗
           ptsToUninit (sp' + 0x0c#64) 4 ∗
           ptsToU64 (sp' + 0x80#64) .full ptVecPtr ∗
           ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
           ptsToUninit (sp' + 0x4f0#64) 8 ∗ ptsToUninit (sp' + 0x510#64) 8 ∗
           ptsTo clonePtr .full (gf16ListLeBytes (done ++ parallelMult yk cs)) ∗
           ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ frameR) postGoal) →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xd80)
        (ctx ∗ regsOwn rb ∗ StackBelow sp' subCap ∗
         ptsToUninit (sp' + 0x0c#64) 4 ∗
         ptsToU64 (sp' + 0x80#64) .full ptVecPtr ∗
         ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
         ptsToUninit (sp' + 0x4f0#64) 8 ∗ ptsToUninit (sp' + 0x510#64) 8 ∗
         ptsTo clonePtr .full (gf16ListLeBytes (done ++ cs)) ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ frameR) postGoal := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro p done cs rb hcs_len hrem2 hdone hsum hsp_c hx20 hx22 hx23 hx24 hx25 hx26 hpres hk
    rcases cs with _ | ⟨b1, _ | ⟨b2, csRest⟩⟩
    · simp at hcs_len; omega
    · simp at hcs_len; omega
    have hrest_len : csRest.length = rem - 2 := by simp at hcs_len; omega
    have hcode_unred : ctx ⊢ CodeAtomLoaded gf16Mul2UnreducedAtom pl :=
      Entails.trans hctx_interp (by unfold SpqrPolyInterpCodeCtx Gf16.Gf16CodeCtx; sep_cancel)
    have hroRed : ctx ⊢ RODataAtomLoaded reduceBytesAtom pl :=
      Entails.trans hctx_interp (by unfold SpqrPolyInterpCodeCtx Gf16.Gf16CodeCtx; sep_cancel)
    have hunred_ok := gf16_mul2_unreduced_atom_ok (onExit := onExit) hcode_unred
    have _v_dbc := hpl.ven_next_chunk 0xdbc (by decide)
    have _v_e1c := hpl.ven_next_chunk 0xe1c (by decide)
    have hsplit := ptsTo_gf16_pair_split clonePtr done csRest b1 b2 p hdone (by omega)
    have hjoin_db4 : ∀ rb_m : MachineRegs,
        rb_m.sp = sp' → rb_m.x1.truncate 16 = b1.value → rb_m.x19.truncate 16 = b2.value →
        rb_m.x20 = BitVec.ofNat 64 n → rb_m.x22 = BitVec.ofNat 64 (2 * p + 2) →
        rb_m.x23.truncate 16 = yk.value → rb_m.x24 = clonePtr + BitVec.ofNat 64 (4 * p) →
        rb_m.x25 = kWord → rb_m.x26 = clonePtr → X29SimdPres rb0 rb_m →
        Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xdb4)
          (ctx ∗ regsOwn rb_m ∗ StackBelow sp' subCap ∗
           ptsToUninit (sp' + 0x0c#64) 4 ∗
           ptsToU64 (sp' + 0x80#64) .full ptVecPtr ∗
           ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
           ptsToUninit (sp' + 0x4f0#64) 8 ∗ ptsToUninit (sp' + 0x510#64) 8 ∗
           ptsTo clonePtr .full (gf16ListLeBytes done) ∗
           ptsToU16 (clonePtr + BitVec.ofNat 64 (4 * p)) .full b1.value ∗
           ptsToU16 (clonePtr + BitVec.ofNat 64 (4 * p + 2)) .full b2.value ∗
           ptsTo (clonePtr + BitVec.ofNat 64 (4 * (p + 1))) .full (gf16ListLeBytes csRest) ∗
           ptsToU8 lseAddr dqLse lseFlag ∗ SpqrCpuStorageHwReady pl ∗ hwcapInv ∗ frameR) postGoal := by
      intro rb_m hsp_m hx1_m hx19_m hx20_m hx22_m hx23_m hx24_m hx25_m hx26_m hpres_m
      have hrb_m : rb_m = { rb_m with
            sp := sp', x20 := BitVec.ofNat 64 n,
            x22 := BitVec.ofNat 64 (2 * p + 2), x24 := clonePtr + BitVec.ofNat 64 (4 * p),
            x25 := kWord, x26 := clonePtr } := by
        cases rb_m; dsimp only at hsp_m hx20_m hx22_m hx24_m hx25_m hx26_m
        subst hsp_m hx20_m hx22_m hx24_m hx25_m hx26_m; rfl
      rw [hrb_m] at hx1_m hx19_m hx23_m ⊢; clear hrb_m
      have hpres_m' : X29SimdPres rb0 _ := hpres_m.congr
      sym_steps to 0xdbc
      sym_call hunred_ok
      refine reaches_x29SimdPres hpres_m' ‹CalleeSavedPreserved _ _› fun hpres_u => ?_
      clear ‹CalleeSavedPreserved _ _›
      refine reaches_pure_4th fun ⟨hx0_u, _⟩ => ?_
      rw [trunc16_mov_w, hx23_m, hx1_m, trunc16_mov_w, hx19_m] at hx0_u; rw [hx0_u]
      let p1 := CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul b1.value yk.value
      let p2 := CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul b2.value yk.value
      sym_steps to 0xdd0
      rw [lsr56_eq yk.value b1.value b2.value, lsr32_eq yk.value b1.value b2.value]
      refine Reaches.mono_pre (dup_roData_reduceBytes hroRed ((p1 >>> 24).truncate 8)) ?_
      sym_steps to 0xdd8; refine Reaches.mono_pre drop_ro_u16_at ?_
      rw [zext64_trunc32_xor p1 ((reduceByteEntry ((p1 >>> 24).truncate 8)).zeroExtend 32 <<< 8)]
      sym_steps to 0xddc; rw [ubfx16_x9_eq]
      refine Reaches.mono_pre (dup_roData_reduceBytes hroRed
        (((p1 ^^^ ((reduceByteEntry ((p1 >>> 24).truncate 8)).zeroExtend 32 <<< 8)) >>> 16).truncate 8)) ?_
      sym_steps to 0xd60; refine Reaches.mono_pre drop_ro_u16_4th ?_
      rw [lsr24_unred_low yk.value b1.value b2.value]
      refine Reaches.mono_pre (dup_roData_reduceBytes hroRed ((p2 >>> 24).truncate 8)) ?_
      sym_steps to 0xd68; refine Reaches.mono_pre drop_ro_u16_at ?_
      rw [trunc32_unred_eq yk.value b1.value b2.value,
          zext64_trunc32_xor p2 ((reduceByteEntry ((p2 >>> 24).truncate 8)).zeroExtend 32 <<< 8)]
      sym_steps to 0xd6c; rw [ubfx16_x9_eq]
      refine Reaches.mono_pre (dup_roData_reduceBytes hroRed
        (((p2 ^^^ ((reduceByteEntry ((p2 >>> 24).truncate 8)).zeroExtend 32 <<< 8)) >>> 16).truncate 8)) ?_
      have hx22_add : BitVec.ofNat 64 (2 * p + 2) + 2#64 = BitVec.ofNat 64 (2 * (p + 1) + 2) := by
        rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]; congr 1
      sym_steps to 0xd7c; refine Reaches.mono_pre drop_ro_u16_4th ?_
      rw [hx22_add]
      have hr1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
          (reduceByteEntry (((p1 ^^^ ((reduceByteEntry ((p1 >>> 24).truncate 8)).zeroExtend 32 <<< 8)) >>> 16).truncate 8)) ^^^
          BitVec.zeroExtend 64 (p1 ^^^ ((reduceByteEntry ((p1 >>> 24).truncate 8)).zeroExtend 32 <<< 8))))).truncate 16 =
          (mul2U16 yk.value b1.value b2.value).1 :=
        (eor_reduce_final_eq p1).trans (polyReduce_polyMul_comm yk.value b1.value)
      have hr2 : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
          (reduceByteEntry (((p2 ^^^ ((reduceByteEntry ((p2 >>> 24).truncate 8)).zeroExtend 32 <<< 8)) >>> 16).truncate 8)) ^^^
          BitVec.zeroExtend 64 (p2 ^^^ ((reduceByteEntry ((p2 >>> 24).truncate 8)).zeroExtend 32 <<< 8))))).truncate 16 =
          (mul2U16 yk.value b1.value b2.value).2 :=
        (eor_reduce_final_eq p2).trans (polyReduce_polyMul_comm yk.value b2.value)
      rw [hr1, hr2]
      let r1 : GF16 := ⟨(mul2U16 yk.value b1.value b2.value).1⟩
      let r2 : GF16 := ⟨(mul2U16 yk.value b1.value b2.value).2⟩
      have hmerge_pair :
          (ptsTo clonePtr .full (gf16ListLeBytes done) ∗
           ptsToU16 (clonePtr + BitVec.ofNat 64 (4 * p)) .full r1.value ∗
           ptsToU16 (clonePtr + BitVec.ofNat 64 (4 * p + 2)) .full r2.value ∗
           ptsTo (clonePtr + BitVec.ofNat 64 (4 * (p + 1))) .full (gf16ListLeBytes csRest)) =
          ptsTo clonePtr .full (gf16ListLeBytes ((done ++ [r1, r2]) ++ csRest)) := by
        rw [List.append_assoc]; exact (ptsTo_gf16_pair_split clonePtr done csRest r1 r2 p hdone (by omega)).symm
      sym_branch hbr_hi
      · -- `2 * (p + 1) + 2 > n`, so `rem - 2 < 2` (`csRest = []` or `csRest = [bLast]`)
        have hlt2 : rem - 2 < 2 := by
          simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 2 * (p + 1) + 2 < 2 ^ 64)] at hbr_hi
          omega
        have hsub2 : BitVec.ofNat 64 (2 * (p + 1) + 2) - 2#64 = BitVec.ofNat 64 (2 * (p + 1)) := by
          rw [show 2 * (p + 1) + 2 = 2 * (p + 1) + 2 from rfl, BitVec.ofNat_add, BitVec.add_sub_cancel]
        sym_steps to 0xe54; rw [hsub2]
        sym_branch hbr_hs
        · -- `2 * (p + 1) ≥ n`, so `csRest = []`
          have hrem2_eq : rem = 2 := by
            simp only [decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 2 * (p + 1) < 2 ^ 64)] at hbr_hs
            omega
          have hcs_nil : csRest = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hcs_nil
          refine reaches_perm_from_2nd (hk _ rfl rfl rfl (by exact rfl) rfl rfl hpres_u.congr) ?_
          dsimp only [parallelMult]
          sep_rw [hmerge_pair]; rw [List.append_nil]
          sep_rw [spqrOnceStorageInv_of_ready pl]; sep_perm
        · -- `2 * (p + 1) < n`, so `rem = 3` and `csRest = [bLast]`
          have hrem3 : rem = 3 := by
            simp only [decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 2 * (p + 1) < 2 ^ 64)] at hbr_hs
            omega
          rcases csRest with _ | ⟨bLast, _ | _⟩
          · simp [hrem3] at hrest_len
          · have hp_odd : 2 * (p + 1) = n - 1 := by omega
            refine reaches_perm_from_2nd
              (mult_odd_tail hpl hcode hctx_interp hcpu sp' clonePtr (done ++ [r1, r2]) bLast yk n rb0 _
                (ptsToUninit (sp' + 0x0c#64) 4 ∗ ptsToU64 (sp' + 0x80#64) .full ptVecPtr ∗
                 ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗ frameR)
                postGoal (by omega) hn_max (by rw [List.length_append, hdone]; simp; omega)
                hsp_align hsp_bnd honce_sn hclone_al hclone_bnd hx29_0
                rfl (by dsimp only; rw [hp_odd]) (by dsimp only; exact hx23_m)
                rfl (by exact rfl) rfl hpres_u.congr
                (fun rb_o hsp_o hx24_o hx25_o hx26_o hx27_o hx28_o hpres_o => ?_)) ?_
            · refine reaches_perm_from_2nd
                (hk rb_o hsp_o hx24_o hx25_o hx26_o hx27_o hx28_o hpres_o) ?_
              dsimp only [parallelMult, r1, r2]; rw [List.append_assoc]; dsimp only [List.cons_append, List.nil_append]; sep_perm
            · sep_rw [hmerge_pair]; sep_rw [spqrOnceStorageInv_of_ready pl]; sep_perm
          · simp [hrem3] at hrest_len
      · -- `2 * (p + 1) + 2 ≤ n`, so `rem - 2 ≥ 2`: recurse!
        have hge2 : 2 ≤ rem - 2 := by
          simp only [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 2 * (p + 1) + 2 < 2 ^ 64)] at hbr_hi
          omega
        refine reaches_perm_from_2nd
          (ih (rem - 2) (by omega) (p + 1) (done ++ [r1, r2]) csRest _
            hrest_len hge2 (by rw [List.length_append, hdone]; simp; omega) (by omega)
            rfl rfl rfl (by dsimp only; exact hx23_m) rfl rfl rfl hpres_u.congr
            (fun rb_o hsp_o hx24_o hx25_o hx26_o hx27_o hx28_o hpres_o => ?_)) ?_
        · refine reaches_perm_from_2nd (hk rb_o hsp_o hx24_o hx25_o hx26_o hx27_o hx28_o hpres_o) ?_
          dsimp only [parallelMult, r1, r2]; rw [List.append_assoc]; dsimp only [List.cons_append, List.nil_append]; sep_perm
        · sep_rw [hmerge_pair]; sep_rw [spqrOnceStorageInv_of_ready pl]; sep_perm
    have hx29_rb : rb.x29 = sp' + 0x550#64 := hpres.x29.trans hx29_0
    have hrb : rb = { rb with
          sp := sp', x20 := BitVec.ofNat 64 n,
          x22 := BitVec.ofNat 64 (2 * p + 2), x24 := clonePtr + BitVec.ofNat 64 (4 * p),
          x25 := kWord, x26 := clonePtr, x29 := sp' + 0x550#64 } := by
      cases rb; dsimp only at hsp_c hx20 hx22 hx24 hx25 hx26 hx29_rb
      subst hsp_c hx20 hx22 hx24 hx25 hx26 hx29_rb; rfl
    rw [hrb] at hx23 hpres ⊢; clear hrb
    have hpres' : X29SimdPres rb0 _ := hpres
    have hsub0 : BitVec.ofNat 64 (2 * p + 2) - 2#64 = BitVec.ofNat 64 (2 * p) := by
      rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
    sym_steps to 0xd88; rw [hsub0]
    sym_branch hbr_oob
    · exfalso
      simp only [decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 2 * p < 2 ^ 64)] at hbr_oob
      omega
    · rw [hsplit]; unfold SpqrOnceStorageInv
      simp only [Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_right]
      apply Reaches.exists_left; intro init; cases init
      · dsimp only [SpqrOnceStorageAt]
        refine reaches_unpack_init pl hpl.interp.gf16.storage_align (by sep_cancel; exact Entails.rfl)
          fun halign hbnd => ?_
        have halign4 := storage_add16_align4 halign hbnd
        refine Reaches.mono_pre pull_ctx_regs ?_
        conv => arg 3; dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE, storageAtom,
          Carbon.ObjLink.ObjDataAtom.id]
        dsimp only [storageAtom, Carbon.ObjLink.ObjDataAtom.id] at halign4
        sym_steps to 0xd9c; rw [resolveTarget_atom_16]; sym_steps to 0xdf0
        try rw [resolveTarget_atom_8]
        have hsub40 : (sp' + 0x550#64) - 0x40#64 = sp' + 0x510#64 := by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
        have hsub60 : (sp' + 0x550#64) - 0x60#64 = sp' + 0x4f0#64 := by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
        sym_steps to 0xe14; try rw [hsub40, hsub60]
        sym_steps to 0xe1c
        have hx0_once : (pl.atomAddr storageAtom.id + 8#64) + 8#64 = pl.atomAddr storageAtom.id + 16#64 := by
          rw [BitVec.add_assoc]; rfl
        have honce := spqr_once_call_unpacked_sym_ok (sp' + 0x4f0#64) (sp' + 0x510#64)
          lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv hcpu
        have _hp_once : ((pl.atomAddr storageAtom.id + 8#64) + 8#64) = pl.atomAddr storageAtom.id + 16#64 ∧
            sp' + 0x4f0#64 = sp' + 0x4f0#64 ∧
            pl.atomAddr forceVtableAtom.id = pl.atomAddr forceVtableAtom.id ∧
            (pl.atomAddr storageAtom.id).toNat % 8 = 0 ∧
            (pl.atomAddr storageAtom.id).toNat + 24 ≤ 2 ^ 48 := ⟨hx0_once, rfl, rfl, halign, hbnd⟩
        conv => arg 3; simp only [show (3#32 : BitVec 32) = VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE from rfl]
        sym_call honce
        refine reaches_x29SimdPres hpres' ‹CalleeSavedPreserved _ _› fun hpres_o => ?_
        clear ‹CalleeSavedPreserved _ _›
        rw [spqrCpuStorageReadyAt_hw]
        refine reaches_unpack_ready pl (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
        refine Reaches.mono_pre pull_ctx_regs ?_
        conv => arg 3; dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE, storageAtom,
          Carbon.ObjLink.ObjDataAtom.id]
        sym_steps to 0xdb4
        have hd_sp0c : ptsTo (sp' + 0x0c#64) .full (leBytes32 (BitVec.zeroExtend 32 b1.value)) ⊢
            |==> ptsToUninit (sp' + 0x0c#64) 4 := ptsTo_uninit_of_full _ _
        have hd16 := uninit16_pair_degrade (sp' + 0x4f0#64) (sp' + 0x510#64) (sp' + 0x510#64) 0#64
        have hd_all : (ptsTo (sp' + 0x0c#64) .full (leBytes32 (BitVec.zeroExtend 32 b1.value)) ∗
            (ptsToU64 (sp' + 0x4f0#64) .full (sp' + 0x510#64) ∗
             ptsToU64 (sp' + 0x510#64) .full 0#64)) ⊢
            |==> (ptsToUninit (sp' + 0x0c#64) 4 ∗
              (ptsToUninit (sp' + 0x4f0#64) 8 ∗ ptsToUninit (sp' + 0x510#64) 8)) :=
          Entails.trans (sepConj_mono hd_sp0c hd16) (bupd_sepConj _ _)
        let rest_p : SepProp :=
          StackBelow sp' subCap ∗ ptsToU64 (sp' + 0x80#64) .full ptVecPtr ∗
          ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
          ptsTo clonePtr .full (gf16ListLeBytes done) ∗
          ptsToU16 (clonePtr + BitVec.ofNat 64 (4 * p)) .full b1.value ∗
          ptsToU16 (clonePtr + BitVec.ofNat 64 (4 * p + 2)) .full b2.value ∗
          ptsTo (clonePtr + BitVec.ofNat 64 (4 * (p + 1))) .full (gf16ListLeBytes csRest) ∗
          ptsToU8 lseAddr dqLse lseFlag ∗ SpqrCpuStorageHwReady pl ∗ hwcapInv ∗ frameR
        refine reaches_bupd_from_2nd (Q_rest := (ptsToUninit (sp' + 0x0c#64) 4 ∗
            (ptsToUninit (sp' + 0x4f0#64) 8 ∗ ptsToUninit (sp' + 0x510#64) 8)) ∗ rest_p)
          (reaches_perm_from_2nd
            (hjoin_db4 _ rfl (trunc16_zext16 b1.value) (trunc16_sext16 b2.value)
              rfl rfl hx23 rfl rfl rfl hpres_o.congr)
            (by dsimp only [rest_p]; sep_perm)) ?_
        have hpk := pack_storage_hw_ready pl halign hbnd
        refine Entails.trans (by sep_rw [hpk]; dsimp only [rest_p]; sep_perm : _ ⊢ _ ∗ rest_p)
          (Entails.trans (sepConj_mono hd_all Entails.rfl) (bupd_frame_r _ _))
      · dsimp only [SpqrOnceStorageAt]
        refine reaches_unpack_ready pl (by sep_cancel; exact Entails.rfl) fun halign hbnd => ?_
        have halign4 := storage_add16_align4 halign hbnd
        refine Reaches.mono_pre pull_ctx_regs ?_
        conv => arg 3; dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE, storageAtom,
          Carbon.ObjLink.ObjDataAtom.id]
        dsimp only [storageAtom, Carbon.ObjLink.ObjDataAtom.id] at halign4
        sym_steps to 0xd9c; rw [resolveTarget_atom_16]; sym_steps to 0xdb4
        refine reaches_perm_from_2nd
          (hjoin_db4 _ rfl (trunc16_zext16 b1.value) (trunc16_sext16 b2.value)
            rfl rfl hx23 rfl rfl rfl hpres'.congr) ?_
        have hpk := pack_storage_hw_ready pl halign hbnd
        sep_rw [hpk]; sep_perm

/-! ## 3. Top-Level `parallel_mult` (`0x0b74 .. 0x0f08`) -/

set_option maxHeartbeats 800000 in
/-- Full `parallel_mult` block (`0x0b74 .. 0x0f08`) for `1 ≤ n ≤ 65536`. -/
theorem next_chunk_parallel_mult [SepPersistent ctx]
    {hwcapStackNeed subCap : Nat}
    {lseAddr : BitVec 64} {dqLse : Dfrac} {lseFlag : BitVec 8} {hwcapInv : SepProp}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hctx_interp : ctx ⊢ SpqrPolyInterpCodeCtx pl)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv)
    (sp' ptVecPtr clonePtr : BitVec 64) (dq90 : Dfrac) (bs90 : List (BitVec 8))
    (basisCoeffs : List GF16) (yk : GF16) (n : Nat)
    (rb0 rb : MachineRegs) (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hn1 : 1 ≤ n) (hn_max : n ≤ 65536) (hlen : basisCoeffs.length = n) (hbs90 : bs90.length = 48)
    (hsp_align : sp'.toNat % 16 = 0) (hsp_bnd : sp'.toNat + 0x5b0 ≤ 2 ^ 64)
    (honce_sn : 128 + hwcapStackNeed ≤ subCap)
    (hclone_al : clonePtr.toNat % 2 = 0) (hclone_bnd : clonePtr.toNat + 2 * n ≤ 2 ^ 64)
    (hx29_0 : rb0.x29 = sp' + 0x550#64)
    (hsp_c : rb.sp = sp') (hx20 : rb.x20 = BitVec.ofNat 64 n)
    (hx23 : rb.x23.truncate 16 = yk.value)
    (hx24 : rb.x24 = BitVec.ofNat 64 n) (hx26 : rb.x26 = clonePtr)
    (hx27 : rb.x27 = 24#64) (hx28 : rb.x28 = ptVecPtr) (hpres : X29SimdPres rb0 rb)
    (hk : ∀ rb_out : MachineRegs,
      rb_out.sp = sp' → rb_out.x24 = BitVec.ofNat 64 n → rb_out.x25 = rb.x25 →
      rb_out.x26 = clonePtr → rb_out.x27 = 24#64 → rb_out.x28 = ptVecPtr →
      X29SimdPres rb0 rb_out →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xf08)
        (ctx ∗ regsOwn rb_out ∗ StackBelow sp' subCap ∗
         ptsToUninit (sp' + 0x0c#64) 4 ∗
         ptsToU64 (sp' + 0x80#64) .full ptVecPtr ∗
         ptsTo (sp' + 0x90#64) dq90 bs90 ∗
         ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
         ptsToUninit (sp' + 0x150#64) 112 ∗
         ptsToUninit (sp' + 0x4f0#64) 8 ∗ ptsToUninit (sp' + 0x510#64) 8 ∗
         ptsTo clonePtr .full (gf16ListLeBytes (parallelMult yk basisCoeffs)) ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ frameR) postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xb74)
      (ctx ∗ regsOwn rb ∗ StackBelow sp' subCap ∗
       ptsToUninit (sp' + 0x0c#64) 4 ∗
       ptsToU64 (sp' + 0x80#64) .full ptVecPtr ∗
       ptsTo (sp' + 0x90#64) dq90 bs90 ∗
       ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
       ptsToUninit (sp' + 0x150#64) 112 ∗
       ptsToUninit (sp' + 0x4f0#64) 8 ∗ ptsToUninit (sp' + 0x510#64) 8 ∗
       ptsTo clonePtr .full (gf16ListLeBytes basisCoeffs) ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ frameR) postGoal := by
  have hrb : rb = { rb with
        sp := sp', x20 := BitVec.ofNat 64 n, x24 := BitVec.ofNat 64 n,
        x26 := clonePtr, x27 := 24#64, x28 := ptVecPtr } := by
    cases rb; dsimp only at hsp_c hx20 hx24 hx26 hx27 hx28
    subst hsp_c hx20 hx24 hx26 hx27 hx28; rfl
  rw [hrb] at hx23 hpres ⊢; clear hrb
  have hpres' : X29SimdPres rb0 _ := hpres
  sym_steps; sym_branch hbr_ne1
  · -- `n ≠ 1`, so `2 ≤ n`
    have hn2 : 2 ≤ n := by
      by_contra hlt2; have hn_eq1 : n = 1 := by omega
      rw [hn_eq1] at hbr_ne1; simp at hbr_ne1
    have hbs90_split : ptsTo (sp' + 0x90#64) dq90 bs90 =
        (ptsTo (sp' + 0x90#64) dq90 (bs90.take 32) ∗
         ptsTo (sp' + 0xb0#64) dq90 (bs90.drop 32)) := by
      conv_lhs => rw [← List.take_append_drop 32 bs90]
      have ht : (bs90.take 32).length = 32 := List.length_take_of_le (by omega)
      rw [ptsTo_append (by rw [ht, List.length_drop, hbs90]; omega), ht,
          bv_add_ofNat_add sp' 0x90 32]
    have h150_split : ptsToUninit (sp' + 0x150#64) 112 =
        (ptsToUninit (sp' + 0x150#64) 16 ∗ ptsToUninit (sp' + 0x160#64) 32 ∗
         ptsToUninit (sp' + 0x180#64) 32 ∗ ptsToUninit (sp' + 0x1a0#64) 32) := by
      rw [show (112 : Nat) = 16 + (32 + (32 + 32)) from rfl,
          ptsToUninit_add (by decide), bv_add_ofNat_add sp' 0x150 16,
          ptsToUninit_add (by decide), bv_add_ofNat_add sp' 0x160 32,
          ptsToUninit_add (by decide), bv_add_ofNat_add sp' 0x180 32]
    rw [hbs90_split, h150_split]
    sym_steps to 0xd80
    have hd150 : ∀ (b0 b1 b2 b3 : List (BitVec 8)),
        b0.length = 16 → b1.length = 32 → b2.length = 32 → b3.length = 32 →
        (ptsTo (sp' + 0x150#64) .full b0 ∗ ptsTo (sp' + 0x160#64) .full b1 ∗
         ptsTo (sp' + 0x180#64) .full b2 ∗ ptsTo (sp' + 0x1a0#64) .full b3) ⊢
        |==> ptsToUninit (sp' + 0x150#64) 112 := by
      intro b0 b1 b2 b3 h0 h1 h2 h3
      rw [h150_split]
      refine Entails.trans (sepConj_mono (h0 ▸ ptsTo_uninit_of_full _ b0)
        (sepConj_mono (h1 ▸ ptsTo_uninit_of_full _ b1)
          (sepConj_mono (h2 ▸ ptsTo_uninit_of_full _ b2) (h3 ▸ ptsTo_uninit_of_full _ b3)))) ?_
      exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _)))
        (Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) (bupd_sepConj _ _))
    let rest_keep : SepProp :=
      StackBelow sp' subCap ∗ ptsToUninit (sp' + 0x0c#64) 4 ∗
      ptsToU64 (sp' + 0x80#64) .full ptVecPtr ∗
      ptsTo (sp' + 0x90#64) dq90 bs90 ∗
      ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
      ptsToUninit (sp' + 0x4f0#64) 8 ∗ ptsToUninit (sp' + 0x510#64) 8 ∗
      ptsTo clonePtr .full (gf16ListLeBytes ([] ++ basisCoeffs)) ∗
      ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ frameR
    refine reaches_bupd_from_2nd (Q_rest := ptsToUninit (sp' + 0x150#64) 112 ∗ rest_keep)
      (reaches_perm_from_2nd
        (mult_pair_loop hpl hcode hctx_interp hcpu sp' ptVecPtr clonePtr rb.x25 yk n rb0
          (ptsTo (sp' + 0x90#64) dq90 bs90 ∗ ptsToUninit (sp' + 0x150#64) 112 ∗ frameR)
          postGoal hn_max hsp_align hsp_bnd honce_sn hclone_al hclone_bnd hx29_0
          n 0 [] basisCoeffs _ hlen hn2 rfl (by omega)
          rfl rfl rfl (by dsimp only; exact hx23) (by simp) rfl rfl hpres'.congr
          (fun rb_o hsp_o hx24_o hx25_o hx26_o hx27_o hx28_o hpres_o => ?_))
        (by dsimp only [rest_keep]; sep_perm)) ?_
    · exact reaches_perm_from_2nd (hk rb_o hsp_o hx24_o hx25_o hx26_o hx27_o hx28_o hpres_o)
        (by rw [List.nil_append]; sep_perm)
    · sep_rw [← hbs90_split]
      refine Entails.trans (by dsimp only [rest_keep]; rw [List.nil_append]
                               sep_cancel :
          _ ⊢ (ptsTo (sp' + 0x150#64) .full _ ∗ ptsTo (sp' + 0x160#64) .full _ ∗
               ptsTo (sp' + 0x180#64) .full _ ∗ ptsTo (sp' + 0x1a0#64) .full _) ∗ rest_keep)
        (Entails.trans (sepConj_mono (hd150 _ _ _ _ rfl rfl rfl rfl) Entails.rfl)
          (bupd_frame_r _ _))
  · -- `n = 1`
    have hn_eq1 : n = 1 := by
      simp only [bne_eq_false_iff_eq] at hbr_ne1
      have ht := congrArg BitVec.toNat hbr_ne1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
      exact ht
    subst hn_eq1
    rcases basisCoeffs with _ | ⟨b0, _ | _⟩
    · simp at hlen
    · sym_steps to 0xe58
      refine reaches_perm_from_2nd
        (mult_odd_tail hpl hcode hctx_interp hcpu sp' clonePtr [] b0 yk 1 rb0 _
          (ptsToUninit (sp' + 0x0c#64) 4 ∗ ptsToU64 (sp' + 0x80#64) .full ptVecPtr ∗
           ptsTo (sp' + 0x90#64) dq90 bs90 ∗ ptsToU64 (sp' + 0xc0#64) .full 1#64 ∗
           ptsToUninit (sp' + 0x150#64) 112 ∗ frameR)
          postGoal (by decide) (by decide) rfl hsp_align hsp_bnd honce_sn
          hclone_al hclone_bnd hx29_0 rfl rfl (by dsimp only; exact hx23)
          rfl rfl rfl hpres'.congr
          (fun rb_o hsp_o hx24_o hx25_o hx26_o hx27_o hx28_o hpres_o => ?_))
        (by rw [List.nil_append]; sep_perm)
      exact reaches_perm_from_2nd (hk rb_o hsp_o hx24_o hx25_o hx26_o hx27_o hx28_o hpres_o)
        (by rw [List.nil_append]; sep_perm)
    · simp at hlen

end Loops

end LibsignalBinary.Proofs.Spqr.PolyNextChunkMult
