/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.PolyDropBase
import LibsignalBinary.Proofs.Spqr.PolyInterpPrep
import LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops

/-!
# SPQR v1.6.0 `PolyEncoder::next_chunk` `add_assign` & Basis-Slice Drop (`PolyNextChunkAddAssign`)

Proves the inlined `Poly::add_assign` loop (`0x0f08 .. 0x0b0c`, uniformly handling `acc = []` and
`acc.length = n` without triggering `grow_one`) and the `lagrangeSum` basis-`Vec<Poly>` drop &
`StagedPolyAt360` write-out (`0x0f80 .. 0x0fec`) inside `<PolyEncoder as Encoder>::next_chunk` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkAddAssign

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU16 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_nil ptsTo_append ptsToUninit_zero ptsToUninit_add ptsTo_uninit_of_full
  emp_sepConj sepConj_mono sepConj_mono_right bupd_mono bupd_sepConj bupd_frame_r
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30)
open CryptoVerification.LibsignalSpqrV1 (GF16 Poly)
open LibsignalBinary.Proofs.Spqr.Defs (gf16ListLeBytes gf16ListLeBytes_length PolySliceOwn)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  polyEncoderNextChunkAtom SpqrPolyExtDeps
  gf16ListLeBytes_nil gf16ListLeBytes_cons gf16ListLeBytes_append
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (
  FlatVecSliceOwn DropSliceReady polySliceOwn_eq_flatVecSliceOwn flatVecSliceOwn_to_dropSliceReady
  dropSliceReady_zero unpack_dropSlotReady5 merge_slot_uninit
  cap_ofNat64_eq_zero_iff lsl1_cap_toNat mul24_cap_toNat
)
open LibsignalBinary.Proofs.Spqr.PolyInterpPrep (lsl1_ofNat_eq)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (SpqrPolyNextChunkPlacement)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon (bv_add_ofNat_add ptsTo_u64_pair pack8h)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops (reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall (
  StagedPolyAt360 stagedPolyAt360_pos
  reaches_bupd_from_2nd X29SimdPres reaches_x29SimdPres
)

attribute [local simp] freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30

/-! ## 1. Accumulator Buffer Ownership & Pure `addAssignCoeffs` Helpers -/

/-- `outBufPtr` ownership inside `lagrangeSum`: `ptsToUninit outBufPtr (2 * n)` when `acc = []`,
and `ptsTo outBufPtr .full (gf16ListLeBytes acc)` once initialized (`acc.length = n ≥ 1`). -/
@[expose] def OutAccOwn (outBufPtr : BitVec 64) (n : Nat) (accCoeffs : List GF16) : SepProp :=
  if accCoeffs.isEmpty then ptsToUninit outBufPtr (2 * n)
  else ptsTo outBufPtr .full (gf16ListLeBytes accCoeffs)

theorem outAccOwn_nil (outBufPtr : BitVec 64) (n : Nat) :
    OutAccOwn outBufPtr n [] = ptsToUninit outBufPtr (2 * n) := rfl

theorem outAccOwn_of_nonempty (outBufPtr : BitVec 64) (n : Nat) {cs : List GF16} (hne : cs ≠ []) :
    OutAccOwn outBufPtr n cs = ptsTo outBufPtr .full (gf16ListLeBytes cs) := by
  cases cs with | nil => exact absurd rfl hne | cons _ _ => rfl

theorem addAssignCoeffs_append_singleton :
    ∀ (aDone cDone : List GF16) (a c : GF16), aDone.length = cDone.length →
      Poly.addAssignCoeffs (aDone ++ [a]) (cDone ++ [c]) =
        Poly.addAssignCoeffs aDone cDone ++ [GF16.add a c]
  | [], [], _, _, _ => rfl
  | _ :: _, [], _, _, h | [], _ :: _, _, _, h => by simp at h
  | _ :: aRest, _ :: cRest, a, c, h => by
    have h' : aRest.length = cRest.length := by simp at h; omega
    simp [Poly.addAssignCoeffs, addAssignCoeffs_append_singleton aRest cRest a c h']

private theorem trunc16_zext16 (v : BitVec 16) : (BitVec.zeroExtend 64 v).truncate 16 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.truncate_eq_setWidth, hk]

private theorem trunc16_eor_zext16 (a c : GF16) :
    (BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 a.value ^^^ BitVec.zeroExtend 64 c.value))).truncate 16 =
      (GF16.add a c).value := by
  change _ = a.value ^^^ c.value
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, hk]

private theorem ptsTo_gf16_focus (base : BitVec 64) (done rest : List GF16) (x : GF16)
    (i : Nat) (hdone : done.length = i)
    (hbnd : base.toNat + 2 * (done.length + (rest.length + 1)) ≤ 2 ^ 64) :
    ptsTo base .full (gf16ListLeBytes (done ++ x :: rest)) =
      (ptsTo base .full (gf16ListLeBytes done) ∗
       ptsToU16 (base + BitVec.ofNat 64 (2 * i)) .full x.value ∗
       ptsTo (base + BitVec.ofNat 64 (2 * (i + 1))) .full (gf16ListLeBytes rest)) := by
  rw [gf16ListLeBytes_append]
  have hd_len : (gf16ListLeBytes done).length = 2 * i := by
    rw [gf16ListLeBytes_length, hdone]; omega
  have hr_len : (gf16ListLeBytes (x :: rest)).length = 2 + 2 * rest.length := by
    rw [gf16ListLeBytes_length]; simp; omega
  rw [ptsTo_append (by rw [hd_len, hr_len]; omega), hd_len,
      gf16ListLeBytes_cons, ptsTo_append (by
        rw [show (leBytes16 x.value).length = 2 from rfl, gf16ListLeBytes_length]; omega),
      show (leBytes16 x.value).length = 2 from rfl,
      bv_add_ofNat_add base (2 * i) 2, show 2 * i + 2 = 2 * (i + 1) by omega]
  rfl

theorem pack8h_8_eq :
    (0x00080008000800080008000800080008#128 : BitVec 128) =
      pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16 := by decide

private theorem ptsTo_u128_pair64 (addr : BitVec 64) (lo hi : BitVec 64) :
    ptsTo addr .full (leBytes128 (hi ++ lo)) =
      (ptsToU64 addr .full lo ∗ ptsToU64 (addr + 8#64) .full hi) := by
  have hlo : (hi ++ lo).extractLsb' 0 64 = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append]; simp [hi64]
  have hhi : (hi ++ lo).extractLsb' 64 64 = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi64, show ¬(64 + i < 64) by omega]
  rw [show leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi by unfold leBytes128; rw [hlo, hhi],
      ptsTo_u64_pair]

/-! ## 2. `Poly::add_assign` Inner Loops (`0x0f3c .. 0x0b0c`) & Entry (`0x0f08 .. 0x0b0c`) -/

section AddAssign
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}

set_option maxHeartbeats 800000 in
/-- `acc = []` loop (`0x0f3c .. 0x0b0c`): copies `cloneCoeffs` into pre-allocated `outBufPtr`. -/
private theorem add_assign_nil_loop [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (sp' outBufPtr clonePtr ptVecPtr kWord : BitVec 64) (n : Nat)
    (rb0 : MachineRegs) (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hn_max : n ≤ 65536) (hsp_align : sp'.toNat % 16 = 0) (hsp_bnd : sp'.toNat + 0x5b0 ≤ 2 ^ 64)
    (hout_bnd : outBufPtr.toNat + 2 * n ≤ 2 ^ 64)
    (hclone_bnd : clonePtr.toNat + 2 * n ≤ 2 ^ 64) :
    ∀ (rem i : Nat) (done rest : List GF16) (rb : MachineRegs),
      1 ≤ rem → done.length = i → rest.length = rem → i + rem = n →
      rb.sp = sp' → rb.x19 = BitVec.ofNat 64 i → rb.x20 = BitVec.ofNat 64 i →
      rb.x21 = BitVec.ofNat 64 (2 * rem) → rb.x23 = BitVec.ofNat 64 (2 * n) →
      rb.x24 = BitVec.ofNat 64 n → rb.x25 = kWord → rb.x26 = clonePtr →
      rb.x27 = 24#64 → rb.x28 = ptVecPtr → X29SimdPres rb0 rb →
      (∀ rb_out : MachineRegs,
        rb_out.sp = sp' → rb_out.x23 = BitVec.ofNat 64 (2 * n) →
        rb_out.x24 = BitVec.ofNat 64 n → rb_out.x25 = kWord →
        rb_out.x26 = clonePtr → rb_out.x27 = 24#64 → rb_out.x28 = ptVecPtr →
        X29SimdPres rb0 rb_out →
        Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xb0c)
          (ctx ∗ regsOwn rb_out ∗
           ptsToU64 (sp' + 0x370#64) .full (BitVec.ofNat 64 n) ∗
           ptsToU64 (sp' + 0x378#64) .full outBufPtr ∗
           ptsToU64 (sp' + 0x380#64) .full (BitVec.ofNat 64 n) ∗
           ptsTo clonePtr .full (gf16ListLeBytes (done ++ rest)) ∗
           ptsTo outBufPtr .full (gf16ListLeBytes (done ++ rest)) ∗
           frameR) postGoal) →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xf3c)
        (ctx ∗ regsOwn rb ∗
         ptsToU64 (sp' + 0x370#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (sp' + 0x378#64) .full outBufPtr ∗
         ptsToU64 (sp' + 0x380#64) .full (BitVec.ofNat 64 i) ∗
         ptsTo clonePtr .full (gf16ListLeBytes (done ++ rest)) ∗
         ptsTo outBufPtr .full (gf16ListLeBytes done) ∗
         ptsToUninit (outBufPtr + BitVec.ofNat 64 (2 * i)) (2 * rem) ∗
         frameR) postGoal := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rem' ih =>
    intro i done rest rb _ hdone hrest hsum hsp hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx27 hx28 hpres hk
    rcases rest with _ | ⟨c, rest'⟩
    · simp at hrest
    have hrest' : rest'.length = rem' := by simp at hrest; exact hrest
    have hrb : rb = { rb with
          sp := sp', x19 := BitVec.ofNat 64 i, x20 := BitVec.ofNat 64 i,
          x21 := BitVec.ofNat 64 (2 * (rem' + 1)), x23 := BitVec.ofNat 64 (2 * n),
          x24 := BitVec.ofNat 64 n, x25 := kWord, x26 := clonePtr,
          x27 := 24#64, x28 := ptVecPtr } := by
      cases rb; dsimp only at hsp hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx27 hx28
      subst hsp hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx27 hx28; rfl
    rw [hrb]; clear hrb
    have hpres' : X29SimdPres rb0 _ := hpres.congr
    have hc_split := ptsTo_gf16_focus clonePtr done rest' c i hdone (by omega)
    have hu_split : ptsToUninit (outBufPtr + BitVec.ofNat 64 (2 * i)) (2 * (rem' + 1)) =
        (ptsToUninit (outBufPtr + BitVec.ofNat 64 (2 * i)) 2 ∗
         ptsToUninit (outBufPtr + BitVec.ofNat 64 (2 * (i + 1))) (2 * rem')) := by
      rw [show 2 * (rem' + 1) = 2 + 2 * rem' by omega,
          ptsToUninit_add (by omega), bv_add_ofNat_add outBufPtr (2 * i) 2,
          show 2 * i + 2 = 2 * (i + 1) by omega]
    have hlsl_i : (BitVec.ofNat 64 i) <<< 1 = BitVec.ofNat 64 (2 * i) := lsl1_ofNat_eq (by omega)
    rw [hc_split, hu_split]
    sym_steps to 0xf40
    sym_branch hbr_lo
    · exfalso
      simp only [decide_eq_true_eq, BitVec.lt_def] at hbr_lo
      omega
    · sym_steps to 0xf48; rw [← hlsl_i]; sym_steps to 0xf50; rw [hlsl_i]
      sym_branch hbr_eq
      · exfalso
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp hbr_eq)
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
        omega
      · sym_steps to 0xf58; rw [← hlsl_i]; sym_steps to 0xf6c; rw [hlsl_i, trunc16_zext16]
        have hi1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
        have hrem_sub : BitVec.ofNat 64 (2 * (rem' + 1)) - 2#64 = BitVec.ofNat 64 (2 * rem') := by
          rw [show 2 * (rem' + 1) = 2 * rem' + 2 by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
        rw [hi1, hrem_sub]
        have hout_merge :
            (ptsTo outBufPtr .full (gf16ListLeBytes done) ∗
             ptsTo (outBufPtr + BitVec.ofNat 64 (2 * i)) .full (leBytes16 c.value)) =
            ptsTo outBufPtr .full (gf16ListLeBytes (done ++ [c])) := by
          have hs := (ptsTo_gf16_focus outBufPtr done [] c i hdone (by simp; omega)).symm
          simpa [ptsToU16, gf16ListLeBytes_nil, ptsTo_nil] using hs
        have hclone_merge :
            (ptsTo clonePtr .full (gf16ListLeBytes done) ∗
             ptsToU16 (clonePtr + BitVec.ofNat 64 (2 * i)) .full c.value ∗
             ptsTo (clonePtr + BitVec.ofNat 64 (2 * (i + 1))) .full (gf16ListLeBytes rest')) =
            ptsTo clonePtr .full (gf16ListLeBytes ((done ++ [c]) ++ rest')) := by
          rw [List.append_assoc]; exact hc_split.symm
        sym_branch hbr_ne
        · -- `2 * (rem' + 1) ≠ 2`, so `1 ≤ rem'`
          have hrem1 : 1 ≤ rem' := by
            by_contra hz
            have hr0 : rem' = 0 := by omega
            subst hr0; simp at hbr_ne
          refine reaches_perm_from_2nd
            (ih (i + 1) (done ++ [c]) rest' _ hrem1
              (by rw [List.length_append, hdone]; rfl) hrest' (by omega)
              rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpres'.congr
              (fun rb_o hsp_o hx23_o hx24_o hx25_o hx26_o hx27_o hx28_o hpres_o => ?_)) ?_
          · refine reaches_perm_from_2nd
              (hk rb_o hsp_o hx23_o hx24_o hx25_o hx26_o hx27_o hx28_o hpres_o) ?_
            rw [List.append_assoc]; dsimp only [List.cons_append, List.nil_append]; sep_perm
          · sep_rw [hout_merge]; sep_rw [hclone_merge]; sep_perm
        · -- `2 * (rem' + 1) = 2`, so `rem' = 0` and `rest' = []`
          have hrem0 : rem' = 0 := by
            simp only [bne_eq_false_iff_eq] at hbr_ne
            have ht := congrArg BitVec.toNat hbr_ne
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
            change 2 * (rem' + 1) = 2 at ht; omega
          subst hrem0
          have hnil : rest' = [] := List.eq_nil_of_length_eq_zero hrest'
          subst hnil
          have hi_eq : i + 1 = n := by omega
          sym_steps to 0xb0c
          refine reaches_perm_from_2nd (hk _ rfl rfl rfl rfl rfl rfl rfl hpres'.congr) ?_
          sep_rw [hout_merge]; sep_rw [hclone_merge]
          rw [hi_eq, Nat.mul_zero, ptsToUninit_zero, List.append_nil]; sep_perm

set_option maxHeartbeats 800000 in
/-- `acc.length = n` loop (`0x0f3c .. 0x0b0c`): XORs `cloneCoeffs` into `outBufPtr` in place. -/
private theorem add_assign_full_loop [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (sp' outBufPtr clonePtr ptVecPtr kWord : BitVec 64) (n : Nat)
    (rb0 : MachineRegs) (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hn_max : n ≤ 65536) (hsp_align : sp'.toNat % 16 = 0) (hsp_bnd : sp'.toNat + 0x5b0 ≤ 2 ^ 64)
    (hout_bnd : outBufPtr.toNat + 2 * n ≤ 2 ^ 64)
    (hclone_bnd : clonePtr.toNat + 2 * n ≤ 2 ^ 64) :
    ∀ (rem i : Nat) (aDone aRest cDone cRest : List GF16) (rb : MachineRegs),
      1 ≤ rem → aDone.length = i → cDone.length = i →
      aRest.length = rem → cRest.length = rem → i + rem = n →
      rb.sp = sp' → rb.x19 = BitVec.ofNat 64 i → rb.x20 = BitVec.ofNat 64 n →
      rb.x21 = BitVec.ofNat 64 (2 * rem) → rb.x23 = BitVec.ofNat 64 (2 * n) →
      rb.x24 = BitVec.ofNat 64 n → rb.x25 = kWord → rb.x26 = clonePtr →
      rb.x27 = 24#64 → rb.x28 = ptVecPtr → X29SimdPres rb0 rb →
      (∀ rb_out : MachineRegs,
        rb_out.sp = sp' → rb_out.x23 = BitVec.ofNat 64 (2 * n) →
        rb_out.x24 = BitVec.ofNat 64 n → rb_out.x25 = kWord →
        rb_out.x26 = clonePtr → rb_out.x27 = 24#64 → rb_out.x28 = ptVecPtr →
        X29SimdPres rb0 rb_out →
        Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xb0c)
          (ctx ∗ regsOwn rb_out ∗
           ptsToU64 (sp' + 0x370#64) .full (BitVec.ofNat 64 n) ∗
           ptsToU64 (sp' + 0x378#64) .full outBufPtr ∗
           ptsToU64 (sp' + 0x380#64) .full (BitVec.ofNat 64 n) ∗
           ptsTo clonePtr .full (gf16ListLeBytes (cDone ++ cRest)) ∗
           ptsTo outBufPtr .full (gf16ListLeBytes (Poly.addAssignCoeffs (aDone ++ aRest) (cDone ++ cRest))) ∗
           frameR) postGoal) →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xf3c)
        (ctx ∗ regsOwn rb ∗
         ptsToU64 (sp' + 0x370#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (sp' + 0x378#64) .full outBufPtr ∗
         ptsToU64 (sp' + 0x380#64) .full (BitVec.ofNat 64 n) ∗
         ptsTo clonePtr .full (gf16ListLeBytes (cDone ++ cRest)) ∗
         ptsTo outBufPtr .full (gf16ListLeBytes (Poly.addAssignCoeffs aDone cDone ++ aRest)) ∗
         frameR) postGoal := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro i aDone aRest cDone cRest rb _ hadone hcdone harest hcrest hsum
      hsp hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx27 hx28 hpres hk
    rcases aRest with _ | ⟨a, aRest'⟩
    · simp at harest
    rcases cRest with _ | ⟨c, cRest'⟩
    · simp at hcrest
    have harest' : aRest'.length = rem' := by simp at harest; exact harest
    have hcrest' : cRest'.length = rem' := by simp at hcrest; exact hcrest
    have hrb : rb = { rb with
          sp := sp', x19 := BitVec.ofNat 64 i, x20 := BitVec.ofNat 64 n,
          x21 := BitVec.ofNat 64 (2 * (rem' + 1)), x23 := BitVec.ofNat 64 (2 * n),
          x24 := BitVec.ofNat 64 n, x25 := kWord, x26 := clonePtr,
          x27 := 24#64, x28 := ptVecPtr } := by
      cases rb; dsimp only at hsp hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx27 hx28
      subst hsp hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx27 hx28; rfl
    rw [hrb]; clear hrb
    have hpres' : X29SimdPres rb0 _ := hpres.congr
    have hadd_len : (Poly.addAssignCoeffs aDone cDone).length = i := by
      rw [PolyNextChunkPure.addAssignCoeffs_length_eq _ _ (.inr (hadone.trans hcdone.symm)), hcdone]
    have hc_split := ptsTo_gf16_focus clonePtr cDone cRest' c i hcdone (by omega)
    have ha_split := ptsTo_gf16_focus outBufPtr (Poly.addAssignCoeffs aDone cDone) aRest' a i
      hadd_len (by omega)
    have hlsl_i : (BitVec.ofNat 64 i) <<< 1 = BitVec.ofNat 64 (2 * i) := lsl1_ofNat_eq (by omega)
    rw [hc_split, ha_split]
    sym_steps to 0xf40
    sym_branch hbr_lo
    · -- `i < n` (`b.lo 0xf1c` taken)
      sym_steps to 0xf20; rw [← hlsl_i]; sym_steps to 0xf38; rw [hlsl_i, trunc16_eor_zext16]
      have hi1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      have hrem_sub : BitVec.ofNat 64 (2 * (rem' + 1)) - 2#64 = BitVec.ofNat 64 (2 * rem') := by
        rw [show 2 * (rem' + 1) = 2 * rem' + 2 by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
      rw [hi1, hrem_sub]
      have hout_merge :
          (ptsTo outBufPtr .full (gf16ListLeBytes (Poly.addAssignCoeffs aDone cDone)) ∗
           ptsTo (outBufPtr + BitVec.ofNat 64 (2 * i)) .full (leBytes16 (GF16.add a c).value) ∗
           ptsTo (outBufPtr + BitVec.ofNat 64 (2 * (i + 1))) .full (gf16ListLeBytes aRest')) =
          ptsTo outBufPtr .full (gf16ListLeBytes
            (Poly.addAssignCoeffs (aDone ++ [a]) (cDone ++ [c]) ++ aRest')) := by
        rw [addAssignCoeffs_append_singleton aDone cDone a c (hadone.trans hcdone.symm),
            List.append_assoc]
        exact (ptsTo_gf16_focus outBufPtr (Poly.addAssignCoeffs aDone cDone) aRest'
          (GF16.add a c) i hadd_len (by omega)).symm
      have hclone_merge :
          (ptsTo clonePtr .full (gf16ListLeBytes cDone) ∗
           ptsToU16 (clonePtr + BitVec.ofNat 64 (2 * i)) .full c.value ∗
           ptsTo (clonePtr + BitVec.ofNat 64 (2 * (i + 1))) .full (gf16ListLeBytes cRest')) =
          ptsTo clonePtr .full (gf16ListLeBytes ((cDone ++ [c]) ++ cRest')) := by
        rw [List.append_assoc]; exact hc_split.symm
      sym_branch hbr_eq
      · -- `2 * (rem' + 1) == 2`, so `rem' = 0` and jumps to `0xb0c`
        have hrem0 : rem' = 0 := by
          have ht := congrArg BitVec.toNat (beq_iff_eq.mp hbr_eq)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
          change 2 * (rem' + 1) = 2 at ht; omega
        subst hrem0
        have ha_nil : aRest' = [] := List.eq_nil_of_length_eq_zero harest'
        have hc_nil : cRest' = [] := List.eq_nil_of_length_eq_zero hcrest'
        subst ha_nil hc_nil
        refine reaches_perm_from_2nd (hk _ rfl rfl rfl rfl rfl rfl rfl hpres'.congr) ?_
        sep_rw [hout_merge]; sep_rw [hclone_merge]
        simp only [List.append_nil]; sep_perm
      · -- `2 * (rem' + 1) ≠ 2`, so `1 ≤ rem'` and falls through to `0xf3c`
        have hrem1 : 1 ≤ rem' := by
          by_contra hz
          have hr0 : rem' = 0 := by omega
          subst hr0; simp at hbr_eq
        refine reaches_perm_from_2nd
          (ih (i + 1) (aDone ++ [a]) aRest' (cDone ++ [c]) cRest' _ hrem1
            (by rw [List.length_append, hadone]; rfl)
            (by rw [List.length_append, hcdone]; rfl) harest' hcrest' (by omega)
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpres'.congr
            (fun rb_o hsp_o hx23_o hx24_o hx25_o hx26_o hx27_o hx28_o hpres_o => ?_)) ?_
        · refine reaches_perm_from_2nd
            (hk rb_o hsp_o hx23_o hx24_o hx25_o hx26_o hx27_o hx28_o hpres_o) ?_
          simp only [List.append_assoc]; dsimp only [List.cons_append, List.nil_append]; sep_perm
        · sep_rw [hout_merge]; sep_rw [hclone_merge]; sep_perm
    · exfalso
      simp only [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at hbr_lo
      omega

set_option maxHeartbeats 400000 in
/-- Unified `Poly::add_assign` block (`0x0f08 .. 0x0b0c`) for `acc = []` or `acc.length = n`. -/
theorem next_chunk_add_assign [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (sp' outBufPtr clonePtr ptVecPtr kWord : BitVec 64)
    (accCoeffs cloneCoeffs : List GF16) (n : Nat)
    (rb0 rb : MachineRegs) (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hn1 : 1 ≤ n) (hn_max : n ≤ 65536)
    (hacc : accCoeffs = [] ∨ accCoeffs.length = n) (hclone : cloneCoeffs.length = n)
    (hsp_align : sp'.toNat % 16 = 0) (hsp_bnd : sp'.toNat + 0x5b0 ≤ 2 ^ 64)
    (hout_bnd : outBufPtr.toNat + 2 * n ≤ 2 ^ 64)
    (hclone_bnd : clonePtr.toNat + 2 * n ≤ 2 ^ 64)
    (hx29_0 : rb0.x29 = sp' + 0x550#64)
    (hsp_c : rb.sp = sp') (hx24 : rb.x24 = BitVec.ofNat 64 n)
    (hx25 : rb.x25 = kWord) (hx26 : rb.x26 = clonePtr)
    (hx27 : rb.x27 = 24#64) (hx28 : rb.x28 = ptVecPtr) (hpres : X29SimdPres rb0 rb)
    (hk : ∀ rb_out : MachineRegs,
      rb_out.sp = sp' → rb_out.x23 = BitVec.ofNat 64 (2 * n) →
      rb_out.x24 = BitVec.ofNat 64 n → rb_out.x25 = kWord →
      rb_out.x26 = clonePtr → rb_out.x27 = 24#64 → rb_out.x28 = ptVecPtr →
      X29SimdPres rb0 rb_out →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xb0c)
        (ctx ∗ regsOwn rb_out ∗
         ptsToU64 (sp' + 0x370#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (sp' + 0x378#64) .full outBufPtr ∗
         ptsToU64 (sp' + 0x380#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (sp' + 0x538#64) .full (BitVec.ofNat 64 (2 * n)) ∗
         ptsTo clonePtr .full (gf16ListLeBytes cloneCoeffs) ∗
         OutAccOwn outBufPtr n (Poly.addAssignCoeffs accCoeffs cloneCoeffs) ∗
         frameR) postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xf08)
      (ctx ∗ regsOwn rb ∗
       ptsToU64 (sp' + 0x370#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (sp' + 0x378#64) .full outBufPtr ∗
       ptsToU64 (sp' + 0x380#64) .full (BitVec.ofNat 64 accCoeffs.length) ∗
       ptsToU64 (sp' + 0x538#64) .full (BitVec.ofNat 64 (2 * n)) ∗
       ptsTo clonePtr .full (gf16ListLeBytes cloneCoeffs) ∗
       OutAccOwn outBufPtr n accCoeffs ∗
       frameR) postGoal := by
  have hx29_rb : rb.x29 = sp' + 0x550#64 := hpres.x29.trans hx29_0
  have hrb : rb = { rb with
        sp := sp', x24 := BitVec.ofNat 64 n, x25 := kWord, x26 := clonePtr,
        x27 := 24#64, x28 := ptVecPtr, x29 := sp' + 0x550#64 } := by
    cases rb; dsimp only at hsp_c hx24 hx25 hx26 hx27 hx28 hx29_rb
    subst hsp_c hx24 hx25 hx26 hx27 hx28 hx29_rb; rfl
  rw [hrb] at hpres ⊢; clear hrb
  have hpres' : X29SimdPres rb0 _ := hpres
  sym_steps to 0xf3c
  have hres_ne : Poly.addAssignCoeffs accCoeffs cloneCoeffs ≠ [] := by
    intro hz
    have hl := PolyNextChunkPure.addAssignCoeffs_length_eq accCoeffs cloneCoeffs
      (hacc.imp (fun h => by simp [h]) (fun h => h.trans hclone.symm))
    rw [hz, hclone] at hl; simp at hl; omega
  rcases hacc with rfl | hacc_n
  · -- `accCoeffs = []`
    rw [outAccOwn_nil, List.length_nil]
    have hadd_nil : Poly.addAssignCoeffs [] cloneCoeffs = cloneCoeffs := by
      cases cloneCoeffs <;> rfl
    refine reaches_perm_from_2nd
      (add_assign_nil_loop hcode sp' outBufPtr clonePtr ptVecPtr kWord n rb0
        (ptsToU64 (sp' + 0x538#64) .full (BitVec.ofNat 64 (2 * n)) ∗ frameR)
        postGoal hn_max hsp_align hsp_bnd hout_bnd hclone_bnd
        n 0 [] cloneCoeffs _ hn1 rfl hclone (by omega)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpres'.congr
        (fun rb_o hsp_o hx23_o hx24_o hx25_o hx26_o hx27_o hx28_o hpres_o => ?_)) ?_
    · refine reaches_perm_from_2nd
        (hk rb_o hsp_o hx23_o hx24_o hx25_o hx26_o hx27_o hx28_o hpres_o) ?_
      rw [outAccOwn_of_nonempty outBufPtr n hres_ne, hadd_nil, List.nil_append]; sep_perm
    · rw [List.nil_append, gf16ListLeBytes_nil, ptsTo_nil,
          show BitVec.ofNat 64 (2 * 0) = 0#64 from rfl, BitVec.add_zero]
      sep_perm
  · -- `accCoeffs.length = n`
    have hne_acc : accCoeffs ≠ [] := by intro hz; subst hz; simp at hacc_n; omega
    rw [outAccOwn_of_nonempty outBufPtr n hne_acc, hacc_n]
    refine reaches_perm_from_2nd
      (add_assign_full_loop hcode sp' outBufPtr clonePtr ptVecPtr kWord n rb0
        (ptsToU64 (sp' + 0x538#64) .full (BitVec.ofNat 64 (2 * n)) ∗ frameR)
        postGoal hn_max hsp_align hsp_bnd hout_bnd hclone_bnd
        n 0 [] accCoeffs [] cloneCoeffs _ hn1 rfl rfl hacc_n hclone (by omega)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpres'.congr
        (fun rb_o hsp_o hx23_o hx24_o hx25_o hx26_o hx27_o hx28_o hpres_o => ?_)) ?_
    · refine reaches_perm_from_2nd
        (hk rb_o hsp_o hx23_o hx24_o hx25_o hx26_o hx27_o hx28_o hpres_o) ?_
      rw [outAccOwn_of_nonempty outBufPtr n hres_ne, List.nil_append, List.nil_append]; sep_perm
    · have h0 : Poly.addAssignCoeffs [] [] ++ accCoeffs = accCoeffs := rfl
      rw [h0, List.nil_append]; sep_perm

end AddAssign

/-! ## 3. Basis-`Vec<Poly>` Drop & `StagedPolyAt360` Write-Out (`0x0f80 .. 0x0fec`) -/

section DropBasis
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
  {m : MallocngIface onExit pl}

set_option maxHeartbeats 800000 in
/-- Inner drop loop (`0x0fac .. 0x0fcc`) reclaiming `rem` `DropSlotReady` headers in `polysPtr`. -/
private theorem basis_drop_loop [SepPersistent ctx] {allocSN deallocSN reallocSN : Nat}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (sp' polysPtr ptVecPtr : BitVec 64) (n physCur slotsCur : Nat)
    (rb0 : MachineRegs) (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hn_max : n ≤ 65536) (hsp_align : sp'.toNat % 16 = 0)
    (hpolys_bnd : polysPtr.toNat + 24 * n ≤ 2 ^ 64) :
    ∀ (rem idx : Nat) (rb : MachineRegs),
      1 ≤ rem → idx + rem = n →
      rb.sp = sp' → rb.x19 = BitVec.ofNat 64 n →
      rb.x20 = (polysPtr + BitVec.ofNat 64 (24 * idx)) + 8#64 →
      rb.x21 = polysPtr → rb.x24 = BitVec.ofNat 64 rem →
      rb.x25 = 0x7ffffffffffffffe#64 → rb.x27 = 24#64 → rb.x28 = ptVecPtr →
      rb.simd.v4 = pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16 →
      X29SimdPres rb0 rb →
      (∀ rb_out : MachineRegs,
        rb_out.sp = sp' → rb_out.x19 = BitVec.ofNat 64 n →
        rb_out.x21 = polysPtr → rb_out.x25 = 0x7ffffffffffffffe#64 →
        rb_out.x27 = 24#64 → rb_out.x28 = ptVecPtr →
        rb_out.simd.v4 = pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16 →
        X29SimdPres rb0 rb_out →
        Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xfcc)
          (ctx ∗ regsOwn rb_out ∗ StackBelow sp' deallocSN ∗
           ptsToUninit polysPtr (24 * n) ∗
           m.Heap physCur slotsCur ∗ frameR) postGoal) →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xfac)
        (ctx ∗ regsOwn rb ∗ StackBelow sp' deallocSN ∗
         ptsToUninit polysPtr (24 * idx) ∗
         DropSliceReady m.Block 2 (polysPtr + BitVec.ofNat 64 (24 * idx)) rem ∗
         m.Heap physCur slotsCur ∗ frameR) postGoal := by
  intro rem
  induction rem with
  | zero => intro _ _ h1; omega
  | succ rem' ih =>
    intro idx rb _ hsum hsp hx19 hx20 hx21 hx24 hx25 hx27 hx28 hv4 hpres hk
    let slotPtr := polysPtr + BitVec.ofNat 64 (24 * idx)
    have _v_fc0 := hpl.ven_next_chunk 0xfc0 (by decide)
    have hjoin_fa0 : ∀ rb_j : MachineRegs,
        rb_j.sp = sp' → rb_j.x19 = BitVec.ofNat 64 n →
        rb_j.x20 = slotPtr + 8#64 → rb_j.x21 = polysPtr →
        rb_j.x24 = BitVec.ofNat 64 (rem' + 1) →
        rb_j.x25 = 0x7ffffffffffffffe#64 → rb_j.x27 = 24#64 → rb_j.x28 = ptVecPtr →
        rb_j.simd.v4 = pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16 →
        X29SimdPres rb0 rb_j →
        Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xfa0)
          (ctx ∗ regsOwn rb_j ∗ StackBelow sp' deallocSN ∗
           ptsToUninit polysPtr (24 * (idx + 1)) ∗
           DropSliceReady m.Block 2 (polysPtr + BitVec.ofNat 64 (24 * (idx + 1))) rem' ∗
           m.Heap physCur slotsCur ∗ frameR) postGoal := by
      intro rb_j hsp_j hx19_j hx20_j hx21_j hx24_j hx25_j hx27_j hx28_j hv4_j hpres_j
      have hrb_j : rb_j = { rb_j with
            sp := sp', x19 := BitVec.ofNat 64 n, x20 := slotPtr + 8#64,
            x21 := polysPtr, x24 := BitVec.ofNat 64 (rem' + 1),
            x25 := 0x7ffffffffffffffe#64, x27 := 24#64, x28 := ptVecPtr } := by
        cases rb_j; dsimp only at hsp_j hx19_j hx20_j hx21_j hx24_j hx25_j hx27_j hx28_j
        subst hsp_j hx19_j hx20_j hx21_j hx24_j hx25_j hx27_j hx28_j; rfl
      rw [hrb_j] at hv4_j ⊢; clear hrb_j
      have hpres_j' : X29SimdPres rb0 _ := hpres_j.congr
      have hsub1 : BitVec.ofNat 64 (rem' + 1) - 1#64 = BitVec.ofNat 64 rem' := by
        rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
      have hx20_next : slotPtr + BitVec.ofNat 64 (8 + 24) =
          (polysPtr + BitVec.ofNat 64 (24 * (idx + 1))) + 8#64 := by
        dsimp only [slotPtr]
        rw [bv_add_ofNat_add polysPtr (24 * idx) (8 + 24),
            bv_add_ofNat_add polysPtr (24 * (idx + 1)) 8]
        congr 2
      sym_steps to 0xfa8; rw [hsub1, hx20_next]
      sym_branch hbr_eq
      · have hrem0 : rem' = 0 := by
          have ht := congrArg BitVec.toNat (beq_iff_eq.mp hbr_eq)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
          change rem' + 1 = 1 at ht; omega
        subst hrem0
        have hidx_n : 24 * (idx + 1) = 24 * n := by omega
        refine reaches_perm_from_2nd (hk _ rfl rfl rfl rfl rfl rfl hv4_j hpres_j'.congr) ?_
        rw [hidx_n, dropSliceReady_zero, emp_sepConj]; sep_perm
      · have hrem1 : 1 ≤ rem' := by
          by_contra hz
          have hr0 : rem' = 0 := by omega
          rw [hr0] at hbr_eq; exact Bool.noConfusion hbr_eq
        exact ih (idx + 1) _ hrem1 (by omega)
          rfl rfl rfl rfl rfl rfl rfl rfl hv4_j hpres_j'.congr hk
    have hrb : rb = { rb with
          sp := sp', x19 := BitVec.ofNat 64 n, x20 := slotPtr + 8#64,
          x21 := polysPtr, x24 := BitVec.ofNat 64 (rem' + 1),
          x25 := 0x7ffffffffffffffe#64, x27 := 24#64, x28 := ptVecPtr } := by
      cases rb; dsimp only at hsp hx19 hx20 hx21 hx24 hx25 hx27 hx28
      subst hsp hx19 hx20 hx21 hx24 hx25 hx27 hx28; rfl
    rw [hrb] at hv4 ⊢; clear hrb
    have hpres' : X29SimdPres rb0 _ := hpres.congr
    refine unpack_dropSlotReady5 fun cap bufPtr lenWord _h24 hcap63 hreq63 hne => ?_
    have hslot_next : slotPtr + 24#64 = polysPtr + BitVec.ofNat 64 (24 * (idx + 1)) := by
      dsimp only [slotPtr]
      rw [bv_add_ofNat_add polysPtr (24 * idx) 24, show 24 * idx + 24 = 24 * (idx + 1) by omega]
    have hx20_m8 : (slotPtr + 8#64) - 8#64 = slotPtr := BitVec.add_sub_cancel _ _
    rw [hslot_next]
    sym_steps to 0xfb0
    try rw [hx20_m8] at *
    sym_branch hcbz
    · have hcap0 : cap = 0 := (cap_ofNat64_eq_zero_iff hcap63).mp hcbz
      subst hcap0
      simp only [↓reduceIte, emp_sepConj]
      let rest_z : SepProp :=
        StackBelow sp' deallocSN ∗
        DropSliceReady m.Block 2 (polysPtr + BitVec.ofNat 64 (24 * (idx + 1))) rem' ∗
        m.Heap physCur slotsCur ∗ frameR
      refine reaches_bupd_from_2nd (Q_rest := ptsToUninit polysPtr (24 * (idx + 1)) ∗ rest_z)
        (reaches_perm_from_2nd (hjoin_fa0 _ rfl rfl rfl rfl rfl rfl rfl rfl hv4 hpres'.congr)
          (by dsimp only [rest_z]; sep_perm)) ?_
      have hmrg := merge_slot_uninit polysPtr slotPtr 0#64 bufPtr lenWord
        (24 * idx) (24 * (idx + 1)) rfl (by omega) (by omega)
      exact Entails.trans (by dsimp only [rest_z]; sep_perm : _ ⊢ _ ∗ rest_z)
        (Entails.trans (sepConj_mono hmrg Entails.rfl) (bupd_frame_r _ _))
    · have hcap0 : cap ≠ 0 := by rintro rfl; simp at hcbz
      simp only [hcap0, ↓reduceIte]
      sym_steps to 0xfc0
      have _hlsl : _ = cap * 2 := lsl1_cap_toNat hreq63
      have hdealloc := hdeps.dealloc_ok bufPtr (cap * 2) physCur slotsCur
      sym_call hdealloc
      refine reaches_x29SimdPres hpres' ‹CalleeSavedPreserved _ _› fun hpres_d => ?_
      clear ‹CalleeSavedPreserved _ _›
      sym_steps to 0xfa0
      let rest_nz : SepProp :=
        StackBelow sp' deallocSN ∗
        DropSliceReady m.Block 2 (polysPtr + BitVec.ofNat 64 (24 * (idx + 1))) rem' ∗
        m.Heap physCur slotsCur ∗ frameR
      refine reaches_bupd_from_2nd (Q_rest := ptsToUninit polysPtr (24 * (idx + 1)) ∗ rest_nz)
        (reaches_perm_from_2nd
          (hjoin_fa0 _ rfl rfl rfl rfl rfl rfl rfl rfl pack8h_8_eq hpres_d.congr)
          (by dsimp only [rest_nz]; sep_perm)) ?_
      have hmrg := merge_slot_uninit polysPtr slotPtr (BitVec.ofNat 64 cap) bufPtr lenWord
        (24 * idx) (24 * (idx + 1)) rfl (by omega) (by omega)
      have hheap := m.Heap_mono
        (phys := physCur + VerifiedLibraries.Mallocng.Pure.freePhysRefund (cap * 2))
        (phys' := physCur) (slots := slotsCur) (slots' := slotsCur)
        (Nat.le_add_right _ _) (Nat.le_refl _)
      refine Entails.trans (by sep_rw [hheap]; dsimp only [rest_nz]; sep_perm : _ ⊢ _ ∗ rest_nz)
        (Entails.trans (sepConj_mono hmrg Entails.rfl) (bupd_frame_r _ _))

set_option maxHeartbeats 800000 in
/-- `0x0f80 .. 0x0fec`: stages `(outBufPtr, n)` into `StagedPolyAt360` at `[sp' + 0x360..0x370]`
and drops the `n`-element `basisPolys` `Vec<Poly>` at `polysPtr`. -/
theorem next_chunk_drop_basis_and_stage [SepPersistent ctx] {allocSN deallocSN reallocSN : Nat}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (sp' polysPtr outBufPtr ptVecPtr : BitVec 64)
    (basisPolys : List Poly) (outPoly : Poly) (n physCur slotsCur : Nat)
    (rb0 rb : MachineRegs) (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hn1 : 1 ≤ n) (hn_max : n ≤ 65536)
    (hbasis : basisPolys.length = n) (hout : outPoly.coefficients.length = n)
    (hsp_align : sp'.toNat % 16 = 0) (hsp_bnd : sp'.toNat + 0x5b0 ≤ 2 ^ 64)
    (hpolys_ne : polysPtr ≠ 0#64) (hpolys_al : polysPtr.toNat % 8 = 0)
    (hpolys_bnd : polysPtr.toNat + 24 * n ≤ 2 ^ 64)
    (hout_ne : outBufPtr ≠ 0#64) (hout_al : outBufPtr.toNat % 2 = 0)
    (hout_bnd : outBufPtr.toNat + 2 * n ≤ 2 ^ 64)
    (hsp_c : rb.sp = sp') (hx21 : rb.x21 = polysPtr)
    (hx24 : rb.x24 = BitVec.ofNat 64 n) (hx27 : rb.x27 = 24#64)
    (hx28 : rb.x28 = ptVecPtr)
    (hv4 : rb.simd.v4 = pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16)
    (hpres : X29SimdPres rb0 rb)
    (hk : ∀ rb_out : MachineRegs,
      rb_out.sp = sp' → rb_out.x19 = BitVec.ofNat 64 n →
      rb_out.x25 = 0x7ffffffffffffffe#64 → rb_out.x27 = 24#64 → rb_out.x28 = ptVecPtr →
      rb_out.simd.v4 = pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16 →
      X29SimdPres rb0 rb_out →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xfec)
        (ctx ∗ regsOwn rb_out ∗ StackBelow sp' deallocSN ∗
         ptsToUninit (sp' + 0x28#64) 8 ∗
         ptsToUninit (sp' + 0x370#64) 24 ∗
         StagedPolyAt360 m.Block sp' (BitVec.ofNat 64 n) outPoly ∗
         m.Heap physCur slotsCur ∗ frameR) postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xf80)
      (ctx ∗ regsOwn rb ∗ StackBelow sp' deallocSN ∗
       ptsToU64 (sp' + 0x28#64) .full (BitVec.ofNat 64 n) ∗
       ptsToUninit (sp' + 0x360#64) 16 ∗
       ptsToU64 (sp' + 0x370#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (sp' + 0x378#64) .full outBufPtr ∗
       ptsToU64 (sp' + 0x380#64) .full (BitVec.ofNat 64 n) ∗
       PolySliceOwn m.Block polysPtr .full basisPolys ∗
       m.Block polysPtr (24 * n) ∗
       ptsTo outBufPtr .full (gf16ListLeBytes outPoly.coefficients) ∗
       m.Block outBufPtr (2 * n) ∗
       m.Heap physCur slotsCur ∗ frameR) postGoal := by
  have _v_fe4 := hpl.ven_next_chunk 0xfe4 (by decide)
  have hrb : rb = { rb with
        sp := sp', x21 := polysPtr, x24 := BitVec.ofNat 64 n,
        x27 := 24#64, x28 := ptVecPtr } := by
    cases rb; dsimp only at hsp_c hx21 hx24 hx27 hx28
    subst hsp_c hx21 hx24 hx27 hx28; rfl
  rw [hrb] at hv4 ⊢; clear hrb
  have hpres' : X29SimdPres rb0 _ := hpres.congr
  -- Convert `PolySliceOwn` to `DropSliceReady` and join `[sp' + 0x378..0x388]` into 16 B
  have h378_eq : sp' + 0x380#64 = (sp' + 0x378#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
  have h370_8 : (sp' + 0x370#64) + 8#64 = sp' + 0x378#64 := by rw [BitVec.add_assoc]; rfl
  rw [polySliceOwn_eq_flatVecSliceOwn]
  let bss := basisPolys.map fun p => gf16ListLeBytes p.coefficients
  have hbss_len : bss.length = n := by dsimp only [bss]; rw [List.length_map, hbasis]
  let rest_f80 : SepProp :=
    StackBelow sp' deallocSN ∗
    ptsToU64 (sp' + 0x28#64) .full (BitVec.ofNat 64 n) ∗
    ptsToUninit (sp' + 0x360#64) 16 ∗
    ptsToU64 (sp' + 0x370#64) .full (BitVec.ofNat 64 n) ∗
    ptsTo (sp' + 0x378#64) .full (leBytes64 outBufPtr ++ leBytes64 (BitVec.ofNat 64 n)) ∗
    ptsToUninit polysPtr 0 ∗
    m.Block polysPtr (24 * n) ∗
    ptsTo outBufPtr .full (gf16ListLeBytes outPoly.coefficients) ∗
    m.Block outBufPtr (2 * n) ∗
    m.Heap physCur slotsCur ∗ frameR
  refine reaches_bupd_from_2nd (Q_rest := DropSliceReady m.Block 2 polysPtr n ∗ rest_f80) ?_ ?_
  · dsimp only [rest_f80]
    sym_steps to 0xfac
    have h368_eq : (sp' + 0x360#64) + 8#64 = sp' + 0x368#64 := by rw [BitVec.add_assoc]; rfl
    rw [ptsTo_u128_pair64, h368_eq]
    have hd370 : (ptsToU64 (sp' + 0x370#64) .full (BitVec.ofNat 64 n) ∗
        ptsTo (sp' + 0x378#64) .full (leBytes64 outBufPtr ++ leBytes64 (BitVec.ofNat 64 n))) ⊢
        |==> ptsToUninit (sp' + 0x370#64) 24 := by
      rw [show (24 : Nat) = 8 + 16 from rfl, ptsToUninit_add (by decide), h370_8]
      exact Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ _)
        (ptsTo_uninit_of_full _ (leBytes64 outBufPtr ++ leBytes64 (BitVec.ofNat 64 n))))
        (bupd_sepConj _ _)
    have hstage := stagedPolyAt360_pos m.Block sp' outBufPtr outPoly n hout hn1 hn_max
      hout_ne hout_al hout_bnd
    let after_stage : SepProp :=
      ptsToU64 (sp' + 0x28#64) .full (BitVec.ofNat 64 n) ∗
      ptsToUninit (sp' + 0x370#64) 24 ∗
      StagedPolyAt360 m.Block sp' (BitVec.ofNat 64 n) outPoly ∗
      m.Block polysPtr (24 * n) ∗ frameR
    refine reaches_bupd_from_2nd
      (Q_rest := StackBelow sp' deallocSN ∗ ptsToUninit polysPtr 0 ∗
        DropSliceReady m.Block 2 polysPtr n ∗ m.Heap physCur slotsCur ∗ after_stage)
      (reaches_perm_from_2nd
        (basis_drop_loop hpl hcode hdeps sp' polysPtr ptVecPtr n physCur slotsCur rb0 after_stage
          postGoal hn_max hsp_align hpolys_bnd
          n 0 _ hn1 (by omega) rfl rfl (by simp) rfl rfl rfl rfl rfl hv4 hpres'.congr
          (fun rb_l hsp_l hx19_l hx21_l hx25_l hx27_l hx28_l hv4_l hpres_l => ?_))
        (by dsimp only [after_stage]; rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; sep_perm)) ?_
    · -- `0xfcc .. 0xfec`: free `polysPtr` (`24 * n` B, align 8)
      have hrb_l : rb_l = { rb_l with
            sp := sp', x19 := BitVec.ofNat 64 n, x21 := polysPtr,
            x25 := 0x7ffffffffffffffe#64, x27 := 24#64, x28 := ptVecPtr } := by
        cases rb_l; dsimp only at hsp_l hx19_l hx21_l hx25_l hx27_l hx28_l
        subst hsp_l hx19_l hx21_l hx25_l hx27_l hx28_l; rfl
      rw [hrb_l] at hv4_l ⊢; clear hrb_l
      have hpres_l' : X29SimdPres rb0 _ := hpres_l.congr
      dsimp only [after_stage]
      sym_steps to 0xfd0
      sym_branch hcbz_n
      · exfalso
        have h0 := (cap_ofNat64_eq_zero_iff (by omega : n < 2 ^ 63)).mp hcbz_n
        omega
      · sym_steps to 0xfe4
        have _hmul24 : _ = n * 24 := mul24_cap_toNat (by omega)
        rw [Nat.mul_comm 24 n]
        have hdealloc_vec := hdeps.dealloc_ok polysPtr (n * 24) physCur slotsCur
        sym_call hdealloc_vec
        refine reaches_x29SimdPres hpres_l' ‹CalleeSavedPreserved _ _› fun hpres_f => ?_
        clear ‹CalleeSavedPreserved _ _›
        sym_steps to 0xfec
        let rest_fec : SepProp :=
          StackBelow sp' deallocSN ∗
          ptsToUninit (sp' + 0x370#64) 24 ∗
          StagedPolyAt360 m.Block sp' (BitVec.ofNat 64 n) outPoly ∗
          m.Heap physCur slotsCur ∗ frameR
        refine reaches_bupd_from_2nd (Q_rest := ptsToUninit (sp' + 0x28#64) 8 ∗ rest_fec)
          (reaches_perm_from_2nd (hk _ rfl rfl rfl rfl rfl pack8h_8_eq hpres_f.congr)
            (by dsimp only [rest_fec]; sep_perm)) ?_
        have hheap := m.Heap_mono
          (phys := physCur + VerifiedLibraries.Mallocng.Pure.freePhysRefund (n * 24))
          (phys' := physCur) (slots := slotsCur) (slots' := slotsCur)
          (Nat.le_add_right _ _) (Nat.le_refl _)
        refine Entails.trans (by sep_rw [hheap]; dsimp only [rest_fec]; sep_perm : _ ⊢ _ ∗ rest_fec)
          (Entails.trans (sepConj_mono (ptsTo_uninit_of_full (sp' + 0x28#64) (leBytes64 (BitVec.ofNat 64 n))) Entails.rfl)
            (bupd_frame_r _ _))
    · sep_rw [hstage]
      let keep370 : SepProp :=
        StackBelow sp' deallocSN ∗ ptsToUninit polysPtr 0 ∗
        DropSliceReady m.Block 2 polysPtr n ∗ m.Heap physCur slotsCur ∗
        ptsToU64 (sp' + 0x28#64) .full (BitVec.ofNat 64 n) ∗
        StagedPolyAt360 m.Block sp' (BitVec.ofNat 64 n) outPoly ∗
        m.Block polysPtr (24 * n) ∗ frameR
      refine Entails.trans (by dsimp only [keep370]; sep_perm :
          _ ⊢ (ptsToU64 (sp' + 0x370#64) .full (BitVec.ofNat 64 n) ∗
               ptsTo (sp' + 0x378#64) .full (leBytes64 outBufPtr ++ leBytes64 (BitVec.ofNat 64 n))) ∗ keep370)
        (Entails.trans (sepConj_mono hd370 Entails.rfl)
          (Entails.trans (bupd_frame_r _ _)
            (bupd_mono (by dsimp only [keep370, after_stage]; sep_perm))))
  · rw [h378_eq]; sep_rw [← ptsTo_u64_pair (sp' + 0x378#64) outBufPtr (BitVec.ofNat 64 n)]
    have hready := hbss_len ▸ flatVecSliceOwn_to_dropSliceReady m (elemSize := 2) (elemAlign := 2) polysPtr bss
    refine Entails.trans (by dsimp only [rest_f80, bss]; rw [ptsToUninit_zero]; sep_perm :
        _ ⊢ FlatVecSliceOwn m.Block 2 2 polysPtr bss ∗ rest_f80)
      (Entails.trans (sepConj_mono hready Entails.rfl) (bupd_frame_r _ _))

end DropBasis

end LibsignalBinary.Proofs.Spqr.PolyNextChunkAddAssign
