/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Spec
public import LibsignalBinary.Proofs.Spqr.CpuCheck -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Reduce -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `Poly::lagrange_interpolate_prepare` Base & Ready Proofs (`PolyInterpPrep`)

Pure totality (`polyLagrangePrepVal`), placement/code-context bundles, slice/storage helpers,
`PolyLagrangePrepRawPost` specs, loop theorems, and `Ready` contracts for
`Poly::lagrange_interpolate_prepare`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyInterpPrep
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj false_elim sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_right pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_intro sepExists_elim sepExists_sepConj_left bupd_mono bupd_frame_r bupd_sepConj ptsTo_uninit_of_full ptsTo_append ptsToUninit_add ptsToUninit_zero Reaches_ptsTo_va_bound Reaches_ptsToUninit_va_bound)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memsetUninitSpec memsetUninitSpec_frameX16 memsetUninitSpec_frameX30)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (AllocIface unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30)
open CryptoVerification.LibsignalSpqrV1 (GF16 Pt Poly USIZE_MAX)
open CryptoVerification.LibsignalSpqrV1.reduce (reduceByteEntry polyReduce)
open CryptoVerification.LibsignalSpqrV1.unaccelerated (polyMul)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrFlatVecOwn gf16ListLeBytes gf16ListLeBytes_length ptListLeBytes ptListLeBytes_length PolyOwn)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.CpuCheck (initAtom storageAtom SpqrCpuStorageReadyAt spqrWritableInit_unpack storage_add16_align4)
open LibsignalBinary.Proofs.Spqr.Gf16Reduce (reduceBytesAtom dup_roData_reduceBytes ubfx16_x9_eq zext64_trunc32_xor)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (gf16Mul2UnreducedAtom SpqrCpuStorageHwReady SpqrOnceStorageAt SpqrOnceStorageInv reaches_pure_4th exec_abi_call_norm mul2UnreducedOut
  gf16Mul2UnreducedSpec_frameX16 gf16Mul2UnreducedSpec_frameX30 gf16_mul2_unreduced_atom_ok polyReduce_polyMul_comm lsr32_unred_eq)
open LibsignalBinary.Proofs.Spqr.Gf16 (Gf16Placement Gf16CodeCtx)
open LibsignalBinary.Proofs.Spqr.RawVecBase (max_malloc_req_lt_pow64 ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyLagrangePrepAtom polyLagrangeCompAtom SpqrPolyExtDeps gf16ListLeBytes_nil gf16ListLeBytes_cons gf16ListLeBytes_append gf16ListLeBytes_replicate_zero
  ptListLeBytes_cons ptListLeBytes_append)
open LibsignalBinary.Generated.Spqr (cst16_off120Atom cst16_off130Atom cst16_off140Atom cst16_off150Atom cst16_off160Atom cst16_off170Atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_234AtomId
  rNvNtNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf17check_accelerated15use_accelerated7STORAGE_0AtomId)
attribute [local simp] gf16Mul2UnreducedSpec_frameX16 gf16Mul2UnreducedSpec_frameX30
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30

/-! ## 1. Pure Totality for `Poly.lagrangeInterpolatePrepare` -/
@[expose] def multXdiffTrailingPure (diff : GF16) : Nat → Nat → List GF16 → List GF16
  | _, 0, coeffs => coeffs
  | idx, rem + 1, coeffs => multXdiffTrailingPure diff (idx + 1) rem (coeffs.set (idx - 1) (GF16.sub (coeffs.getD (idx - 1) GF16.ZERO) (GF16.mul (coeffs.getD idx GF16.ZERO) diff)))
theorem multXdiffTrailingPure_length (diff : GF16) : ∀ idx rem coeffs, (multXdiffTrailingPure diff idx rem coeffs).length = coeffs.length
  | _, 0, _ => rfl
  | idx, rem + 1, _ => by simp only [multXdiffTrailingPure, multXdiffTrailingPure_length diff (idx + 1) rem, List.length_set]
theorem multXdiffAssignTrailingLoop_eq_ok (diff : GF16) : ∀ idx rem coeffs, 1 ≤ idx → idx + rem ≤ coeffs.length →
      Poly.multXdiffAssignTrailingLoop diff idx rem coeffs = .ok (multXdiffTrailingPure diff idx rem coeffs)
  | _, 0, _, _, _ => rfl
  | idx, rem + 1, coeffs, h1, hbnd => by
    have hgi : coeffs[idx]? = some (coeffs[idx]'(by omega)) := List.getElem?_eq_getElem (by omega); have hgp : coeffs[idx - 1]? = some (coeffs[idx - 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
    simp only [Poly.multXdiffAssignTrailingLoop, multXdiffTrailingPure, beq_false_of_ne (show idx ≠ 0 by omega), Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD, hgi, hgp, Option.getD_some]
    exact multXdiffAssignTrailingLoop_eq_ok diff (idx + 1) rem _ (by omega) (by rw [List.length_set]; omega)
@[expose] def lagrangePrepLoopPure (pts : List Pt) (offset : Nat) : Nat → Nat → List GF16 → List GF16
  | _, 0, coeffs => coeffs
  | i, rem + 1, coeffs => lagrangePrepLoopPure pts offset (i + 1) rem (multXdiffTrailingPure (pts.getD i { x := GF16.ZERO, y := GF16.ZERO }).x (offset - i) (i + 1) coeffs)
theorem lagrangePrepLoopPure_length (pts : List Pt) (offset : Nat) : ∀ i rem coeffs, (lagrangePrepLoopPure pts offset i rem coeffs).length = coeffs.length
  | _, 0, _ => rfl
  | i, rem + 1, _ => by simp only [lagrangePrepLoopPure, lagrangePrepLoopPure_length pts offset (i + 1) rem, multXdiffTrailingPure_length]
theorem lagrangeInterpolatePrepareLoop_eq_ok (pts : List Pt) : ∀ i rem coeffs, i + rem = pts.length → coeffs.length = pts.length + 1 →
      Poly.lagrangeInterpolatePrepareLoop pts pts.length i rem { coefficients := coeffs } = .ok { coefficients := lagrangePrepLoopPure pts pts.length i rem coeffs }
  | _, 0, _, _, _ => rfl
  | i, rem + 1, coeffs, _, hlen => by
    have hpt : pts[i]? = some (pts[i]'(by omega)) := List.getElem?_eq_getElem (by omega); have htr := multXdiffAssignTrailingLoop_eq_ok (pts[i]'(by omega)).x (pts.length - i) (i + 1) coeffs (by omega) (by omega)
    simp only [Poly.lagrangeInterpolatePrepareLoop, lagrangePrepLoopPure, List.getD_eq_getElem?_getD, hpt, Option.getD_some, show ¬ (i > pts.length) by omega, ↓reduceIte, Poly.multXdiffAssignTrailing,
      show ¬ (pts.length - i ≥ coeffs.length) by omega, show coeffs.length - (pts.length - i) = i + 1 by omega, bind, Except.bind, htr]
    exact lagrangeInterpolatePrepareLoop_eq_ok pts (i + 1) rem _ (by omega) (by rw [multXdiffTrailingPure_length]; exact hlen)
@[expose] def polyLagrangePrepVal (pts : List Pt) : Poly :=
  { coefficients := lagrangePrepLoopPure pts pts.length 0 pts.length (List.replicate pts.length GF16.ZERO ++ [GF16.ONE]) }
theorem polyLagrangePrepVal_length (pts : List Pt) : (polyLagrangePrepVal pts).coefficients.length = pts.length + 1 := by
  simp [polyLagrangePrepVal, lagrangePrepLoopPure_length]
theorem lagrangeInterpolatePrepare_eq_ok {pts : List Pt} (hreq : 2 * (pts.length + 1) ≤ MAX_MALLOC_REQ) : Poly.lagrangeInterpolatePrepare pts = .ok (polyLagrangePrepVal pts) := by
  have husize : ¬ (pts.length + 1 > USIZE_MAX) := by dsimp [MAX_MALLOC_REQ, USIZE_MAX] at hreq ⊢; omega
  simp only [Poly.lagrangeInterpolatePrepare, polyLagrangePrepVal, husize, ↓reduceIte]; exact lagrangeInterpolatePrepareLoop_eq_ok pts 0 pts.length _ (Nat.zero_add _) (by simp)

/-! ## 2. Placement & Persistent Context -/
structure SpqrPolyInterpPlacement (pl : LinkPlacement) : Prop where
  gf16 : Gf16Placement pl := by exact {}
  ven_prep : ∀ off ∈ [0x34, 0x40, 0x64, 0x1b4, 0x1f0], pl.veneerAt polyLagrangePrepAtom.id off = none := by decide
  ven_comp : ∀ off ∈ [0x88, 0xe0, 0x118, 0x180, 0x210], pl.veneerAt polyLagrangeCompAtom.id off = none := by decide
@[expose] def SpqrPolyInterpCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded polyLagrangePrepAtom pl ∗ CodeAtomLoaded polyLagrangeCompAtom pl ∗
  RODataAtomLoaded cst16_off120Atom pl ∗ RODataAtomLoaded cst16_off130Atom pl ∗
  RODataAtomLoaded cst16_off140Atom pl ∗ RODataAtomLoaded cst16_off150Atom pl ∗
  RODataAtomLoaded cst16_off160Atom pl ∗ RODataAtomLoaded cst16_off170Atom pl ∗ Gf16CodeCtx pl
instance instSepPersistentSpqrPolyInterpCodeCtx (pl : LinkPlacement) : SepPersistent (SpqrPolyInterpCodeCtx pl) := by unfold SpqrPolyInterpCodeCtx; infer_instance
theorem unpack_interp_ctx {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ SpqrPolyInterpCodeCtx pl) : (ctx ⊢ CodeAtomLoaded polyLagrangePrepAtom pl) ∧ (ctx ⊢ CodeAtomLoaded polyLagrangeCompAtom pl) ∧
    (ctx ⊢ RODataAtomLoaded cst16_off120Atom pl) ∧ (ctx ⊢ RODataAtomLoaded cst16_off130Atom pl) ∧ (ctx ⊢ RODataAtomLoaded cst16_off140Atom pl) ∧ (ctx ⊢ RODataAtomLoaded cst16_off150Atom pl) ∧
    (ctx ⊢ RODataAtomLoaded cst16_off160Atom pl) ∧ (ctx ⊢ RODataAtomLoaded cst16_off170Atom pl) ∧ (ctx ⊢ Gf16CodeCtx pl) ∧ (ctx ⊢ CodeAtomLoaded gf16Mul2UnreducedAtom pl) ∧
    (ctx ⊢ RODataAtomLoaded reduceBytesAtom pl) ∧ (ctx ⊢ RODataAtomLoaded Gf16Accel.oncePanicLocAtom pl) := by
  have hg : ctx ⊢ Gf16CodeCtx pl := Entails.trans hctx (by unfold SpqrPolyInterpCodeCtx; sep_cancel)
  exact ⟨Entails.trans hctx (by unfold SpqrPolyInterpCodeCtx; sep_cancel), Entails.trans hctx (by unfold SpqrPolyInterpCodeCtx; sep_cancel), Entails.trans hctx (by unfold SpqrPolyInterpCodeCtx; sep_cancel),
    Entails.trans hctx (by unfold SpqrPolyInterpCodeCtx; sep_cancel), Entails.trans hctx (by unfold SpqrPolyInterpCodeCtx; sep_cancel), Entails.trans hctx (by unfold SpqrPolyInterpCodeCtx; sep_cancel),
    Entails.trans hctx (by unfold SpqrPolyInterpCodeCtx; sep_cancel), Entails.trans hctx (by unfold SpqrPolyInterpCodeCtx; sep_cancel), hg, Entails.trans hg (by unfold Gf16CodeCtx; sep_cancel),
    Entails.trans hg (by unfold Gf16CodeCtx; sep_cancel), Entails.trans hg (by unfold Gf16CodeCtx; sep_cancel)⟩
theorem finish_abi_call_post {onExit : ProcessOutcome → Prop} {ctx rawPost ownPost R : SepProp} [SepPersistent ctx] {stackN : Nat} (rb rb' : MachineRegs) (hcs : CalleeSavedPreserved rb { rb' with
      x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22, x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26, x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp })
    (himp : rawPost ∗ R ⊢ ownPost) : Reaches onExit rb.x30 (ctx ∗ regsOwn { rb' with
        x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22, x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26, x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } ∗
      StackBelow rb.sp stackN ∗ rawPost ∗ R) (fun pc => ⌜pc = rb.x30⌝ ∗ ∃ₛ rb1 : MachineRegs, ⌜CalleeSavedPreserved rb rb1⌝ ∗ regsOwn rb1 ∗ StackBelow rb.sp stackN ∗ ownPost) := by
  refine Reaches.mono_pre ?_ (Reaches.refl (onExit := onExit) (pc := rb.x30) _)
  refine Entails.trans ?_ (sepExists_intro _ { rb' with
    x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22, x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26, x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp })
  refine pure_sepConj_intro_left hcs ?_; sep_rw [himp]; sep_perm

/-! ## 3. Shared Slice-Focusing, Storage & Register Helpers -/
theorem ptsTo_ptListLeBytes_focus {ptsPtr : BitVec 64} {dq : Dfrac} {pts : List Pt} {i : Nat} (hi : i < pts.length) (hbnd : 4 * pts.length ≤ 2 ^ 64) :
    ptsTo ptsPtr dq (ptListLeBytes pts) = (ptsTo ptsPtr dq (ptListLeBytes (pts.take i)) ∗ ptsToU16 (ptsPtr + BitVec.ofNat 64 (4 * i)) dq pts[i].x.value ∗
      ptsToU16 (ptsPtr + BitVec.ofNat 64 (4 * i) + 2#64) dq pts[i].y.value ∗ ptsTo (ptsPtr + BitVec.ofNat 64 (4 * (i + 1))) dq (ptListLeBytes (pts.drop (i + 1)))) := by
  have hsp : ptListLeBytes pts = ptListLeBytes (pts.take i) ++ (leBytes16 pts[i].x.value ++ leBytes16 pts[i].y.value ++ ptListLeBytes (pts.drop (i + 1))) := by
    conv => lhs; rw [← List.take_append_drop i pts, List.drop_eq_getElem_cons hi]
    rw [ptListLeBytes_append, ptListLeBytes_cons, List.append_assoc]
  have hlt : (ptListLeBytes (pts.take i)).length = 4 * i := by rw [ptListLeBytes_length, List.length_take_of_le (by omega)]; omega
  have hld : (ptListLeBytes (pts.drop (i + 1))).length = 4 * (pts.length - (i + 1)) := by rw [ptListLeBytes_length, List.length_drop]; omega
  have hlx : (leBytes16 pts[i].x.value).length = 2 := rfl; have hly : (leBytes16 pts[i].y.value).length = 2 := rfl
  rw [hsp, ptsTo_append (by rw [hlt, List.length_append, List.length_append, hlx, hly, hld]; omega), hlt, List.append_assoc, ptsTo_append (by rw [hlx, List.length_append, hly, hld]; omega), hlx,
    ptsTo_append (by rw [hly, hld]; omega), hly]
  have ha : (ptsPtr + BitVec.ofNat 64 (4 * i) + 2#64) + 2#64 = ptsPtr + BitVec.ofNat 64 (4 * (i + 1)) := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1; rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; rfl
  rw [ha]; rfl
theorem ptsTo_gf16ListLeBytes_focus_pair {base : BitVec 64} {dq : Dfrac} {coeffs : List GF16} {idx : Nat} (h1 : 1 ≤ idx) (hidx : idx < coeffs.length) (hbnd : 2 * coeffs.length ≤ 2 ^ 64) :
    ptsTo base dq (gf16ListLeBytes coeffs) = (ptsTo base dq (gf16ListLeBytes (coeffs.take (idx - 1))) ∗ ptsToU16 (base + BitVec.ofNat 64 (2 * (idx - 1))) dq coeffs[idx - 1].value ∗
      ptsToU16 (base + BitVec.ofNat 64 (2 * idx)) dq coeffs[idx].value ∗ ptsTo (base + BitVec.ofNat 64 (2 * (idx + 1))) dq (gf16ListLeBytes (coeffs.drop (idx + 1)))) := by
  have hsp : gf16ListLeBytes coeffs = gf16ListLeBytes (coeffs.take (idx - 1)) ++ (leBytes16 coeffs[idx - 1].value ++ (leBytes16 coeffs[idx].value ++ gf16ListLeBytes (coeffs.drop (idx + 1)))) := by
    have hd1 : coeffs.drop (idx - 1) = (coeffs[idx - 1]'(by omega)) :: coeffs.drop idx := by
      rw [List.drop_eq_getElem_cons (by omega), show idx - 1 + 1 = idx by omega]
    conv => lhs; rw [← List.take_append_drop (idx - 1) coeffs, hd1, List.drop_eq_getElem_cons hidx]
    rw [gf16ListLeBytes_append, gf16ListLeBytes_cons, gf16ListLeBytes_cons]
  have hlt : (gf16ListLeBytes (coeffs.take (idx - 1))).length = 2 * (idx - 1) := by rw [gf16ListLeBytes_length, List.length_take_of_le (by omega)]; omega
  have hld : (gf16ListLeBytes (coeffs.drop (idx + 1))).length = 2 * (coeffs.length - (idx + 1)) := by rw [gf16ListLeBytes_length, List.length_drop]; omega
  have hl1 : (leBytes16 coeffs[idx - 1].value).length = 2 := rfl; have hl2 : (leBytes16 coeffs[idx].value).length = 2 := rfl
  rw [hsp, ptsTo_append (by rw [hlt, List.length_append, hl1, List.length_append, hl2, hld]; omega), hlt,
    ptsTo_append (by rw [hl1, List.length_append, hl2, hld]; omega), hl1, ptsTo_append (by rw [hl2, hld]; omega), hl2]
  have ha1 : (base + BitVec.ofNat 64 (2 * (idx - 1))) + 2#64 = base + BitVec.ofNat 64 (2 * idx) := by
    rw [BitVec.add_assoc]; congr 1; rw [← BitVec.ofNat_add]; congr 1; omega
  have ha2 : (base + BitVec.ofNat 64 (2 * idx)) + 2#64 = base + BitVec.ofNat 64 (2 * (idx + 1)) := by
    rw [BitVec.add_assoc]; congr 1; rw [← BitVec.ofNat_add]; rfl
  rw [ha1, ha2]; rfl
theorem ptsTo_gf16ListLeBytes_unfocus_set1 {base : BitVec 64} {dq : Dfrac} {coeffs : List GF16} {idx : Nat} (vPrev : GF16) (h1 : 1 ≤ idx) (hidx : idx < coeffs.length) (hbnd : 2 * coeffs.length ≤ 2 ^ 64) :
    (ptsTo base dq (gf16ListLeBytes (coeffs.take (idx - 1))) ∗ ptsToU16 (base + BitVec.ofNat 64 (2 * (idx - 1))) dq vPrev.value ∗ ptsToU16 (base + BitVec.ofNat 64 (2 * idx)) dq coeffs[idx].value ∗
      ptsTo (base + BitVec.ofNat 64 (2 * (idx + 1))) dq (gf16ListLeBytes (coeffs.drop (idx + 1)))) = ptsTo base dq (gf16ListLeBytes (coeffs.set (idx - 1) vPrev)) := by
  rw [ptsTo_gf16ListLeBytes_focus_pair (coeffs := coeffs.set (idx - 1) vPrev) h1 (by rw [List.length_set]; exact hidx) (by rw [List.length_set]; exact hbnd),
    List.take_set_of_le (by omega), List.drop_set_of_lt (by omega), List.getElem_set_self (by simp only [List.length_set]; omega), List.getElem_set_ne (by omega)]
theorem reaches_unfocus_pt {onExit : ProcessOutcome → Prop} {pc : BitVec 64} (ptsPtr : BitVec 64) (dq : Dfrac) {pts : List Pt} {i : Nat} {pre rest : SepProp} {post : BitVec 64 → SepProp}
    (hi : i < pts.length) (hbnd : 4 * pts.length ≤ 2 ^ 64) (hpre : pre ⊢ (ptsTo ptsPtr dq (ptListLeBytes (pts.take i)) ∗ ptsToU16 (ptsPtr + BitVec.ofNat 64 (4 * i)) dq pts[i].x.value ∗
      ptsToU16 (ptsPtr + BitVec.ofNat 64 (4 * i) + 2#64) dq pts[i].y.value ∗ ptsTo (ptsPtr + BitVec.ofNat 64 (4 * (i + 1))) dq (ptListLeBytes (pts.drop (i + 1)))) ∗ rest)
    (hk : Reaches onExit pc (ptsTo ptsPtr dq (ptListLeBytes pts) ∗ rest) post) : Reaches onExit pc pre post := by
  refine Reaches.mono_pre (Entails.trans hpre ?_) hk; rw [← ptsTo_ptListLeBytes_focus hi hbnd]; exact Entails.rfl
theorem reaches_unpack_ready {onExit : ProcessOutcome → Prop} {pc : BitVec 64} (pl : LinkPlacement) {pre rest : SepProp} {post : BitVec 64 → SepProp} (hpre : pre ⊢ SpqrCpuStorageHwReady pl ∗ rest)
    (hk : (pl.atomAddr storageAtom.id).toNat % 8 = 0 → (pl.atomAddr storageAtom.id).toNat + 24 ≤ 2 ^ 48 → Reaches onExit pc (ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗
        ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗ ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
        ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗ ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8) ∗ rest) post) :
    Reaches onExit pc pre post := by
  refine Reaches.mono_pre hpre ?_
  rw [show SpqrCpuStorageHwReady pl = SpqrCpuStorageReadyAt pl 1#8 from rfl, CpuCheck.spqrCpuStorageReadyAt_one_eq, sepConj_assoc]
  exact Reaches.pure_left fun ⟨ha, hb⟩ => Reaches.mono_pre (by sep_cancel) (hk ha hb)
theorem reaches_unpack_ready_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64} (pl : LinkPlacement) {ctx pre rest : SepProp} {post : BitVec 64 → SepProp}
    (hpre : pre ⊢ ctx ∗ SpqrCpuStorageHwReady pl ∗ rest)
    (hk : (pl.atomAddr storageAtom.id).toNat % 8 = 0 → (pl.atomAddr storageAtom.id).toNat + 24 ≤ 2 ^ 48 →
      Reaches onExit pc ((ctx ∗ AtomSep.cpuPmull) ∗ ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗
        ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗ ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
        ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗ ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8) ∗ rest) post) :
    Reaches onExit pc pre post := by
  refine Reaches.mono_pre (Entails.trans hpre (by sep_perm : (ctx ∗ SpqrCpuStorageHwReady pl ∗ rest) ⊢ (SpqrCpuStorageHwReady pl ∗ (ctx ∗ rest)))) ?_
  rw [show SpqrCpuStorageHwReady pl = SpqrCpuStorageReadyAt pl 1#8 from rfl, CpuCheck.spqrCpuStorageReadyAt_one_eq, sepConj_assoc]
  exact Reaches.pure_left fun ⟨ha, hb⟩ => Reaches.mono_pre (by sep_perm) (hk ha hb)
theorem reaches_unpack_init {onExit : ProcessOutcome → Prop} {pc : BitVec 64} (pl : LinkPlacement) {pre rest : SepProp} {post : BitVec 64 → SepProp}
    (halign0 : (pl.atomAddr storageAtom.id).toNat % 8 = 0) (hpre : pre ⊢ SpqrWritableInit pl ∗ rest) (hk : (pl.atomAddr storageAtom.id).toNat % 8 = 0 → (pl.atomAddr storageAtom.id).toNat + 24 ≤ 2 ^ 48 →
      Reaches onExit pc (ptsToU8 (pl.atomAddr storageAtom.id) .full 0xff#8 ∗ ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗
        ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗ ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE ∗
        ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8) ∗ rest) post) : Reaches onExit pc pre post := by
  refine Reaches.mono_pre (Entails.trans hpre (sepConj_mono_left _ (spqrWritableInit_unpack pl halign0))) ?_
  dsimp only; rw [sepConj_assoc]; exact Reaches.pure_left fun ⟨ha, hb⟩ => Reaches.mono_pre (by sep_perm) (hk ha hb)
theorem reaches_unpack_once {onExit : ProcessOutcome → Prop} {pc : BitVec 64} (pl : LinkPlacement) {ctx regs pre rest : SepProp} {post : BitVec 64 → SepProp} (hpre : pre ⊢ ctx ∗ regs ∗ SpqrOnceStorageInv pl ∗ rest)
    (hinit : Reaches onExit pc (ctx ∗ regs ∗ SpqrWritableInit pl ∗ rest) post) (hready : Reaches onExit pc (ctx ∗ regs ∗ SpqrCpuStorageHwReady pl ∗ rest) post) : Reaches onExit pc pre post := by
  refine Reaches.mono_pre (P' := (∃ₛ b : Bool, SpqrOnceStorageAt pl b) ∗ (ctx ∗ regs ∗ rest)) (Entails.trans hpre (by dsimp only [SpqrOnceStorageInv]; sep_perm)) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun b => ?_
  cases b <;> dsimp only [SpqrOnceStorageAt]
  · exact Reaches.mono_pre (by sep_perm) hinit
  · exact Reaches.mono_pre (by sep_perm) hready
theorem lsl1_ofNat_eq {n : Nat} (hn : 2 * n < 2 ^ 64) : (BitVec.ofNat 64 n) <<< 1 = BitVec.ofNat 64 (2 * n) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hn]; omega
theorem lsl2_ofNat_eq {i : Nat} (hi : 4 * i < 2 ^ 64) : (BitVec.ofNat 64 i) <<< 2 = BitVec.ofNat 64 (4 * i) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hi]; omega
@[expose] def SimdCalleeSaved (rb0 rb : MachineRegs) : Prop :=
  rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 ∧ rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
  rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧ rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
  rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧ rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
  rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧ rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64
theorem SimdCalleeSaved.refl (rb : MachineRegs) : SimdCalleeSaved rb rb := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem SimdCalleeSaved.step_cs {rb0 rb1 rb2 rb3 rb4 : MachineRegs} (h0 : SimdCalleeSaved rb0 rb1) (hcs : CalleeSavedPreserved rb2 rb3)
    (h12 : SimdCalleeSaved rb1 rb2) (h34 : SimdCalleeSaved rb3 rb4) : SimdCalleeSaved rb0 rb4 :=
  ⟨h34.1.trans (hcs.d8_eq.trans (h12.1.trans h0.1)), h34.2.1.trans (hcs.d9_eq.trans (h12.2.1.trans h0.2.1)),
   h34.2.2.1.trans (hcs.d10_eq.trans (h12.2.2.1.trans h0.2.2.1)), h34.2.2.2.1.trans (hcs.d11_eq.trans (h12.2.2.2.1.trans h0.2.2.2.1)),
   h34.2.2.2.2.1.trans (hcs.d12_eq.trans (h12.2.2.2.2.1.trans h0.2.2.2.2.1)), h34.2.2.2.2.2.1.trans (hcs.d13_eq.trans (h12.2.2.2.2.2.1.trans h0.2.2.2.2.2.1)),
   h34.2.2.2.2.2.2.1.trans (hcs.d14_eq.trans (h12.2.2.2.2.2.2.1.trans h0.2.2.2.2.2.2.1)), h34.2.2.2.2.2.2.2.trans (hcs.d15_eq.trans (h12.2.2.2.2.2.2.2.trans h0.2.2.2.2.2.2.2))⟩
theorem apply_with_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : ∀ rb1 : MachineRegs, rb1 = rb → Reaches onExit pc (ctx ∗ regsOwn rb1 ∗ rest) post) : Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post := hk rb rfl
theorem drop_ro_u16_at {addr : BitVec 64} {v : BitVec 16} {A B rest : SepProp} : (A ∗ B ∗ ptsToU16 addr .discarded v ∗ rest) ⊢ (A ∗ B ∗ rest) :=
  sepConj_mono_right A (sepConj_mono_right B (sepConj_elim_right _ _))
theorem trunc16_zext16 (v : BitVec 16) : (BitVec.zeroExtend 64 v).truncate 16 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.truncate_eq_setWidth, hk]
theorem trunc16_mov_w (v : BitVec 16) : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 v))).truncate 16 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.truncate_eq_setWidth, hk]
theorem resolveTarget_atom_0 {pl : LinkPlacement} {id : AtomSep.ObjLink.AtomId} : pl.resolveTarget (.atom id 0) 0 = pl.atomAddr id := by
  change (pl.atomAddr id + 0#64) + 0#64 = _; rw [BitVec.add_zero, BitVec.add_zero]
theorem resolveTarget_atom_8 {pl : LinkPlacement} {id : AtomSep.ObjLink.AtomId} : pl.resolveTarget (.atom id 0) 8 = pl.atomAddr id + 8#64 := by
  change (pl.atomAddr id + 0#64) + 8#64 = _; rw [BitVec.add_zero]
theorem resolveTarget_atom_16 {pl : LinkPlacement} {id : AtomSep.ObjLink.AtomId} : pl.resolveTarget (.atom id 0) 16 = pl.atomAddr id + 16#64 := by
  change (pl.atomAddr id + 0#64) + 16#64 = _; rw [BitVec.add_zero]
theorem pack_storage_hw_ready (pl : LinkPlacement) (halign : (pl.atomAddr storageAtom.id).toNat % 8 = 0) (hbnd : (pl.atomAddr storageAtom.id).toNat + 24 ≤ 2 ^ 48) : (ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗
      ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗ ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
      ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full 0#32 ∗ ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8) ∗ AtomSep.cpuPmull) ⊢ SpqrCpuStorageHwReady pl := by
  rw [show SpqrCpuStorageHwReady pl = SpqrCpuStorageReadyAt pl 1#8 from rfl, CpuCheck.spqrCpuStorageReadyAt_one_eq]
  dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE]; exact pure_sepConj_intro_left ⟨halign, hbnd⟩ Entails.rfl
theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp} (hf : R ⊢ ⌜False⌝) : Reaches onExit pc R post :=
  Reaches.mono_pre (Entails.trans hf (false_elim (⌜False⌝ ∗ emp))) (Reaches.pure_left False.elim)
theorem reaches_uninit_va4 {onExit : ProcessOutcome → Prop} {pc ptr : BitVec 64} {len : Nat} {A B C rest : SepProp} {Q : BitVec 64 → SepProp} (hpos : 0 < len)
    (hk : ptr.toNat + len ≤ USER_VA_LIMIT → Reaches onExit pc (A ∗ B ∗ C ∗ ptsToUninit ptr len ∗ rest) Q) : Reaches onExit pc (A ∗ B ∗ C ∗ ptsToUninit ptr len ∗ rest) Q :=
  Reaches.mono_pre (P' := ptsToUninit ptr len ∗ (A ∗ B ∗ C ∗ rest)) (by sep_perm) (Reaches_ptsToUninit_va_bound hpos fun h => Reaches.mono_pre (by sep_perm) (hk h))
theorem reaches_pts_va5 {onExit : ProcessOutcome → Prop} {pc ptr : BitVec 64} {dq : Dfrac} {pts : List Pt} {A B C D rest : SepProp} {Q : BitVec 64 → SepProp}
    (hk : (1 ≤ pts.length → ptr.toNat + 4 * pts.length ≤ USER_VA_LIMIT) → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ ptsTo ptr dq (ptListLeBytes pts) ∗ rest) Q) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ ptsTo ptr dq (ptListLeBytes pts) ∗ rest) Q := by
  cases pts with
  | nil => exact hk (fun h => absurd h (by decide))
  | cons p ps =>
    have hne : ptListLeBytes (p :: ps) ≠ [] := by simp [ptListLeBytes_cons, leBytes16]
    refine Reaches.mono_pre (P' := ptsTo ptr dq (ptListLeBytes (p :: ps)) ∗ (A ∗ B ∗ C ∗ D ∗ rest)) (by sep_perm) (Reaches_ptsTo_va_bound hne fun hva => ?_)
    rw [ptListLeBytes_length] at hva; exact Reaches.mono_pre (by sep_perm) (hk fun _ => by omega)

/-! ## 4. Specifications & `PolyOwn` Packing for `Poly::lagrange_interpolate_prepare` -/
@[expose] def PolyLagrangePrepRawPostGen (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64) (pts : List Pt) : SepProp :=
  ∃ₛ bufPtr : BitVec 64, ⌜sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧ bufPtr.toNat + 2 * (pts.length + 1) ≤ 2 ^ 64⌝ ∗
    ptsToU64 sretPtr .full (BitVec.ofNat 64 (pts.length + 1)) ∗ ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
    ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
    ptsTo bufPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗ block bufPtr (2 * (pts.length + 1))
@[expose] def PolyLagrangePrepRawPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr : BitVec 64) (pts : List Pt) : SepProp :=
  ∃ₛ bufPtr : BitVec 64, ⌜sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧ bufPtr.toNat + 2 * (pts.length + 1) ≤ 2 ^ 64⌝ ∗
    ptsToU64 sretPtr .full (BitVec.ofNat 64 (pts.length + 1)) ∗ ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
    ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
    ptsTo bufPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗ m.Block bufPtr (2 * (pts.length + 1))
theorem polyLagrangePrepRaw_to_polyOwn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) {sretPtr : BitVec 64} {pts : List Pt} (hreq : 2 * (pts.length + 1) ≤ MAX_MALLOC_REQ) :
    PolyLagrangePrepRawPost m sretPtr pts ⊢ PolyOwn m.Block sretPtr .full (polyLagrangePrepVal pts) := by
  unfold PolyLagrangePrepRawPost PolyOwn SpqrFlatVecOwn; apply sepExists_elim; intro bufPtr; apply pure_sepConj_elim_left; intro ⟨hsret, hne, _, hbuf_bnd⟩
  have hlen_bs : (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients).length = (pts.length + 1) * 2 := by
    rw [gf16ListLeBytes_length, polyLagrangePrepVal_length]
  refine Entails.trans ?_ (sepExists_intro _ (pts.length + 1))
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [show (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients).length / 2 = pts.length + 1 by rw [hlen_bs]; omega,
    show pts.length + 1 ≠ 0 by omega, ↓reduceIte, Nat.sub_self, Nat.zero_mul, ptsToUninit_zero, show (pts.length + 1) * 2 = 2 * (pts.length + 1) by omega]
  exact pure_sepConj_intro_left ⟨hsret, by rw [hlen_bs]; omega, Nat.le_refl _, by dsimp [MAX_MALLOC_REQ] at hreq; omega, by dsimp [MAX_MALLOC_REQ] at hreq; omega, hne, by omega, hbuf_bnd⟩ (by sep_perm)
theorem pack_raw_post_gen (block : BitVec 64 → Nat → SepProp) {sretPtr bufPtr : BitVec 64} {pts : List Pt}
    (hpure : sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧ bufPtr.toNat + 2 * (pts.length + 1) ≤ 2 ^ 64) :
    (ptsToU64 sretPtr .full (BitVec.ofNat 64 (pts.length + 1)) ∗ ptsToU64 (sretPtr + 8#64) .full bufPtr ∗ ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 (pts.length + 1))) ∗
      ptsTo bufPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗ block bufPtr (2 * (pts.length + 1))) ⊢ PolyLagrangePrepRawPostGen block sretPtr pts := by
  unfold PolyLagrangePrepRawPostGen; refine Entails.trans ?_ (sepExists_intro _ bufPtr); dsimp only [ptsToU64]; exact pure_sepConj_intro_left hpure Entails.rfl
theorem pack_raw_post {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) {sretPtr bufPtr : BitVec 64} {pts : List Pt}
    (hpure : sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧ bufPtr.toNat + 2 * (pts.length + 1) ≤ 2 ^ 64) :
    (ptsToU64 sretPtr .full (BitVec.ofNat 64 (pts.length + 1)) ∗ ptsToU64 (sretPtr + 8#64) .full bufPtr ∗ ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 (pts.length + 1))) ∗
      ptsTo bufPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗ m.Block bufPtr (2 * (pts.length + 1))) ⊢ PolyLagrangePrepRawPost m sretPtr pts :=
  pack_raw_post_gen m.Block hpure
@[expose] def polyLagrangePrepRawReadyUnifiedSpec (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (maxReq : Nat)
    (allocPhys allocSlots : Nat → Nat) (sretPtr ptsPtr : BitVec 64) (dq : Dfrac) (pts : List Pt)
    (physAvail slotsAvail allocSN : Nat) : AbiSpec where
  stackNeed := 336 + allocSN
  pre := fun rb =>
    let req := 2 * (pts.length + 1)
    ⌜rb.x0 = sretPtr ∧ rb.x1 = ptsPtr ∧ rb.x2 = BitVec.ofNat 64 pts.length ∧ req ≤ maxReq ∧ allocPhys req ≤ physAvail ∧ allocSlots req ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ heap physAvail slotsAvail ∗ SpqrCpuStorageHwReady pl
  post := fun _ _ =>
    let req := 2 * (pts.length + 1)
    PolyLagrangePrepRawPostGen block sretPtr pts ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗
    heap (physAvail - allocPhys req) (slotsAvail - allocSlots req) ∗ SpqrCpuStorageHwReady pl
@[expose] def polyLagrangePrepRawOnceInvUnifiedSpec (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (maxReq : Nat)
    (allocPhys allocSlots : Nat → Nat) (sretPtr ptsPtr : BitVec 64) (dq : Dfrac) (pts : List Pt)
    (physAvail slotsAvail allocSN : Nat) (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp) : AbiSpec where
  stackNeed := 464 + allocSN + hwcapStackNeed
  pre := fun rb =>
    let req := 2 * (pts.length + 1)
    ⌜rb.x0 = sretPtr ∧ rb.x1 = ptsPtr ∧ rb.x2 = BitVec.ofNat 64 pts.length ∧ req ≤ maxReq ∧ allocPhys req ≤ physAvail ∧ allocSlots req ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ heap physAvail slotsAvail ∗
    ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv
  post := fun _ _ =>
    let req := 2 * (pts.length + 1)
    PolyLagrangePrepRawPostGen block sretPtr pts ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗
    heap (physAvail - allocPhys req) (slotsAvail - allocSlots req) ∗
    ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv
@[expose] def polyLagrangePrepRawReadySpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (m : MallocngIface onExit pl) (sretPtr ptsPtr : BitVec 64) (dq : Dfrac) (pts : List Pt)
    (physAvail slotsAvail allocSN : Nat) : AbiSpec where
  stackNeed := 336 + allocSN
  pre := fun rb =>
    let req := 2 * (pts.length + 1)
    ⌜rb.x0 = sretPtr ∧ rb.x1 = ptsPtr ∧ rb.x2 = BitVec.ofNat 64 pts.length ∧ req ≤ MAX_MALLOC_REQ ∧ mallocPhysCost req ≤ physAvail ∧ mallocSlotsCost req ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ m.Heap physAvail slotsAvail ∗ SpqrCpuStorageHwReady pl
  post := fun _ _ =>
    let req := 2 * (pts.length + 1)
    PolyLagrangePrepRawPost m sretPtr pts ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗
    m.Heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req) ∗ SpqrCpuStorageHwReady pl
#derive_abi_frames polyLagrangePrepRawReadySpec
@[expose] def polyLagrangePrepReadySpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (m : MallocngIface onExit pl) (sretPtr ptsPtr : BitVec 64) (dq : Dfrac) (pts : List Pt)
    (physAvail slotsAvail allocSN : Nat) : AbiSpec where
  stackNeed := 336 + allocSN
  pre := (polyLagrangePrepRawReadySpec pl m sretPtr ptsPtr dq pts physAvail slotsAvail allocSN).pre
  post := fun _ _ =>
    let req := 2 * (pts.length + 1)
    PolyOwn m.Block sretPtr .full (polyLagrangePrepVal pts) ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗
    m.Heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req) ∗ SpqrCpuStorageHwReady pl
#derive_abi_frames polyLagrangePrepReadySpec
@[expose] def polyLagrangePrepRawOnceInvSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (m : MallocngIface onExit pl) (sretPtr ptsPtr : BitVec 64) (dq : Dfrac) (pts : List Pt)
    (physAvail slotsAvail allocSN : Nat) (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (hwcapStackNeed : Nat) (hwcapInv : SepProp) : AbiSpec where
  stackNeed := 464 + allocSN + hwcapStackNeed
  pre := fun rb =>
    let req := 2 * (pts.length + 1)
    ⌜rb.x0 = sretPtr ∧ rb.x1 = ptsPtr ∧ rb.x2 = BitVec.ofNat 64 pts.length ∧ req ≤ MAX_MALLOC_REQ ∧ mallocPhysCost req ≤ physAvail ∧ mallocSlotsCost req ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ m.Heap physAvail slotsAvail ∗
    ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv
  post := fun _ _ =>
    let req := 2 * (pts.length + 1)
    PolyLagrangePrepRawPost m sretPtr pts ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗
    m.Heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req) ∗
    ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv
#derive_abi_frames polyLagrangePrepRawOnceInvSpec
@[expose] def polyLagrangePrepOnceInvSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (m : MallocngIface onExit pl) (sretPtr ptsPtr : BitVec 64) (dq : Dfrac) (pts : List Pt)
    (physAvail slotsAvail allocSN : Nat) (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (hwcapStackNeed : Nat) (hwcapInv : SepProp) : AbiSpec where
  stackNeed := 464 + allocSN + hwcapStackNeed
  pre := (polyLagrangePrepRawOnceInvSpec pl m sretPtr ptsPtr dq pts physAvail slotsAvail allocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).pre
  post := fun _ _ =>
    let req := 2 * (pts.length + 1)
    PolyOwn m.Block sretPtr .full (polyLagrangePrepVal pts) ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗
    m.Heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req) ∗
    ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv
#derive_abi_frames polyLagrangePrepOnceInvSpec

/-! ## 5. Inner & Outer Loop Proofs for `Poly::lagrange_interpolate_prepare` -/
private def checkNoRelocInstr (atom : AtomSep.ObjLink.CodeAtom) (off : Nat) (inst : Instr) : Bool :=
  (off % 4 == 0) && decide (off + 4 ≤ atom.bytes.length) && (AtomSep.ObjLink.relocSiteAt atom.relocs off == none) &&
  (Nat.max atom.align 4 % 4 == 0) && (Arm64.decode (word32OfBytesLE atom.bytes off) == some inst)
set_option maxRecDepth 16384 in
private theorem prep_xtn_ok_13c : checkNoRelocInstr polyLagrangePrepAtom 0x13c (.simdTwoRegMisc false false 0#2 0b10010#5 3#5 2#5) = true := rfl
private theorem step_xtn_8b {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx] {atom : AtomSep.ObjLink.CodeAtom} {pl : LinkPlacement} {rb : MachineRegs} {R : SepProp}
    {off : Nat} (rn rd : VReg) {post : BitVec 64 → SepProp} (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hok : checkNoRelocInstr atom off (.simdTwoRegMisc false false 0#2 0b10010#5 rn rd) = true)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4)) (ctx ∗ regsOwn (rb.writeVReg128 rd (Arm64.narrowSimdLanes false 8 0#128 (rb.readVReg128 rn) fun w => w)) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ R) post := by
  simp only [checkNoRelocInstr, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok; rcases hok with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩; refine AtomSep.ObjLink.step_atom_pure_noReloc hcode h1 h2 h3 h4 h5 rfl ?_
  rw [AtomSep.atomAddr_add_off_add4]; exact hcont
private theorem forget_simd_0_4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : ∀ v0 v1 v2 v3 v4 : BitVec 128, Reaches onExit pc (ctx ∗ regsOwn { rb with
      simd := { rb.simd with v0 := v0, v1 := v1, v2 := v2, v3 := v3, v4 := v4 } } ∗ R) post) : Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post := hk rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4
private theorem reaches_reclaim_u128_4 {onExit : ProcessOutcome → Prop} {pc sp' : BitVec 64} {A B rest : SepProp} {a b c d : BitVec 128} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (A ∗ B ∗ ptsToUninit (sp' + 144#64) 64 ∗ rest) post) : Reaches onExit pc (A ∗ B ∗ ptsTo (sp' + 144#64) .full (leBytes128 a ++ leBytes128 b) ∗
      ptsTo (sp' + 176#64) .full (leBytes128 c ++ leBytes128 d) ∗ rest) post := by
  have hb32 : (ptsTo (sp' + 144#64) .full (leBytes128 a ++ leBytes128 b) ∗ ptsTo (sp' + 176#64) .full (leBytes128 c ++ leBytes128 d)) ⊢ |==> ptsToUninit (sp' + 144#64) 64 := by
    refine Entails.trans (Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ _) (ptsTo_uninit_of_full _ _)) (bupd_sepConj _ _)) (bupd_mono ?_)
    have hm : (sp' + 144#64) + BitVec.ofNat 64 32 = sp' + 176#64 := by rw [BitVec.add_assoc]; rfl
    change (ptsToUninit (sp' + 144#64) 32 ∗ ptsToUninit (sp' + 176#64) 32) ⊢ _; rw [← hm, ← ptsToUninit_add (by decide)]; exact Entails.rfl
  exact Reaches.mono_pre (by sep_perm) (Reaches.bupd_left (Entails.trans (sepConj_mono_left _ hb32) (bupd_frame_r _ (A ∗ B ∗ rest))) (Reaches.mono_pre (by sep_perm) hk))
private theorem reaches_reclaim_u64_3rd {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64} {A B rest : SepProp} {v : BitVec 64} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (A ∗ B ∗ ptsToUninit addr 8 ∗ rest) post) : Reaches onExit pc (A ∗ B ∗ ptsToU64 addr .full v ∗ rest) post := by
  have hb : (ptsToU64 addr .full v ∗ (A ∗ B ∗ rest)) ⊢ |==> (ptsToUninit addr 8 ∗ (A ∗ B ∗ rest)) := by
    dsimp only [ptsToU64]; exact Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full _ _)) (bupd_frame_r _ _)
  exact Reaches.mono_pre (by sep_perm) (Reaches.bupd_left hb (Reaches.mono_pre (by sep_perm) hk))
@[expose] def PrepConstRegs (pl : LinkPlacement) (sp' : BitVec 64) (offset : Nat) (rb : MachineRegs) : Prop :=
  rb.sp = sp' ∧ rb.x20 = BitVec.ofNat 64 offset ∧ rb.x23 = pl.atomAddr storageAtom.id + 16#64 ∧
  rb.x24 = Arm64.Obj.pageOf (pl.resolveTarget (.atom storageAtom.id 0) 0) ∧
  rb.x26 = pl.atomAddr reduceBytesAtom.id ∧ rb.x29 = sp' + 240#64
@[expose] def PrepLoopSlots (sp' ptsPtr : BitVec 64) (q20 q30 : BitVec 128) : SepProp :=
  ptsToU128 (sp' + 32#64) .full q20 ∗ ptsToU128 (sp' + 48#64) .full q30 ∗
  ptsToU64 (sp' + 64#64) .full ptsPtr ∗ ptsToUninit (sp' + 144#64) 64
theorem prep_outer_simd_pre_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs}
    {sp' ptsPtr : BitVec 64} {dq : Dfrac} {pts : List Pt} {q20 q30 : BitVec 128} {i : Nat} {post : BitVec 64 → SepProp} (hcode : ctx ⊢ CodeAtomLoaded polyLagrangePrepAtom pl)
    (hi : i < pts.length) (hbnd_pts : 4 * pts.length ≤ 2 ^ 48) (hsp_align : sp'.toNat % 16 = 0) (hsimd : SimdCalleeSaved rb0 rb) (hc : PrepConstRegs pl sp' pts.length rb) (hx11 : rb.x11 = BitVec.ofNat 64 i)
    (hcont : ∀ rb1 : MachineRegs, SimdCalleeSaved rb0 rb1 → PrepConstRegs pl sp' pts.length rb1 → rb1.x19 = rb.x22 → rb1.x21 = rb.x21 → rb1.x22 = rb.x22 →
      rb1.x25 = BitVec.zeroExtend 64 pts[i].x.value → rb1.x27 = rb.x22 → rb1.x28 = rb.x21 → Reaches onExit (pl.atomAddr polyLagrangePrepAtom.id + 0x194#64) (ctx ∗ regsOwn rb1 ∗ PrepLoopSlots sp' ptsPtr q20 q30 ∗
          ptsToU64 (sp' + 72#64) .full (BitVec.ofNat 64 (i + 1)) ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ R) post) : Reaches onExit (pl.atomAddr polyLagrangePrepAtom.id + 0xd8#64)
      (ctx ∗ regsOwn rb ∗ PrepLoopSlots sp' ptsPtr q20 q30 ∗ ptsToUninit (sp' + 72#64) 8 ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ R) post := by
  rcases hc with ⟨hsp, hx20, hx23, hx24, hx26, hx29⟩; have hbnd64 : 4 * pts.length ≤ 2 ^ 64 := by omega
  unfold PrepLoopSlots; rw [ptsTo_ptListLeBytes_focus hi hbnd64, ptsToUninit_add (m := 32) (n := 32) (by decide), show (sp' + 144#64) + BitVec.ofNat 64 32 = sp' + 176#64 by rw [BitVec.add_assoc]; rfl]
  have hrb_eq : rb = { rb with sp := sp', x11 := BitVec.ofNat 64 i, x29 := sp' + 240#64 } := by cases rb; simp_all
  rw [hrb_eq]; clear hrb_eq; sym_steps to 0xec; rw [lsl2_ofNat_eq (by omega)]; sym_steps to 0x13c; refine step_xtn_8b (off := 0x13c) 3#5 2#5 hcode prep_xtn_ok_13c ?_; norm_regs
  refine forget_simd_0_4 fun _ _ _ _ _ => ?_; sym_steps to 0x164
  refine forget_simd_0_4 fun _ _ _ _ _ => ?_; sym_steps to 0x194
  rw [show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) by rw [← BitVec.ofNat_add]]; refine forget_simd_0_4 fun _ _ _ _ _ => reaches_reclaim_u128_4 (apply_with_regs fun rb_f hrb_f => ?_)
  have hc' := hcont rb_f (by rw [hrb_f]; exact hsimd) ⟨by rw [hrb_f], by rw [hrb_f]; exact hx20, by rw [hrb_f]; exact hx23, by rw [hrb_f]; exact hx24, by rw [hrb_f]; exact hx26, by rw [hrb_f]⟩
    (by rw [hrb_f]) (by rw [hrb_f]) (by rw [hrb_f]) (by rw [hrb_f]) (by rw [hrb_f]) (by rw [hrb_f])
  unfold PrepLoopSlots at hc'; refine Reaches.mono_pre ?_ hc'; rw [ptsTo_ptListLeBytes_focus hi hbnd64]; sep_perm
private theorem prep_strh_val_eq (cPrev ci d : GF16) :
    let p := polyMul d.value ci.value; let v1 := p ^^^ ((reduceByteEntry ((p >>> 24).truncate 8)).zeroExtend 32 <<< 8)
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (cPrev.value.zeroExtend 32 ^^^ v1) ^^^ BitVec.zeroExtend 64 (reduceByteEntry ((v1 >>> 16).truncate 8))))).truncate 16 =
      (GF16.sub cPrev (GF16.mul ci d)).value := by
  intro p v1; have hmul : polyReduce p = (GF16.mul ci d).value := polyReduce_polyMul_comm ci.value d.value; change _ = cPrev.value ^^^ (GF16.mul ci d).value; rw [← hmul]; dsimp only [polyReduce, v1]
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hk, show k < 32 by omega, show k < 64 by omega, decide_true, Bool.true_and]
  exact Bool.xor_assoc _ _ _
theorem prep_inner_step_from_1b8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs} {sp' bufPtr : BitVec 64}
    {coeffs : List GF16} {pix : GF16} {offset idx rem : Nat} {post : BitVec 64 → SepProp} (hcode : ctx ⊢ CodeAtomLoaded polyLagrangePrepAtom pl) (hroRed : ctx ⊢ RODataAtomLoaded reduceBytesAtom pl)
    (hsimd : SimdCalleeSaved rb0 rb) (hc : PrepConstRegs pl sp' offset rb) (h1 : 1 ≤ idx) (hsum : idx + rem = offset) (hlen : coeffs.length = offset + 1) (hoff_lt : offset < 2 ^ 62)
    (hx0 : rb.x0 = mul2UnreducedOut (coeffs[idx]'(by omega)).value pix.value 0#16) (hx19 : rb.x19 = bufPtr + BitVec.ofNat 64 (2 * idx))
    (hx27 : rb.x27 = bufPtr + BitVec.ofNat 64 (2 * (idx - 1))) (hx28 : rb.x28 = - BitVec.ofNat 64 (rem + 1)) (hdone : rem = 0 → ∀ rb1 : MachineRegs, SimdCalleeSaved rb0 rb1 →
      PrepConstRegs pl sp' offset rb1 → rb1.x21 = rb.x21 → rb1.x22 = rb.x22 → Reaches onExit (pl.atomAddr polyLagrangePrepAtom.id + 0x298#64) (ctx ∗ regsOwn rb1 ∗ ptsTo bufPtr .full (gf16ListLeBytes
          (coeffs.set (idx - 1) (GF16.sub (coeffs[idx - 1]'(by omega)) (GF16.mul (coeffs[idx]'(by omega)) pix)))) ∗ R) post) (hmore : ∀ rem' : Nat, rem = rem' + 1 → ∀ rb1 : MachineRegs, SimdCalleeSaved rb0 rb1 →
      PrepConstRegs pl sp' offset rb1 → rb1.x21 = rb.x21 → rb1.x22 = rb.x22 → rb1.x19 = bufPtr + BitVec.ofNat 64 (2 * idx) → rb1.x25 = rb.x25 →
      rb1.x27 = bufPtr + BitVec.ofNat 64 (2 * idx) → rb1.x28 = - BitVec.ofNat 64 (rem' + 1) → Reaches onExit (pl.atomAddr polyLagrangePrepAtom.id + 0x194#64) (ctx ∗ regsOwn rb1 ∗ ptsTo bufPtr .full (gf16ListLeBytes
          (coeffs.set (idx - 1) (GF16.sub (coeffs[idx - 1]'(by omega)) (GF16.mul (coeffs[idx]'(by omega)) pix)))) ∗ R) post) : Reaches onExit (pl.atomAddr polyLagrangePrepAtom.id + 0x1b8#64)
      (ctx ∗ regsOwn rb ∗ ptsTo bufPtr .full (gf16ListLeBytes (coeffs.take (idx - 1))) ∗ ptsToU16 (bufPtr + BitVec.ofNat 64 (2 * (idx - 1))) .full (coeffs[idx - 1]'(by omega)).value ∗
        ptsToU16 (bufPtr + BitVec.ofNat 64 (2 * idx)) .full (coeffs[idx]'(by omega)).value ∗ ptsTo (bufPtr + BitVec.ofNat 64 (2 * (idx + 1))) .full (gf16ListLeBytes (coeffs.drop (idx + 1))) ∗ R) post := by
  rcases hc with ⟨hsp, hx20, hx23, hx24, hx26, hx29⟩; have hidx : idx < coeffs.length := by omega
  let ci := coeffs[idx]'hidx; let cPrev := coeffs[idx - 1]'(by omega); let p := polyMul pix.value ci.value; let i1 := (p >>> 24).truncate 8; let r1 := reduceByteEntry i1; let v1 := p ^^^ (r1.zeroExtend 32 <<< 8)
  have hrb_eq : rb = { rb with
      x0 := mul2UnreducedOut ci.value pix.value 0#16, x19 := bufPtr + BitVec.ofNat 64 (2 * idx), x20 := BitVec.ofNat 64 offset, x26 := pl.atomAddr reduceBytesAtom.id,
      x27 := bufPtr + BitVec.ofNat 64 (2 * (idx - 1)), x28 := - BitVec.ofNat 64 (rem + 1) } := by cases rb; simp_all [ci]
  have hred_id : reduceBytesAtom.id = lanon_ee2a7c9dd87421076c4efda6f1cccc03_234AtomId := rfl
  have hoff_neg : BitVec.ofNat 64 offset + (- BitVec.ofNat 64 (rem + 1)) = BitVec.ofNat 64 (idx - 1) := by
    rw [show offset = (idx - 1) + (rem + 1) by omega, BitVec.ofNat_add, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]
  have hlsr32 : mul2UnreducedOut ci.value pix.value 0#16 >>> 32 = BitVec.zeroExtend 64 p := lsr32_unred_eq ci.value pix.value 0#16; rw [hrb_eq]; clear hrb_eq; rw [hred_id]; sym_steps to 0x260
  rw [hlsr32, hoff_neg]; sym_steps to 0x264; sym_branch hbr_cmn
  · exfalso
    have hne : BitVec.ofNat 64 (idx - 1) + 1#64 ≠ 0#64 := by
      rw [show BitVec.ofNat 64 (idx - 1) + 1#64 = BitVec.ofNat 64 idx by rw [← BitVec.ofNat_add]; congr 1; omega]; intro h0; have ht := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change idx = 0 at ht; omega
    simp_all
  · sym_steps to 0x26c
    have hlsr24 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 p >>> 24)) = BitVec.zeroExtend 64 i1 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk; simp only [i1, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
      by_cases hk8 : k < 8
      · simp [hk, hk8, show k < 32 by omega, show 24 + k < 64 by omega]
      · by_cases hk32 : k < 32
        · rw [BitVec.getLsbD_of_ge p (24 + k) (by omega)]; simp [hk, hk8, hk32, show 24 + k < 64 by omega]
        · simp [hk, hk8, hk32]
    rw [hlsr24]; refine Reaches.mono_pre (dup_roData_reduceBytes hroRed i1) ?_
    sym_steps to 0x278; refine Reaches.mono_pre drop_ro_u16_at ?_
    have hneg_add : (- BitVec.ofNat 64 (rem + 1)) + 1#64 = - BitVec.ofNat 64 rem := by
      rw [show BitVec.ofNat 64 (rem + 1) = BitVec.ofNat 64 rem + 1#64 by rw [← BitVec.ofNat_add], BitVec.neg_add, BitVec.sub_add_cancel]
    sym_steps to 0x27c; rw [zext64_trunc32_xor p (r1.zeroExtend 32 <<< 8), hneg_add]; sym_steps to 0x280; rw [ubfx16_x9_eq v1]; refine Reaches.mono_pre (dup_roData_reduceBytes hroRed ((v1 >>> 16).truncate 8)) ?_
    sym_steps to 0x288; refine Reaches.mono_pre drop_ro_u16_at ?_
    have hzx_prev : BitVec.zeroExtend 64 cPrev.value = BitVec.zeroExtend 64 (cPrev.value.zeroExtend 32) := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]
    rw [hzx_prev, zext64_trunc32_xor (cPrev.value.zeroExtend 32) v1]; sym_steps to 0x294; rw [prep_strh_val_eq cPrev ci pix]
    have hunf := ptsTo_gf16ListLeBytes_unfocus_set1 (base := bufPtr) (dq := .full) (coeffs := coeffs) (idx := idx) (GF16.sub cPrev (GF16.mul ci pix)) h1 hidx (by omega)
    cases rem with
    | zero =>
      sym_steps to 0x298; refine apply_with_regs fun rb_f hrb_f => ?_
      have hd := hdone rfl rb_f (by rw [hrb_f]; exact hsimd) ⟨by rw [hrb_f]; exact hsp, by rw [hrb_f], by rw [hrb_f]; exact hx23,
          by rw [hrb_f]; exact hx24, by rw [hrb_f, hred_id], by rw [hrb_f]; exact hx29⟩ (by rw [hrb_f]) (by rw [hrb_f])
      refine Reaches.mono_pre ?_ hd; rw [← hunf]; sep_perm
    | succ rem' =>
      sym_branch hbr_blo
      · refine apply_with_regs fun rb_f hrb_f => ?_
        have hm := hmore rem' rfl rb_f (by rw [hrb_f]; exact hsimd) ⟨by rw [hrb_f]; exact hsp, by rw [hrb_f], by rw [hrb_f]; exact hx23, by rw [hrb_f]; exact hx24, by rw [hrb_f, hred_id], by rw [hrb_f]; exact hx29⟩
          (by rw [hrb_f]) (by rw [hrb_f]) (by rw [hrb_f]) (by rw [hrb_f]) (by rw [hrb_f]) (by rw [hrb_f])
        refine Reaches.mono_pre ?_ hm; rw [← hunf]; sep_perm
      · exfalso
        have hto : (- BitVec.ofNat 64 (rem' + 2)).toNat = 2 ^ 64 - (rem' + 2) := by
          rw [BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hnc : ¬ ((- BitVec.ofNat 64 (rem' + 2)).toNat + (1#64 : BitVec 64).toNat ≥ 2 ^ 64) := by
          change ¬ (_ + 1 ≥ 2 ^ 64); rw [hto]; omega
        simp_all
private theorem multXdiffTrailingPure_succ (diff : GF16) (idx rem : Nat) (coeffs : List GF16)
    (hi : idx < coeffs.length) (hp : idx - 1 < coeffs.length) :
    multXdiffTrailingPure diff idx (rem + 1) coeffs =
      multXdiffTrailingPure diff (idx + 1) rem
        (coeffs.set (idx - 1) (GF16.sub (coeffs[idx - 1]'hp) (GF16.mul (coeffs[idx]'hi) diff))) := by
  conv_lhs => unfold multXdiffTrailingPure
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hp,
      Option.getD_some, Option.getD_some]

private theorem lagrangePrepLoopPure_succ (pts : List Pt) (offset i rem : Nat) (coeffs : List GF16)
    (hi : i < pts.length) :
    lagrangePrepLoopPure pts offset i (rem + 1) coeffs =
      lagrangePrepLoopPure pts offset (i + 1) rem
        (multXdiffTrailingPure (pts[i]'hi).x (offset - i) (i + 1) coeffs) := by
  conv_lhs => unfold lagrangePrepLoopPure
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem prep_inner_loop_ready {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded polyLagrangePrepAtom pl) (hcode_unred : ctx ⊢ CodeAtomLoaded gf16Mul2UnreducedAtom pl)
    (hpmull : ctx ⊢ AtomSep.cpuPmull)
    (hroRed : ctx ⊢ RODataAtomLoaded reduceBytesAtom pl) (hven_1b4 : pl.veneerAt polyLagrangePrepAtom.id 0x1b4 = none) (halign4 : (pl.atomAddr storageAtom.id + 16#64).toNat % 4 = 0)
    {rb0 : MachineRegs} {sp' bufPtr : BitVec 64} {pix : GF16} {offset stackRem : Nat} (hoff_lt : offset < 2 ^ 62) (hsp_align : sp'.toNat % 16 = 0) :
    ∀ (rem idx : Nat) (coeffs : List GF16) (rb : MachineRegs) {post : BitVec 64 → SepProp}, 1 ≤ idx → idx + rem = offset → coeffs.length = offset + 1 → SimdCalleeSaved rb0 rb → PrepConstRegs pl sp' offset rb →
      rb.x19 = bufPtr + BitVec.ofNat 64 (2 * (idx - 1)) → rb.x25 = BitVec.zeroExtend 64 pix.value → rb.x27 = bufPtr + BitVec.ofNat 64 (2 * (idx - 1)) → rb.x28 = - BitVec.ofNat 64 (rem + 1) →
      (∀ rb1 : MachineRegs, SimdCalleeSaved rb0 rb1 → PrepConstRegs pl sp' offset rb1 → rb1.x21 = rb.x21 → rb1.x22 = rb.x22 → Reaches onExit (pl.atomAddr polyLagrangePrepAtom.id + 0x298#64)
          (ctx ∗ regsOwn rb1 ∗ StackBelow sp' stackRem ∗ ptsTo bufPtr .full (gf16ListLeBytes (multXdiffTrailingPure pix idx (rem + 1) coeffs)) ∗ ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗
            ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗ R) post) → Reaches onExit (pl.atomAddr polyLagrangePrepAtom.id + 0x194#64)
        (ctx ∗ regsOwn rb ∗ StackBelow sp' stackRem ∗ ptsTo bufPtr .full (gf16ListLeBytes coeffs) ∗ ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗
          ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗ R) post := by
  intro rem; induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro idx coeffs rb post h1 hsum hlen hsimd hc hx19 hx25 hx27 hx28 hcont; rcases hc with ⟨hsp, hx20, hx23, hx24, hx26, hx29⟩; have hunred_ok := gf16_mul2_unreduced_atom_ok (onExit := onExit) hcode_unred hpmull
    have hrb_eq : rb = { rb with
        sp := sp', x19 := bufPtr + BitVec.ofNat 64 (2 * (idx - 1)), x20 := BitVec.ofNat 64 offset, x23 := pl.atomAddr storageAtom.id + 16#64, x24 := Arm64.Obj.pageOf (pl.resolveTarget (.atom storageAtom.id 0) 0),
        x25 := BitVec.zeroExtend 64 pix.value, x26 := pl.atomAddr reduceBytesAtom.id, x27 := bufPtr + BitVec.ofNat 64 (2 * (idx - 1)), x28 := - BitVec.ofNat 64 (rem + 1) } := by cases rb; simp_all
    have hidx2_eq : 2 * idx = 2 * (idx - 1) + 2 := by omega
    have hstor_id : storageAtom.id = rNvNtNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf17check_accelerated15use_accelerated7STORAGE_0AtomId := rfl
    rw [hrb_eq]; clear hrb_eq; rw [ptsTo_gf16ListLeBytes_focus_pair h1 (by omega) (by omega), hidx2_eq]
    conv => arg 3; dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE]
    rw [hstor_id] at halign4 ⊢; sym_steps to 0x198; rw [← hidx2_eq]; sym_steps to 0x1b4; sym_call hunred_ok; refine reaches_pure_4th fun ⟨hx0_u, _⟩ => ?_
    have hx0_zero : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)))).truncate 16 = 0#16 := rfl
    rw [trunc16_zext16, trunc16_mov_w, hx0_zero] at hx0_u; have hcs_u := ‹CalleeSavedPreserved _ _›; refine apply_with_regs fun rb_u hrb_u => ?_
    have hstep := prep_inner_step_from_1b8 (rb0 := rb0) (rb := rb_u) (sp' := sp') (bufPtr := bufPtr) (coeffs := coeffs) (pix := pix) (offset := offset) (idx := idx) (rem := rem)
      (R := StackBelow sp' stackRem ∗ ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗ ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗ R)
      hcode hroRed (SimdCalleeSaved.step_cs hsimd hcs_u (SimdCalleeSaved.refl _) (by rw [hrb_u]; exact SimdCalleeSaved.refl _))
      ⟨by rw [hrb_u], by rw [hrb_u], by rw [hrb_u, hstor_id], by rw [hrb_u, hstor_id], by rw [hrb_u], by rw [hrb_u]; exact hx29⟩
      h1 hsum hlen hoff_lt (by rw [hrb_u]; exact hx0_u) (by rw [hrb_u]) (by rw [hrb_u]) (by rw [hrb_u])
      (fun h0 rb1 hsimd1 hc1 hx21_1 hx22_1 => by
        subst h0; have hc' := hcont rb1 hsimd1 hc1 (hx21_1.trans (by rw [hrb_u])) (hx22_1.trans (by rw [hrb_u]))
        rw [multXdiffTrailingPure_succ pix idx 0 coeffs (by omega) (by omega)] at hc'
        rw [hstor_id] at hc'; dsimp only [multXdiffTrailingPure, VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE] at hc' ⊢
        exact Reaches.mono_pre (by sep_perm) hc')
      (fun r' hr' rb1 hsimd1 hc1 hx21_1 hx22_1 hx19_1 hx25_1 hx27_1 hx28_1 => by
        have hidx_sub : (idx + 1) - 1 = idx := by omega
        let coeffs' := coeffs.set (idx - 1) (GF16.sub (coeffs[idx - 1]'(by omega)) (GF16.mul (coeffs[idx]'(by omega)) pix))
        have hih := ih r' (by omega) (idx + 1) coeffs' rb1 (by omega) (by omega) (by dsimp [coeffs']; rw [List.length_set]; exact hlen) hsimd1 hc1
          (by rw [hidx_sub]; exact hx19_1) (hx25_1.trans (by rw [hrb_u])) (by rw [hidx_sub]; exact hx27_1) hx28_1 (fun rb2 hsimd2 hc2 hx21_2 hx22_2 => by
            have hc' := hcont rb2 hsimd2 hc2 (hx21_2.trans (hx21_1.trans (by rw [hrb_u]))) (hx22_2.trans (hx22_1.trans (by rw [hrb_u])))
            subst hr'; rw [multXdiffTrailingPure_succ pix idx (r' + 1) coeffs (by omega) (by omega)] at hc'
            exact hc')
        rw [hstor_id] at hih; dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE] at hih ⊢
        exact Reaches.mono_pre (by sep_perm) hih)
    rw [hstor_id] at hstep; dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE] at hstep ⊢; exact Reaches.mono_pre (by sep_perm) hstep
theorem prep_outer_tail_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs} {sp' bufPtr : BitVec 64}
    {i offset : Nat} {post : BitVec 64 → SepProp} (hcode : ctx ⊢ CodeAtomLoaded polyLagrangePrepAtom pl) (hoff_lt : offset < 2 ^ 62) (hsp_align : sp'.toNat % 16 = 0)
    (hsimd : SimdCalleeSaved rb0 rb) (hc : PrepConstRegs pl sp' offset rb) (hx21 : rb.x21 = - BitVec.ofNat 64 (i + 1)) (hx22 : rb.x22 = bufPtr + BitVec.ofNat 64 (2 * (offset - 1 - i))) (hi : i < offset)
    (hdone : i + 1 = offset → ∀ rb1 : MachineRegs, SimdCalleeSaved rb0 rb1 → rb1.sp = sp' → rb1.x29 = sp' + 240#64 →
      Reaches onExit (pl.atomAddr polyLagrangePrepAtom.id + 0x2bc#64) (ctx ∗ regsOwn rb1 ∗ ptsToUninit (sp' + 72#64) 8 ∗ R) post) (hmore : i + 1 < offset → ∀ rb1 : MachineRegs, SimdCalleeSaved rb0 rb1 →
      PrepConstRegs pl sp' offset rb1 → rb1.x11 = BitVec.ofNat 64 (i + 1) → rb1.x21 = - BitVec.ofNat 64 (i + 2) → rb1.x22 = bufPtr + BitVec.ofNat 64 (2 * (offset - 1 - (i + 1))) →
      Reaches onExit (pl.atomAddr polyLagrangePrepAtom.id + 0xd8#64) (ctx ∗ regsOwn rb1 ∗ ptsToUninit (sp' + 72#64) 8 ∗ R) post) : Reaches onExit (pl.atomAddr polyLagrangePrepAtom.id + 0x298#64)
      (ctx ∗ regsOwn rb ∗ ptsToU64 (sp' + 72#64) .full (BitVec.ofNat 64 (i + 1)) ∗ R) post := by
  rcases hc with ⟨hsp, hx20, hx23, hx24, hx26, hx29⟩
  have hrb_eq : rb = { rb with
      sp := sp', x20 := BitVec.ofNat 64 offset, x21 := - BitVec.ofNat 64 (i + 1), x22 := bufPtr + BitVec.ofNat 64 (2 * (offset - 1 - i)) } := by cases rb; simp_all
  rw [hrb_eq]; clear hrb_eq; sym_steps to 0x2a8
  by_cases heq : i + 1 = offset
  · rw [heq]; sym_steps to 0x2bc; refine reaches_reclaim_u64_3rd (apply_with_regs fun rb_f hrb_f => ?_)
    exact hdone heq rb_f (by rw [hrb_f]; exact hsimd) (by rw [hrb_f]) (by rw [hrb_f]; exact hx29)
  · have hlt : i + 1 < offset := by omega
    sym_branch hbr_bne
    · have hni : (- BitVec.ofNat 64 (i + 1)) - 1#64 = - BitVec.ofNat 64 (i + 2) := by
        rw [show BitVec.ofNat 64 (i + 2) = BitVec.ofNat 64 (i + 1) + 1#64 by rw [← BitVec.ofNat_add], BitVec.neg_add, BitVec.sub_eq_add_neg]
      have hx22' : (bufPtr + BitVec.ofNat 64 (2 * (offset - 1 - i))) - 2#64 = bufPtr + BitVec.ofNat 64 (2 * (offset - 1 - (i + 1))) := by
        rw [show 2 * (offset - 1 - i) = 2 * (offset - 1 - (i + 1)) + 2 by omega, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]
      rw [hni, hx22']; refine reaches_reclaim_u64_3rd (apply_with_regs fun rb_f hrb_f => ?_)
      exact hmore hlt rb_f (by rw [hrb_f]; exact hsimd) ⟨by rw [hrb_f], by rw [hrb_f], by rw [hrb_f]; exact hx23, by rw [hrb_f]; exact hx24, by rw [hrb_f]; exact hx26, by rw [hrb_f]; exact hx29⟩
        (by rw [hrb_f]) (by rw [hrb_f]) (by rw [hrb_f])
    · exfalso
      have hne_bv : BitVec.ofNat 64 (i + 1) ≠ BitVec.ofNat 64 offset := by
        intro hbv; have ht := congrArg BitVec.toNat hbv; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega
      simp_all
theorem prep_outer_loop_ready {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded polyLagrangePrepAtom pl) (hcode_unred : ctx ⊢ CodeAtomLoaded gf16Mul2UnreducedAtom pl)
    (hpmull : ctx ⊢ AtomSep.cpuPmull)
    (hroRed : ctx ⊢ RODataAtomLoaded reduceBytesAtom pl) (hven_1b4 : pl.veneerAt polyLagrangePrepAtom.id 0x1b4 = none) (halign4 : (pl.atomAddr storageAtom.id + 16#64).toNat % 4 = 0)
    {rb0 : MachineRegs} {sp' bufPtr ptsPtr : BitVec 64} {dq : Dfrac} {pts : List Pt} {q20 q30 : BitVec 128} {stackRem : Nat}
    (hbnd_pts : 4 * pts.length ≤ 2 ^ 48) (hoff_lt : pts.length < 2 ^ 62) (hsp_align : sp'.toNat % 16 = 0) : ∀ (rem i : Nat) (coeffs : List GF16) (rb : MachineRegs) {post : BitVec 64 → SepProp},
      i + (rem + 1) = pts.length → coeffs.length = pts.length + 1 → SimdCalleeSaved rb0 rb → PrepConstRegs pl sp' pts.length rb → rb.x11 = BitVec.ofNat 64 i → rb.x21 = - BitVec.ofNat 64 (i + 1) →
      rb.x22 = bufPtr + BitVec.ofNat 64 (2 * (pts.length - 1 - i)) → (∀ rb1 : MachineRegs, SimdCalleeSaved rb0 rb1 → rb1.sp = sp' → rb1.x29 = sp' + 240#64 →
        Reaches onExit (pl.atomAddr polyLagrangePrepAtom.id + 0x2bc#64) (ctx ∗ regsOwn rb1 ∗ StackBelow sp' stackRem ∗ PrepLoopSlots sp' ptsPtr q20 q30 ∗
            ptsToUninit (sp' + 72#64) 8 ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ ptsTo bufPtr .full (gf16ListLeBytes (lagrangePrepLoopPure pts pts.length i (rem + 1) coeffs)) ∗
            ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗ ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗ R) post) →
      Reaches onExit (pl.atomAddr polyLagrangePrepAtom.id + 0xd8#64) (ctx ∗ regsOwn rb ∗ StackBelow sp' stackRem ∗ PrepLoopSlots sp' ptsPtr q20 q30 ∗
          ptsToUninit (sp' + 72#64) 8 ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ ptsTo bufPtr .full (gf16ListLeBytes coeffs) ∗ ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗
          ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗ R) post := by
  intro rem; induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro i coeffs rb post hsum hlen hsimd hc hx11 hx21 hx22 hcont; have hi : i < pts.length := by omega
    have hidx_sub : (pts.length - i) - 1 = pts.length - 1 - i := by omega
    let pix : GF16 := (pts[i]'hi).x; let coeffs' := multXdiffTrailingPure pix (pts.length - i) (i + 1) coeffs
    refine Reaches.mono_pre (by sep_perm) (prep_outer_simd_pre_step (sp' := sp') (ptsPtr := ptsPtr) (dq := dq) (pts := pts) (q20 := q20) (q30 := q30) (i := i)
        (R := StackBelow sp' stackRem ∗ ptsTo bufPtr .full (gf16ListLeBytes coeffs) ∗ ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗
          ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗ R) hcode hi hbnd_pts hsp_align hsimd hc hx11
        fun rb1 hsimd1 hc1 hx19_1 hx21_1 hx22_1 hx25_1 hx27_1 hx28_1 => ?_)
    refine Reaches.mono_pre (by sep_perm) (prep_inner_loop_ready (rb0 := rb0) (sp' := sp') (bufPtr := bufPtr) (pix := pix) (offset := pts.length) (stackRem := stackRem)
        (R := PrepLoopSlots sp' ptsPtr q20 q30 ∗ ptsToU64 (sp' + 72#64) .full (BitVec.ofNat 64 (i + 1)) ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ R)
        hcode hcode_unred hpmull hroRed hven_1b4 halign4 hoff_lt hsp_align i (pts.length - i) coeffs rb1 (by omega) (by omega) hlen hsimd1 hc1 (by rw [hidx_sub]; exact hx19_1.trans hx22) hx25_1
        (by rw [hidx_sub]; exact hx27_1.trans hx22) (hx28_1.trans hx21) fun rb2 hsimd2 hc2 hx21_2 hx22_2 => ?_)
    have htail := prep_outer_tail_step (rb0 := rb0) (rb := rb2) (sp' := sp') (bufPtr := bufPtr) (i := i) (offset := pts.length)
      (R := StackBelow sp' stackRem ∗ PrepLoopSlots sp' ptsPtr q20 q30 ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ ptsTo bufPtr .full (gf16ListLeBytes coeffs') ∗ ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗
        ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗ R)
      hcode hoff_lt hsp_align hsimd2 hc2 (hx21_2.trans (hx21_1.trans hx21)) (hx22_2.trans (hx22_1.trans hx22)) hi
      (fun _ rb3 hsimd3 hsp3 hx29_3 => by
        have hr0 : rem = 0 := by omega
        subst hr0; have hc' := hcont rb3 hsimd3 hsp3 hx29_3
        rw [lagrangePrepLoopPure_succ pts pts.length i 0 coeffs hi] at hc'
        dsimp only [lagrangePrepLoopPure] at hc'
        exact Reaches.mono_pre (by sep_perm) hc')
      (fun _ rb3 hsimd3 hc3 hx11_3 hx21_3 hx22_3 => by
        have hr_eq : rem = (rem - 1) + 1 := by omega
        have hih := ih (rem - 1) (by omega) (i + 1) coeffs' rb3 (by omega) (by dsimp [coeffs']; rw [multXdiffTrailingPure_length]; exact hlen) hsimd3 hc3 hx11_3 hx21_3 hx22_3 fun rb4 hsimd4 hsp4 hx29_4 => by
            have hc' := hcont rb4 hsimd4 hsp4 hx29_4; rw [hr_eq, lagrangePrepLoopPure_succ pts pts.length i ((rem - 1) + 1) coeffs hi] at hc'
            exact hc'
        exact Reaches.mono_pre (by sep_perm) hih)
    exact Reaches.mono_pre (by sep_perm) htail

/-! ## 6. Entry/Epilogue & `Ready` Contracts for `Poly::lagrange_interpolate_prepare` -/
@[expose] def PrepMidState (ctx : SepProp) (rb : MachineRegs) (sp' ptsPtr bufPtr : BitVec 64) (dq : Dfrac) (pts : List Pt) (coeffs : List GF16)
    (q20 q30 : BitVec 128) (subCap : Nat) (stor frameR : SepProp) : SepProp :=
  ctx ∗ regsOwn rb ∗ StackBelow sp' subCap ∗ PrepLoopSlots sp' ptsPtr q20 q30 ∗
  ptsToUninit (sp' + 72#64) 8 ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ ptsTo bufPtr .full (gf16ListLeBytes coeffs) ∗
  ptsToUninit sp' 8 ∗ ptsToUninit (sp' + 208#64) 32 ∗ stor ∗ frameR
private theorem reaches_pure_5th {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {A B C D : SepProp} {P : Prop} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ rest) post) : Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (P' := ⌜P⌝ ∗ (A ∗ B ∗ C ∗ D ∗ rest)) (by sep_perm) (Reaches.pure_left hk)
set_option maxHeartbeats 400000 in
theorem prep_with_mid_alloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (A : AllocIface onExit pl ctx)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hpl : SpqrPolyInterpPlacement pl) (hctx : ctx ⊢ SpqrPolyInterpCodeCtx pl)
    (sretPtr ptsPtr : BitVec 64) (dq : Dfrac) (pts : List Pt) (physAvail slotsAvail subCap : Nat) (storPre storPost : SepProp) (haSN : A.allocStackNeed ≤ subCap) (hnil_stor : storPre ⊢ storPost)
    {rb0 : MachineRegs} (hsp0 : rb0.sp.toNat % 16 = 0) (hx0 : rb0.x0 = sretPtr) (hx1 : rb0.x1 = ptsPtr) (hx2 : rb0.x2 = BitVec.ofNat 64 pts.length) (hreqMaxA : 2 * (pts.length + 1) ≤ A.maxReq)
    (hphys : A.allocPhys (2 * (pts.length + 1)) ≤ physAvail) (hslots : A.allocSlots (2 * (pts.length + 1)) ≤ slotsAvail)
    (hmid : ∀ {post : BitVec 64 → SepProp} (pt0 : Pt) (ptsRest : List Pt) (bufPtr : BitVec 64) (q20 q30 : BitVec 128) (frameR : SepProp) (rb1 : MachineRegs),
      pts = pt0 :: ptsRest → 4 * (pt0 :: ptsRest).length ≤ 2 ^ 48 → (pt0 :: ptsRest).length < 2 ^ 62 → (rb0.sp - 336#64).toNat % 16 = 0 → SimdCalleeSaved rb0 rb1 →
      PrepConstRegs pl (rb0.sp - 336#64) (pt0 :: ptsRest).length rb1 → rb1.x11 = 0#64 → rb1.x21 = -1#64 → rb1.x22 = bufPtr + BitVec.ofNat 64 (2 * ((pt0 :: ptsRest).length - 1)) →
      (∀ rb2 : MachineRegs, SimdCalleeSaved rb0 rb2 → rb2.sp = rb0.sp - 336#64 → rb2.x29 = (rb0.sp - 336#64) + 240#64 → Reaches onExit (pl.atomAddr polyLagrangePrepAtom.id + 0x2bc#64)
          (PrepMidState ctx rb2 (rb0.sp - 336#64) ptsPtr bufPtr dq (pt0 :: ptsRest) (polyLagrangePrepVal (pt0 :: ptsRest)).coefficients q20 q30 subCap storPost frameR) post) →
      Reaches onExit (pl.atomAddr polyLagrangePrepAtom.id + 0xd8#64) (PrepMidState ctx rb1 (rb0.sp - 336#64) ptsPtr bufPtr dq (pt0 :: ptsRest)
          (List.replicate (pt0 :: ptsRest).length GF16.ZERO ++ [GF16.ONE]) q20 q30 subCap storPre frameR) post) : Reaches onExit (pl.atomAddr polyLagrangePrepAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (336 + subCap) ∗ ptsToUninit sretPtr 24 ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ A.Heap physAvail slotsAvail ∗ storPre) (fun pc => ⌜pc = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (336 + subCap) ∗ (PolyLagrangePrepRawPostGen A.Block sretPtr pts ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗
          A.Heap (physAvail - A.allocPhys (2 * (pts.length + 1))) (slotsAvail - A.allocSlots (2 * (pts.length + 1))) ∗ storPost)) := by
  have hreqMax : 2 * (pts.length + 1) ≤ MAX_MALLOC_REQ := Nat.le_trans hreqMaxA A.maxReq_le
  rcases unpack_interp_ctx hctx with ⟨hcode, _, hro120, hro130, hro140, hro150, hro160, hro170, _, _, hroRed, _⟩
  have hven34 := hpl.ven_prep 0x34 (by simp); have hven40 := hpl.ven_prep 0x40 (by simp); have hven64 := hpl.ven_prep 0x64 (by simp); let req := 2 * (pts.length + 1)
  have hreq_lt : req < 2 ^ 64 := Nat.lt_of_le_of_lt hreqMax max_malloc_req_lt_pow64; have hoff_lt : pts.length < 2 ^ 62 := by dsimp [req, MAX_MALLOC_REQ] at hreqMax; omega
  have hsp_align : (rb0.sp - 336#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub]; change ((2 ^ 64 - 336 + rb0.sp.toNat) % 2 ^ 64) % 16 = 0; omega
  refine reaches_uninit_va4 (by decide : 0 < 24) fun hsret_va => reaches_pts_va5 fun hpts_va => ?_
  have hsret24 : sretPtr.toNat + 24 ≤ 2 ^ 64 := by dsimp [Arm64.USER_VA_LIMIT] at hsret_va; omega
  rw [show regsOwn rb0 = regsOwn { rb0 with
      x0 := sretPtr, x1 := ptsPtr, x2 := BitVec.ofNat 64 pts.length } by congr 1; cases rb0; dsimp at hx0 hx1 hx2; subst hx0 hx1 hx2; rfl]
  sym_stack_alloc 336; sym_steps to 0x34; have hadd1 : BitVec.ofNat 64 pts.length + 1#64 = BitVec.ofNat 64 (pts.length + 1) := by rw [← BitVec.ofNat_add]
  rw [hadd1, lsl1_ofNat_eq hreq_lt]; sym_call hshim; have hcs_s := ‹CalleeSavedPreserved _ _›; sym_steps to 0x40
  have hreq_toNat : (BitVec.ofNat 64 (2 * (pts.length + 1))).toNat = req := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hreq_lt]
  have hpure_alloc : 1 ≤ (BitVec.ofNat 64 (2 * (pts.length + 1))).toNat ∧ (BitVec.ofNat 64 (2 * (pts.length + 1))).toNat ≤ A.maxReq ∧ (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)).toNat ≤ (BitVec.ofNat 64 (2 * (pts.length + 1))).toNat ∧
      A.allocPhys (BitVec.ofNat 64 (2 * (pts.length + 1))).toNat ≤ physAvail ∧
      A.allocSlots (BitVec.ofNat 64 (2 * (pts.length + 1))).toNat ≤ slotsAvail := by
    rw [hreq_toNat]; change _ ∧ _ ∧ 2 ≤ 16 ∧ 2 ≤ req ∧ _; exact ⟨by omega, hreqMaxA, by omega, by omega, hphys, hslots⟩
  sym_call (A.alloc_ok physAvail slotsAvail); have hcs_a := ‹CalleeSavedPreserved _ _›; rw [hreq_toNat]; sym_branch hbr_oom
  · simp at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
  · refine reaches_pure_4th fun ⟨hbuf_ne, hbuf_align16, _, hbuf_bnd⟩ => ?_
    sym_steps to 0x54; rw [hadd1]
    have hsimd_sa := SimdCalleeSaved.step_cs (SimdCalleeSaved.step_cs (SimdCalleeSaved.refl rb0) hcs_s (SimdCalleeSaved.refl _) (SimdCalleeSaved.refl _)) hcs_a (SimdCalleeSaved.refl _) (SimdCalleeSaved.refl _)
    cases hpts : pts with
    | nil =>
      subst hpts; rcases hsimd_sa with ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩; sym_steps to 0x2e8; sym_stack_free; rw [← ptsToU64_pair_eq]
      rw [show leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) = gf16ListLeBytes (polyLagrangePrepVal []).coefficients from rfl]
      sep_rw [hnil_stor]; sep_rw [pack_raw_post_gen A.Block (pts := []) ⟨hsret24, hbuf_ne, hbuf_align16, hbuf_bnd⟩]; sym_ret
    | cons pt0 ptsRest =>
      let n := ptsRest.length + 1; have hn_eq : n = ptsRest.length + 1 := rfl
      have hn_lt : n < 2 ^ 62 := by subst hpts; simpa [n] using hoff_lt
      have hbnd_pts : 4 * n ≤ 2 ^ 48 := by
        have hv := hpts_va (by simp [hpts]); dsimp [Arm64.USER_VA_LIMIT] at hv; simp only [hpts, List.length_cons] at hv; omega
      sym_branch hbr_empty
      · exfalso
        have hne0 : BitVec.ofNat 64 n ≠ 0#64 := by
          intro h0; have ht := congrArg BitVec.toNat h0; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change n = 0 at ht; omega
        simp_all [n]
      · sym_steps to 0x64
        have hsub2 : BitVec.ofNat 64 (2 * (n + 1)) - 2#64 = BitVec.ofNat 64 (2 * n) := by
          rw [show 2 * (n + 1) = 2 * n + 2 by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
        have hm_toNat : (BitVec.ofNat 64 (2 * n)).toNat = 2 * n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hun_split : ∀ p, ptsToUninit p req = (ptsToUninit p (2 * n) ∗ ptsToUninit (p + BitVec.ofNat 64 (2 * n)) 2) := fun p => by
          rw [show req = 2 * n + 2 by simp [req, hpts, n]; omega]; exact ptsToUninit_add (by omega)
        rw [hsub2, hun_split, ← hm_toNat]
        have hpure_memset := Nat.le_trans (Nat.add_le_add_left (show (BitVec.ofNat 64 (2 * n)).toNat ≤ req by rw [hm_toNat]; simp [req, hpts, n]) _) hbuf_bnd
        sym_call hmemset; have hcs_m := ‹CalleeSavedPreserved _ _›; refine reaches_pure_5th fun _ => ?_
        rw [hm_toNat, hm_toNat, show (BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)))).truncate 8 = 0#8 from rfl,
          ← gf16ListLeBytes_replicate_zero n]
        sym_steps to 0x70; rw [show (pt0 :: ptsRest).length = n from rfl, lsl1_ofNat_eq (by omega)]
        sym_steps to 0xd8
        have hx22_post : BitVec.ofNat 64 (2 * (ptsRest.length + 1) + 18446744073709551614) = BitVec.ofNat 64 (2 * ptsRest.length) := by
          rw [show 2 * (ptsRest.length + 1) + 18446744073709551614 = 2 * ptsRest.length + (2 + 18446744073709551614) by omega,
            BitVec.ofNat_add, show BitVec.ofNat 64 (2 + 18446744073709551614) = 0#64 by decide, BitVec.add_zero]
        simp only [resolveTarget_atom_16, show 336 + subCap - 336 = subCap by omega]
        have hun96 : ptsToUninit ((rb0.sp - 336#64 + 72#64) + 72#64) 96 =
            (ptsToUninit ((rb0.sp - 336#64) + 144#64) 64 ∗ ptsToUninit ((rb0.sp - 336#64) + 208#64) 32) := by
          rw [show ((rb0.sp - 336#64 + 72#64) + 72#64) = (rb0.sp - 336#64) + 144#64 by rw [BitVec.add_assoc]; rfl,
            show (96 : Nat) = 64 + 32 by decide, ptsToUninit_add (by decide),
            show ((rb0.sp - 336#64 + 144#64) + BitVec.ofNat 64 64) = (rb0.sp - 336#64) + 208#64 by rw [BitVec.add_assoc]; rfl]
        have hbuf_n := Nat.le_trans (Nat.add_le_add_left (show 2 * (n + 1) ≤ req by simp [req, hpts, n]) _) hbuf_bnd
        have hinit_buf : ∀ p : BitVec 64, p.toNat + 2 * (n + 1) ≤ 2 ^ 64 → (ptsTo p .full (gf16ListLeBytes (List.replicate n GF16.ZERO)) ∗
              ptsTo (p + BitVec.ofNat 64 (2 * n)) .full (leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))))) =
              ptsTo p .full (gf16ListLeBytes (List.replicate n GF16.ZERO ++ [GF16.ONE])) := fun p hp => by
          rw [gf16ListLeBytes_append, gf16ListLeBytes_cons, gf16ListLeBytes_nil, List.append_nil,
            ptsTo_append (by rw [gf16ListLeBytes_length, List.length_replicate]; simp; omega), gf16ListLeBytes_length, List.length_replicate, Nat.mul_comm n 2]; rfl
        have hsimd0 := SimdCalleeSaved.step_cs hsimd_sa hcs_m (SimdCalleeSaved.refl _) (SimdCalleeSaved.refl _); refine apply_with_regs fun rb1 hrb1 => ?_
        refine Reaches.mono_pre ?himp (hmid pt0 ptsRest _ (word128OfBytesLE cst16_off130Atom.bytes 0) (word128OfBytesLE cst16_off120Atom.bytes 0)
          ?frameR rb1 hpts hbnd_pts (by subst hpts; exact hoff_lt) hsp_align (by rw [hrb1]; exact hsimd0)
          ⟨by rw [hrb1], by rw [hrb1]; rfl, by rw [hrb1]; rfl, by rw [hrb1, resolveTarget_atom_0]; rfl, by rw [hrb1]; rfl, by rw [hrb1]⟩
          (by rw [hrb1]) (by rw [hrb1]; rfl) (by rw [hrb1]; dsimp; rw [hx22_post]) ?hafter)
        case himp =>
          dsimp only [PrepMidState, PrepLoopSlots, ptsToU128, ptsToU64, List.length_cons, n]
          rw [hun96, show ((rb0.sp - 336#64 + 16#64) + 16#64) = (rb0.sp - 336#64) + 32#64 by rw [BitVec.add_assoc]; rfl]
          dsimp only [n] at hinit_buf; rw [← hinit_buf _ hbuf_n]; sep_cancel; exact Entails.rfl
        case hafter =>
          intro rb2 hsimd2 hsp2 hx29_2; rcases hsimd2 with ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
          unfold PrepMidState PrepLoopSlots; have hrb2 : rb2 = { rb2 with sp := rb0.sp - 336#64, x29 := (rb0.sp - 336#64) + 240#64 } := by cases rb2; simp_all
          rw [hrb2]; clear hrb2; sym_steps to 0x2e8; sym_stack_free; rw [← ptsToU64_pair_eq]
          have hp := pack_raw_post_gen A.Block (pts := pt0 :: ptsRest) ⟨hsret24, hbuf_ne, hbuf_align16, hbuf_n⟩
          dsimp only [List.length_cons] at hp; subst hpts; dsimp only [req, List.length_cons]; sep_rw [hp]; sym_ret
theorem prep_with_mid {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {allocSN deallocSN reallocSN : Nat}
    (hpl : SpqrPolyInterpPlacement pl) (hctx : ctx ⊢ SpqrPolyInterpCodeCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (sretPtr ptsPtr : BitVec 64) (dq : Dfrac) (pts : List Pt) (physAvail slotsAvail subCap : Nat) (storPre storPost : SepProp) (haSN : allocSN ≤ subCap) (hnil_stor : storPre ⊢ storPost)
    {rb0 : MachineRegs} (hsp0 : rb0.sp.toNat % 16 = 0) (hx0 : rb0.x0 = sretPtr) (hx1 : rb0.x1 = ptsPtr) (hx2 : rb0.x2 = BitVec.ofNat 64 pts.length) (hreqMax : 2 * (pts.length + 1) ≤ MAX_MALLOC_REQ)
    (hphys : mallocPhysCost (2 * (pts.length + 1)) ≤ physAvail) (hslots : mallocSlotsCost (2 * (pts.length + 1)) ≤ slotsAvail)
    (hmid : ∀ {post : BitVec 64 → SepProp} (pt0 : Pt) (ptsRest : List Pt) (bufPtr : BitVec 64) (q20 q30 : BitVec 128) (frameR : SepProp) (rb1 : MachineRegs),
      pts = pt0 :: ptsRest → 4 * (pt0 :: ptsRest).length ≤ 2 ^ 48 → (pt0 :: ptsRest).length < 2 ^ 62 → (rb0.sp - 336#64).toNat % 16 = 0 → SimdCalleeSaved rb0 rb1 →
      PrepConstRegs pl (rb0.sp - 336#64) (pt0 :: ptsRest).length rb1 → rb1.x11 = 0#64 → rb1.x21 = -1#64 → rb1.x22 = bufPtr + BitVec.ofNat 64 (2 * ((pt0 :: ptsRest).length - 1)) →
      (∀ rb2 : MachineRegs, SimdCalleeSaved rb0 rb2 → rb2.sp = rb0.sp - 336#64 → rb2.x29 = (rb0.sp - 336#64) + 240#64 → Reaches onExit (pl.atomAddr polyLagrangePrepAtom.id + 0x2bc#64)
          (PrepMidState ctx rb2 (rb0.sp - 336#64) ptsPtr bufPtr dq (pt0 :: ptsRest) (polyLagrangePrepVal (pt0 :: ptsRest)).coefficients q20 q30 subCap storPost frameR) post) →
      Reaches onExit (pl.atomAddr polyLagrangePrepAtom.id + 0xd8#64) (PrepMidState ctx rb1 (rb0.sp - 336#64) ptsPtr bufPtr dq (pt0 :: ptsRest)
          (List.replicate (pt0 :: ptsRest).length GF16.ZERO ++ [GF16.ONE]) q20 q30 subCap storPre frameR) post) : Reaches onExit (pl.atomAddr polyLagrangePrepAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (336 + subCap) ∗ ptsToUninit sretPtr 24 ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ m.Heap physAvail slotsAvail ∗ storPre) (fun pc => ⌜pc = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (336 + subCap) ∗ (PolyLagrangePrepRawPost m sretPtr pts ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗
          m.Heap (physAvail - mallocPhysCost (2 * (pts.length + 1))) (slotsAvail - mallocSlotsCost (2 * (pts.length + 1))) ∗ storPost)) :=
  prep_with_mid_alloc hdeps.toAllocIface hdeps.shim_ok hdeps.memset_ok hpl hctx sretPtr ptsPtr dq pts
    physAvail slotsAvail subCap storPre storPost haSN hnil_stor hsp0 hx0 hx1 hx2 hreqMax hphys hslots hmid
theorem poly_lagrange_prep_raw_ready_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (A : AllocIface onExit pl ctx)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hpl : SpqrPolyInterpPlacement pl) (hctx : ctx ⊢ SpqrPolyInterpCodeCtx pl)
    (sretPtr ptsPtr : BitVec 64) (dq : Dfrac) (pts : List Pt) (physAvail slotsAvail : Nat) : AbiCallOk onExit (pl.atomAddr polyLagrangePrepAtom.id) ctx
      (polyLagrangePrepRawReadyUnifiedSpec pl A.Heap A.Block A.maxReq A.allocPhys A.allocSlots sretPtr ptsPtr dq pts physAvail slotsAvail A.allocStackNeed) := by
  rcases unpack_interp_ctx hctx with ⟨hcode, _, _, _, _, _, _, _, _, hcode_unred, hroRed, _⟩; have hven1b4 := hpl.ven_prep 0x1b4 (by simp)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [polyLagrangePrepRawReadyUnifiedSpec]; refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hreqMax, hphys, hslots⟩ => ?_
  refine prep_with_mid_alloc A hshim hmemset hpl hctx sretPtr ptsPtr dq pts physAvail slotsAvail A.allocStackNeed (SpqrCpuStorageHwReady pl) (SpqrCpuStorageHwReady pl) (Nat.le_refl _) Entails.rfl hsp0 hx0 hx1 hx2 hreqMax hphys hslots
    fun pt0 ptsRest bufPtr q20 q30 frameR rb1 _ hbnd_pts hoff_lt hsp_align hsimd hc hx11 hx21 hx22 hcont => ?_
  dsimp only [PrepMidState]; refine reaches_unpack_ready_ctx pl (ctx := ctx) (by sep_cancel; exact Entails.rfl) fun halign hbnd_st => ?_
  let ctx' : SepProp := ctx ∗ AtomSep.cpuPmull
  have hcode' : ctx' ⊢ CodeAtomLoaded polyLagrangePrepAtom pl := Entails.trans (AtomSep.sepConj_elim_left _ _) hcode
  have hcode_unred' : ctx' ⊢ CodeAtomLoaded gf16Mul2UnreducedAtom pl := Entails.trans (AtomSep.sepConj_elim_left _ _) hcode_unred
  have hroRed' : ctx' ⊢ RODataAtomLoaded reduceBytesAtom pl := Entails.trans (AtomSep.sepConj_elim_left _ _) hroRed
  have hpmull' : ctx' ⊢ AtomSep.cpuPmull := AtomSep.sepConj_elim_right _ _
  have hloop := prep_outer_loop_ready (ctx := ctx') (rb0 := rb0) (sp' := rb0.sp - 336#64) (bufPtr := bufPtr) (ptsPtr := ptsPtr) (dq := dq) (pts := pt0 :: ptsRest) (q20 := q20) (q30 := q30) (stackRem := A.allocStackNeed)
    (R := ptsToUninit (rb0.sp - 336#64) 8 ∗ ptsToUninit ((rb0.sp - 336#64) + 208#64) 32 ∗ ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗
      ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗ ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8) ∗ frameR)
    hcode' hcode_unred' hpmull' hroRed' hven1b4 (storage_add16_align4 halign hbnd_st) hbnd_pts hoff_lt hsp_align
    ptsRest.length 0 (List.replicate (pt0 :: ptsRest).length GF16.ZERO ++ [GF16.ONE]) rb1
    (by simp) (by simp) hsimd hc hx11 hx21 hx22
    (fun rb2 hsimd2 hsp2 hx29_2 => by
      dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE]
      sep_rw [Gf16Aux.ctx_dup_pmull hpmull']
      sep_rw [pack_storage_hw_ready pl halign hbnd_st]
      exact Reaches.mono_pre (Entails.trans (by sep_perm : _ ⊢ ctx' ∗ _) (Entails.trans (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_elim_left _ _)) (by dsimp only [PrepMidState]; sep_perm))) (hcont rb2 hsimd2 hsp2 hx29_2))
  exact Reaches.mono_pre (by dsimp only [ctx']; sep_perm) hloop
theorem poly_lagrange_prep_raw_ready_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {allocSN deallocSN reallocSN : Nat}
    (hpl : SpqrPolyInterpPlacement pl) (hctx : ctx ⊢ SpqrPolyInterpCodeCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (sretPtr ptsPtr : BitVec 64) (dq : Dfrac) (pts : List Pt) (physAvail slotsAvail : Nat) : AbiCallOk onExit (pl.atomAddr polyLagrangePrepAtom.id) ctx
      (polyLagrangePrepRawReadySpec pl m sretPtr ptsPtr dq pts physAvail slotsAvail allocSN) :=
  poly_lagrange_prep_raw_ready_unified_atom_ok hdeps.toAllocIface hdeps.shim_ok hdeps.memset_ok hpl hctx sretPtr ptsPtr dq pts physAvail slotsAvail
theorem prep_wrap_polyOwn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sretPtr ptsPtr : BitVec 64} {dq : Dfrac} {pts : List Pt}
    {physAvail slotsAvail stackN : Nat} {stor : SepProp} {rawSpec ownSpec : AbiSpec} (hraw : AbiCallOk onExit (pl.atomAddr polyLagrangePrepAtom.id) ctx rawSpec)
    (hsn : rawSpec.stackNeed = stackN) (hsn' : ownSpec.stackNeed = stackN) (hpre : ownSpec.pre = fun rb =>
      let req := 2 * (pts.length + 1); ⌜rb.x0 = sretPtr ∧ rb.x1 = ptsPtr ∧ rb.x2 = BitVec.ofNat 64 pts.length ∧ req ≤ MAX_MALLOC_REQ ∧ mallocPhysCost req ≤ physAvail ∧ mallocSlotsCost req ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 24 ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ m.Heap physAvail slotsAvail ∗ stor) (hpre_r : rawSpec.pre = ownSpec.pre) (hpost_r : rawSpec.post = fun _ _ =>
      PolyLagrangePrepRawPost m sretPtr pts ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ m.Heap (physAvail - mallocPhysCost (2 * (pts.length + 1))) (slotsAvail - mallocSlotsCost (2 * (pts.length + 1))) ∗ stor)
    (hpost_o : ownSpec.post = fun _ _ => PolyOwn m.Block sretPtr .full (polyLagrangePrepVal pts) ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗
      m.Heap (physAvail - mallocPhysCost (2 * (pts.length + 1))) (slotsAvail - mallocSlotsCost (2 * (pts.length + 1))) ∗ stor) : AbiCallOk onExit (pl.atomAddr polyLagrangePrepAtom.id) ctx ownSpec := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; rw [hsn', hpre, hpost_o]; dsimp only; refine reaches_pure_4th fun hpure => ?_
  apply exec_abi_call_norm (R := emp) stackN hraw hsp (by rw [hsn])
  · rw [hpre_r, hpre]; dsimp only; exact sepConj_mono_left _ (pure_sepConj_intro_left hpure Entails.rfl) |>.trans (by sep_perm)
  · intro rb' hcs
    exact finish_abi_call_post rb rb' hcs (by rw [hpost_r]; dsimp only; sep_rw [polyLagrangePrepRaw_to_polyOwn m (sretPtr := sretPtr) hpure.2.2.2.1]; sep_perm)
theorem poly_lagrange_prep_ready_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {allocSN deallocSN reallocSN : Nat}
    (hpl : SpqrPolyInterpPlacement pl) (hctx : ctx ⊢ SpqrPolyInterpCodeCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (sretPtr ptsPtr : BitVec 64) (dq : Dfrac) (pts : List Pt) (physAvail slotsAvail : Nat) : AbiCallOk onExit (pl.atomAddr polyLagrangePrepAtom.id) ctx
      (polyLagrangePrepReadySpec pl m sretPtr ptsPtr dq pts physAvail slotsAvail allocSN) :=
  prep_wrap_polyOwn (poly_lagrange_prep_raw_ready_atom_ok hpl hctx hdeps sretPtr ptsPtr dq pts physAvail slotsAvail) rfl rfl rfl rfl rfl rfl

end LibsignalBinary.Proofs.Spqr.PolyInterpPrep
