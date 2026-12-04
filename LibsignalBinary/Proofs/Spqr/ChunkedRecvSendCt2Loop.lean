/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Pure
import LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Flip
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `Ct1SentEkReceived::send_ct2` Issue-1275 Scan & Driver (`ChunkedRecvSendCt2Loop`)

Proves the machine-code scan loop (`+0x88..+0x18c`) and the combined `+0x5c..+0x250` driver
(`issue1275_phase_ok`, chaining `ChunkedRecvSendCt2Flip.flip_es_simd_loop_ok`) for
`Ct1SentEkReceived::send_ct2` (`ct1SentEkRecvSendCt2Atom`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Loop

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU16 ptsToU64 regsOwn StackBelow Reaches ptsTo_append
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem swapAdjacentPairs flipEndiannessOfEncapsulationStateBytes issue1275NeedsFlip
)
open LibsignalBinary.Proofs.Spqr.Defs (extMaxLogLevelFilterSym)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (SpqrRecvPlacement ct1SentEkRecvSendCt2Atom)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Pure (
  swapAdjacentPairs_length u16OfPairLE ptsTo_cons_cons_eq_u16 sle32_zext16_iff eq32_zext16_iff
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Flip (
  reaches_let_regs cs_of_eq flip_es_simd_loop_ok
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30

/-! ## 1. `CalleeSavedPreserved` Patching & 16-Bit Classification Helpers -/

private theorem cs_of_eq_21_22 {rb r t : MachineRegs} (hr : r = t)
    (h : CalleeSavedPreserved { rb with x21 := t.x21, x22 := t.x22 } t) :
    CalleeSavedPreserved { rb with x21 := r.x21, x22 := r.x22 } r :=
  ⟨(congrArg MachineRegs.x19 hr).trans h.x19_eq,
   (congrArg MachineRegs.x20 hr).trans h.x20_eq,
   rfl, rfl,
   (congrArg MachineRegs.x23 hr).trans h.x23_eq,
   (congrArg MachineRegs.x24 hr).trans h.x24_eq,
   (congrArg MachineRegs.x25 hr).trans h.x25_eq,
   (congrArg MachineRegs.x26 hr).trans h.x26_eq,
   (congrArg MachineRegs.x27 hr).trans h.x27_eq,
   (congrArg MachineRegs.x28 hr).trans h.x28_eq,
   (congrArg MachineRegs.x29 hr).trans h.x29_eq,
   (congrArg MachineRegs.sp hr).trans h.sp_eq,
   (congrArg (fun m => m.simd.v8.truncate 64) hr).trans h.d8_eq,
   (congrArg (fun m => m.simd.v9.truncate 64) hr).trans h.d9_eq,
   (congrArg (fun m => m.simd.v10.truncate 64) hr).trans h.d10_eq,
   (congrArg (fun m => m.simd.v11.truncate 64) hr).trans h.d11_eq,
   (congrArg (fun m => m.simd.v12.truncate 64) hr).trans h.d12_eq,
   (congrArg (fun m => m.simd.v13.truncate 64) hr).trans h.d13_eq,
   (congrArg (fun m => m.simd.v14.truncate 64) hr).trans h.d14_eq,
   (congrArg (fun m => m.simd.v15.truncate 64) hr).trans h.d15_eq⟩

private theorem cs_patch_21_22 {a b c : MachineRegs}
    (h1 : CalleeSavedPreserved a b)
    (h2 : CalleeSavedPreserved { b with x21 := c.x21, x22 := c.x22 } c) :
    CalleeSavedPreserved { a with x21 := c.x21, x22 := c.x22 } c := by
  rcases h1 with ⟨g19, g20, _, _, g23, g24, g25, g26, g27, g28, g29, gsp,
    d8, d9, d10, d11, d12, d13, d14, d15⟩
  rcases h2 with ⟨f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, fsp,
    e8, e9, e10, e11, e12, e13, e14, e15⟩
  exact ⟨f19.trans g19, f20.trans g20, f21, f22, f23.trans g23, f24.trans g24,
    f25.trans g25, f26.trans g26, f27.trans g27, f28.trans g28, f29.trans g29, fsp.trans gsp,
    e8.trans d8, e9.trans d9, e10.trans d10, e11.trans d11,
    e12.trans d12, e13.trans d13, e14.trans d14, e15.trans d15⟩

private theorem cs_patch_scan_false {a b c : MachineRegs} {v22 : BitVec 64}
    (hv22 : a.x19 = v22)
    (h1 : CalleeSavedPreserved a b)
    (h2 : CalleeSavedPreserved { b with x21 := 0#64, x22 := b.x19, x27 := 0xffffffffffffffff#64 } c) :
    CalleeSavedPreserved { a with x21 := 0#64, x22 := v22, x27 := 0xffffffffffffffff#64 } c := by
  rcases h1 with ⟨g19, g20, _, _, g23, g24, g25, g26, _, g28, g29, gsp,
    d8, d9, d10, d11, d12, d13, d14, d15⟩
  rcases h2 with ⟨f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, fsp,
    e8, e9, e10, e11, e12, e13, e14, e15⟩
  exact ⟨f19.trans g19, f20.trans g20, f21, (f22.trans g19).trans hv22,
    f23.trans g23, f24.trans g24, f25.trans g25, f26.trans g26, f27, f28.trans g28, f29.trans g29,
    fsp.trans gsp, e8.trans d8, e9.trans d9, e10.trans d10, e11.trans d11,
    e12.trans d12, e13.trans d13, e14.trans d14, e15.trans d15⟩

private theorem issue1275NeedsFlip_cons_cons (b0 b1 : BitVec 8) (rest : List (BitVec 8)) :
    issue1275NeedsFlip (b0 :: b1 :: rest) =
      let w := u16OfPairLE b0 b1
      if w == 0x0000#16 || w == 0xffff#16 then issue1275NeedsFlip rest
      else if w == 0x0001#16 || w == 0x0002#16 || w == 0xfffe#16 then false
      else if w == 0x0100#16 || w == 0x0200#16 || w == 0xfeff#16 then true
      else false := rfl

private theorem sub1_lt2_iff (w : BitVec 16) (hw_ne0 : w ≠ 0#16) :
    (w.zeroExtend 32 - 1#32 < 2#32) ↔ (w = 1#16 ∨ w = 2#16) := by
  constructor
  · intro h
    have hw_lt : w.toNat < 65536 := w.isLt
    have hw_pos : 1 ≤ w.toNat := by
      by_contra h0
      exact hw_ne0 (BitVec.eq_of_toNat_eq (show w.toNat = 0 by omega))
    have hz : (w.zeroExtend 32).toNat = w.toNat := by
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    have hsub : (w.zeroExtend 32 - 1#32).toNat = w.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hz]; change 1 ≤ w.toNat; omega), hz]
      rfl
    rw [BitVec.lt_def, hsub] at h
    change w.toNat - 1 < 2 at h
    rcases (by omega : w.toNat = 1 ∨ w.toNat = 2) with h1 | h2
    · exact Or.inl (BitVec.eq_of_toNat_eq h1)
    · exact Or.inr (BitVec.eq_of_toNat_eq h2)
  · intro hor
    rcases hor with rfl | rfl <;> decide

private theorem eq16_zero_of_zext64_zero {w : BitVec 16} (h : w.zeroExtend 64 = 0#64) :
    w = 0#16 := by
  apply BitVec.eq_of_toNat_eq
  have ht := congrArg BitVec.toNat h
  have hw := w.isLt
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)] at ht
  exact ht

private theorem needsFlip_false_of_low (b0 b1 : BitVec 8) (rest : List (BitVec 8))
    (hw_ne0 : u16OfPairLE b0 b1 ≠ 0#16)
    (hw_le511 : (u16OfPairLE b0 b1).toNat ≤ 511)
    (hw_not12 : ¬ (u16OfPairLE b0 b1 = 1#16 ∨ u16OfPairLE b0 b1 = 2#16))
    (hw_ne100 : u16OfPairLE b0 b1 ≠ 0x0100#16) :
    issue1275NeedsFlip (b0 :: b1 :: rest) = false := by
  rw [issue1275NeedsFlip_cons_cons]
  dsimp only
  set w := u16OfPairLE b0 b1
  have hne_ffff : w ≠ 0xffff#16 := fun h => by rw [h] at hw_le511; simp at hw_le511
  have hne_1 : w ≠ 1#16 := fun h => hw_not12 (Or.inl h)
  have hne_2 : w ≠ 2#16 := fun h => hw_not12 (Or.inr h)
  have hne_fffe : w ≠ 0xfffe#16 := fun h => by rw [h] at hw_le511; simp at hw_le511
  have hne_200 : w ≠ 0x0200#16 := fun h => by rw [h] at hw_le511; simp at hw_le511
  have hne_feff : w ≠ 0xfeff#16 := fun h => by rw [h] at hw_le511; simp at hw_le511
  rw [beq_false_of_ne hw_ne0, beq_false_of_ne hne_ffff,
      beq_false_of_ne hne_1, beq_false_of_ne hne_2, beq_false_of_ne hne_fffe,
      beq_false_of_ne hw_ne100, beq_false_of_ne hne_200, beq_false_of_ne hne_feff]
  rfl

private theorem needsFlip_false_of_high (b0 b1 : BitVec 8) (rest : List (BitVec 8))
    (hw_gt511 : 512 ≤ (u16OfPairLE b0 b1).toNat)
    (hw_le_fffe : (u16OfPairLE b0 b1).toNat ≤ 65534)
    (hw_ne200 : u16OfPairLE b0 b1 ≠ 0x0200#16)
    (hw_nefeff : u16OfPairLE b0 b1 ≠ 0xfeff#16)
    (hw_nefffe : u16OfPairLE b0 b1 ≠ 0xfffe#16) :
    issue1275NeedsFlip (b0 :: b1 :: rest) = false := by
  rw [issue1275NeedsFlip_cons_cons]
  dsimp only
  set w := u16OfPairLE b0 b1
  have hne_0 : w ≠ 0#16 := fun h => by rw [h] at hw_gt511; simp at hw_gt511
  have hne_ffff : w ≠ 0xffff#16 := fun h => by rw [h] at hw_le_fffe; simp at hw_le_fffe
  have hne_1 : w ≠ 1#16 := fun h => by rw [h] at hw_gt511; simp at hw_gt511
  have hne_2 : w ≠ 2#16 := fun h => by rw [h] at hw_gt511; simp at hw_gt511
  have hne_100 : w ≠ 0x0100#16 := fun h => by rw [h] at hw_gt511; simp at hw_gt511
  rw [beq_false_of_ne hne_0, beq_false_of_ne hne_ffff,
      beq_false_of_ne hne_1, beq_false_of_ne hne_2, beq_false_of_ne hw_nefffe,
      beq_false_of_ne hne_100, beq_false_of_ne hw_ne200, beq_false_of_ne hw_nefeff]
  rfl

/-! ## 2. Loop 1 (`+0x88..+0x18c`): Single Iteration & Full 512-Byte Scan -/

private theorem regs_scan_init_eq (rb : MachineRegs) (curPtr v9 : BitVec 64)
    (hx8 : rb.x8 = curPtr) (hx9 : rb.x9 = v9) (hx10 : rb.x10 = 2#64)
    (hx11 : rb.x11 = 0xfffe#64) (hx13 : rb.x13 = 0xffff#64)
    (hx27 : rb.x27 = 0xffffffffffffffff#64) :
    rb = { rb with
      x8 := curPtr, x9 := v9, x10 := 2#64,
      x11 := 0xfffe#64, x13 := 0xffff#64, x27 := 0xffffffffffffffff#64 } := by
  cases rb
  dsimp only at hx8 hx9 hx10 hx11 hx13 hx27
  subst hx8 hx9 hx10 hx11 hx13 hx27
  rfl

private theorem issue1275_scan_step_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded ct1SentEkRecvSendCt2Atom pl)
    (dqLog : Dfrac) (logVal : BitVec 64) (hlog_le : logVal.toNat ≤ 1)
    (k : Nat) (curPtr : BitVec 64) (b0 b1 : BitVec 8) (rest : List (BitVec 8))
    (rb : MachineRegs) (R : SepProp) {post : BitVec 64 → SepProp}
    (hk_lt : k < 256)
    (hrest_len : rest.length = 2 * k)
    (_hbnd : curPtr.toNat + 2 * (k + 1) ≤ 2 ^ 64)
    (hx8 : rb.x8 = curPtr)
    (hx9 : rb.x9 = BitVec.ofNat 64 (2 * (k + 1)))
    (hx10 : rb.x10 = 2#64)
    (hx11 : rb.x11 = 0xfffe#64)
    (hx13 : rb.x13 = 0xffff#64)
    (hx27 : rb.x27 = 0xffffffffffffffff#64)
    (htrue : issue1275NeedsFlip (b0 :: b1 :: rest) = true →
      ∀ rb' : MachineRegs,
        CalleeSavedPreserved { rb with x21 := rb'.x21, x22 := rb'.x22 } rb' →
        Reaches onExit (pl.atomAddr ct1SentEkRecvSendCt2Atom.id + 0x1f0#64)
          (ctx ∗ regsOwn rb' ∗ ptsTo curPtr .full (b0 :: b1 :: rest) ∗
            ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗ R) post)
    (hfalse : issue1275NeedsFlip (b0 :: b1 :: rest) = false →
      ∀ rb' : MachineRegs,
        CalleeSavedPreserved
          { rb with x21 := 0#64, x22 := rb.x19, x27 := 0xffffffffffffffff#64 } rb' →
        Reaches onExit (pl.atomAddr ct1SentEkRecvSendCt2Atom.id + 0x250#64)
          (ctx ∗ regsOwn rb' ∗ ptsTo curPtr .full (b0 :: b1 :: rest) ∗
            ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗ R) post)
    (hrec : issue1275NeedsFlip (b0 :: b1 :: rest) = issue1275NeedsFlip rest →
      ∀ rb_mid : MachineRegs,
        CalleeSavedPreserved rb rb_mid →
        rb_mid.x8 = curPtr + 2#64 →
        rb_mid.x9 = BitVec.ofNat 64 (2 * k) →
        rb_mid.x10 = 2#64 →
        rb_mid.x11 = 0xfffe#64 →
        rb_mid.x13 = 0xffff#64 →
        rb_mid.x27 = 0xffffffffffffffff#64 →
        Reaches onExit (pl.atomAddr ct1SentEkRecvSendCt2Atom.id + 0x84#64)
          (ctx ∗ regsOwn rb_mid ∗ ptsTo (curPtr + 2#64) .full rest ∗
            ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
            (ptsToU16 curPtr .full (u16OfPairLE b0 b1) ∗ R)) post) :
    Reaches onExit (pl.atomAddr ct1SentEkRecvSendCt2Atom.id + 0x88#64)
      (ctx ∗ regsOwn rb ∗ ptsTo curPtr .full (b0 :: b1 :: rest) ∗
        ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗ R) post := by
  have hw_lt : (u16OfPairLE b0 b1).toNat < 65536 := (u16OfPairLE b0 b1).isLt
  have hsplit := ptsTo_cons_cons_eq_u16 curPtr b0 b1 rest (by omega)
  rw [hsplit]
  have hrem_ge2 : ¬ (BitVec.ofNat 64 (2 * (k + 1)) < 2#64) := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change ¬ (2 * (k + 1) < 2); omega
  have hsub2 : BitVec.ofNat 64 (2 * (k + 1)) - 2#64 = BitVec.ofNat 64 (2 * k) := by
    apply BitVec.eq_of_toNat_eq
    have hc1 : (BitVec.ofNat 64 (2 * (k + 1))).toNat = 2 * (k + 1) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hc0 : (BitVec.ofNat 64 (2 * k)).toNat = 2 * k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hc1]; change 2 ≤ 2 * (k + 1); omega),
      hc1, hc0]
    change 2 * (k + 1) - 2 = 2 * k; omega
  rw [regs_scan_init_eq rb curPtr _ hx8 hx9 hx10 hx11 hx13 hx27]
  sym_steps
  simp only [decide_eq_true_eq, hrem_ge2, ↓reduceIte]
  sym_branch hbr_eq1
  · exfalso
    have ht := congrArg BitVec.toNat (by simpa using hbr_eq1 : BitVec.ofNat 64 (2 * (k + 1)) = 1#64)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; simp at ht
  · sym_steps
    sym_branch hle_1ff
    · have hw_le511 : (u16OfPairLE b0 b1).toNat ≤ 511 :=
        (sle32_zext16_iff (u16OfPairLE b0 b1) 0x1ff#16).mp (by simpa using hle_1ff)
      sym_branch hnz_w
      · have hw_ne0 : u16OfPairLE b0 b1 ≠ 0#16 := fun h0 => by rw [h0] at hnz_w; simp at hnz_w
        sym_steps
        sym_branch hlo2
        · have hw_12 : u16OfPairLE b0 b1 = 1#16 ∨ u16OfPairLE b0 b1 = 2#16 :=
            (sub1_lt2_iff (u16OfPairLE b0 b1) hw_ne0).mp (by simpa using hlo2)
          have hnf : issue1275NeedsFlip (b0 :: b1 :: rest) = false := by
            rw [issue1275NeedsFlip_cons_cons]; dsimp only
            rcases hw_12 with hw1 | hw2
            · rw [hw1]; rfl
            · rw [hw2]; rfl
          apply reaches_let_regs; intro rb_cur hrb_cur
          refine Reaches.mono_pre ?_
            (hfalse hnf rb_cur (cs_of_eq hrb_cur (by constructor <;> rfl)))
          rw [hsplit]; sep_perm
        · have hw_not12 : ¬ (u16OfPairLE b0 b1 = 1#16 ∨ u16OfPairLE b0 b1 = 2#16) :=
            mt (sub1_lt2_iff (u16OfPairLE b0 b1) hw_ne0).mpr (by simpa using hlo2)
          sym_steps
          sym_branch heq_100
          · have hw_100 : u16OfPairLE b0 b1 = 0x0100#16 :=
              (eq32_zext16_iff (u16OfPairLE b0 b1) 0x0100#16).mp (by simpa using heq_100)
            have hnf : issue1275NeedsFlip (b0 :: b1 :: rest) = true := by
              rw [issue1275NeedsFlip_cons_cons]; dsimp only; rw [hw_100]; rfl
            sym_steps
            sym_branch hlog_lo3
            · apply reaches_let_regs; intro rb_cur hrb_cur
              refine Reaches.mono_pre ?_
                (htrue hnf rb_cur
                  (cs_of_eq_21_22 hrb_cur (by constructor <;> first | rfl | exact hx27.symm)))
              rw [hsplit]; sep_perm
            · exfalso
              have hnlt : ¬ (logVal.toNat < 3) := by simpa [BitVec.lt_def] using hlog_lo3
              omega
          · have hw_ne100 : u16OfPairLE b0 b1 ≠ 0x0100#16 := fun h100 => by
              rw [h100] at heq_100; simp at heq_100
            have hnf := needsFlip_false_of_low b0 b1 rest hw_ne0 hw_le511 hw_not12 hw_ne100
            sym_steps
            sym_branch hlog_ls1
            · sym_block to 0x250
              apply reaches_let_regs; intro rb_cur hrb_cur
              refine Reaches.mono_pre ?_
                (hfalse hnf rb_cur
                  (cs_of_eq hrb_cur (by constructor <;> rfl)))
              rw [hsplit]; sep_perm
            · exfalso
              have hnle : ¬ (logVal.toNat ≤ 1) := by simpa [BitVec.le_def] using hlog_ls1
              omega
      · -- `w == 0`: advances to `+0x84`
        have hw0 : u16OfPairLE b0 b1 = 0#16 :=
          eq16_zero_of_zext64_zero (by simpa [bne_eq_false_iff_eq] using hnz_w)
        have hnf_step : issue1275NeedsFlip (b0 :: b1 :: rest) = issue1275NeedsFlip rest := by
          rw [issue1275NeedsFlip_cons_cons]; dsimp only; rw [hw0]; rfl
        sym_steps
        rw [hsub2]
        apply reaches_let_regs; intro rb_cur hrb_cur
        refine Reaches.mono_pre ?_
          (hrec hnf_step rb_cur
            (cs_of_eq hrb_cur (by constructor <;> first | rfl | exact hx27.symm))
            (congrArg MachineRegs.x8 hrb_cur)
            (congrArg MachineRegs.x9 hrb_cur)
            (congrArg MachineRegs.x10 hrb_cur)
            (congrArg MachineRegs.x11 hrb_cur)
            (congrArg MachineRegs.x13 hrb_cur)
            (congrArg MachineRegs.x27 hrb_cur))
        sep_perm
    · have hw_gt511 : 512 ≤ (u16OfPairLE b0 b1).toNat := by
        have hnsle := mt (sle32_zext16_iff (u16OfPairLE b0 b1) 0x1ff#16).mpr
          (by simpa using hle_1ff)
        change ¬ ((u16OfPairLE b0 b1).toNat ≤ 511) at hnsle; omega
      sym_steps
      sym_branch hle_fffe
      · have hw_le_fffe : (u16OfPairLE b0 b1).toNat ≤ 65534 :=
          (sle32_zext16_iff (u16OfPairLE b0 b1) 0xfffe#16).mp (by simpa using hle_fffe)
        sym_steps
        sym_branch heq_200
        · have hw_200 : u16OfPairLE b0 b1 = 0x0200#16 :=
            (eq32_zext16_iff (u16OfPairLE b0 b1) 0x0200#16).mp (by simpa using heq_200)
          have hnf : issue1275NeedsFlip (b0 :: b1 :: rest) = true := by
            rw [issue1275NeedsFlip_cons_cons]; dsimp only; rw [hw_200]; rfl
          sym_steps
          sym_branch hlog_lo3
          · apply reaches_let_regs; intro rb_cur hrb_cur
            refine Reaches.mono_pre ?_
              (htrue hnf rb_cur
                (cs_of_eq_21_22 hrb_cur (by constructor <;> first | rfl | exact hx27.symm)))
            rw [hsplit]; sep_perm
          · exfalso
            have hnlt : ¬ (logVal.toNat < 3) := by simpa [BitVec.lt_def] using hlog_lo3
            omega
        · have hw_ne200 : u16OfPairLE b0 b1 ≠ 0x0200#16 := fun h200 => by
            rw [h200] at heq_200; simp at heq_200
          sym_steps
          sym_branch heq_feff
          · have hw_feff : u16OfPairLE b0 b1 = 0xfeff#16 :=
              (eq32_zext16_iff (u16OfPairLE b0 b1) 0xfeff#16).mp (by simpa using heq_feff)
            have hnf : issue1275NeedsFlip (b0 :: b1 :: rest) = true := by
              rw [issue1275NeedsFlip_cons_cons]; dsimp only; rw [hw_feff]; rfl
            sym_steps
            sym_branch hlog_lo3
            · apply reaches_let_regs; intro rb_cur hrb_cur
              refine Reaches.mono_pre ?_
                (htrue hnf rb_cur
                  (cs_of_eq_21_22 hrb_cur (by constructor <;> first | rfl | exact hx27.symm)))
              rw [hsplit]; sep_perm
            · exfalso
              have hnlt : ¬ (logVal.toNat < 3) := by simpa [BitVec.lt_def] using hlog_lo3
              omega
          · have hw_nefeff : u16OfPairLE b0 b1 ≠ 0xfeff#16 := fun hf => by
              rw [hf] at heq_feff; simp at heq_feff
            sym_steps
            sym_branch heq_fffe
            · have hw_fffe : u16OfPairLE b0 b1 = 0xfffe#16 :=
                (eq32_zext16_iff (u16OfPairLE b0 b1) 0xfffe#16).mp (by simpa using heq_fffe)
              have hnf : issue1275NeedsFlip (b0 :: b1 :: rest) = false := by
                rw [issue1275NeedsFlip_cons_cons]; dsimp only; rw [hw_fffe]; rfl
              apply reaches_let_regs; intro rb_cur hrb_cur
              refine Reaches.mono_pre ?_
                (hfalse hnf rb_cur
                  (cs_of_eq hrb_cur (by constructor <;> rfl)))
              rw [hsplit]; sep_perm
            · have hw_nefffe : u16OfPairLE b0 b1 ≠ 0xfffe#16 := fun hf => by
                rw [hf] at heq_fffe; simp at heq_fffe
              have hnf := needsFlip_false_of_high b0 b1 rest hw_gt511 hw_le_fffe
                hw_ne200 hw_nefeff hw_nefffe
              sym_steps
              sym_branch hlog_ls1
              · sym_block to 0x250
                apply reaches_let_regs; intro rb_cur hrb_cur
                refine Reaches.mono_pre ?_
                  (hfalse hnf rb_cur
                    (cs_of_eq hrb_cur (by constructor <;> rfl)))
                rw [hsplit]; sep_perm
              · exfalso
                have hnle : ¬ (logVal.toNat ≤ 1) := by simpa [BitVec.le_def] using hlog_ls1
                omega
      · -- `w == 0xffff`: advances to `+0x84`
        have hw_ffff : u16OfPairLE b0 b1 = 0xffff#16 := by
          have hnsle := mt (sle32_zext16_iff (u16OfPairLE b0 b1) 0xfffe#16).mpr
            (by simpa using hle_fffe)
          change ¬ ((u16OfPairLE b0 b1).toNat ≤ 65534) at hnsle
          exact BitVec.eq_of_toNat_eq (show (u16OfPairLE b0 b1).toNat = 65535 by omega)
        have hnf_step : issue1275NeedsFlip (b0 :: b1 :: rest) = issue1275NeedsFlip rest := by
          rw [issue1275NeedsFlip_cons_cons]; dsimp only; rw [hw_ffff]; rfl
        rw [hw_ffff]
        sym_steps
        rw [hsub2]
        apply reaches_let_regs; intro rb_cur hrb_cur
        refine Reaches.mono_pre ?_
          (hrec hnf_step rb_cur
            (cs_of_eq hrb_cur (by constructor <;> first | rfl | exact hx27.symm))
            (congrArg MachineRegs.x8 hrb_cur)
            (congrArg MachineRegs.x9 hrb_cur)
            (congrArg MachineRegs.x10 hrb_cur)
            (congrArg MachineRegs.x11 hrb_cur)
            (congrArg MachineRegs.x13 hrb_cur)
            (congrArg MachineRegs.x27 hrb_cur))
        rw [← hw_ffff]; sep_perm

private theorem regs_x9_eq (rb : MachineRegs) (v9 : BitVec 64) (hx9 : rb.x9 = v9) :
    rb = { rb with x9 := v9 } := by
  cases rb; dsimp only at hx9; subst hx9; rfl

/-- Full 2-byte scan loop from `+0x88` over `2 * (k + 1)` bytes `slice` at `curPtr`. -/
theorem issue1275_scan_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded ct1SentEkRecvSendCt2Atom pl)
    (dqLog : Dfrac) (logVal : BitVec 64) (hlog_le : logVal.toNat ≤ 1) :
    ∀ (k : Nat) (curPtr : BitVec 64) (slice : List (BitVec 8)) (rb : MachineRegs) (R : SepProp)
      {post : BitVec 64 → SepProp},
      k < 256 →
      slice.length = 2 * (k + 1) →
      curPtr.toNat + 2 * (k + 1) ≤ 2 ^ 64 →
      rb.x8 = curPtr →
      rb.x9 = BitVec.ofNat 64 (2 * (k + 1)) →
      rb.x10 = 2#64 →
      rb.x11 = 0xfffe#64 →
      rb.x13 = 0xffff#64 →
      rb.x27 = 0xffffffffffffffff#64 →
      (issue1275NeedsFlip slice = true →
        ∀ rb' : MachineRegs,
          CalleeSavedPreserved { rb with x21 := rb'.x21, x22 := rb'.x22 } rb' →
          Reaches onExit (pl.atomAddr ct1SentEkRecvSendCt2Atom.id + 0x1f0#64)
            (ctx ∗ regsOwn rb' ∗ ptsTo curPtr .full slice ∗
              ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗ R) post) →
      (issue1275NeedsFlip slice = false →
        ∀ rb' : MachineRegs,
          CalleeSavedPreserved
            { rb with x21 := 0#64, x22 := rb.x19, x27 := 0xffffffffffffffff#64 } rb' →
          Reaches onExit (pl.atomAddr ct1SentEkRecvSendCt2Atom.id + 0x250#64)
            (ctx ∗ regsOwn rb' ∗ ptsTo curPtr .full slice ∗
              ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗ R) post) →
      Reaches onExit (pl.atomAddr ct1SentEkRecvSendCt2Atom.id + 0x88#64)
        (ctx ∗ regsOwn rb ∗ ptsTo curPtr .full slice ∗
          ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗ R) post := by
  intro k
  induction k with
  | zero =>
    intro curPtr slice rb R post hk_lt hlen hbnd hx8 hx9 hx10 hx11 hx13 hx27 htrue hfalse
    rcases slice with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩
    · simp at hlen
    · simp at hlen
    · refine issue1275_scan_step_ok hcode dqLog logVal hlog_le 0 curPtr b0 b1 [] rb R
        hk_lt rfl hbnd hx8 hx9 hx10 hx11 hx13 hx27 htrue hfalse ?_
      intro hnf_step rb_mid hcs_mid _ hx9_mid _ _ _ _
      have hnf_nil : issue1275NeedsFlip [b0, b1] = false := by rw [hnf_step]; rfl
      have hsplit := ptsTo_cons_cons_eq_u16 curPtr b0 b1 [] (by simp)
      rw [regs_x9_eq rb_mid 0#64 hx9_mid]
      sym_block to 0x250
      apply reaches_let_regs; intro rb_cur hrb_cur
      refine Reaches.mono_pre ?_
        (hfalse hnf_nil rb_cur
          (cs_patch_scan_false rfl hcs_mid (cs_of_eq hrb_cur (by constructor <;> rfl))))
      rw [hsplit]; sep_perm
    · simp at hlen
  | succ k ih =>
    intro curPtr slice rb R post hk_lt hlen hbnd hx8 hx9 hx10 hx11 hx13 hx27 htrue hfalse
    rcases slice with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
    · simp at hlen
    · simp at hlen; omega
    have hrest_len : rest.length = 2 * (k + 1) := by simp at hlen; omega
    have hsplit := ptsTo_cons_cons_eq_u16 curPtr b0 b1 rest (by omega)
    have hcur_next_bnd : (curPtr + 2#64).toNat + 2 * (k + 1) ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := 2) (n2 := 2 * (k + 1)) (by omega)
    have hrem_ne0 : BitVec.ofNat 64 (2 * (k + 1)) ≠ 0#64 := by
      intro heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; simp at ht
    refine issue1275_scan_step_ok hcode dqLog logVal hlog_le (k + 1) curPtr b0 b1 rest rb R
      hk_lt hrest_len hbnd hx8 hx9 hx10 hx11 hx13 hx27 htrue hfalse ?_
    intro hnf_step rb_mid hcs_mid hx8_mid hx9_mid hx10_mid hx11_mid hx13_mid hx27_mid
    have hmid_eq := regs_x9_eq rb_mid _ hx9_mid
    rw [hmid_eq]
    sym_branch hcbz_rem
    · exfalso; exact hrem_ne0 (by simpa using hcbz_rem)
    · rw [← hmid_eq]
      refine ih (curPtr + 2#64) rest rb_mid (ptsToU16 curPtr .full (u16OfPairLE b0 b1) ∗ R)
        (by omega) hrest_len hcur_next_bnd hx8_mid hx9_mid hx10_mid hx11_mid hx13_mid hx27_mid
        (fun htr rb' hcs_rec => ?_) (fun hfl rb' hcs_rec => ?_)
      · have hcs0 := cs_patch_21_22 hcs_mid hcs_rec
        refine Reaches.mono_pre ?_ (htrue (hnf_step.trans htr) rb' hcs0)
        rw [hsplit]; sep_perm
      · have hcs0 := cs_patch_scan_false rfl hcs_mid hcs_rec
        refine Reaches.mono_pre ?_ (hfalse (hnf_step.trans hfl) rb' hcs0)
        rw [hsplit]; sep_perm

/-! ## 3. Combined Issue-1275 Fix-Up Phase (`+0x5c..+0x250`) -/

private theorem cs_chain4_d {rb rb1 a1 b1 a2 b2 a3 b3 t rb_mc0 rb_flip : MachineRegs}
    {v1 v2 v3 esWorkPtr : BitVec 64}
    (hr : rb_mc0 = t)
    (h0 : CalleeSavedPreserved { rb with x21 := v1, x22 := v2, x27 := v3 } rb1)
    (h1 : CalleeSavedPreserved a1 b1)
    (h2 : CalleeSavedPreserved a2 b2)
    (h3 : CalleeSavedPreserved a3 b3)
    (hf : CalleeSavedPreserved { rb_mc0 with x21 := 1#64 } rb_flip)
    (hd01 : a1.simd = rb1.simd) (hd12 : a2.simd = b1.simd)
    (hd23 : a3.simd = b2.simd) (hd3t : t.simd = b3.simd)
    (hgpr : t.x19 = rb.x19 ∧ t.x20 = rb1.x20 ∧ t.x22 = esWorkPtr ∧
      t.x23 = rb1.x23 ∧ t.x24 = rb1.x24 ∧ t.x25 = rb1.x25 ∧ t.x26 = rb1.x26 ∧
      t.x27 = 2080#64 ∧ t.x28 = rb1.x28 ∧ t.x29 = rb1.x29 ∧ t.sp = rb1.sp) :
    CalleeSavedPreserved { rb with x21 := 1#64, x22 := esWorkPtr, x27 := 2080#64 } rb_flip := by
  rcases hgpr with ⟨g19, g20, g22, g23, g24, g25, g26, g27, g28, g29, gsp⟩
  have hs : rb_mc0.simd = b3.simd := (congrArg MachineRegs.simd hr).trans hd3t
  have c : ∀ (f : Carbon.SimdRegs → BitVec 128),
      (f rb_flip.simd).truncate 64 = (f rb_mc0.simd).truncate 64 →
      (f b3.simd).truncate 64 = (f a3.simd).truncate 64 →
      (f b2.simd).truncate 64 = (f a2.simd).truncate 64 →
      (f b1.simd).truncate 64 = (f a1.simd).truncate 64 →
      (f rb1.simd).truncate 64 = (f rb.simd).truncate 64 →
      (f rb_flip.simd).truncate 64 = (f rb.simd).truncate 64 := by
    intro f ef e3 e2 e1 e0
    rw [ef, hs, e3, hd23, e2, hd12, e1, hd01, e0]
  exact ⟨hf.x19_eq.trans ((congrArg MachineRegs.x19 hr).trans g19),
    hf.x20_eq.trans (((congrArg MachineRegs.x20 hr).trans g20).trans h0.x20_eq),
    hf.x21_eq,
    hf.x22_eq.trans ((congrArg MachineRegs.x22 hr).trans g22),
    hf.x23_eq.trans (((congrArg MachineRegs.x23 hr).trans g23).trans h0.x23_eq),
    hf.x24_eq.trans (((congrArg MachineRegs.x24 hr).trans g24).trans h0.x24_eq),
    hf.x25_eq.trans (((congrArg MachineRegs.x25 hr).trans g25).trans h0.x25_eq),
    hf.x26_eq.trans (((congrArg MachineRegs.x26 hr).trans g26).trans h0.x26_eq),
    hf.x27_eq.trans ((congrArg MachineRegs.x27 hr).trans g27),
    hf.x28_eq.trans (((congrArg MachineRegs.x28 hr).trans g28).trans h0.x28_eq),
    hf.x29_eq.trans (((congrArg MachineRegs.x29 hr).trans g29).trans h0.x29_eq),
    hf.sp_eq.trans (((congrArg MachineRegs.sp hr).trans gsp).trans h0.sp_eq),
    c (·.v8) hf.d8_eq h3.d8_eq h2.d8_eq h1.d8_eq h0.d8_eq,
    c (·.v9) hf.d9_eq h3.d9_eq h2.d9_eq h1.d9_eq h0.d9_eq,
    c (·.v10) hf.d10_eq h3.d10_eq h2.d10_eq h1.d10_eq h0.d10_eq,
    c (·.v11) hf.d11_eq h3.d11_eq h2.d11_eq h1.d11_eq h0.d11_eq,
    c (·.v12) hf.d12_eq h3.d12_eq h2.d12_eq h1.d12_eq h0.d12_eq,
    c (·.v13) hf.d13_eq h3.d13_eq h2.d13_eq h1.d13_eq h0.d13_eq,
    c (·.v14) hf.d14_eq h3.d14_eq h2.d14_eq h1.d14_eq h0.d14_eq,
    c (·.v15) hf.d15_eq h3.d15_eq h2.d15_eq h1.d15_eq h0.d15_eq⟩

/-- Executes `+0x5c..+0x250` on `es` (`es.length = 2080` at `esPtr = rb.x19`). -/
theorem issue1275_phase_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded ct1SentEkRecvSendCt2Atom pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (esPtr : BitVec 64) (es : List (BitVec 8))
    (dqLog : Dfrac) (logVal : BitVec 64) (hlog_le : logVal.toNat ≤ 1)
    (pa sa stackCap : Nat)
    (rb : MachineRegs) (R : SepProp) {post : BitVec 64 → SepProp}
    (hes_len : es.length = 2080)
    (hes_bnd : esPtr.toNat + 2080 ≤ 2 ^ 64)
    (hsp_align : rb.sp.toNat % 16 = 0)
    (hstack : deps.allocSN ≤ stackCap)
    (hphys : mallocPhysCost 2080 ≤ pa)
    (hslots : mallocSlotsCost 2080 ≤ sa)
    (hx19 : rb.x19 = esPtr)
    (htrue : issue1275NeedsFlip ((es.drop 1536).take 512) = true →
      ∀ (rb' : MachineRegs) (esWorkPtr : BitVec 64),
        esWorkPtr ≠ 0#64 →
        esWorkPtr.toNat + 2080 ≤ 2 ^ 64 →
        CalleeSavedPreserved
          { rb with x21 := 1#64, x22 := esWorkPtr, x27 := 2080#64 } rb' →
        Reaches onExit (pl.atomAddr ct1SentEkRecvSendCt2Atom.id + 0x250#64)
          (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp stackCap ∗
            ptsTo esWorkPtr .full (flipEndiannessOfEncapsulationStateBytes es) ∗
            m.Block esWorkPtr 2080 ∗
            ptsTo esPtr .full es ∗
            m.Heap (pa - mallocPhysCost 2080) (sa - mallocSlotsCost 2080) ∗
            ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗ R) post)
    (hfalse : issue1275NeedsFlip ((es.drop 1536).take 512) = false →
      ∀ rb' : MachineRegs,
        CalleeSavedPreserved
          { rb with x21 := 0#64, x22 := esPtr, x27 := 0xffffffffffffffff#64 } rb' →
        Reaches onExit (pl.atomAddr ct1SentEkRecvSendCt2Atom.id + 0x250#64)
          (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp stackCap ∗
            ptsTo esPtr .full es ∗ m.Heap pa sa ∗
            ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗ R) post) :
    Reaches onExit (pl.atomAddr ct1SentEkRecvSendCt2Atom.id + 0x5c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackCap ∗
        ptsTo esPtr .full es ∗ m.Heap pa sa ∗
        ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗ R) post := by
  have _hven1f0 := hpl.ven_send_ct2 0x1f0 (by decide)
  have _hven1fc := hpl.ven_send_ct2 0x1fc (by decide)
  have _hven214 := hpl.ven_send_ct2 0x214 (by decide)
  set pre1536 := es.take 1536; set mid512 := (es.drop 1536).take 512; set tail32 := es.drop 2048
  have hpre_len : pre1536.length = 1536 := by simp [pre1536, hes_len]
  have hmid_len : mid512.length = 512 := by simp [mid512, hes_len]
  have htail_len : tail32.length = 32 := by simp [tail32, hes_len]
  have hes_decomp : es = pre1536 ++ (mid512 ++ tail32) := by
    have h2 : mid512 ++ tail32 = es.drop 1536 := by
      dsimp only [mid512, tail32]
      rw [show es.drop 2048 = (es.drop 1536).drop 512 by rw [List.drop_drop], List.take_append_drop]
    rw [h2]; exact (List.take_append_drop 1536 es).symm
  have hpts_es :
      ptsTo esPtr .full es =
        (ptsTo esPtr .full pre1536 ∗
         ptsTo (esPtr + 0x600#64) .full mid512 ∗
         ptsTo (esPtr + 0x800#64) .full tail32) := by
    conv_lhs => rw [hes_decomp]
    rw [ptsTo_append (by simp only [List.length_append, hpre_len, hmid_len, htail_len]; decide),
        hpre_len,
        ptsTo_append (by simp only [hmid_len, htail_len]; decide),
        hmid_len, BitVec.add_assoc]
    rfl
  have hmid_bnd : (esPtr + 0x600#64).toNat + 512 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 1536) (n2 := 512) (by omega)
  sym_block to 0x88
  rw [hx19, hpts_es]
  apply reaches_let_regs; intro rb_init hrb_init
  have hx8_init : rb_init.x8 = esPtr + 0x600#64 :=
    (congrArg MachineRegs.x8 hrb_init).trans rfl
  have hx9_init : rb_init.x9 = BitVec.ofNat 64 (2 * (255 + 1)) :=
    (congrArg MachineRegs.x9 hrb_init).trans (by dsimp only; decide)
  have hx10_init : rb_init.x10 = 2#64 :=
    (congrArg MachineRegs.x10 hrb_init).trans (by dsimp only; decide)
  have hx11_init : rb_init.x11 = 0xfffe#64 :=
    (congrArg MachineRegs.x11 hrb_init).trans (by dsimp only; decide)
  have hx13_init : rb_init.x13 = 0xffff#64 :=
    (congrArg MachineRegs.x13 hrb_init).trans (by dsimp only; decide)
  have hx27_init : rb_init.x27 = 0xffffffffffffffff#64 :=
    (congrArg MachineRegs.x27 hrb_init).trans rfl
  refine Reaches.mono_pre ?_
    (issue1275_scan_loop_ok hcode dqLog logVal hlog_le 255 (esPtr + 0x600#64) mid512 rb_init
      (StackBelow rb.sp stackCap ∗ ptsTo esPtr .full pre1536 ∗
        ptsTo (esPtr + 0x800#64) .full tail32 ∗ m.Heap pa sa ∗ R)
      (by omega) hmid_len hmid_bnd
      hx8_init hx9_init hx10_init hx11_init hx13_init hx27_init
      (fun hnf_tr rb_scan hcs_scan => ?_) (fun hnf_fl rb_scan hcs_scan => ?_))
  · sep_perm
  · -- `needsFlip = true` (`+0x1f0`)
    have hcs_init : CalleeSavedPreserved { rb with x27 := 0xffffffffffffffff#64 } rb_init :=
      cs_of_eq hrb_init (by constructor <;> first | rfl | exact hx19.symm)
    have hcs_scan0 : CalleeSavedPreserved
        { rb with x21 := rb_scan.x21, x22 := rb_scan.x22, x27 := 0xffffffffffffffff#64 } rb_scan :=
      cs_patch_21_22 hcs_init hcs_scan
    have hsp_scan_eq : rb_scan.sp = rb.sp := hcs_scan0.sp_eq
    have hx19_scan : rb_scan.x19 = esPtr := hcs_scan0.x19_eq.trans hx19
    have hrejoin_es :
        (ctx ∗ regsOwn rb_scan ∗ ptsTo (esPtr + 0x600#64) .full mid512 ∗
          ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
          (StackBelow rb.sp stackCap ∗ ptsTo esPtr .full pre1536 ∗
            ptsTo (esPtr + 0x800#64) .full tail32 ∗ m.Heap pa sa ∗ R)) ⊢
        (ctx ∗ regsOwn rb_scan ∗ StackBelow rb_scan.sp stackCap ∗
          ptsTo esPtr .full es ∗ m.Heap pa sa ∗
          ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗ R) := by
      rw [hsp_scan_eq, hpts_es]; sep_perm
    refine Reaches.mono_pre hrejoin_es ?_
    have _hsp_scan : rb_scan.sp.toNat % 16 = 0 := by rw [hsp_scan_eq]; exact hsp_align
    sym_call deps.shim_ok
    have hcs_shim := ‹CalleeSavedPreserved _ _›
    sym_steps
    have hw2080 : BitVec.zeroExtend 64 (BitVec.truncate 32 2080#64) = 2080#64 := rfl
    have hw1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
    rw [hw2080, hw1]
    have halloc_max : (2080#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ := by
      unfold MAX_MALLOC_REQ; decide
    have hcall_alloc := deps.alloc_ok pa sa
    sym_call hcall_alloc
    have hcs_alloc := ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨hptr_ne, _, _, hptr_bnd0⟩
    refine (fun {P : Prop} {p : BitVec 64} (_ : p ≠ 0#64)
        (hk : ∀ q : BitVec 64, q = p → P) => hk p rfl) hptr_ne fun esWorkPtr hesW_def => ?_
    rw [← hesW_def] at hptr_ne hptr_bnd0 ⊢
    have hptr_bnd : esWorkPtr.toNat + 2080 ≤ 2 ^ 64 := by
      change esWorkPtr.toNat ≤ 18446744073709549536 at hptr_bnd0
      omega
    sym_branch hcbz_alloc
    · exfalso; simp at hcbz_alloc; exact hptr_ne hcbz_alloc
    · sym_steps
      rw [hw2080, hx19_scan]
      have hmc_len : es.length = (2080#64 : BitVec 64).toNat := hes_len
      have hcall_memcpy := deps.memcpy_ok .full es
      sym_call hcall_memcpy
      have hcs_mc := ‹CalleeSavedPreserved _ _›
      sym_open_inv as ⟨_⟩
      sym_block to 0x21c
      apply reaches_let_regs; intro rb_mc0 hrb_mc0
      have hx22_mc0 : rb_mc0.x22 = esWorkPtr :=
        congrArg MachineRegs.x22 hrb_mc0
      have hl2048 : (es.take 2048).length = 2048 := by simp [hes_len]
      have hl32 : (es.drop 2048).length = 32 := by simp [hes_len]
      have hwork_split :
          ptsTo esWorkPtr .full es =
            (ptsTo (esWorkPtr + BitVec.ofNat 64 0) .full (es.take 2048) ∗
             ptsTo (esWorkPtr + 2048#64) .full (es.drop 2048)) := by
        conv_lhs => rw [← List.take_append_drop 2048 es]
        rw [ptsTo_append (by rw [hl2048, hl32]; decide), hl2048, BitVec.add_zero]
      rw [hwork_split]
      have hwork_2048_bnd : esWorkPtr.toNat + 2048 ≤ 2 ^ 64 := by omega
      refine Reaches.mono_pre ?_
        (flip_es_simd_loop_ok hcode 31 0 esWorkPtr (es.take 2048) rb_mc0
          (ptsTo (esWorkPtr + 2048#64) .full (es.drop 2048) ∗
            StackBelow rb_scan.sp stackCap ∗ m.Block esWorkPtr 2080 ∗ ptsTo esPtr .full es ∗
            m.Heap (pa - mallocPhysCost 2080) (sa - mallocSlotsCost 2080) ∗
            ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗ R)
          (by decide) hl2048 hwork_2048_bnd
          hx22_mc0 (congrArg MachineRegs.x8 hrb_mc0) ?_)
      · sep_perm
      · intro rb_flip hcs_flip
        have hcs_total := cs_chain4_d hrb_mc0 hcs_scan0 hcs_shim hcs_alloc hcs_mc hcs_flip
          rfl rfl rfl rfl ⟨hx19.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hjoin_flip :
            (ptsTo (esWorkPtr + BitVec.ofNat 64 0) .full (swapAdjacentPairs (es.take 2048)) ∗
             ptsTo (esWorkPtr + 2048#64) .full (es.drop 2048)) =
            ptsTo esWorkPtr .full (flipEndiannessOfEncapsulationStateBytes es) := by
          unfold flipEndiannessOfEncapsulationStateBytes
          have hpr : es.length - 32 = 2048 := by omega
          rw [hpr, BitVec.add_zero]
          have hsl : (swapAdjacentPairs (es.take 2048)).length = 2048 := by
            rw [swapAdjacentPairs_length, hl2048]
          rw [ptsTo_append (by rw [hsl, hl32]; decide), hsl]
        refine Reaches.mono_pre ?_ (htrue hnf_tr rb_flip esWorkPtr hptr_ne hptr_bnd hcs_total)
        rw [hsp_scan_eq, ← hjoin_flip]; sep_perm
  · -- `needsFlip = false` (`+0x250`)
    have hcs_init0 : CalleeSavedPreserved { rb with x27 := 0xffffffffffffffff#64 } rb_init :=
      cs_of_eq hrb_init (by constructor <;> first | rfl | exact hx19.symm)
    have hcs0 : CalleeSavedPreserved
        { rb with x21 := 0#64, x22 := esPtr, x27 := 0xffffffffffffffff#64 } rb_scan :=
      cs_patch_scan_false (a := { rb with x27 := 0xffffffffffffffff#64 }) hx19 hcs_init0 hcs_scan
    refine Reaches.mono_pre ?_ (hfalse hnf_fl rb_scan hcs0)
    rw [hpts_es]; sep_perm

end LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Loop
