/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import GeneratedLean.CryptoAtoms
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base

/-!
# Kyber-1024 Raw `deserialize_12` Loops (`Ntt1024Deser12Raw`)

Proves the 4 `16`-iteration NEON raw `deserialize_12` loops (`sHat` unpacking without modular
reduction) in `kyber_decapsulate` (`+0x013c..+0x0184`, `+0x0238..+0x0280`, `+0x0338..+0x0380`,
`+0x043c..+0x0484`), connecting each `512`-byte output buffer to
`(byteDecodeRaw 12 bs).map (BitVec.ofNat 16 ·)`, `PolyBounded16 4095`, and
`PolyRepresents · (byteDecodeMod 12 bs)` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Raw

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac SepProp Entails Reaches SepPersistent regsOwn MachineRegs SimdRegs
  ptsTo ptsTo_append ptsToUninit)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.MLKEM (byteDecodeRaw byteDecodeMod bytesToPoly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane8 lane16 dup8x16 lane16_pack8x16 ext_lane16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdTbl16b simdUshl8h simdUshlElem16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
  uninitSlots ptsToUninit_eq_uninitSlots dup4x32
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base (
  reaches_keep_ctx_subslice reaches_drop_sub shiftPl_addr_zero shiftPl_addr_off
  polyPairPrefixBytes polyPairPrefixBytes_succ
  ptsTo_readSlice24_split deser12RawPairAt deser12RawPoly_spec
)

/-! ## 1. Reusable `384`-Byte Input Focus & `512`-Byte Output Slot Framing -/

theorem ptsTo_focus_slice24 (srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hbs : bs.length = 384) (c : Nat) (hc : c < 16) :
    ptsTo srcPtr dq bs =
      (ptsTo srcPtr dq (bs.take (24 * c)) ∗
       ptsTo (srcPtr + BitVec.ofNat 64 (24 * c)) dq (Carbon.Pure.readSlice bs (24 * c) 24) ∗
       ptsTo (srcPtr + BitVec.ofNat 64 (24 * (c + 1))) dq (bs.drop (24 * (c + 1)))) := by
  have hbs_eq : bs =
      (bs.take (24 * c) ++ Carbon.Pure.readSlice bs (24 * c) 24) ++ bs.drop (24 * (c + 1)) := by
    dsimp only [Carbon.Pure.readSlice]
    have h1 : (bs.take (24 * (c + 1))).take (24 * c) = bs.take (24 * c) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have h2 : (bs.take (24 * (c + 1))).drop (24 * c) = (bs.drop (24 * c)).take 24 := by
      rw [List.drop_take, show 24 * (c + 1) - 24 * c = 24 by omega]
    calc bs
        = bs.take (24 * (c + 1)) ++ bs.drop (24 * (c + 1)) := (List.take_append_drop _ bs).symm
      _ = ((bs.take (24 * (c + 1))).take (24 * c) ++ (bs.take (24 * (c + 1))).drop (24 * c)) ++
            bs.drop (24 * (c + 1)) := by rw [List.take_append_drop (24 * c)]
      _ = (bs.take (24 * c) ++ (bs.drop (24 * c)).take 24) ++ bs.drop (24 * (c + 1)) := by
            rw [h1, h2]
  have hl1 : (bs.take (24 * c)).length = 24 * c := by rw [List.length_take]; omega
  have hl2 : (Carbon.Pure.readSlice bs (24 * c) 24).length = 24 :=
    Carbon.Pure.readSlice_length (by omega)
  have hl3 : (bs.drop (24 * (c + 1))).length = 384 - 24 * (c + 1) := by
    rw [List.length_drop]; omega
  nth_rw 1 [hbs_eq]
  rw [ptsTo_append (by rw [List.length_append, hl1, hl2, hl3]; omega),
      ptsTo_append (by rw [hl1, hl2]; omega)]
  simp only [List.length_append, hl1, hl2, show 24 * c + 24 = 24 * (c + 1) by omega]
  sep_perm

theorem ptsTo_focus_slice24_4 (srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hbs : bs.length = 384) (c : Nat) (hc : c < 16) :
    ptsTo srcPtr dq bs =
      (ptsTo srcPtr dq (bs.take (24 * c)) ∗
       ptsTo (srcPtr + BitVec.ofNat 64 (24 * c)) dq (Carbon.Pure.readSlice bs (24 * c) 8) ∗
       ptsTo (srcPtr + BitVec.ofNat 64 (24 * c + 8)) dq (Carbon.Pure.readSlice bs (24 * c + 8) 4) ∗
       ptsTo (srcPtr + BitVec.ofNat 64 (24 * c + 12)) dq (Carbon.Pure.readSlice bs (24 * c + 12) 8) ∗
       ptsTo (srcPtr + BitVec.ofNat 64 (24 * c + 20)) dq (Carbon.Pure.readSlice bs (24 * c + 20) 4) ∗
       ptsTo (srcPtr + BitVec.ofNat 64 (24 * (c + 1))) dq (bs.drop (24 * (c + 1)))) := by
  have hfocus := ptsTo_focus_slice24 srcPtr dq bs hbs c hc
  have hsplit := ptsTo_readSlice24_split (srcPtr + BitVec.ofNat 64 (24 * c)) dq bs (24 * c) (by omega)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at hsplit
  rw [hfocus, hsplit]; sep_perm

theorem slice24_sublengths {bs : List (BitVec 8)} (hbs : bs.length = 384)
    (c : Nat) (hc : c < 16) :
    (Carbon.Pure.readSlice bs (24 * c) 8).length = 8 ∧
    (Carbon.Pure.readSlice bs (24 * c + 8) 4).length = 4 ∧
    (Carbon.Pure.readSlice bs (24 * c + 12) 8).length = 8 ∧
    (Carbon.Pure.readSlice bs (24 * c + 20) 4).length = 4 :=
  ⟨Carbon.Pure.readSlice_length (by omega),
   Carbon.Pure.readSlice_length (by omega),
   Carbon.Pure.readSlice_length (by omega),
   Carbon.Pure.readSlice_length (by omega)⟩

theorem uninitSlots_step32 (dstPtr : BitVec 64) (c : Nat) (hc : c < 16) :
    uninitSlots dstPtr (32 * c) 32 (16 - c) =
      (ptsToUninit (dstPtr + BitVec.ofNat 64 (32 * c)) 32 ∗
       uninitSlots dstPtr (32 * (c + 1)) 32 (16 - (c + 1))) := by
  rw [show 16 - c = (16 - (c + 1)) + 1 by omega]
  dsimp only [uninitSlots]
  rw [show 32 * c + 32 = 32 * (c + 1) by omega]

theorem ptsTo_polyPairPrefixBytes_snoc32 (base : BitVec 64)
    (pairs : Nat → BitVec 128 × BitVec 128) (c : Nat) (hc : c < 16) :
    (ptsTo base .full (polyPairPrefixBytes pairs c) ∗
     ptsTo (base + BitVec.ofNat 64 (32 * c)) .full
       (Arm64.leBytes128 (pairs c).1 ++ Arm64.leBytes128 (pairs c).2)) =
    ptsTo base .full (polyPairPrefixBytes pairs (c + 1)) := by
  have _ := hc
  rw [polyPairPrefixBytes_succ, List.append_assoc]
  have hl1 : (polyPairPrefixBytes pairs c).length = 32 * c :=
    Ntt1024Deser12Base.polyPairPrefixBytes_length pairs c
  have hl2 : (Arm64.leBytes128 (pairs c).1 ++ Arm64.leBytes128 (pairs c).2).length = 32 := by
    rw [List.length_append, Carbon.Pure.leBytes128_length, Carbon.Pure.leBytes128_length]
  rw [ptsTo_append (bs1 := polyPairPrefixBytes pairs c) (by rw [hl1, hl2]; omega), hl1]

theorem ptsToUninit512_init_pairs (dstPtr : BitVec 64) (pairs : Nat → BitVec 128 × BitVec 128) :
    ptsToUninit dstPtr 512 =
      (ptsTo dstPtr .full (polyPairPrefixBytes pairs 0) ∗ uninitSlots dstPtr 0 32 16) := by
  have h1 : ptsToUninit dstPtr 512 = uninitSlots dstPtr 0 32 16 := by
    simpa [BitVec.add_zero] using ptsToUninit_eq_uninitSlots dstPtr 0 32 16 (by decide)
  rw [h1, Ntt1024Deser12Base.polyPairPrefixBytes_zero, Carbon.ptsTo_nil, Carbon.emp_sepConj]

theorem cmp512_bne_lt15 {c : Nat} (hc : c < 15) :
    (BitVec.ofNat 64 (32 * c) + 32#64 != 512#64) = true := by
  have hall : ∀ j : Fin 15, (BitVec.ofNat 64 (32 * j.val) + 32#64 != 512#64) = true := by decide
  exact hall ⟨c, hc⟩

theorem cmp512_bne_eq15 :
    (BitVec.ofNat 64 (32 * 15) + 32#64 != 512#64) = false := by
  decide

theorem carbon_tbl1_eq (vn idx : BitVec 128) :
    Carbon.evalSimdTblVal true 0#2 false vn 0#128 0#128 0#128 idx 0#128 = simdTbl16b vn idx := by
  rw [Carbon.evalSimdTblVal_tbl1]
  apply Carbon.Pure.eq_of_lane8_eq; intro i hi
  rw [Carbon.Pure.lane8_tbl1 _ _ hi, Ntt1024Base.pure_lane8_eq _ ⟨i, hi⟩,
      Ntt1024Base.pure_lane8_eq _ ⟨i, hi⟩]
  simp only [simdTbl16b, Ntt1024Deser12Base.lane8_pack16x8]
  by_cases h16 : (lane8 idx ⟨i, hi⟩).toNat < 16
  · simp only [h16, ↓reduceIte, ↓reduceDIte]
    exact Ntt1024Base.pure_lane8_eq vn ⟨_, h16⟩
  · simp [h16]

theorem carbon_ushl8h_eq (vn vm : BitVec 128) :
    zipSimdLanes true 16 vn vm
      (fun a b =>
        if 0 ≤ (BitVec.truncate 8 b).toInt then
          if 16 ≤ (BitVec.truncate 8 b).toInt.toNat then 0#128
          else a <<< (BitVec.truncate 8 b).toInt.toNat &&& 65535#128
        else
          if 16 ≤ (-(BitVec.truncate 8 b).toInt).toNat then 0#128
          else a >>> (-(BitVec.truncate 8 b).toInt).toNat) =
      simdUshl8h vn vm := by
  apply ext_lane16; intro i
  rw [Ntt1024Base.lane16_zipSimdLanes]
  simp only [simdUshl8h, lane16_pack8x16, simdUshlElem16]
  have htr : ((lane16 vm i).zeroExtend 128).truncate 8 = (lane16 vm i).truncate 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hk, show k < 16 by omega]
  rw [htr]
  set x := lane16 vn i
  set s := ((lane16 vm i).truncate 8).toInt
  by_cases hs : 0 ≤ s
  · simp only [hs, ↓reduceIte]
    by_cases ha : 16 ≤ s.toNat
    · simp only [ha, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]; omega
    · simp only [ha, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, Ntt1024Base.mask16_getLsbD,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
      by_cases hks : k < s.toNat
      · simp [hk, hks]
      · simp [BitVec.zeroExtend, hk, hks, show k < 128 by omega,
          show k - s.toNat < 16 by omega, show k - s.toNat < 128 by omega]
  · simp only [hs, ↓reduceIte]
    by_cases ha : 16 ≤ (-s).toNat
    · simp only [ha, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [hk, BitVec.getLsbD_of_ge x ((-s).toNat + k) (by omega)]
    · simp only [ha, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
      simp [BitVec.zeroExtend, hk, show (-s).toNat + k < 128 by omega]

theorem mask_0x0fff_128_eq :
    (0x0fff0fff0fff0fff0fff0fff0fff0fff#128 : BitVec 128) = dup8x16 0x0fff#16 := by decide

/-! ## 2. Sub-Atoms (`2000..2002`) for `dec` Raw `deserialize_12` Loops -/

@[expose] def decRawLoop0Atom : Carbon.ObjLink.CodeAtom :=
  subAtom 2000 (kyber_slice_bytes% kyberDecapsNeonAtom 0x013c 0x48)
theorem decRawLoop0Atom_len : decRawLoop0Atom.bytes.length = 0x48 := by decide +kernel
theorem decRawLoop0Atom_norel : decRawLoop0Atom.relocs = [] := rfl
theorem decRawLoop0Atom_align : Nat.max decRawLoop0Atom.align 4 % 4 = 0 := rfl

@[expose] def decRawLoop1Atom : Carbon.ObjLink.CodeAtom :=
  subAtom 2001 (kyber_slice_bytes% kyberDecapsNeonAtom 0x0238 0x48)
theorem decRawLoop1Atom_len : decRawLoop1Atom.bytes.length = 0x48 := by decide +kernel
theorem decRawLoop1Atom_norel : decRawLoop1Atom.relocs = [] := rfl
theorem decRawLoop1Atom_align : Nat.max decRawLoop1Atom.align 4 % 4 = 0 := rfl

@[expose] def decRawLoop23Atom : Carbon.ObjLink.CodeAtom :=
  subAtom 2002 (kyber_slice_bytes% kyberDecapsNeonAtom 0x0338 0x48)
theorem decRawLoop23Atom_len : decRawLoop23Atom.bytes.length = 0x48 := by decide +kernel
theorem decRawLoop23Atom_norel : decRawLoop23Atom.relocs = [] := rfl
theorem decRawLoop23Atom_align : Nat.max decRawLoop23Atom.align 4 % 4 = 0 := rfl

private theorem decRawLoop3_bytes_eq :
    decRawLoop23Atom.bytes = (kyberDecapsNeonAtom.bytes.drop 0x043c).take 0x48 := by
  decide +kernel

open Lean Meta Elab Tactic in
elab "let_goal_rb" id:ident : tactic => withMainContext do
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let some (_, rbExpr) := Carbon.InvFrameImpl.replaceFirstRegsOwnInSep? (ty.getArg! 2) (ty.getArg! 2)
    | throwError "let_goal_rb: no regsOwn in goal"
  let (_, gIntro) ← (← g.define id.getId (mkConst ``MachineRegs) rbExpr).intro1P
  replaceMainGoal [gIntro]

/-! ## 3. Loop 0 (`+0x013c..+0x0184`, `src=x10, dst=x9, tmp=x11/x12`) -/

private theorem decRawLoop0_step {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {R : SepProp} {rb0 rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (c : Nat) (hc : c < 16) (hbs : bs.length = 384)
    (hv0 : rb0.simd.v0 = dup4x32 0xfffc0000#32)
    (hv3 : rb0.simd.v3 = 0x0b0a0a09080707060504040302010100#128)
    (hrb : ∃ t0 t1 nz v1 v2,
      rb = { rb0 with
        x8 := BitVec.ofNat 64 (32 * c), x9 := dstPtr,
        x10 := srcPtr + BitVec.ofNat 64 (24 * c),
        x11 := t0, x12 := t1, pstate := nz,
        simd := { rb0.simd with v1 := v1, v2 := v2 } })
    (htaken : c < 15 → ∀ rb' : MachineRegs,
      (∃ t0 t1 nz v1 v2,
        rb' = { rb0 with
          x8 := BitVec.ofNat 64 (32 * (c + 1)), x9 := dstPtr,
          x10 := srcPtr + BitVec.ofNat 64 (24 * (c + 1)),
          x11 := t0, x12 := t1, pstate := nz,
          simd := { rb0.simd with v1 := v1, v2 := v2 } }) →
      Reaches onExit (plSub.atomAddr decRawLoop0Atom.id + 0#64)
        (CodeAtomLoaded decRawLoop0Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) (c + 1)) ∗
          uninitSlots dstPtr (32 * (c + 1)) 32 (16 - (c + 1)) ∗ R) post)
    (hdone : c = 15 → ∀ rb' : MachineRegs,
      (∃ t0 t1 nz v1 v2,
        rb' = { rb0 with
          x8 := 0x200#64, x9 := dstPtr, x10 := srcPtr + 384#64,
          x11 := t0, x12 := t1, pstate := nz,
          simd := { rb0.simd with v1 := v1, v2 := v2 } }) →
      Reaches onExit (plSub.atomAddr decRawLoop0Atom.id + 0x48#64)
        (CodeAtomLoaded decRawLoop0Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) 16) ∗ R) post) :
    Reaches onExit (plSub.atomAddr decRawLoop0Atom.id + 0#64)
      (CodeAtomLoaded decRawLoop0Atom plSub ∗ regsOwn rb ∗ ptsTo srcPtr dq bs ∗
        ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) c) ∗
        uninitSlots dstPtr (32 * c) 32 (16 - c) ∗ R) post := by
  rcases hrb with ⟨t0, t1, nz, v1, v2, rfl⟩
  rcases slice24_sublengths hbs c hc with ⟨hl0, hl1, hl2, hl3⟩
  have hfocus4 := ptsTo_focus_slice24_4 srcPtr dq bs hbs c hc
  have huninit := uninitSlots_step32 dstPtr c hc
  conv in regsOwn _ => dsimp only; rw [hv0, hv3]
  conv in ptsTo srcPtr dq bs => rw [hfocus4]
  conv in uninitSlots _ _ _ _ => rw [huninit]
  sym_kyber_seg
    decRawLoop0Atom decRawLoop0Atom_len decRawLoop0Atom_norel decRawLoop0Atom_align to 0x44
  have hmerge_in := hfocus4.symm
  have hmerge_out := ptsTo_polyPairPrefixBytes_snoc32 dstPtr (deser12RawPairAt bs) c hc
  dsimp only [deser12RawPairAt, Ntt1024Deser12Base.deser12RawVec] at hmerge_out
  sym_branch hbr
  · have hc15 : c < 15 := by
      by_contra hge; have h15 : c = 15 := by omega
      subst h15; exact Bool.false_ne_true (cmp512_bne_eq15.symm.trans hbr)
    conv in ptsTo (dstPtr + _) .full _ =>
      simp (config := { zetaDelta := true }) only [carbon_tbl1_eq, carbon_ushl8h_eq, mask_0x0fff_128_eq]
    sep_rw [hmerge_in]; sep_rw [hmerge_out]
    let_goal_rb rbNext
    have hnext := htaken hc15 rbNext ⟨rbNext.x11, rbNext.x12, rbNext.pstate,
      rbNext.simd.v1, rbNext.simd.v2, by
      dsimp +zetaDelta only [rbNext]
      rw [hv0, hv3, ← BitVec.ofNat_add (32 * c) 32,
          show 32 * c + 32 = 32 * (c + 1) by omega,
          show 24 * c + 24 = 24 * (c + 1) by omega]⟩
    refine Carbon.Reaches.mono_pre ?_ hnext; sep_perm
  · have hc15 : c = 15 := by
      by_contra hne; exact Bool.false_ne_true (hbr.symm.trans (cmp512_bne_lt15 (by omega)))
    conv in ptsTo (dstPtr + _) .full _ =>
      simp (config := { zetaDelta := true }) only [carbon_tbl1_eq, carbon_ushl8h_eq, mask_0x0fff_128_eq]
    sep_rw [hmerge_in]; sep_rw [hmerge_out]; subst hc15
    sep_rw [show uninitSlots dstPtr (32 * (15 + 1)) 32 (16 - (15 + 1)) = Carbon.emp from rfl]
    let_goal_rb rbNext
    have hnext := hdone rfl rbNext ⟨rbNext.x11, rbNext.x12, rbNext.pstate,
      rbNext.simd.v1, rbNext.simd.v2, by dsimp +zetaDelta only [rbNext]; rw [hv0, hv3]; rfl⟩
    refine Carbon.Reaches.mono_pre ?_ hnext; sep_perm

private theorem decRawLoop0_from (m : Nat) :
    ∀ {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement} {R : SepProp}
      {rb0 rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac}
      {bs : List (BitVec 8)} {post : BitVec 64 → SepProp},
      m < 16 → bs.length = 384 →
      rb0.simd.v0 = dup4x32 0xfffc0000#32 →
      rb0.simd.v3 = 0x0b0a0a09080707060504040302010100#128 →
      (∃ t0 t1 nz v1 v2,
        rb = { rb0 with
          x8 := BitVec.ofNat 64 (32 * (15 - m)), x9 := dstPtr,
          x10 := srcPtr + BitVec.ofNat 64 (24 * (15 - m)),
          x11 := t0, x12 := t1, pstate := nz,
          simd := { rb0.simd with v1 := v1, v2 := v2 } }) →
      (∀ rb' : MachineRegs,
        (∃ t0 t1 nz v1 v2,
          rb' = { rb0 with
            x8 := 0x200#64, x9 := dstPtr, x10 := srcPtr + 384#64,
            x11 := t0, x12 := t1, pstate := nz,
            simd := { rb0.simd with v1 := v1, v2 := v2 } }) →
        Reaches onExit (plSub.atomAddr decRawLoop0Atom.id + 0x48#64)
          (CodeAtomLoaded decRawLoop0Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
            ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) 16) ∗ R) post) →
      Reaches onExit (plSub.atomAddr decRawLoop0Atom.id + 0#64)
        (CodeAtomLoaded decRawLoop0Atom plSub ∗ regsOwn rb ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) (15 - m)) ∗
          uninitSlots dstPtr (32 * (15 - m)) 32 (16 - (15 - m)) ∗ R) post := by
  induction m with
  | zero =>
    intro onExit plSub R rb0 rb srcPtr dstPtr dq bs post _hm hbs hv0 hv3 hrb hcont
    exact decRawLoop0_step 15 (by decide) hbs hv0 hv3 hrb
      (fun hlt => absurd hlt (by decide)) (fun _ => hcont)
  | succ m' ih =>
    intro onExit plSub R rb0 rb srcPtr dstPtr dq bs post hm hbs hv0 hv3 hrb hcont
    exact decRawLoop0_step (15 - (m' + 1)) (by omega) hbs hv0 hv3 hrb
      (fun _ rb' hrb' => by
        rw [show 15 - (m' + 1) + 1 = 15 - m' by omega] at hrb' ⊢
        exact ih (by omega) hbs hv0 hv3 hrb' hcont)
      (fun heq => by omega)

/-- `kyber_decapsulate` `+0x013c..+0x0184`: 16-iteration raw `deserialize_12` for `sHat[0]`. -/
theorem dec_skPke_raw_loop0_013c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hbs : bs.length = 384)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = dstPtr) (hx10 : rb.x10 = srcPtr)
    (hv0 : rb.simd.v0 = dup4x32 0xfffc0000#32)
    (hv3 : rb.simd.v3 = 0x0b0a0a09080707060504040302010100#128)
    (hcont : ∀ (rb' : MachineRegs) (outBytes : List (BitVec 8)),
      (∃ t0 t1 nz v1 v2,
        rb' = { rb with
          x8 := 0x200#64, x9 := dstPtr, x10 := srcPtr + 384#64,
          x11 := t0, x12 := t1, pstate := nz,
          simd := { rb.simd with v1 := v1, v2 := v2 } }) →
      outBytes.length = 512 →
      bytesToPoly16 outBytes = (byteDecodeRaw 12 bs).map (BitVec.ofNat 16 ·) →
      PolyBounded16 4095 (bytesToPoly16 outBytes) →
      PolyRepresents (bytesToPoly16 outBytes) (byteDecodeMod 12 bs) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0184#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗ ptsTo dstPtr .full outBytes ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x013c#64)
      (ctx ∗ (regsOwn rb ∗ ptsTo srcPtr dq bs ∗ ptsToUninit dstPtr 512 ∗ R)) post := by
  have hsub : ctx ⊢ CodeAtomLoaded decRawLoop0Atom
      (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x013c#64)) :=
    hcode.trans (codeAtomLoaded_subslice_noRelocs (len := 0x48) kyberDecapsNeonAtom_bytes_len (by decide +kernel))
  apply reaches_keep_ctx_subslice hsub
  nth_rw 1 [← shiftPl_addr_zero pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x013c#64) decRawLoop0Atom]
  sep_rw [ptsToUninit512_init_pairs dstPtr (deser12RawPairAt bs)]
  have hloop := decRawLoop0_from 15 (onExit := onExit)
    (plSub := shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x013c#64))
    (R := R ∗ ctx) (rb0 := rb) (rb := rb) (srcPtr := srcPtr) (dstPtr := dstPtr)
    (dq := dq) (bs := bs) (post := post) (by decide) hbs hv0 hv3
    ⟨rb.x11, rb.x12, rb.pstate, rb.simd.v1, rb.simd.v2, by
      dsimp only
      rw [BitVec.add_zero, ← hx8, ← hx9, ← hx10]⟩
    (fun rb' hrb' => by
      apply reaches_drop_sub
      rw [shiftPl_addr_off pl kyberDecapsNeonAtom.id decRawLoop0Atom 0x013c 0x48 0x0184 rfl]
      obtain ⟨hp_eq, hbnd, hrep⟩ := deser12RawPoly_spec (bs := bs) (by omega)
      have hlen_out : (polyPairPrefixBytes (deser12RawPairAt bs) 16).length = 512 := by
        rw [Ntt1024Deser12Base.polyPairPrefixBytes_length]
      refine Carbon.Reaches.mono_pre ?_
        (hcont rb' (polyPairPrefixBytes (deser12RawPairAt bs) 16) hrb' hlen_out hp_eq hbnd hrep)
      sep_perm)
  refine Carbon.Reaches.mono_pre ?_ hloop
  simp only [Nat.sub_self, Nat.mul_zero]; sep_perm

/-! ## 4. Loop 1 (`+0x0238..+0x0280`, `src=x19, dst=x21, tmp=x9/x10`) -/

private theorem decRawLoop1_step {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {R : SepProp} {rb0 rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (c : Nat) (hc : c < 16) (hbs : bs.length = 384)
    (hv0 : rb0.simd.v0 = dup4x32 0xfffc0000#32)
    (hv3 : rb0.simd.v3 = 0x0b0a0a09080707060504040302010100#128)
    (hrb : ∃ t0 t1 nz v1 v2,
      rb = { rb0 with
        x8 := BitVec.ofNat 64 (32 * c), x21 := dstPtr,
        x19 := srcPtr + BitVec.ofNat 64 (24 * c),
        x9 := t0, x10 := t1, pstate := nz,
        simd := { rb0.simd with v1 := v1, v2 := v2 } })
    (htaken : c < 15 → ∀ rb' : MachineRegs,
      (∃ t0 t1 nz v1 v2,
        rb' = { rb0 with
          x8 := BitVec.ofNat 64 (32 * (c + 1)), x21 := dstPtr,
          x19 := srcPtr + BitVec.ofNat 64 (24 * (c + 1)),
          x9 := t0, x10 := t1, pstate := nz,
          simd := { rb0.simd with v1 := v1, v2 := v2 } }) →
      Reaches onExit (plSub.atomAddr decRawLoop1Atom.id + 0#64)
        (CodeAtomLoaded decRawLoop1Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) (c + 1)) ∗
          uninitSlots dstPtr (32 * (c + 1)) 32 (16 - (c + 1)) ∗ R) post)
    (hdone : c = 15 → ∀ rb' : MachineRegs,
      (∃ t0 t1 nz v1 v2,
        rb' = { rb0 with
          x8 := 0x200#64, x21 := dstPtr, x19 := srcPtr + 384#64,
          x9 := t0, x10 := t1, pstate := nz,
          simd := { rb0.simd with v1 := v1, v2 := v2 } }) →
      Reaches onExit (plSub.atomAddr decRawLoop1Atom.id + 0x48#64)
        (CodeAtomLoaded decRawLoop1Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) 16) ∗ R) post) :
    Reaches onExit (plSub.atomAddr decRawLoop1Atom.id + 0#64)
      (CodeAtomLoaded decRawLoop1Atom plSub ∗ regsOwn rb ∗ ptsTo srcPtr dq bs ∗
        ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) c) ∗
        uninitSlots dstPtr (32 * c) 32 (16 - c) ∗ R) post := by
  rcases hrb with ⟨t0, t1, nz, v1, v2, rfl⟩
  rcases slice24_sublengths hbs c hc with ⟨hl0, hl1, hl2, hl3⟩
  have hfocus4 := ptsTo_focus_slice24_4 srcPtr dq bs hbs c hc
  have huninit := uninitSlots_step32 dstPtr c hc
  conv in regsOwn _ => dsimp only; rw [hv0, hv3]
  conv in ptsTo srcPtr dq bs => rw [hfocus4]
  conv in uninitSlots _ _ _ _ => rw [huninit]
  sym_kyber_seg
    decRawLoop1Atom decRawLoop1Atom_len decRawLoop1Atom_norel decRawLoop1Atom_align to 0x44
  have hmerge_in := hfocus4.symm
  have hmerge_out := ptsTo_polyPairPrefixBytes_snoc32 dstPtr (deser12RawPairAt bs) c hc
  dsimp only [deser12RawPairAt, Ntt1024Deser12Base.deser12RawVec] at hmerge_out
  sym_branch hbr
  · have hc15 : c < 15 := by
      by_contra hge; have h15 : c = 15 := by omega
      subst h15; exact Bool.false_ne_true (cmp512_bne_eq15.symm.trans hbr)
    conv in ptsTo (dstPtr + _) .full _ =>
      simp (config := { zetaDelta := true }) only [carbon_tbl1_eq, carbon_ushl8h_eq, mask_0x0fff_128_eq]
    sep_rw [hmerge_in]; sep_rw [hmerge_out]
    let_goal_rb rbNext
    have hnext := htaken hc15 rbNext ⟨rbNext.x9, rbNext.x10, rbNext.pstate,
      rbNext.simd.v1, rbNext.simd.v2, by
      dsimp +zetaDelta only [rbNext]
      rw [hv0, hv3, ← BitVec.ofNat_add (32 * c) 32,
          show 32 * c + 32 = 32 * (c + 1) by omega,
          show 24 * c + 24 = 24 * (c + 1) by omega]⟩
    refine Carbon.Reaches.mono_pre ?_ hnext; sep_perm
  · have hc15 : c = 15 := by
      by_contra hne; exact Bool.false_ne_true (hbr.symm.trans (cmp512_bne_lt15 (by omega)))
    conv in ptsTo (dstPtr + _) .full _ =>
      simp (config := { zetaDelta := true }) only [carbon_tbl1_eq, carbon_ushl8h_eq, mask_0x0fff_128_eq]
    sep_rw [hmerge_in]; sep_rw [hmerge_out]; subst hc15
    sep_rw [show uninitSlots dstPtr (32 * (15 + 1)) 32 (16 - (15 + 1)) = Carbon.emp from rfl]
    let_goal_rb rbNext
    have hnext := hdone rfl rbNext ⟨rbNext.x9, rbNext.x10, rbNext.pstate,
      rbNext.simd.v1, rbNext.simd.v2, by dsimp +zetaDelta only [rbNext]; rw [hv0, hv3]; rfl⟩
    refine Carbon.Reaches.mono_pre ?_ hnext; sep_perm

private theorem decRawLoop1_from (m : Nat) :
    ∀ {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement} {R : SepProp}
      {rb0 rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac}
      {bs : List (BitVec 8)} {post : BitVec 64 → SepProp},
      m < 16 → bs.length = 384 →
      rb0.simd.v0 = dup4x32 0xfffc0000#32 →
      rb0.simd.v3 = 0x0b0a0a09080707060504040302010100#128 →
      (∃ t0 t1 nz v1 v2,
        rb = { rb0 with
          x8 := BitVec.ofNat 64 (32 * (15 - m)), x21 := dstPtr,
          x19 := srcPtr + BitVec.ofNat 64 (24 * (15 - m)),
          x9 := t0, x10 := t1, pstate := nz,
          simd := { rb0.simd with v1 := v1, v2 := v2 } }) →
      (∀ rb' : MachineRegs,
        (∃ t0 t1 nz v1 v2,
          rb' = { rb0 with
            x8 := 0x200#64, x21 := dstPtr, x19 := srcPtr + 384#64,
            x9 := t0, x10 := t1, pstate := nz,
            simd := { rb0.simd with v1 := v1, v2 := v2 } }) →
        Reaches onExit (plSub.atomAddr decRawLoop1Atom.id + 0x48#64)
          (CodeAtomLoaded decRawLoop1Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
            ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) 16) ∗ R) post) →
      Reaches onExit (plSub.atomAddr decRawLoop1Atom.id + 0#64)
        (CodeAtomLoaded decRawLoop1Atom plSub ∗ regsOwn rb ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) (15 - m)) ∗
          uninitSlots dstPtr (32 * (15 - m)) 32 (16 - (15 - m)) ∗ R) post := by
  induction m with
  | zero =>
    intro onExit plSub R rb0 rb srcPtr dstPtr dq bs post _hm hbs hv0 hv3 hrb hcont
    exact decRawLoop1_step 15 (by decide) hbs hv0 hv3 hrb
      (fun hlt => absurd hlt (by decide)) (fun _ => hcont)
  | succ m' ih =>
    intro onExit plSub R rb0 rb srcPtr dstPtr dq bs post hm hbs hv0 hv3 hrb hcont
    exact decRawLoop1_step (15 - (m' + 1)) (by omega) hbs hv0 hv3 hrb
      (fun _ rb' hrb' => by
        rw [show 15 - (m' + 1) + 1 = 15 - m' by omega] at hrb' ⊢
        exact ih (by omega) hbs hv0 hv3 hrb' hcont)
      (fun heq => by omega)

/-- `kyber_decapsulate` `+0x0238..+0x0280`: 16-iteration raw `deserialize_12` for `sHat[1]`. -/
theorem dec_skPke_raw_loop1_0238 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hbs : bs.length = 384)
    (hx8 : rb.x8 = 0#64) (hx21 : rb.x21 = dstPtr) (hx19 : rb.x19 = srcPtr)
    (hv0 : rb.simd.v0 = dup4x32 0xfffc0000#32)
    (hv3 : rb.simd.v3 = 0x0b0a0a09080707060504040302010100#128)
    (hcont : ∀ (rb' : MachineRegs) (outBytes : List (BitVec 8)),
      (∃ t0 t1 nz v1 v2,
        rb' = { rb with
          x8 := 0x200#64, x21 := dstPtr, x19 := srcPtr + 384#64,
          x9 := t0, x10 := t1, pstate := nz,
          simd := { rb.simd with v1 := v1, v2 := v2 } }) →
      outBytes.length = 512 →
      bytesToPoly16 outBytes = (byteDecodeRaw 12 bs).map (BitVec.ofNat 16 ·) →
      PolyBounded16 4095 (bytesToPoly16 outBytes) →
      PolyRepresents (bytesToPoly16 outBytes) (byteDecodeMod 12 bs) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0280#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗ ptsTo dstPtr .full outBytes ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0238#64)
      (ctx ∗ (regsOwn rb ∗ ptsTo srcPtr dq bs ∗ ptsToUninit dstPtr 512 ∗ R)) post := by
  have hsub : ctx ⊢ CodeAtomLoaded decRawLoop1Atom
      (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0238#64)) :=
    hcode.trans (codeAtomLoaded_subslice_noRelocs (len := 0x48) kyberDecapsNeonAtom_bytes_len (by decide +kernel))
  apply reaches_keep_ctx_subslice hsub
  nth_rw 1 [← shiftPl_addr_zero pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0238#64) decRawLoop1Atom]
  sep_rw [ptsToUninit512_init_pairs dstPtr (deser12RawPairAt bs)]
  have hloop := decRawLoop1_from 15 (onExit := onExit)
    (plSub := shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0238#64))
    (R := R ∗ ctx) (rb0 := rb) (rb := rb) (srcPtr := srcPtr) (dstPtr := dstPtr)
    (dq := dq) (bs := bs) (post := post) (by decide) hbs hv0 hv3
    ⟨rb.x9, rb.x10, rb.pstate, rb.simd.v1, rb.simd.v2, by
      dsimp only
      rw [BitVec.add_zero, ← hx8, ← hx21, ← hx19]⟩
    (fun rb' hrb' => by
      apply reaches_drop_sub
      rw [shiftPl_addr_off pl kyberDecapsNeonAtom.id decRawLoop1Atom 0x0238 0x48 0x0280 rfl]
      obtain ⟨hp_eq, hbnd, hrep⟩ := deser12RawPoly_spec (bs := bs) (by omega)
      have hlen_out : (polyPairPrefixBytes (deser12RawPairAt bs) 16).length = 512 := by
        rw [Ntt1024Deser12Base.polyPairPrefixBytes_length]
      refine Carbon.Reaches.mono_pre ?_
        (hcont rb' (polyPairPrefixBytes (deser12RawPairAt bs) 16) hrb' hlen_out hp_eq hbnd hrep)
      sep_perm)
  refine Carbon.Reaches.mono_pre ?_ hloop
  simp only [Nat.sub_self, Nat.mul_zero]; sep_perm

/-! ## 5. Shared Loop 2 & Loop 3 (`+0x0338..+0x0380` and `+0x043c..+0x0484`, `src=x9, dst=x19`) -/

private theorem decRawLoop23_step {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {R : SepProp} {rb0 rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (c : Nat) (hc : c < 16) (hbs : bs.length = 384)
    (hv0 : rb0.simd.v0 = dup4x32 0xfffc0000#32)
    (hv3 : rb0.simd.v3 = 0x0b0a0a09080707060504040302010100#128)
    (hrb : ∃ t0 t1 nz v1 v2,
      rb = { rb0 with
        x8 := BitVec.ofNat 64 (32 * c), x19 := dstPtr,
        x9 := srcPtr + BitVec.ofNat 64 (24 * c),
        x10 := t0, x11 := t1, pstate := nz,
        simd := { rb0.simd with v1 := v1, v2 := v2 } })
    (htaken : c < 15 → ∀ rb' : MachineRegs,
      (∃ t0 t1 nz v1 v2,
        rb' = { rb0 with
          x8 := BitVec.ofNat 64 (32 * (c + 1)), x19 := dstPtr,
          x9 := srcPtr + BitVec.ofNat 64 (24 * (c + 1)),
          x10 := t0, x11 := t1, pstate := nz,
          simd := { rb0.simd with v1 := v1, v2 := v2 } }) →
      Reaches onExit (plSub.atomAddr decRawLoop23Atom.id + 0#64)
        (CodeAtomLoaded decRawLoop23Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) (c + 1)) ∗
          uninitSlots dstPtr (32 * (c + 1)) 32 (16 - (c + 1)) ∗ R) post)
    (hdone : c = 15 → ∀ rb' : MachineRegs,
      (∃ t0 t1 nz v1 v2,
        rb' = { rb0 with
          x8 := 0x200#64, x19 := dstPtr, x9 := srcPtr + 384#64,
          x10 := t0, x11 := t1, pstate := nz,
          simd := { rb0.simd with v1 := v1, v2 := v2 } }) →
      Reaches onExit (plSub.atomAddr decRawLoop23Atom.id + 0x48#64)
        (CodeAtomLoaded decRawLoop23Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) 16) ∗ R) post) :
    Reaches onExit (plSub.atomAddr decRawLoop23Atom.id + 0#64)
      (CodeAtomLoaded decRawLoop23Atom plSub ∗ regsOwn rb ∗ ptsTo srcPtr dq bs ∗
        ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) c) ∗
        uninitSlots dstPtr (32 * c) 32 (16 - c) ∗ R) post := by
  rcases hrb with ⟨t0, t1, nz, v1, v2, rfl⟩
  rcases slice24_sublengths hbs c hc with ⟨hl0, hl1, hl2, hl3⟩
  have hfocus4 := ptsTo_focus_slice24_4 srcPtr dq bs hbs c hc
  have huninit := uninitSlots_step32 dstPtr c hc
  conv in regsOwn _ => dsimp only; rw [hv0, hv3]
  conv in ptsTo srcPtr dq bs => rw [hfocus4]
  conv in uninitSlots _ _ _ _ => rw [huninit]
  sym_kyber_seg
    decRawLoop23Atom decRawLoop23Atom_len decRawLoop23Atom_norel decRawLoop23Atom_align to 0x44
  have hmerge_in := hfocus4.symm
  have hmerge_out := ptsTo_polyPairPrefixBytes_snoc32 dstPtr (deser12RawPairAt bs) c hc
  dsimp only [deser12RawPairAt, Ntt1024Deser12Base.deser12RawVec] at hmerge_out
  sym_branch hbr
  · have hc15 : c < 15 := by
      by_contra hge; have h15 : c = 15 := by omega
      subst h15; exact Bool.false_ne_true (cmp512_bne_eq15.symm.trans hbr)
    conv in ptsTo (dstPtr + _) .full _ =>
      simp (config := { zetaDelta := true }) only [carbon_tbl1_eq, carbon_ushl8h_eq, mask_0x0fff_128_eq]
    sep_rw [hmerge_in]; sep_rw [hmerge_out]
    let_goal_rb rbNext
    have hnext := htaken hc15 rbNext ⟨rbNext.x10, rbNext.x11, rbNext.pstate,
      rbNext.simd.v1, rbNext.simd.v2, by
      dsimp +zetaDelta only [rbNext]
      rw [hv0, hv3, ← BitVec.ofNat_add (32 * c) 32,
          show 32 * c + 32 = 32 * (c + 1) by omega,
          show 24 * c + 24 = 24 * (c + 1) by omega]⟩
    refine Carbon.Reaches.mono_pre ?_ hnext; sep_perm
  · have hc15 : c = 15 := by
      by_contra hne; exact Bool.false_ne_true (hbr.symm.trans (cmp512_bne_lt15 (by omega)))
    conv in ptsTo (dstPtr + _) .full _ =>
      simp (config := { zetaDelta := true }) only [carbon_tbl1_eq, carbon_ushl8h_eq, mask_0x0fff_128_eq]
    sep_rw [hmerge_in]; sep_rw [hmerge_out]; subst hc15
    sep_rw [show uninitSlots dstPtr (32 * (15 + 1)) 32 (16 - (15 + 1)) = Carbon.emp from rfl]
    let_goal_rb rbNext
    have hnext := hdone rfl rbNext ⟨rbNext.x10, rbNext.x11, rbNext.pstate,
      rbNext.simd.v1, rbNext.simd.v2, by dsimp +zetaDelta only [rbNext]; rw [hv0, hv3]; rfl⟩
    refine Carbon.Reaches.mono_pre ?_ hnext; sep_perm

private theorem decRawLoop23_from (m : Nat) :
    ∀ {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement} {R : SepProp}
      {rb0 rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac}
      {bs : List (BitVec 8)} {post : BitVec 64 → SepProp},
      m < 16 → bs.length = 384 →
      rb0.simd.v0 = dup4x32 0xfffc0000#32 →
      rb0.simd.v3 = 0x0b0a0a09080707060504040302010100#128 →
      (∃ t0 t1 nz v1 v2,
        rb = { rb0 with
          x8 := BitVec.ofNat 64 (32 * (15 - m)), x19 := dstPtr,
          x9 := srcPtr + BitVec.ofNat 64 (24 * (15 - m)),
          x10 := t0, x11 := t1, pstate := nz,
          simd := { rb0.simd with v1 := v1, v2 := v2 } }) →
      (∀ rb' : MachineRegs,
        (∃ t0 t1 nz v1 v2,
          rb' = { rb0 with
            x8 := 0x200#64, x19 := dstPtr, x9 := srcPtr + 384#64,
            x10 := t0, x11 := t1, pstate := nz,
            simd := { rb0.simd with v1 := v1, v2 := v2 } }) →
        Reaches onExit (plSub.atomAddr decRawLoop23Atom.id + 0x48#64)
          (CodeAtomLoaded decRawLoop23Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
            ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) 16) ∗ R) post) →
      Reaches onExit (plSub.atomAddr decRawLoop23Atom.id + 0#64)
        (CodeAtomLoaded decRawLoop23Atom plSub ∗ regsOwn rb ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12RawPairAt bs) (15 - m)) ∗
          uninitSlots dstPtr (32 * (15 - m)) 32 (16 - (15 - m)) ∗ R) post := by
  induction m with
  | zero =>
    intro onExit plSub R rb0 rb srcPtr dstPtr dq bs post _hm hbs hv0 hv3 hrb hcont
    exact decRawLoop23_step 15 (by decide) hbs hv0 hv3 hrb
      (fun hlt => absurd hlt (by decide)) (fun _ => hcont)
  | succ m' ih =>
    intro onExit plSub R rb0 rb srcPtr dstPtr dq bs post hm hbs hv0 hv3 hrb hcont
    exact decRawLoop23_step (15 - (m' + 1)) (by omega) hbs hv0 hv3 hrb
      (fun _ rb' hrb' => by
        rw [show 15 - (m' + 1) + 1 = 15 - m' by omega] at hrb' ⊢
        exact ih (by omega) hbs hv0 hv3 hrb' hcont)
      (fun heq => by omega)

/-- `kyber_decapsulate` `+0x0338..+0x0380`: 16-iteration raw `deserialize_12` for `sHat[2]`. -/
theorem dec_skPke_raw_loop2_0338 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hbs : bs.length = 384)
    (hx8 : rb.x8 = 0#64) (hx19 : rb.x19 = dstPtr) (hx9 : rb.x9 = srcPtr)
    (hv0 : rb.simd.v0 = dup4x32 0xfffc0000#32)
    (hv3 : rb.simd.v3 = 0x0b0a0a09080707060504040302010100#128)
    (hcont : ∀ (rb' : MachineRegs) (outBytes : List (BitVec 8)),
      (∃ t0 t1 nz v1 v2,
        rb' = { rb with
          x8 := 0x200#64, x19 := dstPtr, x9 := srcPtr + 384#64,
          x10 := t0, x11 := t1, pstate := nz,
          simd := { rb.simd with v1 := v1, v2 := v2 } }) →
      outBytes.length = 512 →
      bytesToPoly16 outBytes = (byteDecodeRaw 12 bs).map (BitVec.ofNat 16 ·) →
      PolyBounded16 4095 (bytesToPoly16 outBytes) →
      PolyRepresents (bytesToPoly16 outBytes) (byteDecodeMod 12 bs) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0380#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗ ptsTo dstPtr .full outBytes ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0338#64)
      (ctx ∗ (regsOwn rb ∗ ptsTo srcPtr dq bs ∗ ptsToUninit dstPtr 512 ∗ R)) post := by
  have hsub : ctx ⊢ CodeAtomLoaded decRawLoop23Atom
      (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0338#64)) :=
    hcode.trans (codeAtomLoaded_subslice_noRelocs (len := 0x48) kyberDecapsNeonAtom_bytes_len (by decide +kernel))
  apply reaches_keep_ctx_subslice hsub
  nth_rw 1 [← shiftPl_addr_zero pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0338#64) decRawLoop23Atom]
  sep_rw [ptsToUninit512_init_pairs dstPtr (deser12RawPairAt bs)]
  have hloop := decRawLoop23_from 15 (onExit := onExit)
    (plSub := shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0338#64))
    (R := R ∗ ctx) (rb0 := rb) (rb := rb) (srcPtr := srcPtr) (dstPtr := dstPtr)
    (dq := dq) (bs := bs) (post := post) (by decide) hbs hv0 hv3
    ⟨rb.x10, rb.x11, rb.pstate, rb.simd.v1, rb.simd.v2, by
      dsimp only
      rw [BitVec.add_zero, ← hx8, ← hx19, ← hx9]⟩
    (fun rb' hrb' => by
      apply reaches_drop_sub
      rw [shiftPl_addr_off pl kyberDecapsNeonAtom.id decRawLoop23Atom 0x0338 0x48 0x0380 rfl]
      obtain ⟨hp_eq, hbnd, hrep⟩ := deser12RawPoly_spec (bs := bs) (by omega)
      have hlen_out : (polyPairPrefixBytes (deser12RawPairAt bs) 16).length = 512 := by
        rw [Ntt1024Deser12Base.polyPairPrefixBytes_length]
      refine Carbon.Reaches.mono_pre ?_
        (hcont rb' (polyPairPrefixBytes (deser12RawPairAt bs) 16) hrb' hlen_out hp_eq hbnd hrep)
      sep_perm)
  refine Carbon.Reaches.mono_pre ?_ hloop
  simp only [Nat.sub_self, Nat.mul_zero]; sep_perm

/-- `kyber_decapsulate` `+0x043c..+0x0484`: 16-iteration raw `deserialize_12` for `sHat[3]`. -/
theorem dec_skPke_raw_loop3_043c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hbs : bs.length = 384)
    (hx8 : rb.x8 = 0#64) (hx19 : rb.x19 = dstPtr) (hx9 : rb.x9 = srcPtr)
    (hv0 : rb.simd.v0 = dup4x32 0xfffc0000#32)
    (hv3 : rb.simd.v3 = 0x0b0a0a09080707060504040302010100#128)
    (hcont : ∀ (rb' : MachineRegs) (outBytes : List (BitVec 8)),
      (∃ t0 t1 nz v1 v2,
        rb' = { rb with
          x8 := 0x200#64, x19 := dstPtr, x9 := srcPtr + 384#64,
          x10 := t0, x11 := t1, pstate := nz,
          simd := { rb.simd with v1 := v1, v2 := v2 } }) →
      outBytes.length = 512 →
      bytesToPoly16 outBytes = (byteDecodeRaw 12 bs).map (BitVec.ofNat 16 ·) →
      PolyBounded16 4095 (bytesToPoly16 outBytes) →
      PolyRepresents (bytesToPoly16 outBytes) (byteDecodeMod 12 bs) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0484#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗ ptsTo dstPtr .full outBytes ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x043c#64)
      (ctx ∗ (regsOwn rb ∗ ptsTo srcPtr dq bs ∗ ptsToUninit dstPtr 512 ∗ R)) post := by
  have hsub : ctx ⊢ CodeAtomLoaded decRawLoop23Atom
      (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x043c#64)) :=
    hcode.trans (codeAtomLoaded_subslice_noRelocs (len := 0x48) kyberDecapsNeonAtom_bytes_len decRawLoop3_bytes_eq)
  apply reaches_keep_ctx_subslice hsub
  nth_rw 1 [← shiftPl_addr_zero pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x043c#64) decRawLoop23Atom]
  sep_rw [ptsToUninit512_init_pairs dstPtr (deser12RawPairAt bs)]
  have hloop := decRawLoop23_from 15 (onExit := onExit)
    (plSub := shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x043c#64))
    (R := R ∗ ctx) (rb0 := rb) (rb := rb) (srcPtr := srcPtr) (dstPtr := dstPtr)
    (dq := dq) (bs := bs) (post := post) (by decide) hbs hv0 hv3
    ⟨rb.x10, rb.x11, rb.pstate, rb.simd.v1, rb.simd.v2, by
      dsimp only
      rw [BitVec.add_zero, ← hx8, ← hx19, ← hx9]⟩
    (fun rb' hrb' => by
      apply reaches_drop_sub
      rw [shiftPl_addr_off pl kyberDecapsNeonAtom.id decRawLoop23Atom 0x043c 0x48 0x0484 rfl]
      obtain ⟨hp_eq, hbnd, hrep⟩ := deser12RawPoly_spec (bs := bs) (by omega)
      have hlen_out : (polyPairPrefixBytes (deser12RawPairAt bs) 16).length = 512 := by
        rw [Ntt1024Deser12Base.polyPairPrefixBytes_length]
      refine Carbon.Reaches.mono_pre ?_
        (hcont rb' (polyPairPrefixBytes (deser12RawPairAt bs) 16) hrb' hlen_out hp_eq hbnd hrep)
      sep_perm)
  refine Carbon.Reaches.mono_pre ?_ hloop
  simp only [Nat.sub_self, Nat.mul_zero]; sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Raw
