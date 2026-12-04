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
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Raw
import GeneratedLean.CryptoAtoms
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base

/-!
# Kyber-1024 `kyber_encapsulate` Mod-`3329` `deserialize_12` Loops (`Ntt1024Deser12Enc`)

Proves the 4 `16`-iteration NEON mod-`3329` `deserialize_12` loops (`pk` unpacking with conditional
subtraction of `3329`) in `kyber_encapsulate` (`+0x0364..+0x03c4`, `+0x0478..+0x04d8`,
`+0x0594..+0x05f4`, `+0x06ac..+0x070c`), connecting each `512`-byte output buffer to
`(byteDecodeMod 12 bs).map (BitVec.ofNat 16 ·)`, `PolyBounded16 3328`, and
`PolyRepresents · (byteDecodeMod 12 bs)` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Enc

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac SepProp Entails Reaches SepPersistent regsOwn MachineRegs SimdRegs
  ptsTo ptsToUninit)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.MLKEM (byteDecodeMod bytesToPoly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane16 dup8x16 ext_lane16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdCmhs8h simdAdd8h lane16_simdCmhs8h lane16_simdAdd8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs uninitSlots dup4x32
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base (
  reaches_keep_ctx_subslice reaches_drop_sub shiftPl_addr_zero shiftPl_addr_off
  polyPairPrefixBytes deser12RawPairAt deser12ModPairAt deser12ModPoly_spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Raw (
  ptsTo_focus_slice24_4 slice24_sublengths uninitSlots_step32
  ptsTo_polyPairPrefixBytes_snoc32 ptsToUninit512_init_pairs
  cmp512_bne_lt15 cmp512_bne_eq15
  carbon_tbl1_eq carbon_ushl8h_eq mask_0x0fff_128_eq
)

theorem carbon_cmhs8h_eq (vn vm : BitVec 128) :
    zipSimdLanes true 16 vn vm
      (fun a b => if BitVec.ule b a then 65535#128 else 0#128) = simdCmhs8h vn vm := by
  apply ext_lane16; intro i
  rw [Ntt1024Base.lane16_zipSimdLanes, lane16_simdCmhs8h]
  have hm := (lane16 vm i).isLt; have hn := (lane16 vn i).isLt
  have hule : BitVec.ule ((lane16 vm i).zeroExtend 128) ((lane16 vn i).zeroExtend 128) =
      decide ((lane16 vm i).toNat ≤ (lane16 vn i).toNat) := by
    simp only [BitVec.ule, BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : (lane16 vm i).toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : (lane16 vn i).toNat < 2 ^ 128)]
  rw [hule]
  by_cases hle : (lane16 vm i).toNat ≤ (lane16 vn i).toNat <;> simp [hle]

theorem carbon_add8h_eq (vn vm : BitVec 128) :
    zipSimdLanes true 16 vn vm (fun a b => a + b) = simdAdd8h vn vm := by
  apply ext_lane16; intro i
  rw [Ntt1024Base.lane16_zipSimdLanes, lane16_simdAdd8h]
  apply BitVec.eq_of_toNat_eq
  have := (lane16 vn i).isLt; have := (lane16 vm i).isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.zeroExtend]; omega

theorem mask_0xf2ff_128_eq :
    (0xf2fff2fff2fff2fff2fff2fff2fff2ff#128 : BitVec 128) = dup8x16 0xf2ff#16 := by decide

/-! ## 1. Sub-Atoms (`2004..2007`) -/

@[expose] def encPkLoop0Atom : Carbon.ObjLink.CodeAtom :=
  subAtom 2004 (kyber_slice_bytes% kyberEncapsNeonAtom 0x0364 0x60)
theorem encPkLoop0Atom_len : encPkLoop0Atom.bytes.length = 0x60 := by decide +kernel
theorem encPkLoop0Atom_norel : encPkLoop0Atom.relocs = [] := rfl
theorem encPkLoop0Atom_align : Nat.max encPkLoop0Atom.align 4 % 4 = 0 := rfl

@[expose] def encPkLoop1Atom : Carbon.ObjLink.CodeAtom :=
  subAtom 2005 (kyber_slice_bytes% kyberEncapsNeonAtom 0x0478 0x60)
theorem encPkLoop1Atom_len : encPkLoop1Atom.bytes.length = 0x60 := by decide +kernel
theorem encPkLoop1Atom_norel : encPkLoop1Atom.relocs = [] := rfl
theorem encPkLoop1Atom_align : Nat.max encPkLoop1Atom.align 4 % 4 = 0 := rfl

@[expose] def encPkLoop2Atom : Carbon.ObjLink.CodeAtom :=
  subAtom 2006 (kyber_slice_bytes% kyberEncapsNeonAtom 0x0594 0x60)
theorem encPkLoop2Atom_len : encPkLoop2Atom.bytes.length = 0x60 := by decide +kernel
theorem encPkLoop2Atom_norel : encPkLoop2Atom.relocs = [] := rfl
theorem encPkLoop2Atom_align : Nat.max encPkLoop2Atom.align 4 % 4 = 0 := rfl

@[expose] def encPkLoop3Atom : Carbon.ObjLink.CodeAtom :=
  subAtom 2007 (kyber_slice_bytes% kyberEncapsNeonAtom 0x06ac 0x60)
theorem encPkLoop3Atom_len : encPkLoop3Atom.bytes.length = 0x60 := by decide +kernel
theorem encPkLoop3Atom_norel : encPkLoop3Atom.relocs = [] := rfl
theorem encPkLoop3Atom_align : Nat.max encPkLoop3Atom.align 4 % 4 = 0 := rfl

open Lean Meta Elab Tactic in
elab "let_goal_rb" id:ident : tactic => withMainContext do
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let some (_, rbExpr) := Carbon.InvFrameImpl.replaceFirstRegsOwnInSep? (ty.getArg! 2) (ty.getArg! 2)
    | throwError "let_goal_rb: no regsOwn in goal"
  let (_, gIntro) ← (← g.define id.getId (mkConst ``MachineRegs) rbExpr).intro1P
  replaceMainGoal [gIntro]

/-! ## 2. `enc` `pk[0]` Loop (`+0x0364..+0x03c4`, `src=x9, dst=x23, v0=3329, v1=sh, v6=tbl`) -/

private theorem encPkLoop0_step {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {R : SepProp} {rb0 rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (c : Nat) (hc : c < 16) (hbs : bs.length = 384)
    (hv0 : rb0.simd.v0 = dup8x16 3329#16)
    (hv1 : rb0.simd.v1 = dup4x32 0xfffc0000#32)
    (hv6 : rb0.simd.v6 = 0x0b0a0a09080707060504040302010100#128)
    (hrb : ∃ t0 t1 nz v2 v3 v4 v5,
      rb = { rb0 with
        x8 := BitVec.ofNat 64 (32 * c), x23 := dstPtr,
        x9 := srcPtr + BitVec.ofNat 64 (24 * c),
        x10 := t0, x11 := t1, pstate := nz,
        simd := { rb0.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } })
    (htaken : c < 15 → ∀ rb' : MachineRegs,
      (∃ t0 t1 nz v2 v3 v4 v5,
        rb' = { rb0 with
          x8 := BitVec.ofNat 64 (32 * (c + 1)), x23 := dstPtr,
          x9 := srcPtr + BitVec.ofNat 64 (24 * (c + 1)),
          x10 := t0, x11 := t1, pstate := nz,
          simd := { rb0.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }) →
      Reaches onExit (plSub.atomAddr encPkLoop0Atom.id + 0#64)
        (CodeAtomLoaded encPkLoop0Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) (c + 1)) ∗
          uninitSlots dstPtr (32 * (c + 1)) 32 (16 - (c + 1)) ∗ R) post)
    (hdone : c = 15 → ∀ rb' : MachineRegs,
      (∃ t0 t1 nz v2 v3 v4 v5,
        rb' = { rb0 with
          x8 := 0x200#64, x23 := dstPtr, x9 := srcPtr + 384#64,
          x10 := t0, x11 := t1, pstate := nz,
          simd := { rb0.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }) →
      Reaches onExit (plSub.atomAddr encPkLoop0Atom.id + 0x60#64)
        (CodeAtomLoaded encPkLoop0Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) 16) ∗ R) post) :
    Reaches onExit (plSub.atomAddr encPkLoop0Atom.id + 0#64)
      (CodeAtomLoaded encPkLoop0Atom plSub ∗ regsOwn rb ∗ ptsTo srcPtr dq bs ∗
        ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) c) ∗
        uninitSlots dstPtr (32 * c) 32 (16 - c) ∗ R) post := by
  rcases hrb with ⟨t0, t1, nz, v2, v3, v4, v5, rfl⟩
  rcases slice24_sublengths hbs c hc with ⟨hl0, hl1, hl2, hl3⟩
  have hfocus4 := ptsTo_focus_slice24_4 srcPtr dq bs hbs c hc
  have huninit := uninitSlots_step32 dstPtr c hc
  conv in regsOwn _ => dsimp only; rw [hv0, hv1, hv6]
  conv in ptsTo srcPtr dq bs => rw [hfocus4]
  conv in uninitSlots _ _ _ _ => rw [huninit]
  sym_kyber_seg encPkLoop0Atom encPkLoop0Atom_len encPkLoop0Atom_norel encPkLoop0Atom_align to 0x5c
  have hmerge_in := hfocus4.symm
  have hmerge_out := ptsTo_polyPairPrefixBytes_snoc32 dstPtr (deser12ModPairAt bs) c hc
  dsimp only [deser12ModPairAt, deser12RawPairAt,
    Ntt1024Deser12Base.deser12ModVec, Ntt1024Deser12Base.deser12RawVec] at hmerge_out
  sym_branch hbr
  · have hc15 : c < 15 := by
      by_contra hge; have h15 : c = 15 := by omega
      subst h15; exact Bool.false_ne_true (cmp512_bne_eq15.symm.trans hbr)
    conv in ptsTo (dstPtr + _) .full _ =>
      simp (config := { zetaDelta := true }) only [carbon_tbl1_eq, carbon_ushl8h_eq,
        mask_0x0fff_128_eq, carbon_cmhs8h_eq, mask_0xf2ff_128_eq, carbon_add8h_eq]
    sep_rw [hmerge_in]; sep_rw [hmerge_out]
    let_goal_rb rbNext
    have hnext := htaken hc15 rbNext ⟨rbNext.x10, rbNext.x11, rbNext.pstate,
      rbNext.simd.v2, rbNext.simd.v3, rbNext.simd.v4, rbNext.simd.v5, by
      dsimp +zetaDelta only [rbNext]
      rw [hv0, hv1, hv6, ← BitVec.ofNat_add (32 * c) 32,
          show 32 * c + 32 = 32 * (c + 1) by omega,
          show 24 * c + 24 = 24 * (c + 1) by omega]⟩
    refine Carbon.Reaches.mono_pre ?_ hnext; sep_perm
  · have hc15 : c = 15 := by
      by_contra hne; exact Bool.false_ne_true (hbr.symm.trans (cmp512_bne_lt15 (by omega)))
    conv in ptsTo (dstPtr + _) .full _ =>
      simp (config := { zetaDelta := true }) only [carbon_tbl1_eq, carbon_ushl8h_eq,
        mask_0x0fff_128_eq, carbon_cmhs8h_eq, mask_0xf2ff_128_eq, carbon_add8h_eq]
    sep_rw [hmerge_in]; sep_rw [hmerge_out]; subst hc15
    sep_rw [show uninitSlots dstPtr (32 * (15 + 1)) 32 (16 - (15 + 1)) = Carbon.emp from rfl]
    let_goal_rb rbNext
    have hnext := hdone rfl rbNext ⟨rbNext.x10, rbNext.x11, rbNext.pstate,
      rbNext.simd.v2, rbNext.simd.v3, rbNext.simd.v4, rbNext.simd.v5, by
      dsimp +zetaDelta only [rbNext]; rw [hv0, hv1, hv6]; rfl⟩
    refine Carbon.Reaches.mono_pre ?_ hnext; sep_perm

private theorem encPkLoop0_from (m : Nat) :
    ∀ {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement} {R : SepProp}
      {rb0 rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac}
      {bs : List (BitVec 8)} {post : BitVec 64 → SepProp},
      m < 16 → bs.length = 384 →
      rb0.simd.v0 = dup8x16 3329#16 →
      rb0.simd.v1 = dup4x32 0xfffc0000#32 →
      rb0.simd.v6 = 0x0b0a0a09080707060504040302010100#128 →
      (∃ t0 t1 nz v2 v3 v4 v5,
        rb = { rb0 with
          x8 := BitVec.ofNat 64 (32 * (15 - m)), x23 := dstPtr,
          x9 := srcPtr + BitVec.ofNat 64 (24 * (15 - m)),
          x10 := t0, x11 := t1, pstate := nz,
          simd := { rb0.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }) →
      (∀ rb' : MachineRegs,
        (∃ t0 t1 nz v2 v3 v4 v5,
          rb' = { rb0 with
            x8 := 0x200#64, x23 := dstPtr, x9 := srcPtr + 384#64,
            x10 := t0, x11 := t1, pstate := nz,
            simd := { rb0.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }) →
        Reaches onExit (plSub.atomAddr encPkLoop0Atom.id + 0x60#64)
          (CodeAtomLoaded encPkLoop0Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
            ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) 16) ∗ R) post) →
      Reaches onExit (plSub.atomAddr encPkLoop0Atom.id + 0#64)
        (CodeAtomLoaded encPkLoop0Atom plSub ∗ regsOwn rb ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) (15 - m)) ∗
          uninitSlots dstPtr (32 * (15 - m)) 32 (16 - (15 - m)) ∗ R) post := by
  induction m with
  | zero =>
    intro onExit plSub R rb0 rb srcPtr dstPtr dq bs post _hm hbs hv0 hv1 hv6 hrb hcont
    exact encPkLoop0_step 15 (by decide) hbs hv0 hv1 hv6 hrb
      (fun hlt => absurd hlt (by decide)) (fun _ => hcont)
  | succ m' ih =>
    intro onExit plSub R rb0 rb srcPtr dstPtr dq bs post hm hbs hv0 hv1 hv6 hrb hcont
    exact encPkLoop0_step (15 - (m' + 1)) (by omega) hbs hv0 hv1 hv6 hrb
      (fun _ rb' hrb' => by
        rw [show 15 - (m' + 1) + 1 = 15 - m' by omega] at hrb' ⊢
        exact ih (by omega) hbs hv0 hv1 hv6 hrb' hcont)
      (fun heq => by omega)

/-- `kyber_encapsulate` `+0x0364..+0x03c4`: 16-iteration mod-`3329` `deserialize_12` for `pk[0]`. -/
theorem enc_pk_mod_loop0_0364 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded kyberEncapsNeonAtom pl)
    {rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hbs : bs.length = 384)
    (hx8 : rb.x8 = 0#64) (hx23 : rb.x23 = dstPtr) (hx9 : rb.x9 = srcPtr)
    (hv0 : rb.simd.v0 = dup8x16 3329#16) (hv1 : rb.simd.v1 = dup4x32 0xfffc0000#32)
    (hv6 : rb.simd.v6 = 0x0b0a0a09080707060504040302010100#128)
    (hcont : ∀ (rb' : MachineRegs) (outBytes : List (BitVec 8)),
      (∃ t0 t1 nz v2 v3 v4 v5,
        rb' = { rb with
          x8 := 0x200#64, x23 := dstPtr, x9 := srcPtr + 384#64,
          x10 := t0, x11 := t1, pstate := nz,
          simd := { rb.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }) →
      outBytes.length = 512 →
      bytesToPoly16 outBytes = (byteDecodeMod 12 bs).map (BitVec.ofNat 16 ·) →
      PolyBounded16 3328 (bytesToPoly16 outBytes) →
      PolyRepresents (bytesToPoly16 outBytes) (byteDecodeMod 12 bs) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x03c4#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗ ptsTo dstPtr .full outBytes ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x0364#64)
      (ctx ∗ (regsOwn rb ∗ ptsTo srcPtr dq bs ∗ ptsToUninit dstPtr 512 ∗ R)) post := by
  have hsub : ctx ⊢ CodeAtomLoaded encPkLoop0Atom
      (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0364#64)) :=
    hcode.trans (codeAtomLoaded_subslice_noRelocs (len := 0x60) kyberEncapsNeonAtom_bytes_len (by decide +kernel))
  apply reaches_keep_ctx_subslice hsub
  nth_rw 1 [← shiftPl_addr_zero pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0364#64) encPkLoop0Atom]
  sep_rw [ptsToUninit512_init_pairs dstPtr (deser12ModPairAt bs)]
  have hloop := encPkLoop0_from 15 (onExit := onExit)
    (plSub := shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0364#64))
    (R := R ∗ ctx) (rb0 := rb) (rb := rb) (srcPtr := srcPtr) (dstPtr := dstPtr)
    (dq := dq) (bs := bs) (post := post) (by decide) hbs hv0 hv1 hv6
    ⟨rb.x10, rb.x11, rb.pstate, rb.simd.v2, rb.simd.v3, rb.simd.v4, rb.simd.v5, by
      dsimp only; rw [BitVec.add_zero, ← hx8, ← hx23, ← hx9]⟩
    (fun rb' hrb' => by
      apply reaches_drop_sub
      rw [shiftPl_addr_off pl kyberEncapsNeonAtom.id encPkLoop0Atom 0x0364 0x60 0x03c4 rfl]
      obtain ⟨hp_eq, hbnd, hrep⟩ := deser12ModPoly_spec (bs := bs) (by omega)
      have hlen_out : (polyPairPrefixBytes (deser12ModPairAt bs) 16).length = 512 := by
        rw [Ntt1024Deser12Base.polyPairPrefixBytes_length]
      refine Carbon.Reaches.mono_pre ?_
        (hcont rb' (polyPairPrefixBytes (deser12ModPairAt bs) 16) hrb' hlen_out hp_eq hbnd hrep)
      sep_perm)
  refine Carbon.Reaches.mono_pre ?_ hloop
  simp only [Nat.sub_self, Nat.mul_zero]; sep_perm

/-! ## 3. `enc` `pk[1]` Loop (`+0x0478..+0x04d8`, `src=x21, dst=x26, v0=sh, v1=3329, v6=tbl`) -/

private theorem encPkLoop1_step {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {R : SepProp} {rb0 rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (c : Nat) (hc : c < 16) (hbs : bs.length = 384)
    (hv0 : rb0.simd.v0 = dup4x32 0xfffc0000#32)
    (hv1 : rb0.simd.v1 = dup8x16 3329#16)
    (hv6 : rb0.simd.v6 = 0x0b0a0a09080707060504040302010100#128)
    (hrb : ∃ t0 t1 nz v2 v3 v4 v5,
      rb = { rb0 with
        x8 := BitVec.ofNat 64 (32 * c), x26 := dstPtr,
        x21 := srcPtr + BitVec.ofNat 64 (24 * c),
        x9 := t0, x10 := t1, pstate := nz,
        simd := { rb0.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } })
    (htaken : c < 15 → ∀ rb' : MachineRegs,
      (∃ t0 t1 nz v2 v3 v4 v5,
        rb' = { rb0 with
          x8 := BitVec.ofNat 64 (32 * (c + 1)), x26 := dstPtr,
          x21 := srcPtr + BitVec.ofNat 64 (24 * (c + 1)),
          x9 := t0, x10 := t1, pstate := nz,
          simd := { rb0.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }) →
      Reaches onExit (plSub.atomAddr encPkLoop1Atom.id + 0#64)
        (CodeAtomLoaded encPkLoop1Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) (c + 1)) ∗
          uninitSlots dstPtr (32 * (c + 1)) 32 (16 - (c + 1)) ∗ R) post)
    (hdone : c = 15 → ∀ rb' : MachineRegs,
      (∃ t0 t1 nz v2 v3 v4 v5,
        rb' = { rb0 with
          x8 := 0x200#64, x26 := dstPtr, x21 := srcPtr + 384#64,
          x9 := t0, x10 := t1, pstate := nz,
          simd := { rb0.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }) →
      Reaches onExit (plSub.atomAddr encPkLoop1Atom.id + 0x60#64)
        (CodeAtomLoaded encPkLoop1Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) 16) ∗ R) post) :
    Reaches onExit (plSub.atomAddr encPkLoop1Atom.id + 0#64)
      (CodeAtomLoaded encPkLoop1Atom plSub ∗ regsOwn rb ∗ ptsTo srcPtr dq bs ∗
        ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) c) ∗
        uninitSlots dstPtr (32 * c) 32 (16 - c) ∗ R) post := by
  rcases hrb with ⟨t0, t1, nz, v2, v3, v4, v5, rfl⟩
  rcases slice24_sublengths hbs c hc with ⟨hl0, hl1, hl2, hl3⟩
  have hfocus4 := ptsTo_focus_slice24_4 srcPtr dq bs hbs c hc
  have huninit := uninitSlots_step32 dstPtr c hc
  conv in regsOwn _ => dsimp only; rw [hv0, hv1, hv6]
  conv in ptsTo srcPtr dq bs => rw [hfocus4]
  conv in uninitSlots _ _ _ _ => rw [huninit]
  sym_kyber_seg encPkLoop1Atom encPkLoop1Atom_len encPkLoop1Atom_norel encPkLoop1Atom_align to 0x5c
  have hmerge_in := hfocus4.symm
  have hmerge_out := ptsTo_polyPairPrefixBytes_snoc32 dstPtr (deser12ModPairAt bs) c hc
  dsimp only [deser12ModPairAt, deser12RawPairAt,
    Ntt1024Deser12Base.deser12ModVec, Ntt1024Deser12Base.deser12RawVec] at hmerge_out
  sym_branch hbr
  · have hc15 : c < 15 := by
      by_contra hge; have h15 : c = 15 := by omega
      subst h15; exact Bool.false_ne_true (cmp512_bne_eq15.symm.trans hbr)
    conv in ptsTo (dstPtr + _) .full _ =>
      simp (config := { zetaDelta := true }) only [carbon_tbl1_eq, carbon_ushl8h_eq,
        mask_0x0fff_128_eq, carbon_cmhs8h_eq, mask_0xf2ff_128_eq, carbon_add8h_eq]
    sep_rw [hmerge_in]; sep_rw [hmerge_out]
    let_goal_rb rbNext
    have hnext := htaken hc15 rbNext ⟨rbNext.x9, rbNext.x10, rbNext.pstate,
      rbNext.simd.v2, rbNext.simd.v3, rbNext.simd.v4, rbNext.simd.v5, by
      dsimp +zetaDelta only [rbNext]
      rw [hv0, hv1, hv6, ← BitVec.ofNat_add (32 * c) 32,
          show 32 * c + 32 = 32 * (c + 1) by omega,
          show 24 * c + 24 = 24 * (c + 1) by omega]⟩
    refine Carbon.Reaches.mono_pre ?_ hnext; sep_perm
  · have hc15 : c = 15 := by
      by_contra hne; exact Bool.false_ne_true (hbr.symm.trans (cmp512_bne_lt15 (by omega)))
    conv in ptsTo (dstPtr + _) .full _ =>
      simp (config := { zetaDelta := true }) only [carbon_tbl1_eq, carbon_ushl8h_eq,
        mask_0x0fff_128_eq, carbon_cmhs8h_eq, mask_0xf2ff_128_eq, carbon_add8h_eq]
    sep_rw [hmerge_in]; sep_rw [hmerge_out]; subst hc15
    sep_rw [show uninitSlots dstPtr (32 * (15 + 1)) 32 (16 - (15 + 1)) = Carbon.emp from rfl]
    let_goal_rb rbNext
    have hnext := hdone rfl rbNext ⟨rbNext.x9, rbNext.x10, rbNext.pstate,
      rbNext.simd.v2, rbNext.simd.v3, rbNext.simd.v4, rbNext.simd.v5, by
      dsimp +zetaDelta only [rbNext]; rw [hv0, hv1, hv6]; rfl⟩
    refine Carbon.Reaches.mono_pre ?_ hnext; sep_perm

private theorem encPkLoop1_from (m : Nat) :
    ∀ {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement} {R : SepProp}
      {rb0 rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac}
      {bs : List (BitVec 8)} {post : BitVec 64 → SepProp},
      m < 16 → bs.length = 384 →
      rb0.simd.v0 = dup4x32 0xfffc0000#32 →
      rb0.simd.v1 = dup8x16 3329#16 →
      rb0.simd.v6 = 0x0b0a0a09080707060504040302010100#128 →
      (∃ t0 t1 nz v2 v3 v4 v5,
        rb = { rb0 with
          x8 := BitVec.ofNat 64 (32 * (15 - m)), x26 := dstPtr,
          x21 := srcPtr + BitVec.ofNat 64 (24 * (15 - m)),
          x9 := t0, x10 := t1, pstate := nz,
          simd := { rb0.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }) →
      (∀ rb' : MachineRegs,
        (∃ t0 t1 nz v2 v3 v4 v5,
          rb' = { rb0 with
            x8 := 0x200#64, x26 := dstPtr, x21 := srcPtr + 384#64,
            x9 := t0, x10 := t1, pstate := nz,
            simd := { rb0.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }) →
        Reaches onExit (plSub.atomAddr encPkLoop1Atom.id + 0x60#64)
          (CodeAtomLoaded encPkLoop1Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
            ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) 16) ∗ R) post) →
      Reaches onExit (plSub.atomAddr encPkLoop1Atom.id + 0#64)
        (CodeAtomLoaded encPkLoop1Atom plSub ∗ regsOwn rb ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) (15 - m)) ∗
          uninitSlots dstPtr (32 * (15 - m)) 32 (16 - (15 - m)) ∗ R) post := by
  induction m with
  | zero =>
    intro onExit plSub R rb0 rb srcPtr dstPtr dq bs post _hm hbs hv0 hv1 hv6 hrb hcont
    exact encPkLoop1_step 15 (by decide) hbs hv0 hv1 hv6 hrb
      (fun hlt => absurd hlt (by decide)) (fun _ => hcont)
  | succ m' ih =>
    intro onExit plSub R rb0 rb srcPtr dstPtr dq bs post hm hbs hv0 hv1 hv6 hrb hcont
    exact encPkLoop1_step (15 - (m' + 1)) (by omega) hbs hv0 hv1 hv6 hrb
      (fun _ rb' hrb' => by
        rw [show 15 - (m' + 1) + 1 = 15 - m' by omega] at hrb' ⊢
        exact ih (by omega) hbs hv0 hv1 hv6 hrb' hcont)
      (fun heq => by omega)

/-- `kyber_encapsulate` `+0x0478..+0x04d8`: 16-iteration mod-`3329` `deserialize_12` for `pk[1]`. -/
theorem enc_pk_mod_loop1_0478 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded kyberEncapsNeonAtom pl)
    {rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hbs : bs.length = 384)
    (hx8 : rb.x8 = 0#64) (hx26 : rb.x26 = dstPtr) (hx21 : rb.x21 = srcPtr)
    (hv0 : rb.simd.v0 = dup4x32 0xfffc0000#32) (hv1 : rb.simd.v1 = dup8x16 3329#16)
    (hv6 : rb.simd.v6 = 0x0b0a0a09080707060504040302010100#128)
    (hcont : ∀ (rb' : MachineRegs) (outBytes : List (BitVec 8)),
      (∃ t0 t1 nz v2 v3 v4 v5,
        rb' = { rb with
          x8 := 0x200#64, x26 := dstPtr, x21 := srcPtr + 384#64,
          x9 := t0, x10 := t1, pstate := nz,
          simd := { rb.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }) →
      outBytes.length = 512 →
      bytesToPoly16 outBytes = (byteDecodeMod 12 bs).map (BitVec.ofNat 16 ·) →
      PolyBounded16 3328 (bytesToPoly16 outBytes) →
      PolyRepresents (bytesToPoly16 outBytes) (byteDecodeMod 12 bs) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x04d8#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗ ptsTo dstPtr .full outBytes ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x0478#64)
      (ctx ∗ (regsOwn rb ∗ ptsTo srcPtr dq bs ∗ ptsToUninit dstPtr 512 ∗ R)) post := by
  have hsub : ctx ⊢ CodeAtomLoaded encPkLoop1Atom
      (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0478#64)) :=
    hcode.trans (codeAtomLoaded_subslice_noRelocs (len := 0x60) kyberEncapsNeonAtom_bytes_len (by decide +kernel))
  apply reaches_keep_ctx_subslice hsub
  nth_rw 1 [← shiftPl_addr_zero pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0478#64) encPkLoop1Atom]
  sep_rw [ptsToUninit512_init_pairs dstPtr (deser12ModPairAt bs)]
  have hloop := encPkLoop1_from 15 (onExit := onExit)
    (plSub := shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0478#64))
    (R := R ∗ ctx) (rb0 := rb) (rb := rb) (srcPtr := srcPtr) (dstPtr := dstPtr)
    (dq := dq) (bs := bs) (post := post) (by decide) hbs hv0 hv1 hv6
    ⟨rb.x9, rb.x10, rb.pstate, rb.simd.v2, rb.simd.v3, rb.simd.v4, rb.simd.v5, by
      dsimp only; rw [BitVec.add_zero, ← hx8, ← hx26, ← hx21]⟩
    (fun rb' hrb' => by
      apply reaches_drop_sub
      rw [shiftPl_addr_off pl kyberEncapsNeonAtom.id encPkLoop1Atom 0x0478 0x60 0x04d8 rfl]
      obtain ⟨hp_eq, hbnd, hrep⟩ := deser12ModPoly_spec (bs := bs) (by omega)
      have hlen_out : (polyPairPrefixBytes (deser12ModPairAt bs) 16).length = 512 := by
        rw [Ntt1024Deser12Base.polyPairPrefixBytes_length]
      refine Carbon.Reaches.mono_pre ?_
        (hcont rb' (polyPairPrefixBytes (deser12ModPairAt bs) 16) hrb' hlen_out hp_eq hbnd hrep)
      sep_perm)
  refine Carbon.Reaches.mono_pre ?_ hloop
  simp only [Nat.sub_self, Nat.mul_zero]; sep_perm

/-! ## 4. `enc` `pk[2]` Loop (`+0x0594..+0x05f4`, `src=x23, dst=x21, v0=3329, v1=sh, v6=tbl`) -/

private theorem encPkLoop2_step {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {R : SepProp} {rb0 rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (c : Nat) (hc : c < 16) (hbs : bs.length = 384)
    (hv0 : rb0.simd.v0 = dup8x16 3329#16)
    (hv1 : rb0.simd.v1 = dup4x32 0xfffc0000#32)
    (hv6 : rb0.simd.v6 = 0x0b0a0a09080707060504040302010100#128)
    (hrb : ∃ t0 t1 nz v2 v3 v4 v5,
      rb = { rb0 with
        x8 := BitVec.ofNat 64 (32 * c), x21 := dstPtr,
        x23 := srcPtr + BitVec.ofNat 64 (24 * c),
        x9 := t0, x10 := t1, pstate := nz,
        simd := { rb0.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } })
    (htaken : c < 15 → ∀ rb' : MachineRegs,
      (∃ t0 t1 nz v2 v3 v4 v5,
        rb' = { rb0 with
          x8 := BitVec.ofNat 64 (32 * (c + 1)), x21 := dstPtr,
          x23 := srcPtr + BitVec.ofNat 64 (24 * (c + 1)),
          x9 := t0, x10 := t1, pstate := nz,
          simd := { rb0.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }) →
      Reaches onExit (plSub.atomAddr encPkLoop2Atom.id + 0#64)
        (CodeAtomLoaded encPkLoop2Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) (c + 1)) ∗
          uninitSlots dstPtr (32 * (c + 1)) 32 (16 - (c + 1)) ∗ R) post)
    (hdone : c = 15 → ∀ rb' : MachineRegs,
      (∃ t0 t1 nz v2 v3 v4 v5,
        rb' = { rb0 with
          x8 := 0x200#64, x21 := dstPtr, x23 := srcPtr + 384#64,
          x9 := t0, x10 := t1, pstate := nz,
          simd := { rb0.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }) →
      Reaches onExit (plSub.atomAddr encPkLoop2Atom.id + 0x60#64)
        (CodeAtomLoaded encPkLoop2Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) 16) ∗ R) post) :
    Reaches onExit (plSub.atomAddr encPkLoop2Atom.id + 0#64)
      (CodeAtomLoaded encPkLoop2Atom plSub ∗ regsOwn rb ∗ ptsTo srcPtr dq bs ∗
        ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) c) ∗
        uninitSlots dstPtr (32 * c) 32 (16 - c) ∗ R) post := by
  rcases hrb with ⟨t0, t1, nz, v2, v3, v4, v5, rfl⟩
  rcases slice24_sublengths hbs c hc with ⟨hl0, hl1, hl2, hl3⟩
  have hfocus4 := ptsTo_focus_slice24_4 srcPtr dq bs hbs c hc
  have huninit := uninitSlots_step32 dstPtr c hc
  conv in regsOwn _ => dsimp only; rw [hv0, hv1, hv6]
  conv in ptsTo srcPtr dq bs => rw [hfocus4]
  conv in uninitSlots _ _ _ _ => rw [huninit]
  sym_kyber_seg encPkLoop2Atom encPkLoop2Atom_len encPkLoop2Atom_norel encPkLoop2Atom_align to 0x5c
  have hmerge_in := hfocus4.symm
  have hmerge_out := ptsTo_polyPairPrefixBytes_snoc32 dstPtr (deser12ModPairAt bs) c hc
  dsimp only [deser12ModPairAt, deser12RawPairAt,
    Ntt1024Deser12Base.deser12ModVec, Ntt1024Deser12Base.deser12RawVec] at hmerge_out
  sym_branch hbr
  · have hc15 : c < 15 := by
      by_contra hge; have h15 : c = 15 := by omega
      subst h15; exact Bool.false_ne_true (cmp512_bne_eq15.symm.trans hbr)
    conv in ptsTo (dstPtr + _) .full _ =>
      simp (config := { zetaDelta := true }) only [carbon_tbl1_eq, carbon_ushl8h_eq,
        mask_0x0fff_128_eq, carbon_cmhs8h_eq, mask_0xf2ff_128_eq, carbon_add8h_eq]
    sep_rw [hmerge_in]; sep_rw [hmerge_out]
    let_goal_rb rbNext
    have hnext := htaken hc15 rbNext ⟨rbNext.x9, rbNext.x10, rbNext.pstate,
      rbNext.simd.v2, rbNext.simd.v3, rbNext.simd.v4, rbNext.simd.v5, by
      dsimp +zetaDelta only [rbNext]
      rw [hv0, hv1, hv6, ← BitVec.ofNat_add (32 * c) 32,
          show 32 * c + 32 = 32 * (c + 1) by omega,
          show 24 * c + 24 = 24 * (c + 1) by omega]⟩
    refine Carbon.Reaches.mono_pre ?_ hnext; sep_perm
  · have hc15 : c = 15 := by
      by_contra hne; exact Bool.false_ne_true (hbr.symm.trans (cmp512_bne_lt15 (by omega)))
    conv in ptsTo (dstPtr + _) .full _ =>
      simp (config := { zetaDelta := true }) only [carbon_tbl1_eq, carbon_ushl8h_eq,
        mask_0x0fff_128_eq, carbon_cmhs8h_eq, mask_0xf2ff_128_eq, carbon_add8h_eq]
    sep_rw [hmerge_in]; sep_rw [hmerge_out]; subst hc15
    sep_rw [show uninitSlots dstPtr (32 * (15 + 1)) 32 (16 - (15 + 1)) = Carbon.emp from rfl]
    let_goal_rb rbNext
    have hnext := hdone rfl rbNext ⟨rbNext.x9, rbNext.x10, rbNext.pstate,
      rbNext.simd.v2, rbNext.simd.v3, rbNext.simd.v4, rbNext.simd.v5, by
      dsimp +zetaDelta only [rbNext]; rw [hv0, hv1, hv6]; rfl⟩
    refine Carbon.Reaches.mono_pre ?_ hnext; sep_perm

private theorem encPkLoop2_from (m : Nat) :
    ∀ {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement} {R : SepProp}
      {rb0 rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac}
      {bs : List (BitVec 8)} {post : BitVec 64 → SepProp},
      m < 16 → bs.length = 384 →
      rb0.simd.v0 = dup8x16 3329#16 →
      rb0.simd.v1 = dup4x32 0xfffc0000#32 →
      rb0.simd.v6 = 0x0b0a0a09080707060504040302010100#128 →
      (∃ t0 t1 nz v2 v3 v4 v5,
        rb = { rb0 with
          x8 := BitVec.ofNat 64 (32 * (15 - m)), x21 := dstPtr,
          x23 := srcPtr + BitVec.ofNat 64 (24 * (15 - m)),
          x9 := t0, x10 := t1, pstate := nz,
          simd := { rb0.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }) →
      (∀ rb' : MachineRegs,
        (∃ t0 t1 nz v2 v3 v4 v5,
          rb' = { rb0 with
            x8 := 0x200#64, x21 := dstPtr, x23 := srcPtr + 384#64,
            x9 := t0, x10 := t1, pstate := nz,
            simd := { rb0.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }) →
        Reaches onExit (plSub.atomAddr encPkLoop2Atom.id + 0x60#64)
          (CodeAtomLoaded encPkLoop2Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
            ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) 16) ∗ R) post) →
      Reaches onExit (plSub.atomAddr encPkLoop2Atom.id + 0#64)
        (CodeAtomLoaded encPkLoop2Atom plSub ∗ regsOwn rb ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) (15 - m)) ∗
          uninitSlots dstPtr (32 * (15 - m)) 32 (16 - (15 - m)) ∗ R) post := by
  induction m with
  | zero =>
    intro onExit plSub R rb0 rb srcPtr dstPtr dq bs post _hm hbs hv0 hv1 hv6 hrb hcont
    exact encPkLoop2_step 15 (by decide) hbs hv0 hv1 hv6 hrb
      (fun hlt => absurd hlt (by decide)) (fun _ => hcont)
  | succ m' ih =>
    intro onExit plSub R rb0 rb srcPtr dstPtr dq bs post hm hbs hv0 hv1 hv6 hrb hcont
    exact encPkLoop2_step (15 - (m' + 1)) (by omega) hbs hv0 hv1 hv6 hrb
      (fun _ rb' hrb' => by
        rw [show 15 - (m' + 1) + 1 = 15 - m' by omega] at hrb' ⊢
        exact ih (by omega) hbs hv0 hv1 hv6 hrb' hcont)
      (fun heq => by omega)

/-- `kyber_encapsulate` `+0x0594..+0x05f4`: 16-iteration mod-`3329` `deserialize_12` for `pk[2]`. -/
theorem enc_pk_mod_loop2_0594 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded kyberEncapsNeonAtom pl)
    {rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hbs : bs.length = 384)
    (hx8 : rb.x8 = 0#64) (hx21 : rb.x21 = dstPtr) (hx23 : rb.x23 = srcPtr)
    (hv0 : rb.simd.v0 = dup8x16 3329#16) (hv1 : rb.simd.v1 = dup4x32 0xfffc0000#32)
    (hv6 : rb.simd.v6 = 0x0b0a0a09080707060504040302010100#128)
    (hcont : ∀ (rb' : MachineRegs) (outBytes : List (BitVec 8)),
      (∃ t0 t1 nz v2 v3 v4 v5,
        rb' = { rb with
          x8 := 0x200#64, x21 := dstPtr, x23 := srcPtr + 384#64,
          x9 := t0, x10 := t1, pstate := nz,
          simd := { rb.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }) →
      outBytes.length = 512 →
      bytesToPoly16 outBytes = (byteDecodeMod 12 bs).map (BitVec.ofNat 16 ·) →
      PolyBounded16 3328 (bytesToPoly16 outBytes) →
      PolyRepresents (bytesToPoly16 outBytes) (byteDecodeMod 12 bs) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x05f4#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗ ptsTo dstPtr .full outBytes ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x0594#64)
      (ctx ∗ (regsOwn rb ∗ ptsTo srcPtr dq bs ∗ ptsToUninit dstPtr 512 ∗ R)) post := by
  have hsub : ctx ⊢ CodeAtomLoaded encPkLoop2Atom
      (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0594#64)) :=
    hcode.trans (codeAtomLoaded_subslice_noRelocs (len := 0x60) kyberEncapsNeonAtom_bytes_len (by decide +kernel))
  apply reaches_keep_ctx_subslice hsub
  nth_rw 1 [← shiftPl_addr_zero pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0594#64) encPkLoop2Atom]
  sep_rw [ptsToUninit512_init_pairs dstPtr (deser12ModPairAt bs)]
  have hloop := encPkLoop2_from 15 (onExit := onExit)
    (plSub := shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0594#64))
    (R := R ∗ ctx) (rb0 := rb) (rb := rb) (srcPtr := srcPtr) (dstPtr := dstPtr)
    (dq := dq) (bs := bs) (post := post) (by decide) hbs hv0 hv1 hv6
    ⟨rb.x9, rb.x10, rb.pstate, rb.simd.v2, rb.simd.v3, rb.simd.v4, rb.simd.v5, by
      dsimp only; rw [BitVec.add_zero, ← hx8, ← hx21, ← hx23]⟩
    (fun rb' hrb' => by
      apply reaches_drop_sub
      rw [shiftPl_addr_off pl kyberEncapsNeonAtom.id encPkLoop2Atom 0x0594 0x60 0x05f4 rfl]
      obtain ⟨hp_eq, hbnd, hrep⟩ := deser12ModPoly_spec (bs := bs) (by omega)
      have hlen_out : (polyPairPrefixBytes (deser12ModPairAt bs) 16).length = 512 := by
        rw [Ntt1024Deser12Base.polyPairPrefixBytes_length]
      refine Carbon.Reaches.mono_pre ?_
        (hcont rb' (polyPairPrefixBytes (deser12ModPairAt bs) 16) hrb' hlen_out hp_eq hbnd hrep)
      sep_perm)
  refine Carbon.Reaches.mono_pre ?_ hloop
  simp only [Nat.sub_self, Nat.mul_zero]; sep_perm

/-! ## 5. `enc` `pk[3]` Loop (`+0x06ac..+0x070c`, `src=x19, dst=x21, v0=3329, v1=sh, v6=tbl`) -/

private theorem encPkLoop3_step {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {R : SepProp} {rb0 rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (c : Nat) (hc : c < 16) (hbs : bs.length = 384)
    (hv0 : rb0.simd.v0 = dup8x16 3329#16)
    (hv1 : rb0.simd.v1 = dup4x32 0xfffc0000#32)
    (hv6 : rb0.simd.v6 = 0x0b0a0a09080707060504040302010100#128)
    (hrb : ∃ t0 t1 nz v2 v3 v4 v5,
      rb = { rb0 with
        x8 := BitVec.ofNat 64 (32 * c), x21 := dstPtr,
        x19 := srcPtr + BitVec.ofNat 64 (24 * c),
        x9 := t0, x10 := t1, pstate := nz,
        simd := { rb0.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } })
    (htaken : c < 15 → ∀ rb' : MachineRegs,
      (∃ t0 t1 nz v2 v3 v4 v5,
        rb' = { rb0 with
          x8 := BitVec.ofNat 64 (32 * (c + 1)), x21 := dstPtr,
          x19 := srcPtr + BitVec.ofNat 64 (24 * (c + 1)),
          x9 := t0, x10 := t1, pstate := nz,
          simd := { rb0.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }) →
      Reaches onExit (plSub.atomAddr encPkLoop3Atom.id + 0#64)
        (CodeAtomLoaded encPkLoop3Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) (c + 1)) ∗
          uninitSlots dstPtr (32 * (c + 1)) 32 (16 - (c + 1)) ∗ R) post)
    (hdone : c = 15 → ∀ rb' : MachineRegs,
      (∃ t0 t1 nz v2 v3 v4 v5,
        rb' = { rb0 with
          x8 := 0x200#64, x21 := dstPtr, x19 := srcPtr + 384#64,
          x9 := t0, x10 := t1, pstate := nz,
          simd := { rb0.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }) →
      Reaches onExit (plSub.atomAddr encPkLoop3Atom.id + 0x60#64)
        (CodeAtomLoaded encPkLoop3Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) 16) ∗ R) post) :
    Reaches onExit (plSub.atomAddr encPkLoop3Atom.id + 0#64)
      (CodeAtomLoaded encPkLoop3Atom plSub ∗ regsOwn rb ∗ ptsTo srcPtr dq bs ∗
        ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) c) ∗
        uninitSlots dstPtr (32 * c) 32 (16 - c) ∗ R) post := by
  rcases hrb with ⟨t0, t1, nz, v2, v3, v4, v5, rfl⟩
  rcases slice24_sublengths hbs c hc with ⟨hl0, hl1, hl2, hl3⟩
  have hfocus4 := ptsTo_focus_slice24_4 srcPtr dq bs hbs c hc
  have huninit := uninitSlots_step32 dstPtr c hc
  conv in regsOwn _ => dsimp only; rw [hv0, hv1, hv6]
  conv in ptsTo srcPtr dq bs => rw [hfocus4]
  conv in uninitSlots _ _ _ _ => rw [huninit]
  sym_kyber_seg encPkLoop3Atom encPkLoop3Atom_len encPkLoop3Atom_norel encPkLoop3Atom_align to 0x5c
  have hmerge_in := hfocus4.symm
  have hmerge_out := ptsTo_polyPairPrefixBytes_snoc32 dstPtr (deser12ModPairAt bs) c hc
  dsimp only [deser12ModPairAt, deser12RawPairAt,
    Ntt1024Deser12Base.deser12ModVec, Ntt1024Deser12Base.deser12RawVec] at hmerge_out
  sym_branch hbr
  · have hc15 : c < 15 := by
      by_contra hge; have h15 : c = 15 := by omega
      subst h15; exact Bool.false_ne_true (cmp512_bne_eq15.symm.trans hbr)
    conv in ptsTo (dstPtr + _) .full _ =>
      simp (config := { zetaDelta := true }) only [carbon_tbl1_eq, carbon_ushl8h_eq,
        mask_0x0fff_128_eq, carbon_cmhs8h_eq, mask_0xf2ff_128_eq, carbon_add8h_eq]
    sep_rw [hmerge_in]; sep_rw [hmerge_out]
    let_goal_rb rbNext
    have hnext := htaken hc15 rbNext ⟨rbNext.x9, rbNext.x10, rbNext.pstate,
      rbNext.simd.v2, rbNext.simd.v3, rbNext.simd.v4, rbNext.simd.v5, by
      dsimp +zetaDelta only [rbNext]
      rw [hv0, hv1, hv6, ← BitVec.ofNat_add (32 * c) 32,
          show 32 * c + 32 = 32 * (c + 1) by omega,
          show 24 * c + 24 = 24 * (c + 1) by omega]⟩
    refine Carbon.Reaches.mono_pre ?_ hnext; sep_perm
  · have hc15 : c = 15 := by
      by_contra hne; exact Bool.false_ne_true (hbr.symm.trans (cmp512_bne_lt15 (by omega)))
    conv in ptsTo (dstPtr + _) .full _ =>
      simp (config := { zetaDelta := true }) only [carbon_tbl1_eq, carbon_ushl8h_eq,
        mask_0x0fff_128_eq, carbon_cmhs8h_eq, mask_0xf2ff_128_eq, carbon_add8h_eq]
    sep_rw [hmerge_in]; sep_rw [hmerge_out]; subst hc15
    sep_rw [show uninitSlots dstPtr (32 * (15 + 1)) 32 (16 - (15 + 1)) = Carbon.emp from rfl]
    let_goal_rb rbNext
    have hnext := hdone rfl rbNext ⟨rbNext.x9, rbNext.x10, rbNext.pstate,
      rbNext.simd.v2, rbNext.simd.v3, rbNext.simd.v4, rbNext.simd.v5, by
      dsimp +zetaDelta only [rbNext]; rw [hv0, hv1, hv6]; rfl⟩
    refine Carbon.Reaches.mono_pre ?_ hnext; sep_perm

private theorem encPkLoop3_from (m : Nat) :
    ∀ {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement} {R : SepProp}
      {rb0 rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac}
      {bs : List (BitVec 8)} {post : BitVec 64 → SepProp},
      m < 16 → bs.length = 384 →
      rb0.simd.v0 = dup8x16 3329#16 →
      rb0.simd.v1 = dup4x32 0xfffc0000#32 →
      rb0.simd.v6 = 0x0b0a0a09080707060504040302010100#128 →
      (∃ t0 t1 nz v2 v3 v4 v5,
        rb = { rb0 with
          x8 := BitVec.ofNat 64 (32 * (15 - m)), x21 := dstPtr,
          x19 := srcPtr + BitVec.ofNat 64 (24 * (15 - m)),
          x9 := t0, x10 := t1, pstate := nz,
          simd := { rb0.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }) →
      (∀ rb' : MachineRegs,
        (∃ t0 t1 nz v2 v3 v4 v5,
          rb' = { rb0 with
            x8 := 0x200#64, x21 := dstPtr, x19 := srcPtr + 384#64,
            x9 := t0, x10 := t1, pstate := nz,
            simd := { rb0.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }) →
        Reaches onExit (plSub.atomAddr encPkLoop3Atom.id + 0x60#64)
          (CodeAtomLoaded encPkLoop3Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
            ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) 16) ∗ R) post) →
      Reaches onExit (plSub.atomAddr encPkLoop3Atom.id + 0#64)
        (CodeAtomLoaded encPkLoop3Atom plSub ∗ regsOwn rb ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) (15 - m)) ∗
          uninitSlots dstPtr (32 * (15 - m)) 32 (16 - (15 - m)) ∗ R) post := by
  induction m with
  | zero =>
    intro onExit plSub R rb0 rb srcPtr dstPtr dq bs post _hm hbs hv0 hv1 hv6 hrb hcont
    exact encPkLoop3_step 15 (by decide) hbs hv0 hv1 hv6 hrb
      (fun hlt => absurd hlt (by decide)) (fun _ => hcont)
  | succ m' ih =>
    intro onExit plSub R rb0 rb srcPtr dstPtr dq bs post hm hbs hv0 hv1 hv6 hrb hcont
    exact encPkLoop3_step (15 - (m' + 1)) (by omega) hbs hv0 hv1 hv6 hrb
      (fun _ rb' hrb' => by
        rw [show 15 - (m' + 1) + 1 = 15 - m' by omega] at hrb' ⊢
        exact ih (by omega) hbs hv0 hv1 hv6 hrb' hcont)
      (fun heq => by omega)

/-- `kyber_encapsulate` `+0x06ac..+0x070c`: 16-iteration mod-`3329` `deserialize_12` for `pk[3]`. -/
theorem enc_pk_mod_loop3_06ac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded kyberEncapsNeonAtom pl)
    {rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hbs : bs.length = 384)
    (hx8 : rb.x8 = 0#64) (hx21 : rb.x21 = dstPtr) (hx19 : rb.x19 = srcPtr)
    (hv0 : rb.simd.v0 = dup8x16 3329#16) (hv1 : rb.simd.v1 = dup4x32 0xfffc0000#32)
    (hv6 : rb.simd.v6 = 0x0b0a0a09080707060504040302010100#128)
    (hcont : ∀ (rb' : MachineRegs) (outBytes : List (BitVec 8)),
      (∃ t0 t1 nz v2 v3 v4 v5,
        rb' = { rb with
          x8 := 0x200#64, x21 := dstPtr, x19 := srcPtr + 384#64,
          x9 := t0, x10 := t1, pstate := nz,
          simd := { rb.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }) →
      outBytes.length = 512 →
      bytesToPoly16 outBytes = (byteDecodeMod 12 bs).map (BitVec.ofNat 16 ·) →
      PolyBounded16 3328 (bytesToPoly16 outBytes) →
      PolyRepresents (bytesToPoly16 outBytes) (byteDecodeMod 12 bs) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x070c#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗ ptsTo dstPtr .full outBytes ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x06ac#64)
      (ctx ∗ (regsOwn rb ∗ ptsTo srcPtr dq bs ∗ ptsToUninit dstPtr 512 ∗ R)) post := by
  have hsub : ctx ⊢ CodeAtomLoaded encPkLoop3Atom
      (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x06ac#64)) :=
    hcode.trans (codeAtomLoaded_subslice_noRelocs (len := 0x60) kyberEncapsNeonAtom_bytes_len (by decide +kernel))
  apply reaches_keep_ctx_subslice hsub
  nth_rw 1 [← shiftPl_addr_zero pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x06ac#64) encPkLoop3Atom]
  sep_rw [ptsToUninit512_init_pairs dstPtr (deser12ModPairAt bs)]
  have hloop := encPkLoop3_from 15 (onExit := onExit)
    (plSub := shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x06ac#64))
    (R := R ∗ ctx) (rb0 := rb) (rb := rb) (srcPtr := srcPtr) (dstPtr := dstPtr)
    (dq := dq) (bs := bs) (post := post) (by decide) hbs hv0 hv1 hv6
    ⟨rb.x9, rb.x10, rb.pstate, rb.simd.v2, rb.simd.v3, rb.simd.v4, rb.simd.v5, by
      dsimp only; rw [BitVec.add_zero, ← hx8, ← hx21, ← hx19]⟩
    (fun rb' hrb' => by
      apply reaches_drop_sub
      rw [shiftPl_addr_off pl kyberEncapsNeonAtom.id encPkLoop3Atom 0x06ac 0x60 0x070c rfl]
      obtain ⟨hp_eq, hbnd, hrep⟩ := deser12ModPoly_spec (bs := bs) (by omega)
      have hlen_out : (polyPairPrefixBytes (deser12ModPairAt bs) 16).length = 512 := by
        rw [Ntt1024Deser12Base.polyPairPrefixBytes_length]
      refine Carbon.Reaches.mono_pre ?_
        (hcont rb' (polyPairPrefixBytes (deser12ModPairAt bs) 16) hrb' hlen_out hp_eq hbnd hrep)
      sep_perm)
  refine Carbon.Reaches.mono_pre ?_ hloop
  simp only [Nat.sub_self, Nat.mul_zero]; sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Enc
