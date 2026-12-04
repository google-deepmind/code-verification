/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0

/-!
# Encaps Inline `Keccak-f[1600]` Loops `encK0..encK1` (`KyberSampleKeccak1`)

Proves 24-round inline dual-lane NEON `Keccak-f[1600]` loops (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak1

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp MachineRegs Reaches regsOwn ptsTo ptsToUninit)
open Carbon.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakRoundConstants keccakF1600Round keccakF1600
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccakRcAtom dualLane
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0a (
  hwRoundLane_0 hwRoundLane_1 hwRoundLane_2 hwRoundLane_3 hwRoundLane_4 hwRoundLane_5 hwRoundLane_6 hwRoundLane_7 hwRoundLane_8 hwRoundLane_9 hwRoundLane_10 hwRoundLane_11 hwRoundLane_12 hwRoundLane_13 hwRoundLane_14 hwRoundLane_15 hwRoundLane_16 hwRoundLane_17 hwRoundLane_18 hwRoundLane_19 hwRoundLane_20 hwRoundLane_21 hwRoundLane_22 hwRoundLane_23 hwRoundLane_24
  keccakRoundsFrom keccakRoundsFrom_zero keccakRoundsFrom_23 keccakRoundsFrom_step
  bne_8r_ne_0xc0
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0 (
  step_seg_keccakRc_ld1r bv64_ofNat_8r_add8
  bind_regs_code3 finish_round_regs reaches_uninit16_at reaches_rw_sp_lane
)

attribute [local irreducible] keccakF1600 keccakF1600Round

@[expose] def encK0Atom : CodeAtom :=
  subAtom 1010 (slice_atom_bytes% kyberEncapsNeonAtom 0x88c 0x318)
theorem encK0Atom_len : encK0Atom.bytes.length = 0x318 := by decide +kernel
theorem encK0Atom_norel : encK0Atom.relocs = [] := rfl
theorem encK0Atom_align : Nat.max encK0Atom.align 4 % 4 = 0 := rfl

set_option maxRecDepth 2000 in
theorem encK0Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded encK0Atom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x88c#64)) := by
  rw [show encK0Atom = subAtom 1010 encK0Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x88c) (len := 0x318)
    kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl

@[expose] def encK0Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x690#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsToUninit (sp + 0x610#64) 16 ∗
  ptsToUninit (sp + 0x620#64) 16 ∗
  ptsToUninit (sp + 0x630#64) 16 ∗
  ptsToUninit (sp + 0x640#64) 16 ∗
  ptsToUninit (sp + 0x6a0#64) 16 ∗
  ptsToUninit (sp + 0x6b0#64) 16 ∗
  ptsToUninit (sp + 0x6c0#64) 16 ∗
  ptsToUninit (sp + 0x830#64) 16 ∗
  ptsToUninit (sp + 0x9a0#64) 16

@[expose] def encK0ExitMem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x610#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x620#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  ptsTo (sp + 0x690#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x830#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsToUninit (sp + 0x630#64) 16 ∗
  ptsToUninit (sp + 0x640#64) 16 ∗
  ptsToUninit (sp + 0x6a0#64) 16 ∗
  ptsToUninit (sp + 0x6b0#64) 16 ∗
  ptsToUninit (sp + 0x6c0#64) 16 ∗
  ptsToUninit (sp + 0x9a0#64) 16

@[expose] def encK0VState (rb : MachineRegs) (s0 s1 : KeccakState) : Prop :=
  rb.simd.v0 = dualLane s0 s1 0 ∧
  rb.simd.v24 = dualLane s0 s1 1 ∧
  rb.simd.v29 = dualLane s0 s1 2 ∧
  rb.simd.v5 = dualLane s0 s1 3 ∧
  rb.simd.v14 = dualLane s0 s1 4 ∧
  rb.simd.v19 = dualLane s0 s1 5 ∧
  rb.simd.v23 = dualLane s0 s1 6 ∧
  rb.simd.v12 = dualLane s0 s1 8 ∧
  rb.simd.v11 = dualLane s0 s1 9 ∧
  rb.simd.v21 = dualLane s0 s1 10 ∧
  rb.simd.v22 = dualLane s0 s1 11 ∧
  rb.simd.v27 = dualLane s0 s1 12 ∧
  rb.simd.v9 = dualLane s0 s1 13 ∧
  rb.simd.v15 = dualLane s0 s1 14 ∧
  rb.simd.v13 = dualLane s0 s1 15 ∧
  rb.simd.v31 = dualLane s0 s1 16 ∧
  rb.simd.v30 = dualLane s0 s1 17 ∧
  rb.simd.v26 = dualLane s0 s1 18 ∧
  rb.simd.v7 = dualLane s0 s1 19 ∧
  rb.simd.v25 = dualLane s0 s1 20 ∧
  rb.simd.v28 = dualLane s0 s1 21 ∧
  rb.simd.v8 = dualLane s0 s1 22 ∧
  rb.simd.v17 = dualLane s0 s1 23 ∧
  rb.simd.v20 = dualLane s0 s1 24

@[expose] def encK0Keep (rb rb' : MachineRegs) : Prop :=
  rb'.x0 = rb.x0 ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧ rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧ rb'.x10 = rb.x10 ∧ rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧ rb'.x13 = rb.x13 ∧ rb'.x14 = rb.x14 ∧ rb'.x15 = rb.x15 ∧ rb'.x16 = rb.x16 ∧ rb'.x17 = rb.x17 ∧ rb'.x18 = rb.x18 ∧ rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧ rb'.sp = rb.sp ∧ rb'.fpsr = rb.fpsr

theorem encK0Keep_refl (rb : MachineRegs) : encK0Keep rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem encK0Keep_trans {a b c : MachineRegs} (h1 : encK0Keep a b) (h2 : encK0Keep b c) :
    encK0Keep a c := by
  rcases h1 with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30⟩
  rcases h2 with ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30⟩
  exact ⟨f0.trans e0, f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, f5.trans e5, f6.trans e6, f7.trans e7, f8.trans e8, f9.trans e9, f10.trans e10, f11.trans e11, f12.trans e12, f13.trans e13, f14.trans e14, f15.trans e15, f16.trans e16, f17.trans e17, f18.trans e18, f19.trans e19, f20.trans e20, f21.trans e21, f22.trans e22, f23.trans e23, f24.trans e24, f25.trans e25, f26.trans e26, f27.trans e27, f28.trans e28, f29.trans e29, f30.trans e30⟩

set_option maxHeartbeats 400000 in
private theorem encK0_round_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x9b0 ≤ 2 ^ 64)
    {r : Nat} (hr : r < 24) (s0 s1 : KeccakState)
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x21 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = BitVec.ofNat 64 (8 * r)) (hv : encK0VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, encK0Keep rb rb' →
      let rc := keccakRoundConstants.getD r 0#64
      let s0' := keccakF1600Round s0 rc
      let s1' := keccakF1600Round s1 rc
      rb'.x8 = BitVec.ofNat 64 (8 * (r + 1)) →
      rb'.pstate = Carbon.subPState (BitVec.ofNat 64 (8 * (r + 1))) 0xc0#64 →
      encK0VState rb' s0' s1' →
      Reaches onExit (pl.atomAddr encK0Atom.id + 0x314#64)
        (CodeAtomLoaded encK0Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          encK0ExitMem sp s0' s1' ∗ R) post) :
    Reaches onExit (pl.atomAddr encK0Atom.id)
      (CodeAtomLoaded encK0Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        encK0Mem sp s0 s1 ∗ R) post := by
  rcases hv with ⟨hv0, hv24, hv29, hv5, hv14, hv19, hv23, hv12, hv11, hv21, hv22, hv27, hv9, hv15, hv13, hv31, hv30, hv26, hv7, hv25, hv28, hv8, hv17, hv20⟩
  have hsp_orig : rb.sp = sp := hsp
  have hrc_orig : rb.x21 = pl.atomAddr keccakRcAtom.id := hrc
  have hrb : rb = { rb with sp := sp, x21 := pl.atomAddr keccakRcAtom.id, x8 := BitVec.ofNat 64 (8 * r), simd := { rb.simd with v0 := dualLane s0 s1 0, v24 := dualLane s0 s1 1, v29 := dualLane s0 s1 2, v5 := dualLane s0 s1 3, v14 := dualLane s0 s1 4, v19 := dualLane s0 s1 5, v23 := dualLane s0 s1 6, v12 := dualLane s0 s1 8, v11 := dualLane s0 s1 9, v21 := dualLane s0 s1 10, v22 := dualLane s0 s1 11, v27 := dualLane s0 s1 12, v9 := dualLane s0 s1 13, v15 := dualLane s0 s1 14, v13 := dualLane s0 s1 15, v31 := dualLane s0 s1 16, v30 := dualLane s0 s1 17, v26 := dualLane s0 s1 18, v7 := dualLane s0 s1 19, v25 := dualLane s0 s1 20, v28 := dualLane s0 s1 21, v8 := dualLane s0 s1 22, v17 := dualLane s0 s1 23, v20 := dualLane s0 s1 24 } } := by
    cases rb; rename_i x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp_ pstate fpsr simd
    cases simd; dsimp only at *
    subst hsp hrc hcnt hv0 hv24 hv29 hv5 hv14 hv19 hv23 hv12 hv11 hv21 hv22 hv27 hv9 hv15 hv13 hv31 hv30 hv26 hv7 hv25 hv28 hv8 hv17 hv20; rfl
  rw [hrb]; clear hrb
  let _ := hspBnd
  unfold encK0Mem
  sym_keccak_seg encK0Atom encK0Atom_len encK0Atom_norel encK0Atom_align hsp16 to 0x298
  apply step_seg_keccakRc_ld1r encK0Atom_len encK0Atom_norel encK0Atom_align
    (by decide) (by decide) rfl
    (rnBits := 9#5) (rm := 0#5) (vt := 4#5) (by decide +kernel) hr rfl
  sym_keccak_seg encK0Atom encK0Atom_len encK0Atom_norel encK0Atom_align hsp16 to 0x314
  apply bind_regs_code3; intro rbFin hrbFin
  apply reaches_uninit16_at (sp + 0x630#64)
  apply reaches_uninit16_at (sp + 0x640#64)
  apply reaches_uninit16_at (sp + 0x6a0#64)
  apply reaches_uninit16_at (sp + 0x6b0#64)
  apply reaches_uninit16_at (sp + 0x6c0#64)
  apply reaches_uninit16_at (sp + 0x9a0#64)
  apply reaches_rw_sp_lane (sp + 0x610#64) _ (hwRoundLane_1 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x620#64) _ (hwRoundLane_2 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x690#64) _ (hwRoundLane_7 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x830#64) _ (hwRoundLane_3 s0 s1 (keccakRoundConstants.getD r 0#64))
  refine finish_round_regs ?_ (hcont rbFin ?_ ?_ ?_ ?_)
  · unfold encK0ExitMem; sep_perm
  · rw [hrbFin]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by symm; exact hrc_orig), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by symm; exact hsp_orig), rfl⟩
  · rw [hrbFin]; dsimp only; rw [bv64_ofNat_8r_add8]
  · rw [hrbFin]; dsimp only; rw [bv64_ofNat_8r_add8]
  · rw [hrbFin]; exact ⟨hwRoundLane_0 s0 s1 _, hwRoundLane_1 s0 s1 _, hwRoundLane_2 s0 s1 _, hwRoundLane_3 s0 s1 _, hwRoundLane_4 s0 s1 _, hwRoundLane_5 s0 s1 _, hwRoundLane_6 s0 s1 _, hwRoundLane_8 s0 s1 _, hwRoundLane_9 s0 s1 _, hwRoundLane_10 s0 s1 _, hwRoundLane_11 s0 s1 _, hwRoundLane_12 s0 s1 _, hwRoundLane_13 s0 s1 _, hwRoundLane_14 s0 s1 _, hwRoundLane_15 s0 s1 _, hwRoundLane_16 s0 s1 _, hwRoundLane_17 s0 s1 _, hwRoundLane_18 s0 s1 _, hwRoundLane_19 s0 s1 _, hwRoundLane_20 s0 s1 _, hwRoundLane_21 s0 s1 _, hwRoundLane_22 s0 s1 _, hwRoundLane_23 s0 s1 _, hwRoundLane_24 s0 s1 _⟩

private theorem encK0_rounds_from {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x9b0 ≤ 2 ^ 64) :
    ∀ (rem : Nat), rem ≤ 23 →
      ∀ (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
        rb.sp = sp → rb.x21 = pl.atomAddr keccakRcAtom.id →
        rb.x8 = BitVec.ofNat 64 (8 * (23 - rem)) → encK0VState rb s0 s1 →
        (∀ rb' : MachineRegs, encK0Keep rb rb' →
          let s0F := keccakRoundsFrom (23 - rem) s0
          let s1F := keccakRoundsFrom (23 - rem) s1
          rb'.x8 = 0xc0#64 → encK0VState rb' s0F s1F →
          Reaches onExit (pl.atomAddr encK0Atom.id + 0x318#64)
            (CodeAtomLoaded encK0Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
              encK0ExitMem sp s0F s1F ∗ R) post) →
        Reaches onExit (pl.atomAddr encK0Atom.id)
          (CodeAtomLoaded encK0Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
            encK0Mem sp s0 s1 ∗ R) post := by
  intro rem; induction rem with
  | zero =>
    intro _ s0 s1 rb R post hsp hrc hcnt hv hcont
    have hr23 : (23 - 0 : Nat) = 23 := rfl
    rw [hr23] at hcnt hcont; dsimp only at hcont
    rw [keccakRoundsFrom_23, keccakRoundsFrom_23] at hcont
    exact encK0_round_ok hsp16 hspBnd (r := 23) (by omega) s0 s1 hsp hrc hcnt hv
      (fun rb1 hk1 hcnt1 hpst1 hv1 => by
        have hv1' := hv1
        have hrb1 : rb1 = { rb1 with x8 := 0xc0#64, pstate := Carbon.subPState 0xc0#64 0xc0#64 } := by
          cases rb1; dsimp only at *; subst hcnt1 hpst1; rfl
        rw [hrb1]; clear hrb1
        sym_branch hne
        refine bind_regs_code3 fun rb' hrb' => Carbon.Reaches.mono_pre ?_
          (hcont rb'
            (encK0Keep_trans hk1 (by rw [hrb']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
            (by rw [hrb'])
            (by
              have hsimd : rb'.simd = rb1.simd := by rw [hrb']
              unfold encK0VState at hv1' ⊢; rwa [hsimd]))
        sep_perm)
  | succ rem' ih =>
    intro hrem s0 s1 rb R post hsp hrc hcnt hv hcont
    let r := 23 - (rem' + 1)
    have hr_lt : r < 23 := by omega
    have hr_succ : 23 - rem' = r + 1 := by omega
    dsimp only at hcont
    rw [show 23 - (rem' + 1) = r from rfl, keccakRoundsFrom_step hr_lt, keccakRoundsFrom_step hr_lt] at hcont
    exact encK0_round_ok hsp16 hspBnd (r := r) (by omega) s0 s1 hsp hrc hcnt hv
      (fun rb1 hk1 hcnt1 hpst1 hv1 => by
        have hk1_cp := hk1; have hv1' := hv1
        rcases hk1_cp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrc1, _, _, _, _, _, _, _, _, _, hsp1, _⟩
        have hrb1 : rb1 = { rb1 with x8 := BitVec.ofNat 64 (8 * (r + 1)), pstate := Carbon.subPState (BitVec.ofNat 64 (8 * (r + 1))) 0xc0#64 } := by
          cases rb1; dsimp only at *; subst hcnt1 hpst1; rfl
        rw [hrb1]; clear hrb1
        sym_branch hne
        · refine bind_regs_code3 fun rb2 hrb2 => ?_
          unfold encK0ExitMem; simp only [Carbon.sepConj_assoc]
          apply reaches_uninit16_at (sp + 0x610#64)
          apply reaches_uninit16_at (sp + 0x620#64)
          apply reaches_uninit16_at (sp + 0x830#64)
          have hstep := ih (by omega)
            (keccakF1600Round s0 (keccakRoundConstants.getD r 0#64))
            (keccakF1600Round s1 (keccakRoundConstants.getD r 0#64))
            (rb := rb2) (R := R) (post := post)
            (by rw [hrb2]; exact hsp1.trans hsp) (by rw [hrb2]; exact hrc1.trans hrc)
            (by rw [hrb2]; dsimp only; rw [hr_succ])
            (by
              have hsimd : rb2.simd = rb1.simd := by rw [hrb2]
              unfold encK0VState at hv1' ⊢; rwa [hsimd])
            (fun rb' hk' hcnt' hv' => by
              rw [hr_succ] at hv' ⊢
              exact hcont rb' (encK0Keep_trans hk1 (encK0Keep_trans (by rw [hrb2]; exact encK0Keep_refl _) hk')) hcnt' hv')
          rw [BitVec.add_zero]; exact Carbon.Reaches.mono_pre (by unfold encK0Mem; sep_perm) hstep
        · exfalso; exact bne_8r_ne_0xc0 hr_lt hne)

theorem encK0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x9b0 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x21 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = 0#64) (hv : encK0VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, encK0Keep rb rb' →
      rb'.x8 = 0xc0#64 →
      encK0VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr encK0Atom.id + 0x318#64)
        (CodeAtomLoaded encK0Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          encK0ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr encK0Atom.id)
      (CodeAtomLoaded encK0Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        encK0Mem sp s0 s1 ∗ R) post := by
  exact encK0_rounds_from hsp16 hspBnd 23 (by omega) s0 s1 hsp hrc hcnt hv
    (fun rb' hk' hcnt' hv' => by
      rw [show (23 - 23 : Nat) = 0 from rfl, keccakRoundsFrom_zero, keccakRoundsFrom_zero] at hv' ⊢
      exact hcont rb' hk' hcnt' hv')

@[expose] def encK1Atom : CodeAtom :=
  subAtom 1011 (slice_atom_bytes% kyberEncapsNeonAtom 0xc68 0x2fc)
theorem encK1Atom_len : encK1Atom.bytes.length = 0x2fc := by decide +kernel
theorem encK1Atom_norel : encK1Atom.relocs = [] := rfl
theorem encK1Atom_align : Nat.max encK1Atom.align 4 % 4 = 0 := rfl

set_option maxRecDepth 2000 in
theorem encK1Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded encK1Atom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0xc68#64)) := by
  rw [show encK1Atom = subAtom 1011 encK1Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0xc68) (len := 0x2fc)
    kyberEncapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl

@[expose] def encK1Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x5e0#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x600#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x5d0#64) 16 ∗
  ptsToUninit (sp + 0x5f0#64) 16 ∗
  ptsToUninit (sp + 0x670#64) 16 ∗
  ptsToUninit (sp + 0x680#64) 16 ∗
  ptsToUninit (sp + 0x810#64) 16 ∗
  ptsToUninit (sp + 0x940#64) 16 ∗
  ptsToUninit (sp + 0x9a0#64) 16

@[expose] def encK1ExitMem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x5d0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x5e0#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x600#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x5f0#64) 16 ∗
  ptsToUninit (sp + 0x670#64) 16 ∗
  ptsToUninit (sp + 0x680#64) 16 ∗
  ptsToUninit (sp + 0x810#64) 16 ∗
  ptsToUninit (sp + 0x940#64) 16 ∗
  ptsToUninit (sp + 0x9a0#64) 16

@[expose] def encK1VState (rb : MachineRegs) (s0 s1 : KeccakState) : Prop :=
  rb.simd.v6 = dualLane s0 s1 0 ∧
  rb.simd.v23 = dualLane s0 s1 1 ∧
  rb.simd.v28 = dualLane s0 s1 2 ∧
  rb.simd.v8 = dualLane s0 s1 3 ∧
  rb.simd.v20 = dualLane s0 s1 5 ∧
  rb.simd.v22 = dualLane s0 s1 6 ∧
  rb.simd.v9 = dualLane s0 s1 8 ∧
  rb.simd.v15 = dualLane s0 s1 10 ∧
  rb.simd.v14 = dualLane s0 s1 11 ∧
  rb.simd.v30 = dualLane s0 s1 12 ∧
  rb.simd.v26 = dualLane s0 s1 13 ∧
  rb.simd.v12 = dualLane s0 s1 14 ∧
  rb.simd.v25 = dualLane s0 s1 15 ∧
  rb.simd.v29 = dualLane s0 s1 16 ∧
  rb.simd.v4 = dualLane s0 s1 17 ∧
  rb.simd.v11 = dualLane s0 s1 18 ∧
  rb.simd.v17 = dualLane s0 s1 19 ∧
  rb.simd.v16 = dualLane s0 s1 20 ∧
  rb.simd.v27 = dualLane s0 s1 21 ∧
  rb.simd.v31 = dualLane s0 s1 22 ∧
  rb.simd.v18 = dualLane s0 s1 23 ∧
  rb.simd.v19 = dualLane s0 s1 24

@[expose] def encK1Keep (rb rb' : MachineRegs) : Prop :=
  rb'.x0 = rb.x0 ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧ rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧ rb'.x10 = rb.x10 ∧ rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧ rb'.x13 = rb.x13 ∧ rb'.x14 = rb.x14 ∧ rb'.x15 = rb.x15 ∧ rb'.x16 = rb.x16 ∧ rb'.x17 = rb.x17 ∧ rb'.x18 = rb.x18 ∧ rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧ rb'.sp = rb.sp ∧ rb'.fpsr = rb.fpsr

theorem encK1Keep_refl (rb : MachineRegs) : encK1Keep rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem encK1Keep_trans {a b c : MachineRegs} (h1 : encK1Keep a b) (h2 : encK1Keep b c) :
    encK1Keep a c := by
  rcases h1 with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30⟩
  rcases h2 with ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30⟩
  exact ⟨f0.trans e0, f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, f5.trans e5, f6.trans e6, f7.trans e7, f8.trans e8, f9.trans e9, f10.trans e10, f11.trans e11, f12.trans e12, f13.trans e13, f14.trans e14, f15.trans e15, f16.trans e16, f17.trans e17, f18.trans e18, f19.trans e19, f20.trans e20, f21.trans e21, f22.trans e22, f23.trans e23, f24.trans e24, f25.trans e25, f26.trans e26, f27.trans e27, f28.trans e28, f29.trans e29, f30.trans e30⟩

set_option maxHeartbeats 400000 in
private theorem encK1_round_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x9b0 ≤ 2 ^ 64)
    {r : Nat} (hr : r < 24) (s0 s1 : KeccakState)
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x21 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = BitVec.ofNat 64 (8 * r)) (hv : encK1VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, encK1Keep rb rb' →
      let rc := keccakRoundConstants.getD r 0#64
      let s0' := keccakF1600Round s0 rc
      let s1' := keccakF1600Round s1 rc
      rb'.x8 = BitVec.ofNat 64 (8 * (r + 1)) →
      rb'.pstate = Carbon.subPState (BitVec.ofNat 64 (8 * (r + 1))) 0xc0#64 →
      encK1VState rb' s0' s1' →
      Reaches onExit (pl.atomAddr encK1Atom.id + 0x2f8#64)
        (CodeAtomLoaded encK1Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          encK1ExitMem sp s0' s1' ∗ R) post) :
    Reaches onExit (pl.atomAddr encK1Atom.id)
      (CodeAtomLoaded encK1Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        encK1Mem sp s0 s1 ∗ R) post := by
  rcases hv with ⟨hv6, hv23, hv28, hv8, hv20, hv22, hv9, hv15, hv14, hv30, hv26, hv12, hv25, hv29, hv4, hv11, hv17, hv16, hv27, hv31, hv18, hv19⟩
  have hsp_orig : rb.sp = sp := hsp
  have hrc_orig : rb.x21 = pl.atomAddr keccakRcAtom.id := hrc
  have hrb : rb = { rb with sp := sp, x21 := pl.atomAddr keccakRcAtom.id, x8 := BitVec.ofNat 64 (8 * r), simd := { rb.simd with v6 := dualLane s0 s1 0, v23 := dualLane s0 s1 1, v28 := dualLane s0 s1 2, v8 := dualLane s0 s1 3, v20 := dualLane s0 s1 5, v22 := dualLane s0 s1 6, v9 := dualLane s0 s1 8, v15 := dualLane s0 s1 10, v14 := dualLane s0 s1 11, v30 := dualLane s0 s1 12, v26 := dualLane s0 s1 13, v12 := dualLane s0 s1 14, v25 := dualLane s0 s1 15, v29 := dualLane s0 s1 16, v4 := dualLane s0 s1 17, v11 := dualLane s0 s1 18, v17 := dualLane s0 s1 19, v16 := dualLane s0 s1 20, v27 := dualLane s0 s1 21, v31 := dualLane s0 s1 22, v18 := dualLane s0 s1 23, v19 := dualLane s0 s1 24 } } := by
    cases rb; rename_i x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp_ pstate fpsr simd
    cases simd; dsimp only at *
    subst hsp hrc hcnt hv6 hv23 hv28 hv8 hv20 hv22 hv9 hv15 hv14 hv30 hv26 hv12 hv25 hv29 hv4 hv11 hv17 hv16 hv27 hv31 hv18 hv19; rfl
  rw [hrb]; clear hrb
  let _ := hspBnd
  unfold encK1Mem
  sym_keccak_seg encK1Atom encK1Atom_len encK1Atom_norel encK1Atom_align hsp16 to 0x2a0
  apply step_seg_keccakRc_ld1r encK1Atom_len encK1Atom_norel encK1Atom_align
    (by decide) (by decide) rfl
    (rnBits := 9#5) (rm := 0#5) (vt := 6#5) (by decide +kernel) hr rfl
  sym_keccak_seg encK1Atom encK1Atom_len encK1Atom_norel encK1Atom_align hsp16 to 0x2f8
  apply bind_regs_code3; intro rbFin hrbFin
  apply reaches_uninit16_at (sp + 0x5f0#64)
  apply reaches_uninit16_at (sp + 0x670#64)
  apply reaches_uninit16_at (sp + 0x680#64)
  apply reaches_uninit16_at (sp + 0x810#64)
  apply reaches_uninit16_at (sp + 0x940#64)
  apply reaches_uninit16_at (sp + 0x9a0#64)
  apply reaches_rw_sp_lane (sp + 0x5d0#64) _ (hwRoundLane_1 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x5e0#64) _ (hwRoundLane_7 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x600#64) _ (hwRoundLane_9 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x780#64) _ (hwRoundLane_4 s0 s1 (keccakRoundConstants.getD r 0#64))
  refine finish_round_regs ?_ (hcont rbFin ?_ ?_ ?_ ?_)
  · unfold encK1ExitMem; sep_perm
  · rw [hrbFin]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by symm; exact hrc_orig), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by symm; exact hsp_orig), rfl⟩
  · rw [hrbFin]; dsimp only; rw [bv64_ofNat_8r_add8]
  · rw [hrbFin]; dsimp only; rw [bv64_ofNat_8r_add8]
  · rw [hrbFin]; exact ⟨hwRoundLane_0 s0 s1 _, hwRoundLane_1 s0 s1 _, hwRoundLane_2 s0 s1 _, hwRoundLane_3 s0 s1 _, hwRoundLane_5 s0 s1 _, hwRoundLane_6 s0 s1 _, hwRoundLane_8 s0 s1 _, hwRoundLane_10 s0 s1 _, hwRoundLane_11 s0 s1 _, hwRoundLane_12 s0 s1 _, hwRoundLane_13 s0 s1 _, hwRoundLane_14 s0 s1 _, hwRoundLane_15 s0 s1 _, hwRoundLane_16 s0 s1 _, hwRoundLane_17 s0 s1 _, hwRoundLane_18 s0 s1 _, hwRoundLane_19 s0 s1 _, hwRoundLane_20 s0 s1 _, hwRoundLane_21 s0 s1 _, hwRoundLane_22 s0 s1 _, hwRoundLane_23 s0 s1 _, hwRoundLane_24 s0 s1 _⟩

private theorem encK1_rounds_from {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x9b0 ≤ 2 ^ 64) :
    ∀ (rem : Nat), rem ≤ 23 →
      ∀ (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
        rb.sp = sp → rb.x21 = pl.atomAddr keccakRcAtom.id →
        rb.x8 = BitVec.ofNat 64 (8 * (23 - rem)) → encK1VState rb s0 s1 →
        (∀ rb' : MachineRegs, encK1Keep rb rb' →
          let s0F := keccakRoundsFrom (23 - rem) s0
          let s1F := keccakRoundsFrom (23 - rem) s1
          rb'.x8 = 0xc0#64 → encK1VState rb' s0F s1F →
          Reaches onExit (pl.atomAddr encK1Atom.id + 0x2fc#64)
            (CodeAtomLoaded encK1Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
              encK1ExitMem sp s0F s1F ∗ R) post) →
        Reaches onExit (pl.atomAddr encK1Atom.id)
          (CodeAtomLoaded encK1Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
            encK1Mem sp s0 s1 ∗ R) post := by
  intro rem; induction rem with
  | zero =>
    intro _ s0 s1 rb R post hsp hrc hcnt hv hcont
    have hr23 : (23 - 0 : Nat) = 23 := rfl
    rw [hr23] at hcnt hcont; dsimp only at hcont
    rw [keccakRoundsFrom_23, keccakRoundsFrom_23] at hcont
    exact encK1_round_ok hsp16 hspBnd (r := 23) (by omega) s0 s1 hsp hrc hcnt hv
      (fun rb1 hk1 hcnt1 hpst1 hv1 => by
        have hv1' := hv1
        have hrb1 : rb1 = { rb1 with x8 := 0xc0#64, pstate := Carbon.subPState 0xc0#64 0xc0#64 } := by
          cases rb1; dsimp only at *; subst hcnt1 hpst1; rfl
        rw [hrb1]; clear hrb1
        sym_branch hne
        refine bind_regs_code3 fun rb' hrb' => Carbon.Reaches.mono_pre ?_
          (hcont rb'
            (encK1Keep_trans hk1 (by rw [hrb']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
            (by rw [hrb'])
            (by
              have hsimd : rb'.simd = rb1.simd := by rw [hrb']
              unfold encK1VState at hv1' ⊢; rwa [hsimd]))
        sep_perm)
  | succ rem' ih =>
    intro hrem s0 s1 rb R post hsp hrc hcnt hv hcont
    let r := 23 - (rem' + 1)
    have hr_lt : r < 23 := by omega
    have hr_succ : 23 - rem' = r + 1 := by omega
    dsimp only at hcont
    rw [show 23 - (rem' + 1) = r from rfl, keccakRoundsFrom_step hr_lt, keccakRoundsFrom_step hr_lt] at hcont
    exact encK1_round_ok hsp16 hspBnd (r := r) (by omega) s0 s1 hsp hrc hcnt hv
      (fun rb1 hk1 hcnt1 hpst1 hv1 => by
        have hk1_cp := hk1; have hv1' := hv1
        rcases hk1_cp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrc1, _, _, _, _, _, _, _, _, _, hsp1, _⟩
        have hrb1 : rb1 = { rb1 with x8 := BitVec.ofNat 64 (8 * (r + 1)), pstate := Carbon.subPState (BitVec.ofNat 64 (8 * (r + 1))) 0xc0#64 } := by
          cases rb1; dsimp only at *; subst hcnt1 hpst1; rfl
        rw [hrb1]; clear hrb1
        sym_branch hne
        · refine bind_regs_code3 fun rb2 hrb2 => ?_
          unfold encK1ExitMem; simp only [Carbon.sepConj_assoc]
          apply reaches_uninit16_at (sp + 0x5d0#64)
          have hstep := ih (by omega)
            (keccakF1600Round s0 (keccakRoundConstants.getD r 0#64))
            (keccakF1600Round s1 (keccakRoundConstants.getD r 0#64))
            (rb := rb2) (R := R) (post := post)
            (by rw [hrb2]; exact hsp1.trans hsp) (by rw [hrb2]; exact hrc1.trans hrc)
            (by rw [hrb2]; dsimp only; rw [hr_succ])
            (by
              have hsimd : rb2.simd = rb1.simd := by rw [hrb2]
              unfold encK1VState at hv1' ⊢; rwa [hsimd])
            (fun rb' hk' hcnt' hv' => by
              rw [hr_succ] at hv' ⊢
              exact hcont rb' (encK1Keep_trans hk1 (encK1Keep_trans (by rw [hrb2]; exact encK1Keep_refl _) hk')) hcnt' hv')
          rw [BitVec.add_zero]; exact Carbon.Reaches.mono_pre (by unfold encK1Mem; sep_perm) hstep
        · exfalso; exact bne_8r_ne_0xc0 hr_lt hne)

theorem encK1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x9b0 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x21 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = 0#64) (hv : encK1VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, encK1Keep rb rb' →
      rb'.x8 = 0xc0#64 →
      encK1VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr encK1Atom.id + 0x2fc#64)
        (CodeAtomLoaded encK1Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          encK1ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr encK1Atom.id)
      (CodeAtomLoaded encK1Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        encK1Mem sp s0 s1 ∗ R) post := by
  exact encK1_rounds_from hsp16 hspBnd 23 (by omega) s0 s1 hsp hrc hcnt hv
    (fun rb' hk' hcnt' hv' => by
      rw [show (23 - 23 : Nat) = 0 from rfl, keccakRoundsFrom_zero, keccakRoundsFrom_zero] at hv' ⊢
      exact hcont rb' hk' hcnt' hv')

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak1
