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
# Decaps Inline `Keccak-f[1600]` Loops `decK6..decK7` (`KyberSampleKeccak8`)

Proves 24-round inline dual-lane NEON `Keccak-f[1600]` loops (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak8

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
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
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

@[expose] def decK6Atom : CodeAtom :=
  subAtom 1024 (slice_atom_bytes% kyberDecapsNeonAtom 0x6378 0x338)
theorem decK6Atom_len : decK6Atom.bytes.length = 0x338 := by decide +kernel
theorem decK6Atom_norel : decK6Atom.relocs = [] := rfl
theorem decK6Atom_align : Nat.max decK6Atom.align 4 % 4 = 0 := rfl

set_option maxRecDepth 2000 in
theorem decK6Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded decK6Atom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x6378#64)) := by
  rw [show decK6Atom = subAtom 1024 decK6Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x6378) (len := 0x338)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl

@[expose] def decK6Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane s0 s1 15)) ∗
  ptsToUninit (sp + 0x880#64) 16 ∗
  ptsToUninit (sp + 0x8b0#64) 16 ∗
  ptsToUninit (sp + 0x8e0#64) 16 ∗
  ptsToUninit (sp + 0x8f0#64) 16 ∗
  ptsToUninit (sp + 0x900#64) 16 ∗
  ptsToUninit (sp + 0x910#64) 16 ∗
  ptsToUninit (sp + 0x980#64) 16 ∗
  ptsToUninit (sp + 0x9a0#64) 16 ∗
  ptsToUninit (sp + 0x9b0#64) 16 ∗
  ptsToUninit (sp + 0x9e0#64) 16 ∗
  ptsToUninit (sp + 0x9f0#64) 16

@[expose] def decK6ExitMem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane s0 s1 15)) ∗
  ptsTo (sp + 0x8b0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x9e0#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  ptsTo (sp + 0x9f0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x880#64) 16 ∗
  ptsToUninit (sp + 0x8e0#64) 16 ∗
  ptsToUninit (sp + 0x8f0#64) 16 ∗
  ptsToUninit (sp + 0x900#64) 16 ∗
  ptsToUninit (sp + 0x910#64) 16 ∗
  ptsToUninit (sp + 0x980#64) 16 ∗
  ptsToUninit (sp + 0x9a0#64) 16 ∗
  ptsToUninit (sp + 0x9b0#64) 16

@[expose] def decK6VState (rb : MachineRegs) (s0 s1 : KeccakState) : Prop :=
  rb.simd.v1 = dualLane s0 s1 0 ∧
  rb.simd.v5 = dualLane s0 s1 1 ∧
  rb.simd.v15 = dualLane s0 s1 2 ∧
  rb.simd.v11 = dualLane s0 s1 3 ∧
  rb.simd.v3 = dualLane s0 s1 4 ∧
  rb.simd.v2 = dualLane s0 s1 5 ∧
  rb.simd.v27 = dualLane s0 s1 6 ∧
  rb.simd.v22 = dualLane s0 s1 7 ∧
  rb.simd.v9 = dualLane s0 s1 8 ∧
  rb.simd.v31 = dualLane s0 s1 9 ∧
  rb.simd.v4 = dualLane s0 s1 10 ∧
  rb.simd.v25 = dualLane s0 s1 11 ∧
  rb.simd.v26 = dualLane s0 s1 12 ∧
  rb.simd.v14 = dualLane s0 s1 13 ∧
  rb.simd.v17 = dualLane s0 s1 14 ∧
  rb.simd.v12 = dualLane s0 s1 16 ∧
  rb.simd.v16 = dualLane s0 s1 17 ∧
  rb.simd.v28 = dualLane s0 s1 18 ∧
  rb.simd.v23 = dualLane s0 s1 19 ∧
  rb.simd.v10 = dualLane s0 s1 20 ∧
  rb.simd.v29 = dualLane s0 s1 21 ∧
  rb.simd.v24 = dualLane s0 s1 22 ∧
  rb.simd.v6 = dualLane s0 s1 23 ∧
  rb.simd.v13 = dualLane s0 s1 24

@[expose] def decK6Keep (rb rb' : MachineRegs) : Prop :=
  rb'.x0 = rb.x0 ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧ rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧ rb'.x10 = rb.x10 ∧ rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧ rb'.x13 = rb.x13 ∧ rb'.x14 = rb.x14 ∧ rb'.x15 = rb.x15 ∧ rb'.x16 = rb.x16 ∧ rb'.x17 = rb.x17 ∧ rb'.x18 = rb.x18 ∧ rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧ rb'.sp = rb.sp ∧ rb'.fpsr = rb.fpsr

theorem decK6Keep_refl (rb : MachineRegs) : decK6Keep rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem decK6Keep_trans {a b c : MachineRegs} (h1 : decK6Keep a b) (h2 : decK6Keep b c) :
    decK6Keep a c := by
  rcases h1 with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30⟩
  rcases h2 with ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30⟩
  exact ⟨f0.trans e0, f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, f5.trans e5, f6.trans e6, f7.trans e7, f8.trans e8, f9.trans e9, f10.trans e10, f11.trans e11, f12.trans e12, f13.trans e13, f14.trans e14, f15.trans e15, f16.trans e16, f17.trans e17, f18.trans e18, f19.trans e19, f20.trans e20, f21.trans e21, f22.trans e22, f23.trans e23, f24.trans e24, f25.trans e25, f26.trans e26, f27.trans e27, f28.trans e28, f29.trans e29, f30.trans e30⟩

set_option maxHeartbeats 400000 in
private theorem decK6_round_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0xa00 ≤ 2 ^ 64)
    {r : Nat} (hr : r < 24) (s0 s1 : KeccakState)
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x19 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = BitVec.ofNat 64 (8 * r)) (hv : decK6VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, decK6Keep rb rb' →
      let rc := keccakRoundConstants.getD r 0#64
      let s0' := keccakF1600Round s0 rc
      let s1' := keccakF1600Round s1 rc
      rb'.x8 = BitVec.ofNat 64 (8 * (r + 1)) →
      rb'.pstate = Carbon.subPState (BitVec.ofNat 64 (8 * (r + 1))) 0xc0#64 →
      decK6VState rb' s0' s1' →
      Reaches onExit (pl.atomAddr decK6Atom.id + 0x334#64)
        (CodeAtomLoaded decK6Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          decK6ExitMem sp s0' s1' ∗ R) post) :
    Reaches onExit (pl.atomAddr decK6Atom.id)
      (CodeAtomLoaded decK6Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        decK6Mem sp s0 s1 ∗ R) post := by
  rcases hv with ⟨hv1, hv5, hv15, hv11, hv3, hv2, hv27, hv22, hv9, hv31, hv4, hv25, hv26, hv14, hv17, hv12, hv16, hv28, hv23, hv10, hv29, hv24, hv6, hv13⟩
  have hsp_orig : rb.sp = sp := hsp
  have hrc_orig : rb.x19 = pl.atomAddr keccakRcAtom.id := hrc
  have hrb : rb = { rb with sp := sp, x19 := pl.atomAddr keccakRcAtom.id, x8 := BitVec.ofNat 64 (8 * r), simd := { rb.simd with v1 := dualLane s0 s1 0, v5 := dualLane s0 s1 1, v15 := dualLane s0 s1 2, v11 := dualLane s0 s1 3, v3 := dualLane s0 s1 4, v2 := dualLane s0 s1 5, v27 := dualLane s0 s1 6, v22 := dualLane s0 s1 7, v9 := dualLane s0 s1 8, v31 := dualLane s0 s1 9, v4 := dualLane s0 s1 10, v25 := dualLane s0 s1 11, v26 := dualLane s0 s1 12, v14 := dualLane s0 s1 13, v17 := dualLane s0 s1 14, v12 := dualLane s0 s1 16, v16 := dualLane s0 s1 17, v28 := dualLane s0 s1 18, v23 := dualLane s0 s1 19, v10 := dualLane s0 s1 20, v29 := dualLane s0 s1 21, v24 := dualLane s0 s1 22, v6 := dualLane s0 s1 23, v13 := dualLane s0 s1 24 } } := by
    cases rb; rename_i x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp_ pstate fpsr simd
    cases simd; dsimp only at *
    subst hsp hrc hcnt hv1 hv5 hv15 hv11 hv3 hv2 hv27 hv22 hv9 hv31 hv4 hv25 hv26 hv14 hv17 hv12 hv16 hv28 hv23 hv10 hv29 hv24 hv6 hv13; rfl
  rw [hrb]; clear hrb
  let _ := hspBnd
  unfold decK6Mem
  sym_keccak_seg decK6Atom decK6Atom_len decK6Atom_norel decK6Atom_align hsp16 to 0x2ac
  apply step_seg_keccakRc_ld1r decK6Atom_len decK6Atom_norel decK6Atom_align
    (by decide) (by decide) rfl
    (rnBits := 9#5) (rm := 0#5) (vt := 1#5) (by decide +kernel) hr rfl
  sym_keccak_seg decK6Atom decK6Atom_len decK6Atom_norel decK6Atom_align hsp16 to 0x334
  apply bind_regs_code3; intro rbFin hrbFin
  apply reaches_uninit16_at (sp + 0x880#64)
  apply reaches_uninit16_at (sp + 0x8e0#64)
  apply reaches_uninit16_at (sp + 0x8f0#64)
  apply reaches_uninit16_at (sp + 0x900#64)
  apply reaches_uninit16_at (sp + 0x910#64)
  apply reaches_uninit16_at (sp + 0x980#64)
  apply reaches_uninit16_at (sp + 0x9a0#64)
  apply reaches_uninit16_at (sp + 0x9b0#64)
  apply reaches_rw_sp_lane (sp + 0x8a0#64) _ (hwRoundLane_15 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x8b0#64) _ (hwRoundLane_1 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x9e0#64) _ (hwRoundLane_2 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x9f0#64) _ (hwRoundLane_4 s0 s1 (keccakRoundConstants.getD r 0#64))
  refine finish_round_regs ?_ (hcont rbFin ?_ ?_ ?_ ?_)
  · unfold decK6ExitMem; sep_perm
  · rw [hrbFin]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by symm; exact hrc_orig), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by symm; exact hsp_orig), rfl⟩
  · rw [hrbFin]; dsimp only; rw [bv64_ofNat_8r_add8]
  · rw [hrbFin]; dsimp only; rw [bv64_ofNat_8r_add8]
  · rw [hrbFin]; exact ⟨hwRoundLane_0 s0 s1 _, hwRoundLane_1 s0 s1 _, hwRoundLane_2 s0 s1 _, hwRoundLane_3 s0 s1 _, hwRoundLane_4 s0 s1 _, hwRoundLane_5 s0 s1 _, hwRoundLane_6 s0 s1 _, hwRoundLane_7 s0 s1 _, hwRoundLane_8 s0 s1 _, hwRoundLane_9 s0 s1 _, hwRoundLane_10 s0 s1 _, hwRoundLane_11 s0 s1 _, hwRoundLane_12 s0 s1 _, hwRoundLane_13 s0 s1 _, hwRoundLane_14 s0 s1 _, hwRoundLane_16 s0 s1 _, hwRoundLane_17 s0 s1 _, hwRoundLane_18 s0 s1 _, hwRoundLane_19 s0 s1 _, hwRoundLane_20 s0 s1 _, hwRoundLane_21 s0 s1 _, hwRoundLane_22 s0 s1 _, hwRoundLane_23 s0 s1 _, hwRoundLane_24 s0 s1 _⟩

private theorem decK6_rounds_from {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0xa00 ≤ 2 ^ 64) :
    ∀ (rem : Nat), rem ≤ 23 →
      ∀ (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
        rb.sp = sp → rb.x19 = pl.atomAddr keccakRcAtom.id →
        rb.x8 = BitVec.ofNat 64 (8 * (23 - rem)) → decK6VState rb s0 s1 →
        (∀ rb' : MachineRegs, decK6Keep rb rb' →
          let s0F := keccakRoundsFrom (23 - rem) s0
          let s1F := keccakRoundsFrom (23 - rem) s1
          rb'.x8 = 0xc0#64 → decK6VState rb' s0F s1F →
          Reaches onExit (pl.atomAddr decK6Atom.id + 0x338#64)
            (CodeAtomLoaded decK6Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
              decK6ExitMem sp s0F s1F ∗ R) post) →
        Reaches onExit (pl.atomAddr decK6Atom.id)
          (CodeAtomLoaded decK6Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
            decK6Mem sp s0 s1 ∗ R) post := by
  intro rem; induction rem with
  | zero =>
    intro _ s0 s1 rb R post hsp hrc hcnt hv hcont
    have hr23 : (23 - 0 : Nat) = 23 := rfl
    rw [hr23] at hcnt hcont; dsimp only at hcont
    rw [keccakRoundsFrom_23, keccakRoundsFrom_23] at hcont
    exact decK6_round_ok hsp16 hspBnd (r := 23) (by omega) s0 s1 hsp hrc hcnt hv
      (fun rb1 hk1 hcnt1 hpst1 hv1 => by
        have hv1' := hv1
        have hrb1 : rb1 = { rb1 with x8 := 0xc0#64, pstate := Carbon.subPState 0xc0#64 0xc0#64 } := by
          cases rb1; dsimp only at *; subst hcnt1 hpst1; rfl
        rw [hrb1]; clear hrb1
        sym_branch hne
        refine bind_regs_code3 fun rb' hrb' => Carbon.Reaches.mono_pre ?_
          (hcont rb'
            (decK6Keep_trans hk1 (by rw [hrb']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
            (by rw [hrb'])
            (by
              have hsimd : rb'.simd = rb1.simd := by rw [hrb']
              unfold decK6VState at hv1' ⊢; rwa [hsimd]))
        sep_perm)
  | succ rem' ih =>
    intro hrem s0 s1 rb R post hsp hrc hcnt hv hcont
    let r := 23 - (rem' + 1)
    have hr_lt : r < 23 := by omega
    have hr_succ : 23 - rem' = r + 1 := by omega
    dsimp only at hcont
    rw [show 23 - (rem' + 1) = r from rfl, keccakRoundsFrom_step hr_lt, keccakRoundsFrom_step hr_lt] at hcont
    exact decK6_round_ok hsp16 hspBnd (r := r) (by omega) s0 s1 hsp hrc hcnt hv
      (fun rb1 hk1 hcnt1 hpst1 hv1 => by
        have hk1_cp := hk1; have hv1' := hv1
        rcases hk1_cp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrc1, _, _, _, _, _, _, _, _, _, _, _, hsp1, _⟩
        have hrb1 : rb1 = { rb1 with x8 := BitVec.ofNat 64 (8 * (r + 1)), pstate := Carbon.subPState (BitVec.ofNat 64 (8 * (r + 1))) 0xc0#64 } := by
          cases rb1; dsimp only at *; subst hcnt1 hpst1; rfl
        rw [hrb1]; clear hrb1
        sym_branch hne
        · refine bind_regs_code3 fun rb2 hrb2 => ?_
          unfold decK6ExitMem; simp only [Carbon.sepConj_assoc]
          apply reaches_uninit16_at (sp + 0x8b0#64)
          apply reaches_uninit16_at (sp + 0x9e0#64)
          apply reaches_uninit16_at (sp + 0x9f0#64)
          have hstep := ih (by omega)
            (keccakF1600Round s0 (keccakRoundConstants.getD r 0#64))
            (keccakF1600Round s1 (keccakRoundConstants.getD r 0#64))
            (rb := rb2) (R := R) (post := post)
            (by rw [hrb2]; exact hsp1.trans hsp) (by rw [hrb2]; exact hrc1.trans hrc)
            (by rw [hrb2]; dsimp only; rw [hr_succ])
            (by
              have hsimd : rb2.simd = rb1.simd := by rw [hrb2]
              unfold decK6VState at hv1' ⊢; rwa [hsimd])
            (fun rb' hk' hcnt' hv' => by
              rw [hr_succ] at hv' ⊢
              exact hcont rb' (decK6Keep_trans hk1 (decK6Keep_trans (by rw [hrb2]; exact decK6Keep_refl _) hk')) hcnt' hv')
          rw [BitVec.add_zero]; exact Carbon.Reaches.mono_pre (by unfold decK6Mem; sep_perm) hstep
        · exfalso; exact bne_8r_ne_0xc0 hr_lt hne)

theorem decK6_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0xa00 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x19 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = 0#64) (hv : decK6VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, decK6Keep rb rb' →
      rb'.x8 = 0xc0#64 →
      decK6VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr decK6Atom.id + 0x338#64)
        (CodeAtomLoaded decK6Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          decK6ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr decK6Atom.id)
      (CodeAtomLoaded decK6Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        decK6Mem sp s0 s1 ∗ R) post := by
  exact decK6_rounds_from hsp16 hspBnd 23 (by omega) s0 s1 hsp hrc hcnt hv
    (fun rb' hk' hcnt' hv' => by
      rw [show (23 - 23 : Nat) = 0 from rfl, keccakRoundsFrom_zero, keccakRoundsFrom_zero] at hv' ⊢
      exact hcont rb' hk' hcnt' hv')

@[expose] def decK7Atom : CodeAtom :=
  subAtom 1025 (slice_atom_bytes% kyberDecapsNeonAtom 0x67fc 0x33c)
theorem decK7Atom_len : decK7Atom.bytes.length = 0x33c := by decide +kernel
theorem decK7Atom_norel : decK7Atom.relocs = [] := rfl
theorem decK7Atom_align : Nat.max decK7Atom.align 4 % 4 = 0 := rfl

set_option maxRecDepth 2000 in
theorem decK7Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded decK7Atom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x67fc#64)) := by
  rw [show decK7Atom = subAtom 1025 decK7Atom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x67fc) (len := 0x33c)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl

@[expose] def decK7Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x890#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  ptsTo (sp + 0x8c0#64) .full (leBytes128 (dualLane s0 s1 10)) ∗
  ptsTo (sp + 0x8d0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x920#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x930#64) .full (leBytes128 (dualLane s0 s1 5)) ∗
  ptsTo (sp + 0x9c0#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
  ptsTo (sp + 0x9d0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x880#64) 16 ∗
  ptsToUninit (sp + 0x940#64) 16 ∗
  ptsToUninit (sp + 0x950#64) 16 ∗
  ptsToUninit (sp + 0x960#64) 16 ∗
  ptsToUninit (sp + 0x970#64) 16 ∗
  ptsToUninit (sp + 0x990#64) 16

@[expose] def decK7ExitMem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x890#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  ptsTo (sp + 0x8c0#64) .full (leBytes128 (dualLane s0 s1 10)) ∗
  ptsTo (sp + 0x8d0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x920#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x930#64) .full (leBytes128 (dualLane s0 s1 5)) ∗
  ptsTo (sp + 0x9c0#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
  ptsTo (sp + 0x9d0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x880#64) 16 ∗
  ptsToUninit (sp + 0x940#64) 16 ∗
  ptsToUninit (sp + 0x950#64) 16 ∗
  ptsToUninit (sp + 0x960#64) 16 ∗
  ptsToUninit (sp + 0x970#64) 16 ∗
  ptsToUninit (sp + 0x990#64) 16

@[expose] def decK7VState (rb : MachineRegs) (s0 s1 : KeccakState) : Prop :=
  rb.simd.v21 = dualLane s0 s1 0 ∧
  rb.simd.v28 = dualLane s0 s1 6 ∧
  rb.simd.v15 = dualLane s0 s1 7 ∧
  rb.simd.v16 = dualLane s0 s1 8 ∧
  rb.simd.v27 = dualLane s0 s1 11 ∧
  rb.simd.v22 = dualLane s0 s1 12 ∧
  rb.simd.v26 = dualLane s0 s1 13 ∧
  rb.simd.v7 = dualLane s0 s1 14 ∧
  rb.simd.v24 = dualLane s0 s1 15 ∧
  rb.simd.v17 = dualLane s0 s1 16 ∧
  rb.simd.v10 = dualLane s0 s1 17 ∧
  rb.simd.v14 = dualLane s0 s1 18 ∧
  rb.simd.v25 = dualLane s0 s1 19 ∧
  rb.simd.v18 = dualLane s0 s1 20 ∧
  rb.simd.v9 = dualLane s0 s1 21 ∧
  rb.simd.v23 = dualLane s0 s1 22 ∧
  rb.simd.v19 = dualLane s0 s1 23 ∧
  rb.simd.v20 = dualLane s0 s1 24

@[expose] def decK7Keep (rb rb' : MachineRegs) : Prop :=
  rb'.x0 = rb.x0 ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧ rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧ rb'.x8 = rb.x8 ∧ rb'.x9 = rb.x9 ∧ rb'.x12 = rb.x12 ∧ rb'.x13 = rb.x13 ∧ rb'.x14 = rb.x14 ∧ rb'.x15 = rb.x15 ∧ rb'.x16 = rb.x16 ∧ rb'.x17 = rb.x17 ∧ rb'.x18 = rb.x18 ∧ rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧ rb'.sp = rb.sp ∧ rb'.fpsr = rb.fpsr

theorem decK7Keep_refl (rb : MachineRegs) : decK7Keep rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem decK7Keep_trans {a b c : MachineRegs} (h1 : decK7Keep a b) (h2 : decK7Keep b c) :
    decK7Keep a c := by
  rcases h1 with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30⟩
  rcases h2 with ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30⟩
  exact ⟨f0.trans e0, f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, f5.trans e5, f6.trans e6, f7.trans e7, f8.trans e8, f9.trans e9, f10.trans e10, f11.trans e11, f12.trans e12, f13.trans e13, f14.trans e14, f15.trans e15, f16.trans e16, f17.trans e17, f18.trans e18, f19.trans e19, f20.trans e20, f21.trans e21, f22.trans e22, f23.trans e23, f24.trans e24, f25.trans e25, f26.trans e26, f27.trans e27, f28.trans e28, f29.trans e29, f30.trans e30⟩

set_option maxHeartbeats 400000 in
private theorem decK7_round_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x9e0 ≤ 2 ^ 64)
    {r : Nat} (hr : r < 24) (s0 s1 : KeccakState)
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x19 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x10 = BitVec.ofNat 64 (8 * r)) (hv : decK7VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, decK7Keep rb rb' →
      let rc := keccakRoundConstants.getD r 0#64
      let s0' := keccakF1600Round s0 rc
      let s1' := keccakF1600Round s1 rc
      rb'.x10 = BitVec.ofNat 64 (8 * (r + 1)) →
      rb'.pstate = Carbon.subPState (BitVec.ofNat 64 (8 * (r + 1))) 0xc0#64 →
      decK7VState rb' s0' s1' →
      Reaches onExit (pl.atomAddr decK7Atom.id + 0x338#64)
        (CodeAtomLoaded decK7Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          decK7ExitMem sp s0' s1' ∗ R) post) :
    Reaches onExit (pl.atomAddr decK7Atom.id)
      (CodeAtomLoaded decK7Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        decK7Mem sp s0 s1 ∗ R) post := by
  rcases hv with ⟨hv21, hv28, hv15, hv16, hv27, hv22, hv26, hv7, hv24, hv17, hv10, hv14, hv25, hv18, hv9, hv23, hv19, hv20⟩
  have hsp_orig : rb.sp = sp := hsp
  have hrc_orig : rb.x19 = pl.atomAddr keccakRcAtom.id := hrc
  have hrb : rb = { rb with sp := sp, x19 := pl.atomAddr keccakRcAtom.id, x10 := BitVec.ofNat 64 (8 * r), simd := { rb.simd with v21 := dualLane s0 s1 0, v28 := dualLane s0 s1 6, v15 := dualLane s0 s1 7, v16 := dualLane s0 s1 8, v27 := dualLane s0 s1 11, v22 := dualLane s0 s1 12, v26 := dualLane s0 s1 13, v7 := dualLane s0 s1 14, v24 := dualLane s0 s1 15, v17 := dualLane s0 s1 16, v10 := dualLane s0 s1 17, v14 := dualLane s0 s1 18, v25 := dualLane s0 s1 19, v18 := dualLane s0 s1 20, v9 := dualLane s0 s1 21, v23 := dualLane s0 s1 22, v19 := dualLane s0 s1 23, v20 := dualLane s0 s1 24 } } := by
    cases rb; rename_i x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp_ pstate fpsr simd
    cases simd; dsimp only at *
    subst hsp hrc hcnt hv21 hv28 hv15 hv16 hv27 hv22 hv26 hv7 hv24 hv17 hv10 hv14 hv25 hv18 hv9 hv23 hv19 hv20; rfl
  rw [hrb]; clear hrb
  let _ := hspBnd
  unfold decK7Mem
  sym_keccak_seg decK7Atom decK7Atom_len decK7Atom_norel decK7Atom_align hsp16 to 0x2e4
  apply step_seg_keccakRc_ld1r decK7Atom_len decK7Atom_norel decK7Atom_align
    (by decide) (by decide) rfl
    (rnBits := 11#5) (rm := 0#5) (vt := 1#5) (by decide +kernel) hr rfl
  sym_keccak_seg decK7Atom decK7Atom_len decK7Atom_norel decK7Atom_align hsp16 to 0x338
  apply bind_regs_code3; intro rbFin hrbFin
  apply reaches_uninit16_at (sp + 0x880#64)
  apply reaches_uninit16_at (sp + 0x940#64)
  apply reaches_uninit16_at (sp + 0x950#64)
  apply reaches_uninit16_at (sp + 0x960#64)
  apply reaches_uninit16_at (sp + 0x970#64)
  apply reaches_uninit16_at (sp + 0x990#64)
  apply reaches_rw_sp_lane (sp + 0x890#64) _ (hwRoundLane_2 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x8c0#64) _ (hwRoundLane_10 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x8d0#64) _ (hwRoundLane_1 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x920#64) _ (hwRoundLane_3 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x930#64) _ (hwRoundLane_5 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x9c0#64) _ (hwRoundLane_9 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x9d0#64) _ (hwRoundLane_4 s0 s1 (keccakRoundConstants.getD r 0#64))
  refine finish_round_regs ?_ (hcont rbFin ?_ ?_ ?_ ?_)
  · unfold decK7ExitMem; sep_perm
  · rw [hrbFin]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by symm; exact hrc_orig), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by symm; exact hsp_orig), rfl⟩
  · rw [hrbFin]; dsimp only; rw [bv64_ofNat_8r_add8]
  · rw [hrbFin]; dsimp only; rw [bv64_ofNat_8r_add8]
  · rw [hrbFin]; exact ⟨hwRoundLane_0 s0 s1 _, hwRoundLane_6 s0 s1 _, hwRoundLane_7 s0 s1 _, hwRoundLane_8 s0 s1 _, hwRoundLane_11 s0 s1 _, hwRoundLane_12 s0 s1 _, hwRoundLane_13 s0 s1 _, hwRoundLane_14 s0 s1 _, hwRoundLane_15 s0 s1 _, hwRoundLane_16 s0 s1 _, hwRoundLane_17 s0 s1 _, hwRoundLane_18 s0 s1 _, hwRoundLane_19 s0 s1 _, hwRoundLane_20 s0 s1 _, hwRoundLane_21 s0 s1 _, hwRoundLane_22 s0 s1 _, hwRoundLane_23 s0 s1 _, hwRoundLane_24 s0 s1 _⟩

private theorem decK7_rounds_from {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x9e0 ≤ 2 ^ 64) :
    ∀ (rem : Nat), rem ≤ 23 →
      ∀ (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
        rb.sp = sp → rb.x19 = pl.atomAddr keccakRcAtom.id →
        rb.x10 = BitVec.ofNat 64 (8 * (23 - rem)) → decK7VState rb s0 s1 →
        (∀ rb' : MachineRegs, decK7Keep rb rb' →
          let s0F := keccakRoundsFrom (23 - rem) s0
          let s1F := keccakRoundsFrom (23 - rem) s1
          rb'.x10 = 0xc0#64 → decK7VState rb' s0F s1F →
          Reaches onExit (pl.atomAddr decK7Atom.id + 0x33c#64)
            (CodeAtomLoaded decK7Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
              decK7ExitMem sp s0F s1F ∗ R) post) →
        Reaches onExit (pl.atomAddr decK7Atom.id)
          (CodeAtomLoaded decK7Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
            decK7Mem sp s0 s1 ∗ R) post := by
  intro rem; induction rem with
  | zero =>
    intro _ s0 s1 rb R post hsp hrc hcnt hv hcont
    have hr23 : (23 - 0 : Nat) = 23 := rfl
    rw [hr23] at hcnt hcont; dsimp only at hcont
    rw [keccakRoundsFrom_23, keccakRoundsFrom_23] at hcont
    exact decK7_round_ok hsp16 hspBnd (r := 23) (by omega) s0 s1 hsp hrc hcnt hv
      (fun rb1 hk1 hcnt1 hpst1 hv1 => by
        have hv1' := hv1
        have hrb1 : rb1 = { rb1 with x10 := 0xc0#64, pstate := Carbon.subPState 0xc0#64 0xc0#64 } := by
          cases rb1; dsimp only at *; subst hcnt1 hpst1; rfl
        rw [hrb1]; clear hrb1
        sym_branch hne
        refine bind_regs_code3 fun rb' hrb' => Carbon.Reaches.mono_pre ?_
          (hcont rb'
            (decK7Keep_trans hk1 (by rw [hrb']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
            (by rw [hrb'])
            (by
              have hsimd : rb'.simd = rb1.simd := by rw [hrb']
              unfold decK7VState at hv1' ⊢; rwa [hsimd]))
        sep_perm)
  | succ rem' ih =>
    intro hrem s0 s1 rb R post hsp hrc hcnt hv hcont
    let r := 23 - (rem' + 1)
    have hr_lt : r < 23 := by omega
    have hr_succ : 23 - rem' = r + 1 := by omega
    dsimp only at hcont
    rw [show 23 - (rem' + 1) = r from rfl, keccakRoundsFrom_step hr_lt, keccakRoundsFrom_step hr_lt] at hcont
    exact decK7_round_ok hsp16 hspBnd (r := r) (by omega) s0 s1 hsp hrc hcnt hv
      (fun rb1 hk1 hcnt1 hpst1 hv1 => by
        have hk1_cp := hk1; have hv1' := hv1
        rcases hk1_cp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrc1, _, _, _, _, _, _, _, _, _, _, _, hsp1, _⟩
        have hrb1 : rb1 = { rb1 with x10 := BitVec.ofNat 64 (8 * (r + 1)), pstate := Carbon.subPState (BitVec.ofNat 64 (8 * (r + 1))) 0xc0#64 } := by
          cases rb1; dsimp only at *; subst hcnt1 hpst1; rfl
        rw [hrb1]; clear hrb1
        sym_branch hne
        · refine bind_regs_code3 fun rb2 hrb2 => ?_
          unfold decK7ExitMem; simp only [Carbon.sepConj_assoc]
          have hstep := ih (by omega)
            (keccakF1600Round s0 (keccakRoundConstants.getD r 0#64))
            (keccakF1600Round s1 (keccakRoundConstants.getD r 0#64))
            (rb := rb2) (R := R) (post := post)
            (by rw [hrb2]; exact hsp1.trans hsp) (by rw [hrb2]; exact hrc1.trans hrc)
            (by rw [hrb2]; dsimp only; rw [hr_succ])
            (by
              have hsimd : rb2.simd = rb1.simd := by rw [hrb2]
              unfold decK7VState at hv1' ⊢; rwa [hsimd])
            (fun rb' hk' hcnt' hv' => by
              rw [hr_succ] at hv' ⊢
              exact hcont rb' (decK7Keep_trans hk1 (decK7Keep_trans (by rw [hrb2]; exact decK7Keep_refl _) hk')) hcnt' hv')
          rw [BitVec.add_zero]; exact Carbon.Reaches.mono_pre (by unfold decK7Mem; sep_perm) hstep
        · exfalso; exact bne_8r_ne_0xc0 hr_lt hne)

theorem decK7_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x9e0 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x19 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x10 = 0#64) (hv : decK7VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, decK7Keep rb rb' →
      rb'.x10 = 0xc0#64 →
      decK7VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr decK7Atom.id + 0x33c#64)
        (CodeAtomLoaded decK7Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          decK7ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr decK7Atom.id)
      (CodeAtomLoaded decK7Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        decK7Mem sp s0 s1 ∗ R) post := by
  exact decK7_rounds_from hsp16 hspBnd 23 (by omega) s0 s1 hsp hrc hcnt hv
    (fun rb' hk' hcnt' hv' => by
      rw [show (23 - 23 : Nat) = 0 from rfl, keccakRoundsFrom_zero, keccakRoundsFrom_zero] at hv' ⊢
      exact hcont rb' hk' hcnt' hv')

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak8
