/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdE0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR2

/-!
# `rHat[0..3]` Loop & Composed Boundary E2 -> E3 Pipeline (`+0x3d18 .. +0x5718`) (`KyberEncapsCbdR`)

Chains `KyberEncapsCbdR1` (`+0x3d18 .. +0x4154`) with the 4-iteration `rHat[0..3]` `cbd2` +
forward binomial NTT loop (`KyberEncapsCbdR0.step_enc_rhat_cbd2` +
`Ntt1024FwdBinom.kyber_encaps_fwd_binom_ok` + `b.ne 0x4154`, `+0x4154 .. +0x5718`), establishing
Boundary E2 -> Boundary E3 (`step_encaps_cbd_r`) and the 21-slot unpacked-PK decomposition
(`ptsTo_pkUnpacked21_eq`) (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR

open Arm64 (leBytes128 word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac Entails MachineRegs Reaches SepProp StackBelow ptsTo ptsTo_append
  ptsToUninit regsOwn sepConj_mono_left subPState)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement RODataAtomLoaded relocSiteAt step_atom_pure_noReloc)
open CryptoGames.MLKEM (bytesToPoly16 polyNtt)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (shake256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (samplePolyCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (shake256List_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (KeccakNeonContracts)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom zetaAtom kyberEncapsNeonAtom_bytes_len
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (KyberEncapsRodataCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom (
  EncBinomConsts EncFwdBinomPost kyber_encaps_fwd_binom_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase (sp_uninit_split forget_ptsTo_at)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (
  Kyber1024Placement Kyber1024LoadedCtx
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdE0 (encCbd2CstSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR0 (step_enc_rhat_cbd2)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR1 (
  ctx_encNeon ctx_rodata merge_uninit_sp step_enc_rhat_prf
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR2 (step_enc_rhat_setup)

/-! ## 1. `EncBinomConsts` Preservation & `+0x5714: b.ne 0x4154` Branch Stepper -/

private theorem ctx_zeta (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ RODataAtomLoaded zetaAtom pl := by
  refine Entails.trans (ctx_rodata pl) ?_
  dsimp only [KyberEncapsRodataCtx]; sep_cancel

private theorem EncBinomConsts.of_post {rb rb' : MachineRegs} {a b c : BitVec 64}
    (hc : EncBinomConsts rb) (hp : EncFwdBinomPost rb a b c rb') : EncBinomConsts rb' := by
  unfold EncBinomConsts at hc ⊢; unfold EncFwdBinomPost at hp
  rcases hc with ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16,
    c17, c18, c19, c20⟩
  rcases hp with ⟨_, p1, p2, p3, p4, p5, _, p7, p8, p9, p10, p11, p12, p13, _, _, _, _, p18,
    p19, p20, p21, p22, p23, p24, p25, _, p27, _⟩
  exact ⟨p1.trans c0, p2.trans c1, p3.trans c2, p4.trans c3, p5.trans c4, p7.trans c5,
    p8.trans c6, p9.trans c7, p10.trans c8, p11.trans c9, p12.trans c10, p13.trans c11,
    p18.trans c12, p19.trans c13, p20.trans c14, p21.trans c15, p22.trans c16, p23.trans c17,
    p24.trans c18, p25.trans c19, p27.trans c20⟩

private theorem enc_w5714 : word32OfBytesLE kyberEncapsNeonAtom.bytes 0x5714 = 0x54ff5201#32 := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]; rfl

private theorem enc_rel5714 : relocSiteAt kyberEncapsNeonAtom.relocs 0x5714 = none := by
  decide +kernel

private theorem step_enc_rhat_bne {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (k : Nat) (hk : k < 4) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpst : rb.pstate = subPState (BitVec.ofNat 64 (k + 1)) 4#64)
    (hnext : Reaches onExit
      (if k < 3 then pl.atomAddr kyberEncapsNeonAtom.id + 0x4154#64
       else pl.atomAddr kyberEncapsNeonAtom.id + 0x5718#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x5714#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗ R) post := by
  refine step_atom_pure_noReloc (atom := kyberEncapsNeonAtom) (off := 0x5714)
    (inst := .bCond .NE (-0x15c0#64))
    Entails.rfl (by decide) (kyberEncapsNeonAtom_bytes_len ▸ by decide)
    enc_rel5714 (by decide) (by rw [enc_w5714]; rfl) rfl ?_
  rw [hpst]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
  · have hc : Arm64.ConditionHolds .NE (subPState 1#64 4#64) = true := rfl
    rw [hc]; simp only [show (0 : Nat) < 3 by decide, ↓reduceIte] at hnext ⊢
    rw [show (pl.atomAddr kyberEncapsNeonAtom.id + 0x5714#64) + (-0x15c0#64) =
        pl.atomAddr kyberEncapsNeonAtom.id + 0x4154#64 by rw [BitVec.add_assoc]; rfl]
    exact hnext
  · have hc : Arm64.ConditionHolds .NE (subPState 2#64 4#64) = true := rfl
    rw [hc]; simp only [show (1 : Nat) < 3 by decide, ↓reduceIte] at hnext ⊢
    rw [show (pl.atomAddr kyberEncapsNeonAtom.id + 0x5714#64) + (-0x15c0#64) =
        pl.atomAddr kyberEncapsNeonAtom.id + 0x4154#64 by rw [BitVec.add_assoc]; rfl]
    exact hnext
  · have hc : Arm64.ConditionHolds .NE (subPState 3#64 4#64) = true := rfl
    rw [hc]; simp only [show (2 : Nat) < 3 by decide, ↓reduceIte] at hnext ⊢
    rw [show (pl.atomAddr kyberEncapsNeonAtom.id + 0x5714#64) + (-0x15c0#64) =
        pl.atomAddr kyberEncapsNeonAtom.id + 0x4154#64 by rw [BitVec.add_assoc]; rfl]
    exact hnext
  · have hc : Arm64.ConditionHolds .NE (subPState 4#64 4#64) = false := rfl
    rw [hc]; simp only [show ¬(3 < 3) by decide, Bool.false_eq_true, ↓reduceIte] at hnext ⊢
    rw [show (pl.atomAddr kyberEncapsNeonAtom.id + 0x5714#64) + 4#64 =
        pl.atomAddr kyberEncapsNeonAtom.id + 0x5718#64 by rw [BitVec.add_assoc]; rfl]
    exact hnext

/-! ## 2. Single-Iteration & 4-Iteration `rHat` Loop (`+0x4154 .. +0x5718`) -/

section LoopAndCompose

attribute [local irreducible]
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  Kyber1024LoadedCtx encCbd2CstSlots
  shake256List samplePolyCbd2 neonCbd2Poly16 polyNtt bytesToPoly16

private theorem step_enc_rhat_iter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (k : Nat) (hk : k < 4) (rb : MachineRegs) {sp : BitVec 64} {prfBs : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hcst : EncBinomConsts rb)
    (hrsp : rb.sp = sp)
    (hx1 : rb.x1 = sp + BitVec.ofNat 64 (0x70e0 + 128 * k))
    (hx8 : rb.x8 = sp + BitVec.ofNat 64 (0x60d0 + 512 * k))
    (hx17 : rb.x17 = BitVec.ofNat 64 k)
    (hx19 : rb.x19 = sp + 0x3250#64)
    (hx20 : rb.x20 = pl.atomAddr zetaAtom.id)
    (hx29 : rb.x29 = sp + 0x8120#64)
    (hprf : prfBs.length = 128)
    (hcont : ∀ (rb' : MachineRegs) (outBs : List (BitVec 8)),
      EncBinomConsts rb' →
      rb'.sp = sp →
      rb'.x1 = sp + BitVec.ofNat 64 (0x70e0 + 128 * (k + 1)) →
      rb'.x8 = sp + BitVec.ofNat 64 (0x60d0 + 512 * (k + 1)) →
      rb'.x17 = BitVec.ofNat 64 (k + 1) →
      rb'.x19 = sp + 0x3250#64 →
      rb'.x20 = pl.atomAddr zetaAtom.id →
      rb'.x29 = sp + 0x8120#64 →
      outBs.length = 512 →
      PolyBounded16 1664 (bytesToPoly16 outBs) →
      PolyRepresents (bytesToPoly16 outBs) (polyNtt (samplePolyCbd2 prfBs)) →
      Reaches onExit
        (if k < 3 then pl.atomAddr kyberEncapsNeonAtom.id + 0x4154#64
         else pl.atomAddr kyberEncapsNeonAtom.id + 0x5718#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
          ptsTo (sp + 0x6a0#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗
          ptsTo (sp + 0x6b0#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
          ptsToUninit (sp + 0x6c0#64) 0x190 ∗ encCbd2CstSlots sp ∗
          ptsToUninit (sp + 0x3250#64) 0x200 ∗
          ptsTo (sp + BitVec.ofNat 64 (0x60c0 + 512 * k)) .full outBs ∗
          ptsTo (sp + BitVec.ofNat 64 (0x70e0 + 128 * k)) .full prfBs ∗
          ptsToUninit (sp + 0x80d8#64) 8 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x4154#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
        ptsTo (sp + 0x6a0#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗
        ptsTo (sp + 0x6b0#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
        ptsToUninit (sp + 0x6c0#64) 0x190 ∗ encCbd2CstSlots sp ∗
        ptsToUninit (sp + 0x3250#64) 0x200 ∗
        ptsToUninit (sp + BitVec.ofNat 64 (0x60c0 + 512 * k)) 512 ∗
        ptsTo (sp + BitVec.ofNat 64 (0x70e0 + 128 * k)) .full prfBs ∗
        ptsToUninit (sp + 0x80d8#64) 8 ∗ R) post := by
  refine Reaches.mono_pre (Entails.of_eq (by sep_perm))
    (step_enc_rhat_cbd2 (R := RODataAtomLoaded zetaAtom pl ∗
        ptsTo (sp + 0x6a0#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗
        ptsTo (sp + 0x6b0#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
        ptsToUninit (sp + BitVec.ofNat 64 (0x60c0 + 512 * k)) 512 ∗ R)
      rb hsp hrsp hx29 hx19 hx1 hprf fun rbS' hin_len hf_sz hin_b hin_r => ?_)
  let rb1 : MachineRegs := { rb with
    x0 := 0x200#64, x2 := sp + 0x3350#64,
    x9 := (sp + BitVec.ofNat 64 (0x70e0 + 128 * k)) + 0x80#64,
    x18 := rb.x17 + 1#64,
    pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd }
  have hcst1 : EncBinomConsts rb1 := hcst
  have hx8_out : rb1.x8 = (sp + BitVec.ofNat 64 (0x60c0 + 512 * k)) + 0x10#64 := by
    change rb.x8 = _; rw [hx8, BitVec.add_assoc]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  have hx18_1 : rb1.x18 = BitVec.ofNat 64 (k + 1) := by
    change rb.x17 + 1#64 = _; rw [hx17]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  have hout_ptr : (rb1.sp + 0x60c0#64) + (rb1.x17 <<< 9) =
      sp + BitVec.ofNat 64 (0x60c0 + 512 * k) := by
    change (rb.sp + 0x60c0#64) + (rb.x17 <<< 9) = _
    rw [hrsp, hx17, BitVec.add_assoc]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  rw [sp_uninit_split sp 0x6c0 0x90 256]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine Reaches.mono_pre
    (by dsimp only [rb1]; rw [hrsp]; exact Entails.of_eq (by sep_perm))
    (kyber_encaps_fwd_binom_ok (rb := rb1) (dC0 := .full) (dC1 := .full) (dIn := .full)
      (R := encCbd2CstSlots sp ∗ ptsToUninit (sp + 0x6c0#64) 0x90 ∗
        ptsTo (sp + BitVec.ofNat 64 (0x70e0 + 128 * k)) .full prfBs ∗
        ptsToUninit (sp + 0x80d8#64) 8 ∗ R)
      (hrsp ▸ hsp) hcst1 hx1 hx8_out hx18_1 hx20 hout_ptr hin_len hf_sz hin_b hin_r
      fun rb' outBs hpost hpst hout_len _ _ hout_b hout_r => ?_)
  have hsp' : rb'.sp = sp := hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hrsp
  have hx1' : rb'.x1 = sp + BitVec.ofNat 64 (0x70e0 + 128 * (k + 1)) := by
    rw [hpost.1, BitVec.add_assoc]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  have hx8' : rb'.x8 = sp + BitVec.ofNat 64 (0x60d0 + 512 * (k + 1)) := by
    rw [hpost.2.2.2.2.2.2.1, BitVec.add_assoc]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  have hx17' : rb'.x17 = BitVec.ofNat 64 (k + 1) := hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hx19' : rb'.x19 = sp + 0x3250#64 :=
    hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx19
  have hx20' : rb'.x20 = pl.atomAddr zetaAtom.id :=
    hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx20
  have hx29' : rb'.x29 = sp + 0x8120#64 :=
    hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx29
  rw [hsp']
  refine forget_ptsTo_at (addr := sp + 0x3250#64)
    (bs := Ntt1024InvBase.poly16Bytes (neonCbd2Poly16 prfBs)) ?_
  rw [hin_len]
  refine merge_uninit_sp sp 0x6c0 0x90 256 0x750 0x190 rfl rfl (by decide) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_enc_rhat_bne k hk hpst ?_)
  exact Reaches.mono_pre (by sep_perm)
    (hcont rb' outBs (EncBinomConsts.of_post hcst1 hpost) hsp' hx1' hx8' hx17' hx19' hx20' hx29'
      hout_len hout_b hout_r)

/-- Steps `kyberEncapsNeonAtom` `+0x3d18 .. +0x5718` (Boundary E2 -> Boundary E3):
    copies `pkUnpackedBs` (`0x2820` B) from `spF + 0x3250` to `spF + 0xa30`, copies `r` (`32` B) to
    `spF + 0x6090`, spills `encCbd2CstSlots spF` (`0x850..0x9b0`), and populates `rHatBs0..3`
    (`4 × 512` B at `spF + 0x60c0 .. 0x68c0`), landing at `+0x5718` ready for
    `KyberEncapsCbdE.step_encaps_cbd_e`. -/
theorem step_encaps_cbd_r {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl)
    (rb : MachineRegs) {spF : BitVec 64} {r pkUnpackedBs : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hsp_va : spF.toNat + 32992 ≤ 2 ^ 64)
    (hrb_sp : rb.sp = spF) (hx22 : rb.x22 = spF + 0x68c0#64) (hx29 : rb.x29 = spF + 0x8120#64)
    (hr : r.length = 32) (hpk : pkUnpackedBs.length = 0x2820)
    (hcont : ∀ (rbOut : MachineRegs) (rHatBs0 rHatBs1 rHatBs2 rHatBs3 : List (BitVec 8)),
      rbOut.sp = spF → rbOut.x20 = pl.atomAddr zetaAtom.id → rbOut.x29 = spF + 0x8120#64 →
      rHatBs0.length = 512 ∧ rHatBs1.length = 512 ∧
        rHatBs2.length = 512 ∧ rHatBs3.length = 512 →
      PolyBounded16 1664 (bytesToPoly16 rHatBs0) ∧
        PolyBounded16 1664 (bytesToPoly16 rHatBs1) ∧
        PolyBounded16 1664 (bytesToPoly16 rHatBs2) ∧
        PolyBounded16 1664 (bytesToPoly16 rHatBs3) →
      PolyRepresents (bytesToPoly16 rHatBs0) (polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [0#8])))) ∧
        PolyRepresents (bytesToPoly16 rHatBs1) (polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [1#8])))) ∧
        PolyRepresents (bytesToPoly16 rHatBs2) (polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [2#8])))) ∧
        PolyRepresents (bytesToPoly16 rHatBs3) (polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [3#8])))) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x5718#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
          ptsToUninit (spF + 0x5d0#64) 0x280 ∗ encCbd2CstSlots spF ∗
          ptsToUninit (spF + 0xa10#64) 0x20 ∗
          ptsTo (spF + 0xa30#64) .full pkUnpackedBs ∗
          ptsToUninit (spF + 0x3250#64) 0x200 ∗
          ptsToUninit (spF + 0x3450#64) 0x2c40 ∗
          ptsTo (spF + 0x6090#64) .full r ∗ ptsToUninit (spF + 0x60b0#64) 0x10 ∗
          ptsTo (spF + 0x60c0#64) .full rHatBs0 ∗
          ptsTo (spF + 0x62c0#64) .full rHatBs1 ∗
          ptsTo (spF + 0x64c0#64) .full rHatBs2 ∗
          ptsTo (spF + 0x66c0#64) .full rHatBs3 ∗
          ptsToUninit (spF + 0x68c0#64) 0x1820 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3d18#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsToUninit (spF + 0x5d0#64) 0x3e0 ∗
        ptsTo (spF + 0xa10#64) .full r ∗
        ptsToUninit (spF + 0xa30#64) 0x2820 ∗
        ptsTo (spF + 0x3250#64) .full pkUnpackedBs ∗
        ptsToUninit (spF + 0x5a70#64) 0x2670 ∗ R) post := by
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_rhat_prf hpl hk rb hsp_al hsp_va hrb_sp hx22 hx29 hr hpk
      fun rb1 prf0 prf1 prf2 prf3 hp0 hp1 hp2 hp3 hsp1 hx19_1 hx23_1 hx29_1 => ?_)
  have hp0_l : prf0.length = 128 := hp0 ▸ shake256List_length 128 _
  have hp1_l : prf1.length = 128 := hp1 ▸ shake256List_length 128 _
  have hp2_l : prf2.length = 128 := hp2 ▸ shake256List_length 128 _
  have hp3_l : prf3.length = 128 := hp3 ▸ shake256List_length 128 _
  rw [sp_uninit_split spF 0x5d0 0xd0 0x310, sp_uninit_split spF 0x6a0 16 0x300,
      sp_uninit_split spF 0x6b0 16 0x2f0, sp_uninit_split spF 0x6c0 0x190 0x160]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_rhat_setup rb1 hsp_al hsp1 hx19_1 hx23_1 hx29_1 hp0_l hp1_l hp2_l hp3_l
      fun rb2 hcst2 hsp2 hx1_2 hx8_2 hx17_2 hx19_2 hx20_2 hx29_2 => ?_)
  rw [sp_uninit_split spF 0x60c0 512 1536, sp_uninit_split spF 0x62c0 512 1024,
      sp_uninit_split spF 0x64c0 512 512, sp_uninit_split spF 0x72e0 0xdf8 8]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  have hcz : Kyber1024LoadedCtx pl ⊢
      CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ Kyber1024LoadedCtx pl := by
    have h1 := AtomSep.extract_pers (ctx_encNeon pl)
    have h2 := AtomSep.extract_pers (ctx_zeta pl)
    refine Entails.trans h1 (Entails.trans (AtomSep.sepConj_mono_right _ h2) ?_); sep_perm
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_left _ hcz) (by sep_cancel; exact Entails.refl _))
    (step_enc_rhat_iter 0 (by decide) rb2 hsp_al hcst2 hsp2 hx1_2 hx8_2 hx17_2 hx19_2 hx20_2 hx29_2 hp0_l
      fun rb3 rHatBs0 hcst3 hsp3 hx1_3 hx8_3 hx17_3 hx19_3 hx20_3 hx29_3 hl0 hb0 hr0 => ?_)
  dsimp only [↓reduceIte, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hx1_3 hx8_3 hx17_3 ⊢
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_rhat_iter 1 (by decide) rb3 hsp_al hcst3 hsp3 hx1_3 hx8_3 hx17_3 hx19_3 hx20_3 hx29_3 hp1_l
      fun rb4 rHatBs1 hcst4 hsp4 hx1_4 hx8_4 hx17_4 hx19_4 hx20_4 hx29_4 hl1 hb1 hr1 => ?_)
  dsimp only [↓reduceIte, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hx1_4 hx8_4 hx17_4 ⊢
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_rhat_iter 2 (by decide) rb4 hsp_al hcst4 hsp4 hx1_4 hx8_4 hx17_4 hx19_4 hx20_4 hx29_4 hp2_l
      fun rb5 rHatBs2 hcst5 hsp5 hx1_5 hx8_5 hx17_5 hx19_5 hx20_5 hx29_5 hl2 hb2 hr2 => ?_)
  dsimp only [↓reduceIte, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hx1_5 hx8_5 hx17_5 ⊢
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_rhat_iter 3 (by decide) rb5 hsp_al hcst5 hsp5 hx1_5 hx8_5 hx17_5 hx19_5 hx20_5 hx29_5 hp3_l
      fun rb6 rHatBs3 _ hsp6 _ _ _ _ hx20_6 hx29_6 hl3 hb3 hr3 => ?_)
  simp only [show ¬(3 < 3) by decide, ↓reduceIte, Nat.reduceMul, Nat.reduceAdd]
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right (CodeAtomLoaded kyberEncapsNeonAtom pl) _) ?_
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right (RODataAtomLoaded zetaAtom pl) _) ?_
  refine forget_ptsTo_at (addr := spF + 0x6a0#64)
    (bs := leBytes128 0x07060706030203020504050401000100#128) ?_
  refine forget_ptsTo_at (addr := spF + 0x6b0#64)
    (bs := leBytes128 0x03020302030203020100010001000100#128) ?_
  refine forget_ptsTo_at (addr := spF + 0x70e0#64) (bs := prf0) ?_
  refine forget_ptsTo_at (addr := spF + 0x7160#64) (bs := prf1) ?_
  refine forget_ptsTo_at (addr := spF + 0x71e0#64) (bs := prf2) ?_
  refine forget_ptsTo_at (addr := spF + 0x7260#64) (bs := prf3) ?_
  rw [AtomSep.length_leBytes128, AtomSep.length_leBytes128, hp0_l, hp1_l, hp2_l, hp3_l]
  refine merge_uninit_sp spF 0x6b0 16 0x190 0x6c0 0x1a0 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x6a0 16 0x1a0 0x6b0 0x1b0 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x5d0 0xd0 0x1b0 0x6a0 0x280 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x72e0 0xdf8 8 0x80d8 0xe00 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x7260 128 0xe00 0x72e0 0xe80 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x71e0 128 0xe80 0x7260 0xf00 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x7160 128 0xf00 0x71e0 0xf80 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x70e0 128 0xf80 0x7160 0x1000 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x68c0 0x820 0x1000 0x70e0 0x1820 rfl rfl (by decide) ?_
  have hr0' : PolyRepresents (bytesToPoly16 rHatBs0)
      (polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [0#8])))) := hp0 ▸ hr0
  have hr1' : PolyRepresents (bytesToPoly16 rHatBs1)
      (polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [1#8])))) := hp1 ▸ hr1
  have hr2' : PolyRepresents (bytesToPoly16 rHatBs2)
      (polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [2#8])))) := hp2 ▸ hr2
  have hr3' : PolyRepresents (bytesToPoly16 rHatBs3)
      (polyNtt (samplePolyCbd2 (shake256List 128 (r ++ [3#8])))) := hp3 ▸ hr3
  exact Reaches.mono_pre (by sep_perm)
    (hcont rb6 rHatBs0 rHatBs1 rHatBs2 rHatBs3 hsp6 hx20_6 hx29_6
      ⟨hl0, hl1, hl2, hl3⟩ ⟨hb0, hb1, hb2, hb3⟩ ⟨hr0', hr1', hr2', hr3'⟩)

end LoopAndCompose

/-! ## 3. 21-Slot Unpacked-PK (`16 × aTrans + 4 × tHat + 32 B`) Split/Merge Bridge -/

private theorem ptsTo_append_512 {base : BitVec 64} {off : Nat} {dq : Dfrac}
    {bs rest : List (BitVec 8)} (hbs : bs.length = 512) (hrest : 512 + rest.length ≤ 0x2820) :
    ptsTo (base + BitVec.ofNat 64 off) dq (bs ++ rest) =
      (ptsTo (base + BitVec.ofNat 64 off) dq bs ∗
       ptsTo (base + BitVec.ofNat 64 (off + 512)) dq rest) := by
  rw [ptsTo_append (by omega), hbs, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsTo_append_512_step {base : BitVec 64} {off nRest : Nat} {dq : Dfrac}
    {bs rest : List (BitVec 8)} {Q : SepProp}
    (hbs : bs.length = 512) (hrest : rest.length = nRest) (hbnd : 512 + nRest ≤ 0x2820)
    (ih : ptsTo (base + BitVec.ofNat 64 (off + 512)) dq rest = Q) :
    ptsTo (base + BitVec.ofNat 64 off) dq (bs ++ rest) =
      (ptsTo (base + BitVec.ofNat 64 off) dq bs ∗ Q) := by
  rw [ptsTo_append_512 hbs (hrest ▸ hbnd), ih]

private theorem len_cons512 {a b : List (BitVec 8)} {n : Nat}
    (ha : a.length = 512) (hb : b.length = n) : (a ++ b).length = 512 + n := by
  rw [List.length_append, ha, hb]

/-- Decomposes any `0x2820`-byte unpacked-PK region `[base + off .. base + off + 0x2820)`
    (`off = 0x3250` at Boundary E2 or `off = 0xa30` at Boundary E3/E4) into the `16` matrix
    polynomials `a00..a33`, `4` public-key polynomials `t0..t3`, and `32`-byte tail `tail32`. -/
theorem ptsTo_pkUnpacked21_eq (spF : BitVec 64) (off : Nat) (dq : Dfrac)
    {a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33
     t0 t1 t2 t3 tail32 : List (BitVec 8)}
    (ha00 : a00.length = 512) (ha01 : a01.length = 512) (ha02 : a02.length = 512) (ha03 : a03.length = 512)
    (ha10 : a10.length = 512) (ha11 : a11.length = 512) (ha12 : a12.length = 512) (ha13 : a13.length = 512)
    (ha20 : a20.length = 512) (ha21 : a21.length = 512) (ha22 : a22.length = 512) (ha23 : a23.length = 512)
    (ha30 : a30.length = 512) (ha31 : a31.length = 512) (ha32 : a32.length = 512) (ha33 : a33.length = 512)
    (ht0 : t0.length = 512) (ht1 : t1.length = 512) (ht2 : t2.length = 512) (ht3 : t3.length = 512)
    (htail : tail32.length = 32) :
    ptsTo (spF + BitVec.ofNat 64 off) dq
      (a00 ++ (a01 ++ (a02 ++ (a03 ++ (a10 ++ (a11 ++ (a12 ++ (a13 ++
      (a20 ++ (a21 ++ (a22 ++ (a23 ++ (a30 ++ (a31 ++ (a32 ++ (a33 ++
      (t0 ++ (t1 ++ (t2 ++ (t3 ++ tail32)))))))))))))))))))) =
      (ptsTo (spF + BitVec.ofNat 64 off) dq a00 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 0x200)) dq a01 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 0x400)) dq a02 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 0x600)) dq a03 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 0x800)) dq a10 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 0xa00)) dq a11 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 0xc00)) dq a12 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 0xe00)) dq a13 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 0x1000)) dq a20 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 0x1200)) dq a21 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 0x1400)) dq a22 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 0x1600)) dq a23 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 0x1800)) dq a30 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 0x1a00)) dq a31 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 0x1c00)) dq a32 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 0x1e00)) dq a33 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 0x2000)) dq t0 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 0x2200)) dq t1 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 0x2400)) dq t2 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 0x2600)) dq t3 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 0x2800)) dq tail32) := by
  have h19 := len_cons512 ht3 htail
  have h18 := len_cons512 ht2 h19
  have h17 := len_cons512 ht1 h18
  have h16 := len_cons512 ht0 h17
  have h15 := len_cons512 ha33 h16
  have h14 := len_cons512 ha32 h15
  have h13 := len_cons512 ha31 h14
  have h12 := len_cons512 ha30 h13
  have h11 := len_cons512 ha23 h12
  have h10 := len_cons512 ha22 h11
  have h09 := len_cons512 ha21 h10
  have h08 := len_cons512 ha20 h09
  have h07 := len_cons512 ha13 h08
  have h06 := len_cons512 ha12 h07
  have h05 := len_cons512 ha11 h06
  have h04 := len_cons512 ha10 h05
  have h03 := len_cons512 ha03 h04
  have h02 := len_cons512 ha02 h03
  have h01 := len_cons512 ha01 h02
  have step : ∀ {k : Nat} {bs rest : List (BitVec 8)} {n : Nat} {Q : SepProp},
      bs.length = 512 → rest.length = n → 512 + n ≤ 0x2820 →
      ptsTo (spF + BitVec.ofNat 64 (off + (k + 0x200))) dq rest = Q →
      ptsTo (spF + BitVec.ofNat 64 (off + k)) dq (bs ++ rest) =
        (ptsTo (spF + BitVec.ofNat 64 (off + k)) dq bs ∗ Q) := by
    intro k bs rest n Q hbs hrest hb ih
    exact ptsTo_append_512_step (base := spF) (off := off + k) hbs hrest hb
      (by rw [Nat.add_assoc]; exact ih)
  refine ptsTo_append_512_step ha00 h01 (by decide) ?_
  refine step ha01 h02 (by decide) ?_
  refine step ha02 h03 (by decide) ?_
  refine step ha03 h04 (by decide) ?_
  refine step ha10 h05 (by decide) ?_
  refine step ha11 h06 (by decide) ?_
  refine step ha12 h07 (by decide) ?_
  refine step ha13 h08 (by decide) ?_
  refine step ha20 h09 (by decide) ?_
  refine step ha21 h10 (by decide) ?_
  refine step ha22 h11 (by decide) ?_
  refine step ha23 h12 (by decide) ?_
  refine step ha30 h13 (by decide) ?_
  refine step ha31 h14 (by decide) ?_
  refine step ha32 h15 (by decide) ?_
  refine step ha33 h16 (by decide) ?_
  refine step ht0 h17 (by decide) ?_
  refine step ht1 h18 (by decide) ?_
  refine step ht2 h19 (by decide) ?_
  exact step ht3 htail (by decide) rfl

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR
