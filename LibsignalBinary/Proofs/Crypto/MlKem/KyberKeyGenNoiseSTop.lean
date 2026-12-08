/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTrackSpecs -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSBase
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSKeccak
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSCbd
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSNtt1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSNtt2
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs

/-!
# Complete `sHat` Sampling & NTT Assembly (`KyberKeyGenNoiseSTop`)

Composes `KyberKeyGenNoiseSKeccak` and four unrolled iterations of
`KyberKeyGenNoiseSCbd` → `KyberKeyGenNoiseSNtt1` → `KyberKeyGenNoiseSNtt2` →
`+0x5110: b.ne +0x3b4c`, discharging `TrackB1Spec` (`+0x376c → +0x5114`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSTop

open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac Entails MachineRegs Reaches SepProp StackBelow
  ptsTo ptsToUninit ptsToUninit_add ptsTo_uninit_of_full regsOwn subPState
  sepConj_elim_right sepConj_mono sepConj_mono_left sepConj_mono_right
  bupd_frame_l bupd_frame_r bupd_mono bupd_trans pers_dup
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open CryptoGames.SHA3 (shake256List)
open CryptoGames.MLKEM (Poly Poly16 zeroPoly polyNtt samplePolyCbd2 sampleVecCbd2)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (zetaAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (poly32Bytes poly32Bytes_length)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (vecBinomAfter8)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure (binomNtt_cbd2_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure (poly32Bytes_nttBinom_cbd2)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenPlacement KyberKeyGenLoadedCtx ctx_kyberKeyGenNeon
  polyVec4Sep Vec4Represents kgCbd2CstSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTrackSpecs (TrackB1Spec)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSBase (
  kgNoiseSLoopHdrOff kgNoiseSLoopBackOff KgSLoopInv kgNoiseS4Bufs
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSKeccak (kg_noiseS_keccak_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSCbd (kg_noiseS_cbd_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSNtt1 (kg_noiseS_ntt1_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSNtt2 (kg_noiseS_ntt2_ok)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (neonPolyNttBinomial16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (shake256List_length)

/-! ## 1. Back-Edge Branch Sub-Atom (`+0x5110: b.ne +0x3b4c`) -/

private theorem kyberKeyGenNeonAtom_len : kyberKeyGenNeonAtom.bytes.length = 0x72d4 := by
  decide +kernel

private def kgSBranchBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x5110 4

private def kgSBranchSubAtom : CodeAtom := subAtom 1411 kgSBranchBytes

set_option maxRecDepth 4000 in
private theorem kgSBranch_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgSBranchSubAtom
        (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x5110#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 4) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by rw [kyberKeyGenNeonAtom_len]; omega) (by decide +kernel)

private theorem kgSBranch_enter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hBody : Reaches onExit
      ((shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x5110#64)).atomAddr kgSBranchSubAtom.id + 0#64)
      (CodeAtomLoaded kgSBranchSubAtom
         (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x5110#64)) ∗
       regsOwn rb ∗ (KyberKeyGenLoadedCtx pl ∗ R)) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgNoiseSLoopBackOff)
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  have hSub : KyberKeyGenLoadedCtx pl ⊢
      CodeAtomLoaded kgSBranchSubAtom
        (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x5110#64)) :=
    (ctx_kyberKeyGenNeon pl).trans (kgSBranch_sub pl)
  have hDup : (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ R) ⊢
      CodeAtomLoaded kgSBranchSubAtom
        (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x5110#64)) ∗
      regsOwn rb ∗ (KyberKeyGenLoadedCtx pl ∗ R) := by
    conv => lhs; lhs; rw [pers_dup (KyberKeyGenLoadedCtx pl)]
    exact Entails.trans
      (sepConj_mono (sepConj_mono hSub (Entails.refl _)) (Entails.refl _))
      (by sep_perm)
  rw [show pl.atomAddr kyberKeyGenNeonAtom.id + kgNoiseSLoopBackOff =
      (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x5110#64)).atomAddr kgSBranchSubAtom.id + 0#64 by
        dsimp only [kgNoiseSLoopBackOff, shiftPl]; rw [BitVec.add_zero]]
  exact Reaches.mono_pre hDup hBody

private theorem drop_branch_sub (subP ctxP rP restP : SepProp) :
    (subP ∗ rP ∗ (ctxP ∗ restP)) ⊢ ctxP ∗ rP ∗ restP :=
  Entails.trans (sepConj_elim_right _ _) (by sep_perm)

private theorem step_kg_nttS_branch_taken {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {idx1 : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpst : rb.pstate = subPState idx1 4#64) (_hne : (idx1 != 4#64) = true)
    (hNext : Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgNoiseSLoopHdrOff)
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgNoiseSLoopBackOff)
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  refine kgSBranch_enter ?_
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pst, fpsr, sr⟩
  dsimp only at hpst; subst hpst; sym_branch _hbr
  dsimp only [shiftPl]
  rw [show (pl.atomAddr kyberKeyGenNeonAtom.id + 0x5110#64) - 0x15c4#64 =
      pl.atomAddr kyberKeyGenNeonAtom.id + kgNoiseSLoopHdrOff by
        dsimp only [kgNoiseSLoopHdrOff]; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
  exact Reaches.mono_pre (drop_branch_sub _ _ _ _) hNext

private theorem step_kg_nttS_branch_exit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpst : rb.pstate = subPState 4#64 4#64)
    (hNext : Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x5114#64)
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgNoiseSLoopBackOff)
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  refine kgSBranch_enter ?_
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pst, fpsr, sr⟩
  dsimp only at hpst; subst hpst; sym_branch _hbr
  dsimp only [shiftPl]
  rw [show (pl.atomAddr kyberKeyGenNeonAtom.id + 0x5110#64) + 4#64 =
      pl.atomAddr kyberKeyGenNeonAtom.id + 0x5114#64 by rw [BitVec.add_assoc]; rfl]
  exact Reaches.mono_pre (drop_branch_sub _ _ _ _) hNext

/-! ## 2. Address, Vector, & Uninit-Demotion Helpers -/

private theorem sp_off_align_bnd {sp : BitVec 64} {off sz : Nat}
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hoff16 : off % 16 = 0 := by decide) (hoff_hi : off + sz ≤ 0x6400 := by decide)
    (hsz_pos : 0 < sz := by decide) :
    (sp + BitVec.ofNat 64 off).toNat % 16 = 0 ∧
      (sp + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have hoff_v : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsum : (sp + BitVec.ofNat 64 off).toNat = sp.toNat + off := by
    rw [BitVec.toNat_add, hoff_v, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem map_ofFn_getD_4 (f : Fin 4 → Poly) (g : Poly → Poly) :
    ((Array.ofFn f).map g).getD 0 zeroPoly = g (f 0) ∧
    ((Array.ofFn f).map g).getD 1 zeroPoly = g (f 1) ∧
    ((Array.ofFn f).map g).getD 2 zeroPoly = g (f 2) ∧
    ((Array.ofFn f).map g).getD 3 zeroPoly = g (f 3) := by
  rw [Array.map_ofFn]
  unfold Array.getD
  have hsz : (Array.ofFn (g ∘ f)).size = 4 := Array.size_ofFn
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    { simp only [hsz, Nat.reduceLT, ↓reduceDIte]; exact Array.getElem_ofFn (h := by simp) }

private theorem sampleVecCbd2_4_getD {sigma : List (BitVec 8)} (_hsig : sigma.length = 32) :
    let v := (sampleVecCbd2 4 sigma 0).map polyNtt
    v.getD 0 zeroPoly = polyNtt (samplePolyCbd2 (shake256List 128 (sigma.take 32 ++ [0#8]))) ∧
    v.getD 1 zeroPoly = polyNtt (samplePolyCbd2 (shake256List 128 (sigma.take 32 ++ [1#8]))) ∧
    v.getD 2 zeroPoly = polyNtt (samplePolyCbd2 (shake256List 128 (sigma.take 32 ++ [2#8]))) ∧
    v.getD 3 zeroPoly = polyNtt (samplePolyCbd2 (shake256List 128 (sigma.take 32 ++ [3#8]))) := by
  unfold sampleVecCbd2
  exact map_ofFn_getD_4 _ polyNtt

private def mkVec4Poly16 (p0 p1 p2 p3 : Poly16) : Fin 4 → Poly16
  | ⟨0, _⟩ => p0
  | ⟨1, _⟩ => p1
  | ⟨2, _⟩ => p2
  | ⟨3, _⟩ => p3

private theorem bupd_sep_pair {P1 P2 Q1 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) := by
  have ha := Entails.trans (sepConj_mono_left P2 h1) (bupd_frame_r Q1 P2)
  have hb := Entails.trans (sepConj_mono_right Q1 h2) (bupd_frame_l Q1 Q2)
  have hc := Entails.trans ha (bupd_mono hb)
  rwa [bupd_trans] at hc

private theorem kgNoiseS4Bufs_to_uninit (sp : BitVec 64) (sigma : List (BitVec 8)) :
    kgNoiseS4Bufs sp sigma ⊢ |==> ptsToUninit (sp + 0x5250#64) 0x0200 := by
  unfold kgNoiseS4Bufs
  dsimp only
  have h0 : ptsTo (sp + 0x5250#64) .full (shake256List 128 (sigma.take 32 ++ [0#8])) ⊢
      |==> ptsToUninit (sp + 0x5250#64) 128 := by
    simpa [shake256List_length] using
      ptsTo_uninit_of_full (sp + 0x5250#64) (shake256List 128 (sigma.take 32 ++ [0#8]))
  have h1 : ptsTo (sp + 0x52d0#64) .full (shake256List 128 (sigma.take 32 ++ [1#8])) ⊢
      |==> ptsToUninit (sp + 0x52d0#64) 128 := by
    simpa [shake256List_length] using
      ptsTo_uninit_of_full (sp + 0x52d0#64) (shake256List 128 (sigma.take 32 ++ [1#8]))
  have h2 : ptsTo (sp + 0x5350#64) .full (shake256List 128 (sigma.take 32 ++ [2#8])) ⊢
      |==> ptsToUninit (sp + 0x5350#64) 128 := by
    simpa [shake256List_length] using
      ptsTo_uninit_of_full (sp + 0x5350#64) (shake256List 128 (sigma.take 32 ++ [2#8]))
  have h3 : ptsTo (sp + 0x53d0#64) .full (shake256List 128 (sigma.take 32 ++ [3#8])) ⊢
      |==> ptsToUninit (sp + 0x53d0#64) 128 := by
    simpa [shake256List_length] using
      ptsTo_uninit_of_full (sp + 0x53d0#64) (shake256List 128 (sigma.take 32 ++ [3#8]))
  have hmerge :
      (ptsToUninit (sp + 0x5250#64) 128 ∗ ptsToUninit (sp + 0x52d0#64) 128 ∗
       ptsToUninit (sp + 0x5350#64) 128 ∗ ptsToUninit (sp + 0x53d0#64) 128) =
      ptsToUninit (sp + 0x5250#64) 0x0200 := by
    rw [show (0x0200 : Nat) = 128 + (128 + (128 + 128)) from rfl,
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  rw [← hmerge]
  exact bupd_sep_pair h0 (bupd_sep_pair h1 (bupd_sep_pair h2 h3))

/-! ## 3. Single-Iteration Stepper (`+0x3b4c → +0x5110`) & Full `sHat` Assembly -/

private theorem step_kg_nttS_one_iter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl)
    (rb : MachineRegs) {sp prfPtr outPtr idx : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hbs : bs.length = 128)
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hprf_bnd : prfPtr.toNat + 128 ≤ 2 ^ 64)
    (hout16 : outPtr.toNat % 16 = 0) (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
    (hout_shift : (sp + 0x21d0#64) + (idx <<< 9) = outPtr)
    (hinv : KgSLoopInv sp (pl.atomAddr zetaAtom.id) rb)
    (hx1 : rb.x1 = idx) (hx4 : rb.x4 = prfPtr) (hx9 : rb.x9 = outPtr + 16#64)
    (hcont : ∀ rb' : MachineRegs,
      let pOut := neonPolyNttBinomial16 (neonCbd2Poly16 bs)
      KgSLoopInv sp (pl.atomAddr zetaAtom.id) rb' →
      rb'.x1 = idx + 1#64 →
      rb'.x4 = prfPtr + 128#64 →
      rb'.x9 = (outPtr + 512#64) + 16#64 →
      rb'.pstate = subPState (idx + 1#64) 4#64 →
      PolyBounded16 1664 pOut →
      PolyRepresents pOut (polyNtt (samplePolyCbd2 bs)) →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgNoiseSLoopBackOff)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb' ∗
         kgCbd2CstSlots sp ∗
         ptsTo prfPtr dq bs ∗
         ptsToUninit (sp + 0x0680#64) 0x0170 ∗
         ptsToUninit (sp + 0x0950#64) 0x0200 ∗
         ptsToUninit (sp + 0x6358#64) 8 ∗
         ptsTo outPtr .full (poly32Bytes (PolyVec128 pOut)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgNoiseSLoopHdrOff)
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
       kgCbd2CstSlots sp ∗
       ptsTo prfPtr dq bs ∗
       ptsToUninit (sp + 0x0680#64) 0x0170 ∗
       ptsToUninit (sp + 0x0950#64) 0x0200 ∗
       ptsToUninit (sp + 0x6358#64) 8 ∗
       ptsToUninit outPtr 512 ∗ R) post := by
  refine Reaches.mono_pre (by sep_perm)
    (kg_noiseS_cbd_ok.run hpl (dq := dq) hbs hsp16 hsp_bnd hprf_bnd hinv hx1 hx4 hx9
      (R := ptsToUninit outPtr 512 ∗ R)
      fun rb1 hinv1 hx1_1 hx2_1 hx4_1 hx9_1 => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (kg_noiseS_ntt1_ok.run hpl (v := PolyVec128 (neonCbd2Poly16 bs))
      hsp16 hsp_bnd hout16 hout_bnd hout_shift hinv1 hx1_1 hx2_1 hx4_1 hx9_1
      (R := ptsTo prfPtr dq bs ∗ ptsToUninit (sp + 0x6358#64) 8 ∗ R)
      fun rb2 hinv2 hx1_2 hx2_2 hx3_2 hx4_2 hx9_2 hx10_2 hv6_2 hv17_2 => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (kg_noiseS_ntt2_ok.run hpl (u := vecBinomAfter8 (PolyVec128 (neonCbd2Poly16 bs)))
      hsp16 hsp_bnd hout16 hout_bnd hinv2 hx1_2 hx2_2 hx3_2 hx4_2 hx9_2 hx10_2
      hv6_2 hv17_2
      (R := ptsToUninit (sp + 0x0680#64) 0x0170 ∗
        ptsTo (sp + 0x0950#64) .full (poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))) ∗
        ptsTo prfPtr dq bs ∗ ptsToUninit (sp + 0x6358#64) 8 ∗ R)
      fun rb3 hinv3 hx1_3 hx4_3 hx9_3 hpst_3 => ?_)
  rw [poly32Bytes_nttBinom_cbd2 bs]
  obtain ⟨hbnd, hrep⟩ := binomNtt_cbd2_spec hbs
  have hdemote :
      ptsTo (sp + 0x0950#64) .full (poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))) ⊢
        |==> ptsToUninit (sp + 0x0950#64) 0x0200 := by
    simpa [poly32Bytes_length] using
      ptsTo_uninit_of_full (sp + 0x0950#64) (poly32Bytes (PolyVec128 (neonCbd2Poly16 bs)))
  refine Reaches.bupd_left ?_
    (hcont rb3 hinv3 hx1_3 hx4_3 hx9_3 hpst_3 hbnd hrep)
  refine Entails.trans
    (show (KyberKeyGenLoadedCtx pl ∗ regsOwn rb3 ∗ kgCbd2CstSlots sp ∗
            ptsTo outPtr .full (poly32Bytes (PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 bs)))) ∗
            ptsToUninit (sp + 0x0680#64) 0x0170 ∗
            ptsTo (sp + 0x0950#64) .full (poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))) ∗
            ptsTo prfPtr dq bs ∗ ptsToUninit (sp + 0x6358#64) 8 ∗ R) ⊢
          ptsTo (sp + 0x0950#64) .full (poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))) ∗
          (KyberKeyGenLoadedCtx pl ∗ regsOwn rb3 ∗ kgCbd2CstSlots sp ∗
           ptsTo prfPtr dq bs ∗ ptsToUninit (sp + 0x0680#64) 0x0170 ∗
           ptsToUninit (sp + 0x6358#64) 8 ∗
           ptsTo outPtr .full (poly32Bytes (PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 bs)))) ∗ R)
      by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ hdemote) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  exact bupd_mono (by sep_perm)

/-- Composes `kg_noiseS_keccak_ok` and 4 iterations of `cbd2` + NTT + `+0x5110: b.ne +0x3b4c`
into `TrackB1Spec`. -/
theorem kg_trackB1_spec : TrackB1Spec := by
  constructor
  intro onExit pl hpl hk sp remCap sigma rb1 R post hsig hsp16 hsp_bnd hrem
    hrb_sp hrb_fp hrb_x24 hrb_x25 hcont
  refine kg_noiseS_keccak_ok.run hpl hk hsig hsp16 hsp_bnd hrem hrb_sp hrb_fp hrb_x24 hrb_x25
    fun rb0 hinv0 hx1_0 hx4_0 hx9_0 => ?_
  -- Split temporary scratch & 4-poly `sHat` output buffer into per-iteration chunks.
  have h0950_split : ptsToUninit (sp + 0x0950#64) 0x1880 =
      (ptsToUninit (sp + 0x0950#64) 0x0200 ∗ ptsToUninit (sp + 0x0b50#64) 0x1680) := by
    rw [show (0x1880 : Nat) = 0x0200 + 0x1680 from rfl, ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  have h5450_split : ptsToUninit (sp + 0x5450#64) 0x0f10 =
      (ptsToUninit (sp + 0x5450#64) 0x0f08 ∗ ptsToUninit (sp + 0x6358#64) 8) := by
    rw [show (0x0f10 : Nat) = 0x0f08 + 8 from rfl, ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  have h21d0_split : ptsToUninit (sp + 0x21d0#64) 0x0800 =
      (ptsToUninit (sp + 0x21d0#64) 512 ∗ ptsToUninit (sp + 0x23d0#64) 512 ∗
       ptsToUninit (sp + 0x25d0#64) 512 ∗ ptsToUninit (sp + 0x27d0#64) 512) := by
    rw [show (0x0800 : Nat) = 512 + (512 + (512 + 512)) from rfl,
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  rw [h0950_split, h5450_split, h21d0_split]
  unfold kgNoiseS4Bufs; dsimp only
  -- Address alignment & no-wrap bounds for the 4 PRF inputs and 4 output polynomials.
  have ⟨_, hprf0_bnd⟩ := sp_off_align_bnd (off := 0x5250) (sz := 128) hsp16 hsp_bnd
  have ⟨_, hprf1_bnd⟩ := sp_off_align_bnd (off := 0x52d0) (sz := 128) hsp16 hsp_bnd
  have ⟨_, hprf2_bnd⟩ := sp_off_align_bnd (off := 0x5350) (sz := 128) hsp16 hsp_bnd
  have ⟨_, hprf3_bnd⟩ := sp_off_align_bnd (off := 0x53d0) (sz := 128) hsp16 hsp_bnd
  have ⟨ho0_16, ho0_bnd⟩ := sp_off_align_bnd (off := 0x21d0) (sz := 512) hsp16 hsp_bnd
  have ⟨ho1_16, ho1_bnd⟩ := sp_off_align_bnd (off := 0x23d0) (sz := 512) hsp16 hsp_bnd
  have ⟨ho2_16, ho2_bnd⟩ := sp_off_align_bnd (off := 0x25d0) (sz := 512) hsp16 hsp_bnd
  have ⟨ho3_16, ho3_bnd⟩ := sp_off_align_bnd (off := 0x27d0) (sz := 512) hsp16 hsp_bnd
  let prf0 := shake256List 128 (sigma.take 32 ++ [0#8])
  let prf1 := shake256List 128 (sigma.take 32 ++ [1#8])
  let prf2 := shake256List 128 (sigma.take 32 ++ [2#8])
  let prf3 := shake256List 128 (sigma.take 32 ++ [3#8])
  -- Iteration 0 (`idx = 0`, `outPtr = sp + 0x21d0`)
  refine Reaches.mono_pre (by sep_perm)
    (step_kg_nttS_one_iter hpl rb0 (dq := .full) (bs := prf0) (shake256List_length 128 _)
      hsp16 hsp_bnd hprf0_bnd ho0_16 ho0_bnd
      (by change (sp + 0x21d0#64) + 0#64 = sp + 0x21d0#64; exact BitVec.add_zero _)
      hinv0 hx1_0 hx4_0 hx9_0
      (R := StackBelow sp remCap ∗ ptsToUninit (sp + 0x0040#64) 0x0620 ∗
        ptsToUninit (sp + 0x0b50#64) 0x1680 ∗
        ptsToUninit (sp + 0x23d0#64) 512 ∗ ptsToUninit (sp + 0x25d0#64) 512 ∗
        ptsToUninit (sp + 0x27d0#64) 512 ∗
        ptsToUninit (sp + 0x51d0#64) 0x0040 ∗ ptsTo (sp + 0x5210#64) .full sigma ∗
        ptsToUninit (sp + 0x5230#64) 0x0020 ∗
        ptsTo (sp + 0x52d0#64) .full prf1 ∗ ptsTo (sp + 0x5350#64) .full prf2 ∗
        ptsTo (sp + 0x53d0#64) .full prf3 ∗ ptsToUninit (sp + 0x5450#64) 0x0f08 ∗ R)
      fun rb_1 hinv_1 hx1_1 hx4_1 hx9_1 hpst_1 hB0 hR0 => ?_)
  have hx1_1' : rb_1.x1 = 1#64 := by simpa using hx1_1
  have hpst_1' : rb_1.pstate = subPState 1#64 4#64 := by simpa using hpst_1
  have hx4_1' : rb_1.x4 = sp + 0x52d0#64 := by rw [hx4_1, BitVec.add_assoc]; congr 1
  have hx9_1' : rb_1.x9 = (sp + 0x23d0#64) + 16#64 := by
    rw [hx9_1, show (sp + 0x21d0#64) + 512#64 = sp + 0x23d0#64 by rw [BitVec.add_assoc]; congr 1]
  refine step_kg_nttS_branch_taken hpst_1' (by decide) ?_
  -- Iteration 1 (`idx = 1`, `outPtr = sp + 0x23d0`)
  refine Reaches.mono_pre (by sep_perm)
    (step_kg_nttS_one_iter hpl rb_1 (dq := .full) (bs := prf1) (shake256List_length 128 _)
      hsp16 hsp_bnd hprf1_bnd ho1_16 ho1_bnd
      (by change (sp + 0x21d0#64) + 0x0200#64 = sp + 0x23d0#64; rw [BitVec.add_assoc]; congr 1)
      hinv_1 hx1_1' hx4_1' hx9_1'
      (R := StackBelow sp remCap ∗ ptsToUninit (sp + 0x0040#64) 0x0620 ∗
        ptsToUninit (sp + 0x0b50#64) 0x1680 ∗
        ptsTo (sp + 0x21d0#64) .full (poly32Bytes (PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 prf0)))) ∗
        ptsToUninit (sp + 0x25d0#64) 512 ∗ ptsToUninit (sp + 0x27d0#64) 512 ∗
        ptsToUninit (sp + 0x51d0#64) 0x0040 ∗ ptsTo (sp + 0x5210#64) .full sigma ∗
        ptsToUninit (sp + 0x5230#64) 0x0020 ∗
        ptsTo (sp + 0x5250#64) .full prf0 ∗ ptsTo (sp + 0x5350#64) .full prf2 ∗
        ptsTo (sp + 0x53d0#64) .full prf3 ∗ ptsToUninit (sp + 0x5450#64) 0x0f08 ∗ R)
      fun rb_2 hinv_2 hx1_2 hx4_2 hx9_2 hpst_2 hB1 hR1 => ?_)
  have hx1_2' : rb_2.x1 = 2#64 := by simpa using hx1_2
  have hpst_2' : rb_2.pstate = subPState 2#64 4#64 := by simpa using hpst_2
  have hx4_2' : rb_2.x4 = sp + 0x5350#64 := by rw [hx4_2, BitVec.add_assoc]; congr 1
  have hx9_2' : rb_2.x9 = (sp + 0x25d0#64) + 16#64 := by
    rw [hx9_2, show (sp + 0x23d0#64) + 512#64 = sp + 0x25d0#64 by rw [BitVec.add_assoc]; congr 1]
  refine step_kg_nttS_branch_taken hpst_2' (by decide) ?_
  -- Iteration 2 (`idx = 2`, `outPtr = sp + 0x25d0`)
  refine Reaches.mono_pre (by sep_perm)
    (step_kg_nttS_one_iter hpl rb_2 (dq := .full) (bs := prf2) (shake256List_length 128 _)
      hsp16 hsp_bnd hprf2_bnd ho2_16 ho2_bnd
      (by change (sp + 0x21d0#64) + 0x0400#64 = sp + 0x25d0#64; rw [BitVec.add_assoc]; congr 1)
      hinv_2 hx1_2' hx4_2' hx9_2'
      (R := StackBelow sp remCap ∗ ptsToUninit (sp + 0x0040#64) 0x0620 ∗
        ptsToUninit (sp + 0x0b50#64) 0x1680 ∗
        ptsTo (sp + 0x21d0#64) .full (poly32Bytes (PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 prf0)))) ∗
        ptsTo (sp + 0x23d0#64) .full (poly32Bytes (PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 prf1)))) ∗
        ptsToUninit (sp + 0x27d0#64) 512 ∗
        ptsToUninit (sp + 0x51d0#64) 0x0040 ∗ ptsTo (sp + 0x5210#64) .full sigma ∗
        ptsToUninit (sp + 0x5230#64) 0x0020 ∗
        ptsTo (sp + 0x5250#64) .full prf0 ∗ ptsTo (sp + 0x52d0#64) .full prf1 ∗
        ptsTo (sp + 0x53d0#64) .full prf3 ∗ ptsToUninit (sp + 0x5450#64) 0x0f08 ∗ R)
      fun rb_3 hinv_3 hx1_3 hx4_3 hx9_3 hpst_3 hB2 hR2 => ?_)
  have hx1_3' : rb_3.x1 = 3#64 := by simpa using hx1_3
  have hpst_3' : rb_3.pstate = subPState 3#64 4#64 := by simpa using hpst_3
  have hx4_3' : rb_3.x4 = sp + 0x53d0#64 := by rw [hx4_3, BitVec.add_assoc]; congr 1
  have hx9_3' : rb_3.x9 = (sp + 0x27d0#64) + 16#64 := by
    rw [hx9_3, show (sp + 0x25d0#64) + 512#64 = sp + 0x27d0#64 by rw [BitVec.add_assoc]; congr 1]
  refine step_kg_nttS_branch_taken hpst_3' (by decide) ?_
  -- Iteration 3 (`idx = 3`, `outPtr = sp + 0x27d0`)
  refine Reaches.mono_pre (by sep_perm)
    (step_kg_nttS_one_iter hpl rb_3 (dq := .full) (bs := prf3) (shake256List_length 128 _)
      hsp16 hsp_bnd hprf3_bnd ho3_16 ho3_bnd
      (by change (sp + 0x21d0#64) + 0x0600#64 = sp + 0x27d0#64; rw [BitVec.add_assoc]; congr 1)
      hinv_3 hx1_3' hx4_3' hx9_3'
      (R := StackBelow sp remCap ∗ ptsToUninit (sp + 0x0040#64) 0x0620 ∗
        ptsToUninit (sp + 0x0b50#64) 0x1680 ∗
        ptsTo (sp + 0x21d0#64) .full (poly32Bytes (PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 prf0)))) ∗
        ptsTo (sp + 0x23d0#64) .full (poly32Bytes (PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 prf1)))) ∗
        ptsTo (sp + 0x25d0#64) .full (poly32Bytes (PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 prf2)))) ∗
        ptsToUninit (sp + 0x51d0#64) 0x0040 ∗ ptsTo (sp + 0x5210#64) .full sigma ∗
        ptsToUninit (sp + 0x5230#64) 0x0020 ∗
        ptsTo (sp + 0x5250#64) .full prf0 ∗ ptsTo (sp + 0x52d0#64) .full prf1 ∗
        ptsTo (sp + 0x5350#64) .full prf2 ∗ ptsToUninit (sp + 0x5450#64) 0x0f08 ∗ R)
      fun rb_4 hinv_4 _ _ _ hpst_4 hB3 hR3 => ?_)
  have hpst_4' : rb_4.pstate = subPState 4#64 4#64 := by simpa using hpst_4
  refine step_kg_nttS_branch_exit hpst_4' ?_
  -- Assemble `sHat16 : Fin 4 → Poly16`, prove `Vec4Represents`, and demote `kgNoiseS4Bufs` to uninit.
  let p0 := neonPolyNttBinomial16 (neonCbd2Poly16 prf0)
  let p1 := neonPolyNttBinomial16 (neonCbd2Poly16 prf1)
  let p2 := neonPolyNttBinomial16 (neonCbd2Poly16 prf2)
  let p3 := neonPolyNttBinomial16 (neonCbd2Poly16 prf3)
  let sHat16 := mkVec4Poly16 p0 p1 p2 p3
  obtain ⟨hS0, hS1, hS2, hS3⟩ := sampleVecCbd2_4_getD hsig
  have hsHat : Vec4Represents 1664 sHat16 ((sampleVecCbd2 4 sigma 0).map polyNtt) := by
    intro ⟨i, hi⟩
    match i with
    | 0 => change PolyBounded16 _ p0 ∧ PolyRepresents p0 _; rw [hS0]; exact ⟨hB0, hR0⟩
    | 1 => change PolyBounded16 _ p1 ∧ PolyRepresents p1 _; rw [hS1]; exact ⟨hB1, hR1⟩
    | 2 => change PolyBounded16 _ p2 ∧ PolyRepresents p2 _; rw [hS2]; exact ⟨hB2, hR2⟩
    | 3 => change PolyBounded16 _ p3 ∧ PolyRepresents p3 _; rw [hS3]; exact ⟨hB3, hR3⟩
    | _ + 4 => omega
  have hpoly4 :
      polyVec4Sep (sp + 0x21d0#64) .full sHat16 =
      (ptsTo (sp + 0x21d0#64) .full (poly32Bytes (PolyVec128 p0)) ∗
       ptsTo (sp + 0x23d0#64) .full (poly32Bytes (PolyVec128 p1)) ∗
       ptsTo (sp + 0x25d0#64) .full (poly32Bytes (PolyVec128 p2)) ∗
       ptsTo (sp + 0x27d0#64) .full (poly32Bytes (PolyVec128 p3))) := by
    unfold polyVec4Sep sHat16 mkVec4Poly16
    simp only [BitVec.add_assoc]; rfl
  have h5230_merge :
      (ptsToUninit (sp + 0x5230#64) 0x0020 ∗ ptsToUninit (sp + 0x5250#64) 0x0200 ∗
       ptsToUninit (sp + 0x5450#64) 0x0f08 ∗ ptsToUninit (sp + 0x6358#64) 8) =
      ptsToUninit (sp + 0x5230#64) 0x1130 := by
    rw [show (0x1130 : Nat) = 0x0020 + (0x0200 + (0x0f08 + 8)) from rfl,
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  refine Reaches.bupd_left ?_
    (hcont rb_4 sHat16 hinv_4.hsp hinv_4.hx29 hinv_4.hx19 hinv_4.hx24 hsHat)
  rw [hpoly4, h0950_split, ← h5230_merge]
  have hdem := kgNoiseS4Bufs_to_uninit sp sigma
  refine Entails.trans
    (show _ ⊢ kgNoiseS4Bufs sp sigma ∗
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb_4 ∗ StackBelow sp remCap ∗
         ptsToUninit (sp + 0x0040#64) 0x0620 ∗
         ptsToUninit (sp + 0x0680#64) 0x0170 ∗
         kgCbd2CstSlots sp ∗
         ptsToUninit (sp + 0x0950#64) 0x0200 ∗
         ptsToUninit (sp + 0x0b50#64) 0x1680 ∗
         ptsTo (sp + 0x21d0#64) .full (poly32Bytes (PolyVec128 p0)) ∗
         ptsTo (sp + 0x23d0#64) .full (poly32Bytes (PolyVec128 p1)) ∗
         ptsTo (sp + 0x25d0#64) .full (poly32Bytes (PolyVec128 p2)) ∗
         ptsTo (sp + 0x27d0#64) .full (poly32Bytes (PolyVec128 p3)) ∗
         ptsToUninit (sp + 0x51d0#64) 0x0040 ∗
         ptsTo (sp + 0x5210#64) .full sigma ∗
         ptsToUninit (sp + 0x5230#64) 0x0020 ∗
         ptsToUninit (sp + 0x5450#64) 0x0f08 ∗
         ptsToUninit (sp + 0x6358#64) 8 ∗ R)
      by unfold kgNoiseS4Bufs; dsimp only [prf0, prf1, prf2, prf3, p0, p1, p2, p3]; sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ hdem) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  exact bupd_mono (by sep_perm)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSTop
