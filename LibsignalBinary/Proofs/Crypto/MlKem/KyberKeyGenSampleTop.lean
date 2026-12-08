/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTrackSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSamplePrologue
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleKeccak1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleKeccak2
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleKeccak3
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleRej1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleRej2
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleRow

/-!
# Full `4 × 4` `SampleNTT` Assembly (`KyberKeyGenSampleTop`)

Assembles:
1. Outer column-loop header dispatch `step_kg_col_hdr_cont` (`+0x023c → +0x025c`) and
   `step_kg_col_hdr_exit` (`+0x023c → +0x376c`).
2. `onExit`-polymorphic single-column initial pass `step_kg_col_init3` (`+0x025c → +0x31d0 | +0x240c`)
   and terminating single-column stepper `step_kg_col_term` (`+0x025c → +0x023c`), both reused by
   `KyberKeyGenSampleDiv`.
3. Full `TrackASpec` (`+0x0044 → +0x376c`, `kg_trackA_spec`) composing `KyberKeyGenSamplePrologue`,
   four column iterations, `step_kg_col_hdr_exit`, and `kgRowConsts_to_uninit`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleTop

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Entails MachineRegs Reaches SepProp StackBelow
  ptsTo ptsToUninit ptsToUninit_add ptsTo_uninit_of_full regsOwn
  sepConj_elim_right sepConj_mono sepConj_mono_left sepConj_mono_right
  bupd_frame_l bupd_frame_r bupd_mono bupd_trans pers_dup
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open CryptoGames.SHA3 (sha3_512List)
open CryptoGames.MLKEM (Poly16 sampleNtt sampleMatrixWith)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakAbsorb keccakPermuteN
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (sha3_512List_length)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak (shake128Seed)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (cnts4 slots4)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (
  RowClampedInv row_extra_lt_budget
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenPlacement KyberKeyGenLoadedCtx ctx_kyberKeyGenNeon
  kgHeaderSep aMat16Sep Mat4Represents
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTrackSpecs (TrackASpec)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase (
  Col4Terminates col4Terminates_of_matrix col4_extra_budget_exists
  Col4Represents aColSep aColUninit aMat16Sep_eq_cols aMatUninit_eq_cols
  kgColHdrOff kgColBodyOff kgRefillHdrOff kgPostRefillOff
  KgColRegs KgPostSqzRegs KgColEndRegs
  kgRowConsts kgRowConsts_to_uninit kgScratchUninit kgExtraHdrVState kgExtraHdrSpills
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSamplePrologue (kg_sample_prologue_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleKeccak1 (kg_sample_keccak1_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleKeccak2 (kg_sample_keccak2_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleKeccak3 (kg_sample_keccak3_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleRej1 (kg_sample_rej1_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleRej2 (kg_sample_rej2_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleRow (kg_sample_row_ok)

/-! ## 1. Outer Column-Loop Back-Edge Header (`+0x023c .. +0x0258`, 8i, Relocation-Free) -/

private theorem kyberKeyGenNeonAtom_len : kyberKeyGenNeonAtom.bytes.length = 0x72d4 := by
  decide +kernel

private def kgColHdrBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x023c 32

private def kgColHdrSubAtom : CodeAtom := subAtom 1401 kgColHdrBytes

set_option maxRecDepth 4000 in
private theorem kgColHdr_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgColHdrSubAtom
        (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x023c#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 32) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by rw [kyberKeyGenNeonAtom_len]; omega) (by decide +kernel)

private theorem kgColHdr_enter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {slot88 R : SepProp} {post : BitVec 64 → SepProp}
    (hBody : Reaches onExit
      ((shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x023c#64)).atomAddr kgColHdrSubAtom.id + 0#64)
      (CodeAtomLoaded kgColHdrSubAtom
         (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x023c#64)) ∗
       regsOwn rb ∗ slot88 ∗ (KyberKeyGenLoadedCtx pl ∗ R)) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgColHdrOff)
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ slot88 ∗ R) post := by
  have hSub : KyberKeyGenLoadedCtx pl ⊢
      CodeAtomLoaded kgColHdrSubAtom
        (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x023c#64)) :=
    (ctx_kyberKeyGenNeon pl).trans (kgColHdr_sub pl)
  have hDup : (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ slot88 ∗ R) ⊢
      CodeAtomLoaded kgColHdrSubAtom
        (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x023c#64)) ∗
      regsOwn rb ∗ slot88 ∗ (KyberKeyGenLoadedCtx pl ∗ R) := by
    conv => lhs; lhs; rw [pers_dup (KyberKeyGenLoadedCtx pl)]
    exact Entails.trans
      (sepConj_mono (sepConj_mono hSub (Entails.refl _)) (Entails.refl _))
      (by sep_perm)
  rw [show pl.atomAddr kyberKeyGenNeonAtom.id + kgColHdrOff =
      (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x023c#64)).atomAddr kgColHdrSubAtom.id + 0#64 by
        dsimp only [kgColHdrOff, shiftPl]; rw [BitVec.add_zero]]
  exact Reaches.mono_pre hDup hBody

private theorem drop_hdr_sub (subP ctxP rP sP restP : SepProp) :
    (subP ∗ rP ∗ sP ∗ (ctxP ∗ restP)) ⊢ ctxP ∗ rP ∗ sP ∗ restP :=
  Entails.trans (sepConj_elim_right _ _) (by sep_perm)

private theorem pull6_ctx (ctx r a0 a1 a2 a3 a4 s tail R : SepProp) :
    (ctx ∗ r ∗ (a0 ∗ a1 ∗ a2 ∗ a3 ∗ a4 ∗ s ∗ tail) ∗ R) ⊢
      ctx ∗ r ∗ s ∗ ((a0 ∗ a1 ∗ a2 ∗ a3 ∗ a4 ∗ tail) ∗ R) := by
  have h1 : (a0 ∗ a1 ∗ a2 ∗ a3 ∗ a4 ∗ s ∗ tail) ⊢ (s ∗ (a0 ∗ a1 ∗ a2 ∗ a3 ∗ a4 ∗ tail)) := by
    sep_perm
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ h1))) ?_
  sep_perm

private theorem unpull6_flat (ctx r s a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 b5 b6 b7 R : SepProp) :
    (ctx ∗ r ∗ s ∗ a0 ∗ a1 ∗ a2 ∗ a3 ∗ a4 ∗ b0 ∗ b1 ∗ b2 ∗ b3 ∗ b4 ∗ b5 ∗ b6 ∗ b7 ∗ R) ⊢
      ctx ∗ r ∗ (a0 ∗ a1 ∗ a2 ∗ a3 ∗ a4 ∗ s ∗ b0 ∗ b1 ∗ b2 ∗ b3 ∗ b4 ∗ b5 ∗ b6 ∗ b7) ∗ R := by
  have hB : (b0 ∗ b1 ∗ b2 ∗ b3 ∗ b4 ∗ b5 ∗ b6 ∗ b7 ∗ R) ⊢
      (b0 ∗ b1 ∗ b2 ∗ b3 ∗ b4 ∗ b5 ∗ b6 ∗ b7) ∗ R := by
    have h1 : (b4 ∗ b5 ∗ b6 ∗ b7 ∗ R) ⊢ (b4 ∗ b5 ∗ b6 ∗ b7) ∗ R := by sep_perm
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ h1)))) ?_
    sep_perm
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ hB)))))))) ?_
  have hA : (s ∗ a0 ∗ a1 ∗ a2 ∗ a3 ∗ a4 ∗ ((b0 ∗ b1 ∗ b2 ∗ b3 ∗ b4 ∗ b5 ∗ b6 ∗ b7) ∗ R)) ⊢
      (a0 ∗ a1 ∗ a2 ∗ a3 ∗ a4 ∗ s ∗ (b0 ∗ b1 ∗ b2 ∗ b3 ∗ b4 ∗ b5 ∗ b6 ∗ b7)) ∗ R := by
    sep_perm
  exact sepConj_mono_right _ (sepConj_mono_right _ hA)

private theorem sp88_bnd {sp : BitVec 64} (hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64) :
    (sp + 0x0088#64).toNat + 8 ≤ 2 ^ 64 := by
  have h88 : (0x0088#64 : BitVec 64).toNat = 0x88 := by decide
  rw [BitVec.toNat_add, h88, Nat.mod_eq_of_lt (by omega)]; omega

/-- Outer loop back-edge (`+0x023c → +0x025c`) when `c < 4`: reloads `x22, x25, x26, x28` from
`sp` / `[sp + 0x88]` and falls through to `kgColBodyOff` with full `KgColRegs pl sp c`. -/
theorem step_kg_col_hdr_cont {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} {rho : List (BitVec 8)} {c : Nat}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : c < 4) (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hend : KgColEndRegs pl sp c rb)
    (hcont : ∀ rb' : MachineRegs,
      KgColRegs pl sp c rb' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgColBodyOff)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb' ∗ kgRowConsts sp rho ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgColHdrOff)
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ kgRowConsts sp rho ∗ R) post := by
  have hb88 := sp88_bnd hsp_bnd
  rcases hend with ⟨hsp, hx29, hx1, hx19, hx20, hx23, hx24, hx27⟩
  unfold kgRowConsts
  refine Reaches.mono_pre (pull6_ctx _ _ _ _ _ _ _ _ _ _) (kgColHdr_enter (rb := rb) ?_)
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pst, fpsr, sr⟩
  dsimp only at hsp hx29 hx1 hx19 hx20 hx23 hx24 hx27
  subst hsp hx29 hx1 hx19 hx20 hx23 hx24 hx27
  sym_step; sym_step; sym_step; sym_step; sym_step; sym_step; sym_step
  sym_branch _hbr
  · exfalso
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
      exact Bool.noConfusion _hbr
  dsimp only [shiftPl]
  rw [show (pl.atomAddr kyberKeyGenNeonAtom.id + 0x023c#64) + 0x20#64 =
      pl.atomAddr kyberKeyGenNeonAtom.id + kgColBodyOff by
        dsimp only [kgColBodyOff]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (drop_hdr_sub _ _ _ _ _) ?_
  refine Reaches.mono_pre (unpull6_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (hcont _ ?_)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by dsimp only; rw [BitVec.add_assoc]; rfl,
    rfl, rfl⟩

/-- Outer loop exit (`+0x023c → +0x376c`) when `c = 4`: sets `x25 = sp + 0x5bd0`, preserves
`x24 = sp + 0x61d0`, and branches via `+0x0258: b.eq +0x376c` directly to Track B1 entry. -/
theorem step_kg_col_hdr_exit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} {rho : List (BitVec 8)}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hend : KgColEndRegs pl sp 4 rb)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = sp →
      rb'.x29 = sp + 0x63a0#64 →
      rb'.x24 = sp + 0x61d0#64 →
      rb'.x25 = sp + 0x5bd0#64 →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x376c#64)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb' ∗ kgRowConsts sp rho ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgColHdrOff)
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ kgRowConsts sp rho ∗ R) post := by
  have hb88 := sp88_bnd hsp_bnd
  rcases hend with ⟨hsp, hx29, hx1, hx19, hx20, hx23, hx24, hx27⟩
  unfold kgRowConsts
  refine Reaches.mono_pre (pull6_ctx _ _ _ _ _ _ _ _ _ _) (kgColHdr_enter (rb := rb) ?_)
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pst, fpsr, sr⟩
  dsimp only at hsp hx29 hx1 hx19 hx20 hx23 hx24 hx27
  subst hsp hx29 hx1 hx19 hx20 hx23 hx24 hx27
  sym_step; sym_step; sym_step; sym_step; sym_step; sym_step; sym_step
  sym_branch _hbr
  dsimp only [shiftPl]
  rw [show (pl.atomAddr kyberKeyGenNeonAtom.id + 0x023c#64) + 0x3530#64 =
      pl.atomAddr kyberKeyGenNeonAtom.id + 0x376c#64 by rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (drop_hdr_sub _ _ _ _ _) ?_
  exact Reaches.mono_pre (unpull6_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (hcont _ rfl rfl rfl rfl)

/-! ## 2. Single-Column Initial Pass & Terminating Column Stepper (Reused by `KyberKeyGenSampleDiv`) -/

/-- `onExit`-polymorphic single-column initial pass (`+0x025c → +0x31d0 | +0x240c`) composing
`kg_sample_keccak1_ok` and `kg_sample_keccak2_ok` (supplied with `kg_sample_rej1_ok`). Reused by
`KyberKeyGenSampleDiv`. -/
theorem step_kg_col_init3 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl)
    {sp : BitVec 64} {rho : List (BitVec 8)} {c : Nat}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : c < 4) (hrho : rho.length = 32)
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hcol : KgColRegs pl sp c rb)
    (hcontDone : ∀ (rb' : MachineRegs) (hdr8 : List (BitVec 8))
        (h0 h1 h2 h3 : List (BitVec 16)),
      hdr8.length = 8 →
      KgPostSqzRegs pl sp c rb' →
      RowClampedInv rho c 0 256 256 256 256 h0 h1 h2 h3 →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgPostRefillOff)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb' ∗
         kgRowConsts sp rho ∗
         kgScratchUninit sp ∗
         slots4 (sp + 0x0950#64) h0 h1 h2 h3 ∗
         ptsTo (sp + 0x5250#64) .full hdr8 ∗
         ptsToUninit (sp + 0x5258#64) 2008 ∗
         cnts4 (sp + 0x61d0#64) 256 256 256 256 ∗ R) post)
    (hcontMore : ∀ (rb' : MachineRegs) (hdr8 : List (BitVec 8))
        (d0 d1 d2 d3 : Nat) (h0 h1 h2 h3 : List (BitVec 16)),
      let s0_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho c 0)
      let s1_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho c 1)
      let s2_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho c 2)
      let s3_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho c 3)
      let p0 := keccakPermuteN 2 s0_0
      let p1 := keccakPermuteN 2 s1_0
      let p2 := keccakPermuteN 2 s2_0
      let p3 := keccakPermuteN 2 s3_0
      hdr8.length = 8 →
      KgPostSqzRegs pl sp c rb' →
      kgExtraHdrVState rb' p0 p1 p2 p3 →
      (d0 < 256 ∨ d1 < 256 ∨ d2 < 256 ∨ d3 < 256) →
      RowClampedInv rho c 0 d0 d1 d2 d3 h0 h1 h2 h3 →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillHdrOff)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb' ∗
         kgRowConsts sp rho ∗
         kgExtraHdrSpills sp p0 p1 p2 p3 ∗
         slots4 (sp + 0x0950#64) h0 h1 h2 h3 ∗
         ptsTo (sp + 0x5250#64) .full hdr8 ∗
         ptsToUninit (sp + 0x5258#64) 2008 ∗
         cnts4 (sp + 0x61d0#64) d0 d1 d2 d3 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgColBodyOff)
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
       kgRowConsts sp rho ∗
       kgScratchUninit sp ∗
       ptsToUninit (sp + 0x0950#64) 0x0880 ∗
       ptsToUninit (sp + 0x5250#64) 2016 ∗
       ptsToUninit (sp + 0x61d0#64) 32 ∗ R) post := by
  refine kg_sample_keccak1_ok.run hpl hc hrho hsp16 hsp_bnd hcol fun rb1 hmid1 => ?_
  exact kg_sample_keccak2_ok.run hpl kg_sample_rej1_ok hc hrho hsp16 hsp_bnd
    rfl rfl rfl rfl hmid1 hcontDone hcontMore

private theorem step_kg_extra_loop_fuel {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl)
    {sp : BitVec 64} {rho : List (BitVec 8)} {c W : Nat}
    (hc : c < 4) (hrho : rho.length = 32)
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hW : ∀ r < 4, 256 ≤ (CryptoGames.MLKEM.parseRej12Candidates
      (CryptoGames.MLKEM.shake128FirstBlocks (shake128Seed rho c r) (W + 3))).length)
    (fuel : Nat) :
    ∀ {extra d0 d1 d2 d3 : Nat} {h0 h1 h2 h3 : List (BitVec 16)}
      {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
      W - extra ≤ fuel →
      KgPostSqzRegs pl sp c rb →
      kgExtraHdrVState rb
        (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho c 0)))
        (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho c 1)))
        (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho c 2)))
        (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho c 3))) →
      (d0 < 256 ∨ d1 < 256 ∨ d2 < 256 ∨ d3 < 256) →
      RowClampedInv rho c extra d0 d1 d2 d3 h0 h1 h2 h3 →
      (∀ (rb' : MachineRegs) (extra' : Nat) (h0' h1' h2' h3' : List (BitVec 16)),
        KgPostSqzRegs pl sp c rb' →
        RowClampedInv rho c extra' 256 256 256 256 h0' h1' h2' h3' →
        Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgPostRefillOff)
          (KyberKeyGenLoadedCtx pl ∗ regsOwn rb' ∗
           kgScratchUninit sp ∗
           slots4 (sp + 0x0950#64) h0' h1' h2' h3' ∗
           ptsToUninit (sp + 0x5bd0#64) 672 ∗
           cnts4 (sp + 0x61d0#64) 256 256 256 256 ∗ R) post) →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillHdrOff)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
         kgExtraHdrSpills sp
           (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho c 0)))
           (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho c 1)))
           (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho c 2)))
           (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho c 3))) ∗
         slots4 (sp + 0x0950#64) h0 h1 h2 h3 ∗
         ptsToUninit (sp + 0x5bd0#64) 672 ∗
         cnts4 (sp + 0x61d0#64) d0 d1 d2 d3 ∗ R) post := by
  induction fuel with
  | zero =>
      intro extra d0 d1 d2 d3 h0 h1 h2 h3 rb R post hle _ _ hlt hinv _
      have hltW : extra < W := row_extra_lt_budget hW hinv (by omega)
      omega
  | succ f ih =>
      intro extra d0 d1 d2 d3 h0 h1 h2 h3 rb R post hle hps hv hlt hinv hcont
      have hltW : extra < W := row_extra_lt_budget hW hinv (by omega)
      obtain ⟨_MidV, _MidSpills, hpreK6, hpostK6⟩ := kg_sample_keccak3_ok.refill_split
      refine hpreK6 hsp16 hsp_bnd hps hv
        (R := slots4 (sp + 0x0950#64) h0 h1 h2 h3 ∗ ptsToUninit (sp + 0x5bd0#64) 672 ∗
              cnts4 (sp + 0x61d0#64) d0 d1 d2 d3 ∗ R)
        fun rbM hpsM hvM => ?_
      refine hpostK6 hpl kg_sample_rej2_ok hc hrho hsp16 hsp_bnd rfl rfl rfl rfl hpsM hvM hinv
        (fun rb' h0' h1' h2' h3' hps' hinv' =>
          hcont rb' (extra + 1) h0' h1' h2' h3' hps' hinv')
        (fun rb' d0' d1' d2' d3' h0' h1' h2' h3' hps' hv' hlt' hinv' =>
          ih (by omega) hps' hv' hlt' hinv' hcont)

private theorem bupd_sep_pair {P1 P2 Q1 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) := by
  have ha := Entails.trans (sepConj_mono_left P2 h1) (bupd_frame_r Q1 P2)
  have hb := Entails.trans (sepConj_mono_right Q1 h2) (bupd_frame_l Q1 Q2)
  have hc := Entails.trans ha (bupd_mono hb)
  rwa [bupd_trans] at hc

private theorem cnts4_to_uninit (sp : BitVec 64) (d0 d1 d2 d3 : Nat) :
    cnts4 (sp + 0x61d0#64) d0 d1 d2 d3 ⊢ |==> ptsToUninit (sp + 0x61d0#64) 32 := by
  unfold cnts4
  have h0 : ptsTo (sp + 0x61d0#64) .full (leBytes64 (BitVec.ofNat 64 d0)) ⊢
      |==> ptsToUninit (sp + 0x61d0#64) 8 := by
    simpa [AtomSep.length_leBytes64] using ptsTo_uninit_of_full (sp + 0x61d0#64) (leBytes64 (BitVec.ofNat 64 d0))
  have h1 : ptsTo ((sp + 0x61d0#64) + 8#64) .full (leBytes64 (BitVec.ofNat 64 d1)) ⊢
      |==> ptsToUninit ((sp + 0x61d0#64) + 8#64) 8 := by
    simpa [AtomSep.length_leBytes64] using ptsTo_uninit_of_full ((sp + 0x61d0#64) + 8#64) (leBytes64 (BitVec.ofNat 64 d1))
  have h2 : ptsTo ((sp + 0x61d0#64) + 16#64) .full (leBytes64 (BitVec.ofNat 64 d2)) ⊢
      |==> ptsToUninit ((sp + 0x61d0#64) + 16#64) 8 := by
    simpa [AtomSep.length_leBytes64] using ptsTo_uninit_of_full ((sp + 0x61d0#64) + 16#64) (leBytes64 (BitVec.ofNat 64 d2))
  have h3 : ptsTo ((sp + 0x61d0#64) + 24#64) .full (leBytes64 (BitVec.ofNat 64 d3)) ⊢
      |==> ptsToUninit ((sp + 0x61d0#64) + 24#64) 8 := by
    simpa [AtomSep.length_leBytes64] using ptsTo_uninit_of_full ((sp + 0x61d0#64) + 24#64) (leBytes64 (BitVec.ofNat 64 d3))
  have hmerge :
      (ptsToUninit (sp + 0x61d0#64) 8 ∗ ptsToUninit ((sp + 0x61d0#64) + 8#64) 8 ∗
       ptsToUninit ((sp + 0x61d0#64) + 16#64) 8 ∗ ptsToUninit ((sp + 0x61d0#64) + 24#64) 8) =
      ptsToUninit (sp + 0x61d0#64) 32 := by
    rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl,
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  rw [← hmerge]
  exact bupd_sep_pair h0 (bupd_sep_pair h1 (bupd_sep_pair h2 h3))

private theorem split_5210_window (sp : BitVec 64) :
    ptsToUninit (sp + 0x5210#64) 0x1150 =
      (ptsToUninit (sp + 0x5210#64) 0x0040 ∗
       ptsToUninit (sp + 0x5250#64) 2016 ∗
       ptsToUninit (sp + 0x5a30#64) 0x01a0 ∗
       ptsToUninit (sp + 0x5bd0#64) 672 ∗
       ptsToUninit (sp + 0x5e70#64) 0x0360 ∗
       ptsToUninit (sp + 0x61d0#64) 32 ∗
       ptsToUninit (sp + 0x61f0#64) 0x0170) := by
  rw [show (0x1150 : Nat) = 0x0040 + (2016 + (0x01a0 + (672 + (0x0360 + (32 + 0x0170))))) from rfl]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc]; rfl

/-- `onExit`-polymorphic terminating single-column stepper (`+0x025c → +0x023c`) for any column
`c : Fin 4` satisfying `Col4Terminates rho c.val`. Reused by `KyberKeyGenSampleDiv` for prefix
columns `c < i₀` and by `kg_trackA_spec` for all 4 columns. -/
theorem step_kg_col_term {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl)
    {sp : BitVec 64} {rho : List (BitVec 8)} (c : Fin 4)
    (hterm : Col4Terminates rho c.val)
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hrho : rho.length = 32)
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hcol : KgColRegs pl sp c.val rb)
    (hcont :
      let aMat := sampleMatrixWith sampleNtt 4 rho true
      ∀ (rb1 : MachineRegs) (col16 : Fin 4 → Poly16),
        KgColEndRegs pl sp (c.val + 1) rb1 →
        Col4Represents col16 aMat c →
        Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgColHdrOff)
          (KyberKeyGenLoadedCtx pl ∗ regsOwn rb1 ∗
           kgRowConsts sp rho ∗
           kgScratchUninit sp ∗
           ptsToUninit (sp + 0x0950#64) 0x0880 ∗
           ptsToUninit (sp + 0x5210#64) 0x1150 ∗
           aColSep sp c .full col16 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgColBodyOff)
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
       kgRowConsts sp rho ∗
       kgScratchUninit sp ∗
       ptsToUninit (sp + 0x0950#64) 0x0880 ∗
       ptsToUninit (sp + 0x5210#64) 0x1150 ∗
       aColUninit sp c ∗ R) post := by
  obtain ⟨W, hW⟩ := col4_extra_budget_exists hterm hrho
  have h5258_split : ptsToUninit (sp + 0x5258#64) 2008 =
      (ptsToUninit (sp + 0x5258#64) 0x0200 ∗ ptsToUninit (sp + 0x5458#64) 0x05d8) := by
    rw [show (2008 : Nat) = 0x0200 + 0x05d8 from rfl, ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  have h5250_merge :
      (ptsToUninit (sp + 0x5250#64) 0x0208 ∗ ptsToUninit (sp + 0x5458#64) 0x05d8) =
      ptsToUninit (sp + 0x5250#64) 2016 := by
    rw [show (2016 : Nat) = 0x0208 + 0x05d8 from rfl, ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  have h5bd0_split : ptsToUninit (sp + 0x5bd0#64) 672 =
      (ptsToUninit (sp + 0x5bd0#64) 0x0208 ∗ ptsToUninit (sp + 0x5dd8#64) 0x0098) := by
    rw [show (672 : Nat) = 0x0208 + 0x0098 from rfl, ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  have hfinish :
      ∀ (rbD : MachineRegs) (hdr8 : List (BitVec 8)) (extra : Nat)
        (h0 h1 h2 h3 : List (BitVec 16)),
        hdr8.length = 8 →
        KgPostSqzRegs pl sp c.val rbD →
        RowClampedInv rho c.val extra 256 256 256 256 h0 h1 h2 h3 →
        Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgPostRefillOff)
          (KyberKeyGenLoadedCtx pl ∗ regsOwn rbD ∗
           kgRowConsts sp rho ∗
           kgScratchUninit sp ∗
           slots4 (sp + 0x0950#64) h0 h1 h2 h3 ∗
           ptsTo (sp + 0x5250#64) .full hdr8 ∗
           ptsToUninit (sp + 0x5258#64) 2008 ∗
           ptsToUninit (sp + 0x5bd0#64) 672 ∗
           cnts4 (sp + 0x61d0#64) 256 256 256 256 ∗
           ptsToUninit (sp + 0x5210#64) 0x0040 ∗
           ptsToUninit (sp + 0x5a30#64) 0x01a0 ∗
           ptsToUninit (sp + 0x5e70#64) 0x0360 ∗
           ptsToUninit (sp + 0x61f0#64) 0x0170 ∗
           aColUninit sp c ∗ R) post := by
    intro rbD hdr8 extra h0 h1 h2 h3 hhdr hps hinv
    rw [h5258_split, h5bd0_split]
    refine Reaches.mono_pre (by sep_perm)
      (kg_sample_row_ok.run hpl c hrho hhdr hsp16 hsp_bnd hps hinv
        (R := kgScratchUninit sp ∗
          ptsToUninit (sp + 0x5458#64) 0x05d8 ∗
          ptsToUninit (sp + 0x5dd8#64) 0x0098 ∗
          cnts4 (sp + 0x61d0#64) 256 256 256 256 ∗
          ptsToUninit (sp + 0x5210#64) 0x0040 ∗
          ptsToUninit (sp + 0x5a30#64) 0x01a0 ∗
          ptsToUninit (sp + 0x5e70#64) 0x0360 ∗
          ptsToUninit (sp + 0x61f0#64) 0x0170 ∗ R)
        fun rb1 col16 hend1 hrep1 => ?_)
    refine Reaches.bupd_left ?_ (hcont rb1 col16 hend1 hrep1)
    rw [split_5210_window sp, ← h5250_merge, h5bd0_split]
    have hdem := cnts4_to_uninit sp 256 256 256 256
    refine Entails.trans
      (show _ ⊢ cnts4 (sp + 0x61d0#64) 256 256 256 256 ∗
          (KyberKeyGenLoadedCtx pl ∗ regsOwn rb1 ∗ kgRowConsts sp rho ∗ kgScratchUninit sp ∗
           ptsToUninit (sp + 0x0950#64) 0x0880 ∗
           ptsToUninit (sp + 0x5210#64) 0x0040 ∗
           ptsToUninit (sp + 0x5250#64) 0x0208 ∗
           ptsToUninit (sp + 0x5458#64) 0x05d8 ∗
           ptsToUninit (sp + 0x5a30#64) 0x01a0 ∗
           ptsToUninit (sp + 0x5bd0#64) 0x0208 ∗
           ptsToUninit (sp + 0x5dd8#64) 0x0098 ∗
           ptsToUninit (sp + 0x5e70#64) 0x0360 ∗
           ptsToUninit (sp + 0x61f0#64) 0x0170 ∗
           aColSep sp c .full col16 ∗ R) by sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ hdem) ?_
    refine Entails.trans (bupd_frame_r _ _) ?_
    exact bupd_mono (by sep_perm)
  rw [split_5210_window sp]
  refine Reaches.mono_pre (by sep_perm)
    (step_kg_col_init3 hpl c.isLt hrho hsp16 hsp_bnd hcol
      (R := ptsToUninit (sp + 0x5210#64) 0x0040 ∗
        ptsToUninit (sp + 0x5a30#64) 0x01a0 ∗
        ptsToUninit (sp + 0x5bd0#64) 672 ∗
        ptsToUninit (sp + 0x5e70#64) 0x0360 ∗
        ptsToUninit (sp + 0x61f0#64) 0x0170 ∗
        aColUninit sp c ∗ R)
      (fun rb' hdr8 h0 h1 h2 h3 hhdr hps hinv =>
        Reaches.mono_pre (by sep_perm) (hfinish rb' hdr8 0 h0 h1 h2 h3 hhdr hps hinv))
      (fun rb' hdr8 d0 d1 d2 d3 h0 h1 h2 h3 hhdr hps hv hlt hinv =>
        Reaches.mono_pre (by sep_perm)
          (step_kg_extra_loop_fuel hpl c.isLt hrho hsp16 hsp_bnd hW W (extra := 0) (by omega)
            hps hv hlt hinv
            (R := kgRowConsts sp rho ∗ ptsTo (sp + 0x5250#64) .full hdr8 ∗
              ptsToUninit (sp + 0x5258#64) 2008 ∗
              ptsToUninit (sp + 0x5210#64) 0x0040 ∗
              ptsToUninit (sp + 0x5a30#64) 0x01a0 ∗
              ptsToUninit (sp + 0x5e70#64) 0x0360 ∗
              ptsToUninit (sp + 0x61f0#64) 0x0170 ∗
              aColUninit sp c ∗ R)
            fun rbD extra' h0' h1' h2' h3' hpsD hinvD =>
              Reaches.mono_pre (by sep_perm)
                (hfinish rbD hdr8 extra' h0' h1' h2' h3' hhdr hpsD hinvD))))

/-! ## 3. Full `SampleNTT` Assembly -/

/-- Composes `kg_sample_prologue_ok`, four column iterations, outer loop header exit
(`+0x023c → +0x376c`), and `kgRowConsts_to_uninit` into `TrackASpec`. -/
theorem kg_trackA_spec : TrackASpec := by
  constructor
  intro onExit pl hpl hk dqSeed sp seedPtr outPtr remCap seed hterm rb R post
    hsp16 hsp_bnd hrem hrb_sp hrb_fp hrb_x0 hrb_x1 hcont
  let g := sha3_512List (seed.toList.take 32)
  let rho := g.take 32
  let sigma := (g.drop 32).take 32
  have hg_len : g.length = 64 := sha3_512List_length _
  have hrho : rho.length = 32 := by simp [rho, hg_len]
  refine kg_sample_prologue_ok.run hpl hk hsp16 hsp_bnd hrem hrb_sp hrb_fp hrb_x0 hrb_x1
    fun rb0 hcol0 => ?_
  -- Split `ptsToUninit (sp + 0x29d0#64) 0x2000` into the 4 strided columns `aColUninit sp 0..3`.
  refine Reaches.mono_pre
    (show _ ⊢ KyberKeyGenLoadedCtx pl ∗ regsOwn rb0 ∗
        kgRowConsts sp rho ∗ kgScratchUninit sp ∗
        ptsToUninit (sp + 0x0950#64) 0x0880 ∗ ptsToUninit (sp + 0x5210#64) 0x1150 ∗
        aColUninit sp 0 ∗
        (aColUninit sp 1 ∗ aColUninit sp 2 ∗ aColUninit sp 3 ∗
         StackBelow sp remCap ∗ ptsTo seedPtr dqSeed seed.toList ∗
         kgHeaderSep sp seedPtr outPtr rho ∗
         ptsToUninit (sp + 0x11d0#64) 0x1800 ∗
         ptsTo (sp + 0x49d0#64) .full (List.replicate 0x0800 0#8) ∗
         ptsToUninit (sp + 0x51d0#64) 0x0020 ∗
         ptsTo (sp + 0x51f0#64) .full sigma ∗ R) by
      refine Entails.trans (show _ ⊢ ptsToUninit (sp + 0x29d0#64) 0x2000 ∗ _ by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ (aMatUninit_eq_cols sp).1) ?_
      sep_perm) ?_
  -- Column 0 (`c = 0`)
  refine step_kg_col_term hpl 0 (col4Terminates_of_matrix hterm 0 (by decide)) hrho hsp16 hsp_bnd hcol0
    fun rb1 col0 hend1 hrep0 => ?_
  refine step_kg_col_hdr_cont (by decide) hsp16 hsp_bnd hend1 fun rb1' hcol1 => ?_
  -- Column 1 (`c = 1`)
  refine Reaches.mono_pre (by sep_perm)
    (step_kg_col_term hpl 1 (col4Terminates_of_matrix hterm 1 (by decide)) hrho hsp16 hsp_bnd hcol1
      (R := aColSep sp 0 .full col0 ∗ aColUninit sp 2 ∗ aColUninit sp 3 ∗
        StackBelow sp remCap ∗ ptsTo seedPtr dqSeed seed.toList ∗
        kgHeaderSep sp seedPtr outPtr rho ∗
        ptsToUninit (sp + 0x11d0#64) 0x1800 ∗
        ptsTo (sp + 0x49d0#64) .full (List.replicate 0x0800 0#8) ∗
        ptsToUninit (sp + 0x51d0#64) 0x0020 ∗
        ptsTo (sp + 0x51f0#64) .full sigma ∗ R)
      fun rb2 col1 hend2 hrep1 => ?_)
  refine step_kg_col_hdr_cont (by decide) hsp16 hsp_bnd hend2 fun rb2' hcol2 => ?_
  -- Column 2 (`c = 2`)
  refine Reaches.mono_pre (by sep_perm)
    (step_kg_col_term hpl 2 (col4Terminates_of_matrix hterm 2 (by decide)) hrho hsp16 hsp_bnd hcol2
      (R := aColSep sp 0 .full col0 ∗ aColSep sp 1 .full col1 ∗ aColUninit sp 3 ∗
        StackBelow sp remCap ∗ ptsTo seedPtr dqSeed seed.toList ∗
        kgHeaderSep sp seedPtr outPtr rho ∗
        ptsToUninit (sp + 0x11d0#64) 0x1800 ∗
        ptsTo (sp + 0x49d0#64) .full (List.replicate 0x0800 0#8) ∗
        ptsToUninit (sp + 0x51d0#64) 0x0020 ∗
        ptsTo (sp + 0x51f0#64) .full sigma ∗ R)
      fun rb3 col2 hend3 hrep2 => ?_)
  refine step_kg_col_hdr_cont (by decide) hsp16 hsp_bnd hend3 fun rb3' hcol3 => ?_
  -- Column 3 (`c = 3`)
  refine Reaches.mono_pre (by sep_perm)
    (step_kg_col_term hpl 3 (col4Terminates_of_matrix hterm 3 (by decide)) hrho hsp16 hsp_bnd hcol3
      (R := aColSep sp 0 .full col0 ∗ aColSep sp 1 .full col1 ∗ aColSep sp 2 .full col2 ∗
        StackBelow sp remCap ∗ ptsTo seedPtr dqSeed seed.toList ∗
        kgHeaderSep sp seedPtr outPtr rho ∗
        ptsToUninit (sp + 0x11d0#64) 0x1800 ∗
        ptsTo (sp + 0x49d0#64) .full (List.replicate 0x0800 0#8) ∗
        ptsToUninit (sp + 0x51d0#64) 0x0020 ∗
        ptsTo (sp + 0x51f0#64) .full sigma ∗ R)
      fun rb4 col3 hend4 hrep3 => ?_)
  -- Exit loop (`c = 4` → `+0x376c`)
  refine step_kg_col_hdr_exit hsp16 hsp_bnd hend4 fun rb5 hsp5 hfp5 hx24_5 hx25_5 => ?_
  -- Reassemble `aMat16 : Fin 4 → Fin 4 → Poly16` from columns `col0..col3` and demote `kgRowConsts`.
  let aMat16 : Fin 4 → Fin 4 → Poly16 := fun r c =>
    match c.val with
    | 0 => col0 r
    | 1 => col1 r
    | 2 => col2 r
    | _ => col3 r
  have haMat : Mat4Represents aMat16 (sampleMatrixWith sampleNtt 4 rho true) := by
    intro r c
    match c with
    | ⟨0, _⟩ => exact hrep0 r
    | ⟨1, _⟩ => exact hrep1 r
    | ⟨2, _⟩ => exact hrep2 r
    | ⟨3, _⟩ => exact hrep3 r
  have h0040_merge :
      (ptsToUninit (sp + 0x0040#64) 0x00d0 ∗ kgScratchUninit sp ∗
       ptsToUninit (sp + 0x0950#64) 0x0880 ∗ ptsToUninit (sp + 0x11d0#64) 0x1800) =
      ptsToUninit (sp + 0x0040#64) 0x2990 := by
    unfold kgScratchUninit
    rw [show (0x2990 : Nat) = 0x00d0 + (0x0840 + (0x0880 + 0x1800)) from rfl,
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  refine Reaches.bupd_left ?_ (hcont rb5 aMat16 hsp5 hfp5 hx24_5 hx25_5 haMat)
  rw [← h0040_merge]
  have hcols : (aColSep sp 0 .full col0 ∗ aColSep sp 1 .full col1 ∗
      aColSep sp 2 .full col2 ∗ aColSep sp 3 .full col3) ⊢ aMat16Sep sp .full aMat16 :=
    (aMat16Sep_eq_cols sp .full aMat16).2
  have hdem := kgRowConsts_to_uninit sp rho
  refine Entails.trans
    (show _ ⊢ kgRowConsts sp rho ∗
        ((aColSep sp 0 .full col0 ∗ aColSep sp 1 .full col1 ∗
          aColSep sp 2 .full col2 ∗ aColSep sp 3 .full col3) ∗
         (KyberKeyGenLoadedCtx pl ∗ regsOwn rb5 ∗ StackBelow sp remCap ∗
          ptsTo seedPtr dqSeed seed.toList ∗ kgHeaderSep sp seedPtr outPtr rho ∗
          kgScratchUninit sp ∗ ptsToUninit (sp + 0x0950#64) 0x0880 ∗
          ptsToUninit (sp + 0x11d0#64) 0x1800 ∗
          ptsTo (sp + 0x49d0#64) .full (List.replicate 0x0800 0#8) ∗
          ptsToUninit (sp + 0x51d0#64) 0x0020 ∗
          ptsTo (sp + 0x51f0#64) .full sigma ∗
          ptsToUninit (sp + 0x5210#64) 0x1150 ∗ R)) by sep_perm) ?_
  refine Entails.trans (sepConj_mono hdem (sepConj_mono_left _ hcols)) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  exact bupd_mono (by sep_perm)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleTop
