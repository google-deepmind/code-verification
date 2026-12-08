/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Specifications.CryptoGames.KEM.Kyber1024KeyGen
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTrackSpecs -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSerBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
import LibsignalBinary.Proofs.Crypto.MlKem.StackProbe
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleTop
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSTop
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseETop
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDot
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenEncode
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenPack
meta import ProofLib

/-!
# Top-Level Round-3 Kyber-1024 Key Generation Assembly (`KyberKeyGenTop`)

Assembles `TrackASpec`, `TrackB1Spec`, `TrackB2Spec`, and `TrackCDSpec` with the `0x6400`-byte
prologue/epilogue of `kyberKeyGenNeonAtom` and the 3-instruction tail-call wrapper
`kyberKeyGenAtom`, exporting `kyber1024_keygen_atom_ok`, `kyber1024_keygen_sym_ok`, and
caller-aligned `kyber1024_keygen_call_ok` (`26736 ≤ stackNeed`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTop

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepPersistent SepProp StackBelow
  emp pers_dup ptsTo ptsToUninit ptsToUninit_add pure_sepConj_intro_left regsOwn
  sepConj_assoc sepConj_mono_left sepConj_mono_right sepExists_mono stackBelow_free_uninit
  step_atom_tail_jump26_conseq
)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open CryptoGames.MLKEM (
  mlkemQ Poly zeroPoly polyAdd polyNtt samplePolyCbd2 sampleVecCbd2 vecDotNtt
  Kyber1024KeyGenTerminates kyber1024KeyPair
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (sha3_512List_length)
open LibsignalBinary.Proofs.Crypto.Spec (kyberKeyGenSym)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSerBase (polyAdd_getD_lt_mlkemQ polyNtt_size_and_lt)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.StackProbe (step_probe_loop_x9)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (
  bind_regs stackBelow_sp_bound with_subAtom calleeSaveSlot160 calleeSaveSlot160_to_uninit
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (KeccakNeonContracts)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon (keccak_neon_holds)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenAtom kyberKeyGenNeonAtom KyberKeyGenPlacement KyberKeyGenLoadedCtx
  kyberKeyGenSpec kyberKeyGenCallSpec kyberKeyGenInnerSpec
  ctx_kyberKeyGen ctx_kyberKeyGenNeon
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTrackSpecs (
  TrackASpec TrackB1Spec TrackB2Spec TrackCDSpec
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleTop (kg_trackA_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseSTop (kg_trackB1_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseETop (kg_trackB2_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDot (kg_trackC_dot_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenEncode (kg_trackD_encode_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenPack (kg_trackD_pack_ok)

/-! ## 1. Prologue / Epilogue Sub-Atoms & Pure Coefficient Bounds -/

private theorem kyberKeyGenNeonAtom_bytes_len :
    kyberKeyGenNeonAtom.bytes.length = 29396 := by decide +kernel

private def segKgPrologue : CodeAtom :=
  subAtom 6010 (slice_atom_bytes% kyberKeyGenNeonAtom 0x0000 0x002c)

private def segKgSubSp : CodeAtom :=
  subAtom 6011 (slice_atom_bytes% kyberKeyGenNeonAtom 0x0040 0x0004)

private def segKgEpilogue : CodeAtom :=
  subAtom 6012 (slice_atom_bytes% kyberKeyGenNeonAtom 0x7270 0x0034)

private theorem subslice_kg_prologue (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded segKgPrologue (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0000#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x0000) (len := 0x002c)
    kyberKeyGenNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)

private theorem subslice_kg_subsp (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded segKgSubSp (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0040#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x0040) (len := 0x0004)
    kyberKeyGenNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)

private theorem subslice_kg_epilogue (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded segKgEpilogue (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x7270#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x7270) (len := 0x0034)
    kyberKeyGenNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)

private theorem bv_sub_sub_64 (a b c : BitVec 64) :
    (a - b) - c = a - (b + c) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.add_assoc, BitVec.neg_add, BitVec.sub_eq_add_neg]

private theorem sampleVecCbd2_polyNtt_lt4 (sigma : List (BitVec 8)) (ds : Nat) (i : Fin 4) :
    ∀ idx < 256,
      (((sampleVecCbd2 4 sigma ds).map polyNtt).getD i.val zeroPoly).getD idx 0 < mlkemQ := by
  intro idx hidx
  have hi : i.val < 4 := i.isLt
  have hsz_vec : (sampleVecCbd2 4 sigma ds).size = 4 := by simp [sampleVecCbd2]
  have hget : ((sampleVecCbd2 4 sigma ds).map polyNtt).getD i.val zeroPoly =
      polyNtt ((sampleVecCbd2 4 sigma ds).getD i.val zeroPoly) := by
    simp [Array.getD, hsz_vec, hi]
  have hsz_cbd : ((sampleVecCbd2 4 sigma ds).getD i.val zeroPoly).size = 256 := by
    simp [sampleVecCbd2, samplePolyCbd2, Array.getD, hi]
  rw [hget]
  exact (polyNtt_size_and_lt hsz_cbd).2 idx hidx

private theorem tHat_getD_lt_mlkemQ (aMat : Array (Array Poly)) (sHat eHat : Array Poly)
    (i : Fin 4) :
    ∀ idx < 256,
      ((Array.ofFn (n := 4) fun ⟨j, _⟩ =>
          polyAdd (vecDotNtt 4 (aMat.getD j #[]) sHat) (eHat.getD j zeroPoly)).getD i.val zeroPoly).getD
        idx 0 < mlkemQ := by
  intro idx hidx
  have hget :
      (Array.ofFn (n := 4) fun ⟨j, _⟩ =>
        polyAdd (vecDotNtt 4 (aMat.getD j #[]) sHat) (eHat.getD j zeroPoly)).getD i.val zeroPoly =
      polyAdd (vecDotNtt 4 (aMat.getD i.val #[]) sHat) (eHat.getD i.val zeroPoly) := by
    simp [Array.getD, i.isLt]
  rw [hget]
  exact polyAdd_getD_lt_mlkemQ _ _ hidx

/-! ## 2. `kyberKeyGenNeonAtom` Prologue (`+0x0000 .. +0x0044`) & Epilogue (`+0x7270 .. +0x72a4`) -/

private theorem step_kg_prologue_alloc {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    {rb0 : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded kyberKeyGenNeonAtom pl)
    (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hcont : ∀ rb : MachineRegs,
      let sp1 := rb0.sp - 160#64
      let spF := (sp1 - 24576#64) - 864#64
      26736 ≤ rb0.sp.toNat →
      spF.toNat + 0x6400 ≤ 2 ^ 64 →
      spF.toNat % 16 = 0 →
      rb.sp = spF →
      rb.x29 = spF + 0x63a0#64 →
      rb.x0 = rb0.x0 → rb.x1 = rb0.x1 →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0044#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
          calleeSaveSlot160 sp1 rb0 ∗
          ptsToUninit spF 0x6360 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 26736 ∗ R) post := by
  refine Reaches.mono_pre
    (P' := ⌜26736 ≤ rb0.sp.toNat⌝ ∗ (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 26736 ∗ R))
    (by
      refine Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb0)
        (sepConj_mono_left R (stackBelow_sp_bound rb0.sp 26736)))) ?_
      sep_perm) ?_
  refine Reaches.pure_left fun hsp0_ge => ?_
  have hsp0_lt := rb0.sp.isLt
  let sp1 := rb0.sp - 160#64
  have hsp1_nat : sp1.toNat = rb0.sp.toNat - 160 := by
    dsimp only [sp1]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsp1_al : sp1.toNat % 16 = 0 := by omega
  rw [← BitVec.add_zero (pl.atomAddr kyberKeyGenNeonAtom.id),
      show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
  refine with_subAtom hcode (subslice_kg_prologue pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segKgPrologue (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0#64)) ∗
      regsOwn rb0 ∗ StackBelow rb0.sp 26736 ∗ ctx ∗ R)
    (by sep_frame) ?_
  sym_stack_alloc 160
  have hcs_split : ptsToUninit (rb0.sp - 160#64) 160 = uninitSlots (rb0.sp - 160#64) 0 16 10 := by
    conv_lhs =>
      rw [show (160 : Nat) = 16 * 10 from rfl, ← BitVec.add_zero (rb0.sp - 160#64),
          show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
    exact ptsToUninit_eq_uninitSlots (rb0.sp - 160#64) 0 16 10 (by decide)
  sep_rw [hcs_split]
  dsimp only [uninitSlots]
  simp only [Nat.zero_add, Nat.reduceAdd, BitVec.add_zero, AtomSep.sepConj_emp]
  sym_steps 11
  change Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x2c#64) _ _
  refine Reaches.mono_pre
    (P' := ctx ∗
      regsOwn { rb0 with sp := sp1, x29 := sp1 + 0x40#64 } ∗
      StackBelow sp1 26576 ∗
      (calleeSaveSlot160 sp1 rb0 ∗ R))
    (by dsimp only [calleeSaveSlot160, sp1]; sep_frame) ?_
  refine step_probe_loop_x9 (off := 0x2c) (nPages := 6#12)
    (rb := { rb0 with sp := sp1, x29 := sp1 + 0x40#64 })
    hcode hsp1_al (by decide : 4096 * (6#12 : BitVec 12).toNat ≤ 26576)
    (hoff_align := by decide)
    (hoff_bound := by rw [kyberKeyGenNeonAtom_bytes_len]; decide)
    (hoff_u64 := by decide)
    (hnone0 := by decide +kernel) (hnone1 := by decide +kernel) (hnone2 := by decide +kernel)
    (hnone3 := by decide +kernel) (hnone4 := by decide +kernel)
    (halign_atom := by decide)
    (hdec0 := by decide +kernel) (hw1 := by decide +kernel) (hw2 := by decide +kernel)
    (hw3 := by decide +kernel) (hw4 := by decide +kernel) (hcont := ?_)
  dsimp only
  apply bind_regs; intro rbP hrbP
  let sp2 := sp1 - 24576#64
  have hsp2_nat : sp2.toNat = sp1.toNat - 24576 := by
    dsimp only [sp2]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  let spF := sp2 - 864#64
  have hspF_nat : spF.toNat = sp2.toNat - 864 := by
    dsimp only [spF]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hspF_al : spF.toNat % 16 = 0 := by omega
  have hrbP_sp : rbP.sp = sp2 := by subst hrbP; rfl
  change Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 0x40) _ _
  refine with_subAtom hcode (subslice_kg_subsp pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segKgSubSp (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x40#64)) ∗
      regsOwn rbP ∗
      StackBelow rbP.sp 2000 ∗
      (ctx ∗ ptsToUninit sp2 24576 ∗ calleeSaveSlot160 sp1 rb0 ∗ R))
    (by rw [hrbP_sp]; sep_frame) ?_
  sym_stack_alloc 864
  sym_steps 1
  rw [show (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x40#64)).atomAddr
      segKgSubSp.id + 0x04#64 = pl.atomAddr kyberKeyGenNeonAtom.id + 0x0044#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  have hmerge_frame :
      (ptsToUninit spF 864 ∗ ptsToUninit sp2 24576) = ptsToUninit spF 0x6360 := by
    have h := (ptsToUninit_add (addr := spF) (m := 864) (n := 24576) (by decide)).symm
    have haddr : spF + 864#64 = sp2 := by
      dsimp only [spF]; rw [BitVec.sub_add_cancel]
    rwa [haddr] at h
  have hx29_eq : sp1 + 0x40#64 = spF + 0x63a0#64 := by
    dsimp only [spF, sp2]
    rw [bv_sub_sub_64]
    change sp1 + 0x40#64 = (sp1 - 0x6360#64) + 0x63a0#64
    have : 0x63a0#64 = 0x6360#64 + 0x40#64 := rfl
    rw [this, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  rw [hrbP_sp]
  refine Reaches.mono_pre
    (P' := ptsToUninit spF 0x6360 ∗
      (ctx ∗ regsOwn { rbP with sp := spF } ∗
        StackBelow spF 1136 ∗ calleeSaveSlot160 sp1 rb0 ∗ R))
    (by dsimp only [spF]; sep_rw [hmerge_frame]; sep_frame) ?_
  refine AtomSep.Reaches_ptsToUninit_va_bound (by decide : 0 < 0x6360) fun hva => ?_
  have hspF_bnd : spF.toNat + 0x6400 ≤ 2 ^ 64 := by
    have hlim : Arm64.USER_VA_LIMIT + 0xa0 ≤ 2 ^ 64 := by decide
    omega
  refine Reaches.mono_pre ?_
    (hcont { rbP with sp := spF } hsp0_ge hspF_bnd hspF_al rfl
      (by subst hrbP; exact hx29_eq) (by subst hrbP; rfl) (by subst hrbP; rfl))
  sep_frame

private theorem step_kg_epilogue_ret {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx Q : SepProp} [SepPersistent ctx]
    {rb0 rb : MachineRegs}
    (hcode : ctx ⊢ CodeAtomLoaded kyberKeyGenNeonAtom pl)
    (hsp0_ge : 26736 ≤ rb0.sp.toNat)
    (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = ((rb0.sp - 160#64) - 24576#64) - 864#64) :
    let sp1 := rb0.sp - 160#64
    let spF := (sp1 - 24576#64) - 864#64
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x7270#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsToUninit spF 0x6360 ∗ calleeSaveSlot160 sp1 rb0 ∗ Q)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 26736 ∗ Q) := by
  intro sp1 spF
  have hsp0_lt := rb0.sp.isLt
  have hsp1_nat : sp1.toNat = rb0.sp.toNat - 160 := by
    dsimp only [sp1]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsp1_al : sp1.toNat % 16 = 0 := by omega
  have hspF_eq : spF = sp1 - BitVec.ofNat 64 0x6360 := by
    dsimp only [spF]; rw [bv_sub_sub_64]; rfl
  have hfree_local :
      (StackBelow spF 1136 ∗ ptsToUninit spF 0x6360) = StackBelow sp1 26576 := by
    rw [hspF_eq]
    exact stackBelow_free_uninit (sp := sp1) (rem := 1136) (frame := 0x6360) (by omega)
  have hsp_add : ((rb0.sp - 160#64 - 24576#64) - 864#64) + BitVec.ofNat 64 (24576 + 864) = sp1 := by
    dsimp only [sp1]
    rw [bv_sub_sub_64 (rb0.sp - 160#64)]
    exact BitVec.sub_add_cancel (rb0.sp - 160#64) 0x6360#64
  have hsp1_add : sp1 + 160#64 = rb0.sp := by
    dsimp only [sp1]; exact BitVec.sub_add_cancel rb0.sp 160#64
  change Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 0x7270) _ _
  refine with_subAtom hcode (subslice_kg_epilogue pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segKgEpilogue (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x7270#64)) ∗
      regsOwn rb ∗ StackBelow sp1 26576 ∗ calleeSaveSlot160 sp1 rb0 ∗ ctx ∗ Q)
    (by sep_rw [hfree_local]; sep_frame) ?_
  dsimp only [calleeSaveSlot160]
  sym_steps 2
  rw [hrb_sp, hsp_add]
  sym_steps 10
  rw [hsp1_add]
  apply bind_regs; intro rbE hrbE
  refine AtomSep.Reaches.bupd_left
    (Q := ptsToUninit sp1 160 ∗
      (CodeAtomLoaded segKgEpilogue (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x7270#64)) ∗
        regsOwn rbE ∗ StackBelow sp1 26576 ∗ ctx ∗ Q))
    ?_ ?_
  · refine Entails.trans
      (by dsimp only [calleeSaveSlot160]; sep_frame :
        _ ⊢ calleeSaveSlot160 sp1 rb0 ∗
          (CodeAtomLoaded segKgEpilogue (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x7270#64)) ∗
            regsOwn rbE ∗ StackBelow sp1 26576 ∗ ctx ∗ Q)) ?_
    exact Entails.trans (sepConj_mono_left _ (calleeSaveSlot160_to_uninit sp1 rb0))
      (AtomSep.bupd_frame_r _ _)
  have hfree_cs : (StackBelow sp1 26576 ∗ ptsToUninit sp1 160) = StackBelow rb0.sp 26736 :=
    stackBelow_free_uninit (sp := rb0.sp) (rem := 26576) (frame := 160) (by omega)
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segKgEpilogue (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x7270#64)) ∗
      regsOwn rbE ∗ StackBelow rb0.sp 26736 ∗ Q)
    (by
      have hreorder :
          (ptsToUninit sp1 160 ∗
            (CodeAtomLoaded segKgEpilogue (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x7270#64)) ∗
              regsOwn rbE ∗ StackBelow sp1 26576 ∗ ctx ∗ Q)) ⊢
          (CodeAtomLoaded segKgEpilogue (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x7270#64)) ∗
            regsOwn rbE ∗ (StackBelow sp1 26576 ∗ ptsToUninit sp1 160) ∗ Q) := by sep_cancel
      refine Entails.trans hreorder ?_
      rw [hfree_cs]; exact Entails.rfl) ?_
  subst hrbE
  sym_ret

/-! ## 3. Inner Neon Assembly & 3-Instruction Tail-Call Wrapper -/

attribute [local irreducible] kyber1024KeyPair in
private theorem kyber_keygen_neon_of_tracks
    (hA : TrackASpec) (hB1 : TrackB1Spec) (hB2 : TrackB2Spec) (hCD : TrackCDSpec)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl) (hk : KeccakNeonContracts pl)
    (dqSeed : Dfrac) (outPtr seedPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) (hterm : Kyber1024KeyGenTerminates seed) :
    AbiCallOk onExit (pl.atomAddr kyberKeyGenNeonAtom.id)
      (KyberKeyGenLoadedCtx pl) (kyberKeyGenInnerSpec dqSeed outPtr seedPtr seed) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0_al
  dsimp only [kyberKeyGenInnerSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = outPtr ∧ rb0.x1 = seedPtr⌝ ∗
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp 26736 ∗
        (ptsToUninit outPtr 4736 ∗ ptsTo seedPtr dqSeed seed.toList)))
    (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_
  have hcode := ctx_kyberKeyGenNeon pl
  refine step_kg_prologue_alloc hcode hsp0_al
    fun rb hsp0_ge hspF_bnd hspF_al hrb_sp hrb_fp hrb_x0 hrb_x1 => ?_
  let sp1 := rb0.sp - 160#64
  let spF := (sp1 - 24576#64) - 864#64
  have hg_len : (CryptoGames.SHA3.sha3_512List (seed.toList.take 32)).length = 64 :=
    sha3_512List_length _
  have hrho_len : ((CryptoGames.SHA3.sha3_512List (seed.toList.take 32)).take 32).length = 32 := by
    simp [hg_len]
  have hsig_len :
      (((CryptoGames.SHA3.sha3_512List (seed.toList.take 32)).drop 32).take 32).length = 32 := by
    simp [hg_len]
  -- Track A (`+0x0044 → +0x376c`)
  refine Reaches.mono_pre
    (P' := KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
      ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit spF 0x6360 ∗
      (calleeSaveSlot160 sp1 rb0 ∗ ptsToUninit outPtr 4736))
    (by sep_frame) ?_
  refine hA.run hpl hk hterm hspF_al hspF_bnd (Nat.le_refl 1136)
    hrb_sp hrb_fp (hrb_x0.trans hx0) (hrb_x1.trans hx1)
    fun rb1 aMat16 hsp1 hfp1 hx24_1 hx25_1 haMat => ?_
  -- Track B1 (`+0x376c → +0x5114`)
  refine Reaches.mono_pre
    (P' := KyberKeyGenLoadedCtx pl ∗ regsOwn rb1 ∗ StackBelow spF 1136 ∗
      ptsToUninit (spF + 0x0040#64) 0x2990 ∗
      ptsToUninit (spF + 0x51d0#64) 0x0020 ∗
      ptsTo (spF + 0x51f0#64) .full
        (((CryptoGames.SHA3.sha3_512List (seed.toList.take 32)).drop 32).take 32) ∗
      ptsToUninit (spF + 0x5210#64) 0x1150 ∗
      (ptsTo seedPtr dqSeed seed.toList ∗
       LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs.kgHeaderSep spF seedPtr outPtr
         ((CryptoGames.SHA3.sha3_512List (seed.toList.take 32)).take 32) ∗
       LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs.aMat16Sep spF .full aMat16 ∗
       ptsTo (spF + 0x49d0#64) .full (List.replicate 0x0800 0#8) ∗
       calleeSaveSlot160 sp1 rb0 ∗ ptsToUninit outPtr 4736))
    (by sep_frame) ?_
  refine hB1.run hpl hk hsig_len hspF_al hspF_bnd (Nat.le_refl 1136)
    hsp1 hfp1 hx24_1 hx25_1 fun rb2 sHat16 hsp2 hfp2 hx19_2 hx24_2 hsHat => ?_
  -- Track B2 (`+0x5114 → +0x69a4`)
  refine Reaches.mono_pre
    (P' := KyberKeyGenLoadedCtx pl ∗ regsOwn rb2 ∗ StackBelow spF 1136 ∗
      ptsToUninit (spF + 0x0040#64) 0x0620 ∗
      ptsToUninit (spF + 0x0680#64) 0x0170 ∗
      LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs.kgCbd2CstSlots spF ∗
      ptsToUninit (spF + 0x0950#64) 0x1880 ∗
      ptsToUninit (spF + 0x51d0#64) 0x0040 ∗
      ptsTo (spF + 0x5210#64) .full
        (((CryptoGames.SHA3.sha3_512List (seed.toList.take 32)).drop 32).take 32) ∗
      ptsToUninit (spF + 0x5230#64) 0x1130 ∗
      (LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs.polyVec4Sep (spF + 0x21d0#64) .full sHat16 ∗
       ptsTo seedPtr dqSeed seed.toList ∗
       LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs.kgHeaderSep spF seedPtr outPtr
         ((CryptoGames.SHA3.sha3_512List (seed.toList.take 32)).take 32) ∗
       LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs.aMat16Sep spF .full aMat16 ∗
       ptsTo (spF + 0x49d0#64) .full (List.replicate 0x0800 0#8) ∗
       calleeSaveSlot160 sp1 rb0 ∗ ptsToUninit outPtr 4736))
    (by sep_frame) ?_
  refine hB2.run hpl hk hsig_len hspF_al hspF_bnd (Nat.le_refl 1136)
    hsp2 hfp2 hx19_2 hx24_2 fun rb3 eHat16 hsp3 hfp3 heHat => ?_
  -- Track C (`+0x69a4 → +0x6e3c`)
  refine Reaches.mono_pre
    (P' := KyberKeyGenLoadedCtx pl ∗ regsOwn rb3 ∗
      LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs.kgHeaderSep spF seedPtr outPtr
        ((CryptoGames.SHA3.sha3_512List (seed.toList.take 32)).take 32) ∗
      ptsToUninit (spF + 0x0040#64) 0x0910 ∗
      LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs.polyVec4Sep (spF + 0x0950#64) .full eHat16 ∗
      ptsToUninit (spF + 0x1150#64) 0x1080 ∗
      LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs.polyVec4Sep (spF + 0x21d0#64) .full sHat16 ∗
      LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs.aMat16Sep spF .full aMat16 ∗
      ptsTo (spF + 0x49d0#64) .full (List.replicate 0x0800 0#8) ∗
      ptsToUninit (spF + 0x51d0#64) 0x1190 ∗
      (StackBelow spF 1136 ∗ ptsTo seedPtr dqSeed seed.toList ∗
       calleeSaveSlot160 sp1 rb0 ∗ ptsToUninit outPtr 4736))
    (by sep_frame) ?_
  refine hCD.dot.run hpl hspF_al hspF_bnd hsp3 hfp3 haMat hsHat heHat
    fun rb4 tHat16 hsp4 hfp4 htHat => ?_
  -- Track D1 (`+0x6e3c → +0x7178`)
  refine Reaches.mono_pre
    (P' := KyberKeyGenLoadedCtx pl ∗ regsOwn rb4 ∗ StackBelow spF 1136 ∗
      LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs.kgHeaderSep spF seedPtr outPtr
        ((CryptoGames.SHA3.sha3_512List (seed.toList.take 32)).take 32) ∗
      ptsToUninit (spF + 0x0040#64) 0x2190 ∗
      LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs.polyVec4Sep (spF + 0x21d0#64) .full sHat16 ∗
      ptsToUninit (spF + 0x29d0#64) 0x2000 ∗
      LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs.polyVec4Sep (spF + 0x49d0#64) .full tHat16 ∗
      ptsToUninit (spF + 0x51d0#64) 0x1190 ∗
      (ptsTo seedPtr dqSeed seed.toList ∗ calleeSaveSlot160 sp1 rb0 ∗ ptsToUninit outPtr 4736))
    (by sep_frame) ?_
  refine hCD.encode.run hpl hrho_len hspF_al hspF_bnd (Nat.le_refl 1136)
    hsp4 hfp4 hsHat htHat
    (fun i => sampleVecCbd2_polyNtt_lt4 _ 0 i)
    (fun i => tHat_getD_lt_mlkemQ _ _ _ i)
    fun rb5 hsp5 hfp5 => ?_
  -- Track D2 (`+0x7178 → +0x7270`)
  refine Reaches.mono_pre
    (P' := KyberKeyGenLoadedCtx pl ∗ regsOwn rb5 ∗ StackBelow spF 1136 ∗
      ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit outPtr 4736 ∗
      LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs.kgHeaderSep spF seedPtr outPtr
        ((CryptoGames.SHA3.sha3_512List (seed.toList.take 32)).take 32) ∗
      ptsToUninit (spF + 0x0040#64) 0x5210 ∗
      ptsTo (spF + 0x5250#64) .full
        (((List.range 4).map fun i =>
            CryptoGames.MLKEM.byteEncode 12
              ((Array.ofFn (n := 4) fun ⟨j, _⟩ =>
                polyAdd
                  (vecDotNtt 4
                    ((CryptoGames.MLKEM.sampleMatrixWith CryptoGames.MLKEM.sampleNtt 4
                      ((CryptoGames.SHA3.sha3_512List (seed.toList.take 32)).take 32) true).getD j #[])
                    ((sampleVecCbd2 4
                      (((CryptoGames.SHA3.sha3_512List (seed.toList.take 32)).drop 32).take 32) 0).map polyNtt))
                  (((sampleVecCbd2 4
                      (((CryptoGames.SHA3.sha3_512List (seed.toList.take 32)).drop 32).take 32) 4).map polyNtt).getD j zeroPoly)).getD i zeroPoly)).flatten ++
          (CryptoGames.SHA3.sha3_512List (seed.toList.take 32)).take 32) ∗
      ptsToUninit (spF + 0x5870#64) 0x0360 ∗
      ptsTo (spF + 0x5bd0#64) .full
        (((List.range 4).map fun i =>
            CryptoGames.MLKEM.byteEncode 12
              (((sampleVecCbd2 4
                (((CryptoGames.SHA3.sha3_512List (seed.toList.take 32)).drop 32).take 32) 0).map polyNtt).getD i zeroPoly)).flatten) ∗
      ptsToUninit (spF + 0x61d0#64) 0x0190 ∗
      calleeSaveSlot160 sp1 rb0)
    (by sep_frame) ?_
  refine hCD.pack.run hpl hk hspF_al hspF_bnd (Nat.le_refl 1136) hsp5 hfp5 fun rb6 hsp6 => ?_
  -- Epilogue (`+0x7270 .. +0x72a4`)
  refine Reaches.mono_pre
    (P' := KyberKeyGenLoadedCtx pl ∗ regsOwn rb6 ∗ StackBelow spF 1136 ∗
      ptsToUninit spF 0x6360 ∗ calleeSaveSlot160 sp1 rb0 ∗
      (ptsTo outPtr .full ((kyber1024KeyPair seed.toList).2 ++ (kyber1024KeyPair seed.toList).1) ∗
        ptsTo seedPtr dqSeed seed.toList))
    (by sep_frame) ?_
  exact step_kg_epilogue_ret hcode hsp0_ge hsp0_al hsp6

/-- Composes the 3-instruction wrapper `kyberKeyGenAtom`, the `0x6400`-byte prologue/epilogue of
`kyberKeyGenNeonAtom`, and `TrackA`/`TrackB1`/`TrackB2`/`TrackCD` into `kyberKeyGenSpec`. -/
theorem kyber_keygen_atom_of_tracks
    (_hA : TrackASpec) (_hB1 : TrackB1Spec) (_hB2 : TrackB2Spec) (_hCD : TrackCDSpec)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (_hpl : KyberKeyGenPlacement pl) (_hk : KeccakNeonContracts pl)
    (dqSeed : Dfrac) (sretPtr seedPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) (_hterm : Kyber1024KeyGenTerminates seed) :
    AbiCallOk onExit (pl.atomAddr kyberKeyGenAtom.id)
      (KyberKeyGenLoadedCtx pl) (kyberKeyGenSpec dqSeed sretPtr seedPtr seed) := by
  have hneon := kyber_keygen_neon_of_tracks (onExit := onExit)
    _hA _hB1 _hB2 _hCD _hpl _hk dqSeed sretPtr seedPtr seed _hterm
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [kyberKeyGenSpec]
  have hcode := ctx_kyberKeyGen pl
  have hdup :
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 26736 ∗
        (⌜rb.x8 = sretPtr ∧ rb.x0 = seedPtr⌝ ∗
          ptsToUninit sretPtr 4736 ∗ ptsTo seedPtr dqSeed seed.toList)) ⊢
      (CodeAtomLoaded kyberKeyGenAtom pl ∗ KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
        StackBelow rb.sp 26736 ∗
        (⌜rb.x8 = sretPtr ∧ rb.x0 = seedPtr⌝ ∗
          ptsToUninit sretPtr 4736 ∗ ptsTo seedPtr dqSeed seed.toList)) := by
    conv_lhs => rw [pers_dup (KyberKeyGenLoadedCtx pl)]
    rw [sepConj_assoc]
    exact sepConj_mono_left _ hcode
  refine Reaches.mono_pre hdup ?_
  sym_steps 2
  refine Reaches.mono_pre
    (P' := KyberKeyGenLoadedCtx pl ∗
      regsOwn { rb with x0 := rb.x8, x1 := rb.x0 } ∗
      StackBelow rb.sp 26736 ∗
      (kyberKeyGenInnerSpec dqSeed sretPtr seedPtr seed).pre
        { rb with x0 := rb.x8, x1 := rb.x0 } ∗ emp)
    (by dsimp only [kyberKeyGenInnerSpec]; sep_frame) ?_
  refine step_atom_tail_jump26_conseq
    (atom := kyberKeyGenAtom) (off := 0x08)
    (r := { offset := 0x08, kind := .jump26, target := .atom kyberKeyGenNeonAtom.id 0, addend := 0 })
    (rb0 := rb) (spec := kyberKeyGenInnerSpec dqSeed sretPtr seedPtr seed)
    hcode (by decide +kernel) rfl rfl rfl (by decide +kernel) (by decide)
    rfl
    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
      x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
      x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
      d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl,
      d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }
    hsp (Nat.le_refl 26736)
    (by simpa [LinkPlacement.callTarget, _hpl.ven_wrap_0008, LinkPlacement.targetBase] using hneon)
    fun rb' _ => ?_
  dsimp only [kyberKeyGenInnerSpec]
  sep_frame

/-- End-to-end terminating `AbiCallOk` on `kyberKeyGenAtom` (`0-sorry` wrapper over tracks). -/
theorem kyber1024_keygen_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl)
    (dqSeed : Dfrac) (sretPtr seedPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) (hterm : Kyber1024KeyGenTerminates seed) :
    AbiCallOk onExit (pl.atomAddr kyberKeyGenAtom.id)
      (KyberKeyGenLoadedCtx pl) (kyberKeyGenSpec dqSeed sretPtr seedPtr seed) :=
  kyber_keygen_atom_of_tracks kg_trackA_spec kg_trackB1_spec kg_trackB2_spec
    ⟨kg_trackC_dot_ok, kg_trackD_encode_ok, kg_trackD_pack_ok⟩
    hpl (keccak_neon_holds hpl.keccak) dqSeed sretPtr seedPtr seed hterm

/-- End-to-end terminating `AbiCallOk` at `pl.symAddr kyberKeyGenSym` (`0-sorry` wrapper). -/
theorem kyber1024_keygen_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl)
    (dqSeed : Dfrac) (sretPtr seedPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) (hterm : Kyber1024KeyGenTerminates seed) :
    AbiCallOk onExit (pl.symAddr kyberKeyGenSym)
      (KyberKeyGenLoadedCtx pl) (kyberKeyGenSpec dqSeed sretPtr seedPtr seed) := by
  rw [hpl.sym_kyber_keygen]
  exact kyber1024_keygen_atom_ok hpl dqSeed sretPtr seedPtr seed hterm

attribute [local irreducible] kyber1024KeyPair in
/-- Caller-aligned terminating `AbiCallOk` at `pl.symAddr kyberKeyGenSym` for any
`ctx ⊢ KyberKeyGenLoadedCtx pl` and `26736 ≤ stackNeed` (`0-sorry` wrapper). -/
theorem kyber1024_keygen_call_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp}
    (hpl : KyberKeyGenPlacement pl) (hctx : ctx ⊢ KyberKeyGenLoadedCtx pl)
    (sretPtr seedPtr : BitVec 64) (dqSeed : Dfrac)
    (seed : List.Vector (BitVec 8) 64) (stackNeed : Nat)
    (hstack : 26736 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr kyberKeyGenSym) ctx
      (kyberKeyGenCallSpec sretPtr seedPtr dqSeed seed stackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [kyberKeyGenCallSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb.x8 = sretPtr ∧ rb.x0 = seedPtr ∧
        Kyber1024KeyGenTerminates seed ∧
        seedPtr.toNat + 64 ≤ 2 ^ 64 ∧
        sretPtr.toNat + 4736 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        (ptsToUninit sretPtr 4736 ∗ ptsTo seedPtr dqSeed seed.toList)))
    (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx8, hx0, hterm, _, _⟩ => ?_
  have hok := AbiCallOk.mono_ctx hctx
    (kyber1024_keygen_sym_ok (onExit := onExit) hpl dqSeed sretPtr seedPtr seed hterm)
  refine Reaches.conseq ?_ (fun _ => ?_) (hok rb stackNeed hsp hstack)
  · dsimp only [kyberKeyGenSpec]
    exact Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨hx8, hx0⟩ Entails.rfl))))
  · refine sepConj_mono_right _ (sepExists_mono fun _ => ?_)
    dsimp only [kyberKeyGenSpec]
    exact Entails.rfl

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTop
