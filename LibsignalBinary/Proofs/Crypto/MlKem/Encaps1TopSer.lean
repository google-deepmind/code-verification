/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Layer0.EncapsStateToBytes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleRow
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0Base
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR1
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseE2
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1CompressBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Compress
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step

/-!
# `encapsulate1_serialized` End-to-End Composition (`Encaps1TopSer`)

Composes Phases 0–5 and the epilogue of `encapsulate1_serialized` (`+0x0000 .. +0x7ba4`, `7,933`
instructions, `31,732` B) into an `AbiCallOk` contract (`encapsulate1_serialized_ok`) under
`Shake128MatrixTerminates (hdr64.take 32) 3`, plus the short-`ss` error path (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1TopSer

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk CalleeSavedAt CalleeSavedPreserved Dfrac Entails MachineRegs Reaches
  SepProp StackBelow ptsTo ptsToU64 ptsToUninit ptsTo_uninit_of_full pure_sepConj_intro_left
  regsOwn sepExists_intro
)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.SHA3 (sha3_512List shake256List)
open CryptoGames.MLKEM (
  Poly zeroPoly polyAdd polyNtt polyInvNtt vecDotNtt sampleNtt sampleMatrixWith
  samplePolyCbd2 sampleVecCbd2 compressAndEncode
  Shake128MatrixTerminates mlkem768Encaps1With
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  sha3_512List_length compressAndEncode_length
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Layer0.EncapsStateToBytes (
  encapsStateBytes polyToCenteredI16Bytes_length
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon (keccak_neon_holds)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom zetaAtom Encaps1Placement Encaps1LoadedCtx
  cbd2CstSlots e2SpillSlots polySlots128 polySlots128_eq_ptsTo vecs128Bytes vecs128Bytes_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue (
  serSaveArea serSpillSlots sampleNttConstSlots sampleNttOuterRegs
  step_ser_prologue step_ser_epilogue step_ser_short_ss
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleRow (step_ser_phase1_sample)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0Base (
  forget_ptsTo_at rw_sep_at sp_uninit_split
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR1 (step_ser_phase2_rhat)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseE2 (step_ser_phase3_e1e2)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt (step_ser_phase4)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1CompressBase (add_off_bv64 calleeSavedAt_five_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Compress (step_ser_phase5_ok)

/-! ## 1. Slot Equivalence & Pure Specification Identities -/

private theorem serSpillSlots_eq_calleeSaved5 (sp : BitVec 64) (rb0 : MachineRegs) :
    serSpillSlots sp rb0 =
      CalleeSavedAt sp [rb0.x5, rb0.x0, rb0.x2, rb0.x3, rb0.x4] := by
  unfold serSpillSlots
  rw [calleeSavedAt_five_eq, AtomSep.CalleeSavedAt_pair, AtomSep.CalleeSavedAt_pair,
      add_off_bv64 sp 24 8 32 rfl]
  dsimp only [ptsToU64]; sep_perm

private theorem forget_poly_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {addr : BitVec 64} {vecs : Fin 32 → BitVec 128} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ptsToUninit addr 512 ∗ R) post)
    (hp : P ⊢ polySlots128 addr .full vecs ∗ R := by invntt_frame) :
    Reaches onExit pc P post := by
  refine Reaches.bupd_left (hp.trans ?_) hcont
  rw [polySlots128_eq_ptsTo, ← vecs128Bytes_length vecs]
  exact Entails.trans
    (AtomSep.sepConj_mono_left _ (ptsTo_uninit_of_full addr (vecs128Bytes vecs)))
    (AtomSep.bupd_frame_r _ _)

/-- Output triple `(ct1, es, ss)` computed by `encapsulate1_serialized` on `hdr64` (`64` B) and
`randBytes` (`32` B). -/
@[expose] noncomputable def encaps1SerTriple
    (hdr64 randBytes : List (BitVec 8)) :
    List (BitVec 8) × List (BitVec 8) × List (BitVec 8) :=
  let hashed := sha3_512List (randBytes ++ hdr64.drop 32)
  let ss := hashed.take 32
  let coins := hashed.drop 32
  let aTrans := sampleMatrixWith sampleNtt 3 (hdr64.take 32) false
  let rHat := (sampleVecCbd2 3 coins 0).map polyNtt
  let e1 := sampleVecCbd2 3 coins 3
  let e2 := samplePolyCbd2 (shake256List 128 (coins ++ [6#8]))
  let uVec : Array Poly := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
    polyAdd (polyInvNtt (vecDotNtt 3 (aTrans.getD i #[]) rHat)) (e1.getD i zeroPoly)
  let ct1 := ((List.range 3).map fun i => compressAndEncode 10 (uVec.getD i zeroPoly)).flatten
  let es := encapsStateBytes rHat e2 randBytes
  (ct1, es, ss)

theorem encaps1SerTriple_lengths {hdr64 randBytes : List (BitVec 8)}
    (hrand : randBytes.length = 32) :
    (encaps1SerTriple hdr64 randBytes).1.length = 960 ∧
    (encaps1SerTriple hdr64 randBytes).2.1.length = 2080 ∧
    (encaps1SerTriple hdr64 randBytes).2.2.length = 32 := by
  dsimp only [encaps1SerTriple, encapsStateBytes]
  have h3 : List.range 3 = [0, 1, 2] := by decide
  have hhash := sha3_512List_length (randBytes ++ hdr64.drop 32)
  refine ⟨?_, ?_, ?_⟩
  · simp [h3, compressAndEncode_length]
  · simp [h3, polyToCenteredI16Bytes_length, hrand]
  · simp [hhash]

theorem mlkem768Encaps1With_eq_serTriple {hdr randBytes : List (BitVec 8)}
    (hhdr : 64 ≤ hdr.length) (hrand : randBytes.length = 32) :
    mlkem768Encaps1With sampleNtt hdr randBytes =
      some (encaps1SerTriple (hdr.take 64) randBytes) := by
  unfold mlkem768Encaps1With encaps1SerTriple encapsStateBytes
  have hlt : ¬ hdr.length < 64 := by omega
  simp only [hlt, ↓reduceIte]
  have hseed : (hdr.take 64).take 32 = hdr.take 32 := by
    rw [List.take_take, Nat.min_eq_left (by decide)]
  have hpkHash : (hdr.take 64).drop 32 = (hdr.drop 32).take 32 := by
    rw [List.drop_take]
  have hm : randBytes.take 32 = randBytes := List.take_of_length_le (by omega)
  have hcoins :
      (sha3_512List (randBytes ++ (hdr.take 64).drop 32)).drop 32 =
        ((sha3_512List (randBytes ++ (hdr.take 64).drop 32)).drop 32).take 32 := by
    symm
    apply List.take_of_length_le
    simp [sha3_512List_length]
  rw [hseed, hpkHash, hm, ← hpkHash, ← hcoins]

/-! ## 2. AAPCS64 Specification & End-to-End `AbiCallOk` for `encapsulate1_serialized` -/

/-- AAPCS64 specification for `encapsulate1_serialized` (`sretPtr` in `x0`, `hdr64` in `x1`,
`randBytes` in `x2`, `esPtr/esLen` in `x3/x4`, `ssPtr/ssLen` in `x5/x6`, `18,192`-byte stack). -/
@[expose] noncomputable def encapsulate1SerializedSpec
    (sretPtr hdrPtr randPtr esPtr esLen ssPtr ssLen : BitVec 64)
    (dqHdr dqRand : Dfrac) (hdr64 randBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 18192
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = hdrPtr ∧ rb.x2 = randPtr ∧
      rb.x3 = esPtr ∧ rb.x4 = esLen ∧ rb.x5 = ssPtr ∧ rb.x6 = ssLen ∧
      2080 ≤ esLen.toNat ∧ 32 ≤ ssLen.toNat ∧ sretPtr.toNat + 961 ≤ 2 ^ 64 ∧
      hdr64.length = 64 ∧ randBytes.length = 32 ∧
      Shake128MatrixTerminates (hdr64.take 32) 3⌝ ∗
    ptsToUninit sretPtr 961 ∗
    ptsToUninit esPtr 2080 ∗
    ptsToUninit ssPtr 32 ∗
    ptsTo hdrPtr dqHdr hdr64 ∗
    ptsTo randPtr dqRand randBytes
  post := fun _ _ =>
    let (ct1, es, ss) := encaps1SerTriple hdr64 randBytes
    ptsTo sretPtr .full ([0#8] ++ ct1) ∗
    ptsTo esPtr .full es ∗
    ptsTo ssPtr .full ss ∗
    ptsTo hdrPtr dqHdr hdr64 ∗
    ptsTo randPtr dqRand randBytes

@[simp] theorem encapsulate1SerializedSpec_frameX30
    (sretPtr hdrPtr randPtr esPtr esLen ssPtr ssLen : BitVec 64)
    (dqHdr dqRand : Dfrac) (hdr64 randBytes : List (BitVec 8)) :
    (encapsulate1SerializedSpec sretPtr hdrPtr randPtr esPtr esLen ssPtr ssLen
      dqHdr dqRand hdr64 randBytes).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

section ComposeIrred

attribute [local irreducible]
  Encaps1LoadedCtx polySlots128 e2SpillSlots cbd2CstSlots serSaveArea PolyVec128
  sha3_512List shake256List sampleNtt sampleMatrixWith samplePolyCbd2 sampleVecCbd2
  polyAdd polyNtt polyInvNtt vecDotNtt compressAndEncode encapsStateBytes

/-- End-to-end `AbiCallOk` for `encapsulate1_serialized` (`18,192` B stack). -/
theorem encapsulate1_serialized_ok (onExit : ProcessOutcome → Prop) {pl : LinkPlacement}
    (hpl : Encaps1Placement pl)
    (sretPtr hdrPtr randPtr esPtr esLen ssPtr ssLen : BitVec 64)
    (dqHdr dqRand : Dfrac) (hdr64 randBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr encapsulate1SerializedAtom.id) (Encaps1LoadedCtx pl)
      (encapsulate1SerializedSpec sretPtr hdrPtr randPtr esPtr esLen ssPtr ssLen
        dqHdr dqRand hdr64 randBytes) := by
  have hk := keccak_neon_holds hpl.toKeccak
  refine AbiCallOk.of_exact_stack fun rb0 hsp0 => ?_
  dsimp only [encapsulate1SerializedSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = sretPtr ∧ rb0.x1 = hdrPtr ∧ rb0.x2 = randPtr ∧
      rb0.x3 = esPtr ∧ rb0.x4 = esLen ∧ rb0.x5 = ssPtr ∧ rb0.x6 = ssLen ∧
      2080 ≤ esLen.toNat ∧ 32 ≤ ssLen.toNat ∧ sretPtr.toNat + 961 ≤ 2 ^ 64 ∧
      hdr64.length = 64 ∧ randBytes.length = 32 ∧
      Shake128MatrixTerminates (hdr64.take 32) 3⌝ ∗
      (Encaps1LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp 18192 ∗
        ptsToUninit sretPtr 961 ∗ ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32 ∗
        ptsTo hdrPtr dqHdr hdr64 ∗ ptsTo randPtr dqRand randBytes))
    (by sep_perm) ?_
  refine AtomSep.Reaches.pure_left
    fun ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hes_len, hss_len, hsret_bnd, hhdr, hrand, hterm⟩ => ?_
  have hss_rb0 : 32 ≤ rb0.x6.toNat := by rw [hx6]; exact hss_len
  rw [← hx1, ← hx2]
  refine Reaches.mono_pre (by sep_perm)
    (step_ser_prologue (dqHdr := dqHdr) (dqRand := dqRand)
      (R := ptsToUninit sretPtr 961 ∗ ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32)
      hpl hk rb0 hsp0 (Nat.le_refl 18192) hss_rb0 hhdr hrand
      fun sp hsp_def hsp_ge hsp_align hsp_bnd rbP => ?_)
  rw [hx1, hx2, serSpillSlots_eq_calleeSaved5 sp rb0, hx5, hx0, hx2, hx3, hx4]
  have hhash_len : (sha3_512List (randBytes ++ hdr64.drop 32)).length = 64 :=
    sha3_512List_length _
  have hss_bytes_len : ((sha3_512List (randBytes ++ hdr64.drop 32)).take 32).length = 32 := by
    simp [hhash_len]
  have hcoins_len : ((sha3_512List (randBytes ++ hdr64.drop 32)).drop 32).length = 32 := by
    simp [hhash_len]
  have hseed_len : (hdr64.take 32).length = 32 := by simp [hhdr]
  -- Phase 1: 3x3 SampleNTT (`+0x0504 -> +0x3280`)
  refine Reaches.mono_pre (by invntt_frame)
    (step_ser_phase1_sample hpl rbP hsp_align hsp_bnd hseed_len hterm
      fun rb1 a00 a01 a02 a10 a11 a12 a20 a21 a22 hsp1 hx29_1 hb_a hr_a0 hr_a1 hr_a2 => ?_)
  -- Split `[0x28 .. 0x1a90)` (`0x1a68`) into `[0x28 .. 0x500)` (`0x4d8`) + `[0x500 .. 0x12d0)` (`0xdd0`) + `[0x12d0 .. 0x1a90)` (`0x7c0`)
  refine rw_sep_at (sp_uninit_split sp 0x28 0x4d8 0x1590) (hp := by invntt_frame) ?_
  refine rw_sep_at (sp_uninit_split sp 0x500 0xdd0 0x7c0) (hp := by invntt_frame) ?_
  simp only [Nat.reduceAdd]
  -- Phase 2: `rHat[0..2]` CBD + NTT (`+0x3280 -> +0x4bfc`)
  refine Reaches.mono_pre (by invntt_frame)
    (step_ser_phase2_rhat (dqCoins := .full) hpl hk rb1 hsp_align hsp_bnd (by decide)
      hsp1 hx29_1 hcoins_len fun rb2 r0 r1 r2 hsp2 hx26_2 hx29_2 hb_r hr_r => ?_)
  -- Phase 3: `e1[0..2]` + `e2` CBD + spill (`+0x4bfc -> +0x5c4c`)
  refine Reaches.mono_pre (by invntt_frame)
    (step_ser_phase3_e1e2 rb2 hpl hk hsp_align hsp_bnd (by decide) hsp2 hx29_2 hcoins_len
      fun rb3 e1_0 e1_1 e1_2 e2 hsp3 hx19_3 hx26_3 hx29_3 hb_e hr_e => ?_)
  -- Split `[0xeb0 .. 0x12d0)` (`0x420`) into `[0xeb0 .. 0x10d0)` (`0x220`) + `[0x10d0 .. 0x12d0)` (`512`)
  refine rw_sep_at (sp_uninit_split sp 0xeb0 0x220 512) (hp := by invntt_frame) ?_
  simp only [Nat.reduceAdd]
  -- Phase 4: `u = InvNTT(A^T ∘ rHat) + e1` (`+0x5c4c -> +0x7744`)
  refine Reaches.mono_pre (by invntt_frame)
    (step_ser_phase4
      (aTrans := sampleMatrixWith sampleNtt 3 (hdr64.take 32) false)
      (rHat := (sampleVecCbd2 3 ((sha3_512List (randBytes ++ hdr64.drop 32)).drop 32) 0).map polyNtt)
      (e1 := sampleVecCbd2 3 ((sha3_512List (randBytes ++ hdr64.drop 32)).drop 32) 3)
      hpl hsp_align hsp3 hx19_3 (hx26_3.trans hx26_2) hx29_3
      hb_a hb_r ⟨hb_e.1, hb_e.2.1, hb_e.2.2.1⟩
      hr_a0 hr_a1 hr_a2 hr_r ⟨hr_e.1, hr_e.2.1, hr_e.2.2.1⟩
      fun rb4 u0 u1 u2 hsp4 _hx29_4 hb_u hr_u => ?_)
  -- Free `coins` (`0x1ab0`), `a00..a22` (`0x1ad0..0x2cd0`), and `e1_0..2` (`0x36c0..0x3cc0`), then merge uninit blocks for Phase 5
  refine forget_ptsTo_at (addr := sp + 0x1ab0#64)
    (bs := (sha3_512List (randBytes ++ hdr64.drop 32)).drop 32) (hp := by invntt_frame) ?_
  rw [hcoins_len]
  refine forget_poly_at (addr := sp + 0x1ad0#64) (vecs := PolyVec128 a00) ?_
  refine forget_poly_at (addr := sp + 0x1cd0#64) (vecs := PolyVec128 a01) ?_
  refine forget_poly_at (addr := sp + 0x1ed0#64) (vecs := PolyVec128 a02) ?_
  refine forget_poly_at (addr := sp + 0x20d0#64) (vecs := PolyVec128 a10) ?_
  refine forget_poly_at (addr := sp + 0x22d0#64) (vecs := PolyVec128 a11) ?_
  refine forget_poly_at (addr := sp + 0x24d0#64) (vecs := PolyVec128 a12) ?_
  refine forget_poly_at (addr := sp + 0x26d0#64) (vecs := PolyVec128 a20) ?_
  refine forget_poly_at (addr := sp + 0x28d0#64) (vecs := PolyVec128 a21) ?_
  refine forget_poly_at (addr := sp + 0x2ad0#64) (vecs := PolyVec128 a22) ?_
  refine forget_poly_at (addr := sp + 0x36c0#64) (vecs := PolyVec128 e1_0) ?_
  refine forget_poly_at (addr := sp + 0x38c0#64) (vecs := PolyVec128 e1_1) ?_
  refine forget_poly_at (addr := sp + 0x3ac0#64) (vecs := PolyVec128 e1_2) ?_
  -- Merge `[0xeb0 .. 0x1a90)` = `0x220 + 0x200 + 0x7c0 = 0xbe0`
  refine rw_sep_at (sp_uninit_split sp 0xeb0 0x220 512).symm (hp := by invntt_frame) ?_
  refine rw_sep_at (sp_uninit_split sp 0xeb0 0x420 0x7c0).symm (hp := by invntt_frame) ?_
  -- Merge `[0x1ab0 .. 0x30c0)` = `32 + 9 * 512 + 0x3c0 + 48 = 0x1610`
  refine rw_sep_at (sp_uninit_split sp 0x1ab0 32 512).symm (hp := by invntt_frame) ?_
  refine rw_sep_at (sp_uninit_split sp 0x1ab0 0x220 512).symm (hp := by invntt_frame) ?_
  refine rw_sep_at (sp_uninit_split sp 0x1ab0 0x420 512).symm (hp := by invntt_frame) ?_
  refine rw_sep_at (sp_uninit_split sp 0x1ab0 0x620 512).symm (hp := by invntt_frame) ?_
  refine rw_sep_at (sp_uninit_split sp 0x1ab0 0x820 512).symm (hp := by invntt_frame) ?_
  refine rw_sep_at (sp_uninit_split sp 0x1ab0 0xa20 512).symm (hp := by invntt_frame) ?_
  refine rw_sep_at (sp_uninit_split sp 0x1ab0 0xc20 512).symm (hp := by invntt_frame) ?_
  refine rw_sep_at (sp_uninit_split sp 0x1ab0 0xe20 512).symm (hp := by invntt_frame) ?_
  refine rw_sep_at (sp_uninit_split sp 0x1ab0 0x1020 512).symm (hp := by invntt_frame) ?_
  refine rw_sep_at (sp_uninit_split sp 0x1ab0 0x1220 0x3c0).symm (hp := by invntt_frame) ?_
  refine rw_sep_at (sp_uninit_split sp 0x1ab0 0x15e0 48).symm (hp := by invntt_frame) ?_
  -- Merge `[0x36c0 .. 0x4200)` = `3 * 512 + 0x540 = 0xb40`
  refine rw_sep_at (sp_uninit_split sp 0x36c0 512 512).symm (hp := by invntt_frame) ?_
  refine rw_sep_at (sp_uninit_split sp 0x36c0 1024 512).symm (hp := by invntt_frame) ?_
  refine rw_sep_at (sp_uninit_split sp 0x36c0 1536 0x540).symm (hp := by invntt_frame) ?_
  simp only [Nat.reduceAdd]
  -- Phase 5: `ct1` compression + `EncapsState::to_bytes` + output writeback (`+0x7744 -> +0x7b74`)
  refine Reaches.mono_pre (by invntt_frame)
    (step_ser_phase5_ok (Bu := 1664) (Br := 1664) (Be2 := 2)
      hpl rb4 hsp4 hsp_align (by omega) hes_len hsret_bnd hss_bytes_len hrand
      hb_u.1 hb_u.2.1 hb_u.2.2 hr_u.1 hr_u.2.1 hr_u.2.2
      hb_r.1 hb_r.2.1 hb_r.2.2 hr_r.1 hr_r.2.1 hr_r.2.2
      hb_e.2.2.2 hr_e.2.2.2 (by decide) (by decide) (by decide)
      fun rb5 hsp5 => ?_)
  -- Epilogue (`+0x7b74 -> +0x7ba4`)
  refine Reaches.mono_pre ?_
    (step_ser_epilogue
      (Q := ptsTo sretPtr .full ([0#8] ++ (encaps1SerTriple hdr64 randBytes).1) ∗
            ptsTo esPtr .full (encaps1SerTriple hdr64 randBytes).2.1 ∗
            ptsTo ssPtr .full (encaps1SerTriple hdr64 randBytes).2.2 ∗
            ptsTo hdrPtr dqHdr hdr64 ∗ ptsTo randPtr dqRand randBytes)
      rb0 rb5 hsp0 hsp_def hsp_ge (by decide) hsp5)
  dsimp only [encaps1SerTriple]
  invntt_frame

end ComposeIrred

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1TopSer
