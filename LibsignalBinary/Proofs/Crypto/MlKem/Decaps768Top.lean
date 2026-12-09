/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Select -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeInit
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Decode
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDec
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNtt
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoise
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUSer
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencU
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVPrep
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencV

/-!
# ML-KEM-768 `decapsulate_compressed_key` Top-Level Composition (`Decaps768Top`)

Composes the 6 phases of `decapsulateNeonAtom` (`+0x0000 .. +0xdd48`) and the 5-instruction
`decapsulateWrapperAtom` (`mlkemDecapsSym`, `+0x00 .. +0x14`) (`LibsignalBinary`):

1. `Decaps768Decode.step_decaps_decode` (`+0x0000 -> +0x1940`): prologue & `s, u, v` input decode.
2. `Decaps768CpaDec.step_cpaDec` (`+0x1940 -> +0x3fd0`): IND-CPA decrypt, `G(m' || h)`, `J(z || ct)`,
   and `t_hat[0..2]` unpack.
3. `Decaps768SampleNtt.step_sampleNtt` (`+0x3fd0 -> +0x70ec`): `3 × 3` matrix `SampleNTT` (`A_hat^T`).
4. `Decaps768ReencNoise.step_reenc_noise` (`+0x70ec -> +0x9a8c`): FO `r_hat[0..2]`, `e1[0..2]`, `e2`.
5. `Decaps768ReencU.step_reencU` (`+0x9a8c -> +0xb814`): FO `u'` & `ct1'` (`compressAndEncode 10`).
6. `Decaps768ReencV.step_reencV` (`+0xb814 -> +0xdcec`): FO `v'` & `ct2'` (`compressAndEncode 4`).
7. `Decaps768Select.step_select_and_epilogue` (`+0xdcec -> +0xdd48`) + `decapsulate_wrapper_ok`:
   constant-time ciphertext comparison, shared-secret selection, frame teardown, and tail-call wrapper.

Exports both:
- `mlkem768_decapsulate_term_sym_ok`: terminating `AbiCallOk` at `pl.symAddr mlkemDecapsSym`
  under `Mlkem768DecapsTerminates dkVec`.
- `mlkem768_decapsulate_sym_ok`: unconditional `SampleNttExcuseCtx`-backed `AbiCallOk` at
  `pl.symAddr mlkemDecapsSym` (`rfl`-matching `Spqr.ChunkedRecvDeps.mlKemDecapsCallSpec mlkem768Incremental`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Top

open Arm64 (leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac Entails ExecAt MachineRegs Reaches SepPersistent SepProp StackBelow
  emp pers_elim pure_sepConj_intro_left ptsTo ptsToUninit regsOwn
  sepConj_emp sepConj_mono_left sepConj_mono_right sepExists_intro sepForall_elim sepImp_elim
)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.MLKEM (
  Kyber1024EncapsTerminates Kyber1024DecapsTerminates
  Mlkem768FromSeedTerminates Mlkem768Encaps1Terminates Mlkem768DecapsTerminates
)
open LibsignalBinary.Generated.Crypto (
  libcrux_ml_kem_cst16_off3d0Atom libcrux_ml_kem_cst16_off3e0Atom
  libcrux_ml_kem_cst16_off3f0Atom libcrux_ml_kem_cst16_off400Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  sha3_512List shake256List
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly16 byteDecodeMod polyAdd polyNtt polyInvNtt
  compressAndEncode decodeAndDecompress samplePolyCbd2 sampleNtt vecDotNtt
  indCpaDecrypt mlkem768Incremental
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  sha3_512List_length shake256List_length compressAndEncode_length
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (neonPolyNttBinomial16)
open LibsignalBinary.Proofs.Crypto.Spec (
  kyberEncapsSym kyberDecapsSym mlkemFromSeedSym mlkemEncaps1Sym mlkemDecapsSym
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (KeccakNeonContracts)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon (keccak_neon_holds)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateWrapperAtom decapsulateNeonAtom
  Decaps768Placement Decaps768LoadedCtx reaches_forget_ptsTo
  poly16ToBytes poly16ToBytes_length
  vec32ToBytes vec32ToBytes_length vec32SlotsFrom vec32SlotsFrom_eq_ptsTo_slice
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeInit (DecapsSaveArea)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Decode (
  DecapsDecodeSpills DecapsDecodeUninit step_decaps_decode
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDec (decapsSaveArea mSpillSlots step_cpaDec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNtt (step_sampleNtt)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoise (step_reenc_noise)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure (polyBounded16_mono)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUSer (
  decapsUninitSizes decaps_uninit_eq_sizes reaches_frame three_poly_split
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencU (step_reencU)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencV (step_reencV)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Select (
  mlkem768Decaps_pipeline_eq reaches_reclaim_mSpillSlots step_select_and_epilogue
  mlKemDecapsNeonSpec mlKemDecapsCallSpec
  mlKemDecapsCallSpec_frameX16 mlKemDecapsCallSpec_frameX30
  decapsulate_wrapper_ok
)

export LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Select (
  mlKemDecapsNeonSpec mlKemDecapsCallSpec
  mlKemDecapsCallSpec_frameX16 mlKemDecapsCallSpec_frameX30
)

/-! ## 1. `SampleNTT` Excuse Token (`rfl`-Aligned with `Cli.ExtDepsPlacement`) & Bridge Lemmas -/

/-- Separation-logic witness at `pc'` that execution has arrived at one of the 5 `libcrux_ml_kem`
    `SampleNTT` entry points on a non-terminating input (`rfl`-identical to
    `Cli.ExtDepsPlacement.SampleNttStuckPost` and `Kyber1024.SampleNttStuckPost`). -/
@[expose] def SampleNttStuckPost (pl : LinkPlacement) (pc' : BitVec 64) : SepProp :=
  ∃ₛ (rb : MachineRegs) (dq : Dfrac) (bs : List (BitVec 8)) (R : SepProp),
    ⌜(pc' = pl.symAddr kyberEncapsSym ∧
        bs.length = 1568 ∧ ¬ Kyber1024EncapsTerminates bs) ∨
      (pc' = pl.symAddr kyberDecapsSym ∧
        bs.length = 3168 ∧ ¬ Kyber1024DecapsTerminates bs) ∨
      (pc' = pl.symAddr mlkemFromSeedSym ∧
        ∃ h : bs.length = 64, ¬ Mlkem768FromSeedTerminates ⟨bs, h⟩) ∨
      (pc' = pl.symAddr mlkemEncaps1Sym ∧
        bs.length = rb.x1.toNat ∧ ¬ Mlkem768Encaps1Terminates bs) ∨
      (pc' = pl.symAddr mlkemDecapsSym ∧
        ∃ h : bs.length = 2400, ¬ Mlkem768DecapsTerminates ⟨bs, h⟩)⌝ ∗
    regsOwn rb ∗
    ptsTo rb.x0 dq bs ∗
    R

/-- Persistent continuation token discharging any `¬ *Terminates` branch at a `SampleNTT` entry
    (`rfl`-identical to `Cli.ExtDepsPlacement.SampleNttExcuseCtx` and `Kyber1024.SampleNttExcuseCtx`). -/
@[expose] def SampleNttExcuseCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) : SepProp :=
  AtomSep.pers (∀ₛ pc', SampleNttStuckPost pl pc' -∗ ExecAt onExit pc')

instance instSepPersistentSampleNttExcuseCtx (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) : SepPersistent (SampleNttExcuseCtx onExit pl) := by
  unfold SampleNttExcuseCtx; infer_instance

/-- Discharges `Reaches onExit pc P post` when `P` splits into
    `SampleNttExcuseCtx onExit pl ∗ SampleNttStuckPost pl pc ∗ R`. -/
theorem reaches_of_sampleNttStuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hsplit : P ⊢ (SampleNttExcuseCtx onExit pl ∗ SampleNttStuckPost pl pc) ∗ R) :
    Reaches onExit pc P post := by
  refine Reaches.of_execAt post (Entails.trans hsplit (ExecAt.frame_drop R ?_))
  unfold SampleNttExcuseCtx
  exact sepImp_elim
    (Entails.trans (pers_elim _)
      (sepForall_elim (fun pc' => SampleNttStuckPost pl pc' -∗ ExecAt onExit pc') pc))

private theorem cst3e0_bytes_eq :
    libcrux_ml_kem_cst16_off3e0Atom.bytes =
      leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0) := by decide

private theorem cst3d0_bytes_eq :
    libcrux_ml_kem_cst16_off3d0Atom.bytes =
      leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0) := by decide

private theorem cst400_len : libcrux_ml_kem_cst16_off400Atom.bytes.length = 16 := by decide
private theorem cst3f0_len : libcrux_ml_kem_cst16_off3f0Atom.bytes.length = 16 := by decide

private theorem decapsSaveArea_eq (sp : BitVec 64) (rb0 : MachineRegs) :
    DecapsSaveArea sp rb0 = decapsSaveArea sp rb0 := rfl

private theorem mSpillSlots_eq_vprep (sp : BitVec 64) (m' : List (BitVec 8)) :
    mSpillSlots sp m' = Decaps768ReencVPrep.mSpillSlots sp m' := rfl

private theorem nine_poly_len (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Poly16) :
    (poly16ToBytes a00 ++ poly16ToBytes a01 ++ poly16ToBytes a02 ++
     poly16ToBytes a10 ++ poly16ToBytes a11 ++ poly16ToBytes a12 ++
     poly16ToBytes a20 ++ poly16ToBytes a21 ++ poly16ToBytes a22).length = 0x1200 := by
  simp only [List.length_append, poly16ToBytes_length]

private theorem e2Slots30_eq_ptsTo (sp : BitVec 64) (e2 : Poly16) :
    vec32SlotsFrom (sp + 0x590#64) .full (PolyVec128 e2) 0 30 =
      ptsTo (sp + 0x590#64) .full ((vec32ToBytes (PolyVec128 e2)).take 480) := by
  rw [vec32SlotsFrom_eq_ptsTo_slice (sp + 0x590#64) .full (PolyVec128 e2) 0 30 (by decide)]
  simp only [Nat.mul_zero, BitVec.add_zero, List.drop_zero]

private theorem e2Slots30_take_len (e2 : Poly16) :
    ((vec32ToBytes (PolyVec128 e2)).take 480).length = 0x1e0 := by
  rw [List.length_take, vec32ToBytes_length]; decide

private theorem forget_at {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hlen : bs.length = n) (hpull : P ⊢ ptsTo addr .full bs ∗ Q)
    (hcont : Reaches onExit pc (ptsToUninit addr n ∗ Q) post) :
    Reaches onExit pc P post := by
  refine reaches_forget_ptsTo hpull ?_
  rwa [hlen]

/-! ## 2. Full `decapsulateNeonAtom` Contract (`+0x0000 .. +0xdd48`) -/

section CoreIrred
attribute [local irreducible]
  Decaps768LoadedCtx DecapsSaveArea decapsSaveArea
  leBytes64 leBytes128 poly16ToBytes PolyVec128 vec32SlotsFrom
  mSpillSlots Decaps768ReencVPrep.mSpillSlots
  byteDecodeMod decodeAndDecompress compressAndEncode sampleNtt samplePolyCbd2
  polyNtt polyInvNtt polyAdd vecDotNtt indCpaDecrypt sha3_512List shake256List

private theorem decapsulate_neon_core_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (hk : KeccakNeonContracts pl) (stackNeed : Nat)
    (dkPtr ct1Ptr ct2Ptr sretPtr : BitVec 64) (dqDk dqCt1 dqCt2 : Dfrac)
    (dkVec : List.Vector (BitVec 8) 2400)
    (ct1Vec : List.Vector (BitVec 8) 960)
    (ct2Vec : List.Vector (BitVec 8) 128)
    (hstack : 27088 ≤ stackNeed) :
    AbiCallOk onExit (pl.atomAddr decapsulateNeonAtom.id)
      (Decaps768LoadedCtx pl)
      (mlKemDecapsNeonSpec stackNeed dkPtr ct1Ptr ct2Ptr sretPtr dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0_al
  dsimp only [mlKemDecapsNeonSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = sretPtr ∧ rb0.x1 = dkPtr ∧ rb0.x2 = ct1Ptr ∧ rb0.x3 = ct2Ptr ∧
        Mlkem768DecapsTerminates dkVec ∧
        dkPtr.toNat + 2400 ≤ 2 ^ 64 ∧ ct1Ptr.toNat + 960 ≤ 2 ^ 64 ∧
        ct2Ptr.toNat + 128 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      (Decaps768LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗
        ptsTo dkPtr dqDk dkVec.toList ∗ ptsTo ct1Ptr dqCt1 ct1Vec.toList ∗
        ptsTo ct2Ptr dqCt2 ct2Vec.toList ∗ ptsToUninit sretPtr 32))
    (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx2, hx3, hterm, hdk_bnd, _, _, _⟩ => ?_
  let dkBs := dkVec.toList
  let ct1Bs := ct1Vec.toList
  let ct2Bs := ct2Vec.toList
  have hdk_len : dkBs.length = 2400 := dkVec.2
  have hct1_len : ct1Bs.length = 960 := ct1Vec.2
  have hct2_len : ct2Bs.length = 128 := ct2Vec.2
  -- Phase 1 (`+0x0000 -> +0x1940`): Prologue & input decode (`s0..s2`, `u0..u2`, `vPoly`)
  refine reaches_frame
    (step_decaps_decode hpl rb0
      (sretPtr := sretPtr) (dkPtr := dkPtr) (ct1Ptr := ct1Ptr) (ct2Ptr := ct2Ptr)
      (cap := stackNeed) (dqDk := dqDk) (dqCt1 := dqCt1) (dqCt2 := dqCt2)
      hsp0_al (by omega) hdk_len hct1_len hct2_len hx0 hx1 hx2 hx3
      fun sp s0 s1 s2 u0 u1 u2 vPoly rb1 hsp_sub hsp0_ge hsp_al hsp_hi
        hs0_b hs0_r hs1_b hs1_r hs2_b hs2_r hu0_b hu0_r hu1_b hu1_r hu2_b hu2_r hv_b hv_r
        r1_sp r1_22 r1_25 r1_28 r1_29 => ?_)
    (by sep_cancel; exact Entails.rfl)
  dsimp only [DecapsDecodeSpills, DecapsDecodeUninit]
  -- Phase 2 (`+0x1940 -> +0x3fd0`): IND-CPA decrypt, `G(m' || h)`, `J(z || ct)`, `t_hat[0..2]` unpack
  refine reaches_frame
    (step_cpaDec hpl hk rb1 (sp := sp) (dkPtr := dkPtr) (cap := stackNeed - 25952) (dqDk := dqDk)
      s0 s1 s2 u0 u1 u2 vPoly
      (by omega) hdk_len hct1_len hct2_len hsp_al hsp_hi r1_sp r1_29
      hs0_b hs0_r hs1_b hs1_r hs2_b hs2_r hu0_b hu0_r hu1_b hu1_r hu2_b hu2_r hv_b hv_r
      fun tHat0 tHat1 tHat2 rb2 hm'_len ht0_b ht0_r ht1_b ht1_r ht2_b ht2_r
        r2_sp r2_22 r2_24 r2_25 _ _ r2_28 r2_29 => ?_)
    (by sep_cancel; exact Entails.rfl)
  -- Phase 3 (`+0x3fd0 -> +0x70ec`): `3 × 3` matrix `SampleNTT` (`A_hat^T`)
  have hm260_pre : (ptsToUninit (sp + 0x260#64) 0x590 ∗ ptsToUninit (sp + 0x7f0#64) 0x30) =
      ptsToUninit (sp + 0x260#64) 0x5c0 := by
    rw [decaps_uninit_eq_sizes sp 0x260 0x5c0 [0x590, 0x30] rfl]
    dsimp only [decapsUninitSizes, Nat.reduceAdd]
  have htHat_len : (poly16ToBytes tHat0 ++ poly16ToBytes tHat1 ++ poly16ToBytes tHat2).length = 1536 := by
    simp only [List.length_append, poly16ToBytes_length]
  refine reaches_frame
    (step_sampleNtt hpl (rb := rb2) (sp := sp) (dkPtr := dkPtr) (dqDk := dqDk) (dkBs := dkBs)
      (tHatBytes := poly16ToBytes tHat0 ++ poly16ToBytes tHat1 ++ poly16ToBytes tHat2)
      (tail32 := List.replicate 32 0#8)
      hdk_len hdk_bnd htHat_len (by decide) hterm hsp_al hsp_hi
      r2_sp (r2_22.trans r1_22) r2_24 (r2_25.trans r1_25) (r2_28.trans r1_28) r2_29
      fun a00 a01 a02 a10 a11 a12 a20 a21 a22 rb3
        ha00_b ha00_r ha01_b ha01_r ha02_b ha02_r
        ha10_b ha10_r ha11_b ha11_r ha12_b ha12_r
        ha20_b ha20_r ha21_b ha21_r ha22_b ha22_r
        r3_sp r3_19 r3_22 r3_29 => ?_)
    (by sep_rw [hm260_pre]; sep_cancel; exact Entails.rfl)
  -- Phase 4 (`+0x70ec -> +0x9a8c`): FO noise `r_hat[0..2]`, `e1[0..2]`, `e2`
  let m' := indCpaDecrypt 3 10 4 (dkBs.take 1152) (ct1Bs ++ ct2Bs)
  let kr := sha3_512List (m' ++ (dkBs.drop 2336).take 32)
  let rCoins := (kr.drop 32).take 32
  have hkr_len : kr.length = 64 := sha3_512List_length _
  have hrCoins_len : rCoins.length = 32 := by
    dsimp only [rCoins]; rw [List.length_take, List.length_drop, hkr_len]; decide
  rw [cst3e0_bytes_eq, cst3d0_bytes_eq,
      decaps_uninit_eq_sizes sp 0x260 0x6f0 [0x330, 0x3c0] rfl,
      decaps_uninit_eq_sizes sp 0x2eb0 0x1840 [0x20, 0x200, 0x1620] rfl,
      decaps_uninit_eq_sizes sp 0x4b30 0x12d0 [0x30, 0x600, 0x600, 0x80, 0x20, 0x180, 0x480] rfl,
      decaps_uninit_eq_sizes sp 0x5e00 0x690 [0x200, 0x3d0, 0xc0] rfl,
      decaps_uninit_eq_sizes sp 0x64b0 0x10 [8, 8] rfl]
  dsimp only [decapsUninitSizes, Nat.reduceAdd]
  refine reaches_frame
    (step_reenc_noise hpl hk rb3 (sp := sp) (cap := stackNeed - 25952) (rCoins := rCoins)
      hsp_al hsp_hi (by omega) r3_sp r3_19 r3_22 r3_29 hrCoins_len
      fun rb4 r4_sp r4_0 r4_1 r4_2 r4_19 r4_20 r4_22 r4_29
        hr0_b hr0_r hr1_b hr1_r hr2_b hr2_r
        he1_0_b he1_0_r he1_1_b he1_1_r he1_2_b he1_2_r he2_b he2_r => ?_)
    (by sep_cancel; exact Entails.rfl)
  -- Phase 5a (`+0x9a8c -> +0xb814`): FO `u'` & `ct1'` (`compressAndEncode 10`)
  refine forget_at (addr := sp + 0x46f0#64) (bs := List.replicate 0x440 0#8) (n := 0x440)
    (by decide) (by sep_cancel; exact Entails.rfl) ?_
  rw [decaps_uninit_eq_sizes sp 0x7b0 0x1a0 [0x10, 0x190] rfl,
      decaps_uninit_eq_sizes sp 0x30d0 0x1620 [0x418, 0x1208] rfl,
      decaps_uninit_eq_sizes sp 0x46f0 0x440 [0x3c0, 0x80] rfl]
  dsimp only [decapsUninitSizes, Nat.reduceAdd]
  have hm2ed0_u : (ptsToUninit (sp + 0x2ed0#64) 0x200 ∗ ptsToUninit (sp + 0x30d0#64) 0x418) =
      ptsToUninit (sp + 0x2ed0#64) 0x618 := by
    rw [decaps_uninit_eq_sizes sp 0x2ed0 0x618 [0x200, 0x418] rfl]
    dsimp only [decapsUninitSizes, Nat.reduceAdd]
  have hm5800_u : (ptsToUninit (sp + 0x5800#64) 0x180 ∗ ptsToUninit (sp + 0x5980#64) 0x480) =
      ptsToUninit (sp + 0x5800#64) 0x600 := by
    rw [decaps_uninit_eq_sizes sp 0x5800 0x600 [0x180, 0x480] rfl]
    dsimp only [decapsUninitSizes, Nat.reduceAdd]
  have hm6000_u : (ptsToUninit (sp + 0x6000#64) 0x3d0 ∗ ptsToUninit (sp + 0x63d0#64) 0xc0) =
      ptsToUninit (sp + 0x6000#64) 0x490 := by
    rw [decaps_uninit_eq_sizes sp 0x6000 0x490 [0x3d0, 0xc0] rfl]
    dsimp only [decapsUninitSizes, Nat.reduceAdd]
  refine reaches_frame
    (step_reencU hpl rb4 (sp := sp) (cap := stackNeed - 25952)
      (dq90 := .full) (dqA0 := .full) (dqMat := .full)
      a00 a01 a02 a10 a11 a12 a20 a21 a22 _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hsp_al hsp_hi r4_sp r4_0 r4_1 r4_2 r4_19 r4_20 r4_22
      (polyBounded16_mono (by decide) ha00_b) (polyBounded16_mono (by decide) ha01_b) (polyBounded16_mono (by decide) ha02_b)
      (polyBounded16_mono (by decide) ha10_b) (polyBounded16_mono (by decide) ha11_b) (polyBounded16_mono (by decide) ha12_b)
      (polyBounded16_mono (by decide) ha20_b) (polyBounded16_mono (by decide) ha21_b) (polyBounded16_mono (by decide) ha22_b)
      (polyBounded16_mono (by decide) hr0_b) (polyBounded16_mono (by decide) hr1_b) (polyBounded16_mono (by decide) hr2_b)
      ha00_r ha01_r ha02_r ha10_r ha11_r ha12_r ha20_r ha21_r ha22_r
      hr0_r hr1_r hr2_r he1_0_b he1_0_r he1_1_b he1_1_r he1_2_b he1_2_r
      fun rb5 hct1'_len r5_sp r5_19 r5_29 => ?_)
    (by sep_rw [hm2ed0_u]; sep_rw [hm5800_u]; sep_rw [hm6000_u]; sep_cancel; exact Entails.rfl)
  -- Phase 5b (`+0xb814 -> +0xdcec`): FO `v'` & `ct2'` (`compressAndEncode 4`)
  rw [three_poly_split (sp + 0x16b0#64) .full tHat0 tHat1 tHat2]
  simp only [BitVec.add_assoc,
    show (0x16b0#64 : BitVec 64) + 0x200#64 = 0x18b0#64 from rfl,
    show (0x16b0#64 : BitVec 64) + 0x400#64 = 0x1ab0#64 from rfl]
  rw [decaps_uninit_eq_sizes sp 0x7c0 0x190 [0xc0, 208] rfl,
      decaps_uninit_eq_sizes sp 0x4b60 0x600 [0x200, 0x400] rfl,
      decaps_uninit_eq_sizes sp 0x5160 0x600 [0x200, 0x400] rfl,
      decaps_uninit_eq_sizes sp 0x5800 0x600 [0x440, 0x1c0] rfl,
      decaps_uninit_eq_sizes sp 0x6000 0x490 [0x200, 0x290] rfl]
  dsimp only [decapsUninitSizes, Nat.reduceAdd]
  have hm5e00_v : (ptsToUninit (sp + 0x5e00#64) 0x200 ∗ ptsToUninit (sp + 0x6000#64) 0x200) =
      ptsToUninit (sp + 0x5e00#64) 0x400 := by
    rw [decaps_uninit_eq_sizes sp 0x5e00 0x400 [0x200, 0x200] rfl]
    dsimp only [decapsUninitSizes, Nat.reduceAdd]
  refine reaches_frame
    (step_reencV hpl rb5 (sp := sp) (cap := stackNeed - 25952)
      (dq90 := .full) (dqA0 := .full) (dqT0 := .full) (dqT1 := .full) (dqT2 := .full)
      (dqR0 := .full) (dqR1 := .full) (dqR2 := .full)
      tHat0 tHat1 tHat2 _ _ _ _
      _ _ _ _ _ _ _ m' _
      hsp_al hsp_hi r5_sp r5_19
      (polyBounded16_mono (by decide) ht0_b) (polyBounded16_mono (by decide) ht1_b) (polyBounded16_mono (by decide) ht2_b)
      (polyBounded16_mono (by decide) hr0_b) (polyBounded16_mono (by decide) hr1_b) (polyBounded16_mono (by decide) hr2_b)
      ht0_r ht1_r ht2_r hr0_r hr1_r hr2_r he2_b he2_r hm'_len hct1'_len
      fun rb6 r6_sp r6_29 => ?_)
    (by sep_rw [mSpillSlots_eq_vprep sp m']; sep_rw [hm5e00_v]; sep_cancel; exact Entails.rfl)
  -- Phase 6 (`+0xdcec -> +0xdd48`): Reclaim dead temporaries, constant-time compare & select, epilogue
  let prf := fun (i : Nat) => shake256List 128 (rCoins ++ [BitVec.ofNat 8 i])
  let rHat0 : Poly16 := neonPolyNttBinomial16 (neonCbd2Poly16 (prf 0))
  let rHat1 : Poly16 := neonPolyNttBinomial16 (neonCbd2Poly16 (prf 1))
  let rHat2 : Poly16 := neonPolyNttBinomial16 (neonCbd2Poly16 (prf 2))
  let e2 : Poly16 := neonCbd2Poly16 (prf 6)
  rw [e2Slots30_eq_ptsTo sp e2, ← mSpillSlots_eq_vprep sp m']
  refine reaches_reclaim_mSpillSlots (m' := m') (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x090#64) (bs := libcrux_ml_kem_cst16_off400Atom.bytes) (n := 16)
    cst400_len (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x0a0#64) (bs := libcrux_ml_kem_cst16_off3f0Atom.bytes) (n := 16)
    cst3f0_len (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x240#64)
    (bs := leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0)) (n := 16)
    (AtomSep.length_leBytes128 _) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x250#64)
    (bs := leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)) (n := 16)
    (AtomSep.length_leBytes128 _) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x590#64) (bs := (vec32ToBytes (PolyVec128 e2)).take 480) (n := 0x1e0)
    (e2Slots30_take_len e2) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x780#64) (bs := leBytes128 (PolyVec128 e2 ⟨30, by decide⟩)) (n := 16)
    (AtomSep.length_leBytes128 _) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x7a0#64) (bs := leBytes128 (PolyVec128 e2 ⟨31, by decide⟩)) (n := 16)
    (AtomSep.length_leBytes128 _) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x1230#64) (bs := rCoins) (n := 32)
    hrCoins_len (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x16b0#64) (bs := poly16ToBytes tHat0) (n := 512)
    (poly16ToBytes_length tHat0) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x18b0#64) (bs := poly16ToBytes tHat1) (n := 512)
    (poly16ToBytes_length tHat1) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x1ab0#64) (bs := poly16ToBytes tHat2) (n := 512)
    (poly16ToBytes_length tHat2) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x1cb0#64)
    (bs := poly16ToBytes a00 ++ poly16ToBytes a01 ++ poly16ToBytes a02 ++
           poly16ToBytes a10 ++ poly16ToBytes a11 ++ poly16ToBytes a12 ++
           poly16ToBytes a20 ++ poly16ToBytes a21 ++ poly16ToBytes a22) (n := 0x1200)
    (nine_poly_len a00 a01 a02 a10 a11 a12 a20 a21 a22) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x2ed0#64) (bs := poly16ToBytes rHat0) (n := 512)
    (poly16ToBytes_length rHat0) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x30d0#64) (bs := poly16ToBytes rHat1) (n := 512)
    (poly16ToBytes_length rHat1) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x32d0#64) (bs := poly16ToBytes rHat2) (n := 512)
    (poly16ToBytes_length rHat2) (by sep_cancel; exact Entails.rfl) ?_
  have hctPrime_len :
      (compressAndEncode 10 (polyAdd (polyInvNtt (vecDotNtt 3
          #[sampleNtt ((dkBs.drop 2304).take 32 ++ [0#8, 0#8]),
            sampleNtt ((dkBs.drop 2304).take 32 ++ [0#8, 1#8]),
            sampleNtt ((dkBs.drop 2304).take 32 ++ [0#8, 2#8])]
          #[polyNtt (samplePolyCbd2 (shake256List 128 (rCoins ++ [0#8]))),
            polyNtt (samplePolyCbd2 (shake256List 128 (rCoins ++ [1#8]))),
            polyNtt (samplePolyCbd2 (shake256List 128 (rCoins ++ [2#8])))]))
          (samplePolyCbd2 (shake256List 128 (rCoins ++ [3#8])))) ++
       compressAndEncode 10 (polyAdd (polyInvNtt (vecDotNtt 3
          #[sampleNtt ((dkBs.drop 2304).take 32 ++ [1#8, 0#8]),
            sampleNtt ((dkBs.drop 2304).take 32 ++ [1#8, 1#8]),
            sampleNtt ((dkBs.drop 2304).take 32 ++ [1#8, 2#8])]
          #[polyNtt (samplePolyCbd2 (shake256List 128 (rCoins ++ [0#8]))),
            polyNtt (samplePolyCbd2 (shake256List 128 (rCoins ++ [1#8]))),
            polyNtt (samplePolyCbd2 (shake256List 128 (rCoins ++ [2#8])))]))
          (samplePolyCbd2 (shake256List 128 (rCoins ++ [4#8])))) ++
       compressAndEncode 10 (polyAdd (polyInvNtt (vecDotNtt 3
          #[sampleNtt ((dkBs.drop 2304).take 32 ++ [2#8, 0#8]),
            sampleNtt ((dkBs.drop 2304).take 32 ++ [2#8, 1#8]),
            sampleNtt ((dkBs.drop 2304).take 32 ++ [2#8, 2#8])]
          #[polyNtt (samplePolyCbd2 (shake256List 128 (rCoins ++ [0#8]))),
            polyNtt (samplePolyCbd2 (shake256List 128 (rCoins ++ [1#8]))),
            polyNtt (samplePolyCbd2 (shake256List 128 (rCoins ++ [2#8])))]))
          (samplePolyCbd2 (shake256List 128 (rCoins ++ [5#8])))) ++
       compressAndEncode 4 (polyAdd (polyAdd (polyInvNtt (vecDotNtt 3
          #[byteDecodeMod 12 ((dkBs.drop 1152).take 384),
            byteDecodeMod 12 ((dkBs.drop 1536).take 384),
            byteDecodeMod 12 ((dkBs.drop 1920).take 384)]
          #[polyNtt (samplePolyCbd2 (shake256List 128 (rCoins ++ [0#8]))),
            polyNtt (samplePolyCbd2 (shake256List 128 (rCoins ++ [1#8]))),
            polyNtt (samplePolyCbd2 (shake256List 128 (rCoins ++ [2#8])))]))
          (samplePolyCbd2 (shake256List 128 (rCoins ++ [6#8]))))
          (decodeAndDecompress 1 m'))).length = 1088 := by
    rw [List.length_append, hct1'_len, compressAndEncode_length]
  refine forget_at (addr := sp + 0x46f0#64) (n := 1088)
    hctPrime_len (by sep_cancel; exact Entails.rfl) ?_
  -- Coalesce the 6 dead intervals `[0..0x88), [0x90..0xd90), [0x1230..0x5800), [0x5c40..0x6490), [0x64b0..0x64c0)`:
  have hm000 : (ptsToUninit sp 8 ∗ ptsToUninit (sp + 0x08#64) 0x80) = ptsToUninit sp 0x088 := by
    have h := decaps_uninit_eq_sizes sp 0 0x088 [8, 0x80] rfl
    dsimp only [decapsUninitSizes, Nat.reduceAdd] at h
    rw [BitVec.add_zero] at h
    exact h.symm
  have hm090 :
      (ptsToUninit (sp + 0x090#64) 16 ∗ ptsToUninit (sp + 0x0a0#64) 16 ∗
       ptsToUninit (sp + 0x0b0#64) 0x190 ∗ ptsToUninit (sp + 0x240#64) 16 ∗
       ptsToUninit (sp + 0x250#64) 16 ∗ ptsToUninit (sp + 0x260#64) 0x330 ∗
       ptsToUninit (sp + 0x590#64) 0x1e0 ∗ ptsToUninit (sp + 0x770#64) 0x10 ∗
       ptsToUninit (sp + 0x780#64) 16 ∗ ptsToUninit (sp + 0x790#64) 0x10 ∗
       ptsToUninit (sp + 0x7a0#64) 16 ∗ ptsToUninit (sp + 0x7b0#64) 0x10 ∗
       ptsToUninit (sp + 0x7c0#64) 0xc0 ∗ ptsToUninit (sp + 0x880#64) 208 ∗
       ptsToUninit (sp + 0x950#64) 0x440) = ptsToUninit (sp + 0x090#64) 0x0d00 := by
    have h := decaps_uninit_eq_sizes sp 0x090 0x0d00
      [16, 16, 0x190, 16, 16, 0x330, 0x1e0, 0x10, 16, 0x10, 16, 0x10, 0xc0, 208, 0x440] rfl
    dsimp only [decapsUninitSizes, Nat.reduceAdd] at h
    exact h.symm
  have hm1230 :
      (ptsToUninit (sp + 0x1230#64) 32 ∗ ptsToUninit (sp + 0x1250#64) 0x460 ∗
       ptsToUninit (sp + 0x16b0#64) 512 ∗ ptsToUninit (sp + 0x18b0#64) 512 ∗
       ptsToUninit (sp + 0x1ab0#64) 512 ∗ ptsToUninit (sp + 0x1cb0#64) 0x1200 ∗
       ptsToUninit (sp + 0x2eb0#64) 0x20 ∗ ptsToUninit (sp + 0x2ed0#64) 512 ∗
       ptsToUninit (sp + 0x30d0#64) 512 ∗ ptsToUninit (sp + 0x32d0#64) 512 ∗
       ptsToUninit (sp + 0x34d0#64) 0x18 ∗ ptsToUninit (sp + 0x34e8#64) 0x1208 ∗
       ptsToUninit (sp + 0x46f0#64) 1088 ∗ ptsToUninit (sp + 0x4b30#64) 0x30 ∗
       ptsToUninit (sp + 0x4b60#64) 0x200 ∗ ptsToUninit (sp + 0x4d60#64) 0x400 ∗
       ptsToUninit (sp + 0x5160#64) 0x200 ∗ ptsToUninit (sp + 0x5360#64) 0x400 ∗
       ptsToUninit (sp + 0x5760#64) 0x80 ∗ ptsToUninit (sp + 0x57e0#64) 0x20) =
      ptsToUninit (sp + 0x1230#64) 0x45d0 := by
    have h := decaps_uninit_eq_sizes sp 0x1230 0x45d0
      [32, 0x460, 512, 512, 512, 0x1200, 0x20, 512, 512, 512,
       0x18, 0x1208, 1088, 0x30, 0x200, 0x400, 0x200, 0x400, 0x80, 0x20] rfl
    dsimp only [decapsUninitSizes, Nat.reduceAdd] at h
    exact h.symm
  have hm5c40 :
      (ptsToUninit (sp + 0x5c40#64) 0x1c0 ∗ ptsToUninit (sp + 0x5e00#64) 0x400 ∗
       ptsToUninit (sp + 0x6200#64) 0x290) = ptsToUninit (sp + 0x5c40#64) 0x0850 := by
    have h := decaps_uninit_eq_sizes sp 0x5c40 0x0850 [0x1c0, 0x400, 0x290] rfl
    dsimp only [decapsUninitSizes, Nat.reduceAdd] at h
    exact h.symm
  have hm64b0 : (ptsToUninit (sp + 0x64b0#64) 8 ∗ ptsToUninit (sp + 0x64b8#64) 8) =
      ptsToUninit (sp + 0x64b0#64) 0x0010 := by
    have h := decaps_uninit_eq_sizes sp 0x64b0 0x0010 [8, 8] rfl
    dsimp only [decapsUninitSizes, Nat.reduceAdd] at h
    exact h.symm
  have hsave : DecapsSaveArea sp rb0 = decapsSaveArea sp rb0 := decapsSaveArea_eq sp rb0
  have hct_len : (ct1Bs ++ ct2Bs).length = 1088 := by
    rw [List.length_append, hct1_len, hct2_len]
  have hkGood_len : (kr.take 32).length = 32 := by
    rw [List.length_take, hkr_len]; decide
  have hkRej_len : (shake256List 32 ((dkBs.drop 2368).take 32 ++ (ct1Bs ++ ct2Bs))).length = 32 :=
    shake256List_length 32 _
  have hr6_29 : rb6.x29 = sp + 0x6500#64 := r6_29.trans (r5_29.trans r4_29)
  have hpipe := mlkem768Decaps_pipeline_eq dkVec ct1Vec ct2Vec
  dsimp only at hpipe
  refine Reaches.conseq ?_ (fun _ => ?_)
    (step_select_and_epilogue hpl (rb0 := rb0) (rb := rb6) (sp := sp) (sretPtr := sretPtr)
      (stackNeed := stackNeed)
      (Q := ptsTo dkPtr dqDk dkBs ∗ ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs)
      hstack hsp_sub hsp0_ge hsp0_al hsp_al hct_len hctPrime_len hkGood_len hkRej_len r6_sp hr6_29)
  · rw [hsave]
    sep_rw [hm000]; sep_rw [hm090]; sep_rw [hm1230]; sep_rw [hm5c40]; sep_rw [hm64b0]
    sep_cancel
  · refine sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' => ?_)
    rw [hpipe]
    sep_perm

end CoreIrred

/-! ## 3. Public Top-Level Contracts (`decapsulate_neon_ok`, Terminating & Unconditional `mlkemDecapsSym`) -/

/-- Full `AbiCallOk` on `decapsulateNeonAtom`, discharging `KeccakNeonContracts pl` internally via
    `KeccakNeon.keccak_neon_holds hpl.toKeccakNeonPlacement`. -/
theorem decapsulate_neon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (stackNeed : Nat)
    (dkPtr ct1Ptr ct2Ptr sretPtr : BitVec 64) (dqDk dqCt1 dqCt2 : Dfrac)
    (dkVec : List.Vector (BitVec 8) 2400)
    (ct1Vec : List.Vector (BitVec 8) 960)
    (ct2Vec : List.Vector (BitVec 8) 128)
    (hstack : 27088 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.atomAddr decapsulateNeonAtom.id)
      (Decaps768LoadedCtx pl)
      (mlKemDecapsNeonSpec stackNeed dkPtr ct1Ptr ct2Ptr sretPtr dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec) :=
  decapsulate_neon_core_ok hpl (keccak_neon_holds hpl.toKeccakNeonPlacement)
    stackNeed dkPtr ct1Ptr ct2Ptr sretPtr dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec hstack

/-- Terminating `AbiCallOk` on `decapsulateWrapperAtom` under `hterm : Mlkem768DecapsTerminates dkVec`. -/
theorem mlkem768_decapsulate_term_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (stackNeed : Nat)
    (dkPtr ct1Ptr ct2Ptr sretPtr : BitVec 64) (dqDk dqCt1 dqCt2 : Dfrac)
    (dkVec : List.Vector (BitVec 8) 2400)
    (ct1Vec : List.Vector (BitVec 8) 960)
    (ct2Vec : List.Vector (BitVec 8) 128)
    (hterm : Mlkem768DecapsTerminates dkVec)
    (hstack : 27088 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.atomAddr decapsulateWrapperAtom.id)
      (Decaps768LoadedCtx pl)
      (mlKemDecapsCallSpec mlkem768Incremental stackNeed dkPtr ct1Ptr ct2Ptr sretPtr
        dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec) :=
  decapsulate_wrapper_ok hpl stackNeed dkPtr ct1Ptr ct2Ptr sretPtr dqDk dqCt1 dqCt2
    dkVec ct1Vec ct2Vec hterm
    (decapsulate_neon_ok hpl stackNeed dkPtr ct1Ptr ct2Ptr sretPtr dqDk dqCt1 dqCt2
      dkVec ct1Vec ct2Vec hstack)

/-- **(a) Terminating Symbol Contract**: `AbiCallOk` at `pl.symAddr mlkemDecapsSym` for arbitrary
    context `ctx ⊢ Decaps768LoadedCtx pl` when `Mlkem768DecapsTerminates dkVec` holds. -/
theorem mlkem768_decapsulate_term_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp}
    (hpl : Decaps768Placement pl) (hctx : ctx ⊢ Decaps768LoadedCtx pl)
    (stackNeed : Nat) (dkPtr ct1Ptr ct2Ptr sretPtr : BitVec 64) (dqDk dqCt1 dqCt2 : Dfrac)
    (dkVec : List.Vector (BitVec 8) 2400)
    (ct1Vec : List.Vector (BitVec 8) 960)
    (ct2Vec : List.Vector (BitVec 8) 128)
    (hterm : Mlkem768DecapsTerminates dkVec)
    (hstack : 27088 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr mlkemDecapsSym) ctx
      (mlKemDecapsCallSpec mlkem768Incremental stackNeed dkPtr ct1Ptr ct2Ptr sretPtr
        dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec) := by
  have hsym : pl.symAddr mlkemDecapsSym = pl.atomAddr decapsulateWrapperAtom.id := hpl.sym_decaps
  rw [hsym]
  exact AbiCallOk.mono_ctx hctx
    (mlkem768_decapsulate_term_atom_ok hpl stackNeed dkPtr ct1Ptr ct2Ptr sretPtr
      dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec hterm hstack)

/-- 0-step `SampleNttStuckPost` divergence discharge at `pl.symAddr mlkemDecapsSym` when
    `¬ Mlkem768DecapsTerminates dkVec`. -/
theorem mlkem768_decapsulate_reaches_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {dqDk : Dfrac} {dkVec : List.Vector (BitVec 8) 2400}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hdiv : ¬ Mlkem768DecapsTerminates dkVec) :
    Reaches onExit (pl.symAddr mlkemDecapsSym)
      (SampleNttExcuseCtx onExit pl ∗ regsOwn rb ∗ ptsTo rb.x0 dqDk dkVec.toList ∗ R) post := by
  refine reaches_of_sampleNttStuck (pl := pl) (R := emp) ?_
  rw [sepConj_emp]
  refine sepConj_mono_right _ ?_
  unfold SampleNttStuckPost
  refine Entails.trans ?_ (sepExists_intro _ rb)
  refine Entails.trans ?_ (sepExists_intro _ dqDk)
  refine Entails.trans ?_ (sepExists_intro _ dkVec.toList)
  refine Entails.trans ?_ (sepExists_intro _ R)
  have h5 : ∃ h : dkVec.toList.length = 2400, ¬ Mlkem768DecapsTerminates ⟨dkVec.toList, h⟩ :=
    ⟨dkVec.2, by cases dkVec; exact hdiv⟩
  exact pure_sepConj_intro_left (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h5⟩)))) Entails.rfl

/-- **(b) Unconditional `SampleNttExcuseCtx`-Backed Symbol Contract**:
    `AbiCallOk` at `pl.symAddr mlkemDecapsSym` (`rfl`-matching
    `Spqr.ChunkedRecvDeps.mlKemDecapsCallSpec mlkem768Incremental` at any `27088 ≤ stackNeed`),
    discharging `Mlkem768DecapsTerminates dkVec` via `mlkem768_decapsulate_term_sym_ok` and
    `¬ Mlkem768DecapsTerminates dkVec` in 0 steps via `mlkem768_decapsulate_reaches_stuck`. -/
theorem mlkem768_decapsulate_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp}
    (hpl : Decaps768Placement pl)
    (hctx : ctx ⊢ Decaps768LoadedCtx pl)
    (hexc : ctx ⊢ SampleNttExcuseCtx onExit pl)
    (stackNeed : Nat) (dkPtr ct1Ptr ct2Ptr sretPtr : BitVec 64) (dqDk dqCt1 dqCt2 : Dfrac)
    (dkVec : List.Vector (BitVec 8) 2400)
    (ct1Vec : List.Vector (BitVec 8) 960)
    (ct2Vec : List.Vector (BitVec 8) 128)
    (hstack : 27088 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr mlkemDecapsSym) ctx
      (mlKemDecapsCallSpec mlkem768Incremental stackNeed dkPtr ct1Ptr ct2Ptr sretPtr
        dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec) := by
  by_cases hterm : Mlkem768DecapsTerminates dkVec
  · exact mlkem768_decapsulate_term_sym_ok hpl hctx stackNeed dkPtr ct1Ptr ct2Ptr sretPtr
      dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec hterm hstack
  · apply AbiCallOk.of_exact_stack
    intro rb _
    dsimp only [mlKemDecapsCallSpec]
    refine Reaches.mono_pre
      (P' := ⌜rb.x0 = dkPtr ∧ rb.x1 = ct1Ptr ∧ rb.x2 = ct2Ptr ∧ rb.x8 = sretPtr ∧
          dkPtr.toNat + 2400 ≤ 2 ^ 64 ∧ ct1Ptr.toNat + 960 ≤ 2 ^ 64 ∧
          ct2Ptr.toNat + 128 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
          (ptsTo dkPtr dqDk dkVec.toList ∗ ptsTo ct1Ptr dqCt1 ct1Vec.toList ∗
            ptsTo ct2Ptr dqCt2 ct2Vec.toList ∗ ptsToUninit sretPtr 32)))
      (by sep_perm) ?_
    refine Reaches.pure_left fun ⟨hx0, _, _, _, _, _, _, _⟩ => ?_
    refine Reaches.mono_pre ?_
      (mlkem768_decapsulate_reaches_stuck (rb := rb) (dqDk := dqDk) (dkVec := dkVec)
        (R := StackBelow rb.sp stackNeed ∗ ptsTo ct1Ptr dqCt1 ct1Vec.toList ∗
              ptsTo ct2Ptr dqCt2 ct2Vec.toList ∗ ptsToUninit sretPtr 32)
        hterm)
    rw [← hx0]
    exact Entails.trans (sepConj_mono_left _ hexc) (by sep_perm)

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Top
