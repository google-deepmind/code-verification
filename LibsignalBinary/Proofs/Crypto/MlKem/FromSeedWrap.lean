/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.Spec
import LibsignalBinary.Proofs.Crypto.MlKem.StackProbe
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSerBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeCall
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs

/-!
# Prologue, Epilogue, Track A–D Composition, & `from_seed` Wrapper (`FromSeedWrap`)

Composes `TrackAContract`, `TrackBContract`, `TrackCContract`, and `TrackDContract` with:
1. `generateKeypairAtom` prologue (`+0x0000 .. +0x0044`, including `probe_generate_keypair_compressed`)
   and epilogue (`+0x782c .. +0x7860`), establishing `generateKeypairCompressedSpec`, and
2. `fromSeedAtom` (`24` instructions, `+0x0000 .. +0x0060`), establishing `mlkemFromSeedSpec`
(`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedWrap

open Arm64 (leBytes64 word32OfBytesLE USER_VA_LIMIT)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp MachineRegs StackBelow CalleeSavedAt CalleeSavedPreserved AbiCallOk Entails Reaches
  regsOwn ptsTo ptsTo_append ptsToUninit ptsToUninit_add
  stackBelow_alloc stackBelow_free_uninit CalleeSavedAt_to_ptsToUninit
  Reaches_ptsToUninit_va_bound sepConj_mono_right
)
open AtomSep.ObjLink (CodeAtom LinkPlacement RelocSite CodeAtomLoaded relocSiteAt step_atom_call26_frameX30)
open VerifiedLibraries.MuslRust (
  memsetUninitSpec memsetUninitSpec_frameX30 memcpyUninitSpec memcpyUninitSpec_frameX30
)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.Spec (mlkemFromSeedSym)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.StackProbe (probe_generate_keypair_compressed)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  fromSeedAtom generateKeypairAtom FromSeedPlacement FromSeedLoadedCtx
  mlkemFromSeedSpec generateKeypairCompressedSpec generateKeypairCompressedSpec_frameX30
  ctx_fromSeed ctx_genKp
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (kpSaveArea stackBelow_sp_bound)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSerBase (sp_sub_mod16)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs (
  kpHeaderSep aMat9Sep polyVec3Sep polyVec3Sep_to_uninit
  TrackAContract TrackBContract TrackCContract TrackDContract
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeCall (
  bv64_add_eq kpCtx_memset_uninit_ok kpCtx_memcpy_uninit_ok
  reaches_bupd_at reaches_forget_at reaches_with_kp_code reaches_drop_kp_code
  reaches_enter_kp_subAtom reaches_exit_kp_subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (KeccakNeonContracts)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (sha3_512List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Mlkem768FromSeedTerminates mlkem768Incremental
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (sha3_512List_length)

/-! ## 1. `generateKeypairAtom` Prologue (`+0x0000 .. +0x0044`) & Epilogue (`+0x782c .. +0x7860`) -/

@[expose] def kpPrologueBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x0000 0x2c
@[expose] def kpPrologueSubAtom : CodeAtom := subAtom 4600 kpPrologueBytes

@[expose] def kpSub510Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x0040 0x04
@[expose] def kpSub510SubAtom : CodeAtom := subAtom 4601 kpSub510Bytes

@[expose] def kpEpilogueBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x782c 0x34
@[expose] def kpEpilogueSubAtom : CodeAtom := subAtom 4602 kpEpilogueBytes

private theorem sp_frame_eq (sp0 : BitVec 64) :
    ((sp0 - 0xa0#64) - 28672#64) - 0x510#64 = sp0 - 0x75b0#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

private theorem sp_save_off_eq (sp0 : BitVec 64) :
    (sp0 - 0x75b0#64) + 0x7510#64 = sp0 - 0xa0#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

private theorem sp_fp_eq (sp0 : BitVec 64) :
    (sp0 - 0xa0#64) + 0x40#64 = (sp0 - 0x75b0#64) + 0x7550#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

private theorem sp_probe_off_eq (sp0 : BitVec 64) :
    (sp0 - 0x75b0#64) + 0x510#64 = (sp0 - 0xa0#64) - 28672#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

private theorem sp_restore_eq (sp0 : BitVec 64) :
    ((sp0 - 0x75b0#64) + 0x7000#64 + 0x510#64) + 0xa0#64 = sp0 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  change (sp0 + (-0x75b0#64 + 0x75b0#64)) = sp0
  simp

private theorem sp_toNat_frame_bnd {sp0 : BitVec 64} (hle : 31264 ≤ sp0.toNat) :
    (sp0 - 0x75b0#64).toNat + 0x75b0 ≤ 2 ^ 64 := by
  have hlt : sp0.toNat < 2 ^ 64 := sp0.isLt
  have hle' : 0x75b0 ≤ sp0.toNat := by omega
  have hbv : sp0 - 0x75b0#64 = sp0 - BitVec.ofNat 64 0x75b0 := rfl
  rw [hbv, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 0x75b0 < 2 ^ 64)]
  omega

private theorem kpSaveArea_split10 (spSave : BitVec 64) :
    ptsToUninit spSave 160 =
      (ptsToUninit spSave 16 ∗ ptsToUninit (spSave + 0x10#64) 16 ∗
       ptsToUninit (spSave + 0x20#64) 16 ∗ ptsToUninit (spSave + 0x30#64) 16 ∗
       ptsToUninit (spSave + 0x40#64) 16 ∗ ptsToUninit (spSave + 0x50#64) 16 ∗
       ptsToUninit (spSave + 0x60#64) 16 ∗ ptsToUninit (spSave + 0x70#64) 16 ∗
       ptsToUninit (spSave + 0x80#64) 16 ∗ ptsToUninit (spSave + 0x90#64) 16) := by
  rw [show (160 : Nat) =
    16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + 16)))))))) from rfl]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem kpSaveArea_merge (sp : BitVec 64) (rb0 : MachineRegs) :
    kpSaveArea sp rb0 =
      (ptsTo (sp + 0x7510#64) .full (leBytes64 (rb0.simd.v15.truncate 64) ++ leBytes64 (rb0.simd.v14.truncate 64)) ∗
       ptsTo (sp + 0x7520#64) .full (leBytes64 (rb0.simd.v13.truncate 64) ++ leBytes64 (rb0.simd.v12.truncate 64)) ∗
       ptsTo (sp + 0x7530#64) .full (leBytes64 (rb0.simd.v11.truncate 64) ++ leBytes64 (rb0.simd.v10.truncate 64)) ∗
       ptsTo (sp + 0x7540#64) .full (leBytes64 (rb0.simd.v9.truncate 64) ++ leBytes64 (rb0.simd.v8.truncate 64)) ∗
       ptsTo (sp + 0x7550#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       ptsTo (sp + 0x7560#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
       ptsTo (sp + 0x7570#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
       ptsTo (sp + 0x7580#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
       ptsTo (sp + 0x7590#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
       ptsTo (sp + 0x75a0#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) := by
  dsimp only [kpSaveArea, CalleeSavedAt, AtomSep.CalleeSavedBytes, List.append_nil]
  have hgrp : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 : List (BitVec 8)),
      a0 ++ (a1 ++ (a2 ++ (a3 ++ (a4 ++ (a5 ++ (a6 ++ (a7 ++ (a8 ++ (a9 ++
      (a10 ++ (a11 ++ (a12 ++ (a13 ++ (a14 ++ (a15 ++ (a16 ++ (a17 ++ (a18 ++ a19)))))))))))))))))) =
      (a0 ++ a1) ++ ((a2 ++ a3) ++ ((a4 ++ a5) ++ ((a6 ++ a7) ++ ((a8 ++ a9) ++
      ((a10 ++ a11) ++ ((a12 ++ a13) ++ ((a14 ++ a15) ++ ((a16 ++ a17) ++ (a18 ++ a19))))))))) := by
    intros; simp only [List.append_assoc]
  rw [hgrp]
  repeat rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length])]
  simp only [List.length_append, AtomSep.Pure.leBytes64_length, BitVec.add_assoc]; rfl

private theorem truncate64_zext128 (x : BitVec 64) :
    (x.zeroExtend 128).truncate 64 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, hk]

attribute [local irreducible] mlkem768Incremental

theorem generate_keypair_compressed_of_tracks
    (hA : TrackAContract) (hB : TrackBContract) (hC : TrackCContract) (hD : TrackDContract)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) (hk : KeccakNeonContracts pl)
    (dqSeed : Dfrac) (seedPtr outPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) (hterm : Mlkem768FromSeedTerminates seed) :
    AbiCallOk onExit (pl.atomAddr generateKeypairAtom.id)
      (FromSeedLoadedCtx pl) (generateKeypairCompressedSpec dqSeed seedPtr outPtr seed) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [generateKeypairCompressedSpec]
  -- Extract `rb0.x0 = seedPtr ∧ rb0.x1 = outPtr` and `31264 ≤ rb0.sp.toNat`:
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = seedPtr ∧ rb0.x1 = outPtr⌝ ∗
      (FromSeedLoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp 31264 ∗
       ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit outPtr 2400))
    (by sep_frame) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  refine Reaches.mono_pre
    (P' := ⌜31264 ≤ rb0.sp.toNat⌝ ∗
      (FromSeedLoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp 31264 ∗
       ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit outPtr 2400))
    (by
      refine Entails.trans (by sep_cancel; exact Entails.refl _ : _ ⊢ StackBelow rb0.sp 31264 ∗ _) ?_
      refine Entails.trans (AtomSep.sepConj_mono_left _ (stackBelow_sp_bound rb0.sp 31264)) ?_
      sep_frame)
    (Reaches.pure_left fun hsp0_cap => ?_)
  let spSave := rb0.sp - 0xa0#64
  let spProbe := spSave - 28672#64
  let sp := rb0.sp - 0x75b0#64
  have hspSave16 : spSave.toNat % 16 = 0 :=
    sp_sub_mod16 hsp0 (by decide) (by omega)
  have hspProbe16 : spProbe.toNat % 16 = 0 :=
    sp_sub_mod16 hspSave16 (by decide) (by
      have hbv : spSave = rb0.sp - BitVec.ofNat 64 160 := rfl
      rw [hbv, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 160 < 2 ^ 64)]; omega)
  have hsp16 : sp.toNat % 16 = 0 :=
    sp_sub_mod16 hsp0 (by decide) (by omega)
  have hsp_bnd : sp.toNat + 0x75b0 ≤ 2 ^ 64 := sp_toNat_frame_bnd hsp0_cap
  -- 1. Allocate `160` B (`0xa0`) save area and step `+0x0000 .. +0x002c`:
  refine Reaches.mono_pre
    (P' := ⌜160 ≤ rb0.sp.toNat⌝ ∗
      (FromSeedLoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow spSave 31104 ∗
       ptsToUninit spSave 160 ∗
       ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit outPtr 2400))
    (by
      refine Entails.trans (by sep_cancel; exact Entails.refl _ : _ ⊢ StackBelow rb0.sp 31264 ∗ _) ?_
      refine Entails.trans
        (AtomSep.sepConj_mono_left _ (stackBelow_alloc (sp := rb0.sp) (by decide : 160 ≤ 31264))) ?_
      dsimp only [spSave]; sep_frame)
    (Reaches.pure_left fun _ => ?_)
  rw [show pl.atomAddr generateKeypairAtom.id = pl.atomAddr generateKeypairAtom.id + 0#64 by simp]
  refine reaches_with_kp_code ?_
  dsimp only [spSave]
  rw [kpSaveArea_split10 (rb0.sp - 0xa0#64)]
  refine reaches_enter_kp_subAtom (start := 0x0000) (len := 0x2c) kpPrologueSubAtom rfl (by decide +kernel) fun plP hlinkP => ?_
  ntt768_chunk_steps to 0x2c
  have hsave_eq : kpSaveArea sp rb0 =
      (ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 (rb0.simd.v15.truncate 64) ++ leBytes64 (rb0.simd.v14.truncate 64)) ∗
       ptsTo ((rb0.sp - 0xa0#64) + 0x10#64) .full (leBytes64 (rb0.simd.v13.truncate 64) ++ leBytes64 (rb0.simd.v12.truncate 64)) ∗
       ptsTo ((rb0.sp - 0xa0#64) + 0x20#64) .full (leBytes64 (rb0.simd.v11.truncate 64) ++ leBytes64 (rb0.simd.v10.truncate 64)) ∗
       ptsTo ((rb0.sp - 0xa0#64) + 0x30#64) .full (leBytes64 (rb0.simd.v9.truncate 64) ++ leBytes64 (rb0.simd.v8.truncate 64)) ∗
       ptsTo ((rb0.sp - 0xa0#64) + 0x40#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       ptsTo ((rb0.sp - 0xa0#64) + 0x50#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
       ptsTo ((rb0.sp - 0xa0#64) + 0x60#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
       ptsTo ((rb0.sp - 0xa0#64) + 0x70#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
       ptsTo ((rb0.sp - 0xa0#64) + 0x80#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
       ptsTo ((rb0.sp - 0xa0#64) + 0x90#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) := by
    rw [kpSaveArea_merge sp rb0]
    dsimp only [sp]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  refine reaches_exit_kp_subAtom kpPrologueSubAtom rfl hlinkP (endOff := 0x002c)
    (P' := FromSeedLoadedCtx pl ∗ StackBelow spSave 31104 ∗
      kpSaveArea sp rb0 ∗ ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit outPtr 2400) rfl ?_ ?_
  swap
  · dsimp only [spSave]; rw [hsave_eq]; sep_frame
  have hdrop_kp : ∀ (C A B Rest : SepProp), (C ∗ A ∗ B ∗ Rest) ⊢ (B ∗ A ∗ Rest) := by
    intros; sep_frame
  refine Reaches.mono_pre (hdrop_kp _ _ _ _) ?_
  -- 2. Step 7-page probe loop (`+0x002c .. +0x0040`, `28672` B):
  refine probe_generate_keypair_compressed (ctx_genKp pl) hspSave16 (by decide : 28672 ≤ 31104) ?_
  change Reaches onExit _
    (FromSeedLoadedCtx pl ∗ regsOwn _ ∗ StackBelow spProbe 2432 ∗
     ptsToUninit spProbe 28672 ∗
     (kpSaveArea sp rb0 ∗ ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit outPtr 2400)) _
  -- 3. Allocate `1296` B (`0x510`) and step `+0x0040 .. +0x0044`:
  refine Reaches.mono_pre
    (P' := ⌜1296 ≤ spProbe.toNat⌝ ∗
      (FromSeedLoadedCtx pl ∗ regsOwn _ ∗ StackBelow sp 1136 ∗
       ptsToUninit sp 0x7510 ∗
       ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit outPtr 2400 ∗ kpSaveArea sp rb0))
    (by
      refine Entails.trans (by sep_cancel; exact Entails.refl _ : _ ⊢ StackBelow spProbe 2432 ∗ _) ?_
      refine Entails.trans
        (AtomSep.sepConj_mono_left _ (stackBelow_alloc (sp := spProbe) (by decide : 1296 ≤ 2432))) ?_
      have hm7510 : (ptsToUninit sp 1296 ∗ ptsToUninit spProbe 28672) = ptsToUninit sp 0x7510 := by
        rw [show (0x7510 : Nat) = 1296 + 28672 from rfl, ptsToUninit_add (by decide)]
        dsimp only [sp, spProbe, spSave]
        rw [show BitVec.ofNat 64 1296 = 0x510#64 from rfl, sp_probe_off_eq rb0.sp]
      have hsp_eq : spProbe - BitVec.ofNat 64 1296 = sp := sp_frame_eq rb0.sp
      rw [hsp_eq, ← hm7510]; sep_frame)
    (Reaches.pure_left fun _ => ?_)
  refine reaches_with_kp_code ?_
  refine reaches_enter_kp_subAtom (start := 0x0040) (len := 0x04) kpSub510SubAtom rfl (by decide +kernel) fun plS hlinkS => ?_
  ntt768_step
  refine reaches_exit_kp_subAtom kpSub510SubAtom rfl hlinkS (endOff := 0x0044)
    (P' := FromSeedLoadedCtx pl ∗ StackBelow sp 1136 ∗
      ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit sp 0x7510 ∗
      (ptsToUninit outPtr 2400 ∗ kpSaveArea sp rb0)) rfl ?_ (by sep_frame)
  refine Reaches.mono_pre (hdrop_kp _ _ _ _) ?_
  -- 4. Track A (`+0x0044 .. +0x349c`):
  simp only [bv64_add_eq]
  refine FromSeedSubBase.bind_regs fun rbInit hrbInit => ?_
  refine Reaches.mono_pre (by sep_perm)
    (hA hpl hk (dqSeed := dqSeed) (seedPtr := seedPtr) (outPtr := outPtr) (remCap := 1136)
      (rb := rbInit) (R := ptsToUninit outPtr 2400 ∗ kpSaveArea sp rb0)
      hterm hsp16 hsp_bnd (by decide)
      (by rw [hrbInit]; exact sp_frame_eq rb0.sp)
      (by rw [hrbInit]; exact sp_fp_eq rb0.sp)
      (by rw [hrbInit]; exact hx0)
      (by rw [hrbInit]; exact hx1)
      fun rb1 aMat16 hrb1_sp hrb1_fp hrb1_x26 haMat => ?_)
  -- 5. Track B (`+0x349c .. +0x65d0`):
  let g := sha3_512List (seed.toList.take 32 ++ [3#8])
  let rho := g.take 32
  let sigma := (g.drop 32).take 32
  have hsig_len : sigma.length = 32 := by simp [sigma, g, sha3_512List_length]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (hB hpl hk (sp := sp) (remCap := 1136) (sigma := sigma)
      hsig_len hsp16 hsp_bnd (by decide) hrb1_sp hrb1_fp hrb1_x26
      fun rb2 sHat16 eHat16 hrb2_sp hrb2_fp hsHat heHat => ?_)
  -- 6. Track C (`+0x65d0 .. +0x6a6c`):
  have h2710_split : ptsToUninit (sp + 0x2710#64) 0x1d00 =
      (ptsToUninit (sp + 0x2710#64) 0x0020 ∗
       ptsToUninit (sp + 0x2730#64) 0x0200 ∗
       ptsToUninit (sp + 0x2930#64) 0x1ae0) := by
    rw [show (0x1d00 : Nat) = 0x0020 + (0x0200 + 0x1ae0) from rfl,
        ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  rw [h2710_split]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (hC hpl hsp16 hsp_bnd hrb2_sp hrb2_fp haMat hsHat heHat
      fun rb3 tHat16 hrb3_sp hrb3_fp htHat => ?_)
  -- 7. Track D (`+0x6a6c .. +0x782c`):
  refine reaches_bupd_at (polyVec3Sep_to_uninit (sp + 0x4410#64) eHat16) ?_
  have h2710_merge :
      (ptsToUninit (sp + 0x2710#64) 0x0020 ∗
       ptsToUninit (sp + 0x2730#64) 0x0200 ∗
       ptsToUninit (sp + 0x2930#64) 0x1ae0 ∗
       ptsToUninit (sp + 0x4410#64) 0x0600 ∗
       ptsToUninit (sp + 0x4a10#64) 0x2b00) =
      ptsToUninit (sp + 0x2710#64) 0x4e00 := by
    rw [show (0x4e00 : Nat) = 0x0020 + (0x0200 + (0x1ae0 + (0x0600 + 0x2b00))) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre
    (P' := FromSeedLoadedCtx pl ∗ regsOwn rb3 ∗ StackBelow sp 1136 ∗
      ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit outPtr 2400 ∗
      kpHeaderSep sp seedPtr outPtr rho ∗
      ptsToUninit (sp + 0x0040#64) 0x0890 ∗
      polyVec3Sep (sp + 0x08d0#64) .full tHat16 ∗
      aMat9Sep sp .full aMat16 ∗
      ptsToUninit (sp + 0x20d0#64) 0x0040 ∗
      polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
      ptsToUninit (sp + 0x2710#64) 0x4e00 ∗ kpSaveArea sp rb0)
    (by rw [← h2710_merge]; sep_frame)
    (hD hpl hk (aMat16 := aMat16) hsp16 hsp_bnd (by decide) hrb3_sp hrb3_fp hsHat htHat
      fun rb4 hrb4_sp => ?_)
  -- 8. Epilogue (`+0x782c .. +0x7860`):
  refine reaches_with_kp_code ?_
  rw [kpSaveArea_merge sp rb0]
  refine reaches_enter_kp_subAtom (start := 0x782c) (len := 0x34) kpEpilogueSubAtom rfl (by decide +kernel) fun plE hlinkE => ?_
  cases rb4; rename_i simd4; cases simd4
  dsimp only at hrb4_sp ⊢; cases hrb4_sp.symm
  have hl16 (a b : BitVec 64) : (leBytes64 a ++ leBytes64 b).length = 16 := by simp
  ntt768_chunk_steps (chunk := 16, latch := false) to 0x30
  -- Re-fold save area, forget to `ptsToUninit`, reunite `StackBelow rb0.sp 31264`, and `sym_ret`!
  have hsave_fold := (kpSaveArea_merge sp rb0).symm
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded kpEpilogueSubAtom plE ∗ regsOwn _ ∗
      kpSaveArea sp rb0 ∗ ptsToUninit sp 0x7510 ∗ StackBelow sp 1136 ∗
      ptsTo seedPtr dqSeed seed.toList ∗
      ptsTo outPtr .full (mlkem768Incremental.keyPair seed).toList ∗
      (CodeAtomLoaded generateKeypairAtom pl ∗ FromSeedLoadedCtx pl))
    (by rw [← hsave_fold]; sep_frame) ?_
  refine reaches_bupd_at
    (CalleeSavedAt_to_ptsToUninit (sp + 0x7510#64)
      [rb0.simd.v15.truncate 64, rb0.simd.v14.truncate 64,
       rb0.simd.v13.truncate 64, rb0.simd.v12.truncate 64,
       rb0.simd.v11.truncate 64, rb0.simd.v10.truncate 64,
       rb0.simd.v9.truncate 64, rb0.simd.v8.truncate 64,
       rb0.x29, rb0.x30, rb0.x28, rb0.x27,
       rb0.x26, rb0.x25, rb0.x24, rb0.x23,
       rb0.x22, rb0.x21, rb0.x20, rb0.x19]) ?_ (by unfold kpSaveArea; sep_cancel; exact Entails.refl _)
  have hfree_all : (StackBelow sp 1136 ∗ ptsToUninit sp 0x7510 ∗ ptsToUninit (sp + 0x7510#64) 160) =
      StackBelow rb0.sp 31264 := by
    have hm : (ptsToUninit sp 0x7510 ∗ ptsToUninit (sp + 0x7510#64) 160) =
        ptsToUninit sp 30128 := by
      rw [show (30128 : Nat) = 0x7510 + 160 from rfl, ptsToUninit_add (by decide)]
    rw [hm]
    dsimp only [sp]
    change (StackBelow (rb0.sp - BitVec.ofNat 64 30128) 1136 ∗
      ptsToUninit (rb0.sp - BitVec.ofNat 64 30128) 30128) = _
    rw [stackBelow_free_uninit (by omega : 30128 ≤ rb0.sp.toNat)]
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded kpEpilogueSubAtom plE ∗ regsOwn _ ∗
      StackBelow rb0.sp 31264 ∗
      ptsTo seedPtr dqSeed seed.toList ∗
      ptsTo outPtr .full (mlkem768Incremental.keyPair seed).toList ∗
      (CodeAtomLoaded generateKeypairAtom pl ∗ FromSeedLoadedCtx pl))
    (by rw [← hfree_all]; sep_frame) ?_
  ntt768_step
  refine FromSeedSubBase.bind_regs fun rbRetKp hrbRetKp => ?_
  have hcsKp : CalleeSavedPreserved rb0 rbRetKp := by
    subst hrbRetKp
    exact {
      x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
      x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
      x27_eq := rfl, x28_eq := rfl, x29_eq := rfl,
      sp_eq := by
        dsimp only [sp]
        simp [BitVec.sub_eq_add_neg, BitVec.add_assoc],
      d8_eq := truncate64_zext128 _, d9_eq := truncate64_zext128 _,
      d10_eq := truncate64_zext128 _, d11_eq := truncate64_zext128 _,
      d12_eq := truncate64_zext128 _, d13_eq := truncate64_zext128 _,
      d14_eq := truncate64_zext128 _, d15_eq := truncate64_zext128 _
    }
  refine AtomSep.Reaches.ret (by subst hrbRetKp; rfl) hcsKp ?_
  sep_frame

/-! ## 2. Wrapper `fromSeedAtom` (`24` Instructions, `+0x0000 .. +0x0060`) -/

private theorem wrap_sp_buf_eq (sp0 : BitVec 64) :
    (sp0 - 0x30#64) - 0x960#64 = sp0 - 0x990#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

private theorem wrap_sp_save_eq (sp0 : BitVec 64) :
    (sp0 - 0x990#64) + 0x960#64 = sp0 - 0x30#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

private theorem wrap_sp_restore_eq (sp0 : BitVec 64) :
    ((sp0 - 0x990#64) + 0x960#64) + 0x30#64 = sp0 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  change (sp0 + (-0x990#64 + 0x990#64)) = sp0
  simp

private theorem wrap_buf_bound {sp0 : BitVec 64} (hle : 33712 ≤ sp0.toNat) :
    (sp0 - 0x990#64).toNat + 2400 ≤ 2 ^ 64 := by
  have hlt : sp0.toNat < 2 ^ 64 := sp0.isLt
  have hbv : sp0 - 0x990#64 = sp0 - BitVec.ofNat 64 2448 := rfl
  rw [hbv, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 2448 < 2 ^ 64)]
  omega

theorem mlkem_from_seed_atom_of_tracks
    (hA : TrackAContract) (hB : TrackBContract) (hC : TrackCContract) (hD : TrackDContract)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) (hk : KeccakNeonContracts pl)
    (dqSeed : Dfrac) (sretPtr seedPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) (hterm : Mlkem768FromSeedTerminates seed) :
    AbiCallOk onExit (pl.atomAddr fromSeedAtom.id)
      (FromSeedLoadedCtx pl) (mlkemFromSeedSpec dqSeed sretPtr seedPtr seed) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [mlkemFromSeedSpec]
  -- Extract `rb0.x8 = sretPtr ∧ rb0.x0 = seedPtr`, `33712 ≤ rb0.sp.toNat`, and `sretPtr` bound:
  refine Reaches.mono_pre
    (P' := ⌜rb0.x8 = sretPtr ∧ rb0.x0 = seedPtr⌝ ∗
      (FromSeedLoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp 33712 ∗
       ptsToUninit sretPtr 2400 ∗ ptsTo seedPtr dqSeed seed.toList))
    (by sep_frame) (Reaches.pure_left fun ⟨hx8, hx0⟩ => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (Reaches_ptsToUninit_va_bound (ptr := sretPtr) (len := 2400) (by decide) fun hsret_va => ?_)
  have hsret_bnd : sretPtr.toNat + 2400 ≤ 2 ^ 64 := by
    have hva_lim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega
  refine Reaches.mono_pre
    (P' := ⌜33712 ≤ rb0.sp.toNat⌝ ∗
      (FromSeedLoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp 33712 ∗
       ptsToUninit sretPtr 2400 ∗ ptsTo seedPtr dqSeed seed.toList))
    (by
      refine Entails.trans (by sep_cancel; exact Entails.refl _ : _ ⊢ StackBelow rb0.sp 33712 ∗ _) ?_
      refine Entails.trans (AtomSep.sepConj_mono_left _ (stackBelow_sp_bound rb0.sp 33712)) ?_
      sep_frame)
    (Reaches.pure_left fun hsp0_cap => ?_)
  let spBuf := rb0.sp - 0x990#64
  let spSave := rb0.sp - 0x30#64
  have hspBuf16 : spBuf.toNat % 16 = 0 := sp_sub_mod16 hsp0 (by decide) (by omega)
  have hspBuf_bnd : spBuf.toNat + 2400 ≤ 2 ^ 64 := wrap_buf_bound hsp0_cap
  -- Allocate `2448 = 2400 + 48` B:
  refine Reaches.mono_pre
    (P' := ⌜2448 ≤ rb0.sp.toNat⌝ ∗
      (FromSeedLoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow spBuf 31264 ∗
       ptsToUninit spBuf 8 ∗ ptsToUninit (spBuf + 8#64) 2392 ∗
       ptsToUninit spSave 16 ∗
       ptsToUninit (spSave + 0x10#64) 8 ∗ ptsToUninit (spSave + 0x18#64) 8 ∗
       ptsToUninit (spSave + 0x20#64) 16 ∗
       ptsToUninit sretPtr 2400 ∗ ptsTo seedPtr dqSeed seed.toList))
    (by
      refine Entails.trans (by sep_cancel; exact Entails.refl _ : _ ⊢ StackBelow rb0.sp 33712 ∗ _) ?_
      refine Entails.trans
        (AtomSep.sepConj_mono_left _ (stackBelow_alloc (sp := rb0.sp) (by decide : 2448 ≤ 33712))) ?_
      have hsplit : ptsToUninit spBuf 2448 =
          (ptsToUninit spBuf 8 ∗ ptsToUninit (spBuf + 8#64) 2392 ∗
           ptsToUninit spSave 16 ∗
           ptsToUninit (spSave + 0x10#64) 8 ∗ ptsToUninit (spSave + 0x18#64) 8 ∗
           ptsToUninit (spSave + 0x20#64) 16) := by
        rw [show (2448 : Nat) = 2400 + 48 from rfl, ptsToUninit_add (by decide)]
        dsimp only [spBuf, spSave]
        rw [show BitVec.ofNat 64 2400 = 0x960#64 from rfl, wrap_sp_save_eq rb0.sp]
        rw [show (2400 : Nat) = 8 + 2392 from rfl, ptsToUninit_add (by decide)]
        rw [show (48 : Nat) = 16 + (8 + (8 + 16)) from rfl]
        repeat rw [ptsToUninit_add (by decide)]
        simp only [AtomSep.sepConj_assoc, BitVec.add_assoc]; rfl
      dsimp only [spBuf] at hsplit ⊢
      rw [show rb0.sp - BitVec.ofNat 64 2448 = rb0.sp - 0x990#64 from rfl, hsplit]
      sep_frame)
    (Reaches.pure_left fun _ => ?_)
  -- Duplicate `CodeAtomLoaded fromSeedAtom pl` for fast `ntt768_step`:
  refine Reaches.dupl_pers ?_
  rw [show (FromSeedLoadedCtx pl ∗ FromSeedLoadedCtx pl ∗ regsOwn rb0 ∗ _) =
      (FromSeedLoadedCtx pl ∗ regsOwn rb0 ∗ FromSeedLoadedCtx pl ∗ _) by sep_perm]
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (ctx_fromSeed pl)) ?_
  rw [show pl.atomAddr fromSeedAtom.id = pl.atomAddr fromSeedAtom.id + 0#64 by simp]
  -- Step `+0x0000 .. +0x002c` (`11` insns):
  dsimp only [spBuf, spSave]
  ntt768_chunk_steps to 0x2c
  -- Forget the `str xzr, [sp]` touch at `spBuf` and merge back to `ptsToUninit spBuf 2400`:
  simp only [bv64_add_eq, wrap_sp_buf_eq rb0.sp, BitVec.add_zero]
  refine reaches_forget_at (AtomSep.Pure.leBytes64_length 0#64) (addr := rb0.sp - 0x990#64) ?_
  have hm_buf : (ptsToUninit spBuf 8 ∗ ptsToUninit (spBuf + 8#64) 2392) = ptsToUninit spBuf 2400 := by
    rw [show (2400 : Nat) = 8 + 2392 from rfl, ptsToUninit_add (by decide)]
  -- 1. `+0x002c: bl memset(spBuf, 0, 2400)` (`ven_wrap_002c`):
  have hok_memset : AbiCallOk onExit
      (pl.callTarget fromSeedAtom.id 0x2c (.sym "memset" false))
      (FromSeedLoadedCtx pl) memsetUninitSpec := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hpl.ven_wrap_002c]
    exact kpCtx_memset_uninit_ok hpl
  refine Reaches.mono_pre
    (P' := FromSeedLoadedCtx pl ∗ regsOwn _ ∗ StackBelow spBuf 31264 ∗
      (⌜spBuf.toNat + 2400 ≤ 2 ^ 64⌝ ∗ ptsToUninit spBuf 2400) ∗
      (CodeAtomLoaded fromSeedAtom pl ∗
       ptsTo spSave .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       ptsTo (spSave + 0x10#64) .full (leBytes64 rb0.x28) ∗
       ptsToUninit (spSave + 0x18#64) 8 ∗
       ptsTo (spSave + 0x20#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
       ptsToUninit sretPtr 2400 ∗ ptsTo seedPtr dqSeed seed.toList))
    (by
      refine Entails.trans ?_
        (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
          (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left hspBuf_bnd Entails.rfl)))))
      dsimp only [spBuf, spSave] at hm_buf ⊢
      rw [← hm_buf]; sep_frame) ?_
  refine step_atom_call26_frameX30 memsetUninitSpec_frameX30 (ctx_fromSeed pl)
    (r := { offset := 0x2c, kind := .call26, target := .sym "memset" false, addend := 0 })
    (by decide) rfl rfl rfl (by decide) (by decide) hspBuf16 (Nat.zero_le _) hok_memset ?_
  intro rbM hcsM
  rw [AtomSep.atomAddr_add_off_add4]
  dsimp only [memsetUninitSpec]
  refine Reaches.mono_pre
    (P' := ⌜rbM.x0 = spBuf⌝ ∗
      (CodeAtomLoaded fromSeedAtom pl ∗ regsOwn rbM ∗ FromSeedLoadedCtx pl ∗
       StackBelow spBuf 31264 ∗ ptsTo spBuf .full (List.replicate 2400 0#8) ∗
       ptsTo spSave .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       ptsTo (spSave + 0x10#64) .full (leBytes64 rb0.x28) ∗
       ptsToUninit (spSave + 0x18#64) 8 ∗
       ptsTo (spSave + 0x20#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
       ptsToUninit sretPtr 2400 ∗ ptsTo seedPtr dqSeed seed.toList))
    (by sep_frame) (Reaches.pure_left fun hx0M => ?_)
  clear hx0M
  refine reaches_forget_at (bs := List.replicate 2400 0#8) List.length_replicate (addr := spBuf) ?_
  -- 2. `+0x0030 .. +0x0038`: `mov x1, sp; mov x0, x19; bl generate_keypair_compressed`:
  have hspM : rbM.sp = spBuf := hcsM.sp_eq
  have hx19M : rbM.x19 = seedPtr := hcsM.x19_eq.trans hx0
  have hx20M : rbM.x20 = sretPtr := hcsM.x20_eq.trans hx8
  cases rbM; rename_i simdM; cases simdM
  dsimp only at hspM hx19M hx20M ⊢; rw [hspM, hx19M, hx20M]
  ntt768_chunk_steps (chunk := 16, latch := false) to 0x38
  simp only [bv64_add_eq, BitVec.add_zero]
  have hok_kp : AbiCallOk onExit
      (pl.callTarget fromSeedAtom.id 0x38 (.atom generateKeypairAtom.id 0))
      (FromSeedLoadedCtx pl) (generateKeypairCompressedSpec dqSeed seedPtr spBuf seed) := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hpl.ven_wrap_0038]
    simpa [LinkPlacement.targetBase] using
      generate_keypair_compressed_of_tracks hA hB hC hD hpl hk dqSeed seedPtr spBuf seed hterm
  refine Reaches.mono_pre
    (P' := FromSeedLoadedCtx pl ∗ regsOwn _ ∗ StackBelow spBuf 31264 ∗
      (⌜seedPtr = seedPtr ∧ spBuf = spBuf⌝ ∗
       ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit spBuf 2400) ∗
      (CodeAtomLoaded fromSeedAtom pl ∗
       ptsTo spSave .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       ptsTo (spSave + 0x10#64) .full (leBytes64 rb0.x28) ∗
       ptsToUninit (spSave + 0x18#64) 8 ∗
       ptsTo (spSave + 0x20#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
       ptsToUninit sretPtr 2400))
    (by
      refine Entails.trans ?_
        (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
          (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left ⟨rfl, rfl⟩ Entails.rfl)))))
      sep_frame) ?_
  refine step_atom_call26_frameX30
    (generateKeypairCompressedSpec_frameX30 dqSeed seedPtr spBuf seed) (ctx_fromSeed pl)
    (r := { offset := 0x38, kind := .call26, target := .atom generateKeypairAtom.id 0, addend := 0 })
    (by decide) rfl rfl rfl (by decide) (by decide) hspBuf16 (Nat.le_refl _) hok_kp ?_
  intro rbG hcsG
  rw [AtomSep.atomAddr_add_off_add4]
  dsimp only [generateKeypairCompressedSpec]
  -- 3. `+0x003c .. +0x0048`: `mov x1, sp; mov x0, x20; mov w2, #0x960; bl memcpy`:
  have hspG : rbG.sp = spBuf := hcsG.sp_eq
  have hx20G : rbG.x20 = sretPtr := hcsG.x20_eq
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded fromSeedAtom pl ∗ regsOwn rbG ∗ FromSeedLoadedCtx pl ∗
      StackBelow spBuf 31264 ∗
      ptsTo spBuf .full (mlkem768Incremental.keyPair seed).toList ∗
      ptsToUninit sretPtr 2400 ∗ ptsTo seedPtr dqSeed seed.toList ∗
      ptsTo spSave .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (spSave + 0x10#64) .full (leBytes64 rb0.x28) ∗
      ptsToUninit (spSave + 0x18#64) 8 ∗
      ptsTo (spSave + 0x20#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19))
    (by sep_frame) ?_
  cases rbG; rename_i simdG; cases simdG
  dsimp only at hspG hx20G ⊢; rw [hspG, hx20G]
  ntt768_chunk_steps (chunk := 16, latch := false) to 0x48
  simp only [bv64_add_eq, BitVec.add_zero]
  let kpBs := (mlkem768Incremental.keyPair seed).toList
  have hkpBs_len : kpBs.length = 2400 := (mlkem768Incremental.keyPair seed).2
  have hok_memcpy : AbiCallOk onExit
      (pl.callTarget fromSeedAtom.id 0x48 (.sym "memcpy" false))
      (FromSeedLoadedCtx pl) (memcpyUninitSpec .full kpBs) := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hpl.ven_wrap_0048]
    exact kpCtx_memcpy_uninit_ok hpl .full kpBs
  refine Reaches.mono_pre
    (P' := FromSeedLoadedCtx pl ∗ regsOwn _ ∗ StackBelow spBuf 31264 ∗
      (⌜kpBs.length = 2400 ∧ sretPtr.toNat + 2400 ≤ 2 ^ 64 ∧ spBuf.toNat + 2400 ≤ 2 ^ 64⌝ ∗
       ptsToUninit sretPtr 2400 ∗ ptsTo spBuf .full kpBs) ∗
      (CodeAtomLoaded fromSeedAtom pl ∗
       ptsTo seedPtr dqSeed seed.toList ∗
       ptsTo spSave .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       ptsTo (spSave + 0x10#64) .full (leBytes64 rb0.x28) ∗
       ptsToUninit (spSave + 0x18#64) 8 ∗
       ptsTo (spSave + 0x20#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)))
    (by
      refine Entails.trans ?_
        (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
          (AtomSep.sepConj_mono_left _
            (AtomSep.pure_sepConj_intro_left ⟨hkpBs_len, hsret_bnd, hspBuf_bnd⟩ Entails.rfl)))))
      sep_frame) ?_
  refine step_atom_call26_frameX30 (memcpyUninitSpec_frameX30 .full kpBs) (ctx_fromSeed pl)
    (r := { offset := 0x48, kind := .call26, target := .sym "memcpy" false, addend := 0 })
    (by decide) rfl rfl rfl (by decide) (by decide) hspBuf16 (Nat.zero_le _) hok_memcpy ?_
  intro rbC hcsC
  rw [AtomSep.atomAddr_add_off_add4]
  dsimp only [memcpyUninitSpec]
  refine Reaches.mono_pre
    (P' := ⌜rbC.x0 = sretPtr⌝ ∗
      (CodeAtomLoaded fromSeedAtom pl ∗ regsOwn rbC ∗
       ptsTo spSave .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       ptsTo (spSave + 0x10#64) .full (leBytes64 rb0.x28) ∗
       ptsToUninit (spSave + 0x18#64) 8 ∗
       ptsTo (spSave + 0x20#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
       ptsTo spBuf .full kpBs ∗ StackBelow spBuf 31264 ∗
       ptsTo sretPtr .full kpBs ∗ ptsTo seedPtr dqSeed seed.toList ∗ FromSeedLoadedCtx pl))
    (by sep_frame) (Reaches.pure_left fun hx0C => ?_)
  clear hx0C
  -- 4. Epilogue (`+0x004c .. +0x0060`, `5` insns):
  have hspC : rbC.sp = spBuf := hcsC.sp_eq
  have hx21C : rbC.x21 = rb0.x21 := hcsC.x21_eq.trans (hcsG.x21_eq.trans hcsM.x21_eq)
  have hx22C : rbC.x22 = rb0.x22 := hcsC.x22_eq.trans (hcsG.x22_eq.trans hcsM.x22_eq)
  have hx23C : rbC.x23 = rb0.x23 := hcsC.x23_eq.trans (hcsG.x23_eq.trans hcsM.x23_eq)
  have hx24C : rbC.x24 = rb0.x24 := hcsC.x24_eq.trans (hcsG.x24_eq.trans hcsM.x24_eq)
  have hx25C : rbC.x25 = rb0.x25 := hcsC.x25_eq.trans (hcsG.x25_eq.trans hcsM.x25_eq)
  have hx26C : rbC.x26 = rb0.x26 := hcsC.x26_eq.trans (hcsG.x26_eq.trans hcsM.x26_eq)
  have hx27C : rbC.x27 = rb0.x27 := hcsC.x27_eq.trans (hcsG.x27_eq.trans hcsM.x27_eq)
  have hd8C : rbC.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 :=
    hcsC.d8_eq.trans (hcsG.d8_eq.trans hcsM.d8_eq)
  have hd9C : rbC.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 :=
    hcsC.d9_eq.trans (hcsG.d9_eq.trans hcsM.d9_eq)
  have hd10C : rbC.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 :=
    hcsC.d10_eq.trans (hcsG.d10_eq.trans hcsM.d10_eq)
  have hd11C : rbC.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 :=
    hcsC.d11_eq.trans (hcsG.d11_eq.trans hcsM.d11_eq)
  have hd12C : rbC.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 :=
    hcsC.d12_eq.trans (hcsG.d12_eq.trans hcsM.d12_eq)
  have hd13C : rbC.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 :=
    hcsC.d13_eq.trans (hcsG.d13_eq.trans hcsM.d13_eq)
  have hd14C : rbC.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 :=
    hcsC.d14_eq.trans (hcsG.d14_eq.trans hcsM.d14_eq)
  have hd15C : rbC.simd.v15.truncate 64 = rb0.simd.v15.truncate 64 :=
    hcsC.d15_eq.trans (hcsG.d15_eq.trans hcsM.d15_eq)
  cases rbC; rename_i simdC; cases simdC
  dsimp only at *
  rw [hspC, hx21C, hx22C, hx23C, hx24C, hx25C, hx26C, hx27C]
  rw [show pl.atomAddr fromSeedAtom.id + BitVec.ofNat 64 (0x48 + 4) =
      pl.atomAddr fromSeedAtom.id + 0x4c#64 from rfl]
  have hl16 (a b : BitVec 64) : (leBytes64 a ++ leBytes64 b).length = 16 := by simp
  ntt768_chunk_steps (chunk := 16, latch := false) to 0x50
  dsimp only [spBuf, spSave] at *
  simp only [wrap_sp_save_eq rb0.sp]
  ntt768_chunk_steps (chunk := 16, latch := false) to 0x5c
  refine reaches_forget_at hkpBs_len (addr := spBuf) ?_
  refine reaches_forget_at (hl16 rb0.x29 rb0.x30) (addr := spSave) ?_
  refine reaches_forget_at (AtomSep.Pure.leBytes64_length rb0.x28) (addr := spSave + 0x10#64) ?_
  refine reaches_forget_at (hl16 rb0.x20 rb0.x19) (addr := spSave + 0x20#64) ?_
  have hfree_wrap :
      (StackBelow spBuf 31264 ∗ ptsToUninit spBuf 2400 ∗
       ptsToUninit spSave 16 ∗ ptsToUninit (spSave + 0x10#64) 8 ∗
       ptsToUninit (spSave + 0x18#64) 8 ∗ ptsToUninit (spSave + 0x20#64) 16) =
      StackBelow rb0.sp 33712 := by
    have hm48 :
        (ptsToUninit spSave 16 ∗ ptsToUninit (spSave + 0x10#64) 8 ∗
         ptsToUninit (spSave + 0x18#64) 8 ∗ ptsToUninit (spSave + 0x20#64) 16) =
        ptsToUninit spSave 48 := by
      rw [show (48 : Nat) = 16 + (8 + (8 + 16)) from rfl]
      repeat rw [ptsToUninit_add (by decide)]
      simp only [BitVec.add_assoc]; rfl
    have hm2448 : (ptsToUninit spBuf 2400 ∗ ptsToUninit spSave 48) = ptsToUninit spBuf 2448 := by
      rw [show (2448 : Nat) = 2400 + 48 from rfl, ptsToUninit_add (by decide)]
      dsimp only [spBuf, spSave]
      rw [show BitVec.ofNat 64 2400 = 0x960#64 from rfl, wrap_sp_save_eq rb0.sp]
    rw [hm48, hm2448]
    dsimp only [spBuf]
    change (StackBelow (rb0.sp - BitVec.ofNat 64 2448) 31264 ∗
      ptsToUninit (rb0.sp - BitVec.ofNat 64 2448) 2448) = _
    rw [stackBelow_free_uninit (by omega : 2448 ≤ rb0.sp.toNat)]
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded fromSeedAtom pl ∗ regsOwn _ ∗
      StackBelow rb0.sp 33712 ∗
      ptsTo sretPtr .full kpBs ∗ ptsTo seedPtr dqSeed seed.toList ∗ FromSeedLoadedCtx pl)
    (by rw [← hfree_wrap]; sep_frame) ?_
  ntt768_step
  refine FromSeedSubBase.bind_regs fun rbRet hrbRet => ?_
  have hcsRet : CalleeSavedPreserved rb0 rbRet := by
    subst hrbRet
    exact {
      x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
      x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
      x27_eq := rfl, x28_eq := rfl, x29_eq := rfl,
      sp_eq := rfl,
      d8_eq := hd8C, d9_eq := hd9C, d10_eq := hd10C, d11_eq := hd11C,
      d12_eq := hd12C, d13_eq := hd13C, d14_eq := hd14C, d15_eq := hd15C
    }
  refine AtomSep.Reaches.ret (by subst hrbRet; rfl) hcsRet ?_
  sep_frame

theorem mlkem_from_seed_sym_of_tracks
    (hA : TrackAContract) (hB : TrackBContract) (hC : TrackCContract) (hD : TrackDContract)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) (hk : KeccakNeonContracts pl)
    (dqSeed : Dfrac) (sretPtr seedPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) (hterm : Mlkem768FromSeedTerminates seed) :
    AbiCallOk onExit (pl.symAddr mlkemFromSeedSym)
      (FromSeedLoadedCtx pl) (mlkemFromSeedSpec dqSeed sretPtr seedPtr seed) := by
  rw [hpl.sym_from_seed]
  exact mlkem_from_seed_atom_of_tracks hA hB hC hD hpl hk dqSeed sretPtr seedPtr seed hterm

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedWrap
