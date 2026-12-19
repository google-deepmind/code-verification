/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDec -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsPure
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep

/-!
# FO Ciphertext Comparison, Constant-Time Select, Epilogue, & Wrapper (`Decaps768Select`)

Proves:
1. `mlkem768Decaps_pipeline_eq`: pure equivalence connecting the per-phase polynomial and hash
   outputs of `decapsulateNeonAtom` to `(mlkem768Incremental.decaps dkVec ct1Vec ct2Vec).toList`.
2. `reaches_reclaim_mSpillSlots` & `decapsSaveArea_eq_calleeSaveSlot160`: stack-spill reclamation
   and save-area alignment helpers.
3. `step_select_and_epilogue` (`+0xdcec .. +0xdd48` on `decapsulateNeonAtom`): constant-time
   `compare_ciphertexts_select_shared_secret_in_constant_time` call (`+0xdd10`), local-frame
   reclamation, callee-saved register restoration, `StackBelow` reunion, and `ret`.
4. `decapsulate_wrapper_ok` (`decapsulateWrapperAtom`, `+0x00 .. +0x14`): 5-instruction register
   shuffle (`x0..x3 <- x8, x0, x1, x2`) and `b decapsulateNeonAtom` tail jump (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Select

open Arm64 (leBytes32 leBytes64 word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk CalleeSavedPreserved Dfrac Entails
  MachineRegs Reaches SepPersistent SepProp StackBelow emp
  pers_dup ptsTo ptsTo_append ptsToUninit ptsToUninit_add ptsTo_uninit_of_full regsOwn
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right stackBelow_free_uninit
  step_atom_tail_jump26_conseq
)
open AtomSep.ObjLink (
  CodeAtom CodeAtomLoaded LinkPlacement RelocSite
  step_atom_call26_frameX30
)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (sha3_512List shake256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly zeroPoly byteDecodeMod polyAdd polyNtt polyInvNtt
  compressAndEncode decodeAndDecompress samplePolyCbd2 sampleVecCbd2
  sampleNtt sampleMatrixWith vecDotNtt
  indCpaEncryptWith indCpaDecrypt mlkem768DecapsWith mlkem768Incremental
  Mlkem768DecapsTerminates
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  sha3_512List_length compressAndEncode_length mlkem768Incremental_decaps_toList
)
open LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps (
  compareCiphertextsSelectSharedSecretSpec
  compareCiphertextsSelectSharedSecretSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsPure (
  take_self_of_len drop_take_subslice
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateWrapperAtom decapsulateNeonAtom decapsulateNeonAtom_len
  Decaps768Placement Decaps768LoadedCtx decapsCtx_compare_select_ok
  reaches_forget_ptsTo
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc (with_decaps_subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDec (decapsSaveArea mSpillSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase (add_off_bv64 ctx_decapsNeon)

/-! ## 1. Pure `K = 3` Unfolding & `mlkem768Incremental.decaps` Pipeline Equivalence -/

private theorem array_ofFn3_eq {α : Type} (f : Fin 3 → α) :
    Array.ofFn f = #[f 0, f 1, f 2] := by
  ext i hi1 hi2
  · simp
  · simp only [Array.getElem_ofFn]
    have hi : i < 3 := by simpa using hi1
    rcases i with _ | _ | _ | i
    · rfl
    · rfl
    · rfl
    · omega

private theorem array3_getD_0 {α : Type} (x0 x1 x2 d : α) : #[x0, x1, x2].getD 0 d = x0 := by
  simp [Array.getD]
private theorem array3_getD_1 {α : Type} (x0 x1 x2 d : α) : #[x0, x1, x2].getD 1 d = x1 := by
  simp [Array.getD]
private theorem array3_getD_2 {α : Type} (x0 x1 x2 d : α) : #[x0, x1, x2].getD 2 d = x2 := by
  simp [Array.getD]

private theorem array3_map {α β : Type} (g : α → β) (x0 x1 x2 : α) :
    #[x0, x1, x2].map g = #[g x0, g x1, g x2] := by
  simp

private theorem flatten_map_range3 {α : Type} (f : Nat → List α) :
    ((List.range 3).map f).flatten = f 0 ++ f 1 ++ f 2 := by
  have hr3 : List.range 3 = [0, 1, 2] := by decide
  rw [hr3]
  simp [List.append_assoc]

private theorem sampleVecCbd2_3_eq {coins : List (BitVec 8)} (hcoins : coins.length = 32) (ds : Nat) :
    sampleVecCbd2 3 coins ds =
      #[samplePolyCbd2 (shake256List 128 (coins ++ [BitVec.ofNat 8 ds])),
        samplePolyCbd2 (shake256List 128 (coins ++ [BitVec.ofNat 8 (ds + 1)])),
        samplePolyCbd2 (shake256List 128 (coins ++ [BitVec.ofNat 8 (ds + 2)]))] := by
  unfold sampleVecCbd2
  rw [take_self_of_len hcoins, array_ofFn3_eq]
  dsimp only [Fin.val_zero, Fin.val_one]
  rw [Nat.add_zero]

private theorem sampleMatrixWith_3_false_rows (sampler : List (BitVec 8) → Poly)
    {rho : List (BitVec 8)} (hrho : rho.length = 32) :
    let aTrans := sampleMatrixWith sampler 3 rho false
    aTrans.getD 0 #[] =
      #[sampler (rho ++ [BitVec.ofNat 8 0, BitVec.ofNat 8 0]),
        sampler (rho ++ [BitVec.ofNat 8 0, BitVec.ofNat 8 1]),
        sampler (rho ++ [BitVec.ofNat 8 0, BitVec.ofNat 8 2])] ∧
    aTrans.getD 1 #[] =
      #[sampler (rho ++ [BitVec.ofNat 8 1, BitVec.ofNat 8 0]),
        sampler (rho ++ [BitVec.ofNat 8 1, BitVec.ofNat 8 1]),
        sampler (rho ++ [BitVec.ofNat 8 1, BitVec.ofNat 8 2])] ∧
    aTrans.getD 2 #[] =
      #[sampler (rho ++ [BitVec.ofNat 8 2, BitVec.ofNat 8 0]),
        sampler (rho ++ [BitVec.ofNat 8 2, BitVec.ofNat 8 1]),
        sampler (rho ++ [BitVec.ofNat 8 2, BitVec.ofNat 8 2])] := by
  dsimp only
  unfold sampleMatrixWith
  rw [take_self_of_len hrho, array_ofFn3_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [array3_getD_0]; dsimp only; rw [array_ofFn3_eq]; simp
  · rw [array3_getD_1]; dsimp only; rw [array_ofFn3_eq]; simp
  · rw [array3_getD_2]; dsimp only; rw [array_ofFn3_eq]; simp

private theorem indCpaEncryptWith_3_10_4_eq (sampler : List (BitVec 8) → Poly)
    {pk m coins : List (BitVec 8)}
    (hpk : pk.length = 1184) (hm : m.length = 32) (hcoins : coins.length = 32) :
    let tHat0 := byteDecodeMod 12 ((pk.drop 0).take 384)
    let tHat1 := byteDecodeMod 12 ((pk.drop 384).take 384)
    let tHat2 := byteDecodeMod 12 ((pk.drop 768).take 384)
    let rho := (pk.drop 1152).take 32
    let fa00 := sampler (rho ++ [BitVec.ofNat 8 0, BitVec.ofNat 8 0])
    let fa01 := sampler (rho ++ [BitVec.ofNat 8 0, BitVec.ofNat 8 1])
    let fa02 := sampler (rho ++ [BitVec.ofNat 8 0, BitVec.ofNat 8 2])
    let fa10 := sampler (rho ++ [BitVec.ofNat 8 1, BitVec.ofNat 8 0])
    let fa11 := sampler (rho ++ [BitVec.ofNat 8 1, BitVec.ofNat 8 1])
    let fa12 := sampler (rho ++ [BitVec.ofNat 8 1, BitVec.ofNat 8 2])
    let fa20 := sampler (rho ++ [BitVec.ofNat 8 2, BitVec.ofNat 8 0])
    let fa21 := sampler (rho ++ [BitVec.ofNat 8 2, BitVec.ofNat 8 1])
    let fa22 := sampler (rho ++ [BitVec.ofNat 8 2, BitVec.ofNat 8 2])
    let prf := fun (i : Nat) => shake256List 128 (coins ++ [BitVec.ofNat 8 i])
    let fr0 := polyNtt (samplePolyCbd2 (prf 0))
    let fr1 := polyNtt (samplePolyCbd2 (prf 1))
    let fr2 := polyNtt (samplePolyCbd2 (prf 2))
    let fe1_0 := samplePolyCbd2 (prf 3)
    let fe1_1 := samplePolyCbd2 (prf 4)
    let fe1_2 := samplePolyCbd2 (prf 5)
    let fe2 := samplePolyCbd2 (prf 6)
    let fu0 := polyAdd (polyInvNtt (vecDotNtt 3 #[fa00, fa01, fa02] #[fr0, fr1, fr2])) fe1_0
    let fu1 := polyAdd (polyInvNtt (vecDotNtt 3 #[fa10, fa11, fa12] #[fr0, fr1, fr2])) fe1_1
    let fu2 := polyAdd (polyInvNtt (vecDotNtt 3 #[fa20, fa21, fa22] #[fr0, fr1, fr2])) fe1_2
    let c1 := compressAndEncode 10 fu0 ++ compressAndEncode 10 fu1 ++ compressAndEncode 10 fu2
    let c2 := compressAndEncode 4
      (polyAdd (polyAdd (polyInvNtt (vecDotNtt 3 #[tHat0, tHat1, tHat2] #[fr0, fr1, fr2])) fe2)
        (decodeAndDecompress 1 m))
    (indCpaEncryptWith sampler 3 10 4 pk m coins).1 = c1 ∧
    (indCpaEncryptWith sampler 3 10 4 pk m coins).2.1 = c2 := by
  dsimp only
  have hrho : ((pk.drop 1152).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hpk]; omega
  obtain ⟨hr0, hr1, hr2⟩ := sampleMatrixWith_3_false_rows sampler hrho
  unfold indCpaEncryptWith
  dsimp only
  rw [take_self_of_len hm, take_self_of_len hcoins,
      sampleVecCbd2_3_eq hcoins 0, array3_map, sampleVecCbd2_3_eq hcoins 3]
  have htHat :
      (Array.ofFn (n := 3) fun ⟨i, _⟩ => byteDecodeMod 12 ((pk.drop (384 * i)).take 384)) =
        #[byteDecodeMod 12 ((pk.drop 0).take 384),
          byteDecodeMod 12 ((pk.drop 384).take 384),
          byteDecodeMod 12 ((pk.drop 768).take 384)] := by
    rw [array_ofFn3_eq]
  rw [htHat]
  refine ⟨?_, rfl⟩
  rw [flatten_map_range3]
  have h2 : (2 : Fin 3).val = 2 := rfl
  rw [array_ofFn3_eq]
  dsimp only [Fin.val_zero, Fin.val_one]
  simp only [h2, array3_getD_0, array3_getD_1, array3_getD_2, hr0, hr1, hr2]

/-- Pure pipeline assembly connecting the per-phase outputs of `decapsulateNeonAtom` to
    `(mlkem768Incremental.decaps dkVec ct1Vec ct2Vec).toList`. -/
theorem mlkem768Decaps_pipeline_eq
    (dkVec : List.Vector (BitVec 8) 2400)
    (ct1Vec : List.Vector (BitVec 8) 960)
    (ct2Vec : List.Vector (BitVec 8) 128) :
    let dkBs := dkVec.toList
    let ct1Bs := ct1Vec.toList
    let ct2Bs := ct2Vec.toList
    let ctBs := ct1Bs ++ ct2Bs
    let m' := indCpaDecrypt 3 10 4 (dkBs.take 1152) ctBs
    let kr := sha3_512List (m' ++ (dkBs.drop 2336).take 32)
    let kGood := kr.take 32
    let rCoins := (kr.drop 32).take 32
    let kRej := shake256List 32 ((dkBs.drop 2368).take 32 ++ ctBs)
    let rho := (dkBs.drop 2304).take 32
    let fa00 := sampleNtt (rho ++ [BitVec.ofNat 8 0, BitVec.ofNat 8 0])
    let fa01 := sampleNtt (rho ++ [BitVec.ofNat 8 0, BitVec.ofNat 8 1])
    let fa02 := sampleNtt (rho ++ [BitVec.ofNat 8 0, BitVec.ofNat 8 2])
    let fa10 := sampleNtt (rho ++ [BitVec.ofNat 8 1, BitVec.ofNat 8 0])
    let fa11 := sampleNtt (rho ++ [BitVec.ofNat 8 1, BitVec.ofNat 8 1])
    let fa12 := sampleNtt (rho ++ [BitVec.ofNat 8 1, BitVec.ofNat 8 2])
    let fa20 := sampleNtt (rho ++ [BitVec.ofNat 8 2, BitVec.ofNat 8 0])
    let fa21 := sampleNtt (rho ++ [BitVec.ofNat 8 2, BitVec.ofNat 8 1])
    let fa22 := sampleNtt (rho ++ [BitVec.ofNat 8 2, BitVec.ofNat 8 2])
    let ft0 := byteDecodeMod 12 ((dkBs.drop 1152).take 384)
    let ft1 := byteDecodeMod 12 ((dkBs.drop 1536).take 384)
    let ft2 := byteDecodeMod 12 ((dkBs.drop 1920).take 384)
    let prf := fun (i : Nat) => shake256List 128 (rCoins ++ [BitVec.ofNat 8 i])
    let fr0 := polyNtt (samplePolyCbd2 (prf 0))
    let fr1 := polyNtt (samplePolyCbd2 (prf 1))
    let fr2 := polyNtt (samplePolyCbd2 (prf 2))
    let fe1_0 := samplePolyCbd2 (prf 3)
    let fe1_1 := samplePolyCbd2 (prf 4)
    let fe1_2 := samplePolyCbd2 (prf 5)
    let fe2 := samplePolyCbd2 (prf 6)
    let fu0 := polyAdd (polyInvNtt (vecDotNtt 3 #[fa00, fa01, fa02] #[fr0, fr1, fr2])) fe1_0
    let fu1 := polyAdd (polyInvNtt (vecDotNtt 3 #[fa10, fa11, fa12] #[fr0, fr1, fr2])) fe1_1
    let fu2 := polyAdd (polyInvNtt (vecDotNtt 3 #[fa20, fa21, fa22] #[fr0, fr1, fr2])) fe1_2
    let ct1' := compressAndEncode 10 fu0 ++ compressAndEncode 10 fu1 ++ compressAndEncode 10 fu2
    let ct2' := compressAndEncode 4
      (polyAdd (polyAdd (polyInvNtt (vecDotNtt 3 #[ft0, ft1, ft2] #[fr0, fr1, fr2])) fe2)
        (decodeAndDecompress 1 m'))
    (if ctBs == ct1' ++ ct2' then kGood else kRej) =
      (mlkem768Incremental.decaps dkVec ct1Vec ct2Vec).toList := by
  dsimp only
  have hdk : dkVec.toList.length = 2400 := dkVec.2
  have hct1 : ct1Vec.toList.length = 960 := ct1Vec.2
  have hct2 : ct2Vec.toList.length = 128 := ct2Vec.2
  have hpk : ((dkVec.toList.drop 1152).take 1184).length = 1184 := by
    rw [List.length_take, List.length_drop, hdk]; omega
  have hm' : (indCpaDecrypt 3 10 4 (dkVec.toList.take 1152) (ct1Vec.toList ++ ct2Vec.toList)).length = 32 := by
    unfold indCpaDecrypt; exact compressAndEncode_length 1 _
  have hkr : (sha3_512List
      (indCpaDecrypt 3 10 4 (dkVec.toList.take 1152) (ct1Vec.toList ++ ct2Vec.toList) ++
       (dkVec.toList.drop 2336).take 32)).length = 64 := sha3_512List_length _
  have hrCoins : (((sha3_512List
      (indCpaDecrypt 3 10 4 (dkVec.toList.take 1152) (ct1Vec.toList ++ ct2Vec.toList) ++
       (dkVec.toList.drop 2336).take 32)).drop 32).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hkr]; omega
  have henc := indCpaEncryptWith_3_10_4_eq sampleNtt hpk hm' hrCoins
  dsimp only at henc
  rw [drop_take_subslice dkVec.toList 1152 1184 0 384 (by decide),
      drop_take_subslice dkVec.toList 1152 1184 384 384 (by decide),
      drop_take_subslice dkVec.toList 1152 1184 768 384 (by decide),
      drop_take_subslice dkVec.toList 1152 1184 1152 32 (by decide)] at henc
  simp only [Nat.add_zero, Nat.reduceAdd] at henc
  rw [mlkem768Incremental_decaps_toList]
  unfold mlkem768DecapsWith
  dsimp only
  rw [take_self_of_len hct1, take_self_of_len hct2, henc.1, henc.2]

/-! ## 2. `mSpillSlots` Reclamation & `DecapsSaveArea` Equivalence -/

private theorem forget_at {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hlen : bs.length = n) (hpull : P ⊢ ptsTo addr .full bs ∗ Q)
    (hcont : Reaches onExit pc (ptsToUninit addr n ∗ Q) post) :
    Reaches onExit pc P post := by
  refine reaches_forget_ptsTo hpull ?_
  rwa [hlen]

/-- Reclaims `mSpillSlots sp m'` (`[sp + 0x08 .. sp + 0x88)`) into `ptsToUninit (sp + 0x08#64) 0x80`. -/
theorem reaches_reclaim_mSpillSlots {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {m' : List (BitVec 8)} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hpull : P ⊢ mSpillSlots sp m' ∗ R)
    (hcont : Reaches onExit pc (ptsToUninit (sp + 0x08#64) 0x80 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hpull ?_
  dsimp only [mSpillSlots]
  have hl8 (a b : BitVec 32) : (leBytes32 a ++ leBytes32 b).length = 8 := by simp
  have hl4 (a : BitVec 32) : (leBytes32 a).length = 4 := by simp
  refine forget_at (addr := sp + 0x08#64) (hl8 _ _) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x10#64) (hl8 _ _) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x18#64) (hl4 _) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x1c#64) (hl4 _) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x20#64) (hl8 _ _) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x28#64) (hl8 _ _) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x30#64) (hl8 _ _) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x38#64) (hl8 _ _) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x40#64) (hl8 _ _) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x48#64) (hl8 _ _) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x50#64) (hl8 _ _) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x58#64) (hl8 _ _) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x60#64) (hl8 _ _) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x68#64) (hl8 _ _) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x70#64) (hl4 _) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x74#64) (hl8 _ _) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x7c#64) (hl8 _ _) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x84#64) (hl4 _) (by sep_cancel; exact Entails.rfl) ?_
  have hmerge :
      ptsToUninit (sp + 0x08#64) 0x80 =
        (ptsToUninit (sp + 0x08#64) 8 ∗ ptsToUninit (sp + 0x10#64) 8 ∗
         ptsToUninit (sp + 0x18#64) 4 ∗ ptsToUninit (sp + 0x1c#64) 4 ∗
         ptsToUninit (sp + 0x20#64) 8 ∗ ptsToUninit (sp + 0x28#64) 8 ∗
         ptsToUninit (sp + 0x30#64) 8 ∗ ptsToUninit (sp + 0x38#64) 8 ∗
         ptsToUninit (sp + 0x40#64) 8 ∗ ptsToUninit (sp + 0x48#64) 8 ∗
         ptsToUninit (sp + 0x50#64) 8 ∗ ptsToUninit (sp + 0x58#64) 8 ∗
         ptsToUninit (sp + 0x60#64) 8 ∗ ptsToUninit (sp + 0x68#64) 8 ∗
         ptsToUninit (sp + 0x70#64) 4 ∗ ptsToUninit (sp + 0x74#64) 8 ∗
         ptsToUninit (sp + 0x7c#64) 8 ∗ ptsToUninit (sp + 0x84#64) 4) := by
    have hs (off a b : Nat) (h : a + b ≤ 2 ^ 64 := by decide) :
        ptsToUninit (sp + BitVec.ofNat 64 off) (a + b) =
          (ptsToUninit (sp + BitVec.ofNat 64 off) a ∗
           ptsToUninit (sp + BitVec.ofNat 64 (off + a)) b) := by
      rw [ptsToUninit_add h, BitVec.add_assoc, ← BitVec.ofNat_add]
    conv_lhs =>
      rw [hs 0x08 8 120, hs 0x10 8 112, hs 0x18 4 108, hs 0x1c 4 104,
          hs 0x20 8 96, hs 0x28 8 88, hs 0x30 8 80, hs 0x38 8 72,
          hs 0x40 8 64, hs 0x48 8 56, hs 0x50 8 48, hs 0x58 8 40,
          hs 0x60 8 32, hs 0x68 8 24, hs 0x70 4 20, hs 0x74 8 12,
          hs 0x7c 8 4]
  refine Reaches.mono_pre ?_ hcont
  rw [hmerge]; sep_cancel

private def saveSlot160 (sp1 : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo sp1 .full (leBytes64 (rb0.simd.v15.truncate 64) ++ leBytes64 (rb0.simd.v14.truncate 64)) ∗
  ptsTo (sp1 + 0x10#64) .full (leBytes64 (rb0.simd.v13.truncate 64) ++ leBytes64 (rb0.simd.v12.truncate 64)) ∗
  ptsTo (sp1 + 0x20#64) .full (leBytes64 (rb0.simd.v11.truncate 64) ++ leBytes64 (rb0.simd.v10.truncate 64)) ∗
  ptsTo (sp1 + 0x30#64) .full (leBytes64 (rb0.simd.v9.truncate 64) ++ leBytes64 (rb0.simd.v8.truncate 64)) ∗
  ptsTo (sp1 + 0x40#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (sp1 + 0x50#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo (sp1 + 0x60#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (sp1 + 0x70#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (sp1 + 0x80#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (sp1 + 0x90#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

private theorem decapsSaveArea_eq_saveSlot160 (sp0 : BitVec 64) (rb0 : MachineRegs) :
    decapsSaveArea (sp0 - 25952#64) rb0 = saveSlot160 (sp0 - 160#64) rb0 := by
  have hs0 : (sp0 - 25952#64) + 0x64c0#64 = sp0 - 160#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hadd (k : Nat) :
      (sp0 - 25952#64) + BitVec.ofNat 64 (0x64c0 + k) = (sp0 - 160#64) + BitVec.ofNat 64 k := by
    rw [← hs0, BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold decapsSaveArea saveSlot160
  rw [hadd 0x10, hadd 0x20, hadd 0x30, hadd 0x40, hadd 0x50,
      hadd 0x60, hadd 0x70, hadd 0x80, hadd 0x90, hs0]

private theorem merge_ptsTo_16_tail {p : BitVec 64} {off : Nat} {bs1 bs2 : List (BitVec 8)}
    (h1 : bs1.length = 16) (hbnd : 16 + bs2.length ≤ 160) :
    (ptsTo (p + BitVec.ofNat 64 off) .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 (off + 16)) .full bs2) =
    ptsTo (p + BitVec.ofNat 64 off) .full (bs1 ++ bs2) := by
  have h := (ptsTo_append (addr := p + BitVec.ofNat 64 off) (dq := .full) (bs1 := bs1) (bs2 := bs2) (by omega)).symm
  rwa [h1, show (p + BitVec.ofNat 64 off) + BitVec.ofNat 64 16 = p + BitVec.ofNat 64 (off + 16) by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at h

private theorem merge_ptsTo_head16 {p : BitVec 64} {bs1 bs2 : List (BitVec 8)}
    (h1 : bs1.length = 16) (hbnd : 16 + bs2.length ≤ 160) :
    (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 16) .full bs2) = ptsTo p .full (bs1 ++ bs2) := by
  have h := (ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) (by omega)).symm
  rwa [h1] at h

private theorem saveSlot160_to_uninit (sp1 : BitVec 64) (rb0 : MachineRegs) :
    saveSlot160 sp1 rb0 ⊢ |==> ptsToUninit sp1 160 := by
  dsimp only [saveSlot160]
  have hp16 : ∀ a b : BitVec 64, (leBytes64 a ++ leBytes64 b).length = 16 := fun _ _ => by simp
  conv_lhs =>
    rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        show (0x20#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
        show (0x30#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl,
        show (0x40#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl,
        show (0x50#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl,
        show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl,
        show (0x70#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl,
        show (0x80#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl,
        show (0x90#64 : BitVec 64) = BitVec.ofNat 64 144 from rfl,
        merge_ptsTo_16_tail (hp16 _ _) (by simp), merge_ptsTo_16_tail (hp16 _ _) (by simp),
        merge_ptsTo_16_tail (hp16 _ _) (by simp), merge_ptsTo_16_tail (hp16 _ _) (by simp),
        merge_ptsTo_16_tail (hp16 _ _) (by simp), merge_ptsTo_16_tail (hp16 _ _) (by simp),
        merge_ptsTo_16_tail (hp16 _ _) (by simp), merge_ptsTo_16_tail (hp16 _ _) (by simp),
        merge_ptsTo_head16 (hp16 _ _) (by simp)]
  refine Entails.trans (ptsTo_uninit_of_full sp1 _) ?_
  simp only [List.length_append, AtomSep.Pure.leBytes64_length]
  exact Entails.rfl

private theorem bind_regs_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (hpull : P ⊢ regsOwn r ∗ R)
    (h : ∀ rb' : MachineRegs, rb' = r → Reaches onExit pc (regsOwn rb' ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hpull (h r rfl)

private theorem with_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {atom seg : CodeAtom} {ctx R : SepProp} [SepPersistent ctx]
    {start : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hsub : CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded seg (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)))
    (hstep : Reaches onExit
      ((shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr seg.id + 0#64)
      (CodeAtomLoaded seg (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)) ∗ (ctx ∗ R))
      post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 start) (ctx ∗ R) post := by
  have hdup : (ctx ∗ R) ⊢
      (CodeAtomLoaded seg (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)) ∗ (ctx ∗ R)) := by
    refine Entails.trans (sepConj_mono_left R (Entails.of_eq (pers_dup ctx))) ?_
    rw [sepConj_assoc]
    exact sepConj_mono_left (ctx ∗ R) (Entails.trans hcode hsub)
  have hpc : (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr seg.id + 0#64 =
      pl.atomAddr atom.id + BitVec.ofNat 64 start := by
    dsimp [shiftPl]; exact BitVec.add_zero _
  rw [← hpc]
  exact Reaches.mono_pre hdup hstep

/-! ## 3. FO Select (`+0xdcec .. +0xdd14`) & Epilogue (`+0xdd14 .. +0xdd48`) -/

private theorem fast_slice_eq {xs sub : List (BitVec 8)} {start len : Nat}
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs)).isSome = true := by rfl) :
    sub = (xs.drop start).take len := by
  cases h : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs) with
  | none => simp [h] at hm
  | some rem =>
    have hdrop := AtomSep.Process.fastMatchBytes_sound sub h
    rw [AtomSep.Process.fastDropBytes_eq_drop] at hdrop
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    rw [hdrop, ← hlen, List.take_left]

private def winSelect : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xdcec 0x005c

private theorem winSelect_eq :
    winSelect = (decapsulateNeonAtom.bytes.drop 0xdcec).take 0x005c :=
  fast_slice_eq rfl rfl

private theorem select_slice_eq {sub : List (BitVec 8)} {start len : Nat}
    (hge : 0xdcec ≤ start := by decide)
    (hbnd : start - 0xdcec + len ≤ 0x005c := by decide)
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub
      (AtomSep.Process.fastDropBytes (start - 0xdcec) winSelect)).isSome = true := by rfl) :
    sub = (decapsulateNeonAtom.bytes.drop start).take len := by
  have hsub := fast_slice_eq (xs := winSelect) (start := start - 0xdcec) (len := len) hlen hm
  rw [winSelect_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega), show 0xdcec + (start - 0xdcec) = start by omega] at hsub
  exact hsub

private def segSelectPrepBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xdcec 0x0024

private theorem segSelectPrep_sub {pl : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded (subAtom 670 segSelectPrepBytes)
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xdcec)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0024) select_slice_eq
    (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)

private theorem hw_dd10 : word32OfBytesLE decapsulateNeonAtom.bytes 0xdd10 &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]
  rfl

private def segEpilogue : CodeAtom :=
  subAtom 671 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xdd14 0x0034)

private theorem segEpilogue_sub (pl : LinkPlacement) :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded segEpilogue (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xdd14)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0xdd14) (len := 0x0034) select_slice_eq
    (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)

section SelectIrred
attribute [local irreducible] Decaps768LoadedCtx

/-- Steps `+0xdcec .. +0xdd48` on `decapsulateNeonAtom`: calls
    `compare_ciphertexts_select_shared_secret_in_constant_time` (`n = 34`, `1088` B), reclaims all
    local stack slots into `ptsToUninit sp 0x64c0`, restores callee-saved registers from
    `decapsSaveArea sp rb0`, reunites `StackBelow rb0.sp stackNeed`, and executes `ret`. -/
theorem step_select_and_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) {rb0 rb : MachineRegs}
    {sp sretPtr : BitVec 64} {stackNeed : Nat}
    {ctBs ctPrime kGood kRej : List (BitVec 8)} {Q : SepProp}
    (hstack : 27088 ≤ stackNeed)
    (hsp_sub : rb0.sp - 25952#64 = sp) (hsp0_ge : 25952 ≤ rb0.sp.toNat)
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp_al : sp.toNat % 16 = 0)
    (hct : ctBs.length = 1088) (hctP : ctPrime.length = 1088)
    (hkGood : kGood.length = 32) (hkRej : kRej.length = 32)
    (hrb_sp : rb.sp = sp) (hrb_x29 : rb.x29 = sp + 0x6500#64) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xdcec#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp (stackNeed - 25952) ∗
        decapsSaveArea sp rb0 ∗
        ptsToUninit sretPtr 32 ∗
        ptsTo (sp + 0x088#64) .full (leBytes64 sretPtr) ∗
        ptsTo (sp + 0xd90#64) .full ctBs ∗
        ptsTo (sp + 0x5800#64) .full ctPrime ∗
        ptsTo (sp + 0x1210#64) .full kGood ∗
        ptsTo (sp + 0x6490#64) .full kRej ∗
        ptsToUninit sp 0x088 ∗
        ptsToUninit (sp + 0x090#64) 0x0d00 ∗
        ptsToUninit (sp + 0x11d0#64) 0x0040 ∗
        ptsToUninit (sp + 0x1230#64) 0x45d0 ∗
        ptsToUninit (sp + 0x5c40#64) 0x0850 ∗
        ptsToUninit (sp + 0x64b0#64) 0x0010 ∗ Q)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
          (ptsTo sretPtr .full (if ctBs == ctPrime then kGood else kRej) ∗ Q)) := by
  -- 1. `+0xdcec .. +0xdd10`: set up arguments `x0..x6` for constant-time compare & select:
  refine with_decaps_subAtom (idx := 670) (start := 0xdcec) (len := 0x0024) (endOff := 0xdd10)
    segSelectPrep_sub rfl fun _ exitPrep => ?_
  cases rb; dsimp only at hrb_sp hrb_x29
  have hrb_sp' := hrb_sp.symm; subst hrb_sp' hrb_x29
  decaps_fast_steps to 0x0024
  refine exitPrep _ _ (by sep_cancel; exact Entails.rfl) ?_
  refine bind_regs_any (by sep_cancel; exact Entails.rfl) fun rb1 hrb1 => ?_
  have hsp1 : rb1.sp = sp := by subst hrb1; rfl
  have hx0_1 : rb1.x0 = sretPtr := by subst hrb1; rfl
  have hx1_1 : rb1.x1 = sp + 0xd90#64 := by subst hrb1; rfl
  have hx2_1 : rb1.x2 = 1088#64 := by subst hrb1; rfl
  have hx3_1 : rb1.x3 = sp + 0x5800#64 := by
    subst hrb1; simp +zetaDelta only [show ∀ a b : BitVec 64, Add.add a b = a + b from fun _ _ => rfl, BitVec.add_assoc]; rfl
  have hx4_1 : rb1.x4 = 1088#64 := by subst hrb1; rfl
  have hx5_1 : rb1.x5 = sp + 0x1210#64 := by
    subst hrb1; simp +zetaDelta only [show ∀ a b : BitVec 64, Add.add a b = a + b from fun _ _ => rfl, BitVec.add_assoc]; rfl
  have hx6_1 : rb1.x6 = sp + 0x6490#64 := by
    subst hrb1
    change (sp + 0x6500#64) - 0x70#64 = _
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  -- 2. `+0xdd10`: call `compare_ciphertexts_select_shared_secret_in_constant_time`:
  let rCall : RelocSite :=
    { offset := 0xdd10, kind := .call26,
      target := .atom rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom.id 0,
      addend := 0 }
  have hok : AbiCallOk onExit (pl.callTarget decapsulateNeonAtom.id 0xdd10 rCall.target)
      (Decaps768LoadedCtx pl)
      (compareCiphertextsSelectSharedSecretSpec 34 .full .full .full .full ctBs ctPrime kGood kRej) := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ (hpl.veneer_neon 0xdd10 (by decide))]
    simpa [rCall, LinkPlacement.targetBase] using
      decapsCtx_compare_select_ok hpl 34 .full .full .full .full ctBs ctPrime kGood kRej
  have hpure : 1 ≤ 34 ∧ 34 ≤ 63 ∧ ctBs.length = 32 * 34 ∧ ctPrime.length = 32 * 34 ∧
      kGood.length = 32 ∧ kRej.length = 32 ∧
      rb1.x2 = BitVec.ofNat 64 (32 * 34) ∧ rb1.x4 = BitVec.ofNat 64 (32 * 34) :=
    ⟨by decide, by decide, hct, hctP, hkGood, hkRej, hx2_1, hx4_1⟩
  refine Reaches.mono_pre
    (by
      dsimp -zeta only [compareCiphertextsSelectSharedSecretSpec]
      rw [hsp1, hx0_1, hx1_1, hx3_1, hx5_1, hx6_1, eq_true hpure, AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_cancel; exact Entails.rfl)
    (step_atom_call26_frameX30 (r := rCall)
      (compareCiphertextsSelectSharedSecretSpec_frameX30 34 .full .full .full .full ctBs ctPrime kGood kRej)
      (ctx_decapsNeon pl) rfl rfl rfl rfl hw_dd10 (by decide)
      (by rw [hsp1]; exact hsp_al)
      (by dsimp [compareCiphertextsSelectSharedSecretSpec]; omega)
      hok fun rb2 hcs2 => ?_)
  rw [add_off_bv64 _ 0xdd10 4 0xdd14 rfl]
  dsimp -zeta only [compareCiphertextsSelectSharedSecretSpec]
  rw [hsp1, hx0_1, hx1_1, hx3_1, hx5_1, hx6_1]
  have hsp2 : rb2.sp = sp := hcs2.sp_eq.trans hsp1
  -- 3. Reclaim the 5 stack slots and reunite `ptsToUninit sp 0x64c0`:
  refine forget_at (addr := sp + 0x088#64) (AtomSep.Pure.leBytes64_length _) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0xd90#64) hct (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x1210#64) hkGood (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x5800#64) hctP (by sep_cancel; exact Entails.rfl) ?_
  refine forget_at (addr := sp + 0x6490#64) hkRej (by sep_cancel; exact Entails.rfl) ?_
  have hreunite :
      ptsToUninit sp 0x64c0 =
        (ptsToUninit sp 0x088 ∗ ptsToUninit (sp + 0x088#64) 8 ∗
         ptsToUninit (sp + 0x090#64) 0x0d00 ∗ ptsToUninit (sp + 0xd90#64) 1088 ∗
         ptsToUninit (sp + 0x11d0#64) 0x0040 ∗ ptsToUninit (sp + 0x1210#64) 32 ∗
         ptsToUninit (sp + 0x1230#64) 0x45d0 ∗ ptsToUninit (sp + 0x5800#64) 1088 ∗
         ptsToUninit (sp + 0x5c40#64) 0x0850 ∗ ptsToUninit (sp + 0x6490#64) 32 ∗
         ptsToUninit (sp + 0x64b0#64) 0x0010) := by
    have hs (off a b : Nat) (h : a + b ≤ 2 ^ 64 := by decide) :
        ptsToUninit (sp + BitVec.ofNat 64 off) (a + b) =
          (ptsToUninit (sp + BitVec.ofNat 64 off) a ∗
           ptsToUninit (sp + BitVec.ofNat 64 (off + a)) b) := by
      rw [ptsToUninit_add h, BitVec.add_assoc, ← BitVec.ofNat_add]
    conv_lhs =>
      rw [← BitVec.add_zero sp, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
          hs 0 0x088 0x6438, hs 0x088 8 0x6430, hs 0x090 0x0d00 0x5730,
          hs 0xd90 1088 0x52f0, hs 0x11d0 0x0040 0x52b0, hs 0x1210 32 0x5290,
          hs 0x1230 0x45d0 0x0cc0, hs 0x5800 1088 0x0880, hs 0x5c40 0x0850 0x0030,
          hs 0x6490 32 0x0010]
    simp only [BitVec.add_zero]
  -- 4. `+0xdd14 .. +0xdd48`: deallocate `0x64c0`, restore callee-saved registers, reunite `StackBelow`, `ret`:
  subst hsp_sub
  set sp1 := rb0.sp - 160#64
  have hsp_eq_sp1 : rb0.sp - 25952#64 = sp1 - 0x64c0#64 := by
    dsimp [sp1]; rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hsp1_nat : sp1.toNat = rb0.sp.toNat - 160 := by
    dsimp only [sp1]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsp1_al : sp1.toNat % 16 = 0 := by omega
  have hfree_local :
      (StackBelow (rb0.sp - 25952#64) (stackNeed - 25952) ∗
        ptsToUninit (rb0.sp - 25952#64) 0x64c0) =
      StackBelow sp1 (stackNeed - 160) := by
    rw [hsp_eq_sp1]
    have hst := stackBelow_free_uninit (sp := sp1) (rem := stackNeed - 25952) (frame := 0x64c0) (by omega)
    rwa [show stackNeed - 25952 + 0x64c0 = stackNeed - 160 by omega] at hst
  have hsp_add : (rb0.sp - 25952#64) + BitVec.ofNat 64 (24576 + 1216) = sp1 := by
    dsimp [sp1]; rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hsp1_add : sp1 + 160#64 = rb0.sp := BitVec.sub_add_cancel rb0.sp 160#64
  rw [decapsSaveArea_eq_saveSlot160 rb0.sp rb0]
  refine Reaches.mono_pre
    (P' := Decaps768LoadedCtx pl ∗
      (regsOwn rb2 ∗ StackBelow sp1 (stackNeed - 160) ∗ saveSlot160 sp1 rb0 ∗
        (ptsTo sretPtr .full (if ctBs == ctPrime then kGood else kRej) ∗ Q)))
    (by
      rw [← hfree_local, hreunite]
      sep_cancel) ?_
  refine with_subAtom (ctx_decapsNeon pl) (segEpilogue_sub pl) ?_
  set plE := shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xdd14)
  clear_value plE
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segEpilogue plE ∗
      regsOwn rb2 ∗ StackBelow sp1 (stackNeed - 160) ∗ saveSlot160 sp1 rb0 ∗
      Decaps768LoadedCtx pl ∗
      (ptsTo sretPtr .full (if ctBs == ctPrime then kGood else kRej) ∗ Q))
    (by sep_cancel) ?_
  dsimp only [saveSlot160]
  sym_steps 2
  rw [hsp2, hsp_add]
  sym_steps 10
  rw [hsp1_add]
  refine bind_regs_any (by sep_cancel; exact Entails.rfl) fun rbE hrbE => ?_
  refine Reaches.bupd_left
    (Q := ptsToUninit sp1 160 ∗
      (CodeAtomLoaded segEpilogue plE ∗ regsOwn rbE ∗ StackBelow sp1 (stackNeed - 160) ∗
        (ptsTo sretPtr .full (if ctBs == ctPrime then kGood else kRej) ∗ Q)))
    ?_ ?_
  · refine Entails.trans
      (by dsimp only [saveSlot160]; sep_cancel :
        _ ⊢ saveSlot160 sp1 rb0 ∗
          (CodeAtomLoaded segEpilogue plE ∗ regsOwn rbE ∗ StackBelow sp1 (stackNeed - 160) ∗
            (ptsTo sretPtr .full (if ctBs == ctPrime then kGood else kRej) ∗ Q))) ?_
    exact Entails.trans
      (sepConj_mono_left _ (saveSlot160_to_uninit sp1 rb0))
      (AtomSep.bupd_frame_r _ _)
  have hfree_cs : (StackBelow sp1 (stackNeed - 160) ∗ ptsToUninit sp1 160) = StackBelow rb0.sp stackNeed := by
    have hst := stackBelow_free_uninit (sp := rb0.sp) (rem := stackNeed - 160) (frame := 160) (by omega)
    rwa [show stackNeed - 160 + 160 = stackNeed by omega] at hst
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segEpilogue plE ∗ regsOwn rbE ∗ StackBelow rb0.sp stackNeed ∗
      (ptsTo sretPtr .full (if ctBs == ctPrime then kGood else kRej) ∗ Q))
    (by
      have hord :
          (ptsToUninit sp1 160 ∗
            (CodeAtomLoaded segEpilogue plE ∗ regsOwn rbE ∗ StackBelow sp1 (stackNeed - 160) ∗
              (ptsTo sretPtr .full (if ctBs == ctPrime then kGood else kRej) ∗ Q))) ⊢
          (CodeAtomLoaded segEpilogue plE ∗ regsOwn rbE ∗
            (StackBelow sp1 (stackNeed - 160) ∗ ptsToUninit sp1 160) ∗
            (ptsTo sretPtr .full (if ctBs == ctPrime then kGood else kRej) ∗ Q)) := by sep_perm
      refine Entails.trans hord ?_
      rw [hfree_cs]; exact Entails.rfl) ?_
  subst hrbE
  sym_ret

end SelectIrred

/-! ## 4. 5-Instruction Tail-Call Wrapper (`decapsulateWrapperAtom`, `+0x00 .. +0x14`) -/

/-- `AbiSpec` on `decapsulateNeonAtom` (`rb.x0 = sretPtr, rb.x1 = dkPtr, rb.x2 = ct1Ptr, rb.x3 = ct2Ptr`). -/
@[expose] noncomputable def mlKemDecapsNeonSpec (stackNeed : Nat)
    (dkPtr ct1Ptr ct2Ptr sretPtr : BitVec 64) (dqDk dqCt1 dqCt2 : Dfrac)
    (dkVec : List.Vector (BitVec 8) 2400)
    (ct1Vec : List.Vector (BitVec 8) 960)
    (ct2Vec : List.Vector (BitVec 8) 128) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = dkPtr ∧ rb.x2 = ct1Ptr ∧ rb.x3 = ct2Ptr ∧
      Mlkem768DecapsTerminates dkVec ∧
      dkPtr.toNat + 2400 ≤ 2 ^ 64 ∧ ct1Ptr.toNat + 960 ≤ 2 ^ 64 ∧
      ct2Ptr.toNat + 128 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo dkPtr dqDk dkVec.toList ∗
    ptsTo ct1Ptr dqCt1 ct1Vec.toList ∗
    ptsTo ct2Ptr dqCt2 ct2Vec.toList ∗
    ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsTo dkPtr dqDk dkVec.toList ∗
    ptsTo ct1Ptr dqCt1 ct1Vec.toList ∗
    ptsTo ct2Ptr dqCt2 ct2Vec.toList ∗
    ptsTo sretPtr .full (mlkem768Incremental.decaps dkVec ct1Vec ct2Vec).toList

/-- `AbiSpec` on `decapsulateWrapperAtom` (`rb.x0 = dkPtr, rb.x1 = ct1Ptr, rb.x2 = ct2Ptr, rb.x8 = sretPtr`),
    `rfl`-identical to `Spqr.ChunkedRecvDeps.mlKemDecapsCallSpec mlkem768Incremental`. -/
@[expose] def mlKemDecapsCallSpec (K : CryptoVerification.LibsignalSpqrV1.MlKem) (stackNeed : Nat)
    (dkPtr ct1Ptr ct2Ptr sretPtr : BitVec 64) (dqDk dqCt1 dqCt2 : Dfrac)
    (dkVec : List.Vector (BitVec 8) 2400)
    (ct1Vec : List.Vector (BitVec 8) 960)
    (ct2Vec : List.Vector (BitVec 8) 128) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dkPtr ∧ rb.x1 = ct1Ptr ∧ rb.x2 = ct2Ptr ∧ rb.x8 = sretPtr ∧
      dkPtr.toNat + 2400 ≤ 2 ^ 64 ∧ ct1Ptr.toNat + 960 ≤ 2 ^ 64 ∧
      ct2Ptr.toNat + 128 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo dkPtr dqDk dkVec.toList ∗
    ptsTo ct1Ptr dqCt1 ct1Vec.toList ∗
    ptsTo ct2Ptr dqCt2 ct2Vec.toList ∗
    ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsTo dkPtr dqDk dkVec.toList ∗
    ptsTo ct1Ptr dqCt1 ct1Vec.toList ∗
    ptsTo ct2Ptr dqCt2 ct2Vec.toList ∗
    ptsTo sretPtr .full (K.decaps dkVec ct1Vec ct2Vec).toList

#derive_abi_frames mlKemDecapsCallSpec

/-- Reduces `decapsulateWrapperAtom` (`mov x3, x2; mov x2, x1; mov x1, x0; mov x0, x8; b decapsulateNeonAtom`)
    under `hterm : Mlkem768DecapsTerminates dkVec` to `decapsulateNeonAtom`. -/
theorem decapsulate_wrapper_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (stackNeed : Nat)
    (dkPtr ct1Ptr ct2Ptr sretPtr : BitVec 64) (dqDk dqCt1 dqCt2 : Dfrac)
    (dkVec : List.Vector (BitVec 8) 2400)
    (ct1Vec : List.Vector (BitVec 8) 960)
    (ct2Vec : List.Vector (BitVec 8) 128)
    (hterm : Mlkem768DecapsTerminates dkVec)
    (hneon : AbiCallOk onExit (pl.atomAddr decapsulateNeonAtom.id)
      (Decaps768LoadedCtx pl)
      (mlKemDecapsNeonSpec stackNeed dkPtr ct1Ptr ct2Ptr sretPtr dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec)) :
    AbiCallOk onExit (pl.atomAddr decapsulateWrapperAtom.id)
      (Decaps768LoadedCtx pl)
      (mlKemDecapsCallSpec mlkem768Incremental stackNeed dkPtr ct1Ptr ct2Ptr sretPtr
        dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [mlKemDecapsCallSpec]
  have hcode : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded decapsulateWrapperAtom pl := by
    dsimp only [Decaps768LoadedCtx]; sep_cancel
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = dkPtr ∧ rb.x1 = ct1Ptr ∧ rb.x2 = ct2Ptr ∧ rb.x8 = sretPtr ∧
        dkPtr.toNat + 2400 ≤ 2 ^ 64 ∧ ct1Ptr.toNat + 960 ≤ 2 ^ 64 ∧
        ct2Ptr.toNat + 128 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        (ptsTo dkPtr dqDk dkVec.toList ∗ ptsTo ct1Ptr dqCt1 ct1Vec.toList ∗
          ptsTo ct2Ptr dqCt2 ct2Vec.toList ∗ ptsToUninit sretPtr 32)))
    (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx2, hx8, hdk_b, hct1_b, hct2_b, hsret_b⟩ => ?_
  have hdup :
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        (ptsTo dkPtr dqDk dkVec.toList ∗ ptsTo ct1Ptr dqCt1 ct1Vec.toList ∗
          ptsTo ct2Ptr dqCt2 ct2Vec.toList ∗ ptsToUninit sretPtr 32)) ⊢
      (CodeAtomLoaded decapsulateWrapperAtom pl ∗ Decaps768LoadedCtx pl ∗ regsOwn rb ∗
        StackBelow rb.sp stackNeed ∗
        (ptsTo dkPtr dqDk dkVec.toList ∗ ptsTo ct1Ptr dqCt1 ct1Vec.toList ∗
          ptsTo ct2Ptr dqCt2 ct2Vec.toList ∗ ptsToUninit sretPtr 32)) := by
    conv_lhs => rw [pers_dup (Decaps768LoadedCtx pl)]
    rw [sepConj_assoc]
    exact sepConj_mono_left _ hcode
  refine Reaches.mono_pre hdup ?_
  sym_steps 4
  have hpure_neon :
      rb.x8 = sretPtr ∧ rb.x0 = dkPtr ∧ rb.x1 = ct1Ptr ∧ rb.x2 = ct2Ptr ∧
      Mlkem768DecapsTerminates dkVec ∧
      dkPtr.toNat + 2400 ≤ 2 ^ 64 ∧ ct1Ptr.toNat + 960 ≤ 2 ^ 64 ∧
      ct2Ptr.toNat + 128 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 :=
    ⟨hx8, hx0, hx1, hx2, hterm, hdk_b, hct1_b, hct2_b, hsret_b⟩
  refine Reaches.mono_pre
    (P' := Decaps768LoadedCtx pl ∗
      regsOwn { rb with x0 := rb.x8, x1 := rb.x0, x2 := rb.x1, x3 := rb.x2 } ∗
      StackBelow rb.sp stackNeed ∗
      (mlKemDecapsNeonSpec stackNeed dkPtr ct1Ptr ct2Ptr sretPtr dqDk dqCt1 dqCt2
        dkVec ct1Vec ct2Vec).pre
        { rb with x0 := rb.x8, x1 := rb.x0, x2 := rb.x1, x3 := rb.x2 } ∗ emp)
    (by
      dsimp only [mlKemDecapsNeonSpec]
      rw [eq_true hpure_neon, AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_frame) ?_
  refine step_atom_tail_jump26_conseq
    (atom := decapsulateWrapperAtom) (off := 0x10)
    (r := { offset := 0x10, kind := .jump26, target := .atom decapsulateNeonAtom.id 0, addend := 0 })
    (rb0 := rb)
    (spec := mlKemDecapsNeonSpec stackNeed dkPtr ct1Ptr ct2Ptr sretPtr dqDk dqCt1 dqCt2
      dkVec ct1Vec ct2Vec)
    hcode (by decide) rfl rfl rfl (by decide) (by decide)
    rfl
    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
      x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
      x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
      d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl,
      d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }
    hsp (Nat.le_refl stackNeed)
    (by simpa [LinkPlacement.callTarget, hpl.ven_wrapper, LinkPlacement.targetBase] using hneon)
    fun rb' _ => ?_
  dsimp only [mlKemDecapsNeonSpec]
  sep_frame

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Select
