/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.MlKemV5Decaps768WrapDecomp
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsPure

/-!
# ML-KEM-768 Decapsulation Pipeline Equivalence, Specs, & V5 Wrapper (`Decaps768Select`)

Proves:
1. `mlkem768Decaps_pipeline_eq`: pure equivalence connecting the per-phase polynomial and hash
   outputs of `decapsulateNeonAtom` to `(mlkem768Incremental.decaps dkVec ct1Vec ct2Vec).toList`.
2. `mlKemDecapsNeonSpec` and `mlKemDecapsCallSpec` (`rfl`-identical to
   `Spqr.ChunkedRecvDeps.mlKemDecapsCallSpec mlkem768Incremental`), plus `#derive_abi_frames`.
3. `decapsulate_wrapper_ok` (`decapsulateWrapperAtom`, `+0x00 .. +0x14`): ProofLib V5 proof
   (`mlkemV5Decaps768Wrap_l2`) of the 5-instruction register shuffle
   `(x8, x0, x1, x2) ↦ (x0, x1, x2, x3)` and tail-call to `decapsulateNeonAtom`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Select

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac Entails SepProp
  emp pure_sepConj_elim_left ptsTo ptsToUninit
  sepConj_elim_left sepConj_elim_right
)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement)
open ProofLib.Arm64.V5 (abiCallOk_of_midFn_ext_sret_first Arm64ExtCallee)
open GeneratedLean.VDec.MlKemV5Decaps768WrapDecomp (
  mlkemV5Decaps768Wrap_cc mlkemV5Decaps768Wrap_ccTable mlkemV5Decaps768Wrap_hints
  mlkemV5Decaps768Wrap_l2 mlkemV5Decaps768Wrap_lowerSoundWith
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (sha3_512List shake256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly byteDecodeMod polyAdd polyNtt polyInvNtt
  compressAndEncode decodeAndDecompress samplePolyCbd2 sampleVecCbd2
  sampleNtt sampleMatrixWith vecDotNtt
  indCpaEncryptWith indCpaDecrypt mlkem768DecapsWith mlkem768Incremental
  Mlkem768DecapsTerminates
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  sha3_512List_length compressAndEncode_length mlkem768Incremental_decaps_toList
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsPure (
  take_self_of_len drop_take_subslice
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateWrapperAtom decapsulateNeonAtom
  Decaps768Placement Decaps768LoadedCtx
)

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

/-! ## 2. `AbiSpec` Definitions & V5 5-Instruction Tail-Call Wrapper (`decapsulateWrapperAtom`) -/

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

private theorem ctx_wrapper_code (pl : LinkPlacement) :
    Decaps768LoadedCtx pl ⊢ CodeAtomLoaded decapsulateWrapperAtom pl :=
  sepConj_elim_left _ _

private theorem ctx_wrapper_veneers {pl : LinkPlacement} (hpl : Decaps768Placement pl) :
    Decaps768LoadedCtx pl ⊢ AtomVeneersLoaded decapsulateWrapperAtom pl := by
  refine Entails.trans (by sep_frame : Decaps768LoadedCtx pl ⊢ emp) ?_
  refine atomVeneersLoaded_of_relocs fun r hr _ => ?_
  have hall : decapsulateWrapperAtom.relocs.all (fun x => decide (x.offset = 0x10)) = true := by
    decide +kernel
  rw [of_decide_eq_true (List.all_eq_true.mp hall r hr)]
  exact hpl.ven_wrapper

/-- Reduces `decapsulateWrapperAtom` (`mov x3, x2; mov x2, x1; mov x1, x0; mov x0, x8; b decapsulateNeonAtom`)
    under `hterm : Mlkem768DecapsTerminates dkVec` to `decapsulateNeonAtom` via ProofLib V5
    (`mlkemV5Decaps768Wrap_l2`). -/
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
  refine abiCallOk_of_midFn_ext_sret_first
    (ccTable := mlkemV5Decaps768Wrap_ccTable) (cc := mlkemV5Decaps768Wrap_cc)
    (flavor := .sysv) 1 0 3 mlkemV5Decaps768Wrap_l2
    [ Arm64ExtCallee.ofAbiCallOk 0 1 4 0 (pl.atomAddr decapsulateNeonAtom.id)
        (fun xs => match xs with
          | [sretArg, dkArg, ct1Arg, ct2Arg] =>
              ⌜sretArg = sretPtr ∧ dkArg = dkPtr ∧ ct1Arg = ct1Ptr ∧ ct2Arg = ct2Ptr ∧
                Mlkem768DecapsTerminates dkVec ∧
                dkPtr.toNat + 2400 ≤ 2 ^ 64 ∧ ct1Ptr.toNat + 960 ≤ 2 ^ 64 ∧
                ct2Ptr.toNat + 128 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
              ptsTo dkPtr dqDk dkVec.toList ∗
              ptsTo ct1Ptr dqCt1 ct1Vec.toList ∗
              ptsTo ct2Ptr dqCt2 ct2Vec.toList ∗
              ptsToUninit sretPtr 32
          | _ => ⌜False⌝)
        (fun _ _ =>
          ptsTo dkPtr dqDk dkVec.toList ∗
          ptsTo ct1Ptr dqCt1 ct1Vec.toList ∗
          ptsTo ct2Ptr dqCt2 ct2Vec.toList ∗
          ptsTo sretPtr .full (mlkem768Incremental.decaps dkVec ct1Vec ct2Vec).toList)
        (fun _ => Entails.rfl)
        (fun _ _ => Entails.rfl)
        hneon ]
    stackNeed
    (fun sret xs => match xs with
      | [dkArg, ct1Arg, ct2Arg] =>
          ⌜dkArg = dkPtr ∧ ct1Arg = ct1Ptr ∧ ct2Arg = ct2Ptr ∧ sret = sretPtr ∧
            dkPtr.toNat + 2400 ≤ 2 ^ 64 ∧ ct1Ptr.toNat + 960 ≤ 2 ^ 64 ∧
            ct2Ptr.toNat + 128 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
          ptsTo dkPtr dqDk dkVec.toList ∗
          ptsTo ct1Ptr dqCt1 ct1Vec.toList ∗
          ptsTo ct2Ptr dqCt2 ct2Vec.toList ∗
          ptsToUninit sretPtr 32
      | _ => ⌜False⌝)
    (fun _ _ =>
      ptsTo dkPtr dqDk dkVec.toList ∗
      ptsTo ct1Ptr dqCt1 ct1Vec.toList ∗
      ptsTo ct2Ptr dqCt2 ct2Vec.toList ∗
      ptsTo sretPtr .full (mlkem768Incremental.decaps dkVec ct1Vec ct2Vec).toList)
    (fun _ => Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      Nat.zero_add stackNeed ▸
        mlkemV5Decaps768Wrap_lowerSoundWith onExit pl (Decaps768LoadedCtx pl) envCtx stackNeed
          (fun d => Arm64ExtCallee.stackOf 1 stackNeed _ d.sym)
          (ctx_wrapper_code pl) (ctx_wrapper_veneers hpl)
          (by
            intro d hd
            simp only [mlkemV5Decaps768Wrap_hints, List.mem_singleton] at hd
            subst hd
            simp [Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, mlKemDecapsNeonSpec])
          (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
            intro d hd
            simp only [mlkemV5Decaps768Wrap_hints, List.mem_singleton] at hd
            subst hd
            simp [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
              LinkPlacement.isUndefWeakTarget]
            rfl)))
    (fun sret xs hLen => by
      match xs with
      | [dkArg, ct1Arg, ct2Arg] =>
          refine Entails.trans (sepConj_elim_right _ _) ?_
          refine pure_sepConj_elim_left fun ⟨hdk, hct1, hct2, hsret, hdkB, hct1B, hct2B, hsretB⟩ => ?_
          subst hdk hct1 hct2 hsret
          prog_inline
          intro ab _
          prog_steps_block
          prog_ext_call! => _
          exact sepConj_elim_left _ _)

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Select
