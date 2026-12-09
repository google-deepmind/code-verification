/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
import ProofLib.ABI.V2
import ProofLib.VDec.V2
import ProofLib.IPM
import VerifiedLibraries.MuslRust
import GeneratedLean.VDec.MlkemKeccak2_72_06Decomp
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad

/-!
# Dual-Lane NEON `keccak2<72, 0x06>` (`SHA3-512` on `< 72`-B Inputs) V2 Proof (`KeccakNeon72`)

Proves `0-sorry`, `0-maxHeartbeats` AAPCS64 `AbiCallOk` contracts (`keccak2_72_06_atom_ok` and
`keccak2_72_06_single_atom_ok`) for `keccak2_72_06Atom` on ProofLib V2, discharging the 24-round
`Keccak-f[1600]` loop via pure computational reflection (`wpBlock_keccak24_of_check`)
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac AbiCallOk SepProp SepPersistent Entails emp ptsTo ptsToUninit
  ptsTo_append ptsToUninit_add subPState
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (CallSig CallSpec)
open VDec.IR (AllocaId Val)
open VDec.V2 (CallCfg checkFnCallSpecShape wpBlock wpOps)
open VerifiedLibraries.MuslRust (memcpyAtom memcpy_sym_ok)
open GeneratedLean.VDec.MlkemKeccak2_72_06Decomp (
  mlkemKeccak2_72_06MachCFG mlkemKeccak2_72_06Hints mlkemKeccak2_72_06IR
  mlkemKeccak2_72_06_decompiled
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakZeroState keccakF1600 keccakAbsorb keccakExtractRate sha3_512List unpackLane64
)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs (
  FnV2OkUpper liftFn_sound_liveVen_noNonNull noLiveVen_of_offsets
  memcpyFullCallSpec fnSpecAt_memcpy_full
  ptsTo_to_uninit_exact ptsToU128_to_uninit
  wpOps_load64_slice wpOps_loadD_slice wpOps_loadQ_slice wpOps_loadPairQ_slice
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccak2_72_06Atom keccakRcAtom KeccakNeonPlacement KeccakNeonLoadedCtx
  keccakXorBlock dualLane dualLane_zero
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  keccakSlicePairBytes keccak2_72_06Spec keccak2_72_06SingleSpec
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase (
  umulh_lsr6_eq_zero_of_lt72 keccakLastBlock keccakLastBlock_length
  keccakAbsorbPrefix_zero keccakAbsorb_eq_final sha3_512List_eq_extract8
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute (
  KeccakLoopSpec evalLoopParams evalLoopExitArgs scratchSlot128
  ptsTo_to_scratchSlot128 scratchSlot128_bupd_uninit loopSlotsProp
  checkKeccakLoop wpBlock_keccak24_of_check
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (
  ptsTo_keccakSlicePairBytes padPreLast padPreLast_length
  replicate_split_at pad_pre_strb pad_after_strb_merge pad0_split_last pad0_merge_last
  truncate8_or32_0x80 word128OfBytesLE_replicate_zero word128OfBytesLE_padPreLast_take
  leBytes128_zero_eq leBytes64_zero_eq zero_pad72_merge_v2 wpOps_storeZeroPairQ_uninit
  ptsTo_replicate_zero_merge
  dualLane_keccakXorBlock_ge xor_zip1_dualLane xor_zip2_dualLane xor_ld1_dualLane
  squeeze64_s0_merge_v2 squeeze64_s1_merge_v2 single_of_dual_72_06
)

/-! ## 1. Pure Arithmetic, Spec, & 24-Round Reflection Check -/

private def spec72 : KeccakLoopSpec := {
  params := [.lane 18, .lane 7, .lane 11, .lane 16, .lane 9, .lane 14, .lane 19, .lane 5,
             .lane 0, .lane 12, .lane 17, .lane 13, .lane 10, .lane 15, .lane 23, .lane 24,
             .rcBase, .rcOff, .lane 20, .lane 21, .lane 8, .lane 22, .pass 0, .pass 1, .pass 2]
  slots := [(176#64, none), (192#64, some 1), (208#64, some 6), (224#64, some 2),
            (240#64, none), (256#64, none), (272#64, none), (288#64, none),
            (304#64, some 3), (320#64, none), (336#64, none), (352#64, none),
            (368#64, none), (384#64, some 4)]
  exitArgs := [.lane 0, .lane 5, .pass 0, .lane 7, .pass 1, .pass 2]
}

private theorem spec72_check :
    checkKeccakLoop mlkemKeccak2_72_06IR 4 5 spec72 = true := by
  decide +kernel

private theorem keccak72_chkShape :
    checkFnCallSpecShape mlkemKeccak2_72_06MachCFG mlkemKeccak2_72_06Hints mlkemKeccak2_72_06IR
      (CallSig.c 3 1 720).argLocs (CallSig.c 3 1 720).retLocs = true := by
  decide +kernel

private theorem umulh_lsr6_eq_zero {len : Nat} (hlen : len < 72) :
    ((((BitVec.ofNat 64 len).zeroExtend 128 *
        (((((0xe38f#64 &&& 0xffffffff0000ffff#64) ||| 0x8e380000#64) &&& 0xffff0000ffffffff#64) |||
          0x38e300000000#64) &&& 0xffffffffffff#64 ||| 0xe38e000000000000#64).zeroExtend 128) >>> 64).truncate 64) >>> 6 =
      0#64 := by
  have hc :
      (((((0xe38f#64 &&& 0xffffffff0000ffff#64) ||| 0x8e380000#64) &&& 0xffff0000ffffffff#64) |||
        0x38e300000000#64) &&& 0xffffffffffff#64 ||| 0xe38e000000000000#64) = 0xe38e38e38e38e38f#64 := by
    decide
  rw [hc]
  exact umulh_lsr6_eq_zero_of_lt72 hlen

private theorem condHolds_CC_lt72 {len : Nat} (hlen : len < 72) :
    Arm64.ConditionHolds .CC (subPState (BitVec.ofNat 64 len) 0x48#64) = true := by
  simp only [Arm64.ConditionHolds, AtomSep.subPState_c, Bool.not_eq_true',
    decide_eq_false_iff_not, BitVec.le_def]
  have h1 : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h2 : (0x48#64 : BitVec 64).toNat = 72 := rfl
  omega

private theorem condHolds_HI_self (x : BitVec 64) :
    Arm64.ConditionHolds .HI (subPState x x) = false := by
  simp [Arm64.ConditionHolds, AtomSep.subPState_z]

private theorem extract_sha3_512_eq {msg : List (BitVec 8)} (hlt : msg.length < 72) :
    (keccakExtractRate 9 (keccakF1600 (keccakXorBlock 9 keccakZeroState (keccakLastBlock 72 0x06#8 msg)))).take 64 =
      sha3_512List msg := by
  have hdiv : msg.length / 72 = 0 := Nat.div_eq_of_lt hlt
  have habs : keccakF1600 (keccakXorBlock 9 keccakZeroState (keccakLastBlock 72 0x06#8 msg)) =
      keccakAbsorb 9 0x06#8 msg := by
    rw [keccakAbsorb_eq_final (rateLanes := 9) (by decide) 0x06#8 msg,
      show 8 * 9 = 72 from rfl, hdiv, keccakAbsorbPrefix_zero]
  rw [habs, sha3_512List_eq_extract8]
  unfold keccakExtractRate
  have hsplit : List.range 9 = List.range 8 ++ [8] := by decide
  rw [hsplit, List.map_append, List.flatten_append]
  set pfx := ((List.range 8).map fun idx => unpackLane64 ((keccakAbsorb 9 0x06#8 msg).getD idx 0#64)).flatten
  have hpfx : pfx.length = 64 := by
    simp [pfx, List.length_flatten, List.map_map, Function.comp_def,
      show ∀ w : BitVec 64, (unpackLane64 w).length = 8 from fun _ => rfl]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-! ## 2. Stack Splitting, Merging, & Reclamation Lemmas -/

private theorem split_uninit_560 (ab0 : BitVec 64) :
    ptsToUninit ab0 560 =
      (ptsToUninit ab0 288 ∗
       ptsToUninit (ab0 + 288#64) 16 ∗
       ptsToUninit (ab0 + 304#64) 96 ∗
       ptsToUninit (ab0 + 400#64) 72 ∗
       ptsToUninit (ab0 + 472#64) 8 ∗
       ptsToUninit (ab0 + 480#64) 72 ∗
       ptsToUninit (ab0 + 552#64) 8) := by
  rw [show (560 : Nat) = 288 + (16 + (96 + (72 + (8 + (72 + 8))))) from rfl]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add]

private theorem merge_uninit_560 (ab0 : BitVec 64) :
    (ptsToUninit ab0 176 ∗
     ptsToUninit (ab0 + 176#64) 224 ∗
     ptsToUninit (ab0 + 400#64) 160) =
    ptsToUninit ab0 560 := by
  rw [show (560 : Nat) = 176 + (224 + 160) from rfl]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add]

private theorem merge_uninit_160 (ab0 : BitVec 64) :
    (ptsToUninit (ab0 + 400#64) 72 ∗
     ptsToUninit (ab0 + 472#64) 8 ∗
     ptsToUninit (ab0 + 480#64) 72 ∗
     ptsToUninit (ab0 + 552#64) 8) =
    ptsToUninit (ab0 + 400#64) 160 := by
  rw [show (160 : Nat) = 72 + (8 + (72 + 8)) from rfl]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add]

private theorem split_uninit_72 (pad : BitVec 64) :
    ptsToUninit pad 72 =
      (ptsToUninit pad 32 ∗ ptsToUninit (pad + 32#64) 32 ∗ ptsToUninit (pad + 64#64) 8) := by
  rw [show (72 : Nat) = 32 + (32 + 8) from rfl]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add]

private theorem merge_zero_72 (pad : BitVec 64) :
    (ptsTo pad .full (List.replicate 32 0#8) ∗
     ptsTo (pad + 32#64) .full (List.replicate 32 0#8) ∗
     ptsTo (pad + 64#64) .full (List.replicate 8 0#8)) =
    ptsTo pad .full (List.replicate 72 0#8) := by
  rw [← AtomSep.sepConj_assoc,
    ptsTo_replicate_zero_merge pad (n := 32) (m := 32) (by decide),
    ptsTo_replicate_zero_merge pad (n := 64) (m := 8) (by decide)]

private theorem split_uninit_64 (out : BitVec 64) :
    ptsToUninit out 64 = (ptsToUninit out 32 ∗ ptsToUninit (out + 32#64) 32) := by
  conv => lhs; rw [show (64 : Nat) = 32 + 32 from rfl]
  rw [ptsToUninit_add (by decide)]

private theorem split_uninit_288 (ab0 : BitVec 64) :
    ptsToUninit ab0 288 =
      (ptsToUninit ab0 32 ∗ ptsToUninit (ab0 + 32#64) 16 ∗ ptsToUninit (ab0 + 48#64) 32 ∗
       ptsToUninit (ab0 + 80#64) 32 ∗ ptsToUninit (ab0 + 112#64) 32 ∗ ptsToUninit (ab0 + 144#64) 32 ∗
       ptsToUninit (ab0 + 176#64) 16 ∗ ptsToUninit (ab0 + 192#64) 16 ∗ ptsToUninit (ab0 + 208#64) 16 ∗
       ptsToUninit (ab0 + 224#64) 16 ∗ ptsToUninit (ab0 + 240#64) 16 ∗ ptsToUninit (ab0 + 256#64) 32) := by
  rw [show (288 : Nat) = 32 + (16 + (32 + (32 + (32 + (32 + (16 + (16 + (16 + (16 + (16 + 32)))))))))) from rfl]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add]

private theorem split_uninit_96 (ab0 : BitVec 64) :
    ptsToUninit (ab0 + 304#64) 96 =
      (ptsToUninit (ab0 + 304#64) 16 ∗ ptsToUninit (ab0 + 320#64) 32 ∗
       ptsToUninit (ab0 + 352#64) 16 ∗ ptsToUninit (ab0 + 368#64) 16 ∗
       ptsToUninit (ab0 + 384#64) 16) := by
  rw [show (96 : Nat) = 16 + (32 + (16 + (16 + 16))) from rfl]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add]

private theorem merge_zero_176_16s (ab0 : BitVec 64) :
    (ptsTo ab0 .full (leBytes128 0#128) ∗
     ptsTo (ab0 + 16#64) .full (leBytes128 0#128) ∗
     ptsTo (ab0 + 32#64) .full (leBytes128 0#128) ∗
     ptsTo (ab0 + 48#64) .full (leBytes128 0#128) ∗
     ptsTo (ab0 + 64#64) .full (leBytes128 0#128) ∗
     ptsTo (ab0 + 80#64) .full (leBytes128 0#128) ∗
     ptsTo (ab0 + 96#64) .full (leBytes128 0#128) ∗
     ptsTo (ab0 + 112#64) .full (leBytes128 0#128) ∗
     ptsTo (ab0 + 128#64) .full (leBytes128 0#128) ∗
     ptsTo (ab0 + 144#64) .full (leBytes128 0#128) ∗
     ptsTo (ab0 + 160#64) .full (leBytes128 0#128)) =
    ptsTo ab0 .full (List.replicate 176 0#8) := by
  simp only [leBytes128_zero_eq]
  rw [← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc,
    ← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc,
    ← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc]
  rw [ptsTo_replicate_zero_merge ab0 (n := 16) (m := 16) (by decide),
    ptsTo_replicate_zero_merge ab0 (n := 32) (m := 16) (by decide),
    ptsTo_replicate_zero_merge ab0 (n := 48) (m := 16) (by decide),
    ptsTo_replicate_zero_merge ab0 (n := 64) (m := 16) (by decide),
    ptsTo_replicate_zero_merge ab0 (n := 80) (m := 16) (by decide),
    ptsTo_replicate_zero_merge ab0 (n := 96) (m := 16) (by decide),
    ptsTo_replicate_zero_merge ab0 (n := 112) (m := 16) (by decide),
    ptsTo_replicate_zero_merge ab0 (n := 128) (m := 16) (by decide),
    ptsTo_replicate_zero_merge ab0 (n := 144) (m := 16) (by decide),
    ptsTo_replicate_zero_merge ab0 (n := 160) (m := 16) (by decide)]

private theorem merge_zero_224_16s (ab0 : BitVec 64) :
    (ptsTo (ab0 + 176#64) .full (leBytes128 0#128) ∗
     ptsTo (ab0 + 192#64) .full (leBytes128 0#128) ∗
     ptsTo (ab0 + 208#64) .full (leBytes128 0#128) ∗
     ptsTo (ab0 + 224#64) .full (leBytes128 0#128) ∗
     ptsTo (ab0 + 240#64) .full (leBytes128 0#128) ∗
     ptsTo (ab0 + 256#64) .full (leBytes128 0#128) ∗
     ptsTo (ab0 + 272#64) .full (leBytes128 0#128) ∗
     ptsTo (ab0 + 288#64) .full (List.replicate 16 0#8) ∗
     ptsTo (ab0 + 304#64) .full (leBytes128 0#128) ∗
     ptsTo (ab0 + 320#64) .full (leBytes128 0#128) ∗
     ptsTo (ab0 + 336#64) .full (leBytes128 0#128) ∗
     ptsTo (ab0 + 352#64) .full (leBytes128 0#128) ∗
     ptsTo (ab0 + 368#64) .full (leBytes128 0#128) ∗
     ptsTo (ab0 + 384#64) .full (leBytes128 0#128)) =
    ptsTo (ab0 + 176#64) .full (List.replicate 224 0#8) := by
  simp only [leBytes128_zero_eq]
  have h1 : ∀ k : Nat, ab0 + BitVec.ofNat 64 (176 + k) = (ab0 + 176#64) + BitVec.ofNat 64 k := by
    intro k; simp only [AtomSep.atomAddr_add_off_add]
  rw [← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc,
    ← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc,
    ← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc,
    ← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc]
  rw [show ab0 + 192#64 = (ab0 + 176#64) + 16#64 from h1 16,
    ptsTo_replicate_zero_merge (ab0 + 176#64) (n := 16) (m := 16) (by decide),
    show ab0 + 208#64 = (ab0 + 176#64) + 32#64 from h1 32,
    ptsTo_replicate_zero_merge (ab0 + 176#64) (n := 32) (m := 16) (by decide),
    show ab0 + 224#64 = (ab0 + 176#64) + 48#64 from h1 48,
    ptsTo_replicate_zero_merge (ab0 + 176#64) (n := 48) (m := 16) (by decide),
    show ab0 + 240#64 = (ab0 + 176#64) + 64#64 from h1 64,
    ptsTo_replicate_zero_merge (ab0 + 176#64) (n := 64) (m := 16) (by decide),
    show ab0 + 256#64 = (ab0 + 176#64) + 80#64 from h1 80,
    ptsTo_replicate_zero_merge (ab0 + 176#64) (n := 80) (m := 16) (by decide),
    show ab0 + 272#64 = (ab0 + 176#64) + 96#64 from h1 96,
    ptsTo_replicate_zero_merge (ab0 + 176#64) (n := 96) (m := 16) (by decide),
    show ab0 + 288#64 = (ab0 + 176#64) + 112#64 from h1 112,
    ptsTo_replicate_zero_merge (ab0 + 176#64) (n := 112) (m := 16) (by decide),
    show ab0 + 304#64 = (ab0 + 176#64) + 128#64 from h1 128,
    ptsTo_replicate_zero_merge (ab0 + 176#64) (n := 128) (m := 16) (by decide),
    show ab0 + 320#64 = (ab0 + 176#64) + 144#64 from h1 144,
    ptsTo_replicate_zero_merge (ab0 + 176#64) (n := 144) (m := 16) (by decide),
    show ab0 + 336#64 = (ab0 + 176#64) + 160#64 from h1 160,
    ptsTo_replicate_zero_merge (ab0 + 176#64) (n := 160) (m := 16) (by decide),
    show ab0 + 352#64 = (ab0 + 176#64) + 176#64 from h1 176,
    ptsTo_replicate_zero_merge (ab0 + 176#64) (n := 176) (m := 16) (by decide),
    show ab0 + 368#64 = (ab0 + 176#64) + 192#64 from h1 192,
    ptsTo_replicate_zero_merge (ab0 + 176#64) (n := 192) (m := 16) (by decide),
    show ab0 + 384#64 = (ab0 + 176#64) + 208#64 from h1 208,
    ptsTo_replicate_zero_merge (ab0 + 176#64) (n := 208) (m := 16) (by decide)]

private theorem split_zero_224_for_b3 (ab0 : BitVec 64) :
    ptsTo (ab0 + 176#64) .full (List.replicate 224 0#8) =
      (ptsTo (ab0 + 176#64) .full (leBytes128 0#128) ∗
       ptsTo (ab0 + 192#64) .full (leBytes128 0#128) ∗
       ptsTo (ab0 + 208#64) .full (leBytes128 0#128) ∗
       ptsTo (ab0 + 224#64) .full (leBytes128 0#128) ∗
       ptsTo (ab0 + 240#64) .full (List.replicate 64 0#8) ∗
       ptsTo (ab0 + 304#64) .full (leBytes128 0#128) ∗
       ptsTo (ab0 + 320#64) .full (List.replicate 64 0#8) ∗
       ptsTo (ab0 + 384#64) .full (leBytes128 0#128)) := by
  simp only [leBytes128_zero_eq]
  have h1 : ∀ k : Nat, ab0 + BitVec.ofNat 64 (176 + k) = (ab0 + 176#64) + BitVec.ofNat 64 k := by
    intro k; simp only [AtomSep.atomAddr_add_off_add]
  symm
  rw [← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc,
    ← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc]
  rw [show ab0 + 192#64 = (ab0 + 176#64) + 16#64 from h1 16,
    ptsTo_replicate_zero_merge (ab0 + 176#64) (n := 16) (m := 16) (by decide),
    show ab0 + 208#64 = (ab0 + 176#64) + 32#64 from h1 32,
    ptsTo_replicate_zero_merge (ab0 + 176#64) (n := 32) (m := 16) (by decide),
    show ab0 + 224#64 = (ab0 + 176#64) + 48#64 from h1 48,
    ptsTo_replicate_zero_merge (ab0 + 176#64) (n := 48) (m := 16) (by decide),
    show ab0 + 240#64 = (ab0 + 176#64) + 64#64 from h1 64,
    ptsTo_replicate_zero_merge (ab0 + 176#64) (n := 64) (m := 64) (by decide),
    show ab0 + 304#64 = (ab0 + 176#64) + 128#64 from h1 128,
    ptsTo_replicate_zero_merge (ab0 + 176#64) (n := 128) (m := 16) (by decide),
    show ab0 + 320#64 = (ab0 + 176#64) + 144#64 from h1 144,
    ptsTo_replicate_zero_merge (ab0 + 176#64) (n := 144) (m := 64) (by decide),
    show ab0 + 384#64 = (ab0 + 176#64) + 208#64 from h1 208,
    ptsTo_replicate_zero_merge (ab0 + 176#64) (n := 208) (m := 16) (by decide)]

private theorem zero16_to_scratchSlot128 (addr : BitVec 64) :
    ptsTo addr .full (List.replicate 16 0#8) ⊢ scratchSlot128 addr := by
  have hz16 : List.replicate 16 (0#8 : BitVec 8) = leBytes128 0#128 := by decide
  rw [hz16]; exact ptsTo_to_scratchSlot128 addr 0#128

private theorem zero64_to_4scratch (base : BitVec 64) :
    ptsTo base .full (List.replicate 64 0#8) ⊢
      (scratchSlot128 base ∗ scratchSlot128 (base + 16#64) ∗
       scratchSlot128 (base + 32#64) ∗ scratchSlot128 (base + 48#64)) := by
  have hsp : ptsTo base .full (List.replicate 64 0#8) =
      (ptsTo base .full (List.replicate 16 0#8) ∗
       ptsTo (base + 16#64) .full (List.replicate 16 0#8) ∗
       ptsTo (base + 32#64) .full (List.replicate 16 0#8) ∗
       ptsTo (base + 48#64) .full (List.replicate 16 0#8)) := by
    symm
    rw [← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc,
      ptsTo_replicate_zero_merge base (n := 16) (m := 16) (by decide),
      ptsTo_replicate_zero_merge base (n := 32) (m := 16) (by decide),
      ptsTo_replicate_zero_merge base (n := 48) (m := 16) (by decide)]
  rw [hsp]
  exact AtomSep.sepConj_mono (zero16_to_scratchSlot128 _)
    (AtomSep.sepConj_mono (zero16_to_scratchSlot128 _)
      (AtomSep.sepConj_mono (zero16_to_scratchSlot128 _) (zero16_to_scratchSlot128 _)))

private theorem b3_slots_to_loopSlots72 (ab0 : BitVec 64) (s0 s1 : KeccakState) :
    (ptsTo (ab0 + 176#64) .full (leBytes128 0#128) ∗
     ptsTo (ab0 + 192#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
     ptsTo (ab0 + 208#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
     ptsTo (ab0 + 224#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
     ptsTo (ab0 + 240#64) .full (List.replicate 64 0#8) ∗
     ptsTo (ab0 + 304#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
     ptsTo (ab0 + 320#64) .full (List.replicate 64 0#8) ∗
     ptsTo (ab0 + 384#64) .full (leBytes128 (dualLane s0 s1 4))) ⊢
    loopSlotsProp ab0 s0 s1 spec72.slots := by
  iStart as [h176 h192 h208 h224 h240 h304 h320 h384]
  have h240e := zero64_to_4scratch (ab0 + 240#64)
  simp only [AtomSep.atomAddr_add_off_add] at h240e
  have h320e := zero64_to_4scratch (ab0 + 320#64)
  simp only [AtomSep.atomAddr_add_off_add] at h320e
  iDestruct (ptsTo_to_scratchSlot128 _ 0#128) with [h176] as hs176
  iDestruct (h240e) with [h240] as [hs240 hs256 hs272 hs288]
  iDestruct (h320e) with [h320] as [hs320 hs336 hs352 hs368]
  dsimp only [spec72, loopSlotsProp]
  iFrame

private theorem loopSlots72_bupd_uninit (ab0 : BitVec 64) (s0 s1 : KeccakState) :
    loopSlotsProp ab0 s0 s1 spec72.slots ⊢ |==> ptsToUninit (ab0 + 176#64) 224 := by
  dsimp only [spec72, loopSlotsProp]
  iStart as [s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' s12' s13' _hemp]
  iMod (scratchSlot128_bupd_uninit _) with [s0'] as u0
  iMod (ptsToU128_to_uninit _ _) with [s1'] as u1
  iMod (ptsToU128_to_uninit _ _) with [s2'] as u2
  iMod (ptsToU128_to_uninit _ _) with [s3'] as u3
  iMod (scratchSlot128_bupd_uninit _) with [s4'] as u4
  iMod (scratchSlot128_bupd_uninit _) with [s5'] as u5
  iMod (scratchSlot128_bupd_uninit _) with [s6'] as u6
  iMod (scratchSlot128_bupd_uninit _) with [s7'] as u7
  iMod (ptsToU128_to_uninit _ _) with [s8'] as u8
  iMod (scratchSlot128_bupd_uninit _) with [s9'] as u9
  iMod (scratchSlot128_bupd_uninit _) with [s10'] as u10
  iMod (scratchSlot128_bupd_uninit _) with [s11'] as u11
  iMod (scratchSlot128_bupd_uninit _) with [s12'] as u12
  iMod (ptsToU128_to_uninit _ _) with [s13'] as u13
  iModIntro
  have hmerge :
      ptsToUninit (ab0 + 176#64) 224 =
        (ptsToUninit (ab0 + 176#64) 16 ∗ ptsToUninit (ab0 + 192#64) 16 ∗
         ptsToUninit (ab0 + 208#64) 16 ∗ ptsToUninit (ab0 + 224#64) 16 ∗
         ptsToUninit (ab0 + 240#64) 16 ∗ ptsToUninit (ab0 + 256#64) 16 ∗
         ptsToUninit (ab0 + 272#64) 16 ∗ ptsToUninit (ab0 + 288#64) 16 ∗
         ptsToUninit (ab0 + 304#64) 16 ∗ ptsToUninit (ab0 + 320#64) 16 ∗
         ptsToUninit (ab0 + 336#64) 16 ∗ ptsToUninit (ab0 + 352#64) 16 ∗
         ptsToUninit (ab0 + 368#64) 16 ∗ ptsToUninit (ab0 + 384#64) 16) := by
    rw [show (224 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + 16)))))))))))) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [AtomSep.atomAddr_add_off_add]
  rw [hmerge]; iFrame

/-! ## 3. Staged Wand-Continuation Block Proofs (`B2`, `B3`, `B5`) -/

private theorem keccak72_b2_zero_state {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {dqDesc : Dfrac} {desc p0 rcBase out0 out1 : BitVec 64}
    {len0 : Nat} {opsRest : List VDec.IR.Op} {K : List Val → SepProp}
    (hlen0 : len0 < 72) :
    (ptsTo desc dqDesc (leBytes64 p0) ∗
     ptsToUninit (ab 0) 288 ∗
     ptsTo (ab 0 + 288#64) .full (List.replicate 16 0#8) ∗
     ptsToUninit (ab 0 + 304#64) 96 ∗
     ptsToUninit (ab 0 + 400#64) 72 ∗
     ((ptsTo desc dqDesc (leBytes64 p0) ∗
       ptsTo (ab 0) .full (List.replicate 176 0#8) ∗
       ptsTo (ab 0 + 176#64) .full (List.replicate 224 0#8) ∗
       ptsTo (ab 0 + 400#64) .full (List.replicate 72 0#8)) -∗
      wpOps onExit cfg ab opsRest
        (.i64 (ab 0 + 432#64) :: .i64 (ab 0 + 400#64) :: .i64 0#64 :: .i64 (ab 0 + 464#64) ::
         .i64 (ab 0 + 0x160#64) :: .i64 0x160#64 :: .i64 (ab 0) :: .i64 (ab 0 + 368#64) ::
         .i64 (ab 0 + 0xf0#64) :: .i64 0xf0#64 :: .i64 (ab 0) ::
         .i64 (ab 0 + 0xb0#64) :: .i64 0xb0#64 :: .i64 (ab 0) ::
         .i64 (ab 0 + 0x140#64) :: .i64 0x140#64 :: .i64 (ab 0) ::
         .i64 (ab 0 + 0xd0#64) :: .i64 0xd0#64 :: .i64 (ab 0) ::
         .i64 (ab 0 + 0x100#64) :: .i64 0x100#64 :: .i64 (ab 0) ::
         .i64 (ab 0 + 0x90#64) :: .i64 0x90#64 :: .i64 (ab 0) ::
         .i64 (ab 0 + 0x70#64) :: .i64 0x70#64 :: .i64 (ab 0) ::
         .i64 (ab 0 + 0x50#64) :: .i64 0x50#64 :: .i64 (ab 0) ::
         .i64 (ab 0 + 0x30#64) :: .i64 0x30#64 :: .i64 (ab 0) ::
         .i64 (ab 0 + 384#64) :: .i64 (BitVec.ofNat 64 len0) ::
         .i64 (ab 0 + 0x20#64) :: .i64 0x20#64 :: .i64 (ab 0) ::
         .i64 (ab 0 + 0x130#64) :: .i64 0x130#64 :: .i64 (ab 0) ::
         .i64 (BitVec.ofNat 64 len0) :: .i64 p0 :: .i64 (ab 0 + 0xe0#64) :: .i64 0xe0#64 ::
         .i64 (ab 0) :: .i64 (ab 0) :: .i64 p0 :: .i64 0#64 ::
         .i64 (ab 0 + 0xc0#64) :: .i64 0xc0#64 :: .i64 (ab 0) ::
         .v128 0#128 :: .i64 0#64 :: .i64 0#64 ::
         [.i64 out1, .i64 out0, .i64 rcBase,
          .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128,
          .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128,
          .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128,
          .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128,
          .i64 (BitVec.ofNat 64 len0), .v128 0#128, .v128 0#128, .v128 0#128,
          .i64 desc, .v128 0#128, .i64 0#64]) K)) ⊢
    wpOps onExit cfg ab
      (GeneratedLean.VDec.MlkemKeccak2_72_06Decomp.mlkemKeccak2_72_06_ir_2.ops.take 77 ++ opsRest)
      [.i64 out1, .i64 out0, .i64 rcBase,
       .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128,
       .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128,
       .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128,
       .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128,
       .i64 (BitVec.ofNat 64 len0), .v128 0#128, .v128 0#128, .v128 0#128,
       .i64 desc, .v128 0#128, .i64 0#64] K := by
  have _ := hlen0
  iStart as [hd0 hu288 hz288 hu96 hupad0 hcont]
  iDestruct (Entails.of_eq (split_uninit_288 (ab 0))) with [hu288] as
    [u0 u32 u48 u80 u112 u144 u176 u192 u208 u224 u240 u256]
  iDestruct (Entails.of_eq (split_uninit_96 (ab 0))) with [hu96] as [u304 u320 u352 u368 u384]
  have hsp72 := split_uninit_72 (ab 0 + 400#64)
  simp only [AtomSep.atomAddr_add_off_add] at hsp72
  iDestruct (Entails.of_eq hsp72) with [hupad0] as [up0 up32 up64]
  dsimp only [GeneratedLean.VDec.MlkemKeccak2_72_06Decomp.mlkemKeccak2_72_06_ir_2, List.take, List.cons_append, List.nil_append]
  wp_steps
  have hz0_shl : (0#64 : BitVec 64) <<< 3 = 0#64 := rfl
  simp only [hz0_shl, BitVec.add_zero, BitVec.sub_zero]
  iApply hcont
  rw [← merge_zero_176_16s (ab 0), ← merge_zero_224_16s (ab 0), ← zero_pad72_merge_v2 (ab 0 + 400#64)]
  simp only [AtomSep.atomAddr_add_off_add]
  iFrame

private theorem keccak72_b3_xor_state {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {rcBase out0 out1 : BitVec 64}
    {msg0 msg1 : List (BitVec 8)}
    {desc : BitVec 64} {len0 : Nat} {p1 : BitVec 64}
    {post tailPost : List Val → SepProp}
    (hlt1 : msg1.length < 72) :
    let blk0 := keccakLastBlock 72 0x06#8 msg0
    let blk1 := keccakLastBlock 72 0x06#8 msg1
    let s0' := keccakXorBlock 9 keccakZeroState blk0
    let s1' := keccakXorBlock 9 keccakZeroState blk1
    let pad1Pre := padPreLast 72 0x06#8 msg1
    (ptsTo (ab 0) .full (List.replicate 176 0#8) ∗
     ptsTo (ab 0 + 176#64) .full (List.replicate 224 0#8) ∗
     ptsTo (ab 0 + 400#64) .full blk0 ∗
     ptsTo (ab 0 + 480#64) .full (pad1Pre.take 71) ∗
     ptsTo (ab 0 + 551#64) .full [pad1Pre.getD 71 0#8] ∗
     ((ptsTo (ab 0) .full (List.replicate 176 0#8) ∗
       loopSlotsProp (ab 0) s0' s1' spec72.slots ∗
       ptsTo (ab 0 + 400#64) .full blk0 ∗
       ptsTo (ab 0 + 480#64) .full blk1) -∗
      wpBlock onExit cfg mlkemKeccak2_72_06IR ab post 4
        (evalLoopParams s0' s1' rcBase 0#64 [.i64 out0, .i64 out1, .i64 (ab 0 + 480#64)] spec72.params)
        tailPost)) ⊢
    wpOps onExit cfg ab
      (GeneratedLean.VDec.MlkemKeccak2_72_06Decomp.mlkemKeccak2_72_06_ir_3.ops.drop 13)
      [.i64 (ab 0 + 400#64), .i32 (BitVec.truncate 32 6#64),
       .i64 (ab 0 + BitVec.ofNat 64 (480 + len0)), .i64 (ab 0 + 480#64),
       .i64 (ab 0 + 480#64), .i64 (ab 0 + 480#64), .i64 p1, .i64 (BitVec.ofNat 64 len0),
       .i64 0#64, .i64 p1, .i64 (desc + 0x10#64), .i64 0x10#64,
       .i64 out1, .i64 out0, .i64 rcBase, .i64 6#64, .i64 0#64, .i64 (BitVec.ofNat 64 len0), .i64 desc]
      (fun env => VDec.V2.wpTerm onExit cfg
        (fun bid args => wpBlock onExit cfg mlkemKeccak2_72_06IR ab post bid args tailPost) post
        GeneratedLean.VDec.MlkemKeccak2_72_06Decomp.mlkemKeccak2_72_06_ir_3.term env
        mlkemKeccak2_72_06IR.allocas ab tailPost) := by
  dsimp only
  set blk0 := keccakLastBlock 72 0x06#8 msg0
  set blk1 := keccakLastBlock 72 0x06#8 msg1
  set s0' := keccakXorBlock 9 keccakZeroState blk0
  set s1' := keccakXorBlock 9 keccakZeroState blk1
  set pad1Pre := padPreLast 72 0x06#8 msg1
  have hblk0_len : blk0.length = 72 := keccakLastBlock_length 72 0x06#8 msg0
  have hblk1_len : blk1.length = 72 := keccakLastBlock_length 72 0x06#8 msg1
  have hpad1_len : (pad1Pre.take 71).length = 71 := by
    have h1 := padPreLast_length (rateBytes := 72) 0x06#8 msg1 hlt1
    simp [pad1Pre, h1]
  have hdrop1 : msg1.drop ((msg1.length / 72) * 72) = msg1 := by
    rw [Nat.div_eq_of_lt hlt1]; simp
  have hp1_w : ∀ off : Nat, off + 16 ≤ 71 →
      word128OfBytesLE (pad1Pre.take 71) off = word128OfBytesLE blk1 off := fun off hoff => by
    have h := word128OfBytesLE_padPreLast_take (rateBytes := 72) (by decide) (ds := 0x06#8)
      (by decide) msg1 hoff
    simpa [pad1Pre, blk1, hdrop1] using h
  iStart as [hz176 hz224 hpad0 hpad1T hpad1B hcont]
  iDestruct (Entails.of_eq (split_zero_224_for_b3 (ab 0))) with [hz224] as
    [z176 z192 z208 z224 z240 z304 z320 z384]
  dsimp only [GeneratedLean.VDec.MlkemKeccak2_72_06Decomp.mlkemKeccak2_72_06_ir_3, List.drop]
  -- %19..%20: loadPairQ ab+400 (blk0, 0)
  iApply (wpOps_loadPairQ_slice (base := ab 0 + 400#64) (dq := .full) (bs := blk0) (off := 0) (by simp) (by omega) (by omega))
  iSplitL [hpad0]; · iExact hpad0
  iIntros hpad0; wp_steps
  -- %21..%23: loadPairQ ab+480 (pad1Pre.take 71, 0)
  iApply (wpOps_loadPairQ_slice (base := ab 0 + 480#64) (dq := .full) (bs := pad1Pre.take 71) (off := 0) (by simp) (by omega) (by omega))
  iSplitL [hpad1T]; · iExact hpad1T
  iIntros hpad1T
  rw [hp1_w 0 (by decide), hp1_w 16 (by decide)]
  -- %24..%25: load .B8 ab+551; %26..%27: loadD ab+464 (blk0, 64)
  wp_steps
  iApply (wpOps_loadD_slice (base := ab 0 + 400#64) (dq := .full) (bs := blk0) (off := 64) (by simp [AtomSep.atomAddr_add_off_add]) (by omega) (by omega))
  iSplitL [hpad0]; · iExact hpad0
  iIntros hpad0; wp_steps
  -- %31: loadQ ab+320 (z320, 0)
  iApply (wpOps_loadQ_slice (base := ab 0 + 320#64) (dq := .full) (bs := List.replicate 64 0#8) (off := 0) (by simp) (by simp) (by simp))
  iSplitL [z320]; · iExact z320
  iIntros z320; rw [word128OfBytesLE_replicate_zero]; wp_steps
  -- %35: loadQ ab+288 (z240, 48)
  iApply (wpOps_loadQ_slice (base := ab 0 + 240#64) (dq := .full) (bs := List.replicate 64 0#8) (off := 48) (by simp [AtomSep.atomAddr_add_off_add]) (by simp) (by simp))
  iSplitL [z240]; · iExact z240
  iIntros z240; rw [word128OfBytesLE_replicate_zero]; wp_steps
  -- %38..%40: loadPairQ ab+512 (pad1Pre.take 71, 32)
  iApply (wpOps_loadPairQ_slice (base := ab 0 + 480#64) (dq := .full) (bs := pad1Pre.take 71) (off := 32) (by simp [AtomSep.atomAddr_add_off_add]) (by omega) (by omega))
  iSplitL [hpad1T]; · iExact hpad1T
  iIntros hpad1T
  rw [hp1_w 32 (by decide), hp1_w 48 (by decide)]
  wp_steps
  -- %44..%46: loadPairQ ab+432 (blk0, 32)
  iApply (wpOps_loadPairQ_slice (base := ab 0 + 400#64) (dq := .full) (bs := blk0) (off := 32) (by simp [AtomSep.atomAddr_add_off_add]) (by omega) (by omega))
  iSplitL [hpad0]; · iExact hpad0
  iIntros hpad0
  -- %47..%48: zip2 + store .B8 ab+551 (merge pad1 -> blk1!)
  wp_steps
  rw [truncate8_or32_0x80]
  have hm1 := pad0_merge_last (ab 0 + 480#64) (rateBytes := 72) (by decide) (ds := 0x06#8) (by decide) msg1 (by decide)
  rw [hdrop1] at hm1
  simp only [AtomSep.atomAddr_add_off_add] at hm1
  iDestruct (Entails.of_eq hm1) with [hpad1T hpad1B] as hpad1
  -- %49..%50: load .X64 ab+544 (blk1, 64)
  iApply (wpOps_load64_slice (base := ab 0 + 480#64) (dq := .full) (bs := blk1) (off := 64) (by simp [AtomSep.atomAddr_add_off_add]) (by omega) (by omega))
  iSplitL [hpad1]; · iExact hpad1
  iIntros hpad1; wp_steps
  -- %55..%56: loadPairQ ab+336 (z320, 16)
  iApply (wpOps_loadPairQ_slice (base := ab 0 + 320#64) (dq := .full) (bs := List.replicate 64 0#8) (off := 16) (by simp [AtomSep.atomAddr_add_off_add]) (by simp) (by simp))
  iSplitL [z320]; · iExact z320
  iIntros z320; rw [word128OfBytesLE_replicate_zero, word128OfBytesLE_replicate_zero]; wp_steps
  -- Note: %62 (loadQ ab+192) is stepped automatically by wp_steps using z192!
  -- %69..%70: loadPairQ ab+224 (z224 + z240[0])
  have h240_split : ptsTo (ab 0 + 240#64) .full (List.replicate 64 0#8) =
      (ptsTo (ab 0 + 240#64) .full (leBytes128 0#128) ∗
       ptsTo (ab 0 + 256#64) .full (List.replicate 48 0#8)) := by
    rw [leBytes128_zero_eq]; symm
    rw [show ab 0 + 256#64 = (ab 0 + 240#64) + 16#64 by simp [AtomSep.atomAddr_add_off_add],
      ptsTo_replicate_zero_merge (ab 0 + 240#64) (n := 16) (m := 48) (by decide)]
  iDestruct (Entails.of_eq h240_split) with [z240] as [z240_0 z256_48]
  iApply (VDec.V2.wpOps_loadPairQ (dq := .full) (bs1 := leBytes128 0#128) (bs2 := leBytes128 0#128)
    (AtomSep.Pure.leBytes128_length _) (AtomSep.Pure.leBytes128_length _))
  simp only [VDec.IR.Val.as64, AtomSep.atomAddr_add_off_add]
  iSplitL [z224]; · iExact z224
  iSplitL [z240_0]; · iExact z240_0
  iIntros [z224 z240_0]
  have h240_split' : ptsTo (ab 0 + 240#64) .full (List.replicate 64 0#8) =
      (ptsTo (ab 0 + BitVec.ofNat 64 (224 + 16)) .full (leBytes128 0#128) ∗
       ptsTo (ab 0 + 256#64) .full (List.replicate 48 0#8)) := h240_split
  iDestruct (Entails.of_eq h240_split'.symm) with [z240_0 z256_48] as z240
  rw [AtomSep.Pure.word128OfBytesLE_leBytes128]
  wp_steps
  -- %77..%78: loadPairQ ab+128 (hz176, 128)
  have h176len : (List.replicate 176 (0#8 : BitVec 8)).length = 176 := List.length_replicate
  have h64len : (List.replicate 64 (0#8 : BitVec 8)).length = 64 := List.length_replicate
  iApply (wpOps_loadPairQ_slice (base := ab 0) (dq := .full) (bs := List.replicate 176 0#8) (off := 128) (by simp) (by omega) (by omega))
  iSplitL [hz176]; · iExact hz176
  iIntros hz176; rw [word128OfBytesLE_replicate_zero, word128OfBytesLE_replicate_zero]; wp_steps
  -- Note: %83 (loadQ ab+304) is stepped automatically by wp_steps using z304!
  -- %87..%88: loadPairQ ab+64 (hz176, 64)
  iApply (wpOps_loadPairQ_slice (base := ab 0) (dq := .full) (bs := List.replicate 176 0#8) (off := 64) (by simp) (by omega) (by omega))
  iSplitL [hz176]; · iExact hz176
  iIntros hz176; rw [word128OfBytesLE_replicate_zero, word128OfBytesLE_replicate_zero]
  -- Chunk with `iterate` (24 ops total) to stop right at `%109` (`loadPairQ` on `ab 0`)
  -- without `stepMemOp?` probing `hz176 : ptsTo (ab 0) .full (List.replicate 176 0#8)` via `decide`.
  iterate 8 wp_step
  iterate 8 wp_step
  iterate 8 wp_step
  -- %109..%110: loadPairQ ab+0 (hz176, 0)
  iApply (wpOps_loadPairQ_slice (base := ab 0) (dq := .full) (bs := List.replicate 176 0#8) (off := 0) (by simp) (by omega) (by omega))
  iSplitL [hz176]; · iExact hz176
  iIntros hz176; rw [word128OfBytesLE_replicate_zero, word128OfBytesLE_replicate_zero]; wp_steps
  -- %116..%117: loadPairQ ab+32 (hz176, 32)
  iApply (wpOps_loadPairQ_slice (base := ab 0) (dq := .full) (bs := List.replicate 176 0#8) (off := 32) (by simp) (by omega) (by omega))
  iSplitL [hz176]; · iExact hz176
  iIntros hz176; rw [word128OfBytesLE_replicate_zero, word128OfBytesLE_replicate_zero]; wp_steps
  -- %121..%122: loadPairQ ab+160 (hz176[160] + z176)
  have h176_split : ptsTo (ab 0) .full (List.replicate 176 0#8) =
      (ptsTo (ab 0) .full (List.replicate 160 0#8) ∗
       ptsTo (ab 0 + 160#64) .full (leBytes128 0#128)) := by
    rw [leBytes128_zero_eq]; symm
    exact ptsTo_replicate_zero_merge (ab 0) (n := 160) (m := 16) (by decide)
  iDestruct (Entails.of_eq h176_split) with [hz176] as [hz160 hz160_16]
  iApply (VDec.V2.wpOps_loadPairQ (dq := .full) (bs1 := leBytes128 0#128) (bs2 := leBytes128 0#128)
    (AtomSep.Pure.leBytes128_length _) (AtomSep.Pure.leBytes128_length _))
  simp only [VDec.IR.Val.as64, AtomSep.atomAddr_add_off_add]
  iSplitL [hz160_16]; · iExact hz160_16
  iSplitL [z176]; · iExact z176
  iIntros [hz160_16 z176]
  have h176_split' : ptsTo (ab 0) .full (List.replicate 176 0#8) =
      (ptsTo (ab 0) .full (List.replicate 160 0#8) ∗
       ptsTo (ab 0 + 160#64) .full (leBytes128 0#128)) := h176_split
  iDestruct (Entails.of_eq h176_split'.symm) with [hz160 hz160_16] as hz176
  rw [AtomSep.Pure.word128OfBytesLE_leBytes128]
  -- wp_steps automatically steps storeQ ab+208 (z208)!
  wp_steps
  -- %127: loadQ ab+368 (z320, 48)
  iApply (wpOps_loadQ_slice (base := ab 0 + 320#64) (dq := .full) (bs := List.replicate 64 0#8) (off := 48) (by simp [AtomSep.atomAddr_add_off_add]) (by omega) (by omega))
  iSplitL [z320]; · iExact z320
  iIntros z320; rw [word128OfBytesLE_replicate_zero]; wp_steps
  -- %132..%133: loadPairQ ab+256 (z240, 16)
  iApply (wpOps_loadPairQ_slice (base := ab 0 + 240#64) (dq := .full) (bs := List.replicate 64 0#8) (off := 16) (by simp [AtomSep.atomAddr_add_off_add]) (by omega) (by omega))
  iSplitL [z240]; · iExact z240
  iIntros z240; rw [word128OfBytesLE_replicate_zero, word128OfBytesLE_replicate_zero]; wp_steps
  -- %138..%139: loadPairQ ab+96 (hz176, 96)
  iApply (wpOps_loadPairQ_slice (base := ab 0) (dq := .full) (bs := List.replicate 176 0#8) (off := 96) (by simp) (by omega) (by omega))
  iSplitL [hz176]; · iExact hz176
  iIntros hz176; rw [word128OfBytesLE_replicate_zero, word128OfBytesLE_replicate_zero]; wp_steps
  -- Now jump 4: rewrite all 5 stored lanes and all 25 register args to `dualLane s0' s1' _`
  simp only [Nat.zero_add, show 32 + 16 = 48 from rfl, show 8 * 8 = 64 from rfl]
  have hz_dual : ∀ k, (0#128 : BitVec 128) = dualLane keccakZeroState keccakZeroState k :=
    fun k => (dualLane_zero k).symm
  have hL1 : VDec.IR.evalSimdThreeSameVal true true 0#2 3#5 0#128
      (VDec.IR.evalSimdPermuteVal true 3#2 7#3 (word128OfBytesLE blk0 0) (word128OfBytesLE blk1 0)) 0#128 =
      dualLane s0' s1' 1 := by
    rw [hz_dual 1]; exact xor_zip2_dualLane (by decide) _ _ _ _ 0 1 rfl (by decide)
  have hL2 : VDec.IR.evalSimdThreeSameVal true true 0#2 3#5
      (VDec.IR.evalSimdPermuteVal true 3#2 3#3 (word128OfBytesLE blk0 16) (word128OfBytesLE blk1 16)) 0#128 0#128 =
      dualLane s0' s1' 2 := by
    rw [hz_dual 2]; exact xor_zip1_dualLane (by decide) _ _ _ _ 16 2 rfl (by decide)
  have hL3 : VDec.IR.evalSimdThreeSameVal true true 0#2 3#5 0#128
      (VDec.IR.evalSimdPermuteVal true 3#2 7#3 (word128OfBytesLE blk0 16) (word128OfBytesLE blk1 16)) 0#128 =
      dualLane s0' s1' 3 := by
    rw [hz_dual 3]; exact xor_zip2_dualLane (by decide) _ _ _ _ 16 3 rfl (by decide)
  have hL4 : VDec.IR.evalSimdThreeSameVal true true 0#2 3#5
      (VDec.IR.evalSimdPermuteVal true 3#2 3#3 (word128OfBytesLE blk0 32) (word128OfBytesLE blk1 32)) 0#128 0#128 =
      dualLane s0' s1' 4 := by
    rw [hz_dual 4]; exact xor_zip1_dualLane (by decide) _ _ _ _ 32 4 rfl (by decide)
  have hL6 : VDec.IR.evalSimdThreeSameVal true true 0#2 3#5
      (VDec.IR.evalSimdPermuteVal true 3#2 3#3 (word128OfBytesLE blk0 48) (word128OfBytesLE blk1 48)) 0#128 0#128 =
      dualLane s0' s1' 6 := by
    rw [hz_dual 6]; exact xor_zip1_dualLane (by decide) _ _ _ _ 48 6 rfl (by decide)
  have hL0 : VDec.IR.evalSimdThreeSameVal true true 0#2 3#5
      (VDec.IR.evalSimdPermuteVal true 3#2 3#3 (word128OfBytesLE blk0 0) (word128OfBytesLE blk1 0)) 0#128 0#128 =
      dualLane s0' s1' 0 := by
    rw [hz_dual 0]; exact xor_zip1_dualLane (by decide) _ _ _ _ 0 0 rfl (by decide)
  have hL5 : VDec.IR.evalSimdThreeSameVal true true 0#2 3#5 0#128
      (VDec.IR.evalSimdPermuteVal true 3#2 7#3 (word128OfBytesLE blk0 32) (word128OfBytesLE blk1 32)) 0#128 =
      dualLane s0' s1' 5 := by
    rw [hz_dual 5]; exact xor_zip2_dualLane (by decide) _ _ _ _ 32 5 rfl (by decide)
  have hL7 : VDec.IR.evalSimdThreeSameVal true true 0#2 3#5 0#128
      (VDec.IR.evalSimdPermuteVal true 3#2 7#3 (word128OfBytesLE blk0 48) (word128OfBytesLE blk1 48)) 0#128 =
      dualLane s0' s1' 7 := by
    rw [hz_dual 7]; exact xor_zip2_dualLane (by decide) _ _ _ _ 48 7 rfl (by decide)
  have hL8 : VDec.IR.evalSimdThreeSameVal true true 0#2 3#5
      (Arm64.setSimdLane ((word64OfBytesLE blk0 64).zeroExtend 128) 64 1
        ((word64OfBytesLE blk1 64).zeroExtend 128)) 0#128 0#128 =
      dualLane s0' s1' 8 := by
    rw [hz_dual 8]; exact xor_ld1_dualLane (by decide) _ _ _ _ 64 8 rfl (by decide)
  have hLge : ∀ k, 9 ≤ k → k < 25 → (0#128 : BitVec 128) = dualLane s0' s1' k := fun k h1 h2 => by
    rw [hz_dual k]; exact dualLane_keccakXorBlock_ge _ _ _ _ h1 h2
  rw [hL1, hL2, hL3, hL4, hL6]
  iDestruct (b3_slots_to_loopSlots72 (ab 0) s0' s1') with
    [z176 z192 z208 z224 z240 z304 z320 z384] as hslots
  wp_jump
  have hargs :
      [.v128 0#128, .v128 (VDec.IR.evalSimdThreeSameVal true true 0#2 3#5 0#128
          (VDec.IR.evalSimdPermuteVal true 3#2 7#3 (word128OfBytesLE blk0 48) (word128OfBytesLE blk1 48)) 0#128),
       .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128,
       .v128 (VDec.IR.evalSimdThreeSameVal true true 0#2 3#5 0#128
          (VDec.IR.evalSimdPermuteVal true 3#2 7#3 (word128OfBytesLE blk0 32) (word128OfBytesLE blk1 32)) 0#128),
       .v128 (VDec.IR.evalSimdThreeSameVal true true 0#2 3#5
          (VDec.IR.evalSimdPermuteVal true 3#2 3#3 (word128OfBytesLE blk0 0) (word128OfBytesLE blk1 0)) 0#128 0#128),
       .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128, .v128 0#128,
       .i64 rcBase, .i64 0#64, .v128 0#128, .v128 0#128,
       .v128 (VDec.IR.evalSimdThreeSameVal true true 0#2 3#5
          (Arm64.setSimdLane ((word64OfBytesLE blk0 64).zeroExtend 128) 64 1
            ((word64OfBytesLE blk1 64).zeroExtend 128)) 0#128 0#128),
       .v128 0#128, .i64 out0, .i64 out1, .i64 (ab 0 + 480#64)] =
      evalLoopParams s0' s1' rcBase 0#64 [.i64 out0, .i64 out1, .i64 (ab 0 + 480#64)] spec72.params := by
    dsimp only [spec72, evalLoopParams]
    rw [hL0, hL5, hL7, hL8]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, List.cons.injEq, Val.v128.injEq, and_true, true_and]
    exact ⟨hLge 18 (by decide) (by decide), hLge 11 (by decide) (by decide),
      hLge 16 (by decide) (by decide), hLge 9 (by decide) (by decide),
      hLge 14 (by decide) (by decide), hLge 19 (by decide) (by decide),
      hLge 12 (by decide) (by decide), hLge 17 (by decide) (by decide),
      hLge 13 (by decide) (by decide), hLge 10 (by decide) (by decide),
      hLge 15 (by decide) (by decide), hLge 23 (by decide) (by decide),
      hLge 24 (by decide) (by decide), hLge 20 (by decide) (by decide),
      hLge 21 (by decide) (by decide), hLge 22 (by decide) (by decide)⟩
  rw [hargs]
  iApply hcont; iFrame

private theorem keccak72_b5_squeeze {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {rcBase out0 out1 : BitVec 64}
    {s0 s1 : KeccakState} {post tailPost : List Val → SepProp} :
    (loopSlotsProp (ab 0) s0 s1 spec72.slots ∗
     ptsToUninit out0 64 ∗
     ptsToUninit out1 64 ∗
     ((ptsToUninit (ab 0 + 176#64) 224 ∗
       ptsTo out0 .full ((keccakExtractRate 9 s0).take 64) ∗
       ptsTo out1 .full ((keccakExtractRate 9 s1).take 64)) -∗
      post [.i64 (ab 0 + 480#64)])) ⊢
    wpBlock onExit cfg mlkemKeccak2_72_06IR ab post 5
      (evalLoopExitArgs s0 s1 rcBase [.i64 out0, .i64 out1, .i64 (ab 0 + 480#64)] spec72.exitArgs)
      tailPost := by
  iStart as [hslots hu0 hu1 hpost]
  simp only [spec72, evalLoopExitArgs, loopSlotsProp, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  iDestruct hslots as [s0' l1 l6 l2 s4' s5' s6' s7' l3 s9' s10' s11' s12' l4 _hemp]
  iDestruct (Entails.of_eq (split_uninit_64 out0)) with [hu0] as [hu0_0 hu0_32]
  iDestruct (Entails.of_eq (split_uninit_64 out1)) with [hu1] as [hu1_0 hu1_32]
  wp_steps
  have hloop_eq :
      (scratchSlot128 (ab 0 + 176#64) ∗
       ptsTo (ab 0 + 192#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
       ptsTo (ab 0 + 208#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
       ptsTo (ab 0 + 224#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
       scratchSlot128 (ab 0 + 240#64) ∗ scratchSlot128 (ab 0 + 256#64) ∗
       scratchSlot128 (ab 0 + 272#64) ∗ scratchSlot128 (ab 0 + 288#64) ∗
       ptsTo (ab 0 + 304#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
       scratchSlot128 (ab 0 + 320#64) ∗ scratchSlot128 (ab 0 + 336#64) ∗
       scratchSlot128 (ab 0 + 352#64) ∗ scratchSlot128 (ab 0 + 368#64) ∗
       ptsTo (ab 0 + 384#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ emp) =
      loopSlotsProp (ab 0) s0 s1 spec72.slots := rfl
  iDestruct (Entails.of_eq hloop_eq) with [s0' l1 l6 l2 s4' s5' s6' s7' l3 s9' s10' s11' s12' l4 _hemp] as hslots'
  iMod (loopSlots72_bupd_uninit (ab 0) s0 s1) with [hslots'] as hu224
  wp_ret_raw
  iApply hpost
  rw [← squeeze64_s0_merge_v2 out0 s0 s1, ← squeeze64_s1_merge_v2 out1 s0 s1]
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  iFrame

private theorem keccak72_b3_to_end {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {dqDesc dq1 : Dfrac} {desc p1 out0 out1 : BitVec 64} {msg0 msg1 : List (BitVec 8)}
    {post tailPost : List Val → SepProp}
    (hlen_eq : msg0.length = msg1.length) (hlt0 : msg0.length < 72) (hlt1 : msg1.length < 72)
    (hp1_bnd : p1.toNat + msg1.length ≤ 2 ^ 64)
    (hpad1_bnd : (ab 0 + 480#64).toNat + msg1.length ≤ 2 ^ 64) :
    (CodeAtomLoaded memcpyAtom pl ∗
     RODataAtomLoaded keccakRcAtom pl ∗
     ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗
     ptsTo p1 dq1 msg1 ∗
     ptsToUninit out0 64 ∗
     ptsToUninit out1 64 ∗
     ptsTo (ab 0) .full (List.replicate 176 0#8) ∗
     ptsTo (ab 0 + 176#64) .full (List.replicate 224 0#8) ∗
     ptsTo (ab 0 + 400#64) .full (keccakLastBlock 72 0x06#8 msg0) ∗
     ptsTo (ab 0 + 480#64) .full (List.replicate 72 0#8) ∗
     ((ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗
       ptsTo p1 dq1 msg1 ∗
       ptsTo out0 .full (sha3_512List msg0) ∗
       ptsTo out1 .full (sha3_512List msg1) ∗
       ptsToUninit (ab 0) 176 ∗
       ptsToUninit (ab 0 + 176#64) 224 ∗
       ptsToUninit (ab 0 + 400#64) 72 ∗
       ptsToUninit (ab 0 + 480#64) 72) -∗
      post [.i64 (ab 0 + 480#64)])) ⊢
    wpBlock onExit
      (CallCfg.ofFn pl mlkemKeccak2_72_06MachCFG mlkemKeccak2_72_06Hints 0 .sysv)
      mlkemKeccak2_72_06IR ab post 3
      [.i64 desc, .i64 (BitVec.ofNat 64 msg0.length), .i64 0#64, .i64 6#64,
       .i64 (pl.atomAddr keccakRcAtom.id), .i64 out0, .i64 out1] tailPost := by
  iStart as [#hmc #hrc hd2 hm1 ho0 ho1 hz176 hz224 hpad0 hpad1 hcont]
  iApply (VDec.V2.wpBlock_step (by rfl))
  rw [← List.take_append_drop 13 GeneratedLean.VDec.MlkemKeccak2_72_06Decomp.mlkemKeccak2_72_06_ir_3.ops]
  dsimp only [GeneratedLean.VDec.MlkemKeccak2_72_06Decomp.mlkemKeccak2_72_06_ir_3, List.take,
    List.cons_append, List.nil_append]
  wp_steps
  -- memcpy(ab 0 + 480, p1, msg1.length)
  iDestruct (Entails.of_eq (replicate_split_at (ab 0 + 480#64) (rateBytes := 72)
    (remLen := msg1.length) (by omega) (by decide))) with [hpad1] as [hpad1_pre hpad1_tail]
  iDestruct (fnSpecAt_memcpy_full (onExit := onExit) (entry := pl.symAddr "memcpy")
    (dq := dq1) (dstBs := List.replicate msg1.length 0#8) (srcBs := msg1)
    (n := msg1.length) (stackNeed := 0) (memcpy_sym_ok dq1 _ _ hpl.sym_memcpy))
    with [#hmc] as #hmc1
  wp_call (memcpyFullCallSpec dq1 (List.replicate msg1.length 0#8) msg1 msg1.length 0)
  iSplitL [hpad1_pre hm1]
  · dsimp only [memcpyFullCallSpec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨by simp, rfl, by rw [hlen_eq], hpad1_bnd, hp1_bnd⟩
    iFrame
  dsimp only [memcpyFullCallSpec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iIntros %_mc1 [%hmc1_ret hpad1_msg hm1]
  -- store .B8 0x06 at ab 0 + 480 + len1
  have hsp1_strb := pad_pre_strb (ab 0 + 480#64) (rateBytes := 72) (remLen := msg1.length) hlt1 (by decide)
  simp only [AtomSep.atomAddr_add_off_add] at hsp1_strb
  iDestruct (Entails.of_eq hsp1_strb) with [hpad1_tail] as [hpad1_ds hpad1_rem]
  rw [hlen_eq]
  wp_steps
  have hm1_strb := pad_after_strb_merge (ab 0 + 480#64) (rateBytes := 72) 0x06#8 msg1 hlt1 (by decide)
  simp only [AtomSep.atomAddr_add_off_add] at hm1_strb
  iDestruct (Entails.of_eq hm1_strb) with [hpad1_msg hpad1_ds hpad1_rem] as hpad1_prelast
  have hsp1_last := pad0_split_last (ab 0 + 480#64) (rateBytes := 72) (by decide)
    0x06#8 msg1 hlt1 (by decide)
  simp only [AtomSep.atomAddr_add_off_add] at hsp1_last
  iDestruct (Entails.of_eq hsp1_last) with [hpad1_prelast] as [hpad1_71 hpad1_last]
  rw [hmc1_ret]
  iApply (keccak72_b3_xor_state (rcBase := pl.atomAddr keccakRcAtom.id) (out0 := out0) (out1 := out1)
    (msg0 := msg0) (msg1 := msg1) (desc := desc) (len0 := msg1.length) (p1 := p1) hlt1)
  iSplitL [hz176]; · iExact hz176
  iSplitL [hz224]; · iExact hz224
  iSplitL [hpad0]; · iExact hpad0
  iSplitL [hpad1_71]; · iExact hpad1_71
  iSplitL [hpad1_last]; · iExact hpad1_last
  iIntros [hz176 hslots hpad0 hpad1]
  -- Block 4: 24-round Keccak-f[1600] via pure computational reflection!
  iApply (wpBlock_keccak24_of_check spec72 spec72_check
    (keccakXorBlock 9 keccakZeroState (keccakLastBlock 72 0x06#8 msg0))
    (keccakXorBlock 9 keccakZeroState (keccakLastBlock 72 0x06#8 msg1))
    [.i64 out0, .i64 out1, .i64 (ab 0 + 480#64)])
  iSplitL []; · iExact hrc
  iSplitL [hslots]; · iExact hslots
  iIntros [_hrc hslots]
  -- Reclaim stack buffers while goal is still `wpBlock` (which supports `|==>`), then run B5 squeeze
  iMod (ptsTo_to_uninit_exact (bs := List.replicate 176 0#8) (n := 176) (by rw [List.length_replicate])) with [hz176] as hu176
  iMod (ptsTo_to_uninit_exact (n := 72) (keccakLastBlock_length 72 0x06#8 msg0)) with [hpad0] as hu400
  iMod (ptsTo_to_uninit_exact (n := 72) (keccakLastBlock_length 72 0x06#8 msg1)) with [hpad1] as hu480
  -- Block 5: 64-byte squeeze & stack reclamation
  iApply (keccak72_b5_squeeze)
  iSplitL [hslots]; · iExact hslots
  iSplitL [ho0]; · iExact ho0
  iSplitL [ho1]; · iExact ho1
  iIntros [hu224 ho0 ho1]
  rw [extract_sha3_512_eq hlt0, extract_sha3_512_eq hlt1]
  iApply hcont; iFrame

/-! ## 4. Main V2 Proof & Exported AAPCS64 `AbiCallOk` Contracts -/

private def Keccak72Ctx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded keccak2_72_06Atom pl ∗
  CodeAtomLoaded memcpyAtom pl ∗
  RODataAtomLoaded keccakRcAtom pl

private instance instSepPersistentKeccak72Ctx (pl : LinkPlacement) :
    SepPersistent (Keccak72Ctx pl) := by
  unfold Keccak72Ctx; infer_instance

private def keccak2_72_06CallSpec (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) : CallSpec :=
  .fn3 (stackNeed := 720)
    (pre := fun desc out0 out1 =>
      ⌜msg0.length = msg1.length ∧ msg0.length < 72 ∧
        p0.toNat + msg0.length ≤ 2 ^ 64 ∧ p1.toNat + msg1.length ≤ 2 ^ 64⌝ ∗
      ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
      ptsTo p0 dq0 msg0 ∗
      ptsTo p1 dq1 msg1 ∗
      ptsToUninit out0 64 ∗
      ptsToUninit out1 64)
    (post := fun desc out0 out1 _ =>
      ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
      ptsTo p0 dq0 msg0 ∗
      ptsTo p1 dq1 msg1 ∗
      ptsTo out0 .full (sha3_512List msg0) ∗
      ptsTo out1 .full (sha3_512List msg1))

private theorem keccak2_72_06_v2_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (dqDesc dq0 dq1 : Dfrac)
    (p0 p1 : BitVec 64) (msg0 msg1 : List (BitVec 8)) :
    FnV2OkUpper onExit
      (CallCfg.ofFn pl mlkemKeccak2_72_06MachCFG mlkemKeccak2_72_06Hints 0 .sysv)
      (Keccak72Ctx pl) mlkemKeccak2_72_06IR
      (keccak2_72_06CallSpec dqDesc dq0 dq1 p0 p1 msg0 msg1) := by
  intro ab args hbounds hargs
  have hg3 : AtomSep.ABI.V2.RegLoc.gprs 3 = [.x 0, .x 1, .x 2] := by
    simp [AtomSep.ABI.V2.RegLoc.gprs, List.finRange]
  simp only [VDec.V2.ArgsMatchSig, keccak2_72_06CallSpec, CallSpec.fn3, CallSig.c, hg3] at hargs
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩
  · exact False.elim hargs
  · exact False.elim hargs.2
  · exact False.elim hargs.2.2
  · cases a0 with | i32 _ | v128 _ | flags _ => exact False.elim hargs.1 | i64 desc =>
    cases a1 with | i32 _ | v128 _ | flags _ => exact False.elim hargs.2.1 | i64 out0 =>
    cases a2 with | i32 _ | v128 _ | flags _ => exact False.elim hargs.2.2.1 | i64 out1 =>
    have hab_bnd : (ab 0).toNat + 560 ≤ 2 ^ 64 := by
      have h := hbounds 0 560 rfl
      have hlim : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
      omega
    dsimp only [keccak2_72_06CallSpec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD,
      VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64,
      VDec.IR.allocasUninit, mlkemKeccak2_72_06IR]
    iStart as [#hctx hpre halloc]
    unfold Keccak72Ctx
    iDestruct hctx as [#hcode #hmc #hrc]
    iDestruct hpre as [%hp hdesc hm0 hm1 ho0 ho1]
    iDestruct halloc as [h560 _hemp]
    rcases hp with ⟨hlen_eq, hlt0, hp0_bnd, hp1_bnd⟩
    have hlt1 : msg1.length < 72 := by omega
    have hpad0_bnd : (ab 0 + 400#64).toNat + msg0.length ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hpad1_bnd : (ab 0 + 480#64).toNat + msg1.length ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    iDestruct (Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length))
      with [hdesc] as [hd0 hd1 hd2 hd3]
    iDestruct (Entails.of_eq (split_uninit_560 (ab 0))) with [h560] as
      [hu288 hu288_16 hu96 hupad0 hupad0_8 hupad1 hupad1_8]
    -- Block 0 (wp_steps handles load hd1 + storeQ hu288_16 automatically!)
    wp_steps
    rw [leBytes128_zero_eq]
    wp_branch hbr0
    · -- True branch (CC): len0 < 72 → Block 2
      rw [umulh_lsr6_eq_zero hlt0]
      simp only [mlkemKeccak2_72_06MachCFG, List.getElem?_cons_succ, List.getElem?_cons_zero, BitVec.add_zero]
      iApply (VDec.V2.wpBlock_step (by rfl))
      rw [← List.take_append_drop 77 GeneratedLean.VDec.MlkemKeccak2_72_06Decomp.mlkemKeccak2_72_06_ir_2.ops]
      iApply (keccak72_b2_zero_state (dqDesc := dqDesc) (p0 := p0) (len0 := msg0.length) hlt0)
      iSplitL [hd0]; · iExact hd0
      iSplitL [hu288]; · iExact hu288
      iSplitL [hu288_16]; · iExact hu288_16
      iSplitL [hu96]; · iExact hu96
      iSplitL [hupad0]; · iExact hupad0
      iIntros [hd0 hz176 hz224 hpad0]
      dsimp only [GeneratedLean.VDec.MlkemKeccak2_72_06Decomp.mlkemKeccak2_72_06_ir_2, List.drop]
      wp_steps
      -- memcpy(ab 0 + 400, p0, msg0.length)
      iDestruct (Entails.of_eq (replicate_split_at (ab 0 + 400#64) (rateBytes := 72)
        (remLen := msg0.length) (by omega) (by decide))) with [hpad0] as [hpad0_pre hpad0_tail]
      iDestruct (fnSpecAt_memcpy_full (onExit := onExit) (entry := pl.symAddr "memcpy")
        (dq := dq0) (dstBs := List.replicate msg0.length 0#8) (srcBs := msg0)
        (n := msg0.length) (stackNeed := 0) (memcpy_sym_ok dq0 _ _ hpl.sym_memcpy))
        with [#hmc] as #hmc0
      wp_call (memcpyFullCallSpec dq0 (List.replicate msg0.length 0#8) msg0 msg0.length 0)
      iSplitL [hpad0_pre hm0]
      · dsimp only [memcpyFullCallSpec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
        iSplitL []; · iPureIntro; exact ⟨by simp, rfl, rfl, hpad0_bnd, hp0_bnd⟩
        iFrame
      dsimp only [memcpyFullCallSpec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
      iIntros %_mc0 [%_hmc0_ret hpad0_msg hm0]
      -- store .B8 0x06 at ab 0 + 400 + len0
      have hsp0_strb := pad_pre_strb (ab 0 + 400#64) (rateBytes := 72) (remLen := msg0.length) hlt0 (by decide)
      simp only [AtomSep.atomAddr_add_off_add] at hsp0_strb
      iDestruct (Entails.of_eq hsp0_strb) with [hpad0_tail] as [hpad0_ds hpad0_rem]
      wp_steps
      have hm0_strb := pad_after_strb_merge (ab 0 + 400#64) (rateBytes := 72) 0x06#8 msg0 hlt0 (by decide)
      simp only [AtomSep.atomAddr_add_off_add] at hm0_strb
      iDestruct (Entails.of_eq hm0_strb) with [hpad0_msg hpad0_ds hpad0_rem] as hpad0_prelast
      -- split last byte of pad0 (ab 0 + 471), load it, load len1 (hd3), zero pad1, store pad0[71] |= 0x80
      have hsp0_last := pad0_split_last (ab 0 + 400#64) (rateBytes := 72) (by decide)
        0x06#8 msg0 hlt0 (by decide)
      simp only [AtomSep.atomAddr_add_off_add] at hsp0_last
      iDestruct (Entails.of_eq hsp0_last) with [hpad0_prelast] as [hpad0_71 hpad0_last]
      have hsp1_u72_64 : ptsToUninit (ab 0 + 480#64) 72 =
          (ptsToUninit (ab 0 + 480#64) 64 ∗ ptsToUninit (ab 0 + 544#64) 8) := by
        conv => lhs; rw [show (72 : Nat) = 64 + 8 from rfl]
        rw [ptsToUninit_add (by decide)]
        simp only [AtomSep.atomAddr_add_off_add]
      iDestruct (Entails.of_eq hsp1_u72_64) with [hupad1] as [up1_64b up1_8]
      wp_steps
      -- Now stopped right before `.storePairQ` at `ab 0 + 480`! Step the two `storePairQ` cleanly.
      have hsp1_u64 := split_uninit_64 (ab 0 + 480#64)
      simp only [AtomSep.atomAddr_add_off_add] at hsp1_u64
      iDestruct (Entails.of_eq hsp1_u64) with [up1_64b] as [up1_0 up1_32]
      iApply (wpOps_storeZeroPairQ_uninit)
      simp only [VDec.IR.Val.as64]
      iSplitL [up1_0]; · iExact up1_0
      iIntros hp1_0
      wp_step
      iApply (wpOps_storeZeroPairQ_uninit)
      simp only [VDec.IR.Val.as64]
      iSplitL [up1_32]; · iExact up1_32
      iIntros hp1_32
      wp_steps
      -- Merge pad0 (blk0) and pad1 (72 zero bytes)
      rw [truncate8_or32_0x80, leBytes64_zero_eq]
      have hdrop0 : msg0.drop ((msg0.length / 72) * 72) = msg0 := by rw [Nat.div_eq_of_lt hlt0]; simp
      have hm0_last := pad0_merge_last (ab 0 + 400#64) (rateBytes := 72) (by decide) (ds := 0x06#8)
        (by decide) msg0 (by decide)
      rw [hdrop0] at hm0_last
      simp only [AtomSep.atomAddr_add_off_add] at hm0_last
      iDestruct (Entails.of_eq hm0_last) with [hpad0_71 hpad0_last] as hpad0
      have hm1_z72 := merge_zero_72 (ab 0 + 480#64)
      simp only [AtomSep.atomAddr_add_off_add] at hm1_z72
      iDestruct (Entails.of_eq hm1_z72) with [hp1_0 hp1_32 up1_8] as hpad1
      wp_branch hbr2
      · -- HI branch (len0 > len1) impossible since msg0.length = msg1.length
        rw [hlen_eq, condHolds_HI_self] at hbr2; cases hbr2
      · -- False branch → Block 3
        rw [show BitVec.zeroExtend 64 (6#32) = 6#64 from rfl]
        iApply (keccak72_b3_to_end hpl (dqDesc := dqDesc) (dq1 := dq1) (desc := desc) (p1 := p1)
          (out0 := out0) (out1 := out1) (msg0 := msg0) (msg1 := msg1)
          hlen_eq hlt0 hlt1 hp1_bnd hpad1_bnd)
        iSplitL []; · iExact hmc
        iSplitL []; · iExact hrc
        iSplitL [hd2]; · iExact hd2
        iSplitL [hm1]; · iExact hm1
        iSplitL [ho0]; · iExact ho0
        iSplitL [ho1]; · iExact ho1
        iSplitL [hz176]; · iExact hz176
        iSplitL [hz224]; · iExact hz224
        iSplitL [hpad0]; · iExact hpad0
        iSplitL [hpad1]; · iExact hpad1
        iIntros [hd2 hm1 ho0 ho1 hu176 hu224 hu400 hu480]
        iDestruct (Entails.of_eq (merge_uninit_160 (ab 0))) with [hu400 hupad0_8 hu480 hupad1_8] as hu160
        iDestruct (Entails.of_eq (merge_uninit_560 (ab 0))) with [hu176 hu224 hu160] as hu560
        iDestruct (Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length).symm)
          with [hd0 hd1 hd2 hd3] as hdesc
        iFrame
    · -- False branch (¬ CC): len0 ≥ 72 impossible since hlt0 : msg0.length < 72
      rw [condHolds_CC_lt72 hlt0] at hbr0; cases hbr0
  · exact False.elim hargs.2.2.2

private theorem keccak2_72_06_core {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (dqDesc dq0 dq1 : Dfrac)
    (p0 p1 : BitVec 64) (msg0 msg1 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_72_06Atom.id) (Keccak72Ctx pl)
      (keccak2_72_06Spec dqDesc dq0 dq1 p0 p1 msg0 msg1) := by
  have hven := noLiveVen_of_offsets (atom := keccak2_72_06Atom) (m := mlkemKeccak2_72_06MachCFG)
    (pl := pl) [0x5b4, 0x5fc] (by
      intro off hoff
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl
      · exact hpl.ven_k48_06_mc0
      · exact hpl.ven_k48_06_mc1) (by decide +kernel)
  have hfn := liftFn_sound_liveVen_noNonNull (onExit := onExit) (pl := pl) (ctx := Keccak72Ctx pl)
    keccak2_72_06Atom mlkemKeccak2_72_06MachCFG mlkemKeccak2_72_06Hints mlkemKeccak2_72_06IR
    (keccak2_72_06CallSpec dqDesc dq0 dq1 p0 p1 msg0 msg1) 0
    (by unfold Keccak72Ctx; iStart as [hc _ _]; iExact hc)
    hven mlkemKeccak2_72_06_decompiled
    (keccak2_72_06_v2_ok hpl onExit dqDesc dq0 dq1 p0 p1 msg0 msg1)
    (hstack := by dsimp [keccak2_72_06CallSpec, CallSpec.fn3, CallSig.c, mlkemKeccak2_72_06Hints])
    (hchkShape := keccak72_chkShape)
  refine AtomSep.ABI.V2.abiCallOk_of_fnSpecAt_conseq (by rfl) ?_ ?_ hfn
  · intro rb
    dsimp only [keccak2_72_06Spec, keccak2_72_06CallSpec, CallSpec.fn3, CallSig.readArgs, CallSig.c]
    have hg3 : AtomSep.ABI.V2.RegLoc.gprs 3 = [.x 0, .x 1, .x 2] := by
      simp [AtomSep.ABI.V2.RegLoc.gprs, List.finRange]
    rw [hg3]
    dsimp only [CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64,
      List.map, AtomSep.ABI.V2.RegLoc.read, AtomSep.ABI.V2.readGpr8]
    exact Entails.rfl
  · intro rb rb' _
    dsimp only [keccak2_72_06Spec, keccak2_72_06CallSpec, CallSpec.fn3,
      CallSig.readArgs, CallSig.readRets, CallSig.c]
    have hg3 : AtomSep.ABI.V2.RegLoc.gprs 3 = [.x 0, .x 1, .x 2] := by
      simp [AtomSep.ABI.V2.RegLoc.gprs, List.finRange]
    rw [hg3]
    dsimp only [CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64,
      List.map, AtomSep.ABI.V2.RegLoc.read, AtomSep.ABI.V2.readGpr8]
    exact Entails.rfl

/-- Dual-buffer `AbiCallOk` contract for `keccak2<72, 0x06>` (`SHA3-512` on `< 72`-B inputs). -/
theorem keccak2_72_06_atom_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (dqDesc dq0 dq1 : Dfrac)
    (p0 p1 : BitVec 64) (msg0 msg1 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_72_06Atom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_72_06Spec dqDesc dq0 dq1 p0 p1 msg0 msg1) :=
  AbiCallOk.mono_ctx (by unfold KeccakNeonLoadedCtx Keccak72Ctx; iStart as [_ _ _ _ h1 h2 h3]; iFrame)
    (keccak2_72_06_core hpl onExit dqDesc dq0 dq1 p0 p1 msg0 msg1)

/-- Single-buffer (`p0 = p1`) `AbiCallOk` contract for `keccak2<72, 0x06>` (`SHA3-512`). -/
theorem keccak2_72_06_single_atom_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (dqDesc dq : Dfrac)
    (p : BitVec 64) (msg : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_72_06Atom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_72_06SingleSpec dqDesc dq p msg) :=
  single_of_dual_72_06 (keccak2_72_06_atom_ok hpl onExit dqDesc
    (KeccakNeonPermuteBase.dfracHalve dq) (KeccakNeonPermuteBase.dfracHalve dq) p p msg msg)

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72
