/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import ProofLib.Arm64.V4.Arm64WpSteps
import ProofLib.Arm64.V4.Arm64ErasedBridges
import ProofLib.Core.V4.Tactics
import ProofLib.Arm64.IPM
import VerifiedLibraries.MuslRust
import GeneratedLean.VDec.MlKemV5Keccak2_136_06Decomp
import GeneratedLean.VDec.MlKemV5Keccak2_136_1fDecomp
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonBlockSim

/-!
# Dual-Lane NEON `keccak2<136, {0x06, 0x1f}>` (`SHA3-256` & `SHAKE-256`) V5 Proofs (`KeccakNeon136`)

Unified `0-sorry`, `0-maxHeartbeats` AAPCS64 `AbiCallOk` proofs on ProofLib V5 for both
`keccak2_136_06Atom` (`SHA3-256`) and `keccak2_136_1fAtom` (`SHAKE-256`, `outLen ∈ {32, 128}`),
sharing the block-absorption loop (`B2–B6`) and final-block XOR/permutation tail (`B7–B12`)
across both variants via `KeccakNeonPermute` and `KeccakNeonBlockSim` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon136

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac AbiCallOk SepProp SepPersistent Entails emp ptsTo ptsToUninit
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open ProofLib.V4 (
  AllocaId Val V4Block V4Fn Op wpFnTerm wpBlockTerm wpOps wpOps_append wpTerm envGetList
)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx Arm64CallCfg Arm64Loc Arm64AtomHints arm64V4Arch allocaRes
  AtomLiveVeneersLoaded atomLiveVeneersLoaded_of_relocs
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers readCallConvArgs
)
open VerifiedLibraries.MuslRust (memcpyAtom memcpy_sym_ok)
open GeneratedLean.VDec.MlKemV5Keccak2_136_06Decomp (
  mlkemV5Keccak2_136_06_cc mlkemV5Keccak2_136_06_ccTable mlkemV5Keccak2_136_06_hints
  mlkemV5Keccak2_136_06_l1 mlkemV5Keccak2_136_06_atom_ok
)
open GeneratedLean.VDec.MlKemV5Keccak2_136_1fDecomp (
  mlkemV5Keccak2_136_1f_cc mlkemV5Keccak2_136_1f_ccTable mlkemV5Keccak2_136_1f_hints
  mlkemV5Keccak2_136_1f_l1 mlkemV5Keccak2_136_1f_atom_ok
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakZeroState keccakF1600 keccakAbsorb sha3_256List shake256List
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  loadBlock136Atom squeeze2_136Atom keccak2_136_06Atom keccak2_136_1fAtom keccakRcAtom
  KeccakNeonPlacement KeccakNeonLoadedCtx keccakXorBlock packDualState packDualState_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  keccakSlicePairBytes keccak2_136_06Spec keccak2_136_06SingleSpec
  keccak2_136_1fSpec keccak2_136_1fSingleSpec
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase (
  add_lsl4_lsl3_eq_mul136 keccakLastBlock keccakLastBlock_length
  keccakAbsorbPrefix keccakAbsorbPrefix_zero keccakAbsorbPrefix_succ keccakAbsorb_eq_final
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute (
  KeccakLoopSpec evalLoopParams evalLoopExitArgs loopSlotsProp
  checkKeccakLoop wpBlockTerm_keccak24_of_check
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (
  ptsTo_keccakSlicePairBytes leBytes128_zero_eq leBytes64_zero_eq packDualState_zero
  zeroChunks ptsTo_zeroChunks_eq padPreLast replicate_split_at pad_pre_strb
  pad_after_strb_merge pad0_split_last pad0_merge_last truncate8_or32_0x80
  ptsTo_split_drop ptsTo_split_block136 single_of_dual_136_06 single_of_dual_136_1f
  umulh_lsr7_magic_eq_div136 bv64_sub_of_le_nat rem136_src_bound
  ptsTo_to_uninit_exact memcpyFullV4Spec fnSpecAt_memcpy_v4
  loadBlock136V4Spec fnSpecAt_loadBlock136_v4
  squeeze2_136V4Spec fnSpecAt_squeeze2_136_v4
  abiCallOk_absorb_ctx extract_sha3_256_eq extract_shake256_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonBlockSim (
  ipm_cut uninitChunks ptsToUninit_eq_chunks BBase BVal BSlot BSemCtx
  bSlotsProp bSlotsProp_append scratchChain bSlotsProp_scratch_eq
  uninit16s_elim_scratchChain scratchChain_bupd_uninit16 packDualState_to_scratchChain
  checkKeccakBlockOps checkKeccakBrChain
  wpOps_br_of_check wpOps_brChain_of_check wpBlockTerm_ret_of_check
  wpBlockTerm_condBr_of_check wpOps_prefix_of_check
  dualSlotsList scratchSlotsList uninit16SlotsList loopSlotsList
  blkSlotsList pad1PreSlotsList sqzSlotsList
  ptsTo_packDualState_eq_bSlots loopSlotsProp_eq_bSlots ptsTo_blk_eq_bSlots
  ptsTo_pad1Pre_eq_bSlots ptsToUninit16s_eq_bSlots bSlots_sqz_eq_extract
  loopParamsBVal loopExitBVal map_loopParamsBVal map_loopExitBVal
)

/-! ## 1. V5 Environment, Live Veneers, Loop Specs, & Reflective Block Checkers -/

private def envCtx136 (pl : LinkPlacement) (is1f : Bool) : Arm64EnvCtx where
  symAddr := fun s => if s = 0 then pl.atomAddr keccakRcAtom.id else 0#64
  calls := fun sym ccId spec =>
    (sym = 1 ∧ ccId = 1 ∧
      ∃ (dqDesc dq0 dq1 : Dfrac) (p0 : BitVec 64) (len0 : Nat) (p1 : BitVec 64) (len1 off : Nat)
        (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8)),
        spec = loadBlock136V4Spec 1 dqDesc dq0 dq1 p0 len0 p1 len1 off s0 s1 blk0 blk1) ∨
    (sym = 2 ∧ ccId = 2 ∧
      ∃ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
        spec = memcpyFullV4Spec 2 dq dstBs srcBs) ∨
    (is1f = true ∧ sym = 3 ∧ ccId = 3 ∧
      ∃ (outLen : Nat) (dqS : Dfrac) (s0 s1 : KeccakState),
        (outLen = 32 ∨ outLen = 128) ∧ spec = squeeze2_136V4Spec 3 outLen dqS s0 s1)
  callsInd := fun _ _ _ => False

private theorem atomLiveVeneers_of_allowed (atom : AtomSep.ObjLink.CodeAtom)
    (hints : Arm64AtomHints) (pl : LinkPlacement) (allowed : List Nat)
    (hchk : atom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if hints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) &&
            decide (r.offset < b.off + b.insnsLen * 4)) then
          allowed.contains r.offset
        else true
      else true) = true)
    (hnone : ∀ off ∈ allowed, pl.veneerAt atom.id off = none) :
    emp ⊢ AtomLiveVeneersLoaded atom hints pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hmem hkind ⟨b, hb, hnd, hlo, hhi⟩ => ?_
  have h1 := List.all_eq_true.mp hchk r hmem
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  have hlive : hints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) &&
      decide (r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hlo, hhi]⟩
  simp only [hk, hlive, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at h1
  exact hnone r.offset h1

private def mkCtx136 (pl : LinkPlacement) (ds : BitVec 8) (ab0 : BitVec 64) (s0 s1 : KeccakState)
    (msg0 msg1 : List (BitVec 8)) (pass64 : List (BitVec 64)) : BSemCtx :=
  ⟨17, ds, ab0, pl.atomAddr keccakRcAtom.id, .full, s0, s1, msg0, msg1, pass64⟩

private def fn136 (is1f : Bool) : V4Fn :=
  if is1f then mlkemV5Keccak2_136_1f_l1 else mlkemV5Keccak2_136_06_l1

private def off136 (is1f : Bool) : Nat := if is1f then 16 else 0
private def ds136 (is1f : Bool) : BitVec 8 := if is1f then 0x1f#8 else 0x06#8
private def ds64_136 (is1f : Bool) : BitVec 64 := if is1f then 31#64 else 6#64

private def blk0_136 (is1f : Bool) : V4Block := (fn136 is1f).blocks[0]!
private def blk1_136 (is1f : Bool) : V4Block := (fn136 is1f).blocks[1]!
private def blk2_136 (is1f : Bool) : V4Block := (fn136 is1f).blocks[2]!
private def blk6_136 (is1f : Bool) : V4Block := (fn136 is1f).blocks[6]!
private def blk7_136 (is1f : Bool) : V4Block := (fn136 is1f).blocks[7]!
private def blk8_136 (is1f : Bool) : V4Block := (fn136 is1f).blocks[8]!
private def blk9_136 (is1f : Bool) : V4Block := (fn136 is1f).blocks[9]!
private def blk13_136 (is1f : Bool) : V4Block := (fn136 is1f).blocks[13]!

private theorem ds136_and_80 (is1f : Bool) : ds136 is1f &&& 0x80#8 = 0#8 := by
  cases is1f <;> decide

-- Loop 1 (`B3 → B4 → B5 → B6`): `pass = [k, Q, desc, len0, out0, out1 (, outLen0)]`
private def spec06_L1 : KeccakLoopSpec := {
  params := [.pass 5, .pass 4, .pass 2, .pass 3, .pass 1, .rcBase, .abOff 928#64, .pass 0, .rcOff,
             .lane 23, .lane 10, .lane 1, .lane 6, .lane 20, .lane 3, .lane 22, .lane 12,
             .lane 4, .lane 16, .lane 17, .lane 24, .lane 19, .lane 0, .lane 9, .lane 18,
             .lane 13, .lane 11, .lane 2, .lane 21, .lane 15, .lane 5]
  slots := [(0#64, none), (16#64, none), (32#64, none), (48#64, none),
            (64#64, none), (80#64, none), (96#64, none), (112#64, none),
            (128#64, some 7), (144#64, some 8), (160#64, some 14)]
  exitArgs := [.pass 5, .pass 4, .pass 2, .pass 3, .pass 1, .rcBase, .abOff 928#64, .pass 0,
               .lane 23, .lane 10, .lane 1, .lane 6, .lane 20, .lane 3, .lane 22, .lane 12,
               .lane 4, .lane 16, .lane 17, .lane 24, .lane 19, .lane 0, .lane 9, .lane 18,
               .lane 13, .lane 11, .lane 2, .lane 21, .lane 15, .lane 5]
}

private def spec1f_L1 : KeccakLoopSpec := {
  params := [.pass 6, .pass 5, .pass 4, .pass 3, .pass 2, .pass 1, .rcBase, .abOff 944#64, .pass 0, .rcOff,
             .lane 24, .lane 19, .lane 23, .lane 10, .lane 6, .lane 20, .lane 0, .lane 9,
             .lane 18, .lane 3, .lane 22, .lane 12, .lane 4, .lane 16, .lane 2, .lane 15,
             .lane 1, .lane 13, .lane 11, .lane 17, .lane 21, .lane 5]
  slots := [(16#64, none), (32#64, none), (48#64, none), (64#64, none),
            (80#64, none), (96#64, none), (112#64, none), (128#64, none),
            (144#64, some 7), (160#64, some 8), (176#64, some 14)]
  exitArgs := [.pass 6, .pass 5, .pass 4, .pass 3, .pass 2, .pass 1, .rcBase, .abOff 944#64, .pass 0,
               .lane 24, .lane 19, .lane 23, .lane 10, .lane 6, .lane 20, .lane 0, .lane 9,
               .lane 18, .lane 3, .lane 22, .lane 12, .lane 4, .lane 16, .lane 2, .lane 15,
               .lane 1, .lane 13, .lane 11, .lane 17, .lane 21, .lane 5]
}

-- Loop 2 (`B10 → B11 → B12 → B13`): `pass = [out0, out1, ret2/outLen0]`
private def spec06_L2 : KeccakLoopSpec := {
  params := [.pass 2, .pass 1, .pass 0, .rcBase, .rcOff, .abOff 208#64,
             .lane 24, .lane 1, .lane 19, .lane 20, .lane 3, .lane 2, .lane 22, .lane 11,
             .lane 10, .lane 21, .lane 23, .lane 15, .lane 18, .lane 14, .lane 12, .lane 5,
             .lane 16, .lane 13, .lane 17, .lane 0]
  slots := [(0#64, none), (16#64, none), (32#64, none), (48#64, none),
            (64#64, none), (80#64, none), (96#64, some 7), (112#64, some 6),
            (128#64, some 9), (144#64, some 8), (160#64, some 4)]
  exitArgs := [.pass 2, .pass 1, .pass 0, .abOff 208#64,
               .lane 24, .lane 1, .lane 20, .lane 3, .lane 2, .lane 22, .lane 21, .lane 23,
               .lane 5, .lane 0]
}

private def spec1f_L2 : KeccakLoopSpec := {
  params := [.pass 2, .pass 1, .pass 0, .rcBase, .rcOff,
             .lane 19, .lane 23, .lane 20, .lane 0, .lane 7, .lane 18, .lane 9, .lane 13,
             .lane 1, .lane 11, .lane 17, .lane 8, .lane 10, .lane 22, .lane 21, .lane 14,
             .lane 16, .lane 15, .lane 5, .lane 24, .lane 12]
  slots := [(16#64, none), (32#64, none), (48#64, none), (64#64, none),
            (80#64, none), (96#64, none), (112#64, none),
            (128#64, some 2), (144#64, some 3), (160#64, some 6), (176#64, some 4)]
  exitArgs := [.pass 2, .pass 1, .pass 0,
               .lane 19, .lane 23, .lane 20, .lane 0, .lane 7, .lane 18, .lane 9, .lane 13,
               .lane 1, .lane 11, .lane 17, .lane 8, .lane 10, .lane 22, .lane 21, .lane 14,
               .lane 16, .lane 15, .lane 5, .lane 24, .lane 12]
}

private def specL1 (is1f : Bool) : KeccakLoopSpec := if is1f then spec1f_L1 else spec06_L1
private def specL2 (is1f : Bool) : KeccakLoopSpec := if is1f then spec1f_L2 else spec06_L2

private theorem specL1_chk (is1f : Bool) : checkKeccakLoop (fn136 is1f) 3 6 (specL1 is1f) 8 = true := by
  cases is1f <;> decide +kernel

private theorem specL2_chk (is1f : Bool) : checkKeccakLoop (fn136 is1f) 10 13 (specL2 is1f) 8 = true := by
  cases is1f <;> decide +kernel

-- Straight-line reflective checks (`B2` post-call, `B6`, `B8→B9→B10`, `B13`)
private def l1PassBVs (is1f : Bool) : List BVal :=
  if is1f then [.pass 0, .pass 1, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6]
  else [.pass 0, .pass 1, .pass 2, .pass 3, .pass 4, .pass 5]

private def b2Env136 (is1f : Bool) : List BVal :=
  if is1f then
    [.pass 8, .const64 3#64, .pass 2, .const64 0#64, .ptr .ab0 192#64, .pass 7, .pass 9,
     .const64 4#64, .pass 0, .ptr .ab0 944#64, .rcBase, .pass 1, .pass 2, .pass 3, .pass 4,
     .pass 5, .pass 6]
  else
    [.pass 7, .const64 3#64, .pass 2, .const64 0#64, .ptr .ab0 176#64, .pass 6, .pass 8,
     .const64 4#64, .pass 0, .ptr .ab0 928#64, .rcBase, .pass 1, .pass 3, .pass 2, .pass 4,
     .pass 5]

private def b2Idxs136 (is1f : Bool) : List Nat :=
  if is1f then [85, 84, 83, 82, 81, 80, 79, 78, 77, 61, 54, 21, 26, 52, 14, 47, 19, 56, 24, 6, 29, 34, 4, 42, 9, 64, 16, 31, 49, 39, 44, 1]
  else [84, 83, 82, 81, 80, 79, 78, 77, 61, 26, 52, 16, 14, 47, 6, 29, 34, 4, 42, 39, 54, 21, 19, 56, 24, 31, 49, 9, 44, 64, 1]

private def b2Exp136 (is1f : Bool) : List BVal :=
  loopParamsBVal false .rcBase (.const64 0#64) (l1PassBVs is1f) (specL1 is1f).params

private theorem chkB2_136 (is1f : Bool) :
    checkKeccakBlockOps 17 ((blk2_136 is1f).ops.drop 9) (b2Env136 is1f)
      (dualSlotsList .ab0 (176 + off136 is1f) false ++ scratchSlotsList .ab0 (off136 is1f) 11)
      (dualSlotsList .ab0 (176 + off136 is1f) false ++ loopSlotsList (specL1 is1f).slots false)
      [(b2Idxs136 is1f, b2Exp136 is1f)] = true := by cases is1f <;> decide +kernel

private def b6In136 (is1f : Bool) : List BVal :=
  loopExitBVal .rcBase (l1PassBVs is1f) (specL1 is1f).exitArgs

private def b6T136 (is1f : Bool) : List BVal :=
  if is1f then [.pass 6, .pass 5, .pass 4, .pass 3, .pass 2, .pass 1, .rcBase, .ptr .ab0 944#64, .passAdd 0 1#64]
  else [.pass 5, .pass 4, .pass 2, .pass 3, .pass 1, .rcBase, .ptr .ab0 928#64, .passAdd 0 1#64]

private def b6F136 (is1f : Bool) : List BVal :=
  if is1f then [.pass 6, .pass 5, .pass 4, .pass 3, .pass 2, .pass 1, .rcBase, .ptr .ab0 944#64]
  else [.pass 5, .pass 4, .pass 2, .pass 3, .pass 1, .rcBase, .ptr .ab0 928#64]

private def b6TIdxs136 (is1f : Bool) : List Nat :=
  if is1f then [83, 82, 81, 80, 79, 78, 77, 76, 46] else [82, 81, 80, 79, 78, 77, 76, 46]

private def b6FIdxs136 (is1f : Bool) : List Nat :=
  if is1f then [83, 82, 81, 80, 79, 78, 77, 76] else [82, 81, 80, 79, 78, 77, 76]

private theorem chkB6_136 (is1f : Bool) :
    checkKeccakBlockOps 17 (blk6_136 is1f).ops (b6In136 is1f).reverse
      (scratchSlotsList .ab0 (176 + off136 is1f) 25 ++ loopSlotsList (specL1 is1f).slots false)
      (dualSlotsList .ab0 (176 + off136 is1f) false ++ scratchSlotsList .ab0 (off136 is1f) 11)
      [([0], [.cmpNeSub 0 1#64 1]), (b6TIdxs136 is1f, b6T136 is1f),
       (b6FIdxs136 is1f, b6F136 is1f)] = true := by cases is1f <;> decide +kernel

private def b8Env136 (is1f : Bool) : List BVal :=
  if is1f then
    [.const8 31#8, .pass 9, .pass 3, .pass 8, .ptr .ab0 736#64, .const64 208#64, .pass 6,
     .const64 0#64, .ptr .ab0 736#64, .const64 208#64, .pass 7, .pass 10, .const64 16#64,
     .const64 31#64, .pass 6, .ptr .ab0 944#64, .rcBase, .pass 5, .pass 4, .pass 0, .pass 1,
     .pass 2]
  else
    [.const8 6#8, .pass 8, .pass 2, .pass 7, .ptr .ab0 720#64, .const64 208#64, .pass 5,
     .const64 0#64, .ptr .ab0 720#64, .const64 208#64, .pass 6, .pass 9, .const64 16#64,
     .const64 6#64, .pass 5, .ptr .ab0 928#64, .rcBase, .pass 4, .pass 3, .pass 0, .pass 1]

private def b8To9Idxs136 (is1f : Bool) : List Nat :=
  if is1f then [173, 172, 171, 168, 104, 10, 5, 0, 12, 4, 7, 50, 41, 99, 30, 24, 17, 47, 6, 3, 102, 31, 29, 123, 126]
  else [155, 173, 172, 169, 132, 80, 140, 8, 3, 0, 25, 11, 82, 22, 60, 63, 5, 96, 6, 7, 99]

private def b9Exp136 (is1f : Bool) : List BVal :=
  loopParamsBVal true .rcBase (.const64 0#64) [.pass 0, .pass 1, .pass 2] (specL2 is1f).params

private theorem chkB8B9_136 (is1f : Bool) :
    checkKeccakBrChain 17 (fn136 is1f) ((blk8_136 is1f).ops.drop 14) 9 (b8To9Idxs136 is1f) 10
      (b8Env136 is1f) (b9Exp136 is1f)
      (dualSlotsList .ab0 (176 + off136 is1f) false ++ scratchSlotsList .ab0 (off136 is1f) 11 ++
       blkSlotsList .ab0 (576 + off136 is1f) 8 false ++ pad1PreSlotsList .ab0 (720 + off136 is1f) 8)
      (scratchSlotsList .ab0 (176 + off136 is1f) 25 ++ loopSlotsList (specL2 is1f).slots true ++
       blkSlotsList .ab0 (576 + off136 is1f) 8 false ++ blkSlotsList .ab0 (720 + off136 is1f) 8 true)
      false 4 = true := by cases is1f <;> decide +kernel

private def b13In06 : List BVal :=
  loopExitBVal .rcBase [.ptr (.pass 0) 0#64, .ptr (.pass 1) 0#64, .pass 2] spec06_L2.exitArgs

private theorem chkB13_06 :
    checkKeccakBlockOps 17 (blk13_136 false).ops b13In06.reverse
      (loopSlotsList spec06_L2.slots false ++ scratchSlotsList .ab0 176 25 ++
       uninit16SlotsList (.pass 0) 0 2 ++ uninit16SlotsList (.pass 1) 0 2)
      (scratchSlotsList .ab0 0 11 ++ scratchSlotsList .ab0 176 25 ++
       sqzSlotsList (.pass 0) 0 2 false ++ sqzSlotsList (.pass 1) 0 2 true)
      [([46], [.pass 2])] = true := by decide +kernel

private def b13In1f : List BVal :=
  loopExitBVal .rcBase [.pass 0, .pass 1, .pass 2] spec1f_L2.exitArgs

private def b13Args1f : List BVal :=
  [.ptr .ab0 192#64, .pass 0, .pass 2, .pass 1, .pass 2, .pass 2,
   .v128 (.lane 20), .v128 (.lane 0), .v128 (.lane 7), .v128 (.lane 18), .v128 (.lane 9), .v128 (.lane 14)]

private theorem chkB13_1f :
    checkKeccakBlockOps 17 ((blk13_136 true).ops.take 83) b13In1f.reverse
      (loopSlotsList spec1f_L2.slots false ++ scratchSlotsList .ab0 192 25 ++ [(.ab0, 8#64, .full64 2)])
      (scratchSlotsList .ab0 16 11 ++ dualSlotsList .ab0 192 false ++ [(.ab0, 8#64, .full64 2)])
      [([52, 48, 46, 44, 50, 42, 76, 75, 74, 73, 72, 63], b13Args1f)] = true := by decide +kernel

/-! ## 2. Stack Splitting, O(1) V5 Stepping Helpers, & Unified `B0–B12` Proofs -/

private theorem split_uninit_864 (ab0 : BitVec 64) :
    ptsToUninit ab0 864 =
      (ptsToUninit ab0 176 ∗ ptsToUninit (ab0 + 176#64) 400 ∗
       ptsToUninit (ab0 + 576#64) 136 ∗ ptsToUninit (ab0 + 712#64) 8 ∗
       ptsToUninit (ab0 + 720#64) 136 ∗ ptsToUninit (ab0 + 856#64) 8) := by
  have h := ptsToUninit_eq_chunks ab0 0 [176, 400, 136, 8, 136, 8] (by decide) (by decide)
  simpa [uninitChunks] using h

private theorem split_uninit_880 (ab0 : BitVec 64) :
    ptsToUninit ab0 880 =
      (ptsToUninit ab0 8 ∗ ptsToUninit (ab0 + 8#64) 8 ∗
       ptsToUninit (ab0 + 16#64) 176 ∗ ptsToUninit (ab0 + 192#64) 400 ∗
       ptsToUninit (ab0 + 592#64) 136 ∗ ptsToUninit (ab0 + 728#64) 8 ∗
       ptsToUninit (ab0 + 736#64) 136 ∗ ptsToUninit (ab0 + 872#64) 8) := by
  have h := ptsToUninit_eq_chunks ab0 0 [8, 8, 176, 400, 136, 8, 136, 8] (by decide) (by decide)
  simpa [uninitChunks] using h

private theorem split_uninit_136_pad (ab0 : BitVec 64) (off : Nat) :
    ptsToUninit (ab0 + BitVec.ofNat 64 off) 136 =
      uninitChunks ab0 off [16, 16, 16, 16, 16, 16, 16, 16, 8] :=
  ptsToUninit_eq_chunks ab0 off [16, 16, 16, 16, 16, 16, 16, 16, 8] (by decide) (by decide)

private theorem merge_zero_136_pad (ab0 : BitVec 64) (off : Nat) :
    ptsTo (ab0 + BitVec.ofNat 64 off) .full (List.replicate 136 0#8) =
      zeroChunks ab0 off [16, 16, 16, 16, 16, 16, 16, 16, 8] :=
  ptsTo_zeroChunks_eq ab0 off [16, 16, 16, 16, 16, 16, 16, 16, 8] (by decide) (by decide)

private abbrev q136 (m : List (BitVec 8)) : Nat := m.length / 136
private abbrev r136 (m : List (BitVec 8)) : Nat := m.length % 136
private abbrev tail136 (m : List (BitVec 8)) : List (BitVec 8) := m.drop (136 * q136 m)
private abbrev rcAddr (pl : LinkPlacement) : BitVec 64 := pl.atomAddr keccakRcAtom.id
private abbrev slicePts (desc : BitVec 64) (dq : Dfrac) (p0 p1 : BitVec 64)
    (m0 m1 : List (BitVec 8)) : SepProp :=
  ptsTo desc dq (keccakSlicePairBytes p0 m0.length p1 m1.length)

private abbrev wp136 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (is1f : Bool)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (bid : ProofLib.V4.BlockId) (args : List Val) : SepProp :=
  wpBlockTerm arm64V4Arch .erased (envCtx136 pl is1f) { tlsBase := 0#64 } (fn136 is1f) ab
    post tailPost (fun out _ => onExit out) bid args

private theorem bv64_add_ofNat (a : BitVec 64) (m n : Nat) :
    (a + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = a + BitVec.ofNat 64 ((m + n) % 2 ^ 64) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

private theorem umulh_magic136_lsr7_eq_div {len : Nat} (hlt32 : len < 2 ^ 32) :
    BitVec.ofNat ProofLib.V4.W.w64.bits
      ((BitVec.ofNat 64 len).toNat *
        (ProofLib.V4.bvInsertBits 0 16 (0#64 ||| 17361641481138401520#64) 61681#64).toNat /
       2 ^ ProofLib.V4.W.w64.bits) >>> ((7#64 : BitVec 64).toNat % ProofLib.V4.W.w64.bits) =
    BitVec.ofNat 64 (len / 136) := by
  have hm : (ProofLib.V4.bvInsertBits 0 16 (0#64 ||| 17361641481138401520#64) 61681#64).toNat =
      0xf0f0f0f0f0f0f0f1 := rfl
  rw [hm]
  apply BitVec.eq_of_toNat_eq
  simp only [ProofLib.V4.W.bits, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (by omega : len < 18446744073709551616),
    Nat.mod_eq_of_lt (by omega : len * 17361641481138401521 / 18446744073709551616 < 18446744073709551616),
    Nat.mod_eq_of_lt (by omega : len / 136 < 18446744073709551616)]
  omega

private theorem wpOps_call_wand {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : ProofLib.V4.SymId} {cc : ProofLib.V4.CallConvId} {argVars : List ProofLib.V4.VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    (spec : ProofLib.V4.V4CallSpec SepProp) (hCall : envCtx.calls sym cc spec) :
    (spec.pre (envGetList env argVars) ∗
     (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗
       wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (retVals.reverse ++ env) k)) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.call sym cc argVars :: rest) env k :=
  ProofLib.Arm64.V4.wpOps_cons_call_erased hCall fun retVals => by
    ipm enter as [hk, hpost]; ipm have hk' from hyp hk with [val retVals]
    ipm goal apply hyp hk'; ipm goal exact hpost

private theorem wpOps_store_uninit_wand {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : ProofLib.V4.MemW} {addrVar valVar : ProofLib.V4.VarId} {addr : BitVec 64}
    {bs : List (BitVec 8)} {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    (ptsToUninit addr w.bytes ∗
     ⌜(ProofLib.V4.envGet env addrVar).as64 = addr ∧
       Val.encodeLE w (ProofLib.V4.envGet env valVar) = bs⌝ ∗
     (ptsTo addr .full bs -∗
       wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k)) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addrVar valVar :: rest) env k := by
  ipm enter as [hu, pure hp, hk]
  rcases hp with ⟨hAddr, hBs⟩
  subst hBs
  ipm exit
  refine Entails.trans ?_ (ProofLib.Arm64.V4.wpOps_cons_store_uninit_erased
    (P := ptsTo addr .full (Val.encodeLE w (ProofLib.V4.envGet env valVar)) -∗
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) hAddr (by
      ipm enter as [hk', hpt]; ipm goal apply hyp hk'; ipm goal exact hpt))
  ipm enter as [_, hu, hk]; ipm frame

private theorem wpOps_store_full_wand {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : ProofLib.V4.MemW} {addrVar valVar : ProofLib.V4.VarId} {addr : BitVec 64}
    {oldBs newBs : List (BitVec 8)} {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    (ptsTo addr .full oldBs ∗
     ⌜(ProofLib.V4.envGet env addrVar).as64 = addr ∧ oldBs.length = w.bytes ∧
       Val.encodeLE w (ProofLib.V4.envGet env valVar) = newBs⌝ ∗
     (ptsTo addr .full newBs -∗
       wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k)) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addrVar valVar :: rest) env k := by
  ipm enter as [hpt, pure hp, hk]
  rcases hp with ⟨hAddr, hLen, hBs⟩
  subst hBs
  ipm exit
  refine Entails.trans ?_ (ProofLib.Arm64.V4.wpOps_cons_store_full_erased
    (P := ptsTo addr .full (Val.encodeLE w (ProofLib.V4.envGet env valVar)) -∗
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) hAddr hLen (by
      ipm enter as [hk', hpt']; ipm goal apply hyp hk'; ipm goal exact hpt'))
  ipm enter as [_, hpt, hk]; ipm frame

private theorem wpOps_load_wand {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : ProofLib.V4.MemW} {addrVar : ProofLib.V4.VarId} {addr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {v : Val} {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    (ptsTo addr dq bs ∗
     ⌜(ProofLib.V4.envGet env addrVar).as64 = addr ∧ bs.length = w.bytes ∧
       Val.decodeLE w bs = v⌝ ∗
     (ptsTo addr dq bs -∗
       wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) k)) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load w addrVar :: rest) env k := by
  ipm enter as [hpt, pure hp, hk]
  rcases hp with ⟨hAddr, hLen, hVal⟩
  ipm exit
  refine Entails.trans ?_ (ProofLib.Arm64.V4.wpOps_cons_load_val_erased (dq := dq)
    (P := ptsTo addr dq bs -∗ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) k)
    hAddr hLen hVal (by
      ipm enter as [hk', hpt']; ipm goal apply hyp hk'; ipm goal exact hpt'))
  ipm enter as [_, hpt, hk]; ipm frame

private theorem wpOps_isaRaw_280_wand {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {v : BitVec 128} {var : ProofLib.V4.VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} :
    (⌜envGetList env [var] = [.v128 v]⌝ ∗
     (∀ₛ v' : BitVec 128, ⌜v'.truncate 64 = v.truncate 64⌝ -∗
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.v128 v' :: env) k)) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 280 [var] :: rest) env k := by
  ipm enter as [pure hIns, hk]
  ipm exit
  exact ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 hIns fun v' hv' => by
    ipm enter as [_, hk']; ipm have hk'' from hyp hk' with [val v']; ipm goal apply hyp hk''
    ipm goal pure; exact hv'

private theorem wpOps_skipPure_entails {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (ops : List Op) (env : List Val) (k : List Val → SepProp) :
    let res := ProofLib.Arm64.V4.evalPurePrefix envCtx.symAddr ab cfg.tlsBase ops env
    wpOps arm64V4Arch .erased envCtx cfg ab onExit res.2 res.1 k ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k :=
  ProofLib.Arm64.V4.wpOps_skipPure_erased (Entails.refl _)

private theorem wpOps_append_entails {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (ops1 ops2 : List Op) (env : List Val) (k : List Val → SepProp) :
    wpOps arm64V4Arch .erased envCtx cfg ab onExit ops1 env
      (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit ops2 env' k) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit (ops1 ++ ops2) env k :=
  Entails.of_eq (wpOps_append arm64V4Arch .erased envCtx cfg ab onExit ops1 ops2 env k).symm

private theorem wpOps_load_elim_scratch {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : ProofLib.V4.MemW} {av : ProofLib.V4.VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} (base : BitVec 64) (off n : Nat) (hn : 16 * n ≤ 2 ^ 64) :
    (ptsToUninit (base + BitVec.ofNat 64 off) (16 * n) ∗
     (scratchChain base off n -∗
       wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load w av :: rest) env k)) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load w av :: rest) env k :=
  @uninit16s_elim_scratchChain _
    (ProofLib.Arm64.V5.instElimUninitArm64WpOpsLoad envCtx cfg ab onExit w av rest env k)
    base off n hn

private theorem wpTerm_condBr_false_entails {envCtx : Arm64EnvCtx}
    {bid tTgt fTgt : ProofLib.V4.BlockId}
    {wpBlk : ProofLib.V4.BlockId → List Val → SepProp} {onRet onPanic : List Val → SepProp}
    {c : ProofLib.V4.VarId} {tArgs fArgs : List ProofLib.V4.VarId} {env : List Val} :
    (⌜(ProofLib.V4.envGet env c).asBool = false⌝ ∗ wpBlk fTgt (envGetList env fArgs)) ⊢
    wpTerm arm64V4Arch .erased envCtx bid wpBlk onRet onPanic
      (ProofLib.V4.Term.condBr c tTgt tArgs fTgt fArgs) env := by
  ipm enter as [pure hCond, hk]
  ipm goal apply by ProofLib.Arm64.V4.wpTerm_condBr_false_erased hCond (Entails.refl _)
  ipm goal exact hk

private theorem wpTerm_condBr_erased_entails {envCtx : Arm64EnvCtx}
    {bid tTgt fTgt : ProofLib.V4.BlockId}
    {wpBlk : ProofLib.V4.BlockId → List Val → SepProp} {onRet onPanic : List Val → SepProp}
    {c : ProofLib.V4.VarId} {tArgs fArgs : List ProofLib.V4.VarId} {env : List Val} :
    (if (ProofLib.V4.envGet env c).asBool then wpBlk tTgt (envGetList env tArgs)
     else wpBlk fTgt (envGetList env fArgs)) ⊢
    wpTerm arm64V4Arch .erased envCtx bid wpBlk onRet onPanic
      (ProofLib.V4.Term.condBr c tTgt tArgs fTgt fArgs) env :=
  ProofLib.Arm64.V4.wpTerm_condBr_erased (Entails.refl _)

local macro "dsimp_pure136" : tactic => `(tactic|
  simp only [ProofLib.Arm64.V4.evalPurePrefix, ProofLib.V4.evalCorePureOp,
    ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, ProofLib.V4.Val.as64,
    ProofLib.V4.Val.asBool, envGetList, List.map, ProofLib.V4.envGet,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, BitVec.ofInt_ofNat, ↓reduceDIte])

local macro "step_su16_136" addr:term:arg u:ident z:ipmPat : tactic => `(tactic| (
  ipm goal apply by wpOps_skipPure_entails _ _ _
  dsimp_pure136
  ipm goal apply by wpOps_store_uninit_wand (addr := $addr) (bs := List.replicate 16 0#8)
  ipm goal split left [$u]; · ipm goal exact $u
  ipm goal split left []
  · ipm goal pure
    exact ⟨by simp only [ProofLib.V4.envGet, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        ProofLib.V4.Val.as64, bv64_add_ofNat, Nat.reduceAdd, Nat.reducePow, Nat.reduceMod,
        BitVec.add_zero],
      leBytes128_zero_eq⟩
  ipm intro $z))

local macro "step_su8_136" addr:term:arg u:ident z:ipmPat : tactic => `(tactic| (
  ipm goal apply by wpOps_skipPure_entails _ _ _
  dsimp_pure136
  ipm goal apply by wpOps_store_uninit_wand (addr := $addr) (bs := List.replicate 8 0#8)
  ipm goal split left [$u]; · ipm goal exact $u
  ipm goal split left []
  · ipm goal pure
    exact ⟨by simp only [ProofLib.V4.envGet, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        ProofLib.V4.Val.as64, bv64_add_ofNat, Nat.reduceAdd, Nat.reducePow, Nat.reduceMod,
        BitVec.add_zero],
      leBytes64_zero_eq⟩
  ipm intro $z))

private structure B7Facts (ab0 : BitVec 64) (padOff : Nat) (p0 : BitVec 64) (ds : BitVec 8)
    (dq0 : Dfrac) (m : List (BitVec 8)) where
  rem0_len : (tail136 m).length = r136 m
  rem0_lt : (tail136 m).length < 136
  rem0_eq : tail136 m = m.drop (q136 m * 136)
  mul_q : ((BitVec.ofNat 64 (q136 m) + (BitVec.ofNat 64 (q136 m) <<< 4)) <<< 3) =
    BitVec.ofNat 64 (136 * q136 m)
  sub_q : BitVec.ofNat 64 m.length - BitVec.ofNat 64 (136 * q136 m) = BitVec.ofNat 64 (r136 m)
  mc0_dst : (ab0 + BitVec.ofNat 64 padOff).toNat + r136 m ≤ 2 ^ 64
  mc0_src : (p0 + BitVec.ofNat 64 (136 * q136 m)).toNat + r136 m ≤ 2 ^ 64
  sp_msg0 : ptsTo p0 dq0 m =
    (ptsTo p0 dq0 (m.take (136 * q136 m)) ∗
     ptsTo (p0 + BitVec.ofNat 64 (136 * q136 m)) dq0 (tail136 m))
  sp0_strb : ptsTo (ab0 + BitVec.ofNat 64 padOff + BitVec.ofNat 64 (r136 m)) .full
      (List.replicate (136 - r136 m) 0#8) =
    (ptsTo (ab0 + BitVec.ofNat 64 padOff + BitVec.ofNat 64 (r136 m)) .full [0#8] ∗
     ptsTo (ab0 + BitVec.ofNat 64 padOff + BitVec.ofNat 64 (r136 m + 1)) .full
       (List.replicate (136 - 1 - r136 m) 0#8))
  hm0_strb : (ptsTo (ab0 + BitVec.ofNat 64 padOff) .full (tail136 m) ∗
     ptsTo (ab0 + BitVec.ofNat 64 padOff + BitVec.ofNat 64 (r136 m)) .full [ds] ∗
     ptsTo (ab0 + BitVec.ofNat 64 padOff + BitVec.ofNat 64 (r136 m + 1)) .full
       (List.replicate (136 - 1 - r136 m) 0#8)) =
    ptsTo (ab0 + BitVec.ofNat 64 padOff) .full (padPreLast 136 ds (tail136 m))
  hsp0_last : ptsTo (ab0 + BitVec.ofNat 64 padOff) .full (padPreLast 136 ds (tail136 m)) =
    (ptsTo (ab0 + BitVec.ofNat 64 padOff) .full ((padPreLast 136 ds (tail136 m)).take 135) ∗
     ptsTo (ab0 + BitVec.ofNat 64 (padOff + 135)) .full [(padPreLast 136 ds (tail136 m)).getD 135 0#8])
  hm0_last : (ptsTo (ab0 + BitVec.ofNat 64 padOff) .full
        ((padPreLast 136 ds (m.drop (q136 m * 136))).take 135) ∗
     ptsTo (ab0 + BitVec.ofNat 64 (padOff + 135)) .full
       [(padPreLast 136 ds (m.drop (q136 m * 136))).getD 135 0#8 ||| 0x80#8]) =
    ptsTo (ab0 + BitVec.ofNat 64 padOff) .full (keccakLastBlock 136 ds m)

private theorem mkB7Facts (ab0 : BitVec 64) (padOff : Nat) (p0 : BitVec 64) (ds : BitVec 8)
    (dq0 : Dfrac) (msg0 : List (BitVec 8))
    (hds80 : ds &&& 0x80#8 = 0#8) (hlt32 : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64)
    (hpad0_bnd : (ab0 + BitVec.ofNat 64 padOff).toNat + 136 ≤ 2 ^ 64) :
    B7Facts ab0 padOff p0 ds dq0 msg0 := by
  have hdiv0 := Nat.div_add_mod msg0.length 136
  have hle0 : (msg0.length / 136) * 136 ≤ msg0.length := by omega
  have hrem_len : (msg0.drop (136 * (msg0.length / 136))).length = msg0.length % 136 := by simp; omega
  have hrem_lt : (msg0.drop (136 * (msg0.length / 136))).length < 136 := by
    rw [hrem_len]; exact Nat.mod_lt _ (by decide)
  refine ⟨hrem_len, hrem_lt, by rw [Nat.mul_comm], add_lsl4_lsl3_eq_mul136 _, ?_,
    by dsimp only [r136]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bv64_sub_of_le_nat (by dsimp only [q136]; omega) (by omega)]
    congr 1; dsimp only [q136, r136]; omega
  · have := rem136_src_bound (p := p0) (len := msg0.length) (q := msg0.length / 136) hle0 hp0_bnd
    rwa [show msg0.length - (msg0.length / 136) * 136 = msg0.length % 136 by omega] at this
  · have h := ptsTo_split_drop p0 dq0 msg0 ((msg0.length / 136) * 136) hle0 (by omega)
    rwa [Nat.mul_comm] at h
  · exact pad_pre_strb (ab0 + BitVec.ofNat 64 padOff) (rateBytes := 136)
      (remLen := msg0.length % 136) (by omega) (by decide)
  · have h := pad_after_strb_merge (ab0 + BitVec.ofNat 64 padOff) (rateBytes := 136) ds
      (msg0.drop (136 * (msg0.length / 136))) hrem_lt (by decide)
    rwa [hrem_len] at h
  · simpa only [AtomSep.atomAddr_add_off_add] using
      pad0_split_last (ab0 + BitVec.ofNat 64 padOff) (rateBytes := 136) (by decide) ds
        (msg0.drop (136 * (msg0.length / 136))) hrem_lt (by decide)
  · simpa only [AtomSep.atomAddr_add_off_add] using
      pad0_merge_last (ab0 + BitVec.ofNat 64 padOff) (rateBytes := 136) (by decide)
        (ds := ds) hds80 msg0 (by decide)

private def b1Args (pl : LinkPlacement) (ab0 desc len q out0 out1 : BitVec 64)
    (outLen? : Option (BitVec 64)) : List Val :=
  match outLen? with
  | none =>
    [.int .w64 out1, .int .w64 out0, .int .w64 desc, .int .w64 len,
     .int .w64 q, .int .w64 (rcAddr pl), .int .w64 (ab0 + 928#64)]
  | some ol =>
    [.int .w64 ol, .int .w64 out1, .int .w64 out0, .int .w64 len, .int .w64 desc,
     .int .w64 q, .int .w64 (rcAddr pl), .int .w64 (ab0 + 944#64)]

private def b8Args (pl : LinkPlacement) (ab0 desc q136v rem : BitVec 64)
    (out0 out1 : BitVec 64) (outLen? : Option (BitVec 64)) : List Val :=
  match outLen? with
  | none =>
    [.int .w64 out1, .int .w64 out0, .int .w64 desc, .int .w64 q136v,
     .int .w64 (rcAddr pl), .int .w64 (ab0 + 928#64), .int .w64 rem, .int .w64 6#64]
  | some ol =>
    [.int .w64 ol, .int .w64 out1, .int .w64 out0, .int .w64 desc, .int .w64 q136v,
     .int .w64 (rcAddr pl), .int .w64 (ab0 + 944#64), .int .w64 rem, .int .w64 31#64]

private def l2ExitPass (ab0 out0 out1 : BitVec 64) (outLen? : Option (BitVec 64)) : List Val :=
  match outLen? with
  | none => [.int .w64 out0, .int .w64 out1, .int .w64 (ab0 + 720#64)]
  | some ol => [.int .w64 out0, .int .w64 out1, .int .w64 ol]

private theorem blk0_06_term_eq :
    (blk0_136 false).term =
      ProofLib.V4.Term.condBr 0 7 [53, 51, 48, 61, 29, 40, 64] 1 [53, 51, 48, 61, 29, 40, 64] := rfl

private theorem blk0_1f_term_eq :
    (blk0_136 true).term =
      ProofLib.V4.Term.condBr 0 7 [54, 56, 51, 64, 49, 32, 41, 67] 1 [54, 56, 51, 64, 49, 32, 41, 67] := rfl

private theorem blk7_06_term_eq :
    (blk7_136 false).term =
      ProofLib.V4.Term.condBr 0 14 [] 8 [77, 76, 75, 61, 72, 71, 51, 42] := rfl

private theorem blk7_1f_term_eq :
    (blk7_136 true).term =
      ProofLib.V4.Term.condBr 0 14 [] 8 [78, 77, 76, 74, 61, 72, 71, 51, 42] := rfl

local macro "step_zero_state25" ab:ident stOff:term:arg hu400:ident hst:ipmPat : tactic => `(tactic| (
  have hsp400 := ptsToUninit_eq_chunks ($ab 0) $stOff (List.replicate 25 16) (by decide) (by decide)
  simp only [uninitChunks, List.replicate, List.sum_cons, List.sum_nil, Nat.reduceAdd] at hsp400
  ipm have [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15,
    u16, u17, u18, u19, u20, u21, u22, u23, u24] consuming $hu400 by Entails.of_eq hsp400
  step_su16_136 ($ab 0 + BitVec.ofNat 64 ($stOff + 16)) u1 z1; step_su16_136 ($ab 0 + BitVec.ofNat 64 ($stOff + 32)) u2 z2
  step_su16_136 ($ab 0 + BitVec.ofNat 64 ($stOff + 48)) u3 z3; step_su16_136 ($ab 0 + BitVec.ofNat 64 ($stOff + 64)) u4 z4
  step_su16_136 ($ab 0 + BitVec.ofNat 64 ($stOff + 80)) u5 z5; step_su16_136 ($ab 0 + BitVec.ofNat 64 ($stOff + 96)) u6 z6
  step_su16_136 ($ab 0 + BitVec.ofNat 64 ($stOff + 112)) u7 z7; step_su16_136 ($ab 0 + BitVec.ofNat 64 ($stOff + 128)) u8 z8
  step_su16_136 ($ab 0 + BitVec.ofNat 64 ($stOff + 144)) u9 z9; step_su16_136 ($ab 0 + BitVec.ofNat 64 ($stOff + 160)) u10 z10
  step_su16_136 ($ab 0 + BitVec.ofNat 64 ($stOff + 176)) u11 z11; step_su16_136 ($ab 0 + BitVec.ofNat 64 ($stOff + 192)) u12 z12
  step_su16_136 ($ab 0 + BitVec.ofNat 64 ($stOff + 208)) u13 z13; step_su16_136 ($ab 0 + BitVec.ofNat 64 ($stOff + 224)) u14 z14
  step_su16_136 ($ab 0 + BitVec.ofNat 64 ($stOff + 240)) u15 z15; step_su16_136 ($ab 0 + BitVec.ofNat 64 ($stOff + 256)) u16 z16
  step_su16_136 ($ab 0 + BitVec.ofNat 64 ($stOff + 272)) u17 z17; step_su16_136 ($ab 0 + BitVec.ofNat 64 ($stOff + 288)) u18 z18
  step_su16_136 ($ab 0 + BitVec.ofNat 64 ($stOff + 304)) u19 z19; step_su16_136 ($ab 0 + BitVec.ofNat 64 ($stOff + 320)) u20 z20
  step_su16_136 ($ab 0 + BitVec.ofNat 64 ($stOff + 336)) u21 z21; step_su16_136 ($ab 0 + BitVec.ofNat 64 ($stOff + 352)) u22 z22
  step_su16_136 ($ab 0 + BitVec.ofNat 64 ($stOff + 368)) u23 z23; step_su16_136 ($ab 0 + BitVec.ofNat 64 ($stOff + 384)) u24 z24
  step_su16_136 ($ab 0 + BitVec.ofNat 64 $stOff) u0 z0
  have hz400_eq : ptsTo ($ab 0 + BitVec.ofNat 64 $stOff) .full
      (packDualState keccakZeroState keccakZeroState) =
      zeroChunks ($ab 0) $stOff (List.replicate 25 16) := by
    have h := ptsTo_zeroChunks_eq ($ab 0) $stOff (List.replicate 25 16) (by decide) (by decide)
    rw [show (List.replicate 25 16).sum = 400 from rfl] at h
    rw [packDualState_zero]; exact h
  simp only [zeroChunks, List.replicate, Nat.reduceAdd] at hz400_eq
  ipm have $hst consuming [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15,
    z16, z17, z18, z19, z20, z21, z22, z23, z24] by Entails.of_eq hz400_eq.symm))

private theorem b0_zero_136_06 {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {dqDesc : Dfrac} {desc out0 out1 : BitVec 64} {len : Nat}
    {post tailPost : List Val → SepProp} (hlt32 : len < 2 ^ 32) :
    ((ptsTo (desc + 8#64) dqDesc (leBytes64 (BitVec.ofNat 64 len)) ∗
      ptsToUninit (ab 0) 176 ∗ ptsToUninit (ab 0 + 176#64) 400) ∗
     ((ptsTo (desc + 8#64) dqDesc (leBytes64 (BitVec.ofNat 64 len)) ∗
       scratchChain (ab 0) 0 11 ∗
       ptsTo (ab 0 + 176#64) .full (packDualState keccakZeroState keccakZeroState)) -∗
      (if len < 136 then
        wp136 onExit pl false ab post tailPost 7
          (b1Args pl (ab 0) desc (BitVec.ofNat 64 len) (BitVec.ofNat 64 (len / 136)) out0 out1 none)
       else
        wp136 onExit pl false ab post tailPost 1
          (b1Args pl (ab 0) desc (BitVec.ofNat 64 len) (BitVec.ofNat 64 (len / 136)) out0 out1 none)))) ⊢
    wp136 onExit pl false ab post tailPost 0 [.int .w64 desc, .int .w64 out0, .int .w64 out1] := by
  refine ProofLib.Arm64.V4.wpBlockTerm_step_erased (blk := blk0_136 false) rfl ?_
  ipm enter as [[hd1, hu176, hu400], hcont]
  set k0 := (fun env' => wpTerm arm64V4Arch .erased (envCtx136 pl false) 0
    (wp136 onExit pl false ab post tailPost) post tailPost (blk0_136 false).term env')
  simp only [blk0_136, fn136, Bool.false_eq_true, ↓reduceIte, mlkemV5Keccak2_136_06_l1,
    List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
    List.reverse, List.reverseAux]
  -- ops 0..3: ldr len0 from desc + 8 (also materialize scratchChain at .load head)
  ipm goal apply by wpOps_skipPure_entails _ _ _
  dsimp_pure136
  ipm goal apply by wpOps_load_elim_scratch (ab 0) 0 11 (by decide)
  ipm goal split left [hu176]; · rw [BitVec.add_zero]; ipm goal exact hu176
  ipm intro hscr
  ipm goal apply by wpOps_load_wand (addr := desc + 8#64) (dq := dqDesc)
    (bs := leBytes64 (BitVec.ofNat 64 len)) (v := .int .w64 (BitVec.ofNat 64 len))
  ipm goal split left [hd1]; · ipm goal exact hd1
  ipm goal split left []
  · ipm goal pure
    exact ⟨rfl, AtomSep.length_leBytes64 _,
      by simp [Val.decodeLE, AtomSep.Pure.word64OfBytesLE_leBytes64]⟩
  ipm intro hd1
  -- ops 4..88: zero 400B state at ab 0 + 176..575
  step_zero_state25 ab 176 hu400 hst
  -- op 89: boolNot -> nil -> k0 -> condBr
  ipm goal apply by wpOps_skipPure_entails _ _ _
  dsimp_pure136
  ipm goal apply by ProofLib.Arm64.V4.wpOps_nil_erased (Entails.refl _)
  ipm goal apply by (show _ ⊢ k0 _ from by
    dsimp only [k0]; rw [blk0_06_term_eq]; exact wpTerm_condBr_erased_entails)
  simp only [ProofLib.V4.envGet, envGetList, List.map, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.asBool]
  have hcond : (!ProofLib.V4.evalCmpPred .uge .w64 (BitVec.ofNat 64 len) 136#64) = decide (len < 136) := by
    simp only [ProofLib.V4.evalCmpPred, BitVec.ule, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show len < 2 ^ 64 by omega), show (136#64 : BitVec 64).toNat = 136 from rfl]
    by_cases h : len < 136 <;> simp [h, show 136 ≤ len ↔ ¬len < 136 by omega]
  rw [hcond, umulh_magic136_lsr7_eq_div hlt32,
    show (envCtx136 pl false).symAddr 0 + 0#64 = rcAddr pl by simp [envCtx136, rcAddr],
    show (0#64 : BitVec 64) ||| out1 = out1 from BitVec.zero_or,
    show (0#64 : BitVec 64) ||| out0 = out0 from BitVec.zero_or,
    show (0#64 : BitVec 64) ||| desc = desc from BitVec.zero_or]
  by_cases hlt : len < 136 <;> simp only [hlt, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;>
    (ipm goal apply hyp hcont; ipm frame)

private theorem b0_zero_136_1f {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {dqDesc : Dfrac} {desc out0 outLen0 out1 outLen1 : BitVec 64}
    {len : Nat} {post tailPost : List Val → SepProp} (hlt32 : len < 2 ^ 32) :
    ((ptsTo (desc + 8#64) dqDesc (leBytes64 (BitVec.ofNat 64 len)) ∗
      ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 176 ∗ ptsToUninit (ab 0 + 192#64) 400) ∗
     ((ptsTo (desc + 8#64) dqDesc (leBytes64 (BitVec.ofNat 64 len)) ∗
       ptsTo (ab 0 + 8#64) .full (leBytes64 outLen1) ∗
       scratchChain (ab 0) 16 11 ∗
       ptsTo (ab 0 + 192#64) .full (packDualState keccakZeroState keccakZeroState)) -∗
      (if len < 136 then
        wp136 onExit pl true ab post tailPost 7
          (b1Args pl (ab 0) desc (BitVec.ofNat 64 len) (BitVec.ofNat 64 (len / 136)) out0 out1 (some outLen0))
       else
        wp136 onExit pl true ab post tailPost 1
          (b1Args pl (ab 0) desc (BitVec.ofNat 64 len) (BitVec.ofNat 64 (len / 136)) out0 out1 (some outLen0))))) ⊢
    wp136 onExit pl true ab post tailPost 0
      [.int .w64 desc, .int .w64 out0, .int .w64 outLen0, .int .w64 out1, .int .w64 outLen1] := by
  refine ProofLib.Arm64.V4.wpBlockTerm_step_erased (blk := blk0_136 true) rfl ?_
  ipm enter as [[hd1, hu8, hu176, hu400], hcont]
  set k0 := (fun env' => wpTerm arm64V4Arch .erased (envCtx136 pl true) 0
    (wp136 onExit pl true ab post tailPost) post tailPost (blk0_136 true).term env')
  simp only [blk0_136, fn136, ↓reduceIte, mlkemV5Keccak2_136_1f_l1,
    List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
    List.reverse, List.reverseAux]
  -- ops 0..3: ldr len0 from desc + 8 (also materialize scratchChain at .load head)
  ipm goal apply by wpOps_skipPure_entails _ _ _
  dsimp_pure136
  ipm goal apply by wpOps_load_elim_scratch (ab 0) 16 11 (by decide)
  ipm goal split left [hu176]; · ipm goal exact hu176
  ipm intro hscr
  ipm goal apply by wpOps_load_wand (addr := desc + 8#64) (dq := dqDesc)
    (bs := leBytes64 (BitVec.ofNat 64 len)) (v := .int .w64 (BitVec.ofNat 64 len))
  ipm goal split left [hd1]; · ipm goal exact hd1
  ipm goal split left []
  · ipm goal pure
    exact ⟨rfl, AtomSep.length_leBytes64 _,
      by simp [Val.decodeLE, AtomSep.Pure.word64OfBytesLE_leBytes64]⟩
  ipm intro hd1
  -- ops 4..28: store outLen1 at ab 0 + 8
  ipm goal apply by wpOps_skipPure_entails _ _ _
  dsimp_pure136
  ipm goal apply by wpOps_store_uninit_wand (addr := ab 0 + 8#64) (bs := leBytes64 outLen1)
  ipm goal split left [hu8]; · ipm goal exact hu8
  ipm goal split left []
  · ipm goal pure; exact ⟨rfl, rfl⟩
  ipm intro hol1
  -- ops 29..92: zero 400B state at ab 0 + 192..591
  step_zero_state25 ab 192 hu400 hst
  -- op 93: boolNot -> nil -> k0 -> condBr
  ipm goal apply by wpOps_skipPure_entails _ _ _
  dsimp_pure136
  ipm goal apply by ProofLib.Arm64.V4.wpOps_nil_erased (Entails.refl _)
  ipm goal apply by (show _ ⊢ k0 _ from by
    dsimp only [k0]; rw [blk0_1f_term_eq]; exact wpTerm_condBr_erased_entails)
  simp only [ProofLib.V4.envGet, envGetList, List.map, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.asBool]
  have hcond : (!ProofLib.V4.evalCmpPred .uge .w64 (BitVec.ofNat 64 len) 136#64) = decide (len < 136) := by
    simp only [ProofLib.V4.evalCmpPred, BitVec.ule, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show len < 2 ^ 64 by omega), show (136#64 : BitVec 64).toNat = 136 from rfl]
    by_cases h : len < 136 <;> simp [h, show 136 ≤ len ↔ ¬len < 136 by omega]
  rw [hcond, umulh_magic136_lsr7_eq_div hlt32,
    show (envCtx136 pl true).symAddr 0 + 0#64 = rcAddr pl by simp [envCtx136, rcAddr],
    show (0#64 : BitVec 64) ||| outLen0 = outLen0 from BitVec.zero_or,
    show (0#64 : BitVec 64) ||| out1 = out1 from BitVec.zero_or,
    show (0#64 : BitVec 64) ||| out0 = out0 from BitVec.zero_or,
    show (0#64 : BitVec 64) ||| desc = desc from BitVec.zero_or]
  by_cases hlt : len < 136 <;> simp only [hlt, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;>
    (ipm goal apply hyp hcont; ipm frame)

local macro "prove_b7_136" is1f:term:max pad0Off:term:max pad1Off:term:max ds:term:max
    termEq:ident pl:ident onExit:ident ab:ident dqDesc:ident dq0:ident desc:ident p0:ident
    msg0:ident msg1:ident post:ident tailPost:ident hlen_eq:ident hlt32:ident hp0_bnd:ident
    hpad0_bnd:ident : tactic => `(tactic| (
  have bf := mkB7Facts ($ab 0) $pad0Off $p0 $ds $dq0 $msg0 (by decide) $hlt32 $hp0_bnd $hpad0_bnd
  have hrep := replicate_split_at ($ab 0 + BitVec.ofNat 64 $pad0Off) (rateBytes := 136)
    (remLen := r136 $msg0) (Nat.le_of_lt (Nat.mod_lt ($msg0).length (show 0 < 136 by decide))) (by decide)
  refine ProofLib.Arm64.V4.wpBlockTerm_step_erased (blk := blk7_136 $is1f) rfl ?_
  ipm enter as [[hd0, hd3, hm0, hupad0, hupad1], hcont]
  have hsp0 := split_uninit_136_pad ($ab 0) $pad0Off
  simp only [uninitChunks, Nat.reduceAdd] at hsp0
  ipm have [u0, u1, u2, u3, u4, u5, u6, u7, u8] consuming hupad0 by Entails.of_eq hsp0
  set k7 := (fun env' => wpTerm arm64V4Arch .erased (envCtx136 $pl $is1f) 7
    (wp136 $onExit $pl $is1f $ab $post $tailPost) $post $tailPost (blk7_136 $is1f).term env')
  simp only [blk7_136, fn136, Bool.false_eq_true, ↓reduceIte,
    mlkemV5Keccak2_136_06_l1, mlkemV5Keccak2_136_1f_l1,
    List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, b1Args, List.reverse, List.reverseAux]
  -- ops 0..7: store 0#64 at pad0 + 128
  step_su8_136 ($ab 0 + BitVec.ofNat 64 ($pad0Off + 128)) u8 z8
  -- ops 8..11: load p0 from desc
  ipm goal apply by wpOps_skipPure_entails _ _ _
  dsimp_pure136
  ipm goal apply by wpOps_load_wand (addr := $desc) (dq := $dqDesc) (bs := leBytes64 $p0)
    (v := .int .w64 $p0)
  ipm goal split left [hd0]; · ipm goal exact hd0
  ipm goal split left []
  · ipm goal pure
    exact ⟨rfl, AtomSep.length_leBytes64 $p0,
      by simp [Val.decodeLE, AtomSep.Pure.word64OfBytesLE_leBytes64]⟩
  ipm intro hd0
  -- ops 12..34: 8x 16B zero-stores into pad0
  step_su16_136 ($ab 0 + BitVec.ofNat 64 $pad0Off) u0 z0; step_su16_136 ($ab 0 + BitVec.ofNat 64 ($pad0Off + 16)) u1 z1
  step_su16_136 ($ab 0 + BitVec.ofNat 64 ($pad0Off + 32)) u2 z2; step_su16_136 ($ab 0 + BitVec.ofNat 64 ($pad0Off + 48)) u3 z3
  step_su16_136 ($ab 0 + BitVec.ofNat 64 ($pad0Off + 64)) u4 z4; step_su16_136 ($ab 0 + BitVec.ofNat 64 ($pad0Off + 80)) u5 z5
  step_su16_136 ($ab 0 + BitVec.ofNat 64 ($pad0Off + 96)) u6 z6; step_su16_136 ($ab 0 + BitVec.ofNat 64 ($pad0Off + 112)) u7 z7
  -- Merge zero pad0, split at remLen, split msg0 at 136*q
  have hzp0_eq := merge_zero_136_pad ($ab 0) $pad0Off
  simp only [zeroChunks, Nat.reduceAdd] at hzp0_eq
  ipm have hpad0 consuming [z0, z1, z2, z3, z4, z5, z6, z7, z8] by Entails.of_eq hzp0_eq.symm
  ipm have [hpad0_pre, hpad0_tail] consuming hpad0 by Entails.of_eq hrep
  ipm have [hm0_pre, hm0_rem] consuming hm0 by Entails.of_eq bf.sp_msg0
  -- op 35: Op.call 2 2: memcpy(pad0, p0 + 136*q, remLen)
  have hmul_q' : (BitVec.ofNat 64 (q136 $msg0) +
      BitVec.ofNat 64 (q136 $msg0) <<< ((4#64 : BitVec 64).toNat % ProofLib.V4.W.w64.bits)) <<<
      ((3#64 : BitVec 64).toNat % ProofLib.V4.W.w64.bits) = BitVec.ofNat 64 (136 * q136 $msg0) :=
    bf.mul_q
  ipm goal apply by
    wpOps_call_wand (memcpyFullV4Spec 2 $dq0 (List.replicate (r136 $msg0) 0#8) (tail136 $msg0))
      (Or.inr (Or.inl ⟨rfl, rfl, $dq0, List.replicate (r136 $msg0) 0#8, tail136 $msg0, rfl⟩))
  ipm goal split left [hpad0_pre, hm0_rem]
  · simp only [memcpyFullV4Spec, envGetList, List.map, ProofLib.V4.envGet,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64, hmul_q', bf.sub_q]
    ipm goal split left []
    · ipm goal pure
      have hrem_nat : (BitVec.ofNat 64 (r136 $msg0)).toNat = r136 $msg0 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [r136]; omega)]
      exact ⟨by simp [hrem_nat], by simp [hrem_nat, bf.rem0_len],
        by simpa [hrem_nat] using bf.mc0_dst, by simpa [hrem_nat] using bf.mc0_src⟩
    · ipm frame
  simp only [memcpyFullV4Spec, envGetList, List.map, ProofLib.V4.envGet,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Val.as64, hmul_q', bf.sub_q]
  ipm intro retVals, [hpad0_msg, hm0_rem, pure hret]
  subst hret
  simp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
  ipm have hm0 consuming [hm0_pre, hm0_rem] by Entails.of_eq bf.sp_msg0.symm
  ipm have [hpad0_ds, hpad0_rem] consuming hpad0_tail by Entails.of_eq bf.sp0_strb
  -- ops 36..40: strb ds at pad0 + remLen
  ipm goal apply by wpOps_skipPure_entails _ _ _
  dsimp_pure136
  ipm goal apply by wpOps_store_full_wand
    (addr := $ab 0 + BitVec.ofNat 64 $pad0Off + BitVec.ofNat 64 (r136 $msg0))
    (oldBs := [0#8]) (newBs := [$ds])
  ipm goal split left [hpad0_ds]; · ipm goal exact hpad0_ds
  ipm goal split left []
  · ipm goal pure
    exact ⟨by simp only [ProofLib.V4.envGet, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        ProofLib.V4.Val.as64, hmul_q', bf.sub_q], rfl, rfl⟩
  ipm intro hpad0_ds
  ipm have hpad0_prelast consuming [hpad0_msg, hpad0_ds, hpad0_rem] by Entails.of_eq bf.hm0_strb
  ipm have [hpad0_135, hpad0_last] consuming hpad0_prelast by Entails.of_eq bf.hsp0_last
  have hsp1 := split_uninit_136_pad ($ab 0) $pad1Off
  simp only [uninitChunks, Nat.reduceAdd] at hsp1
  ipm have [v0, v1, v2, v3, v4, v5, v6, v7, v8] consuming hupad1 by Entails.of_eq hsp1
  -- ops 41..43: ldrb pad0[135]
  ipm goal apply by wpOps_skipPure_entails _ _ _
  dsimp_pure136
  ipm goal apply by wpOps_load_wand (addr := $ab 0 + BitVec.ofNat 64 ($pad0Off + 135))
    (dq := .full)
    (bs := [(padPreLast 136 $ds (tail136 $msg0)).getD 135 0#8])
    (v := .int .w8 ((padPreLast 136 $ds (tail136 $msg0)).getD 135 0#8))
  ipm goal split left [hpad0_last]; · ipm goal exact hpad0_last
  ipm goal split left []
  · ipm goal pure; exact ⟨rfl, rfl, rfl⟩
  ipm intro hpad0_last
  -- ops 44..47: ldr len1 from desc + 24
  ipm goal apply by wpOps_skipPure_entails _ _ _
  dsimp_pure136
  ipm goal apply by wpOps_load_wand (addr := $desc + 24#64) (dq := $dqDesc)
    (bs := leBytes64 (BitVec.ofNat 64 ($msg1).length)) (v := .int .w64 (BitVec.ofNat 64 ($msg1).length))
  ipm goal split left [hd3]; · ipm goal exact hd3
  ipm goal split left []
  · ipm goal pure
    exact ⟨rfl, AtomSep.length_leBytes64 _,
      by simp [Val.decodeLE, AtomSep.Pure.word64OfBytesLE_leBytes64]⟩
  ipm intro hd3
  -- ops 48..85: zero pad1 (1x 8B + 8x 16B)
  step_su8_136 ($ab 0 + BitVec.ofNat 64 ($pad1Off + 128)) v8 w8
  step_su16_136 ($ab 0 + BitVec.ofNat 64 $pad1Off) v0 w0; step_su16_136 ($ab 0 + BitVec.ofNat 64 ($pad1Off + 16)) v1 w1
  step_su16_136 ($ab 0 + BitVec.ofNat 64 ($pad1Off + 32)) v2 w2; step_su16_136 ($ab 0 + BitVec.ofNat 64 ($pad1Off + 48)) v3 w3
  step_su16_136 ($ab 0 + BitVec.ofNat 64 ($pad1Off + 64)) v4 w4; step_su16_136 ($ab 0 + BitVec.ofNat 64 ($pad1Off + 80)) v5 w5
  step_su16_136 ($ab 0 + BitVec.ofNat 64 ($pad1Off + 96)) v6 w6; step_su16_136 ($ab 0 + BitVec.ofNat 64 ($pad1Off + 112)) v7 w7
  -- ops 86..88: strb (pad0[135] ||| 0x80) at pad0 + 135
  ipm goal apply by wpOps_skipPure_entails _ _ _
  dsimp_pure136
  ipm goal apply by wpOps_store_full_wand (addr := $ab 0 + BitVec.ofNat 64 ($pad0Off + 135))
    (oldBs := [(padPreLast 136 $ds (tail136 $msg0)).getD 135 0#8])
    (newBs := [(padPreLast 136 $ds (tail136 $msg0)).getD 135 0#8 ||| 0x80#8])
  ipm goal split left [hpad0_last]; · ipm goal exact hpad0_last
  ipm goal split left []
  · ipm goal pure
    exact ⟨rfl, rfl,
      by simp only [ProofLib.V4.envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
          Option.getD_some, ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt, ↓reduceDIte]
         congr 1; bv_solve⟩
  ipm intro hpad0_last
  -- ops 89..90 -> nil -> k7 -> condBr false to B8
  ipm goal apply by wpOps_skipPure_entails _ _ _
  dsimp_pure136
  ipm goal apply by ProofLib.Arm64.V4.wpOps_nil_erased (Entails.refl _)
  ipm goal apply by (show _ ⊢ k7 _ from by
    dsimp only [k7]; rw [$termEq:ident]; exact wpTerm_condBr_false_entails)
  ipm goal split left []
  · ipm goal pure
    simp only [ProofLib.V4.envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.asBool]
    have hle' := $hlen_eq
    rw [hle', BitVec.sub_self]; simp [ProofLib.V4.evalCmpPred]
  have hm0_last := bf.hm0_last
  rw [← bf.rem0_eq] at hm0_last
  ipm have hpad0 consuming [hpad0_135, hpad0_last] by Entails.of_eq hm0_last
  have hzp1_eq := merge_zero_136_pad ($ab 0) $pad1Off
  simp only [zeroChunks, Nat.reduceAdd] at hzp1_eq
  ipm have hpad1 consuming [w0, w1, w2, w3, w4, w5, w6, w7, w8] by Entails.of_eq hzp1_eq.symm
  simp only [envGetList, List.map, ProofLib.V4.envGet, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  try rw [show Val.int .w64 (BitVec.zeroExtend ProofLib.V4.W.w64.bits (6#32)) = Val.int .w64 6#64 from rfl]
  try rw [show Val.int .w64 (BitVec.zeroExtend ProofLib.V4.W.w64.bits (31#32)) = Val.int .w64 31#64 from rfl]
  ipm goal apply hyp hcont
  ipm frame))

private theorem b7_pad_136_06 {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {dqDesc dq0 : Dfrac} {desc p0 out0 out1 : BitVec 64}
    {msg0 msg1 : List (BitVec 8)} {post tailPost : List Val → SepProp}
    (hlen_eq : msg0.length = msg1.length) (hlt32 : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64)
    (hpad0_bnd : (ab 0 + 576#64).toNat + 136 ≤ 2 ^ 64) :
    ((ptsTo desc dqDesc (leBytes64 p0) ∗
      ptsTo (desc + 24#64) dqDesc (leBytes64 (BitVec.ofNat 64 msg1.length)) ∗
      ptsTo p0 dq0 msg0 ∗ ptsToUninit (ab 0 + 576#64) 136 ∗ ptsToUninit (ab 0 + 720#64) 136) ∗
     ((ptsTo desc dqDesc (leBytes64 p0) ∗
       ptsTo (desc + 24#64) dqDesc (leBytes64 (BitVec.ofNat 64 msg1.length)) ∗
       ptsTo p0 dq0 msg0 ∗ ptsTo (ab 0 + 576#64) .full (keccakLastBlock 136 0x06#8 msg0) ∗
       ptsTo (ab 0 + 720#64) .full (List.replicate 136 0#8)) -∗
      wp136 onExit pl false ab post tailPost 8
        (b8Args pl (ab 0) desc (BitVec.ofNat 64 (136 * q136 msg0))
          (BitVec.ofNat 64 (r136 msg0)) out0 out1 none))) ⊢
    wp136 onExit pl false ab post tailPost 7
      (b1Args pl (ab 0) desc (BitVec.ofNat 64 msg0.length)
        (BitVec.ofNat 64 (q136 msg0)) out0 out1 none) := by
  prove_b7_136 false 576 720 0x06#8 blk7_06_term_eq
    pl onExit ab dqDesc dq0 desc p0 msg0 msg1 post tailPost hlen_eq hlt32 hp0_bnd hpad0_bnd

private theorem b7_pad_136_1f {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {dqDesc dq0 : Dfrac} {desc p0 out0 out1 outLen0 : BitVec 64}
    {msg0 msg1 : List (BitVec 8)} {post tailPost : List Val → SepProp}
    (hlen_eq : msg0.length = msg1.length) (hlt32 : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64)
    (hpad0_bnd : (ab 0 + 592#64).toNat + 136 ≤ 2 ^ 64) :
    ((ptsTo desc dqDesc (leBytes64 p0) ∗
      ptsTo (desc + 24#64) dqDesc (leBytes64 (BitVec.ofNat 64 msg1.length)) ∗
      ptsTo p0 dq0 msg0 ∗ ptsToUninit (ab 0 + 592#64) 136 ∗ ptsToUninit (ab 0 + 736#64) 136) ∗
     ((ptsTo desc dqDesc (leBytes64 p0) ∗
       ptsTo (desc + 24#64) dqDesc (leBytes64 (BitVec.ofNat 64 msg1.length)) ∗
       ptsTo p0 dq0 msg0 ∗ ptsTo (ab 0 + 592#64) .full (keccakLastBlock 136 0x1f#8 msg0) ∗
       ptsTo (ab 0 + 736#64) .full (List.replicate 136 0#8)) -∗
      wp136 onExit pl true ab post tailPost 8
        (b8Args pl (ab 0) desc (BitVec.ofNat 64 (136 * q136 msg0))
          (BitVec.ofNat 64 (r136 msg0)) out0 out1 (some outLen0)))) ⊢
    wp136 onExit pl true ab post tailPost 7
      (b1Args pl (ab 0) desc (BitVec.ofNat 64 msg0.length)
        (BitVec.ofNat 64 (q136 msg0)) out0 out1 (some outLen0)) := by
  prove_b7_136 true 592 736 0x1f#8 blk7_1f_term_eq
    pl onExit ab dqDesc dq0 desc p0 msg0 msg1 post tailPost hlen_eq hlt32 hp0_bnd hpad0_bnd

private theorem keccak136_block_loop {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} (dqDesc dq0 dq1 : Dfrac)
    {desc p0 p1 out0 out1 : BitVec 64} {msg0 msg1 : List (BitVec 8)}
    {post tailPost : List Val → SepProp} (is1f : Bool) (outLen? : Option (BitVec 64))
    (hol : outLen?.isSome = is1f)
    (hlen_eq : msg0.length = msg1.length) (hlt32 : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64) (hp1_bnd : p1.toNat + msg1.length ≤ 2 ^ 64)
    (hge136 : 136 ≤ msg0.length) :
    ((RODataAtomLoaded keccakRcAtom pl ∗
      slicePts desc dqDesc p0 p1 msg0 msg1 ∗
      ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (176 + off136 is1f)) .full
        (packDualState keccakZeroState keccakZeroState) ∗
      scratchChain (ab 0) (off136 is1f) 11) ∗
     ((slicePts desc dqDesc p0 p1 msg0 msg1 ∗
       ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (176 + off136 is1f)) .full
         (packDualState (keccakAbsorbPrefix 17 msg0 (msg0.length / 136))
           (keccakAbsorbPrefix 17 msg1 (msg0.length / 136))) ∗
       scratchChain (ab 0) (off136 is1f) 11) -∗
      wp136 onExit pl is1f ab post tailPost 7
        (b1Args pl (ab 0) desc (BitVec.ofNat 64 msg0.length)
          (BitVec.ofNat 64 (msg0.length / 136)) out0 out1 outLen?))) ⊢
    wp136 onExit pl is1f ab post tailPost 1
      (b1Args pl (ab 0) desc (BitVec.ofNat 64 msg0.length)
        (BitVec.ofNat 64 (msg0.length / 136)) out0 out1 outLen?) := by
  set q := msg0.length / 136
  have hq_pos : 0 < q := Nat.div_pos hge136 (by decide)
  have hq_lt : q < 2 ^ 64 := by omega
  have hdiv0 := Nat.div_add_mod msg0.length 136
  have hblk1 : (fn136 is1f).blocks[1]? = some (blk1_136 is1f) := by cases is1f <;> rfl
  have hblk2 : (fn136 is1f).blocks[2]? = some (blk2_136 is1f) := by cases is1f <;> rfl
  have hblk6 : (fn136 is1f).blocks[6]? = some (blk6_136 is1f) := by cases is1f <;> rfl
  have hterm2 : (blk2_136 is1f).term = .br 3 (b2Idxs136 is1f) := by cases is1f <;> rfl
  have hterm6 : (blk6_136 is1f).term = .condBr 0 2 (b6TIdxs136 is1f) 7 (b6FIdxs136 is1f) := by
    cases is1f <;> rfl
  -- First step B1 → B2 (pushes k = 0)
  have hb1 : ∀ (k : Nat),
      wp136 onExit pl is1f ab post tailPost 2
        (b1Args pl (ab 0) desc (BitVec.ofNat 64 msg0.length) (BitVec.ofNat 64 q) out0 out1 outLen? ++
          [.int .w64 0#64]) ⊢
      wp136 onExit pl is1f ab post tailPost 1
        (b1Args pl (ab 0) desc (BitVec.ofNat 64 msg0.length) (BitVec.ofNat 64 q) out0 out1 outLen?) := by
    intro _
    refine ProofLib.Arm64.V4.wpBlockTerm_step_erased hblk1 ?_
    cases is1f <;> cases outLen? <;> simp at hol <;>
      (ipm enter as [hk]
       set k1 := (fun env' => wpTerm arm64V4Arch .erased (envCtx136 pl _) 1
         (wp136 onExit pl _ ab post tailPost) post tailPost (blk1_136 _).term env')
       simp only [blk1_136, fn136, Bool.false_eq_true, ↓reduceIte,
         mlkemV5Keccak2_136_06_l1, mlkemV5Keccak2_136_1f_l1,
         List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
         Option.getD_some, b1Args, List.reverse, List.reverseAux]
       ipm goal apply by wpOps_skipPure_entails _ _ _
       dsimp_pure136
       ipm goal apply by ProofLib.Arm64.V4.wpOps_nil_erased (Entails.refl _)
       dsimp only [k1]
       ipm goal apply by ProofLib.Arm64.V4.wpTerm_br_erased (Entails.refl _)
       simpa [b1Args, envGetList, ProofLib.V4.envGet] using (by ipm goal exact hk : _))
  -- Inductive loop invariant over remaining iterations `rem = q - k`
  have hloop : ∀ (rem k : Nat), k < q → rem = q - k →
      ((RODataAtomLoaded keccakRcAtom pl ∗
        slicePts desc dqDesc p0 p1 msg0 msg1 ∗
        ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (176 + off136 is1f)) .full
          (packDualState (keccakAbsorbPrefix 17 msg0 k) (keccakAbsorbPrefix 17 msg1 k)) ∗
        scratchChain (ab 0) (off136 is1f) 11) ∗
       ((slicePts desc dqDesc p0 p1 msg0 msg1 ∗
         ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (176 + off136 is1f)) .full
           (packDualState (keccakAbsorbPrefix 17 msg0 q) (keccakAbsorbPrefix 17 msg1 q)) ∗
         scratchChain (ab 0) (off136 is1f) 11) -∗
        wp136 onExit pl is1f ab post tailPost 7
          (b1Args pl (ab 0) desc (BitVec.ofNat 64 msg0.length) (BitVec.ofNat 64 q) out0 out1 outLen?))) ⊢
      wp136 onExit pl is1f ab post tailPost 2
        (b1Args pl (ab 0) desc (BitVec.ofNat 64 msg0.length) (BitVec.ofNat 64 q) out0 out1 outLen? ++
          [.int .w64 (BitVec.ofNat 64 k)]) := by
    intro rem
    induction rem with
    | zero => intro k hk hrem; omega
    | succ rem ih =>
      intro k hk_lt hrem_eq
      have hk1_le : (k + 1) * 136 ≤ msg0.length := by omega
      set blk0 := (msg0.drop (k * 136)).take 136
      set blk1 := (msg1.drop (k * 136)).take 136
      set s0 := keccakAbsorbPrefix 17 msg0 k
      set s1 := keccakAbsorbPrefix 17 msg1 k
      set s0x := keccakXorBlock 17 s0 blk0
      set s1x := keccakXorBlock 17 s1 blk1
      let passBase : List (BitVec 64) := match outLen? with
        | none => [BitVec.ofNat 64 k, BitVec.ofNat 64 q, desc, BitVec.ofNat 64 msg0.length, out0, out1]
        | some ol => [BitVec.ofNat 64 k, BitVec.ofNat 64 q, desc, BitVec.ofNat 64 msg0.length, out0, out1, ol]
      let c2 := mkCtx136 pl (ds136 is1f) (ab 0) s0x s1x msg0 msg1
        (passBase ++ [BitVec.ofNat 64 k + (BitVec.ofNat 64 k <<< 4),
          (BitVec.ofNat 64 k + (BitVec.ofNat 64 k <<< 4)) <<< 3, BitVec.ofNat 64 k <<< 4])
      refine ProofLib.Arm64.V4.wpBlockTerm_step_erased hblk2 ?_
      ipm enter as [[pers hrc, hdesc, hm0, hm1, hst, hscr], hcont]
      -- Step B2 ops 0..8 (load_block<136> call)
      rw [← List.take_append_drop 9 (blk2_136 is1f).ops]
      ipm goal apply by wpOps_append_entails _ _ _ _
      set k2rest := (fun env' => wpOps arm64V4Arch .erased (envCtx136 pl is1f) { tlsBase := 0#64 }
        ab (fun out _ => onExit out) ((blk2_136 is1f).ops.drop 9) env'
        (fun env'' => wpTerm arm64V4Arch .erased (envCtx136 pl is1f) 2
          (wp136 onExit pl is1f ab post tailPost) post tailPost (blk2_136 is1f).term env''))
      ipm have [hm0_pre, hm0_blk, hm0_post] consuming hm0 by
        Entails.of_eq (ptsTo_split_block136 p0 dq0 msg0 k hk1_le (by omega))
      ipm have [hm1_pre, hm1_blk, hm1_post] consuming hm1 by
        Entails.of_eq (ptsTo_split_block136 p1 dq1 msg1 k (by omega) (by omega))
      -- Run B2 ops 0..8 for 06 / 1f
      have hb2_step :
          ((slicePts desc dqDesc p0 p1 msg0 msg1 ∗
            ptsTo (p0 + BitVec.ofNat 64 (136 * k)) dq0 blk0 ∗
            ptsTo (p1 + BitVec.ofNat 64 (136 * k)) dq1 blk1 ∗
            ptsTo (ab 0 + BitVec.ofNat 64 (176 + off136 is1f)) .full (packDualState s0 s1)) ∗
           ((slicePts desc dqDesc p0 p1 msg0 msg1 ∗
             ptsTo (p0 + BitVec.ofNat 64 (136 * k)) dq0 blk0 ∗
             ptsTo (p1 + BitVec.ofNat 64 (136 * k)) dq1 blk1 ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (176 + off136 is1f)) .full (packDualState s0x s1x)) -∗
            k2rest ((b2Env136 is1f).map (BVal.denote c2)))) ⊢
          wpOps arm64V4Arch .erased (envCtx136 pl is1f) { tlsBase := 0#64 } ab
            (fun out _ => onExit out) ((blk2_136 is1f).ops.take 9)
            (b1Args pl (ab 0) desc (BitVec.ofNat 64 msg0.length) (BitVec.ofNat 64 q) out0 out1 outLen? ++
              [Val.int .w64 (BitVec.ofNat 64 k)]).reverse k2rest := by
        cases is1f <;> cases outLen? <;> simp at hol <;>
          (ipm enter as [[hdesc', hm0b, hm1b, hst'], hk2]
           simp only [blk2_136, fn136, off136, Bool.false_eq_true, ↓reduceIte,
             mlkemV5Keccak2_136_06_l1, mlkemV5Keccak2_136_1f_l1,
             List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
             Option.getD_some, List.take, b1Args, List.cons_append, List.nil_append,
             List.reverse, List.reverseAux]
           ipm goal apply by wpOps_skipPure_entails _ _ _
           dsimp_pure136
           ipm goal apply by
             wpOps_call_wand (loadBlock136V4Spec 1 dqDesc dq0 dq1 p0 msg0.length p1 msg1.length
               (136 * k) s0 s1 blk0 blk1)
               (Or.inl ⟨rfl, rfl, dqDesc, dq0, dq1, p0, msg0.length, p1, msg1.length, 136 * k,
                 s0, s1, blk0, blk1, rfl⟩)
           ipm goal split left [hst', hdesc', hm0b, hm1b]
           · simp only [loadBlock136V4Spec, envGetList, List.map, ProofLib.V4.envGet,
               List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
               Option.getD_some, Val.as64, BitVec.zero_or]
             ipm goal split left []
             · ipm goal pure
               exact ⟨add_lsl4_lsl3_eq_mul136 k, by simp [blk0]; omega, by simp [blk1]; omega,
                 by omega, by omega, hlt32, by omega, by omega, by omega⟩
             · ipm frame
           simp only [loadBlock136V4Spec, envGetList, List.map, ProofLib.V4.envGet,
             List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
             Option.getD_some, Val.as64, BitVec.zero_or]
           ipm intro rvs, [pure hrvs, hst', hdesc', hm0b, hm1b]
           subst hrvs
           ipm goal apply by ProofLib.Arm64.V4.wpOps_nil_erased (Entails.refl _)
           simp only [List.reverse, List.reverseAux, List.nil_append]
           ipm goal apply hyp hk2; ipm frame)
      ipm goal apply by hb2_step
      ipm goal split left [hdesc, hm0_blk, hm1_blk, hst]
      · ipm frame
      ipm intro [hdesc, hm0_blk, hm1_blk, hst]
      ipm have hm0 consuming [hm0_pre, hm0_blk, hm0_post] by
        Entails.of_eq (ptsTo_split_block136 p0 dq0 msg0 k hk1_le (by omega)).symm
      ipm have hm1 consuming [hm1_pre, hm1_blk, hm1_post] by
        Entails.of_eq (ptsTo_split_block136 p1 dq1 msg1 k (by omega) (by omega)).symm
      -- Reflective B2 ops 9..80 → B3
      dsimp only [k2rest]; rw [hterm2]
      ipm goal apply by wpOps_br_of_check c2 rfl (by cases is1f <;> rfl)
        (show 1 ≤ 17 by decide) (show 17 ≤ 25 by decide) (ds136_and_80 is1f) (chkB2_136 is1f)
      ipm goal split left [hst, hscr]
      · rw [bSlotsProp_append, ← ptsTo_packDualState_eq_bSlots c2 .ab0 (176 + off136 is1f) false,
          bSlotsProp_scratch_eq c2 .ab0 (off136 is1f) 11]
        dsimp only [BBase.denote, c2, mkCtx136]; ipm frame
      ipm intro hsl2
      have hsl2_eq : bSlotsProp c2 (dualSlotsList .ab0 (176 + off136 is1f) false ++
            loopSlotsList (specL1 is1f).slots false) =
          (ptsTo (ab 0 + BitVec.ofNat 64 (176 + off136 is1f)) .full (packDualState s0x s1x) ∗
           loopSlotsProp (ab 0) s0x s1x (specL1 is1f).slots) := by
        rw [bSlotsProp_append, ← ptsTo_packDualState_eq_bSlots c2 .ab0 (176 + off136 is1f) false,
          ← loopSlotsProp_eq_bSlots c2 _ false]
        simp only [Bool.false_eq_true, ↓reduceIte, BBase.denote, c2, mkCtx136]
      ipm have [hst, hslots] consuming hsl2 by Entails.of_eq hsl2_eq
      -- 24-round Keccak-f[1600] loop (B3 → B4 → B5 → B6)
      have hpass2 : (l1PassBVs is1f).map (BVal.denote c2) = passBase.map (.int .w64) := by
        cases is1f <;> cases outLen? <;> simp at hol <;> rfl
      dsimp only [b2Exp136]
      rw [map_loopParamsBVal c2 false .rcBase (.const64 0#64) (rcAddr pl) 0#64 _ _ rfl rfl, hpass2]
      ipm goal apply by wpBlockTerm_keccak24_of_check (specL1 is1f) (specL1_chk is1f) s0x s1x _
      ipm goal split left []; · ipm goal exact hrc
      ipm goal split left [hslots]; · ipm goal exact hslots
      ipm intro [_, hslots]
      -- Reflective B6: store 25 lanes + check (k + 1) != q → B2 / B7
      let c6 := mkCtx136 pl (ds136 is1f) (ab 0) (keccakF1600 s0x) (keccakF1600 s1x) msg0 msg1 passBase
      have hb6 : evalLoopExitArgs (ab 0) (keccakF1600 s0x) (keccakF1600 s1x) (rcAddr pl)
          (passBase.map (.int .w64)) (specL1 is1f).exitArgs = (b6In136 is1f).map (BVal.denote c6) := by
        dsimp only [b6In136]
        rw [map_loopExitBVal c6 .rcBase (rcAddr pl) _ _ rfl]
        congr 1; cases is1f <;> cases outLen? <;> simp at hol <;> rfl
      rw [hb6]
      ipm have hstScr consuming hst by packDualState_to_scratchChain (ab 0) (176 + off136 is1f) s0x s1x
      ipm goal apply by wpBlockTerm_condBr_of_check c6 rfl (by cases is1f <;> rfl)
        (show 1 ≤ 17 by decide) (show 17 ≤ 25 by decide) (ds136_and_80 is1f) hblk6 hterm6 (chkB6_136 is1f)
      ipm goal split left [hstScr, hslots]
      · rw [bSlotsProp_append, bSlotsProp_scratch_eq c6 .ab0 (176 + off136 is1f) 25,
          ← loopSlotsProp_eq_bSlots c6 _ false]
        dsimp only [BBase.denote, c6, mkCtx136]; ipm frame
      ipm intro hsl6
      have hsl6_eq : bSlotsProp c6 (dualSlotsList .ab0 (176 + off136 is1f) false ++
            scratchSlotsList .ab0 (off136 is1f) 11) =
          (ptsTo (ab 0 + BitVec.ofNat 64 (176 + off136 is1f)) .full
            (packDualState (keccakF1600 s0x) (keccakF1600 s1x)) ∗
           scratchChain (ab 0) (off136 is1f) 11) := by
        rw [bSlotsProp_append, ← ptsTo_packDualState_eq_bSlots c6 .ab0 (176 + off136 is1f) false,
          bSlotsProp_scratch_eq c6 .ab0 (off136 is1f) 11]
        simp only [Bool.false_eq_true, ↓reduceIte, BBase.denote, c6, mkCtx136]
      ipm have [hst, hscr] consuming hsl6 by Entails.of_eq hsl6_eq
      have hb6T : (b6T136 is1f).map (BVal.denote c6) =
          b1Args pl (ab 0) desc (BitVec.ofNat 64 msg0.length) (BitVec.ofNat 64 q) out0 out1 outLen? ++
            [.int .w64 (BitVec.ofNat 64 (k + 1))] := by
        cases is1f <;> cases outLen? <;> simp at hol <;>
          simp [b6T136, b1Args, BVal.denote, BBase.denote, c6, mkCtx136, passBase, BitVec.ofNat_add]
      have hb6F : (b6F136 is1f).map (BVal.denote c6) =
          b1Args pl (ab 0) desc (BitVec.ofNat 64 msg0.length) (BitVec.ofNat 64 q) out0 out1 outLen? := by
        cases is1f <;> cases outLen? <;> simp at hol <;>
          simp [b6F136, b1Args, BVal.denote, BBase.denote, c6, mkCtx136, passBase]
      have hcond6 : (BVal.denote c6 (.cmpNeSub 0 1#64 1)).asBool = decide (k + 1 ≠ q) := by
        simp only [BVal.denote, ProofLib.V4.Val.asBool, c6, mkCtx136, passBase]
        have h1 : (BitVec.ofNat 64 (k + 1) == BitVec.ofNat 64 q) = decide (k + 1 = q) := by
          by_cases h : k + 1 = q
          · rw [h]; simp
          · have hne : BitVec.ofNat 64 (k + 1) ≠ BitVec.ofNat 64 q := fun heq => h <| by
              have htn := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt hq_lt] at htn; exact htn
            simp [h, hne]
        cases outLen? <;> (
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, bne]
          rw [show BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) by simp [BitVec.ofNat_add], h1]
          by_cases hne : k + 1 = q <;> simp [hne])
      rw [hcond6, hb6T, hb6F, ← keccakAbsorbPrefix_succ 17 msg0 k, ← keccakAbsorbPrefix_succ 17 msg1 k]
      by_cases hne : k + 1 ≠ q
      · rw [decide_eq_true hne]; simp only [↓reduceIte]
        ipm goal apply by ih (k + 1) (by omega) (by omega)
        ipm frame
      · rw [decide_eq_false hne]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show k + 1 = q from Classical.byContradiction hne]
        ipm goal apply hyp hcont; ipm frame
  ipm enter as [[pers hrc, hdesc, hm0, hm1, hst, hscr], hcont]
  ipm goal apply by hb1 0
  rw [show packDualState keccakZeroState keccakZeroState =
      packDualState (keccakAbsorbPrefix 17 msg0 0) (keccakAbsorbPrefix 17 msg1 0) by
    rw [keccakAbsorbPrefix_zero, keccakAbsorbPrefix_zero]]
  ipm goal apply by hloop q 0 hq_pos (by omega)
  ipm frame

private theorem keccak136_b8_to_b13 {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} (dqDesc dq1 : Dfrac) {desc p1 out0 out1 : BitVec 64}
    {msg0 msg1 : List (BitVec 8)} {post tailPost : List Val → SepProp}
    (is1f : Bool) (outLen? : Option (BitVec 64)) (hol : outLen?.isSome = is1f)
    (hlen_eq : msg0.length = msg1.length) (hlt32 : msg0.length < 2 ^ 32)
    (hp1_bnd : p1.toNat + msg1.length ≤ 2 ^ 64)
    (hpad1_bnd : (ab 0 + BitVec.ofNat 64 (720 + off136 is1f)).toNat + 136 ≤ 2 ^ 64) :
    let q := msg0.length / 136
    let s0f := keccakAbsorb 17 (ds136 is1f) msg0
    let s1f := keccakAbsorb 17 (ds136 is1f) msg1
    ((RODataAtomLoaded keccakRcAtom pl ∗
      ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗ ptsTo p1 dq1 msg1 ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (176 + off136 is1f)) .full
        (packDualState (keccakAbsorbPrefix 17 msg0 q) (keccakAbsorbPrefix 17 msg1 q)) ∗
      scratchChain (ab 0) (off136 is1f) 11 ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (576 + off136 is1f)) .full (keccakLastBlock 136 (ds136 is1f) msg0) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (720 + off136 is1f)) .full (List.replicate 136 0#8)) ∗
     ((ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗ ptsTo p1 dq1 msg1 ∗
       loopSlotsProp (ab 0) s0f s1f (specL2 is1f).slots ∗
       scratchChain (ab 0) (176 + off136 is1f) 25 ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (576 + off136 is1f)) .full (keccakLastBlock 136 (ds136 is1f) msg0) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (720 + off136 is1f)) .full (keccakLastBlock 136 (ds136 is1f) msg1)) -∗
      wp136 onExit pl is1f ab post tailPost 13
        (evalLoopExitArgs (ab 0) s0f s1f (rcAddr pl)
          (l2ExitPass (ab 0) out0 out1 outLen?) (specL2 is1f).exitArgs))) ⊢
    wp136 onExit pl is1f ab post tailPost 8
      (b8Args pl (ab 0) desc (BitVec.ofNat 64 (136 * q))
        (BitVec.ofNat 64 (msg0.length % 136)) out0 out1 outLen?) := by
  dsimp only
  set q := msg0.length / 136
  set remLen := msg0.length % 136
  set rem1 := msg1.drop (136 * q)
  have hq_eq : msg1.length / 136 = q := by simp [q, hlen_eq]
  have hdiv1 := Nat.div_add_mod msg1.length 136
  have hle1 : q * 136 ≤ msg1.length := by omega
  have hrem1_len : rem1.length = remLen := by simp [rem1, remLen]; omega
  have hrem1_lt : rem1.length < 136 := by rw [hrem1_len]; exact Nat.mod_lt _ (by decide)
  have hrem1_eq : rem1 = msg1.drop ((msg1.length / 136) * 136) := by simp [rem1, hq_eq, Nat.mul_comm]
  have hmc1_src : (p1 + BitVec.ofNat 64 (136 * q)).toNat + remLen ≤ 2 ^ 64 := by
    have := rem136_src_bound (p := p1) (len := msg1.length) (q := q) hle1 hp1_bnd
    rwa [show msg1.length - q * 136 = remLen by omega] at this
  have hsp_msg1 := ptsTo_split_drop p1 dq1 msg1 (q * 136) hle1 (by omega)
  rw [Nat.mul_comm q 136] at hsp_msg1
  have hblk8 : (fn136 is1f).blocks[8]? = some (blk8_136 is1f) := by cases is1f <;> rfl
  have hterm8 : (blk8_136 is1f).term = .br 9 (b8To9Idxs136 is1f) := by cases is1f <;> rfl
  let pass8 : List (BitVec 64) := match outLen? with
    | none => [out0, out1, ab 0 + 720#64, desc, BitVec.ofNat 64 (136 * q),
        BitVec.ofNat 64 remLen, p1, p1 + BitVec.ofNat 64 (136 * q),
        ab 0 + 720#64 + BitVec.ofNat 64 remLen, desc + 16#64]
    | some ol => [out0, out1, ol, ab 0 + 736#64, desc, BitVec.ofNat 64 (136 * q),
        BitVec.ofNat 64 remLen, p1, p1 + BitVec.ofNat 64 (136 * q),
        ab 0 + 736#64 + BitVec.ofNat 64 remLen, desc + 16#64]
  let c8 := mkCtx136 pl (ds136 is1f) (ab 0) (keccakAbsorbPrefix 17 msg0 q)
    (keccakAbsorbPrefix 17 msg1 q) msg0 msg1 pass8
  refine ProofLib.Arm64.V4.wpBlockTerm_step_erased hblk8 ?_
  ipm enter as [[pers hrc, hd2, hm1, hst, hscr, hpad0, hpad1], hcont]
  -- Split B8 at op 14: ops 0..13 (ldr p1, memcpy, strb ds) then reflective B8[14..] → B9 → B10
  rw [← List.take_append_drop 14 (blk8_136 is1f).ops]
  ipm goal apply by wpOps_append_entails _ _ _ _
  set k8rest := (fun env' => wpOps arm64V4Arch .erased (envCtx136 pl is1f) { tlsBase := 0#64 }
    ab (fun out _ => onExit out) ((blk8_136 is1f).ops.drop 14) env'
    (fun env'' => wpTerm arm64V4Arch .erased (envCtx136 pl is1f) 8
      (wp136 onExit pl is1f ab post tailPost) post tailPost (blk8_136 is1f).term env''))
  have hb8_pre :
      ((ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗ ptsTo p1 dq1 msg1 ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (720 + off136 is1f)) .full (List.replicate 136 0#8)) ∗
       ((ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗ ptsTo p1 dq1 msg1 ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (720 + off136 is1f)) .full
           ((padPreLast 136 (ds136 is1f) (msg1.drop ((msg1.length / 136) * 136))).take 135) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (720 + off136 is1f + 135)) .full
           [(padPreLast 136 (ds136 is1f) (msg1.drop ((msg1.length / 136) * 136))).getD 135 0#8]) -∗
        k8rest ((b8Env136 is1f).map (BVal.denote c8)))) ⊢
      wpOps arm64V4Arch .erased (envCtx136 pl is1f) { tlsBase := 0#64 } ab
        (fun out _ => onExit out) ((blk8_136 is1f).ops.take 14)
        (b8Args pl (ab 0) desc (BitVec.ofNat 64 (136 * q))
          (BitVec.ofNat 64 remLen) out0 out1 outLen?).reverse k8rest := by
    let pad1Base := ab 0 + BitVec.ofNat 64 (720 + off136 is1f)
    let dsVal := ds136 is1f
    have hsub208 : ab 0 + BitVec.ofNat 64 (928 + off136 is1f) - 208#64 = pad1Base := by
      cases is1f <;> (dsimp only [pad1Base, off136]; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl)
    have hrep1 := replicate_split_at pad1Base (rateBytes := 136) (remLen := remLen)
      (by omega) (by decide)
    have hsp1_strb := pad_pre_strb pad1Base (rateBytes := 136) (remLen := remLen)
      (by omega) (by decide)
    have hm1_strb := pad_after_strb_merge pad1Base (rateBytes := 136) dsVal rem1 hrem1_lt (by decide)
    rw [hrem1_len] at hm1_strb
    have hsp1_last :
        ptsTo pad1Base .full (padPreLast 136 dsVal rem1) =
        (ptsTo pad1Base .full ((padPreLast 136 dsVal (msg1.drop ((msg1.length / 136) * 136))).take 135) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (720 + off136 is1f + 135)) .full
           [(padPreLast 136 dsVal (msg1.drop ((msg1.length / 136) * 136))).getD 135 0#8]) := by
      have h := pad0_split_last pad1Base (rateBytes := 136) (by decide) dsVal rem1 hrem1_lt (by decide)
      simpa only [pad1Base, AtomSep.atomAddr_add_off_add, Nat.reduceSub, hrem1_eq] using h
    cases is1f <;> cases outLen? <;> simp at hol <;>
      (simp only [pad1Base, dsVal, off136, ds136, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd] at hsub208 hrep1 hsp1_strb hm1_strb hsp1_last hpad1_bnd ⊢
       ipm enter as [[hd2', hm1', hpad1'], hk8]
       simp only [blk8_136, fn136, Bool.false_eq_true, ↓reduceIte,
         mlkemV5Keccak2_136_06_l1, mlkemV5Keccak2_136_1f_l1,
         List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
         Option.getD_some, List.take, b8Args, List.reverse, List.reverseAux]
       -- ops 0..2: ldr p1 from desc + 16
       ipm goal apply by wpOps_skipPure_entails _ _ _
       dsimp_pure136
       ipm goal apply by wpOps_load_wand (addr := desc + 16#64) (dq := dqDesc)
         (bs := leBytes64 p1) (v := .int .w64 p1)
       ipm goal split left [hd2']; · ipm goal exact hd2'
       ipm goal split left []
       · ipm goal pure
         exact ⟨rfl, AtomSep.length_leBytes64 p1,
           by simp [Val.decodeLE, AtomSep.Pure.word64OfBytesLE_leBytes64]⟩
       ipm intro hd2'
       -- ops 3..10: memcpy(pad1, p1 + 136*q, remLen)
       ipm goal apply by wpOps_skipPure_entails _ _ _
       dsimp_pure136
       ipm have [hpad1_pre, hpad1_tail] consuming hpad1' by Entails.of_eq hrep1
       ipm have [hm1_pre, hm1_rem] consuming hm1' by Entails.of_eq hsp_msg1
       ipm goal apply by
         wpOps_call_wand (memcpyFullV4Spec 2 dq1 (List.replicate remLen 0#8) rem1)
           (Or.inr (Or.inl ⟨rfl, rfl, dq1, List.replicate remLen 0#8, rem1, rfl⟩))
       ipm goal split left [hpad1_pre, hm1_rem]
       · simp only [memcpyFullV4Spec, envGetList, List.map, ProofLib.V4.envGet,
           List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
           Option.getD_some, Val.as64, BitVec.zero_or, hsub208]
         ipm goal split left []
         · ipm goal pure
           have hrem_nat : (BitVec.ofNat 64 remLen).toNat = remLen := by
             rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
           exact ⟨by simp [hrem_nat], by simp [hrem_nat, hrem1_len],
             by simp only [hrem_nat]; exact le_trans (Nat.add_le_add_left (by omega) _) hpad1_bnd,
             by simpa [hrem_nat] using hmc1_src⟩
         · ipm frame
       simp only [memcpyFullV4Spec, envGetList, List.map, ProofLib.V4.envGet,
         List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
         Option.getD_some, Val.as64, BitVec.zero_or, hsub208]
       ipm intro retVals, [hpad1_msg, hm1_rem, pure hret]
       subst hret
       simp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
       ipm have hm1' consuming [hm1_pre, hm1_rem] by Entails.of_eq hsp_msg1.symm
       ipm have [hpad1_ds, hpad1_rem] consuming hpad1_tail by Entails.of_eq hsp1_strb
       -- ops 11..13: strb ds at pad1 + remLen
       ipm goal apply by wpOps_skipPure_entails _ _ _
       dsimp_pure136
       ipm goal apply by wpOps_store_full_wand (addr := pad1Base + BitVec.ofNat 64 remLen)
         (oldBs := [0#8]) (newBs := [dsVal])
       ipm goal split left [hpad1_ds]; · ipm goal exact hpad1_ds
       ipm goal split left []
       · ipm goal pure
         exact ⟨by simp only [ProofLib.V4.envGet, List.getD_eq_getElem?_getD,
             List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
             ProofLib.V4.Val.as64, pad1Base, off136, Bool.false_eq_true, ↓reduceIte],
           rfl, rfl⟩
       simp only [pad1Base, dsVal, off136, ds136, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd]
       ipm intro hpad1_ds
       ipm goal apply by ProofLib.Arm64.V4.wpOps_nil_erased (Entails.refl _)
       ipm have hpad1_prelast consuming [hpad1_msg, hpad1_ds, hpad1_rem] by Entails.of_eq hm1_strb
       ipm have [hpad1_135, hpad1_last] consuming hpad1_prelast by Entails.of_eq hsp1_last
       ipm goal apply hyp hk8; ipm frame)
  ipm goal apply by hb8_pre
  ipm goal split left [hd2, hm1, hpad1]
  · ipm frame
  ipm intro [hd2, hm1, hpad1_135, hpad1_last]
  -- Reflective 2-block chain: B8[14..] → B9 → B10
  dsimp only [k8rest]; rw [hterm8]
  ipm goal apply by wpOps_brChain_of_check c8 rfl (by cases is1f <;> rfl)
    (show 1 ≤ 17 by decide) (show 17 ≤ 25 by decide) (ds136_and_80 is1f)
    (chkB8B9_136 is1f)
  ipm goal split left [hst, hscr, hpad0, hpad1_135, hpad1_last]
  · rw [bSlotsProp_append, bSlotsProp_append, bSlotsProp_append,
      ← ptsTo_packDualState_eq_bSlots c8 .ab0 (176 + off136 is1f) false,
      bSlotsProp_scratch_eq c8 .ab0 (off136 is1f) 11,
      ← ptsTo_blk_eq_bSlots c8 .ab0 (576 + off136 is1f) 8 false rfl (by decide),
      ← ptsTo_pad1Pre_eq_bSlots c8 .ab0 (720 + off136 is1f) 8 rfl (by decide) (ds136_and_80 is1f)]
    dsimp only [BBase.denote, BSemCtx.s0, BSemCtx.s1, BSemCtx.blk0, BSemCtx.pad1Pre,
      BSemCtx.rateBytes, c8, mkCtx136]
    ipm frame
  ipm intro hsl8
  have hsl8_eq :
      bSlotsProp c8 (scratchSlotsList .ab0 (176 + off136 is1f) 25 ++
        loopSlotsList (specL2 is1f).slots true ++
        blkSlotsList .ab0 (576 + off136 is1f) 8 false ++
        blkSlotsList .ab0 (720 + off136 is1f) 8 true) =
      (((scratchChain (ab 0) (176 + off136 is1f) 25 ∗
         loopSlotsProp (ab 0) c8.s0' c8.s1' (specL2 is1f).slots) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (576 + off136 is1f)) .full (keccakLastBlock 136 (ds136 is1f) msg0)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (720 + off136 is1f)) .full (keccakLastBlock 136 (ds136 is1f) msg1)) := by
    rw [bSlotsProp_append, bSlotsProp_append, bSlotsProp_append,
      bSlotsProp_scratch_eq c8 .ab0 (176 + off136 is1f) 25, ← loopSlotsProp_eq_bSlots c8 _ true,
      ← ptsTo_blk_eq_bSlots c8 .ab0 (576 + off136 is1f) 8 false rfl (by decide),
      ← ptsTo_blk_eq_bSlots c8 .ab0 (720 + off136 is1f) 8 true rfl (by decide)]; rfl
  ipm have [[[hstScr, hslots], hpad0], hpad1] consuming hsl8 by Entails.of_eq hsl8_eq
  -- 24-round Keccak-f[1600] loop (B10 → B11 → B12 → B13)
  have hpass9 : ([BVal.pass 0, .pass 1, .pass 2]).map (BVal.denote c8) =
      l2ExitPass (ab 0) out0 out1 outLen? := by
    cases is1f <;> cases outLen? <;> simp at hol <;> rfl
  dsimp only [b9Exp136]
  rw [map_loopParamsBVal c8 true .rcBase (.const64 0#64) (rcAddr pl) 0#64 _ _ rfl rfl, hpass9]
  ipm goal apply by wpBlockTerm_keccak24_of_check (specL2 is1f) (specL2_chk is1f) c8.s0' c8.s1' _
  ipm goal split left []; · ipm goal exact hrc
  ipm goal split left [hslots]; · ipm goal exact hslots
  ipm intro [_, hslots]
  have hs0f : keccakF1600 c8.s0' = keccakAbsorb 17 (ds136 is1f) msg0 :=
    (keccakAbsorb_eq_final (rateLanes := 17) (by decide) (ds136 is1f) msg0).symm
  have hs1f : keccakF1600 c8.s1' = keccakAbsorb 17 (ds136 is1f) msg1 := by
    dsimp only [c8, BSemCtx.s1', BSemCtx.blk1, BSemCtx.rateBytes, mkCtx136]
    rw [← hq_eq]; exact (keccakAbsorb_eq_final (rateLanes := 17) (by decide) (ds136 is1f) msg1).symm
  rw [hs0f, hs1f]
  ipm goal apply hyp hcont; ipm frame

/-! ## 3. `B13` Squeezes & Exported AAPCS64 `AbiCallOk` Contracts -/

private theorem keccak2_136_06_v5_ok {pl : LinkPlacement} (onExit : ProcessOutcome → Prop)
    (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64) (msg0 msg1 : List (BitVec 8)) :
    ∀ ab desc out0 out1,
      (RODataAtomLoaded keccakRcAtom pl ∗
       ⌜msg0.length = msg1.length ∧ msg0.length < 2 ^ 32 ∧
         p0.toNat + msg0.length ≤ 2 ^ 64 ∧ p1.toNat + msg1.length ≤ 2 ^ 64⌝ ∗
       slicePts desc dqDesc p0 p1 msg0 msg1 ∗
       ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
       ptsToUninit out0 32 ∗ ptsToUninit out1 32 ∗
       allocaRes mlkemV5Keccak2_136_06_l1.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased (envCtx136 pl false) { tlsBase := 0#64 }
        mlkemV5Keccak2_136_06_l1 ab
        (fun _ => |==> (allocaRes mlkemV5Keccak2_136_06_l1.allocas ab ∗
          slicePts desc dqDesc p0 p1 msg0 msg1 ∗
          ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
          ptsTo out0 .full (sha3_256List msg0) ∗ ptsTo out1 .full (sha3_256List msg1)))
        (fun _ => |==> (allocaRes mlkemV5Keccak2_136_06_l1.allocas ab ∗
          slicePts desc dqDesc p0 p1 msg0 msg1 ∗
          ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
          ptsTo out0 .full (sha3_256List msg0) ∗ ptsTo out1 .full (sha3_256List msg1)))
        (fun out _ => onExit out)
        [.int .w64 desc, .int .w64 out0, .int .w64 out1] := by
  intro ab desc out0 out1
  change _ ⊢ wp136 onExit pl false ab _ _ 0 [.int .w64 desc, .int .w64 out0, .int .w64 out1]
  have halloc_eq : allocaRes mlkemV5Keccak2_136_06_l1.allocas ab =
      (⌜(ab 0).toNat + 864 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 864 ∗ emp) := rfl
  ipm enter as [pers hrc, pure hp, hdesc, hm0, hm1, ho0, ho1, halloc]
  rcases hp with ⟨hlen_eq, hlt32, hp0_bnd, hp1_bnd⟩
  ipm have [pure hab_bnd, h864, hemp] consuming halloc by Entails.of_eq halloc_eq
  have hpad0_bnd : (ab 0 + 576#64).toNat + 136 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hpad1_bnd : (ab 0 + 720#64).toNat + 136 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  ipm have [hd0, hd1, hd2, hd3] consuming hdesc by
    Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length)
  ipm have [hu176, hu400, hupad0, hupad0_8, hupad1, hupad1_8] consuming h864 by
    Entails.of_eq (split_uninit_864 (ab 0))
  ipm goal apply by b0_zero_136_06 (dqDesc := dqDesc) hlt32
  ipm goal split left [hd1, hu176, hu400]; · ipm frame
  ipm intro [hd1, hscr, hst]
  by_cases hlt136 : msg0.length < 136 <;> (
    simp only [hlt136, ↓reduceIte]
    first
    | rw [show packDualState keccakZeroState keccakZeroState =
          packDualState (keccakAbsorbPrefix 17 msg0 (msg0.length / 136))
            (keccakAbsorbPrefix 17 msg1 (msg0.length / 136)) by
        rw [Nat.div_eq_of_lt hlt136, keccakAbsorbPrefix_zero, keccakAbsorbPrefix_zero]]
    | (ipm have hdesc consuming [hd0, hd1, hd2, hd3] by
          Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length).symm
       ipm goal apply by keccak136_block_loop dqDesc dq0 dq1 false none rfl hlen_eq hlt32 hp0_bnd hp1_bnd (by omega)
       ipm goal split left [hdesc, hm0, hm1, hst, hscr]; · ipm frame
       ipm intro [hdesc, hm0, hm1, hst, hscr]
       ipm have [hd0, hd1, hd2, hd3] consuming hdesc by
         Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length))
    ipm goal apply by b7_pad_136_06 (dqDesc := dqDesc) (dq0 := dq0) hlen_eq hlt32 hp0_bnd hpad0_bnd
    ipm goal split left [hd0, hd3, hm0, hupad0, hupad1]; · ipm frame
    ipm intro [hd0, hd3, hm0, hpad0, hpad1]
    ipm goal apply by keccak136_b8_to_b13 dqDesc dq1 false none rfl hlen_eq hlt32 hp1_bnd hpad1_bnd
    ipm goal split left [hd2, hm1, hst, hscr, hpad0, hpad1]; · ipm frame
    ipm intro [hd2, hm1, hslots, hstScr, hpad0, hpad1]
    -- Reflective B13 (SHA3-256 32B squeeze + ret)
    let c13 := mkCtx136 pl 0x06#8 (ab 0) (keccakAbsorb 17 0x06#8 msg0)
      (keccakAbsorb 17 0x06#8 msg1) msg0 msg1 [out0, out1, ab 0 + 720#64]
    have hb13 : evalLoopExitArgs (ab 0) (keccakAbsorb 17 0x06#8 msg0)
        (keccakAbsorb 17 0x06#8 msg1) (rcAddr pl)
        (l2ExitPass (ab 0) out0 out1 none) spec06_L2.exitArgs =
        b13In06.map (BVal.denote c13) := by
      simp only [b13In06, l2ExitPass]
      rw [map_loopExitBVal c13 .rcBase (rcAddr pl) _ _ rfl]
      simp only [List.map, BVal.denote, BBase.denote, c13, mkCtx136,
        List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, BitVec.add_zero]
    simp only [ds136, specL2, off136, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd]
    rw [hb13]
    ipm goal apply by wpBlockTerm_ret_of_check c13 rfl rfl (show 1 ≤ 17 by decide)
      (show 17 ≤ 25 by decide) (show (0x06#8 : BitVec 8) &&& 0x80#8 = 0#8 by decide)
      (by rfl) (by rfl) chkB13_06
    ipm goal split left [hslots, hstScr, ho0, ho1]
    · rw [bSlotsProp_append, bSlotsProp_append, bSlotsProp_append,
        ← loopSlotsProp_eq_bSlots c13 _ false, bSlotsProp_scratch_eq c13 .ab0 176 25,
        ← ptsToUninit16s_eq_bSlots c13 (.pass 0) 0 2 (by decide),
        ← ptsToUninit16s_eq_bSlots c13 (.pass 1) 0 2 (by decide)]
      simp only [BBase.denote, c13, mkCtx136, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, BitVec.add_zero]
      ipm frame
    ipm intro hsl13
    have hsl13_eq : bSlotsProp c13 (scratchSlotsList .ab0 0 11 ++ scratchSlotsList .ab0 176 25 ++
          sqzSlotsList (.pass 0) 0 2 false ++ sqzSlotsList (.pass 1) 0 2 true) =
        (((scratchChain (ab 0) 0 11 ∗ scratchChain (ab 0) 176 25) ∗
          ptsTo out0 .full (sha3_256List msg0)) ∗ ptsTo out1 .full (sha3_256List msg1)) := by
      rw [bSlotsProp_append, bSlotsProp_append, bSlotsProp_append,
        bSlotsProp_scratch_eq c13 .ab0 0 11, bSlotsProp_scratch_eq c13 .ab0 176 25,
        bSlots_sqz_eq_extract c13 (.pass 0) 0 2 false (show 2 * 2 ≤ 17 by decide) (by decide),
        bSlots_sqz_eq_extract c13 (.pass 1) 0 2 true (show 2 * 2 ≤ 17 by decide) (by decide)]
      simp only [BBase.denote, c13, mkCtx136, Bool.false_eq_true, ↓reduceIte,
        show 16 * 2 = 32 from rfl, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, BitVec.add_zero]
      rw [extract_sha3_256_eq msg0, extract_sha3_256_eq msg1]
    ipm have [[[hscr11, hscr25], ho0], ho1] consuming hsl13 by Entails.of_eq hsl13_eq
    ipm update hu176 consuming hscr11 by by simpa [BitVec.add_zero] using scratchChain_bupd_uninit16 (ab 0) 0 11 (by decide)
    ipm update hu400 consuming hscr25 by scratchChain_bupd_uninit16 (ab 0) 176 25 (by decide)
    ipm update hu576 consuming hpad0 by ptsTo_to_uninit_exact _ _ (keccakLastBlock_length 136 0x06#8 msg0)
    ipm update hu720 consuming hpad1 by ptsTo_to_uninit_exact _ _ (keccakLastBlock_length 136 0x06#8 msg1)
    ipm have hu864 consuming [hu176, hu400, hu576, hupad0_8, hu720, hupad1_8] by
      Entails.of_eq (split_uninit_864 (ab 0)).symm
    ipm have hdesc consuming [hd0, hd1, hd2, hd3] by
      Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length).symm
    ipm goal apply by AtomSep.bupd_intro
    ipm goal split left [hu864, hemp]
    · rw [halloc_eq]; ipm goal split left []; · ipm goal pure; exact hab_bnd
      ipm frame
    · ipm frame)

/-- Dual-buffer `AbiCallOk` contract for `keccak2<136, 0x06>` (`SHA3-256`). -/
theorem keccak2_136_06_atom_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_06Atom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_06Spec dqDesc dq0 dq1 p0 p1 msg0 msg1) := by
  have hven : emp ⊢ AtomLiveVeneersLoaded keccak2_136_06Atom mlkemV5Keccak2_136_06_hints pl :=
    atomLiveVeneers_of_allowed keccak2_136_06Atom mlkemV5Keccak2_136_06_hints pl [0xac, 0x464, 0x4b4]
      (by decide +kernel) (fun off hoff => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
        rcases hoff with rfl | rfl | rfl
        · exact hpl.ven_k88_06_load
        · exact hpl.ven_k88_06_mc0
        · exact hpl.ven_k88_06_mc1)
  have hLower := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    keccak2_136_06Atom pl (KeccakNeonLoadedCtx pl)
    mlkemV5Keccak2_136_06_ccTable mlkemV5Keccak2_136_06_cc mlkemV5Keccak2_136_06_hints
    mlkemV5Keccak2_136_06_l1 (envCtx136 pl false) 16 (fun d => if d.sym == 1 then 16 else 0)
    rfl (fun _ h => h) (by decide +kernel)
    (by unfold KeccakNeonLoadedCtx; ipm enter as [_, _, hc, _, _, _, _]; ipm goal exact hc)
    (by ipm enter as [pers _hc]; ipm goal apply by hven; ipm frame)
    mlkemV5Keccak2_136_06_atom_ok
    (by intro d _; split <;> omega)
    (fun desc calleeCc sig spec hmem hcc hsig hCall => by
      simp only [mlkemV5Keccak2_136_06_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · rcases hCall with ⟨_, _, dqDesc', dq0', dq1', p0', len0', p1', len1', off', s0', s1',
            blk0', blk1', rfl⟩ | ⟨h12, _⟩ | ⟨h1f, _⟩
        · simp only [mlkemV5Keccak2_136_06_ccTable,
            GeneratedLean.VDec.MlKemV5Keccak2_136_06Decomp.mlkemV5Keccak2_136_06_ccEntries,
            List.find?, Option.map] at hcc
          cases hcc
          refine ⟨rfl, ?_⟩
          have hfl : sig.flavor = .sysv := by
            simp only [ProofLib.Arm64.V4.callConvToCallSig?,
              ProofLib.Arm64.V4.callConvToCallSigAux] at hsig
            cases hsig; rfl
          simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]
          refine Entails.trans
            (by unfold KeccakNeonLoadedCtx; ipm enter as [hlb, _, _, _, _, _, _]; ipm goal exact hlb)
            (fnSpecAt_loadBlock136_v4 rfl rfl hsig hfl (by decide))
        · cases h12
        · cases h1f
      · rcases hCall with ⟨h21, _⟩ | ⟨_, _, dq', dstBs', srcBs', rfl⟩ | ⟨h1f, _⟩
        · cases h21
        · simp only [mlkemV5Keccak2_136_06_ccTable,
            GeneratedLean.VDec.MlKemV5Keccak2_136_06Decomp.mlkemV5Keccak2_136_06_ccEntries,
            List.find?, Option.map] at hcc
          cases hcc
          refine ⟨rfl, ?_⟩
          have hfl : sig.flavor = .sysv := by
            simp only [ProofLib.Arm64.V4.callConvToCallSig?,
              ProofLib.Arm64.V4.callConvToCallSigAux] at hsig
            cases hsig; rfl
          simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]
          refine Entails.trans
            (by unfold KeccakNeonLoadedCtx; ipm enter as [_, _, _, _, _, hmc, _]; ipm goal exact hmc)
            (fnSpecAt_memcpy_v4 hpl.sym_memcpy rfl rfl hsig hfl)
        · cases h1f)
    (hSyms := fun desc hmem => by
      simp only [mlkemV5Keccak2_136_06_hints, List.mem_singleton] at hmem; subst hmem
      simp [envCtx136, AtomSep.ObjLink.LinkPlacement.resolveTarget]; rfl)
  refine abiCallOk_absorb_ctx (P := RODataAtomLoaded keccakRcAtom pl)
    (by unfold KeccakNeonLoadedCtx; ipm enter as [_, _, _, _, _, _, hrc]; ipm goal exact hrc) ?_
  let v4Spec : ProofLib.V4.V4CallSpec SepProp := {
    cc := 0
    pre := fun args =>
      ⌜args.length = 3 ∧
        (∃ x, args.getD 0 (.int .w64 0#64) = .int .w64 x) ∧
        (∃ x, args.getD 1 (.int .w64 0#64) = .int .w64 x) ∧
        (∃ x, args.getD 2 (.int .w64 0#64) = .int .w64 x) ∧
        msg0.length = msg1.length ∧ msg0.length < 2 ^ 32 ∧
        p0.toNat + msg0.length ≤ 2 ^ 64 ∧ p1.toNat + msg1.length ≤ 2 ^ 64⌝ ∗
      RODataAtomLoaded keccakRcAtom pl ∗
      slicePts (args.getD 0 (.int .w64 0#64)).as64 dqDesc p0 p1 msg0 msg1 ∗
      ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
      ptsToUninit (args.getD 1 (.int .w64 0#64)).as64 32 ∗
      ptsToUninit (args.getD 2 (.int .w64 0#64)).as64 32
    post := fun args _ =>
      slicePts (args.getD 0 (.int .w64 0#64)).as64 dqDesc p0 p1 msg0 msg1 ∗
      ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
      ptsTo (args.getD 1 (.int .w64 0#64)).as64 .full (sha3_256List msg0) ∗
      ptsTo (args.getD 2 (.int .w64 0#64)).as64 .full (sha3_256List msg1)
  }
  refine ProofLib.Arm64.V4.Bridges.abiCallOk_of_abiLowerSoundTermNoTpidrWith_conseq
    (v4Spec := v4Spec) (by dsimp [keccak2_136_06Spec, mlkemV5Keccak2_136_06_hints]; omega)
    (fun rb => by
      simp only [v4Spec, slicePts, keccak2_136_06Spec, readCallConvArgs, mlkemV5Keccak2_136_06_cc,
        List.map, Arm64Loc.readMachineRegs, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
      ipm enter as [pers hrc, [pure hp, hdesc, hm0, hm1, ho0, ho1]]
      rcases hp with ⟨h1, h2, h3, h4⟩
      ipm goal split left []
      · ipm goal pure
        exact ⟨rfl, ⟨rb.x0, rfl⟩, ⟨rb.x1, rfl⟩, ⟨rb.x2, rfl⟩, h1, h2, h3, h4⟩
      · ipm frame)
    (fun rb _ => by
      simp only [v4Spec, slicePts, keccak2_136_06Spec, readCallConvArgs, mlkemV5Keccak2_136_06_cc,
        List.map, Arm64Loc.readMachineRegs, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
      exact Entails.rfl)
    hLower (fun args ab _ => by
      dsimp only [v4Spec]
      ipm enter as [[pure hp, pers hrc, hdesc, hm0, hm1, ho0, ho1], halloc]
      rcases hp with ⟨hlen, h0, h1, h2, hm_eq, hm_lt, hp0_b, hp1_b⟩
      rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩ <;> simp at hlen
      rcases h0 with ⟨desc, rfl⟩; rcases h1 with ⟨out0, rfl⟩; rcases h2 with ⟨out1, rfl⟩
      dsimp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64]
      ipm goal apply by keccak2_136_06_v5_ok onExit dqDesc dq0 dq1 p0 p1 msg0 msg1 ab desc out0 out1
      ipm goal split left []; · ipm goal exact hrc
      ipm goal split left []; · ipm goal pure; exact ⟨hm_eq, hm_lt, hp0_b, hp1_b⟩
      ipm frame)

/-- Single-buffer (`p0 = p1`) `AbiCallOk` contract for `keccak2<136, 0x06>` (`SHA3-256`). -/
theorem keccak2_136_06_single_atom_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (dqDesc dq : Dfrac) (p : BitVec 64) (msg : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_06Atom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_06SingleSpec dqDesc dq p msg) :=
  single_of_dual_136_06 (keccak2_136_06_atom_ok hpl onExit dqDesc
    (KeccakNeonPermuteBase.dfracHalve dq) (KeccakNeonPermuteBase.dfracHalve dq) p p msg msg)

private theorem keccak2_136_1f_v5_ok {pl : LinkPlacement} (onExit : ProcessOutcome → Prop)
    (outLen : Nat) (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64) (msg0 msg1 : List (BitVec 8)) :
    ∀ ab desc out0 outLen0 out1 outLen1,
      (RODataAtomLoaded keccakRcAtom pl ∗
       ⌜(outLen = 32 ∨ outLen = 128) ∧
         outLen0 = BitVec.ofNat 64 outLen ∧ outLen1 = BitVec.ofNat 64 outLen ∧
         msg0.length = msg1.length ∧ msg0.length < 2 ^ 32 ∧
         p0.toNat + msg0.length ≤ 2 ^ 64 ∧ p1.toNat + msg1.length ≤ 2 ^ 64⌝ ∗
       slicePts desc dqDesc p0 p1 msg0 msg1 ∗
       ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
       ptsToUninit out0 outLen ∗ ptsToUninit out1 outLen ∗
       allocaRes mlkemV5Keccak2_136_1f_l1.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased (envCtx136 pl true) { tlsBase := 0#64 }
        mlkemV5Keccak2_136_1f_l1 ab
        (fun _ => |==> (allocaRes mlkemV5Keccak2_136_1f_l1.allocas ab ∗
          slicePts desc dqDesc p0 p1 msg0 msg1 ∗
          ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
          ptsTo out0 .full (shake256List outLen msg0) ∗
          ptsTo out1 .full (shake256List outLen msg1)))
        (fun _ => |==> (allocaRes mlkemV5Keccak2_136_1f_l1.allocas ab ∗
          slicePts desc dqDesc p0 p1 msg0 msg1 ∗
          ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
          ptsTo out0 .full (shake256List outLen msg0) ∗
          ptsTo out1 .full (shake256List outLen msg1)))
        (fun out _ => onExit out)
        [.int .w64 desc, .int .w64 out0, .int .w64 outLen0, .int .w64 out1, .int .w64 outLen1] := by
  intro ab desc out0 outLen0 out1 outLen1
  change _ ⊢ wp136 onExit pl true ab _ _ 0
    [.int .w64 desc, .int .w64 out0, .int .w64 outLen0, .int .w64 out1, .int .w64 outLen1]
  have halloc_eq : allocaRes mlkemV5Keccak2_136_1f_l1.allocas ab =
      (⌜(ab 0).toNat + 880 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 880 ∗ emp) := rfl
  ipm enter as [pers hrc, pure hp, hdesc, hm0, hm1, ho0, ho1, halloc]
  rcases hp with ⟨hout, rfl, rfl, hlen_eq, hlt32, hp0_bnd, hp1_bnd⟩
  ipm have [pure hab_bnd, h880, hemp] consuming halloc by Entails.of_eq halloc_eq
  have hpad0_bnd : (ab 0 + 592#64).toNat + 136 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hpad1_bnd : (ab 0 + 736#64).toNat + 136 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  ipm have [hd0, hd1, hd2, hd3] consuming hdesc by
    Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length)
  ipm have [hu0_8, hu8_8, hu176, hu400, hupad0, hupad0_8, hupad1, hupad1_8] consuming h880 by
    Entails.of_eq (split_uninit_880 (ab 0))
  ipm goal apply by b0_zero_136_1f (dqDesc := dqDesc) hlt32
  ipm goal split left [hd1, hu8_8, hu176, hu400]; · ipm frame
  ipm intro [hd1, hol1, hscr, hst]
  by_cases hlt136 : msg0.length < 136 <;> (
    simp only [hlt136, ↓reduceIte]
    first
    | rw [show packDualState keccakZeroState keccakZeroState =
          packDualState (keccakAbsorbPrefix 17 msg0 (msg0.length / 136))
            (keccakAbsorbPrefix 17 msg1 (msg0.length / 136)) by
        rw [Nat.div_eq_of_lt hlt136, keccakAbsorbPrefix_zero, keccakAbsorbPrefix_zero]]
    | (ipm have hdesc consuming [hd0, hd1, hd2, hd3] by
          Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length).symm
       ipm goal apply by keccak136_block_loop dqDesc dq0 dq1 true (some (BitVec.ofNat 64 outLen))
         rfl hlen_eq hlt32 hp0_bnd hp1_bnd (by omega)
       ipm goal split left [hdesc, hm0, hm1, hst, hscr]; · ipm frame
       ipm intro [hdesc, hm0, hm1, hst, hscr]
       ipm have [hd0, hd1, hd2, hd3] consuming hdesc by
         Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length))
    ipm goal apply by b7_pad_136_1f (dqDesc := dqDesc) (dq0 := dq0) hlen_eq hlt32 hp0_bnd hpad0_bnd
    ipm goal split left [hd0, hd3, hm0, hupad0, hupad1]; · ipm frame
    ipm intro [hd0, hd3, hm0, hpad0, hpad1]
    ipm goal apply by keccak136_b8_to_b13 dqDesc dq1 true (some (BitVec.ofNat 64 outLen))
      rfl hlen_eq hlt32 hp1_bnd hpad1_bnd
    ipm goal split left [hd2, hm1, hst, hscr, hpad0, hpad1]; · ipm frame
    ipm intro [hd2, hm1, hslots, hstScr, hpad0, hpad1]
    -- B13: reflective prefix (ops 0..82) + squeeze2<136> call + 6x isaRaw 280 + ret
    let s0f := keccakAbsorb 17 0x1f#8 msg0
    let s1f := keccakAbsorb 17 0x1f#8 msg1
    let c13 := mkCtx136 pl 0x1f#8 (ab 0) s0f s1f msg0 msg1 [out0, out1, BitVec.ofNat 64 outLen]
    have hb13 : evalLoopExitArgs (ab 0) s0f s1f (rcAddr pl)
        (l2ExitPass (ab 0) out0 out1 (some (BitVec.ofNat 64 outLen))) spec1f_L2.exitArgs =
        b13In1f.map (BVal.denote c13) := by
      simp only [b13In1f, l2ExitPass]
      rw [map_loopExitBVal c13 .rcBase (rcAddr pl) _ _ rfl]
      simp only [List.map, BVal.denote, c13, mkCtx136,
        List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simp only [ds136, specL2, off136, ↓reduceIte, Nat.reduceAdd]
    rw [hb13]
    ipm goal apply by ProofLib.Arm64.V4.wpBlockTerm_step_erased (blk := blk13_136 true) rfl (Entails.refl _)
    rw [← List.map_reverse, ← List.take_append_drop 83 (blk13_136 true).ops]
    ipm goal apply by wpOps_append_entails _ _ _ _
    ipm goal apply by wpOps_prefix_of_check c13 rfl rfl (show 1 ≤ 17 by decide)
      (show 17 ≤ 25 by decide) (show (0x1f#8 : BitVec 8) &&& 0x80#8 = 0#8 by decide) chkB13_1f
    ipm goal split left [hslots, hstScr, hol1]
    · rw [bSlotsProp_append, bSlotsProp_append, ← loopSlotsProp_eq_bSlots c13 _ false,
        bSlotsProp_scratch_eq c13 .ab0 192 25]
      dsimp only [bSlotsProp, KeccakNeonBlockSim.BSlot.denote, BBase.denote, c13, mkCtx136,
        List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      ipm frame
    ipm intro env', [pure hargs13, hsl13]
    have hsl13_eq : bSlotsProp c13 (scratchSlotsList .ab0 16 11 ++ dualSlotsList .ab0 192 false ++
          [(.ab0, 8#64, .full64 2)]) =
        ((scratchChain (ab 0) 16 11 ∗ ptsTo (ab 0 + 192#64) .full (packDualState s0f s1f)) ∗
         (ptsTo (ab 0 + 8#64) .full (leBytes64 (BitVec.ofNat 64 outLen)) ∗ emp)) := by
      rw [bSlotsProp_append, bSlotsProp_append, bSlotsProp_scratch_eq c13 .ab0 16 11,
        ← ptsTo_packDualState_eq_bSlots c13 .ab0 192 false]
      rfl
    ipm have [[hscr11, hst], [hol1, _]] consuming hsl13 by Entails.of_eq hsl13_eq
    have h13get : ∀ i < 12,
        ProofLib.V4.envGet env' ([52, 48, 46, 44, 50, 42, 76, 75, 74, 73, 72, 63].getD i 0) =
        (b13Args1f.map (BVal.denote c13)).getD i (.int .w64 0#64) := by
      intro i hi
      have h := congrArg (fun l => l.getD i (.int .w64 0#64)) hargs13
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
          i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h
    have hdrop83 : (blk13_136 true).ops.drop 83 =
        [Op.call 3 3 [52, 48, 46, 44, 50, 42], Op.isaRaw 280 [77], Op.isaRaw 280 [77],
         Op.isaRaw 280 [77], Op.isaRaw 280 [77], Op.isaRaw 280 [77], Op.isaRaw 280 [69]] := rfl
    have hterm13 : (blk13_136 true).term = ProofLib.V4.Term.ret [6] := rfl
    rw [hdrop83, hterm13]
    -- op 83: Op.call 3 3 (squeeze2<136>)
    have hcallArgs : envGetList env' [52, 48, 46, 44, 50, 42] =
        [.int .w64 (ab 0 + 192#64), .int .w64 out0, .int .w64 (BitVec.ofNat 64 outLen),
         .int .w64 out1, .int .w64 (BitVec.ofNat 64 outLen), .int .w64 (BitVec.ofNat 64 outLen)] := by
      have h0 := h13get 0 (by decide); have h1 := h13get 1 (by decide)
      have h2 := h13get 2 (by decide); have h3 := h13get 3 (by decide)
      have h4 := h13get 4 (by decide); have h5 := h13get 5 (by decide)
      simp only [envGetList, List.map, b13Args1f, BVal.denote, BBase.denote, c13, mkCtx136,
        List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some] at h0 h1 h2 h3 h4 h5 ⊢
      simp only [h0, h1, h2, h3, h4, h5]
    ipm goal apply by
      wpOps_call_wand (squeeze2_136V4Spec 3 outLen .full s0f s1f)
        (Or.inr (Or.inr ⟨rfl, rfl, rfl, outLen, .full, s0f, s1f, hout, rfl⟩))
    rw [hcallArgs]
    ipm goal split left [hst, ho0, ho1]
    · simp only [squeeze2_136V4Spec, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, Val.as64]
      ipm goal split left []; · ipm goal pure; exact ⟨trivial, trivial, trivial⟩
      ipm frame
    simp only [squeeze2_136V4Spec, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.as64]
    ipm intro retVals, [pure hret, hst, ho0, ho1]
    rcases hret with ⟨r, rfl⟩
    simp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
    -- ops 84..89: 6x Op.isaRaw 280 (preserveLow64)
    have hraw6 := h13get 6 (by decide); have hraw7 := h13get 7 (by decide)
    have hraw8 := h13get 8 (by decide); have hraw9 := h13get 9 (by decide)
    have hraw10 := h13get 10 (by decide); have hraw11 := h13get 11 (by decide)
    simp only [List.map, b13Args1f, BVal.denote, KeccakNeonBlockSim.B128.denote, c13, mkCtx136,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hraw6 hraw7 hraw8 hraw9 hraw10 hraw11
    ipm goal apply by wpOps_isaRaw_280_wand (v := KeccakNeonDefs.dualLane s0f s1f 20)
    ipm goal split left []; · ipm goal pure; simpa [envGetList, ProofLib.V4.envGet] using hraw6
    ipm intro _v1, pure _
    ipm goal apply by wpOps_isaRaw_280_wand (v := KeccakNeonDefs.dualLane s0f s1f 0)
    ipm goal split left []; · ipm goal pure; simpa [envGetList, ProofLib.V4.envGet] using hraw7
    ipm intro _v2, pure _
    ipm goal apply by wpOps_isaRaw_280_wand (v := KeccakNeonDefs.dualLane s0f s1f 7)
    ipm goal split left []; · ipm goal pure; simpa [envGetList, ProofLib.V4.envGet] using hraw8
    ipm intro _v3, pure _
    ipm goal apply by wpOps_isaRaw_280_wand (v := KeccakNeonDefs.dualLane s0f s1f 18)
    ipm goal split left []; · ipm goal pure; simpa [envGetList, ProofLib.V4.envGet] using hraw9
    ipm intro _v4, pure _
    ipm goal apply by wpOps_isaRaw_280_wand (v := KeccakNeonDefs.dualLane s0f s1f 9)
    ipm goal split left []; · ipm goal pure; simpa [envGetList, ProofLib.V4.envGet] using hraw10
    ipm intro _v5, pure _
    ipm goal apply by wpOps_isaRaw_280_wand (v := KeccakNeonDefs.dualLane s0f s1f 14)
    ipm goal split left []; · ipm goal pure; simpa [envGetList, ProofLib.V4.envGet] using hraw11
    ipm intro _v6, pure _
    ipm goal apply by ProofLib.Arm64.V4.wpOps_nil_erased (Entails.refl _)
    ipm goal apply by ProofLib.Arm64.V4.wpTerm_ret_erased (Entails.refl _)
    ipm update hu8_8 consuming hol1 by ptsTo_to_uninit_exact _ _ (AtomSep.length_leBytes64 _)
    ipm update hu176 consuming hscr11 by scratchChain_bupd_uninit16 (ab 0) 16 11 (by decide)
    ipm update hu400 consuming hst by ptsTo_to_uninit_exact _ _ (packDualState_length s0f s1f)
    ipm update hu592 consuming hpad0 by ptsTo_to_uninit_exact _ _ (keccakLastBlock_length 136 0x1f#8 msg0)
    ipm update hu736 consuming hpad1 by ptsTo_to_uninit_exact _ _ (keccakLastBlock_length 136 0x1f#8 msg1)
    ipm have hu880 consuming [hu0_8, hu8_8, hu176, hu400, hu592, hupad0_8, hu736, hupad1_8] by
      Entails.of_eq (split_uninit_880 (ab 0)).symm
    ipm have hdesc consuming [hd0, hd1, hd2, hd3] by
      Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length).symm
    rw [extract_shake256_eq hout msg0, extract_shake256_eq hout msg1]
    ipm goal apply by AtomSep.bupd_intro
    ipm goal split left [hu880, hemp]
    · rw [halloc_eq]; ipm goal split left []; · ipm goal pure; exact hab_bnd
      ipm frame
    · ipm frame)

/-- Dual-buffer `AbiCallOk` contract for `keccak2<136, 0x1f>` (`SHAKE-256`). -/
theorem keccak2_136_1f_atom_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (outLen : Nat) (dqDesc dq0 dq1 : Dfrac)
    (p0 p1 : BitVec 64) (msg0 msg1 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_1fAtom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_1fSpec outLen dqDesc dq0 dq1 p0 p1 msg0 msg1) := by
  have hven : emp ⊢ AtomLiveVeneersLoaded keccak2_136_1fAtom mlkemV5Keccak2_136_1f_hints pl :=
    atomLiveVeneers_of_allowed keccak2_136_1fAtom mlkemV5Keccak2_136_1f_hints pl
      [0xb4, 0x46c, 0x4bc, 0x91c] (by decide +kernel) (fun off hoff => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
        rcases hoff with rfl | rfl | rfl | rfl
        · exact hpl.ven_k88_1f_load
        · exact hpl.ven_k88_1f_mc0
        · exact hpl.ven_k88_1f_mc1
        · exact hpl.ven_k88_1f_sqz)
  have hLower := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    keccak2_136_1fAtom pl (KeccakNeonLoadedCtx pl)
    mlkemV5Keccak2_136_1f_ccTable mlkemV5Keccak2_136_1f_cc mlkemV5Keccak2_136_1f_hints
    mlkemV5Keccak2_136_1f_l1 (envCtx136 pl true) 96
    (fun d => if d.sym == 1 then 16 else if d.sym == 3 then 96 else 0)
    rfl (fun _ h => h) (by decide +kernel)
    (by unfold KeccakNeonLoadedCtx; ipm enter as [_, _, _, hc, _, _, _]; ipm goal exact hc)
    (by ipm enter as [pers _hc]; ipm goal apply by hven; ipm frame)
    mlkemV5Keccak2_136_1f_atom_ok
    (by intro d _; split <;> (try split) <;> omega)
    (fun desc calleeCc sig spec hmem hcc hsig hCall => by
      simp only [mlkemV5Keccak2_136_1f_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · rcases hCall with ⟨_, _, dqDesc', dq0', dq1', p0', len0', p1', len1', off', s0', s1',
            blk0', blk1', rfl⟩ | ⟨h12, _⟩ | ⟨_, h13, _⟩
        · simp only [mlkemV5Keccak2_136_1f_ccTable,
            GeneratedLean.VDec.MlKemV5Keccak2_136_1fDecomp.mlkemV5Keccak2_136_1f_ccEntries,
            List.find?, Option.map] at hcc
          cases hcc
          refine ⟨rfl, ?_⟩
          have hfl : sig.flavor = .sysv := by
            simp only [ProofLib.Arm64.V4.callConvToCallSig?,
              ProofLib.Arm64.V4.callConvToCallSigAux] at hsig
            cases hsig; rfl
          simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]
          refine Entails.trans
            (by unfold KeccakNeonLoadedCtx; ipm enter as [hlb, _, _, _, _, _, _]; ipm goal exact hlb)
            (fnSpecAt_loadBlock136_v4 rfl rfl hsig hfl (by decide))
        · cases h12
        · cases h13
      · rcases hCall with ⟨h21, _⟩ | ⟨_, _, dq', dstBs', srcBs', rfl⟩ | ⟨_, h23, _⟩
        · cases h21
        · simp only [mlkemV5Keccak2_136_1f_ccTable,
            GeneratedLean.VDec.MlKemV5Keccak2_136_1fDecomp.mlkemV5Keccak2_136_1f_ccEntries,
            List.find?, Option.map] at hcc
          cases hcc
          refine ⟨rfl, ?_⟩
          have hfl : sig.flavor = .sysv := by
            simp only [ProofLib.Arm64.V4.callConvToCallSig?,
              ProofLib.Arm64.V4.callConvToCallSigAux] at hsig
            cases hsig; rfl
          simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]
          refine Entails.trans
            (by unfold KeccakNeonLoadedCtx; ipm enter as [_, _, _, _, _, hmc, _]; ipm goal exact hmc)
            (fnSpecAt_memcpy_v4 hpl.sym_memcpy rfl rfl hsig hfl)
        · cases h23
      · rcases hCall with ⟨h31, _⟩ | ⟨h32, _⟩ | ⟨_, _, _, outLen', dqS', s0', s1', hout', rfl⟩
        · cases h31
        · cases h32
        · simp only [mlkemV5Keccak2_136_1f_ccTable,
            GeneratedLean.VDec.MlKemV5Keccak2_136_1fDecomp.mlkemV5Keccak2_136_1f_ccEntries,
            List.find?, Option.map] at hcc
          cases hcc
          refine ⟨rfl, ?_⟩
          have hfl : sig.flavor = .sysv := by
            simp only [ProofLib.Arm64.V4.callConvToCallSig?,
              ProofLib.Arm64.V4.callConvToCallSigAux] at hsig
            cases hsig; rfl
          simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]
          refine Entails.trans
            (by unfold KeccakNeonLoadedCtx; ipm enter as [_, hsqz, _, _, _, _, _]; ipm goal exact hsqz)
            (fnSpecAt_squeeze2_136_v4 rfl rfl hsig hfl (by decide) hout'))
    (hSyms := fun desc hmem => by
      simp only [mlkemV5Keccak2_136_1f_hints, List.mem_singleton] at hmem; subst hmem
      simp [envCtx136, AtomSep.ObjLink.LinkPlacement.resolveTarget]; rfl)
  refine abiCallOk_absorb_ctx (P := RODataAtomLoaded keccakRcAtom pl)
    (by unfold KeccakNeonLoadedCtx; ipm enter as [_, _, _, _, _, _, hrc]; ipm goal exact hrc) ?_
  let v4Spec : ProofLib.V4.V4CallSpec SepProp := {
    cc := 0
    pre := fun args =>
      ⌜args.length = 5 ∧
        (∃ x, args.getD 0 (.int .w64 0#64) = .int .w64 x) ∧
        (∃ x, args.getD 1 (.int .w64 0#64) = .int .w64 x) ∧
        (∃ x, args.getD 2 (.int .w64 0#64) = .int .w64 x) ∧
        (∃ x, args.getD 3 (.int .w64 0#64) = .int .w64 x) ∧
        (∃ x, args.getD 4 (.int .w64 0#64) = .int .w64 x) ∧
        (outLen = 32 ∨ outLen = 128) ∧
        (args.getD 2 (.int .w64 0#64)).as64 = BitVec.ofNat 64 outLen ∧
        (args.getD 4 (.int .w64 0#64)).as64 = BitVec.ofNat 64 outLen ∧
        msg0.length = msg1.length ∧ msg0.length < 2 ^ 32 ∧
        p0.toNat + msg0.length ≤ 2 ^ 64 ∧ p1.toNat + msg1.length ≤ 2 ^ 64⌝ ∗
      RODataAtomLoaded keccakRcAtom pl ∗
      slicePts (args.getD 0 (.int .w64 0#64)).as64 dqDesc p0 p1 msg0 msg1 ∗
      ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
      ptsToUninit (args.getD 1 (.int .w64 0#64)).as64 outLen ∗
      ptsToUninit (args.getD 3 (.int .w64 0#64)).as64 outLen
    post := fun args _ =>
      slicePts (args.getD 0 (.int .w64 0#64)).as64 dqDesc p0 p1 msg0 msg1 ∗
      ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
      ptsTo (args.getD 1 (.int .w64 0#64)).as64 .full (shake256List outLen msg0) ∗
      ptsTo (args.getD 3 (.int .w64 0#64)).as64 .full (shake256List outLen msg1)
  }
  refine ProofLib.Arm64.V4.Bridges.abiCallOk_of_abiLowerSoundTermNoTpidrWith_conseq
    (v4Spec := v4Spec) (by dsimp [keccak2_136_1fSpec, mlkemV5Keccak2_136_1f_hints]; omega)
    (fun rb => by
      simp only [v4Spec, slicePts, keccak2_136_1fSpec, readCallConvArgs, mlkemV5Keccak2_136_1f_cc,
        List.map, Arm64Loc.readMachineRegs, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
      ipm enter as [pers hrc, [pure hp, hdesc, hm0, hm1, ho0, ho1]]
      rcases hp with ⟨h0, h1, h2, h3, h4, h5, h6⟩
      ipm goal split left []
      · ipm goal pure
        exact ⟨rfl, ⟨rb.x0, rfl⟩, ⟨rb.x1, rfl⟩, ⟨rb.x2, rfl⟩, ⟨rb.x3, rfl⟩, ⟨rb.x4, rfl⟩,
          h0, h1, h2, h3, h4, h5, h6⟩
      · ipm frame)
    (fun rb _ => by
      simp only [v4Spec, slicePts, keccak2_136_1fSpec, readCallConvArgs, mlkemV5Keccak2_136_1f_cc,
        List.map, Arm64Loc.readMachineRegs, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
      exact Entails.rfl)
    hLower (fun args ab _ => by
      dsimp only [v4Spec]
      ipm enter as [[pure hp, pers hrc, hdesc, hm0, hm1, ho0, ho1], halloc]
      rcases hp with ⟨hlen, h0, h1, h2, h3, h4, hout, hl0, hl1, hm_eq, hm_lt, hp0_b, hp1_b⟩
      rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
      rcases h0 with ⟨desc, rfl⟩; rcases h1 with ⟨out0, rfl⟩; rcases h2 with ⟨outLen0, rfl⟩
      rcases h3 with ⟨out1, rfl⟩; rcases h4 with ⟨outLen1, rfl⟩
      dsimp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64] at hl0 hl1 ⊢
      ipm goal apply by keccak2_136_1f_v5_ok onExit outLen dqDesc dq0 dq1 p0 p1 msg0 msg1
        ab desc out0 outLen0 out1 outLen1
      ipm goal split left []; · ipm goal exact hrc
      ipm goal split left []; · ipm goal pure; exact ⟨hout, hl0, hl1, hm_eq, hm_lt, hp0_b, hp1_b⟩
      ipm frame)

/-- Single-buffer (`p0 = p1`) `AbiCallOk` contract for `keccak2<136, 0x1f>` (`SHAKE-256`). -/
theorem keccak2_136_1f_single_atom_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (outLen : Nat) (dqDesc dq : Dfrac)
    (p : BitVec 64) (msg : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_1fAtom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_1fSingleSpec outLen dqDesc dq p msg) :=
  single_of_dual_136_1f (keccak2_136_1f_atom_ok hpl onExit outLen dqDesc
    (KeccakNeonPermuteBase.dfracHalve dq) (KeccakNeonPermuteBase.dfracHalve dq) p p msg msg)

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon136
