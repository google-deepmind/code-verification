/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt3a -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetDrop3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom

/-!
# `libsignal_cli_ratchet::decrypt_signal` Failure, Version-Mismatch, & `try_decrypt` Error Paths (`Cli.RatchetDecrypt3b`)

Proves the `"decryption failed"` allocation tail (`+0x0858 -> +0x171c -> +0x1ae4 -> +0x1d20 ->
+0x1e08 -> +0x1ec4`), `session_version` mismatch (`+0x07e0..+0x0858`), and `try_decrypt_with_state`
error dispatch (`+0x1774`, distinguishing `DuplicatedMessage` from logged failure) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetDecrypt3b

open Arm64
open Arm64.Obj (pageOf)
open Arm64.Process (ProcessOutcome)
open Carbon (CalleeSavedPreserved MachineRegs SepProp SepPersistent StackBelow Entails Reaches emp emp_sepConj sepConj_emp
  sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left pure_sepConj_elim_left
  sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left sepExists_sepConj_right sepImp_intro sepImp_mp
  regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsToUninit_zero ptsToUninit_add ptsTo_append)
open Carbon.ObjLink (CodeAtom LinkPlacement roDataAtomLoaded_bounds)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word speTagBaseWord isSpeCopyTag isSpeStringTag
  SpeRuntimeVal SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn RustVecU8Own RustVecVecU8Own RustVecU8SliceOwn
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx CliRatchetDataCtx CliRatchetDataCtxPart2 CliRatchetDataCtxPart3)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (rawVecGrowOneSpec_frameX16 rawVecGrowOneSpec_frameX30)
open LibsignalBinary.Proofs.Cli.RatchetDefs (decryptSignalAtom ctx_ratchet_data)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp ofNat64_toNat reloc_pair reloc_vecU8 reaches_contradict_false reaches_strip_alloc_pure alloc_u8_pure)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (closure0Spec_frameX16 closure0Spec_frameX30 closure0_atom_ok reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetDrop3 (dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30 drop_glue_session_structure_atom_ok)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word64 split_ptsTo_word128 reaches_materialize_uninit IsNonReadyPollWord reloc_ptsTo_len relocAt_of_relocHead relocHead_speAny)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (spe_copy_tag_own spe_withString_own reaches_forget_ptsTo_len reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq reaches_apply_sub ss_cap_ne_neg1 sessionStructure_peek_cap)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (checkSubCodeAtom shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne shiftAtomPl_symAddr_apply)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (DecSavedRegs SimdV10To15Eq simdV10To15Eq_upd simdV10To15Eq_step DecArgSlots DecWakerCtx DecClosureEnv reaches_pers_extract sepImp_mp_swap liftDecSymOk liftDecAtomOk reaches_with_decSub reaches_exit_decSub)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt2a (ctx_ro_lanon_43 ctx_ro_cst16_offb0 DecExitPost)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3a (decWin1e08Atom decWin1e08Atom_ok DecSpillSlots reaches_forget_decSpillSlots reaches_forget_decClosureEnv DecSpeVecOwn dec_err_tail_from_1ec4)
open LibsignalBinary.Generated.Cli (lanon_0e93aae8a0e82aa84a1b3de7af9ca450_40AtomId lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43AtomId libsignal_cli_handshake_cst16_off40Atom libsignal_cli_ratchet_cst16_offb0Atom libsignal_cli_ratchet_cst16_offb0AtomId rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtomId rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId)

attribute [local simp] rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  closure0Spec_frameX16 closure0Spec_frameX30 dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  rawVecGrowOneSpec_frameX16 rawVecGrowOneSpec_frameX30 readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

/-! ## 1. Sub-Atom Windows (`0x07e0`, `0x171c`, `0x1ae4`, `0x1d20`) -/

@[expose] def decWin07e0Atom : CodeAtom :=
  { id := { unit := "__ratchet_dec_sub", idx := 0x07e0 }, align := 4,
    bytes := [0xd28000c8#32, 0x90000001#32, 0x91000021#32, 0xf2f00008#32, 0x911783e0#32, 0x913303e3#32, 0x911843e4#32, 0x528000e2#32, 0xb9061be9#32, 0xf9030be8#32, 0x94000000#32, 0xf94307f3#32, 0xf942ffe8#32, 0xeb08027f#32, 0x54000061#32, 0x9117e3e0#32, 0x94000000#32, 0x52800608#32, 0xf94303e9#32, 0x3dc187e0#32, 0x9b082668#32, 0x3dc18be1#32, 0x3dc18fe2#32, 0x91000669#32, 0xad000500#32, 0x3d800902#32, 0xf90307e9#32, 0x913303e0#32, 0x94000000#32, 0xf940a7f9#32, 0xf940abe8#32, 0x92800013#32, 0xf9030bf3#32, 0xb40075c8#32].flatMap leBytes32,
    relocs := [
      { offset := 0x4, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_40AtomId 0, addend := 0 }, { offset := 0x8, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_40AtomId 0, addend := 0 },
      { offset := 0x28, kind := .call26, target := .atom rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtomId 0, addend := 0 },
      { offset := 0x40, kind := .call26, target := .sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorE8grow_oneBQ_" false, addend := 0 },
      { offset := 0x70, kind := .call26, target := .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, addend := 0 } ] }

set_option maxRecDepth 200000 in
theorem decWin07e0Atom_ok : checkSubCodeAtom decryptSignalAtom decWin07e0Atom 0x07e0 = true := by decide

@[expose] def decWin171cAtom : CodeAtom :=
  { id := { unit := "__ratchet_dec_sub", idx := 0x171c }, align := 4,
    bytes := [0x910303fc#32, 0xf9430be8#32, 0xb100051f#32, 0x54001de0#32, 0xf94313e8#32, 0x3dc187e0#32, 0x911343e9#32, 0x913303e0#32, 0x52802b02#32, 0xf90277e8#32, 0x911843e8#32, 0x91008101#32, 0x3c808120#32, 0x94000000#32, 0x91020380#32, 0x913303e2#32, 0xaa1303e1#32, 0x94000000#32, 0x92800039#32, 0xf9402ffb#32, 0xf9026bf9#32, 0x140001d5#32, 0xd28000c9#32, 0xf9402ffb#32, 0x910303fc#32, 0xf2f00009#32, 0x91004539#32, 0xeb19011f#32, 0x54003980#32, 0x3dc137e0#32, 0x3dc13be1#32, 0x90000001#32, 0x91000021#32, 0x3dc13fe2#32, 0x911783e0#32, 0x913303e3#32, 0x912d83e4#32, 0x528000e2#32, 0x3d82dbe0#32, 0x3d82dfe1#32, 0x3d82e3e2#32, 0x94000000#32, 0xf94307f3#32, 0xf942ffe8#32, 0xeb08027f#32, 0x54000061#32, 0x9117e3e0#32, 0x94000000#32, 0x52800608#32, 0xf94303e1#32, 0x3dc137e0#32, 0x9b080669#32, 0x395773e8#32, 0x3dc13be1#32, 0x3dc13fe2#32, 0x91000662#32, 0x7100091f#32, 0xad000520#32, 0x3d800922#32, 0xf90307e2#32, 0x54ff8200#32].flatMap leBytes32,
    relocs := [
      { offset := 0x34, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x44, kind := .call26, target := .sym "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord19promote_old_session" false, addend := 0 },
      { offset := 0x7c, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_40AtomId 0, addend := 0 }, { offset := 0x80, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_40AtomId 0, addend := 0 },
      { offset := 0xa4, kind := .call26, target := .atom rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtomId 0, addend := 0 },
      { offset := 0xbc, kind := .call26, target := .sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorE8grow_oneBQ_" false, addend := 0 } ] }

set_option maxRecDepth 200000 in
theorem decWin171cAtom_ok : checkSubCodeAtom decryptSignalAtom decWin171cAtom 0x171c = true := by decide

@[expose] def decWin1ae4Atom : CodeAtom :=
  { id := { unit := "__ratchet_dec_sub", idx := 0x1ae4 }, align := 4,
    bytes := [0xf940afe9#32, 0x90000013#32, 0xf9400268#32, 0xb100053f#32, 0x540001c0#32, 0xf9402ffb#32, 0xb4001128#32, 0x913303e8#32, 0x91026380#32, 0x94000000#32, 0xf94663e8#32, 0xb100051f#32, 0x54000860#32, 0x3dc333e0#32, 0xf9466be8#32, 0x3d8287e0#32, 0xf90513e8#32, 0x1400004c#32, 0xf9402ffb#32, 0xb4000f88#32].flatMap leBytes32,
    relocs := [
      { offset := 0x4, kind := .adrpHi21, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }, { offset := 0x8, kind := .ldst64Lo12, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x24, kind := .call26, target := .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState30sender_ratchet_key_for_logging" false, addend := 0 } ] }

set_option maxRecDepth 200000 in
theorem decWin1ae4Atom_ok : checkSubCodeAtom decryptSignalAtom decWin1ae4Atom 0x1ae4 = true := by decide

@[expose] def decWin1d20Atom : CodeAtom :=
  { id := { unit := "__ratchet_dec_sub", idx := 0x1d20 }, align := 4, bytes := [0xf9400268#32, 0xb4000728#32].flatMap leBytes32,
    relocs := [{ offset := 0x0, kind := .ldst64Lo12, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }] }

set_option maxRecDepth 200000 in
theorem decWin1d20Atom_ok : checkSubCodeAtom decryptSignalAtom decWin1d20Atom 0x1d20 = true := by decide

/-! ## 2. `"decryption failed"` Allocation Tail (`+0x0858 -> +0x22e0`) -/

private theorem split_ptsTo_48_u128 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 48) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
        ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗
        ptsToU128 (p + 32#64) .full (word128OfBytesLE (bs.drop 32) 0)) := by
  rw [split_ptsTo_word128 p (n := 32) hl,
      split_ptsTo_word128 (p + 16#64) (n := 16) (by simp [hl]),
      split_ptsTo_word128 ((p + 16#64) + 16#64) (n := 0) (by simp [hl]),
      show List.drop 16 (List.drop 16 (List.drop 16 bs)) = [] by simp [hl], Carbon.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

private theorem pack_u128_3_to_ptsTo_48 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 48) :
    (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
      ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗
      ptsToU128 (p + 32#64) .full (word128OfBytesLE (bs.drop 32) 0)) = ptsTo p .full bs :=
  (split_ptsTo_48_u128 p hl).symm

private theorem peek_empty_vecVec (block : BitVec 64 → Nat → SepProp) (spF : BitVec 64) :
    RustVecVecU8Own block (spF + 0x140#64) .full [] ⊢
      ∃ₛ pb : BitVec 64,
        (ptsToU64 (spF + 0x148#64) .full pb ∗ ptsToU64 (spF + 0x150#64) .full 0#64) ∗
          ((ptsToU64 (spF + 0x148#64) .full pb ∗ ptsToU64 (spF + 0x150#64) .full 0#64) -∗
            RustVecVecU8Own block (spF + 0x140#64) .full []) := by
  dsimp only [RustVecVecU8Own, RustVecU8SliceOwn]
  refine sepExists_elim fun pc => sepExists_elim fun pb => pure_sepConj_elim_left fun hp => ?_
  simp only [List.length_nil, BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans ?_ (sepExists_intro _ pb)
  let Rest := if pc = 0 then emp else emp ∗ (ptsToUninit (pb + BitVec.ofNat 64 (24 * 0)) (24 * (pc - 0)) ∗ block pb (24 * pc))
  have hperm : (ptsToU64 (spF + 320#64) .full (BitVec.ofNat 64 pc) ∗ ptsToU64 (spF + 328#64) .full pb ∗
      ptsToU64 (spF + 336#64) .full (BitVec.ofNat 64 0) ∗ Rest) =
      ((ptsToU64 (spF + 328#64) .full pb ∗ ptsToU64 (spF + 336#64) .full 0#64) ∗
        (ptsToU64 (spF + 320#64) .full (BitVec.ofNat 64 pc) ∗ Rest)) := by sep_perm
  change (ptsToU64 (spF + 320#64) .full (BitVec.ofNat 64 pc) ∗ ptsToU64 (spF + 328#64) .full pb ∗
      ptsToU64 (spF + 336#64) .full (BitVec.ofNat 64 0) ∗ Rest) ⊢ _
  rw [hperm]; refine sepConj_mono_right _ (sepImp_intro ?_)
  refine Entails.trans ?_ (sepExists_intro _ pc); refine Entails.trans ?_ (sepExists_intro _ pb)
  simp only [List.length_nil] at hp
  rw [pure_eq_emp hp, emp_sepConj]
  change _ ⊢ ptsToU64 (spF + 320#64) .full (BitVec.ofNat 64 pc) ∗ ptsToU64 (spF + 328#64) .full pb ∗
    ptsToU64 (spF + 336#64) .full 0#64 ∗ Rest; sep_perm

private theorem peek_optSession_word0 (block : BitVec 64 → Nat → SepProp) (spF : BitVec 64)
    (curr : Option ProtoSessionData) :
    OptSessionStructureOwn block (spF + 0x158#64) .full curr ⊢
      ∃ₛ cw0 : BitVec 64, ptsToU64 (spF + 0x158#64) .full cw0 ∗
        (ptsToU64 (spF + 0x158#64) .full cw0 -∗ OptSessionStructureOwn block (spF + 0x158#64) .full curr) := by
  cases curr with
  | none =>
    dsimp only [OptSessionStructureOwn]; refine sepExists_elim fun t => pure_sepConj_elim_left fun hp => ?_
    refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
    refine sepConj_mono_right _ (sepImp_intro ?_)
    refine Entails.trans ?_ (sepExists_intro _ t); rw [pure_eq_emp hp, emp_sepConj]; sep_perm
  | some sdC =>
    dsimp only [OptSessionStructureOwn]; refine Entails.trans (sessionStructure_peek_cap (spF + 0x158#64) sdC) ?_
    refine sepExists_elim fun c => sepExists_elim fun rest => pure_sepConj_elim_left fun _ => ?_
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 c)); refine sepConj_mono_right _ (sepImp_intro ?_)
    exact Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (spF + 0x158#64) .full (BitVec.ofNat 64 c) ∗ rest) ∗ _)
      (sepImp_mp_swap (ptsToU64 (spF + 0x158#64) .full (BitVec.ofNat 64 c) ∗ rest) (SessionStructureOwn block (spF + 0x158#64) .full sdC))

private theorem speTag_nr {tag : Nat} (hle : tag ≤ 34) : IsNonReadyPollWord (speTagBaseWord + BitVec.ofNat 64 tag) := by
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 => exact ⟨by decide, by decide⟩
  | n + 35 => omega

theorem peek_speAny_word0 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (hp48 : p.toNat + 48 ≤ 2 ^ 64) :
    SignalProtocolErrorAnyOwn block p .full ⊢
      ∃ₛ (w0 : BitVec 64) (bs40 : List (BitVec 8)),
        ⌜IsNonReadyPollWord w0 ∧ bs40.length = 40⌝ ∗
        ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full bs40 ∗
        (if w0 == 0x8000000000000017#64 then emp
         else (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full bs40) -∗ SignalProtocolErrorAnyOwn block p .full) := by
  conv_lhs => dsimp only [SignalProtocolErrorAnyOwn]
  refine sepExists_elim fun rv => ?_
  cases rv with
  | copy tag pl40 =>
    dsimp only [SignalProtocolErrorValOwn]; refine pure_sepConj_elim_left fun ⟨_, htag, hl40⟩ => ?_
    have hle : tag ≤ 34 := by dsimp only [isSpeCopyTag] at htag; simp only [Bool.and_eq_true, decide_eq_true_eq] at htag; exact htag.1.1.1
    refine Entails.trans ?_ (sepExists_intro _ (speTagBaseWord + BitVec.ofNat 64 tag))
    refine Entails.trans ?_ (sepExists_intro _ pl40); rw [pure_eq_emp ⟨speTag_nr hle, hl40⟩, emp_sepConj]
    by_cases hd : (speTagBaseWord + BitVec.ofNat 64 tag == 0x8000000000000017#64) = true
    · rw [hd]; simp only [↓reduceIte, sepConj_emp]; exact Entails.rfl
    · rw [Bool.eq_false_iff.mpr hd]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hw : emp ⊢ ((ptsToU64 p .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗ ptsTo (p + 8#64) .full pl40) -∗
          SignalProtocolErrorAnyOwn block p .full) :=
        sepImp_intro (by rw [emp_sepConj]; exact spe_copy_tag_own block p tag hp48 htag hl40)
      exact sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ hw))
  | withString tag strBytes tail16 =>
    dsimp only [SignalProtocolErrorValOwn]; refine pure_sepConj_elim_left fun ⟨_, htag, hl16⟩ => ?_
    have hne23 : (speTagBaseWord + BitVec.ofNat 64 tag == 0x8000000000000017#64) = false ∧ tag ≤ 34 := by
      dsimp only [isSpeStringTag] at htag; simp only [Bool.or_eq_true, beq_iff_eq] at htag
      rcases htag with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> exact ⟨rfl, by decide⟩
    have hr := reloc_pair (reloc_vecU8 block .full strBytes) (reloc_ptsTo_len .full tail16 16 hl16) (p + 8#64) (p + 8#64) (by bv_omega)
    dsimp only at hr; rw [show (p + 8#64) + BitVec.ofNat 64 24 = p + 32#64 by bv_omega] at hr
    refine Entails.trans (sepConj_mono_right (ptsToU64 p .full (speTagBaseWord + BitVec.ofNat 64 tag)) hr) ?_
    rw [sepExists_sepConj_right]; refine sepExists_elim fun bs40 => ?_
    have hp : (ptsToU64 p .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗ (⌜bs40.length = 24 + 16⌝ ∗ ptsTo (p + 8#64) .full bs40 ∗
          (ptsTo (p + 8#64) .full bs40 -∗ RustVecU8Own block (p + 8#64) .full strBytes ∗ ptsTo (p + 32#64) .full tail16))) =
        (⌜bs40.length = 40⌝ ∗ ptsToU64 p .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗ ptsTo (p + 8#64) .full bs40 ∗
          (ptsTo (p + 8#64) .full bs40 -∗ RustVecU8Own block (p + 8#64) .full strBytes ∗ ptsTo (p + 32#64) .full tail16)) := by sep_perm
    rw [hp]; refine pure_sepConj_elim_left fun hl40 => ?_
    refine Entails.trans ?_ (sepExists_intro _ (speTagBaseWord + BitVec.ofNat 64 tag)); refine Entails.trans ?_ (sepExists_intro _ bs40)
    rw [pure_eq_emp ⟨speTag_nr hne23.2, hl40⟩, emp_sepConj, hne23.1]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
    have hp2 : ((ptsTo (p + 8#64) .full bs40 -∗ RustVecU8Own block (p + 8#64) .full strBytes ∗ ptsTo (p + 32#64) .full tail16) ∗
        (ptsToU64 p .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗ ptsTo (p + 8#64) .full bs40)) =
        (ptsToU64 p .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
          ((ptsTo (p + 8#64) .full bs40 -∗ RustVecU8Own block (p + 8#64) .full strBytes ∗ ptsTo (p + 32#64) .full tail16) ∗ ptsTo (p + 8#64) .full bs40)) := by sep_perm
    rw [hp2]; refine Entails.trans (sepConj_mono_right _ (sepImp_mp _ _)) ?_
    exact Entails.trans (by sep_perm) (spe_withString_own block p tag strBytes tail16 hp48 (by dsimp only [isSpeStringTag] at *; omega) hl16)
  | sessionNotFound optName tail =>
    cases optName with
    | none =>
      dsimp only [SignalProtocolErrorValOwn]; refine pure_sepConj_elim_left fun ⟨_, hl40⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord); refine Entails.trans ?_ (sepExists_intro _ tail)
      rw [pure_eq_emp ⟨⟨by decide, by decide⟩, hl40⟩, emp_sepConj, show (vecNoneNicheWord == 0x8000000000000017#64) = false by decide]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hw : emp ⊢ ((ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail) -∗
          SignalProtocolErrorAnyOwn block p .full) := sepImp_intro (by
        rw [emp_sepConj]; conv_rhs => dsimp only [SignalProtocolErrorAnyOwn]
        refine Entails.trans ?_ (sepExists_intro _ (.sessionNotFound none tail))
        dsimp only [SignalProtocolErrorValOwn]; rw [pure_eq_emp ⟨hp48, hl40⟩, emp_sepConj]; exact Entails.rfl)
      exact sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ hw))
    | some nameBytes =>
      dsimp only [SignalProtocolErrorValOwn, RustVecU8Own]; refine pure_sepConj_elim_left fun ⟨_, hl24⟩ => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
      simp only [↓reduceIte, sepConj_assoc]; refine pure_sepConj_elim_left fun hvp => ?_
      have hc63 := hvp.2.2.1; have htn := ofNat64_toNat (n := cap) (by omega)
      have hnr : IsNonReadyPollWord (BitVec.ofNat 64 cap) := by
        refine ⟨fun h => ?_, fun h => ?_⟩ <;> have ht := congrArg BitVec.toNat h <;> rw [htn] at ht
        · rw [show resultOkNeg2Word.toNat = 2 ^ 64 - 2 by decide] at ht; omega
        · rw [show (-3#64 : BitVec 64).toNat = 2 ^ 64 - 3 by decide] at ht; omega
      have hne23 : (BitVec.ofNat 64 cap == 0x8000000000000017#64) = false := by
        apply Bool.eq_false_iff.mpr; intro h; have ht := congrArg BitVec.toNat (beq_iff_eq.mp h); rw [htn] at ht
        rw [show (0x8000000000000017#64 : BitVec 64).toNat = 2 ^ 63 + 23 by decide] at ht; omega
      let bs40 := leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length) ++ tail
      have hp40 : (ptsToU64 (p + 8#64) .full bufPtr ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 nameBytes.length) ∗ ptsTo (p + 24#64) .full tail) =
          ptsTo (p + 8#64) .full bs40 := by
        dsimp only [bs40, ptsToU64]; rw [List.append_assoc, ptsTo_append (addr := p + 8#64) (dq := .full) (by simp [hl24]),
            ptsTo_append (addr := (p + 8#64) + BitVec.ofNat 64 (leBytes64 bufPtr).length) (dq := .full) (by simp [hl24])]
        simp only [show (leBytes64 bufPtr).length = 8 by simp, show (leBytes64 (BitVec.ofNat 64 nameBytes.length)).length = 8 by simp, BitVec.add_assoc, BitVec.reduceAdd]
      refine Entails.trans (by rw [← hp40]; sep_perm : _ ⊢
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsTo (p + 8#64) .full bs40 ∗
          (if cap = 0 then emp else ptsTo bufPtr .full nameBytes ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 nameBytes.length) (cap - nameBytes.length) ∗ block bufPtr cap)) ?_
      refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap)); refine Entails.trans ?_ (sepExists_intro _ bs40)
      rw [pure_eq_emp ⟨hnr, by dsimp only [bs40]; simp [hl24]⟩, emp_sepConj, hne23]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
      conv_rhs => dsimp only [SignalProtocolErrorAnyOwn]
      refine Entails.trans ?_ (sepExists_intro _ (.sessionNotFound (some nameBytes) tail)); dsimp only [SignalProtocolErrorValOwn, RustVecU8Own]
      simp only [↓reduceIte]; rw [pure_eq_emp ⟨hp48, hl24⟩, emp_sepConj, ← hp40]
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ cap))
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ bufPtr))
      rw [pure_eq_emp hvp, emp_sepConj]; sep_perm

section
attribute [local irreducible] RustVecVecU8Own SessionStructureOwn OptSessionStructureOwn SignalProtocolErrorAnyOwn DecSpeVecOwn

set_option maxHeartbeats 400000 in
theorem dec_fail_from_0858 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {hasErr : Bool}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64} {msgVer32 : BitVec 32}
    {curr : Option ProtoSessionData} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat)
    (hrem : 96 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : mallocPhysCost 17 ≤ pa) (hsa : mallocSlotsCost 17 ≤ sa)
    (hsp : rb.sp = rb0.sp - 3856#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : ∀ pa' sa', pa - mallocPhysCost 17 ≤ pa' → sa - mallocSlotsCost 17 ≤ sa' →
      PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x0858#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        DecSpillSlots spF sretPtr localPtr smPtr msgVer32 ∗
        DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗ OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr ∗
        ptsToUninit (spF + 0x2b0#64) 0x50 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0x2b0 ∗ DecClosureEnv spF smPtr remotePtr ∗
        DecSpeVecOwn m.Block spF hasErr ∗ ptsToUninit (spF + 0x610#64) 0x890 ∗
        DecSavedRegs (spF + 0xea0#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (DecExitPost rb0 rem Out) := by
  intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al
  refine reaches_pers_extract hlog ?_
  have h610_sp : ptsToUninit (spF + 0x610#64) 0x890 = (ptsToUninit (spF + 0x610#64) 8 ∗ ptsToUninit (spF + 0x618#64) 0x888) := by
    rw [ptsToUninit_add (m := 8) (n := 0x888) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [peek_empty_vecVec m.Block spF]; sym_open_inv as ⟨pb⟩; rw [h610_sp]
  refine reaches_with_decSub decWin07e0Atom 0x07e0 0x078 hpl hctx decWin07e0Atom_ok rfl fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with sp := spF } := by cases rb; dsimp only at hsp ⊢; rw [hsp]
  rw [hr]; sym_steps 3; sym_branch _hprev0; exit_dec_sub pl ctx 0x171c#64
  sep_rw [sepImp_mp_swap (ptsToU64 (spF + 0x148#64) .full pb ∗ ptsToU64 (spF + 0x150#64) .full 0#64)
    (RustVecVecU8Own m.Block (spF + 0x140#64) .full [])]
  refine reaches_with_decSub decWin171cAtom 0x171c 0x000 hpl hctx decWin171cAtom_ok rfl fun hsub2 _ => ?_
  have _ := hsub2; sym_steps 3; sym_branch _h610; exit_dec_sub pl ctx 0x1ae4#64; sym_bind_regs r1ae4
  refine reaches_forget_u64 (spF + 0x610#64) (-1#64) (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x610#64) 8 0x888 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hd20 : ∀ rD : MachineRegs, rD.sp = spF → rD.x19 = pageOf (pl.symAddr maxLogLevelFilterSym) →
      rD.x27 = sretPtr → rD.x28 = spF + 0xc0#64 → SimdV10To15Eq rb0 rD →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x1d20#64)
        (ctx ∗ MaxLogOffCtx pl ∗ regsOwn rD ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
          DecSpillSlots spF sretPtr localPtr smPtr msgVer32 ∗
          DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
          RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗ OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr ∗
          ptsToUninit (spF + 0x2b0#64) 0x50 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
          ptsToUninit (spF + 0x320#64) 0x2b0 ∗ DecClosureEnv spF smPtr remotePtr ∗
          DecSpeVecOwn m.Block spF hasErr ∗ ptsToUninit (spF + 0x610#64) 0x890 ∗
          DecSavedRegs (spF + 0xea0#64) rb0 ∗ m.Heap pa sa ∗ Frame)
        (DecExitPost rb0 rem Out) := by
    intro rD d_sp d_19 d_27 d_28 hsD; dsimp only [MaxLogOffCtx]
    refine reaches_with_decSub decWin1d20Atom 0x1d20 0x000 hpl hctx decWin1d20Atom_ok rfl fun hsub3 _ => ?_
    have _ := hsub3
    have hrD : rD = { rD with sp := spF, x19 := pageOf (pl.symAddr maxLogLevelFilterSym), x27 := sretPtr, x28 := spF + 0xc0#64 } := by
      cases rD; dsimp only at d_sp d_19 d_27 d_28 ⊢; rw [d_sp, d_19, d_27, d_28]
    rw [hrD]; rw [← shiftAtomPl_symAddr_apply (pl := pl) (parentId := decryptSignalAtom.id) (subId := decWin1d20Atom.id) (startOff := 0x1d20) (sym := maxLogLevelFilterSym)]
    dsimp only [maxLogLevelFilterSym]; sym_steps 1; sym_branch _hlog0; exit_dec_sub pl ctx 0x1e08#64; sym_bind_regs rE
    have h320_sp : ptsToUninit (spF + 0x320#64) 0x2b0 =
        (ptsToUninit (spF + 0x320#64) 0x1b0 ∗ ptsToUninit (spF + 0x4d0#64) 16 ∗
          ptsToUninit (spF + 0x4e0#64) 8 ∗ ptsToUninit (spF + 0x4e8#64) 8 ∗
          ptsToUninit (spF + 0x4f0#64) 1 ∗ ptsToUninit (spF + 0x4f1#64) 15 ∗ ptsToUninit (spF + 0x500#64) 0xd0) := by
      rw [ptsToUninit_add (m := 0x1b0) (n := 0x100) (by decide),
          ptsToUninit_add (addr := (spF + 0x320#64) + 0x1b0#64) (m := 16) (n := 0xf0) (by decide),
          ptsToUninit_add (addr := ((spF + 0x320#64) + 0x1b0#64) + 16#64) (m := 8) (n := 0xe8) (by decide),
          ptsToUninit_add (addr := (((spF + 0x320#64) + 0x1b0#64) + 16#64) + 8#64) (m := 8) (n := 0xe0) (by decide),
          ptsToUninit_add (addr := ((((spF + 0x320#64) + 0x1b0#64) + 16#64) + 8#64) + 8#64) (m := 1) (n := 0xdf) (by decide),
          ptsToUninit_add (addr := (((((spF + 0x320#64) + 0x1b0#64) + 16#64) + 8#64) + 8#64) + 1#64) (m := 15) (n := 0xd0) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have h43_bnd : ctx ⊢ ⌜(pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.id).toNat + 17 ≤ 2 ^ 48⌝ :=
      Entails.trans (Entails.trans (ctx_ratchet_data hctx) (by unfold CliRatchetDataCtx CliRatchetDataCtxPart2; sep_cancel))
        (Entails.trans (roDataAtomLoaded_bounds _ pl) (Carbon.pure_elim fun ⟨_, hb⟩ => Carbon.pure_intro hb))
    have hb0_bnd : ctx ⊢ ⌜(pl.atomAddr libsignal_cli_ratchet_cst16_offb0Atom.id).toNat % 16 = 0 ∧ (pl.atomAddr libsignal_cli_ratchet_cst16_offb0Atom.id).toNat + 16 ≤ 2 ^ 48⌝ := by
      rw [hpl.shf_libsignal_cli_ratchet_cst16_offb0]
      exact Entails.trans (Entails.trans (ctx_ratchet_data hctx) (by unfold CliRatchetDataCtx CliRatchetDataCtxPart3; sep_cancel)) (roDataAtomLoaded_bounds libsignal_cli_handshake_cst16_off40Atom pl)
    rw [h320_sp]; refine reaches_pers_extract h43_bnd ?_; sym_open_inv as ⟨h43_48⟩
    refine reaches_pers_extract hb0_bnd ?_; sym_open_inv as ⟨hb0_al, hb0_48⟩; refine reaches_pers_extract (ctx_ro_lanon_43 hctx) ?_; refine reaches_pers_extract (ctx_ro_cst16_offb0 hpl hctx) ?_
    have h43_sp : ptsTo (pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.id) .discarded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.bytes =
        (ptsToU128 (pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.id) .discarded (word128OfBytesLE lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.bytes 0) ∗
          ptsTo (pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.id + 16#64) .discarded (lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.bytes.drop 16)) := by
      conv_lhs => rw [show lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.bytes =
        leBytes128 (word128OfBytesLE lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.bytes 0) ++ lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.bytes.drop 16 by decide]
      exact ptsTo_append (dq := .discarded) (by decide)
    have hb0_sp : ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_offb0Atom.id) .discarded libsignal_cli_ratchet_cst16_offb0Atom.bytes =
        ptsToU128 (pl.atomAddr libsignal_cli_ratchet_cst16_offb0Atom.id) .discarded (word128OfBytesLE libsignal_cli_ratchet_cst16_offb0Atom.bytes 0) :=
      congrArg (ptsTo _ .discarded) (by decide)
    rw [h43_sp, hb0_sp]; dsimp only [DecClosureEnv]
    refine reaches_with_decSub decWin1e08Atom 0x1e08 0x000 hpl hctx decWin1e08Atom_ok rfl fun hsub4 hven4 => ?_
    have _ := hsub4; have _ := hven4 decWin1e08Atom.id 0x0; have _ := hven4 decWin1e08Atom.id 0xc
    have _ : m.mallocStackNeed ≤ rem := by omega
    sym_call (liftDecSymOk decWin1e08Atom 0x1e08 (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt))
    have hsA := simdV10To15Eq_step (simdV10To15Eq_upd hsD) ‹CalleeSavedPreserved _ _›; sym_steps 2
    obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := 17) (pa := pa) (sa := sa) (by decide) (by decide) hpa hsa
    sym_call (liftDecSymOk decWin1e08Atom 0x1e08 (rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm))
    have hsB := simdV10To15Eq_step hsA ‹CalleeSavedPreserved _ _›; sym_branch hoom
    · simp only [beq_iff_eq] at hoom; simp only [hoom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
    · let aPtr := rb_ret.x0
      refine reaches_strip_alloc_pure (o := aPtr) (n := 17) (by sep_frame; exact Entails.rfl) fun haNe _ haBnd => ?_
      have ha_sp : ptsToUninit aPtr 17 = (ptsToUninit aPtr 16 ∗ ptsToUninit (aPtr + 16#64) 1) := ptsToUninit_add (m := 16) (n := 1) (by decide)
      refine reaches_apply_sub (Entails.of_eq ha_sp) (by sep_frame; exact Entails.rfl) ?_
      have heq43 : pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.id =
          (shiftAtomPl pl decryptSignalAtom.id decWin1e08Atom.id 0x1e08).atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43AtomId :=
        (shiftAtomPl_atomAddr_ne pl decryptSignalAtom.id decWin1e08Atom.id lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43AtomId 0x1e08 (by decide)).symm
      have heqb0 : pl.atomAddr libsignal_cli_ratchet_cst16_offb0Atom.id =
          (shiftAtomPl pl decryptSignalAtom.id decWin1e08Atom.id 0x1e08).atomAddr libsignal_cli_ratchet_cst16_offb0AtomId :=
        (shiftAtomPl_atomAddr_ne pl decryptSignalAtom.id decWin1e08Atom.id libsignal_cli_ratchet_cst16_offb0AtomId 0x1e08 (by decide)).symm
      rw [heq43] at h43_48 ⊢; rw [heqb0] at hb0_al hb0_48 ⊢
      have _ := hb0_al; have _ : ((shiftAtomPl pl decryptSignalAtom.id decWin1e08Atom.id 0x1e08).atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43AtomId).toNat + 16 ≤ 2 ^ 64 := by omega
      have _ : ((shiftAtomPl pl decryptSignalAtom.id decWin1e08Atom.id 0x1e08).atomAddr libsignal_cli_ratchet_cst16_offb0AtomId).toNat + 16 ≤ 2 ^ 64 := by omega
      sym_steps 18; exit_dec_sub pl ctx 0x1ec4#64; sym_bind_regs rC
      refine reaches_materialize_uninit (spF + 0x4f1#64) 15 (by sep_frame; exact Entails.rfl) fun pad15 hpad15 => ?_
      let str17 := leBytes128 (word128OfBytesLE lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.bytes 0) ++ [0x64#8]
      have ha_full : (ptsTo (aPtr + 16#64) .full [0x64#8] ∗
          ptsTo aPtr .full (leBytes128 (word128OfBytesLE lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.bytes 0))) = ptsTo aPtr .full str17 := by
        rw [Carbon.sepConj_comm]; dsimp only [str17]
        exact (ptsTo_append (addr := aPtr) (bs1 := leBytes128 (word128OfBytesLE lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.bytes 0)) (bs2 := [0x64#8]) (by simp)).symm
      let bs40 := leBytes64 17#64 ++ leBytes64 aPtr ++ leBytes64 17#64 ++ (2#8 :: pad15)
      have hpack40 : ∀ p : BitVec 64, (ptsToU64 (p + 8#64) .full 17#64 ∗ ptsToU64 (p + 16#64) .full aPtr ∗
            ptsToU64 (p + 24#64) .full 17#64 ∗ ptsTo (p + 32#64) .full (2#8 :: pad15)) = ptsTo (p + 8#64) .full bs40 := by
        intro p; dsimp only [bs40, ptsToU64]
        rw [List.append_assoc, List.append_assoc, ptsTo_append (addr := p + 8#64) (by simp [hpad15]),
            ptsTo_append (addr := (p + 8#64) + BitVec.ofNat 64 (leBytes64 17#64).length) (by simp [hpad15]),
            ptsTo_append (addr := ((p + 8#64) + BitVec.ofNat 64 (leBytes64 17#64).length) + BitVec.ofNat 64 (leBytes64 aPtr).length) (by simp [hpad15])]
        simp only [show (leBytes64 17#64).length = 8 by simp, show (leBytes64 aPtr).length = 8 by simp, BitVec.add_assoc, BitVec.reduceAdd]
      have h4d0_bs : (ptsTo (spF + 0x4d0#64) .full (leBytes128 (word128OfBytesLE libsignal_cli_ratchet_cst16_offb0Atom.bytes 0)) ∗
          ptsTo (spF + 0x4e0#64) .full (leBytes64 aPtr) ∗ ptsTo (spF + 0x4e8#64) .full (leBytes64 17#64) ∗
          ptsTo (spF + 0x4f0#64) .full [2#8] ∗ ptsTo (spF + 0x4f1#64) .full pad15) =
          (ptsToU64 (spF + 0x4d0#64) .full (speTagBaseWord + 24#64) ∗ ptsTo (spF + 0x4d8#64) .full bs40) := by
        have h16 : ptsTo (spF + 0x4d0#64) .full (leBytes128 (word128OfBytesLE libsignal_cli_ratchet_cst16_offb0Atom.bytes 0)) =
            (ptsToU64 (spF + 0x4d0#64) .full (speTagBaseWord + 24#64) ∗ ptsToU64 (spF + 0x4d8#64) .full 17#64) := by
          dsimp only [ptsToU64]
          rw [show leBytes128 (word128OfBytesLE libsignal_cli_ratchet_cst16_offb0Atom.bytes 0) = leBytes64 (speTagBaseWord + 24#64) ++ leBytes64 17#64 by decide,
              ptsTo_append (addr := spF + 0x4d0#64) (by simp), show (leBytes64 (speTagBaseWord + 24#64)).length = 8 by simp]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        have h4f0 : (ptsTo (spF + 0x4f0#64) .full [2#8] ∗ ptsTo (spF + 0x4f1#64) .full pad15) = ptsTo (spF + 0x4f0#64) .full (2#8 :: pad15) := by
          simpa only [List.singleton_append, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using
            (ptsTo_append (addr := spF + 0x4f0#64) (bs1 := [2#8]) (bs2 := pad15) (by simp [hpad15])).symm
        have hp := hpack40 (spF + 0x4d0#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp
        rw [h16, h4f0]; dsimp only [ptsToU64] at hp ⊢; rw [← hp]; sep_perm
      refine reaches_apply_sub (Entails.of_eq ha_full) (by sep_frame; exact Entails.rfl)
        (reaches_apply_sub (Entails.of_eq h4d0_bs) (by simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_)
      refine reaches_forget_decSpillSlots spF sretPtr localPtr smPtr msgVer32 (by sep_frame; exact Entails.rfl)
        (reaches_forget_decClosureEnv spF smPtr remotePtr
          (by dsimp (config := { failIfUnchanged := false }) only [DecClosureEnv, ptsToU8, ptsToU64]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit (spF + 0x500#64) 0xd0 0x28 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_))
      have hx25C : rC.x25 = speTagBaseWord + 24#64 := by dsimp only [rC]; decide
      have hx27C : rC.x27 = sretPtr := rfl
      have hx28C : rC.x28 = spF + 0xc0#64 := rfl
      have hspC : rC.sp = spF := rfl
      have hsC : SimdV10To15Eq rb0 rC := simdV10To15Eq_upd hsB; clear_value rC
      refine Reaches.mono_pre (by dsimp only [spF]; simp only [Nat.reduceAdd]; sep_cancel)
        (dec_err_tail_from_1ec4 m (pa := pa - mallocPhysCost 17) (sa := sa - mallocSlotsCost 17)
          (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr)
          (sessPtr := sessPtr) (idPtr := idPtr) (curr := curr) (hasErr := hasErr)
          (Frame := ptsTo aPtr .full str17 ∗ m.Block aPtr 17 ∗ Frame)
          hpl hctx hrt hm hsp0 hf_le (by omega) hsret_al hsret_48 (by dsimp only [bs40]; simp [hpad15]) (by decide) (by decide) hspC hx25C hx27C hx28C hsC ?_)
      refine Entails.trans ?_ (hwand _ _ (Nat.le_refl _) (Nat.le_refl _))
      dsimp only [PollReadyVecResultOwn]; rw [← hpack40 sretPtr]
      have hvec17 : (ptsToU64 (sretPtr + 8#64) .full 17#64 ∗ ptsToU64 ((sretPtr + 8#64) + 8#64) .full aPtr ∗
          ptsToU64 ((sretPtr + 8#64) + 16#64) .full 17#64 ∗ ptsTo aPtr .full str17 ∗ m.Block aPtr 17) ⊢
          RustVecU8Own m.Block (sretPtr + 8#64) .full str17 := by
        dsimp only [RustVecU8Own]; refine Entails.trans ?_ (sepExists_intro _ 17); refine Entails.trans ?_ (sepExists_intro _ aPtr)
        have hd24 : (sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
        have hsl17 : str17.length = 17 := by dsimp only [str17]; simp
        have h17_ne : (17 : Nat) ≠ 0 := by decide
        rw [pure_eq_emp ⟨hd24, by simp [hsl17], by decide, haNe, haBnd⟩, emp_sepConj]
        simp only [h17_ne, ↓reduceIte, hsl17, Nat.sub_self, ptsToUninit_zero, emp_sepConj, BitVec.ofNat]; dsimp only [ptsToU64]; sep_perm
      have hspe : (ptsToU64 sretPtr .full (speTagBaseWord + 24#64) ∗ RustVecU8Own m.Block (sretPtr + 8#64) .full str17 ∗ ptsTo (sretPtr + 32#64) .full (2#8 :: pad15)) ⊢
          SignalProtocolErrorAnyOwn m.Block sretPtr .full :=
        spe_withString_own m.Block sretPtr 24 str17 (2#8 :: pad15) hsret_48 (by decide) (by simp [hpad15])
      refine Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm : _ ⊢
        (ptsToU64 sretPtr .full (speTagBaseWord + 24#64) ∗
          (ptsToU64 (sretPtr + 8#64) .full 17#64 ∗ ptsToU64 ((sretPtr + 8#64) + 8#64) .full aPtr ∗ ptsToU64 ((sretPtr + 8#64) + 16#64) .full 17#64 ∗ ptsTo aPtr .full str17 ∗ m.Block aPtr 17) ∗
          ptsTo (sretPtr + 32#64) .full (2#8 :: pad15)) ∗ m.Heap (pa - mallocPhysCost 17) (sa - mallocSlotsCost 17) ∗ Frame) ?_
      exact Carbon.sepConj_mono_left _ (Entails.trans (sepConj_mono_right _ (Carbon.sepConj_mono_left _ hvec17)) hspe)
  dsimp only [MaxLogOffCtx, DecSpillSlots]; sep_rw [peek_optSession_word0 m.Block spF curr]; sym_open_inv as ⟨cw0⟩
  refine reaches_with_decSub decWin1ae4Atom 0x1ae4 0x000 hpl hctx decWin1ae4Atom_ok rfl fun hsubA _ => ?_
  have _ := hsubA
  rw [← shiftAtomPl_symAddr_apply (pl := pl) (parentId := decryptSignalAtom.id) (subId := decWin1ae4Atom.id) (startOff := 0x1ae4) (sym := maxLogLevelFilterSym)]
  dsimp only [maxLogLevelFilterSym]; sym_steps 4; sym_branch hcw_neg1
  · sym_steps 1; sym_branch _hlogA; exit_dec_sub pl ctx 0x1d20#64; sym_bind_regs rD
    rw [shiftAtomPl_symAddr_apply]; sep_rw [sepImp_mp_swap (ptsToU64 (spF + 0x158#64) .full cw0) (OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr)]
    have hx19D : rD.x19 = pageOf (pl.symAddr maxLogLevelFilterSym) := by dsimp only [rD, maxLogLevelFilterSym]; rw [shiftAtomPl_symAddr_apply]
    exact Reaches.mono_pre (by dsimp only [MaxLogOffCtx, maxLogLevelFilterSym, DecSpillSlots]; sep_perm) (hd20 rD rfl hx19D rfl rfl (simdV10To15Eq_upd (simdV10To15Eq_upd hsimd)))
  · sym_steps 1; sym_branch _hlogB; exit_dec_sub pl ctx 0x1d20#64; sym_bind_regs rD
    rw [shiftAtomPl_symAddr_apply]; sep_rw [sepImp_mp_swap (ptsToU64 (spF + 0x158#64) .full cw0) (OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr)]
    have hx19D : rD.x19 = pageOf (pl.symAddr maxLogLevelFilterSym) := by dsimp only [rD, maxLogLevelFilterSym]; rw [shiftAtomPl_symAddr_apply]
    exact Reaches.mono_pre (by dsimp only [MaxLogOffCtx, maxLogLevelFilterSym, DecSpillSlots]; sep_perm) (hd20 rD rfl hx19D rfl rfl (simdV10To15Eq_upd (simdV10To15Eq_upd hsimd)))

end

/-! ## 3. `session_version` Mismatch (`+0x07e0`) & `try_decrypt` `.err` (`+0x1774`) -/

section
attribute [local irreducible] RustVecVecU8Own SessionStructureOwn OptSessionStructureOwn SignalProtocolErrorAnyOwn

set_option maxHeartbeats 400000 in
theorem dec_ver_mismatch_at_07e0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortPre : SepProp}
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64} {msgVer32 : BitVec 32}
    {curr : Option ProtoSessionData} {sd' : ProtoSessionData} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat)
    (hrem : max 384 (max pops.callStack (96 + m.mallocStackNeed + m.freeStackNeed)) ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : pops.callPhys + mallocPhysCost 17 ≤ pa) (hsa : pops.callSlots + mallocSlotsCost 17 ≤ sa)
    (hsp : rb.sp = rb0.sp - 3856#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : ∀ pa' sa', pa - (pops.callPhys + mallocPhysCost 17) ≤ pa' →
      sa - (pops.callSlots + mallocSlotsCost 17) ≤ sa' →
      PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x07e0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        DecSpillSlots spF sretPtr localPtr smPtr msgVer32 ∗
        DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗ OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr ∗
        ptsToUninit (spF + 0x2b0#64) 0x50 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0x2b0 ∗ DecClosureEnv spF smPtr remotePtr ∗
        DecSpeVecOwn m.Block spF false ∗ ptsToUninit (spF + 0x610#64) 0x6b0 ∗
        SessionStructureOwn m.Block (spF + 0xcc0#64) .full sd' ∗ ptsToUninit (spF + 0xe18#64) 0x88 ∗
        DecSavedRegs (spF + 0xea0#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (DecExitPost rb0 rem Out) := by
  intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al
  have h5f8_al : (spF + 0x5f8#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h5f8_16 : (spF + 0x5f8#64).toNat + 16 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have _ : 384 ≤ rem := by omega
  have _ : pops.callStack ≤ rem := by omega
  have _ : 96 + m.freeStackNeed ≤ rem := by omega
  have h610_sp : ptsToUninit (spF + 0x610#64) 0x6b0 =
      (ptsToUninit (spF + 0x610#64) 8 ∗ ptsToUninit (spF + 0x618#64) 4 ∗
        ptsToUninit (spF + 0x61c#64) 36 ∗ ptsToUninit (spF + 0x640#64) 0x680) := by
    rw [ptsToUninit_add (m := 8) (n := 0x6a8) (by decide),
        ptsToUninit_add (addr := (spF + 0x610#64) + 8#64) (m := 4) (n := 0x6a4) (by decide),
        ptsToUninit_add (addr := ((spF + 0x610#64) + 8#64) + 4#64) (m := 36) (n := 0x680) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h610_sp]; dsimp only [DecSpeVecOwn]
  refine reaches_with_decSub decWin07e0Atom 0x07e0 0x000 hpl hctx decWin07e0Atom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven decWin07e0Atom.id 0x28; have _ := hven decWin07e0Atom.id 0x40; have _ := hven decWin07e0Atom.id 0x70
  have hr : rb = { rb with sp := spF } := by cases rb; dsimp only at hsp ⊢; rw [hsp]
  rw [hr]; sym_steps 10
  sym_call (liftDecAtomOk decWin07e0Atom 0x07e0 (closure0_atom_ok hctx hproto.maxLogOff))
  have hs1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimd) ‹CalleeSavedPreserved _ _›
  sym_steps 3; sym_branch _hne0; sym_steps 1
  have _ := h5f8_al; have _ := h5f8_16
  have _ : pops.callPhys ≤ pa := by omega
  have _ : pops.callSlots ≤ sa := by omega
  sym_call (liftDecSymOk decWin07e0Atom 0x07e0 (hproto.grow_one_spe_ok (spF + 0x5f8#64) 8#64 0 [] pa sa (by decide)))
  have hs2 := simdV10To15Eq_step hs1 ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨newCap, newBufPtr, pa1, sa1, h0lt, hc63, h48_63, hbufNe, hbufAl, hbufBnd, hpa1, hsa1⟩
  have _ : newBufPtr.toNat + 48 ≤ 2 ^ 64 := by omega
  simp only [Carbon.ptsTo_nil, emp_sepConj, Nat.sub_zero]; rw [show BitVec.ofNat 64 0 = 0#64 from rfl]
  refine reaches_forget_ptsTo_len (spF + 0x618#64) 4 rfl (by sep_frame; exact Entails.rfl)
    (reaches_merge_uninit (spF + 0x618#64) 4 36 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)
  refine reaches_materialize_uninit (spF + 0x618#64) 40 (by sep_frame; exact Entails.rfl) fun pl40 hpl40 => ?_
  let bs48 := leBytes64 (speTagBaseWord + 6#64) ++ pl40
  have hbs48_len : bs48.length = 48 := by dsimp only [bs48]; simp [hpl40]
  have h610_48 : (ptsTo (spF + 0x610#64) .full (leBytes64 (speTagBaseWord + 6#64)) ∗ ptsTo (spF + 0x618#64) .full pl40) =
      (ptsToU128 (spF + 0x610#64) .full (word128OfBytesLE bs48 0) ∗
        ptsToU128 (spF + 0x620#64) .full (word128OfBytesLE (bs48.drop 16) 0) ∗
        ptsToU128 (spF + 0x630#64) .full (word128OfBytesLE (bs48.drop 32) 0)) := by
    have ha := (ptsTo_append (addr := spF + 0x610#64) (dq := .full) (bs1 := leBytes64 (speTagBaseWord + 6#64)) (bs2 := pl40) (by simp [hpl40])).symm
    rw [show (leBytes64 (speTagBaseWord + 6#64)).length = 8 by simp] at ha; simp only [BitVec.add_assoc, BitVec.reduceAdd] at ha
    rw [ha]; simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split_ptsTo_48_u128 (spF + 0x610#64) hbs48_len
  have hbuf_sp : ptsToUninit newBufPtr (48 * newCap) =
      (ptsToUninit newBufPtr 32 ∗ ptsToUninit (newBufPtr + 32#64) 16 ∗ ptsToUninit (newBufPtr + 48#64) (48 * newCap - 48)) := by
    conv_lhs => rw [show 48 * newCap = 32 + (16 + (48 * newCap - 48)) by omega]
    rw [ptsToUninit_add (m := 32) (n := 16 + (48 * newCap - 48)) (by omega),
        ptsToUninit_add (addr := newBufPtr + 32#64) (m := 16) (n := 48 * newCap - 48) (by omega)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_apply_sub (Entails.of_eq h610_48) (by simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
  rw [hbuf_sp]; sym_steps 7; rw [show (0#64 : BitVec 64) * BitVec.zeroExtend 64 (BitVec.truncate 32 48#64) = 0#64 by decide, BitVec.add_zero]; sym_steps 4
  sym_call (liftDecAtomOk decWin07e0Atom 0x07e0 (drop_glue_session_structure_atom_ok m (spF + 0xcc0#64) sd' pa1 sa1 hpl hctx hrt hm))
  have hs3 := simdV10To15Eq_step hs2 ‹CalleeSavedPreserved _ _›
  sep_rw [peek_empty_vecVec m.Block spF]; sym_open_inv as ⟨pb⟩; sym_steps 1
  exit_dec_sub pl ctx 0x0858#64; sym_bind_regs rOut; rw [← ptsToU128_pair_eq newBufPtr]
  sep_rw [sepImp_mp_swap (ptsToU64 (spF + 0x148#64) .full pb ∗ ptsToU64 (spF + 0x150#64) .full 0#64) (RustVecVecU8Own m.Block (spF + 0x140#64) .full [])]
  have hbuf_spe : (ptsToU128 newBufPtr .full (word128OfBytesLE bs48 0) ∗
      ptsToU128 (newBufPtr + 16#64) .full (word128OfBytesLE (bs48.drop 16) 0) ∗
      ptsToU128 (newBufPtr + 32#64) .full (word128OfBytesLE (bs48.drop 32) 0)) ⊢
      SignalProtocolErrorAnyOwn m.Block newBufPtr .full := by
    rw [pack_u128_3_to_ptsTo_48 newBufPtr hbs48_len]; dsimp only [bs48]
    rw [ptsTo_append (addr := newBufPtr) (dq := .full) (by simp [hpl40]), show (leBytes64 (speTagBaseWord + 6#64)).length = 8 by simp]
    exact spe_copy_tag_own m.Block newBufPtr 6 (by omega) (by decide) hpl40
  refine reaches_apply_sub hbuf_spe (by dsimp only [ptsToU128]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
  have hspeVec : (ptsToU64 (spF + 0x5f8#64) .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 ((spF + 0x5f8#64) + 8#64) .full newBufPtr ∗ ptsToU64 (spF + 0x608#64) .full 1#64 ∗
      SignalProtocolErrorAnyOwn m.Block newBufPtr .full ∗
      ptsToUninit (newBufPtr + 48#64) (48 * newCap - 48) ∗ m.Block newBufPtr (48 * newCap)) ⊢
      DecSpeVecOwn m.Block spF true := by
    dsimp only [DecSpeVecOwn]; refine Entails.trans ?_ (sepExists_intro _ newCap); refine Entails.trans ?_ (sepExists_intro _ newBufPtr)
    rw [pure_eq_emp ⟨by omega, hc63, h48_63, hbufNe, hbufAl, hbufBnd⟩, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; dsimp only [ptsToU64]; sep_perm
  refine reaches_apply_sub hspeVec (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x610#64) 16 rfl (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (spF + 0x620#64) 16 rfl (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (spF + 0x630#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_))
  refine reaches_merge_uninit (spF + 0x610#64) 16 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
    (reaches_merge_uninit (spF + 0x610#64) 32 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit (spF + 0x610#64) 48 0x680 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit (spF + 0x610#64) 0x6b0 344 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit (spF + 0x610#64) 0x808 0x88 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_))))
  have hspO : rOut.sp = spF := rfl
  exact Reaches.mono_pre (by dsimp only [spF]; simp only [Nat.reduceAdd]; sep_perm)
    (dec_fail_from_0858 m (pa := pa1) (sa := sa1) (hasErr := true) (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr)
      (sessPtr := sessPtr) (idPtr := idPtr) (msgVer32 := msgVer32) (curr := curr) (Frame := Frame)
      hpl hctx hproto.maxLogOff hrt hm hsp0 hf_le (by omega) hsret_al hsret_48
      (by omega) (by omega) hspO (simdV10To15Eq_upd hs3) fun pa2 sa2 hpa2 hsa2 =>
        hwand pa2 sa2 (by omega) (by omega))

set_option maxHeartbeats 400000 in
theorem dec_try_err_at_1774 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortPre : SepProp} (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {sretPtr smPtr remotePtr localPtr sessPtr idPtr w0 : BitVec 64}
    {msgVer32 : BitVec 32} {curr : Option ProtoSessionData} {sdErr : ProtoSessionData} {bs40 : List (BitVec 8)} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat)
    (hrem : max 384 (max pops.callStack (96 + m.mallocStackNeed + m.freeStackNeed)) ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : pops.callPhys + mallocPhysCost 17 ≤ pa) (hsa : pops.callSlots + mallocSlotsCost 17 ≤ sa)
    (hw0 : IsNonReadyPollWord w0) (hl40 : bs40.length = 40)
    (hsp : rb.sp = rb0.sp - 3856#64) (hx8 : rb.x8 = w0) (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : ∀ pa' sa', pa - (pops.callPhys + mallocPhysCost 17) ≤ pa' →
      sa - (pops.callSlots + mallocSlotsCost 17) ≤ sa' →
      PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x1774#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        DecSpillSlots spF sretPtr localPtr smPtr msgVer32 ∗
        DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗ OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr ∗
        ptsToUninit (spF + 0x2b0#64) 0x50 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0x1b0 ∗ ptsToU64 (spF + 0x4d0#64) .full w0 ∗
        ptsTo (spF + 0x4d8#64) .full bs40 ∗
        (if w0 == 0x8000000000000017#64 then emp
         else (ptsToU64 (spF + 0x4d0#64) .full w0 ∗ ptsTo (spF + 0x4d8#64) .full bs40) -∗
           SignalProtocolErrorAnyOwn m.Block (spF + 0x4d0#64) .full) ∗
        ptsToUninit (spF + 0x500#64) 0xd0 ∗ DecClosureEnv spF smPtr remotePtr ∗
        DecSpeVecOwn m.Block spF false ∗ ptsToUninit (spF + 0x610#64) 0x6b0 ∗
        SessionStructureOwn m.Block (spF + 0xcc0#64) .full sdErr ∗ ptsToUninit (spF + 0xe18#64) 0x88 ∗
        DecSavedRegs (spF + 0xea0#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (DecExitPost rb0 rem Out) := by
  intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al; have _ : 384 ≤ rem := by omega
  have _ : pops.callStack ≤ rem := by omega
  have _ : 96 + m.freeStackNeed ≤ rem := by omega
  dsimp only [DecSpillSlots]
  refine reaches_with_decSub decWin171cAtom 0x171c 0x058 hpl hctx decWin171cAtom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven decWin171cAtom.id 0xa4; have _ := hven decWin171cAtom.id 0xbc
  have hr : rb = { rb with sp := spF, x8 := w0 } := by cases rb; dsimp only at hsp hx8 ⊢; rw [hsp, hx8]
  rw [hr]; sym_steps 6; sym_branch hdup23
  · exit_dec_sub pl ctx 0x1ebc#64
    rw [hdup23]; simp only [↓reduceIte, emp_sepConj]
    have hw23 : w0 = speTagBaseWord + BitVec.ofNat 64 23 := beq_iff_eq.mp hdup23
    refine reaches_with_decSub decWin1e08Atom 0x1e08 0x0b4 hpl hctx decWin1e08Atom_ok rfl fun hsubE hvenE => ?_
    have _ := hsubE; have _ := hvenE decWin1e08Atom.id 0xb8; sym_steps 1
    sym_call (liftDecAtomOk decWin1e08Atom 0x1e08 (drop_glue_session_structure_atom_ok m (spF + 0xcc0#64) sdErr pa sa hpl hctx hrt hm))
    have hs1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimd) ‹CalleeSavedPreserved _ _›
    exit_dec_sub pl ctx 0x1ec4#64; sym_bind_regs rC
    refine reaches_forget_decSpillSlots spF sretPtr localPtr smPtr msgVer32
      (by dsimp only [DecSpillSlots]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl)
      (reaches_forget_decClosureEnv spF smPtr remotePtr (by sep_frame; exact Entails.rfl) ?_)
    refine reaches_merge_uninit (spF + 0x500#64) 0xd0 0x28 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit (spF + 0x610#64) 0x6b0 344 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit (spF + 0x610#64) 0x808 0x88 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_))
    have hspC : rC.sp = spF := rfl
    have hx25C : rC.x25 = w0 := by dsimp only [rC]; rw [hw23]; decide
    have hx27C : rC.x27 = sretPtr := rfl
    have hx28C : rC.x28 = spF + 0xc0#64 := rfl
    have hsC : SimdV10To15Eq rb0 rC := simdV10To15Eq_upd hs1
    clear_value rC
    refine Reaches.mono_pre (by dsimp only [spF]; simp only [Nat.reduceAdd]; sep_cancel)
      (dec_err_tail_from_1ec4 m (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr)
        (sessPtr := sessPtr) (idPtr := idPtr) (curr := curr) (hasErr := false) (Frame := Frame)
        hpl hctx hrt hm hsp0 hf_le (by omega) hsret_al hsret_48 hl40
        hw0.1 hw0.2 hspC hx25C hx27C hx28C hsC ?_)
    refine Entails.trans ?_ (hwand pa sa (by omega) (by omega))
    dsimp only [PollReadyVecResultOwn]; rw [hw23]
    exact Carbon.sepConj_mono_left _ (spe_copy_tag_own m.Block sretPtr 23 hsret_48 (by decide) hl40)
  · rw [hdup23]; simp only [Bool.false_eq_true, ↓reduceIte]
    have h5f8_al : (spF + 0x5f8#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
    have h5f8_16 : (spF + 0x5f8#64).toNat + 16 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
    let bs48_0 := leBytes64 w0 ++ bs40
    have hbs48_0 : bs48_0.length = 48 := by dsimp only [bs48_0]; simp [hl40]
    have h4d0_sp : (ptsToU64 (spF + 0x4d0#64) .full w0 ∗ ptsTo (spF + 0x4d8#64) .full bs40) =
        (ptsToU128 (spF + 0x4d0#64) .full (word128OfBytesLE bs48_0 0) ∗
          ptsToU128 (spF + 0x4e0#64) .full (word128OfBytesLE (bs48_0.drop 16) 0) ∗
          ptsToU128 (spF + 0x4f0#64) .full (word128OfBytesLE (bs48_0.drop 32) 0)) := by
      dsimp only [ptsToU64, bs48_0]
      have ha := (ptsTo_append (addr := spF + 0x4d0#64) (dq := .full) (bs1 := leBytes64 w0) (bs2 := bs40) (by simp [hl40])).symm
      rw [show (leBytes64 w0).length = 8 by simp] at ha; simp only [BitVec.add_assoc, BitVec.reduceAdd] at ha
      rw [ha]; simpa only [bs48_0, BitVec.add_assoc, BitVec.reduceAdd] using split_ptsTo_48_u128 (spF + 0x4d0#64) hbs48_0
    have h610_sp : ptsToUninit (spF + 0x610#64) 0x6b0 =
        (ptsToUninit (spF + 0x610#64) 0x550 ∗ ptsToUninit (spF + 0xb60#64) 16 ∗
          ptsToUninit (spF + 0xb70#64) 16 ∗ ptsToUninit (spF + 0xb80#64) 16 ∗
          ptsToUninit (spF + 0xb90#64) 0x130) := by
      rw [ptsToUninit_add (m := 0x550) (n := 0x160) (by decide),
          ptsToUninit_add (addr := (spF + 0x610#64) + 0x550#64) (m := 16) (n := 0x150) (by decide),
          ptsToUninit_add (addr := ((spF + 0x610#64) + 0x550#64) + 16#64) (m := 16) (n := 0x140) (by decide),
          ptsToUninit_add (addr := (((spF + 0x610#64) + 0x550#64) + 16#64) + 16#64) (m := 16) (n := 0x130) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_apply_sub (Entails.of_eq h4d0_sp) (by simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    rw [h610_sp]; dsimp only [DecSpeVecOwn, DecClosureEnv]; sym_steps 12
    sym_call (liftDecAtomOk decWin171cAtom 0x171c (closure0_atom_ok hctx hproto.maxLogOff))
    have hs1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimd) ‹CalleeSavedPreserved _ _›
    sym_steps 3; sym_branch _hne0; sym_steps 1
    have _ := h5f8_al; have _ := h5f8_16
    have _ : pops.callPhys ≤ pa := by omega
    have _ : pops.callSlots ≤ sa := by omega
    sym_call (liftDecSymOk decWin171cAtom 0x171c (hproto.grow_one_spe_ok (spF + 0x5f8#64) 8#64 0 [] pa sa (by decide)))
    have hs2 := simdV10To15Eq_step hs1 ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨newCap, newBufPtr, pa1, sa1, h0lt, hc63, h48_63, hbufNe, hbufAl, hbufBnd, hpa1, hsa1⟩
    have _ : newBufPtr.toNat + 48 ≤ 2 ^ 64 := by omega
    simp only [Carbon.ptsTo_nil, emp_sepConj, Nat.sub_zero]; rw [show BitVec.ofNat 64 0 = 0#64 from rfl]
    have hrepack4d0 : (ptsToU128 (spF + 0x4d0#64) .full (word128OfBytesLE bs48_0 0) ∗
        ptsToU128 (spF + 0x4e0#64) .full (word128OfBytesLE (bs48_0.drop 16) 0) ∗
        ptsToU128 (spF + 0x4f0#64) .full (word128OfBytesLE (bs48_0.drop 32) 0) ∗
        ((ptsToU64 (spF + 0x4d0#64) .full w0 ∗ ptsTo (spF + 0x4d8#64) .full bs40) -∗
          SignalProtocolErrorAnyOwn m.Block (spF + 0x4d0#64) .full)) ⊢
        SignalProtocolErrorAnyOwn m.Block (spF + 0x4d0#64) .full := by
      rw [← sepConj_assoc, ← sepConj_assoc, sepConj_assoc (ptsToU128 _ _ _), h4d0_sp.symm]
      exact sepImp_mp_swap _ _
    refine reaches_apply_sub hrepack4d0 (by dsimp only [ptsToU128]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    sep_rw [relocAt_of_relocHead (relocHead_speAny m.Block) (by decide) (spF + 0x4d0#64) newBufPtr (by omega)]
    sym_open_inv as ⟨bs48, hbs48⟩
    have h4d0_u128 : ptsTo (spF + 0x4d0#64) .full bs48 =
        (ptsToU128 (spF + 0x4d0#64) .full (word128OfBytesLE bs48 0) ∗
          ptsToU128 (spF + 0x4e0#64) .full (word128OfBytesLE (bs48.drop 16) 0) ∗
          ptsToU128 (spF + 0x4f0#64) .full (word128OfBytesLE (bs48.drop 32) 0)) := by
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split_ptsTo_48_u128 (spF + 0x4d0#64) hbs48
    have hbuf_sp : ptsToUninit newBufPtr (48 * newCap) =
        (ptsToUninit newBufPtr 32 ∗ ptsToUninit (newBufPtr + 32#64) 16 ∗ ptsToUninit (newBufPtr + 48#64) (48 * newCap - 48)) := by
      conv_lhs => rw [show 48 * newCap = 32 + (16 + (48 * newCap - 48)) by omega]
      rw [ptsToUninit_add (m := 32) (n := 16 + (48 * newCap - 48)) (by omega),
          ptsToUninit_add (addr := newBufPtr + 32#64) (m := 16) (n := 48 * newCap - 48) (by omega)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [h4d0_u128, hbuf_sp]; sym_steps 9; rw [show (0#64 : BitVec 64) * BitVec.zeroExtend 64 (BitVec.truncate 32 48#64) = 0#64 by decide, BitVec.add_zero]; sym_steps 3; sym_branch _heq2; exit_dec_sub pl ctx 0x084c#64
    refine reaches_with_decSub decWin07e0Atom 0x07e0 0x06c hpl hctx decWin07e0Atom_ok rfl fun hsubD hvenD => ?_
    have _ := hsubD; have _ := hvenD decWin07e0Atom.id 0x70; sym_steps 1
    sym_call (liftDecAtomOk decWin07e0Atom 0x07e0 (drop_glue_session_structure_atom_ok m (spF + 0xcc0#64) sdErr pa1 sa1 hpl hctx hrt hm))
    have hs3 := simdV10To15Eq_step (simdV10To15Eq_upd hs2) ‹CalleeSavedPreserved _ _›
    sep_rw [peek_empty_vecVec m.Block spF]; sym_open_inv as ⟨pb⟩; sym_steps 1
    exit_dec_sub pl ctx 0x0858#64; sym_bind_regs rOut; rw [← ptsToU128_pair_eq newBufPtr]
    sep_rw [sepImp_mp_swap (ptsToU64 (spF + 0x148#64) .full pb ∗ ptsToU64 (spF + 0x150#64) .full 0#64) (RustVecVecU8Own m.Block (spF + 0x140#64) .full [])]
    have hnew_spe : (ptsTo newBufPtr .full (leBytes128 (word128OfBytesLE bs48 0)) ∗
        ptsTo (newBufPtr + 16#64) .full (leBytes128 (word128OfBytesLE (bs48.drop 16) 0)) ∗
        ptsTo (newBufPtr + 32#64) .full (leBytes128 (word128OfBytesLE (bs48.drop 32) 0)) ∗
        (ptsTo newBufPtr .full bs48 -∗ SignalProtocolErrorAnyOwn m.Block newBufPtr .full)) ⊢
        SignalProtocolErrorAnyOwn m.Block newBufPtr .full := by
      have hp := pack_u128_3_to_ptsTo_48 newBufPtr hbs48; dsimp only [ptsToU128] at hp
      rw [← sepConj_assoc, ← sepConj_assoc, sepConj_assoc (ptsTo newBufPtr _ _), hp]; exact sepImp_mp_swap _ _
    refine reaches_apply_sub hnew_spe (by dsimp only [ptsToU128]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    have hspeVec : (ptsToU64 (spF + 0x5f8#64) .full (BitVec.ofNat 64 newCap) ∗
        ptsToU64 ((spF + 0x5f8#64) + 8#64) .full newBufPtr ∗ ptsToU64 (spF + 0x608#64) .full 1#64 ∗
        SignalProtocolErrorAnyOwn m.Block newBufPtr .full ∗
        ptsToUninit (newBufPtr + 48#64) (48 * newCap - 48) ∗ m.Block newBufPtr (48 * newCap)) ⊢
        DecSpeVecOwn m.Block spF true := by
      dsimp only [DecSpeVecOwn]; refine Entails.trans ?_ (sepExists_intro _ newCap); refine Entails.trans ?_ (sepExists_intro _ newBufPtr)
      rw [pure_eq_emp ⟨by omega, hc63, h48_63, hbufNe, hbufAl, hbufBnd⟩, emp_sepConj]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; dsimp only [ptsToU64]; sep_perm
    refine reaches_apply_sub hspeVec (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x4d0#64) 16 rfl (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (spF + 0x4e0#64) 16 rfl (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (spF + 0x4f0#64) 16 rfl (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (spF + 0xb60#64) 16 rfl (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (spF + 0xb70#64) 16 rfl (by sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_len (spF + 0xb80#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_)))))
    refine reaches_merge_uninit (spF + 0x320#64) 0x1b0 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit (spF + 0x320#64) 0x1c0 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit (spF + 0x320#64) 0x1d0 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit (spF + 0x320#64) 0x1e0 0xd0 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)))
    refine reaches_merge_uninit (spF + 0x610#64) 0x550 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit (spF + 0x610#64) 0x560 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit (spF + 0x610#64) 0x570 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit (spF + 0x610#64) 0x580 0x130 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
            (reaches_merge_uninit (spF + 0x610#64) 0x6b0 344 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
              (reaches_merge_uninit (spF + 0x610#64) 0x808 0x88 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)))))
    have hspO : rOut.sp = spF := rfl
    exact Reaches.mono_pre
      (by dsimp only [spF, DecSpillSlots, DecClosureEnv, ptsToU64, ptsToU32, ptsToU8]
          simp only [Nat.reduceAdd]; sep_perm)
      (dec_fail_from_0858 m (pa := pa1) (sa := sa1) (hasErr := true) (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr)
        (sessPtr := sessPtr) (idPtr := idPtr) (msgVer32 := msgVer32) (curr := curr) (Frame := Frame)
        hpl hctx hproto.maxLogOff hrt hm hsp0 hf_le (by omega) hsret_al hsret_48
        (by omega) (by omega) hspO (simdV10To15Eq_upd hs3) fun pa2 sa2 hpa2 hsa2 =>
          hwand pa2 sa2 (by omega) (by omega))

end

end LibsignalBinary.Proofs.Cli.RatchetDecrypt3b
