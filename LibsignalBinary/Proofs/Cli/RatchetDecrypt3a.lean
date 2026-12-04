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
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt2a -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom

/-!
# `libsignal_cli_ratchet::decrypt_signal` Stack Helpers, `Vec<SPE>` Drop, & Error Tail (`Cli.RatchetDecrypt3a`)

Proves stack spill/closure-env cleanup helpers, polymorphic `SignalProtocolError` relocation, the
inline `Vec<SignalProtocolError>` jump-table drop loop (`+0x1ec4..+0x1f88`), and the shared error
return tail (`+0x1ec4 -> +0x20ec -> +0x22e0`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetDecrypt3a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac CalleeSavedPreserved MachineRegs SepProp SepPersistent StackBelow
  Entails Reaches emp sepConj_emp sepConj_assoc
  regsOwn ptsTo ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsToUninit_add roDataAtomLoaded_extract_slice conditionHolds_CS_addPState)
open Carbon.ObjLink (CodeAtom LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word speTagBaseWord
  isSpeCopyTag isSpeStringTag SpeRuntimeVal SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn
  RustVecU8Own RustVecVecU8Own ProtoSessionData SessionStructureOwn OptSessionStructureOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.RatchetDefs (decryptSignalAtom decryptSignalJtAtom ctx_decrypt_signal_jt)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (ofNat64_toNat ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_hrm_ctx reaches_forget_vecHdr24 reaches_forget_vec_data reaches_merge_uninit ofNat64_sub_one)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word128)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (checkSubCodeAtom shiftAtomPl_atomAddr_ne)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (DecSavedRegs SimdV10To15Eq simdV10To15Eq_upd simdV10To15Eq_step
  DecArgSlots DecWakerCtx DecClosureEnv reaches_pers_extract split_ptsTo_word32
  liftDecSymOk reaches_with_decSub reaches_exit_decSub)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt2a (Words36At words36_of_16_4_16 evalBfiW32 evalBitfield_bfi8_lsr8
  DecExitPost dec_drop_record_err_at_22e0)
open LibsignalBinary.Generated.Cli (lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43AtomId
  libsignal_cli_ratchet_cst16_offb0AtomId
  libsignal_cli_ratchet_rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId)

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

/-! ## 1. Sub-Atom Windows (`0x1e08`, `0x20ec`) -/

@[expose] def decWin1e08Atom : CodeAtom :=
  { id := { unit := "__ratchet_dec_sub", idx := 0x1e08 }, align := 4,
    bytes := [
      0x94000000#32, 0x52800220#32, 0x52800021#32, 0x94000000#32, 0xb4004320#32, 0x90000008#32, 0x91000108#32, 0x52800c89#32, 0x3dc00100#32, 0x90000008#32, 0x39004009#32, 0x52800229#32,
      0x3dc00101#32, 0x395773e8#32, 0xf90277e9#32, 0xd28000c9#32, 0xf2f00009#32, 0x3d800000#32, 0x3d8137e1#32, 0x91004939#32, 0xf90273e0#32, 0x3913c3e8#32, 0x14000019#32, 0x3dc33be0#32,
      0x3dc2dbe1#32, 0x911343e9#32, 0xf945bbe8#32, 0xf9026bf9#32, 0x3d813fe0#32, 0x3c808121#32, 0xf90277e8#32, 0x14000010#32, 0xd28000c8#32, 0xf9402ffb#32, 0x910303fc#32, 0xf2f00008#32,
      0x91004519#32, 0x1400000a#32, 0x3dc18fe0#32, 0x3dc287e1#32, 0xf94513e8#32, 0xf9026bf9#32, 0x3d813fe0#32, 0x3c808261#32, 0xf90277e8#32, 0x913303e0#32, 0x94000000#32, 0xf94307f5#32,
      0xf94303f4#32, 0xb4000515#32, 0x91004296#32, 0x52800277#32, 0x90000018#32, 0x91000318#32, 0x14000006#32, 0x52800022#32, 0x94000000#32, 0xf10006b5#32, 0x9100c2d6#32, 0x540003c0#32,
      0xf85f02c1#32, 0xd2410028#32, 0xf1008d1f#32, 0x9a973108#32, 0xf1006d1f#32, 0x54ffff08#32, 0x10fffee9#32, 0x38686b0a#32, 0x8b0a0929#32, 0xd61f0120#32, 0xf85f82c1#32, 0xb4fffe41#32,
      0xf94002c0#32, 0x17ffffee#32, 0xd1000428#32, 0xb1000d1f#32, 0x54fffda8#32, 0xf85f82c0#32, 0x17ffffe9#32, 0xa940ead3#32, 0xf9400348#32, 0xb4000068#32, 0xaa1303e0#32, 0xd63f0100#32,
      0xf9400741#32, 0xb4fffc81#32, 0xf9400b42#32, 0xaa1303e0#32, 0x17ffffe0#32, 0xf942ffe8#32, 0xb40000c8#32, 0x8b080508#32, 0xaa1403e0#32, 0x52800102#32, 0xd37ced01#32, 0x94000000#32,
      0x911343e9#32, 0xb944efe8#32, 0xb944dbf5#32, 0x3cc0c120#32, 0xb1000b3f#32, 0xb904c3e8#32, 0x3d812fe0#32, 0x54000a41#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x0, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0xc, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x14, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43AtomId 0, addend := 0 },
      { offset := 0x18, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43AtomId 0, addend := 0 },
      { offset := 0x24, kind := .adrpHi21, target := .atom libsignal_cli_ratchet_cst16_offb0AtomId 0, addend := 0 },
      { offset := 0x30, kind := .ldst128Lo12, target := .atom libsignal_cli_ratchet_cst16_offb0AtomId 0, addend := 0 },
      { offset := 0xb8, kind := .call26, target := .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, addend := 0 },
      { offset := 0xd0, kind := .adrpHi21, target := .atom libsignal_cli_ratchet_rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtomId 0, addend := 15 },
      { offset := 0xd4, kind := .addLo12, target := .atom libsignal_cli_ratchet_rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtomId 0, addend := 15 },
      { offset := 0xe0, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x17c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }

set_option maxRecDepth 200000 in
theorem decWin1e08Atom_ok : checkSubCodeAtom decryptSignalAtom decWin1e08Atom 0x1e08 = true := by decide

@[expose] def decWin20ecAtom : CodeAtom :=
  { id := { unit := "__ratchet_dec_sub", idx := 0x20ec }, align := 4,
    bytes := [
      0x3dc12fe0#32, 0xb944c3e8#32, 0x53087eb4#32, 0x3dc13fe1#32, 0x3d816be0#32, 0xb905b3e8#32, 0x3c8e4121#32, 0x14000076#32
    ].flatMap leBytes32,
    relocs := [] }

set_option maxRecDepth 200000 in
theorem decWin20ecAtom_ok : checkSubCodeAtom decryptSignalAtom decWin20ecAtom 0x20ec = true := by decide

/-! ## 2. Stack Partitions & Polymorphic `SPE` Relocation -/

@[expose] def DecSpillSlots (spF sretPtr localPtr smPtr : BitVec 64) (msgVer32 : BitVec 32) : SepProp :=
  ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full sretPtr ∗
  ptsToUninit (spF + 0x60#64) 0x18 ∗ ptsToU64 (spF + 0x78#64) .full localPtr ∗
  ptsToUninit (spF + 0x80#64) 0x18 ∗ ptsToU64 (spF + 0x98#64) .full smPtr ∗
  ptsToUninit (spF + 0xa0#64) 4 ∗ ptsToU32 (spF + 0xa4#64) .full msgVer32 ∗
  ptsToUninit (spF + 0xa8#64) 0x18

theorem reaches_forget_decSpillSlots {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (spF sretPtr localPtr smPtr : BitVec 64) (msgVer32 : BitVec 32)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ DecSpillSlots spF sretPtr localPtr smPtr msgVer32 ∗ R)
    (hk : Reaches onExit pc (ptsToUninit spF 0xc0 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [DecSpillSlots]; simp only [sepConj_assoc]
  refine reaches_forget_u64 (spF + 0x58#64) sretPtr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x78#64) localPtr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x98#64) smPtr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xa4#64) (bs := leBytes32 msgVer32) 4 rfl (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x58 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x60 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x78 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x80 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x98 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xa0 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xa4 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact reaches_merge_uninit spF 0xa8 0x18 (by decide) (by sep_perm) hk

theorem reaches_forget_decClosureEnv {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (spF smPtr remotePtr : BitVec 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ DecClosureEnv spF smPtr remotePtr ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x5d0#64) 0x28 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [DecClosureEnv]; simp only [sepConj_assoc]
  refine reaches_forget_u64 (spF + 0x5d0#64) remotePtr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (spF + 0x5dc#64) 2#8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x5e0#64) (spF + 0x5dc#64) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x5e8#64) smPtr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x5f0#64) (spF + 0x5d0#64) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x5d0#64) 8 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x5d0#64) 12 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x5d0#64) 13 3 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x5d0#64) 16 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x5d0#64) 24 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  exact reaches_merge_uninit (spF + 0x5d0#64) 32 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) hk

@[expose] def DecSpeVecOwn (block : BitVec 64 → Nat → SepProp) (spF : BitVec 64) : Bool → SepProp
  | false =>
    ptsToU64 (spF + 0x5f8#64) .full 0#64 ∗ ptsToU64 (spF + 0x600#64) .full 8#64 ∗ ptsToU64 (spF + 0x608#64) .full 0#64
  | true =>
    ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
      ⌜1 ≤ cap ∧ cap < 2 ^ 63 ∧ 48 * cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 48 * cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 (spF + 0x5f8#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (spF + 0x600#64) .full bufPtr ∗
      ptsToU64 (spF + 0x608#64) .full 1#64 ∗ SignalProtocolErrorAnyOwn block bufPtr .full ∗
      ptsToUninit (bufPtr + 48#64) (48 * cap - 48) ∗ block bufPtr (48 * cap)

/-! ## 3. Inline `Vec<SignalProtocolError>` Jump-Table Drop (`+0x1ec4..+0x1f88`) -/

private theorem spe_tag_facts {tag : Nat} (hle : tag ≤ 34) :
    (speTagBaseWord + BitVec.ofNat 64 tag) ^^^ 0x8000000000000000#64 = BitVec.ofNat 64 tag ∧
    decide (BitVec.ofNat 64 tag < 35#64) = true ∧
    decide (27#64 < BitVec.ofNat 64 tag) = decide (27 < tag) := by
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 => decide
  | n + 35 => omega

private theorem dec_spe_jt_copy_byte {tag : Nat} (hle : tag ≤ 27) (hcopy : isSpeCopyTag tag = true) :
    decryptSignalJtAtom.bytes.getD (15 + tag) 0#8 = 0#8 := by
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => revert hcopy; decide
  | n + 28 => omega

private theorem dec_spe_jt_string_byte {tag : Nat} (hstr : isSpeStringTag tag = true) :
    tag ≤ 27 ∧ decryptSignalJtAtom.bytes.getD (15 + tag) 0#8 = 13#8 := by
  have hle : tag ≤ 27 := by simp only [isSpeStringTag, Bool.or_eq_true, beq_iff_eq] at hstr; omega
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => revert hstr; decide

private theorem dec_spe_jt_19_byte : decryptSignalJtAtom.bytes.getD (15 + 19) 0#8 = 17#8 := by decide

private theorem dec_spe_jt_slice_eq {idx : Nat} (hle : idx ≤ 27) :
    (15 + idx) + 1 ≤ decryptSignalJtAtom.size ∧
    (decryptSignalJtAtom.bytes.drop (15 + idx)).take 1 = [decryptSignalJtAtom.bytes.getD (15 + idx) 0#8] := by
  match idx with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => decide
  | n + 28 => omega

private theorem spe_snf_some_flags {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) :
    ¬ ((BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64) < 35#64) ∧
    ConditionHolds .HI (Carbon.addPState (BitVec.ofNat 64 cap - 1#64) 3#64) = false := by
  have htn := ofNat64_toNat (n := cap) (by omega)
  have hmsb : (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).msb = true := by
    rw [BitVec.msb_xor, BitVec.msb_eq_toNat, htn, decide_eq_false (by omega)]; rfl
  have hx9_ge : 2 ^ 63 ≤ (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).toNat := by
    rw [BitVec.msb_eq_toNat, decide_eq_true_eq] at hmsb; exact hmsb
  have hlt35 : ¬ ((BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64) < 35#64) := by
    rw [BitVec.lt_def, show (35#64 : BitVec 64).toNat = 35 from rfl]; omega
  have hsub_tn : (BitVec.ofNat 64 cap - 1#64).toNat = cap - 1 := by
    rw [ofNat64_sub_one h1 h63, ofNat64_toNat (by omega)]
  have hcs : (Carbon.addPState (BitVec.ofNat 64 cap - 1#64) 3#64).c = false := by
    change ConditionHolds .CS (Carbon.addPState (BitVec.ofNat 64 cap - 1#64) 3#64) = false
    rw [conditionHolds_CS_addPState, hsub_tn, show (3#64 : BitVec 64).toNat = 3 from rfl]
    exact decide_eq_false (by omega)
  exact ⟨hlt35, by simp [ConditionHolds, hcs]⟩

private theorem dec_jt_byte_ctx {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (idx : Nat) (hle : idx ≤ 27) :
    ctx ⊢ ptsTo (pl.atomAddr decryptSignalJtAtom.id + BitVec.ofNat 64 (15 + idx)) .discarded
      [decryptSignalJtAtom.bytes.getD (15 + idx) 0#8] := by
  obtain ⟨hsub, htake⟩ := dec_spe_jt_slice_eq hle
  rw [← htake]; exact Entails.trans (ctx_decrypt_signal_jt hctx) (roDataAtomLoaded_extract_slice hsub)

private theorem dec_jt_pc_0 (jtStart : BitVec 64) :
    (jtStart + 228#64) + BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) <<< 2 = jtStart + 0xe4#64 := by bv_omega
private theorem dec_jt_pc_13 (jtStart : BitVec 64) :
    (jtStart + 228#64) + BitVec.zeroExtend 64 (BitVec.truncate 32 13#64) <<< 2 = jtStart + 0x118#64 := by bv_omega
private theorem dec_jt_pc_17 (jtStart : BitVec 64) :
    (jtStart + 228#64) + BitVec.zeroExtend 64 (BitVec.truncate 32 17#64) <<< 2 = jtStart + 0x128#64 := by bv_omega

set_option maxHeartbeats 400000 in
private theorem dec_spe_elem_drop_at_1ef8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {rb0 rb : MachineRegs} {spF bufPtr : BitVec 64} {rem pa sa : Nat}
    {rv : SpeRuntimeVal} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hrem : m.freeStackNeed ≤ rem)
    (hsp : rb.sp = spF) (hx20 : rb.x20 = bufPtr) (hx21 : rb.x21 = 1#64)
    (hx22 : rb.x22 = bufPtr + 16#64) (hx23 : rb.x23 = 19#64)
    (hx24 : rb.x24 = pl.atomAddr decryptSignalJtAtom.id + 15#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ r1 : MachineRegs, r1.sp = spF → r1.x20 = bufPtr → r1.x21 = 1#64 → r1.x22 = bufPtr + 16#64 →
      r1.x25 = rb.x25 → r1.x27 = rb.x27 → r1.x28 = rb.x28 → SimdV10To15Eq rb0 r1 →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x1eec#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗ ptsToUninit bufPtr 48 ∗ m.Heap pa sa ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x1ef8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ SignalProtocolErrorValOwn m.Block bufPtr .full rv ∗ m.Heap pa sa ∗ Frame) post := by
  have _ := hsp_al; have _ := hrem
  have hr : rb = { rb with
      sp := spF, x20 := bufPtr, x21 := 1#64, x22 := bufPtr + 16#64,
      x23 := 19#64, x24 := pl.atomAddr decryptSignalJtAtom.id + 15#64 } := by
    cases rb; dsimp only at hsp hx20 hx21 hx22 hx23 hx24 ⊢; rw [hsp, hx20, hx21, hx22, hx23, hx24]
  cases rv with
  | copy tag payload40 =>
    dsimp only [SignalProtocolErrorValOwn]; sym_open_inv as ⟨_, hcopy, hpl40⟩
    have htag34 : tag ≤ 34 := by simp only [isSpeCopyTag, Bool.and_eq_true, decide_eq_true_eq] at hcopy; exact hcopy.1.1.1
    obtain ⟨hxor, hlt35, hgt27⟩ := spe_tag_facts htag34
    by_cases hle27 : tag ≤ 27
    · have hbyte := dec_spe_jt_copy_byte hle27 hcopy; have hgt_f : decide (27 < tag) = false := decide_eq_false (by omega)
      refine reaches_pers_extract (dec_jt_byte_ctx hctx tag hle27) ?_; rw [hbyte]
      refine reaches_with_decSub decWin1e08Atom 0x1e08 0x0f0 hpl hctx decWin1e08Atom_ok rfl fun hsub _ => ?_
      have _ := hsub; rw [hr]; sym_steps 6; sym_branch hbhi
      · simp only [hxor, hlt35, ↓reduceIte, hgt27, hgt_f] at hbhi; cases hbhi
      · simp only [hxor, hlt35, ↓reduceIte]; sym_steps 3; sym_step; rw [dec_jt_pc_0]
        exit_dec_sub pl ctx 0x1eec#64; sym_bind_regs r1
        refine reaches_forget_u64 bufPtr _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (bufPtr + 8#64) 40 hpl40 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit bufPtr 8 40 (by decide) (by sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by sep_cancel) (hk r1 rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))
    · have hgt_t : decide (27 < tag) = true := decide_eq_true (by omega)
      refine reaches_with_decSub decWin1e08Atom 0x1e08 0x0f0 hpl hctx decWin1e08Atom_ok rfl fun hsub _ => ?_
      have _ := hsub; rw [hr]; sym_steps 6; sym_branch hbhi
      · exit_dec_sub pl ctx 0x1eec#64; sym_bind_regs r1
        refine reaches_forget_u64 bufPtr _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (bufPtr + 8#64) 40 hpl40 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit bufPtr 8 40 (by decide) (by sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by sep_cancel) (hk r1 rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))
      · simp only [hxor, hlt35, ↓reduceIte, hgt27, hgt_t] at hbhi; cases hbhi
  | withString tag strBytes tail16 =>
    dsimp only [SignalProtocolErrorValOwn, RustVecU8Own]
    sym_open_inv as ⟨strCap, strBuf, _, hstr, htail16, _, hstrLe, hstr63, hstrNe, _⟩
    obtain ⟨hle27, hbyte⟩ := dec_spe_jt_string_byte hstr
    obtain ⟨hxor, hlt35, hgt27⟩ := spe_tag_facts (tag := tag) (by omega)
    have hgt_f : decide (27 < tag) = false := decide_eq_false (by omega)
    refine reaches_pers_extract (dec_jt_byte_ctx hctx tag hle27) ?_; rw [hbyte]
    refine reaches_with_decSub decWin1e08Atom 0x1e08 0x0f0 hpl hctx decWin1e08Atom_ok rfl fun hsub hven => ?_
    have _ := hsub; have _ := hven decWin1e08Atom.id 0xe0
    rw [hr]; sym_steps 6; sym_branch hbhi
    · simp only [hxor, hlt35, ↓reduceIte, hgt27, hgt_f] at hbhi; cases hbhi
    · simp only [hxor, hlt35, ↓reduceIte]; sym_steps 3; sym_step; rw [dec_jt_pc_13]
      sym_steps 1; sym_branch hcap0
      · exit_dec_sub pl ctx 0x1eec#64; sym_bind_regs r1
        have hc0 : strCap = 0 := (ofNat64_eq_zero_iff (n := strCap) (by omega)).mp hcap0
        subst hc0; simp only [↓reduceIte]
        refine reaches_forget_vecHdr24 (bufPtr + 8#64) _ _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64 bufPtr _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (bufPtr + 32#64) 16 htail16 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit bufPtr 8 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit bufPtr 32 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by sep_cancel) (hk r1 rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))
      · have hc_ne : strCap ≠ 0 := fun h0 => by subst h0; simp at hcap0
        simp only [hc_ne, ↓reduceIte]; have _ := hstrNe
        refine reaches_forget_vec_data strBuf strCap strBytes hstrLe (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps 3
        sym_call (liftDecSymOk decWin1e08Atom 0x1e08 (dealloc_no_refund_in_hrm_ctx m strBuf strCap pa sa hpl hrt hm))
        have hs1 := simdV10To15Eq_step hsimd ‹CalleeSavedPreserved _ _›
        exit_dec_sub pl ctx 0x1eec#64; sym_bind_regs r1
        refine reaches_forget_vecHdr24 (bufPtr + 8#64) _ _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64 bufPtr _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (bufPtr + 32#64) 16 htail16 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit bufPtr 8 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit bufPtr 32 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by sep_cancel)
          (hk r1 rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs1))
  | sessionNotFound optName tail =>
    refine reaches_pers_extract (dec_jt_byte_ctx hctx 19 (by decide)) ?_; rw [dec_spe_jt_19_byte]
    cases optName with
    | none =>
      dsimp only [SignalProtocolErrorValOwn]; sym_open_inv as ⟨_, htail40⟩
      refine reaches_with_decSub decWin1e08Atom 0x1e08 0x0f0 hpl hctx decWin1e08Atom_ok rfl fun hsub _ => ?_
      have _ := hsub; rw [hr]; sym_steps 4
      simp only [show ¬ ((vecNoneNicheWord ^^^ 0x8000000000000000#64) < 35#64) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
      sym_steps 5; sym_step; rw [dec_jt_pc_17]
      sym_steps 2; sym_branch _hbhi2
      exit_dec_sub pl ctx 0x1eec#64; sym_bind_regs r1
      refine reaches_forget_u64 bufPtr _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo_len (bufPtr + 8#64) 40 htail40 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit bufPtr 8 40 (by decide) (by sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by sep_cancel) (hk r1 rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))
    | some nameBytes =>
      dsimp only [SignalProtocolErrorValOwn, RustVecU8Own]
      sym_open_inv as ⟨snfCap, snfBuf, _, htail24, _, hsnfLe, hsnf63, hsnfNe, _⟩
      refine reaches_with_decSub decWin1e08Atom 0x1e08 0x0f0 hpl hctx decWin1e08Atom_ok rfl fun hsub hven => ?_
      have _ := hsub; have _ := hven decWin1e08Atom.id 0xe0
      by_cases hc0 : snfCap = 0
      · subst hc0; simp only [↓reduceIte]; rw [hr]
        sym_steps 9; sym_step; rw [dec_jt_pc_17]
        sym_steps 2; sym_branch _hbhi2
        exit_dec_sub pl ctx 0x1eec#64; sym_bind_regs r1
        refine reaches_forget_vecHdr24 bufPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (bufPtr + 24#64) 24 htail24 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit bufPtr 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by sep_cancel) (hk r1 rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))
      · simp only [hc0, ↓reduceIte]; have _ := hsnfNe
        obtain ⟨hlt35_f, hhi_f⟩ := spe_snf_some_flags (by omega) hsnf63; have _ := hhi_f
        rw [hr]; sym_steps 4
        simp only [hlt35_f, decide_false, Bool.false_eq_true, ↓reduceIte]
        sym_steps 5; sym_step; rw [dec_jt_pc_17]
        sym_steps 2; sym_branch _hbhi2
        refine reaches_forget_vec_data snfBuf snfCap nameBytes hsnfLe (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps 3
        sym_call (liftDecSymOk decWin1e08Atom 0x1e08 (dealloc_no_refund_in_hrm_ctx m snfBuf snfCap pa sa hpl hrt hm))
        have hs1 := simdV10To15Eq_step hsimd ‹CalleeSavedPreserved _ _›
        exit_dec_sub pl ctx 0x1eec#64; sym_bind_regs r1
        refine reaches_forget_vecHdr24 bufPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (bufPtr + 24#64) 24 htail24 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit bufPtr 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by sep_cancel)
          (hk r1 rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs1))

section
attribute [local irreducible] RustVecU8Own RustVecVecU8Own SessionStructureOwn OptSessionStructureOwn SignalProtocolErrorAnyOwn

set_option maxHeartbeats 400000 in
theorem dec_vec_spe_drop_at_1ec4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {rb0 rb : MachineRegs} {spF : BitVec 64} {rem pa sa : Nat} {hasErr : Bool}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hrem : m.freeStackNeed ≤ rem)
    (hsp : rb.sp = spF) (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ rOut : MachineRegs, rOut.sp = spF → rOut.x25 = rb.x25 → rOut.x27 = rb.x27 → rOut.x28 = rb.x28 →
      SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x1f88#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x5f8#64) 24 ∗ m.Heap pa sa ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x1ec4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ DecSpeVecOwn m.Block spF hasErr ∗ m.Heap pa sa ∗ Frame) post := by
  have _ := hsp_al; have _ := hrem
  have hr : rb = { rb with sp := spF } := by cases rb; dsimp only at hsp ⊢; rw [hsp]
  cases hasErr with
  | false =>
    dsimp only [DecSpeVecOwn]
    refine reaches_with_decSub decWin1e08Atom 0x1e08 0x0bc hpl hctx decWin1e08Atom_ok rfl fun hsub _ => ?_
    have _ := hsub; rw [hr]; sym_steps 2; sym_branch _hlen0; sym_steps 1; sym_branch _hcap0
    exit_dec_sub pl ctx 0x1f88#64; sym_bind_regs rOut
    refine reaches_forget_vecHdr24 (spF + 0x5f8#64) _ _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by sep_cancel) (hk rOut rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))
  | true =>
    dsimp only [DecSpeVecOwn]; sym_open_inv as ⟨cap, bufPtr, h1, h63, h48_63, hbufNe, _, _⟩
    unfold SignalProtocolErrorAnyOwn; sym_open_inv as ⟨rv⟩
    refine reaches_with_decSub decWin1e08Atom 0x1e08 0x0bc hpl hctx decWin1e08Atom_ok rfl fun hsub _ => ?_
    have _ := hsub; rw [hr]; sym_steps 2; sym_branch _hlen0; sym_steps 5; exit_dec_sub pl ctx 0x1ef8#64; sym_bind_regs rElem
    have hx24_el : rElem.x24 = pl.atomAddr decryptSignalJtAtom.id + 15#64 := by
      dsimp only [rElem, LinkPlacement.resolveTarget, LinkPlacement.targetBase, decryptSignalJtAtom]
      rw [shiftAtomPl_atomAddr_ne _ _ _ _ _ (by decide)]
      have hid : libsignal_cli_ratchet_rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtomId =
          LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom.id := rfl
      rw [hid]; bv_omega
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (dec_spe_elem_drop_at_1ef8 m hpl hctx hrt hm hsp_al hrem rfl rfl rfl rfl rfl hx24_el (simdV10To15Eq_upd hsimd)
        fun r1 s_sp s_20 s_21 s_22 s_25 s_27 s_28 hs1 => ?_)
    refine reaches_merge_uninit bufPtr 48 (48 * cap - 48) (by omega) (by sep_frame; exact Entails.rfl) ?_
    rw [show 48 + (48 * cap - 48) = 48 * cap by omega]
    refine reaches_with_decSub decWin1e08Atom 0x1e08 0x0e4 hpl hctx decWin1e08Atom_ok rfl fun hsub2 hven2 => ?_
    have _ := hsub2; have _ := hven2 decWin1e08Atom.id 0x17c; have _ := hbufNe
    have hr1 : r1 = { r1 with
        sp := spF, x20 := bufPtr, x21 := 1#64, x22 := bufPtr + 16#64,
        x25 := rb.x25, x27 := rb.x27, x28 := rb.x28 } := by
      cases r1; dsimp only at s_sp s_20 s_21 s_22 s_25 s_27 s_28 ⊢; rw [s_sp, s_20, s_21, s_22, s_25, s_27, s_28]
    rw [hr1]; sym_steps 2; sym_branch _heq0; sym_steps 1; sym_branch hcap0
    · exfalso; have hc0 := (ofNat64_eq_zero_iff (n := cap) (by omega)).mp hcap0; omega
    · have hmul48 : ((BitVec.ofNat 64 cap + (BitVec.ofNat 64 cap <<< 1)) <<< 4) = BitVec.ofNat 64 (48 * cap) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, ofNat64_toNat (n := cap) (by omega), ofNat64_toNat (n := 48 * cap) (by omega)]; omega
      sym_steps 4; rw [hmul48]
      sym_call (liftDecSymOk decWin1e08Atom 0x1e08 (dealloc_no_refund_in_hrm_ctx m bufPtr (48 * cap) pa sa hpl hrt hm))
      have hs2 := simdV10To15Eq_step hs1 ‹CalleeSavedPreserved _ _›
      exit_dec_sub pl ctx 0x1f88#64; sym_bind_regs rOut
      refine reaches_forget_vecHdr24 (spF + 0x5f8#64) _ _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by sep_cancel)
        (hk rOut rfl rfl rfl rfl (simdV10To15Eq_upd hs2))

/-! ## 4. Shared Error Return Tail (`+0x1ec4 -> +0x22e0`) -/

theorem evalBfiW32_ubfm_lsr8 (w : BitVec 32) {x21 x20 : BitVec 64}
    (hx21 : x21 = w.zeroExtend 64) (hr20 : x20.truncate 32 = (w >>> 8)) :
    evalBfiW32 x21 x20 = w := by
  have hx : evalBfiW32 x21 x20 = evalBfiW32 (w.zeroExtend 64) ((w >>> 8).zeroExtend 64) := by
    unfold evalBfiW32; rw [hx21, hr20]
    have htr : (((w >>> 8).zeroExtend 64).truncate 32) = (w >>> 8) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_setWidth, hi, show i < 64 by omega, decide_true, Bool.true_and]
    rw [htr]
  rw [hx, evalBitfield_bfi8_lsr8]

set_option maxHeartbeats 400000 in
theorem dec_err_tail_from_1ec4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {hasErr : Bool}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr w0 : BitVec 64}
    {curr : Option ProtoSessionData} {bs40 : List (BitVec 8)} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat) (hrem : 96 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hl40 : bs40.length = 40)
    (hne2 : w0 ≠ resultOkNeg2Word) (hne3 : w0 ≠ (-3#64 : BitVec 64))
    (hsp : rb.sp = rb0.sp - 3856#64) (hx25 : rb.x25 = w0) (hx27 : rb.x27 = sretPtr)
    (hx28 : rb.x28 = (rb0.sp - 3856#64) + 0xc0#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x1ec4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗ OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr ∗
        ptsToUninit (spF + 0x2b0#64) 0x50 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0x1b0 ∗ ptsToU64 (spF + 0x4d0#64) .full w0 ∗
        ptsTo (spF + 0x4d8#64) .full bs40 ∗ ptsToUninit (spF + 0x500#64) 0xf8 ∗
        DecSpeVecOwn m.Block spF hasErr ∗ ptsToUninit (spF + 0x610#64) 0x890 ∗
        DecSavedRegs (spF + 0xea0#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (DecExitPost rb0 rem Out) := by
  intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (dec_vec_spe_drop_at_1ec4 m hpl hctx hrt hm hspF_al (by omega) hsp hsimd fun r1 s_sp s_25 s_27 s_28 hs1 => ?_)
  rw [hx25] at s_25; rw [hx27] at s_27; rw [hx28] at s_28
  have h320_sp : ptsToUninit (spF + 0x320#64) 0x1b0 =
      (ptsToUninit (spF + 0x320#64) 0x190 ∗ ptsToUninit (spF + 0x4b0#64) 16 ∗
        ptsToUninit (spF + 0x4c0#64) 4 ∗ ptsToUninit (spF + 0x4c4#64) 12) := by
    rw [ptsToUninit_add (m := 0x190) (n := 0x20) (by decide),
        ptsToUninit_add (addr := (spF + 0x320#64) + 0x190#64) (m := 16) (n := 16) (by decide),
        ptsToUninit_add (addr := ((spF + 0x320#64) + 0x190#64) + 16#64) (m := 4) (n := 12) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h500_sp : ptsToUninit (spF + 0x500#64) 0xf8 =
      (ptsToUninit (spF + 0x500#64) 0xa0 ∗ ptsToUninit (spF + 0x5a0#64) 16 ∗
        ptsToUninit (spF + 0x5b0#64) 4 ∗ ptsToUninit (spF + 0x5b4#64) 16 ∗ ptsToUninit (spF + 0x5c4#64) 0x34) := by
    rw [ptsToUninit_add (m := 0xa0) (n := 0x58) (by decide),
        ptsToUninit_add (addr := (spF + 0x500#64) + 0xa0#64) (m := 16) (n := 0x48) (by decide),
        ptsToUninit_add (addr := ((spF + 0x500#64) + 0xa0#64) + 16#64) (m := 4) (n := 0x44) (by decide),
        ptsToUninit_add (addr := (((spF + 0x500#64) + 0xa0#64) + 16#64) + 4#64) (m := 16) (n := 0x34) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hbs40_sp : ptsTo (spF + 0x4d8#64) .full bs40 =
      (ptsToU32 (spF + 0x4d8#64) .full (word32OfBytesLE bs40 0) ∗
        ptsToU128 (spF + 0x4dc#64) .full (word128OfBytesLE (bs40.drop 4) 0) ∗
        ptsToU32 (spF + 0x4ec#64) .full (word32OfBytesLE (bs40.drop 20) 0) ∗
        ptsToU128 (spF + 0x4f0#64) .full (word128OfBytesLE (bs40.drop 24) 0)) := by
    rw [split_ptsTo_word32 (spF + 0x4d8#64) (n := 36) hl40,
        split_ptsTo_word128 ((spF + 0x4d8#64) + 4#64) (n := 20) (by simp [hl40]),
        split_ptsTo_word32 (((spF + 0x4d8#64) + 4#64) + 16#64) (n := 16) (by simp [hl40]),
        split_ptsTo_word128 ((((spF + 0x4d8#64) + 4#64) + 16#64) + 4#64) (n := 0) (by simp [hl40]),
        show List.drop 16 (List.drop 4 (List.drop 16 (List.drop 4 bs40))) = [] by simp [hl40], Carbon.ptsTo_nil, sepConj_emp]
    simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  rw [h320_sp, h500_sp, hbs40_sp]
  refine reaches_with_decSub decWin1e08Atom 0x1e08 0x180 hpl hctx decWin1e08Atom_ok rfl fun hsub _ => ?_
  have _ := hsub
  have hr1 : r1 = { r1 with sp := spF, x25 := w0, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
    cases r1; dsimp only at s_sp s_25 s_27 s_28 ⊢; rw [s_sp, s_25, s_27, s_28]
  rw [hr1]; sym_steps 7; sym_branch hne_neg2
  · exit_dec_sub pl ctx 0x20ec#64
    refine reaches_with_decSub decWin20ecAtom 0x20ec 0x000 hpl hctx decWin20ecAtom_ok rfl fun hsub2 _ => ?_
    have _ := hsub2; sym_steps 8; exit_dec_sub pl ctx 0x22e0#64; sym_bind_regs r2
    have hw36 : (ptsToU128 (spF + 0x5a0#64) .full (word128OfBytesLE (bs40.drop 4) 0) ∗
        ptsToU32 (spF + 0x5b0#64) .full (word32OfBytesLE ((bs40.drop 4).drop 16) 0) ∗
        ptsToU128 (spF + 0x5b4#64) .full (word128OfBytesLE ((bs40.drop 4).drop 20) 0)) =
        Words36At (spF + 0x5a0#64) (bs40.drop 4) := by
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using words36_of_16_4_16 (spF + 0x5a0#64) (bs := bs40.drop 4) (by simp [hl40])
    simp only [List.drop_drop, Nat.reduceAdd] at hw36
    refine reaches_apply_sub (Entails.of_eq hw36)
      (by dsimp only [ptsToU32, ptsToU128]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x4b0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x4c0#64) 4 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x4d0#64) w0 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x4d8#64) 4 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x4dc#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x4ec#64) 4 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x4f0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x190 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x1a0 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x1a4 12 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x1b0 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x1b8 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x1bc 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x1cc 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x1d0 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x1e0 0xa0 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x5c4#64) 0x34 24 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x5c4#64) 0x4c 0x890 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    have hbfi : evalBfiW32 r2.x21 r2.x20 = word32OfBytesLE bs40 0 := by
      refine evalBfiW32_ubfm_lsr8 (word32OfBytesLE bs40 0) rfl ?_
      dsimp only [r2]; rw [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ite_eq_left rfl]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h24 : 8 + i < 32
      · simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi,
          show i < 64 by omega, show 8 + i < 64 by omega, decide_true, Bool.true_and]
      · simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi,
          show i < 64 by omega, show 8 + i < 64 by omega,
          BitVec.getLsbD_of_ge (word32OfBytesLE bs40 0) (8 + i) (by omega),
          decide_true, Bool.true_and]
    exact Reaches.mono_pre (by dsimp only [spF]; simp only [Nat.reduceAdd]; sep_perm)
      (dec_drop_record_err_at_22e0 (rb := r2) (pa := pa) (sa := sa)
        (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (curr := curr)
        hpl hctx hrt hm hsp0 hf_le hrem hsret_al hsret_48 hl40 rfl rfl rfl hne3 hbfi (simdV10To15Eq_upd hs1) hwand)
  · exfalso; apply hne2; have heq : w0 + 2#64 = 0#64 := bne_eq_false_iff_eq.mp hne_neg2
    dsimp only [resultOkNeg2Word]; bv_omega

end

end LibsignalBinary.Proofs.Cli.RatchetDecrypt3a
