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
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt1 -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetDrop3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom

/-!
# `libsignal_cli_ratchet::decrypt_signal` `.rodata` Helpers & Shared Epilogues (`Cli.RatchetDecrypt2a`)

Proves `.rodata` / vtable projections, `bfi` / `Words36At` return-buffer splitters, and shared exit
and error-cleanup epilogues (`+0x2288..+0x254c`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetDecrypt2a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac CalleeSavedPreserved MachineRegs SepProp SepPersistent StackBelow
  stackBelow_free_uninit Entails Reaches emp emp_sepConj sepConj_emp sepConj_assoc
  sepConj_mono_left sepConj_mono_right pure_sepConj_elim_left
  pure_sepConj_intro_left sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_right
  sepImp_intro sepImp_mp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsToUninit_add ptsTo_append)
open Carbon.ObjLink (CodeAtom LinkPlacement RODataAtomLoaded roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word speTagBaseWord
  RustVecU8Own RustVecVecU8Own RustVecU8SliceOwn ProtoSessionData SessionStructureOwn OptSessionStructureOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx
  CliRatchetDataCtx CliRatchetDataCtxPart2 CliRatchetDataCtxPart3 roDataAtomLoaded_shf_bytes)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressRef PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (sessionStoreVtAtom loadSessionSym
  StoresTraitVtablesLoaded stores_trait_vtables_of_hrm_ctx)
open LibsignalBinary.Proofs.Cli.RatchetDefs (decryptSignalAtom ctx_ratchet_data)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp ptsToU64_pair_eq ofNat64_toNat ofNat64_eq_zero_iff reloc_pair reloc_vecU8)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (dealloc_no_refund_in_hrm_ctx reaches_forget_vecHdr24 reaches_forget_vec_data reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetDrop3 (drop_glue_session_structure_atom_ok)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word128 reaches_materialize_uninit RelocHead
  relocAt_of_relocHead reloc_ptsTo_len relocHead_vecU8 relocHead_speAny)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (spe_withString_own stringCloneVecSpec_frameX16
  stringCloneVecSpec_frameX30 string_clone_vec_ok reaches_forget_ptsTo_len reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq reaches_apply_sub ss_cap_ne_neg1 sessionStructure_peek_cap)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (checkSubCodeAtom)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (DecSavedRegs SimdV10To15Eq simdV10To15Eq_upd simdV10To15Eq_step
  DecArgSlots DecWakerCtx sepImp_mp_swap split_ptsTo_word32 readSlice16_leBytes64_pair
  word64_leBytes64_pair_0 word64_leBytes64_pair_8 liftDecSymOk liftDecAtomOk reaches_with_decSub)
open LibsignalBinary.Generated.Cli (lanon_0e93aae8a0e82aa84a1b3de7af9ca450_40Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_125Atom
  libsignal_cli_handshake_cst16_off40Atom libsignal_cli_ratchet_cst16_offb0Atom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId)

attribute [local simp] readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 stringCloneVecSpec_frameX16 stringCloneVecSpec_frameX30

/-! ## 1. `.rodata` Projections, `Words36At`, `bfi` Lemmas, & `decWin2288Atom` -/

theorem vt_slot_load_session {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x18#64) .discarded (pl.symAddr loadSessionSym) :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx hctx)
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem ctx_ro_lanon_40 {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_40Atom pl :=
  Entails.trans (ctx_ratchet_data hctx) (by unfold CliRatchetDataCtx CliRatchetDataCtxPart2; sep_cancel)

theorem ctx_ro_lanon_43 {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.id) .discarded
      lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.bytes :=
  Entails.trans (Entails.trans (ctx_ratchet_data hctx) (by unfold CliRatchetDataCtx CliRatchetDataCtxPart2; sep_cancel))
    (roDataAtomLoaded_noRelocs rfl (by decide))

theorem ctx_ro_lanon_125 {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_125Atom pl :=
  Entails.trans (ctx_ratchet_data hctx) (by unfold CliRatchetDataCtx CliRatchetDataCtxPart2; sep_cancel)

theorem ctx_ro_cst16_offb0 {pl : LinkPlacement} {ctx : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_offb0Atom.id) .discarded
      libsignal_cli_ratchet_cst16_offb0Atom.bytes :=
  Entails.trans (Entails.trans (ctx_ratchet_data hctx) (by unfold CliRatchetDataCtx CliRatchetDataCtxPart3; sep_cancel))
    (roDataAtomLoaded_shf_bytes (prim := libsignal_cli_handshake_cst16_off40Atom)
      (sec := libsignal_cli_ratchet_cst16_offb0Atom) hpl.shf_libsignal_cli_ratchet_cst16_offb0)

@[expose] def Words36At (p : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsToU128 p .full (word128OfBytesLE bs 0) ∗
  ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗
  ptsToU32 (p + 32#64) .full (word32OfBytesLE (bs.drop 32) 0)

theorem ptsTo_eq_words36 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 36) :
    ptsTo p .full bs = Words36At p bs := by
  dsimp only [Words36At]
  rw [split_ptsTo_word128 p (n := 20) hl, split_ptsTo_word128 (p + 16#64) (n := 4) (by simp [hl]),
      split_ptsTo_word32 ((p + 16#64) + 16#64) (n := 0) (by simp [hl]),
      show List.drop 4 (List.drop 16 (List.drop 16 bs)) = [] by simp [hl], Carbon.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem words36_of_16_4_16 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 36) :
    (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
      ptsToU32 (p + 16#64) .full (word32OfBytesLE (bs.drop 16) 0) ∗
      ptsToU128 (p + 20#64) .full (word128OfBytesLE (bs.drop 20) 0)) = Words36At p bs := by
  rw [← ptsTo_eq_words36 p hl, split_ptsTo_word128 p (n := 20) hl,
      split_ptsTo_word32 (p + 16#64) (n := 16) (by simp [hl]),
      split_ptsTo_word128 ((p + 16#64) + 4#64) (n := 0) (by simp [hl]),
      show List.drop 16 (List.drop 4 (List.drop 16 bs)) = [] by simp [hl], Carbon.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem ptsTo_40_eq_u32_words36 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 40) :
    ptsTo p .full bs = (ptsToU32 p .full (word32OfBytesLE bs 0) ∗ Words36At (p + 4#64) (bs.drop 4)) := by
  rw [split_ptsTo_word32 p (n := 36) hl, ptsTo_eq_words36 (p + 4#64) (by simp [hl])]

theorem relocHead_pollReadyVecResult (block : BitVec 64 → Nat → SepProp) (optPt : Option (List (BitVec 8))) :
    RelocHead (fun p => PollReadyVecResultOwn block p optPt) 40 (fun w => w ≠ (-3#64 : BitVec 64)) := by
  intro src dst hdst; cases optPt with
  | none =>
    refine Entails.trans (relocHead_speAny block src dst hdst) (sepExists_mono fun _ => sepExists_mono fun _ => ?_)
    exact pure_sepConj_elim_left fun ⟨hw, hl⟩ => pure_sepConj_intro_left ⟨hw.2, hl⟩ Entails.rfl
  | some pt =>
    unfold PollReadyVecResultOwn; refine sepExists_elim fun tail16 => pure_sepConj_elim_left fun ⟨_, ht16⟩ => ?_
    have hdst40 : (dst + 8#64).toNat + (24 + 16) ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    have hrel40 := reloc_pair (reloc_vecU8 block .full pt) (reloc_ptsTo_len .full tail16 16 ht16) (src + 8#64) (dst + 8#64) hdst40
    dsimp only at hrel40 ⊢
    rw [show BitVec.ofNat 64 24 = 24#64 from rfl, show (src + 8#64) + 24#64 = src + 32#64 by bv_omega,
        show (dst + 8#64) + 24#64 = dst + 32#64 by bv_omega] at hrel40
    refine Entails.trans (sepConj_mono_right _ hrel40) ?_
    rw [sepExists_sepConj_right]; refine Entails.trans ?_ (sepExists_intro _ resultOkNeg2Word)
    refine sepExists_mono fun bs40 => ?_
    let W := ptsTo (dst + 8#64) .full bs40 -∗ (RustVecU8Own block (dst + 8#64) .full pt ∗ ptsTo (dst + 32#64) .full tail16)
    have hp : (ptsToU64 src .full resultOkNeg2Word ∗ (⌜bs40.length = 24 + 16⌝ ∗ ptsTo (src + 8#64) .full bs40 ∗ W)) =
        (⌜bs40.length = 40⌝ ∗ ptsToU64 src .full resultOkNeg2Word ∗ ptsTo (src + 8#64) .full bs40 ∗ W) := by simp only [Nat.reduceAdd]; sep_perm
    rw [hp]; refine pure_sepConj_elim_left fun hl40 => pure_sepConj_intro_left ⟨by decide, hl40⟩ ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
    have hp2 : (W ∗ (ptsToU64 dst .full resultOkNeg2Word ∗ ptsTo (dst + 8#64) .full bs40)) =
        (ptsToU64 dst .full resultOkNeg2Word ∗ (W ∗ ptsTo (dst + 8#64) .full bs40)) := by sep_perm
    rw [hp2]; refine Entails.trans (sepConj_mono_right _ (sepImp_mp _ _)) ?_
    refine Entails.trans ?_ (sepExists_intro _ tail16); rw [pure_eq_emp ⟨hdst, ht16⟩, emp_sepConj]; sep_perm

@[expose] def evalBfiW32 (x21 x20 : BitVec 64) : BitVec 32 := (x21.truncate 32 &&& 255#32) ||| (x20.truncate 32 <<< 8)

theorem bfi_step_eq (x21 x20 : BitVec 64) :
    BitVec.truncate 32
      (if (BitfieldOp.BFM == BitfieldOp.UBFM && decide True) = true then
         BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x20) <<< 8))
       else BitVec.zeroExtend 64 (BitVec.truncate 32
         (BitVec.zeroExtend 64 (BitVec.truncate 32 x21) &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 24 - 1) <<< 8) |||
           (BitVec.zeroExtend 64 (BitVec.truncate 32 x20) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 24 - 1)) <<< 8))) =
      evalBfiW32 x21 x20 := by
  rw [show (BitfieldOp.BFM == BitfieldOp.UBFM && decide True) = false by decide,
      show BitVec.ofNat 64 (Nat.shiftLeft 1 24 - 1) = (BitVec.allOnes 24).zeroExtend 64 by decide]
  simp only [Bool.false_eq_true, ↓reduceIte]; unfold evalBfiW32
  rw [show (255#32 : BitVec 32) = (BitVec.allOnes 8).zeroExtend 32 by decide]
  apply BitVec.eq_of_getLsbD_eq; intro i hi; by_cases h8 : i < 8
  · simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, h8, show i < 64 by omega, decide_true]; simp
  · simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, h8, show i < 64 by omega,
      show i - 8 < 24 by omega, show i - 8 < 32 by omega, show i - 8 < 64 by omega, decide_true, decide_false]; simp

theorem evalBitfield_bfi8_lsr8 (w : BitVec 32) :
    evalBfiW32 (w.zeroExtend 64) ((w >>> 8).zeroExtend 64) = w := by
  unfold evalBfiW32; rw [show (255#32 : BitVec 32) = (BitVec.allOnes 8).zeroExtend 32 by decide]
  apply BitVec.eq_of_getLsbD_eq; intro i hi; by_cases h8 : i < 8
  · simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, h8, show i < 64 by omega, decide_true]; simp
  · simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, h8, show i < 64 by omega,
      show i - 8 < 32 by omega, show i - 8 < 64 by omega, show 8 + (i - 8) = i by omega, decide_true, decide_false]; simp

theorem evalBitfield_bfi8_bytes (b0 : BitVec 8) (h16 : BitVec 16) (b3 : BitVec 8) :
    evalBfiW32 (b0.zeroExtend 64) ((h16.zeroExtend 64) ||| ((b3.zeroExtend 64) <<< 16)) =
    word32OfBytesLE [b0, h16.truncate 8, (h16 >>> 8).truncate 8, b3] 0 := by
  have hle : leBytes32 (evalBfiW32 (b0.zeroExtend 64) ((h16.zeroExtend 64) ||| ((b3.zeroExtend 64) <<< 16))) =
      [b0, h16.truncate 8, (h16 >>> 8).truncate 8, b3] := by
    unfold leBytes32 evalBfiW32; rw [show (255#32 : BitVec 32) = (BitVec.allOnes 8).zeroExtend 32 by decide]
    simp only [List.cons.injEq, and_true]; refine ⟨?_, ?_, ?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, Nat.zero_add, hi, show i < 32 by omega, show i < 64 by omega, decide_true]; simp
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, show 8 + i < 32 by omega, show ¬ (8 + i < 8) by omega,
        show i < 16 by omega, show i < 32 by omega, show i < 64 by omega, show 8 + i - 8 = i by omega, decide_true, decide_false]; simp
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, show 16 + i < 32 by omega,
        show ¬ (16 + i < 8) by omega, show 16 + i - 8 = 8 + i by omega, show 8 + i < 16 by omega, show 8 + i < 32 by omega,
        show 8 + i < 64 by omega, decide_true, decide_false]; simp
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, show 24 + i < 32 by omega, show ¬ (24 + i < 8) by omega,
        show 24 + i - 8 = 16 + i by omega, show 16 + i < 32 by omega, show 16 + i < 64 by omega, show ¬ (16 + i < 16) by omega,
        show 16 + i - 16 = i by omega, show i < 64 by omega, BitVec.getLsbD_of_ge h16 (16 + i) (by omega), decide_true, decide_false]; simp
  simpa only [Carbon.Pure.word32OfBytesLE_leBytes32] using congrArg (fun l => word32OfBytesLE l 0) hle

@[expose] def decWin2288Atom : CodeAtom :=
  { id := { unit := "__ratchet_dec_sub", idx := 0x2288 }, align := 4,
    bytes := [
      0xf94087f3#32, 0x911843e8#32, 0xaa1303e0#32, 0x94000000#32, 0x39406268#32, 0xb94613f5#32, 0x3918a3e8#32, 0x911843e8#32, 0x53087eb4#32, 0x3cc04100#32, 0x3dc18be1#32, 0x911343e8#32,
      0x3d816be0#32, 0x3c8dc101#32, 0xd28000c8#32, 0xf2f00008#32, 0x91001919#32, 0xf9415be1#32, 0xb4000081#32, 0xf9415fe0#32, 0x52800022#32, 0x94000000#32, 0xf940afe8#32, 0xb100051f#32,
      0x54000060#32, 0x91026380#32, 0x94000000#32, 0xa954dbf3#32, 0xb4000196#32, 0x91002277#32, 0x14000004#32, 0xf10006d6#32, 0x910062f7#32, 0x540000e0#32, 0xf85f82e1#32, 0xb4ffff81#32,
      0xf94002e0#32, 0x52800022#32, 0x94000000#32, 0x17fffff8#32, 0xf940a3e8#32, 0xb40000c8#32, 0x8b080508#32, 0xaa1303e0#32, 0x52800102#32, 0xd37df101#32, 0x94000000#32, 0x3dc16be0#32,
      0x3dc16fe1#32, 0xb1000f3f#32, 0xb945c3e8#32, 0xad1907e0#32, 0xb90343e8#32, 0x54000d81#32, 0x92800048#32, 0xf9000368#32, 0x14000071#32, 0xf9417ff4#32, 0x911843e8#32, 0xb9463fe9#32,
      0x3cc0c100#32, 0x3cc1c101#32, 0xb9461bf5#32, 0xf9400288#32, 0xf9417bf3#32, 0xb90563e9#32, 0x3d8153e0#32, 0x3d8157e1#32, 0xb4000068#32, 0xaa1303e0#32, 0xd63f0100#32, 0xf9400681#32,
      0xb4000081#32, 0xf9400a82#32, 0xaa1303e0#32, 0x94000000#32, 0xb1000b3f#32, 0x54000221#32, 0xa951a3e0#32, 0x91020382#32, 0xf94087e1#32, 0xf9401108#32, 0xd63f0100#32, 0xf9017be0#32,
      0x911843e8#32, 0xf9017fe1#32, 0xf9400c29#32, 0x910c03e1#32, 0xd63f0120#32, 0xf9430bf9#32, 0xb1000f3f#32, 0x54000101#32, 0x528000c8#32, 0x17ffff17#32, 0x3dc153e0#32, 0x3dc157e1#32,
      0xb94563e8#32, 0x53087eb4#32, 0x17ffff72#32, 0xf9417ff4#32, 0x911843e8#32, 0xb9463fe9#32, 0x3cc0c100#32, 0x3cc1c101#32, 0xb9461bf5#32, 0xf9400288#32, 0xf9417bf3#32, 0xb90593e9#32,
      0x3d815fe0#32, 0x3d8163e1#32, 0xb4000068#32, 0xaa1303e0#32, 0xd63f0100#32, 0xf9400681#32, 0xb4000081#32, 0xf9400a82#32, 0xaa1303e0#32, 0x94000000#32, 0xb1000b3f#32, 0x54000301#32,
      0xf940afe8#32, 0x3dc002c0#32, 0xb94012c9#32, 0xb942b3f5#32, 0xb100051f#32, 0x3d816be0#32, 0xb905b3e9#32, 0x54000060#32, 0x91026380#32, 0x94000000#32, 0xa954d3f3#32, 0xb4000214#32,
      0x91002276#32, 0x14000004#32, 0xf1000694#32, 0x910062d6#32, 0x54000160#32, 0xf85f82c1#32, 0xb4ffff81#32, 0xf94002c0#32, 0x52800022#32, 0x94000000#32, 0x17fffff8#32, 0x3dc15fe0#32,
      0x3dc163e1#32, 0xb94593e8#32, 0x17ffffcf#32, 0xf940a3e8#32, 0xb40000c8#32, 0x8b080508#32, 0xaa1303e0#32, 0x52800102#32, 0xd37df101#32, 0x94000000#32, 0x3dc16be0#32, 0x3dc16fe1#32,
      0x53087eb4#32, 0xb945c3e8#32, 0x92800039#32, 0xad1907e0#32, 0xb90343e8#32, 0xad5907e0#32, 0x33185e95#32, 0xb94343e8#32, 0xf9000379#32, 0xb9000b75#32, 0x3c80c360#32, 0x3c81c361#32,
      0xb9002f68#32, 0x913a83ff#32, 0xa9464ff4#32, 0xa94557f6#32, 0xa9445ff8#32, 0xa94367fa#32, 0xa9426ffc#32, 0xa9417bfd#32, 0x6cc723e9#32, 0xd65f03c0#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0xc, kind := .call26, target := .sym "_RNvXs4_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core5clone5Clone5clone" false, addend := 0 },
      { offset := 0x54, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x68, kind := .call26, target := .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, addend := 0 },
      { offset := 0x98, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0xb8, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x12c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x1d4, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x204, kind := .call26, target := .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, addend := 0 },
      { offset := 0x234, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x264, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }

set_option maxRecDepth 200000 in
theorem decWin2288Atom_ok : checkSubCodeAtom decryptSignalAtom decWin2288Atom 0x2288 = true := by decide

/-! ## 2. Shared Return Epilogues & Error Cleanups (`0x2288..0x254c`) -/

@[expose] def DecExitPost (rb0 : MachineRegs) (rem : Nat) (Out : SepProp) (pc' : BitVec 64) : SepProp :=
  ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3856) ∗ Out

theorem reaches_forget_decArgWaker {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pl : LinkPlacement} {P R : SepProp} (spF smPtr remotePtr localPtr sessPtr idPtr : BitVec 64)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
      ptsToUninit (spF + 0x140#64) 0x1c0 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit spF 0x320 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [DecArgSlots, DecWakerCtx]; simp only [sepConj_assoc]
  refine reaches_forget_ptsTo_len (spF + 0xc0#64) 16 rfl (by sep_frame; exact Entails.rfl) (reaches_forget_ptsTo_len (spF + 0xd0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_forget_ptsTo_len (spF + 0xe0#64) 16 rfl (by sep_frame; exact Entails.rfl) (reaches_forget_ptsTo_len (spF + 0xf0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_forget_ptsTo_len (spF + 0x100#64) 16 rfl (by sep_frame; exact Entails.rfl) (reaches_forget_ptsTo_len (spF + 0x110#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_forget_ptsTo_len (spF + 0x120#64) 16 rfl (by sep_frame; exact Entails.rfl) (reaches_forget_ptsTo_len (spF + 0x130#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_forget_u64 (spF + 0x300#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_u64 (spF + 0x308#64) _ (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_forget_u64 (spF + 0x310#64) 0#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0xc0 16 (by decide) (by sep_frame; exact Entails.rfl) (reaches_merge_uninit spF 0xd0 16 (by decide) (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_merge_uninit spF 0xe0 16 (by decide) (by sep_frame; exact Entails.rfl) (reaches_merge_uninit spF 0xf0 16 (by decide) (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_merge_uninit spF 0x100 16 (by decide) (by sep_frame; exact Entails.rfl) (reaches_merge_uninit spF 0x110 16 (by decide) (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_merge_uninit spF 0x120 16 (by decide) (by sep_frame; exact Entails.rfl) (reaches_merge_uninit spF 0x130 16 (by decide) (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_merge_uninit spF 0x140 0x1c0 (by decide) (by sep_frame; exact Entails.rfl) (reaches_merge_uninit spF 0x300 8 (by decide) (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_merge_uninit spF 0x308 8 (by decide) (by sep_frame; exact Entails.rfl) (reaches_merge_uninit spF 0x310 8 (by decide) (by sep_frame; exact Entails.rfl) ?_)
  exact reaches_merge_uninit spF 0x318 8 (by decide) (by sep_perm) hk

theorem dec_exit_at_252c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs} {rem : Nat} {Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat)
    (hsp : rb.sp = rb0.sp - 3856#64) (hsimd : SimdV10To15Eq rb0 rb) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x252c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 3856#64) rem ∗
        ptsToUninit (rb0.sp - 3856#64) 0xea0 ∗ DecSavedRegs ((rb0.sp - 3856#64) + 0xea0#64) rb0 ∗ Out)
      (DecExitPost rb0 rem Out) := by
  let spF := rb0.sp - 3856#64
  have hsave_eq : spF + 0xea0#64 = rb0.sp - 0x70#64 := by dsimp only [spF]; bv_omega
  have hsp_al : (rb0.sp - 0x70#64).toNat % 16 = 0 := by bv_omega
  have _ := hsp0; have _ := hsp_al
  refine reaches_with_decSub decWin2288Atom 0x2288 0x2a4 hpl hctx decWin2288Atom_ok rfl fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with sp := spF } := by cases rb; dsimp only at hsp ⊢; rw [hsp]
  rw [hr, hsave_eq]; dsimp only [DecSavedRegs, spF]; sym_steps 9; sym_bind_regs rbFin
  rw [show rb0.sp - 0x70#64 = (rb0.sp - 3856#64) + 0xea0#64 by bv_omega]
  refine reaches_forget_ptsTo_len ((rb0.sp - 3856#64) + 0xea0#64) 16 rfl (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (((rb0.sp - 3856#64) + 0xea0#64) + 0x10#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_forget_ptsTo_len (((rb0.sp - 3856#64) + 0xea0#64) + 0x20#64) 16 rfl (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (((rb0.sp - 3856#64) + 0xea0#64) + 0x30#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_forget_ptsTo_len (((rb0.sp - 3856#64) + 0xea0#64) + 0x40#64) 16 rfl (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (((rb0.sp - 3856#64) + 0xea0#64) + 0x50#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_forget_ptsTo_len (((rb0.sp - 3856#64) + 0xea0#64) + 0x60#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_merge_uninit (rb0.sp - 3856#64) 0xea0 16 (by decide) (by sep_frame; exact Entails.rfl)
    (reaches_merge_uninit (rb0.sp - 3856#64) 0xeb0 16 (by decide) (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_merge_uninit (rb0.sp - 3856#64) 0xec0 16 (by decide) (by sep_frame; exact Entails.rfl)
    (reaches_merge_uninit (rb0.sp - 3856#64) 0xed0 16 (by decide) (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_merge_uninit (rb0.sp - 3856#64) 0xee0 16 (by decide) (by sep_frame; exact Entails.rfl)
    (reaches_merge_uninit (rb0.sp - 3856#64) 0xef0 16 (by decide) (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_merge_uninit (rb0.sp - 3856#64) 0xf00 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  have hfree := stackBelow_free_uninit (sp := rb0.sp) (rem := rem) (frame := 3856) hf_le
  have hcs : CalleeSavedPreserved rb0 rbFin := by
    rcases hsimd with ⟨e10, e11, e12, e13, e14, e15⟩
    exact { x19_eq := by dsimp only [rbFin]; simp, x20_eq := by dsimp only [rbFin]; simp,
            x21_eq := by dsimp only [rbFin]; simp, x22_eq := by dsimp only [rbFin]; simp,
            x23_eq := by dsimp only [rbFin]; simp, x24_eq := by dsimp only [rbFin]; simp,
            x25_eq := by dsimp only [rbFin]; simp, x26_eq := by dsimp only [rbFin]; simp,
            x27_eq := by dsimp only [rbFin]; simp, x28_eq := by dsimp only [rbFin]; simp,
            x29_eq := by dsimp only [rbFin]; simp, sp_eq := by dsimp only [rbFin],
            d8_eq := by dsimp only [rbFin]; simp, d9_eq := by dsimp only [rbFin]; simp,
            d10_eq := e10, d11_eq := e11, d12_eq := e12, d13_eq := e13, d14_eq := e14, d15_eq := e15 }
  clear_value rbFin; simp only [readSlice16_leBytes64_pair, word64_leBytes64_pair_8]
  refine Reaches.mono_pre (Entails.trans (by sep_frame : _ ⊢ (StackBelow (rb0.sp - 3856#64) rem ∗ ptsToUninit (rb0.sp - 3856#64) 3856) ∗ (regsOwn rbFin ∗ Out))
    (sepConj_mono_left _ (Entails.of_eq hfree))) ?_
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ ?_) (Reaches.refl onExit rb0.x30 _)
  exact Entails.trans (by sep_perm : _ ⊢ regsOwn rbFin ∗ StackBelow rb0.sp (rem + 3856) ∗ Out)
    (Entails.trans (pure_sepConj_intro_left hcs Entails.rfl)
      (sepExists_intro (fun r => ⌜CalleeSavedPreserved rb0 r⌝ ∗ regsOwn r ∗ StackBelow rb0.sp (rem + 3856) ∗ Out) rbFin))

set_option maxHeartbeats 400000 in
theorem dec_exit_at_250c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs} {rem : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64}
    {bs40 : List (BitVec 8)} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hl40 : bs40.length = 40)
    (hsp : rb.sp = rb0.sp - 3856#64) (hx27 : rb.x27 = sretPtr)
    (hbfi : evalBfiW32 rb.x21 rb.x20 = word32OfBytesLE bs40 0)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full rb.x25 ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x250c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        ptsToUninit (spF + 0x140#64) 0x1c0 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        Words36At (spF + 0x320#64) (bs40.drop 4) ∗ ptsToUninit (spF + 0x344#64) 0xb5c ∗
        DecSavedRegs (spF + 0xea0#64) rb0 ∗ Frame)
      (DecExitPost rb0 rem Out) := by
  intro spF; have _ := hsret_al; have _ := hsret_48
  refine reaches_forget_decArgWaker spF smPtr remotePtr localPtr sessPtr idPtr (by sep_frame; exact Entails.rfl) ?_
  have hsret_sp : ptsToUninit sretPtr 48 = (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 4 ∗
      ptsToUninit (sretPtr + 12#64) 16 ∗ ptsToUninit (sretPtr + 28#64) 16 ∗ ptsToUninit (sretPtr + 44#64) 4) := by
    rw [ptsToUninit_add (m := 8) (n := 40) (by decide), ptsToUninit_add (addr := sretPtr + 8#64) (m := 4) (n := 36) (by decide),
        ptsToUninit_add (addr := (sretPtr + 8#64) + 4#64) (m := 16) (n := 20) (by decide),
        ptsToUninit_add (addr := ((sretPtr + 8#64) + 4#64) + 16#64) (m := 16) (n := 4) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsret_sp]
  refine reaches_with_decSub decWin2288Atom 0x2288 0x284 hpl hctx decWin2288Atom_ok rfl fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with sp := spF, x27 := sretPtr } := by cases rb; dsimp only at hsp hx27 ⊢; rw [hsp, hx27]
  rw [hr]; dsimp only [Words36At, spF]
  sep_rw [Entails.of_eq (ptsToU128_pair_eq ((rb0.sp - 3856#64) + 0x320#64) (word128OfBytesLE (bs40.drop 4) 0) (word128OfBytesLE ((bs40.drop 4).drop 16) 0))]
  sym_steps 8; exit_dec_sub pl ctx 0x252c#64; sym_bind_regs rb1
  have hsp1 : rb1.sp = rb0.sp - 3856#64 := rfl
  have hs1 : SimdV10To15Eq rb0 rb1 := simdV10To15Eq_upd hsimd
  clear_value rb1
  rw [← ptsToU128_pair_eq ((rb0.sp - 3856#64) + 0x320#64), bfi_step_eq rb.x21 rb.x20, hbfi]
  have h36_src := (ptsTo_eq_words36 ((rb0.sp - 3856#64) + 0x320#64) (bs := bs40.drop 4) (by simp [hl40])).symm
  dsimp only [Words36At] at h36_src
  refine reaches_apply_sub (Entails.of_eq h36_src) (by dsimp only [ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len ((rb0.sp - 3856#64) + 0x320#64) (bs := bs40.drop 4) 36 (by simp [hl40]) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.sp - 3856#64) 0x320 36 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.sp - 3856#64) 0x344 0xb5c (by decide) (by sep_frame; exact Entails.rfl) ?_
  have hsret_pack : (ptsToU64 sretPtr .full rb.x25 ∗ ptsToU32 (sretPtr + 8#64) .full (word32OfBytesLE bs40 0) ∗
      Words36At (sretPtr + 12#64) (bs40.drop 4)) ⊢ ptsToU64 sretPtr .full rb.x25 ∗ ptsTo (sretPtr + 8#64) .full bs40 := by
    have h40 := (ptsTo_40_eq_u32_words36 (sretPtr + 8#64) hl40).symm
    rw [show (sretPtr + 8#64) + 4#64 = sretPtr + 12#64 by bv_omega] at h40
    rw [h40]; exact Entails.rfl
  dsimp only [Words36At] at hsret_pack
  refine reaches_apply_sub (Entails.trans (sepConj_mono_left Frame hsret_pack) hwand)
    (by dsimp only [ptsToU64, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_perm)
    (dec_exit_at_252c (rb := rb1) hpl hctx hsp0 hf_le hsp1 hs1)

theorem dec_exit_at_2344 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs} {rem : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64}
    {bs40 : List (BitVec 8)} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hl40 : bs40.length = 40)
    (hsp : rb.sp = rb0.sp - 3856#64) (hx27 : rb.x27 = sretPtr) (hne3 : rb.x25 ≠ (-3#64 : BitVec 64))
    (hbfi : evalBfiW32 rb.x21 rb.x20 = word32OfBytesLE bs40 0)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full rb.x25 ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x2344#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        ptsToUninit (spF + 0x140#64) 0x1c0 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0x280 ∗ Words36At (spF + 0x5a0#64) (bs40.drop 4) ∗
        ptsToUninit (spF + 0x5c4#64) 0x8dc ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗ Frame)
      (DecExitPost rb0 rem Out) := by
  intro spF
  have h320_sp : ptsToUninit (spF + 0x320#64) 0x280 = (ptsToUninit (spF + 0x320#64) 32 ∗
      ptsToUninit (spF + 0x340#64) 4 ∗ ptsToUninit (spF + 0x344#64) 0x25c) := by
    rw [ptsToUninit_add (m := 32) (n := 0x260) (by decide), ptsToUninit_add (addr := (spF + 0x320#64) + 32#64) (m := 4) (n := 0x25c) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h320_sp]
  refine reaches_with_decSub decWin2288Atom 0x2288 0x0bc hpl hctx decWin2288Atom_ok rfl fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with sp := spF, x27 := sretPtr } := by cases rb; dsimp only at hsp hx27 ⊢; rw [hsp, hx27]
  rw [hr]; dsimp only [Words36At, spF]; sym_steps 6; sym_branch hbr3
  · exit_dec_sub pl ctx 0x250c#64; sym_bind_regs rb1
    rw [← ptsToU128_pair_eq ((rb0.sp - 3856#64) + 0x320#64)]
    have h36_5a0 := (ptsTo_eq_words36 ((rb0.sp - 3856#64) + 0x5a0#64) (bs := bs40.drop 4) (by simp [hl40])).symm
    dsimp only [Words36At] at h36_5a0
    refine reaches_apply_sub (Entails.of_eq h36_5a0) (by dsimp only [ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len ((rb0.sp - 3856#64) + 0x5a0#64) (bs := bs40.drop 4) 36 (by simp [hl40]) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 3856#64) + 0x344#64) 0x25c 36 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 3856#64) + 0x344#64) 0x280 0x8dc (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]; sep_perm)
      (dec_exit_at_250c (rb := rb1) (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
        hpl hctx hsp0 hf_le hsret_al hsret_48 hl40 rfl rfl hbfi (simdV10To15Eq_upd hsimd) hwand)
  · exfalso; apply hne3; have heq : rb.x25 + 3#64 = 0#64 := by simpa using hbr3
    bv_omega

set_option maxHeartbeats 400000 in
theorem dec_drop_record_err_at_22e0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64}
    {curr : Option ProtoSessionData} {bs40 : List (BitVec 8)} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat) (hrem : 96 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hl40 : bs40.length = 40)
    (hsp : rb.sp = rb0.sp - 3856#64) (hx27 : rb.x27 = sretPtr) (hx28 : rb.x28 = (rb0.sp - 3856#64) + 0xc0#64)
    (hne3 : rb.x25 ≠ (-3#64 : BitVec 64))
    (hbfi : evalBfiW32 rb.x21 rb.x20 = word32OfBytesLE bs40 0)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full rb.x25 ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x22e0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
        OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr ∗
        ptsToUninit (spF + 0x2b0#64) 0x50 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0x280 ∗ Words36At (spF + 0x5a0#64) (bs40.drop 4) ∗
        ptsToUninit (spF + 0x5c4#64) 0x8dc ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (DecExitPost rb0 rem Out) := by
  intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al; have _ := hrem
  have hstep_prev : ∀ r1 : MachineRegs, r1.sp = spF → r1.x27 = sretPtr → r1.x25 = rb.x25 →
      r1.x21 = rb.x21 → r1.x20 = rb.x20 → SimdV10To15Eq rb0 r1 →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x22f4#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
          ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
          RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
          ptsToUninit (spF + 0x158#64) 344 ∗ ptsToUninit (spF + 0x2b0#64) 0x50 ∗
          DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
          ptsToUninit (spF + 0x320#64) 0x280 ∗ Words36At (spF + 0x5a0#64) (bs40.drop 4) ∗
          ptsToUninit (spF + 0x5c4#64) 0x8dc ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗ m.Heap pa sa ∗ Frame)
        (DecExitPost rb0 rem Out) := by
    intro r1 s_sp s_27 s_25 s_21 s_20 hs1
    dsimp only [RustVecVecU8Own, RustVecU8SliceOwn]; sym_open_inv as ⟨prevCap, prevBuf, _, _, hpv63, hpv24, hpvNe, _, _⟩
    simp only [List.length_nil, Nat.sub_zero, Nat.mul_zero, BitVec.add_zero]
    rw [show (spF + 0x140#64) + 16#64 = (spF + 0x140#64) + 8#64 + 8#64 by bv_omega]
    sep_rw [Entails.of_eq (ptsToU64_pair_eq ((spF + 0x140#64) + 8#64) prevBuf 0#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_with_decSub decWin2288Atom 0x2288 0x06c hpl hctx decWin2288Atom_ok rfl fun hsub hven => ?_
    have _ := hsub; have _ := hven decWin2288Atom.id 0xb8
    have hr1 : r1 = { r1 with sp := spF, x27 := sretPtr, x25 := rb.x25, x21 := rb.x21, x20 := rb.x20 } := by
      cases r1; dsimp only at s_sp s_27 s_25 s_21 s_20 ⊢; rw [s_sp, s_27, s_25, s_21, s_20]
    rw [hr1]; sym_steps 3; sym_branch hpv0
    · exit_dec_sub pl ctx 0x2344#64; sym_bind_regs r2
      have hc0 : prevCap = 0 := (ofNat64_eq_zero_iff (n := prevCap) (by omega)).mp hpv0
      subst hc0; simp only [↓reduceIte]
      rw [← ptsToU64_pair_eq (spF + 0x148#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_forget_vecHdr24 (spF + 0x140#64) _ _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x140#64) 24 344 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x140#64) 368 0x50 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by dsimp only [spF]; simp only [Nat.reduceAdd]; sep_perm)
        (dec_exit_at_2344 (rb := r2) (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (Frame := m.Heap pa sa ∗ Frame)
          hpl hctx hsp0 hf_le hsret_al hsret_48 hl40 rfl rfl hne3 hbfi (simdV10To15Eq_upd hs1) (by simpa only [sepConj_assoc] using hwand))
    · have hc_ne : prevCap ≠ 0 := fun h0 => by subst h0; simp at hpv0
      simp only [hc_ne, ↓reduceIte, emp_sepConj]; have _ := hpvNe
      have hmul24 : ((BitVec.ofNat 64 prevCap + (BitVec.ofNat 64 prevCap <<< 1)) <<< 3) = BitVec.ofNat 64 (24 * prevCap) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, ofNat64_toNat (n := prevCap) (by omega), ofNat64_toNat (n := 24 * prevCap) (by omega)]; omega
      sym_steps 4; rw [hmul24]
      sym_call (liftDecSymOk decWin2288Atom 0x2288 (dealloc_no_refund_in_hrm_ctx m prevBuf (24 * prevCap) pa sa hpl hrt hm))
      have hs2 := simdV10To15Eq_step hs1 ‹CalleeSavedPreserved _ _›; exit_dec_sub pl ctx 0x2344#64; sym_bind_regs r2
      rw [← ptsToU64_pair_eq (spF + 0x148#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_forget_vecHdr24 (spF + 0x140#64) _ _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x140#64) 24 344 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit (spF + 0x140#64) 368 0x50 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)
      exact Reaches.mono_pre (by dsimp only [spF]; simp only [Nat.reduceAdd]; sep_perm)
        (dec_exit_at_2344 (rb := r2) (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (Frame := m.Heap pa sa ∗ Frame)
          hpl hctx hsp0 hf_le hsret_al hsret_48 hl40 rfl rfl hne3 hbfi (simdV10To15Eq_upd hs2) (by simpa only [sepConj_assoc] using hwand))
  have hr0 : rb = { rb with sp := spF, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
    cases rb; dsimp only at hsp hx27 hx28 ⊢; rw [hsp, hx27, hx28]
  cases curr with
  | none =>
    dsimp only [OptSessionStructureOwn]; sym_open_inv as ⟨tail336, _, htail336⟩
    refine reaches_with_decSub decWin2288Atom 0x2288 0x058 hpl hctx decWin2288Atom_ok rfl fun hsub _ => ?_
    have _ := hsub; rw [hr0]; sym_steps 2; sym_branch hcmn
    exit_dec_sub pl ctx 0x22f4#64; sym_bind_regs r1
    refine reaches_forget_u64 (spF + 0x158#64) vecNoneNicheWord (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len ((spF + 0x158#64) + 8#64) (bs := tail336) 336 htail336 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x158#64) 8 336 (by decide) (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_perm) (hstep_prev r1 rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))
  | some sdCur =>
    dsimp only [OptSessionStructureOwn]
    sep_rw [sessionStructure_peek_cap (block := m.Block) (spF + 0x158#64) sdCur]; sym_open_inv as ⟨ssCap, ssRest, hss63⟩
    refine reaches_with_decSub decWin2288Atom 0x2288 0x058 hpl hctx decWin2288Atom_ok rfl fun hsub hven => ?_
    have _ := hsub; have _ := hven decWin2288Atom.id 0x68; rw [hr0]; sym_steps 2; sym_branch hcmn
    · exact False.elim (ss_cap_ne_neg1 hss63 (beq_iff_eq.mp hcmn))
    · sep_rw [sepImp_mp_swap (ptsToU64 (spF + 0x158#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest) (SessionStructureOwn m.Block (spF + 0x158#64) .full sdCur)]
      sym_steps 1; rw [show spF + BitVec.ofNat 64 (192 + 152) = spF + 0x158#64 by bv_omega]
      sym_call (liftDecAtomOk decWin2288Atom 0x2288 (drop_glue_session_structure_atom_ok m (spF + 0x158#64) sdCur pa sa hpl hctx hrt hm))
      have hs1 := simdV10To15Eq_step hsimd ‹CalleeSavedPreserved _ _›
      exit_dec_sub pl ctx 0x22f4#64; sym_bind_regs r1
      exact Reaches.mono_pre (by sep_perm) (hstep_prev r1 rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs1))

theorem dec_drop_pt_and_record_err_at_22cc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64}
    {pt : List (BitVec 8)} {curr : Option ProtoSessionData} {bs40 : List (BitVec 8)} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat) (hrem : 96 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hl40 : bs40.length = 40)
    (hsp : rb.sp = rb0.sp - 3856#64) (hx27 : rb.x27 = sretPtr) (hx28 : rb.x28 = (rb0.sp - 3856#64) + 0xc0#64)
    (hne3 : rb.x25 ≠ (-3#64 : BitVec 64))
    (hbfi : evalBfiW32 rb.x21 rb.x20 = word32OfBytesLE bs40 0)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full rb.x25 ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x22cc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
        OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr ∗
        RustVecU8Own m.Block (spF + 0x2b0#64) .full pt ∗
        ptsToUninit (spF + 0x2c8#64) 0x38 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0x280 ∗ Words36At (spF + 0x5a0#64) (bs40.drop 4) ∗
        ptsToUninit (spF + 0x5c4#64) 0x8dc ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (DecExitPost rb0 rem Out) := by
  intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al; have _ := hrem
  dsimp only [RustVecU8Own]; sym_open_inv as ⟨ptCap, ptBuf, _, hptLe, hpt63, hptNe, _⟩
  refine reaches_with_decSub decWin2288Atom 0x2288 0x044 hpl hctx decWin2288Atom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven decWin2288Atom.id 0x54
  have hr : rb = { rb with sp := spF, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
    cases rb; dsimp only at hsp hx27 hx28 ⊢; rw [hsp, hx27, hx28]
  rw [hr]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps 2; sym_branch hpt0
  · exit_dec_sub pl ctx 0x22e0#64; sym_bind_regs r1
    have hc0 : ptCap = 0 := (ofNat64_eq_zero_iff (n := ptCap) (by omega)).mp hpt0
    subst hc0; simp only [↓reduceIte]
    refine reaches_forget_vecHdr24 (spF + 0x2b0#64) _ _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x2b0#64) 24 0x38 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_perm)
      (dec_drop_record_err_at_22e0 (rb := r1) (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (curr := curr)
        hpl hctx hrt hm hsp0 hf_le hrem hsret_al hsret_48 hl40 rfl rfl rfl hne3 hbfi (simdV10To15Eq_upd hsimd) hwand)
  · have hc_ne : ptCap ≠ 0 := fun h0 => by subst h0; simp at hpt0
    simp only [hc_ne, ↓reduceIte]; have _ := hptNe
    refine reaches_forget_vec_data ptBuf ptCap pt hptLe (by omega) (by sep_frame; exact Entails.rfl) ?_
    sym_steps 2
    sym_call (liftDecSymOk decWin2288Atom 0x2288 (dealloc_no_refund_in_hrm_ctx m ptBuf ptCap pa sa hpl hrt hm))
    have hs1 := simdV10To15Eq_step hsimd ‹CalleeSavedPreserved _ _›
    exit_dec_sub pl ctx 0x22e0#64; sym_bind_regs r1
    refine reaches_forget_vecHdr24 (spF + 0x2b0#64) _ _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x2b0#64) 24 0x38 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_perm)
      (dec_drop_record_err_at_22e0 (rb := r1) (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (curr := curr)
        hpl hctx hrt hm hsp0 hf_le hrem hsret_al hsret_48 hl40 rfl rfl rfl hne3 hbfi (simdV10To15Eq_upd hs1) hwand)

set_option maxHeartbeats 400000 in
theorem dec_untrusted_err_at_2288 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64} {dqR : Dfrac}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {pt : List (BitVec 8)} {curr : Option ProtoSessionData} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_mod : RuntimeSatisfiesModule pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat)
    (hrem : 96 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hrName_le : rName.length ≤ 8180)
    (hpa : mallocPhysCost rName.length ≤ pa) (hsa : mallocSlotsCost rName.length ≤ sa)
    (hsp : rb.sp = rb0.sp - 3856#64) (hx27 : rb.x27 = sretPtr) (hx28 : rb.x28 = (rb0.sp - 3856#64) + 0xc0#64)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : ∀ pa' sa', pa - mallocPhysCost rName.length ≤ pa' → sa - mallocSlotsCost rName.length ≤ sa' →
      PollReadyVecResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x2288#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗ OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr ∗
        RustVecU8Own m.Block (spF + 0x2b0#64) .full pt ∗ ptsToUninit (spF + 0x2c8#64) 0x38 ∗
        DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗ ptsToUninit (spF + 0x320#64) 0xb80 ∗
        DecSavedRegs (spF + 0xea0#64) rb0 ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ m.Heap pa sa ∗ Frame)
      (DecExitPost rb0 rem Out) := by
  intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hs610_ne : spF + 0x610#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have hs610_al : (spF + 0x610#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have hs610_24 : (spF + 0x610#64).toNat + 24 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hsret8_24 : (sretPtr + 8#64).toNat + (8 + 16) ≤ 2 ^ 64 := by bv_omega
  have hrName_max : rName.length ≤ MAX_MALLOC_REQ := by dsimp only [MAX_MALLOC_REQ]; omega
  have _ := hspF_al; have _ := hrem
  have h320_sp : ptsToUninit (spF + 0x320#64) 0xb80 = (ptsToUninit (spF + 0x320#64) 0x280 ∗
      ptsToUninit (spF + 0x5a0#64) 16 ∗ ptsToUninit (spF + 0x5b0#64) 12 ∗ ptsToUninit (spF + 0x5bc#64) 8 ∗
      ptsToUninit (spF + 0x5c4#64) 0x4c ∗ ptsToUninit (spF + 0x610#64) 24 ∗ ptsToUninit (spF + 0x628#64) 1 ∗
      ptsToUninit (spF + 0x629#64) 7 ∗ ptsToUninit (spF + 0x630#64) 0x870) := by
    rw [ptsToUninit_add (m := 0x280) (n := 0x900) (by decide), ptsToUninit_add (addr := (spF + 0x320#64) + 0x280#64) (m := 16) (n := 0x8f0) (by decide),
        ptsToUninit_add (addr := ((spF + 0x320#64) + 0x280#64) + 16#64) (m := 12) (n := 0x8e4) (by decide),
        ptsToUninit_add (addr := (((spF + 0x320#64) + 0x280#64) + 16#64) + 12#64) (m := 8) (n := 0x8dc) (by decide),
        ptsToUninit_add (addr := ((((spF + 0x320#64) + 0x280#64) + 16#64) + 12#64) + 8#64) (m := 0x4c) (n := 0x890) (by decide),
        ptsToUninit_add (addr := (((((spF + 0x320#64) + 0x280#64) + 16#64) + 12#64) + 8#64) + 0x4c#64) (m := 24) (n := 0x878) (by decide),
        ptsToUninit_add (addr := ((((((spF + 0x320#64) + 0x280#64) + 16#64) + 12#64) + 8#64) + 0x4c#64) + 24#64) (m := 1) (n := 0x877) (by decide),
        ptsToUninit_add (addr := (((((((spF + 0x320#64) + 0x280#64) + 16#64) + 12#64) + 8#64) + 0x4c#64) + 24#64) + 1#64) (m := 7) (n := 0x870) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h320_sp]; dsimp only [CliAddressRef]; sym_open_inv as ⟨hrem_32⟩
  refine reaches_materialize_uninit (spF + 0x629#64) 7 (by sep_frame; exact Entails.rfl) fun pad7 hpad7 =>
    reaches_materialize_uninit (spF + 0x5bc#64) 8 (by sep_frame; exact Entails.rfl) fun pad8 hpad8 => ?_
  refine reaches_with_decSub decWin2288Atom 0x2288 0x000 hpl hctx decWin2288Atom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven decWin2288Atom.id 0x0c
  have hr : rb = { rb with sp := spF, x27 := sretPtr, x28 := spF + 0xc0#64 } := by cases rb; dsimp only at hsp hx27 hx28 ⊢; rw [hsp, hx27, hx28]
  rw [hr]; dsimp only [DecArgSlots]
  rw [← ptsToU64_pair_eq (spF + 0x100#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps 3
  sym_call (liftDecSymOk decWin2288Atom 0x2288 (string_clone_vec_ok m remotePtr (spF + 0x610#64) dqR rName pa sa hrt_mod hrt hm))
  have hs1 := simdV10To15Eq_step hsimd ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
  sep_rw [relocAt_of_relocHead (relocHead_vecU8 m.Block rName) (by decide) (spF + 0x610#64) (sretPtr + 8#64) hsret8_24]; sym_open_inv as ⟨bsVec24, hlVec24⟩
  have hv1 : ptsTo (spF + 0x610#64) .full bsVec24 = (ptsToU32 (spF + 0x610#64) .full (word32OfBytesLE bsVec24 0) ∗
      ptsToU128 (spF + 0x614#64) .full (word128OfBytesLE (bsVec24.drop 4) 0) ∗ ptsTo (spF + 0x624#64) .full (bsVec24.drop 20)) := by
    rw [split_ptsTo_word32 (spF + 0x610#64) (n := 20) hlVec24, split_ptsTo_word128 ((spF + 0x610#64) + 4#64) (n := 4) (by simp [hlVec24])]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  rw [hv1]; sym_steps 6; have htr_dev : (BitVec.zeroExtend 64 rDev).truncate 8 = rDev := by bv_omega
  have hv2 : (ptsToU128 (spF + 0x614#64) .full (word128OfBytesLE (bsVec24.drop 4) 0) ∗ ptsTo (spF + 0x624#64) .full (bsVec24.drop 20) ∗
      ptsToU8 (spF + 0x628#64) .full ((BitVec.zeroExtend 64 rDev).truncate 8) ∗ ptsTo (spF + 0x629#64) .full pad7) =
      (ptsTo (spF + 0x614#64) .full ((bsVec24.drop 4).take 12) ∗ ptsToU128 (spF + 0x620#64) .full (word128OfBytesLE (bsVec24.drop 16 ++ (rDev :: pad7)) 0)) := by
    dsimp only [ptsToU8]; rw [htr_dev]
    have hp1 : (ptsTo (spF + 0x628#64) .full [rDev] ∗ ptsTo (spF + 0x629#64) .full pad7) = ptsTo (spF + 0x628#64) .full (rDev :: pad7) := by
      have ha := (ptsTo_append (addr := spF + 0x628#64) (dq := .full) (bs1 := [rDev]) (bs2 := pad7) (by simp [hpad7])).symm
      simpa only [List.singleton_append, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using ha
    have hp2 : (ptsToU128 (spF + 0x614#64) .full (word128OfBytesLE (bsVec24.drop 4) 0) ∗ ptsTo (spF + 0x624#64) .full (bsVec24.drop 20)) =
        ptsTo (spF + 0x614#64) .full (bsVec24.drop 4) := by
      have hs := split_ptsTo_word128 (spF + 0x614#64) (bs := bsVec24.drop 4) (n := 4) (by simp [hlVec24])
      simpa only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd] using hs.symm
    have hp3 : (ptsTo (spF + 0x614#64) .full (bsVec24.drop 4) ∗ ptsTo (spF + 0x628#64) .full (rDev :: pad7)) =
        ptsTo (spF + 0x614#64) .full (bsVec24.drop 4 ++ (rDev :: pad7)) := by
      have ha := (ptsTo_append (addr := spF + 0x614#64) (dq := .full) (bs1 := bsVec24.drop 4) (bs2 := rDev :: pad7) (by simp [hlVec24, hpad7])).symm
      rw [show BitVec.ofNat 64 (bsVec24.drop 4).length = 20#64 by simp [hlVec24]] at ha
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ha
    rw [hp1, ← sepConj_assoc, hp2, hp3]
    have hsplit28 : bsVec24.drop 4 ++ (rDev :: pad7) = (bsVec24.drop 4).take 12 ++ (bsVec24.drop 16 ++ (rDev :: pad7)) := by
      conv_lhs => rw [← List.take_append_drop 12 (bsVec24.drop 4)]
      simp only [List.append_assoc, List.drop_drop, Nat.reduceAdd]
    rw [hsplit28, ptsTo_append (by simp [hlVec24, hpad7]), show BitVec.ofNat 64 ((bsVec24.drop 4).take 12).length = 12#64 by simp [hlVec24]]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [split_ptsTo_word128 (spF + 0x620#64) (n := 0) (by simp [hlVec24, hpad7]),
        show (bsVec24.drop 16 ++ (rDev :: pad7)).drop 16 = [] by simp [hlVec24, hpad7], Carbon.ptsTo_nil, sepConj_emp]
  refine reaches_apply_sub (Entails.of_eq hv2) (by dsimp only [ptsToU8, ptsToU128]; sep_frame; exact Entails.rfl) ?_
  sym_steps 3
  have h5a0_split : ptsTo (spF + 0x5a0#64) .full (leBytes128 (word128OfBytesLE (bsVec24.drop 4) 0)) =
      (ptsTo (spF + 0x5a0#64) .full ((bsVec24.drop 4).take 12) ∗ ptsTo (spF + 0x5ac#64) .full (((bsVec24.drop 4).take 16).drop 12)) := by
    have h16 : leBytes128 (word128OfBytesLE (bsVec24.drop 4) 0) = (bsVec24.drop 4).take 16 := by
      rw [Carbon.Pure.leBytes128_word128OfBytesLE (by simp [hlVec24]), List.drop_zero]
    have h16_sp : (bsVec24.drop 4).take 16 = (bsVec24.drop 4).take 12 ++ (((bsVec24.drop 4).take 16).drop 12) := by
      conv_lhs => rw [← List.take_append_drop 12 ((bsVec24.drop 4).take 16)]
      rw [List.take_take]; rfl
    conv_lhs => rw [h16, h16_sp, ptsTo_append (by simp [hlVec24])]
    rw [show (spF + 0x5a0#64) + BitVec.ofNat 64 ((bsVec24.drop 4).take 12).length = spF + 0x5ac#64 by
          rw [show ((bsVec24.drop 4).take 12).length = 12 by simp [hlVec24]]; bv_omega]
  rw [h5a0_split]
  refine reaches_forget_ptsTo_len (spF + 0x5ac#64) (bs := ((bsVec24.drop 4).take 16).drop 12) 4 (by simp [hlVec24]) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x5ac#64) 4 12 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_steps 4; exit_dec_sub pl ctx 0x22cc#64; sym_bind_regs r1
  rw [show spF + 264#64 = (spF + 0x100#64) + 8#64 by bv_omega]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0x100#64) smPtr remotePtr)]
  let bs40 := bsVec24 ++ (rDev :: pad7 ++ pad8)
  have hl40 : bs40.length = 40 := by simp [bs40, hlVec24, hpad7, hpad8]
  have hw0_32 : word32OfBytesLE bs40 0 = word32OfBytesLE bsVec24 0 := by
    have hle : leBytes32 (word32OfBytesLE bs40 0) = leBytes32 (word32OfBytesLE bsVec24 0) := by
      rw [Carbon.Pure.leBytes32_word32OfBytesLE (by simp [hl40]), Carbon.Pure.leBytes32_word32OfBytesLE (by simp [hlVec24])]
      simp [bs40, List.take_append_of_le_length (by simp [hlVec24] : 4 ≤ bsVec24.length)]
    simpa [Carbon.Pure.word32OfBytesLE_leBytes32] using congrArg (fun l => word32OfBytesLE l 0) hle
  have h5a0_pack : (ptsTo (spF + 0x5a0#64) .full ((bsVec24.drop 4).take 12) ∗
      ptsToU128 (spF + 0x5ac#64) .full (word128OfBytesLE (bsVec24.drop 16 ++ (rDev :: pad7)) 0) ∗
      ptsTo (spF + 0x5bc#64) .full pad8) = Words36At (spF + 0x5a0#64) (bs40.drop 4) := by
    have hq1 : ptsToU128 (spF + 0x5ac#64) .full (word128OfBytesLE (bsVec24.drop 16 ++ (rDev :: pad7)) 0) =
        ptsTo (spF + 0x5ac#64) .full (bsVec24.drop 16 ++ (rDev :: pad7)) := by
      dsimp only [ptsToU128]; rw [Carbon.Pure.leBytes128_word128OfBytesLE (by simp [hlVec24, hpad7]),
        List.drop_zero, List.take_of_length_le (by simp [hlVec24, hpad7])]
    rw [hq1, ← ptsTo_eq_words36 (spF + 0x5a0#64) (by simp [hl40])]
    have hd4 : bs40.drop 4 = (bsVec24.drop 4).take 12 ++ ((bsVec24.drop 16 ++ (rDev :: pad7)) ++ pad8) := by
      dsimp only [bs40]; rw [List.drop_append_of_le_length (by simp [hlVec24])]
      conv_lhs => rw [← List.take_append_drop 12 (bsVec24.drop 4)]
      simp [List.append_assoc, List.drop_drop]
    conv_rhs =>
      rw [hd4, ptsTo_append (bs1 := (bsVec24.drop 4).take 12) (bs2 := (bsVec24.drop 16 ++ (rDev :: pad7)) ++ pad8) (by simp [hlVec24, hpad7, hpad8]),
          show BitVec.ofNat 64 ((bsVec24.drop 4).take 12).length = 12#64 by simp [hlVec24],
          ptsTo_append (bs1 := bsVec24.drop 16 ++ (rDev :: pad7)) (bs2 := pad8) (by simp [hlVec24, hpad7, hpad8]),
          show BitVec.ofNat 64 (bsVec24.drop 16 ++ (rDev :: pad7)).length = 16#64 by simp [hlVec24, hpad7]]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_apply_sub (Entails.of_eq h5a0_pack) (by dsimp only [ptsToU128]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x610#64) (bs := leBytes32 _) 4 rfl (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x614#64) (bs := (bsVec24.drop 4).take 12) 12 (by simp [hlVec24]) (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (spF + 0x620#64) (bs := leBytes128 _) 16 rfl (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_merge_uninit (spF + 0x5c4#64) 0x4c 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
    (reaches_merge_uninit (spF + 0x5c4#64) 0x50 12 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)
  refine reaches_merge_uninit (spF + 0x5c4#64) 0x5c 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
    (reaches_merge_uninit (spF + 0x5c4#64) 0x6c 0x870 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)
  have hrem_repack : (RustVecU8Own m.Block remotePtr dqR rName ∗ ptsToU8 (remotePtr + 24#64) dqR rDev) ⊢ CliAddressRef m.Block remotePtr dqR rName rDev := by
    dsimp only [CliAddressRef]; rw [pure_eq_emp hrem_32, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hrem_repack (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  have hbfi : evalBfiW32 r1.x21 r1.x20 = word32OfBytesLE bs40 0 := by
    have hr20 : r1.x20.truncate 32 = ((word32OfBytesLE bsVec24 0) >>> 8) := by
      dsimp only [r1]; rw [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ite_eq_left rfl]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, show i < 64 by omega, show 8 + i < 64 by omega, decide_true, Bool.true_and]
    have hx : evalBfiW32 r1.x21 r1.x20 = evalBfiW32 ((word32OfBytesLE bsVec24 0).zeroExtend 64) (((word32OfBytesLE bsVec24 0) >>> 8).zeroExtend 64) := by
      unfold evalBfiW32; rw [hr20]; dsimp only [r1]
      have htr : (((word32OfBytesLE bsVec24 0 >>> 8).zeroExtend 64).truncate 32) = (word32OfBytesLE bsVec24 0 >>> 8) := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_setWidth, hi, show i < 64 by omega, decide_true, Bool.true_and]
      rw [htr]
    rw [hx, evalBitfield_bfi8_lsr8, hw0_32]
  have hx25_tag : r1.x25 = speTagBaseWord + BitVec.ofNat 64 12 := by dsimp only [r1]; decide
  have hx25_ne3 : r1.x25 ≠ (-3#64 : BitVec 64) := by dsimp only [r1]; decide
  have hs_r1 : SimdV10To15Eq rb0 r1 := simdV10To15Eq_upd hs1
  have hsp_r1 : r1.sp = spF := rfl; have hx27_r1 : r1.x27 = sretPtr := rfl; have hx28_r1 : r1.x28 = spF + 0xc0#64 := rfl
  clear_value r1
  have hspe : ptsToU64 sretPtr .full r1.x25 ∗ ptsTo (sretPtr + 8#64) .full bs40 ∗
      (ptsTo (sretPtr + 8#64) .full bsVec24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full rName) ⊢
      PollReadyVecResultOwn m.Block sretPtr none := by
    dsimp only [PollReadyVecResultOwn]
    have hs40 : ptsTo (sretPtr + 8#64) .full bs40 =
        (ptsTo (sretPtr + 8#64) .full bsVec24 ∗ ptsTo (sretPtr + 32#64) .full (rDev :: pad7 ++ pad8)) := by
      dsimp only [bs40]; rw [ptsTo_append (by simp [hlVec24, hpad7, hpad8]), show BitVec.ofNat 64 bsVec24.length = 24#64 by simp [hlVec24]]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hx25_tag, hs40]; simp only [sepConj_assoc]
    refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 sretPtr .full (speTagBaseWord + BitVec.ofNat 64 12) ∗
      (ptsTo (sretPtr + 8#64) .full bsVec24 ∗ (ptsTo (sretPtr + 8#64) .full bsVec24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full rName)) ∗
      ptsTo (sretPtr + 32#64) .full (rDev :: pad7 ++ pad8)) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (sepImp_mp_swap _ _))) ?_
    exact spe_withString_own m.Block sretPtr 12 rName (rDev :: pad7 ++ pad8) hsret_48 (by decide) (by simp [hpad7, hpad8])
  exact Reaches.mono_pre (by dsimp only [DecArgSlots, spF]; simp only [Nat.reduceAdd]; sep_perm)
    (dec_drop_pt_and_record_err_at_22cc (rb := r1) (pa := pa1) (sa := sa1)
      (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (pt := pt) (curr := curr)
      (Frame := (ptsTo (sretPtr + 8#64) .full bsVec24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full rName) ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ Frame)
      hpl hctx hrt hm hsp0 hf_le (by omega) hsret_al hsret_48 hl40 hsp_r1 hx27_r1 hx28_r1 hx25_ne3 hbfi hs_r1
      (by simp only [sepConj_assoc]
          refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 sretPtr .full r1.x25 ∗ ptsTo (sretPtr + 8#64) .full bs40 ∗
            (ptsTo (sretPtr + 8#64) .full bsVec24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full rName)) ∗
            (CliAddressRef m.Block remotePtr dqR rName rDev ∗ m.Heap pa1 sa1 ∗ Frame)) ?_
          exact Entails.trans (sepConj_mono_left _ hspe) (by simpa only [sepConj_assoc] using hwand pa1 sa1 hpa1 hsa1)))

end LibsignalBinary.Proofs.Cli.RatchetDecrypt2a
