/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt2 -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetDrop3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import GeneratedLean.CliAtoms
import GeneratedLean.VDec.CliV5RatchetDecryptDecompShards.Meta

/-!
# `libsignal_cli_ratchet::decrypt_signal` V5 Epilogues, `Vec<SPE>` Drop, & Error Paths (`Cli.RatchetDecrypt3a`)

ProofLib V5 (`rdWpBlock` over `cliRatchetDecrypt_l1`) proofs for:
- shared return epilogues (`b400`, `b373`, `b364`, `b362`, `b358..b361`),
- inline `Vec<SignalProtocolError>` jump-table drop (`b309..b326`) and error tail (`b326 -> b345`),
- `"decryption failed"` allocation tail (`b60 -> b260 -> b286..b304 -> b309`),
- `session_version` mismatch (`b56..b59 -> b60`) and `try_decrypt` error dispatch (`b262..b265`, `b308`)
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetDecrypt3a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk Dfrac SepProp SepPersistent Entails emp emp_sepConj sepConj_emp
  sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepConj_elim_right pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  sepImp_intro sepImp_mp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsToUninit_zero ptsToUninit_add ptsTo_append roDataAtomLoaded_extract_slice
  stackFrame_ptsTo_to_uninit_len bupd_intro bupd_mono bupd_trans bupd_frame_l bupd_frame_r bupd_sepConj)
open AtomSep.ObjLink (LinkPlacement roDataAtomLoaded_noRelocs)
open ProofLib.V4 (AllocaId Val bvInsertBits bvInsertBits_getLsbD wpOps)
open ProofLib.Core.V5 (wpTerm_switch_erased)
open ProofLib.Arm64.V5 (aapcs64GprVals)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments listNatSum ptsToUninit_eq_segments)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word speTagBaseWord
  isSpeCopyTag isSpeStringTag SpeRuntimeVal SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn
  RustVecU8Own RustVecVecU8Own RustVecU8SliceOwn ProtoSessionData SessionStructureOwn OptSessionStructureOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliRatchetDecryptLoadedCtx
  cliRatchetDecryptLoadedCtx_to_mainCore roDataAtomLoaded_shf_bytes)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressRef PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (rawVecGrowOneSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (sessionStoreVtAtom loadSessionSym
  StoresTraitVtablesLoaded stores_trait_vtables_of_mainCore_ctx)
open LibsignalBinary.Proofs.Cli.RatchetDefs (decryptSignalJtAtom
  rd_ctx_decrypt_signal_jt rd_ctx_lanon_43 rd_ctx_cst16_off40)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp ofNat64_toNat
  ofNat64_eq_zero_iff reloc_pair reloc_vecU8 alloc_u8_pure)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec dealloc_no_refund_in_hrm_ctx
  ofNat64_sub_one closure0Spec closure0_atom_rd_ok)
open LibsignalBinary.Proofs.Cli.RatchetDrop3 (dropGlueSessionStructureSpec drop_glue_session_structure_rd_ok)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word64 split_ptsTo_word128
  IsNonReadyPollWord relocAt_of_relocHead reloc_ptsTo_len relocHead_speAny)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (spe_copy_tag_own spe_withString_own
  stringCloneVecSpec string_clone_vec_ok)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (ss_cap_ne_neg1 sessionStructure_peek_cap)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (sepImp_mp_swap split_ptsTo_word32)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt2 (RdHab RdEnv DecArgSlots DecWakerCtx DecClosureEnv
  rdMcs rdSymAddr rdWpBlock rdWpOps rdRegsOfGprs rdRegsOfSret
  rd_wp_abi_0 rd_wp_abi_1 rd_wp_abi_sret
  rd_wpBlock_elimBupd_of_pures_load rd_wpBlock_elimUninit_of_pures_load
  rd_bupd_elim rd_materialize_post rd_materialize_u32 rd_materialize_u64 rd_envs_rhs
  ab_add ab0_bound ab0_align8 ab0_ne_zero u_split u_merge u_split_ab u_merge_ab
  ite_of_true ite_of_false)
open LibsignalBinary.Generated.Cli (lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom
  libsignal_cli_handshake_cst16_off40Atom libsignal_cli_ratchet_cst16_offb0Atom)
open GeneratedLean.VDec.CliV5RatchetDecryptDecomp (cliRatchetDecrypt_l1 cliRatchetDecrypt_hints)

/-! ## 1. `.rodata` Projections, `Words36At`, Bitfield Helpers, & `|==>` Reclaim Lemmas -/

theorem ctx_extract {ctx P : SepProp} [SepPersistent ctx] (h : ctx ⊢ P) : ctx ⊢ ctx ∗ P :=
  Entails.trans (by sep_cancel : ctx ⊢ ctx ∗ ctx) (sepConj_mono_right _ h)

private theorem rdSymAddr_9 (pl : LinkPlacement) : rdSymAddr pl 9 = pl.symAddr maxLogLevelFilterSym := by
  dsimp only [rdSymAddr, cliRatchetDecrypt_hints, List.find?]
  simp only [Nat.reduceBEq, beq_self_eq_true]
  exact AtomSep.ObjLink.LinkPlacement.resolveTarget_sym_zero _ _ _

private theorem rdSymAddr_71 (pl : LinkPlacement) :
    rdSymAddr pl 71 = pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.id := by
  dsimp only [rdSymAddr, cliRatchetDecrypt_hints, List.find?]
  simp only [Nat.reduceBEq, beq_self_eq_true]
  exact AtomSep.ObjLink.LinkPlacement.resolveTarget_atom_zero _ _

private theorem rdSymAddr_72 (pl : LinkPlacement) :
    rdSymAddr pl 72 = pl.atomAddr libsignal_cli_ratchet_cst16_offb0Atom.id := by
  dsimp only [rdSymAddr, cliRatchetDecrypt_hints, List.find?]
  simp only [Nat.reduceBEq, beq_self_eq_true]
  exact AtomSep.ObjLink.LinkPlacement.resolveTarget_atom_zero _ _

private theorem rdSymAddr_84 (pl : LinkPlacement) :
    rdSymAddr pl 84 = pl.atomAddr decryptSignalJtAtom.id + 15#64 := by
  dsimp only [rdSymAddr, cliRatchetDecrypt_hints, List.find?]
  simp only [Nat.reduceBEq, beq_self_eq_true]
  unfold AtomSep.ObjLink.LinkPlacement.resolveTarget AtomSep.ObjLink.LinkPlacement.targetBase
  dsimp only [decryptSignalJtAtom]
  simp only [BitVec.add_zero]
  rfl

public theorem rd_ipm_ite_true {Δp Δs : AtomSep.IPM.Env SepProp} {Q1 Q2 : SepProp} {c : Prop} [Decidable c]
    (hc : c) (h : AtomSep.IPM.EnvsEntails Δp Δs Q1) :
    AtomSep.IPM.EnvsEntails Δp Δs (if c then Q1 else Q2) :=
  rd_envs_rhs (Entails.of_eq (ite_of_true hc).symm) h

public theorem rd_ipm_ite_false {Δp Δs : AtomSep.IPM.Env SepProp} {Q1 Q2 : SepProp} {c : Prop} [Decidable c]
    (hc : ¬ c) (h : AtomSep.IPM.EnvsEntails Δp Δs Q2) :
    AtomSep.IPM.EnvsEntails Δp Δs (if c then Q1 else Q2) :=
  rd_envs_rhs (Entails.of_eq (ite_of_false hc).symm) h

local macro "rd_br_true" t:tacticSeq : tactic => `(tactic| (apply rd_ipm_ite_true; · $t))
local macro "rd_br_false" t:tacticSeq : tactic => `(tactic| (apply rd_ipm_ite_false; · $t))

private theorem sepImp_apply2 {A B Q : SepProp} : (A ∗ B ∗ (A ∗ B -∗ Q)) ⊢ Q :=
  Entails.trans (by sep_perm : (A ∗ B ∗ (A ∗ B -∗ Q)) ⊢ (A ∗ B -∗ Q) ∗ (A ∗ B)) (sepImp_mp _ _)

private theorem sepImp_apply3 {A B C Q : SepProp} : (A ∗ B ∗ C ∗ (A ∗ B ∗ C -∗ Q)) ⊢ Q :=
  Entails.trans (by sep_perm : (A ∗ B ∗ C ∗ (A ∗ B ∗ C -∗ Q)) ⊢ (A ∗ B ∗ C -∗ Q) ∗ (A ∗ B ∗ C)) (sepImp_mp _ _)

private theorem sepImp_apply1 {A Q : SepProp} : (A ∗ (A -∗ Q)) ⊢ Q :=
  Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _)

theorem vt_slot_load_session {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x18#64) .discarded (pl.symAddr loadSessionSym) :=
  Entails.trans (stores_trait_vtables_of_mainCore_ctx (cliRatchetDecryptLoadedCtx_to_mainCore hctx))
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

private theorem ctx_ro_lanon_43 {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.id) .discarded
      lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.bytes :=
  Entails.trans (rd_ctx_lanon_43 hctx) (roDataAtomLoaded_noRelocs rfl (by decide))

private theorem ctx_ro_cst16_offb0 {pl : LinkPlacement} {ctx : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_offb0Atom.id) .discarded
      libsignal_cli_ratchet_cst16_offb0Atom.bytes :=
  Entails.trans (rd_ctx_cst16_off40 hctx)
    (roDataAtomLoaded_shf_bytes (prim := libsignal_cli_handshake_cst16_off40Atom)
      (sec := libsignal_cli_ratchet_cst16_offb0Atom) hpl.shf_libsignal_cli_ratchet_cst16_offb0)

theorem bv64_page_add_off (x : BitVec 64) :
    (x &&& 18446744073709547520#64) + (x &&& 4095#64) = x := by
  have h12_lo : ∀ i < 12, (18446744073709547520#64 : BitVec 64).getLsbD i = false ∧ (4095#64 : BitVec 64).getLsbD i = true := by
    intro i hi
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
    | n + 12 => omega
  have h12_hi : ∀ i, 12 ≤ i → i < 64 → (18446744073709547520#64 : BitVec 64).getLsbD i = true ∧ (4095#64 : BitVec 64).getLsbD i = false := by
    intro i hlo hhi
    have h4095 : (4095#64 : BitVec 64).getLsbD i = false := by
      rw [show (4095#64 : BitVec 64) = (BitVec.allOnes 12).zeroExtend 64 by decide, BitVec.getLsbD_setWidth]
      rw [show (BitVec.allOnes 12).getLsbD i = false by rw [BitVec.getLsbD_allOnes]; exact decide_eq_false (by omega)]
      simp
    have hneg : (18446744073709547520#64 : BitVec 64).getLsbD i = true := by
      rw [show (18446744073709547520#64 : BitVec 64) = ~~~(4095#64) by decide, BitVec.getLsbD_not, h4095]
      simp [hhi]
    exact ⟨hneg, h4095⟩
  have hdisj : (x &&& 18446744073709547520#64) &&& (x &&& 4095#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h12 : i < 12
    · rw [(h12_lo i h12).1]; simp
    · rw [(h12_hi i (by omega) hi).2]; simp
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hdisj]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
  by_cases h12 : i < 12
  · rw [(h12_lo i h12).1, (h12_lo i h12).2]; simp
  · rw [(h12_hi i (by omega) hi).1, (h12_hi i (by omega) hi).2]; simp

theorem bvInsertBits_8_24_lsr8 (w : BitVec 32) :
    bvInsertBits 8 24 w (w >>> 8) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [bvInsertBits_getLsbD 8 24 w (w >>> 8) hi]
  by_cases h8 : 8 ≤ i
  · rw [ite_of_true ⟨h8, by omega⟩, BitVec.getLsbD_ushiftRight, show 8 + (i - 8) = i by omega]
  · rw [ite_of_false (by omega)]

theorem bvInsertBits_8_24_bytes (b0 : BitVec 8) (h16 : BitVec 16) (b3 : BitVec 8) :
    bvInsertBits 8 24 (b0.zeroExtend 32) ((h16.zeroExtend 32) ||| ((b3.zeroExtend 32) <<< 16)) =
    word32OfBytesLE [b0, h16.truncate 8, (h16 >>> 8).truncate 8, b3] 0 := by
  have hle : leBytes32 (bvInsertBits 8 24 (b0.zeroExtend 32) ((h16.zeroExtend 32) ||| ((b3.zeroExtend 32) <<< 16))) =
      [b0, h16.truncate 8, (h16 >>> 8).truncate 8, b3] := by
    unfold leBytes32; simp only [List.cons.injEq, and_true]; refine ⟨?_, ?_, ?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, Nat.zero_add,
          bvInsertBits_getLsbD 8 24 _ _ (by omega), ite_of_false (by omega)]
      simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, show i < 32 by omega, decide_true, Bool.true_and]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and,
          bvInsertBits_getLsbD 8 24 _ _ (by omega), ite_of_true ⟨by omega, by omega⟩,
          show 8 + i - 8 = i by omega, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
      simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
        show i < 32 by omega, show i < 8 by omega, show i < 16 by omega, decide_true]; simp
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and,
          bvInsertBits_getLsbD 8 24 _ _ (by omega), ite_of_true ⟨by omega, by omega⟩,
          show 16 + i - 8 = 8 + i by omega, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
      simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
        show 8 + i < 32 by omega, show i < 8 by omega, show 8 + i < 16 by omega, decide_true]; simp
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and,
          bvInsertBits_getLsbD 8 24 _ _ (by omega), ite_of_true ⟨by omega, by omega⟩,
          show 24 + i - 8 = 16 + i by omega, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
          show 16 + i - 16 = i by omega]
      simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth,
        show 16 + i < 32 by omega, show i < 32 by omega,
        BitVec.getLsbD_of_ge h16 (16 + i) (by omega), decide_true]; simp
  rw [← hle]; exact (AtomSep.Pure.word32OfBytesLE_leBytes32 _).symm

@[expose] def Words36At (p : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsToU128 p .full (word128OfBytesLE bs 0) ∗
  ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗
  ptsToU32 (p + 32#64) .full (word32OfBytesLE (bs.drop 32) 0)

theorem ptsTo_eq_words36 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 36) :
    ptsTo p .full bs = Words36At p bs := by
  dsimp only [Words36At]
  rw [split_ptsTo_word128 p (n := 20) hl, split_ptsTo_word128 (p + 16#64) (n := 4) (by simp [hl]),
      split_ptsTo_word32 ((p + 16#64) + 16#64) (n := 0) (by simp [hl]),
      show List.drop 4 (List.drop 16 (List.drop 16 bs)) = [] by simp [hl], AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem words36_of_16_4_16 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 36) :
    (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
      ptsToU32 (p + 16#64) .full (word32OfBytesLE (bs.drop 16) 0) ∗
      ptsToU128 (p + 20#64) .full (word128OfBytesLE (bs.drop 20) 0)) = Words36At p bs := by
  rw [← ptsTo_eq_words36 p hl, split_ptsTo_word128 p (n := 20) hl,
      split_ptsTo_word32 (p + 16#64) (n := 16) (by simp [hl]),
      split_ptsTo_word128 ((p + 16#64) + 4#64) (n := 0) (by simp [hl]),
      show List.drop 16 (List.drop 4 (List.drop 16 bs)) = [] by simp [hl], AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem ptsTo_40_eq_u32_words36 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 40) :
    ptsTo p .full bs = (ptsToU32 p .full (word32OfBytesLE bs 0) ∗ Words36At (p + 4#64) (bs.drop 4)) := by
  rw [split_ptsTo_word32 p (n := 36) hl, ptsTo_eq_words36 (p + 4#64) (by simp [hl])]

theorem split_ptsTo_48_u128 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 48) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
        ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗
        ptsToU128 (p + 32#64) .full (word128OfBytesLE (bs.drop 32) 0)) := by
  rw [split_ptsTo_word128 p (n := 32) hl, split_ptsTo_word128 (p + 16#64) (n := 16) (by simp [hl]),
      split_ptsTo_word128 ((p + 16#64) + 16#64) (n := 0) (by simp [hl]),
      show List.drop 16 (List.drop 16 (List.drop 16 bs)) = [] by simp [hl], AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

@[expose] def DecSpillSlots (spF sretPtr localPtr smPtr : BitVec 64) (msgVer32 : BitVec 32) : SepProp :=
  ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full sretPtr ∗
  ptsToUninit (spF + 0x60#64) 0x18 ∗ ptsToU64 (spF + 0x78#64) .full localPtr ∗
  ptsToUninit (spF + 0x80#64) 0x18 ∗ ptsToU64 (spF + 0x98#64) .full smPtr ∗
  ptsToUninit (spF + 0xa0#64) 4 ∗ ptsToU32 (spF + 0xa4#64) .full msgVer32 ∗
  ptsToUninit (spF + 0xa8#64) 0x18

@[expose] def DecSpeVecOwn (block : BitVec 64 → Nat → SepProp) (spF : BitVec 64) : Bool → SepProp
  | false =>
    ptsToU64 (spF + 0x5f8#64) .full 0#64 ∗ ptsToU64 (spF + 0x600#64) .full 8#64 ∗ ptsToU64 (spF + 0x608#64) .full 0#64
  | true =>
    ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
      ⌜1 ≤ cap ∧ cap < 2 ^ 63 ∧ 48 * cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 48 * cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 (spF + 0x5f8#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (spF + 0x600#64) .full bufPtr ∗
      ptsToU64 (spF + 0x608#64) .full 1#64 ∗ SignalProtocolErrorAnyOwn block bufPtr .full ∗
      ptsToUninit (bufPtr + 48#64) (48 * cap - 48) ∗ block bufPtr (48 * cap)

theorem bupd_u8_to_uninit (p : BitVec 64) (v : BitVec 8) : ptsToU8 p .full v ⊢ |==> ptsToUninit p 1 :=
  stackFrame_ptsTo_to_uninit_len rfl

theorem bupd_u32_to_uninit (p : BitVec 64) (v : BitVec 32) : ptsToU32 p .full v ⊢ |==> ptsToUninit p 4 :=
  stackFrame_ptsTo_to_uninit_len (by simp)

theorem bupd_u64_to_uninit (p : BitVec 64) (v : BitVec 64) : ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 :=
  stackFrame_ptsTo_to_uninit_len (by simp)

theorem bupd_u128_to_uninit (p : BitVec 64) (v : BitVec 128) : ptsToU128 p .full v ⊢ |==> ptsToUninit p 16 :=
  stackFrame_ptsTo_to_uninit_len (by simp)

theorem bupd_words36_to_uninit (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 36) :
    Words36At p bs ⊢ |==> ptsToUninit p 36 := by
  rw [← ptsTo_eq_words36 p hl]; exact stackFrame_ptsTo_to_uninit_len hl

theorem bupd_pair {P1 P2 Q1 Q2 : SepProp} (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    P1 ∗ P2 ⊢ |==> (Q1 ∗ Q2) :=
  Entails.trans (sepConj_mono h1 h2) (bupd_sepConj Q1 Q2)

theorem bupd_forget_u64_3 (p : BitVec 64) (v0 v1 v2 : BitVec 64) :
    (ptsToU64 p .full v0 ∗ ptsToU64 (p + 8#64) .full v1 ∗ ptsToU64 (p + 16#64) .full v2) ⊢
      |==> ptsToUninit p 24 := by
  have hm := ptsToUninit_eq_segments (base := p) [8, 8, 8] (by decide)
  dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
  rw [hm]
  exact bupd_pair (bupd_u64_to_uninit p v0) (bupd_pair (bupd_u64_to_uninit _ v1) (bupd_u64_to_uninit _ v2))

theorem bupd_forget_decSpillSlots (spF sretPtr localPtr smPtr : BitVec 64) (msgVer32 : BitVec 32) :
    DecSpillSlots spF sretPtr localPtr smPtr msgVer32 ⊢ |==> ptsToUninit spF 192 := by
  dsimp only [DecSpillSlots]
  have hm := ptsToUninit_eq_segments (base := spF) [0x58, 8, 0x18, 8, 0x18, 8, 4, 4, 0x18] (by decide)
  dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
  rw [hm]
  exact bupd_pair (bupd_intro _) (bupd_pair (bupd_u64_to_uninit _ _) (bupd_pair (bupd_intro _)
    (bupd_pair (bupd_u64_to_uninit _ _) (bupd_pair (bupd_intro _) (bupd_pair (bupd_u64_to_uninit _ _)
      (bupd_pair (bupd_intro _) (bupd_pair (bupd_u32_to_uninit _ _) (bupd_intro _))))))))

theorem bupd_forget_decArgSlots (spF : BitVec 64) (pl : LinkPlacement)
    (smPtr remotePtr localPtr sessPtr idPtr : BitVec 64) :
    DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ⊢ |==> ptsToUninit (spF + 192#64) 128 := by
  dsimp only [DecArgSlots]
  have hm := ptsToUninit_eq_segments (base := spF + 192#64) [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] (by decide)
  dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
  rw [hm]
  repeat (first | refine bupd_pair (bupd_u64_to_uninit _ _) ?_ | exact bupd_u64_to_uninit _ _)

theorem bupd_forget_decWakerCtx (spF : BitVec 64) (pl : LinkPlacement) :
    DecWakerCtx spF pl ⊢ |==> ptsToUninit (spF + 768#64) 24 := by
  dsimp only [DecWakerCtx]
  have hm := ptsToUninit_eq_segments (base := spF + 768#64) [8, 8, 8] (by decide)
  dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
  rw [hm]
  exact bupd_pair (bupd_u64_to_uninit _ _) (bupd_pair (bupd_u64_to_uninit _ _) (bupd_u64_to_uninit _ _))

theorem bupd_forget_decArgWaker (spF smPtr remotePtr localPtr sessPtr idPtr : BitVec 64) (pl : LinkPlacement) :
    (ptsToUninit spF 192 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
      ptsToUninit (spF + 320#64) 448 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 792#64) 8) ⊢
      |==> ptsToUninit spF 800 := by
  have hm := ptsToUninit_eq_segments (base := spF) [192, 128, 448, 24, 8] (by decide)
  dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
  rw [hm]
  exact bupd_pair (bupd_intro _) (bupd_pair (bupd_forget_decArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr)
    (bupd_pair (bupd_intro _) (bupd_pair (bupd_forget_decWakerCtx spF pl) (bupd_intro _))))

theorem bupd_forget_decClosureEnv (spF smPtr remotePtr : BitVec 64) :
    DecClosureEnv spF smPtr remotePtr ⊢ |==> ptsToUninit (spF + 1488#64) 40 := by
  dsimp only [DecClosureEnv]
  have hm := ptsToUninit_eq_segments (base := spF + 1488#64) [8, 4, 1, 3, 8, 8, 8] (by decide)
  dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
  rw [hm]
  exact bupd_pair (bupd_u64_to_uninit _ _) (bupd_pair (bupd_intro _) (bupd_pair (bupd_u8_to_uninit _ _)
    (bupd_pair (bupd_intro _) (bupd_pair (bupd_u64_to_uninit _ _) (bupd_pair (bupd_u64_to_uninit _ _) (bupd_u64_to_uninit _ _))))))

theorem peek_empty_vecVec (block : BitVec 64 → Nat → SepProp) (spF : BitVec 64) :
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
  simp only [List.length_nil] at hp; rw [pure_eq_emp hp, emp_sepConj]
  change _ ⊢ ptsToU64 (spF + 320#64) .full (BitVec.ofNat 64 pc) ∗ ptsToU64 (spF + 328#64) .full pb ∗
    ptsToU64 (spF + 336#64) .full 0#64 ∗ Rest; sep_perm

theorem peek_optSession_word0 (block : BitVec 64 → Nat → SepProp) (spF : BitVec 64)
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

theorem speTag_nr {tag : Nat} (hle : tag ≤ 34) : IsNonReadyPollWord (speTagBaseWord + BitVec.ofNat 64 tag) := by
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

/-! ## 2. V5 `ElimBupd` / `ElimUninit` Instances & Shared Return Epilogues (`b400`, `b373`, `b364`, `b362`, `b358`) -/

section Epilogues

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}

local instance rd_elimBupd_blk400 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 400 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 800, [])] .w128 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk373 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 373 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 1440, [])] .w128 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk364 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 364 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 344, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimUninit_blk362 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimUninit (rdWpBlock pl ctx m pops sops ab retPost tailPost 362 args) :=
  rd_wpBlock_elimUninit_of_pures_load [(.allocaAddr 0 688, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk362 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 362 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 688, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk326 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 326 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 1232, []), (.allocaAddr 0 1260, [])] .w32 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk309 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 309 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 1544, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimUninit_blk309 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimUninit (rdWpBlock pl ctx m pops sops ab retPost tailPost 309 args) :=
  rd_wpBlock_elimUninit_of_pures_load [(.allocaAddr 0 1544, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk60 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 60 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 336, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk58 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 58 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.const .w32 48#32, []), (.zext .w32 .w64, [0]), (.allocaAddr 0 1536, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimUninit_blk58 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimUninit (rdWpBlock pl ctx m pops sops ab retPost tailPost 58 args) :=
  rd_wpBlock_elimUninit_of_pures_load [(.const .w32 48#32, []), (.zext .w32 .w64, [0]), (.allocaAddr 0 1536, [])] .w64 0 _ (by rfl) (by rfl)

omit [SepPersistent ctx] in
/-- Shared `b400 -> b401` epilogue: writes `w0` + `bs40` (48 bytes) into `sretPtr` and reclaims `ab 0`. -/
theorem dec_exit_b400_v5 {sretPtr w0 wLo wHi : BitVec 64} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} {bs40 : List (BitVec 8)} {Frame Out : SepProp}
    (hbs40 : bs40.length = 40)
    (hw32 : bvInsertBits 8 24 (wLo.truncate 32) (wHi.truncate 32) = word32OfBytesLE bs40 0)
    (hret : (|==> (ptsToUninit (ab 0) 3744 ∗ Out)) ⊢ retPost [])
    (hwand : ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40 ∗ Frame ⊢ Out) :
    (ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 800 ∗ Words36At (ab 0 + 800#64) (bs40.drop 4) ∗
      ptsToUninit (ab 0 + 836#64) 2908 ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 400
        [.int .w64 wHi, .int .w64 sretPtr, .int .w64 wLo, .int .w64 w0] := by
  have hs_sp := ptsToUninit_eq_segments (base := sretPtr) [8, 4, 16, 16, 4] (by decide)
  dsimp only [UninitSegments, listNatSum] at hs_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs_sp
  rw [hs_sp]; dsimp only [Words36At]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  ipm enter as [hu0, hu8, hu12, hu28, hu44, hua0, h800, h816, h832, hua836, hfr]
  v5_ipm_do prog_steps_block
  v5_ipm_do (prog_enter; dsimp only [wpOps]; prog_term)
  ipm exit; refine Entails.trans (sepConj_elim_right _ _) ?_
  refine Entails.trans ?_ hret
  have h40 : (ptsToU32 (sretPtr + 8#64) .full (word32OfBytesLE bs40 0) ∗
      ptsToU128 (sretPtr + 12#64) .full (word128OfBytesLE (bs40.drop 4) 0) ∗
      ptsToU128 (sretPtr + 28#64) .full (word128OfBytesLE ((bs40.drop 4).drop 16) 0) ∗
      ptsToU32 (sretPtr + 44#64) .full (word32OfBytesLE ((bs40.drop 4).drop 32) 0)) =
      ptsTo (sretPtr + 8#64) .full bs40 := by
    rw [ptsTo_40_eq_u32_words36 (sretPtr + 8#64) hbs40]; dsimp only [Words36At]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hmerge := ptsToUninit_eq_segments (base := ab 0) [800, 36, 2908] (by decide)
  dsimp only [UninitSegments, listNatSum] at hmerge; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmerge
  have hforg : (ptsToU128 (ab 0 + 800#64) .full (word128OfBytesLE (bs40.drop 4) 0) ∗
      ptsToU128 (ab 0 + 816#64) .full (word128OfBytesLE ((bs40.drop 4).drop 16) 0) ∗
      ptsToU32 (ab 0 + 832#64) .full (word32OfBytesLE ((bs40.drop 4).drop 32) 0)) ⊢
      |==> ptsToUninit (ab 0 + 800#64) 36 := by
    have heq : (ptsToU128 (ab 0 + 800#64) .full (word128OfBytesLE (bs40.drop 4) 0) ∗
        ptsToU128 (ab 0 + 816#64) .full (word128OfBytesLE ((bs40.drop 4).drop 16) 0) ∗
        ptsToU32 (ab 0 + 832#64) .full (word32OfBytesLE ((bs40.drop 4).drop 32) 0)) =
        Words36At (ab 0 + 800#64) (bs40.drop 4) := by
      dsimp only [Words36At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [heq]; exact bupd_words36_to_uninit (ab 0 + 800#64) (by simp [hbs40])
  dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128] at *; simp only [↓reduceDIte, hw32]
  refine Entails.trans ?_ (bupd_mono (sepConj_mono (Entails.of_eq hmerge.symm) hwand))
  refine Entails.trans (by dsimp only [ptsToU64, ptsToU32, ptsToU128]; sep_perm)
    (Entails.trans (sepConj_mono_left _ hforg)
      (Entails.trans (bupd_frame_r _ _) (bupd_mono (by rw [← h40]; dsimp only [ptsToU64, ptsToU32, ptsToU128]; sep_perm))))

omit [SepPersistent ctx] in
/-- Shared `b373 -> b400 -> b401` epilogue for non-Pending results (`w0 ≠ -3`). -/
theorem dec_exit_b373_v5 {sretPtr w0 wLo wHi : BitVec 64} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} {bs40 : List (BitVec 8)} {Frame Out : SepProp}
    (hbs40 : bs40.length = 40) (hw0_ne3 : w0 ≠ -3#64)
    (hw32 : bvInsertBits 8 24 (wLo.truncate 32) (wHi.truncate 32) = word32OfBytesLE bs40 0)
    (hret : (|==> (ptsToUninit (ab 0) 3744 ∗ Out)) ⊢ retPost [])
    (hwand : ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40 ∗ Frame ⊢ Out) :
    (ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 1440 ∗ Words36At (ab 0 + 1440#64) (bs40.drop 4) ∗
      ptsToUninit (ab 0 + 1476#64) 2268 ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 373
        [.int .w64 wHi, .int .w64 sretPtr, .int .w64 wLo, .int .w64 w0] := by
  have hsp := ptsToUninit_eq_segments (base := ab 0) [800, 16, 16, 4, 604] (by decide)
  dsimp only [UninitSegments, listNatSum] at hsp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp
  rw [hsp]; dsimp only [Words36At]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  ipm enter as [hsr, hua0, hu800, hu816, hu832, hu836, h1440, h1456, h1472, hu1476, hfr]
  v5_ipm_do prog_steps_block
  refine rd_ipm_ite_true (by simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; intro h; exact hw0_ne3 (by bv_omega)) ?_
  ipm exit; refine Entails.trans (sepConj_elim_right _ _) ?_
  refine Entails.trans ?_ rd_bupd_elim
  refine Entails.trans ?_ (bupd_mono (dec_exit_b400_v5 hbs40 hw32 hret hwand))
  have hm := ptsToUninit_eq_segments (base := ab 0 + 836#64) [604, 36, 2268] (by decide)
  dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
  have htr : ((word32OfBytesLE ((bs40.drop 4).drop 32) 0).zeroExtend 64).truncate 32 =
      word32OfBytesLE ((bs40.drop 4).drop 32) 0 := by bv_omega
  have hforg : (ptsToU128 (ab 0 + 1440#64) .full (word128OfBytesLE (bs40.drop 4) 0) ∗
      ptsToU128 (ab 0 + 1456#64) .full (word128OfBytesLE ((bs40.drop 4).drop 16) 0) ∗
      ptsToU32 (ab 0 + 1472#64) .full (word32OfBytesLE ((bs40.drop 4).drop 32) 0)) ⊢
      |==> ptsToUninit (ab 0 + 1440#64) 36 := by
    have heq : (ptsToU128 (ab 0 + 1440#64) .full (word128OfBytesLE (bs40.drop 4) 0) ∗
        ptsToU128 (ab 0 + 1456#64) .full (word128OfBytesLE ((bs40.drop 4).drop 16) 0) ∗
        ptsToU32 (ab 0 + 1472#64) .full (word32OfBytesLE ((bs40.drop 4).drop 32) 0)) =
        Words36At (ab 0 + 1440#64) (bs40.drop 4) := by
      dsimp only [Words36At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [heq]; exact bupd_words36_to_uninit (ab 0 + 1440#64) (by simp [hbs40])
  dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128] at *; simp only [↓reduceDIte]
  refine Entails.trans (by dsimp only [ptsToU128, ptsToU32]; sep_perm)
    (Entails.trans (sepConj_mono_left _ hforg)
      (Entails.trans (bupd_frame_r _ _)
        (bupd_mono (by rw [hm]; dsimp only [Words36At, ptsToU128, ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm))))

/-- Shared `b364..b372 -> b373` epilogue: drops `SessionRecord` (`prev = []`, `curr`) and exits via `b373`. -/
theorem dec_drop_record_err_b364_v5 {F : ShaCompress} {K : MlKem} {abortEnv abortPre : SepProp}
    (E : RdEnv (ctx := ctx) m F K pops sops abortEnv abortPre)
    {sp0 sretPtr smPtr remotePtr localPtr sessPtr idPtr w0 wLo wHi : BitVec 64}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {pa sa : Nat} {curr : Option ProtoSessionData} {bs40 : List (BitVec 8)} {Frame Out : SepProp}
    (_hab : RdHab sp0 ab) (hbs40 : bs40.length = 40) (hw0_ne3 : w0 ≠ -3#64)
    (hw32 : bvInsertBits 8 24 (wLo.truncate 32) (wHi.truncate 32) = word32OfBytesLE bs40 0)
    (hret : (|==> (ptsToUninit (ab 0) 3744 ∗ Out)) ⊢ retPost [])
    (hwand : ∀ pa' sa', pa ≤ pa' → sa ≤ sa' →
      ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40 ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    (ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 192 ∗
      DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
      RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
      OptSessionStructureOwn m.Block (ab 0 + 344#64) .full curr ∗
      ptsToUninit (ab 0 + 688#64) 80 ∗ DecWakerCtx (ab 0) pl ∗ ptsToUninit (ab 0 + 792#64) 648 ∗
      Words36At (ab 0 + 1440#64) (bs40.drop 4) ∗ ptsToUninit (ab 0 + 1476#64) 2268 ∗
      m.Heap pa sa ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 364
        [.int .w64 wHi, .int .w64 sretPtr, .int .w64 wLo, .int .w64 w0, .int .w64 (ab 0 + 192#64)] := by
  -- Continuation from `b366` once `curr` is dropped to `ptsToUninit (ab 0 + 344#64) 344`
  have hb366 : ∀ pa1 sa1, pa ≤ pa1 → sa ≤ sa1 →
      (ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 192 ∗
        DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
        ptsToUninit (ab 0 + 344#64) 344 ∗ ptsToUninit (ab 0 + 688#64) 80 ∗
        DecWakerCtx (ab 0) pl ∗ ptsToUninit (ab 0 + 792#64) 648 ∗
        Words36At (ab 0 + 1440#64) (bs40.drop 4) ∗ ptsToUninit (ab 0 + 1476#64) 2268 ∗
        m.Heap pa1 sa1 ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 366
        [.int .w64 wHi, .int .w64 sretPtr, .int .w64 wLo, .int .w64 w0] := by
    intro pa1 sa1 hpa1 hsa1
    dsimp only [RustVecVecU8Own, RustVecU8SliceOwn]; simp only [List.length_nil]
    ipm enter as [hsr, hu0, harg, ⟨pure pc, pure pb, pure hp, hcap, hbuf, hlen, hrest⟩,
      hu344, hu688, hwk, hu792, hw36, hu1476, hhp, hfr]
    rcases hp with ⟨_, _, hpc63, h24_63, hpbNe, hpbAl, hpbBnd⟩
    ipm have hbuf consuming [hbuf] by Entails.of_eq (by rw [ab_add (ab 0) (a := 320) (b := 8) (c := 328) rfl] : ptsToU64 (ab 0 + 320#64 + 8#64) .full pb = ptsToU64 (ab 0 + 328#64) .full pb)
    ipm have hlen consuming [hlen] by Entails.of_eq (by rw [ab_add (ab 0) (a := 320) (b := 16) (c := 336) rfl] : ptsToU64 (ab 0 + 320#64 + 16#64) .full (BitVec.ofNat 64 0) = ptsToU64 (ab 0 + 336#64) .full 0#64)
    v5_ipm_do prog_steps_block
    -- `len = 0` -> `b366` jumps directly to `b371`
    v5_ipm_do prog_steps_block
    by_cases hpc0 : pc = 0
    · subst hpc0
      refine rd_ipm_ite_true (by decide) ?_
      ipm exit; refine Entails.trans (sepConj_elim_right _ _) ?_
      refine Entails.trans ?_ rd_bupd_elim
      refine Entails.trans ?_ (bupd_mono (dec_exit_b373_v5 hbs40 hw0_ne3 hw32 hret (hwand pa1 sa1 hpa1 hsa1)))
      have hm1 := ptsToUninit_eq_segments (base := ab 0 + 320#64) [24, 344, 80] (by decide)
      have hm2 := ptsToUninit_eq_segments (base := ab 0) [800, 640] (by decide)
      have hm3 := ptsToUninit_eq_segments (base := ab 0 + 792#64) [8, 640] (by decide)
      dsimp only [UninitSegments, listNatSum] at hm1 hm2 hm3
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm1 hm2 hm3
      have hff : (ptsToUninit (ab 0) 192 ∗ DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
          (ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 0) ∗ ptsToU64 (ab 0 + 328#64) .full pb ∗ ptsToU64 (ab 0 + 336#64) .full 0#64) ∗
          ptsToUninit (ab 0 + 344#64) 344 ∗ ptsToUninit (ab 0 + 688#64) 80 ∗
          DecWakerCtx (ab 0) pl ∗ ptsToUninit (ab 0 + 792#64) 648) ⊢ |==> ptsToUninit (ab 0) 1440 := by
        rw [hm3, hm2]
        refine Entails.trans ?_ (Entails.of_eq (bupd_trans _))
        refine Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
          (Entails.trans (sepConj_mono_left _ (bupd_forget_u64_3 (ab 0 + 320#64) (BitVec.ofNat 64 0) pb 0#64))
            (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
        refine Entails.trans (by rw [hm1]; sep_perm)
          (Entails.trans (sepConj_mono_left _ (bupd_forget_decArgWaker (ab 0) smPtr remotePtr localPtr sessPtr idPtr pl))
            (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
      refine Entails.trans (by simp only [↓reduceIte, sepConj_emp]; sep_perm)
        (Entails.trans (sepConj_mono_left _ hff) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
    · refine rd_ipm_ite_false (fun hz => hpc0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp hz))) ?_
      v5_ipm_do (prog_enter; repeat prog_pure)
      ipm have hrest consuming [hrest] by Entails.of_eq (by simp only [hpc0, ↓reduceIte, emp_sepConj, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero] : (if pc = 0 then emp else emp ∗ (if True then ptsToUninit (pb + BitVec.ofNat 64 (24 * 0)) (24 * (pc - 0)) ∗ m.Block pb (24 * pc) else emp)) = (ptsToUninit pb (24 * pc) ∗ m.Block pb (24 * pc)))
      ipm have [hpbU, hpbBlk] consuming [hrest] by Entails.rfl
      rd_exec 1, 4, 3, 0, (dealloc_no_refund_in_hrm_ctx m pb (24 * pc) pa1 sa1 E.hpl E.hs.runtimeCtx E.hm),
          freeBlockNoRefundSpec, [hpbU, hpbBlk, hhp] by
        ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, hpbNe⟩
        ipm frame
      ipm intro hhp2
      v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
      ipm exit; refine Entails.trans (sepConj_elim_right _ _) ?_
      refine Entails.trans ?_ rd_bupd_elim
      refine Entails.trans ?_ (bupd_mono (dec_exit_b373_v5 hbs40 hw0_ne3 hw32 hret (hwand pa1 sa1 hpa1 hsa1)))
      have hm1 := ptsToUninit_eq_segments (base := ab 0 + 320#64) [24, 344, 80] (by decide)
      have hm2 := ptsToUninit_eq_segments (base := ab 0) [800, 640] (by decide)
      have hm3 := ptsToUninit_eq_segments (base := ab 0 + 792#64) [8, 640] (by decide)
      dsimp only [UninitSegments, listNatSum] at hm1 hm2 hm3
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm1 hm2 hm3
      have hff : (ptsToUninit (ab 0) 192 ∗ DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
          (ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 pc) ∗ ptsToU64 (ab 0 + 328#64) .full pb ∗ ptsToU64 (ab 0 + 336#64) .full 0#64) ∗
          ptsToUninit (ab 0 + 344#64) 344 ∗ ptsToUninit (ab 0 + 688#64) 80 ∗
          DecWakerCtx (ab 0) pl ∗ ptsToUninit (ab 0 + 792#64) 648) ⊢ |==> ptsToUninit (ab 0) 1440 := by
        rw [hm3, hm2]
        refine Entails.trans ?_ (Entails.of_eq (bupd_trans _))
        refine Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
          (Entails.trans (sepConj_mono_left _ (bupd_forget_u64_3 (ab 0 + 320#64) (BitVec.ofNat 64 pc) pb 0#64))
            (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
        refine Entails.trans (by rw [hm1]; sep_perm)
          (Entails.trans (sepConj_mono_left _ (bupd_forget_decArgWaker (ab 0) smPtr remotePtr localPtr sessPtr idPtr pl))
            (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left _ hff) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
  -- Dispatch on `curr` at `b364`
  cases curr with
  | none =>
    dsimp only [OptSessionStructureOwn]
    ipm enter as [hsr, hu0, harg, hprev, ⟨pure t, pure ht, hw0c, htc⟩, hu688, hwk, hu792, hw36, hu1476, hhp, hfr]
    v5_ipm_do prog_steps_block
    refine rd_ipm_ite_true (by decide) ?_
    ipm exit; refine Entails.trans (sepConj_elim_right _ _) ?_
    have hforg_curr : (ptsToU64 (ab 0 + 344#64) .full vecNoneNicheWord ∗ ptsTo (ab 0 + 344#64 + 8#64) .full t) ⊢
        |==> ptsToUninit (ab 0 + 344#64) 344 := by
      have hm := ptsToUninit_eq_segments (base := ab 0 + 344#64) [8, 336] (by decide)
      dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
      rw [hm]; refine Entails.trans ?_ (bupd_pair (bupd_u64_to_uninit (ab 0 + 344#64) vecNoneNicheWord)
        (stackFrame_ptsTo_to_uninit_len (addr := ab 0 + 352#64) (bs := t) (len := 336) ht.2))
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    have h366B : AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 366 [.int .w64 wHi, .int .w64 sretPtr, .int .w64 wLo, .int .w64 w0]) :=
      rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 328, [])] .w64 0 _ (by rfl) (by rfl)
    refine Entails.trans ?_ (rd_bupd_elim (h := h366B))
    refine Entails.trans ?_ (bupd_mono (hb366 pa sa (Nat.le_refl _) (Nat.le_refl _)))
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ hforg_curr) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
  | some sd =>
    dsimp only [OptSessionStructureOwn]
    ipm enter as [hsr, hu0, harg, hprev, hsd, hu688, hwk, hu792, hw36, hu1476, hhp, hfr]
    ipm have ⟨pure capC, pure restC, pure hcapC, hcapPts, hrestC, hsdBack⟩ consuming [hsd] by
      sessionStructure_peek_cap (ab 0 + 344#64) sd
    v5_ipm_do prog_steps_block
    refine rd_ipm_ite_false (fun hz => ss_cap_ne_neg1 hcapC (by have := beq_iff_eq.mp hz; bv_omega)) ?_
    ipm have hsd consuming [hcapPts, hrestC, hsdBack] by sepImp_apply2
    v5_ipm_do (prog_enter; repeat prog_pure)
    rd_exec 25, 11, 1, 0, (drop_glue_session_structure_rd_ok m (ab 0 + 344#64) sd pa sa E.hpl E.hctx E.hs.runtimeCtx E.hm),
        dropGlueSessionStructureSpec, [hsd, hhp] by
      ipm goal split left []; · ipm goal pure; bv_omega
      ipm frame
    ipm intro [hu344, hhp1]
    rd_step_ops
    ipm exit; refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans ?_ (hb366 pa sa (Nat.le_refl _) (Nat.le_refl _))
    sep_perm

/-- Shared `b362..b363 -> b364` epilogue: drops plaintext `Vec<u8>` at `ab 0 + 688#64` then `SessionRecord`. -/
theorem dec_drop_pt_and_record_err_b362_v5 {F : ShaCompress} {K : MlKem} {abortEnv abortPre : SepProp}
    (E : RdEnv (ctx := ctx) m F K pops sops abortEnv abortPre)
    {sp0 sretPtr smPtr remotePtr localPtr sessPtr idPtr w0 wLo wHi : BitVec 64}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {pa sa : Nat} {pt : List (BitVec 8)} {curr : Option ProtoSessionData} {bs40 : List (BitVec 8)}
    {Frame Out : SepProp}
    (hab : RdHab sp0 ab) (hbs40 : bs40.length = 40) (hw0_ne3 : w0 ≠ -3#64)
    (hw32 : bvInsertBits 8 24 (wLo.truncate 32) (wHi.truncate 32) = word32OfBytesLE bs40 0)
    (hret : (|==> (ptsToUninit (ab 0) 3744 ∗ Out)) ⊢ retPost [])
    (hwand : ∀ pa' sa', pa ≤ pa' → sa ≤ sa' →
      ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40 ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    (ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 192 ∗
      DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
      RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
      OptSessionStructureOwn m.Block (ab 0 + 344#64) .full curr ∗
      RustVecU8Own m.Block (ab 0 + 688#64) .full pt ∗
      ptsToUninit (ab 0 + 712#64) 56 ∗ DecWakerCtx (ab 0) pl ∗ ptsToUninit (ab 0 + 792#64) 648 ∗
      Words36At (ab 0 + 1440#64) (bs40.drop 4) ∗ ptsToUninit (ab 0 + 1476#64) 2268 ∗
      m.Heap pa sa ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 362
        [.int .w64 wHi, .int .w64 sretPtr, .int .w64 wLo, .int .w64 w0, .int .w64 (ab 0 + 192#64)] := by
  dsimp only [RustVecU8Own]
  ipm enter as [hsr, hu0, harg, hprev, hcurr, ⟨pure cap, pure buf, pure hvp, hcap, hbuf, hlen, hdata⟩,
    hu712, hwk, hu792, hw36, hu1476, hhp, hfr]
  rcases hvp with ⟨_, hle, hc63, hbufNe, hbufBnd⟩
  ipm have hbuf consuming [hbuf] by Entails.of_eq (by rw [ab_add (ab 0) (a := 688) (b := 8) (c := 696) rfl] : ptsToU64 (ab 0 + 688#64 + 8#64) .full buf = ptsToU64 (ab 0 + 696#64) .full buf)
  ipm have hlen consuming [hlen] by Entails.of_eq (by rw [ab_add (ab 0) (a := 688) (b := 16) (c := 704) rfl] : ptsToU64 (ab 0 + 688#64 + 16#64) .full (BitVec.ofNat 64 pt.length) = ptsToU64 (ab 0 + 704#64) .full (BitVec.ofNat 64 pt.length))
  v5_ipm_do prog_steps_block
  by_cases hc0 : cap = 0
  · subst hc0
    refine rd_ipm_ite_true (by decide) ?_
    ipm exit; refine Entails.trans (sepConj_elim_right _ _) ?_
    simp only [↓reduceIte, sepConj_emp]
    refine Entails.trans ?_ rd_bupd_elim
    refine Entails.trans ?_ (bupd_mono (dec_drop_record_err_b364_v5 E
      (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (curr := curr)
      hab hbs40 hw0_ne3 hw32 hret hwand))
    have hforg688 : (ptsToU64 (ab 0 + 688#64) .full 0#64 ∗
        ptsToU64 (ab 0 + 696#64) .full buf ∗ ptsToU64 (ab 0 + 704#64) .full (BitVec.ofNat 64 pt.length) ∗
        ptsToUninit (ab 0 + 712#64) 56) ⊢ |==> ptsToUninit (ab 0 + 688#64) 80 := by
      have hm := ptsToUninit_eq_segments (base := ab 0 + 688#64) [24, 56] (by decide)
      dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
      rw [hm]; refine Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
        (Entails.trans (sepConj_mono_left _ (bupd_forget_u64_3 (ab 0 + 688#64) 0#64 buf (BitVec.ofNat 64 pt.length)))
          (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ hforg688) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
  · refine rd_ipm_ite_false (fun hz => hc0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp hz))) ?_
    ipm have hdata consuming [hdata] by Entails.of_eq (by simp only [hc0, ↓reduceIte] : (if cap = 0 then emp else ptsTo buf .full pt ∗ (if Dfrac.full = Dfrac.full then ptsToUninit (buf + BitVec.ofNat 64 pt.length) (cap - pt.length) ∗ m.Block buf cap else emp)) = (ptsTo buf .full pt ∗ ptsToUninit (buf + BitVec.ofNat 64 pt.length) (cap - pt.length) ∗ m.Block buf cap))
    ipm have [hptBytes, hptTail, hptBlk] consuming [hdata] by Entails.rfl
    ipm exit; refine Entails.trans (sepConj_elim_right _ _) ?_
    have hmergeBuf : ptsTo buf .full pt ∗ ptsToUninit (buf + BitVec.ofNat 64 pt.length) (cap - pt.length) ⊢ |==> ptsToUninit buf cap := by
      have hm := (ptsToUninit_add (addr := buf) (m := pt.length) (n := cap - pt.length) (by omega)).symm
      rw [show pt.length + (cap - pt.length) = cap by omega] at hm
      refine Entails.trans ?_ (bupd_mono (Entails.of_eq hm))
      refine Entails.trans ?_ (bupd_frame_r _ _)
      exact sepConj_mono_left _ (stackFrame_ptsTo_to_uninit_len rfl)
    have h363Bupd : AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 363
        [.int .w64 (BitVec.ofNat 64 cap), .int .w64 wHi, .int .w64 sretPtr, .int .w64 wLo,
         .int .w64 w0, .int .w64 (ab 0 + 192#64)]) :=
      rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 696, [])] .w64 0 _ (by rfl) (by rfl)
    refine Entails.trans ?_ (rd_bupd_elim (h := h363Bupd))
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo buf .full pt ∗ ptsToUninit (buf + BitVec.ofNat 64 pt.length) (cap - pt.length)) ∗
      (ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 192 ∗
        DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
        OptSessionStructureOwn m.Block (ab 0 + 344#64) .full curr ∗
        ptsToU64 (ab 0 + 688#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 696#64) .full buf ∗
        ptsToU64 (ab 0 + 704#64) .full (BitVec.ofNat 64 pt.length) ∗
        m.Block buf cap ∗ ptsToUninit (ab 0 + 712#64) 56 ∗
        DecWakerCtx (ab 0) pl ∗ ptsToUninit (ab 0 + 792#64) 648 ∗
        Words36At (ab 0 + 1440#64) (bs40.drop 4) ∗ ptsToUninit (ab 0 + 1476#64) 2268 ∗
        m.Heap pa sa ∗ Frame))
      (Entails.trans (sepConj_mono_left _ hmergeBuf) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
    ipm enter as [hptU, hsr, hu0, harg, hprev, hcurr, hcap, hbuf, hlen, hptBlk, hu712, hwk, hu792, hw36, hu1476, hhp, hfr]
    v5_ipm_do (prog_enter; repeat (first | prog_pure | prog_load))
    rd_exec 1, 4, 3, 0, (dealloc_no_refund_in_hrm_ctx m buf cap pa sa E.hpl E.hs.runtimeCtx E.hm),
        freeBlockNoRefundSpec, [hptU, hptBlk, hhp] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, hbufNe⟩
      ipm frame
    ipm intro hhp1
    v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
    ipm exit; refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans ?_ rd_bupd_elim
    refine Entails.trans ?_ (bupd_mono (dec_drop_record_err_b364_v5 E
      (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (curr := curr)
      hab hbs40 hw0_ne3 hw32 hret hwand))
    have hforg688 : (ptsToU64 (ab 0 + 688#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 696#64) .full buf ∗ ptsToU64 (ab 0 + 704#64) .full (BitVec.ofNat 64 pt.length) ∗
        ptsToUninit (ab 0 + 712#64) 56) ⊢ |==> ptsToUninit (ab 0 + 688#64) 80 := by
      have hm := ptsToUninit_eq_segments (base := ab 0 + 688#64) [24, 56] (by decide)
      dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
      rw [hm]; refine Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
        (Entails.trans (sepConj_mono_left _ (bupd_forget_u64_3 (ab 0 + 688#64) (BitVec.ofNat 64 cap) buf (BitVec.ofNat 64 pt.length)))
          (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ hforg688) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))

private theorem leBytes128_word128OfBytesLE_take (bs : List (BitVec 8)) (h : 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]

set_option maxHeartbeats 400000 in
/-- Untrusted-identity error path `b358 -> b361 -> b362` (under `MaxLogOffCtx`, skipping `b359..b360`). -/
theorem dec_untrusted_err_b358_v5 {F : ShaCompress} {K : MlKem} {abortEnv abortPre : SepProp}
    (E : RdEnv (ctx := ctx) m F K pops sops abortEnv abortPre)
    {sp0 sretPtr smPtr remotePtr localPtr sessPtr idPtr p0 : BitVec 64}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {dqR : Dfrac} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {pa sa : Nat} {pt : List (BitVec 8)} {curr : Option ProtoSessionData}
    {Frame Out : SepProp}
    (hab : RdHab sp0 ab) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0)
    (hrName_le : rName.length ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ)
    (hpa : mallocPhysCost rName.length ≤ pa) (hsa : mallocSlotsCost rName.length ≤ sa)
    (hret : (|==> (ptsToUninit (ab 0) 3744 ∗ Out)) ⊢ retPost [])
    (hwand : ∀ pa' sa', pa - mallocPhysCost rName.length ≤ pa' → sa - mallocSlotsCost rName.length ≤ sa' →
      PollReadyVecResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 192 ∗
      DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
      RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
      OptSessionStructureOwn m.Block (ab 0 + 344#64) .full curr ∗
      RustVecU8Own m.Block (ab 0 + 688#64) .full pt ∗
      ptsToUninit (ab 0 + 712#64) 56 ∗ DecWakerCtx (ab 0) pl ∗ ptsToUninit (ab 0 + 792#64) 2952 ∗
      CliAddressRef m.Block remotePtr dqR rName rDev ∗ m.Heap pa sa ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 358
        [.int .w64 p0, .int .w64 sretPtr, .int .w64 (ab 0 + 192#64)] := by
  have hlog : ctx ⊢ ptsToU64 (rdSymAddr pl 9) .discarded 0#64 := by
    have h := E.hproto.maxLogOff; dsimp only [MaxLogOffCtx] at h
    rwa [rdSymAddr_9]
  have h358U : AtomSep.IPM.ElimUninit (rdWpBlock pl ctx m pops sops ab retPost tailPost 358
      [.int .w64 p0, .int .w64 sretPtr, .int .w64 (ab 0 + 192#64)]) :=
    rd_wpBlock_elimUninit_of_pures_load
      [(.symAddr 9 0, []), (.const .w64 18446744073709547520#64, []), (.bin .and .w64, [1, 0]),
       (.symAddr 9 0, []), (.const .w64 4095#64, []), (.bin .and .w64, [1, 0]), (.bin .add .w64, [3, 0])]
      .w64 0 _ (by rfl) (by rfl)
  have hsp792 := ptsToUninit_eq_segments (base := ab 0 + 792#64) [648, 36, 76, 24, 1, 7, 2160] (by decide)
  dsimp only [UninitSegments, listNatSum] at hsp792; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp792
  rw [hsp792]; simp only [sepConj_assoc]
  -- Materialize `ab 0 + 1440#64` (36 bytes) and `ab 0 + 1577#64` (7 bytes) upfront before entering `b358`
  refine Entails.trans ?_ (@rd_materialize_post (ab 0 + 1440#64) 36 _ h358U)
  refine Entails.trans (by sep_perm) (sepConj_mono_right _ (AtomSep.sepForall_intro fun init36 => sepImp_intro ?_))
  refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left fun hinit36 => sepImp_intro ?_)
  refine Entails.trans ?_ (@rd_materialize_post (ab 0 + 1577#64) 7 _ h358U)
  refine Entails.trans (by sep_perm) (sepConj_mono_right _ (AtomSep.sepForall_intro fun tail7 => sepImp_intro ?_))
  refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left fun htail7 => sepImp_intro ?_)
  simp only [sepConj_assoc]
  ipm enter as [hctxP, hsr, hu0, harg, hprev, hcurr, hpt, hu712, hwk,
    hu792, hu1476, hu1552, hu1576, hu1584, hrem, hhp, hfr, hi36, ht7]
  ipm have [hctxP, hlogP] consuming [hctxP] by ctx_extract hlog
  -- `b358`: load `MAX_LOG_LEVEL_FILTER = 0`, branch to `b361`
  v5_ipm_do prog_steps_block
  -- `b361`: load `remotePtr` from `ab 0 + 264#64`, call `String::clone` into `ab 0 + 1552#64`
  ipm have [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15] consuming [harg] by
    Entails.of_eq (show DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr = _ from rfl)
  ipm have [pure hrem32, hremVec, hremDev] consuming [hrem] by
    Entails.of_eq (show CliAddressRef m.Block remotePtr dqR rName rDev = _ from rfl)
  v5_ipm_do (prog_enter; repeat (first | prog_pure | prog_load))
  have h1552_al : (ab 0 + 1552#64).toNat % 8 = 0 := ab0_align8 hab 1552 (by decide)
  have h1552_24 : (ab 0 + 1552#64).toNat + 24 ≤ 2 ^ 64 := ab0_bound hab 1552 24 (by decide)
  rd_sret 5, 8, 1, (string_clone_vec_ok m remotePtr (ab 0 + 1552#64) dqR rName pa sa E.hs.runtime E.hs.runtimeCtx E.hm),
      stringCloneVecSpec, [hremVec, hu1552, hhp] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, hrem_ne, hrem_al, ab0_ne_zero hab 1552 (by decide), h1552_al, h1552_24, hrName_le, hpa, hsa⟩
    ipm frame
  ipm intro ⟨pure pa1, pure sa1, pure hpa1s, hremVec', hclnVec, hhp1⟩
  rcases hpa1s with ⟨hpa1, hsa1⟩
  ipm have ⟨pure bs24, pure hbs24, hbs24Pts, hbs24Back⟩ consuming [hclnVec] by
    reloc_vecU8 m.Block .full rName (ab 0 + 1552#64) (sretPtr + 8#64) (by bv_omega)
  -- Split `bs24` into `u32 [1552]` + `u128 [1556]` + `4 bytes [1572]`
  have hbs24_sp : ptsTo (ab 0 + 1552#64) .full bs24 =
      (ptsToU32 (ab 0 + 1552#64) .full (word32OfBytesLE bs24 0) ∗
        ptsToU128 (ab 0 + 1556#64) .full (word128OfBytesLE (bs24.drop 4) 0) ∗
        ptsTo (ab 0 + 1572#64) .full (bs24.drop 20)) := by
    rw [split_ptsTo_word32 (ab 0 + 1552#64) (n := 20) hbs24,
        split_ptsTo_word128 (ab 0 + 1552#64 + 4#64) (n := 4) (by simp [hbs24])]
    simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  ipm have [h1552w, h1556w, h1572b] consuming [hbs24Pts] by Entails.of_eq hbs24_sp
  -- Step `load rDev`, `load [1552]`, `store rDev at [1576]`, `load [1556]` (stopping before `load [1568]`)
  v5_ipm_do (prog_pure_n 2; prog_load; prog_pure_n 2; prog_load; prog_pure_n 3; prog_store; prog_pure_n 7; prog_load)
  -- Now re-slice `[1552..1584]` (`bs32 := bs24 ++ (rDev :: tail7)`) so `[1568..1584]` is `ptsToU128 (ab 0 + 1568#64)`!
  let bs32 := bs24 ++ (rDev :: tail7)
  have hbs32_len : bs32.length = 32 := by dsimp only [bs32]; simp [hbs24, htail7]
  have h1552_repack : (ptsToU32 (ab 0 + 1552#64) .full (word32OfBytesLE bs24 0) ∗
      ptsToU128 (ab 0 + 1556#64) .full (word128OfBytesLE (bs24.drop 4) 0) ∗
      ptsTo (ab 0 + 1572#64) .full (bs24.drop 20) ∗
      ptsTo (ab 0 + 1576#64) .full (Val.encodeLE .w8 (.int .w8 rDev)) ∗
      ptsTo (ab 0 + 1577#64) .full tail7) =
      (ptsTo (ab 0 + 1552#64) .full (bs32.take 16) ∗
        ptsToU128 (ab 0 + 1568#64) .full (word128OfBytesLE (bs32.drop 16) 0)) := by
    dsimp only [Val.encodeLE, Val.asInt]
    have h1 : (ptsToU32 (ab 0 + 1552#64) .full (word32OfBytesLE bs24 0) ∗
        ptsToU128 (ab 0 + 1556#64) .full (word128OfBytesLE (bs24.drop 4) 0) ∗
        ptsTo (ab 0 + 1572#64) .full (bs24.drop 20)) = ptsTo (ab 0 + 1552#64) .full bs24 := hbs24_sp.symm
    have h2 : (ptsTo (ab 0 + 1576#64) .full [rDev] ∗ ptsTo (ab 0 + 1577#64) .full tail7) =
        ptsTo (ab 0 + 1576#64) .full (rDev :: tail7) := by
      simpa only [List.singleton_append, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using
        (ptsTo_append (addr := ab 0 + 1576#64) (bs1 := [rDev]) (bs2 := tail7) (by simp [htail7])).symm
    have h3 : (ptsTo (ab 0 + 1552#64) .full bs24 ∗ ptsTo (ab 0 + 1576#64) .full (rDev :: tail7)) =
        ptsTo (ab 0 + 1552#64) .full bs32 := by
      dsimp only [bs32]; rw [ptsTo_append (addr := ab 0 + 1552#64) (by simp [hbs24, htail7]), hbs24]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have h4 : ptsTo (ab 0 + 1552#64) .full bs32 =
        (ptsTo (ab 0 + 1552#64) .full (bs32.take 16) ∗
          ptsToU128 (ab 0 + 1568#64) .full (word128OfBytesLE (bs32.drop 16) 0)) := by
      conv_lhs => rw [← List.take_append_drop 16 bs32]
      rw [ptsTo_append (addr := ab 0 + 1552#64) (by simp [hbs32_len]),
          show (bs32.take 16).length = 16 by simp [hbs32_len],
          split_ptsTo_word128 (ab 0 + 1552#64 + 16#64) (n := 0) (by simp [hbs32_len]),
          show List.drop 16 (bs32.drop 16) = [] by simp [hbs32_len], AtomSep.ptsTo_nil, sepConj_emp]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    calc _ = (ptsToU32 (ab 0 + 1552#64) .full (word32OfBytesLE bs24 0) ∗
              ptsToU128 (ab 0 + 1556#64) .full (word128OfBytesLE (bs24.drop 4) 0) ∗
              ptsTo (ab 0 + 1572#64) .full (bs24.drop 20)) ∗
             (ptsTo (ab 0 + 1576#64) .full [rDev] ∗ ptsTo (ab 0 + 1577#64) .full tail7) := by sep_perm
      _ = ptsTo (ab 0 + 1552#64) .full bs24 ∗ ptsTo (ab 0 + 1576#64) .full (rDev :: tail7) := by rw [h1, h2]
      _ = ptsTo (ab 0 + 1552#64) .full bs32 := h3
      _ = _ := h4
  -- Split `init36` at `ab 0 + 1440#64` into `ptsToU128 [1440]` + `[1456..1476]` for the first `store .w128 [1440]`
  have hi36_sp1 : ptsTo (ab 0 + 1440#64) .full init36 =
      (ptsToU128 (ab 0 + 1440#64) .full (word128OfBytesLE init36 0) ∗ ptsTo (ab 0 + 1456#64) .full (init36.drop 16)) := by
    rw [split_ptsTo_word128 (ab 0 + 1440#64) (n := 20) hinit36]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ipm have [h1552t16, h1568w] consuming [h1552w, h1556w, h1572b, H, ht7] by Entails.of_eq h1552_repack
  ipm have [hi1440_16, hi1456_20] consuming [hi36] by Entails.of_eq hi36_sp1
  -- Step `load [1568]`, `store [1440]` (stopping before `store [1232 + 220]`)
  v5_ipm_do (prog_pure; prog_load; prog_pure_n 2; prog_store)
  -- Now re-slice `[1440..1476]` into `[12, u128@1452, 8]` so `store .w128 [1232 + 220 = 1452]` hits the middle 16 bytes!
  have h1440_re : (ptsTo (ab 0 + 1440#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bs24.drop 4) 0))) ∗
      ptsTo (ab 0 + 1456#64) .full (init36.drop 16)) =
      (ptsTo (ab 0 + 1440#64) .full ((bs24.drop 4).take 12) ∗
        ptsToU128 (ab 0 + 1452#64) .full (word128OfBytesLE (((bs24.drop 4).take 16).drop 12 ++ (init36.drop 16).take 12) 0) ∗
        ptsTo (ab 0 + 1468#64) .full (init36.drop 28)) := by
    dsimp only [Val.encodeLE, Val.as128]
    have hle16 : leBytes128 (word128OfBytesLE (bs24.drop 4) 0) = (bs24.drop 4).take 16 :=
      leBytes128_word128OfBytesLE_take (bs24.drop 4) (by simp [hbs24])
    rw [hle16]
    have ha : ptsTo (ab 0 + 1440#64) .full ((bs24.drop 4).take 16) =
        (ptsTo (ab 0 + 1440#64) .full ((bs24.drop 4).take 12) ∗
          ptsTo (ab 0 + 1452#64) .full (((bs24.drop 4).take 16).drop 12)) := by
      have ht : (bs24.drop 4).take 16 = (bs24.drop 4).take 12 ++ ((bs24.drop 4).take 16).drop 12 := by
        conv_lhs => rw [← List.take_append_drop 12 ((bs24.drop 4).take 16)]
        rw [List.take_take]; rfl
      conv_lhs => rw [ht]
      rw [ptsTo_append (addr := ab 0 + 1440#64) (by simp [hbs24]),
          show ((bs24.drop 4).take 12).length = 12 by simp [hbs24]]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hb : ptsTo (ab 0 + 1456#64) .full (init36.drop 16) =
        (ptsTo (ab 0 + 1456#64) .full ((init36.drop 16).take 12) ∗
          ptsTo (ab 0 + 1468#64) .full (init36.drop 28)) := by
      conv_lhs => rw [← List.take_append_drop 12 (init36.drop 16)]
      rw [ptsTo_append (addr := ab 0 + 1456#64) (by simp [hinit36]),
          show ((init36.drop 16).take 12).length = 12 by simp [hinit36], List.drop_drop]
      simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
    have hc : (ptsTo (ab 0 + 1452#64) .full (((bs24.drop 4).take 16).drop 12) ∗
        ptsTo (ab 0 + 1456#64) .full ((init36.drop 16).take 12)) =
        ptsToU128 (ab 0 + 1452#64) .full (word128OfBytesLE (((bs24.drop 4).take 16).drop 12 ++ (init36.drop 16).take 12) 0) := by
      have happ := ptsTo_append (addr := ab 0 + 1452#64) (dq := .full)
        (bs1 := ((bs24.drop 4).take 16).drop 12) (bs2 := (init36.drop 16).take 12) (by simp [hbs24, hinit36])
      rw [show (((bs24.drop 4).take 16).drop 12).length = 4 by simp [hbs24]] at happ
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at happ
      rw [← happ, split_ptsTo_word128 (ab 0 + 1452#64) (n := 0) (by simp [hbs24, hinit36]),
          show List.drop 16 (((bs24.drop 4).take 16).drop 12 ++ (init36.drop 16).take 12) = [] by simp [hbs24, hinit36],
          AtomSep.ptsTo_nil, sepConj_emp]
    rw [ha, hb, sepConj_assoc, ← sepConj_assoc (ptsTo (ab 0 + 1452#64) _ _), hc]
  ipm have [h1440_12, h1452_16, h1468_8] consuming [H, hi1456_20] by Entails.of_eq h1440_re
  ipm have h1452_16 consuming [h1452_16] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1232) (b := 220) (c := 1452) rfl] : ptsToU128 (ab 0 + 1452#64) .full _ = ptsToU128 (ab 0 + 1232#64 + 220#64) .full _)
  -- Finish `b361` (`store [1452]` and jump to `b362`)
  rd_step_ops
  ipm have harg consuming [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15] by
    Entails.of_eq (show _ = DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr from rfl)
  ipm have hrem consuming [hremVec', hremDev] by
    (pure_sepConj_intro_left hrem32 Entails.rfl :
      RustVecU8Own m.Block remotePtr dqR rName ∗ ptsToU8 (remotePtr + 24#64) dqR rDev ⊢
      CliAddressRef m.Block remotePtr dqR rName rDev)
  ipm exit; refine Entails.trans (sepConj_elim_right _ _) ?_
  dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128] at *
  -- Assemble `bs40 := bs24 ++ (rDev :: tail7 ++ init36.drop 28)` and `Words36At (ab 0 + 1440#64) (bs40.drop 4)`
  let tail16 : List (BitVec 8) := rDev :: (tail7 ++ init36.drop 28)
  let bs40 : List (BitVec 8) := bs24 ++ tail16
  have htail16 : tail16.length = 16 := by dsimp only [tail16]; simp [htail7, hinit36]
  have hbs40 : bs40.length = 40 := by dsimp only [bs40]; simp [hbs24, htail16]
  have hw0_eq : (9223372036854775814#64 : BitVec 64) + 6#64 = speTagBaseWord + 12#64 := by decide
  rw [hw0_eq]
  have hw32_eq : word32OfBytesLE bs40 0 = word32OfBytesLE bs24 0 := by
    dsimp only [bs40]
    match bs24, hbs24 with
    | _ :: _ :: _ :: _ :: _, _ => rfl
  have h1440_w36 : (ptsTo (ab 0 + 1440#64) .full ((bs24.drop 4).take 12) ∗
      ptsTo (ab 0 + 1232#64 + 220#64) .full (leBytes128 (word128OfBytesLE (bs32.drop 16) 0)) ∗
      ptsTo (ab 0 + 1468#64) .full (init36.drop 28)) = Words36At (ab 0 + 1440#64) (bs40.drop 4) := by
    rw [ab_add (ab 0) (a := 1232) (b := 220) (c := 1452) rfl, ← ptsTo_eq_words36 (ab 0 + 1440#64) (by simp [hbs40])]
    have hle16b : leBytes128 (word128OfBytesLE (bs32.drop 16) 0) = bs32.drop 16 := by
      have := leBytes128_word128OfBytesLE_take (bs32.drop 16) (by simp [hbs32_len])
      rwa [show (bs32.drop 16).take 16 = bs32.drop 16 by rw [List.take_of_length_le (by simp [hbs32_len])]] at this
    rw [hle16b]
    have hcat : ((bs24.drop 4).take 12) ++ (bs32.drop 16) ++ (init36.drop 28) = bs40.drop 4 := by
      dsimp only [bs32, bs40, tail16]
      rw [List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
      have h1 : bs24.drop 4 = (bs24.drop 4).take 12 ++ bs24.drop 16 := by
        conv_lhs => rw [← List.take_append_drop 12 (bs24.drop 4)]
        rw [List.drop_drop]
      rw [h1, List.take_append_of_le_length (by simp [hbs24]), List.take_take]
      simp only [Nat.min_self, List.append_assoc, List.cons_append]
    rw [← hcat, List.append_assoc, ptsTo_append (addr := ab 0 + 1440#64) (by simp [hbs24, hbs32_len, hinit36]),
        show ((bs24.drop 4).take 12).length = 12 by simp [hbs24],
        ptsTo_append (addr := ab 0 + 1440#64 + 12#64) (by simp [hbs32_len, hinit36]),
        show (bs32.drop 16).length = 16 by simp [hbs32_len]]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Forget `[1552..1584]` (`bs32.take 16` + `bs32.drop 16`) back to `ptsToUninit (ab 0 + 1552#64) 32` via `|==>`
  have hforg1552 : (ptsTo (ab 0 + 1552#64) .full (bs32.take 16) ∗
      ptsToU128 (ab 0 + 1568#64) .full (word128OfBytesLE (bs32.drop 16) 0)) ⊢ |==> ptsToUninit (ab 0 + 1552#64) 32 := by
    have hm := ptsToUninit_eq_segments (base := ab 0 + 1552#64) [16, 16] (by decide)
    dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
    rw [hm]; exact bupd_pair (stackFrame_ptsTo_to_uninit_len (by simp [hbs32_len])) (bupd_u128_to_uninit _ _)
  have hm1476 := ptsToUninit_eq_segments (base := ab 0 + 1476#64) [76, 32, 2160] (by decide)
  dsimp only [UninitSegments, listNatSum] at hm1476; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm1476
  refine Entails.trans ?_ rd_bupd_elim
  refine Entails.trans ?_ (bupd_mono (dec_drop_pt_and_record_err_b362_v5 E
    (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
    (pa := pa1) (sa := sa1) (curr := curr) (pt := pt) hab hbs40 (by decide)
    (by rw [hw32_eq,
            show BitVec.truncate 32 (BitVec.zeroExtend 64 (word32OfBytesLE bs24 0)) = word32OfBytesLE bs24 0 by bv_omega,
            show BitVec.truncate 32 (BitVec.zeroExtend 64 (word32OfBytesLE bs24 0 >>> 8)) = word32OfBytesLE bs24 0 >>> 8 by bv_omega]
        exact bvInsertBits_8_24_lsr8 (word32OfBytesLE bs24 0))
    hret (Frame := (ptsTo (sretPtr + 8#64) .full bs24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full rName) ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ Frame)
    (fun pa2 sa2 h2 s2 => ?_)))
  · refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ hforg1552)
        (Entails.trans (bupd_frame_r _ _) (bupd_mono (by rw [hm1476, ← h1440_w36]; dsimp only [CliAddressRef]; sep_perm))))
  · refine Entails.trans ?_ (hwand pa2 sa2 (by omega) (by omega))
    dsimp only [PollReadyVecResultOwn]
    have hsp40 : ptsTo (sretPtr + 8#64) .full bs40 =
        (ptsTo (sretPtr + 8#64) .full bs24 ∗ ptsTo (sretPtr + 32#64) .full tail16) := by
      dsimp only [bs40]; rw [ptsTo_append (addr := sretPtr + 8#64) (by simp [hbs24, htail16]), hbs24]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hsp40]
    have hspe := spe_withString_own m.Block sretPtr 12 rName tail16 hsret_48 (by decide) htail16
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 sretPtr .full (speTagBaseWord + 12#64) ∗
        ((ptsTo (sretPtr + 8#64) .full bs24 -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full rName) ∗ ptsTo (sretPtr + 8#64) .full bs24) ∗
        ptsTo (sretPtr + 32#64) .full tail16) ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ m.Heap pa2 sa2 ∗ Frame) ?_
    exact sepConj_mono_left _ (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (sepImp_mp _ _))) hspe)

end Epilogues

/-! ## 3. Inline `Vec<SignalProtocolError>` Jump-Table Drop (`b309..b326`) & Error Tail (`b326 -> b345`) -/

section VecSpeDrop

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}

private theorem spe_tag_facts {tag : Nat} (hle : tag ≤ 34) :
    (speTagBaseWord + BitVec.ofNat 64 tag) ^^^ 0x8000000000000000#64 = BitVec.ofNat 64 tag ∧
    ((35#64 : BitVec 64).ule (BitVec.ofNat 64 tag) = false) ∧
    (((27#64 : BitVec 64).ule (BitVec.ofNat 64 tag) && !(BitVec.ofNat 64 tag - 27#64 == 0#64)) = decide (27 < tag)) := by
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 => decide
  | n + 35 => omega

private theorem dec_spe_jt_slice_eq {idx : Nat} (hle : idx ≤ 27) :
    (15 + idx) + 1 ≤ decryptSignalJtAtom.size ∧
    (decryptSignalJtAtom.bytes.drop (15 + idx)).take 1 = [decryptSignalJtAtom.bytes.getD (15 + idx) 0#8] := by
  match idx with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => decide
  | n + 28 => omega

private theorem dec_jt_byte_ctx {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (idx : Nat) (hle : idx ≤ 27) :
    ctx ⊢ ptsTo (rdSymAddr pl 84 + BitVec.ofNat 64 idx) .discarded
      [decryptSignalJtAtom.bytes.getD (15 + idx) 0#8] := by
  obtain ⟨hsub, htake⟩ := dec_spe_jt_slice_eq hle
  have haddr : rdSymAddr pl 84 + BitVec.ofNat 64 idx =
      pl.atomAddr decryptSignalJtAtom.id + BitVec.ofNat 64 (15 + idx) := by
    rw [rdSymAddr_84, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [haddr, ← htake]
  exact Entails.trans (rd_ctx_decrypt_signal_jt hctx) (roDataAtomLoaded_extract_slice hsub)

private theorem dec_b315_switch_v5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {w0_elem p0 bufPtr sretPtr w0 p3 p4 : BitVec 64} {P : SepProp}
    (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (idx : Nat) (hle : idx ≤ 27) (tgt : Nat) (withW0 : Bool)
    (hArm : (match (cliRatchetDecrypt_l1.blocks[315]!).term with
      | .switch _ arms _ => arms[idx]? | _ => none) =
      some (tgt, if withW0 then [127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117]
                 else [126, 125, 124, 123, 122, 121, 120, 119, 118, 117]))
    (hk : ctx ∗ P ⊢ rdWpBlock pl ctx m pops sops ab retPost tailPost tgt
      (if withW0 then
        [.int .w64 w0_elem, .int .w64 p0, .int .w64 bufPtr, .int .w64 sretPtr, .int .w64 1#64,
         .int .w64 (bufPtr + 16#64), .int .w64 19#64, .int .w64 w0, .int .w64 p3,
         .int .w64 (rdSymAddr pl 84), .int .w64 p4]
       else
        [.int .w64 p0, .int .w64 bufPtr, .int .w64 sretPtr, .int .w64 1#64,
         .int .w64 (bufPtr + 16#64), .int .w64 19#64, .int .w64 w0, .int .w64 p3,
         .int .w64 (rdSymAddr pl 84), .int .w64 p4])) :
    ctx ∗ P ⊢ rdWpBlock pl ctx m pops sops ab retPost tailPost 315
      [.int .w64 (BitVec.ofNat 64 idx), .int .w64 w0_elem, .int .w64 p0, .int .w64 bufPtr,
       .int .w64 sretPtr, .int .w64 1#64, .int .w64 (bufPtr + 16#64), .int .w64 19#64,
       .int .w64 w0, .int .w64 p3, .int .w64 (rdSymAddr pl 84), .int .w64 p4] := by
  have hjt := dec_jt_byte_ctx hctx idx hle
  refine Entails.trans (sepConj_mono_left P (Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right ctx hjt))) ?_
  prog_enter; prog_pure_n 2; prog_load; prog_pure_n 114
  apply ProofLib.V4.Tactics.wpOps_assert_erased
    (A := ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased ProofLib.Core.V5.MidProg.empty
      (RatchetDecrypt2.rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o))
  · change (_ == _) = true
    rw [beq_iff_eq]
    match idx with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
    | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 =>
      simp only [BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, BitVec.add_assoc]
      exact congrArg (_ + ·) (by decide)
    | n + 28 => omega
  dsimp only [ProofLib.V4.wpOps]
  cases withW0
  · simp only [Bool.false_eq_true, ↓reduceIte] at hArm hk
    apply wpTerm_switch_erased
      (A := ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased ProofLib.Core.V5.MidProg.empty
        (RatchetDecrypt2.rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o))
      (idx := idx) (tgt := tgt)
      (argVars := [126, 125, 124, 123, 122, 121, 120, 119, 118, 117])
    · change (BitVec.ofNat 64 idx).toNat = idx
      exact ofNat64_toNat (by omega)
    · exact congrArg (fun o : Option _ => o <|> none) hArm
    · rfl
    · refine Entails.trans ?_ hk
      exact sepConj_mono_left P (sepConj_elim_left _ _)
  · simp only [↓reduceIte] at hArm hk
    apply wpTerm_switch_erased
      (A := ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased ProofLib.Core.V5.MidProg.empty
        (RatchetDecrypt2.rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o))
      (idx := idx) (tgt := tgt)
      (argVars := [127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117])
    · change (BitVec.ofNat 64 idx).toNat = idx
      exact ofNat64_toNat (by omega)
    · exact congrArg (fun o : Option _ => o <|> none) hArm
    · rfl
    · refine Entails.trans ?_ hk
      exact sepConj_mono_left P (sepConj_elim_left _ _)

private theorem spe_snf_some_v5_flags {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) :
    ((35#64 : BitVec 64).ule (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64) = true) ∧
    (BitVec.uaddOverflow (BitVec.ofNat 64 cap - 1#64) 3#64 = false) := by
  have htn := ofNat64_toNat (n := cap) (by omega)
  have hmsb : (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).msb = true := by
    rw [BitVec.msb_xor, BitVec.msb_eq_toNat, htn, decide_eq_false (by omega)]; rfl
  have hx9_ge : 2 ^ 63 ≤ (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).toNat := by
    rw [BitVec.msb_eq_toNat, decide_eq_true_eq] at hmsb; exact hmsb
  have hge35 : (35#64 : BitVec 64).ule (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64) = true := by
    unfold BitVec.ule; simp only [decide_eq_true_eq, show (35#64 : BitVec 64).toNat = 35 from rfl]; omega
  have hsub_tn : (BitVec.ofNat 64 cap - 1#64).toNat = cap - 1 := by
    rw [ofNat64_sub_one h1 h63, ofNat64_toNat (by omega)]
  have hovf : BitVec.uaddOverflow (BitVec.ofNat 64 cap - 1#64) 3#64 = false := by
    rw [BitVec.uaddOverflow_eq, BitVec.msb_eq_toNat, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        hsub_tn, show (3#64 : BitVec 64).toNat = 3 from rfl]
    exact decide_eq_false (by omega)
  exact ⟨hge35, hovf⟩

local instance rd_elimBupd_blk311 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 311 args) :=
  ⟨ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (fuel := 16) (by decide +kernel)⟩

local instance rd_elimBupd_blk324 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 324 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 1528, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk326' {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 326 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 1232, []), (.allocaAddr 0 1260, [])] .w32 0 _ (by rfl) (by rfl)

/-- Parametric `b309..b326` `Vec<SignalProtocolError>` drop (handles `hasErr = false` and `hasErr = true`
with all `SpeRuntimeVal` constructors via `b315` `Term.switch`), handing off to `b326`. -/
theorem dec_vec_spe_drop_b309_v5 {F : ShaCompress} {K : MlKem} {abortEnv abortPre : SepProp}
    (E : RdEnv (ctx := ctx) m F K pops sops abortEnv abortPre)
    {p0 sretPtr w0 p3 p4 : BitVec 64} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} {pa sa : Nat} {hasErr : Bool} {Frame : SepProp}
    (hk : ∀ bufPtr' pa' sa', pa ≤ pa' → sa ≤ sa' →
      (ctx ∗ ptsToUninit (ab 0 + 1528#64) 24 ∗ m.Heap pa' sa' ∗ Frame) ⊢
        rdWpBlock pl ctx m pops sops ab retPost tailPost 326
          [.int .w64 p0, .int .w64 bufPtr', .int .w64 sretPtr, .int .w64 w0, .int .w64 p3, .int .w64 p4]) :
    (ctx ∗ DecSpeVecOwn m.Block (ab 0) hasErr ∗ m.Heap pa sa ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 309
        [.int .w64 p0, .int .w64 sretPtr, .int .w64 w0, .int .w64 p3, .int .w64 p4] := by
  cases hasErr with
  | false =>
    dsimp only [DecSpeVecOwn]
    ipm enter as [hctxP, [hcap, hbuf, hlen], hhp, hfr]
    v5_ipm_do prog_steps_block
    v5_ipm_do prog_steps_block
    ipm exit
    refine Entails.trans ?_ rd_bupd_elim
    refine Entails.trans ?_ (bupd_mono (hk 8#64 pa sa (Nat.le_refl _) (Nat.le_refl _)))
    refine Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
      (Entails.trans (sepConj_mono_left _ (bupd_forget_u64_3 (ab 0 + 1528#64) 0#64 8#64 0#64))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono
          (Entails.trans (by sep_perm) (sepConj_mono_left _ (AtomSep.pers_elim _))))))
  | true =>
    dsimp only [DecSpeVecOwn]
    ipm enter as [hctxP, ⟨pure cap, pure bufPtr, pure hvp, hcap, hbuf, hlen, hspe, htailU, hblk⟩, hhp, hfr]
    rcases hvp with ⟨h1, h63, h48_63, hbufNe, hbufAl, hbufBnd⟩
    -- Step `b309` (`len = 1 ≠ 0` -> `b310`) and `b310` (`-> b314`)
    v5_ipm_do prog_steps_block
    v5_ipm_do prog_steps_block
    -- Continuation from `b313`: `rem = 1 -> 0` -> `b324` (eliminates `|==>` for `P48 ⊢ |==> ptsToUninit bufPtr 48`) -> `b325` (`dealloc`) -> `b326`
    have hb313 : ∀ (P48 : SepProp) (pa1 sa1 : Nat), pa ≤ pa1 → sa ≤ sa1 →
        (P48 ⊢ |==> ptsToUninit bufPtr 48) →
        (ctx ∗ P48 ∗ ptsToUninit (bufPtr + 48#64) (48 * cap - 48) ∗ m.Block bufPtr (48 * cap) ∗
          ptsToU64 (ab 0 + 1528#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (ab 0 + 1536#64) .full bufPtr ∗ ptsToU64 (ab 0 + 1544#64) .full 1#64 ∗
          m.Heap pa1 sa1 ∗ Frame) ⊢
        rdWpBlock pl ctx m pops sops ab retPost tailPost 313
          [.int .w64 p0, .int .w64 bufPtr, .int .w64 sretPtr, .int .w64 1#64, .int .w64 (bufPtr + 16#64),
           .int .w64 19#64, .int .w64 w0, .int .w64 p3, .int .w64 (rdSymAddr pl 84), .int .w64 p4] := by
      intro P48 pa1 sa1 hpa1 hsa1 hforgP48
      have hbufFull : (ptsToUninit bufPtr 48 ∗ ptsToUninit (bufPtr + 48#64) (48 * cap - 48)) =
          ptsToUninit bufPtr (48 * cap) := by
        have h := (ptsToUninit_add (addr := bufPtr) (m := 48) (n := 48 * cap - 48) (by omega)).symm
        rwa [show 48 + (48 * cap - 48) = 48 * cap by omega] at h
      ipm enter as [hctx1, hP48, huTail, hblk', hcap', hbuf', hlen', hhp1, hfr']
      -- `b313`: `1 - 1 = 0` -> `b324`
      v5_ipm_do prog_steps_block
      -- Now at `b324`, which HAS `ElimBupd`: convert `P48` -> `ptsToUninit bufPtr 48`!
      ipm exit
      refine Entails.trans ?_ rd_bupd_elim
      refine Entails.trans (by sep_perm : _ ⊢
        P48 ∗ (□ ctx ∗ ptsToUninit (bufPtr + 48#64) (48 * cap - 48) ∗ m.Block bufPtr (48 * cap) ∗
          ptsToU64 (ab 0 + 1528#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (ab 0 + 1536#64) .full bufPtr ∗ ptsToU64 (ab 0 + 1544#64) .full 1#64 ∗
          m.Heap pa1 sa1 ∗ Frame))
        (Entails.trans (sepConj_mono_left _ hforgP48) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
      ipm enter as [hu48, hctx1, huTail, hblk', hcap', hbuf', hlen', hhp1, hfr']
      ipm have hbufU consuming [hu48, huTail] by Entails.of_eq hbufFull
      -- `b324`: `cap ≠ 0` -> `b325`
      v5_ipm_do prog_steps_block
      refine rd_ipm_ite_false (fun hz => by have := (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp hz); omega) ?_
      v5_ipm_do (prog_enter; repeat prog_pure)
      rd_exec 1, 4, 3, 0, (dealloc_no_refund_in_hrm_ctx m bufPtr (48 * cap) pa1 sa1 E.hpl E.hs.runtimeCtx E.hm),
          freeBlockNoRefundSpec, [hbufU, hblk', hhp1] by
        ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, hbufNe⟩
        ipm frame
      ipm intro hhp2
      v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
      ipm exit
      refine Entails.trans ?_ rd_bupd_elim
      refine Entails.trans ?_ (bupd_mono (hk bufPtr pa1 sa1 hpa1 hsa1))
      refine Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
        (Entails.trans (sepConj_mono_left _ (bupd_forget_u64_3 (ab 0 + 1528#64) (BitVec.ofNat 64 cap) bufPtr 1#64))
          (Entails.trans (bupd_frame_r _ _) (bupd_mono
            (Entails.trans (by sep_perm) (sepConj_mono_left _ (AtomSep.pers_elim _))))))
    -- Open `SignalProtocolErrorAnyOwn m.Block bufPtr .full` and step `b314` -> (`b315` -> ...) -> `b313`
    ipm have ⟨pure rv, hrv⟩ consuming [hspe] by
      Entails.of_eq (show SignalProtocolErrorAnyOwn m.Block bufPtr .full = _ from rfl)
    have hcur16 : (bufPtr + 16#64) + 18446744073709551600#64 = bufPtr := by bv_omega
    have hcur8 : (bufPtr + 16#64) + 18446744073709551608#64 = bufPtr + 8#64 := by bv_omega
    cases rv with
    | copy tag pl40 =>
      ipm have [pure hcopyP, hw0, hpl] consuming [hrv] by
        Entails.of_eq (show SignalProtocolErrorValOwn m.Block bufPtr .full (.copy tag pl40) = _ from rfl)
      rcases hcopyP with ⟨_, hcopy, hpl40⟩
      have hle34 : tag ≤ 34 := by dsimp only [isSpeCopyTag] at hcopy; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcopy; exact hcopy.1.1.1
      obtain ⟨hxor, hge35, hgt27⟩ := spe_tag_facts hle34
      v5_ipm_do (prog_enter; repeat prog_pure)
      ipm have hw0' consuming [hw0] by Entails.of_eq (by rw [hcur16] : ptsToU64 bufPtr .full _ = ptsToU64 ((bufPtr + 16#64) + 18446744073709551600#64) .full _)
      v5_ipm_do prog_steps_block
      have hforg48 : (ptsToU64 ((bufPtr + 16#64) + 18446744073709551600#64) .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
          ptsTo (bufPtr + 8#64) .full pl40) ⊢ |==> ptsToUninit bufPtr 48 := by
        rw [hcur16]
        have hm := ptsToUninit_eq_segments (base := bufPtr) [8, 40] (by decide)
        dsimp only [UninitSegments, listNatSum] at hm
        rw [hm]; exact bupd_pair (bupd_u64_to_uninit _ _) (stackFrame_ptsTo_to_uninit_len hpl40)
      by_cases h27 : 27 < tag
      · rd_br_true (rw [hxor, hge35]; simp only [Bool.not_false, ↓reduceIte]; rwa [hgt27, decide_eq_true_eq])
        ipm exit
        refine Entails.trans ?_ (hb313 _ pa sa (Nat.le_refl _) (Nat.le_refl _) hforg48)
        refine Entails.trans (by sep_perm) (sepConj_mono_left _ (AtomSep.pers_elim _))
      · have hle27 : tag ≤ 27 := by omega
        rd_br_false (rw [hxor, hge35]; simp only [Bool.not_false, ↓reduceIte]; rw [hgt27, decide_eq_false h27]; decide)
        have hidxEq : (if !(35#64 : BitVec 64).ule ((speTagBaseWord + BitVec.ofNat 64 tag) ^^^ 9223372036854775808#64) then
            (speTagBaseWord + BitVec.ofNat 64 tag) ^^^ 9223372036854775808#64 else 19#64) = BitVec.ofNat 64 tag := by
          rw [hxor, hge35]; rfl
        have hArm : (match (cliRatchetDecrypt_l1.blocks[315]!).term with
            | .switch _ arms _ => arms[tag]? | _ => none) =
            some (313, [126, 125, 124, 123, 122, 121, 120, 119, 118, 117]) := by
          match tag with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
          | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => revert hcopy; decide
          | n + 28 => omega
        ipm exit; rw [hidxEq]
        refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _))
          (dec_b315_switch_v5 E.hctx tag hle27 313 false hArm ?_)
        refine Entails.trans ?_ (hb313 _ pa sa (Nat.le_refl _) (Nat.le_refl _) hforg48)
        sep_perm
    | withString tag strBytes tail16 =>
      ipm have [pure hstrP, hw0, hvec, ht16] consuming [hrv] by
        Entails.of_eq (show SignalProtocolErrorValOwn m.Block bufPtr .full (.withString tag strBytes tail16) = _ from rfl)
      rcases hstrP with ⟨_, hstr, htail16⟩
      have hle27 : tag ≤ 27 := by dsimp only [isSpeStringTag] at hstr; simp only [Bool.or_eq_true, beq_iff_eq] at hstr; omega
      obtain ⟨hxor, hge35, hgt27⟩ := spe_tag_facts (by omega : tag ≤ 34)
      v5_ipm_do (prog_enter; repeat prog_pure)
      ipm have hw0' consuming [hw0] by Entails.of_eq (by rw [hcur16] : ptsToU64 bufPtr .full _ = ptsToU64 ((bufPtr + 16#64) + 18446744073709551600#64) .full _)
      v5_ipm_do prog_steps_block
      rd_br_false (rw [hxor, hge35]; simp only [Bool.not_false, ↓reduceIte]; rw [hgt27, decide_eq_false (by omega)]; decide)
      have hidxEq : (if !(35#64 : BitVec 64).ule ((speTagBaseWord + BitVec.ofNat 64 tag) ^^^ 9223372036854775808#64) then
          (speTagBaseWord + BitVec.ofNat 64 tag) ^^^ 9223372036854775808#64 else 19#64) = BitVec.ofNat 64 tag := by
        rw [hxor, hge35]; rfl
      have hArm : (match (cliRatchetDecrypt_l1.blocks[315]!).term with
          | .switch _ arms _ => arms[tag]? | _ => none) =
          some (316, [126, 125, 124, 123, 122, 121, 120, 119, 118, 117]) := by
        match tag with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
        | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => revert hstr; decide
        | n + 28 => omega
      ipm exit; rw [hidxEq]
      refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _))
        (dec_b315_switch_v5 E.hctx tag hle27 316 false hArm ?_)
      -- Now at `b316`: open `RustVecU8Own m.Block (bufPtr + 8#64) .full strBytes`
      refine Entails.trans (by sep_perm : _ ⊢
        ctx ∗ ptsToU64 (ab 0 + 1528#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 1536#64) .full bufPtr ∗ ptsToU64 (ab 0 + 1544#64) .full 1#64 ∗
        ptsToUninit (bufPtr + 48#64) (48 * cap - 48) ∗ m.Block bufPtr (48 * cap) ∗
        m.Heap pa sa ∗ Frame ∗
        ptsToU64 ((bufPtr + 16#64) + 18446744073709551600#64) .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
        RustVecU8Own m.Block (bufPtr + 8#64) .full strBytes ∗
        ptsTo (bufPtr + 32#64) .full tail16) ?_
      dsimp only [RustVecU8Own]
      ipm enter as [hctxP, hcap, hbuf, hlen, htailU, hblk, hhp, hfr, hw0', ⟨pure sCap, pure sBuf, pure hsp, hsCap, hsBuf, hsLen, hsData⟩, ht16]
      rcases hsp with ⟨_, hsLe, hs63, hsBufNe, hsBufBnd⟩
      ipm have hsCap' consuming [hsCap] by Entails.of_eq (by rw [hcur8] : ptsToU64 (bufPtr + 8#64) .full _ = ptsToU64 ((bufPtr + 16#64) + 18446744073709551608#64) .full _)
      ipm have hsBuf' consuming [hsBuf] by Entails.of_eq (by rw [show bufPtr + 8#64 + 8#64 = bufPtr + 16#64 by bv_omega] : ptsToU64 (bufPtr + 8#64 + 8#64) .full sBuf = ptsToU64 (bufPtr + 16#64) .full sBuf)
      v5_ipm_do prog_steps_block
      have hforg48 : (ptsToU64 ((bufPtr + 16#64) + 18446744073709551600#64) .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
          ptsToU64 ((bufPtr + 16#64) + 18446744073709551608#64) .full (BitVec.ofNat 64 sCap) ∗
          ptsToU64 (bufPtr + 16#64) .full sBuf ∗
          ptsToU64 (bufPtr + 8#64 + 16#64) .full (BitVec.ofNat 64 strBytes.length) ∗
          ptsTo (bufPtr + 32#64) .full tail16) ⊢ |==> ptsToUninit bufPtr 48 := by
        rw [hcur16, hcur8, show bufPtr + 8#64 + 16#64 = bufPtr + 24#64 by bv_omega]
        have hm := ptsToUninit_eq_segments (base := bufPtr) [8, 8, 8, 8, 16] (by decide)
        dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
        rw [hm]; exact bupd_pair (bupd_u64_to_uninit _ _) (bupd_pair (bupd_u64_to_uninit _ _)
          (bupd_pair (bupd_u64_to_uninit _ _) (bupd_pair (bupd_u64_to_uninit _ _) (stackFrame_ptsTo_to_uninit_len htail16))))
      by_cases hs0 : sCap = 0
      · subst hs0; refine rd_ipm_ite_true (by decide) ?_
        ipm exit
        refine Entails.trans ?_ (hb313 _ pa sa (Nat.le_refl _) (Nat.le_refl _) hforg48)
        simp only [↓reduceIte, emp_sepConj]
        refine Entails.trans (by sep_perm) (sepConj_mono_left _ (AtomSep.pers_elim _))
      · refine rd_ipm_ite_false (fun hz => hs0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp hz))) ?_
        ipm have hsData consuming [H4] by Entails.of_eq (by simp only [hs0, ↓reduceIte] : (if sCap = 0 then emp else ptsTo sBuf .full strBytes ∗ (if True then ptsToUninit (sBuf + BitVec.ofNat 64 strBytes.length) (sCap - strBytes.length) ∗ m.Block sBuf sCap else emp)) = (ptsTo sBuf .full strBytes ∗ ptsToUninit (sBuf + BitVec.ofNat 64 strBytes.length) (sCap - strBytes.length) ∗ m.Block sBuf sCap))
        ipm have [hsBytes, hsTail, hsBlk] consuming [hsData] by Entails.rfl
        v5_ipm_do prog_steps_block
        ipm exit
        have hmergeS : ptsTo sBuf .full strBytes ∗ ptsToUninit (sBuf + BitVec.ofNat 64 strBytes.length) (sCap - strBytes.length) ⊢ |==> ptsToUninit sBuf sCap := by
          have hm := (ptsToUninit_add (addr := sBuf) (m := strBytes.length) (n := sCap - strBytes.length) (by omega)).symm
          rw [show strBytes.length + (sCap - strBytes.length) = sCap by omega] at hm
          refine Entails.trans ?_ (bupd_mono (Entails.of_eq hm))
          refine Entails.trans ?_ (bupd_frame_r _ _)
          exact sepConj_mono_left _ (stackFrame_ptsTo_to_uninit_len rfl)
        refine Entails.trans ?_ rd_bupd_elim
        refine Entails.trans (by sep_perm : _ ⊢ (ptsTo sBuf .full strBytes ∗ ptsToUninit (sBuf + BitVec.ofNat 64 strBytes.length) (sCap - strBytes.length)) ∗
            (□ ctx ∗ ptsToU64 (ab 0 + 1528#64) .full (BitVec.ofNat 64 cap) ∗
              ptsToU64 (ab 0 + 1536#64) .full bufPtr ∗ ptsToU64 (ab 0 + 1544#64) .full 1#64 ∗
              ptsToUninit (bufPtr + 48#64) (48 * cap - 48) ∗ m.Block bufPtr (48 * cap) ∗
              m.Heap pa sa ∗ Frame ∗
              ptsToU64 ((bufPtr + 16#64) + 18446744073709551600#64) .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
              ptsToU64 ((bufPtr + 16#64) + 18446744073709551608#64) .full (BitVec.ofNat 64 sCap) ∗
              ptsToU64 (bufPtr + 16#64) .full sBuf ∗
              ptsToU64 (bufPtr + 8#64 + 16#64) .full (BitVec.ofNat 64 strBytes.length) ∗
              m.Block sBuf sCap ∗ ptsTo (bufPtr + 32#64) .full tail16))
          (Entails.trans (sepConj_mono_left _ hmergeS) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
        ipm enter as [hsU, hctxP, hcap, hbuf, hlen, htailU, hblk, hhp, hfr, hw0', hsCap', hsBuf', hsLen, hsBlk, ht16]
        v5_ipm_do prog_steps_block
        v5_ipm_do prog_enter
        rd_exec 1, 4, 3, 0, (dealloc_no_refund_in_hrm_ctx m sBuf sCap pa sa E.hpl E.hs.runtimeCtx E.hm),
            freeBlockNoRefundSpec, [hsU, hsBlk, hhp] by
          ipm goal split left []; · ipm goal pure; exact ⟨rfl, hsBufNe⟩
          ipm frame
        ipm intro hhp1
        v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
        ipm exit
        refine Entails.trans ?_ (hb313 _ pa sa (Nat.le_refl _) (Nat.le_refl _) hforg48)
        refine Entails.trans (by sep_perm) (sepConj_mono_left _ (AtomSep.pers_elim _))
    | sessionNotFound optName tail =>
      cases optName with
      | none =>
        ipm have [pure htlP, hw0, htlPts] consuming [hrv] by
          Entails.of_eq (show SignalProtocolErrorValOwn m.Block bufPtr .full (.sessionNotFound none tail) = _ from rfl)
        rcases htlP with ⟨_, htl⟩
        v5_ipm_do (prog_enter; repeat prog_pure)
        ipm have hw0' consuming [hw0] by Entails.of_eq (by rw [hcur16] : ptsToU64 bufPtr .full _ = ptsToU64 ((bufPtr + 16#64) + 18446744073709551600#64) .full _)
        v5_ipm_do prog_steps_block
        rd_br_false decide
        have hidx19 : (if !(35#64 : BitVec 64).ule (vecNoneNicheWord ^^^ 9223372036854775808#64) then
            vecNoneNicheWord ^^^ 9223372036854775808#64 else 19#64) = BitVec.ofNat 64 19 := by decide
        ipm exit; rw [hidx19]
        refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _))
          (dec_b315_switch_v5 E.hctx 19 (by decide) 318 true rfl ?_)
        refine Entails.trans (by sep_perm : _ ⊢
          ctx ∗ ptsToU64 (ab 0 + 1528#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (ab 0 + 1536#64) .full bufPtr ∗ ptsToU64 (ab 0 + 1544#64) .full 1#64 ∗
          ptsToUninit (bufPtr + 48#64) (48 * cap - 48) ∗ m.Block bufPtr (48 * cap) ∗
          m.Heap pa sa ∗ Frame ∗
          ptsToU64 ((bufPtr + 16#64) + 18446744073709551600#64) .full vecNoneNicheWord ∗
          ptsTo (bufPtr + 8#64) .full tail) ?_
        ipm enter as [hctxP, hcap, hbuf, hlen, htailU, hblk, hhp, hfr, hw0', htlPts]
        v5_ipm_do prog_steps_block
        rd_br_true decide
        ipm exit
        have hforg48 : (ptsToU64 ((bufPtr + 16#64) + 18446744073709551600#64) .full vecNoneNicheWord ∗
            ptsTo (bufPtr + 8#64) .full tail) ⊢ |==> ptsToUninit bufPtr 48 := by
          rw [hcur16]
          have hm := ptsToUninit_eq_segments (base := bufPtr) [8, 40] (by decide)
          dsimp only [UninitSegments, listNatSum] at hm
          rw [hm]; exact bupd_pair (bupd_u64_to_uninit _ _) (stackFrame_ptsTo_to_uninit_len htl)
        refine Entails.trans ?_ (hb313 _ pa sa (Nat.le_refl _) (Nat.le_refl _) hforg48)
        refine Entails.trans (by sep_perm) (sepConj_mono_left _ (AtomSep.pers_elim _))
      | some nameBytes =>
        ipm have [pure htl24P, hvec, htlPts] consuming [hrv] by
          Entails.of_eq (show SignalProtocolErrorValOwn m.Block bufPtr .full (.sessionNotFound (some nameBytes) tail) = _ from rfl)
        rcases htl24P with ⟨_, htl24⟩
        dsimp only [RustVecU8Own]
        ipm have ⟨pure nCap, pure nBuf, pure hnp, hnCap, hnBuf, hnLen, hnData⟩ consuming [hvec] by Entails.rfl
        rcases hnp with ⟨_, hnLe, hn63, hnBufNe, hnBufBnd⟩
        v5_ipm_do (prog_enter; repeat prog_pure)
        ipm have hnCap' consuming [hnCap] by Entails.of_eq (by rw [hcur16] : ptsToU64 bufPtr .full _ = ptsToU64 ((bufPtr + 16#64) + 18446744073709551600#64) .full _)
        ipm have hnBuf' consuming [hnBuf] by Entails.of_eq (by rw [hcur8] : ptsToU64 (bufPtr + 8#64) .full _ = ptsToU64 ((bufPtr + 16#64) + 18446744073709551608#64) .full _)
        v5_ipm_do prog_steps_block
        have hforg48 : (ptsToU64 ((bufPtr + 16#64) + 18446744073709551600#64) .full (BitVec.ofNat 64 nCap) ∗
            ptsToU64 ((bufPtr + 16#64) + 18446744073709551608#64) .full nBuf ∗
            ptsToU64 (bufPtr + 16#64) .full (BitVec.ofNat 64 nameBytes.length) ∗
            ptsTo (bufPtr + 24#64) .full tail) ⊢ |==> ptsToUninit bufPtr 48 := by
          rw [hcur16, hcur8]
          have hm := ptsToUninit_eq_segments (base := bufPtr) [8, 8, 8, 24] (by decide)
          dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
          rw [hm]; exact bupd_pair (bupd_u64_to_uninit _ _) (bupd_pair (bupd_u64_to_uninit _ _)
            (bupd_pair (bupd_u64_to_uninit _ _) (stackFrame_ptsTo_to_uninit_len htl24)))
        by_cases hn0 : nCap = 0
        · subst hn0
          rd_br_false decide
          have hidx19 : (if !(35#64 : BitVec 64).ule (BitVec.ofNat 64 0 ^^^ 9223372036854775808#64) then
              BitVec.ofNat 64 0 ^^^ 9223372036854775808#64 else 19#64) = BitVec.ofNat 64 19 := by decide
          ipm exit; rw [hidx19]
          refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _))
            (dec_b315_switch_v5 E.hctx 19 (by decide) 318 true rfl ?_)
          refine Entails.trans (by sep_perm : _ ⊢
            ctx ∗ ptsToU64 (ab 0 + 1528#64) .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (ab 0 + 1536#64) .full bufPtr ∗ ptsToU64 (ab 0 + 1544#64) .full 1#64 ∗
            ptsToUninit (bufPtr + 48#64) (48 * cap - 48) ∗ m.Block bufPtr (48 * cap) ∗
            m.Heap pa sa ∗ Frame ∗ ptsTo (bufPtr + 24#64) .full tail ∗
            ptsToU64 ((bufPtr + 16#64) + 18446744073709551600#64) .full (BitVec.ofNat 64 0) ∗
            ptsToU64 ((bufPtr + 16#64) + 18446744073709551608#64) .full nBuf ∗
            ptsToU64 (bufPtr + 16#64) .full (BitVec.ofNat 64 nameBytes.length) ∗
            (if (0 : Nat) = 0 then emp else ptsTo nBuf .full nameBytes ∗
              (if True then ptsToUninit (nBuf + BitVec.ofNat 64 nameBytes.length) (0 - nameBytes.length) ∗ m.Block nBuf 0 else emp))) ?_
          ipm enter as [hctxP, hcap, hbuf, hlen, htailU, hblk, hhp, hfr, htlPts, hnCap', hnBuf', hnLen, hnData]
          v5_ipm_do prog_steps_block
          rd_br_true decide
          ipm exit
          refine Entails.trans ?_ (hb313 _ pa sa (Nat.le_refl _) (Nat.le_refl _) hforg48)
          simp only [↓reduceIte]
          refine Entails.trans (by sep_perm) (sepConj_mono_left _ (AtomSep.pers_elim _))
        · obtain ⟨hge35, hovf⟩ := spe_snf_some_v5_flags (by omega) hn63
          have hidx19 : (if !(35#64 : BitVec 64).ule (BitVec.ofNat 64 nCap ^^^ 9223372036854775808#64) then
              BitVec.ofNat 64 nCap ^^^ 9223372036854775808#64 else 19#64) = BitVec.ofNat 64 19 := by
            rw [hge35]; rfl
          rd_br_false (rw [hidx19]; decide)
          ipm exit; rw [hidx19]
          refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _))
            (dec_b315_switch_v5 E.hctx 19 (by decide) 318 true rfl ?_)
          refine Entails.trans (by sep_perm : _ ⊢
            ctx ∗ ptsToU64 (ab 0 + 1528#64) .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (ab 0 + 1536#64) .full bufPtr ∗ ptsToU64 (ab 0 + 1544#64) .full 1#64 ∗
            ptsToUninit (bufPtr + 48#64) (48 * cap - 48) ∗ m.Block bufPtr (48 * cap) ∗
            m.Heap pa sa ∗ Frame ∗ ptsTo (bufPtr + 24#64) .full tail ∗
            ptsToU64 ((bufPtr + 16#64) + 18446744073709551600#64) .full (BitVec.ofNat 64 nCap) ∗
            ptsToU64 ((bufPtr + 16#64) + 18446744073709551608#64) .full nBuf ∗
            ptsToU64 (bufPtr + 16#64) .full (BitVec.ofNat 64 nameBytes.length) ∗
            (if nCap = 0 then emp else ptsTo nBuf .full nameBytes ∗
              (if True then ptsToUninit (nBuf + BitVec.ofNat 64 nameBytes.length) (nCap - nameBytes.length) ∗ m.Block nBuf nCap else emp))) ?_
          ipm enter as [hctxP, hcap, hbuf, hlen, htailU, hblk, hhp, hfr, htlPts, hnCap', hnBuf', hnLen, hnData]
          v5_ipm_do prog_steps_block
          rd_br_false (dsimp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits]; simp only [BitVec.uaddOverflow] at hovf; rw [hovf]; simp)
          ipm have hnData consuming [hnData] by Entails.of_eq (by simp only [hn0, ↓reduceIte] : (if nCap = 0 then emp else ptsTo nBuf .full nameBytes ∗ (if True then ptsToUninit (nBuf + BitVec.ofNat 64 nameBytes.length) (nCap - nameBytes.length) ∗ m.Block nBuf nCap else emp)) = (ptsTo nBuf .full nameBytes ∗ ptsToUninit (nBuf + BitVec.ofNat 64 nameBytes.length) (nCap - nameBytes.length) ∗ m.Block nBuf nCap))
          ipm have [hnBytes, hnTail, hnBlk] consuming [hnData] by Entails.rfl
          v5_ipm_do prog_steps_block
          ipm exit
          have hmergeN : ptsTo nBuf .full nameBytes ∗ ptsToUninit (nBuf + BitVec.ofNat 64 nameBytes.length) (nCap - nameBytes.length) ⊢ |==> ptsToUninit nBuf nCap := by
            have hm := (ptsToUninit_add (addr := nBuf) (m := nameBytes.length) (n := nCap - nameBytes.length) (by omega)).symm
            rw [show nameBytes.length + (nCap - nameBytes.length) = nCap by omega] at hm
            refine Entails.trans ?_ (bupd_mono (Entails.of_eq hm))
            refine Entails.trans ?_ (bupd_frame_r _ _)
            exact sepConj_mono_left _ (stackFrame_ptsTo_to_uninit_len rfl)
          refine Entails.trans ?_ rd_bupd_elim
          refine Entails.trans (by sep_perm : _ ⊢ (ptsTo nBuf .full nameBytes ∗ ptsToUninit (nBuf + BitVec.ofNat 64 nameBytes.length) (nCap - nameBytes.length)) ∗
              (□ ctx ∗ ptsToU64 (ab 0 + 1528#64) .full (BitVec.ofNat 64 cap) ∗
                ptsToU64 (ab 0 + 1536#64) .full bufPtr ∗ ptsToU64 (ab 0 + 1544#64) .full 1#64 ∗
                ptsToUninit (bufPtr + 48#64) (48 * cap - 48) ∗ m.Block bufPtr (48 * cap) ∗
                m.Heap pa sa ∗ Frame ∗ ptsTo (bufPtr + 24#64) .full tail ∗
                ptsToU64 ((bufPtr + 16#64) + 18446744073709551600#64) .full (BitVec.ofNat 64 nCap) ∗
                ptsToU64 ((bufPtr + 16#64) + 18446744073709551608#64) .full nBuf ∗
                ptsToU64 (bufPtr + 16#64) .full (BitVec.ofNat 64 nameBytes.length) ∗
                m.Block nBuf nCap))
            (Entails.trans (sepConj_mono_left _ hmergeN) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
          ipm enter as [hnU, hctxP, hcap, hbuf, hlen, htailU, hblk, hhp, hfr, htlPts, hnCap', hnBuf', hnLen, hnBlk]
          v5_ipm_do prog_steps_block
          v5_ipm_do prog_enter
          rd_exec 1, 4, 3, 0, (dealloc_no_refund_in_hrm_ctx m nBuf nCap pa sa E.hpl E.hs.runtimeCtx E.hm),
              freeBlockNoRefundSpec, [hnU, hnBlk, hhp] by
            ipm goal split left []; · ipm goal pure; exact ⟨rfl, hnBufNe⟩
            ipm frame
          ipm intro hhp1
          v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
          ipm exit
          refine Entails.trans ?_ (hb313 _ pa sa (Nat.le_refl _) (Nat.le_refl _) hforg48)
          refine Entails.trans (by sep_perm) (sepConj_mono_left _ (AtomSep.pers_elim _))

/-- Error tail from `b309`: drops `DecSpeVecOwn`, dispatches `w0 ≠ -2` (`b326 -> b345 -> b364 -> b373 -> b400 -> b401`). -/
theorem dec_err_tail_from_b309_v5 {F : ShaCompress} {K : MlKem} {abortEnv abortPre : SepProp}
    (E : RdEnv (ctx := ctx) m F K pops sops abortEnv abortPre)
    {sp0 p0 p3 sretPtr smPtr remotePtr localPtr sessPtr idPtr w0 : BitVec 64}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {pa sa : Nat} {curr : Option ProtoSessionData} {hasErr : Bool} {bs40 : List (BitVec 8)}
    {Frame Out : SepProp}
    (hab : RdHab sp0 ab) (hbs40 : bs40.length = 40)
    (hw0_ne2 : w0 ≠ resultOkNeg2Word) (hw0_ne3 : w0 ≠ -3#64)
    (hret : (|==> (ptsToUninit (ab 0) 3744 ∗ Out)) ⊢ retPost [])
    (hwand : ∀ pa' sa', pa ≤ pa' → sa ≤ sa' →
      ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40 ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 192 ∗
      DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
      RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
      OptSessionStructureOwn m.Block (ab 0 + 344#64) .full curr ∗
      ptsToUninit (ab 0 + 688#64) 80 ∗ DecWakerCtx (ab 0) pl ∗
      ptsToUninit (ab 0 + 792#64) 440 ∗
      ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsTo (ab 0 + 1240#64) .full bs40 ∗
      ptsToUninit (ab 0 + 1280#64) 248 ∗ DecSpeVecOwn m.Block (ab 0) hasErr ∗
      ptsToUninit (ab 0 + 1552#64) 2192 ∗ m.Heap pa sa ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 309
        [.int .w64 p0, .int .w64 sretPtr, .int .w64 w0, .int .w64 p3, .int .w64 (ab 0 + 192#64)] := by
  refine Entails.trans (by sep_perm) (dec_vec_spe_drop_b309_v5 E (hasErr := hasErr) (pa := pa) (sa := sa)
    (Frame := ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 192 ∗
      DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
      RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
      OptSessionStructureOwn m.Block (ab 0 + 344#64) .full curr ∗
      ptsToUninit (ab 0 + 688#64) 80 ∗ DecWakerCtx (ab 0) pl ∗
      ptsToUninit (ab 0 + 792#64) 440 ∗
      ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsTo (ab 0 + 1240#64) .full bs40 ∗
      ptsToUninit (ab 0 + 1280#64) 248 ∗ ptsToUninit (ab 0 + 1552#64) 2192 ∗ Frame)
    fun bufPtr' pa1 sa1 hpa1 hsa1 => ?_)
  -- At `b326`: split `[792..1232]` into `[408, 16, 4, 12]` (`1200..1220` scratch), `[1280..1528]` into `[160, 16, 4, 16, 52]` (`1440..1476`)
  have hsp792 := ptsToUninit_eq_segments (base := ab 0 + 792#64) [408, 16, 4, 12] (by decide)
  have hsp1280 := ptsToUninit_eq_segments (base := ab 0 + 1280#64) [160, 16, 4, 16, 52] (by decide)
  dsimp only [UninitSegments, listNatSum] at hsp792 hsp1280
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp792 hsp1280
  -- Split `bs40` at `ab 0 + 1240#64` into `[4, 16, 4, 16]` (`1240, 1244, 1260, 1264`)
  have hbs40_sp : ptsTo (ab 0 + 1240#64) .full bs40 =
      (ptsToU32 (ab 0 + 1240#64) .full (word32OfBytesLE bs40 0) ∗
        ptsToU128 (ab 0 + 1244#64) .full (word128OfBytesLE (bs40.drop 4) 0) ∗
        ptsToU32 (ab 0 + 1260#64) .full (word32OfBytesLE ((bs40.drop 4).drop 16) 0) ∗
        ptsToU128 (ab 0 + 1264#64) .full (word128OfBytesLE ((bs40.drop 4).drop 20) 0)) := by
    rw [ptsTo_40_eq_u32_words36 (ab 0 + 1240#64) hbs40, ← words36_of_16_4_16 (ab 0 + 1240#64 + 4#64) (by simp [hbs40])]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsp792, hsp1280, hbs40_sp]; simp only [sepConj_assoc]
  ipm enter as [_hctxP, hu1528, hhp1, hsr, hu0, harg, hprev, hcurr, hu688, hwk,
    hu792, hu1200, hu1216, hu1220, hw0p, h1240, h1244, h1260, h1264,
    hu1280, hu1440, hu1456, hu1460, hu1476, hu1552, hfr]
  ipm have h1244 consuming [h1244] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1232) (b := 12) (c := 1244) rfl] : ptsToU128 (ab 0 + 1244#64) .full _ = ptsToU128 (ab 0 + 1232#64 + 12#64) .full _)
  v5_ipm_do prog_steps_block
  refine rd_ipm_ite_true (by simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; intro h; exact hw0_ne2 (by dsimp only [resultOkNeg2Word]; bv_omega)) ?_
  -- `b345`: copies `1200/1216/1264` to `1440/1456/1460`, branches to `b364`
  ipm have hu1460 consuming [hu1460] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1232) (b := 228) (c := 1460) rfl] : ptsToUninit (ab 0 + 1460#64) 16 = ptsToUninit (ab 0 + 1232#64 + 228#64) 16)
  v5_ipm_do prog_steps_block
  ipm exit; refine Entails.trans (sepConj_elim_right _ _) ?_
  have htr1 : (((word32OfBytesLE ((bs40.drop 4).drop 16) 0).zeroExtend 64).truncate 32) =
      word32OfBytesLE ((bs40.drop 4).drop 16) 0 := by bv_omega
  have htr2 : (((word32OfBytesLE bs40 0).zeroExtend 64).truncate 32) = word32OfBytesLE bs40 0 := by bv_omega
  have hw36 : (ptsTo (ab 0 + 1440#64) .full (leBytes128 (word128OfBytesLE (bs40.drop 4) 0)) ∗
      ptsTo (ab 0 + 1456#64) .full (leBytes32 (word32OfBytesLE ((bs40.drop 4).drop 16) 0)) ∗
      ptsTo (ab 0 + 1232#64 + 228#64) .full (leBytes128 (word128OfBytesLE ((bs40.drop 4).drop 20) 0))) =
      Words36At (ab 0 + 1440#64) (bs40.drop 4) := by
    rw [ab_add (ab 0) (a := 1232) (b := 228) (c := 1460) rfl, ← words36_of_16_4_16 (ab 0 + 1440#64) (by simp [hbs40])]
    dsimp only [ptsToU128, ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hforgMid : (ptsToU128 (ab 0 + 1200#64) .full (word128OfBytesLE (bs40.drop 4) 0) ∗
      ptsToU32 (ab 0 + 1216#64) .full (word32OfBytesLE ((bs40.drop 4).drop 16) 0) ∗
      ptsToUninit (ab 0 + 1220#64) 12 ∗
      ptsToU64 (ab 0 + 1232#64) .full w0 ∗
      ptsToU32 (ab 0 + 1240#64) .full (word32OfBytesLE bs40 0) ∗
      ptsToU128 (ab 0 + 1232#64 + 12#64) .full (word128OfBytesLE (bs40.drop 4) 0) ∗
      ptsToU32 (ab 0 + 1260#64) .full (word32OfBytesLE ((bs40.drop 4).drop 16) 0) ∗
      ptsToU128 (ab 0 + 1264#64) .full (word128OfBytesLE ((bs40.drop 4).drop 20) 0)) ⊢
      |==> ptsToUninit (ab 0 + 1200#64) 80 := by
    rw [ab_add (ab 0) (a := 1232) (b := 12) (c := 1244) rfl]
    have hm := ptsToUninit_eq_segments (base := ab 0 + 1200#64) [16, 4, 12, 8, 4, 16, 4, 16] (by decide)
    dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
    rw [hm]
    exact bupd_pair (bupd_u128_to_uninit _ _) (bupd_pair (bupd_u32_to_uninit _ _) (bupd_pair (bupd_intro _)
      (bupd_pair (bupd_u64_to_uninit _ _) (bupd_pair (bupd_u32_to_uninit _ _) (bupd_pair (bupd_u128_to_uninit _ _)
        (bupd_pair (bupd_u32_to_uninit _ _) (bupd_u128_to_uninit _ _)))))))
  have hm792 := ptsToUninit_eq_segments (base := ab 0 + 792#64) [408, 80, 160] (by decide)
  have hm1476 := ptsToUninit_eq_segments (base := ab 0 + 1476#64) [52, 24, 2192] (by decide)
  dsimp only [UninitSegments, listNatSum] at hm792 hm1476
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm792 hm1476
  have h364B : AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 364
      [.int .w64 ((word32OfBytesLE bs40 0 >>> 8#32).zeroExtend 64), .int .w64 sretPtr,
       .int .w64 ((word32OfBytesLE bs40 0).zeroExtend 64), .int .w64 w0, .int .w64 (ab 0 + 192#64)]) :=
    rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 344, [])] .w64 0 _ (by rfl) (by rfl)
  refine Entails.trans ?_ (rd_bupd_elim (h := h364B))
  refine Entails.trans ?_ (bupd_mono (dec_drop_record_err_b364_v5 E
    (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
    (pa := pa1) (sa := sa1) (curr := curr) (Frame := Frame) hab hbs40 hw0_ne3
    (by rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 (word32OfBytesLE bs40 0)) = word32OfBytesLE bs40 0 by bv_omega,
            show BitVec.truncate 32 (BitVec.zeroExtend 64 (word32OfBytesLE bs40 0 >>> 8)) = word32OfBytesLE bs40 0 >>> 8 by bv_omega]
        exact bvInsertBits_8_24_lsr8 (word32OfBytesLE bs40 0))
    hret (fun pa2 sa2 h2 s2 => hwand pa2 sa2 (by omega) (by omega))))
  refine Entails.trans (by dsimp only [ptsToU128, ptsToU32, ptsToU64]; sep_perm)
    (Entails.trans (sepConj_mono_left _ hforgMid)
      (Entails.trans (bupd_frame_r _ _) (bupd_mono (by rw [hm792, hm1476, ← hw36]; sep_perm))))

end VecSpeDrop

/-! ## 4. `"decryption failed"` Allocation Tail (`b60..b304 -> b309`), `session_version` Mismatch (`b56`), & `try_decrypt` `.err` (`b262`) -/

section ErrorPaths

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}

local instance rd_elimBupd_blk309' {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 309 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 1544, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimUninit_blk309' {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimUninit (rdWpBlock pl ctx m pops sops ab retPost tailPost 309 args) :=
  rd_wpBlock_elimUninit_of_pures_load [(.allocaAddr 0 1544, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk60' {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 60 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 336, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk58' {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 58 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.const .w32 48#32, []), (.zext .w32 .w64, [0]), (.allocaAddr 0 1536, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimUninit_blk58' {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimUninit (rdWpBlock pl ctx m pops sops ab retPost tailPost 58 args) :=
  rd_wpBlock_elimUninit_of_pures_load [(.const .w32 48#32, []), (.zext .w32 .w64, [0]), (.allocaAddr 0 1536, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk59' {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 59 args) :=
  ⟨ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (fuel := 16) (by decide +kernel)⟩

/-- `"decryption failed"` allocation tail `b60 -> b260 -> b286 -> b287/b290 -> b299 -> b303 -> b304 -> b309`
under `prev = []` and `MaxLogOffCtx`. -/
theorem dec_fail_from_b60_v5 {F : ShaCompress} {K : MlKem} {abortEnv abortPre : SepProp}
    (E : RdEnv (ctx := ctx) m F K pops sops abortEnv abortPre)
    {sp0 p0 p1 p2 sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64}
    {msgVer32 : BitVec 32} {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {pa sa : Nat} {curr : Option ProtoSessionData} {hasErr : Bool} {Frame Out : SepProp}
    (hab : RdHab sp0 ab) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : mallocPhysCost 17 ≤ pa) (hsa : mallocSlotsCost 17 ≤ sa)
    (hret : (|==> (ptsToUninit (ab 0) 3744 ∗ Out)) ⊢ retPost [])
    (hwand : ∀ pa' sa', pa - mallocPhysCost 17 ≤ pa' → sa - mallocSlotsCost 17 ≤ sa' →
      PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗ DecSpillSlots (ab 0) sretPtr localPtr smPtr msgVer32 ∗
      DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
      RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
      OptSessionStructureOwn m.Block (ab 0 + 344#64) .full curr ∗
      ptsToUninit (ab 0 + 688#64) 80 ∗ DecWakerCtx (ab 0) pl ∗
      ptsToUninit (ab 0 + 792#64) 696 ∗ DecClosureEnv (ab 0) smPtr remotePtr ∗
      DecSpeVecOwn m.Block (ab 0) hasErr ∗ ptsToUninit (ab 0 + 1552#64) 2192 ∗
      m.Heap pa sa ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 60
        [.int .w64 p0, .int .w64 p1, .int .w64 p2] := by
  have hlog : ctx ⊢ ptsToU64 (rdSymAddr pl 9) .discarded 0#64 := by
    have h := E.hproto.maxLogOff; dsimp only [MaxLogOffCtx] at h
    rwa [rdSymAddr_9]
  have h43 : ctx ⊢ ptsToU128 (rdSymAddr pl 71) .discarded (word128OfBytesLE lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.bytes 0) := by
    have h := ctx_ro_lanon_43 E.hctx
    have h16 : lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.bytes =
        leBytes128 (word128OfBytesLE lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.bytes 0) ++ [0x64#8] := by decide
    rw [h16, ptsTo_append (by decide)] at h
    rw [rdSymAddr_71]; exact Entails.trans h (sepConj_elim_left _ _)
  have hb0 : ctx ⊢ ptsToU128 (rdSymAddr pl 72) .discarded (word128OfBytesLE libsignal_cli_ratchet_cst16_offb0Atom.bytes 0) := by
    have h := ctx_ro_cst16_offb0 E.hpl E.hctx
    have h16 : libsignal_cli_ratchet_cst16_offb0Atom.bytes =
        leBytes128 (word128OfBytesLE libsignal_cli_ratchet_cst16_offb0Atom.bytes 0) := by decide
    rw [h16] at h; rwa [rdSymAddr_72]
  have hsp1552 := ptsToUninit_eq_segments (base := ab 0 + 1552#64) [8, 2184] (by decide)
  have hsp792 := ptsToUninit_eq_segments (base := ab 0 + 792#64) [440, 16, 8, 8, 1, 15, 208] (by decide)
  dsimp only [UninitSegments, listNatSum] at hsp1552 hsp792
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp1552 hsp792
  rw [hsp1552, hsp792]; simp only [sepConj_assoc]
  ipm enter as [hctxP, hsr, hsp, harg, hprev, hcurr, hu688, hwk,
    hu792, hu1232, hu1248, hu1256, hu1264, hu1265, hu1280, hclo, hspe, hu1552, hu1560, hhp, hfr]
  -- `b60`: peek `prev` (`len = 0`), store `-1` at `ab 0 + 1552#64`, branch to `b260`
  ipm have ⟨pure pb, [hpb, hplen], hprevBack⟩ consuming [hprev] by peek_empty_vecVec m.Block (ab 0)
  v5_ipm_do prog_steps_block
  ipm have hprev consuming [hpb, hplen, hprevBack] by sepImp_apply2
  -- `b260`: load `-1` at `ab 0 + 1552#64`, `-1 + 1 = 0`, branch to `b286`
  v5_ipm_do prog_steps_block
  rd_br_true decide
  -- `b286`: peek `curr` word0 at `ab 0 + 344#64`, load `MAX_LOG_LEVEL_FILTER = 0`, branch to `b290` or `b287`
  ipm have [hctxP, hlogP] consuming [hctxP] by ctx_extract hlog
  ipm have ⟨pure cw0, hcw0, hcurrBack⟩ consuming [hcurr] by peek_optSession_word0 m.Block (ab 0) curr
  v5_ipm_do prog_steps_block
  ipm have hcurr consuming [hcw0, hcurrBack] by sepImp_apply1
  -- Both `b290` and `b287` load `sretPtr` at `ab 0 + 88#64` and branch on `MAX_LOG = 0` to `b299`!
  have hb299 : (ctx ∗ ptsToUninit sretPtr 48 ∗ DecSpillSlots (ab 0) sretPtr localPtr smPtr msgVer32 ∗
      DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
      RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
      OptSessionStructureOwn m.Block (ab 0 + 344#64) .full curr ∗
      ptsToUninit (ab 0 + 688#64) 80 ∗ DecWakerCtx (ab 0) pl ∗
      ptsToUninit (ab 0 + 792#64) 440 ∗ ptsToUninit (ab 0 + 1232#64) 16 ∗
      ptsToUninit (ab 0 + 1248#64) 8 ∗ ptsToUninit (ab 0 + 1256#64) 8 ∗
      ptsToUninit (ab 0 + 1264#64) 1 ∗ ptsToUninit (ab 0 + 1265#64) 15 ∗
      ptsToUninit (ab 0 + 1280#64) 208 ∗ DecClosureEnv (ab 0) smPtr remotePtr ∗
      DecSpeVecOwn m.Block (ab 0) hasErr ∗
      ptsToU64 (ab 0 + 1552#64) .full 18446744073709551615#64 ∗
      ptsToUninit (ab 0 + 1560#64) 2184 ∗ m.Heap pa sa ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 299
        [.int .w64 (rdSymAddr pl 9 &&& 18446744073709547520#64), .int .w64 sretPtr,
         .int .w64 p0, .int .w64 p2, .int .w64 (ab 0 + 192#64)] := by
    ipm enter as [hctxP, hsr, hsp, harg, hprev, hcurr, hu688, hwk,
      hu792, hu1232, hu1248, hu1256, hu1264, hu1265, hu1280, hclo, hspe, h1552, hu1560, hhp, hfr]
    ipm have [hctxP, hlogP] consuming [hctxP] by ctx_extract hlog
    -- `b299`: load `MAX_LOG = 0`, jump to `b303`
    v5_ipm_do (prog_enter; repeat prog_pure)
    ipm have hlogP' consuming [hlogP] by Entails.of_eq (by rw [bv64_page_add_off (rdSymAddr pl 9)] :
      ptsToU64 (rdSymAddr pl 9) .discarded 0#64 =
      ptsToU64 ((rdSymAddr pl 9 &&& 18446744073709547520#64) + (rdSymAddr pl 9 &&& 4095#64)) .discarded 0#64)
    v5_ipm_do prog_steps_block
    -- `b303`: `no_alloc_shim` (`sym 3 cc 6`), `alloc(17, 1)` (`sym 4 cc 7`)
    v5_ipm_do prog_enter
    rd_exec 3, 6, 0, 0, (rust_no_alloc_shim_in_runtime_ctx E.hpl.runtime E.hs.runtimeCtx), rustNoAllocShimSpec, [] by
      ipm exit; exact sepConj_elim_right _ _
    ipm intro _hemp
    v5_ipm_do (repeat prog_pure)
    obtain ⟨h1a, h2a, h3a, h4a, h5a, h6a⟩ := alloc_u8_pure (n := 17) (pa := pa) (sa := sa) (by decide) (by decide) hpa hsa
    rd_exec 4, 7, 2, 1, (rust_alloc_in_runtime_ctx m pa sa E.hpl.runtime E.hs.runtimeCtx E.hm), rdlAllocSpec, [hhp] by
      ipm goal split left []; · ipm goal pure; exact ⟨h1a, h2a, h3a, h4a, h5a, h6a⟩
      ipm frame
    ipm intro aPtr
    ipm intro [pure haP, haU, haBlk, hhp1]
    rcases haP with ⟨haNe, _, haBnd⟩
    rd_step_ops
    refine rd_ipm_ite_false (fun h => haNe (beq_iff_eq.mp h)) ?_
    -- `b304`: write `"decryption failed"` into `aPtr` and `SPE` into `ab 0 + 1232..1265`, jump to `b309`
    have ha_sp : ptsToUninit aPtr 17 = (ptsToUninit aPtr 16 ∗ ptsToUninit (aPtr + 16#64) 1) :=
      ptsToUninit_add (m := 16) (n := 1) (by decide)
    ipm have [haU16, haU1] consuming [haU] by Entails.of_eq ha_sp
    ipm have [hc0, hc1, hc2, hc3, hc4, hc5, hc6] consuming [hclo] by
      Entails.of_eq (show DecClosureEnv (ab 0) smPtr remotePtr = _ from rfl)
    have hH : ((ctx ∗ ptsToU64 (rdSymAddr pl 9) .discarded 0#64) ∗
        ptsToU64 ((rdSymAddr pl 9 &&& 18446744073709547520#64) + (rdSymAddr pl 9 &&& 4095#64)) .discarded 0#64) ⊢ ctx :=
      Entails.trans (sepConj_elim_left _ _) (sepConj_elim_left _ _)
    ipm have [H, h43P] consuming [H] by ctx_extract (Entails.trans hH h43)
    ipm have [H, hb0P] consuming [H] by ctx_extract (Entails.trans hH hb0)
    v5_ipm_do prog_steps_block
    ipm have hclo consuming [hc0, hc1, hc2, hc3, hc4, hc5, hc6] by
      Entails.of_eq (show _ = DecClosureEnv (ab 0) smPtr remotePtr from rfl)
    ipm exit; refine Entails.trans (sepConj_mono_left _ (Entails.trans (AtomSep.pers_elim _) (by sep_cancel : _ ⊢ ctx))) ?_
    -- Materialize `ab 0 + 1265#64` (15 pad bytes) via `rd_materialize_post` (allowed since `b309` has `ElimUninit`!)
    refine Entails.trans ?_ (rd_materialize_post (ab 0 + 1265#64) 15)
    refine Entails.trans (by sep_perm) (sepConj_mono_right _ (AtomSep.sepForall_intro fun pad15 => sepImp_intro ?_))
    refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left fun hpad15 => sepImp_intro ?_)
    let str17 := leBytes128 (word128OfBytesLE lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.bytes 0) ++ [0x64#8]
    have ha_full : (ptsTo (aPtr + 16#64) .full [100#8] ∗
        ptsTo aPtr .full (leBytes128 (word128OfBytesLE lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.bytes 0))) =
        ptsTo aPtr .full str17 := by
      rw [show (100#8 : BitVec 8) = 0x64#8 by decide, sepConj_comm]; dsimp only [str17]
      exact (ptsTo_append (addr := aPtr) (bs1 := leBytes128 (word128OfBytesLE lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom.bytes 0)) (bs2 := [0x64#8]) (by simp)).symm
    let bs40 := leBytes64 17#64 ++ leBytes64 aPtr ++ leBytes64 17#64 ++ (2#8 :: pad15)
    have hpack40 : ∀ p : BitVec 64, (ptsToU64 (p + 8#64) .full 17#64 ∗ ptsToU64 (p + 16#64) .full aPtr ∗
          ptsToU64 (p + 24#64) .full 17#64 ∗ ptsTo (p + 32#64) .full (2#8 :: pad15)) = ptsTo (p + 8#64) .full bs40 := by
      intro p; dsimp only [bs40, ptsToU64]
      rw [List.append_assoc, List.append_assoc, ptsTo_append (addr := p + 8#64) (by simp [hpad15]),
          ptsTo_append (addr := (p + 8#64) + BitVec.ofNat 64 (leBytes64 17#64).length) (by simp [hpad15]),
          ptsTo_append (addr := ((p + 8#64) + BitVec.ofNat 64 (leBytes64 17#64).length) + BitVec.ofNat 64 (leBytes64 aPtr).length) (by simp [hpad15])]
      simp only [show (leBytes64 17#64).length = 8 by simp, show (leBytes64 aPtr).length = 8 by simp, BitVec.add_assoc, BitVec.reduceAdd]
    have h1232_bs : (ptsTo (ab 0 + 1232#64) .full (leBytes128 (word128OfBytesLE libsignal_cli_ratchet_cst16_offb0Atom.bytes 0)) ∗
        ptsTo (ab 0 + 1248#64) .full (leBytes64 aPtr) ∗ ptsTo (ab 0 + 1256#64) .full (leBytes64 17#64) ∗
        ptsTo (ab 0 + 1264#64) .full [2#8] ∗ ptsTo (ab 0 + 1265#64) .full pad15) =
        (ptsToU64 (ab 0 + 1232#64) .full (speTagBaseWord + 24#64) ∗ ptsTo (ab 0 + 1240#64) .full bs40) := by
      have h16 : ptsTo (ab 0 + 1232#64) .full (leBytes128 (word128OfBytesLE libsignal_cli_ratchet_cst16_offb0Atom.bytes 0)) =
          (ptsToU64 (ab 0 + 1232#64) .full (speTagBaseWord + 24#64) ∗ ptsToU64 (ab 0 + 1240#64) .full 17#64) := by
        dsimp only [ptsToU64]
        rw [show leBytes128 (word128OfBytesLE libsignal_cli_ratchet_cst16_offb0Atom.bytes 0) = leBytes64 (speTagBaseWord + 24#64) ++ leBytes64 17#64 by decide,
            ptsTo_append (addr := ab 0 + 1232#64) (by simp), show (leBytes64 (speTagBaseWord + 24#64)).length = 8 by simp]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have h4f0 : (ptsTo (ab 0 + 1264#64) .full [2#8] ∗ ptsTo (ab 0 + 1265#64) .full pad15) = ptsTo (ab 0 + 1264#64) .full (2#8 :: pad15) := by
        simpa only [List.singleton_append, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using
          (ptsTo_append (addr := ab 0 + 1264#64) (bs1 := [2#8]) (bs2 := pad15) (by simp [hpad15])).symm
      have hp := hpack40 (ab 0 + 1232#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp
      rw [h16, h4f0]; dsimp only [ptsToU64] at hp ⊢; rw [← hp]; sep_perm
    have hw0_24 : (9223372036854775814#64 : BitVec 64) + 18#64 = speTagBaseWord + 24#64 := by decide
    rw [hw0_24]
    have hforgAll : (DecSpillSlots (ab 0) sretPtr localPtr smPtr msgVer32 ∗
        DecClosureEnv (ab 0) smPtr remotePtr ∗
        ptsToU64 (ab 0 + 1552#64) .full 18446744073709551615#64) ⊢
        |==> (ptsToUninit (ab 0) 192 ∗ ptsToUninit (ab 0 + 1488#64) 40 ∗ ptsToUninit (ab 0 + 1552#64) 8) :=
      bupd_pair (bupd_forget_decSpillSlots (ab 0) sretPtr localPtr smPtr msgVer32)
        (bupd_pair (bupd_forget_decClosureEnv (ab 0) smPtr remotePtr) (bupd_u64_to_uninit _ _))
    have hm1280 := ptsToUninit_eq_segments (base := ab 0 + 1280#64) [208, 40] (by decide)
    have hm1552 := ptsToUninit_eq_segments (base := ab 0 + 1552#64) [8, 2184] (by decide)
    dsimp only [UninitSegments, listNatSum] at hm1280 hm1552
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm1280 hm1552
    have h17n : (17#64 : BitVec 64).toNat = 17 := rfl
    rw [h17n] at haBnd
    dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128] at *
    simp only [↓reduceDIte, h17n]
    refine Entails.trans ?_ rd_bupd_elim
    refine Entails.trans ?_ (bupd_mono (dec_err_tail_from_b309_v5 E
      (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
      (pa := pa - mallocPhysCost 17) (sa := sa - mallocSlotsCost 17) (curr := curr) (hasErr := hasErr)
      (w0 := speTagBaseWord + 24#64) (bs40 := bs40)
      (Frame := ptsTo aPtr .full str17 ∗ m.Block aPtr 17 ∗ Frame)
      hab (by dsimp only [bs40]; simp [hpad15])
      (by decide) (by decide) hret (fun pa2 sa2 h2 s2 => ?_)))
    · refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left _ hforgAll)
          (Entails.trans (bupd_frame_r _ _) (bupd_mono (by rw [hm1280, hm1552, ← ha_full, ← sepConj_assoc (ptsToU64 (ab 0 + 1232#64) _ _), ← h1232_bs]; sep_perm))))
    · refine Entails.trans ?_ (hwand pa2 sa2 h2 s2)
      dsimp only [PollReadyVecResultOwn]; rw [← hpack40 sretPtr]
      have hvec17 : (ptsToU64 (sretPtr + 8#64) .full 17#64 ∗ ptsToU64 ((sretPtr + 8#64) + 8#64) .full aPtr ∗
          ptsToU64 ((sretPtr + 8#64) + 16#64) .full 17#64 ∗ ptsTo aPtr .full str17 ∗ m.Block aPtr 17) ⊢
          RustVecU8Own m.Block (sretPtr + 8#64) .full str17 := by
        dsimp only [RustVecU8Own]; refine Entails.trans ?_ (sepExists_intro _ 17); refine Entails.trans ?_ (sepExists_intro _ aPtr)
        have hd24 : (sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
        have hsl17 : str17.length = 17 := by dsimp only [str17]; simp
        have h17_ne : (17 : Nat) ≠ 0 := by decide
        rw [pure_eq_emp ⟨hd24, by simp [hsl17], by decide, haNe, haBnd.2⟩, emp_sepConj]
        simp only [h17_ne, ↓reduceIte, hsl17, Nat.sub_self, ptsToUninit_zero, emp_sepConj, BitVec.ofNat]; dsimp only [ptsToU64]; sep_perm
      have hspe := spe_withString_own m.Block sretPtr 24 str17 (2#8 :: pad15) hsret_48 (by decide) (by simp [hpad15])
      refine Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm : _ ⊢
        (ptsToU64 sretPtr .full (speTagBaseWord + 24#64) ∗
          (ptsToU64 (sretPtr + 8#64) .full 17#64 ∗ ptsToU64 ((sretPtr + 8#64) + 8#64) .full aPtr ∗ ptsToU64 ((sretPtr + 8#64) + 16#64) .full 17#64 ∗ ptsTo aPtr .full str17 ∗ m.Block aPtr 17) ∗
          ptsTo (sretPtr + 32#64) .full (2#8 :: pad15)) ∗ m.Heap pa2 sa2 ∗ Frame) ?_
      exact sepConj_mono_left _ (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hvec17)) hspe)
  -- Close both branches (`b290` and `b287`) of `b286` into `hb299`!
  ipm have [hs0, hs58, hs60, hs78, hs80, hs98, hsa0, hsa4, hsa8] consuming [hsp] by
    Entails.of_eq (show DecSpillSlots (ab 0) sretPtr localPtr smPtr msgVer32 = _ from rfl)
  by_cases hcw : (cw0 + 1#64 == 0#64) = true
  · refine rd_ipm_ite_true hcw ?_
    v5_ipm_do prog_steps_block
    ipm have hsp consuming [hs0, hs58, hs60, hs78, hs80, hs98, hsa0, hsa4, hsa8] by
      Entails.of_eq (show _ = DecSpillSlots (ab 0) sretPtr localPtr smPtr msgVer32 from rfl)
    ipm exit
    dsimp only [Val.encodeLE, ptsToU64] at hb299 ⊢
    refine Entails.trans (sepConj_mono_left _ (Entails.trans (AtomSep.pers_elim _) (Entails.trans (sepConj_elim_left _ _) (sepConj_elim_left _ _))))
      (Entails.trans (by sep_perm) hb299)
  · refine rd_ipm_ite_false hcw ?_
    v5_ipm_do prog_steps_block
    ipm have hsp consuming [hs0, hs58, hs60, hs78, hs80, hs98, hsa0, hsa4, hsa8] by
      Entails.of_eq (show _ = DecSpillSlots (ab 0) sretPtr localPtr smPtr msgVer32 from rfl)
    ipm exit
    dsimp only [Val.encodeLE, ptsToU64] at hb299 ⊢
    refine Entails.trans (sepConj_mono_left _ (Entails.trans (AtomSep.pers_elim _) (Entails.trans (sepConj_elim_left _ _) (sepConj_elim_left _ _))))
      (Entails.trans (by sep_perm) hb299)

/-- `session_version` mismatch path `b56 -> b57 -> b58 -> b59 -> b60`: logs via `closure0`, pushes
`InvalidVersion` SPE into `DecSpeVecOwn`, drops cloned `SessionStructure`, and calls `dec_fail_from_b60_v5`. -/
theorem dec_ver_mismatch_b56_v5 {F : ShaCompress} {K : MlKem} {abortEnv abortPre : SepProp}
    (E : RdEnv (ctx := ctx) m F K pops sops abortEnv abortPre)
    {sp0 fp rcLen sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64}
    {msgVer32 : BitVec 32} {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {pa sa : Nat} {curr : Option ProtoSessionData} {sd' : ProtoSessionData} {Frame Out : SepProp}
    (hab : RdHab sp0 ab) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : pops.callPhys + mallocPhysCost 17 ≤ pa) (hsa : pops.callSlots + mallocSlotsCost 17 ≤ sa)
    (hret : (|==> (ptsToUninit (ab 0) 3744 ∗ Out)) ⊢ retPost [])
    (hwand : ∀ pa' sa', pa - (pops.callPhys + mallocPhysCost 17) ≤ pa' →
      sa - (pops.callSlots + mallocSlotsCost 17) ≤ sa' →
      PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗ DecSpillSlots (ab 0) sretPtr localPtr smPtr msgVer32 ∗
      DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
      RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
      OptSessionStructureOwn m.Block (ab 0 + 344#64) .full curr ∗
      ptsToUninit (ab 0 + 688#64) 80 ∗ DecWakerCtx (ab 0) pl ∗
      ptsToUninit (ab 0 + 792#64) 696 ∗ DecClosureEnv (ab 0) smPtr remotePtr ∗
      DecSpeVecOwn m.Block (ab 0) false ∗ ptsToUninit (ab 0 + 1552#64) 1712 ∗
      SessionStructureOwn m.Block (ab 0 + 3264#64) .full sd' ∗
      ptsToUninit (ab 0 + 3608#64) 136 ∗ m.Heap pa sa ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 56
        [.int .w64 fp, .int .w64 rcLen, .int .w64 (msgVer32.zeroExtend 64)] := by
  have h1552_sp := ptsToUninit_eq_segments (base := ab 0 + 1552#64) [8, 4, 36, 1664] (by decide)
  dsimp only [UninitSegments, listNatSum] at h1552_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1552_sp
  rw [h1552_sp]; dsimp only [DecSpeVecOwn]; simp only [sepConj_assoc]
  ipm enter as [hctxP, hsr, hsp, harg, hprev, hcurr, hu688, hwk, hu792, hclo,
    hcap, hbuf, hlen, hu1552, hu1560, hu1564, hu1600, hsd', hu3608, hhp, hfr]
  v5_ipm_do (prog_enter; repeat (first | prog_pure | prog_store))
  rd_exec 23, 10, 5, 0, (closure0_atom_rd_ok E.hctx E.hproto.maxLogOff), closure0Spec, [] by
    ipm exit; exact sepConj_elim_right _ _
  ipm intro _hemp
  rd_step_ops
  -- `len = cap = 0` -> `b57` calls `RawVec<SPE>::grow_one`
  v5_ipm_do (prog_enter; repeat prog_pure)
  have h5f8_al : (ab 0 + 1528#64).toNat % 8 = 0 := ab0_align8 hab 1528 (by decide)
  have h5f8_16 : (ab 0 + 1528#64).toNat + 16 ≤ 2 ^ 64 := ab0_bound hab 1528 16 (by decide)
  have hbuf' : ptsToU64 (ab 0 + 1536#64) .full 8#64 = ptsToU64 (ab 0 + 1528#64 + 8#64) .full 8#64 := by
    rw [ab_add (ab 0) (a := 1528) (b := 8) (c := 1536) rfl]
  ipm have hbuf consuming [hbuf] by Entails.of_eq hbuf'
  rd_exec 24, 11, 1, 0, (E.hproto.grow_one_spe_ok (ab 0 + 1528#64) 8#64 0 [] pa sa (by decide)),
      rawVecGrowOneSpec, [hcap, hbuf, hhp] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, h5f8_al, h5f8_16, by decide, by decide, by decide, by omega, by omega⟩
    simp only [↓reduceIte, emp_sepConj]; ipm frame
  ipm intro ⟨pure newCap, pure newBufPtr, pure pa1, pure sa1, pure hgp,
    hcap1, hbuf1, _, hnewU, hnewBlk, hhp1⟩
  rcases hgp with ⟨h0lt, hc63, h48_63, hbufNe, hbufAl, hbufBnd, hpa1, hsa1⟩
  v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
  -- Forget `ptsToU32 (ab 0 + 1560#64)` -> `ptsToUninit`, merge `[4, 36] = 40`, materialize `pl40`, then run `b58`
  ipm exit
  have hforg4 : (ptsTo (ab 0 + 1560#64) .full (leBytes32 msgVer32) ∗
      ptsToUninit (ab 0 + 1564#64) 36) ⊢ |==> ptsToUninit (ab 0 + 1560#64) 40 := by
    have hm := ptsToUninit_eq_segments (base := ab 0 + 1560#64) [4, 36] (by decide)
    dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
    rw [hm]; refine Entails.trans ?_ (bupd_frame_r _ _)
    exact sepConj_mono_left _ (stackFrame_ptsTo_to_uninit_len (by simp))
  dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128] at *; simp only [↓reduceDIte]
  refine Entails.trans ?_ rd_bupd_elim
  refine Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left _ hforg4) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
  refine Entails.trans ?_ (rd_materialize_post (ab 0 + 1560#64) 40)
  refine Entails.trans (by sep_perm) (sepConj_mono_right _ (AtomSep.sepForall_intro fun pl40 => sepImp_intro ?_))
  refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left fun hpl40 => sepImp_intro ?_)
  simp only [sepConj_assoc]
  let bs48 := leBytes64 (speTagBaseWord + 6#64) ++ pl40
  have hbs48_len : bs48.length = 48 := by dsimp only [bs48]; simp [hpl40]
  have h1552_48 : (ptsTo (ab 0 + 1552#64) .full (leBytes64 (bvInsertBits 48 16 6#64 32768#64)) ∗
      ptsTo (ab 0 + 1560#64) .full pl40) =
      (ptsToU128 (ab 0 + 1552#64) .full (word128OfBytesLE bs48 0) ∗
        ptsToU128 (ab 0 + 1568#64) .full (word128OfBytesLE (bs48.drop 16) 0) ∗
        ptsToU128 (ab 0 + 1584#64) .full (word128OfBytesLE (bs48.drop 32) 0)) := by
    rw [show bvInsertBits 48 16 6#64 32768#64 = speTagBaseWord + 6#64 by decide]
    have ha := (ptsTo_append (addr := ab 0 + 1552#64) (dq := .full) (bs1 := leBytes64 (speTagBaseWord + 6#64)) (bs2 := pl40) (by simp [hpl40])).symm
    rw [show (leBytes64 (speTagBaseWord + 6#64)).length = 8 by simp] at ha; simp only [BitVec.add_assoc, BitVec.reduceAdd] at ha
    rw [ha]; simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split_ptsTo_48_u128 (ab 0 + 1552#64) hbs48_len
  have hbuf_sp : ptsToUninit (newBufPtr + BitVec.ofNat 64 ([] : List (BitVec 8)).length) (48 * newCap - ([] : List (BitVec 8)).length) =
      (ptsToUninit newBufPtr 16 ∗ ptsToUninit (newBufPtr + 16#64) 16 ∗ ptsToUninit (newBufPtr + 32#64) 16 ∗
        ptsToUninit (newBufPtr + 48#64) (48 * newCap - 48)) := by
    simp only [List.length_nil, BitVec.add_zero, Nat.sub_zero]
    have h := ptsToUninit_eq_segments (base := newBufPtr) [16, 16, 16, 48 * newCap - 48] (by dsimp only [listNatSum]; omega)
    dsimp only [UninitSegments, listNatSum] at h; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
    rwa [show 16 + (16 + (16 + (48 * newCap - 48 + 0))) = 48 * newCap by omega] at h
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (ab 0 + 1560#64) .full pl40 ∗ □ ctx ∗ ptsToUninit sretPtr 48 ∗
    DecSpillSlots (ab 0) sretPtr localPtr smPtr msgVer32 ∗
    DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
    RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
    OptSessionStructureOwn m.Block (ab 0 + 344#64) .full curr ∗
    ptsToUninit (ab 0 + 688#64) 80 ∗ DecWakerCtx (ab 0) pl ∗
    ptsToUninit (ab 0 + 792#64) 696 ∗ DecClosureEnv (ab 0) smPtr remotePtr ∗
    ptsToU64 (ab 0 + 1544#64) .full 0#64 ∗
    ptsTo (ab 0 + 1552#64) .full (leBytes64 (bvInsertBits 48 16 6#64 32768#64)) ∗
    ptsToUninit (ab 0 + 1600#64) 1664 ∗ SessionStructureOwn m.Block (ab 0 + 3264#64) .full sd' ∗
    ptsToUninit (ab 0 + 3608#64) 136 ∗ Frame ∗
    ptsToU64 (ab 0 + 1528#64) .full (BitVec.ofNat 64 newCap) ∗
    ptsToU64 (ab 0 + 1528#64 + 8#64) .full newBufPtr ∗
    ptsToUninit (newBufPtr + BitVec.ofNat 64 ([] : List (BitVec 8)).length) (48 * newCap - ([] : List (BitVec 8)).length) ∗
    m.Block newBufPtr (48 * newCap) ∗ m.Heap pa1 sa1) ?_
  ipm enter as [hpl40p, hctxP, hsr, hsp, harg, hprev, hcurr, hu688, hwk, hu792, hclo, hlen,
    h1552w, hu1600, hsd', hu3608, hfr, hcap1, hbuf1, hnewU, hnewBlk, hhp1]
  ipm have [h1552a, h1568a, h1584a] consuming [h1552w, hpl40p] by Entails.of_eq h1552_48
  ipm have hbuf1 consuming [hbuf1] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1528) (b := 8) (c := 1536) rfl] : ptsToU64 (ab 0 + 1528#64 + 8#64) .full newBufPtr = ptsToU64 (ab 0 + 1536#64) .full newBufPtr)
  ipm have [hnb0, hnb16, hnb32, hnbTail] consuming [hnewU] by Entails.of_eq hbuf_sp
  -- `b58`: copies 48 bytes from `ab 0 + 1552` to `newBufPtr` (since `len = 0`), sets `len := 1`, jumps to `b59`
  v5_ipm_do (prog_enter; repeat (first | prog_pure | prog_load))
  ipm have hnb0 consuming [hnb0] by Entails.of_eq (by rw [show newBufPtr + 0#64 * BitVec.zeroExtend 64 48#32 = newBufPtr by bv_omega] : ptsToUninit newBufPtr 16 = ptsToUninit (newBufPtr + 0#64 * BitVec.zeroExtend 64 48#32) 16)
  ipm have hnb16 consuming [hnb16] by Entails.of_eq (by rw [show newBufPtr + 0#64 * BitVec.zeroExtend 64 48#32 + 16#64 = newBufPtr + 16#64 by bv_omega] : ptsToUninit (newBufPtr + 16#64) 16 = ptsToUninit (newBufPtr + 0#64 * BitVec.zeroExtend 64 48#32 + 16#64) 16)
  ipm have hnb32 consuming [hnb32] by Entails.of_eq (by rw [show newBufPtr + 0#64 * BitVec.zeroExtend 64 48#32 + 32#64 = newBufPtr + 32#64 by bv_omega] : ptsToUninit (newBufPtr + 32#64) 16 = ptsToUninit (newBufPtr + 0#64 * BitVec.zeroExtend 64 48#32 + 32#64) 16)
  rd_step_ops
  -- `b59`: drops cloned `SessionStructure` at `ab 0 + 3264#64`, loads `[ab 0 + 328]`, jumps to `b60`
  v5_ipm_do (prog_enter; repeat prog_pure)
  rd_exec 25, 11, 1, 0, (drop_glue_session_structure_rd_ok m (ab 0 + 3264#64) sd' pa1 sa1 E.hpl E.hctx E.hs.runtimeCtx E.hm),
      dropGlueSessionStructureSpec, [hsd', hhp1] by
    ipm goal split left []; · ipm goal pure; rfl
    ipm frame
  ipm intro [hu3264, hhp2]
  ipm have ⟨pure pb, [hpb, hplen], hprevBack⟩ consuming [hprev] by peek_empty_vecVec m.Block (ab 0)
  rd_step_ops
  ipm have hprev consuming [hpb, hplen, hprevBack] by sepImp_apply2
  ipm exit
  -- Pack `DecSpeVecOwn m.Block (ab 0) true`, forget `[1552..1600]` -> `ptsToUninit (ab 0 + 1552#64) 48`, merge `2192`, call `dec_fail_from_b60_v5`
  have hbuf_spe : (ptsTo (newBufPtr + 0#64 * BitVec.zeroExtend 64 48#32) .full (leBytes128 (word128OfBytesLE bs48 0)) ∗
      ptsTo (newBufPtr + 0#64 * BitVec.zeroExtend 64 48#32 + 16#64) .full (leBytes128 (word128OfBytesLE (bs48.drop 16) 0)) ∗
      ptsTo (newBufPtr + 0#64 * BitVec.zeroExtend 64 48#32 + 32#64) .full (leBytes128 (word128OfBytesLE (bs48.drop 32) 0))) ⊢
      SignalProtocolErrorAnyOwn m.Block newBufPtr .full := by
    rw [show newBufPtr + 0#64 * BitVec.zeroExtend 64 48#32 = newBufPtr by bv_omega]
    change (ptsToU128 newBufPtr .full _ ∗ ptsToU128 (newBufPtr + 16#64) .full _ ∗ ptsToU128 (newBufPtr + 32#64) .full _) ⊢ _
    rw [← split_ptsTo_48_u128 newBufPtr hbs48_len]; dsimp only [bs48]
    rw [ptsTo_append (addr := newBufPtr) (dq := .full) (by simp [hpl40]), show (leBytes64 (speTagBaseWord + 6#64)).length = 8 by simp]
    exact spe_copy_tag_own m.Block newBufPtr 6 (by omega) (by decide) hpl40
  have hspeVec : (ptsToU64 (ab 0 + 1528#64) .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (ab 0 + 1536#64) .full newBufPtr ∗ ptsTo (ab 0 + 1544#64) .full (leBytes64 (0#64 + 1#64)) ∗
      SignalProtocolErrorAnyOwn m.Block newBufPtr .full ∗
      ptsToUninit (newBufPtr + 48#64) (48 * newCap - 48) ∗ m.Block newBufPtr (48 * newCap)) ⊢
      DecSpeVecOwn m.Block (ab 0) true := by
    dsimp only [DecSpeVecOwn]; refine Entails.trans ?_ (sepExists_intro _ newCap); refine Entails.trans ?_ (sepExists_intro _ newBufPtr)
    rw [pure_eq_emp ⟨by omega, hc63, h48_63, hbufNe, hbufAl, hbufBnd⟩, emp_sepConj, show (0#64 : BitVec 64) + 1#64 = 1#64 by decide]
    dsimp only [ptsToU64]; sep_perm
  have hforg48 : (ptsToU128 (ab 0 + 1552#64) .full (word128OfBytesLE bs48 0) ∗
      ptsToU128 (ab 0 + 1568#64) .full (word128OfBytesLE (bs48.drop 16) 0) ∗
      ptsToU128 (ab 0 + 1584#64) .full (word128OfBytesLE (bs48.drop 32) 0)) ⊢
      |==> ptsToUninit (ab 0 + 1552#64) 48 := by
    have hm := ptsToUninit_eq_segments (base := ab 0 + 1552#64) [16, 16, 16] (by decide)
    dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
    rw [hm]; exact bupd_pair (bupd_u128_to_uninit _ _) (bupd_pair (bupd_u128_to_uninit _ _) (bupd_u128_to_uninit _ _))
  have hm1552 := ptsToUninit_eq_segments (base := ab 0 + 1552#64) [48, 1664, 344, 136] (by decide)
  dsimp only [UninitSegments, listNatSum] at hm1552; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm1552
  dsimp only [Val.encodeLE] at *
  refine Entails.trans ?_ rd_bupd_elim
  refine Entails.trans ?_ (bupd_mono (dec_fail_from_b60_v5 E
    (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
    (msgVer32 := msgVer32) (pa := pa1) (sa := sa1) (curr := curr) (hasErr := true) (Frame := Frame)
    hab hsret_48 (by omega) (by omega) hret
    (fun pa3 sa3 h3 s3 => hwand pa3 sa3 (by omega) (by omega))))
  refine Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left _ hforg48) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hbuf_spe) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hspeVec) ?_)
  refine Entails.trans (by rw [hm1552]; sep_perm) (sepConj_mono_left _ (AtomSep.pers_elim _))

/-- `try_decrypt_with_state` error dispatch `b262`:
- `w0 == 0x8000000000000017` (`DuplicatedMessage`) -> `b308` (`drop<SessStruct>`) -> `b309` (`dec_err_tail_from_b309_v5`),
- otherwise -> `b263 -> b264 -> b265 -> b59 -> b60` (`dec_fail_from_b60_v5`). -/
theorem dec_try_err_b262_v5 {F : ShaCompress} {K : MlKem} {abortEnv abortPre : SepProp}
    (E : RdEnv (ctx := ctx) m F K pops sops abortEnv abortPre)
    {sp0 w0 v0 v1 fp v3 v4 v5 sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64}
    {msgVer32 : BitVec 32} {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {pa sa : Nat} {curr : Option ProtoSessionData} {sd' : ProtoSessionData}
    {bs40 : List (BitVec 8)} {Frame Out : SepProp}
    (hab : RdHab sp0 ab) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hbs40 : bs40.length = 40) (hw0_nr : IsNonReadyPollWord w0)
    (hpa : pops.callPhys + mallocPhysCost 17 ≤ pa) (hsa : pops.callSlots + mallocSlotsCost 17 ≤ sa)
    (hret : (|==> (ptsToUninit (ab 0) 3744 ∗ Out)) ⊢ retPost [])
    (hwand : ∀ pa' sa', pa - (pops.callPhys + mallocPhysCost 17) ≤ pa' →
      sa - (pops.callSlots + mallocSlotsCost 17) ≤ sa' →
      PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗ DecSpillSlots (ab 0) sretPtr localPtr smPtr msgVer32 ∗
      DecArgSlots (ab 0) pl smPtr remotePtr localPtr sessPtr idPtr ∗
      RustVecVecU8Own m.Block (ab 0 + 320#64) .full [] ∗
      OptSessionStructureOwn m.Block (ab 0 + 344#64) .full curr ∗
      ptsToUninit (ab 0 + 688#64) 80 ∗ DecWakerCtx (ab 0) pl ∗
      ptsToUninit (ab 0 + 792#64) 440 ∗
      ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsTo (ab 0 + 1240#64) .full bs40 ∗
      (if w0 == 0x8000000000000017#64 then emp
       else (ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsTo (ab 0 + 1240#64) .full bs40) -∗
         SignalProtocolErrorAnyOwn m.Block (ab 0 + 1232#64) .full) ∗
      ptsToUninit (ab 0 + 1280#64) 208 ∗ DecClosureEnv (ab 0) smPtr remotePtr ∗
      DecSpeVecOwn m.Block (ab 0) false ∗ ptsToUninit (ab 0 + 1552#64) 1712 ∗
      SessionStructureOwn m.Block (ab 0 + 3264#64) .full sd' ∗
      ptsToUninit (ab 0 + 3608#64) 136 ∗ m.Heap pa sa ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 262
        [.int .w64 w0, .int .w64 v0, .int .w64 v1, .int .w64 fp, .int .w64 v3, .int .w64 v4, .int .w64 v5] := by
  have hdupVal : bvInsertBits 48 16 6#64 32768#64 + 17#64 = 0x8000000000000017#64 := by decide
  have h3264_al : (ab 0 + 3264#64).toNat % 8 = 0 := ab0_align8 hab 3264 (by decide)
  have h3264_b : (ab 0 + 3264#64).toNat + 344 ≤ 2 ^ 64 := ab0_bound hab 3264 344 (by decide)
  ipm enter as [hctxP, hsr, hsp, harg, hprev, hcurr, hu688, hwk, hu792, hw0p, hbs40p, hwSpe,
    hu1280, hclo, hspeVec, hu1552, hsd', hu3608, hhp, hfr]
  ipm have [hs0, hs58, hs60, hs78, hs80, hs98, hsa0, hsa4, hsa8] consuming [hsp] by
    Entails.of_eq (show DecSpillSlots (ab 0) sretPtr localPtr smPtr msgVer32 = _ from rfl)
  v5_ipm_do prog_steps_block
  ipm have hsp consuming [hs0, hs58, hs60, hs78, hs80, hs98, hsa0, hsa4, hsa8] by
    Entails.of_eq (show _ = DecSpillSlots (ab 0) sretPtr localPtr smPtr msgVer32 from rfl)
  by_cases hdup : w0 = 0x8000000000000017#64
  · subst hdup
    rd_br_true decide
    -- `b308`: drops cloned `SessionStructure` at `ab 0 + 3264#64`, jumps to `b309`
    v5_ipm_do (prog_enter; repeat prog_pure)
    rd_exec 25, 11, 1, 0, (drop_glue_session_structure_rd_ok m (ab 0 + 3264#64) sd' pa sa E.hpl E.hctx E.hs.runtimeCtx E.hm),
        dropGlueSessionStructureSpec, [hsd', hhp] by
      ipm goal split left []; · ipm goal pure; rfl
      ipm frame
    ipm intro [hu3264, hhp1]
    v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
    ipm exit
    have hforgAll : (DecSpillSlots (ab 0) sretPtr localPtr smPtr msgVer32 ∗
        DecClosureEnv (ab 0) smPtr remotePtr) ⊢
        |==> (ptsToUninit (ab 0) 192 ∗ ptsToUninit (ab 0 + 1488#64) 40) :=
      bupd_pair (bupd_forget_decSpillSlots (ab 0) sretPtr localPtr smPtr msgVer32)
        (bupd_forget_decClosureEnv (ab 0) smPtr remotePtr)
    have hm1280 := ptsToUninit_eq_segments (base := ab 0 + 1280#64) [208, 40] (by decide)
    have hm1552 := ptsToUninit_eq_segments (base := ab 0 + 1552#64) [1712, 344, 136] (by decide)
    dsimp only [UninitSegments, listNatSum] at hm1280 hm1552
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm1280 hm1552
    have h309B : AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 309
        [.int .w64 v0, .int .w64 sretPtr, .int .w64 (9223372036854775814#64 + 17#64), .int .w64 v5, .int .w64 (ab 0 + 192#64)]) :=
      rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 1544, [])] .w64 0 _ (by rfl) (by rfl)
    refine Entails.trans ?_ (rd_bupd_elim (h := h309B))
    rw [show (9223372036854775814#64 : BitVec 64) + 17#64 = 0x8000000000000017#64 by decide]
    refine Entails.trans ?_ (bupd_mono (dec_err_tail_from_b309_v5 E
      (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
      (pa := pa) (sa := sa) (curr := curr) (hasErr := false) (Frame := Frame)
      hab hbs40 (by decide) (by decide) hret (fun pa2 sa2 h2 s2 => ?_)))
    · refine Entails.trans (by rw [show ((0x8000000000000017#64 : BitVec 64) == 0x8000000000000017#64) = true by decide]; simp only [↓reduceIte, sepConj_emp]; sep_perm)
        (Entails.trans (sepConj_mono_left _ hforgAll)
          (Entails.trans (bupd_frame_r _ _) (bupd_mono
            (Entails.trans (by rw [hm1280, hm1552]; sep_perm) (sepConj_mono_left _ (AtomSep.pers_elim _))))))
    · refine Entails.trans ?_ (hwand pa2 sa2 (by omega) (by omega))
      dsimp only [PollReadyVecResultOwn]
      have hspe := spe_copy_tag_own m.Block sretPtr 23 hsret_48 (by decide) hbs40
      rw [show speTagBaseWord + BitVec.ofNat 64 23 = 0x8000000000000017#64 by decide] at hspe
      refine Entails.trans (by sep_perm) (sepConj_mono_left _ hspe)
  · have hne17b : (w0 == 0x8000000000000017#64) = false := beq_eq_false_iff_ne.mpr hdup
    refine rd_ipm_ite_false (fun h => hdup (by have := beq_iff_eq.mp h; bv_omega)) ?_
    -- `b263`: copy 48-byte SPE from `ab 0 + 1232` to `ab 0 + 2912`, call `closure0`, then `b264` (`grow_one`), `b265` (`msgType = 2` -> `b59`), `b59` (`drop`), `b60`
    let bs48 := leBytes64 w0 ++ bs40
    have hbs48_len : bs48.length = 48 := by dsimp only [bs48]; simp [hbs40]
    have h1232_48 : (ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsTo (ab 0 + 1240#64) .full bs40) =
        (ptsToU128 (ab 0 + 1232#64) .full (word128OfBytesLE bs48 0) ∗
          ptsToU128 (ab 0 + 1248#64) .full (word128OfBytesLE (bs48.drop 16) 0) ∗
          ptsToU128 (ab 0 + 1264#64) .full (word128OfBytesLE (bs48.drop 32) 0)) := by
      have ha := (ptsTo_append (addr := ab 0 + 1232#64) (dq := .full) (bs1 := leBytes64 w0) (bs2 := bs40) (by simp [hbs40])).symm
      rw [show (leBytes64 w0).length = 8 by simp] at ha; simp only [BitVec.add_assoc, BitVec.reduceAdd] at ha
      dsimp only [ptsToU64]; rw [ha]
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split_ptsTo_48_u128 (ab 0 + 1232#64) hbs48_len
    have hu1552_sp := ptsToUninit_eq_segments (base := ab 0 + 1552#64) [1360, 16, 16, 16, 304] (by decide)
    dsimp only [UninitSegments, listNatSum] at hu1552_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hu1552_sp
    ipm have [h1232a, h1248a, h1264a] consuming [hw0p, hbs40p] by Entails.of_eq h1232_48
    ipm have [hu1552a, hu2912, hu2928, hu2944, hu2960] consuming [hu1552] by Entails.of_eq hu1552_sp
    ipm have [hcap, hbuf, hlen] consuming [hspeVec] by
      Entails.of_eq (show DecSpeVecOwn m.Block (ab 0) false = _ from rfl)
    v5_ipm_do (prog_enter; repeat (first | prog_pure | prog_load | prog_store))
    rd_exec 23, 10, 5, 0, (closure0_atom_rd_ok E.hctx E.hproto.maxLogOff), closure0Spec, [] by
      ipm exit; exact sepConj_elim_right _ _
    ipm intro _hemp
    rd_step_ops
    -- `b264`: `RawVec<SPE>::grow_one`
    v5_ipm_do (prog_enter; repeat prog_pure)
    have h5f8_al : (ab 0 + 1528#64).toNat % 8 = 0 := ab0_align8 hab 1528 (by decide)
    have h5f8_16 : (ab 0 + 1528#64).toNat + 16 ≤ 2 ^ 64 := ab0_bound hab 1528 16 (by decide)
    ipm have hbuf consuming [hbuf] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1528) (b := 8) (c := 1536) rfl] : ptsToU64 (ab 0 + 1536#64) .full 8#64 = ptsToU64 (ab 0 + 1528#64 + 8#64) .full 8#64)
    rd_exec 24, 11, 1, 0, (E.hproto.grow_one_spe_ok (ab 0 + 1528#64) 8#64 0 [] pa sa (by decide)),
        rawVecGrowOneSpec, [hcap, hbuf, hhp] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, h5f8_al, h5f8_16, by decide, by decide, by decide, by omega, by omega⟩
      simp only [↓reduceIte, emp_sepConj]; ipm frame
    ipm intro ⟨pure newCap, pure newBufPtr, pure pa1, pure sa1, pure hgp,
      hcap1, hbuf1, _, hnewU, hnewBlk, hhp1⟩
    rcases hgp with ⟨h0lt, hc63, h48_63, hbufNe, hbufAl, hbufBnd, hpa1, hsa1⟩
    v5_ipm_do (dsimp only [ProofLib.V4.wpOps]; prog_term)
    -- Relocate `SignalProtocolErrorAnyOwn` from `ab 0 + 1232#64` to `newBufPtr` BEFORE `b265` copies the 48 bytes!
    have hpackSpe : (ptsToU128 (ab 0 + 1232#64) .full (word128OfBytesLE bs48 0) ∗
        ptsToU128 (ab 0 + 1248#64) .full (word128OfBytesLE (bs48.drop 16) 0) ∗
        ptsToU128 (ab 0 + 1264#64) .full (word128OfBytesLE (bs48.drop 32) 0) ∗
        (if w0 == 0x8000000000000017#64 then emp
         else (ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsTo (ab 0 + 1240#64) .full bs40) -∗
           SignalProtocolErrorAnyOwn m.Block (ab 0 + 1232#64) .full)) ⊢
        SignalProtocolErrorAnyOwn m.Block (ab 0 + 1232#64) .full := by
      rw [hne17b]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hre : (ptsToU128 (ab 0 + 1232#64) .full (word128OfBytesLE bs48 0) ∗
          ptsToU128 (ab 0 + 1248#64) .full (word128OfBytesLE (bs48.drop 16) 0) ∗
          ptsToU128 (ab 0 + 1264#64) .full (word128OfBytesLE (bs48.drop 32) 0) ∗
          ((ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsTo (ab 0 + 1240#64) .full bs40) -∗
            SignalProtocolErrorAnyOwn m.Block (ab 0 + 1232#64) .full)) =
          ((ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsTo (ab 0 + 1240#64) .full bs40) ∗
           ((ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsTo (ab 0 + 1240#64) .full bs40) -∗
            SignalProtocolErrorAnyOwn m.Block (ab 0 + 1232#64) .full)) := by
        rw [h1232_48]; sep_perm
      rw [hre]; exact sepImp_apply1
    ipm have hspe1232 consuming [h1232a, h1248a, h1264a, hwSpe] by hpackSpe
    have hnb48 : newBufPtr.toNat + 48 ≤ 2 ^ 64 := by have : 48 ≤ 48 * newCap := by omega
                                                     omega
    ipm have ⟨pure bs48', pure hbs48', hbs48'Pts, hnewSpeBack⟩ consuming [hspe1232] by
      (relocAt_of_relocHead (relocHead_speAny m.Block) (by decide)) (ab 0 + 1232#64) newBufPtr hnb48
    ipm have [h1232b, h1248b, h1264b] consuming [hbs48'Pts] by Entails.of_eq (split_ptsTo_48_u128 (ab 0 + 1232#64) hbs48')
    -- `b265`: copies `[1232..1280]` (`bs48'`) into `newBufPtr`, checks `msgType == 2` (`true`), jumps to `b59`
    have hbuf_sp : ptsToUninit (newBufPtr + BitVec.ofNat 64 ([] : List (BitVec 8)).length) (48 * newCap - ([] : List (BitVec 8)).length) =
        (ptsToUninit newBufPtr 16 ∗ ptsToUninit (newBufPtr + 16#64) 16 ∗ ptsToUninit (newBufPtr + 32#64) 16 ∗
          ptsToUninit (newBufPtr + 48#64) (48 * newCap - 48)) := by
      simp only [List.length_nil, BitVec.add_zero, Nat.sub_zero]
      have h := ptsToUninit_eq_segments (base := newBufPtr) [16, 16, 16, 48 * newCap - 48] (by dsimp only [listNatSum]; omega)
      dsimp only [UninitSegments, listNatSum] at h; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
      rwa [show 16 + (16 + (16 + (48 * newCap - 48 + 0))) = 48 * newCap by omega] at h
    ipm have hbuf1 consuming [hbuf1] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1528) (b := 8) (c := 1536) rfl] : ptsToU64 (ab 0 + 1528#64 + 8#64) .full newBufPtr = ptsToU64 (ab 0 + 1536#64) .full newBufPtr)
    ipm have [hnb0, hnb16, hnb32, hnbTail] consuming [hnewU] by Entails.of_eq hbuf_sp
    ipm have [hc0, hc1, hc2, hc3, hc4, hc5, hc6] consuming [hclo] by
      Entails.of_eq (show DecClosureEnv (ab 0) smPtr remotePtr = _ from rfl)
    v5_ipm_do (prog_enter; repeat (first | prog_pure | prog_load))
    ipm have hnb0 consuming [hnb0] by Entails.of_eq (by rw [show newBufPtr + 0#64 * BitVec.zeroExtend 64 48#32 = newBufPtr by bv_omega] : ptsToUninit newBufPtr 16 = ptsToUninit (newBufPtr + 0#64 * BitVec.zeroExtend 64 48#32) 16)
    ipm have hnb16 consuming [hnb16] by Entails.of_eq (by rw [show newBufPtr + 0#64 * BitVec.zeroExtend 64 48#32 + 16#64 = newBufPtr + 16#64 by bv_omega] : ptsToUninit (newBufPtr + 16#64) 16 = ptsToUninit (newBufPtr + 0#64 * BitVec.zeroExtend 64 48#32 + 16#64) 16)
    ipm have hnb32 consuming [hnb32] by Entails.of_eq (by rw [show newBufPtr + 0#64 * BitVec.zeroExtend 64 48#32 + 32#64 = newBufPtr + 32#64 by bv_omega] : ptsToUninit (newBufPtr + 32#64) 16 = ptsToUninit (newBufPtr + 0#64 * BitVec.zeroExtend 64 48#32 + 32#64) 16)
    rd_step_ops
    ipm have hclo consuming [hc0, hc1, hc2, hc3, hc4, hc5, hc6] by
      Entails.of_eq (show _ = DecClosureEnv (ab 0) smPtr remotePtr from rfl)
    -- `b59`: drops cloned `SessionStructure` at `ab 0 + 3264#64`, loads `[ab 0 + 328]`, jumps to `b60`
    v5_ipm_do (prog_enter; repeat prog_pure)
    rd_exec 25, 11, 1, 0, (drop_glue_session_structure_rd_ok m (ab 0 + 3264#64) sd' pa1 sa1 E.hpl E.hctx E.hs.runtimeCtx E.hm),
        dropGlueSessionStructureSpec, [hsd', hhp1] by
      ipm goal split left []; · ipm goal pure; rfl
      ipm frame
    ipm intro [hu3264, hhp2]
    ipm have ⟨pure pb, [hpb, hplen], hprevBack⟩ consuming [hprev] by peek_empty_vecVec m.Block (ab 0)
    rd_step_ops
    ipm have hprev consuming [hpb, hplen, hprevBack] by sepImp_apply2
    ipm exit
    have hbuf_spe : ((ptsTo newBufPtr .full bs48' -∗ SignalProtocolErrorAnyOwn m.Block newBufPtr .full) ∗
        ptsTo (newBufPtr + 0#64 * BitVec.zeroExtend 64 48#32) .full (leBytes128 (word128OfBytesLE bs48' 0)) ∗
        ptsTo (newBufPtr + 0#64 * BitVec.zeroExtend 64 48#32 + 16#64) .full (leBytes128 (word128OfBytesLE (bs48'.drop 16) 0)) ∗
        ptsTo (newBufPtr + 0#64 * BitVec.zeroExtend 64 48#32 + 32#64) .full (leBytes128 (word128OfBytesLE (bs48'.drop 32) 0))) ⊢
        SignalProtocolErrorAnyOwn m.Block newBufPtr .full := by
      rw [show newBufPtr + 0#64 * BitVec.zeroExtend 64 48#32 = newBufPtr by bv_omega]
      change (_ ∗ ptsToU128 newBufPtr .full _ ∗ ptsToU128 (newBufPtr + 16#64) .full _ ∗ ptsToU128 (newBufPtr + 32#64) .full _) ⊢ _
      rw [← split_ptsTo_48_u128 newBufPtr hbs48']; exact sepImp_mp _ _
    have hspeVec : (ptsToU64 (ab 0 + 1528#64) .full (BitVec.ofNat 64 newCap) ∗
        ptsToU64 (ab 0 + 1536#64) .full newBufPtr ∗ ptsTo (ab 0 + 1544#64) .full (leBytes64 (0#64 + 1#64)) ∗
        SignalProtocolErrorAnyOwn m.Block newBufPtr .full ∗
        ptsToUninit (newBufPtr + 48#64) (48 * newCap - 48) ∗ m.Block newBufPtr (48 * newCap)) ⊢
        DecSpeVecOwn m.Block (ab 0) true := by
      dsimp only [DecSpeVecOwn]; refine Entails.trans ?_ (sepExists_intro _ newCap); refine Entails.trans ?_ (sepExists_intro _ newBufPtr)
      rw [pure_eq_emp ⟨by omega, hc63, h48_63, hbufNe, hbufAl, hbufBnd⟩, emp_sepConj, show (0#64 : BitVec 64) + 1#64 = 1#64 by decide]
      dsimp only [ptsToU64]; sep_perm
    have hforg1232 : (ptsToU128 (ab 0 + 1232#64) .full (word128OfBytesLE bs48' 0) ∗
        ptsToU128 (ab 0 + 1248#64) .full (word128OfBytesLE (bs48'.drop 16) 0) ∗
        ptsToU128 (ab 0 + 1264#64) .full (word128OfBytesLE (bs48'.drop 32) 0)) ⊢
        |==> ptsToUninit (ab 0 + 1232#64) 48 := by
      have hm := ptsToUninit_eq_segments (base := ab 0 + 1232#64) [16, 16, 16] (by decide)
      dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
      rw [hm]; exact bupd_pair (bupd_u128_to_uninit _ _) (bupd_pair (bupd_u128_to_uninit _ _) (bupd_u128_to_uninit _ _))
    have hforg2912 : (ptsTo (ab 0 + 2912#64) .full (leBytes128 (word128OfBytesLE bs48 0)) ∗
        ptsTo (ab 0 + 2928#64) .full (leBytes128 (word128OfBytesLE (bs48.drop 16) 0)) ∗
        ptsTo (ab 0 + 2944#64) .full (leBytes128 (word128OfBytesLE (bs48.drop 32) 0))) ⊢
        |==> ptsToUninit (ab 0 + 2912#64) 48 := by
      have hm := ptsToUninit_eq_segments (base := ab 0 + 2912#64) [16, 16, 16] (by decide)
      dsimp only [UninitSegments, listNatSum] at hm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
      rw [hm]; exact bupd_pair (bupd_u128_to_uninit _ _) (bupd_pair (bupd_u128_to_uninit _ _) (bupd_u128_to_uninit _ _))
    have hm792 := ptsToUninit_eq_segments (base := ab 0 + 792#64) [440, 48, 208] (by decide)
    have hm1552 := ptsToUninit_eq_segments (base := ab 0 + 1552#64) [1360, 48, 304, 344, 136] (by decide)
    dsimp only [UninitSegments, listNatSum] at hm792 hm1552
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm792 hm1552
    dsimp only [Val.encodeLE] at *
    refine Entails.trans ?_ rd_bupd_elim
    refine Entails.trans ?_ (bupd_mono (dec_fail_from_b60_v5 E
      (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
      (msgVer32 := msgVer32) (pa := pa1) (sa := sa1) (curr := curr) (hasErr := true) (Frame := Frame)
      hab hsret_48 (by omega) (by omega) hret
      (fun pa3 sa3 h3 s3 => hwand pa3 sa3 (by omega) (by omega))))
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ (bupd_pair hforg1232 hforg2912))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hbuf_spe) ?_)
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hspeVec) ?_)
    refine Entails.trans (by rw [hm792, hm1552]; sep_perm) (sepConj_mono_left _ (AtomSep.pers_elim _))

end ErrorPaths

end LibsignalBinary.Proofs.Cli.RatchetDecrypt3a

