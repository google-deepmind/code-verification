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
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt6b -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt4
import LibsignalBinary.Proofs.Cli.RatchetEncrypt5a
import LibsignalBinary.Proofs.Cli.RatchetEncrypt6a

/-!
# `libsignal_cli_ratchet::encrypt` PreKey Prep & Post-`pksm_new` Steps (`Cli.RatchetEncrypt6`)

Proves `encrypt_prekey_prep_to_8cc`, `encrypt_c54_to_474`, `encrypt_pksm_err_9ac`, and `encrypt_pksm_ok_9ac`
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetEncrypt6

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (CalleeSavedPreserved Dfrac Entails MachineRegs Qp Reaches SepPersistent SepProp StackBelow emp emp_sepConj ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToUninit ptsToUninit_add regsOwn sepConj sepConj_assoc sepConj_mono_left)
open Carbon.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open CryptoGames.LibsignalSession (ShaCompress PublicKey IdentityKey OutgoingTripleRatchet)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Defs (TimespecVal TimespecMemOwn DurationResultOwn systemTimeAddPure durationSinceOkSpec_frameX16 durationSinceOkSpec_frameX30 systemTimeAddSpec_frameX16 systemTimeAddSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (SignalProtocolErrorAnyOwn RustVecVecU8Own RustBoxSliceOwn PublicKeyAt IdentityKeyAt ProtoSessionData SessionStructureOwn OutgoingTripleRatchetOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (OptKyberPayloadOwn PreKeySignalMessageOwn PreKeySignalMessageResultOwn CiphertextMessageOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (UnackItemsResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.RatchetDefs (encryptAtom ctx_encrypt_code)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq simdCsEq_v8_15 simdCsEq_step ptsToU64_pair_eq ofNat64_eq_zero_iff ite_true_of)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_hrm_ctx reaches_forget_ptsTo reaches_merge_uninit reaches_forget_pair16 reaches_forget_niche_tail reaches_forget_u32_pad4)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl shiftAtomPl_atomAddr_self checkSubCodeAtom codeAtomLoaded_subAtom)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (SavedRegs96 reaches_ptsTo_lt_pow64 relocHead_speAny relocHead_pksm)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (Words192At speOwn_to_any reaches_forget_ptsTo_len reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq reaches_apply_sub EncryptLocals EncryptPollSlots)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt4 (reaches_pers_extract reaches_clean_ctx sepImp_mp_swap split_ptsTo_40_off8)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt5a (split_ptsTo_48_hdr split_ptsTo_240)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt6a (isVecCapWord_add_one_ne_zero reaches_forget_u32 optPreKeyId_as_u32_pair optPreKeyId_as_u64 join_pad4_pubkey_36 split_pad4_pubkey_36 pubkey_eq_u128_pair)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt6b (add_off truncate32_zeroExtend64 split_u64_zero_u32_pair tvSec_ult_bound uninit_192_split encrypt_opt_map_kyber_89c encryptLocals_borrow_f0_f8 step_714_to_7e8 unack_ct_words)

attribute [local simp] readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  durationSinceOkSpec_frameX16 durationSinceOkSpec_frameX30 systemTimeAddSpec_frameX16 systemTimeAddSpec_frameX30

/-! ## 1. PreKey Prep (`+0x34c -> +0x698..+0x8cc`) -/

set_option maxHeartbeats 400000 in
private theorem encrypt_prekey_prep_34c_to_6dc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {SliceBorrow Frame : SepProp} {rb0 rb : MachineRegs}
    {sretPtr : BitVec 64} {dqCt : Dfrac}
    {opkId kpkId : Option (BitVec 32)} {tvSec : BitVec 64} {tvNsec spkId : BitVec 32} {bk : PublicKey}
    {kyberCtOpt : Option (List (BitVec 8))} {ctSlice : Option (BitVec 64 × List (BitVec 8))}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hslice_rel : kyberCtOpt.casesOn (ctSlice = none ∧ SliceBorrow = emp)
      (fun bs => ∃ p, ctSlice = some (p, bs) ∧ SliceBorrow = ptsTo p dqCt bs))
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx22 : rb.x22 = (rb0.sp - 3040#64) + 0x8b8#64) (hx23 : rb.x23 = (rb0.sp - 3040#64) + 0x58#64)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64)
    (hx27 : rb.x27 = (rb0.sp - 3040#64) + 0xc0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64)
    (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hcont : ∀ (r6dc : MachineRegs) (wOpkId : BitVec 32) (wKpk wCtPtr wCtLen : BitVec 64),
      (∀ id, opkId = some id → wOpkId = id) →
      wKpk.getLsbD 0 = kpkId.isSome → (∀ id, kpkId = some id → (wKpk >>> 32).truncate 32 = id) →
      (kyberCtOpt = none → wCtPtr = 0#64 ∧ SliceBorrow = emp) →
      (∀ ctBs, kyberCtOpt = some ctBs → wCtPtr ≠ 0#64 ∧ wCtPtr.toNat + ctBs.length ≤ 2 ^ 64 ∧ wCtLen = BitVec.ofNat 64 ctBs.length ∧ SliceBorrow = ptsTo wCtPtr dqCt ctBs) →
      r6dc.sp = rb0.sp - 3040#64 → r6dc.x0 = (rb0.sp - 3040#64) + 0xb00#64 → r6dc.x1 = 0#64 → r6dc.x2 = 0#64 → r6dc.x8 = (rb0.sp - 3040#64) + 0x580#64 →
      r6dc.x19 = sretPtr → r6dc.x20 = (rb0.sp - 3040#64) + 0x58#64 → r6dc.x21 = BitVec.zeroExtend 64 tvNsec →
      r6dc.x22 = (rb0.sp - 3040#64) + 0x8b8#64 → r6dc.x23 = wCtPtr → r6dc.x24 = (if opkId.isSome then 1#64 else 0#64) →
      r6dc.x25 = (rb0.sp - 3040#64) + 0x580#64 → r6dc.x26 = (rb0.sp - 3040#64) + 0x9d0#64 → r6dc.x27 = tvSec →
      r6dc.x28 = (rb0.sp - 3040#64) + 0x4a0#64 → r6dc.x29 = (rb0.sp - 3040#64) + 0xb80#64 → SimdCsEq rb0 r6dc →
      let spF := rb0.sp - 3040#64
      Reaches onExit (pl.atomAddr encryptAtom.id + 0x6dc#64)
        (ctx ∗ regsOwn r6dc ∗ ptsToUninit spF 0x14 ∗ ptsToUninit (spF + 0x14#64) 4 ∗
          ptsToU64 (spF + 0x18#64) .full wCtLen ∗ ptsToUninit (spF + 0x20#64) 4 ∗ ptsToU32 (spF + 0x24#64) .full spkId ∗
          ptsToU64 (spF + 0x28#64) .full wKpk ∗ ptsToUninit (spF + 0x30#64) 4 ∗ ptsToU32 (spF + 0x34#64) .full wOpkId ∗
          ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗ ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗
          ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗
          ptsToUninit (spF + 0x580#64) 24 ∗ ptsToUninit (spF + 0x598#64) 0x300 ∗ ptsToUninit (spF + 0x898#64) 8 ∗
          ptsToUninit (spF + 0x8a0#64) 24 ∗ ptsToUninit (spF + 0x8b8#64) 0x1fc ∗ PublicKeyAt (spF + 0xab4#64) .full bk ∗
          ptsToUninit (spF + 0xad4#64) 0x2c ∗ TimespecMemOwn (spF + 0xb00#64) .full ⟨tvSec, tvNsec⟩ ∗
          ptsToUninit (spF + 0xb0c#64) 0x74 ∗ Frame) post) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x34c#64)
      (ctx ∗ regsOwn rb ∗ ptsToUninit spF 0x50 ∗
        UnackItemsResultOwn (spF + 0x580#64) (some (some ⟨opkId, kpkId, tvSec, tvNsec, bk, ctSlice, spkId⟩)) ∗
        ptsToUninit (spF + 0x5d8#64) 0x5a8 ∗ Frame) post := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; have _ := hsp0; intro spF
  dsimp only [UnackItemsResultOwn]; sym_open_inv as ⟨padTs4, padEnd4, _, hpadTs4, hpadEnd4⟩
  refine reaches_apply_sub (optPreKeyId_as_u32_pair (spF + 0x580#64) opkId) (by sep_frame; exact Entails.rfl) ?_; sym_open_inv as ⟨wOpkId, hwOpkId⟩
  refine reaches_apply_sub (optPreKeyId_as_u64 (spF + 0x588#64) kpkId) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; sym_open_inv as ⟨wKpk, hwKpk0, hwKpkHi⟩
  refine reaches_apply_sub (join_pad4_pubkey_36 (spF + 0x59c#64) hpadTs4 bk) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (unack_ct_words spF dqCt SliceBorrow kyberCtOpt ctSlice hslice_rel)
    (by rcases ctSlice with _ | ⟨_, _⟩ <;> { dsimp only; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; try exact Entails.rfl }) ?_; sym_open_inv as ⟨wCtPtr, wCtLen, hct_info⟩
  have h0_sp : ptsToUninit spF 0x50 =
      (ptsToUninit spF 0x14 ∗ ptsToUninit (spF + 0x14#64) 4 ∗ ptsToUninit (spF + 0x18#64) 8 ∗ ptsToUninit (spF + 0x20#64) 4 ∗
       ptsToUninit (spF + 0x24#64) 4 ∗ ptsToUninit (spF + 0x28#64) 8 ∗ ptsToUninit (spF + 0x30#64) 4 ∗ ptsToUninit (spF + 0x34#64) 4 ∗
       ptsToUninit (spF + 0x38#64) 8 ∗ ptsToUninit (spF + 0x40#64) 16) := by
    rw [ptsToUninit_add (m := 0x14) (n := 0x3c) (by decide), ptsToUninit_add (addr := spF + 0x14#64) (m := 4) (n := 0x38) (by decide), add_off spF 0x14#64 4#64 0x18#64,
      ptsToUninit_add (addr := spF + 0x18#64) (m := 8) (n := 0x30) (by decide), add_off spF 0x18#64 8#64 0x20#64, ptsToUninit_add (addr := spF + 0x20#64) (m := 4) (n := 0x2c) (by decide), add_off spF 0x20#64 4#64 0x24#64,
      ptsToUninit_add (addr := spF + 0x24#64) (m := 4) (n := 0x28) (by decide), add_off spF 0x24#64 4#64 0x28#64, ptsToUninit_add (addr := spF + 0x28#64) (m := 8) (n := 0x20) (by decide), add_off spF 0x28#64 8#64 0x30#64,
      ptsToUninit_add (addr := spF + 0x30#64) (m := 4) (n := 0x1c) (by decide), add_off spF 0x30#64 4#64 0x34#64, ptsToUninit_add (addr := spF + 0x34#64) (m := 4) (n := 0x18) (by decide), add_off spF 0x34#64 4#64 0x38#64,
      ptsToUninit_add (addr := spF + 0x38#64) (m := 8) (n := 0x10) (by decide), add_off spF 0x38#64 8#64 0x40#64]
  have h5d8_sp : ptsToUninit (spF + 0x5d8#64) 0x5a8 =
      (ptsToUninit (spF + 0x5d8#64) 0x298 ∗ ptsToUninit (spF + 0x870#64) 32 ∗ ptsToUninit (spF + 0x890#64) 4 ∗ ptsToUninit (spF + 0x894#64) 4 ∗
       ptsToUninit (spF + 0x898#64) 8 ∗ ptsToUninit (spF + 0x8a0#64) 24 ∗ ptsToUninit (spF + 0x8b8#64) 0x1f8 ∗
       ptsToUninit (spF + 0xab0#64) 32 ∗ ptsToUninit (spF + 0xad0#64) 4 ∗ ptsToUninit (spF + 0xad4#64) 0x2c ∗
       ptsToUninit (spF + 0xb00#64) 8 ∗ ptsToUninit (spF + 0xb08#64) 4 ∗ ptsToUninit (spF + 0xb0c#64) 0x74) := by
    rw [ptsToUninit_add (m := 0x298) (n := 0x310) (by decide), add_off spF 0x5d8#64 0x298#64 0x870#64, ptsToUninit_add (addr := spF + 0x870#64) (m := 32) (n := 0x2f0) (by decide), add_off spF 0x870#64 32#64 0x890#64,
      ptsToUninit_add (addr := spF + 0x890#64) (m := 4) (n := 0x2ec) (by decide), add_off spF 0x890#64 4#64 0x894#64, ptsToUninit_add (addr := spF + 0x894#64) (m := 4) (n := 0x2e8) (by decide), add_off spF 0x894#64 4#64 0x898#64,
      ptsToUninit_add (addr := spF + 0x898#64) (m := 8) (n := 0x2e0) (by decide), add_off spF 0x898#64 8#64 0x8a0#64, ptsToUninit_add (addr := spF + 0x8a0#64) (m := 24) (n := 0x2c8) (by decide), add_off spF 0x8a0#64 24#64 0x8b8#64,
      ptsToUninit_add (addr := spF + 0x8b8#64) (m := 0x1f8) (n := 0xd0) (by decide), add_off spF 0x8b8#64 0x1f8#64 0xab0#64, ptsToUninit_add (addr := spF + 0xab0#64) (m := 32) (n := 0xb0) (by decide), add_off spF 0xab0#64 32#64 0xad0#64,
      ptsToUninit_add (addr := spF + 0xad0#64) (m := 4) (n := 0xac) (by decide), add_off spF 0xad0#64 4#64 0xad4#64, ptsToUninit_add (addr := spF + 0xad4#64) (m := 0x2c) (n := 0x80) (by decide), add_off spF 0xad4#64 0x2c#64 0xb00#64,
      ptsToUninit_add (addr := spF + 0xb00#64) (m := 8) (n := 0x78) (by decide), add_off spF 0xb00#64 8#64 0xb08#64, ptsToUninit_add (addr := spF + 0xb08#64) (m := 4) (n := 0x74) (by decide), add_off spF 0xb08#64 4#64 0xb0c#64]
  sep_rw [Entails.of_eq h0_sp]; sep_rw [Entails.of_eq h5d8_sp]
  have hr : rb = ({ rb with sp := spF, x19 := sretPtr, x20 := spF + 0x58#64, x22 := spF + 0x8b8#64, x23 := spF + 0x58#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x27 := spF + 0xc0#64, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 }) := by
    cases rb; dsimp only at hsp hx19 hx20 hx22 hx23 hx25 hx26 hx27 hx28 hx29 ⊢; rw [hsp, hx19, hx20, hx22, hx23, hx25, hx26, hx27, hx28, hx29]
  rw [hr]; dsimp only [spF]; sym_steps to 0x354; sym_branch hcmn1
  · exfalso; cases opkId <;> simp at hcmn1
  · sym_steps to 0x390
    refine reaches_apply_sub (Entails.of_eq (ptsToU128_pair_eq ((rb0.sp - 3040#64) + 0x870#64) _ _).symm) (by sep_frame; exact Entails.rfl) ?_
    sym_branch hcmp2
    · sym_steps to 0x6dc
      sym_generalize_regs r6dc keeping [sp, x0, x1, x2, x8, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, v8, v9, v10, v11, v12, v13, v14, v15]
        as [gsp, gx0, gx1, gx2, gx8, gx19, gx20, gx21, gx22, gx23, gx24, gx25, gx26, gx27, gx28, gx29, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15]
      refine reaches_apply_sub (Entails.of_eq (ptsToU64_pair_eq ((rb0.sp - 3040#64) + 0x40#64) _ _).symm) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
        (reaches_apply_sub (Entails.of_eq (ptsToU128_pair_eq ((rb0.sp - 3040#64) + 0xab0#64) _ _).symm) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
          (reaches_apply_sub (split_pad4_pubkey_36 ((rb0.sp - 3040#64) + 0xab0#64) hpadTs4 bk) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
            (reaches_apply_sub (Entails.of_eq (pubkey_eq_u128_pair ((rb0.sp - 3040#64) + 0xab4#64) bk (by clear * - hf_le; bv_omega)).symm) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)))
      refine reaches_forget_u32 ((rb0.sp - 3040#64) + 0x580#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_u32 ((rb0.sp - 3040#64) + 0x584#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x588#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x590#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_u32 ((rb0.sp - 3040#64) + 0x598#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x59c#64) 16 rfl (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x5ac#64) 16 rfl (by sep_frame; exact Entails.rfl) (reaches_forget_u32 ((rb0.sp - 3040#64) + 0x5bc#64) _ (by sep_frame; exact Entails.rfl)
              (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x5c0#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x5c8#64) _ (by sep_frame; exact Entails.rfl)
                (reaches_forget_u32 ((rb0.sp - 3040#64) + 0x5d0#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x5d4#64) 4 hpadEnd4 (by sep_frame; exact Entails.rfl)
                  (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x870#64) 16 rfl (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl)
                    (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x880#64) 16 rfl (by sep_frame; exact Entails.rfl)
                      (reaches_forget_u32 ((rb0.sp - 3040#64) + 0x890#64) _ (by sep_frame; exact Entails.rfl)
                        (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0xab0#64) 4 hpadTs4 (by sep_frame; exact Entails.rfl) ?_)))))))))))))))
      refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 4 4 (by decide) (by rw [add_off _ 0x580#64 4#64 0x584#64]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 8 8 (by decide) (by rw [add_off _ 0x580#64 8#64 0x588#64]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 16 8 (by decide) (by rw [add_off _ 0x580#64 16#64 0x590#64]; sep_frame; exact Entails.rfl)
            (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x598#64) 4 16 (by decide) (by rw [add_off _ 0x598#64 4#64 0x59c#64]; sep_frame; exact Entails.rfl)
              (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x598#64) 20 16 (by decide) (by rw [add_off _ 0x598#64 20#64 0x5ac#64]; sep_frame; exact Entails.rfl)
                (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x598#64) 36 4 (by decide) (by rw [add_off _ 0x598#64 36#64 0x5bc#64]; sep_frame; exact Entails.rfl)
                  (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x598#64) 40 8 (by decide) (by rw [add_off _ 0x598#64 40#64 0x5c0#64]; sep_frame; exact Entails.rfl)
                    (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x598#64) 48 8 (by decide) (by rw [add_off _ 0x598#64 48#64 0x5c8#64]; sep_frame; exact Entails.rfl)
                      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x598#64) 56 4 (by decide) (by rw [add_off _ 0x598#64 56#64 0x5d0#64]; sep_frame; exact Entails.rfl)
                        (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x598#64) 60 4 (by decide) (by rw [add_off _ 0x598#64 60#64 0x5d4#64]; sep_frame; exact Entails.rfl)
                          (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x598#64) 64 0x298 (by decide) (by rw [add_off _ 0x598#64 64#64 0x5d8#64]; sep_frame; exact Entails.rfl)
                            (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x598#64) 0x2d8 16 (by decide) (by rw [add_off _ 0x598#64 0x2d8#64 0x870#64]; sep_frame; exact Entails.rfl)
                              (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x598#64) 0x2e8 16 (by decide) (by rw [add_off _ 0x598#64 0x2e8#64 0x880#64]; sep_frame; exact Entails.rfl)
                                (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x598#64) 0x2f8 4 (by decide) (by rw [add_off _ 0x598#64 0x2f8#64 0x890#64]; sep_frame; exact Entails.rfl)
                                  (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x598#64) 0x2fc 4 (by decide) (by rw [add_off _ 0x598#64 0x2fc#64 0x894#64]; sep_frame; exact Entails.rfl)
                                    (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x8b8#64) 0x1f8 4 (by decide) (by rw [add_off _ 0x8b8#64 0x1f8#64 0xab0#64]; sep_frame; exact Entails.rfl) ?_)))))))))))))))
      have hts_pack : (ptsToU64 ((rb0.sp - 3040#64) + 0xb00#64) .full tvSec ∗ ptsToU32 ((rb0.sp - 3040#64) + 0xb08#64) .full tvNsec) =
          TimespecMemOwn ((rb0.sp - 3040#64) + 0xb00#64) .full ⟨tvSec, tvNsec⟩ := by
        dsimp only [TimespecMemOwn]; rw [add_off _ 0xb00#64 8#64 0xb08#64]
      simp only [Nat.reduceAdd]
      refine reaches_apply_sub (Entails.of_eq hts_pack) (by dsimp only [ptsToU64, ptsToU32]; sep_frame; exact Entails.rfl) ?_
      have hsimd6dc : SimdCsEq rb0 r6dc := by
        obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩ := hsimd
        exact ⟨congrArg (·.truncate 64) gv8 |>.trans e8, congrArg (·.truncate 64) gv9 |>.trans e9, congrArg (·.truncate 64) gv10 |>.trans e10, congrArg (·.truncate 64) gv11 |>.trans e11, congrArg (·.truncate 64) gv12 |>.trans e12, congrArg (·.truncate 64) gv13 |>.trans e13, congrArg (·.truncate 64) gv14 |>.trans e14, congrArg (·.truncate 64) gv15 |>.trans e15⟩
      exact Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU32]; sep_cancel)
        (hcont r6dc wOpkId wKpk wCtPtr wCtLen (fun id h => by subst h; exact hwOpkId) hwKpk0 hwKpkHi
          (fun h => by rw [h] at hct_info; exact hct_info) (fun bs h => by rw [h] at hct_info; exact hct_info)
          gsp (gx0.trans (by clear * -; bv_omega)) gx1 gx2 gx8 gx19 gx20 gx21 gx22 gx23
          (gx24.trans (by cases opkId <;> rfl)) gx25 gx26 gx27 gx28 gx29 hsimd6dc)
    · exfalso; cases opkId <;> simp at hcmp2

private theorem step_7e8_to_89c_x8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx Frame : SepProp} [SepPersistent ctx]
    {rb0 rb : MachineRegs} {regId : BitVec 32} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hmaxLog : ctx ⊢ MaxLogOffCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx8 : rb.x8 = Arm64.Obj.pageOf (pl.symAddr maxLogLevelFilterSym)) (hsimd : SimdCsEq rb0 rb)
    (hcont : ∀ r89c : MachineRegs, r89c.sp = rb0.sp - 3040#64 → r89c.x8 = 0#64 → r89c.x19 = rb.x19 → r89c.x20 = rb.x20 → r89c.x22 = rb.x22 →
      r89c.x23 = rb.x23 → r89c.x24 = rb.x24 → r89c.x25 = rb.x25 → r89c.x26 = rb.x26 → r89c.x27 = (rb0.sp - 3040#64) + 0xc0#64 →
      r89c.x28 = rb.x28 → r89c.x29 = rb.x29 → SimdCsEq rb0 r89c → let spF := rb0.sp - 3040#64
      Reaches onExit (pl.atomAddr encryptAtom.id + 0x89c#64)
        (ctx ∗ regsOwn r89c ∗ ptsToU32 (spF + 0x14#64) .full regId ∗ ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗
          ptsToU32 (spF + 0x27c#64) (.own Qp.half) regId ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗ Frame) post) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x7e8#64)
      (ctx ∗ regsOwn rb ∗ ptsToUninit (spF + 0x14#64) 4 ∗ ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗
        ptsToU32 (spF + 0x27c#64) (.own Qp.half) regId ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗ Frame) post := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; have _ := hsp0; have _ := hf_le; intro spF
  refine reaches_pers_extract hmaxLog ?_; dsimp only [MaxLogOffCtx]
  refine reaches_ptsTo_lt_pow64 (ptr := pl.symAddr maxLogLevelFilterSym) (bs := leBytes64 0#64) (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) fun hlog_va => ?_
  have hr : rb = { rb with sp := rb0.sp - 3040#64, x8 := Arm64.Obj.pageOf (pl.symAddr maxLogLevelFilterSym) } := by cases rb; dsimp only at hsp hx8 ⊢; rw [hsp, hx8]
  rw [hr]; dsimp only [maxLogLevelFilterSym, spF] at hlog_va ⊢; sym_steps to 0x89c; sym_bind_regs r89c
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  exact Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU32]; sep_cancel) (hcont r89c rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, r89c]; exact hsimd))

set_option maxHeartbeats 400000 in
private theorem encrypt_prekey_prep_6dc_to_8cc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre SliceBorrow Frame : SepProp} {rb0 r6dc : MachineRegs} {rem pa sa : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr : BitVec 64} {dqCt : Dfrac} {sd : ProtoSessionData}
    {opkId kpkId : Option (BitVec 32)} {tvSec wKpk wCtPtr wCtLen : BitVec 64} {tvNsec spkId wOpkId : BitVec 32} {bk : PublicKey}
    {kyberCtOpt : Option (List (BitVec 8))} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 144 + m.mallocStackNeed ≤ rem)
    (htv0 : 0 ≤ tvSec.toInt) (htv_lt : tvSec.toInt + 2592000 < 2 ^ 63) (htv_ns : tvNsec.toNat < 1000000000)
    (hct_le : ∀ bs, kyberCtOpt = some bs → bs.length ≤ 65536) (hwOpkId : ∀ id, opkId = some id → wOpkId = id)
    (hwKpk0 : wKpk.getLsbD 0 = kpkId.isSome) (hwKpkHi : ∀ id, kpkId = some id → (wKpk >>> 32).truncate 32 = id)
    (hct_n : kyberCtOpt = none → wCtPtr = 0#64 ∧ SliceBorrow = emp)
    (hct_s : ∀ ctBs, kyberCtOpt = some ctBs → wCtPtr ≠ 0#64 ∧ wCtPtr.toNat + ctBs.length ≤ 2 ^ 64 ∧ wCtLen = BitVec.ofNat 64 ctBs.length ∧ SliceBorrow = ptsTo wCtPtr dqCt ctBs)
    (hpa : 1200000 ≤ pa) (hsa : 64 ≤ sa) (hsp : r6dc.sp = rb0.sp - 3040#64) (hx0 : r6dc.x0 = (rb0.sp - 3040#64) + 0xb00#64)
    (hx1 : r6dc.x1 = 0#64) (hx2 : r6dc.x2 = 0#64) (hx8 : r6dc.x8 = (rb0.sp - 3040#64) + 0x580#64)
    (hx19 : r6dc.x19 = sretPtr) (hx20 : r6dc.x20 = (rb0.sp - 3040#64) + 0x58#64) (hx21 : r6dc.x21 = BitVec.zeroExtend 64 tvNsec)
    (hx22 : r6dc.x22 = (rb0.sp - 3040#64) + 0x8b8#64) (hx23 : r6dc.x23 = wCtPtr) (hx24 : r6dc.x24 = (if opkId.isSome then 1#64 else 0#64))
    (hx25 : r6dc.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : r6dc.x26 = (rb0.sp - 3040#64) + 0x9d0#64)
    (hx27 : r6dc.x27 = tvSec) (hx28 : r6dc.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hx29 : r6dc.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 r6dc)
    (hcont : ∀ (rb8 : MachineRegs) (wOpkId' : BitVec 32) (pa1 sa1 : Nat), pa - 1200000 ≤ pa1 → sa - 64 ≤ sa1 → (∀ id, opkId = some id → wOpkId' = id) →
      rb8.sp = rb0.sp - 3040#64 → rb8.x19 = sretPtr → rb8.x20 = (rb0.sp - 3040#64) + 0x58#64 → rb8.x22 = (rb0.sp - 3040#64) + 0x8b8#64 →
      rb8.x24 = (if opkId.isSome then 1#64 else 0#64) → rb8.x25 = (rb0.sp - 3040#64) + 0x580#64 → rb8.x26 = (rb0.sp - 3040#64) + 0x9d0#64 →
      rb8.x27 = (rb0.sp - 3040#64) + 0xc0#64 → rb8.x28 = (rb0.sp - 3040#64) + 0x4a0#64 → rb8.x29 = (rb0.sp - 3040#64) + 0xb80#64 → SimdCsEq rb0 rb8 →
      let spF := rb0.sp - 3040#64; let kyberOpt : Option KyberPayload := match kpkId, kyberCtOpt with | some id, some bs => some ⟨id, bs⟩ | _, _ => none
      Reaches onExit (pl.atomAddr encryptAtom.id + 0x8cc#64)
        (ctx ∗ regsOwn rb8 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x14 ∗ ptsToU32 (spF + 0x14#64) .full sd.localRegistrationId ∗
          ptsToUninit (spF + 0x18#64) 0x0c ∗ ptsToU32 (spF + 0x24#64) .full spkId ∗ ptsToUninit (spF + 0x28#64) 0x0c ∗ ptsToU32 (spF + 0x34#64) .full wOpkId' ∗
          ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗ ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗ ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗
          EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗
          ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗ ptsToUninit (spF + 0x580#64) 0x320 ∗ OptKyberPayloadOwn m.Block (spF + 0x8a0#64) .full kyberOpt ∗
          ptsToUninit (spF + 0x8b8#64) 0x1fc ∗ PublicKeyAt (spF + 0xab4#64) .full bk ∗ ptsToUninit (spF + 0xad4#64) 0xac ∗ m.Heap pa1 sa1 ∗ Frame) post) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x6dc#64)
      (ctx ∗ regsOwn r6dc ∗ StackBelow spF rem ∗ ptsToUninit spF 0x14 ∗ ptsToUninit (spF + 0x14#64) 4 ∗
        ptsToU64 (spF + 0x18#64) .full wCtLen ∗ ptsToUninit (spF + 0x20#64) 4 ∗ ptsToU32 (spF + 0x24#64) .full spkId ∗
        ptsToU64 (spF + 0x28#64) .full wKpk ∗ ptsToUninit (spF + 0x30#64) 4 ∗ ptsToU32 (spF + 0x34#64) .full wOpkId ∗
        ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗ ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗
        ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗
        ptsToU32 (spF + 0x27c#64) (.own Qp.half) sd.localRegistrationId ∗
        ((SessionStructureOwn m.Block (spF + 0x128#64) (.own Qp.half) (pops.otrSessionAfter sd) ∗
          ptsToU32 (spF + 0x27c#64) (.own Qp.half) sd.localRegistrationId) -∗
          SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd)) ∗
        SliceBorrow ∗ (SliceBorrow -∗ SessionStructureOwn m.Block (spF + 0x128#64) (.own Qp.half) (pops.otrSessionAfter sd)) ∗
        ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗
        ptsToUninit (spF + 0x580#64) 24 ∗ ptsToUninit (spF + 0x598#64) 0x300 ∗ ptsToUninit (spF + 0x898#64) 8 ∗
        ptsToUninit (spF + 0x8a0#64) 24 ∗ ptsToUninit (spF + 0x8b8#64) 0x1fc ∗ PublicKeyAt (spF + 0xab4#64) .full bk ∗
        ptsToUninit (spF + 0xad4#64) 0x2c ∗ TimespecMemOwn (spF + 0xb00#64) .full ⟨tvSec, tvNsec⟩ ∗
        ptsToUninit (spF + 0xb0c#64) 0x74 ∗ m.Heap pa sa ∗ Frame) post := by
  have hcode := ctx_encrypt_code hctx; have hven1 := hpl.no_veneers encryptAtom.id 0x6dc; have hven2 := hpl.no_veneers encryptAtom.id 0x710
  have _ := hcode; have _ := hven1; have _ := hven2; intro spF
  have ⟨_htv_ult, hge0⟩ := tvSec_ult_bound htv0 htv_lt; have hts_wf : (⟨tvSec, tvNsec⟩ : TimespecVal).WellFormed := htv_ns
  have hge : TimespecVal.Ge ⟨tvSec, tvNsec⟩ ⟨0#64, 0#32⟩ := by dsimp only [TimespecVal.Ge] at hge0 ⊢; rcases hge0 with h | ⟨h, _⟩; exacts [Or.inl h, Or.inr ⟨h, Nat.zero_le _⟩]
  have h0_wf : (⟨0#64, 0#32⟩ : TimespecVal).WellFormed := by dsimp only [TimespecVal.WellFormed]; decide
  have hsec_sub : tvSec.toInt - (0#64 : BitVec 64).toInt < (2 ^ 64 - 1 : Int) := by rw [BitVec.toInt_zero]; omega
  have hb00_ne : (rb0.sp - 3040#64) + 0xb00#64 ≠ 0#64 := by clear * - hf_le; bv_omega
  have hb00_al : ((rb0.sp - 3040#64) + 0xb00#64).toNat % 8 = 0 := by clear * - hsp0 hf_le; bv_omega
  have hb00_12 : ((rb0.sp - 3040#64) + 0xb00#64).toNat + 12 ≤ 2 ^ 64 := by clear * - hf_le; bv_omega
  have h580_ne : (rb0.sp - 3040#64) + 0x580#64 ≠ 0#64 := by clear * - hf_le; bv_omega
  have h580_al : ((rb0.sp - 3040#64) + 0x580#64).toNat % 8 = 0 := by clear * - hsp0 hf_le; bv_omega
  have h580_24b : ((rb0.sp - 3040#64) + 0x580#64).toNat + 24 ≤ 2 ^ 64 := by clear * - hf_le; bv_omega
  have hr6dc : r6dc = ({ r6dc with
      sp := spF, x0 := spF + 0xb00#64, x1 := 0#64, x2 := 0#64, x8 := spF + 0x580#64,
      x19 := sretPtr, x20 := spF + 0x58#64, x21 := BitVec.zeroExtend 64 tvNsec, x22 := spF + 0x8b8#64,
      x23 := wCtPtr, x24 := if opkId.isSome then 1#64 else 0#64, x25 := spF + 0x580#64,
      x26 := spF + 0x9d0#64, x27 := tvSec, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 }) := by
    cases r6dc; dsimp only at hsp hx0 hx1 hx2 hx8 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 ⊢
    rw [hsp, hx0, hx1, hx2, hx8, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29]
  rw [hr6dc]; dsimp only [spF]
  sym_call (hs.runtime.duration_since_ok_ok (onExit := onExit) ((rb0.sp - 3040#64) + 0xb00#64) ((rb0.sp - 3040#64) + 0x580#64) .full ⟨tvSec, tvNsec⟩ ⟨0#64, 0#32⟩ hs.runtimeCtx)
  have hcs1 := ‹CalleeSavedPreserved _ _›
  dsimp only [DurationResultOwn]
  refine reaches_apply_sub (Entails.of_eq (split_u64_zero_u32_pair ((rb0.sp - 3040#64) + 0x580#64))) (by sep_frame; exact Entails.rfl) ?_
  have hx1_arg : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 tvNsec))).truncate 32 = tvNsec := by
    rw [truncate32_zeroExtend64, truncate32_zeroExtend64]
  have hdn_lt : (0#32 : BitVec 32).toNat < 1000000000 := by decide
  have hds_lt : (2592000#64 : BitVec 64).toNat < 2 ^ 63 := by decide
  have hadd_ovf : tvSec.toInt + ((2592000#64 : BitVec 64).toNat : Int) + (if tvNsec.toNat + (0#32 : BitVec 32).toNat < 1000000000 then (0 : Int) else 1) < 2 ^ 63 := by
    simp only [BitVec.toNat_ofNat]; omega
  sym_steps to 0x710
  sym_call (hs.runtime.system_time_add_ok (onExit := onExit) ⟨tvSec, tvNsec⟩ 2592000#64 0#32 hs.runtimeCtx)
  have hcs2 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨hx0_raw, _⟩; sym_bind_regs r714
  have hx0_714 : r714.x0 = tvSec + 2592000#64 := by
    dsimp only [systemTimeAddPure, r714] at hx0_raw ⊢
    rw [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero, ite_true_of htv_ns] at hx0_raw; exact hx0_raw
  have hsimd714 : SimdCsEq rb0 r714 := by
    dsimp only [SimdCsEq, r714]
    exact simdCsEq_step (by dsimp only [SimdCsEq]; exact simdCsEq_step (simdCsEq_v8_15 hsimd) hcs1) hcs2
  refine reaches_apply_sub (encryptLocals_borrow_f0_f8 pl (rb0.sp - 3040#64) ptPtr ptLen remotePtr localPtr sessPtr idPtr) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by simp only [sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
    (step_714_to_7e8 (rb0 := rb0) (rb := r714) (z64 := 0#64) (z32 := 0#32) hctx hsp0 hf_le htv0 htv_lt rfl rfl rfl hx0_714 hsimd714 ?_)
  intro r7e8 hsp_7e8 hx8_7e8 hx19_7e8 hx20_7e8 hx22_7e8 hx23_7e8 hx24_7e8 hx25_7e8 hx26_7e8 hx28_7e8 hx29_7e8 hsimd7e8
  refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 ((rb0.sp - 3040#64) + 0xf0#64) .full 0#64 ∗ ptsToU32 ((rb0.sp - 3040#64) + 0xf8#64) .full 0#32) (EncryptLocals pl (rb0.sp - 3040#64) ptPtr ptLen remotePtr localPtr sessPtr idPtr)) (by simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (step_7e8_to_89c_x8 (rb0 := rb0) (rb := r7e8) (regId := sd.localRegistrationId) hctx hproto.maxLogOff hsp0 hf_le hsp_7e8 hx8_7e8 hsimd7e8 ?_)
  intro r89c hsp_89c hx8_89c hx19_89c hx20_89c hx22_89c hx23_89c hx24_89c hx25_89c hx26_89c hx27_89c hx28_89c hx29_89c hsimd89c
  dsimp only [TimespecMemOwn]
  refine reaches_forget_u32 ((rb0.sp - 3040#64) + 0x580#64) _ (by sep_frame; exact Entails.rfl)
    (reaches_forget_u32 ((rb0.sp - 3040#64) + 0x584#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x588#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u32 ((rb0.sp - 3040#64) + 0x590#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x898#64) 8 rfl (by sep_frame; exact Entails.rfl)
            (reaches_forget_u64 ((rb0.sp - 3040#64) + 0xb00#64) _ (by sep_frame; exact Entails.rfl)
              (reaches_forget_u32 ((rb0.sp - 3040#64) + 0xb08#64) _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_))))))
  refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x590#64) 4 4 (by decide) (by rw [add_off _ 0x590#64 4#64 0x594#64]; sep_frame; exact Entails.rfl) ?_
  rw [show (4 : Nat) + 4 = 8 from rfl]
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (encrypt_opt_map_kyber_89c (SliceBorrow := SliceBorrow) (rb0 := rb0) (rb := r89c) (rem := rem) (pa := pa) (sa := sa) hpl hctx hs.runtimeCtx hm hsp0 hf_le (by omega) hct_le hwKpk0 hwKpkHi
      hct_n hct_s hpa hsa hsp_89c hx8_89c (hx23_89c.trans hx23_7e8) hsimd89c ?_)
  intro rb8 pa1 sa1 hcs3 hsimd8 hpa1 hsa1
  let Hss := SessionStructureOwn m.Block ((rb0.sp - 3040#64) + 0x128#64) (.own Qp.half) (pops.otrSessionAfter sd)
  let Hreg := ptsToU32 ((rb0.sp - 3040#64) + 0x27c#64) (.own Qp.half) sd.localRegistrationId
  let Hfull := SessionStructureOwn m.Block ((rb0.sp - 3040#64) + 0x128#64) .full (pops.otrSessionAfter sd)
  have hreunite : (SliceBorrow ∗ (SliceBorrow -∗ Hss) ∗ Hreg ∗ ((Hss ∗ Hreg) -∗ Hfull)) ⊢ Hfull :=
    Entails.trans (by sep_perm : (SliceBorrow ∗ (SliceBorrow -∗ Hss) ∗ Hreg ∗ ((Hss ∗ Hreg) -∗ Hfull)) ⊢ (SliceBorrow ∗ (SliceBorrow -∗ Hss)) ∗ (Hreg ∗ ((Hss ∗ Hreg) -∗ Hfull)))
      (Entails.trans (sepConj_mono_left _ (sepImp_mp_swap SliceBorrow Hss))
        (Entails.trans (by sep_perm : Hss ∗ (Hreg ∗ ((Hss ∗ Hreg) -∗ Hfull)) ⊢ (Hss ∗ Hreg) ∗ ((Hss ∗ Hreg) -∗ Hfull))
          (sepImp_mp_swap (Hss ∗ Hreg) Hfull)))
  refine reaches_apply_sub hreunite (by dsimp only [Hss, Hreg, Hfull]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x18#64) 8 4 (by decide) (by rw [add_off _ 0x18#64 8#64 0x20#64]; sep_frame; exact Entails.rfl)
    (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x28#64) 8 4 (by decide) (by rw [add_off _ 0x28#64 8#64 0x30#64]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 24 0x300 (by decide) (by rw [add_off _ 0x580#64 24#64 0x598#64]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x318 8 (by decide) (by rw [add_off _ 0x580#64 0x318#64 0x898#64]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit ((rb0.sp - 3040#64) + 0xad4#64) 0x2c 8 (by decide) (by rw [add_off _ 0xad4#64 0x2c#64 0xb00#64]; sep_frame; exact Entails.rfl)
            (reaches_merge_uninit ((rb0.sp - 3040#64) + 0xad4#64) 0x34 4 (by decide) (by rw [add_off _ 0xad4#64 0x34#64 0xb08#64]; sep_frame; exact Entails.rfl)
              (reaches_merge_uninit ((rb0.sp - 3040#64) + 0xad4#64) 0x38 0x74 (by decide) (by rw [add_off _ 0xad4#64 0x38#64 0xb0c#64]; sep_frame; exact Entails.rfl) ?_))))))
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  exact Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_cancel)
    (hcont rb8 wOpkId pa1 sa1 hpa1 hsa1 hwOpkId (hcs3.sp_eq.trans hsp_89c)
      (hcs3.x19_eq.trans (hx19_89c.trans hx19_7e8)) (hcs3.x20_eq.trans (hx20_89c.trans hx20_7e8))
      (hcs3.x22_eq.trans (hx22_89c.trans hx22_7e8)) (hcs3.x24_eq.trans (hx24_89c.trans hx24_7e8))
      (hcs3.x25_eq.trans (hx25_89c.trans hx25_7e8)) (hcs3.x26_eq.trans (hx26_89c.trans hx26_7e8))
      (hcs3.x27_eq.trans hx27_89c) (hcs3.x28_eq.trans (hx28_89c.trans hx28_7e8))
      (hcs3.x29_eq.trans (hx29_89c.trans hx29_7e8)) hsimd8)

theorem encrypt_prekey_prep_to_8cc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre SliceBorrow Frame : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr0 futVt0 wakerVt : BitVec 64}
    {dqCt : Dfrac} {sd : ProtoSessionData} {otr : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey}
    {opkId kpkId : Option (BitVec 32)} {tvSec : BitVec 64} {tvNsec spkId : BitVec 32} {bk : PublicKey}
    {kyberCtOpt : Option (List (BitVec 8))} {ctSlice : Option (BitVec 64 × List (BitVec 8))} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 144 + m.mallocStackNeed ≤ rem)
    (htv0 : 0 ≤ tvSec.toInt) (htv_lt : tvSec.toInt + 2592000 < 2 ^ 63) (htv_ns : tvNsec.toNat < 1000000000)
    (hct_le : ∀ bs, kyberCtOpt = some bs → bs.length ≤ 65536)
    (hslice_rel : kyberCtOpt.casesOn (ctSlice = none ∧ SliceBorrow = emp) (fun bs => ∃ p, ctSlice = some (p, bs) ∧ SliceBorrow = ptsTo p dqCt bs))
    (hpa : 1200000 ≤ pa) (hsa : 64 ≤ sa) (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64) (hx22 : rb.x22 = (rb0.sp - 3040#64) + 0x8b8#64)
    (hx23 : rb.x23 = (rb0.sp - 3040#64) + 0x58#64) (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64)
    (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx27 : rb.x27 = (rb0.sp - 3040#64) + 0xc0#64)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hcont : ∀ (rb8 : MachineRegs) (wOpkId : BitVec 32) (pa1 sa1 : Nat), pa - 1200000 ≤ pa1 → sa - 64 ≤ sa1 → (∀ id, opkId = some id → wOpkId = id) →
      rb8.sp = rb0.sp - 3040#64 → rb8.x19 = sretPtr → rb8.x20 = (rb0.sp - 3040#64) + 0x58#64 → rb8.x22 = (rb0.sp - 3040#64) + 0x8b8#64 →
      rb8.x24 = (if opkId.isSome then 1#64 else 0#64) → rb8.x25 = (rb0.sp - 3040#64) + 0x580#64 → rb8.x26 = (rb0.sp - 3040#64) + 0x9d0#64 →
      rb8.x27 = (rb0.sp - 3040#64) + 0xc0#64 → rb8.x28 = (rb0.sp - 3040#64) + 0x4a0#64 → rb8.x29 = (rb0.sp - 3040#64) + 0xb80#64 → SimdCsEq rb0 rb8 →
      let spF := rb0.sp - 3040#64; let kyberOpt : Option KyberPayload := match kpkId, kyberCtOpt with | some id, some bs => some ⟨id, bs⟩ | _, _ => none
      Reaches onExit (pl.atomAddr encryptAtom.id + 0x8cc#64)
        (ctx ∗ regsOwn rb8 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x14 ∗ ptsToU32 (spF + 0x14#64) .full sd.localRegistrationId ∗
          ptsToUninit (spF + 0x18#64) 0x0c ∗ ptsToU32 (spF + 0x24#64) .full spkId ∗ ptsToUninit (spF + 0x28#64) 0x0c ∗ ptsToU32 (spF + 0x34#64) .full wOpkId ∗
          ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗ ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗ ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗
          ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗ EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗
          RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗ SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗
          ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗ OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr ∗
          IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗ ptsToUninit (spF + 0x370#64) 248 ∗ EncryptPollSlots spF 1#8 futPtr0 futVt0 wakerVt ∗
          ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗ ptsToUninit (spF + 0x580#64) 0x320 ∗
          OptKyberPayloadOwn m.Block (spF + 0x8a0#64) .full kyberOpt ∗ ptsToUninit (spF + 0x8b8#64) 0x1fc ∗ PublicKeyAt (spF + 0xab4#64) .full bk ∗
          ptsToUninit (spF + 0xad4#64) 0xac ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗ m.Heap pa1 sa1 ∗ Frame) post) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x34c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x50 ∗
        ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗ EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗
        ptsToU32 (spF + 0x27c#64) (.own Qp.half) sd.localRegistrationId ∗
        ((SessionStructureOwn m.Block (spF + 0x128#64) (.own Qp.half) (pops.otrSessionAfter sd) ∗
          ptsToU32 (spF + 0x27c#64) (.own Qp.half) sd.localRegistrationId) -∗
          SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd)) ∗
        SliceBorrow ∗ (SliceBorrow -∗ SessionStructureOwn m.Block (spF + 0x128#64) (.own Qp.half) (pops.otrSessionAfter sd)) ∗
        ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗ OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr ∗
        IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗ ptsToUninit (spF + 0x370#64) 248 ∗
        EncryptPollSlots spF 1#8 futPtr0 futVt0 wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗
        UnackItemsResultOwn (spF + 0x580#64) (some (some ⟨opkId, kpkId, tvSec, tvNsec, bk, ctSlice, spkId⟩)) ∗
        ptsToUninit (spF + 0x5d8#64) 0x5a8 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗ m.Heap pa sa ∗ Frame) post := by
  intro spF
  refine Reaches.mono_pre (by dsimp only [spF]; sep_frame; exact Entails.rfl)
    (encrypt_prekey_prep_34c_to_6dc (SliceBorrow := SliceBorrow)
      hctx hsp0 hf_le hslice_rel hsp hx19 hx20 hx22 hx23 hx25 hx26 hx27 hx28 hx29 hsimd ?_)
  intro r6dc wOpkId wKpk wCtPtr wCtLen hwOpkId hwKpk0 hwKpkHi hct_n hct_s gsp gx0 gx1 gx2 gx8 gx19 gx20 gx21 gx22 gx23 gx24 gx25 gx26 gx27 gx28 gx29 gsimd spF1
  refine Reaches.mono_pre (by dsimp only [spF1]; sep_frame; exact Entails.rfl)
    (encrypt_prekey_prep_6dc_to_8cc (sd := sd) hpl hctx hm hproto hs hsp0 hf_le hrem htv0 htv_lt htv_ns hct_le hwOpkId hwKpk0 hwKpkHi hct_n hct_s hpa hsa gsp gx0 gx1 gx2 gx8 gx19 gx20 gx21 gx22 gx23 gx24 gx25 gx26 gx27 gx28 gx29 gsimd ?_)
  intro rb8 wOpkId' pa1 sa1 hpa1 hsa1 hwOpkId' fsp fx19 fx20 fx22 fx24 fx25 fx26 fx27 fx28 fx29 fsimd spF2 kyberOpt2
  exact Reaches.mono_pre (by dsimp only [spF2, kyberOpt2]; cases kpkId <;> cases kyberCtOpt <;> dsimp only <;> sep_cancel)
    (hcont rb8 wOpkId' pa1 sa1 hpa1 hsa1 hwOpkId' fsp fx19 fx20 fx22 fx24 fx25 fx26 fx27 fx28 fx29 fsimd)

/-! ## 2. PreKey OTR Error Drop (`+0xc54`) & Frame-Minimal Post-`pksm_new` Steps (`+0x9ac`) -/

set_option maxHeartbeats 400000 in
theorem encrypt_c54_to_474 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp} {rb0 rb : MachineRegs} {rem pa' sa' : Nat}
    {sretPtr w21 w23 w27 : BitVec 64} {q16 : BitVec 128} {w32 : BitVec 64}
    {kyberOpt : Option KyberPayload} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : m.freeStackNeed ≤ rem)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx10 : rb.x10 = (rb0.sp - 3040#64) + 0xb00#64)
    (hx19 : rb.x19 = sretPtr) (hx21 : rb.x21 = w21) (hx23 : rb.x23 = w23)
    (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx27 : rb.x27 = w27)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hcont : ∀ r474 : MachineRegs,
      r474.sp = rb0.sp - 3040#64 → r474.x19 = sretPtr → r474.x21 = w21 → r474.x23 = w23 →
      r474.x26 = (rb0.sp - 3040#64) + 0x9d0#64 → r474.x27 = w27 → r474.x28 = (rb0.sp - 3040#64) + 0x4a0#64 →
      SimdCsEq rb0 r474 →
      let spF := rb0.sp - 3040#64
      Reaches onExit (pl.atomAddr encryptAtom.id + 0x474#64)
        (ctx ∗ regsOwn r474 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x8a0#64) 24 ∗
          ptsToU128 (spF + 0x9d0#64) .full q16 ∗ ptsToU64 (spF + 0x9e0#64) .full w32 ∗
          ptsToUninit (spF + 0xb00#64) 24 ∗ m.Heap pa' sa' ∗ Frame) post) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0xc54#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ OptKyberPayloadOwn m.Block (spF + 0x8a0#64) .full kyberOpt ∗
        ptsToUninit (spF + 0x9d0#64) 16 ∗ ptsToUninit (spF + 0x9e0#64) 8 ∗
        ptsToU128 (spF + 0xb00#64) .full q16 ∗ ptsToU64 (spF + 0xb10#64) .full w32 ∗ m.Heap pa' sa' ∗ Frame) post := by
  have hcode := ctx_encrypt_code hctx; have hven := hpl.no_veneers encryptAtom.id 0xc78
  have _ := hcode; have _ := hven; have _ := hsp0; have _ := hf_le; intro spF
  have hr : rb = ({ rb with sp := spF, x10 := spF + 0xb00#64, x19 := sretPtr, x21 := w21, x23 := w23, x26 := spF + 0x9d0#64, x27 := w27, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 }) := by
    cases rb; dsimp only at hsp hx10 hx19 hx21 hx23 hx26 hx27 hx28 hx29 ⊢; rw [hsp, hx10, hx19, hx21, hx23, hx26, hx27, hx28, hx29]
  rw [hr]; cases kyberOpt with
  | none =>
    dsimp only [OptKyberPayloadOwn, spF]; sym_open_inv as ⟨tail16, _, htail16⟩; sym_steps to 0xc68; sym_branch hcbz
    refine reaches_forget_niche_tail ((rb0.sp - 3040#64) + 0x8a0#64) 0#64 24 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) (by omega)
      (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0xb00#64) 16 rfl (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) (reaches_forget_u64 ((rb0.sp - 3040#64) + 0xb10#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 3040#64) + 0xb00#64) 16 8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0xb00#64) + 16#64 = (rb0.sp - 3040#64) + 0xb10#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_)))
    sym_bind_regs r474; simp only [Nat.reduceAdd]; exact Reaches.mono_pre (by dsimp only [ptsToU128, ptsToU64]; sep_cancel) (hcont r474 rfl rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, r474]; exact hsimd))
  | some kp =>
    dsimp only [OptKyberPayloadOwn, RustBoxSliceOwn, spF]; sym_open_inv as ⟨pad4, bufPtr, _, hpad4, _, hlen_lt, hbuf_ne, _⟩; sym_steps to 0xc68; sym_branch hcbz0
    · exact False.elim (hbuf_ne (beq_iff_eq.mp hcbz0))
    · sym_steps to 0xc70; sym_branch hcbz1
      · have hl0 : kp.ciphertext.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz1; simp only [hl0, ↓reduceIte, emp_sepConj]
        refine reaches_forget_pair16 ((rb0.sp - 3040#64) + 0x8a0#64) _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) (reaches_forget_u32_pad4 ((rb0.sp - 3040#64) + 0x8b0#64) _ hpad4 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x8a0#64) 16 8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x8a0#64) + 16#64 = (rb0.sp - 3040#64) + 0x8b0#64 by bv_omega]; sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0xb00#64) 16 rfl (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) (reaches_forget_u64 ((rb0.sp - 3040#64) + 0xb10#64) _ (by sep_frame; exact Entails.rfl)
              (reaches_merge_uninit ((rb0.sp - 3040#64) + 0xb00#64) 16 8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0xb00#64) + 16#64 = (rb0.sp - 3040#64) + 0xb10#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_)))))
        sym_bind_regs r474; simp only [Nat.reduceAdd]; exact Reaches.mono_pre (by dsimp only [ptsToU128, ptsToU64]; sep_cancel) (hcont r474 rfl rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, r474]; exact hsimd))
      · have hl_ne : kp.ciphertext.length ≠ 0 := fun h0 => by simp [h0] at hcbz1
        simp only [hl_ne, ↓reduceIte]; refine reaches_forget_ptsTo bufPtr kp.ciphertext.length (by sep_frame; exact Entails.rfl) rfl ?_
        sym_steps to 0xc78; sym_bind_regs rDe; have hsd : SimdCsEq rb0 rDe := by dsimp only [SimdCsEq, rDe]; exact hsimd
        sym_call (dealloc_no_refund_in_hrm_ctx m bufPtr kp.ciphertext.length pa' sa' hpl hs.runtimeCtx hm)
        have hcs := ‹CalleeSavedPreserved rDe _›; sym_steps to 0x474
        refine reaches_forget_pair16 ((rb0.sp - 3040#64) + 0x8a0#64) _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) (reaches_forget_u32_pad4 ((rb0.sp - 3040#64) + 0x8b0#64) _ hpad4 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x8a0#64) 16 8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x8a0#64) + 16#64 = (rb0.sp - 3040#64) + 0x8b0#64 by bv_omega]; sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0xb00#64) 16 rfl (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) (reaches_forget_u64 ((rb0.sp - 3040#64) + 0xb10#64) _ (by sep_frame; exact Entails.rfl)
              (reaches_merge_uninit ((rb0.sp - 3040#64) + 0xb00#64) 16 8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0xb00#64) + 16#64 = (rb0.sp - 3040#64) + 0xb10#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_)))))
        sym_bind_regs r474; simp only [Nat.reduceAdd]; exact Reaches.mono_pre (by dsimp only [ptsToU128, ptsToU64]; sep_cancel) (hcont r474 rfl rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, r474]; exact simdCsEq_step hsd hcs))

set_option maxHeartbeats 400000 in
theorem encrypt_pksm_err_9ac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {Frame : SepProp} {rb0 rb : MachineRegs} {rem : Nat} {sretPtr : BitVec 64}
    {err : CryptoGames.LibsignalSession.SignalProtocolError} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx22 : rb.x22 = (rb0.sp - 3040#64) + 0x8b8#64)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimd : SimdCsEq rb0 rb)
    (hcont : ∀ (r474 : MachineRegs) (wSpe : BitVec 64) (bs40 : List (BitVec 8)), bs40.length = 40 →
      r474.sp = rb0.sp - 3040#64 → r474.x19 = sretPtr → r474.x26 = (rb0.sp - 3040#64) + 0x9d0#64 → r474.x28 = (rb0.sp - 3040#64) + 0x4a0#64 →
      r474.x27 = wSpe → r474.x21 = word64OfBytesLE bs40 0 → r474.x23 = word64OfBytesLE (bs40.drop 8) 0 → SimdCsEq rb0 r474 →
      let spF := rb0.sp - 3040#64
      Reaches onExit (pl.atomAddr encryptAtom.id + 0x474#64)
        (ctx ∗ regsOwn r474 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x580#64) 248 ∗ ptsToUninit (spF + 0x930#64) 24 ∗
          ptsToU128 (spF + 0x9d0#64) .full (word128OfBytesLE (bs40.drop 16) 0) ∗ ptsToU64 (spF + 0x9e0#64) .full (word64OfBytesLE (bs40.drop 32) 0) ∗
          ((ptsToU64 (sretPtr + 8#64) .full wSpe ∗ ptsTo (sretPtr + 16#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full) ∗ Frame) post) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x9ac#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ PreKeySignalMessageResultOwn m.Block (spF + 0x580#64) .full (.error err) ∗
        ptsToUninit (spF + 0x930#64) 16 ∗ ptsToUninit (spF + 0x940#64) 8 ∗ ptsToUninit (spF + 0x9d0#64) 16 ∗ ptsToUninit (spF + 0x9e0#64) 8 ∗ Frame) post := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; have _ := hsp0; have _ := hf_le; intro spF
  have hr : rb = ({ rb with sp := spF, x19 := sretPtr, x22 := spF + 0x8b8#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64 }) := by
    cases rb; dsimp only at hsp hx19 hx22 hx25 hx26 hx28 ⊢; rw [hsp, hx19, hx22, hx25, hx26, hx28]
  rw [hr]; dsimp only [PreKeySignalMessageResultOwn]; sym_open_inv as ⟨tail192, _, hl192⟩
  refine reaches_apply_sub (Entails.trans speOwn_to_any (relocHead_speAny m.Block (spF + 0x588#64) (sretPtr + 8#64) (by bv_omega)))
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wSpe, bs40, _, hl40⟩
  refine reaches_apply_sub (split_ptsTo_40_off8 (spF + 0x588#64) hl40) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [spF]; sym_steps to 0x474
  refine reaches_forget_u64 ((rb0.sp - 3040#64) + 0x580#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x588#64) _ (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x590#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x598#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x5a0#64) 16 rfl (by dsimp (config := { failIfUnchanged := false }) only [ptsToU128]; sep_frame; exact Entails.rfl)
        (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x5b0#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x5b8#64) 192 hl192 (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x930#64) 16 rfl (by simp (config := { failIfUnchanged := false }) only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x940#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_))))))))
  refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 8 8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x580#64) + 8#64 = (rb0.sp - 3040#64) + 0x588#64 by bv_omega]; sep_frame; exact Entails.rfl)
    (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 16 8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x580#64) + 16#64 = (rb0.sp - 3040#64) + 0x590#64 by bv_omega]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 24 8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x580#64) + 24#64 = (rb0.sp - 3040#64) + 0x598#64 by bv_omega]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 32 16 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x580#64) + 32#64 = (rb0.sp - 3040#64) + 0x5a0#64 by bv_omega]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 48 8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x580#64) + 48#64 = (rb0.sp - 3040#64) + 0x5b0#64 by bv_omega]; sep_frame; exact Entails.rfl)
            (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 56 192 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x580#64) + 56#64 = (rb0.sp - 3040#64) + 0x5b8#64 by bv_omega]; sep_frame; exact Entails.rfl)
              (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x930#64) 16 8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x930#64) + 16#64 = (rb0.sp - 3040#64) + 0x940#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_))))))
  sym_bind_regs r474; simp only [Nat.reduceAdd]; exact Reaches.mono_pre (by dsimp only [ptsToU128, ptsToU64]; sep_cancel) (hcont r474 wSpe bs40 hl40 rfl rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, r474]; exact hsimd))

private def enc9acAtom : CodeAtom :=
  { id := { unit := "__enc_sub", idx := 0x9ac }, align := 4, relocs := [], bytes := [
      0xf942c3e8#32, 0x3dc00b20#32, 0xf942c7fb#32, 0xf942dbe9#32, 0xf942cbf5#32, 0xf942cff7#32, 0xb100051f#32, 0x3c8782c0#32, 0xf904a3e9#32, 0x54001580#32, 0x3ccb8320#32, 0x3ccc8321#32, 0x910ca7e9#32, 0x3ccd8322#32,
      0xf901bbe8#32, 0x910163e8#32, 0x3c8ff120#32, 0x910ce7e9#32, 0x3cce8320#32, 0x3c8ff121#32, 0x910d27e9#32, 0x3cc78321#32, 0x3c8ff122#32, 0x910d67e9#32, 0x3cc98322#32, 0x3c8ff120#32, 0x3cc88320#32, 0x910ba7e9#32,
      0x3c8ff121#32, 0x910be7e9#32, 0x3cc38321#32, 0x3c8ff120#32, 0x3cca8320#32, 0x910c27e9#32, 0x3c8ff122#32, 0x910c67e9#32, 0x3cc58322#32, 0x3c8ff120#32, 0x3cc48320#32, 0x910aa7e9#32, 0x3c8ff121#32, 0x910ae7e9#32,
      0x910ce108#32, 0x3c8ff120#32, 0x3cc68320#32, 0x910b27e9#32, 0x3c8ff122#32, 0x910b67e9#32, 0x3c8ff120#32, 0x3cc782c0#32, 0xf944a3e9#32, 0xf901bffb#32, 0xf901c3f5#32, 0xf901c7f7#32, 0x3d800100#32, 0xf901d3e9#32 ].flatMap leBytes32 }
set_option maxRecDepth 100000 in
private theorem enc9acAtom_ok : checkSubCodeAtom encryptAtom enc9acAtom 0x9ac = true := by decide

set_option maxHeartbeats 400000 in
theorem encrypt_pksm_ok_9ac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {Frame : SepProp} {rb0 rb : MachineRegs} {rem : Nat} {sretPtr : BitVec 64}
    {pm : PreKeySignalMessage} {serAddrs : Option (List (BitVec 8))} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx22 : rb.x22 = (rb0.sp - 3040#64) + 0x8b8#64) (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64)
    (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimd : SimdCsEq rb0 rb)
    (hcont : ∀ rA8c : MachineRegs,
      rA8c.sp = rb0.sp - 3040#64 → rA8c.x19 = sretPtr → rA8c.x20 = (rb0.sp - 3040#64) + 0x58#64 →
      rA8c.x25 = (rb0.sp - 3040#64) + 0x580#64 → rA8c.x26 = (rb0.sp - 3040#64) + 0x9d0#64 → rA8c.x28 = (rb0.sp - 3040#64) + 0x4a0#64 →
      SimdCsEq rb0 rA8c →
      let spF := rb0.sp - 3040#64
      Reaches onExit (pl.atomAddr encryptAtom.id + 0xa8c#64)
        (ctx ∗ regsOwn rA8c ∗ StackBelow spF rem ∗ CiphertextMessageOwn m.Block (spF + 0x370#64) .full (.preKey pm serAddrs) ∗
          ptsToUninit (spF + 0x580#64) 248 ∗ ptsToUninit (spF + 0x930#64) 24 ∗ Frame) post) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x9ac#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x370#64) 248 ∗
        PreKeySignalMessageResultOwn m.Block (spF + 0x580#64) .full (.ok (pm, serAddrs)) ∗
        ptsToUninit (spF + 0x930#64) 16 ∗ ptsToUninit (spF + 0x940#64) 8 ∗ Frame) post := by
  have _ := hsp0; intro spF; let plSub := shiftAtomPl pl encryptAtom.id enc9acAtom.id 0x9ac
  have hsub : ctx ⊢ CodeAtomLoaded enc9acAtom plSub := Entails.trans (ctx_encrypt_code hctx) (codeAtomLoaded_subAtom enc9acAtom_ok)
  refine reaches_pers_extract hsub ?_; rw [show pl.atomAddr encryptAtom.id + 0x9ac#64 = plSub.atomAddr enc9acAtom.id from (shiftAtomPl_atomAddr_self pl encryptAtom.id enc9acAtom.id 0x9ac).symm]
  have hr : rb = ({ rb with sp := spF, x19 := sretPtr, x20 := spF + 0x58#64, x22 := spF + 0x8b8#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64 }) := by
    cases rb; dsimp only at hsp hx19 hx20 hx22 hx25 hx26 hx28 ⊢; rw [hsp, hx19, hx20, hx22, hx25, hx26, hx28]
  rw [hr]; dsimp only [PreKeySignalMessageResultOwn]; refine reaches_apply_sub (relocHead_pksm m.Block pm serAddrs (spF + 0x580#64) (spF + 0x370#64) (by dsimp only [spF]; bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bs240, hw0, hl240⟩; have hw0_ne := isVecCapWord_add_one_ne_zero hw0
  refine reaches_apply_sub (Entails.of_eq (split_ptsTo_240 (spF + 0x588#64) hl240)) (by sep_frame; exact Entails.rfl) (reaches_apply_sub (Entails.of_eq (split_ptsTo_48_hdr (spF + 0x588#64) (bs := bs240.take 48) (by rw [List.length_take, hl240]; decide))) (by sep_frame; exact Entails.rfl) ?_)
  have h370_sp : ptsToUninit (spF + 0x370#64) 248 =
      (ptsToUninit (spF + 0x370#64) 8 ∗ ptsToUninit (spF + 0x378#64) 8 ∗ ptsToUninit (spF + 0x380#64) 8 ∗ ptsToUninit (spF + 0x388#64) 8 ∗ ptsToUninit (spF + 0x390#64) 16 ∗ ptsToUninit (spF + 0x3a0#64) 8 ∗ ptsToUninit (spF + 0x3a8#64) 192) := by
    rw [ptsToUninit_add (m := 8) (n := 240) (by decide), show (spF + 0x370#64) + 8#64 = spF + 0x378#64 by bv_omega, ptsToUninit_add (addr := spF + 0x378#64) (m := 8) (n := 232) (by decide), show (spF + 0x378#64) + 8#64 = spF + 0x380#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x380#64) (m := 8) (n := 224) (by decide), show (spF + 0x380#64) + 8#64 = spF + 0x388#64 by bv_omega, ptsToUninit_add (addr := spF + 0x388#64) (m := 8) (n := 216) (by decide), show (spF + 0x388#64) + 8#64 = spF + 0x390#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x390#64) (m := 16) (n := 200) (by decide), show (spF + 0x390#64) + 16#64 = spF + 0x3a0#64 by bv_omega, ptsToUninit_add (addr := spF + 0x3a0#64) (m := 8) (n := 192) (by decide), show (spF + 0x3a0#64) + 8#64 = spF + 0x3a8#64 by bv_omega]
  refine reaches_apply_sub (Entails.of_eq h370_sp) (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub (Entails.of_eq (uninit_192_split (spF + 0x3a8#64))) (by sep_frame; exact Entails.rfl) ?_)
  dsimp only [Words192At, spF]; sym_steps to 0x24; sym_branch hcmn
  · exact False.elim (hw0_ne (beq_iff_eq.mp hcmn))
  · sym_steps to 0xe0
    rw [show plSub.atomAddr enc9acAtom.id + 0xe0#64 = pl.atomAddr encryptAtom.id + 0xa8c#64 by dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]; bv_omega]
    have hdst48 := (split_ptsTo_48_hdr ((rb0.sp - 3040#64) + 0x378#64) (bs := bs240.take 48) (by rw [List.length_take, hl240]; decide)).symm
    have hdst240 := (split_ptsTo_240 ((rb0.sp - 3040#64) + 0x378#64) hl240).symm
    dsimp only [Words192At, ptsToU128, ptsToU64] at hdst48 hdst240; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hdst48 hdst240
    refine reaches_apply_sub (Entails.of_eq hdst48) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) (reaches_apply_sub (Entails.of_eq hdst240) (by sep_frame; exact Entails.rfl) ?_)
    have hcm_pack : ((ptsToU64 ((rb0.sp - 3040#64) + 0x370#64) .full w0 ∗ ptsTo ((rb0.sp - 3040#64) + 0x378#64) .full bs240) ∗
        ((ptsToU64 ((rb0.sp - 3040#64) + 0x370#64) .full w0 ∗ ptsTo ((rb0.sp - 3040#64) + 0x378#64) .full bs240) -∗ PreKeySignalMessageOwn m.Block ((rb0.sp - 3040#64) + 0x370#64) .full pm serAddrs)) ⊢
        CiphertextMessageOwn m.Block ((rb0.sp - 3040#64) + 0x370#64) .full (.preKey pm serAddrs) := sepImp_mp_swap _ _
    refine reaches_apply_sub hcm_pack (by dsimp only [ptsToU64]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    have hsrc48 := (split_ptsTo_48_hdr ((rb0.sp - 3040#64) + 0x588#64) (bs := bs240.take 48) (by rw [List.length_take, hl240]; decide)).symm
    have hsrc240 := (split_ptsTo_240 ((rb0.sp - 3040#64) + 0x588#64) hl240).symm
    dsimp only [Words192At, ptsToU128, ptsToU64] at hsrc48 hsrc240; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsrc48 hsrc240
    refine reaches_apply_sub (Entails.of_eq hsrc48) (by dsimp (config := { failIfUnchanged := false }) only [ptsToU128, ptsToU64]; sep_frame; exact Entails.rfl) (reaches_apply_sub (Entails.of_eq hsrc240) (by sep_frame; exact Entails.rfl) ?_)
    refine reaches_forget_u64 ((rb0.sp - 3040#64) + 0x580#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x588#64) 240 hl240 (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x930#64) 16 rfl (by sep_frame; exact Entails.rfl) (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x940#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_)))
    refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 8 240 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x580#64) + 8#64 = (rb0.sp - 3040#64) + 0x588#64 by bv_omega]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x930#64) 16 8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x930#64) + 16#64 = (rb0.sp - 3040#64) + 0x940#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_)
    sym_bind_regs rA8c; simp only [Nat.reduceAdd]; exact Reaches.mono_pre (by sep_cancel) (hcont rA8c rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, rA8c]; exact hsimd))

end LibsignalBinary.Proofs.Cli.RatchetEncrypt6
