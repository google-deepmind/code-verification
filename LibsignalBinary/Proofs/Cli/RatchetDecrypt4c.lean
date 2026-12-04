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
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt4a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.RatchetDecrypt2
import LibsignalBinary.Proofs.Cli.RatchetDecrypt3a
import LibsignalBinary.Proofs.Cli.RatchetDecrypt3b
import LibsignalBinary.Proofs.Cli.RatchetDecrypt3c
import LibsignalBinary.Proofs.Cli.RatchetDecrypt4b
import GeneratedLean.CliAtoms

/-!
# `libsignal_cli_ratchet::decrypt_signal` Loaded Session Record (`+0x013c`, `Cli.RatchetDecrypt4c`)

Proves `dec_loaded_some_from_013c` (`+0x013c -> +0x0858 / +0x0200 -> +0x07e0 / +0x0690`)
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetDecrypt4c

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepPersistent
  SepProp StackBelow emp emp_sepConj fdCredit fsEntries ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToU8
  ptsToUninit ptsToUninit_add ptsTo_append regsOwn sepConj_assoc sepConj_emp sepExists_intro)
open Carbon.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (ShaCompress SignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Protocol.DefsLayout (OptSessionStructureOwn ProtocolAddressOwn
  ProtoSessionData RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own SessionStructureOwn
  SignalMessageOwn SignalProtocolErrorAnyOwn resultOkNeg2Word vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn CliAddressRef DirOwn
  PollReadyVecResultOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (DirValidRead identitiesDirBytes)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl_atomAddr_self)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.RatchetDefs (SessionStructureCloneBounded
  amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost decryptSignalAtom
  evalTryDecryptWithState mallocPhysCost_le_linear mallocSlotsCost_le_const tryDecryptWithStateAtom)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (memcpy_in_hrm ptsToU64_pair_eq pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (IsVecCapWord)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16)
open LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 (TryDecryptWithStateBounded tryDecryptPhysCost
  tryDecryptSlotsCost tryDecryptStackNeed tryDecryptWithStateSpec)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (DecArgSlots DecClosureEnv DecSavedRegs
  DecWakerCtx RatchetSmallPool SimdV10To15Eq liftDecSymOk readSlice16_leBytes64_pair
  reaches_exit_decSub reaches_with_decSub sepImp_mp_swap simdV10To15Eq_step simdV10To15Eq_upd
  word64_leBytes64_pair_0 word64_leBytes64_pair_8)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt2a (DecExitPost Words36At ptsTo_eq_words36)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt2 (dec_inline_session_clone)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3a (DecSpeVecOwn DecSpillSlots)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3b (dec_fail_from_0858 dec_ver_mismatch_at_07e0)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3c (decArgSlots_u64 reaches_forget_words36)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt4a (DecSignalPost decSignalPost_err decWin0000Atom
  decWin0000Atom_ok isVecCapWord_ne_neg123 ratchetDecAfterTryEval ratchetDecAfterTryEval_isPanic
  ratchetDecLoadedEval signalMessage_peek_ver split_u64_zero_u32_pair)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt4b (dec_try_and_tail_from_0690)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom)

attribute [local simp]
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  readSlice16_leBytes64_pair word64_leBytes64_pair_0 word64_leBytes64_pair_8

private theorem pack_empty_vecVec_from_parts (block : BitVec 64 → Nat → SepProp)
    (p prevBuf : BitVec 64) (prevCap : Nat)
    (hp24 : p.toNat + 24 ≤ 2 ^ 64) (hpv_lt : prevCap < 2 ^ 63) (hpv_24 : 24 * prevCap < 2 ^ 63)
    (hpv_ne : prevBuf ≠ 0#64) (hpv_al : prevBuf.toNat % 8 = 0)
    (hpv_bnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 (BitVec.ofNat 64 prevCap) ++ leBytes64 prevBuf) ∗
      ptsToU32 (p + 0x10#64) .full 0#32 ∗ ptsToU32 (p + 0x14#64) .full 0#32 ∗
      (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ block prevBuf (24 * prevCap))) ⊢
      RustVecVecU8Own block p .full [] := by
  rw [← ptsToU64_pair_eq p, show p + 0x14#64 = (p + 0x10#64) + 4#64 by bv_omega,
      ← sepConj_assoc (ptsToU32 (p + 0x10#64) _ _), ← split_u64_zero_u32_pair (p + 0x10#64)]
  dsimp only [RustVecVecU8Own, RustVecU8SliceOwn]
  refine Entails.trans ?_ (sepExists_intro _ prevCap); refine Entails.trans ?_ (sepExists_intro _ prevBuf)
  rw [pure_eq_emp ⟨hp24, Nat.zero_le _, hpv_lt, hpv_24, hpv_ne, hpv_al, hpv_bnd⟩, emp_sepConj]
  simp only [List.length_nil, Nat.sub_zero, Nat.mul_zero, BitVec.add_zero]
  by_cases hc0 : prevCap = 0 <;> simp only [hc0, ↓reduceIte, emp_sepConj] <;> dsimp only [ptsToU64] <;> sep_perm

private theorem optSessionStructure_some_eq (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    OptSessionStructureOwn block p dq (some sd) = SessionStructureOwn block p dq sd := rfl

section
attribute [local irreducible] RustVecU8Own RustVecVecU8Own SessionStructureOwn OptSessionStructureOwn CliHwStorageInv
  SignalMessageOwn ProtocolAddressOwn CliAddressOwn CliAddressRef DirOwn CoinsState
  SignalProtocolErrorAnyOwn PollReadyVecResultOwn DecSignalPost

/-! ## 4. Loaded Session Record (`+0x013c`): Copy/Setup Stepper & Branch Dispatch -/

set_option maxHeartbeats 400000 in
private theorem dec_loaded_step_to_branch {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {rb0 rb : MachineRegs} {spF : BitVec 64} {rem prevCap : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr prevBuf wOpt0 : BitVec 64}
    {dqSm : Dfrac} {sm : SignalMessage} {smAddrs : Option (List (BitVec 8))}
    {bs336 : List (BitVec 8)} {curr : Option ProtoSessionData}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hsp_al : spF.toNat % 16 = 0) (hf_bnd : spF.toNat + 3856 ≤ 2 ^ 64) (hrem : 16 ≤ rem)
    (hsm_ne : smPtr ≠ 0#64)
    (hpv_lt : prevCap < 2 ^ 63) (hpv_24 : 24 * prevCap < 2 ^ 63)
    (hpv_ne : prevBuf ≠ 0#64) (hpv_al : prevBuf.toNat % 8 = 0)
    (hpv_bnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64)
    (hl336 : bs336.length = 336)
    (hsp : rb.sp = spF) (hx20 : rb.x20 = BitVec.ofNat 64 prevCap)
    (hx21 : rb.x21 = 0#64) (hx23 : rb.x23 = spF + 0x610#64)
    (hx25 : rb.x25 = prevBuf) (hx27 : rb.x27 = sretPtr) (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ (isNone : Bool) (rOut : MachineRegs),
      ((wOpt0 + 1#64 == 0#64) = isNone) → rOut.sp = spF → rOut.x23 = spF + 0x610#64 →
      SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + if isNone then 0x0858#64 else 0x0200#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗
          DecSpillSlots spF sretPtr localPtr smPtr (sm.messageVersion.zeroExtend 32) ∗
          DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
          RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
          OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr ∗
          ptsToUninit (spF + 0x2b0#64) 0x50 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
          ptsToUninit (spF + 0x320#64) 0x2b0 ∗ DecClosureEnv spF smPtr remotePtr ∗
          DecSpeVecOwn m.Block spF false ∗ ptsToUninit (spF + 0x610#64) 0x890 ∗
          DecSavedRegs (spF + 0xea0#64) rb0 ∗
          SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ Frame) post) :
    let bs348 := leBytes32 0#32 ++ leBytes64 wOpt0 ++ bs336
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x013c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        ptsToUninit (spF + 0x140#64) 0x1c0 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0x28 ∗ ptsTo (spF + 0x348#64) .full (bs348.drop 36) ∗
        Words36At (spF + 0x480#64) (bs348.take 36) ∗ ptsToUninit (spF + 0x4a4#64) 0x16c ∗
        ptsToUninit (spF + 0x610#64) 0x890 ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗
        (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
        ((ptsToU64 (spF + 0x158#64) .full wOpt0 ∗ ptsTo (spF + 0x160#64) .full bs336) -∗
          OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr) ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ Frame) post := by
  intro bs348
  have _ := hsp_al; have _ := hf_bnd; have _ := hrem; have _ := hsm_ne
  have hpv_cap : IsVecCapWord (BitVec.ofNat 64 prevCap) := by
    have htn : (BitVec.ofNat 64 prevCap).toNat = prevCap := Nat.mod_eq_of_lt (by omega)
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      have ht := congrArg BitVec.toNat h <;> rw [htn] at ht
    · rw [show vecNoneNicheWord.toNat = 2 ^ 64 - 1 by decide] at ht; omega
    · rw [show resultOkNeg2Word.toNat = 2 ^ 64 - 2 by decide] at ht; omega
    · rw [show (-3#64 : BitVec 64).toNat = 2 ^ 64 - 3 by decide] at ht; omega
  have hpv_ne123 := isVecCapWord_ne_neg123 hpv_cap
  have h0c0_sp : ptsToUninit spF 0xc0 =
      (ptsToUninit spF 0x58 ∗ ptsToUninit (spF + 0x58#64) 8 ∗ ptsToUninit (spF + 0x60#64) 0x18 ∗
        ptsToUninit (spF + 0x78#64) 8 ∗ ptsToUninit (spF + 0x80#64) 0x18 ∗ ptsToUninit (spF + 0x98#64) 8 ∗
        ptsToUninit (spF + 0xa0#64) 4 ∗ ptsToUninit (spF + 0xa4#64) 4 ∗ ptsToUninit (spF + 0xa8#64) 0x18) := by
    rw [ptsToUninit_add (m := 0x58) (n := 0x68) (by decide),
        ptsToUninit_add (addr := spF + 0x58#64) (m := 8) (n := 0x60) (by decide),
        ptsToUninit_add (addr := (spF + 0x58#64) + 8#64) (m := 0x18) (n := 0x48) (by decide),
        ptsToUninit_add (addr := ((spF + 0x58#64) + 8#64) + 0x18#64) (m := 8) (n := 0x40) (by decide),
        ptsToUninit_add (addr := (((spF + 0x58#64) + 8#64) + 0x18#64) + 8#64) (m := 0x18) (n := 0x28) (by decide),
        ptsToUninit_add (addr := ((((spF + 0x58#64) + 8#64) + 0x18#64) + 8#64) + 0x18#64) (m := 8) (n := 0x20) (by decide),
        ptsToUninit_add (addr := (((((spF + 0x58#64) + 8#64) + 0x18#64) + 8#64) + 0x18#64) + 8#64) (m := 4) (n := 0x1c) (by decide),
        ptsToUninit_add (addr := ((((((spF + 0x58#64) + 8#64) + 0x18#64) + 8#64) + 0x18#64) + 8#64) + 4#64) (m := 4) (n := 0x18) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h140_sp : ptsToUninit (spF + 0x140#64) 0x1c0 =
      (ptsToUninit (spF + 0x140#64) 16 ∗ ptsToUninit (spF + 0x150#64) 4 ∗
        ptsToUninit (spF + 0x154#64) 16 ∗ ptsToUninit (spF + 0x164#64) 16 ∗
        ptsToUninit (spF + 0x174#64) 4 ∗ ptsToUninit (spF + 0x178#64) 312 ∗ ptsToUninit (spF + 0x2b0#64) 0x50) := by
    rw [ptsToUninit_add (m := 16) (n := 0x1b0) (by decide),
        ptsToUninit_add (addr := (spF + 0x140#64) + 16#64) (m := 4) (n := 0x1ac) (by decide),
        ptsToUninit_add (addr := ((spF + 0x140#64) + 16#64) + 4#64) (m := 16) (n := 0x19c) (by decide),
        ptsToUninit_add (addr := (((spF + 0x140#64) + 16#64) + 4#64) + 16#64) (m := 16) (n := 0x18c) (by decide),
        ptsToUninit_add (addr := ((((spF + 0x140#64) + 16#64) + 4#64) + 16#64) + 16#64) (m := 4) (n := 0x188) (by decide),
        ptsToUninit_add (addr := (((((spF + 0x140#64) + 16#64) + 4#64) + 16#64) + 16#64) + 4#64) (m := 312) (n := 0x50) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h4a4_sp : ptsToUninit (spF + 0x4a4#64) 0x16c =
      (ptsToUninit (spF + 0x4a4#64) 0x12c ∗ ptsToUninit (spF + 0x5d0#64) 8 ∗
        ptsToUninit (spF + 0x5d8#64) 4 ∗ ptsToUninit (spF + 0x5dc#64) 1 ∗ ptsToUninit (spF + 0x5dd#64) 3 ∗
        ptsToUninit (spF + 0x5e0#64) 8 ∗ ptsToUninit (spF + 0x5e8#64) 8 ∗ ptsToUninit (spF + 0x5f0#64) 8 ∗
        ptsToUninit (spF + 0x5f8#64) 8 ∗ ptsToUninit (spF + 0x600#64) 8 ∗ ptsToUninit (spF + 0x608#64) 8) := by
    rw [ptsToUninit_add (m := 0x12c) (n := 0x40) (by decide),
        ptsToUninit_add (addr := (spF + 0x4a4#64) + 0x12c#64) (m := 8) (n := 0x38) (by decide),
        ptsToUninit_add (addr := ((spF + 0x4a4#64) + 0x12c#64) + 8#64) (m := 4) (n := 0x34) (by decide),
        ptsToUninit_add (addr := (((spF + 0x4a4#64) + 0x12c#64) + 8#64) + 4#64) (m := 1) (n := 0x33) (by decide),
        ptsToUninit_add (addr := ((((spF + 0x4a4#64) + 0x12c#64) + 8#64) + 4#64) + 1#64) (m := 3) (n := 0x30) (by decide),
        ptsToUninit_add (addr := (((((spF + 0x4a4#64) + 0x12c#64) + 8#64) + 4#64) + 1#64) + 3#64) (m := 8) (n := 0x28) (by decide),
        ptsToUninit_add (addr := ((((((spF + 0x4a4#64) + 0x12c#64) + 8#64) + 4#64) + 1#64) + 3#64) + 8#64) (m := 8) (n := 0x20) (by decide),
        ptsToUninit_add (addr := (((((((spF + 0x4a4#64) + 0x12c#64) + 8#64) + 4#64) + 1#64) + 3#64) + 8#64) + 8#64) (m := 8) (n := 0x18) (by decide),
        ptsToUninit_add (addr := ((((((((spF + 0x4a4#64) + 0x12c#64) + 8#64) + 4#64) + 1#64) + 3#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 0x10) (by decide),
        ptsToUninit_add (addr := (((((((((spF + 0x4a4#64) + 0x12c#64) + 8#64) + 4#64) + 1#64) + 3#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h0c0_sp, h140_sp, h4a4_sp, decArgSlots_u64 spF pl smPtr remotePtr localPtr sessPtr idPtr]
  sep_rw [signalMessage_peek_ver m.Block smPtr dqSm sm smAddrs]
  sym_open_inv as ⟨hsm_120⟩
  have _ : (smPtr + 0x70#64).toNat + 1 ≤ 2 ^ 64 := by bv_omega
  dsimp only [Words36At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_decSub decWin0000Atom 0x0000 0x013c hpl hctx decWin0000Atom_ok rfl fun hsub hven => ?_
  have _ := hsub; have _ := hven decWin0000Atom.id 0x1a4
  have hr : rb = { rb with
      sp := spF, x20 := BitVec.ofNat 64 prevCap, x21 := 0#64,
      x23 := spF + 0x610#64, x25 := prevBuf, x27 := sretPtr } := by
    cases rb; dsimp only at hsp hx20 hx21 hx23 hx25 hx27 ⊢; rw [hsp, hx20, hx21, hx23, hx25, hx27]
  rw [hr]; sym_steps 1; sym_branch hbr2
  · sym_steps 2; sym_branch hbr1
    · exfalso; exact hpv_ne123.2.2 (beq_iff_eq.mp hbr1)
    · sym_steps 13
      have _ : spF + 0x178#64 ≠ 0#64 := by bv_omega
      have _ : spF + 0x348#64 ≠ 0#64 := by bv_omega
      have _ : (spF + 0x178#64).toNat + 312 ≤ (spF + 0x348#64).toNat := by bv_omega
      have hl348 : bs348.length = 348 := by dsimp only [bs348]; simp [hl336]
      have _ : (bs348.drop 36).length = 312 := by simp [hl348]
      sym_call (liftDecSymOk decWin0000Atom 0x0000 (memcpy_in_hrm .full (bs348.drop 36) hpl hctx))
      have hs1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimd) ‹CalleeSavedPreserved _ _›
      have h154_pack : (ptsToU128 (spF + 0x154#64) .full (word128OfBytesLE (bs348.take 36) 0) ∗
          ptsToU128 (spF + 0x164#64) .full (word128OfBytesLE ((bs348.take 36).drop 16) 0) ∗
          ptsToU32 (spF + 0x174#64) .full (word32OfBytesLE ((bs348.take 36).drop 32) 0) ∗
          ptsTo (spF + 0x178#64) .full (bs348.drop 36)) =
          (ptsToU32 (spF + 0x154#64) .full 0#32 ∗ ptsToU64 (spF + 0x158#64) .full wOpt0 ∗
            ptsTo (spF + 0x160#64) .full bs336) := by
        have hw36 := (ptsTo_eq_words36 (spF + 0x154#64) (bs := bs348.take 36) (by simp [hl348])).symm
        dsimp only [Words36At] at hw36; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hw36
        rw [← sepConj_assoc, ← sepConj_assoc,
            show ((ptsToU128 (spF + 0x154#64) .full (word128OfBytesLE (bs348.take 36) 0) ∗
              ptsToU128 (spF + 0x164#64) .full (word128OfBytesLE ((bs348.take 36).drop 16) 0)) ∗
              ptsToU32 (spF + 0x174#64) .full (word32OfBytesLE ((bs348.take 36).drop 32) 0)) =
              (ptsToU128 (spF + 0x154#64) .full (word128OfBytesLE (bs348.take 36) 0) ∗
                ptsToU128 (spF + 0x164#64) .full (word128OfBytesLE ((bs348.take 36).drop 16) 0) ∗
                ptsToU32 (spF + 0x174#64) .full (word32OfBytesLE ((bs348.take 36).drop 32) 0)) by sep_perm,
            hw36]
        have happ := (ptsTo_append (addr := spF + 0x154#64) (dq := .full) (bs1 := bs348.take 36) (bs2 := bs348.drop 36) (by simp [hl348])).symm
        rw [show (bs348.take 36).length = 36 by simp [hl348], List.take_append_drop] at happ
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at happ; rw [happ]; dsimp only [bs348]
        rw [List.append_assoc, ptsTo_append (addr := spF + 0x154#64) (dq := .full) (by simp [hl336]),
            ptsTo_append (addr := (spF + 0x154#64) + BitVec.ofNat 64 (leBytes32 0#32).length) (dq := .full) (by simp [hl336])]
        simp only [show (leBytes32 0#32).length = 4 by simp, show (leBytes64 wOpt0).length = 8 by simp,
          BitVec.add_assoc, BitVec.reduceAdd]; rfl
      refine reaches_apply_sub (Entails.of_eq h154_pack)
        (by dsimp only [ptsToU32, ptsToU128]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
      sym_steps 21
      have hjoin : ∀ (isNone : Bool) (rOut : MachineRegs),
          ((wOpt0 + 1#64 == 0#64) = isNone) → rOut.sp = spF → rOut.x23 = spF + 0x610#64 →
          SimdV10To15Eq rb0 rOut →
          Reaches onExit (pl.atomAddr decryptSignalAtom.id + if isNone then 0x0858#64 else 0x0200#64)
            (ctx ∗ regsOwn rOut ∗
              ptsTo (spF + 88#64) .full (leBytes64 sretPtr) ∗
              ptsTo (spF + 1544#64) .full (leBytes64 0#64) ∗
              ptsTo (spF + 1512#64) .full (leBytes64 smPtr) ∗
              ptsTo (spF + 152#64) .full (leBytes64 smPtr) ∗
              ptsTo (spF + 164#64) .full (leBytes32 (sm.messageVersion.zeroExtend 32)) ∗
              ptsTo (spF + 120#64) .full (leBytes64 localPtr) ∗
              ptsTo (spF + 1528#64) .full (leBytes64 0#64) ∗
              ptsTo (spF + 1488#64) .full (leBytes64 remotePtr) ∗
              ptsTo (spF + 1536#64) .full (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64))) ∗
              ptsTo (spF + 1520#64) .full (leBytes64 (spF + 1488#64)) ∗
              ptsTo (spF + 1504#64) .full (leBytes64 (spF + 1500#64)) ∗
              ptsTo (spF + 1500#64) .full [(BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)).truncate 8] ∗
              ptsTo (spF + 320#64) .full (leBytes64 (BitVec.ofNat 64 prevCap) ++ leBytes64 prevBuf) ∗
              ptsTo (spF + 336#64) .full (leBytes32 0#32) ∗
              ptsToU32 (spF + 340#64) .full 0#32 ∗
              ptsToU64 (spF + 344#64) .full wOpt0 ∗ ptsTo (spF + 352#64) .full bs336 ∗
              ptsToU8 (smPtr + 112#64) dqSm sm.messageVersion ∗
              ptsTo (spF + 840#64) .full (bs348.drop 36) ∗
              ptsToU128 (spF + 1152#64) .full (word128OfBytesLE (bs348.take 36) 0) ∗
              ptsToU128 (spF + 1168#64) .full (word128OfBytesLE ((bs348.take 36).drop 16) 0) ∗
              ptsToU32 (spF + 1184#64) .full (word32OfBytesLE ((bs348.take 36).drop 32) 0) ∗
              ptsTo (spF + 192#64) .full (leBytes64 smPtr ++ leBytes64 remotePtr) ∗
              ptsTo (spF + 208#64) .full (leBytes64 localPtr ++ leBytes64 sessPtr) ∗
              ptsTo (spF + 224#64) .full (leBytes64 (pl.atomAddr ExtDepsStoresLayout.sessionStoreVtAtom.id) ++ leBytes64 idPtr) ∗
              ptsTo (spF + 240#64) .full (leBytes64 (pl.atomAddr ExtDepsStoresLayout.identityStoreVtAtom.id) ++ leBytes64 (spF + 0xe8f#64)) ∗
              ptsToU64 (spF + 256#64) .full smPtr ∗ ptsToU64 (spF + 264#64) .full remotePtr ∗
              ptsToU64 (spF + 272#64) .full localPtr ∗ ptsToU64 (spF + 280#64) .full sessPtr ∗
              ptsToU64 (spF + 288#64) .full (pl.atomAddr ExtDepsStoresLayout.sessionStoreVtAtom.id) ∗
              ptsToU64 (spF + 296#64) .full idPtr ∗
              ptsToU64 (spF + 304#64) .full (pl.atomAddr ExtDepsStoresLayout.identityStoreVtAtom.id) ∗
              ptsToU64 (spF + 312#64) .full (spF + 0xe8f#64) ∗
              (ptsToU8 (smPtr + 112#64) dqSm sm.messageVersion -∗
                SignalMessageOwn m.Block smPtr dqSm sm smAddrs) ∗
              StackBelow spF rem ∗ ptsToUninit spF 88 ∗ ptsToUninit (spF + 96#64) 24 ∗
              ptsToUninit (spF + 128#64) 24 ∗ ptsToUninit (spF + 160#64) 4 ∗
              ptsToUninit (spF + 168#64) 24 ∗ ptsToUninit (spF + 688#64) 80 ∗
              DecWakerCtx spF pl ∗ ptsToUninit (spF + 792#64) 8 ∗
              ptsToUninit (spF + 800#64) 40 ∗ ptsToUninit (spF + 1188#64) 300 ∗
              ptsToUninit (spF + 1496#64) 4 ∗ ptsToUninit (spF + 1501#64) 3 ∗
              ptsToUninit (spF + 1552#64) 2192 ∗ DecSavedRegs (spF + 3744#64) rb0 ∗
              (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
              ((ptsToU64 (spF + 344#64) .full wOpt0 ∗ ptsTo (spF + 352#64) .full bs336) -∗
                OptSessionStructureOwn m.Block (spF + 344#64) .full curr) ∗ Frame) post := by
        intro isNone rOut hopt q_sp q_23 hsO
        sep_rw [sepImp_mp_swap (ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion)
          (SignalMessageOwn m.Block smPtr dqSm sm smAddrs)]
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 0x158#64) .full wOpt0 ∗ ptsTo (spF + 0x160#64) .full bs336)
          (OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr)]
        have hargs_fold := (decArgSlots_u64 spF pl smPtr remotePtr localPtr sessPtr idPtr).symm
        refine reaches_apply_sub (Entails.of_eq hargs_fold)
          (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
        refine reaches_apply_sub
          (pack_empty_vecVec_from_parts m.Block (spF + 0x140#64) prevBuf prevCap
            (by bv_omega) hpv_lt hpv_24 hpv_ne hpv_al hpv_bnd)
          (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo_len (spF + 0x348#64) 312 (bs := bs348.drop 36) (by simp [hl348])
          (by sep_frame; exact Entails.rfl)
          (reaches_forget_words36 (spF + 0x480#64) (bs := bs348.take 36) (by simp [hl348])
            (by dsimp only [Words36At, ptsToU32, ptsToU128]; sep_frame; exact Entails.rfl) ?_)
        refine reaches_merge_uninit (spF + 0x320#64) 0x28 312 (by decide)
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit (spF + 0x320#64) 0x160 36 (by decide)
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
            (reaches_merge_uninit (spF + 0x320#64) 0x184 0x12c (by decide)
              (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_))
        have htr8 : (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)).truncate 8 = 2#8 := rfl
        have htr8_64 : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 := rfl
        exact Reaches.mono_pre
          (by dsimp only [DecSpillSlots, DecClosureEnv, DecSpeVecOwn, ptsToU8, ptsToU32, ptsToU64]
              rw [htr8, htr8_64]; simp only [Nat.reduceAdd]; sep_perm)
          (hk isNone rOut hopt q_sp q_23 hsO)
      sym_branch hopt_none
      · exit_dec_sub pl ctx 0x0858#64; sym_bind_regs r0858
        exact Reaches.mono_pre (by sep_perm) (hjoin true r0858 hopt_none rfl rfl (simdV10To15Eq_upd hs1))
      · exit_dec_sub pl ctx 0x0200#64; sym_bind_regs r0200
        exact Reaches.mono_pre (by sep_perm) (hjoin false r0200 hopt_none rfl rfl (simdV10To15Eq_upd hs1))
  · exfalso; apply hpv_ne123.2.1
    have heq : BitVec.ofNat 64 prevCap + 2#64 = 0#64 := bne_eq_false_iff_eq.mp hbr2
    dsimp only [resultOkNeg2Word]; bv_omega

set_option maxHeartbeats 400000 in
theorem dec_loaded_some_from_013c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpool : RatchetSmallPool onExit pl ctx m)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortEnv abortPre : SepProp}
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (habort : ∀ curEntries, abortEnv ∗ fsEntries .full curEntries ⊢ abortPre)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretP stateP senderP receiverP smP nextP
          dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA))
    {rb0 rb : MachineRegs} {rem pa sa paOrig saOrig prevCap : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr prevBuf wOpt0 : BitVec 64}
    {dqSm dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {sm : SignalMessage} {smAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges} {tape bs336 : List (BitVec 8)}
    {curr : Option ProtoSessionData}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat)
    (hrem : max (208 + m.mallocStackNeed) (max (tryDecryptStackNeed m pops)
      (max 384 (max (160 + m.freeStackNeed)
        (max pops.callStack (96 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack))))) ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsm_ne : smPtr ≠ 0#64) (hsm_al : smPtr.toNat % 8 = 0) (hsm_addrs : smAddrs = sm.addresses)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0)
    (hloc_ne : localPtr ≠ 0#64) (hloc_al : localPtr.toNat % 8 = 0)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrName_le : rName.length ≤ 8180)
    (hdvr_id : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hpv_lt : prevCap < 2 ^ 63) (hpv_24 : 24 * prevCap < 2 ^ 63)
    (hpv_ne : prevBuf ≠ 0#64) (hpv_al : prevBuf.toNat % 8 = 0)
    (hpv_bnd : prevBuf.toNat + 24 * prevCap ≤ 2 ^ 64)
    (hl336 : bs336.length = 336)
    (hwOpt : match curr with
      | none => wOpt0 = vecNoneNicheWord
      | some _ => IsVecCapWord wOpt0)
    (hdom_curr : ∀ sd, curr = some sd →
      SessionStructureCloneBounded sd ∧
      amortizedSessionClonePhysCost sd ≤ 33554432 ∧
      amortizedSessionCloneSlotsCost sd ≤ 16384 ∧
      (∀ pt sd'' rik,
        evalTryDecryptWithState F K pops sd sm rName rDev lName lDev tape = .ok (pt, sd'', rik) →
        sops.sessSerBounded [] (some sd'')) ∧
      TryDecryptWithStateBounded F K pops sd sm rName lName tape ∧
      (∀ selfS tr, pops.trExtract sd selfS = .ok tr →
        ¬ sd.remoteIdentityPublic.isEmpty ∧ decodeIdentityKey sd.remoteIdentityPublic = .ok tr.remoteIdentityKey))
    (hpanic_fs : (ratchetDecLoadedEval F K pops sops entries sm rName rDev lName lDev chIdOwn chIdPeers chSess tape curr).isPanic = true → dqFs = .full)
    (hpa : SMALL_POOL_ENTRY_PHYS + 33554432 + tryDecryptPhysCost pops sm.ciphertext.length +
      max (pops.callPhys + mallocPhysCost 17) (3 * 2165000 + 2 * sops.pollPhys + sops.sessPollPhys) ≤ pa)
    (hsa : SMALL_POOL_ENTRY_SLOTS + 16384 + tryDecryptSlotsCost pops sm.ciphertext.length +
      max (pops.callSlots + mallocSlotsCost 17) (3 * 128 + 2 * sops.pollSlots + sops.sessPollSlots) ≤ sa)
    (hpa_orig : paOrig ≤ pa - (SMALL_POOL_ENTRY_PHYS + 33554432 + tryDecryptPhysCost pops sm.ciphertext.length +
      max (pops.callPhys + mallocPhysCost 17) (3 * 2165000 + 2 * sops.pollPhys + sops.sessPollPhys)))
    (hsa_orig : saOrig ≤ sa - (SMALL_POOL_ENTRY_SLOTS + 16384 + tryDecryptSlotsCost pops sm.ciphertext.length +
      max (pops.callSlots + mallocSlotsCost 17) (3 * 128 + 2 * sops.pollSlots + sops.sessPollSlots)))
    (hsp : rb.sp = rb0.sp - 3856#64) (hx20 : rb.x20 = BitVec.ofNat 64 prevCap)
    (hx21 : rb.x21 = 0#64) (hx23 : rb.x23 = (rb0.sp - 3856#64) + 0x610#64)
    (hx25 : rb.x25 = prevBuf) (hx27 : rb.x27 = sretPtr) (hsimd : SimdV10To15Eq rb0 rb) :
    let spF := rb0.sp - 3856#64
    let loadedRes := ratchetDecLoadedEval F K pops sops entries sm rName rDev lName lDev chIdOwn chIdPeers chSess tape curr
    let bs348 := leBytes32 0#32 ++ leBytes64 wOpt0 ++ bs336
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x013c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        ptsToUninit (spF + 0x140#64) 0x1c0 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0x28 ∗ ptsTo (spF + 0x348#64) .full (bs348.drop 36) ∗
        Words36At (spF + 0x480#64) (bs348.take 36) ∗ ptsToUninit (spF + 0x4a4#64) 0x16c ∗
        ptsToUninit (spF + 0x610#64) 0x890 ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗
        (if prevCap = 0 then emp else ptsToUninit prevBuf (24 * prevCap) ∗ m.Block prevBuf (24 * prevCap)) ∗
        ((ptsToU64 (spF + 0x158#64) .full wOpt0 ∗ ptsTo (spF + 0x160#64) .full bs336) -∗
          OptSessionStructureOwn m.Block (spF + 0x158#64) .full curr) ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗
        fsEntries dqFs entries ∗ m.Heap pa sa ∗ (if loadedRes.isPanic then abortEnv else emp))
      (DecExitPost rb0 rem (DecSignalPost m sretPtr smPtr remotePtr localPtr sessPtr idPtr
        dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev paOrig saOrig loadedRes)) := by
  intro spF loadedRes bs348
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hf_bnd : spF.toNat + 3856 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  refine Reaches.mono_pre (by dsimp only [spF, bs348]; sep_perm)
    (dec_loaded_step_to_branch m (rb0 := rb0) (rb := rb) (spF := spF) (rem := rem) (prevCap := prevCap)
      (sretPtr := sretPtr) (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr)
      (sessPtr := sessPtr) (idPtr := idPtr) (prevBuf := prevBuf) (wOpt0 := wOpt0)
      (dqSm := dqSm) (sm := sm) (smAddrs := smAddrs) (bs336 := bs336) (curr := curr)
      (Frame := ptsToUninit sretPtr 48 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗
        fsEntries dqFs entries ∗ m.Heap pa sa ∗ (if loadedRes.isPanic then abortEnv else emp))
      hpl hctx hspF_al hf_bnd (by omega) hsm_ne
      hpv_lt hpv_24 hpv_ne hpv_al hpv_bnd hl336 hsp hx20 hx21 hx23 hx25 hx27 hsimd
      fun isNone rOut hopt q_sp q_23 hsO => ?_)
  let msgVer32 := sm.messageVersion.zeroExtend 32
  cases isNone with
  | true =>
    cases curr with
    | some sd => exfalso; exact (isVecCapWord_ne_neg123 hwOpt).2.2 (beq_iff_eq.mp hopt)
    | none =>
      have hld_err : loadedRes = .err := rfl
      rw [hld_err]; simp only [show HrmEval.err.isPanic = false from rfl, Bool.false_eq_true, ↓reduceIte, sepConj_emp]
      exact Reaches.mono_pre (by dsimp only [msgVer32, spF]; sep_perm)
        (dec_fail_from_0858 m (rb := rOut) (pa := pa) (sa := sa) (hasErr := false)
          (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
          (msgVer32 := msgVer32) (curr := none)
          (Frame := SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CliAddressOwn m.Block remotePtr dqR rName rDev ∗
            CliAddressOwn m.Block localPtr dqL lName lDev ∗
            DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
            DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
            DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
            CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries dqFs entries)
          hpl hctx hproto.maxLogOff hs.runtimeCtx hm hsp0 hf_le (by omega) hsret_al hsret_48
          (have := mallocPhysCost_le_linear 17; by omega) (have := mallocSlotsCost_le_const 17; by omega)
          q_sp hsO
          fun pa' sa' hpa' hsa' =>
            Entails.trans (by sep_perm)
              (decSignalPost_err (c1 := chIdOwn) (c2 := chIdPeers) (c3 := chSess)
                (np' := nextPtr) (tp' := tape) (pa := pa') (sa := sa') rfl
                (have := mallocPhysCost_le_linear 17; by omega)
                (have := mallocSlotsCost_le_const 17; by omega)))
  | false =>
    cases curr with
    | none =>
      exfalso; have hw1 : wOpt0 + 1#64 = 0#64 := by rw [hwOpt]; decide
      exact beq_eq_false_iff_ne.mp hopt hw1
    | some sd =>
      obtain ⟨hcl_bnd, hcl_pa, hcl_sa, hser_all, htry_bnd, hrik_all⟩ := hdom_curr sd rfl
      have hsd_eq := optSessionStructure_some_eq m.Block (spF + 0x158#64) .full sd
      rw [hsd_eq]; dsimp only [DecSpillSlots]
      have h058_sp : ptsToUninit spF 0x58 = (ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 0x50) :=
        ptsToUninit_add (m := 8) (n := 0x50) (by decide)
      have h060_sp : ptsToUninit (spF + 0x60#64) 0x18 = (ptsToUninit (spF + 0x60#64) 8 ∗ ptsToUninit (spF + 0x68#64) 0x10) := by
        rw [ptsToUninit_add (m := 8) (n := 0x10) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have h080_sp : ptsToUninit (spF + 0x80#64) 0x18 = (ptsToUninit (spF + 0x80#64) 8 ∗ ptsToUninit (spF + 0x88#64) 0x10) := by
        rw [ptsToUninit_add (m := 8) (n := 0x10) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have h0a8_sp : ptsToUninit (spF + 0xa8#64) 0x18 = (ptsToUninit (spF + 0xa8#64) 16 ∗ ptsToUninit (spF + 0xb8#64) 8) := by
        rw [ptsToUninit_add (m := 16) (n := 8) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have h610_sp : ptsToUninit (spF + 0x610#64) 0x890 =
          (ptsToUninit (spF + 0x610#64) 104 ∗ ptsToUninit (spF + 0x678#64) 0x4e8 ∗
            ptsToUninit (spF + 0xb60#64) 96 ∗ ptsToUninit (spF + 0xbc0#64) 0x100 ∗
            ptsToUninit (spF + 0xcc0#64) 344 ∗ ptsToUninit (spF + 0xe18#64) 0x88) := by
        rw [ptsToUninit_add (m := 104) (n := 0x828) (by decide),
            ptsToUninit_add (addr := (spF + 0x610#64) + 104#64) (m := 0x4e8) (n := 0x340) (by decide),
            ptsToUninit_add (addr := ((spF + 0x610#64) + 104#64) + 0x4e8#64) (m := 96) (n := 0x2e0) (by decide),
            ptsToUninit_add (addr := (((spF + 0x610#64) + 104#64) + 0x4e8#64) + 96#64) (m := 0x100) (n := 0x1e0) (by decide),
            ptsToUninit_add (addr := ((((spF + 0x610#64) + 104#64) + 0x4e8#64) + 96#64) + 0x100#64) (m := 344) (n := 0x88) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [h058_sp, h060_sp, h080_sp, h0a8_sp, h610_sp]
      refine Reaches.mono_pre (by dsimp only [msgVer32]; sep_perm)
        (dec_inline_session_clone m hpool hpl hctx hs.runtimeCtx rb0 rOut spF msgVer32 rem pa sa sd
          (ptsToUninit sretPtr 48 ∗
            ptsToUninit spF 8 ∗ ptsToU64 (spF + 0x58#64) .full sretPtr ∗
            ptsToUninit (spF + 0x68#64) 0x10 ∗ ptsToU64 (spF + 0x78#64) .full localPtr ∗
            ptsToUninit (spF + 0x88#64) 0x10 ∗ ptsToU64 (spF + 0x98#64) .full smPtr ∗
            ptsToUninit (spF + 0xa0#64) 4 ∗ ptsToUninit (spF + 0xb8#64) 8 ∗
            DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
            RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
            ptsToUninit (spF + 0x2b0#64) 0x50 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
            ptsToUninit (spF + 0x320#64) 0x2b0 ∗ DecClosureEnv spF smPtr remotePtr ∗
            DecSpeVecOwn m.Block spF false ∗
            ptsToUninit (spF + 0x678#64) 0x4e8 ∗ ptsToUninit (spF + 0xbc0#64) 0x100 ∗
            ptsToUninit (spF + 0xe18#64) 0x88 ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CliAddressOwn m.Block remotePtr dqR rName rDev ∗
            CliAddressOwn m.Block localPtr dqL lName lDev ∗
            DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
            DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
            DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
            CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗
            fsEntries dqFs entries ∗ (if loadedRes.isPanic then abortEnv else emp))
          (DecExitPost rb0 rem (DecSignalPost m sretPtr smPtr remotePtr localPtr sessPtr idPtr
            dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev paOrig saOrig loadedRes))
          hspF_al hf_bnd (by omega) hcl_bnd (by omega) (by omega)
          q_sp q_23 hsO
          fun rbCl hcl_sp _ hcl_simd => ?_)
      intro sessVer
      refine reaches_merge_uninit spF 8 0x50 (by decide) (by sep_frame; exact Entails.rfl)
        (reaches_merge_uninit (spF + 0x60#64) 8 0x10 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit (spF + 0x80#64) 8 0x10 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
            (reaches_merge_uninit (spF + 0xa8#64) 16 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)))
      refine reaches_merge_uninit (spF + 0x610#64) 104 0x4e8 (by decide)
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit (spF + 0x610#64) 0x550 96 (by decide)
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit (spF + 0x610#64) 0x5b0 0x100 (by decide)
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_))
      rw [← hsd_eq]
      let paCl := pa - SMALL_POOL_ENTRY_PHYS - amortizedSessionClonePhysCost sd
      let saCl := sa - SMALL_POOL_ENTRY_SLOTS - amortizedSessionCloneSlotsCost sd
      cases hver : (sessVer == msgVer32) with
      | false =>
        have hld_err : loadedRes = .err := by
          dsimp only [loadedRes, ratchetDecLoadedEval]
          have hne : ((if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) !=
              sm.messageVersion.zeroExtend 32) = true := by
            dsimp only [sessVer, msgVer32] at hver; rw [bne, hver]; rfl
          rw [hne]; rfl
        rw [hld_err]; simp only [show HrmEval.err.isPanic = false from rfl, Bool.false_eq_true, ↓reduceIte, sepConj_emp]
        exact Reaches.mono_pre
          (by dsimp only [DecSpillSlots, paCl, saCl, spF]; simp only [Nat.reduceAdd]; sep_perm)
          (dec_ver_mismatch_at_07e0 m hproto (rb := rbCl) (pa := paCl) (sa := saCl)
            (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
            (msgVer32 := msgVer32) (curr := some sd) (sd' := sd)
            (Frame := SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
              CliAddressOwn m.Block remotePtr dqR rName rDev ∗
              CliAddressOwn m.Block localPtr dqL lName lDev ∗
              DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
              DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
              DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
              CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries dqFs entries)
            hpl hctx hs.runtimeCtx hm hsp0 hf_le (by omega) hsret_al hsret_48
            (have := mallocPhysCost_le_linear 17; by dsimp only [paCl]; omega)
            (have := mallocSlotsCost_le_const 17; by dsimp only [saCl]; omega)
            hcl_sp hcl_simd
            fun pa' sa' hpa' hsa' =>
              Entails.trans (by sep_perm)
                (decSignalPost_err (c1 := chIdOwn) (c2 := chIdPeers) (c3 := chSess)
                  (np' := nextPtr) (tp' := tape) (pa := pa') (sa := sa') rfl
                  (have := mallocPhysCost_le_linear 17; by dsimp only [paCl] at hpa'; omega)
                  (have := mallocSlotsCost_le_const 17; by dsimp only [saCl] at hsa'; omega)))
      | true =>
        have hld_eq : loadedRes = ratchetDecAfterTryEval sops entries rName rDev chIdOwn chIdPeers chSess
            (evalTryDecryptWithState F K pops sd sm rName rDev lName lDev tape) := by
          dsimp only [loadedRes, ratchetDecLoadedEval]
          have hne : ((if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) !=
              sm.messageVersion.zeroExtend 32) = false := by
            dsimp only [sessVer, msgVer32] at hver; rw [bne, hver]; rfl
          rw [hne]; rfl
        rw [hld_eq, ratchetDecAfterTryEval_isPanic]
        exact Reaches.mono_pre
          (by dsimp only [DecSpillSlots, paCl, saCl, spF]; simp only [Nat.reduceAdd]; sep_perm)
          (dec_try_and_tail_from_0690 m hproto hs habort htry (rb := rbCl) (pa := paCl) (sa := saCl)
            (paOrig := paOrig) (saOrig := saOrig)
            (sretPtr := sretPtr) (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr)
            (sessPtr := sessPtr) (idPtr := idPtr) (nextPtr := nextPtr) (msgVer32 := msgVer32)
            (dqSm := dqSm) (dqR := dqR) (dqL := dqL) (dqFs := dqFs) (dqTape := dqTape)
            (entries := entries) (sm := sm) (smAddrs := smAddrs)
            (rName := rName) (rDev := rDev) (lName := lName) (lDev := lDev)
            (chIdOwn := chIdOwn) (chIdPeers := chIdPeers) (chSess := chSess) (tape := tape) (sd := sd)
            hpl hctx hm hsp0 hf_le (by omega) hsret_al hsret_48 hsm_ne hsm_al hsm_addrs hrem_ne hrem_al
            hloc_ne hloc_al hid_80 hrName_le hdvr_id hch_peers hch_sess hser_all htry_bnd hrik_all
            (fun hp => hpanic_fs (by change loadedRes.isPanic = true; rw [hld_eq, ratchetDecAfterTryEval_isPanic]; exact hp))
            (by dsimp only [paCl]; omega) (by dsimp only [saCl]; omega)
            (by dsimp only [paCl]; omega) (by dsimp only [saCl]; omega)
            hcl_sp hcl_simd)

end

end LibsignalBinary.Proofs.Cli.RatchetDecrypt4c
