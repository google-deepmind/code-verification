/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
public import LibsignalBinary.Proofs.Cli.StoresDefs
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Cli.StoresSpecs
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey2
import LibsignalBinary.Proofs.Cli.StoresIdentity1
import LibsignalBinary.Proofs.Cli.StoresIdentity3
import GeneratedLean.CliAtoms
import GeneratedLean.VDec.CliV5StoresGetRegIdPollDecomp
import GeneratedLean.VDec.CliV5StoresGetIdPollDecomp

/-!
# `IdentityFiles` `{closure#0}` Polls: `get_local_registration_id` & `get_identity` (`Cli.StoresIdentity2`)

Proves the `0-sorry` `{closure#0}` poll contracts `poll_get_local_registration_id_ok` (`77i`) and
`poll_get_identity_ok` (`79i`) via ProofLib V5 in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresIdentity2

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails
  emp emp_sepConj fsTreeOwn ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_add ptsToUninit_zero sepExists_intro sepExists_elim pure_sepConj_elim_left
  pure_sepConj_intro_left sepConj_assoc sepConj_mono_left sepConj_mono_right)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.Pure (readSlice readSlice_length)
open CryptoGames.LibsignalSession (IdentityKey)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustAllocSym rustNoAllocShimSpec rdlAllocSpec)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word speTagBaseWord SignalProtocolErrorValOwn
  SignalProtocolErrorAnyOwn ResultNeg2Own ResultNeg2AnyErrOwn RustVecU8Own PublicKeyAt IdentityKeyAt ProtoSessionData)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressRef)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (DirOwn CliStoresDropPlacement
  dealloc_no_refund_in_runtime_ctx ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (getIdentityPollAtom getLocalRegistrationIdPollAtom
  evalPeerIdentity evalGetLocalRegId OptIdentityKeyAt PollReadyU32ResultOwn PollReadyOptIkResultOwn
  BoxedFuture16SelfOwn BoxedFuture24AddrOwn)
open LibsignalBinary.Proofs.Cli.StoresDefs (DIR_GET_PHYS DIR_GET_SLOTS regIdFileBytes identitiesDirBytes
  decodeIdentityKey DirValidRead dirGetOpt)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresPlacement CliStoresCodeCtxPart3 CliStoresLoadedCtx
  CliStoresExtDeps CliStoresIntraDeps)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (dirGetOpt_length_le_file_cap
  leBytes64_word64_exact leBytes128_word128_exact ptsToU64_pair_eq headRelocatable_speAnyOwn)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey2 (speOwn_to_any cmn_neg2_ne)
open LibsignalBinary.Proofs.Cli.StoresIdentity1 (regIdFileAtom identitiesDirAtom malformedMsgAtom
  rodata_reg_id_file_ptsTo rodata_identities_dir_ptsTo rodata_malformed_msg_ptsTo dirGetOpt_eq dirValidRead_iff)
open LibsignalBinary.Proofs.Cli.StoresIdentity3 (ptsToU64_pair_dq cliAddressRef_open dirOwn_eq
  evalPeerIdentity_eq truncate32_zeroExtend64 leBytes32_word32_exact take_drop_step
  unpack_x26_bits)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open GeneratedLean.VDec.CliV5StoresGetRegIdPollDecomp (cliStoresGetRegIdPoll_cc cliStoresGetRegIdPoll_ccTable cliStoresGetRegIdPoll_hints cliStoresGetRegIdPoll_l2 cliStoresGetRegIdPoll_lowerSoundWith)
open GeneratedLean.VDec.CliV5StoresGetIdPollDecomp (cliStoresGetIdPoll_cc cliStoresGetIdPoll_ccTable cliStoresGetIdPoll_hints cliStoresGetIdPoll_l2 cliStoresGetIdPoll_lowerSoundWith)

/-! ## 1. Pure Bitfield, Byte-Packing, and Separation Helpers -/

private theorem evalGetLocalRegId_eq (entries : FsPath → Option FsEntry) (chOwn : List (List (BitVec 8) × List (BitVec 8))) :
    evalGetLocalRegId entries chOwn = match dirGetOpt entries [] chOwn regIdFileBytes with | some [b0, b1, b2, b3] => some (b3 ++ b2 ++ b1 ++ b0) | _ => none := by
  unfold evalGetLocalRegId; rw [dirGetOpt_eq]; rfl

private theorem entails_pure_2 {A B Q : SepProp} {φ : Prop} (h : φ → A ∗ B ⊢ Q) :
    A ∗ ⌜φ⌝ ∗ B ⊢ Q :=
  Entails.trans (by sep_perm : (A ∗ ⌜φ⌝ ∗ B) ⊢ ⌜φ⌝ ∗ (A ∗ B)) (pure_sepConj_elim_left h)

private theorem sepConj_bupd_pair {A B C D : SepProp}
    (h1 : A ⊢ |==> C) (h2 : B ⊢ |==> D) : (A ∗ B) ⊢ |==> (C ∗ D) :=
  Entails.trans (sepConj_mono_left _ h1)
    (Entails.trans (sepConj_mono_right _ h2) (AtomSep.bupd_sepConj _ _))

private theorem orr_u32_pair_u64 (w : BitVec 64) :
    BitVec.zeroExtend 64 (word32OfBytesLE (leBytes64 w) 0) ||| (BitVec.zeroExtend 64 (word32OfBytesLE (leBytes64 w) 4) <<< 32) = w := by
  set u0 := word32OfBytesLE (leBytes64 w) 0; set u1 := word32OfBytesLE (leBytes64 w) 4
  suffices BitVec.zeroExtend 64 u0 ||| (BitVec.zeroExtend 64 u1 <<< 32) = u1 ++ u0 from this.trans (AtomSep.Pure.word64OfBytesLE_leBytes64 w)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  by_cases h32 : i < 32
  · simp [h32, hi]
  · rw [BitVec.getLsbD_of_ge u0 _ (by omega)]; simp [h32, hi, show i - 32 < 64 by omega]

private theorem word32_four_bytes (b0 b1 b2 b3 : BitVec 8) : word32OfBytesLE [b0, b1, b2, b3] 0 = b3 ++ b2 ++ b1 ++ b0 := rfl

private theorem leBytes64_insertBits32 (a b : BitVec 32) :
    leBytes64 ((BitVec.zeroExtend 64 a &&& ~~~((BitVec.ofNat 64 (2 ^ 32 - 1)) <<< 32)) |||
      ((BitVec.zeroExtend 64 b &&& BitVec.ofNat 64 (2 ^ 32 - 1)) <<< 32)) =
    leBytes32 a ++ leBytes32 b := by
  have heq : ((BitVec.zeroExtend 64 a &&& ~~~((BitVec.ofNat 64 (2 ^ 32 - 1)) <<< 32)) |||
      ((BitVec.zeroExtend 64 b &&& BitVec.ofNat 64 (2 ^ 32 - 1)) <<< 32)) = b ++ a := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
        BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    by_cases h32 : i < 32
    · simp [h32, hi]
    · rw [BitVec.getLsbD_of_ge a _ (by omega)]
      have hmask : (BitVec.ofNat 64 (2 ^ 32 - 1)).getLsbD (i - 32) = true := by
        rw [show (BitVec.ofNat 64 (2 ^ 32 - 1)) = (BitVec.allOnes 32).setWidth 64 by decide,
            BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
        simp [show i - 32 < 32 by omega, show i - 32 < 64 by omega]
      rw [hmask]; simp [h32, hi, show i - 32 < 64 by omega]
  rw [heq]
  unfold leBytes64 leBytes32
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append]
    have hi8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)

private theorem insertBits_8_56_eq_bfm (dst src : BitVec 64) :
    ((dst &&& ~~~((BitVec.ofNat 64 (2 ^ 56 - 1)) <<< 8)) |||
      ((src &&& BitVec.ofNat 64 (2 ^ 56 - 1)) <<< 8)) =
    evalBitfield .W64 .BFM dst src 56 55 := by
  have h1 : ~~~((BitVec.ofNat 64 (2 ^ 56 - 1)) <<< 8) = (BitVec.allOnes 8).setWidth 64 := by decide
  have h2 : BitVec.ofNat 64 (2 ^ 56 - 1) = (BitVec.allOnes 56).setWidth 64 := by decide
  rw [h1, h2]; rfl

private theorem bfi64_low8_high56 (dst src : BitVec 64) :
    evalBitfield .W64 .BFM dst src 56 55 = (dst &&& (BitVec.allOnes 8).setWidth 64) ||| ((src &&& (BitVec.allOnes 56).setWidth 64) <<< 8) := rfl

private theorem bfi64_preserve_word (w : BitVec 64) : evalBitfield .W64 .BFM (BitVec.zeroExtend 64 (BitVec.truncate 32 w)) (w >>> 8) 56 55 = w := by
  rw [bfi64_low8_high56]; dsimp only [BitVec.zeroExtend, BitVec.truncate]; ext i hi; rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  by_cases hi8 : i < 8
  · simp only [hi8, show i < 32 by omega, decide_true, Bool.and_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
  · simp only [hi8, decide_false, Bool.and_false, Bool.not_false, Bool.true_and, Bool.false_or, show i - 8 < 64 by omega, show i - 8 < 56 by omega, decide_true, Bool.and_true]; congr 1; omega

private theorem bfi64_preserve_word_full (w : BitVec 64) : evalBitfield .W64 .BFM w (w >>> 8) 56 55 = w := by
  rw [bfi64_low8_high56]; ext i hi; rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  by_cases hi8 : i < 8
  · simp only [hi8, decide_true, Bool.and_true, Bool.not_true, Bool.false_and, Bool.or_false]
  · simp only [hi8, decide_false, Bool.and_false, Bool.not_false, Bool.true_and, Bool.false_or, show i - 8 < 64 by omega, show i - 8 < 56 by omega, decide_true, Bool.and_true]; congr 1; omega

private theorem bfi64_zero_head (src : BitVec 64) :
    ∃ t7 : List (BitVec 8), t7.length = 7 ∧ leBytes64 (evalBitfield .W64 .BFM 0#64 src 56 55) = 0#8 :: t7 := by
  let w := evalBitfield .W64 .BFM 0#64 src 56 55; refine ⟨(leBytes64 w).drop 1, rfl, ?_⟩
  have h0 : BitVec.extractLsb' 0 8 w = 0#8 := by
    dsimp only [w]; rw [bfi64_low8_high56]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  dsimp only [w] at h0 ⊢; unfold leBytes64; simp only [List.drop_succ_cons, List.drop_zero, h0]

private theorem bfi64_one_head (x26 : BitVec 64) :
    leBytes64 (evalBitfield .W64 .BFM 1#64 x26 56 55) =
      [1#8] ++ leBytes32 (BitVec.truncate 32 x26) ++ leBytes16 (BitVec.truncate 16 (x26 >>> 32)) ++ [BitVec.truncate 8 (x26 >>> 48)] := by
  rw [bfi64_low8_high56, show (1#64 : BitVec 64) &&& (BitVec.allOnes 8).setWidth 64 = (1#8).setWidth 64 from rfl]
  unfold leBytes64 leBytes32 leBytes16; dsimp only [BitVec.truncate, List.cons_append, List.nil_append]; simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)

private theorem ptsToU64_split_u32_pair (p : BitVec 64) (w : BitVec 64) :
    ptsToU64 p .full w =
      (ptsToU32 p .full (word32OfBytesLE (leBytes64 w) 0) ∗
       ptsToU32 (p + 4#64) .full (word32OfBytesLE (leBytes64 w) 4)) := by
  unfold ptsToU64 ptsToU32
  have h0 : leBytes32 (word32OfBytesLE (leBytes64 w) 0) = (leBytes64 w).take 4 := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp), List.drop_zero]
  have h4 : leBytes32 (word32OfBytesLE (leBytes64 w) 4) = (leBytes64 w).drop 4 := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp), List.take_of_length_le (by simp)]
  rw [h0, h4]
  conv_lhs => rw [← List.take_append_drop 4 (leBytes64 w)]
  rw [ptsTo_append (by simp), show ((leBytes64 w).take 4).length = 4 from rfl]

private theorem ptsTo_split8_u32_pair (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 8) :
    ptsTo p .full bs =
      (ptsToU32 p .full (word32OfBytesLE bs 0) ∗ ptsToU32 (p + 4#64) .full (word32OfBytesLE bs 4)) := by
  have hw := ptsToU64_split_u32_pair p (word64OfBytesLE bs 0)
  unfold ptsToU64 at hw
  rw [leBytes64_word64_exact h] at hw
  exact hw

private theorem uninit_split48_6x8 (p : BitVec 64) :
    ptsToUninit p 48 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 8) := by
  have e1 := ptsToUninit_add (addr := p) (m := 8) (n := 40) (by decide)
  have e2 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 32) (by decide)
  have e3 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 24) (by decide)
  have e4 := ptsToUninit_add (addr := p + 24#64) (m := 8) (n := 16) (by decide)
  have e5 := ptsToUninit_add (addr := p + 32#64) (m := 8) (n := 8) (by decide)
  rw [show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 from BitVec.add_assoc p 8#64 8#64] at e2
  rw [show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 from BitVec.add_assoc p 16#64 8#64] at e3
  rw [show (p + 24#64) + BitVec.ofNat 64 8 = p + 32#64 from BitVec.add_assoc p 24#64 8#64] at e4
  rw [show (p + 32#64) + BitVec.ofNat 64 8 = p + 40#64 from BitVec.add_assoc p 32#64 8#64] at e5
  change ptsToUninit p (8 + 40) = _
  rw [e1]; change _ ∗ ptsToUninit (p + 8#64) (8 + 32) = _
  rw [e2]; change _ ∗ _ ∗ ptsToUninit (p + 16#64) (8 + 24) = _
  rw [e3]; change _ ∗ _ ∗ _ ∗ ptsToUninit (p + 24#64) (8 + 16) = _
  rw [e4]; change _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (p + 32#64) (8 + 8) = _
  rw [e5]

private theorem uninit_split48_4x8_16 (p : BitVec 64) :
    ptsToUninit p 48 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 16) := by
  have e1 := ptsToUninit_add (addr := p) (m := 8) (n := 40) (by decide)
  have e2 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 32) (by decide)
  have e3 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 24) (by decide)
  have e4 := ptsToUninit_add (addr := p + 24#64) (m := 8) (n := 16) (by decide)
  rw [show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 from BitVec.add_assoc p 8#64 8#64] at e2
  rw [show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 from BitVec.add_assoc p 16#64 8#64] at e3
  rw [show (p + 24#64) + BitVec.ofNat 64 8 = p + 32#64 from BitVec.add_assoc p 24#64 8#64] at e4
  change ptsToUninit p (8 + 40) = _
  rw [e1]; change _ ∗ ptsToUninit (p + 8#64) (8 + 32) = _
  rw [e2]; change _ ∗ _ ∗ ptsToUninit (p + 16#64) (8 + 24) = _
  rw [e3]; change _ ∗ _ ∗ _ ∗ ptsToUninit (p + 24#64) (8 + 16) = _
  rw [e4]

private theorem bupd_reclaim_vec_buf (buf : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hle : bs.length ≤ cap) (h63 : cap < 2 ^ 63) :
    (ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
    |==> ptsToUninit buf cap := by
  have hbu : ptsTo buf .full bs ⊢ |==> ptsToUninit buf bs.length := @AtomSep.IPM.ptsTo_to_uninit SepProp _ buf bs
  refine Entails.trans (sepConj_mono_left _ hbu) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  rw [← ptsToUninit_add (addr := buf) (m := bs.length) (n := cap - bs.length) (by omega),
      Nat.add_sub_of_le hle]
  exact Entails.rfl

private theorem bupd_reclaim_u64_u32x2_u64x2_pad16 (p : BitVec 64) (w0 w16 w24 : BitVec 64)
    (w8lo w8hi : BitVec 32) (pad16 : List (BitVec 8)) (hpad : pad16.length = 16) :
    (ptsToU64 p .full w0 ∗ ptsToU32 (p + 8#64) .full w8lo ∗ ptsToU32 (p + 12#64) .full w8hi ∗
      ptsToU64 (p + 16#64) .full w16 ∗ ptsToU64 (p + 24#64) .full w24 ∗ ptsTo (p + 32#64) .full pad16) ⊢
    |==> ptsToUninit p 48 := by
  have h0 : ptsToU64 p .full w0 ⊢ |==> ptsToUninit p 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ p w0
  have h8 : ptsToU32 (p + 8#64) .full w8lo ⊢ |==> ptsToUninit (p + 8#64) 4 := @AtomSep.IPM.ptsToU32_to_uninit SepProp _ (p + 8#64) w8lo
  have h12 : ptsToU32 (p + 12#64) .full w8hi ⊢ |==> ptsToUninit (p + 12#64) 4 := @AtomSep.IPM.ptsToU32_to_uninit SepProp _ (p + 12#64) w8hi
  have h16 : ptsToU64 (p + 16#64) .full w16 ⊢ |==> ptsToUninit (p + 16#64) 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (p + 16#64) w16
  have h24 : ptsToU64 (p + 24#64) .full w24 ⊢ |==> ptsToUninit (p + 24#64) 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (p + 24#64) w24
  have h32 : ptsTo (p + 32#64) .full pad16 ⊢ |==> ptsToUninit (p + 32#64) 16 := by
    simpa [hpad] using (@AtomSep.IPM.ptsTo_to_uninit SepProp _ (p + 32#64) pad16)
  refine Entails.trans (sepConj_bupd_pair h0 (sepConj_bupd_pair h8 (sepConj_bupd_pair h12 (sepConj_bupd_pair h16 (sepConj_bupd_pair h24 h32))))) (AtomSep.bupd_mono ?_)
  have e1 := ptsToUninit_add (addr := p + 24#64) (m := 8) (n := 16) (by decide)
  rw [show (p + 24#64) + BitVec.ofNat 64 8 = p + 32#64 from BitVec.add_assoc p 24#64 8#64] at e1
  have e2 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 24) (by decide)
  rw [show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 from BitVec.add_assoc p 16#64 8#64] at e2
  have e3 := ptsToUninit_add (addr := p + 12#64) (m := 4) (n := 32) (by decide)
  rw [show (p + 12#64) + BitVec.ofNat 64 4 = p + 16#64 from BitVec.add_assoc p 12#64 4#64] at e3
  have e4 := ptsToUninit_add (addr := p + 8#64) (m := 4) (n := 36) (by decide)
  rw [show (p + 8#64) + BitVec.ofNat 64 4 = p + 12#64 from BitVec.add_assoc p 8#64 4#64] at e4
  have e5 := ptsToUninit_add (addr := p) (m := 8) (n := 40) (by decide)
  rw [← e1, ← e2, ← e3, ← e4, ← e5]; exact Entails.rfl

private theorem bupd_reclaim_u64x4_pad16 (p : BitVec 64) (w0 w1 w2 w3 : BitVec 64)
    (pad16 : List (BitVec 8)) (hpad : pad16.length = 16) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      ptsToU64 (p + 24#64) .full w3 ∗ ptsTo (p + 32#64) .full pad16) ⊢
    |==> ptsToUninit p 48 := by
  have h0 : ptsToU64 p .full w0 ⊢ |==> ptsToUninit p 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ p w0
  have h1 : ptsToU64 (p + 8#64) .full w1 ⊢ |==> ptsToUninit (p + 8#64) 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (p + 8#64) w1
  have h2 : ptsToU64 (p + 16#64) .full w2 ⊢ |==> ptsToUninit (p + 16#64) 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (p + 16#64) w2
  have h3 : ptsToU64 (p + 24#64) .full w3 ⊢ |==> ptsToUninit (p + 24#64) 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (p + 24#64) w3
  have h4 : ptsTo (p + 32#64) .full pad16 ⊢ |==> ptsToUninit (p + 32#64) 16 := by
    simpa [hpad] using (@AtomSep.IPM.ptsTo_to_uninit SepProp _ (p + 32#64) pad16)
  refine Entails.trans (sepConj_bupd_pair h0 (sepConj_bupd_pair h1 (sepConj_bupd_pair h2 (sepConj_bupd_pair h3 h4)))) (AtomSep.bupd_mono ?_)
  have e1 := ptsToUninit_add (addr := p + 24#64) (m := 8) (n := 16) (by decide)
  rw [show (p + 24#64) + BitVec.ofNat 64 8 = p + 32#64 from BitVec.add_assoc p 24#64 8#64] at e1
  have e2 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 24) (by decide)
  rw [show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 from BitVec.add_assoc p 16#64 8#64] at e2
  have e3 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 32) (by decide)
  rw [show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 from BitVec.add_assoc p 8#64 8#64] at e3
  have e4 := ptsToUninit_add (addr := p) (m := 8) (n := 40) (by decide)
  rw [← e1, ← e2, ← e3, ← e4]; exact Entails.rfl

private theorem bupd_reclaim_u64_u32x2_u64x4 (p : BitVec 64) (w0 w16 w24 w32 w40 : BitVec 64)
    (w8lo w8hi : BitVec 32) :
    (ptsToU64 p .full w0 ∗ ptsToU32 (p + 8#64) .full w8lo ∗ ptsToU32 (p + 12#64) .full w8hi ∗
      ptsToU64 (p + 16#64) .full w16 ∗ ptsToU64 (p + 24#64) .full w24 ∗
      ptsToU64 (p + 32#64) .full w32 ∗ ptsToU64 (p + 40#64) .full w40) ⊢
    |==> ptsToUninit p 48 := by
  have h0 : ptsToU64 p .full w0 ⊢ |==> ptsToUninit p 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ p w0
  have h8 : ptsToU32 (p + 8#64) .full w8lo ⊢ |==> ptsToUninit (p + 8#64) 4 := @AtomSep.IPM.ptsToU32_to_uninit SepProp _ (p + 8#64) w8lo
  have h12 : ptsToU32 (p + 12#64) .full w8hi ⊢ |==> ptsToUninit (p + 12#64) 4 := @AtomSep.IPM.ptsToU32_to_uninit SepProp _ (p + 12#64) w8hi
  have h16 : ptsToU64 (p + 16#64) .full w16 ⊢ |==> ptsToUninit (p + 16#64) 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (p + 16#64) w16
  have h24 : ptsToU64 (p + 24#64) .full w24 ⊢ |==> ptsToUninit (p + 24#64) 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (p + 24#64) w24
  have h32 : ptsToU64 (p + 32#64) .full w32 ⊢ |==> ptsToUninit (p + 32#64) 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (p + 32#64) w32
  have h40 : ptsToU64 (p + 40#64) .full w40 ⊢ |==> ptsToUninit (p + 40#64) 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (p + 40#64) w40
  refine Entails.trans (sepConj_bupd_pair h0 (sepConj_bupd_pair h8 (sepConj_bupd_pair h12 (sepConj_bupd_pair h16 (sepConj_bupd_pair h24 (sepConj_bupd_pair h32 h40)))))) (AtomSep.bupd_mono ?_)
  have e0 := ptsToUninit_add (addr := p + 32#64) (m := 8) (n := 8) (by decide)
  rw [show (p + 32#64) + BitVec.ofNat 64 8 = p + 40#64 from BitVec.add_assoc p 32#64 8#64] at e0
  have e1 := ptsToUninit_add (addr := p + 24#64) (m := 8) (n := 16) (by decide)
  rw [show (p + 24#64) + BitVec.ofNat 64 8 = p + 32#64 from BitVec.add_assoc p 24#64 8#64] at e1
  have e2 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 24) (by decide)
  rw [show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 from BitVec.add_assoc p 16#64 8#64] at e2
  have e3 := ptsToUninit_add (addr := p + 12#64) (m := 4) (n := 32) (by decide)
  rw [show (p + 12#64) + BitVec.ofNat 64 4 = p + 16#64 from BitVec.add_assoc p 12#64 4#64] at e3
  have e4 := ptsToUninit_add (addr := p + 8#64) (m := 4) (n := 36) (by decide)
  rw [show (p + 8#64) + BitVec.ofNat 64 4 = p + 12#64 from BitVec.add_assoc p 8#64 4#64] at e4
  have e5 := ptsToUninit_add (addr := p) (m := 8) (n := 40) (by decide)
  rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5]; exact Entails.rfl

private theorem bupd_reclaim_u64_tail40 (p : BitVec 64) (w0 : BitVec 64) (bsTail : List (BitVec 8))
    (ht : bsTail.length = 40) :
    (ptsToU64 p .full w0 ∗
      ptsToU64 (p + 8#64) .full (word64OfBytesLE bsTail 0) ∗
      ptsToU64 (p + 16#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
      ptsToU64 (p + 24#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
      ptsToU128 (p + 32#64) .full (word128OfBytesLE (bsTail.drop 24) 0)) ⊢
    |==> ptsToUninit p 48 := by
  have h40 := (StoresSessionPreKey2.ptsTo_split40 (p + 8#64) ht).symm
  rw [show (p + 8#64) + 8#64 = p + 16#64 from BitVec.add_assoc p 8#64 8#64,
      show (p + 8#64) + 16#64 = p + 24#64 from BitVec.add_assoc p 8#64 16#64,
      show (p + 8#64) + 24#64 = p + 32#64 from BitVec.add_assoc p 8#64 24#64] at h40
  rw [h40]
  have h8u : ptsToU64 p .full w0 ⊢ |==> ptsToUninit p 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ p w0
  have h40u : ptsTo (p + 8#64) .full bsTail ⊢ |==> ptsToUninit (p + 8#64) 40 := by
    simpa [ht] using (@AtomSep.IPM.ptsTo_to_uninit SepProp _ (p + 8#64) bsTail)
  refine Entails.trans (sepConj_bupd_pair h8u h40u) (AtomSep.bupd_mono ?_)
  rw [← ptsToUninit_add (addr := p) (m := 8) (n := 40) (by decide)]; exact Entails.rfl

private theorem ptsTo_split40_getRegId (p : BitVec 64) {bsTail : List (BitVec 8)} (ht : bsTail.length = 40) :
    ptsTo p .full bsTail =
      (ptsToU32 p .full (word32OfBytesLE bsTail 0) ∗
       ptsToU32 (p + 4#64) .full (word32OfBytesLE bsTail 4) ∗
       ptsToU64 (p + 8#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
       ptsToU64 (p + 16#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
       ptsToU64 (p + 24#64) .full (word64OfBytesLE (bsTail.drop 24) 0) ∗
       ptsToU64 (p + 32#64) .full (word64OfBytesLE (bsTail.drop 32) 0)) := by
  have h16 : (bsTail.drop 24).length = 16 := by simp [ht]
  have hsp := StoresSessionPreKey2.ptsTo_split40 p ht
  have h0 : ptsToU64 p .full (word64OfBytesLE bsTail 0) =
      (ptsToU32 p .full (word32OfBytesLE bsTail 0) ∗ ptsToU32 (p + 4#64) .full (word32OfBytesLE bsTail 4)) := by
    have ht8 : (bsTail.take 8).length = 8 := by simp [ht]
    have e0 := ptsTo_split8_u32_pair p ht8
    have e1 : word64OfBytesLE bsTail 0 = word64OfBytesLE (bsTail.take 8) 0 := by
      unfold word64OfBytesLE word32OfBytesLE; simp [List.getD]
    have e2 : word32OfBytesLE bsTail 0 = word32OfBytesLE (bsTail.take 8) 0 := by
      unfold word32OfBytesLE; simp [List.getD]
    have e3 : word32OfBytesLE bsTail 4 = word32OfBytesLE (bsTail.take 8) 4 := by
      unfold word32OfBytesLE; simp [List.getD]
    rw [e1, e2, e3, ← e0]; unfold ptsToU64; rw [leBytes64_word64_exact ht8]
  have h24 : ptsToU128 (p + 24#64) .full (word128OfBytesLE (bsTail.drop 24) 0) =
      (ptsToU64 (p + 24#64) .full (word64OfBytesLE (bsTail.drop 24) 0) ∗
       ptsToU64 (p + 32#64) .full (word64OfBytesLE (bsTail.drop 32) 0)) := by
    unfold ptsToU128 ptsToU64
    rw [leBytes128_word128_exact h16]
    conv_lhs => rw [← List.take_append_drop 8 (bsTail.drop 24)]
    rw [ptsTo_append (by simp [h16, ht]), show ((bsTail.drop 24).take 8).length = 8 by simp [h16],
        show (p + 24#64) + BitVec.ofNat 64 8 = p + 32#64 from BitVec.add_assoc p 24#64 8#64,
        List.drop_drop, show 24 + 8 = 32 from rfl]
    have l8a : ((bsTail.drop 24).take 8).length = 8 := by simp [h16]
    have l8b : (bsTail.drop 32).length = 8 := by simp [ht]
    have ew : word64OfBytesLE (bsTail.drop 24) 0 = word64OfBytesLE ((bsTail.drop 24).take 8) 0 := by
      unfold word64OfBytesLE word32OfBytesLE; simp [List.getD]
    rw [ew, leBytes64_word64_exact l8a, leBytes64_word64_exact l8b]
  rw [hsp, h0, h24, sepConj_assoc]

/-! ## 2. `IdentityFiles::get_local_registration_id::{closure#0}` (`77i`) -/

private theorem pack_u32_ok (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (id : BitVec 32)
    {g9 : BitVec 32} {g16 g24 g32 g40 : BitVec 64} (hp : p.toNat + 48 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 resultOkNeg2Word) ∗
      ptsTo (p + 8#64) .full (leBytes32 id ++ leBytes32 g9) ∗
      ptsTo (p + 16#64) .full (leBytes64 g16) ∗ ptsTo (p + 24#64) .full (leBytes64 g24) ∗
      ptsTo (p + 32#64) .full (leBytes64 g32) ∗ ptsTo (p + 40#64) .full (leBytes64 g40)) ⊢
      PollReadyU32ResultOwn block p (some id) := by
  let t36 := leBytes32 g9 ++ leBytes64 g16 ++ leBytes64 g24 ++ leBytes64 g32 ++ leBytes64 g40
  unfold PollReadyU32ResultOwn ptsToU64 ptsToU32
  refine Entails.trans ?_ (sepExists_intro _ t36); refine pure_sepConj_intro_left ⟨hp, rfl⟩ ?_; dsimp only [t36]
  rw [ptsTo_append (addr := p + 8#64) (by simp), show (leBytes32 id).length = 4 from rfl,
      show (p + 8#64) + BitVec.ofNat 64 4 = p + 12#64 from BitVec.add_assoc p 8#64 4#64]
  simp only [List.append_assoc]
  rw [ptsTo_append (addr := p + 12#64) (bs1 := leBytes32 g9) (by simp), show (leBytes32 g9).length = 4 from rfl,
      show (p + 12#64) + BitVec.ofNat 64 4 = p + 16#64 from BitVec.add_assoc p 12#64 4#64,
      ptsTo_append (addr := p + 16#64) (bs1 := leBytes64 g16) (by simp), show (leBytes64 g16).length = 8 from rfl,
      show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 from BitVec.add_assoc p 16#64 8#64,
      ptsTo_append (addr := p + 24#64) (bs1 := leBytes64 g24) (by simp), show (leBytes64 g24).length = 8 from rfl,
      show (p + 24#64) + BitVec.ofNat 64 8 = p + 32#64 from BitVec.add_assoc p 24#64 8#64,
      ptsTo_append (addr := p + 32#64) (bs1 := leBytes64 g32) (by simp), show (leBytes64 g32).length = 8 from rfl,
      show (p + 32#64) + BitVec.ofNat 64 8 = p + 40#64 from BitVec.add_assoc p 32#64 8#64]
  sep_perm

private theorem pack_malformed_sret (block : BitVec 64 → Nat → SepProp) {sretPtr msgBuf w32 w40 : BitVec 64}
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hmsgNe : msgBuf ≠ 0#64) (hmsgBnd : msgBuf.toNat + 14 ≤ 2 ^ 64) :
    (ptsTo sretPtr .full (leBytes64 (speTagBaseWord + 1#64)) ∗
      ptsTo (sretPtr + 8#64) .full (leBytes32 14#32 ++ leBytes32 0#32) ∗
      ptsTo (sretPtr + 16#64) .full (leBytes64 msgBuf) ∗
      ptsTo (sretPtr + 24#64) .full (leBytes64 14#64) ∗
      ptsTo (sretPtr + 32#64) .full (leBytes64 w32) ∗
      ptsTo (sretPtr + 40#64) .full (leBytes64 w40) ∗
      ptsTo msgBuf .full malformedMsgAtom.bytes ∗ block msgBuf 14) ⊢ PollReadyU32ResultOwn block sretPtr none := by
  have hs8 : (sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have ht16 : (ptsTo (sretPtr + 32#64) .full (leBytes64 w32) ∗ ptsTo (sretPtr + 40#64) .full (leBytes64 w40)) =
      ptsTo (sretPtr + 32#64) .full (leBytes64 w32 ++ leBytes64 w40) := by
    rw [ptsTo_append (by simp), show (leBytes64 w32).length = 8 from rfl,
        show (sretPtr + 32#64) + BitVec.ofNat 64 8 = sretPtr + 40#64 from BitVec.add_assoc sretPtr 32#64 8#64]
  have hvec : (ptsTo (sretPtr + 8#64) .full (leBytes32 14#32 ++ leBytes32 0#32) ∗
      ptsTo (sretPtr + 16#64) .full (leBytes64 msgBuf) ∗
      ptsTo (sretPtr + 24#64) .full (leBytes64 14#64) ∗
      ptsTo msgBuf .full malformedMsgAtom.bytes ∗ block msgBuf 14) ⊢
      RustVecU8Own block (sretPtr + 8#64) .full malformedMsgAtom.bytes := by
    rw [show leBytes32 14#32 ++ leBytes32 0#32 = leBytes64 14#64 from rfl]
    change (ptsToU64 (sretPtr + 8#64) .full 14#64 ∗ ptsToU64 (sretPtr + 16#64) .full msgBuf ∗
      ptsToU64 (sretPtr + 24#64) .full 14#64 ∗ _) ⊢ _
    rw [show sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 from (BitVec.add_assoc sretPtr 8#64 8#64).symm,
        show sretPtr + 24#64 = (sretPtr + 8#64) + 16#64 from (BitVec.add_assoc sretPtr 8#64 16#64).symm,
        show (14#64 : BitVec 64) = BitVec.ofNat 64 14 from rfl]
    unfold RustVecU8Own; refine Entails.trans ?_ (sepExists_intro _ 14); refine Entails.trans ?_ (sepExists_intro _ msgBuf)
    rw [show malformedMsgAtom.bytes.length = 14 by decide]
    refine pure_sepConj_intro_left ⟨hs8, Nat.le_refl 14, by decide, hmsgNe, hmsgBnd⟩ ?_
    simp only [show (14 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj]; sep_cancel
  sep_rw [ht16]; sep_rw [hvec]; unfold PollReadyU32ResultOwn SignalProtocolErrorAnyOwn
  refine Entails.trans ?_ (sepExists_intro _ (.withString 1 malformedMsgAtom.bytes (leBytes64 w32 ++ leBytes64 w40)))
  dsimp only [SignalProtocolErrorValOwn]; unfold ptsToU64; refine pure_sepConj_intro_left ⟨hsret48, by decide, rfl⟩ ?_
  rw [show BitVec.ofNat 64 1 = 1#64 from rfl]; sep_cancel

private theorem malformed_rodata_split1 (p : BitVec 64) (dq : Dfrac) :
    ptsTo p dq malformedMsgAtom.bytes =
      (ptsToU64 p dq (word64OfBytesLE (malformedMsgAtom.bytes.take 8) 0) ∗
       ptsTo (p + 8#64) dq (malformedMsgAtom.bytes.drop 8)) := by
  unfold ptsToU64
  rw [leBytes64_word64_exact (by decide)]
  conv_lhs => rw [← List.take_append_drop 8 malformedMsgAtom.bytes]
  rw [ptsTo_append (by decide), show (malformedMsgAtom.bytes.take 8).length = 8 by decide]

private theorem malformed_rodata_split2 (p : BitVec 64) (dq : Dfrac) :
    (ptsToU64 p dq (word64OfBytesLE (malformedMsgAtom.bytes.take 8) 0) ∗
     ptsTo (p + 8#64) dq (malformedMsgAtom.bytes.drop 8)) =
    (ptsTo p dq (malformedMsgAtom.bytes.take 6) ∗
     ptsToU64 (p + 6#64) dq (word64OfBytesLE (malformedMsgAtom.bytes.drop 6) 0)) := by
  rw [← malformed_rodata_split1 p dq]
  unfold ptsToU64
  rw [leBytes64_word64_exact (by decide)]
  conv_lhs => rw [← List.take_append_drop 6 malformedMsgAtom.bytes]
  rw [ptsTo_append (by decide), show (malformedMsgAtom.bytes.take 6).length = 6 by decide]

private theorem malformed_buf_split1 (p : BitVec 64) :
    ptsToUninit p 14 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 6) :=
  ptsToUninit_add (addr := p) (m := 8) (n := 6) (by decide)

private theorem malformed_buf_split2 (p : BitVec 64) {u6 : List (BitVec 8)} (hu6 : u6.length = 6) :
    (ptsTo p .full (leBytes64 (word64OfBytesLE (malformedMsgAtom.bytes.take 8) 0)) ∗ ptsTo (p + 8#64) .full u6) =
    (ptsTo p .full (malformedMsgAtom.bytes.take 6) ∗
     ptsToU64 (p + 6#64) .full (word64OfBytesLE ((malformedMsgAtom.bytes.take 8).drop 6 ++ u6) 0)) := by
  have hl8 : ((malformedMsgAtom.bytes.take 8).drop 6 ++ u6).length = 8 := by simp [hu6]; decide
  rw [leBytes64_word64_exact (by decide)]
  have h8 : malformedMsgAtom.bytes.take 8 = malformedMsgAtom.bytes.take 6 ++ (malformedMsgAtom.bytes.take 8).drop 6 :=
    (List.take_append_drop 6 (malformedMsgAtom.bytes.take 8)).symm.trans (by simp [List.take_take])
  conv_lhs => rw [h8]
  rw [ptsTo_append (by decide), show (malformedMsgAtom.bytes.take 6).length = 6 by decide, sepConj_assoc]
  unfold ptsToU64
  rw [leBytes64_word64_exact hl8, ptsTo_append (by simp [hu6]),
      show ((malformedMsgAtom.bytes.take 8).drop 6).length = 2 by decide,
      show (p + 6#64) + BitVec.ofNat 64 2 = p + 8#64 from BitVec.add_assoc p 6#64 2#64]

private theorem malformed_buf_join (p : BitVec 64) :
    (ptsTo p .full (malformedMsgAtom.bytes.take 6) ∗
     ptsTo (p + 6#64) .full (leBytes64 (word64OfBytesLE (malformedMsgAtom.bytes.drop 6) 0))) =
    ptsTo p .full malformedMsgAtom.bytes := by
  rw [leBytes64_word64_exact (by decide)]
  conv_rhs => rw [← List.take_append_drop 6 malformedMsgAtom.bytes]
  rw [ptsTo_append (by decide), show (malformedMsgAtom.bytes.take 6).length = 6 by decide]

private def getRegIdPollSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr regIdFileAtom.id
  | 1 => pl.atomAddr Generated.Cli.rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id
  | 2 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
  | 3 => pl.symAddr rustNoAllocShimSym
  | 4 => pl.symAddr rustAllocSym
  | 5 => pl.atomAddr malformedMsgAtom.id
  | 6 => pl.atomAddr { unit := "libsignal_cli", idx := 98 }
  | 7 => pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const28panic_const_async_fn_resumed"
  | 8 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 10 => pl.atomAddr getLocalRegistrationIdPollAtom.id
  | _ => 0#64

private def getRegIdPollStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : SymId → Nat
  | 1 => 8608 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  | 2 => m.freeStackNeed
  | 3 => 0
  | 4 => m.mallocStackNeed
  | 10 => 8720 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  | _ => 0

private theorem getRegId_b11_ret {onExit : ProcessOutcome → Prop}
    (prog : MidProg) (ext : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (x8 x0 w0 w8lo w8hi w16 w24 w32 w40 : BitVec 64)
    (Fab0 Frest post : SepProp)
    (hab0_bnd : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hFab0 : Fab0 ⊢ |==> ptsToUninit (ab 0) 48)
    (hPost : (ptsTo x8 .full (leBytes64 w0) ∗
      ptsTo (x8 + 8#64) .full (leBytes32 (BitVec.truncate 32 w8lo) ++ leBytes32 (BitVec.truncate 32 w8hi)) ∗
      ptsTo (x8 + 16#64) .full (leBytes64 w16) ∗ ptsTo (x8 + 24#64) .full (leBytes64 w24) ∗
      ptsTo (x8 + 32#64) .full (leBytes64 w32) ∗ ptsTo (x8 + 40#64) .full (leBytes64 w40) ∗
      ptsTo (x0 + 8#64) .full [1#8] ∗ Frest) ⊢ post) :
    (ptsToUninit x8 8 ∗ ptsToUninit (x8 + 8#64) 8 ∗ ptsToUninit (x8 + 16#64) 8 ∗
      ptsToUninit (x8 + 24#64) 8 ∗ ptsToUninit (x8 + 32#64) 8 ∗ ptsToUninit (x8 + 40#64) 8 ∗
      ptsToU8 (x0 + 8#64) .full 0#8 ∗ Fab0 ∗ Frest) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o)) .erased ext {}
      cliStoresGetRegIdPoll_l2 ab
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresGetRegIdPoll_l2.allocas ab ∗
        matchGprList 0 rets fun _ => post))
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresGetRegIdPoll_l2.allocas ab ∗
        matchGprList 0 rets fun _ => post))
      (fun o _ => onExit o) 11
      [Val.int .w64 w0, Val.int .w64 w8hi, Val.int .w64 w24, Val.int .w64 x0, Val.int .w64 x8,
       Val.int .w64 w16, Val.int .w64 w8lo, Val.int .w64 w32, Val.int .w64 w40] := by
  prog_steps_block
  dsimp only [Val.encodeLE, Val.asInt, Val.as64, matchGprList, midAllocaRes, bvInsertBits]
  simp only [↓reduceDIte]
  rw [leBytes64_insertBits32]
  refine Entails.trans (by sep_perm : _ ⊢ Fab0 ∗
    (ptsTo x8 .full (leBytes64 w0) ∗
      ptsTo (x8 + 8#64) .full (leBytes32 (BitVec.truncate 32 w8lo) ++ leBytes32 (BitVec.truncate 32 w8hi)) ∗
      ptsTo (x8 + 16#64) .full (leBytes64 w16) ∗ ptsTo (x8 + 24#64) .full (leBytes64 w24) ∗
      ptsTo (x8 + 32#64) .full (leBytes64 w32) ∗ ptsTo (x8 + 40#64) .full (leBytes64 w40) ∗
      ptsTo (x0 + 8#64) .full [1#8] ∗ Frest)) ?_
  refine Entails.trans (sepConj_mono_left _ hFab0) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
  refine Entails.trans (sepConj_mono_right _ hPost) ?_
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hab0_bnd (show ptsToUninit (ab 0) 48 ⊢ ptsToUninit (ab 0) 48 ∗ emp by sep_cancel)))
  sep_cancel

set_option maxHeartbeats 400000 in
theorem poll_get_local_registration_id_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr futPtr selfPtr : BitVec 64) (dqOwn dqFs : Dfrac)
    (tree : FsTree) (chOwn : List (List (BitVec 8) × List (BitVec 8)))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hstack : 8720 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) ≤ stackNeed)
    (hphys : DIR_GET_PHYS + mallocPhysCost 14 ≤ physNeed) (hslots : DIR_GET_SLOTS + mallocSlotsCost 14 ≤ slotsNeed) :
    AbiCallOk onExit (pl.atomAddr getLocalRegistrationIdPollAtom.id) ctx
      (ExtDepsStoresSpecs.getLocalRegistrationIdPollSpec m sretPtr futPtr selfPtr dqOwn dqFs
        tree chOwn physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded getLocalRegistrationIdPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded getLocalRegistrationIdPollAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers getLocalRegistrationIdPollAtom.id))
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  let maxSt := Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  let dirGetPre : BitVec 64 → List (BitVec 64) → SepProp := fun dSret xs =>
    match xs with
    | [x0, x1, x2, x3] =>
        ⌜x0 = dSret ∧ x1 = selfPtr ∧ x2 = pl.atomAddr regIdFileAtom.id ∧ x3 = BitVec.ofNat 64 regIdFileBytes.length ∧
          dSret.toNat + 48 ≤ 2 ^ 64 ∧
          (1#64 : BitVec 64).toNat + ([] : List (BitVec 8)).length ≤ 2 ^ 64 ∧
          (pl.atomAddr regIdFileAtom.id).toNat + regIdFileBytes.length ≤ 2 ^ 64 ∧
          DirValidRead tree [] chOwn regIdFileBytes ∧
          DIR_GET_PHYS ≤ physAvail ∧ DIR_GET_SLOTS ≤ slotsAvail⌝ ∗
        ptsToUninit dSret 48 ∗
        DirOwn m.Block selfPtr 1#64 0 dqOwn chOwn ∗
        ptsTo 1#64 .discarded [] ∗
        ptsTo (pl.atomAddr regIdFileAtom.id) .discarded regIdFileBytes ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let dirGetPost : BitVec 64 → List (BitVec 64) → List (BitVec 64) → SepProp := fun dSret _ _ =>
    ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) dSret .full (dirGetOpt tree.entries [] chOwn regIdFileBytes) ∗
    DirOwn m.Block selfPtr 1#64 0 dqOwn chOwn ∗
    ptsTo 1#64 .discarded [] ∗
    ptsTo (pl.atomAddr regIdFileAtom.id) .discarded regIdFileBytes ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗
    m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS)
  let deallocPre : (BitVec 64 × Nat × Nat × Nat) → List (BitVec 64) → SepProp :=
    fun ⟨ptr, req, pa, sa⟩ xs =>
      match xs with
      | [x0, _, _] => ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa
      | _ => ⌜False⌝
  let deallocPost : (BitVec 64 × Nat × Nat × Nat) → List (BitVec 64) → List (BitVec 64) → SepProp :=
    fun ⟨_, _, pa, sa⟩ _ _ => m.Heap pa sa
  let shimPre : Unit → List (BitVec 64) → SepProp := fun _ _ => emp
  let shimPost : Unit → List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ _ => emp
  let allocPre : (Nat × Nat) → List (BitVec 64) → SepProp := fun ⟨pa, sa⟩ xs =>
    match xs with
    | [x0, x1] =>
        ⌜1 ≤ x0.toNat ∧ x0.toNat ≤ MAX_MALLOC_REQ ∧ x1.toNat ≤ 16 ∧ x1.toNat ≤ x0.toNat ∧
          mallocPhysCost x0.toNat ≤ pa ∧ mallocSlotsCost x0.toNat ≤ sa⌝ ∗ m.Heap pa sa
    | _ => ⌜False⌝
  let allocPost : (Nat × Nat) → List (BitVec 64) → List (BitVec 64) → SepProp := fun ⟨pa, sa⟩ xs rs =>
    match xs, rs with
    | [x0, _], [r0] =>
        ⌜r0 ≠ 0#64 ∧ r0.toNat % 16 = 0 ∧ r0.toNat + x0.toNat ≤ USER_VA_LIMIT ∧ r0.toNat + x0.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit r0 x0.toNat ∗ m.Block r0 x0.toNat ∗ m.Heap (pa - mallocPhysCost x0.toNat) (sa - mallocSlotsCost x0.toNat)
    | _, _ => ⌜False⌝
  let ext0 := Arm64EnvCtx.empty (getRegIdPollSymAddr pl) cliStoresGetRegIdPoll_ccTable
  let ext1 := ext0.withCallFam 1 1 (fun p => mkV4GprSpec 1 4 0 (dirGetPre p) (dirGetPost p))
  let ext2 := ext1.withCallFam 2 2 (fun p => mkV4GprSpec 2 3 0 (deallocPre p) (deallocPost p))
  let ext3 := ext2.withCallFam 3 3 (fun p => mkV4GprSpec 3 0 0 (shimPre p) (shimPost p))
  let ext := ext3.withCallFam 4 4 (fun p => mkV4GprSpec 4 2 1 (allocPre p) (allocPost p))
  have hExt0 : Arm64ExtSound onExit ctx ext0 (getRegIdPollStackOf m) .sysv :=
    arm64ExtSound_empty (getRegIdPollSymAddr pl) cliStoresGetRegIdPoll_ccTable (getRegIdPollStackOf m)
  have hExt1 : Arm64ExtSound onExit ctx ext1 (getRegIdPollStackOf m) .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun dSret => StoresDefs.dirGetSpec m dSret selfPtr 1#64 (pl.atomAddr regIdFileAtom.id)
        dqOwn .discarded .discarded dqFs tree [] chOwn regIdFileBytes physAvail slotsAvail)
      hExt0 (by dsimp [ext0, Arm64EnvCtx.empty]; decide)
      (fun _ => by simp [StoresDefs.dirGetSpec, getRegIdPollStackOf])
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun dSret => by
        simpa [ext0, Arm64EnvCtx.empty, getRegIdPollSymAddr] using
          hintra.dir_get_ok dSret selfPtr 1#64 (pl.atomAddr regIdFileAtom.id)
            dqOwn .discarded .discarded dqFs tree [] chOwn regIdFileBytes physAvail slotsAvail)
  have hExt2 : Arm64ExtSound onExit ctx ext2 (getRegIdPollStackOf m) .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun ⟨ptr, req, pa, sa⟩ => StoresDrop1.freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
      hExt1 (by dsimp [ext1, ext0, Arm64EnvCtx.empty]; decide)
      (fun _ => by simp [StoresDrop1.freeBlockNoRefundSpec, getRegIdPollStackOf])
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun ⟨ptr, req, pa, sa⟩ => by
        simpa [ext1, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, getRegIdPollSymAddr] using
          dealloc_no_refund_in_runtime_ctx m ptr req pa sa hdropPl hext.runtimeCtx hext.mallocCtx)
  have hExt3 : Arm64ExtSound onExit ctx ext3 (getRegIdPollStackOf m) .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun _ => rustNoAllocShimSpec)
      hExt2 (by dsimp [ext2, ext1, ext0, Arm64EnvCtx.empty]; decide)
      (fun _ => by simp [rustNoAllocShimSpec, getRegIdPollStackOf])
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun _ => by
        simpa [ext2, ext1, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, getRegIdPollSymAddr] using
          rust_no_alloc_shim_in_runtime_ctx hpl.runtime hext.runtimeCtx)
  have hExt : Arm64ExtSound onExit ctx ext (getRegIdPollStackOf m) .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun ⟨pa, sa⟩ => rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed)
      hExt3 (by dsimp [ext3, ext2, ext1, ext0, Arm64EnvCtx.empty]; decide)
      (fun _ => by simp [rdlAllocSpec, getRegIdPollStackOf])
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun ⟨pa, sa⟩ => by
        simpa [ext3, ext2, ext1, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, getRegIdPollSymAddr] using
          rust_alloc_in_runtime_ctx m pa sa hpl.runtime hext.runtimeCtx hext.mallocCtx)
  let abPred := FrameChunksAbLayout cliStoresGetRegIdPoll_hints.frameSize cliStoresGetRegIdPoll_hints.chunks
  let prog := MidProg.add MidProg.empty 10 { fn := cliStoresGetRegIdPoll_l2, cc := 0, abPred := abPred }
  have hLinked : Arm64ProgLinked onExit ctx prog ext (getRegIdPollStackOf m) .sysv := by
    refine (arm64ProgLinked_empty hExt).add (cc := cliStoresGetRegIdPoll_cc)
      (by dsimp [ext, ext3, ext2, ext1, ext0, Arm64EnvCtx.empty]; decide)
      fun envCtx hSa _ _ hEnvCalls => ?_
    have hStackEq : cliStoresGetRegIdPoll_hints.frameSize + (8608 + maxSt) = getRegIdPollStackOf m 10 := by
      change 112 + (8608 + maxSt) = 8720 + maxSt; omega
    rw [← hStackEq]
    exact cliStoresGetRegIdPoll_lowerSoundWith onExit pl ctx envCtx (8608 + maxSt)
      (fun d => getRegIdPollStackOf m d.sym) hcode hven
      (by intro d hd; simp [cliStoresGetRegIdPoll_hints] at hd; rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
          · change 8608 + maxSt ≤ 8608 + maxSt; omega
          · change m.freeStackNeed ≤ 8608 + maxSt
            exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right 64 _) (Nat.le_add_left _ 8608)))
          · change 0 ≤ 8608 + maxSt; omega
          · change m.mallocStackNeed ≤ 8608 + maxSt
            exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right 64 _) (Nat.le_add_left _ 8608))
          · change 0 ≤ 8608 + maxSt; omega
          · change 0 ≤ 8608 + maxSt; omega)
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls fun d hd => by
        simp [cliStoresGetRegIdPoll_hints] at hd; rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨rfl, rfl, by
            dsimp only [ext, ext3, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, getRegIdPollSymAddr,
              LinkPlacement.resolveTarget_atom_zero]; rfl⟩
        · exact ⟨rfl, rfl, by
            dsimp only [ext, ext3, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, getRegIdPollSymAddr,
              LinkPlacement.resolveTarget_sym_zero]⟩
        · exact ⟨rfl, rfl, by
            dsimp only [ext, ext3, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, getRegIdPollSymAddr,
              LinkPlacement.resolveTarget_sym_zero]⟩
        · exact ⟨rfl, rfl, by
            dsimp only [ext, ext3, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, getRegIdPollSymAddr,
              LinkPlacement.resolveTarget_sym_zero]⟩
        · exact ⟨rfl, rfl, by
            dsimp only [ext, ext3, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, getRegIdPollSymAddr,
              LinkPlacement.resolveTarget_sym_zero]⟩
        · exact ⟨rfl, rfl, by
            dsimp only [ext, ext3, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, getRegIdPollSymAddr,
              LinkPlacement.resolveTarget_sym_zero]⟩)
      (by intro sd hsd; simp [cliStoresGetRegIdPoll_hints] at hsd; rcases hsd with rfl | rfl | rfl
          · rw [hSa]; dsimp only [ext, ext3, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, getRegIdPollSymAddr,
              LinkPlacement.resolveTarget_atom_zero]; rfl
          · rw [hSa]; dsimp only [ext, ext3, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, getRegIdPollSymAddr,
              LinkPlacement.resolveTarget_atom_zero]; rfl
          · rw [hSa]; dsimp only [ext, ext3, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, getRegIdPollSymAddr,
              LinkPlacement.resolveTarget_atom_zero]; rfl)
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun x8 xs =>
    match xs with
    | [x0] =>
        ⌜x8 = sretPtr ∧ x0 = futPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
          DirValidRead tree [] chOwn regIdFileBytes ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
        ptsToUninit sretPtr 48 ∗
        BoxedFuture16SelfOwn m.Block futPtr selfPtr 0#8 ∗
        DirOwn m.Block selfPtr 1#64 0 dqOwn chOwn ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : BitVec 64 → List (BitVec 64) → SepProp := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PollReadyU32ResultOwn m.Block sretPtr (evalGetLocalRegId tree.entries chOwn) ∗
      BoxedFuture16SelfOwn m.Block futPtr selfPtr 1#8 ∗
      DirOwn m.Block selfPtr 1#64 0 dqOwn chOwn ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa
  have hRes := abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := 10) (ccId := 0) (cc := cliStoresGetRegIdPoll_cc)
    (nArgs := 1)
    (abiSpec := ExtDepsStoresSpecs.getLocalRegistrationIdPollSpec m sretPtr futPtr selfPtr dqOwn dqFs
      tree chOwn physAvail slotsAvail physNeed slotsNeed stackNeed)
    hLinked (by dsimp [ext, ext3, ext2, ext1, ext0, Arm64EnvCtx.empty]; decide)
    (by simp [getRegIdPollStackOf, ExtDepsStoresSpecs.getLocalRegistrationIdPollSpec]; exact hstack)
    preFn postFn
    (fun rb => by dsimp only [ExtDepsStoresSpecs.getLocalRegistrationIdPollSpec, preFn]; rw [dirOwn_eq, dirValidRead_iff]; exact Entails.rfl)
    (fun _ _ => by dsimp only [ExtDepsStoresSpecs.getLocalRegistrationIdPollSpec, postFn]; rw [dirOwn_eq]; exact Entails.rfl)
    fun x8 xs hLen => by
      match xs, hLen with
      | [x0], _ =>
      dsimp only [preFn]
      refine entails_pure_2 fun ⟨h8, h0, _, hsret, hvread, hp_av, hs_av⟩ => ?_
      subst h8 h0
      have hro := StoresSessionPreKey1.pers_pair (hctx.trans (rodata_reg_id_file_ptsTo pl)) (hctx.trans (rodata_malformed_msg_ptsTo pl))
      sep_rw [StoresSessionPreKey1.pers_pair Entails.rfl hro]
      refine entails_pure_2 fun hfn_bnd => ?_
      refine Entails.trans (by sep_cancel : _ ⊢
        ⌜(pl.atomAddr malformedMsgAtom.id).toNat + malformedMsgAtom.bytes.length ≤ 2 ^ 64⌝ ∗
        (ptsTo (pl.atomAddr regIdFileAtom.id) .discarded regIdFileBytes ∗
         ptsTo (pl.atomAddr malformedMsgAtom.id) .discarded malformedMsgAtom.bytes ∗
         ptsToUninit x8 48 ∗ BoxedFuture16SelfOwn m.Block x0 selfPtr 0#8 ∗
         DirOwn m.Block selfPtr 1#64 0 dqOwn chOwn ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail))
        (pure_sepConj_elim_left fun _ => ?_)
      unfold BoxedFuture16SelfOwn
      refine Entails.trans (by sep_cancel : _ ⊢
        ⌜x0 ≠ 0#64 ∧ x0.toNat % 8 = 0 ∧ x0.toNat + 16 ≤ 2 ^ 64⌝ ∗
        (ptsTo (pl.atomAddr regIdFileAtom.id) .discarded regIdFileBytes ∗
         ptsTo (pl.atomAddr malformedMsgAtom.id) .discarded malformedMsgAtom.bytes ∗
         ptsToUninit x8 48 ∗ ptsToU64 x0 .full selfPtr ∗ ptsToU8 (x0 + 8#64) .full 0#8 ∗
         ptsToUninit (x0 + 9#64) 7 ∗ m.Block x0 16 ∗
         DirOwn m.Block selfPtr 1#64 0 dqOwn chOwn ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail))
        (pure_sepConj_elim_left fun ⟨hfut_ne, hfut_al, hfut_bnd⟩ => ?_)
      prog_inline; intro ab _
      have hProg1 : prog.fns 1 = none := rfl
      have hProg2 : prog.fns 2 = none := rfl
      have hProg3 : prog.fns 3 = none := rfl
      have hProg4 : prog.fns 4 = none := rfl
      have hExtDir : ext.calls 1 1 (mkV4GprSpec 1 4 0 (dirGetPre (ab 0)) (dirGetPost (ab 0))) :=
        Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext0 1 1 _ (ab 0))))
      have hExtFree : ∀ bufB capB pa sa, ext.calls 2 2 (mkV4GprSpec 2 3 0 (deallocPre (bufB, capB, pa, sa)) (deallocPost (bufB, capB, pa, sa))) :=
        fun bufB capB pa sa => Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext1 2 2 _ (bufB, capB, pa, sa)))
      have hExtShim : ext.calls 3 3 (mkV4GprSpec 3 0 0 (shimPre ()) (shimPost ())) :=
        Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext2 3 3 _ ())
      have hExtAlloc : ext.calls 4 4 (mkV4GprSpec 4 2 1 (allocPre (physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS)) (allocPost (physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS))) :=
        Arm64EnvCtx.withCallFam_self ext3 4 4 _ (physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS)
      have hSym0 : (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o)).symAddr ext 0 = pl.atomAddr regIdFileAtom.id := rfl
      have hSym5 : (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o)).symAddr ext 5 = pl.atomAddr malformedMsgAtom.id := rfl
      revert hProg1 hProg2 hProg3 hProg4 hExtDir hExtFree hExtShim hExtAlloc hSym0 hSym5
      generalize prog = progOp
      generalize ext = extOp
      intro hProg1 hProg2 hProg3 hProg4 hExtDir hExtFree hExtShim hExtAlloc hSym0 hSym5
      clear hLinked prog ext hExt hExt3 hExt2 hExt1 hExt0 ext3 ext2 ext1 ext0 hcode hven hdropPl hro hctx hpl hext hintra
      dsimp only [midAllocaRes]
      refine entails_pure_2 fun hab0_bnd => ?_
      change (ab 0).toNat + 48 ≤ 2 ^ 64 at hab0_bnd
      rw [uninit_split48_6x8 x8]
      prog_steps_block
      prog_steps_block
      rw [hSym0]
      let Fdir : SepProp :=
        ptsTo (pl.atomAddr malformedMsgAtom.id) .discarded malformedMsgAtom.bytes ∗
        ptsToUninit x8 8 ∗ ptsToUninit (x8 + 8#64) 8 ∗ ptsToUninit (x8 + 16#64) 8 ∗
        ptsToUninit (x8 + 24#64) 8 ∗ ptsToUninit (x8 + 32#64) 8 ∗ ptsToUninit (x8 + 40#64) 8 ∗
        ptsToU64 x0 .full selfPtr ∗ ptsToU8 (x0 + 8#64) .full 0#8 ∗ ptsToUninit (x0 + 9#64) 7 ∗ m.Block x0 16
      refine wpProgOps_call_ext_gpr0 (P := progOp) (ext := extOp) (nArgs := 4)
        (preFn := dirGetPre (ab 0)) (postFn := dirGetPost (ab 0))
        (xs := [ab 0, selfPtr, pl.atomAddr regIdFileAtom.id, 15#64]) (F := Fdir)
        hProg1 hExtDir rfl rfl ?_ ?_
      · dsimp only [dirGetPre, Fdir]
        have hnil : emp ⊢ ptsTo 1#64 .discarded [] := by rw [ptsTo_nil]; exact Entails.rfl
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨rfl, rfl, rfl, by decide, hab0_bnd, by decide, hfn_bnd, hvread, by omega, by omega⟩
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hnil)))))
        sep_cancel
      · dsimp only [dirGetPost, Fdir]
        let Fbase_def : SepProp :=
          ptsToU64 x0 .full selfPtr ∗ ptsToUninit (x0 + 9#64) 7 ∗ m.Block x0 16 ∗
          DirOwn m.Block selfPtr 1#64 0 dqOwn chOwn ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
          ptsTo 1#64 .discarded [] ∗ ptsTo (pl.atomAddr regIdFileAtom.id) .discarded regIdFileBytes
        have hPostClose : ∀ (res : Option (BitVec 32)) (pa sa : Nat),
            res = evalGetLocalRegId tree.entries chOwn →
            physAvail - physNeed ≤ pa → slotsAvail - slotsNeed ≤ sa →
            (PollReadyU32ResultOwn m.Block x8 res ∗ ptsTo (x0 + 8#64) .full [1#8] ∗
              m.Heap pa sa ∗ Fbase_def) ⊢ postFn x8 [x0] := by
          intro res pa sa hres hpa hsa
          dsimp only [postFn, BoxedFuture16SelfOwn, Fbase_def, ptsToU8]
          rw [← hres]
          refine Entails.trans ?_ (sepExists_intro _ pa)
          refine Entails.trans ?_ (sepExists_intro _ sa)
          refine pure_sepConj_intro_left ⟨hpa, hsa⟩ ?_
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl)))
          sep_cancel
        let Fx8_def : SepProp :=
          ptsToUninit x8 8 ∗ ptsToUninit (x8 + 8#64) 8 ∗ ptsToUninit (x8 + 16#64) 8 ∗
          ptsToUninit (x8 + 24#64) 8 ∗ ptsToUninit (x8 + 32#64) 8 ∗ ptsToUninit (x8 + 40#64) 8 ∗
          ptsToU8 (x0 + 8#64) .full 0#8
        refine Entails.trans (by dsimp only [Fx8_def, Fbase_def]; sep_perm :
          _ ⊢ ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) (ab 0) .full
                (dirGetOpt tree.entries [] chOwn regIdFileBytes) ∗
              ptsTo (pl.atomAddr malformedMsgAtom.id) .discarded malformedMsgAtom.bytes ∗
              m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) ∗
              Fx8_def ∗ Fbase_def) ?_
        generalize hFx8_eq : Fx8_def = Fx8
        generalize hFbase_eq : Fbase_def = Fbase
        have hPostClose' : ∀ (res : Option (BitVec 32)) (pa sa : Nat),
            res = evalGetLocalRegId tree.entries chOwn →
            physAvail - physNeed ≤ pa → slotsAvail - slotsNeed ≤ sa →
            (PollReadyU32ResultOwn m.Block x8 res ∗ ptsTo (x0 + 8#64) .full [1#8] ∗
              m.Heap pa sa ∗ Fbase) ⊢ postFn x8 [x0] := hFbase_eq ▸ hPostClose
        cases hget : dirGetOpt tree.entries [] chOwn regIdFileBytes with
        | none =>
          have heval : evalGetLocalRegId tree.entries chOwn = none := by rw [evalGetLocalRegId_eq, hget]
          dsimp only [ResultNeg2AnyErrOwn]
          sep_rw [headRelocatable_speAnyOwn m.Block (ab 0) hab0_bnd]
          simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
          refine sepExists_elim fun w0 => sepExists_elim fun bsTail => sepExists_elim fun Hspe => ?_
          refine pure_sepConj_elim_left fun ⟨hw0_ne, htail_len, hrec_spe⟩ => ?_
          rw [ptsTo_split40_getRegId (ab 0 + 8#64) htail_len,
              show (ab 0 + 8#64) + 4#64 = ab 0 + 12#64 from BitVec.add_assoc (ab 0) 8#64 4#64,
              show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 from BitVec.add_assoc (ab 0) 8#64 8#64,
              show (ab 0 + 8#64) + 16#64 = ab 0 + 24#64 from BitVec.add_assoc (ab 0) 8#64 16#64,
              show (ab 0 + 8#64) + 24#64 = ab 0 + 32#64 from BitVec.add_assoc (ab 0) 8#64 24#64,
              show (ab 0 + 8#64) + 32#64 = ab 0 + 40#64 from BitVec.add_assoc (ab 0) 8#64 32#64]
          prog_steps_block
          have hw0_br : (w0 + 2#64 != 0#64) = true := by
            by_contra h; exact cmn_neg2_ne hw0_ne (by simpa [bne] using h)
          rw [hw0_br]; simp only [↓reduceIte]
          prog_steps_block
          rw [← hFx8_eq]; dsimp only [Fx8_def]
          have hfab0 := bupd_reclaim_u64_u32x2_u64x4 (ab 0) w0
            (word64OfBytesLE (bsTail.drop 8) 0) (word64OfBytesLE (bsTail.drop 16) 0)
            (word64OfBytesLE (bsTail.drop 24) 0) (word64OfBytesLE (bsTail.drop 32) 0)
            (word32OfBytesLE bsTail 0) (word32OfBytesLE bsTail 4)
          refine Entails.trans ?_ (getRegId_b11_ret progOp extOp ab x8 x0 w0
            (BitVec.zeroExtend 64 (word32OfBytesLE bsTail 0))
            (BitVec.zeroExtend 64 (word32OfBytesLE bsTail 4))
            (word64OfBytesLE (bsTail.drop 8) 0) (word64OfBytesLE (bsTail.drop 16) 0)
            (word64OfBytesLE (bsTail.drop 24) 0) (word64OfBytesLE (bsTail.drop 32) 0)
            _ (Hspe ∗ ptsTo (pl.atomAddr malformedMsgAtom.id) .discarded malformedMsgAtom.bytes ∗
              m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) ∗ Fbase)
            (postFn x8 [x0]) hab0_bnd hfab0 ?_)
          · sep_cancel
          · simp only [truncate32_zeroExtend64]
            have h40_re : (ptsTo (x8 + 8#64) .full (leBytes32 (word32OfBytesLE bsTail 0) ++ leBytes32 (word32OfBytesLE bsTail 4)) ∗
                ptsTo (x8 + 16#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 8) 0)) ∗
                ptsTo (x8 + 24#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 16) 0)) ∗
                ptsTo (x8 + 32#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 24) 0)) ∗
                ptsTo (x8 + 40#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 32) 0))) ⊢
                ptsTo (x8 + 8#64) .full bsTail := by
              rw [ptsTo_split40_getRegId (x8 + 8#64) htail_len,
                  show (x8 + 8#64) + 4#64 = x8 + 12#64 from BitVec.add_assoc x8 8#64 4#64,
                  show (x8 + 8#64) + 8#64 = x8 + 16#64 from BitVec.add_assoc x8 8#64 8#64,
                  show (x8 + 8#64) + 16#64 = x8 + 24#64 from BitVec.add_assoc x8 8#64 16#64,
                  show (x8 + 8#64) + 24#64 = x8 + 32#64 from BitVec.add_assoc x8 8#64 24#64,
                  show (x8 + 8#64) + 32#64 = x8 + 40#64 from BitVec.add_assoc x8 8#64 32#64,
                  ptsTo_append (by simp), show (leBytes32 _).length = 4 from rfl,
                  show (x8 + 8#64) + BitVec.ofNat 64 4 = x8 + 12#64 from BitVec.add_assoc x8 8#64 4#64]
              unfold ptsToU32 ptsToU64; sep_cancel
            sep_rw [h40_re]
            have hspe_x8 : (ptsTo x8 .full (leBytes64 w0) ∗ ptsTo (x8 + 8#64) .full bsTail ∗ Hspe) ⊢
                PollReadyU32ResultOwn m.Block x8 none := by
              unfold PollReadyU32ResultOwn; exact hrec_spe x8 hsret
            sep_rw [hspe_x8]
            refine Entails.trans ?_ (hPostClose' none (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) heval.symm (by omega) (by omega))
            sep_cancel
        | some bs =>
          dsimp only [ResultNeg2AnyErrOwn]
          have hlen_fc : bs.length ≤ FILE_CAP := dirGetOpt_length_le_file_cap hvread hget
          simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
          refine sepExists_elim fun pad16 => pure_sepConj_elim_left fun ⟨_, _, hpad16⟩ => ?_
          rw [show ab 0 + BitVec.ofNat 64 (8 + 24) = ab 0 + 32#64 from rfl]
          unfold RustVecU8Own
          simp only [sepConj_assoc, AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_left]
          refine sepExists_elim fun capB => sepExists_elim fun bufB => ?_
          refine entails_pure_2 fun ⟨_, hleB, h63B, hneB, hbufB⟩ => ?_
          rw [show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 from BitVec.add_assoc (ab 0) 8#64 8#64,
              show (ab 0 + 8#64) + 16#64 = ab 0 + 24#64 from BitVec.add_assoc (ab 0) 8#64 16#64,
              ptsToU64_split_u32_pair (ab 0 + 8#64) (BitVec.ofNat 64 capB),
              show (ab 0 + 8#64) + 4#64 = ab 0 + 12#64 from BitVec.add_assoc (ab 0) 8#64 4#64]
          have hfab0 := bupd_reclaim_u64_u32x2_u64x2_pad16 (ab 0) resultOkNeg2Word bufB (BitVec.ofNat 64 bs.length)
            (word32OfBytesLE (leBytes64 (BitVec.ofNat 64 capB)) 0)
            (word32OfBytesLE (leBytes64 (BitVec.ofNat 64 capB)) 4) pad16 hpad16
          dsimp only [resultOkNeg2Word] at hfab0 ⊢
          prog_steps_block
          simp only [show (18446744073709551614#64 + 2#64 != 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          rw [orr_u32_pair_u64 (BitVec.ofNat 64 capB)]
          by_cases hlen4 : bs.length = 4
          · rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at hlen4
            have heval : evalGetLocalRegId tree.entries chOwn = some (b3 ++ b2 ++ b1 ++ b0) := by
              rw [evalGetLocalRegId_eq, hget]
            have hcap_ne0 : capB ≠ 0 := by dsimp at hleB; omega
            simp only [hcap_ne0, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd] at hleB hbufB hfab0 ⊢
            simp only [show (BitVec.ofNat 64 4 != 4#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
            have h4u32 : ptsTo bufB .full [b0, b1, b2, b3] = ptsToU32 bufB .full (b3 ++ b2 ++ b1 ++ b0) := by
              unfold ptsToU32; rw [← word32_four_bytes b0 b1 b2 b3, leBytes32_word32_exact rfl]
            rw [h4u32]
            prog_steps_block
            have hcap_ne : (BitVec.ofNat 64 capB == 0#64) = false :=
              Bool.eq_false_iff.mpr fun h => hcap_ne0 ((ofNat64_eq_zero_iff (n := capB) (by omega)).mp h)
            rw [hcap_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
            prog_steps_block
            rw [← h4u32]
            have hbuf_uninit := bupd_reclaim_vec_buf bufB [b0, b1, b2, b3] capB hleB h63B
            refine wpProgOps_call_ext_gpr0_bupd (P := progOp) (ext := extOp) (nArgs := 3)
              (preFn := deallocPre (bufB, capB, physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS))
              (postFn := deallocPost (bufB, capB, physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS))
              (xs := [bufB, BitVec.ofNat 64 capB, 1#64])
              (F := ptsToU64 (ab 0) .full 18446744073709551614#64 ∗
                ptsToU32 (ab 0 + 8#64) .full (word32OfBytesLE (leBytes64 (BitVec.ofNat 64 capB)) 0) ∗
                ptsToU32 (ab 0 + 12#64) .full (word32OfBytesLE (leBytes64 (BitVec.ofNat 64 capB)) 4) ∗
                ptsToU64 (ab 0 + 16#64) .full bufB ∗ ptsToU64 (ab 0 + 24#64) .full 4#64 ∗
                ptsTo (ab 0 + 32#64) .full pad16 ∗
                ptsTo (pl.atomAddr malformedMsgAtom.id) .discarded malformedMsgAtom.bytes ∗ Fx8 ∗ Fbase)
              hProg2 (hExtFree bufB capB (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS))
              rfl rfl ?_ ?_
            · dsimp only [deallocPre]
              refine Entails.trans ?_ (AtomSep.bupd_mono (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hneB⟩ Entails.rfl)))
              refine Entails.trans (by sep_perm : _ ⊢ (ptsTo bufB .full [b0, b1, b2, b3] ∗ ptsToUninit (bufB + BitVec.ofNat 64 4) (capB - 4)) ∗ _) ?_
              refine Entails.trans (sepConj_mono_left _ hbuf_uninit) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_cancel)))
            · dsimp only [deallocPost]
              prog_steps_block
              rename_i v1 hv1 v2 hv2
              rcases v1 with ⟨_, g1⟩ | _ | _ <;> cases hv1
              rcases v2 with ⟨_, g2⟩ | _ | _ <;> cases hv2
              prog_steps_block
              rename_i v3 hv3 v4 hv4
              rcases v3 with ⟨_, g3⟩ | _ | _ <;> cases hv3
              rcases v4 with ⟨_, g4⟩ | _ | _ <;> cases hv4
              rw [← hFx8_eq]; dsimp only [Fx8_def]
              refine Entails.trans ?_ (getRegId_b11_ret progOp extOp ab x8 x0 resultOkNeg2Word
                (BitVec.zeroExtend 64 (b3 ++ b2 ++ b1 ++ b0)) g1 bufB g2 g3 g4 _
                (ptsTo (pl.atomAddr malformedMsgAtom.id) .discarded malformedMsgAtom.bytes ∗
                  m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) ∗ Fbase)
                (postFn x8 [x0]) hab0_bnd hfab0 ?_)
              · sep_cancel
              · rw [truncate32_zeroExtend64]
                sep_rw [pack_u32_ok m.Block x8 (b3 ++ b2 ++ b1 ++ b0) hsret]
                refine Entails.trans ?_ (hPostClose' (some (b3 ++ b2 ++ b1 ++ b0)) (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) heval.symm (by omega) (by omega))
                sep_cancel
          · have heval : evalGetLocalRegId tree.entries chOwn = none := by
              rw [evalGetLocalRegId_eq, hget]
              rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> first | rfl | exact False.elim (hlen4 rfl)
            have hne4 : (BitVec.ofNat 64 bs.length != 4#64) = true := by
              simp only [bne, Bool.not_eq_true', beq_eq_false_iff_ne]
              intro h
              have htn := congrArg BitVec.toNat h
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold FILE_CAP at hlen_fc; omega)] at htn
              exact hlen4 htn
            rw [hne4]; simp only [↓reduceIte]
            prog_steps_block
            let Fsh : SepProp :=
              ptsToU64 (ab 0) .full 18446744073709551614#64 ∗
              ptsToU32 (ab 0 + 8#64) .full (word32OfBytesLE (leBytes64 (BitVec.ofNat 64 capB)) 0) ∗
              ptsToU32 (ab 0 + 12#64) .full (word32OfBytesLE (leBytes64 (BitVec.ofNat 64 capB)) 4) ∗
              ptsToU64 (ab 0 + 16#64) .full bufB ∗ ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 bs.length) ∗
              (if capB = 0 then emp else ptsTo bufB .full bs ∗ ptsToUninit (bufB + BitVec.ofNat 64 bs.length) (capB - bs.length) ∗ m.Block bufB capB) ∗
              ptsTo (ab 0 + 32#64) .full pad16 ∗
              ptsTo (pl.atomAddr malformedMsgAtom.id) .discarded malformedMsgAtom.bytes ∗
              m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) ∗ Fx8 ∗ Fbase
            refine wpProgOps_call_ext_gpr0 (P := progOp) (ext := extOp) (nArgs := 0)
              (preFn := shimPre ()) (postFn := shimPost ()) (xs := []) (F := Fsh)
              hProg3 hExtShim rfl rfl (by dsimp only [shimPre, Fsh]; rw [emp_sepConj]; sep_cancel) ?_
            dsimp only [shimPost, Fsh]; rw [emp_sepConj]
            prog_steps_block
            let Fal : SepProp :=
              ptsToU64 (ab 0) .full 18446744073709551614#64 ∗
              ptsToU32 (ab 0 + 8#64) .full (word32OfBytesLE (leBytes64 (BitVec.ofNat 64 capB)) 0) ∗
              ptsToU32 (ab 0 + 12#64) .full (word32OfBytesLE (leBytes64 (BitVec.ofNat 64 capB)) 4) ∗
              ptsToU64 (ab 0 + 16#64) .full bufB ∗ ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 bs.length) ∗
              (if capB = 0 then emp else ptsTo bufB .full bs ∗ ptsToUninit (bufB + BitVec.ofNat 64 bs.length) (capB - bs.length) ∗ m.Block bufB capB) ∗
              ptsTo (ab 0 + 32#64) .full pad16 ∗
              ptsTo (pl.atomAddr malformedMsgAtom.id) .discarded malformedMsgAtom.bytes ∗ Fx8 ∗ Fbase
            refine wpProgOps_call_ext_gpr1 (P := progOp) (ext := extOp) (nArgs := 2)
              (preFn := allocPre (physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS))
              (postFn := allocPost (physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS))
              (xs := [14#64, 1#64]) (F := Fal) hProg4 hExtAlloc rfl rfl ?_ fun msgBuf => ?_
            · dsimp only [allocPre, Fal]
              refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
                ⟨by decide, by decide, by decide, by decide,
                 by change mallocPhysCost 14 ≤ physAvail - DIR_GET_PHYS; omega,
                 by change mallocSlotsCost 14 ≤ slotsAvail - DIR_GET_SLOTS; omega⟩ Entails.rfl))
              sep_cancel
            · dsimp only [allocPost, Fal]
              rw [sepConj_assoc]
              refine pure_sepConj_elim_left fun ⟨hmsgNe, _, _, hmsgBnd⟩ => ?_
              change msgBuf.toNat + 14 ≤ 2 ^ 64 at hmsgBnd
              prog_steps_block
              have hmsg_eq0 : (msgBuf == 0#64) = false := Bool.eq_false_iff.mpr fun h => hmsgNe (by simpa using h)
              rw [hmsg_eq0]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [show (14#64 : BitVec 64).toNat = 14 from rfl,
                  malformed_rodata_split1 (pl.atomAddr malformedMsgAtom.id) .discarded,
                  malformed_buf_split1 msgBuf]
              prog_steps_block
              rw [hSym5]
              prog_materialize (msgBuf + 8#64); intro u6 hu6
              sep_rw [Entails.of_eq (malformed_rodata_split2 (pl.atomAddr malformedMsgAtom.id) .discarded)]
              prog_steps_block
              dsimp only [Val.encodeLE, Val.asInt]
              sep_rw [Entails.of_eq (malformed_buf_split2 msgBuf hu6)]
              prog_steps_block
              dsimp only [Val.encodeLE, Val.asInt]
              sep_rw [Entails.of_eq (malformed_buf_join msgBuf)]
              by_cases hc0 : capB = 0
              · subst hc0
                simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
                prog_steps_block
                rw [hSym0]
                rw [← hFx8_eq]; dsimp only [Fx8_def]
                refine Entails.trans ?_ (getRegId_b11_ret progOp extOp ab x8 x0 (speTagBaseWord + 1#64)
                  14#64 0#64 msgBuf 14#64 (pl.atomAddr regIdFileAtom.id) 15#64 _
                  (ptsTo msgBuf .full malformedMsgAtom.bytes ∗ m.Block msgBuf 14 ∗
                    m.Heap (physAvail - DIR_GET_PHYS - mallocPhysCost 14) (slotsAvail - DIR_GET_SLOTS - mallocSlotsCost 14) ∗
                    ptsTo (pl.atomAddr malformedMsgAtom.id) .discarded (malformedMsgAtom.bytes.take 6) ∗
                    ptsToU64 (pl.atomAddr malformedMsgAtom.id + 6#64) .discarded (word64OfBytesLE (malformedMsgAtom.bytes.drop 6) 0) ∗ Fbase)
                  (postFn x8 [x0]) hab0_bnd hfab0 ?_)
                · sep_cancel
                · sep_rw [pack_malformed_sret m.Block hsret hmsgNe hmsgBnd]
                  refine Entails.trans ?_ (hPostClose' none (physAvail - DIR_GET_PHYS - mallocPhysCost 14) (slotsAvail - DIR_GET_SLOTS - mallocSlotsCost 14) heval.symm (by omega) (by omega))
                  sep_cancel
              · simp only [hc0, ↓reduceIte]
                have hcap_ne : (BitVec.ofNat 64 capB == 0#64) = false :=
                  Bool.eq_false_iff.mpr fun h => hc0 ((ofNat64_eq_zero_iff (n := capB) (by omega)).mp h)
                rw [hcap_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
                prog_steps_block
                have hbuf_uninit := bupd_reclaim_vec_buf bufB bs capB hleB h63B
                refine wpProgOps_call_ext_gpr0_bupd (P := progOp) (ext := extOp) (nArgs := 3)
                  (preFn := deallocPre (bufB, capB, physAvail - DIR_GET_PHYS - mallocPhysCost 14, slotsAvail - DIR_GET_SLOTS - mallocSlotsCost 14))
                  (postFn := deallocPost (bufB, capB, physAvail - DIR_GET_PHYS - mallocPhysCost 14, slotsAvail - DIR_GET_SLOTS - mallocSlotsCost 14))
                  (xs := [bufB, BitVec.ofNat 64 capB, 1#64])
                  (F := ptsToU64 (ab 0) .full 18446744073709551614#64 ∗
                    ptsToU32 (ab 0 + 8#64) .full (word32OfBytesLE (leBytes64 (BitVec.ofNat 64 capB)) 0) ∗
                    ptsToU32 (ab 0 + 12#64) .full (word32OfBytesLE (leBytes64 (BitVec.ofNat 64 capB)) 4) ∗
                    ptsToU64 (ab 0 + 16#64) .full bufB ∗ ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 bs.length) ∗
                    ptsTo (ab 0 + 32#64) .full pad16 ∗
                    ptsTo msgBuf .full malformedMsgAtom.bytes ∗ m.Block msgBuf 14 ∗
                    ptsTo (pl.atomAddr malformedMsgAtom.id) .discarded (malformedMsgAtom.bytes.take 6) ∗
                    ptsToU64 (pl.atomAddr malformedMsgAtom.id + 6#64) .discarded (word64OfBytesLE (malformedMsgAtom.bytes.drop 6) 0) ∗
                    Fx8 ∗ Fbase)
                  hProg2 (hExtFree bufB capB (physAvail - DIR_GET_PHYS - mallocPhysCost 14) (slotsAvail - DIR_GET_SLOTS - mallocSlotsCost 14))
                  rfl rfl ?_ ?_
                · dsimp only [deallocPre]
                  refine Entails.trans ?_ (AtomSep.bupd_mono (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hneB⟩ Entails.rfl)))
                  refine Entails.trans (by sep_perm : _ ⊢ (ptsTo bufB .full bs ∗ ptsToUninit (bufB + BitVec.ofNat 64 bs.length) (capB - bs.length)) ∗ _) ?_
                  refine Entails.trans (sepConj_mono_left _ hbuf_uninit) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_cancel)))
                · dsimp only [deallocPost]
                  prog_steps_block
                  rw [hSym0]
                  rw [← hFx8_eq]; dsimp only [Fx8_def]
                  refine Entails.trans ?_ (getRegId_b11_ret progOp extOp ab x8 x0 (speTagBaseWord + 1#64)
                    14#64 0#64 msgBuf 14#64 (pl.atomAddr regIdFileAtom.id) 15#64 _
                    (ptsTo msgBuf .full malformedMsgAtom.bytes ∗ m.Block msgBuf 14 ∗
                      m.Heap (physAvail - DIR_GET_PHYS - mallocPhysCost 14) (slotsAvail - DIR_GET_SLOTS - mallocSlotsCost 14) ∗
                      ptsTo (pl.atomAddr malformedMsgAtom.id) .discarded (malformedMsgAtom.bytes.take 6) ∗
                      ptsToU64 (pl.atomAddr malformedMsgAtom.id + 6#64) .discarded (word64OfBytesLE (malformedMsgAtom.bytes.drop 6) 0) ∗ Fbase)
                    (postFn x8 [x0]) hab0_bnd hfab0 ?_)
                  · sep_cancel
                  · sep_rw [pack_malformed_sret m.Block hsret hmsgNe hmsgBnd]
                    refine Entails.trans ?_ (hPostClose' none (physAvail - DIR_GET_PHYS - mallocPhysCost 14) (slotsAvail - DIR_GET_SLOTS - mallocSlotsCost 14) heval.symm (by omega) (by omega))
                    sep_cancel
  exact hRes

/-! ## 3. `IdentityFiles::get_identity::{closure#0}` (`79i`) -/

private theorem ptsTo_split32_pk (p : BitVec 64) {pkBs : List (BitVec 8)} (h : pkBs.length = 32) :
    ptsTo p .full pkBs =
      (ptsToU32 p .full (word32OfBytesLE (readSlice pkBs 0 4) 0) ∗
       ptsToU16 (p + 4#64) .full (word16OfBytesLE (readSlice pkBs 4 2) 0) ∗
       ptsToU8 (p + 6#64) .full ((readSlice pkBs 6 1).getD 0 0#8) ∗
       ptsToU64 (p + 7#64) .full (word64OfBytesLE (readSlice pkBs 7 8) 0) ∗
       ptsToU64 (p + 15#64) .full (word64OfBytesLE (readSlice pkBs 15 8) 0) ∗
       ptsToU64 (p + 23#64) .full (word64OfBytesLE (readSlice pkBs 23 8) 0) ∗
       ptsToU8 (p + 31#64) .full ((readSlice pkBs 31 1).getD 0 0#8)) := by
  have l04 : (readSlice pkBs 0 4).length = 4 := readSlice_length (by omega)
  have l42 : (readSlice pkBs 4 2).length = 2 := readSlice_length (by omega)
  have l61 : (readSlice pkBs 6 1).length = 1 := readSlice_length (by omega)
  have l78 : (readSlice pkBs 7 8).length = 8 := readSlice_length (by omega)
  have l15 : (readSlice pkBs 15 8).length = 8 := readSlice_length (by omega)
  have l23 : (readSlice pkBs 23 8).length = 8 := readSlice_length (by omega)
  have l31 : (readSlice pkBs 31 1).length = 1 := readSlice_length (by omega)
  have e04 : leBytes32 (word32OfBytesLE (readSlice pkBs 0 4) 0) = readSlice pkBs 0 4 := leBytes32_word32_exact l04
  have e42 : leBytes16 (word16OfBytesLE (readSlice pkBs 4 2) 0) = readSlice pkBs 4 2 := by
    rw [AtomSep.Pure.leBytes16_word16OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  have e61 : [(readSlice pkBs 6 1).getD 0 0#8] = readSlice pkBs 6 1 := by
    rcases hr : readSlice pkBs 6 1 with _ | ⟨_, _ | _⟩ <;> simp_all
  have e78 : leBytes64 (word64OfBytesLE (readSlice pkBs 7 8) 0) = readSlice pkBs 7 8 := leBytes64_word64_exact l78
  have e15 : leBytes64 (word64OfBytesLE (readSlice pkBs 15 8) 0) = readSlice pkBs 15 8 := leBytes64_word64_exact l15
  have e23 : leBytes64 (word64OfBytesLE (readSlice pkBs 23 8) 0) = readSlice pkBs 23 8 := leBytes64_word64_exact l23
  have e31 : [(readSlice pkBs 31 1).getD 0 0#8] = readSlice pkBs 31 1 := by
    rcases hr : readSlice pkBs 31 1 with _ | ⟨_, _ | _⟩ <;> simp_all
  have hcat : pkBs = readSlice pkBs 0 4 ++ (readSlice pkBs 4 2 ++ (readSlice pkBs 6 1 ++
      (readSlice pkBs 7 8 ++ (readSlice pkBs 15 8 ++ (readSlice pkBs 23 8 ++ readSlice pkBs 31 1))))) := by
    change pkBs.drop 0 = _
    conv_lhs => rw [take_drop_step 0 4, take_drop_step 4 2, take_drop_step 6 1, take_drop_step 7 8,
      take_drop_step 15 8, take_drop_step 23 8, take_drop_step 31 1, List.drop_eq_nil_of_le (by omega : pkBs.length ≤ 32)]
    simp only [List.append_nil]
  unfold ptsToU32 ptsToU16 ptsToU8 ptsToU64
  rw [e04, e42, e61, e78, e15, e23, e31]
  conv_lhs => rw [hcat]
  rw [ptsTo_append (bs1 := readSlice pkBs 0 4) (by simp [l04, l42, l61, l78, l15, l23, l31]), l04,
      ptsTo_append (bs1 := readSlice pkBs 4 2) (by simp [l42, l61, l78, l15, l23, l31]), l42,
      show (p + BitVec.ofNat 64 4) + BitVec.ofNat 64 2 = p + 6#64 from BitVec.add_assoc p 4#64 2#64,
      ptsTo_append (bs1 := readSlice pkBs 6 1) (by simp [l61, l78, l15, l23, l31]), l61,
      show (p + 6#64) + BitVec.ofNat 64 1 = p + 7#64 from BitVec.add_assoc p 6#64 1#64,
      ptsTo_append (bs1 := readSlice pkBs 7 8) (by simp [l78, l15, l23, l31]), l78,
      show (p + 7#64) + BitVec.ofNat 64 8 = p + 15#64 from BitVec.add_assoc p 7#64 8#64,
      ptsTo_append (bs1 := readSlice pkBs 15 8) (by simp [l15, l23, l31]), l15,
      show (p + 15#64) + BitVec.ofNat 64 8 = p + 23#64 from BitVec.add_assoc p 15#64 8#64,
      ptsTo_append (bs1 := readSlice pkBs 23 8) (by simp [l23, l31]), l23,
      show (p + 23#64) + BitVec.ofNat 64 8 = p + 31#64 from BitVec.add_assoc p 23#64 8#64]

private theorem ptsTo_split16_8_1_7 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 16) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
       ptsToU8 (p + 8#64) .full (bs.getD 8 0#8) ∗
       ptsTo (p + 9#64) .full (bs.drop 9)) := by
  have l8 : (bs.take 8).length = 8 := by simp [h]
  have h1 : (bs.drop 8).take 1 = [bs.getD 8 0#8] := by
    have hl : 0 < (bs.drop 8).length := by simp [h]
    rcases hd : bs.drop 8 with _ | ⟨a, _⟩
    · simp [hd] at hl
    · have ha : bs.getD 8 0#8 = a := by
        have := congrArg (fun l => l.getD 0 0#8) hd
        simpa [List.getD, List.getElem?_drop] using this
      rw [ha]; rfl
  have hcat : bs = bs.take 8 ++ ([bs.getD 8 0#8] ++ bs.drop 9) := by
    change bs.drop 0 = _
    conv_lhs => rw [take_drop_step 0 8, take_drop_step 8 1]
    unfold readSlice; rw [h1]; rfl
  have ew : word64OfBytesLE bs 0 = word64OfBytesLE (bs.take 8) 0 := by
    unfold word64OfBytesLE word32OfBytesLE; simp [List.getD]
  unfold ptsToU64 ptsToU8
  rw [ew, leBytes64_word64_exact l8]
  conv_lhs => rw [hcat]
  rw [ptsTo_append (bs1 := bs.take 8) (by simp [h]), l8,
      ptsTo_append (bs1 := [bs.getD 8 0#8]) (by simp [h]), List.length_singleton,
      show (p + BitVec.ofNat 64 8) + BitVec.ofNat 64 1 = p + 9#64 from BitVec.add_assoc p 8#64 1#64]

private theorem reassemble_spe40_q0 (p : BitVec 64) {w0 : BitVec 64} {bsTail : List (BitVec 8)} (ht : bsTail.length = 40) :
    (ptsTo p .full (leBytes64 w0) ∗
     ptsTo (p + 8#64) .full (leBytes64 (word64OfBytesLE bsTail 0)) ∗
     ptsTo (p + 16#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 8) 0)) ∗
     ptsTo (p + 24#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 16) 0)) ∗
     ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE (bsTail.drop 24) 0))) =
    (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full bsTail) := by
  have h40 := (StoresSessionPreKey2.ptsTo_split40 (p + 8#64) ht).symm
  rw [show (p + 8#64) + 8#64 = p + 16#64 from BitVec.add_assoc p 8#64 8#64,
      show (p + 8#64) + 16#64 = p + 24#64 from BitVec.add_assoc p 8#64 16#64,
      show (p + 8#64) + 24#64 = p + 32#64 from BitVec.add_assoc p 8#64 24#64] at h40
  unfold ptsToU128 at h40
  unfold ptsToU64 at h40 ⊢
  rw [h40]

private theorem pack_opt_ik_none (block : BitVec 64 → Nat → SepProp) (p src w16 w24 : BitVec 64)
    {c16 : List (BitVec 8)} (hp : p.toNat + 48 ≤ 2 ^ 64) (hc16 : c16.length = 16) :
    (ptsTo p .full (leBytes64 resultOkNeg2Word) ∗
      ptsTo (p + 8#64) .full (leBytes64 (evalBitfield .W64 .BFM 0#64 src 56 55)) ∗
      ptsTo (p + 16#64) .full (leBytes64 w16) ∗ ptsTo (p + 24#64) .full (leBytes64 w24) ∗
      ptsTo (p + 32#64) .full c16) ⊢ PollReadyOptIkResultOwn block p (some none) := by
  rcases bfi64_zero_head src with ⟨t7, ht7, hbfi⟩; rw [hbfi]
  have hp8 : (p + 8#64).toNat + 33 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  let tail32 := t7 ++ leBytes64 w16 ++ leBytes64 w24 ++ c16.take 9; let pad7 := c16.drop 9
  unfold PollReadyOptIkResultOwn ResultNeg2AnyErrOwn OptIdentityKeyAt ptsToU64 ptsToU8
  refine Entails.trans ?_ (sepExists_intro _ pad7); refine pure_sepConj_intro_left ⟨hp, by decide, by simp [pad7, hc16]⟩ ?_
  rw [show p + BitVec.ofNat 64 (8 + 33) = p + 41#64 from rfl]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ tail32)))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
    (pure_sepConj_intro_left ⟨hp8, by simp [tail32, ht7, hc16]⟩ Entails.rfl)))
  have hc_sp : c16 = c16.take 9 ++ pad7 := (List.take_append_drop 9 c16).symm
  conv_lhs => rw [hc_sp]
  rw [show (0#8 :: t7 : List (BitVec 8)) = [0#8] ++ t7 from rfl,
      ptsTo_append (addr := p + 8#64) (bs1 := [0#8]) (bs2 := t7) (by simp [ht7]),
      List.length_singleton, show (p + 8#64) + BitVec.ofNat 64 1 = p + 9#64 from BitVec.add_assoc p 8#64 1#64,
      ptsTo_append (addr := p + 32#64) (bs1 := c16.take 9) (bs2 := pad7) (by simp [pad7, hc16]),
      show (c16.take 9).length = 9 by simp [hc16], show (p + 32#64) + BitVec.ofNat 64 9 = p + 41#64 from BitVec.add_assoc p 32#64 9#64]
  dsimp only [tail32]; simp only [List.append_assoc]
  rw [ptsTo_append (addr := p + 9#64) (bs1 := t7) (by simp [ht7, hc16]), ht7,
      show (p + 9#64) + BitVec.ofNat 64 7 = p + 16#64 from BitVec.add_assoc p 9#64 7#64,
      ptsTo_append (addr := p + 16#64) (bs1 := leBytes64 w16) (by simp [hc16]), show (leBytes64 w16).length = 8 from rfl,
      show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 from BitVec.add_assoc p 16#64 8#64,
      ptsTo_append (addr := p + 24#64) (bs1 := leBytes64 w24) (by simp [hc16]), show (leBytes64 w24).length = 8 from rfl,
      show (p + 24#64) + BitVec.ofNat 64 8 = p + 32#64 from BitVec.add_assoc p 24#64 8#64]
  sep_perm

private theorem pack_opt_ik_some (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (ik : IdentityKey)
    {u7 : List (BitVec 8)} (hp : p.toNat + 48 ≤ 2 ^ 64) (hu7 : u7.length = 7) :
    let pkBs := ik.publicKey.bytes.toList
    let w10 := BitVec.zeroExtend 64 (word32OfBytesLE (readSlice pkBs 0 4) 0)
    let w9 := BitVec.zeroExtend 32 (word16OfBytesLE (readSlice pkBs 4 2) 0)
    let w8 := BitVec.zeroExtend 32 ((readSlice pkBs 6 1).getD 0 0#8)
    let x26 := w10 ||| (BitVec.zeroExtend 64 (w9 ||| (w8 <<< 16)) <<< 32)
    let x21 := word64OfBytesLE (readSlice pkBs 7 8) 0
    let x23 := word64OfBytesLE (readSlice pkBs 15 8) 0
    let w_last8 := word64OfBytesLE (readSlice pkBs 23 8) 0
    let b31 := (readSlice pkBs 31 1).getD 0 0#8
    let sp0 := leBytes64 w_last8 ++ [b31] ++ u7
    (ptsTo p .full (leBytes64 resultOkNeg2Word) ∗
      ptsTo (p + 8#64) .full (leBytes64 (evalBitfield .W64 .BFM 1#64 x26 56 55)) ∗
      ptsTo (p + 16#64) .full (leBytes64 x21) ∗
      ptsTo (p + 24#64) .full (leBytes64 x23) ∗
      ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE sp0 0))) ⊢
      PollReadyOptIkResultOwn block p (some (some ik)) := by
  intro pkBs w10 w9 w8 x26 x21 x23 w_last8 b31 sp0
  have hpk : pkBs.length = 32 := ik.publicKey.bytes.2
  have hp8 : (p + 8#64).toNat + 33 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hp9 : (p + 9#64).toNat + 32 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (9#64 : BitVec 64).toNat = 9 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hsp0_eq : sp0 = pkBs.drop 23 ++ u7 := by
    have hb31 : [b31] = readSlice pkBs 31 1 := by
      dsimp only [b31]; have hl : (readSlice pkBs 31 1).length = 1 := readSlice_length (by omega)
      rcases hr : readSlice pkBs 31 1 with _ | ⟨_, _ | _⟩ <;> simp_all
    have hpk23 : readSlice pkBs 23 8 ++ readSlice pkBs 31 1 = pkBs.drop 23 := by
      conv_rhs => rw [take_drop_step 23 8, take_drop_step 31 1, List.drop_eq_nil_of_le (by omega : pkBs.length ≤ 32)]
      simp only [List.append_nil]
    dsimp only [sp0, w_last8]
    rw [leBytes64_word64_exact (readSlice_length (by omega)), hb31, hpk23]
  have hsp0_len : sp0.length = 16 := by rw [hsp0_eq]; simp [hpk, hu7]
  have hlow : leBytes64 (evalBitfield .W64 .BFM 1#64 x26 56 55) = 1#8 :: pkBs.take 7 := by
    rw [bfi64_one_head]; dsimp only [x26, w10, w9, w8]
    rcases unpack_x26_bits (word32OfBytesLE (readSlice pkBs 0 4) 0) (word16OfBytesLE (readSlice pkBs 4 2) 0)
      ((readSlice pkBs 6 1).getD 0 0#8) with ⟨e0, e4, e6⟩
    have l61 : (readSlice pkBs 6 1).length = 1 := readSlice_length (by omega)
    have hb6 : [(readSlice pkBs 6 1).getD 0 0#8] = readSlice pkBs 6 1 := by rcases hr : readSlice pkBs 6 1 with _ | ⟨_, _ | _⟩ <;> simp_all
    rw [e0, e4, e6, hb6, leBytes32_word32_exact (readSlice_length (by omega)),
        AtomSep.Pure.leBytes16_word16OfBytesLE (by simp [readSlice, hpk]), List.drop_zero,
        List.take_of_length_le (by simp [readSlice, hpk])]
    simp only [List.cons_append, List.append_assoc]; congr 1
    change _ = (pkBs.take 7).drop 0
    conv_rhs => rw [take_drop_step 0 4, take_drop_step 4 2, take_drop_step 6 1, List.drop_eq_nil_of_le (by simp [hpk])]
    unfold readSlice; simp [List.take_take, List.drop_take]
  rw [leBytes128_word128_exact hsp0_len, hsp0_eq, hlow,
      leBytes64_word64_exact (readSlice_length (by omega)), leBytes64_word64_exact (readSlice_length (by omega))]
  unfold PollReadyOptIkResultOwn ResultNeg2AnyErrOwn OptIdentityKeyAt IdentityKeyAt PublicKeyAt ptsToU64 ptsToU8
  refine Entails.trans ?_ (sepExists_intro _ u7); refine pure_sepConj_intro_left ⟨hp, by decide, hu7⟩ ?_
  rw [show p + BitVec.ofNat 64 (8 + 33) = p + 41#64 from rfl, show (p + 8#64) + 1#64 = p + 9#64 from BitVec.add_assoc p 8#64 1#64]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
    (pure_sepConj_intro_left hp8 (sepConj_mono_right _ (pure_sepConj_intro_left hp9 Entails.rfl)))))
  change _ ⊢ ptsTo p .full (leBytes64 resultOkNeg2Word) ∗ (ptsTo (p + 8#64) .full [1#8] ∗ ptsTo (p + 9#64) .full pkBs) ∗ ptsTo (p + 41#64) .full u7
  have hpk_cat : pkBs = pkBs.take 7 ++ (readSlice pkBs 7 8 ++ (readSlice pkBs 15 8 ++ pkBs.drop 23)) := by
    change pkBs.drop 0 = _
    conv_lhs => rw [take_drop_step 0 7, take_drop_step 7 8, take_drop_step 15 8]
    rfl
  conv_rhs => rw [hpk_cat]
  rw [show (1#8 :: pkBs.take 7 : List (BitVec 8)) = [1#8] ++ pkBs.take 7 from rfl,
      ptsTo_append (addr := p + 8#64) (bs1 := [1#8]) (bs2 := pkBs.take 7) (by simp [hpk]),
      List.length_singleton, show (p + 8#64) + BitVec.ofNat 64 1 = p + 9#64 from BitVec.add_assoc p 8#64 1#64,
      ptsTo_append (addr := p + 32#64) (bs1 := pkBs.drop 23) (bs2 := u7) (by simp [hpk, hu7]),
      show (pkBs.drop 23).length = 9 by simp [hpk], show (p + 32#64) + BitVec.ofNat 64 9 = p + 41#64 from BitVec.add_assoc p 32#64 9#64,
      ptsTo_append (addr := p + 9#64) (bs1 := pkBs.take 7) (by simp [readSlice, hpk]),
      show (pkBs.take 7).length = 7 by simp [hpk], show (p + 9#64) + BitVec.ofNat 64 7 = p + 16#64 from BitVec.add_assoc p 9#64 7#64,
      ptsTo_append (addr := p + 16#64) (bs1 := readSlice pkBs 7 8) (by simp [readSlice, hpk]),
      show (readSlice pkBs 7 8).length = 8 by simp [readSlice, hpk], show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 from BitVec.add_assoc p 16#64 8#64,
      ptsTo_append (addr := p + 24#64) (bs1 := readSlice pkBs 15 8) (by simp [readSlice, hpk]),
      show (readSlice pkBs 15 8).length = 8 by simp [readSlice, hpk], show (p + 24#64) + BitVec.ofNat 64 8 = p + 32#64 from BitVec.add_assoc p 24#64 8#64]
  sep_perm

private def getIdPollSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr Generated.Cli.rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id
  | 1 => pl.symAddr "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey6decode"
  | 2 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
  | 3 => pl.atomAddr { unit := "libsignal_cli", idx := 93 }
  | 4 => pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const28panic_const_async_fn_resumed"
  | 10 => pl.atomAddr getIdentityPollAtom.id
  | _ => 0#64

private def getIdPollStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : SymId → Nat
  | 0 => 8608 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  | 1 => 96
  | 2 => m.freeStackNeed
  | 10 => 8768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  | _ => 0

private theorem getId_b10_ret {onExit : ProcessOutcome → Prop}
    (prog : MidProg) (ext : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (x0 x8 w0 w16 w24 w8lo w8hi : BitVec 64) (q16 : List (BitVec 8))
    (Fhi Frest post : SepProp)
    (hab0_bnd : (ab 0).toNat + 64 ≤ 2 ^ 64)
    (hq16 : q16.length = 16)
    (hFhi : Fhi ⊢ |==> ptsToUninit (ab 0 + 16#64) 48)
    (hPost : (ptsTo x8 .full (leBytes64 w0) ∗
      ptsTo (x8 + 8#64) .full (leBytes64 (evalBitfield .W64 .BFM w8lo w8hi 56 55)) ∗
      ptsTo (x8 + 16#64) .full (leBytes64 w16) ∗
      ptsTo (x8 + 24#64) .full (leBytes64 w24) ∗
      ptsTo (x8 + 32#64) .full (leBytes128 (word128OfBytesLE q16 0)) ∗
      ptsTo (x0 + 16#64) .full [1#8] ∗ Frest) ⊢ post) :
    (ptsToUninit x8 8 ∗ ptsToUninit (x8 + 8#64) 8 ∗ ptsToUninit (x8 + 16#64) 8 ∗
      ptsToUninit (x8 + 24#64) 8 ∗ ptsToUninit (x8 + 32#64) 16 ∗
      ptsToU8 (x0 + 16#64) .full 0#8 ∗
      ptsToU128 (ab 0) .full (word128OfBytesLE q16 0) ∗ Fhi ∗ Frest) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o)) .erased ext {}
      cliStoresGetIdPoll_l2 ab
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresGetIdPoll_l2.allocas ab ∗
        matchGprList 0 rets fun _ => post))
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresGetIdPoll_l2.allocas ab ∗
        matchGprList 0 rets fun _ => post))
      (fun o _ => onExit o) 10
      [Val.int .w64 x0, Val.int .w64 x8, Val.int .w64 w16, Val.int .w64 w24,
       Val.int .w64 w0, Val.int .w64 w8lo, Val.int .w64 w8hi] := by
  prog_steps_block
  dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128, matchGprList, midAllocaRes, bvInsertBits]
  simp only [↓reduceDIte]
  rw [insertBits_8_56_eq_bfm]
  have h16u : ptsToU128 (ab 0) .full (word128OfBytesLE q16 0) ⊢ |==> ptsToUninit (ab 0) 16 := by
    unfold ptsToU128; simpa [hq16, leBytes128_word128_exact hq16] using (@AtomSep.IPM.ptsTo_to_uninit SepProp _ (ab 0) q16)
  have hab0_rec : (ptsToU128 (ab 0) .full (word128OfBytesLE q16 0) ∗ Fhi) ⊢ |==> ptsToUninit (ab 0) 64 := by
    refine Entails.trans (sepConj_bupd_pair h16u hFhi) (AtomSep.bupd_mono ?_)
    rw [← ptsToUninit_add (addr := ab 0) (m := 16) (n := 48) (by decide)]; exact Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToU128 (ab 0) .full (word128OfBytesLE q16 0) ∗ Fhi) ∗
    (ptsTo x8 .full (leBytes64 w0) ∗
      ptsTo (x8 + 8#64) .full (leBytes64 (evalBitfield .W64 .BFM w8lo w8hi 56 55)) ∗
      ptsTo (x8 + 16#64) .full (leBytes64 w16) ∗
      ptsTo (x8 + 24#64) .full (leBytes64 w24) ∗
      ptsTo (x8 + 32#64) .full (leBytes128 (word128OfBytesLE q16 0)) ∗
      ptsTo (x0 + 16#64) .full [1#8] ∗ Frest)) ?_
  refine Entails.trans (sepConj_mono_left _ hab0_rec) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
  refine Entails.trans (sepConj_mono_right _ hPost) ?_
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hab0_bnd (show ptsToUninit (ab 0) 64 ⊢ ptsToUninit (ab 0) 64 ∗ emp by sep_cancel)))
  sep_cancel

set_option maxHeartbeats 400000 in
theorem poll_get_identity_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr futPtr selfPtr addrPtr : BitVec 64) (dqPeers dqAddr dqFs : Dfrac)
    (tree : FsTree) (chPeers : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hstack : 8768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) ≤ stackNeed)
    (hphys : DIR_GET_PHYS ≤ physNeed) (hslots : DIR_GET_SLOTS ≤ slotsNeed) :
    AbiCallOk onExit (pl.atomAddr getIdentityPollAtom.id) ctx
      (ExtDepsStoresSpecs.getIdentityPollSpec m sretPtr futPtr selfPtr addrPtr dqPeers dqAddr dqFs
        tree chPeers nameBytes devId physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded getIdentityPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded getIdentityPollAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers getIdentityPollAtom.id))
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  let maxSt := Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  let dirGetPre : (BitVec 64 × BitVec 64) → List (BitVec 64) → SepProp := fun ⟨dSret, namePtr⟩ xs =>
    match xs with
    | [x0, x1, x2, x3] =>
        ⌜x0 = dSret ∧ x1 = selfPtr + 40#64 ∧ x2 = namePtr ∧ x3 = BitVec.ofNat 64 nameBytes.length ∧
          dSret.toNat + 48 ≤ 2 ^ 64 ∧
          (pl.atomAddr identitiesDirAtom.id).toNat + identitiesDirBytes.length ≤ 2 ^ 64 ∧
          namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
          DirValidRead tree identitiesDirBytes chPeers nameBytes ∧
          DIR_GET_PHYS ≤ physAvail ∧ DIR_GET_SLOTS ≤ slotsAvail⌝ ∗
        ptsToUninit dSret 48 ∗
        DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 dqPeers chPeers ∗
        ptsTo (pl.atomAddr identitiesDirAtom.id) .discarded identitiesDirBytes ∗
        ptsTo namePtr dqAddr nameBytes ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let dirGetPost : (BitVec 64 × BitVec 64) → List (BitVec 64) → List (BitVec 64) → SepProp := fun ⟨dSret, namePtr⟩ _ _ =>
    ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) dSret .full (dirGetOpt tree.entries identitiesDirBytes chPeers nameBytes) ∗
    DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 dqPeers chPeers ∗
    ptsTo (pl.atomAddr identitiesDirAtom.id) .discarded identitiesDirBytes ∗
    ptsTo namePtr dqAddr nameBytes ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
    m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS)
  let decodePre : (BitVec 64 × BitVec 64 × List (BitVec 8)) → BitVec 64 → List (BitVec 64) → SepProp :=
    fun ⟨dSret, slicePtr, bs⟩ x8 xs =>
      match xs with
      | [x0, x1] =>
          ⌜x8 = dSret ∧ x0 = slicePtr ∧ x1 = BitVec.ofNat 64 bs.length ∧
            bs.length < 2 ^ 63 ∧ dSret.toNat + 48 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
          ptsToUninit dSret 48 ∗ ptsTo slicePtr .full bs
      | _ => ⌜False⌝
  let decodePost : (BitVec 64 × BitVec 64 × List (BitVec 8)) → BitVec 64 → List (BitVec 64) → SepProp :=
    fun ⟨dSret, slicePtr, bs⟩ _ _ =>
      ptsTo slicePtr .full bs ∗ ResultNeg2Own m.Block 32 IdentityKeyAt dSret .full (decodeIdentityKey bs)
  let deallocPre : (BitVec 64 × Nat × Nat × Nat) → List (BitVec 64) → SepProp :=
    fun ⟨ptr, req, pa, sa⟩ xs =>
      match xs with
      | [x0, _, _] => ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa
      | _ => ⌜False⌝
  let deallocPost : (BitVec 64 × Nat × Nat × Nat) → List (BitVec 64) → List (BitVec 64) → SepProp :=
    fun ⟨_, _, pa, sa⟩ _ _ => m.Heap pa sa
  let ext0 := Arm64EnvCtx.empty (getIdPollSymAddr pl) cliStoresGetIdPoll_ccTable
  let ext1 := ext0.withCallFam 0 1 (fun p => mkV4GprSpec 1 4 0 (dirGetPre p) (dirGetPost p))
  let ext2 := ext1.withCallFam 1 2 (fun p => mkV4SretSpec 2 2 (decodePre p) (decodePost p))
  let ext := ext2.withCallFam 2 3 (fun p => mkV4GprSpec 3 3 0 (deallocPre p) (deallocPost p))
  have hExt0 : Arm64ExtSound onExit ctx ext0 (getIdPollStackOf m) .sysv :=
    arm64ExtSound_empty (getIdPollSymAddr pl) cliStoresGetIdPoll_ccTable (getIdPollStackOf m)
  have hExt1 : Arm64ExtSound onExit ctx ext1 (getIdPollStackOf m) .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun ⟨dSret, namePtr⟩ => StoresDefs.dirGetSpec m dSret (selfPtr + 40#64)
        (pl.atomAddr identitiesDirAtom.id) namePtr dqPeers .discarded dqAddr dqFs tree identitiesDirBytes chPeers nameBytes physAvail slotsAvail)
      hExt0 (by dsimp [ext0, Arm64EnvCtx.empty]; decide)
      (fun _ => by simp [StoresDefs.dirGetSpec, getIdPollStackOf])
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun ⟨dSret, namePtr⟩ => by
        simpa [ext0, Arm64EnvCtx.empty, getIdPollSymAddr] using
          hintra.dir_get_ok dSret (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) namePtr
            dqPeers .discarded dqAddr dqFs tree identitiesDirBytes chPeers nameBytes physAvail slotsAvail)
  have hExt2 : Arm64ExtSound onExit ctx ext2 (getIdPollStackOf m) .sysv :=
    arm64ExtSound_withCallFam_sret
      (abiSpec := fun ⟨dSret, slicePtr, bs⟩ => StoresSpecs.identityKeyDecodeSpec m.Block dSret slicePtr .full bs)
      hExt1 (by dsimp [ext1, ext0, Arm64EnvCtx.empty]; decide)
      (fun _ => by simp [StoresSpecs.identityKeyDecodeSpec, getIdPollStackOf])
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun ⟨dSret, slicePtr, bs⟩ => by
        simpa [ext1, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, getIdPollSymAddr,
          StoresSpecs.identityKeyDecodeSym] using
          hext.identity_key_decode_ok dSret slicePtr .full bs)
  have hExt : Arm64ExtSound onExit ctx ext (getIdPollStackOf m) .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun ⟨ptr, req, pa, sa⟩ => StoresDrop1.freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
      hExt2 (by dsimp [ext2, ext1, ext0, Arm64EnvCtx.empty]; decide)
      (fun _ => by simp [StoresDrop1.freeBlockNoRefundSpec, getIdPollStackOf])
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun ⟨ptr, req, pa, sa⟩ => by
        simpa [ext2, ext1, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, getIdPollSymAddr] using
          dealloc_no_refund_in_runtime_ctx m ptr req pa sa hdropPl hext.runtimeCtx hext.mallocCtx)
  let abPred := FrameChunksAbLayout cliStoresGetIdPoll_hints.frameSize cliStoresGetIdPoll_hints.chunks
  let prog := MidProg.add MidProg.empty 10 { fn := cliStoresGetIdPoll_l2, cc := 0, abPred := abPred }
  have hLinked : Arm64ProgLinked onExit ctx prog ext (getIdPollStackOf m) .sysv := by
    refine (arm64ProgLinked_empty hExt).add (cc := cliStoresGetIdPoll_cc)
      (by dsimp [ext, ext2, ext1, ext0, Arm64EnvCtx.empty]; decide)
      fun envCtx hSa _ _ hEnvCalls => ?_
    have hStackEq : cliStoresGetIdPoll_hints.frameSize + (8608 + maxSt) = getIdPollStackOf m 10 := by
      change 160 + (8608 + maxSt) = 8768 + maxSt; omega
    rw [← hStackEq]
    exact cliStoresGetIdPoll_lowerSoundWith onExit pl ctx envCtx (8608 + maxSt)
      (fun d => getIdPollStackOf m d.sym) hcode hven
      (by intro d hd; simp [cliStoresGetIdPoll_hints] at hd; rcases hd with rfl | rfl | rfl | rfl
          · change 8608 + maxSt ≤ 8608 + maxSt; omega
          · change 96 ≤ 8608 + maxSt; omega
          · change m.freeStackNeed ≤ 8608 + maxSt
            exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right 64 _) (Nat.le_add_left _ 8608)))
          · change 0 ≤ 8608 + maxSt; omega)
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls fun d hd => by
        simp [cliStoresGetIdPoll_hints] at hd; rcases hd with rfl | rfl | rfl | rfl
        · exact ⟨rfl, rfl, by
            dsimp only [ext, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, getIdPollSymAddr,
              LinkPlacement.resolveTarget_atom_zero]; rfl⟩
        · exact ⟨rfl, rfl, by
            dsimp only [ext, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, getIdPollSymAddr,
              LinkPlacement.resolveTarget_sym_zero]⟩
        · exact ⟨rfl, rfl, by
            dsimp only [ext, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, getIdPollSymAddr,
              LinkPlacement.resolveTarget_sym_zero]⟩
        · exact ⟨rfl, rfl, by
            dsimp only [ext, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, getIdPollSymAddr,
              LinkPlacement.resolveTarget_sym_zero]⟩)
      (by intro sd hsd; simp [cliStoresGetIdPoll_hints] at hsd; rcases hsd with rfl
          rw [hSa]; dsimp only [ext, ext2, ext1, ext0]
          simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, getIdPollSymAddr,
            LinkPlacement.resolveTarget_atom_zero]; rfl)
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun x8 xs =>
    match xs with
    | [x0] =>
        ⌜x8 = sretPtr ∧ x0 = futPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
          selfPtr.toNat + 80 ≤ 2 ^ 64 ∧ nameBytes.length ≤ 8180 ∧
          DirValidRead tree identitiesDirBytes chPeers nameBytes ∧
          physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
        ptsToUninit sretPtr 48 ∗
        BoxedFuture24AddrOwn m.Block futPtr selfPtr addrPtr 0#8 ∗
        DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 dqPeers chPeers ∗
        CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : BitVec 64 → List (BitVec 64) → SepProp := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PollReadyOptIkResultOwn m.Block sretPtr (evalPeerIdentity tree.entries chPeers nameBytes) ∗
      BoxedFuture24AddrOwn m.Block futPtr selfPtr addrPtr 1#8 ∗
      DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 dqPeers chPeers ∗
      CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa
  have hRes := abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := 10) (ccId := 0) (cc := cliStoresGetIdPoll_cc)
    (nArgs := 1)
    (abiSpec := ExtDepsStoresSpecs.getIdentityPollSpec m sretPtr futPtr selfPtr addrPtr dqPeers dqAddr dqFs
      tree chPeers nameBytes devId physAvail slotsAvail physNeed slotsNeed stackNeed)
    hLinked (by dsimp [ext, ext2, ext1, ext0, Arm64EnvCtx.empty]; decide)
    (by simp [getIdPollStackOf, ExtDepsStoresSpecs.getIdentityPollSpec]; exact hstack)
    preFn postFn
    (fun rb => by dsimp only [ExtDepsStoresSpecs.getIdentityPollSpec, preFn, identitiesDirAtom]; rw [dirOwn_eq, dirValidRead_iff]; exact Entails.rfl)
    (fun _ _ => by dsimp only [ExtDepsStoresSpecs.getIdentityPollSpec, postFn, identitiesDirAtom]; rw [dirOwn_eq]; exact Entails.rfl)
    fun x8 xs hLen => by
      match xs, hLen with
      | [x0], _ =>
      dsimp only [preFn]
      refine entails_pure_2 fun ⟨h8, h0, _, hsret, hself, _hnm_le, hvread, hp_av, hs_av⟩ => ?_
      subst h8 h0
      sep_rw [cliAddressRef_open m.Block addrPtr dqAddr nameBytes devId]
      simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
      refine sepExists_elim fun namePtr => sepExists_elim fun Hrest => ?_
      refine pure_sepConj_elim_left fun ⟨haddr, hnm_bnd, hclose⟩ => ?_
      have hro := hctx.trans (rodata_identities_dir_ptsTo pl)
      sep_rw [StoresSessionPreKey1.pers_pair Entails.rfl hro]
      refine entails_pure_2 fun hiddir_bnd => ?_
      unfold BoxedFuture24AddrOwn
      refine Entails.trans (by sep_cancel : _ ⊢
        ⌜x0 ≠ 0#64 ∧ x0.toNat % 8 = 0 ∧ x0.toNat + 24 ≤ 2 ^ 64⌝ ∗
        (ptsTo (pl.atomAddr identitiesDirAtom.id) .discarded identitiesDirBytes ∗
         ptsTo (addrPtr + 8#64) dqAddr (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗
         ptsTo namePtr dqAddr nameBytes ∗ Hrest ∗ ptsToUninit x8 48 ∗
         ptsToU64 x0 .full selfPtr ∗ ptsToU64 (x0 + 8#64) .full addrPtr ∗
         ptsToU8 (x0 + 16#64) .full 0#8 ∗ ptsToUninit (x0 + 17#64) 7 ∗ m.Block x0 24 ∗
         DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 dqPeers chPeers ∗
         openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail))
        (pure_sepConj_elim_left fun ⟨hfut_ne, hfut_al, hfut_bnd⟩ => ?_)
      rw [ptsToU64_pair_dq (addrPtr + 8#64) dqAddr namePtr (BitVec.ofNat 64 nameBytes.length),
          show (addrPtr + 8#64) + 8#64 = addrPtr + 16#64 from BitVec.add_assoc addrPtr 8#64 8#64]
      prog_inline; intro ab _
      have hProg0 : prog.fns 0 = none := rfl
      have hProg1 : prog.fns 1 = none := rfl
      have hProg2 : prog.fns 2 = none := rfl
      have hExtDir : ext.calls 0 1 (mkV4GprSpec 1 4 0 (dirGetPre (ab 0 + 16#64, namePtr)) (dirGetPost (ab 0 + 16#64, namePtr))) :=
        Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext0 0 1 _ (ab 0 + 16#64, namePtr)))
      have hExtDec : ∀ bufB bs1, ext.calls 1 2 (mkV4SretSpec 2 2 (decodePre (ab 0 + 16#64, bufB, bs1)) (decodePost (ab 0 + 16#64, bufB, bs1))) :=
        fun bufB bs1 => Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext1 1 2 _ (ab 0 + 16#64, bufB, bs1))
      have hExtFree : ∀ bufB capB, ext.calls 2 3 (mkV4GprSpec 3 3 0 (deallocPre (bufB, capB, physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS)) (deallocPost (bufB, capB, physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS))) :=
        fun bufB capB => Arm64EnvCtx.withCallFam_self ext2 2 3 _ (bufB, capB, physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS)
      revert hProg0 hProg1 hProg2 hExtDir hExtDec hExtFree
      generalize prog = progOp
      generalize ext = extOp
      intro hProg0 hProg1 hProg2 hExtDir hExtDec hExtFree
      clear hLinked prog ext hExt hExt2 hExt1 hExt0 ext2 ext1 ext0 hcode hven hdropPl hro hctx hpl hext hintra
      prog_alloca_split (ab 0) into [16, 48]
      refine entails_pure_2 fun hab0_bnd => ?_
      change (ab 0).toNat + 64 ≤ 2 ^ 64 at hab0_bnd
      have hab16_48 : (ab 0 + 16#64).toNat + 48 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      rw [uninit_split48_4x8_16 x8]
      prog_steps_block
      prog_steps_block
      prog_materialize (ab 0); intro u16 hu16
      let Fdir : SepProp :=
        Hrest ∗ ptsTo (addrPtr + 8#64) dqAddr (leBytes64 namePtr) ∗
        ptsTo (addrPtr + 16#64) dqAddr (leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗
        ptsToUninit x8 8 ∗ ptsToUninit (x8 + 8#64) 8 ∗ ptsToUninit (x8 + 16#64) 8 ∗
        ptsToUninit (x8 + 24#64) 8 ∗ ptsToUninit (x8 + 32#64) 16 ∗
        ptsToU64 x0 .full selfPtr ∗ ptsToU64 (x0 + 8#64) .full addrPtr ∗
        ptsToU8 (x0 + 16#64) .full 0#8 ∗ ptsToUninit (x0 + 17#64) 7 ∗ m.Block x0 24 ∗
        ptsTo (ab 0) .full u16
      refine wpProgOps_call_ext_gpr0 (P := progOp) (ext := extOp) (nArgs := 4)
        (preFn := dirGetPre (ab 0 + 16#64, namePtr)) (postFn := dirGetPost (ab 0 + 16#64, namePtr))
        (xs := [ab 0 + 16#64, selfPtr + 40#64, namePtr, BitVec.ofNat 64 nameBytes.length]) (F := Fdir)
        hProg0 hExtDir rfl rfl ?_ ?_
      · dsimp only [dirGetPre, Fdir]
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨rfl, rfl, rfl, rfl, hab16_48, hiddir_bnd, hnm_bnd, hvread, by omega, by omega⟩ Entails.rfl))
        have h1 : ptsTo (addrPtr + 8#64) dqAddr (leBytes64 namePtr) = ptsToU64 (addrPtr + 8#64) dqAddr namePtr := rfl
        have h2 : ptsTo (addrPtr + 16#64) dqAddr (leBytes64 (BitVec.ofNat 64 nameBytes.length)) = ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) := rfl
        rw [h1, h2]; sep_cancel
      · dsimp only [dirGetPost, Fdir]
        let Fbase_def : SepProp :=
          Hrest ∗ ptsTo (addrPtr + 8#64) dqAddr (leBytes64 namePtr) ∗
          ptsTo (addrPtr + 16#64) dqAddr (leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗
          ptsTo namePtr dqAddr nameBytes ∗
          ptsToU64 x0 .full selfPtr ∗ ptsToU64 (x0 + 8#64) .full addrPtr ∗
          ptsToUninit (x0 + 17#64) 7 ∗ m.Block x0 24 ∗
          DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 dqPeers chPeers ∗
          ptsTo (pl.atomAddr identitiesDirAtom.id) .discarded identitiesDirBytes ∗
          openatCap ∗ fsTreeOwn dqFs tree
        have hPostClose : ∀ res : Option (Option IdentityKey),
            res = evalPeerIdentity tree.entries chPeers nameBytes →
            (PollReadyOptIkResultOwn m.Block x8 res ∗ ptsTo (x0 + 16#64) .full [1#8] ∗
              m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) ∗ Fbase_def) ⊢ postFn x8 [x0] := by
          intro res hres
          dsimp only [postFn, BoxedFuture24AddrOwn, Fbase_def, ptsToU8]
          rw [← hres]
          refine Entails.trans ?_ (sepExists_intro _ (physAvail - DIR_GET_PHYS))
          refine Entails.trans ?_ (sepExists_intro _ (slotsAvail - DIR_GET_SLOTS))
          refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
          have haddr_c : (ptsTo (addrPtr + 8#64) dqAddr (leBytes64 namePtr) ∗
              ptsTo (addrPtr + 16#64) dqAddr (leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗
              ptsTo namePtr dqAddr nameBytes ∗ Hrest) ⊢ CliAddressRef m.Block addrPtr dqAddr nameBytes devId := by
            refine Entails.trans ?_ hclose
            rw [ptsToU64_pair_dq (addrPtr + 8#64) dqAddr namePtr (BitVec.ofNat 64 nameBytes.length),
                show (addrPtr + 8#64) + 8#64 = addrPtr + 16#64 from BitVec.add_assoc addrPtr 8#64 8#64]
            have h1 : ptsTo (addrPtr + 8#64) dqAddr (leBytes64 namePtr) = ptsToU64 (addrPtr + 8#64) dqAddr namePtr := rfl
            have h2 : ptsTo (addrPtr + 16#64) dqAddr (leBytes64 (BitVec.ofNat 64 nameBytes.length)) = ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) := rfl
            rw [h1, h2]; sep_cancel
          sep_rw [haddr_c]
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl)))
          sep_cancel
        let Fx8_def : SepProp :=
          ptsToUninit x8 8 ∗ ptsToUninit (x8 + 8#64) 8 ∗ ptsToUninit (x8 + 16#64) 8 ∗
          ptsToUninit (x8 + 24#64) 8 ∗ ptsToUninit (x8 + 32#64) 16 ∗
          ptsToU8 (x0 + 16#64) .full 0#8
        refine Entails.trans (by dsimp only [Fx8_def, Fbase_def]; sep_perm :
          _ ⊢ ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) (ab 0 + 16#64) .full
                (dirGetOpt tree.entries identitiesDirBytes chPeers nameBytes) ∗
              ptsTo (ab 0) .full u16 ∗
              m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) ∗
              Fx8_def ∗ Fbase_def) ?_
        generalize hFx8_eq : Fx8_def = Fx8
        generalize hFbase_eq : Fbase_def = Fbase
        have hPostClose' : ∀ res : Option (Option IdentityKey),
            res = evalPeerIdentity tree.entries chPeers nameBytes →
            (PollReadyOptIkResultOwn m.Block x8 res ∗ ptsTo (x0 + 16#64) .full [1#8] ∗
              m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) ∗ Fbase) ⊢ postFn x8 [x0] :=
          hFbase_eq ▸ hPostClose
        cases hget : dirGetOpt tree.entries identitiesDirBytes chPeers nameBytes with
        | none =>
          have heval : evalPeerIdentity tree.entries chPeers nameBytes = none := by rw [evalPeerIdentity_eq, hget]
          dsimp only [ResultNeg2AnyErrOwn]
          sep_rw [headRelocatable_speAnyOwn m.Block (ab 0 + 16#64) hab16_48]
          simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
          refine sepExists_elim fun w0 => sepExists_elim fun bsTail => sepExists_elim fun Hspe => ?_
          refine pure_sepConj_elim_left fun ⟨hw0_ne, htail_len, hrec_spe⟩ => ?_
          rw [show (ab 0 + 16#64) + 8#64 = ab 0 + 24#64 from BitVec.add_assoc (ab 0) 16#64 8#64,
              StoresSessionPreKey2.ptsTo_split40 (ab 0 + 24#64) htail_len,
              show (ab 0 + 24#64) + 8#64 = ab 0 + 32#64 from BitVec.add_assoc (ab 0) 24#64 8#64,
              show (ab 0 + 24#64) + 16#64 = ab 0 + 40#64 from BitVec.add_assoc (ab 0) 24#64 16#64,
              show (ab 0 + 24#64) + 24#64 = ab 0 + 48#64 from BitVec.add_assoc (ab 0) 24#64 24#64]
          prog_steps_block
          have hw0_br : (w0 + 2#64 != 0#64) = true := by
            by_contra h; exact cmn_neg2_ne hw0_ne (by simpa [bne] using h)
          rw [hw0_br]; simp only [↓reduceIte]
          prog_steps_block
          dsimp only [Val.encodeLE, Val.asInt]
          have hhi_err : (ptsToU64 (ab 0 + 16#64) .full w0 ∗
              ptsToU64 (ab 0 + 24#64) .full (word64OfBytesLE bsTail 0) ∗
              ptsToU64 (ab 0 + 32#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
              ptsToU64 (ab 0 + 40#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
              ptsToU128 (ab 0 + 48#64) .full (word128OfBytesLE (bsTail.drop 24) 0)) ⊢
              |==> ptsToUninit (ab 0 + 16#64) 48 := by
            have h := bupd_reclaim_u64_tail40 (ab 0 + 16#64) w0 bsTail htail_len
            rw [show (ab 0 + 16#64) + 8#64 = ab 0 + 24#64 from BitVec.add_assoc (ab 0) 16#64 8#64,
                show (ab 0 + 16#64) + 16#64 = ab 0 + 32#64 from BitVec.add_assoc (ab 0) 16#64 16#64,
                show (ab 0 + 16#64) + 24#64 = ab 0 + 40#64 from BitVec.add_assoc (ab 0) 16#64 24#64,
                show (ab 0 + 16#64) + 32#64 = ab 0 + 48#64 from BitVec.add_assoc (ab 0) 16#64 32#64] at h
            exact h
          rw [← hFx8_eq]; dsimp only [Fx8_def]
          have hq128 : ptsTo (ab 0) .full (leBytes128 (word128OfBytesLE (bsTail.drop 24) 0)) =
              ptsToU128 (ab 0) .full (word128OfBytesLE (bsTail.drop 24) 0) := rfl
          rw [hq128]
          refine Entails.trans ?_ (getId_b10_ret progOp extOp ab x0 x8 w0
            (word64OfBytesLE (bsTail.drop 8) 0) (word64OfBytesLE (bsTail.drop 16) 0)
            (BitVec.zeroExtend 64 (BitVec.truncate 32 (word64OfBytesLE bsTail 0)))
            (word64OfBytesLE bsTail 0 >>> 8) (bsTail.drop 24) _
            (Hspe ∗ m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) ∗ Fbase)
            (postFn x8 [x0]) hab0_bnd (by simp [htail_len]) hhi_err ?_)
          · sep_cancel
          · rw [bfi64_preserve_word]
            sep_rw [Entails.of_eq (reassemble_spe40_q0 x8 htail_len)]
            have hspe_x8 : (ptsToU64 x8 .full w0 ∗ ptsTo (x8 + 8#64) .full bsTail ∗ Hspe) ⊢
                PollReadyOptIkResultOwn m.Block x8 none := by
              unfold PollReadyOptIkResultOwn ResultNeg2AnyErrOwn; exact hrec_spe x8 hsret
            sep_rw [hspe_x8]
            refine Entails.trans ?_ (hPostClose' none heval.symm)
            sep_cancel
        | some bs =>
          dsimp only [ResultNeg2AnyErrOwn]
          have hlen_fc : bs.length ≤ FILE_CAP := dirGetOpt_length_le_file_cap hvread hget
          simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
          refine sepExists_elim fun pad16 => pure_sepConj_elim_left fun ⟨_, _, hpad16⟩ => ?_
          rw [show (ab 0 + 16#64) + BitVec.ofNat 64 (8 + 24) = ab 0 + 48#64 from BitVec.add_assoc (ab 0) 16#64 32#64,
              show (ab 0 + 16#64) + 8#64 = ab 0 + 24#64 from BitVec.add_assoc (ab 0) 16#64 8#64]
          unfold RustVecU8Own
          simp only [sepConj_assoc, AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_left]
          refine sepExists_elim fun capB => sepExists_elim fun bufB => ?_
          refine entails_pure_2 fun ⟨_, hleB, h63B, hneB, hbufB⟩ => ?_
          rw [show (ab 0 + 24#64) + 8#64 = ab 0 + 32#64 from BitVec.add_assoc (ab 0) 24#64 8#64,
              show (ab 0 + 24#64) + 16#64 = ab 0 + 40#64 from BitVec.add_assoc (ab 0) 24#64 16#64]
          have hhi_vec : (ptsToU64 (ab 0 + 16#64) .full resultOkNeg2Word ∗
              ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 capB) ∗
              ptsToU64 (ab 0 + 32#64) .full bufB ∗
              ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 bs.length) ∗
              ptsTo (ab 0 + 48#64) .full pad16) ⊢ |==> ptsToUninit (ab 0 + 16#64) 48 := by
            have h := bupd_reclaim_u64x4_pad16 (ab 0 + 16#64) resultOkNeg2Word (BitVec.ofNat 64 capB)
              bufB (BitVec.ofNat 64 bs.length) pad16 hpad16
            rw [show (ab 0 + 16#64) + 8#64 = ab 0 + 24#64 from BitVec.add_assoc (ab 0) 16#64 8#64,
                show (ab 0 + 16#64) + 16#64 = ab 0 + 32#64 from BitVec.add_assoc (ab 0) 16#64 16#64,
                show (ab 0 + 16#64) + 24#64 = ab 0 + 40#64 from BitVec.add_assoc (ab 0) 16#64 24#64,
                show (ab 0 + 16#64) + 32#64 = ab 0 + 48#64 from BitVec.add_assoc (ab 0) 16#64 32#64] at h
            exact h
          dsimp only [resultOkNeg2Word] at hhi_vec ⊢
          prog_steps_block
          simp only [show (18446744073709551614#64 + 2#64 != 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          cases bs with
          | nil =>
            have heval : evalPeerIdentity tree.entries chPeers nameBytes = some none := by rw [evalPeerIdentity_eq, hget]
            simp only [List.length_nil] at hleB hlen_fc hbufB hhi_vec ⊢
            simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
            prog_steps_block
            rename_i v1 hv1 v2 hv2
            rcases v1 with ⟨_, g1⟩ | _ | _ <;> cases hv1
            rcases v2 with ⟨_, g2⟩ | _ | _ <;> cases hv2
            have hu16_128 : ptsTo (ab 0) .full u16 = ptsToU128 (ab 0) .full (word128OfBytesLE u16 0) := by
              unfold ptsToU128; rw [leBytes128_word128_exact hu16]
            by_cases hc0 : capB = 0
            · subst hc0
              simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
              prog_steps_block
              rw [← hFx8_eq, hu16_128]; dsimp only [Fx8_def]
              refine Entails.trans ?_ (getId_b10_ret progOp extOp ab x0 x8 resultOkNeg2Word
                g2 0#64 0#64 g1 u16 _
                (m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) ∗ Fbase)
                (postFn x8 [x0]) hab0_bnd hu16 hhi_vec ?_)
              · sep_cancel
              · rw [leBytes128_word128_exact hu16]
                sep_rw [pack_opt_ik_none m.Block x8 g1 g2 0#64 hsret hu16]
                refine Entails.trans ?_ (hPostClose' (some none) heval.symm)
                sep_cancel
            · simp only [hc0, ↓reduceIte]
              have hcap_ne : (BitVec.ofNat 64 capB == 0#64) = false :=
                Bool.eq_false_iff.mpr fun h => hc0 ((ofNat64_eq_zero_iff (n := capB) (by omega)).mp h)
              rw [hcap_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
              prog_steps_block
              have hbuf_uninit := bupd_reclaim_vec_buf bufB [] capB hleB h63B
              refine wpProgOps_call_ext_gpr0_bupd (P := progOp) (ext := extOp) (nArgs := 3)
                (preFn := deallocPre (bufB, capB, physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS))
                (postFn := deallocPost (bufB, capB, physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS))
                (xs := [bufB, BitVec.ofNat 64 capB, 1#64])
                (F := ptsToU64 (ab 0 + 16#64) .full 18446744073709551614#64 ∗
                  ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 capB) ∗
                  ptsToU64 (ab 0 + 32#64) .full bufB ∗ ptsToU64 (ab 0 + 40#64) .full 0#64 ∗
                  ptsTo (ab 0 + 48#64) .full pad16 ∗ ptsTo (ab 0) .full u16 ∗ Fx8 ∗ Fbase)
                hProg2 (hExtFree bufB capB) rfl rfl ?_ ?_
              · dsimp only [deallocPre]
                refine Entails.trans ?_ (AtomSep.bupd_mono (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hneB⟩ Entails.rfl)))
                refine Entails.trans (by sep_perm : _ ⊢ (ptsTo bufB .full [] ∗ ptsToUninit (bufB + BitVec.ofNat 64 0) (capB - 0)) ∗ _) ?_
                refine Entails.trans (sepConj_mono_left _ hbuf_uninit) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_cancel)))
              · dsimp only [deallocPost]
                prog_steps_block
                rw [← hFx8_eq, hu16_128]; dsimp only [Fx8_def]
                refine Entails.trans ?_ (getId_b10_ret progOp extOp ab x0 x8 resultOkNeg2Word
                  g2 0#64 0#64 g1 u16 _
                  (m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) ∗ Fbase)
                  (postFn x8 [x0]) hab0_bnd hu16 hhi_vec ?_)
                · sep_cancel
                · rw [leBytes128_word128_exact hu16]
                  sep_rw [pack_opt_ik_none m.Block x8 g1 g2 0#64 hsret hu16]
                  refine Entails.trans ?_ (hPostClose' (some none) heval.symm)
                  sep_cancel
          | cons b0 bs' =>
            set bs1 := b0 :: bs' with hbs1_def
            have hbs1_ne : bs1.length ≠ 0 := by simp [bs1]
            have hcap_ne0 : capB ≠ 0 := by omega
            simp only [hcap_ne0, ↓reduceIte]
            have hlen_ne : (BitVec.ofNat 64 bs1.length == 0#64) = false :=
              Bool.eq_false_iff.mpr fun h => hbs1_ne ((ofNat64_eq_zero_iff (n := bs1.length) (by omega)).mp h)
            rw [hlen_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
            prog_steps_block
            let Fdec : SepProp :=
              ptsToUninit (bufB + BitVec.ofNat 64 bs1.length) (capB - bs1.length) ∗ m.Block bufB capB ∗
              ptsTo (ab 0) .full u16 ∗
              m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) ∗ Fx8 ∗ Fbase
            refine wpProgOps_call_ext_sret_bupd (P := progOp) (ext := extOp) (nArgs := 2)
              (preFn := decodePre (ab 0 + 16#64, bufB, bs1))
              (postFn := decodePost (ab 0 + 16#64, bufB, bs1))
              (sretPtr := ab 0 + 16#64) (xs := [bufB, BitVec.ofNat 64 bs1.length]) (F := Fdec)
              hProg1 (hExtDec bufB bs1) rfl rfl ?_ ?_
            · dsimp only [decodePre, Fdec]
              refine Entails.trans ?_ (AtomSep.bupd_mono (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, by omega, hab16_48, by omega⟩ Entails.rfl)))
              refine Entails.trans (by dsimp only [Fdec]; sep_perm : _ ⊢ (ptsToU64 (ab 0 + 16#64) .full 18446744073709551614#64 ∗
                ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 capB) ∗ ptsToU64 (ab 0 + 32#64) .full bufB ∗
                ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 bs1.length) ∗ ptsTo (ab 0 + 48#64) .full pad16) ∗
                (ptsTo bufB .full bs1 ∗ Fdec)) ?_
              refine Entails.trans (sepConj_mono_left _ hhi_vec) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by dsimp only [Fdec]; sep_cancel)))
            · dsimp only [decodePost, Fdec]
              have hcap_ne : (BitVec.ofNat 64 capB == 0#64) = false :=
                Bool.eq_false_iff.mpr fun h => hcap_ne0 ((ofNat64_eq_zero_iff (n := capB) (by omega)).mp h)
              have hcap_ne' : (BitVec.ofNat 64 capB != 0#64) = true := by simp [bne, hcap_ne]
              have hbuf_uninit := bupd_reclaim_vec_buf bufB bs1 capB hleB h63B
              cases hdec : decodeIdentityKey bs1 with
              | error e =>
                have heval : evalPeerIdentity tree.entries chPeers nameBytes = none := by
                  rw [evalPeerIdentity_eq, hget]
                  change (decodeIdentityKey (b0 :: bs')).toOption.map some = none
                  rw [hbs1_def] at hdec; rw [hdec]; rfl
                dsimp only [ResultNeg2Own]
                sep_rw [speOwn_to_any (block := m.Block) (err := e)]
                sep_rw [headRelocatable_speAnyOwn m.Block (ab 0 + 16#64) hab16_48]
                rw [AtomSep.sepConj_comm (ptsTo bufB .full bs1)]
                simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
                refine sepExists_elim fun w0 => sepExists_elim fun bsTail => sepExists_elim fun Hspe => ?_
                refine pure_sepConj_elim_left fun ⟨hw0_ne, htail_len, hrec_spe⟩ => ?_
                rw [show (ab 0 + 16#64) + 8#64 = ab 0 + 24#64 from BitVec.add_assoc (ab 0) 16#64 8#64,
                    StoresSessionPreKey2.ptsTo_split40 (ab 0 + 24#64) htail_len,
                    show (ab 0 + 24#64) + 8#64 = ab 0 + 32#64 from BitVec.add_assoc (ab 0) 24#64 8#64,
                    show (ab 0 + 24#64) + 16#64 = ab 0 + 40#64 from BitVec.add_assoc (ab 0) 24#64 16#64,
                    show (ab 0 + 24#64) + 24#64 = ab 0 + 48#64 from BitVec.add_assoc (ab 0) 24#64 24#64]
                prog_steps_block
                have hw0_br : (w0 + 2#64 != 0#64) = true := by
                  by_contra h; exact cmn_neg2_ne hw0_ne (by simpa [bne] using h)
                rw [hw0_br]; simp only [↓reduceIte]
                prog_steps_block
                dsimp only [Val.encodeLE, Val.asInt]
                rw [hcap_ne']; simp only [↓reduceIte]
                prog_steps_block
                have hhi_err : (ptsToU64 (ab 0 + 16#64) .full w0 ∗
                    ptsToU64 (ab 0 + 24#64) .full (word64OfBytesLE bsTail 0) ∗
                    ptsToU64 (ab 0 + 32#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
                    ptsToU64 (ab 0 + 40#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
                    ptsToU128 (ab 0 + 48#64) .full (word128OfBytesLE (bsTail.drop 24) 0)) ⊢
                    |==> ptsToUninit (ab 0 + 16#64) 48 := by
                  have h := bupd_reclaim_u64_tail40 (ab 0 + 16#64) w0 bsTail htail_len
                  rw [show (ab 0 + 16#64) + 8#64 = ab 0 + 24#64 from BitVec.add_assoc (ab 0) 16#64 8#64,
                      show (ab 0 + 16#64) + 16#64 = ab 0 + 32#64 from BitVec.add_assoc (ab 0) 16#64 16#64,
                      show (ab 0 + 16#64) + 24#64 = ab 0 + 40#64 from BitVec.add_assoc (ab 0) 16#64 24#64,
                      show (ab 0 + 16#64) + 32#64 = ab 0 + 48#64 from BitVec.add_assoc (ab 0) 16#64 32#64] at h
                  exact h
                refine wpProgOps_call_ext_gpr0_bupd (P := progOp) (ext := extOp) (nArgs := 3)
                  (preFn := deallocPre (bufB, capB, physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS))
                  (postFn := deallocPost (bufB, capB, physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS))
                  (xs := [bufB, BitVec.ofNat 64 capB, 1#64])
                  (F := Hspe ∗ ptsTo (ab 0) .full (leBytes128 (word128OfBytesLE (bsTail.drop 24) 0)) ∗
                    ptsToU64 (ab 0 + 16#64) .full w0 ∗
                    ptsToU64 (ab 0 + 24#64) .full (word64OfBytesLE bsTail 0) ∗
                    ptsToU64 (ab 0 + 32#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
                    ptsToU64 (ab 0 + 40#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
                    ptsToU128 (ab 0 + 48#64) .full (word128OfBytesLE (bsTail.drop 24) 0) ∗ Fx8 ∗ Fbase)
                  hProg2 (hExtFree bufB capB) rfl rfl ?_ ?_
                · dsimp only [deallocPre]
                  refine Entails.trans ?_ (AtomSep.bupd_mono (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hneB⟩ Entails.rfl)))
                  refine Entails.trans (by sep_perm : _ ⊢ (ptsTo bufB .full bs1 ∗ ptsToUninit (bufB + BitVec.ofNat 64 bs1.length) (capB - bs1.length)) ∗ _) ?_
                  refine Entails.trans (sepConj_mono_left _ hbuf_uninit) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_cancel)))
                · dsimp only [deallocPost]
                  prog_steps_block
                  rw [← hFx8_eq]; dsimp only [Fx8_def]
                  have hq128 : ptsTo (ab 0) .full (leBytes128 (word128OfBytesLE (bsTail.drop 24) 0)) =
                      ptsToU128 (ab 0) .full (word128OfBytesLE (bsTail.drop 24) 0) := rfl
                  rw [hq128]
                  refine Entails.trans ?_ (getId_b10_ret progOp extOp ab x0 x8 w0
                    (word64OfBytesLE (bsTail.drop 8) 0) (word64OfBytesLE (bsTail.drop 16) 0)
                    (word64OfBytesLE bsTail 0) (word64OfBytesLE bsTail 0 >>> 8) (bsTail.drop 24) _
                    (Hspe ∗ m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) ∗ Fbase)
                    (postFn x8 [x0]) hab0_bnd (by simp [htail_len]) hhi_err ?_)
                  · sep_cancel
                  · rw [bfi64_preserve_word_full]
                    sep_rw [Entails.of_eq (reassemble_spe40_q0 x8 htail_len)]
                    have hspe_x8 : (ptsToU64 x8 .full w0 ∗ ptsTo (x8 + 8#64) .full bsTail ∗ Hspe) ⊢
                        PollReadyOptIkResultOwn m.Block x8 none := by
                      unfold PollReadyOptIkResultOwn ResultNeg2AnyErrOwn; exact hrec_spe x8 hsret
                    sep_rw [hspe_x8]
                    refine Entails.trans ?_ (hPostClose' none heval.symm)
                    sep_cancel
              | ok ik =>
                have heval : evalPeerIdentity tree.entries chPeers nameBytes = some (some ik) := by
                  rw [evalPeerIdentity_eq, hget]
                  change (decodeIdentityKey (b0 :: bs')).toOption.map some = some (some ik)
                  rw [hbs1_def] at hdec; rw [hdec]; rfl
                dsimp only [ResultNeg2Own]
                rw [AtomSep.sepConj_comm (ptsTo bufB .full bs1)]
                simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
                refine sepExists_elim fun pad8 => pure_sepConj_elim_left fun ⟨_, _, hpad8⟩ => ?_
                rw [show (ab 0 + 16#64) + BitVec.ofNat 64 (8 + 32) = ab 0 + 56#64 from BitVec.add_assoc (ab 0) 16#64 40#64,
                    show (ab 0 + 16#64) + 8#64 = ab 0 + 24#64 from BitVec.add_assoc (ab 0) 16#64 8#64]
                unfold IdentityKeyAt PublicKeyAt
                simp only [sepConj_assoc]
                refine entails_pure_2 fun _ => ?_
                set pkBs := ik.publicKey.bytes.toList with hpk_def
                have hpk_len : pkBs.length = 32 := by simp [pkBs]
                rw [ptsTo_split32_pk (ab 0 + 24#64) hpk_len,
                    show (ab 0 + 24#64) + 4#64 = ab 0 + 28#64 from BitVec.add_assoc (ab 0) 24#64 4#64,
                    show (ab 0 + 24#64) + 6#64 = ab 0 + 30#64 from BitVec.add_assoc (ab 0) 24#64 6#64,
                    show (ab 0 + 24#64) + 7#64 = ab 0 + 31#64 from BitVec.add_assoc (ab 0) 24#64 7#64,
                    show (ab 0 + 24#64) + 15#64 = ab 0 + 39#64 from BitVec.add_assoc (ab 0) 24#64 15#64,
                    show (ab 0 + 24#64) + 23#64 = ab 0 + 47#64 from BitVec.add_assoc (ab 0) 24#64 23#64,
                    show (ab 0 + 24#64) + 31#64 = ab 0 + 55#64 from BitVec.add_assoc (ab 0) 24#64 31#64,
                    ptsTo_split16_8_1_7 (ab 0) hu16]
                dsimp only [resultOkNeg2Word]
                prog_steps_block
                simp only [show (18446744073709551614#64 + 2#64 != 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
                prog_steps_block
                dsimp only [Val.encodeLE, Val.asInt]
                simp only [↓reduceDIte]
                rw [hcap_ne']; simp only [↓reduceIte]
                prog_steps_block
                have hhi_ok : (ptsToU64 (ab 0 + 16#64) .full 18446744073709551614#64 ∗
                    ptsToU32 (ab 0 + 24#64) .full (word32OfBytesLE (readSlice pkBs 0 4) 0) ∗
                    ptsToU16 (ab 0 + 28#64) .full (word16OfBytesLE (readSlice pkBs 4 2) 0) ∗
                    ptsToU8 (ab 0 + 30#64) .full ((readSlice pkBs 6 1).getD 0 0#8) ∗
                    ptsToU64 (ab 0 + 31#64) .full (word64OfBytesLE (readSlice pkBs 7 8) 0) ∗
                    ptsToU64 (ab 0 + 39#64) .full (word64OfBytesLE (readSlice pkBs 15 8) 0) ∗
                    ptsToU64 (ab 0 + 47#64) .full (word64OfBytesLE (readSlice pkBs 23 8) 0) ∗
                    ptsToU8 (ab 0 + 55#64) .full ((readSlice pkBs 31 1).getD 0 0#8) ∗
                    ptsTo (ab 0 + 56#64) .full pad8) ⊢ |==> ptsToUninit (ab 0 + 16#64) 48 := by
                  have hpk_re := (ptsTo_split32_pk (ab 0 + 24#64) hpk_len).symm
                  rw [show (ab 0 + 24#64) + 4#64 = ab 0 + 28#64 from BitVec.add_assoc (ab 0) 24#64 4#64,
                      show (ab 0 + 24#64) + 6#64 = ab 0 + 30#64 from BitVec.add_assoc (ab 0) 24#64 6#64,
                      show (ab 0 + 24#64) + 7#64 = ab 0 + 31#64 from BitVec.add_assoc (ab 0) 24#64 7#64,
                      show (ab 0 + 24#64) + 15#64 = ab 0 + 39#64 from BitVec.add_assoc (ab 0) 24#64 15#64,
                      show (ab 0 + 24#64) + 23#64 = ab 0 + 47#64 from BitVec.add_assoc (ab 0) 24#64 23#64,
                      show (ab 0 + 24#64) + 31#64 = ab 0 + 55#64 from BitVec.add_assoc (ab 0) 24#64 31#64] at hpk_re
                  have h1 : ptsToU64 (ab 0 + 16#64) .full 18446744073709551614#64 ⊢ |==> ptsToUninit (ab 0 + 16#64) 8 :=
                    @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (ab 0 + 16#64) _
                  have h2 : ptsTo (ab 0 + 24#64) .full pkBs ⊢ |==> ptsToUninit (ab 0 + 24#64) 32 := by
                    simpa [hpk_len] using (@AtomSep.IPM.ptsTo_to_uninit SepProp _ (ab 0 + 24#64) pkBs)
                  have h3 : ptsTo (ab 0 + 56#64) .full pad8 ⊢ |==> ptsToUninit (ab 0 + 56#64) 8 := by
                    simpa [hpad8] using (@AtomSep.IPM.ptsTo_to_uninit SepProp _ (ab 0 + 56#64) pad8)
                  refine Entails.trans (by rw [← hpk_re]; sep_perm : _ ⊢
                    ptsToU64 (ab 0 + 16#64) .full 18446744073709551614#64 ∗
                    (ptsTo (ab 0 + 24#64) .full pkBs ∗ ptsTo (ab 0 + 56#64) .full pad8)) ?_
                  refine Entails.trans (sepConj_bupd_pair h1 (sepConj_bupd_pair h2 h3)) (AtomSep.bupd_mono ?_)
                  have e1 := ptsToUninit_add (addr := ab 0 + 24#64) (m := 32) (n := 8) (by decide)
                  rw [show (ab 0 + 24#64) + BitVec.ofNat 64 32 = ab 0 + 56#64 from BitVec.add_assoc (ab 0) 24#64 32#64] at e1
                  have e2 := ptsToUninit_add (addr := ab 0 + 16#64) (m := 8) (n := 40) (by decide)
                  rw [show (ab 0 + 16#64) + BitVec.ofNat 64 8 = ab 0 + 24#64 from BitVec.add_assoc (ab 0) 16#64 8#64] at e2
                  rw [← e1, ← e2]; exact Entails.rfl
                let sp0 := leBytes64 (word64OfBytesLE (readSlice pkBs 23 8) 0) ++ [(readSlice pkBs 31 1).getD 0 0#8] ++ u16.drop 9
                have hsp0_len : sp0.length = 16 := by simp [sp0, hu16]
                have hsp0_join : (ptsTo (ab 0) .full (leBytes64 (word64OfBytesLE (readSlice pkBs 23 8) 0)) ∗
                    ptsTo (ab 0 + 8#64) .full [(readSlice pkBs 31 1).getD 0 0#8] ∗
                    ptsTo (ab 0 + 9#64) .full (u16.drop 9)) =
                    ptsToU128 (ab 0) .full (word128OfBytesLE sp0 0) := by
                  unfold ptsToU128
                  rw [leBytes128_word128_exact hsp0_len]
                  dsimp only [sp0]; rw [List.append_assoc]
                  rw [ptsTo_append (by simp [hu16]), show (leBytes64 _).length = 8 from rfl,
                      ptsTo_append (by simp [hu16]), List.length_singleton,
                      show (ab 0 + BitVec.ofNat 64 8) + BitVec.ofNat 64 1 = ab 0 + 9#64 from BitVec.add_assoc (ab 0) 8#64 1#64]
                refine wpProgOps_call_ext_gpr0_bupd (P := progOp) (ext := extOp) (nArgs := 3)
                  (preFn := deallocPre (bufB, capB, physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS))
                  (postFn := deallocPost (bufB, capB, physAvail - DIR_GET_PHYS, slotsAvail - DIR_GET_SLOTS))
                  (xs := [bufB, BitVec.ofNat 64 capB, 1#64])
                  (F := ptsToU128 (ab 0) .full (word128OfBytesLE sp0 0) ∗
                    (ptsToU64 (ab 0 + 16#64) .full 18446744073709551614#64 ∗
                      ptsToU32 (ab 0 + 24#64) .full (word32OfBytesLE (readSlice pkBs 0 4) 0) ∗
                      ptsToU16 (ab 0 + 28#64) .full (word16OfBytesLE (readSlice pkBs 4 2) 0) ∗
                      ptsToU8 (ab 0 + 30#64) .full ((readSlice pkBs 6 1).getD 0 0#8) ∗
                      ptsToU64 (ab 0 + 31#64) .full (word64OfBytesLE (readSlice pkBs 7 8) 0) ∗
                      ptsToU64 (ab 0 + 39#64) .full (word64OfBytesLE (readSlice pkBs 15 8) 0) ∗
                      ptsToU64 (ab 0 + 47#64) .full (word64OfBytesLE (readSlice pkBs 23 8) 0) ∗
                      ptsToU8 (ab 0 + 55#64) .full ((readSlice pkBs 31 1).getD 0 0#8) ∗
                      ptsTo (ab 0 + 56#64) .full pad8) ∗ Fx8 ∗ Fbase)
                  hProg2 (hExtFree bufB capB) rfl rfl ?_ ?_
                · dsimp only [deallocPre]
                  refine Entails.trans ?_ (AtomSep.bupd_mono (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hneB⟩ Entails.rfl)))
                  sep_rw [Entails.of_eq hsp0_join]
                  refine Entails.trans (by sep_perm : _ ⊢ (ptsTo bufB .full bs1 ∗ ptsToUninit (bufB + BitVec.ofNat 64 bs1.length) (capB - bs1.length)) ∗ _) ?_
                  refine Entails.trans (sepConj_mono_left _ hbuf_uninit) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_cancel)))
                · dsimp only [deallocPost]
                  prog_steps_block
                  rw [← hFx8_eq]; dsimp only [Fx8_def]
                  let w10 := BitVec.zeroExtend 64 (word32OfBytesLE (readSlice pkBs 0 4) 0)
                  let w9 := BitVec.zeroExtend 32 (word16OfBytesLE (readSlice pkBs 4 2) 0)
                  let w8 := BitVec.zeroExtend 32 ((readSlice pkBs 6 1).getD 0 0#8)
                  let x26 := w10 ||| (BitVec.zeroExtend 64 (w9 ||| (w8 <<< 16)) <<< 32)
                  refine Entails.trans ?_ (getId_b10_ret progOp extOp ab x0 x8 resultOkNeg2Word
                    (word64OfBytesLE (readSlice pkBs 7 8) 0) (word64OfBytesLE (readSlice pkBs 15 8) 0)
                    1#64 x26 sp0 _
                    (m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) ∗ Fbase)
                    (postFn x8 [x0]) hab0_bnd hsp0_len hhi_ok ?_)
                  · sep_cancel
                  · have hpk_pack := pack_opt_ik_some m.Block x8 ik hsret (by simp [hu16] : (u16.drop 9).length = 7)
                    dsimp only at hpk_pack
                    sep_rw [hpk_pack]
                    refine Entails.trans ?_ (hPostClose' (some (some ik)) heval.symm)
                    sep_cancel
  exact hRes

end LibsignalBinary.Proofs.Cli.StoresIdentity2
