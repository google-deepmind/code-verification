/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a -- proof-setup: allow-public-import
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import ProofLib.Core.V5
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Common.IpmBalance
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `message_decrypt_prekey` Stage A Part 2b (`Cli.HandshakeDecryptPrekeyFront2b`)

ProofLib V5 proof of `get_signed_pre_key` (`b173..b189`, `b198..b199`, `b201..b208`, `b552`),
plus shared `Vec<u8>` / unaligned `KeyPair` copy helpers for Stage A.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b
open scoped LibsignalBinary.Proofs.Common.FastSep

open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64 (
  FsTree leBytes32 leBytes64 word32OfBytesLE word64OfBytesLE word128OfBytesLE
)
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fsTreeOwn
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_right
  sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
  sepImp_intro ptsTo_append ptsTo_nil ptsTo_va_bound
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (AllocaId Val wpOps)
open ProofLib.Arm64.V4 (arm64V4Arch)
open ProofLib.Core.V5 (MidProg progArch)
open ProofLib.Arm64.V5 (aapcs64GprVals)
open GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecomp (
  cliHsMsgDecryptPrekey_hints cliHsMsgDecryptPrekey_l1
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress KeyPair SignalProtocolError)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_f338034f43cf1bed19add95adef97012_88Atom lanon_f338034f43cf1bed19add95adef97012_88AtomId
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word speTagBaseWord
  SignalProtocolErrorAnyOwn SignalProtocolErrorOwn RustBoxSliceOwn RustVecU8Own
  PublicKeyAt PrivateKeyAt KeyPairAt ProtoSessionData SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  decimalBytes SignedPreKeyRecordStructureOwn OptKyberPayloadOwn
  PreKeySignalMessageOwn PollReadyVecResultOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom
  getSignedPreKeyFutVtAtom getKyberPreKeyFutVtAtom
  DynFutureVtableLoaded noopRetSpec
  DirValidRead SpkFileBounded signedPreKeysDirBytes evalGetSignedPreKey
  PollReadySignedPreKeyResultOwn BoxedFuture16IdOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed16SelfTraitSpec boxed16IdTraitSpec boxed24AddrTraitSpec boxed32Ptr3TraitSpec
  getSignedPreKeySpec getKyberPreKeySpec getSignedPreKeyPollSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  curveKeyPairDecode CurveKeyPairSerdeResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (curveKeyPairSerdeFromPubPrivSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.ParseAlloc (strToOwnedSpec)
open LibsignalBinary.Proofs.Cli.HandshakeBase (str_to_owned_hrm_ok)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  relocHead_speAny split_ptsTo_word64 split_ptsTo_word128
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  BoxedFutRawOwn boxedFut16Id_to_raw vt_slot_get_spk vt_slot_get_kpk hrm_ctx_lanon_88
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpEnv MdpHab MdpArgs MdpArgsValid
  mdpMcs mdpSymAddr mdpEnvCtx mdpWpBlock mdpWpOps
  mdpCheckCalleeGpr mdpCheckCalleeSret mdpCheckIndGpr mdpCheckIndSret
  mdpRegsOfGprs mdpRegsOfSret
  mdp_wp_abi_0 mdp_wp_abi_1 mdp_wp_abi_2 mdp_wp_abi_sret
  mdp_wp_ind_0 mdp_wp_ind_1 mdp_wp_ind_2 mdp_wp_ind_sret
  mdp_envs_rhs mdp_wpBlock_elimBupd_of_pures_load
  sepImp_mp_swap ab0_bound ab0_mod8
  u_split u_split_ab split_ptsTo_word32 ptsToU32_pair_u64 forget_ptsTo_len u_reclaim8
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (MdpArgsBlock)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b (u_reclaim4 u_reclaim16)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  HeldCtx MdpPpiEnv MdpPpiFutErrOwn MdpPpiStackErrOwn
  u_reclaim1 split_tail40_words5 spe_withString_sret_wand spe_withString_tail40_words
  mdp_ppi_err_from_b235 mdp_ppi_err_from_b234
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (ctx_dup_proj)

/-! ## 1. Pure & Spatial Helpers (`Vec<u8>`, `OptBlockOwn`, Unaligned `KeyPair`) -/

theorem obtain_bytes7 {bs : List (BitVec 8)} (h : bs.length = 7) :
    ∃ b0 b1 b2 b3 b4 b5 b6, bs = [b0, b1, b2, b3, b4, b5, b6] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | _⟩⟩⟩⟩⟩⟩⟩
    <;> try (exfalso; simp at h; done)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, rfl⟩

private theorem getD_of_drop_cons {bs rest : List (BitVec 8)} {k : Nat} {b d : BitVec 8}
    (h : bs.drop k = b :: rest) : bs.getD k d = b := by
  rw [List.getD_eq_getElem?_getD, show bs[k]? = (bs.drop k)[0]? by simp [List.getElem?_drop], h]; rfl

theorem spe_err_to_any (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (err : SignalProtocolError) :
    SignalProtocolErrorOwn block p .full err ⊢ SignalProtocolErrorAnyOwn block p .full :=
  sepExists_elim fun rv => pure_sepConj_elim_left fun _ => sepExists_intro _ rv

theorem cap64_not_niche {cap : Nat} (h : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap ≠ resultOkNeg2Word ∧ BitVec.ofNat 64 cap ≠ vecNoneNicheWord := by
  dsimp only [resultOkNeg2Word, vecNoneNicheWord]; constructor <;> bv_omega

theorem cap64_zero_iff {cap : Nat} (h : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap = 0#64) ↔ cap = 0 := by
  constructor
  · intro heq; have ht := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht
  · intro rfl; rfl

@[expose] def VecTailOwn (block : BitVec 64 → Nat → SepProp) (bufPtr : BitVec 64)
    (len cap : Nat) : SepProp :=
  if cap = 0 then emp
  else ptsToUninit (bufPtr + BitVec.ofNat 64 len) (cap - len) ∗ block bufPtr cap

@[expose] def OptBlockOwn (block : BitVec 64 → Nat → SepProp) (bufPtr : BitVec 64)
    (cap : Nat) : SepProp :=
  if cap = 0 then emp else ptsToUninit bufPtr cap ∗ block bufPtr cap

theorem unpack_vecU8_full (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    (bs : List (BitVec 8)) :
    RustVecU8Own block hdrPtr .full bs ⊢ ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
      ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗ VecTailOwn block bufPtr bs.length cap := by
  unfold RustVecU8Own VecTailOwn; simp only [↓reduceIte]
  refine sepExists_elim fun cap => sepExists_elim fun bufPtr =>
    pure_sepConj_elim_left fun ⟨_, hle, hc63, hne, hbnd⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hle, hc63, hne, hbnd⟩ ?_
  cases cap with
  | zero =>
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; simp only [↓reduceIte, ptsTo_nil, sepConj_emp]; exact Entails.rfl
  | succ c => simp only [Nat.succ_ne_zero, ↓reduceIte]; sep_perm

theorem forget_vec_to_opt (block : BitVec 64 → Nat → SepProp) (bufPtr : BitVec 64)
    (bs : List (BitVec 8)) (cap : Nat) (hle : bs.length ≤ cap) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsTo bufPtr .full bs ∗ VecTailOwn block bufPtr bs.length cap) ⊢
      |==> OptBlockOwn block bufPtr cap := by
  dsimp only [VecTailOwn, OptBlockOwn]
  cases cap with
  | zero =>
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; simp only [↓reduceIte, ptsTo_nil, sepConj_emp]; exact AtomSep.bupd_intro emp
  | succ c =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    ipm enter as [hbs, [hu, hblk]]
    ipm update hu1 consuming [hbs] by forget_ptsTo_len bufPtr bs bs.length rfl
    have hm : (ptsToUninit bufPtr bs.length ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (c + 1 - bs.length)) =
        ptsToUninit bufPtr (c + 1) := by
      rw [← AtomSep.ptsToUninit_add (by omega), Nat.add_sub_of_le hle]
    ipm have hu_all consuming [hu1, hu] by Entails.of_eq hm
    ipm goal apply by AtomSep.bupd_intro
    ipm frame

theorem rustBoxSlice_ptr_lens (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) :
    RustBoxSliceOwn block ptr dq bs ⊢ ∃ₛ bufPtr : BitVec 64,
      ⌜bufPtr ≠ 0#64⌝ ∗ ptsToU64 ptr dq bufPtr ∗
      (ptsToU64 ptr dq bufPtr -∗ RustBoxSliceOwn block ptr dq bs) := by
  unfold RustBoxSliceOwn
  refine sepExists_elim fun bufPtr => pure_sepConj_elim_left fun ⟨hp16, h63, hne, hbnd⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left hne ?_
  let Extra := ptsToU64 (ptr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
    (if bs.length = 0 then emp else ptsTo bufPtr dq bs ∗ (if dq = .full then block bufPtr bs.length else emp))
  refine Entails.trans (by dsimp only [Extra]; sep_perm : _ ⊢ ptsToU64 ptr dq bufPtr ∗ Extra)
    (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hp16, h63, hne, hbnd⟩ ?_
  dsimp only [Extra]; sep_perm

/-- Splits `(0#8 @ sret) ∗ KeyPairAt (sret + 1)` into 7 aligned/unaligned chunks for the
`b201`, `b219`, and `b193` copies, and folds them back at `dst`. -/
theorem split_kp_sret_1 (sret dst : BitVec 64) (kp : KeyPair) (hdst : dst.toNat + 64 ≤ 2 ^ 64) :
    ∃ a0 a1 a2 a3 a4 a5 a6 : BitVec 8, ∃ qMid0 : BitVec 128, ∃ wMid2 wMid3 : BitVec 64,
    ∃ qMid4 : BitVec 128, ∃ w55 : BitVec 64, ∃ a63 : BitVec 8,
      ((ptsToU8 sret .full 0#8 ∗ KeyPairAt (sret + 1#64) .full kp) ⊢
        ptsTo sret .full [0#8, a0, a1, a2, a3, a4, a5, a6] ∗ ptsToU128 (sret + 8#64) .full qMid0 ∗
        ptsToU64 (sret + 24#64) .full wMid2 ∗ ptsToU64 (sret + 32#64) .full wMid3 ∗
        ptsToU128 (sret + 40#64) .full qMid4 ∗ ptsToU64 (sret + 56#64) .full w55 ∗
        ptsToU8 (sret + 64#64) .full a63) ∧
      ((ptsTo dst .full [a0, a1, a2, a3, a4, a5, a6] ∗ ptsToU128 (dst + 7#64) .full qMid0 ∗
        ptsToU64 (dst + 23#64) .full wMid2 ∗ ptsToU64 (dst + 31#64) .full wMid3 ∗
        ptsToU128 (dst + 39#64) .full qMid4 ∗ ptsToU64 (dst + 55#64) .full w55 ∗
        ptsToU8 (dst + 63#64) .full a63) ⊢
        KeyPairAt dst .full kp) := by
  have hpk32 : kp.publicKey.bytes.toList.length = 32 := kp.publicKey.bytes.2
  have hsk32 : kp.privateKey.bytes.toList.length = 32 := kp.privateKey.bytes.2
  rcases h_pk : kp.publicKey.bytes.toList with
    _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, pkTail25⟩⟩⟩⟩⟩⟩⟩
    <;> try (exfalso; rw [h_pk] at hpk32; simp at hpk32; done)
  have hl25 : pkTail25.length = 25 := by rw [h_pk] at hpk32; simp at hpk32; omega
  let skBs := kp.privateKey.bytes.toList
  let skHead7 := skBs.take 7
  let mid32 := pkTail25 ++ skHead7
  let mid16 := (skBs.drop 7).take 16
  let qMid0 := word128OfBytesLE mid32 0
  let wMid2 := word64OfBytesLE (mid32.drop 16) 0
  let wMid3 := word64OfBytesLE (mid32.drop 24) 0
  let qMid4 := word128OfBytesLE mid16 0
  let w55 := word64OfBytesLE (skBs.drop 23) 0
  let a63 := skBs.getD 31 0#8
  have hl7 : skHead7.length = 7 := by simp [skHead7, skBs, hsk32]
  have hl32 : mid32.length = 32 := by simp [mid32, hl25, hl7]
  have hl16 : mid16.length = 16 := by simp [mid16, skBs, hsk32]
  have hw55 : leBytes64 w55 = (skBs.drop 23).take 8 := by
    simpa only [List.drop_zero] using
      AtomSep.Pure.leBytes64_word64OfBytesLE (xs := skBs.drop 23) (off := 0) (by simp [skBs, hsk32])
  have ha63 : [a63] = skBs.drop 31 := by
    rcases h31 : skBs.drop 31 with _ | ⟨b31, rest⟩
    · exfalso; simpa [skBs, hsk32] using congrArg List.length h31
    have hr0 : rest = [] := by simpa [skBs, hsk32] using congrArg List.length h31
    dsimp only [a63]; rw [getD_of_drop_cons h31, hr0]
  have hsk_eq : skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63] = skBs := by
    rw [hw55, ha63]
    have t3 : (skBs.drop 23).take 8 ++ skBs.drop 31 = skBs.drop 23 := by
      simpa [List.drop_drop] using List.take_append_drop 8 (skBs.drop 23)
    have t2 : mid16 ++ skBs.drop 23 = skBs.drop 7 := by
      simpa [mid16, List.drop_drop] using List.take_append_drop 16 (skBs.drop 7)
    simp only [List.append_assoc, t3, t2, skHead7, List.take_append_drop]
  have hmid32_sp : ∀ p : BitVec 64, ptsTo p .full mid32 =
      (ptsToU128 p .full qMid0 ∗ ptsToU64 (p + 16#64) .full wMid2 ∗ ptsToU64 (p + 24#64) .full wMid3) :=
    fun p => by
      rw [split_ptsTo_word128 p (n := 16) hl32,
          split_ptsTo_word64 (p + 16#64) (n := 8) (by simp [hl32]),
          split_ptsTo_word64 ((p + 16#64) + 8#64) (n := 0) (by simp [hl32]),
          show List.drop 8 (List.drop 8 (List.drop 16 mid32)) = [] by simp [hl32],
          ptsTo_nil, sepConj_emp]
      simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; rfl
  have hmid16_sp : ∀ p : BitVec 64, ptsTo p .full mid16 = ptsToU128 p .full qMid4 := fun p => by
    rw [split_ptsTo_word128 p (n := 0) hl16, show mid16.drop 16 = [] by simp [hl16],
        ptsTo_nil, sepConj_emp]
  refine ⟨a0, a1, a2, a3, a4, a5, a6, qMid0, wMid2, wMid3, qMid4, w55, a63, ?_, ?_⟩
  · dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(sret + 1#64).toNat + 64 ≤ 2 ^ 64⌝ ∗
        (⌜(sret + 1#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ (⌜((sret + 1#64) + 32#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
          (ptsToU8 sret .full 0#8 ∗ ptsTo (sret + 1#64) .full kp.publicKey.bytes.toList ∗
           ptsTo ((sret + 1#64) + 32#64) .full skBs))))
      (pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ =>
        pure_sepConj_elim_left fun _ => ?_)
    change (ptsTo sret .full [0#8] ∗ ptsTo (sret + 1#64) .full kp.publicKey.bytes.toList ∗
        ptsTo ((sret + 1#64) + 32#64) .full skBs) ⊢ _
    rw [h_pk, show (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: pkTail25) =
        [a0, a1, a2, a3, a4, a5, a6] ++ pkTail25 from rfl, ← hsk_eq]
    have j1 := (ptsTo_append (addr := sret + 1#64) (dq := .full)
      (bs1 := [a0, a1, a2, a3, a4, a5, a6] ++ pkTail25)
      (bs2 := skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63]) (by simp [hl25, hl7, hl16])).symm
    rw [show BitVec.ofNat 64 ([a0, a1, a2, a3, a4, a5, a6] ++ pkTail25).length = 32#64 by simp [hl25]] at j1
    have j0 := (ptsTo_append (addr := sret) (dq := .full) (bs1 := [0#8])
      (bs2 := ([a0, a1, a2, a3, a4, a5, a6] ++ pkTail25) ++ (skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63]))
      (by simp [hl25, hl7, hl16])).symm
    rw [show BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length = 1#64 from rfl] at j0
    have hl_eq : [0#8] ++ (([a0, a1, a2, a3, a4, a5, a6] ++ pkTail25) ++
        (skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63])) =
        [0#8, a0, a1, a2, a3, a4, a5, a6] ++ (mid32 ++ (mid16 ++ (leBytes64 w55 ++ [a63]))) := by
      simp [mid32, List.append_assoc]
    have s1 := ptsTo_append (addr := sret) (dq := .full)
      (bs1 := [0#8, a0, a1, a2, a3, a4, a5, a6]) (bs2 := mid32 ++ (mid16 ++ (leBytes64 w55 ++ [a63])))
      (by simp [hl32, hl16])
    have s2 := ptsTo_append (addr := sret + 8#64) (dq := .full)
      (bs1 := mid32) (bs2 := mid16 ++ (leBytes64 w55 ++ [a63])) (by simp [hl32, hl16])
    have s3 := ptsTo_append (addr := sret + 40#64) (dq := .full)
      (bs1 := mid16) (bs2 := leBytes64 w55 ++ [a63]) (by simp [hl16])
    have s4 := ptsTo_append (addr := sret + 56#64) (dq := .full)
      (bs1 := leBytes64 w55) (bs2 := [a63]) (by simp)
    rw [show BitVec.ofNat 64 ([0#8, a0, a1, a2, a3, a4, a5, a6] : List (BitVec 8)).length = 8#64 from rfl] at s1
    rw [show BitVec.ofNat 64 mid32.length = 32#64 by simp [hl32],
        show (sret + 8#64) + 32#64 = sret + 40#64 by bv_omega] at s2
    rw [show BitVec.ofNat 64 mid16.length = 16#64 by simp [hl16],
        show (sret + 40#64) + 16#64 = sret + 56#64 by bv_omega] at s3
    rw [show BitVec.ofNat 64 (leBytes64 w55).length = 8#64 from rfl,
        show (sret + 56#64) + 8#64 = sret + 64#64 by bv_omega] at s4
    rw [j1, j0, hl_eq, s1, s2, s3, s4, hmid32_sp (sret + 8#64), hmid16_sp (sret + 40#64)]
    dsimp only [ptsToU64, ptsToU8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  · have hjm : (ptsToU128 (dst + 7#64) .full qMid0 ∗ ptsToU64 (dst + 23#64) .full wMid2 ∗
        ptsToU64 (dst + 31#64) .full wMid3) = ptsTo (dst + 7#64) .full mid32 := by
      have hm := (hmid32_sp (dst + 7#64)).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm; exact hm
    have hjm4 : ptsToU128 (dst + 39#64) .full qMid4 = ptsTo (dst + 39#64) .full mid16 :=
      (hmid16_sp (dst + 39#64)).symm
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo dst .full [a0, a1, a2, a3, a4, a5, a6] ∗
        (ptsToU128 (dst + 7#64) .full qMid0 ∗ ptsToU64 (dst + 23#64) .full wMid2 ∗
         ptsToU64 (dst + 31#64) .full wMid3) ∗ ptsToU128 (dst + 39#64) .full qMid4 ∗
        ptsToU64 (dst + 55#64) .full w55 ∗ ptsToU8 (dst + 63#64) .full a63) ?_
    rw [hjm, hjm4]; dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt, ptsToU64, ptsToU8]
    rw [pure_eq_emp hdst, pure_eq_emp (by omega : dst.toNat + 32 ≤ 2 ^ 64),
        pure_eq_emp (by bv_omega : (dst + 32#64).toNat + 32 ≤ 2 ^ 64),
        emp_sepConj, emp_sepConj, emp_sepConj]
    have jp0 := (ptsTo_append (addr := dst) (dq := .full)
      (bs1 := [a0, a1, a2, a3, a4, a5, a6]) (bs2 := mid32) (by simp [hl32])).symm
    have sp0 := ptsTo_append (addr := dst) (dq := .full)
      (bs1 := [a0, a1, a2, a3, a4, a5, a6] ++ pkTail25) (bs2 := skHead7) (by simp [hl25, hl7])
    rw [show BitVec.ofNat 64 ([a0, a1, a2, a3, a4, a5, a6] : List (BitVec 8)).length = 7#64 from rfl] at jp0
    rw [show BitVec.ofNat 64 ([a0, a1, a2, a3, a4, a5, a6] ++ pkTail25).length = 32#64 by simp [hl25]] at sp0
    have jp3 := (ptsTo_append (addr := dst + 55#64) (dq := .full)
      (bs1 := leBytes64 w55) (bs2 := [a63]) (by simp)).symm
    have jp2 := (ptsTo_append (addr := dst + 39#64) (dq := .full)
      (bs1 := mid16) (bs2 := leBytes64 w55 ++ [a63]) (by simp [hl16])).symm
    have jp1 := (ptsTo_append (addr := dst + 32#64) (dq := .full)
      (bs1 := skHead7) (bs2 := mid16 ++ (leBytes64 w55 ++ [a63])) (by simp [hl7, hl16])).symm
    rw [show BitVec.ofNat 64 (leBytes64 w55).length = 8#64 from rfl,
        show (dst + 55#64) + 8#64 = dst + 63#64 by bv_omega] at jp3
    rw [show BitVec.ofNat 64 mid16.length = 16#64 by simp [hl16],
        show (dst + 39#64) + 16#64 = dst + 55#64 by bv_omega] at jp2
    rw [show BitVec.ofNat 64 skHead7.length = 7#64 by simp [hl7],
        show (dst + 32#64) + 7#64 = dst + 39#64 by bv_omega] at jp1
    have hpk_list : [a0, a1, a2, a3, a4, a5, a6] ++ mid32 =
        ([a0, a1, a2, a3, a4, a5, a6] ++ pkTail25) ++ skHead7 := by simp [mid32]
    change (ptsTo dst .full [a0, a1, a2, a3, a4, a5, a6] ∗ ptsTo (dst + 7#64) .full mid32 ∗
        ptsTo (dst + 39#64) .full mid16 ∗ ptsTo (dst + 55#64) .full (leBytes64 w55) ∗
        ptsTo (dst + 63#64) .full [a63]) ⊢
      ptsTo dst .full kp.publicKey.bytes.toList ∗ ptsTo (dst + 32#64) .full skBs
    rw [h_pk, ← hsk_eq, ← sepConj_assoc, jp0, hpk_list, sp0]
    simp only [sepConj_assoc]; rw [jp3, jp2, jp1]; simp only [List.append_assoc]; exact Entails.rfl

theorem u_reclaim_keyPair (p : BitVec 64) (kp : KeyPair) :
    KeyPairAt p .full kp ⊢ |==> ptsToUninit p 64 := by
  dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt]
  ipm enter as [pure _, [pure _, hpk], [pure _, hsk]]
  ipm update u1 consuming [hpk] by forget_ptsTo_len p kp.publicKey.bytes.toList 32 kp.publicKey.bytes.2
  ipm update u2 consuming [hsk] by forget_ptsTo_len (p + 32#64) kp.privateKey.bytes.toList 32 kp.privateKey.bytes.2
  have hm : (ptsToUninit p 32 ∗ ptsToUninit (p + 32#64) 32) = ptsToUninit p 64 := by
    exact (AtomSep.ptsToUninit_split p 32 32 (by decide)).symm
  ipm have u64 consuming [u1, u2] by Entails.of_eq hm
  ipm goal apply by AtomSep.bupd_intro
  ipm goal exact u64

theorem split_8_for_w32_4 (p : BitVec 64) (b0 a0 a1 a2 a3 a4 a5 a6 : BitVec 8) :
    ptsTo p .full [b0, a0, a1, a2, a3, a4, a5, a6] =
      (ptsTo p .full [b0, a0, a1, a2] ∗ ptsToU32 (p + 4#64) .full (word32OfBytesLE [a3, a4, a5, a6] 0)) := by
  have hle : leBytes32 (word32OfBytesLE [a3, a4, a5, a6] 0) = [a3, a4, a5, a6] :=
    AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [a3, a4, a5, a6]) (off := 0) (by simp)
  dsimp only [ptsToU32]; rw [hle]
  exact ptsTo_append (addr := p) (dq := .full) (bs1 := [b0, a0, a1, a2]) (bs2 := [a3, a4, a5, a6]) (by simp)

theorem split_8_for_w32_1 (p : BitVec 64) (b0 a0 a1 a2 a3 a4 a5 a6 : BitVec 8) :
    ptsTo p .full [b0, a0, a1, a2, a3, a4, a5, a6] =
      (ptsToU8 p .full b0 ∗ ptsToU32 (p + 1#64) .full (word32OfBytesLE [a0, a1, a2, a3] 0) ∗
       ptsTo (p + 5#64) .full [a4, a5, a6]) := by
  have hle : leBytes32 (word32OfBytesLE [a0, a1, a2, a3] 0) = [a0, a1, a2, a3] :=
    AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [a0, a1, a2, a3]) (off := 0) (by simp)
  dsimp only [ptsToU8, ptsToU32]; rw [hle]
  have h1 := ptsTo_append (addr := p) (dq := .full) (bs1 := [b0]) (bs2 := [a0, a1, a2, a3, a4, a5, a6]) (by simp)
  have h2 := ptsTo_append (addr := p + 1#64) (dq := .full) (bs1 := [a0, a1, a2, a3]) (bs2 := [a4, a5, a6]) (by simp)
  simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append, Nat.reduceAdd,
    BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
  rw [h1, h2]

theorem split_4_to_3_1 (p : BitVec 64) (x0 x1 x2 x3 : BitVec 8) :
    ptsTo p .full (leBytes32 (word32OfBytesLE [x0, x1, x2, x3] 0)) =
      (ptsTo p .full [x0, x1, x2] ∗ ptsToU8 (p + 3#64) .full x3) := by
  have hle : leBytes32 (word32OfBytesLE [x0, x1, x2, x3] 0) = [x0, x1, x2, x3] :=
    AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [x0, x1, x2, x3]) (off := 0) (by simp)
  dsimp only [ptsToU8]; rw [hle]
  exact ptsTo_append (addr := p) (dq := .full) (bs1 := [x0, x1, x2]) (bs2 := [x3]) (by simp)

theorem split_4_to_1_3 (p : BitVec 64) (x0 x1 x2 x3 : BitVec 8) :
    ptsTo p .full (leBytes32 (word32OfBytesLE [x0, x1, x2, x3] 0)) =
      (ptsToU8 p .full x0 ∗ ptsTo (p + 1#64) .full [x1, x2, x3]) := by
  have hle : leBytes32 (word32OfBytesLE [x0, x1, x2, x3] 0) = [x0, x1, x2, x3] :=
    AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [x0, x1, x2, x3]) (off := 0) (by simp)
  dsimp only [ptsToU8]; rw [hle]
  exact ptsTo_append (addr := p) (dq := .full) (bs1 := [x0]) (bs2 := [x1, x2, x3]) (by simp)

theorem join_3_4_to_7 (p : BitVec 64) (a0 a1 a2 a3 a4 a5 a6 : BitVec 8) :
    (ptsTo p .full [a0, a1, a2] ∗
     ptsTo (p + 3#64) .full (leBytes32 (word32OfBytesLE [a3, a4, a5, a6] 0))) =
      ptsTo p .full [a0, a1, a2, a3, a4, a5, a6] := by
  have hle : leBytes32 (word32OfBytesLE [a3, a4, a5, a6] 0) = [a3, a4, a5, a6] :=
    AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [a3, a4, a5, a6]) (off := 0) (by simp)
  rw [hle]
  exact (ptsTo_append (addr := p) (dq := .full) (bs1 := [a0, a1, a2]) (bs2 := [a3, a4, a5, a6]) (by simp)).symm

theorem heldCtx_proj {ctx A : SepProp} [SepPersistent ctx] (h : ctx ⊢ A) :
    HeldCtx ctx ⊢ HeldCtx ctx ∗ A := by
  unfold HeldCtx; exact ctx_dup_proj h

local instance instMdpElimBupdWpOpsStore {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {w : ProofLib.V4.MemW} {addrVar valVar : ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List ProofLib.V4.Val} {k : List ProofLib.V4.Val → SepProp} :
    AtomSep.IPM.ElimBupd
      (ProofLib.V4.wpOps
        (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased ProofLib.Core.V5.MidProg.empty
          (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.store w addrVar valVar :: rest) env k) :=
  ProofLib.Arm64.V5.instElimBupdArm64WpOpsStore ProofLib.Core.V5.MidProg.empty
    (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } ab (fun o _ => onExit o)
    w addrVar valVar rest env k

private theorem uninit_merge_0 (p : BitVec 64) (m n k : Nat)
    (h : m + n = k := by decide) (hbnd : k ≤ 2 ^ 64 := by decide) :
    (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) = ptsToUninit p k := by
  have h0 := uninit_merge_off p 0 m n m k (by omega) h (by omega)
  simpa using h0

set_option hygiene false in
local macro "mdp_ind_id" ccId:num "," nA:num "," nR:num "," hok:term "," spec:ident ","
    "[" preHs:ident,* "]" " by " preTac:tacticSeq : tactic => do
  let lem ← match nR.getNat with
    | 0 => `(term| mdp_wp_ind_0)
    | 1 => `(term| mdp_wp_ind_1)
    | 2 => `(term| mdp_wp_ind_2)
    | _ => Lean.Macro.throwUnsupported
  let xsList ← match nA.getNat with
    | 0 => `(term| [])
    | 1 => `(term| [_])
    | 2 => `(term| [_, _])
    | _ => Lean.Macro.throwUnsupported
  `(tactic| (
    try dsimp only
    refine mdp_envs_rhs
      ($lem (xs := $xsList) $ccId $nA
        (by dsimp [$spec:ident, boxed16IdTraitSpec, boxed16SelfTraitSpec, boxed24AddrTraitSpec, boxed32Ptr3TraitSpec, mdpMcs]; first | omega | (simp only [Nat.max_def]; split <;> omega))
        ($hok) (by rfl) (by decide +kernel) (by rfl) rfl
        (fun _ => by dsimp only [$spec:ident, boxed16IdTraitSpec, boxed16SelfTraitSpec, boxed24AddrTraitSpec, boxed32Ptr3TraitSpec, mdpRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> rfl)
        (fun _ _ => by dsimp only [$spec:ident, boxed16IdTraitSpec, boxed16SelfTraitSpec, boxed24AddrTraitSpec, boxed32Ptr3TraitSpec, mdpRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> rfl)) ?_
    ipm goal split left [$preHs,*]
    · dsimp only [$spec:ident, boxed16IdTraitSpec, boxed16SelfTraitSpec, boxed24AddrTraitSpec, boxed32Ptr3TraitSpec, mdpRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; focus $preTac
    dsimp only [$spec:ident, boxed16IdTraitSpec, boxed16SelfTraitSpec, boxed24AddrTraitSpec, boxed32Ptr3TraitSpec, mdpRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, mdpWpOps]))

private theorem ptsTo_discarded_va_bound {p : BitVec 64} {bs : List (BitVec 8)} (hne : bs ≠ []) :
    ptsTo p .discarded bs ⊢ ⌜p.toNat + bs.length ≤ Arm64.USER_VA_LIMIT⌝ ∗ ptsTo p .discarded bs := by
  ipm enter as h
  ipm have [h1, h2] consuming [h] by AtomSep.pers_dup (P := ptsTo p .discarded bs)
  ipm goal split left [h1]
  · ipm goal apply by ptsTo_va_bound (dq := .discarded) hne
    ipm goal exact h1
  · ipm goal exact h2

private theorem mdpSymAddr_106 (pl : LinkPlacement) :
    mdpSymAddr pl 106 = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_88Atom.id := by
  dsimp only [mdpSymAddr, cliHsMsgDecryptPrekey_hints, List.find?]
  simp only [beq_self_eq_true]
  exact LinkPlacement.resolveTarget_atom_zero pl _

private theorem pksm_borrow_spk_id {block : BitVec 64 → Nat → SepProp}
    (ptr : BitVec 64) (dq : Dfrac) (pm : PreKeySignalMessage)
    (innerAddrs : Option (List (BitVec 8))) :
    PreKeySignalMessageOwn block ptr dq pm innerAddrs ⊢
      ptsToU32 (ptr + 0xec#64) dq pm.signedPreKeyId ∗
      (ptsToU32 (ptr + 0xec#64) dq pm.signedPreKeyId -∗
       PreKeySignalMessageOwn block ptr dq pm innerAddrs) := by
  dsimp only [PreKeySignalMessageOwn]
  refine sepExists_elim fun pad7 => ?_
  refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  sep_perm

private theorem pksm_borrow_kp {block : BitVec 64 → Nat → SepProp}
    (ptr : BitVec 64) (dq : Dfrac) (pm : PreKeySignalMessage)
    (innerAddrs : Option (List (BitVec 8))) :
    PreKeySignalMessageOwn block ptr dq pm innerAddrs ⊢
      OptKyberPayloadOwn block (ptr + 0x90#64) dq pm.kyberPayload ∗
      (OptKyberPayloadOwn block (ptr + 0x90#64) dq pm.kyberPayload -∗
       PreKeySignalMessageOwn block ptr dq pm innerAddrs) := by
  dsimp only [PreKeySignalMessageOwn]
  refine sepExists_elim fun pad7 => ?_
  refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  sep_perm

private theorem signedPreKeyRecord_unpack (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (rec : CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure) :
    SignedPreKeyRecordStructureOwn block p .full rec ⊢
      ∃ₛ (capPub capPriv capSig : Nat) (pubPtr privPtr sigPtr : BitVec 64) (pad4 : List (BitVec 8)),
        ⌜p.toNat + 88 ≤ 2 ^ 64 ∧ pad4.length = 4 ∧
         rec.publicKey.length ≤ capPub ∧ capPub < 2 ^ 63 ∧ pubPtr ≠ 0#64 ∧ pubPtr.toNat + capPub ≤ 2 ^ 64 ∧
         rec.privateKey.length ≤ capPriv ∧ capPriv < 2 ^ 63 ∧ privPtr ≠ 0#64 ∧ privPtr.toNat + capPriv ≤ 2 ^ 64 ∧
         rec.signature.length ≤ capSig ∧ capSig < 2 ^ 63 ∧ sigPtr ≠ 0#64 ∧ sigPtr.toNat + capSig ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 capPub) ∗
        ptsToU64 (p + 8#64) .full pubPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 rec.publicKey.length) ∗
        ptsTo pubPtr .full rec.publicKey ∗ VecTailOwn block pubPtr rec.publicKey.length capPub ∗
        ptsToU64 (p + 24#64) .full (BitVec.ofNat 64 capPriv) ∗
        ptsToU64 (p + 32#64) .full privPtr ∗
        ptsToU64 (p + 40#64) .full (BitVec.ofNat 64 rec.privateKey.length) ∗
        ptsTo privPtr .full rec.privateKey ∗ VecTailOwn block privPtr rec.privateKey.length capPriv ∗
        ptsToU64 (p + 48#64) .full (BitVec.ofNat 64 capSig) ∗
        ptsToU64 (p + 56#64) .full sigPtr ∗
        ptsToU64 (p + 64#64) .full (BitVec.ofNat 64 rec.signature.length) ∗
        ptsTo sigPtr .full rec.signature ∗ VecTailOwn block sigPtr rec.signature.length capSig ∗
        ptsToU64 (p + 72#64) .full rec.timestamp ∗
        ptsToU32 (p + 80#64) .full rec.id ∗
        ptsTo (p + 84#64) .full pad4 := by
  dsimp only [SignedPreKeyRecordStructureOwn]
  ipm enter as ⟨pure pad4, [pure hp, hpub, hpriv, hsig, hts, hid, hpad4]⟩
  ipm have hpub' consuming [hpub] by unpack_vecU8_full block p rec.publicKey
  ipm have ⟨pure capPub, pure pubPtr, pure hp1, hcPub, hpPub, hlPub, hbsPub, htPub⟩ from hyp hpub'
  ipm have hpriv' consuming [hpriv] by unpack_vecU8_full block (p + 24#64) rec.privateKey
  ipm have ⟨pure capPriv, pure privPtr, pure hp2, hcPriv, hpPriv, hlPriv, hbsPriv, htPriv⟩ from hyp hpriv'
  ipm have hsig' consuming [hsig] by unpack_vecU8_full block (p + 48#64) rec.signature
  ipm have ⟨pure capSig, pure sigPtr, pure hp3, hcSig, hpSig, hlSig, hbsSig, htSig⟩ from hyp hsig'
  have ha1 : (p + 24#64) + 8#64 = p + 32#64 := by bv_omega
  have ha2 : (p + 24#64) + 16#64 = p + 40#64 := by bv_omega
  have ha3 : (p + 48#64) + 8#64 = p + 56#64 := by bv_omega
  have ha4 : (p + 48#64) + 16#64 = p + 64#64 := by bv_omega
  ipm have hpPriv consuming [hpPriv] by Entails.of_eq (congrArg (fun q => ptsToU64 q .full privPtr) ha1)
  ipm have hlPriv consuming [hlPriv] by Entails.of_eq (congrArg (fun q => ptsToU64 q .full _) ha2)
  ipm have hpSig consuming [hpSig] by Entails.of_eq (congrArg (fun q => ptsToU64 q .full sigPtr) ha3)
  ipm have hlSig consuming [hlSig] by Entails.of_eq (congrArg (fun q => ptsToU64 q .full _) ha4)
  ipm goal exists capPub; ipm goal exists capPriv; ipm goal exists capSig
  ipm goal exists pubPtr; ipm goal exists privPtr; ipm goal exists sigPtr; ipm goal exists pad4
  ipm goal split left []
  · ipm goal pure
    exact ⟨hp.1, hp.2, hp1.1, hp1.2.1, hp1.2.2.1, hp1.2.2.2,
           hp2.1, hp2.2.1, hp2.2.2.1, hp2.2.2.2,
           hp3.1, hp3.2.1, hp3.2.2.1, hp3.2.2.2⟩
  · ipm frame

/-! ## 2. Missing Kyber Payload String Error Bridge (`b552 -> b234`) -/

private theorem mdp_err_str_b552 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) {pa sa : Nat} {wB0 wD0 : BitVec 64}
    {prev : List (List (BitVec 8))} {curr : Option ProtoSessionData}
    {ourSpkKp : KeyPair}
    (ha : MdpArgsValid a) (hpa : mallocPhysCost 21 ≤ pa) (hsa : mallocSlotsCost 21 ≤ sa) :
    (ctx ∗
     ptsToUninit a.pollSretPtr 48 ∗
     ptsToUninit a.futPtr 0x70 ∗
     MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
     SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev curr ∗
     ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
     ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
     ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
     MdpPpiEnv pl a ∗
     KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
     ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
     ptsToUninit (a.futPtr + 0x488#64) 0x6a ∗
     ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
     ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
     ptsToUninit (ab 0) 0x90 ∗
     ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
     ptsToUninit (ab 0 + 0x98#64) 0x18 ∗
     ptsToU64 (ab 0 + 0xb0#64) .full wB0 ∗
     ptsToUninit (ab 0 + 0xb8#64) 0x10 ∗
     ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
     ptsToU64 (ab 0 + 0xd0#64) .full wD0 ∗
     ptsToUninit (ab 0 + 0xd8#64) 0xba8 ∗
     m.Heap pa sa ∗
     ((PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
       ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
       ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
       ptsToUninit (ab 0) 3200 ∗
       m.Heap (pa - mallocPhysCost 21) (sa - mallocSlotsCost 21)) -∗ retPost [])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 552
      [.int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64), .int .w64 a.cxPtr,
       .int .w64 (ab 0 + 3216#64), .int .w64 (a.futPtr + 0x4f2#64)] := by
  ipm enter as [hctx, hsret, hf0, hargs, hrec, h250, h2c0, h2c1, henv, hspk, h3d8,
                h488, h4f2, h4f3, hs0, hs90, hs98, hsb0, hsb8, hsc8, hsd0, hsd8, hheap, hret]
  have h88_len : lanon_f338034f43cf1bed19add95adef97012_88Atom.bytes.length = 21 := by decide
  have h88_ne : lanon_f338034f43cf1bed19add95adef97012_88Atom.bytes ≠ [] := by decide
  ipm have [hctx, h88_p] consuming [hctx] by ctx_dup_proj (hrm_ctx_lanon_88 E.hctx)
  ipm have h88_s consuming [h88_p] by Entails.rfl
  ipm have [pure h88_va, h88_s] consuming [h88_s] by ptsTo_discarded_va_bound h88_ne
  have h88_bnd : (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_88Atom.id).toNat +
      lanon_f338034f43cf1bed19add95adef97012_88Atom.bytes.length ≤ 2 ^ 64 := by
    change _ ≤ 2 ^ 48 at h88_va; omega
  ipm have [hud8_318, hu3f0_890] consuming [hsd8] by u_split_ab (ab 0) 0xd8 0x318 0x890 0x3f0
  ipm have [hu3f0_24, hu408_878] consuming [hu3f0_890] by u_split_ab (ab 0) 0x3f0 24 0x878 0x408
  v5_ipm_do (prog_enter; prog_steps)
  have h3f0_24 : (ab 0 + 0x3f0#64).toNat + 24 ≤ 2 ^ 64 := ab0_bound hab (off := 0x3f0) (len := 24) (by omega)
  have hsym106 : (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 }
      (fun o _ => onExit o)).symAddr (mdpEnvCtx pl ctx m pops sops) 106 =
      pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_88Atom.id := mdpSymAddr_106 pl
  mdp_exec 11, 3, 3, 1,
    str_to_owned_hrm_ok m (ab 0 + 0x3f0#64)
      (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_88Atom.id) .discarded
      lanon_f338034f43cf1bed19add95adef97012_88Atom.bytes pa sa
      E.hpl E.hctx E.hs.runtimeCtx E.hm E.hs.runtime,
    strToOwnedSpec, [hu3f0_24, h88_s, hheap] by
    ipm goal split left []
    · ipm goal pure
      refine ⟨rfl, hsym106, by rw [h88_len], h3f0_24, h88_bnd, by omega,
              by rw [h88_len]; decide, by rw [h88_len]; exact hpa, by rw [h88_len]; exact hsa⟩
    · ipm frame
  ipm intro pure _r0; ipm intro hstr_post
  ipm have [hvec, _h88_s, hheap'] from hyp hstr_post
  have hh88 : m.Heap (pa - mallocPhysCost lanon_f338034f43cf1bed19add95adef97012_88Atom.bytes.length)
      (sa - mallocSlotsCost lanon_f338034f43cf1bed19add95adef97012_88Atom.bytes.length) =
      m.Heap (pa - mallocPhysCost 21) (sa - mallocSlotsCost 21) := by rw [h88_len]
  ipm have hheap' consuming [hheap'] by Entails.of_eq hh88
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hfut250_48 : (a.futPtr + 0x250#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  let t16 := leBytes64 3#64 ++ leBytes64 wB0
  have ht16 : t16.length = 16 := by simp [t16]
  ipm have hspe_rel consuming [hvec] by
    spe_withString_sret_wand m.Block (ab 0 + 0x3f0#64) (a.futPtr + 0x250#64) 24
      lanon_f338034f43cf1bed19add95adef97012_88Atom.bytes t16 hfut250_48 (by decide) ht16
  ipm have ⟨pure tw0, pure vt16, pure hvt16, htw0, hvt16_pts, hspe_w⟩ from hyp hspe_rel
  have htw0_eq : ptsToU64 (ab 0 + 0x3f0#64) .full tw0 =
      (ptsToU32 (ab 0 + 0x3f0#64) .full (tw0.truncate 32) ∗
       ptsToU32 (ab 0 + 0x3f4#64) .full ((tw0 >>> 32).truncate 32)) := by
    have h := ptsToU32_pair_u64 (ab 0 + 0x3f0#64) tw0
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h
  have hvt16_eq : ptsTo ((ab 0 + 0x3f0#64) + 8#64) .full vt16 =
      (ptsToU64 (ab 0 + 0x3f8#64) .full (word64OfBytesLE vt16 0) ∗
       ptsToU64 (ab 0 + 0x400#64) .full (word64OfBytesLE (vt16.drop 8) 0)) := by
    rw [show (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64 by bv_omega,
        split_ptsTo_word64 (ab 0 + 0x3f8#64) (n := 8) (by omega),
        show (ab 0 + 0x3f8#64) + 8#64 = ab 0 + 0x400#64 by bv_omega,
        split_ptsTo_word64 (ab 0 + 0x400#64) (n := 0) (by simp [hvt16]),
        show List.drop 8 (List.drop 8 vt16) = [] by simp [hvt16], ptsTo_nil, sepConj_emp]
  ipm have [h3f0_lo, h3f4_hi] consuming [htw0] by Entails.of_eq htw0_eq
  ipm have [h3f8_q, h400_q] consuming [hvt16_pts] by Entails.of_eq hvt16_eq
  v5_ipm_do prog_steps_block
  dsimp only [Val.encodeLE, Val.asInt, Val.as64] at *
  -- Now at b234! Reclaim KeyPairAt at a.futPtr + 0x398 and stack slots!
  let tail40 := leBytes64 tw0 ++ vt16 ++ t16
  have htl40 : tail40.length = 40 := by simp [tail40, hvt16, ht16]
  have htws := spe_withString_tail40_words tw0 3#64 wB0 hvt16
  have htag24 : (9223372036854775814#64 + 18#64 : BitVec 64) = speTagBaseWord + 24#64 := by decide
  rw [htag24]
  have : ∀ args, AtomSep.IPM.ElimBupd
      (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
        { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
        { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 234 args) :=
    fun _ => ⟨ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (fuel := 16) (by decide +kernel)⟩
  ipm update u398_64 consuming [hspk] by u_reclaim_keyPair (a.futPtr + 0x398#64) ourSpkKp
  ipm have u398_60 consuming [u398_64, h3d8] by Entails.of_eq (uninit_merge_off a.futPtr 0x398 64 0x20 0x3d8 0x60)
  ipm update uc8 consuming [hsc8] by u_reclaim8 _ _
  ipm have ub8_18 consuming [hsb8, uc8] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 0x10 8 0xc8 0x18)
  ipm update u3f0 consuming [h3f0_lo] by u_reclaim4 _ _
  ipm update u3f4 consuming [h3f4_hi] by u_reclaim4 _ _
  ipm update u3f8 consuming [h3f8_q] by u_reclaim8 _ _
  ipm update u400 consuming [h400_q] by u_reclaim8 _ _
  ipm have u3f0_8 consuming [u3f0, u3f4] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 4 4 0x3f4 8)
  ipm have u3f0_16 consuming [u3f0_8, u3f8] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 8 8 0x3f8 16)
  ipm have u3f0_24 consuming [u3f0_16, u400] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 16 8 0x400 24)
  ipm have ud8_408 consuming [hud8_318, u3f0_24] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x318 24 0x3f0 0x330)
  ipm have ud8_ba8 consuming [ud8_408, hu408_878] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x330 0x878 0x408 0xba8)
  have hsb0_eq : ptsToU64 (ab 0 + 0xb0#64) .full wB0 =
      ptsToU64 (ab 0 + 0xb0#64) .full (word64OfBytesLE (tail40.drop 32) 0) := by rw [htws.2.2.2.2]
  have hsd0_eq : ptsTo (ab 0 + 0xd0#64) .full (leBytes64 (word64OfBytesLE (vt16.drop 8) 0)) =
      ptsToU64 (ab 0 + 0xd0#64) .full (word64OfBytesLE (tail40.drop 16) 0) := by
    rw [htws.2.2.1]; rfl
  ipm have hsb0' consuming [hsb0] by Entails.of_eq hsb0_eq
  ipm have hsd0' consuming [H] by Entails.of_eq hsd0_eq
  have h234 := mdp_ppi_err_from_b234 E ab retPost tailPost a prev curr
    (pa - mallocPhysCost 21) (sa - mallocSlotsCost 21)
    (speTagBaseWord + 24#64) 3#64 a.cxPtr (ab 0 + 3216#64) 0#64
    (((tw0 >>> 32).truncate 32).zeroExtend 64) ((tw0.truncate 32).zeroExtend 64)
    (word64OfBytesLE vt16 0) (tail40 := tail40)
    ha (by decide) (by decide) htl40
    (by rw [htws.1]; bv_solve) (by rw [htws.1]; bv_solve)
    htws.2.1.symm
    (by rw [htws.2.2.2.1]) (by rw [htws.2.2.2.1]; decide)
  dsimp only [mdpWpBlock] at h234
  ipm goal apply by h234
  ipm goal split left [hctx]; · ipm goal exact hctx
  ipm goal split left [hsret]; · ipm goal exact hsret
  ipm goal split left [hf0, hargs, hrec, h250, h2c0, h2c1, henv, u398_60, h488, h4f2, h4f3]
  · dsimp only [MdpPpiFutErrOwn]; ipm frame
  ipm goal split left [hs0, hs90, hs98, hsb0', ub8_18, hsd0', ud8_ba8]
  · dsimp only [MdpPpiStackErrOwn]; ipm frame
  ipm goal split left [hspe_w]
  · rw [show (a.futPtr + 0x250#64) + 8#64 = a.futPtr + 0x258#64 by bv_omega]; ipm goal exact hspe_w
  ipm goal split left [hheap']; · ipm goal exact hheap'
  ipm goal exact hret

/-! ## 3. Boxed Future Drop Helper (`b177..b181`) -/

set_option maxHeartbeats 600000 in
/-- Drops the polled `BoxedFuture16IdOwn` for `get_signed_pre_key` across `b177..b181`,
spilling `0x408, 0x410, 0x420, 0x428` to stack slots `0x88, 0xd0, 0xb0, 0x68` and branching
on `w3f0 == -1` to `b198` (`Err`) or `b182` (`Ok`). -/
private theorem mdp_drop_spk_fut_b177 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) (spkFut w3f0 w3f8 w400 w408 w410 w418 w420 w428 : BitVec 64)
    (id : BitVec 32) {pa sa : Nat} :
    (HeldCtx ctx ∗
     BoxedFuture16IdOwn m.Block spkFut a.signedPreKeyStorePtr id 1#8 ∗
     ptsToU64 (a.futPtr + 0x4f8#64) .full spkFut ∗
     ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getSignedPreKeyFutVtAtom.id) ∗
     ptsToU64 (ab 0 + 0x3f8#64) .full w3f8 ∗
     ptsToU64 (ab 0 + 0x400#64) .full w400 ∗
     ptsToU64 (ab 0 + 0x408#64) .full w408 ∗
     ptsToU64 (ab 0 + 0x410#64) .full w410 ∗
     ptsToU64 (ab 0 + 0x418#64) .full w418 ∗
     ptsToU64 (ab 0 + 0x420#64) .full w420 ∗
     ptsToU64 (ab 0 + 0x428#64) .full w428 ∗
     ptsToUninit (ab 0 + 0x68#64) 8 ∗
     ptsToUninit (ab 0 + 0x88#64) 8 ∗
     ptsToUninit (ab 0 + 0x90#64) 8 ∗
     ptsToUninit (ab 0 + 0xb0#64) 8 ∗
     ptsToUninit (ab 0 + 0xb8#64) 8 ∗
     ptsToUninit (ab 0 + 0xd0#64) 8 ∗
     m.Heap pa sa ∗
     ((HeldCtx ctx ∗
       ptsToU64 (a.futPtr + 0x4f8#64) .full spkFut ∗
       ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getSignedPreKeyFutVtAtom.id) ∗
       ptsToU64 (ab 0 + 0x3f8#64) .full w3f8 ∗
       ptsToU64 (ab 0 + 0x400#64) .full w400 ∗
       ptsToU64 (ab 0 + 0x408#64) .full w408 ∗
       ptsToU64 (ab 0 + 0x410#64) .full w410 ∗
       ptsToU64 (ab 0 + 0x418#64) .full w418 ∗
       ptsToU64 (ab 0 + 0x420#64) .full w420 ∗
       ptsToU64 (ab 0 + 0x428#64) .full w428 ∗
       ptsToU64 (ab 0 + 0x68#64) .full w428 ∗
       ptsToU64 (ab 0 + 0x88#64) .full w408 ∗
       ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
       ptsToU64 (ab 0 + 0xb0#64) .full w420 ∗
       ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
       ptsToU64 (ab 0 + 0xd0#64) .full w410 ∗
       m.Heap pa sa) -∗
      if (w3f0 + 1#64 == 0#64) then
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 198
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 w418, .int .w64 (ab 0 + 3216#64), .int .w64 w3f8, .int .w64 w400,
           .int .w64 a.cxPtr]
      else
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 182
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 w418, .int .w64 w3f0, .int .w64 (ab 0 + 3216#64), .int .w64 w3f8,
           .int .w64 w400, .int .w64 a.cxPtr])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 177
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 (a.futPtr + 0x398#64), .int .w64 w3f0, .int .w64 (ab 0 + 3216#64),
       .int .w64 (a.futPtr + 0x390#64), .int .w64 a.cxPtr] := by
  ipm enter as [hctx, hbf, h4f8, h500, h3f8, h400, h408, h410, h418, h420, h428,
                u68, u88, u90, ub0, ub8, ud0, hheap, hk]
  ipm have [hctx, hvt] consuming [hctx] by heldCtx_proj E.hs.vt_get_spk
  dsimp only [DynFutureVtableLoaded]
  ipm have [hvt0, hvt8, hvt10, _hvt18] from hyp hvt
  v5_ipm_do (prog_enter; prog_steps)
  dsimp only [Val.encodeLE, Val.asInt] at *
  ipm have hs68 consuming [H] by Entails.rfl
  ipm have hsd0 consuming [H1] by Entails.rfl
  ipm have hsb8 consuming [H11] by Entails.rfl
  ipm have hsb0 consuming [H111] by Entails.rfl
  ipm have hs90 consuming [H1111] by Entails.rfl
  ipm have hs88 consuming [H11111] by Entails.rfl
  -- Handle conditional drop_in_place at b178 (noop) -> b179 -> b180 (dealloc 16B) -> b181
  cases hdrop0 : (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.cliDropGlueGetIdentityClosureAtom.id == 0#64) with
  | true =>
    simp only [↓reduceIte]
    ipm have [hctx, hvt'] consuming [hctx] by heldCtx_proj E.hs.vt_get_spk
    dsimp only [DynFutureVtableLoaded]
    ipm have [_h0', hvt8', hvt10', _h18'] from hyp hvt'
    v5_ipm_do (prog_enter; prog_steps)
    ipm update hraw consuming [hbf] by boxedFut16Id_to_raw m.Block spkFut a.signedPreKeyStorePtr id 1#8
    dsimp only [BoxedFutRawOwn]
    ipm have [pure hne_fut, hfu16, hfblk16] from hyp hraw
    mdp_exec 1, 5, 3, 0, E.deallocOk spkFut 16 pa sa, freeBlockNoRefundSpec,
      [hfu16, hfblk16, hheap] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, hne_fut.1⟩
      ipm frame
    ipm intro hheap'
    dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
    v5_ipm_do (prog_enter; prog_steps_block)
    ipm goal apply hyp hk
    dsimp only [ptsToU64]; ipm frame
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do (prog_enter; prog_steps)
    mdp_ind 4, 1, 1, E.hs.fut_drop_noop_ok, noopRetSpec, [] by
      ipm goal pure
    ipm intro pure _r0; ipm intro _
    dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
    ipm have [hctx, hvt'] consuming [hctx] by heldCtx_proj E.hs.vt_get_spk
    dsimp only [DynFutureVtableLoaded]
    ipm have [_h0', hvt8', hvt10', _h18'] from hyp hvt'
    v5_ipm_do (prog_enter; prog_steps)
    ipm update hraw consuming [hbf] by boxedFut16Id_to_raw m.Block spkFut a.signedPreKeyStorePtr id 1#8
    dsimp only [BoxedFutRawOwn]
    ipm have [pure hne_fut, hfu16, hfblk16] from hyp hraw
    mdp_exec 1, 5, 3, 0, E.deallocOk spkFut 16 pa sa, freeBlockNoRefundSpec,
      [hfu16, hfblk16, hheap] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, hne_fut.1⟩
      ipm frame
    ipm intro hheap'
    dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
    v5_ipm_do (prog_enter; prog_steps_block)
    ipm goal apply hyp hk
    dsimp only [ptsToU64]; ipm frame

/-! ## 4. `curve::KeyPair` Decode Error Cleanup (`b183..b189 -> b199 -> b235`) -/

set_option maxHeartbeats 800000 in
private theorem mdp_spk_err_b183 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) {pa sa capPub capPriv capSig : Nat}
    {pubPtr privPtr sigPtr : BitVec 64}
    {curr' : Option ProtoSessionData} {err : SignalProtocolError}
    (ha : MdpArgsValid a)
    (hcapPub63 : capPub < 2 ^ 63) (hcapPriv63 : capPriv < 2 ^ 63) (hcapSig63 : capSig < 2 ^ 63)
    (hpub_ne : pubPtr ≠ 0#64) (hpriv_ne : privPtr ≠ 0#64) (hsig_ne : sigPtr ≠ 0#64) :
    (ctx ∗
     ptsToUninit a.pollSretPtr 48 ∗
     MdpPpiFutErrOwn m a [] curr' ∗
     ptsToUninit (ab 0) 0x68 ∗
     ptsToU64 (ab 0 + 0x68#64) .full sigPtr ∗
     ptsToUninit (ab 0 + 0x70#64) 0x18 ∗
     ptsToU64 (ab 0 + 0x88#64) .full (BitVec.ofNat 64 capPriv) ∗
     ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
     ptsToUninit (ab 0 + 0x98#64) 0x10 ∗
     ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
     ptsToU64 (ab 0 + 0xb0#64) .full (BitVec.ofNat 64 capSig) ∗
     ptsToUninit (ab 0 + 0xb8#64) 0x18 ∗
     ptsToU64 (ab 0 + 0xd0#64) .full privPtr ∗
     ptsToUninit (ab 0 + 0xd8#64) 0x9d0 ∗
     SignalProtocolErrorOwn m.Block (ab 0 + 0xaa8#64) .full err ∗
     ptsToUninit (ab 0 + 0xad8#64) 0x1a8 ∗
     OptBlockOwn m.Block pubPtr capPub ∗
     OptBlockOwn m.Block privPtr capPriv ∗
     OptBlockOwn m.Block sigPtr capSig ∗
     m.Heap pa sa ∗
     ((PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
       ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
       ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
       ptsToUninit (ab 0) 3200 ∗ m.Heap pa sa) -∗ retPost [])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 183
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 (BitVec.ofNat 64 capPub), .int .w64 (ab 0 + 3216#64),
       .int .w64 pubPtr, .int .w64 a.cxPtr] := by
  ipm enter as [hctx, hsret, hfut, hu00_68, hs68, hu70_18, hs88, hs90, hu98_10, ha8,
                hsb0, hub8_18, hsd0, hud8_9d0, hspe, huad8_1a8,
                hblkPub, hblkPriv, hblkSig, hheap, hret]
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hfut250_48 : (a.futPtr + 0x250#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  ipm have hspe_any consuming [hspe] by spe_err_to_any m.Block (ab 0 + 0xaa8#64) err
  ipm have hspe_rel consuming [hspe_any] by
    relocHead_speAny m.Block (ab 0 + 0xaa8#64) (a.futPtr + 0x250#64) hfut250_48
  ipm have ⟨pure w0, pure tail40, pure hspe_p, hw0_pts, htl40_pts, hspe_w⟩ from hyp hspe_rel
  rcases hspe_p with ⟨⟨hw0_ne3, hw0_ne2⟩, htl40_len⟩
  have htl40_w5 : ptsTo ((ab 0 + 0xaa8#64) + 8#64) .full tail40 =
      (ptsToU64 (ab 0 + 0xab0#64) .full (word64OfBytesLE tail40 0) ∗
       ptsToU64 (ab 0 + 0xab8#64) .full (word64OfBytesLE (tail40.drop 8) 0) ∗
       ptsToU64 (ab 0 + 0xac0#64) .full (word64OfBytesLE (tail40.drop 16) 0) ∗
       ptsToU64 (ab 0 + 0xac8#64) .full (word64OfBytesLE (tail40.drop 24) 0) ∗
       ptsToU64 (ab 0 + 0xad0#64) .full (word64OfBytesLE (tail40.drop 32) 0)) := by
    rw [show (ab 0 + 0xaa8#64) + 8#64 = ab 0 + 0xab0#64 by bv_omega,
        split_tail40_words5 (ab 0 + 0xab0#64) htl40_len]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ipm have [ht0, ht1, ht2, ht3, ht4] consuming [htl40_pts] by Entails.of_eq htl40_w5
  ipm have [hu70_08, hu78_10] consuming [hu70_18] by u_split_ab (ab 0) 0x70 8 0x10 0x78
  ipm have [hub8_10, huc8_08] consuming [hub8_18] by u_split_ab (ab 0) 0xb8 0x10 8 0xc8
  v5_ipm_do (prog_enter; prog_steps)
  dsimp only [Val.encodeLE, Val.asInt, Val.as64] at *
  ipm have hsc8 consuming [H] by Entails.rfl
  ipm have hs70 consuming [H1] by Entails.rfl
  -- Step 1: conditional dealloc pubPtr (b183 -> b184 -> b185)
  have hstep1 :
      (OptBlockOwn m.Block pubPtr capPub ∗ m.Heap pa sa ∗
       ((m.Heap pa sa) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 185
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (word64OfBytesLE (tail40.drop 24) 0), .int .w64 (ab 0 + 3216#64),
           .int .w64 (word64OfBytesLE (tail40.drop 16) 0), .int .w64 (word64OfBytesLE (tail40.drop 32) 0),
           .int .w64 (word64OfBytesLE tail40 0), .int .w64 a.cxPtr])) ⊢
      if (BitVec.ofNat 64 capPub == 0#64) = true then
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 185
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (word64OfBytesLE (tail40.drop 24) 0), .int .w64 (ab 0 + 3216#64),
           .int .w64 (word64OfBytesLE (tail40.drop 16) 0), .int .w64 (word64OfBytesLE (tail40.drop 32) 0),
           .int .w64 (word64OfBytesLE tail40 0), .int .w64 a.cxPtr]
      else
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 184
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (word64OfBytesLE (tail40.drop 24) 0), .int .w64 (BitVec.ofNat 64 capPub),
           .int .w64 (ab 0 + 3216#64), .int .w64 (word64OfBytesLE (tail40.drop 16) 0),
           .int .w64 (word64OfBytesLE (tail40.drop 32) 0), .int .w64 pubPtr,
           .int .w64 (word64OfBytesLE tail40 0), .int .w64 a.cxPtr] := by
    ipm enter as [hb, hh, hk1]
    by_cases h0 : capPub = 0
    · dsimp only [OptBlockOwn]
      simp only [h0, ↓reduceIte, beq_self_eq_true]
      ipm goal apply hyp hk1; ipm goal exact hh
    · dsimp only [OptBlockOwn]
      simp only [h0, ↓reduceIte]
      have hne : (BitVec.ofNat 64 capPub == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; exact h0 ((cap64_zero_iff hcapPub63).1 h)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      ipm have [huP, hblkP] from hyp hb
      v5_ipm_do (prog_enter; prog_steps)
      mdp_exec 1, 5, 3, 0, E.deallocOk pubPtr capPub pa sa, freeBlockNoRefundSpec,
        [huP, hblkP, hh] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hpub_ne⟩
        ipm frame
      ipm intro hh'
      dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
      ipm goal apply hyp hk1; ipm goal exact hh'
  dsimp only [mdpWpBlock] at hstep1
  ipm goal apply by hstep1
  ipm goal split left [hblkPub]; · ipm goal exact hblkPub
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm intro hheap
  -- Step 2: conditional dealloc privPtr (b185 -> b186 -> b187)
  v5_ipm_do (prog_enter; prog_steps)
  have hstep2 :
      (OptBlockOwn m.Block privPtr capPriv ∗ ptsToU64 (ab 0 + 0xd0#64) .full privPtr ∗ m.Heap pa sa ∗
       ((ptsToU64 (ab 0 + 0xd0#64) .full privPtr ∗ m.Heap pa sa) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 187
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (word64OfBytesLE (tail40.drop 24) 0), .int .w64 (ab 0 + 3216#64),
           .int .w64 (word64OfBytesLE (tail40.drop 16) 0), .int .w64 (word64OfBytesLE (tail40.drop 32) 0),
           .int .w64 (word64OfBytesLE tail40 0), .int .w64 a.cxPtr])) ⊢
      if (BitVec.ofNat 64 capPriv == 0#64) = true then
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 187
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (word64OfBytesLE (tail40.drop 24) 0), .int .w64 (ab 0 + 3216#64),
           .int .w64 (word64OfBytesLE (tail40.drop 16) 0), .int .w64 (word64OfBytesLE (tail40.drop 32) 0),
           .int .w64 (word64OfBytesLE tail40 0), .int .w64 a.cxPtr]
      else
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 186
          [.int .w64 (BitVec.ofNat 64 capPriv), .int .w64 a.futPtr, .int .w64 a.pollSretPtr,
           .int .w64 (ab 0 + 0x380#64), .int .w64 (word64OfBytesLE (tail40.drop 24) 0),
           .int .w64 (ab 0 + 3216#64), .int .w64 (word64OfBytesLE (tail40.drop 16) 0),
           .int .w64 (word64OfBytesLE (tail40.drop 32) 0), .int .w64 (word64OfBytesLE tail40 0),
           .int .w64 a.cxPtr] := by
    ipm enter as [hb, hd0, hh, hk2]
    by_cases h0 : capPriv = 0
    · dsimp only [OptBlockOwn]
      simp only [h0, ↓reduceIte, beq_self_eq_true]
      ipm goal apply hyp hk2; ipm frame
    · dsimp only [OptBlockOwn]
      simp only [h0, ↓reduceIte]
      have hne : (BitVec.ofNat 64 capPriv == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; exact h0 ((cap64_zero_iff hcapPriv63).1 h)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      ipm have [huP, hblkP] from hyp hb
      v5_ipm_do (prog_enter; prog_steps)
      mdp_exec 1, 5, 3, 0, E.deallocOk privPtr capPriv pa sa, freeBlockNoRefundSpec,
        [huP, hblkP, hh] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hpriv_ne⟩
        ipm frame
      ipm intro hh'
      dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
      ipm goal apply hyp hk2; ipm frame
  dsimp only [mdpWpBlock] at hstep2
  ipm goal apply by hstep2
  ipm goal split left [hblkPriv]; · ipm goal exact hblkPriv
  ipm goal split left [hsd0]; · ipm goal exact hsd0
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm intro [hsd0, hheap]
  -- Step 3: conditional dealloc sigPtr (b187 -> b188 -> b189)
  v5_ipm_do (prog_enter; prog_steps)
  have hstep3 :
      (OptBlockOwn m.Block sigPtr capSig ∗ ptsToU64 (ab 0 + 0x68#64) .full sigPtr ∗ m.Heap pa sa ∗
       ((ptsToU64 (ab 0 + 0x68#64) .full sigPtr ∗ m.Heap pa sa) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 189
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (word64OfBytesLE (tail40.drop 24) 0), .int .w64 a.cxPtr,
           .int .w64 (ab 0 + 3216#64), .int .w64 (word64OfBytesLE (tail40.drop 16) 0),
           .int .w64 (word64OfBytesLE (tail40.drop 32) 0), .int .w64 (word64OfBytesLE tail40 0)])) ⊢
      if (BitVec.ofNat 64 capSig == 0#64) = true then
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 189
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (word64OfBytesLE (tail40.drop 24) 0), .int .w64 a.cxPtr,
           .int .w64 (ab 0 + 3216#64), .int .w64 (word64OfBytesLE (tail40.drop 16) 0),
           .int .w64 (word64OfBytesLE (tail40.drop 32) 0), .int .w64 (word64OfBytesLE tail40 0)]
      else
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 188
          [.int .w64 (BitVec.ofNat 64 capSig), .int .w64 a.futPtr, .int .w64 a.pollSretPtr,
           .int .w64 (ab 0 + 0x380#64), .int .w64 (word64OfBytesLE (tail40.drop 24) 0),
           .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
           .int .w64 (word64OfBytesLE (tail40.drop 16) 0), .int .w64 (word64OfBytesLE (tail40.drop 32) 0),
           .int .w64 (word64OfBytesLE tail40 0)] := by
    ipm enter as [hb, h68, hh, hk3]
    by_cases h0 : capSig = 0
    · dsimp only [OptBlockOwn]
      simp only [h0, ↓reduceIte, beq_self_eq_true]
      ipm goal apply hyp hk3; ipm frame
    · dsimp only [OptBlockOwn]
      simp only [h0, ↓reduceIte]
      have hne : (BitVec.ofNat 64 capSig == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; exact h0 ((cap64_zero_iff hcapSig63).1 h)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      ipm have [huP, hblkP] from hyp hb
      v5_ipm_do (prog_enter; prog_steps)
      mdp_exec 1, 5, 3, 0, E.deallocOk sigPtr capSig pa sa, freeBlockNoRefundSpec,
        [huP, hblkP, hh] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hsig_ne⟩
        ipm frame
      ipm intro hh'
      dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
      ipm goal apply hyp hk3; ipm frame
  dsimp only [mdpWpBlock] at hstep3
  ipm goal apply by hstep3
  ipm goal split left [hblkSig]; · ipm goal exact hblkSig
  ipm goal split left [hs68]; · ipm goal exact hs68
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm intro [hs68, hheap]
  -- Step b189 -> b199 -> b235!
  v5_ipm_do (prog_enter; prog_steps_block)
  v5_ipm_do (prog_enter; prog_steps_block)
  dsimp only [Val.encodeLE, Val.asInt, Val.as64] at *
  ipm have hsd0_new consuming [H] by Entails.rfl
  ipm have hsb0_new consuming [H1] by Entails.rfl
  have : ∀ args, AtomSep.IPM.ElimBupd
      (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
        { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
        { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 235 args) :=
    fun _ => ⟨ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (fuel := 16) (by decide +kernel)⟩
  -- Reclaim stack slots into MdpPpiStackErrOwn
  ipm update u68 consuming [hs68] by u_reclaim8 _ _
  ipm update u70 consuming [hs70] by u_reclaim8 _ _
  ipm update u88 consuming [hs88] by u_reclaim8 _ _
  ipm update ua8 consuming [ha8] by u_reclaim8 _ _
  ipm update uc8 consuming [hsc8] by u_reclaim8 _ _
  ipm update uaa8 consuming [hw0_pts] by u_reclaim8 _ _
  ipm update uab0 consuming [ht0] by u_reclaim8 _ _
  ipm update uab8 consuming [ht1] by u_reclaim8 _ _
  ipm update uac0 consuming [ht2] by u_reclaim8 _ _
  ipm update uac8 consuming [ht3] by u_reclaim8 _ _
  ipm update uad0 consuming [ht4] by u_reclaim8 _ _
  ipm have m0 consuming [hu00_68, u68] by Entails.of_eq (uninit_merge_0 (ab 0) 0x68 8 0x70)
  ipm have m1 consuming [m0, u70] by Entails.of_eq (uninit_merge_0 (ab 0) 0x70 8 0x78)
  ipm have m2 consuming [m1, hu78_10] by Entails.of_eq (uninit_merge_0 (ab 0) 0x78 0x10 0x88)
  ipm have hu00_90 consuming [m2, u88] by Entails.of_eq (uninit_merge_0 (ab 0) 0x88 8 0x90)
  ipm have hu98_18 consuming [hu98_10, ua8] by Entails.of_eq (uninit_merge_off (ab 0) 0x98 0x10 8 0xa8 0x18)
  ipm have hub8_18 consuming [hub8_10, uc8] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 0x10 8 0xc8 0x18)
  ipm have uaa8_16 consuming [uaa8, uab0] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa8 8 8 0xab0 16)
  ipm have uaa8_24 consuming [uaa8_16, uab8] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa8 16 8 0xab8 24)
  ipm have uaa8_32 consuming [uaa8_24, uac0] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa8 24 8 0xac0 32)
  ipm have uaa8_40 consuming [uaa8_32, uac8] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa8 32 8 0xac8 40)
  ipm have uaa8_48 consuming [uaa8_40, uad0] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa8 40 8 0xad0 48)
  ipm have ud8_ad8 consuming [hud8_9d0, uaa8_48] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x9d0 48 0xaa8 0xa00)
  ipm have ud8_ba8 consuming [ud8_ad8, huad8_1a8] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0xa00 0x1a8 0xad8 0xba8)
  have h235 := mdp_ppi_err_from_b235 E ab retPost tailPost a [] curr' pa sa
    w0 (word64OfBytesLE (tail40.drop 24) 0) a.cxPtr (ab 0 + 3216#64)
    (word64OfBytesLE (tail40.drop 8) 0 >>> 32) (word64OfBytesLE (tail40.drop 24) 0 >>> 8)
    (word64OfBytesLE tail40 0 >>> 32) (word64OfBytesLE tail40 0)
    (word64OfBytesLE (tail40.drop 8) 0) (tail40 := tail40)
    ha hw0_ne2 hw0_ne3 htl40_len rfl rfl rfl rfl rfl rfl
  dsimp only [mdpWpBlock] at h235
  ipm goal apply by h235
  ipm goal split left [hctx]; · ipm goal exact hctx
  ipm goal split left [hsret]; · ipm goal exact hsret
  ipm goal split left [hfut]; · ipm goal exact hfut
  ipm goal split left [hu00_90, hs90, hu98_18, hsb0_new, hub8_18, hsd0_new, ud8_ba8]
  · dsimp only [MdpPpiStackErrOwn, ptsToU64]; ipm frame
  ipm goal split left [hspe_w]
  · rw [show (a.futPtr + 0x250#64) + 8#64 = a.futPtr + 0x258#64 by bv_omega]; ipm goal exact hspe_w
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm goal exact hret

/-! ## 5. `curve::KeyPair` Copy, 3-Vec Dealloc, & `get_kyber_pre_key` (`b201..b208`) -/

set_option maxHeartbeats 1200000 in
private theorem mdp_spk_ok_b201 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) {pa sa capPub capPriv capSig : Nat}
    {pubPtr privPtr sigPtr : BitVec 64}
    {dqCt : Dfrac} {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {curr' : Option ProtoSessionData} {ourSpkKp : KeyPair} {Frame : SepProp}
    (ha : MdpArgsValid a)
    (hpa : mallocPhysCost 21 ≤ pa) (hsa : mallocSlotsCost 21 ≤ sa)
    (hpa16 : mallocPhysCost 16 ≤ pa) (hsa16 : mallocSlotsCost 16 ≤ sa)
    (hcapPub63 : capPub < 2 ^ 63) (hcapPriv63 : capPriv < 2 ^ 63) (hcapSig63 : capSig < 2 ^ 63)
    (hpub_ne : pubPtr ≠ 0#64) (hpriv_ne : privPtr ≠ 0#64) (hsig_ne : sigPtr ≠ 0#64) :
    (HeldCtx ctx ∗
     ptsToUninit a.pollSretPtr 48 ∗
     MdpPpiFutErrOwn m a [] curr' ∗
     PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
     ptsToUninit (ab 0) 0x68 ∗
     ptsToU64 (ab 0 + 0x68#64) .full sigPtr ∗
     ptsToUninit (ab 0 + 0x70#64) 0x18 ∗
     ptsToU64 (ab 0 + 0x88#64) .full (BitVec.ofNat 64 capPriv) ∗
     ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
     ptsToUninit (ab 0 + 0x98#64) 0x10 ∗
     ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
     ptsToU64 (ab 0 + 0xb0#64) .full (BitVec.ofNat 64 capSig) ∗
     ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
     ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
     ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
     ptsToU64 (ab 0 + 0xd0#64) .full privPtr ∗
     ptsToUninit (ab 0 + 0xd8#64) 0x9c8 ∗
     ptsToU8 (ab 0 + 0xaa0#64) .full 0#8 ∗
     KeyPairAt (ab 0 + 0xaa1#64) .full ourSpkKp ∗
     ptsToUninit (ab 0 + 0xae1#64) 0x19f ∗
     OptBlockOwn m.Block pubPtr capPub ∗
     OptBlockOwn m.Block privPtr capPriv ∗
     OptBlockOwn m.Block sigPtr capSig ∗
     m.Heap pa sa ∗ Frame ∗
     (⌜pm.kyberPayload = none⌝ -∗
      ((PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
        ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit (ab 0) 3200 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        m.Heap (pa - mallocPhysCost 21) (sa - mallocSlotsCost 21) ∗ Frame) -∗ retPost [])) ∗
     (∀ₛ (kp : KyberPayload) (kpkFut : BitVec 64),
      ⌜pm.kyberPayload = some kp⌝ -∗
      ((ctx ∗
        ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
        MdpPpiEnv pl a ∗
        KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
        ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
        ptsToUninit (a.futPtr + 0x488#64) 0x6a ∗
        ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
        ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
        ptsToU64 (a.futPtr + 0x4f8#64) .full kpkFut ∗
        ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getKyberPreKeyFutVtAtom.id) ∗
        ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
        BoxedFuture16IdOwn m.Block kpkFut a.kyberPreKeyStorePtr kp.preKeyId 0#8 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        ptsToUninit (ab 0) 0x90 ∗
        ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToUninit (ab 0 + 0x98#64) 0x10 ∗
        ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
        ptsToU64 (ab 0 + 0xb0#64) .full (BitVec.ofNat 64 capSig) ∗
        ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
        ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
        ptsToU64 (ab 0 + 0xd0#64) .full privPtr ∗
        ptsToUninit (ab 0 + 0xd8#64) 0xba8 ∗
        m.Heap (pa - mallocPhysCost 16) (sa - mallocSlotsCost 16) ∗ Frame) -∗
       mdpWpBlock pl ctx m pops sops ab retPost tailPost 114
         [.int .w64 kpkFut, .int .w64 (pl.atomAddr getKyberPreKeyFutVtAtom.id),
          .int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64), .int .w64 (a.futPtr + 0x398#64),
          .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64), .int .w64 (a.futPtr + 0x390#64),
          .int .w64 (a.futPtr + 0x4f2#64)]))) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 201
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 (BitVec.ofNat 64 capPub), .int .w64 (ab 0 + 3216#64),
       .int .w64 pubPtr, .int .w64 a.cxPtr] := by
  ipm enter as [hctx, hsret, hfut, hpm, hu00_68, hs68, hu70_18, hs88, hs90, hu98_10, ha8,
                hsb0, hsb8, hsc0, hsc8, hsd0, hud8_9c8, hkp0, hkp64, huae1_19f,
                hblkPub, hblkPriv, hblkSig, hheap, hframe, hnone_k, hsome_k]
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hf398_64 : (a.futPtr + 0x398#64).toNat + 64 ≤ 2 ^ 64 := by bv_omega
  -- Split KeyPairAt at ab 0 + 0xaa0..0xae1 into 7 chunks via split_kp_sret_1
  rcases split_kp_sret_1 (ab 0 + 0xaa0#64) (a.futPtr + 0x398#64) ourSpkKp hf398_64 with
    ⟨a0, a1, a2, a3, a4, a5, a6, qMid0, wMid2, wMid3, qMid4, w55, a63, hkp_sp, hkp_join⟩
  have hkp1_addr : (ab 0 + 0xaa0#64) + 1#64 = ab 0 + 0xaa1#64 := by bv_omega
  ipm have hkp64 consuming [hkp64] by Entails.of_eq (congrArg (fun p => KeyPairAt p .full ourSpkKp) hkp1_addr.symm)
  ipm have [hkp_head8, hkp_q0, hkp_w2, hkp_w3, hkp_q4, hkp_w55, hkp_a63] consuming [hkp0, hkp64] by hkp_sp
  -- Normalize chunk addresses to ab 0 + off
  ipm have hkp_q0 consuming [hkp_q0] by Entails.of_eq (congrArg (fun p => ptsToU128 p .full qMid0) (by bv_omega : (ab 0 + 0xaa0#64) + 8#64 = ab 0 + 0xaa8#64))
  ipm have hkp_w2 consuming [hkp_w2] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full wMid2) (by bv_omega : (ab 0 + 0xaa0#64) + 24#64 = ab 0 + 0xab8#64))
  ipm have hkp_w3 consuming [hkp_w3] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full wMid3) (by bv_omega : (ab 0 + 0xaa0#64) + 32#64 = ab 0 + 0xac0#64))
  ipm have hkp_q4 consuming [hkp_q4] by Entails.of_eq (congrArg (fun p => ptsToU128 p .full qMid4) (by bv_omega : (ab 0 + 0xaa0#64) + 40#64 = ab 0 + 0xac8#64))
  ipm have hkp_w55 consuming [hkp_w55] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full w55) (by bv_omega : (ab 0 + 0xaa0#64) + 56#64 = ab 0 + 0xad8#64))
  ipm have hkp_a63 consuming [hkp_a63] by Entails.of_eq (congrArg (fun p => ptsToU8 p .full a63) (by bv_omega : (ab 0 + 0xaa0#64) + 64#64 = ab 0 + 0xae0#64))
  -- Unpack MdpPpiFutErrOwn to expose a.futPtr + 0x398 (0x60 uninit) and a.futPtr + 0x4f3 (0x2e5 uninit)
  dsimp only [MdpPpiFutErrOwn] at *
  ipm have [hf0, hargs, hrec, h250, h2c0, h2c1, henv, h398, h488, h4f2, h4f3] from hyp hfut
  -- Split a.futPtr + 0x398 (0x60) into [4, 3, 16, 8, 8, 16, 8, 1, 0x20]
  ipm have [hf398_04, hf39c_5c] consuming [h398] by u_split_ab a.futPtr 0x398 4 0x5c 0x39c
  ipm have [hf39c_03, hf39f_59] consuming [hf39c_5c] by u_split_ab a.futPtr 0x39c 3 0x59 0x39f
  ipm have [hf39f_16, hf3af_49] consuming [hf39f_59] by u_split_ab a.futPtr 0x39f 16 0x49 0x3af
  ipm have [hf3af_08, hf3b7_41] consuming [hf3af_49] by u_split_ab a.futPtr 0x3af 8 0x41 0x3b7
  ipm have [hf3b7_08, hf3bf_39] consuming [hf3b7_41] by u_split_ab a.futPtr 0x3b7 8 0x39 0x3bf
  ipm have [hf3bf_16, hf3cf_29] consuming [hf3bf_39] by u_split_ab a.futPtr 0x3bf 16 0x29 0x3cf
  ipm have [hf3cf_08, hf3d7_21] consuming [hf3cf_29] by u_split_ab a.futPtr 0x3cf 8 0x21 0x3d7
  ipm have [hf3d7_01, hf3d8_20] consuming [hf3d7_21] by u_split_ab a.futPtr 0x3d7 1 0x20 0x3d8
  -- Split hud8_9c8 for ab 0 + 0x3f0 (8B), 0x3f8 (1B), 0x940 (3B + 4B)
  ipm have [hud8_318, hu3f0_6b0] consuming [hud8_9c8] by u_split_ab (ab 0) 0xd8 0x318 0x6b0 0x3f0
  ipm have [hu3f0_08, hu3f8_6a8] consuming [hu3f0_6b0] by u_split_ab (ab 0) 0x3f0 8 0x6a8 0x3f8
  ipm have [hu3f8_01, hu3f9_6a7] consuming [hu3f8_6a8] by u_split_ab (ab 0) 0x3f8 1 0x6a7 0x3f9
  ipm have [hu3f9_547, hu940_160] consuming [hu3f9_6a7] by u_split_ab (ab 0) 0x3f9 0x547 0x160 0x940
  ipm have [hu940_03, hu943_15d] consuming [hu940_160] by u_split_ab (ab 0) 0x940 3 0x15d 0x943
  ipm have [hu943_04, hu947_159] consuming [hu943_15d] by u_split_ab (ab 0) 0x943 4 0x159 0x947
  -- Step 1 of b201: split hkp_head8 for `ldr w8, [sp, #0xaa4]`
  ipm have [hkp_lo4, hkp_hi4] consuming [hkp_head8] by
    Entails.of_eq (split_8_for_w32_4 (ab 0 + 0xaa0#64) 0#8 a0 a1 a2 a3 a4 a5 a6)
  ipm have hkp_hi4 consuming [hkp_hi4] by
    Entails.of_eq (congrArg (fun p => ptsToU32 p .full _) (by bv_omega : (ab 0 + 0xaa0#64) + 4#64 = ab 0 + 0xaa4#64))
  v5_ipm_do (prog_enter; prog_steps)
  -- Re-split hkp_head8 for `ldur w9, [x12, #1]` (ab 0 + 0xaa1)
  ipm have hkp_hi4 consuming [hkp_hi4] by
    Entails.of_eq (congrArg (fun p => ptsToU32 p .full _) (by bv_omega : ab 0 + 0xaa4#64 = (ab 0 + 0xaa0#64) + 4#64))
  ipm have hkp_head8 consuming [hkp_lo4, hkp_hi4] by
    Entails.of_eq (split_8_for_w32_4 (ab 0 + 0xaa0#64) 0#8 a0 a1 a2 a3 a4 a5 a6).symm
  ipm have [hkp_b0, hkp_w1, hkp_tail3] consuming [hkp_head8] by
    Entails.of_eq (split_8_for_w32_1 (ab 0 + 0xaa0#64) 0#8 a0 a1 a2 a3 a4 a5 a6)
  ipm have hkp_w1 consuming [hkp_w1] by
    Entails.of_eq (congrArg (fun p => ptsToU32 p .full _) (by bv_omega : (ab 0 + 0xaa0#64) + 1#64 = ab 0 + 0xaa1#64))
  -- Step until `str w9, [sp, #0x940]` (stops after `stur w8, [x13, #3]` writes to 0x943!)
  v5_ipm_do prog_steps
  dsimp only [Val.encodeLE, Val.asInt] at *
  -- `H` is ptsTo (ab 0 + 0x943) [a3, a4, a5, a6]; split byte 0 (0x943) and merge into hu940_04!
  ipm have [h943_b, h944_3] consuming [H] by Entails.of_eq (split_4_to_1_3 (ab 0 + 0x943#64) a3 a4 a5 a6)
  ipm update u943_1 consuming [h943_b] by u_reclaim1 _ _
  ipm have hu940_04 consuming [hu940_03, u943_1] by Entails.of_eq (uninit_merge_off (ab 0) 0x940 3 1 0x943 4)
  -- Step through `str w9, [sp, #0x940]`, `ldur q0`, `strb w8, [sp, #0x3f8]` (stops before `ldur w8, [x13, #3]`!)
  v5_ipm_do prog_steps
  dsimp only [Val.encodeLE, Val.asInt] at *
  -- `H` is ptsToU8 (ab 0 + 0x3f8), `H1` is ptsTo (ab 0 + 0x940) [a0, a1, a2, a3]
  ipm have hs3f8 consuming [H] by Entails.rfl
  ipm have [h940_3, h943_b'] consuming [H1] by Entails.of_eq (split_4_to_3_1 (ab 0 + 0x940#64) a0 a1 a2 a3)
  have h943_4_eq : (ptsToU8 (ab 0 + 0x940#64 + 3#64) .full a3 ∗ ptsTo (ab 0 + 0x943#64 + 1#64) .full [a4, a5, a6]) =
      ptsToU32 (ab 0 + 0x943#64) .full (word32OfBytesLE [a3, a4, a5, a6] 0) := by
    rw [show (ab 0 + 0x940#64) + 3#64 = ab 0 + 0x943#64 by bv_omega,
        show (ab 0 + 0x943#64) + 1#64 = (ab 0 + 0x943#64) + 1#64 from rfl]
    exact (split_4_to_1_3 (ab 0 + 0x943#64) a3 a4 a5 a6).symm
  ipm have h943_w consuming [h943_b', h944_3] by Entails.of_eq h943_4_eq
  -- Step through `ldur w8, [x13, #3]`, `str x10, [sp, #0x3f0]`, `str w9, [x27]` (stops before `stur w8, [x27, #3]`!)
  v5_ipm_do prog_steps
  dsimp only [Val.encodeLE, Val.asInt] at *
  -- `H` is ptsTo (a.futPtr + 0x398) [a0, a1, a2, a3], `H1` is ptsTo (ab 0 + 0x3f0) w55
  ipm have hs3f0 consuming [H1] by Entails.rfl
  ipm have [hf398_3, hf39b_1] consuming [H] by Entails.of_eq (split_4_to_3_1 (a.futPtr + 0x398#64) a0 a1 a2 a3)
  ipm update uf39b_1 consuming [hf39b_1] by u_reclaim1 _ _
  have huf39b_a : ptsToUninit ((a.futPtr + 0x398#64) + 3#64) 1 = ptsToUninit (a.futPtr + 0x39b#64) 1 := by
    rw [show (a.futPtr + 0x398#64) + 3#64 = a.futPtr + 0x39b#64 by bv_omega]
  ipm have uf39b_1 consuming [uf39b_1] by Entails.of_eq huf39b_a
  ipm have hf39b_04 consuming [uf39b_1, hf39c_03] by Entails.of_eq (uninit_merge_off a.futPtr 0x39b 1 3 0x39c 4)
  -- Finish b201 stores to a.futPtr + 0x39b..0x3d8 and branch on capPub!
  v5_ipm_do prog_steps_block
  dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128, ↓reduceDIte] at *
  -- Fold KeyPairAt (a.futPtr + 0x398) from the 7 written pieces!
  -- Stores in reverse order: H (0x3d7, u8), H1 (0x3cf, u64), H11 (0x3bf, u128), H111 (0x3b7, u64),
  -- H1111 (0x39f, u128), H11111 (0x3af, u64), H111111 (0x39b, u32)
  ipm have H111111 consuming [H111111] by
    Entails.of_eq (congrArg (fun p => ptsTo p .full _) (by bv_omega : a.futPtr + 0x39b#64 = (a.futPtr + 0x398#64) + 3#64))
  ipm have hf398_7 consuming [hf398_3, H111111] by Entails.of_eq (join_3_4_to_7 (a.futPtr + 0x398#64) a0 a1 a2 a3 a4 a5 a6)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU128, ptsToU64, ptsToU8] at hkp_join
  ipm have hspk_kp consuming [hf398_7, H1111, H11111, H111, H11, H1, H] by hkp_join
  -- Step 1: conditional dealloc pubPtr (b201 -> b202 -> b203)
  have hstep1 :
      (OptBlockOwn m.Block pubPtr capPub ∗ m.Heap pa sa ∗
       ((m.Heap pa sa) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 203
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (a.futPtr + 0x398#64), .int .w64 (ab 0 + 3216#64),
           .int .w64 (a.futPtr + 0x390#64), .int .w64 a.cxPtr])) ⊢
      if (BitVec.ofNat 64 capPub == 0#64) = true then
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 203
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (a.futPtr + 0x398#64), .int .w64 (ab 0 + 3216#64),
           .int .w64 (a.futPtr + 0x390#64), .int .w64 a.cxPtr]
      else
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 202
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (a.futPtr + 0x398#64), .int .w64 (BitVec.ofNat 64 capPub),
           .int .w64 (ab 0 + 3216#64), .int .w64 (a.futPtr + 0x390#64),
           .int .w64 pubPtr, .int .w64 a.cxPtr] := by
    ipm enter as [hb, hh, hk1]
    by_cases h0 : capPub = 0
    · dsimp only [OptBlockOwn]
      simp only [h0, ↓reduceIte, beq_self_eq_true]
      ipm goal apply hyp hk1; ipm goal exact hh
    · dsimp only [OptBlockOwn]
      simp only [h0, ↓reduceIte]
      have hne : (BitVec.ofNat 64 capPub == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; exact h0 ((cap64_zero_iff hcapPub63).1 h)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      ipm have [huP, hblkP] from hyp hb
      v5_ipm_do (prog_enter; prog_steps)
      mdp_exec 1, 5, 3, 0, E.deallocOk pubPtr capPub pa sa, freeBlockNoRefundSpec,
        [huP, hblkP, hh] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hpub_ne⟩
        ipm frame
      ipm intro hh'
      dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
      ipm goal apply hyp hk1; ipm goal exact hh'
  dsimp only [mdpWpBlock] at hstep1
  ipm goal apply by hstep1
  ipm goal split left [hblkPub]; · ipm goal exact hblkPub
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm intro hheap
  -- Step 2: conditional dealloc privPtr (b203 -> b204 -> b205)
  v5_ipm_do (prog_enter; prog_steps)
  have hstep2 :
      (OptBlockOwn m.Block privPtr capPriv ∗ ptsToU64 (ab 0 + 0xd0#64) .full privPtr ∗ m.Heap pa sa ∗
       ((ptsToU64 (ab 0 + 0xd0#64) .full privPtr ∗ m.Heap pa sa) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 205
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (a.futPtr + 0x398#64), .int .w64 (ab 0 + 3216#64),
           .int .w64 (a.futPtr + 0x390#64), .int .w64 a.cxPtr])) ⊢
      if (BitVec.ofNat 64 capPriv == 0#64) = true then
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 205
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (a.futPtr + 0x398#64), .int .w64 (ab 0 + 3216#64),
           .int .w64 (a.futPtr + 0x390#64), .int .w64 a.cxPtr]
      else
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 204
          [.int .w64 (BitVec.ofNat 64 capPriv), .int .w64 a.futPtr, .int .w64 a.pollSretPtr,
           .int .w64 (ab 0 + 0x380#64), .int .w64 (a.futPtr + 0x398#64),
           .int .w64 (ab 0 + 3216#64), .int .w64 (a.futPtr + 0x390#64), .int .w64 a.cxPtr] := by
    ipm enter as [hb, hd0, hh, hk2]
    by_cases h0 : capPriv = 0
    · dsimp only [OptBlockOwn]
      simp only [h0, ↓reduceIte, beq_self_eq_true]
      ipm goal apply hyp hk2; ipm frame
    · dsimp only [OptBlockOwn]
      simp only [h0, ↓reduceIte]
      have hne : (BitVec.ofNat 64 capPriv == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; exact h0 ((cap64_zero_iff hcapPriv63).1 h)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      ipm have [huP, hblkP] from hyp hb
      v5_ipm_do (prog_enter; prog_steps)
      mdp_exec 1, 5, 3, 0, E.deallocOk privPtr capPriv pa sa, freeBlockNoRefundSpec,
        [huP, hblkP, hh] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hpriv_ne⟩
        ipm frame
      ipm intro hh'
      dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
      ipm goal apply hyp hk2; ipm frame
  dsimp only [mdpWpBlock] at hstep2
  ipm goal apply by hstep2
  ipm goal split left [hblkPriv]; · ipm goal exact hblkPriv
  ipm goal split left [hsd0]; · ipm goal exact hsd0
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm intro [hsd0, hheap]
  -- Step 3: conditional dealloc sigPtr (b205 -> b206 -> b207)
  v5_ipm_do (prog_enter; prog_steps)
  dsimp only [Val.encodeLE, Val.asInt] at *
  ipm have hsc8 consuming [H] by Entails.rfl
  have hstep3 :
      (OptBlockOwn m.Block sigPtr capSig ∗ ptsToU64 (ab 0 + 0x68#64) .full sigPtr ∗ m.Heap pa sa ∗
       ((ptsToU64 (ab 0 + 0x68#64) .full sigPtr ∗ m.Heap pa sa) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 207
          [.int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64), .int .w64 (a.futPtr + 0x398#64),
           .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64), .int .w64 (a.futPtr + 0x390#64)])) ⊢
      if (BitVec.ofNat 64 capSig == 0#64) = true then
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 207
          [.int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64), .int .w64 (a.futPtr + 0x398#64),
           .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64), .int .w64 (a.futPtr + 0x390#64)]
      else
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 206
          [.int .w64 (BitVec.ofNat 64 capSig), .int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
           .int .w64 (a.futPtr + 0x390#64)] := by
    ipm enter as [hb, h68, hh, hk3]
    by_cases h0 : capSig = 0
    · dsimp only [OptBlockOwn]
      simp only [h0, ↓reduceIte, beq_self_eq_true]
      ipm goal apply hyp hk3; ipm frame
    · dsimp only [OptBlockOwn]
      simp only [h0, ↓reduceIte]
      have hne : (BitVec.ofNat 64 capSig == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; exact h0 ((cap64_zero_iff hcapSig63).1 h)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      ipm have [huP, hblkP] from hyp hb
      v5_ipm_do (prog_enter; prog_steps)
      mdp_exec 1, 5, 3, 0, E.deallocOk sigPtr capSig pa sa, freeBlockNoRefundSpec,
        [huP, hblkP, hh] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hsig_ne⟩
        ipm frame
      ipm intro hh'
      dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
      ipm goal apply hyp hk3; ipm frame
  dsimp only [mdpWpBlock] at hstep3
  ipm goal apply by hstep3
  ipm goal split left [hblkSig]; · ipm goal exact hblkSig
  ipm goal split left [hs68]; · ipm goal exact hs68
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm intro [hs68, hheap]
  -- Reclaim stack scratch (ab 0 + 0x68, 0x88, 0x3f0..0x3f9, 0x940..0x947, 0xaa0..0xae1) at b207!
  have : ∀ args, AtomSep.IPM.ElimBupd
      (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
        { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
        { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 207 args) :=
    fun _ => mdp_wpBlock_elimBupd_of_pures_load
      [(.const .w64 1128#64, []), (.bin .add .w64, [6, 0])] .w64 0 _ (by rfl) (by rfl)
  ipm update u68 consuming [hs68] by u_reclaim8 _ _
  ipm update u88 consuming [hs88] by u_reclaim8 _ _
  ipm update u3f0 consuming [hs3f0] by u_reclaim8 _ _
  ipm update u3f8 consuming [H11111115] by u_reclaim1 _ _
  ipm update u940 consuming [h940_3] by forget_ptsTo_len (ab 0 + 0x940#64) [a0, a1, a2] 3 rfl
  ipm update u943 consuming [h943_w] by u_reclaim4 _ _
  ipm update uaa0 consuming [hkp_b0] by u_reclaim1 _ _
  ipm update uaa1 consuming [hkp_w1] by u_reclaim4 _ _
  ipm update uaa5 consuming [hkp_tail3] by forget_ptsTo_len ((ab 0 + 0xaa0#64) + 5#64) [a4, a5, a6] 3 rfl
  have huaa5_a : ptsToUninit ((ab 0 + 0xaa0#64) + 5#64) 3 = ptsToUninit (ab 0 + 0xaa5#64) 3 := by
    rw [show (ab 0 + 0xaa0#64) + 5#64 = ab 0 + 0xaa5#64 by bv_omega]
  ipm have uaa5 consuming [uaa5] by Entails.of_eq huaa5_a
  ipm update uaa8 consuming [hkp_q0] by u_reclaim16 _ _
  ipm update uab8 consuming [hkp_w2] by u_reclaim8 _ _
  ipm update uac0 consuming [hkp_w3] by u_reclaim8 _ _
  ipm update uac8 consuming [hkp_q4] by u_reclaim16 _ _
  ipm update uad8 consuming [hkp_w55] by u_reclaim8 _ _
  ipm update uae0 consuming [hkp_a63] by u_reclaim1 _ _
  ipm have m0 consuming [hu00_68, u68] by Entails.of_eq (uninit_merge_0 (ab 0) 0x68 8 0x70)
  ipm have m1 consuming [m0, hu70_18] by Entails.of_eq (uninit_merge_0 (ab 0) 0x70 0x18 0x88)
  ipm have hu00_90 consuming [m1, u88] by Entails.of_eq (uninit_merge_0 (ab 0) 0x88 8 0x90)
  ipm have u3f0_09 consuming [u3f0, u3f8] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 8 1 0x3f8 9)
  ipm have ud8_3f9 consuming [hud8_318, u3f0_09] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x318 9 0x3f0 0x321)
  ipm have ud8_940 consuming [ud8_3f9, hu3f9_547] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x321 0x547 0x3f9 0x868)
  ipm have u940_07 consuming [u940, u943] by Entails.of_eq (uninit_merge_off (ab 0) 0x940 3 4 0x943 7)
  ipm have ud8_947 consuming [ud8_940, u940_07] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x868 7 0x940 0x86f)
  ipm have ud8_aa0 consuming [ud8_947, hu947_159] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x86f 0x159 0x947 0x9c8)
  ipm have uaa0_05 consuming [uaa0, uaa1] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 1 4 0xaa1 5)
  ipm have uaa0_08 consuming [uaa0_05, uaa5] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 5 3 0xaa5 8)
  ipm have uaa0_24 consuming [uaa0_08, uaa8] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 8 16 0xaa8 24)
  ipm have uaa0_32 consuming [uaa0_24, uab8] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 24 8 0xab8 32)
  ipm have uaa0_40 consuming [uaa0_32, uac0] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 32 8 0xac0 40)
  ipm have uaa0_56 consuming [uaa0_40, uac8] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 40 16 0xac8 56)
  ipm have uaa0_64 consuming [uaa0_56, uad8] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 56 8 0xad8 64)
  ipm have uaa0_65 consuming [uaa0_64, uae0] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 64 1 0xae0 65)
  ipm have ud8_ae1 consuming [ud8_aa0, uaa0_65] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x9c8 65 0xaa0 0xa09)
  ipm have ud8_ba8 consuming [ud8_ae1, huae1_19f] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0xa09 0x19f 0xae1 0xba8)
  -- Unpack MdpPpiEnv to expose h468 (ctPtr), h3f8 (kyberPreKeyStorePtr), h400 (kyberPreKeyStoreVt)
  dsimp only [MdpPpiEnv]
  ipm have [u2c8, h330, u338, h388, h390, u391, h3f8, h400, h408, h410, h418, h420, u428,
            h468, h470, h478, h480] from hyp henv
  -- Borrow OptKyberPayloadOwn from PreKeySignalMessageOwn and branch on pm.kyberPayload!
  ipm have [hkp_opt, hpm_w] consuming [hpm] by pksm_borrow_kp a.ctPtr dqCt pm innerAddrs
  cases hkp_eq : pm.kyberPayload with
  | none =>
    dsimp only [OptKyberPayloadOwn]
    ipm have ⟨pure tl16, pure htl16, hkp0_pts, hkp_tl16⟩ from hyp hkp_opt
    v5_ipm_do (prog_enter; prog_steps_block)
    -- Re-assemble OptKyberPayloadOwn -> PreKeySignalMessageOwn
    ipm have hkp_opt consuming [hkp0_pts, hkp_tl16] by
      (show (ptsToU64 (a.ctPtr + 0x90#64) dqCt 0#64 ∗ ptsTo ((a.ctPtr + 0x90#64) + 8#64) dqCt tl16) ⊢
          OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt none from by
        dsimp only [OptKyberPayloadOwn]
        exact Entails.trans (pure_sepConj_intro_left htl16 Entails.rfl)
          (sepExists_intro (fun tail16 => ⌜(a.ctPtr + 0x90#64).toNat + 24 ≤ 2 ^ 64 ∧ tail16.length = 16⌝ ∗
            ptsToU64 (a.ctPtr + 0x90#64) dqCt 0#64 ∗ ptsTo ((a.ctPtr + 0x90#64) + 8#64) dqCt tail16) tl16))
    ipm have hpm consuming [hkp_opt, hpm_w] by sepImp_mp_swap _ _
    -- Reclaim ha8, hsb8, hsc0 at b552 and apply mdp_err_str_b552!
    have : ∀ args, AtomSep.IPM.ElimBupd
        (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
          { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
          { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 552 args) :=
      fun _ => ⟨ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (fuel := 16) (by decide +kernel)⟩
    ipm update ua8 consuming [ha8] by u_reclaim8 _ _
    ipm update ub8 consuming [hsb8] by u_reclaim8 _ _
    ipm update uc0 consuming [hsc0] by u_reclaim8 _ _
    ipm have hu98_18 consuming [hu98_10, ua8] by Entails.of_eq (uninit_merge_off (ab 0) 0x98 0x10 8 0xa8 0x18)
    ipm have hub8_10 consuming [ub8, uc0] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 8 8 0xc0 16)
    have h552 := mdp_err_str_b552 E hab retPost tailPost a (pa := pa) (sa := sa)
      (wB0 := BitVec.ofNat 64 capSig) (wD0 := privPtr) (prev := []) (curr := curr')
      (ourSpkKp := ourSpkKp) ha hpa hsa
    dsimp only [mdpWpBlock] at h552
    ipm goal apply by h552
    ipm goal split left [hctx]; · dsimp only [HeldCtx] at *; ipm goal exact hctx
    ipm goal split left [hsret]; · ipm goal exact hsret
    ipm goal split left [hf0]; · ipm goal exact hf0
    ipm goal split left [hargs]; · ipm goal exact hargs
    ipm goal split left [hrec]; · ipm goal exact hrec
    ipm goal split left [h250]; · ipm goal exact h250
    ipm goal split left [h2c0]; · ipm goal exact h2c0
    ipm goal split left [h2c1]; · ipm goal exact h2c1
    ipm goal split left [u2c8, h330, u338, h388, h390, u391, h3f8, h400, h408, h410, h418, h420,
                         u428, h468, h470, h478, h480]
    · dsimp only [MdpPpiEnv]; ipm frame
    ipm goal split left [hspk_kp]; · ipm goal exact hspk_kp
    ipm goal split left [hf3d8_20]; · ipm goal exact hf3d8_20
    ipm goal split left [h488]; · ipm goal exact h488
    ipm goal split left [h4f2]; · ipm goal exact h4f2
    ipm goal split left [h4f3]; · ipm goal exact h4f3
    ipm goal split left [hu00_90]; · ipm goal exact hu00_90
    ipm goal split left [hs90]; · ipm goal exact hs90
    ipm goal split left [hu98_18]; · ipm goal exact hu98_18
    ipm goal split left [hsb0]; · ipm goal exact hsb0
    ipm goal split left [hub8_10]; · ipm goal exact hub8_10
    ipm goal split left [hsc8]; · dsimp only [ptsToU64]; ipm goal exact hsc8
    ipm goal split left [hsd0]; · ipm goal exact hsd0
    ipm goal split left [ud8_ba8]; · ipm goal exact ud8_ba8
    ipm goal split left [hheap]; · ipm goal exact hheap
    ipm intro hex
    ipm goal apply hyp hnone_k
    ipm goal split left []; · ipm goal pure; trivial
    ipm frame
  | some kp =>
    dsimp only [OptKyberPayloadOwn]
    ipm have ⟨pure pad4, pure hkp_p, hct_box, hkid, hkp_pad4⟩ from hyp hkp_opt
    ipm have hct_lens consuming [hct_box] by rustBoxSlice_ptr_lens m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext
    ipm have ⟨pure ctBufPtr, pure hct_ne, hct_ptr, hct_w⟩ from hyp hct_lens
    v5_ipm_do (prog_enter; prog_steps_block)
    have hct_ne_b : (ctBufPtr == 0#64) = false := by rw [beq_eq_false_iff_ne]; exact hct_ne
    rw [hct_ne_b]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Now at b208: call get_kyber_pre_key (cc=2, 2 -> 2), store kpkFut/vt at futPtr + 0x4f8/0x500, br b114!
    ipm have [hctx, hvt_kpk] consuming [hctx] by heldCtx_proj (vt_slot_get_kpk E.hctx)
    ipm have hkid' consuming [hkid] by
      Entails.of_eq (congrArg (fun p => ptsToU32 p dqCt kp.preKeyId) (by bv_omega : (a.ctPtr + 0x90#64) + 16#64 = a.ctPtr + 0xa0#64))
    ipm have [hf4f3_05, hf4f8_2e0] consuming [h4f3] by u_split_ab a.futPtr 0x4f3 5 0x2e0 0x4f8
    ipm have [hf4f8_08, hf500_2d8] consuming [hf4f8_2e0] by u_split_ab a.futPtr 0x4f8 8 0x2d8 0x500
    ipm have [hf500_08, hf508_2d0] consuming [hf500_2d8] by u_split_ab a.futPtr 0x500 8 0x2d0 0x508
    v5_ipm_do (prog_enter; prog_steps)
    mdp_ind_id 2, 2, 2, E.hs.get_kpk_ok a.kyberPreKeyStorePtr kp.preKeyId pa sa,
      getKyberPreKeySpec, [hheap] by
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, by bv_omega, hpa16, hsa16⟩
      · ipm frame
    ipm intro pure kpkFut; ipm intro pure kpkVt; ipm intro hkpk_post
    ipm have [pure hkpk_vt, hkpk_bf, hheap1] from hyp hkpk_post
    subst hkpk_vt
    v5_ipm_do prog_steps_block
    dsimp only [Val.encodeLE, Val.asInt] at *
    ipm have hf500 consuming [H] by Entails.rfl
    ipm have hf4f8 consuming [H1] by Entails.rfl
    -- Re-assemble OptKyberPayloadOwn -> PreKeySignalMessageOwn
    ipm have hct_box consuming [hct_ptr, hct_w] by sepImp_mp_swap _ _
    ipm have hkid consuming [hkid'] by
      Entails.of_eq (congrArg (fun p => ptsToU32 p dqCt kp.preKeyId) (by bv_omega : a.ctPtr + 0xa0#64 = (a.ctPtr + 0x90#64) + 16#64))
    ipm have hkp_opt consuming [hct_box, hkid, hkp_pad4] by
      (show (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
             ptsToU32 ((a.ctPtr + 0x90#64) + 16#64) dqCt kp.preKeyId ∗
             ptsTo ((a.ctPtr + 0x90#64) + 20#64) dqCt pad4) ⊢
          OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt (some kp) from by
        dsimp only [OptKyberPayloadOwn]
        exact Entails.trans (pure_sepConj_intro_left hkp_p Entails.rfl)
          (sepExists_intro (fun p4 => ⌜(a.ctPtr + 0x90#64).toNat + 24 ≤ 2 ^ 64 ∧ p4.length = 4⌝ ∗
            RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
            ptsToU32 ((a.ctPtr + 0x90#64) + 16#64) dqCt kp.preKeyId ∗
            ptsTo ((a.ctPtr + 0x90#64) + 20#64) dqCt p4) pad4))
    ipm have hpm consuming [hkp_opt, hpm_w] by sepImp_mp_swap _ _
    -- Hand off to hsome_k (b114)!
    ipm have h1 consuming [hsome_k] by AtomSep.sepForall_elim _ kp
    ipm have h2 consuming [h1] by AtomSep.sepForall_elim _ kpkFut
    ipm goal apply hyp h2
    ipm goal split left []; · ipm goal pure; trivial
    dsimp only [HeldCtx, MdpPpiEnv, ptsToU64] at *
    ipm frame

/-! ## 6. Main `get_signed_pre_key` Stage A Theorem (`b173 -> b114`) -/

set_option maxHeartbeats 800000 in
/-- Verifies `b173` (`+0x0ec0`): `get_signed_pre_key`, `Future::poll`, future drop (`b177..b181`),
`curve::KeyPair::from_public_and_private` (`b182`), 3-vec cleanup, missing-kyber error (`b552`),
and `get_kyber_pre_key` (`b208`) into `b114` (`Front2c`). -/
theorem mdp_front_get_spk_b173 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) {pa sa : Nat} {wB0 wD0 : BitVec 64}
    {dqCt dqSpk dqFs : Dfrac} {tree : FsTree} {chSpk : DirChanges}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {curr' : Option ProtoSessionData} {Frame : SepProp}
    (ha : MdpArgsValid a)
    (hpa : 1500000 + sops.spkPollPhys ≤ pa) (hsa : 96 + sops.spkPollSlots ≤ sa)
    (hv_spk : DirValidRead tree signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat))
    (hb_spk : SpkFileBounded tree.entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat)) :
    (ctx ∗
     ptsToUninit a.pollSretPtr 48 ∗
     MdpPpiFutErrOwn m a [] curr' ∗
     PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
     DirOwn m.Block a.signedPreKeyStorePtr
       (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
     openatCap ∗ fsTreeOwn dqFs tree ∗
     ptsToUninit (ab 0) 0x90 ∗
     ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
     ptsToUninit (ab 0 + 0x98#64) 0x10 ∗
     ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
     ptsToU64 (ab 0 + 0xb0#64) .full wB0 ∗
     ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
     ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
     ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
     ptsToU64 (ab 0 + 0xd0#64) .full wD0 ∗
     ptsToUninit (ab 0 + 0xd8#64) 0xba8 ∗
     m.Heap pa sa ∗ Frame ∗
     (∀ₛ (paE saE : Nat),
      ⌜(evalGetSignedPreKey tree.entries chSpk pm.signedPreKeyId = none ∨
        (∃ spkRec err,
          evalGetSignedPreKey tree.entries chSpk pm.signedPreKeyId = some spkRec ∧
          curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .error err) ∨
        (∃ spkRec ourSpkKp,
          evalGetSignedPreKey tree.entries chSpk pm.signedPreKeyId = some spkRec ∧
          curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .ok ourSpkKp ∧
          pm.kyberPayload = none)) ∧
       pa - (1500000 + sops.spkPollPhys) ≤ paE ∧ sa - (96 + sops.spkPollSlots) ≤ saE⌝ -∗
      ((PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
        ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit (ab 0) 3200 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.signedPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap paE saE ∗ Frame) -∗ retPost [])) ∗
     (∀ₛ (spkRec : CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure)
         (ourSpkKp : KeyPair) (kp : KyberPayload) (kpkFut wB0' wD0' : BitVec 64) (paO saO : Nat),
      ⌜evalGetSignedPreKey tree.entries chSpk pm.signedPreKeyId = some spkRec ∧
       curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .ok ourSpkKp ∧
       pm.kyberPayload = some kp ∧
       pa - (1500000 + sops.spkPollPhys) ≤ paO ∧ sa - (96 + sops.spkPollSlots) ≤ saO⌝ -∗
      ((ctx ∗
        ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
        MdpPpiEnv pl a ∗
        KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
        ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
        ptsToUninit (a.futPtr + 0x488#64) 0x6a ∗
        ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
        ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
        ptsToU64 (a.futPtr + 0x4f8#64) .full kpkFut ∗
        ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getKyberPreKeyFutVtAtom.id) ∗
        ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
        BoxedFuture16IdOwn m.Block kpkFut a.kyberPreKeyStorePtr kp.preKeyId 0#8 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.signedPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗
        ptsToUninit (ab 0) 0x90 ∗
        ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToUninit (ab 0 + 0x98#64) 0x10 ∗
        ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
        ptsToU64 (ab 0 + 0xb0#64) .full wB0' ∗
        ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
        ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
        ptsToU64 (ab 0 + 0xd0#64) .full wD0' ∗
        ptsToUninit (ab 0 + 0xd8#64) 0xba8 ∗
        m.Heap paO saO ∗ Frame) -∗
       mdpWpBlock pl ctx m pops sops ab retPost tailPost 114
         [.int .w64 kpkFut, .int .w64 (pl.atomAddr getKyberPreKeyFutVtAtom.id),
          .int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64), .int .w64 (a.futPtr + 0x398#64),
          .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64), .int .w64 (a.futPtr + 0x390#64),
          .int .w64 (a.futPtr + 0x4f2#64)]))) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 173
      [.int .w64 a.ctPtr, .int .w64 a.futPtr, .int .w64 a.pollSretPtr,
       .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
       .int .w64 (pl.atomAddr signedPreKeyStoreVtAtom.id),
       .int .w64 a.signedPreKeyStorePtr] := by
  ipm enter as [hctx, hsret, hfut, hpm, hdirSpk, hopen, hfs, hs0, hs90, hu98_10, ha8,
                hsb0, hsb8, hsc0, hsc8, hsd0, hsd8, hheap, hframe, herr_k, hok_k]
  ipm have hctx_h consuming [hctx] by (show ctx ⊢ HeldCtx ctx from Entails.rfl)
  ipm have [hctx_h, hvt_spk] consuming [hctx_h] by heldCtx_proj (vt_slot_get_spk E.hctx)
  ipm have [hspk_id, hpm_w] consuming [hpm] by pksm_borrow_spk_id a.ctPtr dqCt pm innerAddrs
  -- Unpack MdpPpiFutErrOwn to get a.futPtr + 0x4f8/0x500 uninit
  dsimp only [MdpPpiFutErrOwn] at *
  ipm have [hf0, hargs, hrec, h250, h2c0, h2c1, henv, h398, h488, h4f2, h4f3] from hyp hfut
  ipm have [hf4f3_05, hf4f8_2e0] consuming [h4f3] by u_split_ab a.futPtr 0x4f3 5 0x2e0 0x4f8
  ipm have [hf4f8_08, hf500_2d8] consuming [hf4f8_2e0] by u_split_ab a.futPtr 0x4f8 8 0x2d8 0x500
  ipm have [hf500_08, hf508_2d0] consuming [hf500_2d8] by u_split_ab a.futPtr 0x500 8 0x2d0 0x508
  -- Step b173 to get_signed_pre_key (cc=2, 2 -> 2)
  v5_ipm_do (prog_enter; prog_steps)
  have hpa16 : mallocPhysCost 16 ≤ pa := Nat.le_trans (by decide : mallocPhysCost 16 ≤ 500000) (by omega)
  have hsa16 : mallocSlotsCost 16 ≤ sa := Nat.le_trans (by decide : mallocSlotsCost 16 ≤ 32) (by omega)
  mdp_ind_id 2, 2, 2, E.hs.get_spk_ok a.signedPreKeyStorePtr pm.signedPreKeyId pa sa,
    getSignedPreKeySpec, [hheap] by
    ipm goal split left []
    · ipm goal pure; exact ⟨rfl, by bv_omega, hpa16, hsa16⟩
    · ipm frame
  ipm intro pure spkFut; ipm intro pure spkVt; ipm intro hspk_f_post
  ipm have [pure hspk_vt, hspk_bf, hheap1] from hyp hspk_f_post
  subst hspk_vt
  ipm have hpm consuming [hspk_id, hpm_w] by sepImp_mp_swap _ _
  -- Step rest of b173 -> b174, project poll fn from E.hs.vt_get_spk, poll getSignedPreKeyPollSpec!
  v5_ipm_do prog_steps_block
  dsimp only [Val.encodeLE, Val.asInt] at *
  ipm have hf500 consuming [H] by Entails.rfl
  ipm have hf4f8 consuming [H1] by Entails.rfl
  ipm have [hctx_h, hvt_poll] consuming [hctx_h] by heldCtx_proj E.hs.vt_get_spk
  dsimp only [DynFutureVtableLoaded]
  ipm have [_hp0, _hp8, _hp10, hp18] from hyp hvt_poll
  ipm have [hud8_318, hu3f0_890] consuming [hsd8] by u_split_ab (ab 0) 0xd8 0x318 0x890 0x3f0
  ipm have [hu3f0_88, hu448_838] consuming [hu3f0_890] by u_split_ab (ab 0) 0x3f0 88 0x838 0x448
  v5_ipm_do (prog_enter; prog_steps)
  have h3f0_al : (ab 0 + 0x3f0#64).toNat % 8 = 0 := ab0_mod8 hab (off := 0x3f0) (by decide) (by omega)
  have h3f0_88 : (ab 0 + 0x3f0#64).toNat + 88 ≤ 2 ^ 64 := ab0_bound hab (off := 0x3f0) (len := 88) (by omega)
  have hpa1_poll : sops.spkPollPhys ≤ pa - mallocPhysCost 16 := by
    have : mallocPhysCost 16 ≤ 500000 := by decide
    omega
  have hsa1_poll : sops.spkPollSlots ≤ sa - mallocSlotsCost 16 := by
    have : mallocSlotsCost 16 ≤ 32 := by decide
    omega
  mdp_ind_sret 1, 2,
    E.hs.poll_get_spk_ok (ab 0 + 0x3f0#64) spkFut a.signedPreKeyStorePtr pm.signedPreKeyId
      dqSpk dqFs tree chSpk (pa - mallocPhysCost 16) (sa - mallocSlotsCost 16),
    getSignedPreKeyPollSpec, [hu3f0_88, hspk_bf, hdirSpk, hopen, hfs, hheap1] by
    ipm goal split left []
    · ipm goal pure
      exact ⟨rfl, rfl, h3f0_al, h3f0_88, hv_spk, hb_spk, hpa1_poll, hsa1_poll⟩
    · ipm frame
  ipm intro hpoll_post
  ipm have ⟨pure pa2, pure sa2, pure hp2, hres, hspk_bf1, hdirSpk, hopen, hfs, hheap2⟩ from hyp hpoll_post
  have hpa2_ge : pa - (500000 + sops.spkPollPhys) ≤ pa2 := by
    have : mallocPhysCost 16 ≤ 500000 := by decide
    omega
  have hsa2_ge : sa - (32 + sops.spkPollSlots) ≤ sa2 := by
    have : mallocSlotsCost 16 ≤ 32 := by decide
    omega
  -- Reclaim stack scratch slots 0x68, 0x88, 0x90, 0xb0, 0xb8, 0xd0 before b177!
  ipm have [hu00_68, hu68_28] consuming [hs0] by u_split (p := ab 0) (k := 0x90) (m := 0x68) (n := 0x28) (by decide) rfl
  ipm have [hu68_08, hu70_20] consuming [hu68_28] by u_split_ab (ab 0) 0x68 8 0x20 0x70
  ipm have [hu70_18, hu88_08] consuming [hu70_20] by u_split_ab (ab 0) 0x70 0x18 8 0x88
  -- Advance past leading pure op so wpOps starts with Op.load (ElimBupd), then reclaim old slots!
  v5_ipm_do prog_pure
  ipm update hu90_08 consuming [hs90] by u_reclaim8 _ _
  ipm update hub0_08 consuming [hsb0] by u_reclaim8 _ _
  ipm update hub8_08 consuming [hsb8] by u_reclaim8 _ _
  ipm update hud0_08 consuming [hsd0] by u_reclaim8 _ _
  -- Case split on evalGetSignedPreKey
  cases hspk_ev : evalGetSignedPreKey tree.entries chSpk pm.signedPreKeyId with
  | none =>
    dsimp only [PollReadySignedPreKeyResultOwn]
    ipm have ⟨pure tl32, pure htl32, hw_neg1, hspe_any, htl32_pts⟩ from hyp hres
    have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
    have hfut250_48 : (a.futPtr + 0x250#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
    ipm have hspe_rel consuming [hspe_any] by
      relocHead_speAny m.Block ((ab 0 + 0x3f0#64) + 8#64) (a.futPtr + 0x250#64) hfut250_48
    ipm have ⟨pure w0, pure tail40, pure hspe_p, hw0_pts, htl40_pts, hspe_w⟩ from hyp hspe_rel
    rcases hspe_p with ⟨⟨hw0_ne3, hw0_ne2⟩, htl40_len⟩
    ipm have hw0_pts consuming [hw0_pts] by
      Entails.of_eq (congrArg (fun p => ptsToU64 p .full w0) (by bv_omega : (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64))
    have htl40_w5 : ptsTo (((ab 0 + 0x3f0#64) + 8#64) + 8#64) .full tail40 =
        (ptsToU64 (ab 0 + 0x400#64) .full (word64OfBytesLE tail40 0) ∗
         ptsToU64 (ab 0 + 0x408#64) .full (word64OfBytesLE (tail40.drop 8) 0) ∗
         ptsToU64 (ab 0 + 0x410#64) .full (word64OfBytesLE (tail40.drop 16) 0) ∗
         ptsToU64 (ab 0 + 0x418#64) .full (word64OfBytesLE (tail40.drop 24) 0) ∗
         ptsToU64 (ab 0 + 0x420#64) .full (word64OfBytesLE (tail40.drop 32) 0)) := by
      rw [show ((ab 0 + 0x3f0#64) + 8#64) + 8#64 = ab 0 + 0x400#64 by bv_omega,
          split_tail40_words5 (ab 0 + 0x400#64) htl40_len]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ipm have [ht0, ht1, ht2, ht3, ht4] consuming [htl40_pts] by Entails.of_eq htl40_w5
    have htl32_sp : ptsTo ((ab 0 + 0x3f0#64) + 56#64) .full tl32 =
        (ptsToU64 (ab 0 + 0x428#64) .full (word64OfBytesLE tl32 0) ∗
         ptsTo (ab 0 + 0x430#64) .full (tl32.drop 8)) := by
      rw [show (ab 0 + 0x3f0#64) + 56#64 = ab 0 + 0x428#64 by bv_omega,
          split_ptsTo_word64 (ab 0 + 0x428#64) (n := 24) (by omega)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ipm have [h428, h430_24] consuming [htl32_pts] by Entails.of_eq htl32_sp
    v5_ipm_do prog_steps_block
    -- Now at b177: call mdp_drop_spk_fut_b177!
    have h177 := mdp_drop_spk_fut_b177 E ab retPost tailPost a spkFut vecNoneNicheWord
      w0 (word64OfBytesLE tail40 0) (word64OfBytesLE (tail40.drop 8) 0)
      (word64OfBytesLE (tail40.drop 16) 0) (word64OfBytesLE (tail40.drop 24) 0)
      (word64OfBytesLE (tail40.drop 32) 0) (word64OfBytesLE tl32 0) pm.signedPreKeyId (pa := pa2) (sa := sa2)
    dsimp only [mdpWpBlock] at h177
    ipm goal apply by h177
    ipm goal split left [hctx_h]; · ipm goal exact hctx_h
    ipm goal split left [hspk_bf1]; · ipm goal exact hspk_bf1
    ipm goal split left [hf4f8]; · dsimp only [ptsToU64]; ipm goal exact hf4f8
    ipm goal split left [hf500]; · dsimp only [ptsToU64]; ipm goal exact hf500
    ipm goal split left [hw0_pts]; · ipm goal exact hw0_pts
    ipm goal split left [ht0]; · ipm goal exact ht0
    ipm goal split left [ht1]; · ipm goal exact ht1
    ipm goal split left [ht2]; · ipm goal exact ht2
    ipm goal split left [ht3]; · ipm goal exact ht3
    ipm goal split left [ht4]; · ipm goal exact ht4
    ipm goal split left [h428]; · ipm goal exact h428
    ipm goal split left [hu68_08]; · ipm goal exact hu68_08
    ipm goal split left [hu88_08]; · ipm goal exact hu88_08
    ipm goal split left [hu90_08]; · ipm goal exact hu90_08
    ipm goal split left [hub0_08]; · ipm goal exact hub0_08
    ipm goal split left [hub8_08]; · ipm goal exact hub8_08
    ipm goal split left [hud0_08]; · ipm goal exact hud0_08
    ipm goal split left [hheap2]; · ipm goal exact hheap2
    ipm intro [hctx_h, hf4f8, hf500, hw0_pts, ht0, ht1, ht2, ht3, ht4, h428,
               hs68, hs88, hs90, hsb0, hsb8, hsd0, hheap2]
    simp only [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide, ↓reduceIte]
    -- Step b198 -> b199 -> b235 -> mdp_ppi_err_from_b235!
    v5_ipm_do (prog_enter; prog_steps_block)
    v5_ipm_do (prog_enter; prog_steps_block)
    have : ∀ args, AtomSep.IPM.ElimBupd
        (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
          { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
          { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 235 args) :=
      fun _ => ⟨ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (fuel := 16) (by decide +kernel)⟩
    -- Reclaim futPtr + 0x4f8/0x500 and stack slots
    ipm update uf4f8 consuming [hf4f8] by u_reclaim8 _ _
    ipm update uf500 consuming [hf500] by u_reclaim8 _ _
    ipm have uf4f3_0d consuming [hf4f3_05, uf4f8] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 5 8 0x4f8 13)
    ipm have uf4f3_15 consuming [uf4f3_0d, uf500] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 13 8 0x500 21)
    ipm have h4f3_all consuming [uf4f3_15, hf508_2d0] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 21 0x2d0 0x508 0x2e5)
    ipm update u68 consuming [hs68] by u_reclaim8 _ _
    ipm update u88 consuming [hs88] by u_reclaim8 _ _
    ipm update ua8 consuming [ha8] by u_reclaim8 _ _
    ipm update ub8 consuming [hsb8] by u_reclaim8 _ _
    ipm update uc0 consuming [hsc0] by u_reclaim8 _ _
    ipm update uc8 consuming [hsc8] by u_reclaim8 _ _
    ipm update u3f0 consuming [hw_neg1] by u_reclaim8 _ _
    ipm update u3f8 consuming [hw0_pts] by u_reclaim8 _ _
    ipm update u400 consuming [ht0] by u_reclaim8 _ _
    ipm update u408 consuming [ht1] by u_reclaim8 _ _
    ipm update u410 consuming [ht2] by u_reclaim8 _ _
    ipm update u418 consuming [ht3] by u_reclaim8 _ _
    ipm update u420 consuming [ht4] by u_reclaim8 _ _
    ipm update u428 consuming [h428] by u_reclaim8 _ _
    ipm update u430 consuming [h430_24] by forget_ptsTo_len (ab 0 + 0x430#64) (tl32.drop 8) 24 (by simp [htl32.2])
    ipm have m0 consuming [hu00_68, u68] by Entails.of_eq (uninit_merge_0 (ab 0) 0x68 8 0x70)
    ipm have m1 consuming [m0, hu70_18] by Entails.of_eq (uninit_merge_0 (ab 0) 0x70 0x18 0x88)
    ipm have hu00_90 consuming [m1, u88] by Entails.of_eq (uninit_merge_0 (ab 0) 0x88 8 0x90)
    ipm have hu98_18 consuming [hu98_10, ua8] by Entails.of_eq (uninit_merge_off (ab 0) 0x98 0x10 8 0xa8 0x18)
    ipm have hub8_10 consuming [ub8, uc0] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 8 8 0xc0 16)
    ipm have hub8_18 consuming [hub8_10, uc8] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 16 8 0xc8 24)
    ipm have u3f0_16 consuming [u3f0, u3f8] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 8 8 0x3f8 16)
    ipm have u3f0_24 consuming [u3f0_16, u400] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 16 8 0x400 24)
    ipm have u3f0_32 consuming [u3f0_24, u408] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 24 8 0x408 32)
    ipm have u3f0_40 consuming [u3f0_32, u410] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 32 8 0x410 40)
    ipm have u3f0_48 consuming [u3f0_40, u418] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 40 8 0x418 48)
    ipm have u3f0_56 consuming [u3f0_48, u420] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 48 8 0x420 56)
    ipm have u3f0_64 consuming [u3f0_56, u428] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 56 8 0x428 64)
    ipm have u3f0_88 consuming [u3f0_64, u430] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 64 24 0x430 88)
    ipm have ud8_448 consuming [hud8_318, u3f0_88] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x318 88 0x3f0 0x370)
    ipm have ud8_ba8 consuming [ud8_448, hu448_838] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x370 0x838 0x448 0xba8)
    have h235 := mdp_ppi_err_from_b235 E ab retPost tailPost a [] curr' pa2 sa2
      w0 (word64OfBytesLE (tail40.drop 24) 0) a.cxPtr (ab 0 + 3216#64)
      (word64OfBytesLE (tail40.drop 8) 0 >>> 32) (word64OfBytesLE (tail40.drop 24) 0 >>> 8)
      (word64OfBytesLE tail40 0 >>> 32) (word64OfBytesLE tail40 0)
      (word64OfBytesLE (tail40.drop 8) 0) (tail40 := tail40)
      ha hw0_ne2 hw0_ne3 htl40_len rfl rfl rfl rfl rfl rfl
    dsimp only [mdpWpBlock] at h235
    ipm goal apply by h235
    ipm goal split left [hctx_h]; · dsimp only [HeldCtx] at *; ipm goal exact hctx_h
    ipm goal split left [hsret]; · ipm goal exact hsret
    ipm goal split left [hf0, hargs, hrec, h250, h2c0, h2c1, henv, h398, h488, h4f2, h4f3_all]
    · dsimp only [MdpPpiFutErrOwn]; ipm frame
    ipm goal split left [hu00_90, hs90, hu98_18, hsb0, hub8_18, hsd0, ud8_ba8]
    · dsimp only [MdpPpiStackErrOwn]; ipm frame
    ipm goal split left [hspe_w]
    · rw [show (a.futPtr + 0x250#64) + 8#64 = a.futPtr + 0x258#64 by bv_omega]; ipm goal exact hspe_w
    ipm goal split left [hheap2]; · ipm goal exact hheap2
    ipm intro hex
    ipm have herr1 consuming [herr_k] by AtomSep.sepForall_elim _ pa2
    ipm have herr2 consuming [herr1] by AtomSep.sepForall_elim _ sa2
    ipm goal apply hyp herr2
    ipm goal split left []; · ipm goal pure; exact ⟨Or.inl trivial, by omega, by omega⟩
    ipm frame
  | some spkRec =>
    dsimp only [PollReadySignedPreKeyResultOwn]
    ipm have hrec_unp consuming [hres] by signedPreKeyRecord_unpack m.Block (ab 0 + 0x3f0#64) spkRec
    ipm have ⟨pure capPub, pure capPriv, pure capSig, pure pubPtr, pure privPtr, pure sigPtr, pure pad4,
              pure hrec_p, hcPub, hpPub, hlPub, hbsPub, htPub, hcPriv, hpPriv, hlPriv, hbsPriv, htPriv,
              hcSig, hpSig, hlSig, hbsSig, htSig, hts, hid, hpad4⟩ from hyp hrec_unp
    rcases hrec_p with ⟨_, hlp4, hlePub, hcPub63, hpub_ne, hpub_bnd,
                        hlePriv, hcPriv63, hpriv_ne, hpriv_bnd,
                        hleSig, hcSig63, hsig_ne, hsig_bnd⟩
    have hnichePub := cap64_not_niche hcPub63
    -- Normalize SignedPreKeyRecordStructure field offsets to ab 0 + off
    ipm have hpPub consuming [hpPub] by
      Entails.of_eq (congrArg (fun p => ptsToU64 p .full pubPtr) (by bv_omega : (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64))
    ipm have hlPub consuming [hlPub] by
      Entails.of_eq (congrArg (fun p => ptsToU64 p .full (BitVec.ofNat 64 spkRec.publicKey.length)) (by bv_omega : (ab 0 + 0x3f0#64) + 16#64 = ab 0 + 0x400#64))
    ipm have hcPriv consuming [hcPriv] by
      Entails.of_eq (congrArg (fun p => ptsToU64 p .full (BitVec.ofNat 64 capPriv)) (by bv_omega : (ab 0 + 0x3f0#64) + 24#64 = ab 0 + 0x408#64))
    ipm have hpPriv consuming [hpPriv] by
      Entails.of_eq (congrArg (fun p => ptsToU64 p .full privPtr) (by bv_omega : (ab 0 + 0x3f0#64) + 32#64 = ab 0 + 0x410#64))
    ipm have hlPriv consuming [hlPriv] by
      Entails.of_eq (congrArg (fun p => ptsToU64 p .full (BitVec.ofNat 64 spkRec.privateKey.length)) (by bv_omega : (ab 0 + 0x3f0#64) + 40#64 = ab 0 + 0x418#64))
    ipm have hcSig consuming [hcSig] by
      Entails.of_eq (congrArg (fun p => ptsToU64 p .full (BitVec.ofNat 64 capSig)) (by bv_omega : (ab 0 + 0x3f0#64) + 48#64 = ab 0 + 0x420#64))
    ipm have hpSig consuming [hpSig] by
      Entails.of_eq (congrArg (fun p => ptsToU64 p .full sigPtr) (by bv_omega : (ab 0 + 0x3f0#64) + 56#64 = ab 0 + 0x428#64))
    ipm have hlSig consuming [hlSig] by
      Entails.of_eq (congrArg (fun p => ptsToU64 p .full (BitVec.ofNat 64 spkRec.signature.length)) (by bv_omega : (ab 0 + 0x3f0#64) + 64#64 = ab 0 + 0x430#64))
    ipm have hts consuming [hts] by
      Entails.of_eq (congrArg (fun p => ptsToU64 p .full spkRec.timestamp) (by bv_omega : (ab 0 + 0x3f0#64) + 72#64 = ab 0 + 0x438#64))
    ipm have hid consuming [hid] by
      Entails.of_eq (congrArg (fun p => ptsToU32 p .full spkRec.id) (by bv_omega : (ab 0 + 0x3f0#64) + 80#64 = ab 0 + 0x440#64))
    ipm have hpad4 consuming [hpad4] by
      Entails.of_eq (congrArg (fun p => ptsTo p .full pad4) (by bv_omega : (ab 0 + 0x3f0#64) + 84#64 = ab 0 + 0x444#64))
    v5_ipm_do prog_steps_block
    have hne_m2 : (BitVec.ofNat 64 capPub + 2#64 == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h; apply hnichePub.1; dsimp only [resultOkNeg2Word]; bv_solve
    rw [hne_m2]; simp only [Bool.not_false, ↓reduceIte]
    -- Call mdp_drop_spk_fut_b177!
    have h177 := mdp_drop_spk_fut_b177 E ab retPost tailPost a spkFut (BitVec.ofNat 64 capPub)
      pubPtr (BitVec.ofNat 64 spkRec.publicKey.length) (BitVec.ofNat 64 capPriv)
      privPtr (BitVec.ofNat 64 spkRec.privateKey.length) (BitVec.ofNat 64 capSig)
      sigPtr pm.signedPreKeyId (pa := pa2) (sa := sa2)
    dsimp only [mdpWpBlock] at h177
    ipm goal apply by h177
    ipm goal split left [hctx_h]; · ipm goal exact hctx_h
    ipm goal split left [hspk_bf1]; · ipm goal exact hspk_bf1
    ipm goal split left [hf4f8]; · dsimp only [ptsToU64]; ipm goal exact hf4f8
    ipm goal split left [hf500]; · dsimp only [ptsToU64]; ipm goal exact hf500
    ipm goal split left [hpPub]; · ipm goal exact hpPub
    ipm goal split left [hlPub]; · ipm goal exact hlPub
    ipm goal split left [hcPriv]; · ipm goal exact hcPriv
    ipm goal split left [hpPriv]; · ipm goal exact hpPriv
    ipm goal split left [hlPriv]; · ipm goal exact hlPriv
    ipm goal split left [hcSig]; · ipm goal exact hcSig
    ipm goal split left [hpSig]; · ipm goal exact hpSig
    ipm goal split left [hu68_08]; · ipm goal exact hu68_08
    ipm goal split left [hu88_08]; · ipm goal exact hu88_08
    ipm goal split left [hu90_08]; · ipm goal exact hu90_08
    ipm goal split left [hub0_08]; · ipm goal exact hub0_08
    ipm goal split left [hub8_08]; · ipm goal exact hub8_08
    ipm goal split left [hud0_08]; · ipm goal exact hud0_08
    ipm goal split left [hheap2]; · ipm goal exact hheap2
    ipm intro [hctx_h, hf4f8, hf500, hpPub, hlPub, hcPriv, hpPriv, hlPriv, hcSig, hpSig,
               hs68, hs88, hs90, hsb0, hsb8, hsd0, hheap2]
    have hne_m1 : (BitVec.ofNat 64 capPub + 1#64 == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h; apply hnichePub.2; dsimp only [vecNoneNicheWord]; bv_solve
    rw [hne_m1]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Reclaim SignedPreKeyRecordStructure stack slots (0x3f0..0x448) and a.futPtr + 0x4f8/0x500 at b182!
    have : ∀ args, AtomSep.IPM.ElimBupd
        (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
          { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
          { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 182 args) :=
      fun _ => mdp_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 208, [])] .w64 0 _ (by rfl) (by rfl)
    ipm update uf4f8 consuming [hf4f8] by u_reclaim8 _ _
    ipm update uf500 consuming [hf500] by u_reclaim8 _ _
    ipm have uf4f3_0d consuming [hf4f3_05, uf4f8] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 5 8 0x4f8 13)
    ipm have uf4f3_15 consuming [uf4f3_0d, uf500] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 13 8 0x500 21)
    ipm have h4f3_all consuming [uf4f3_15, hf508_2d0] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 21 0x2d0 0x508 0x2e5)
    ipm update u3f0 consuming [hcPub] by u_reclaim8 _ _
    ipm update u3f8 consuming [hpPub] by u_reclaim8 _ _
    ipm update u400 consuming [hlPub] by u_reclaim8 _ _
    ipm update u408 consuming [hcPriv] by u_reclaim8 _ _
    ipm update u410 consuming [hpPriv] by u_reclaim8 _ _
    ipm update u418 consuming [hlPriv] by u_reclaim8 _ _
    ipm update u420 consuming [hcSig] by u_reclaim8 _ _
    ipm update u428 consuming [hpSig] by u_reclaim8 _ _
    ipm update u430 consuming [hlSig] by u_reclaim8 _ _
    ipm update u438 consuming [hts] by u_reclaim8 _ _
    ipm update u440 consuming [hid] by u_reclaim4 _ _
    ipm update u444 consuming [hpad4] by forget_ptsTo_len (ab 0 + 0x444#64) pad4 4 hlp4
    ipm have u3f0_16 consuming [u3f0, u3f8] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 8 8 0x3f8 16)
    ipm have u3f0_24 consuming [u3f0_16, u400] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 16 8 0x400 24)
    ipm have u3f0_32 consuming [u3f0_24, u408] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 24 8 0x408 32)
    ipm have u3f0_40 consuming [u3f0_32, u410] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 32 8 0x410 40)
    ipm have u3f0_48 consuming [u3f0_40, u418] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 40 8 0x418 48)
    ipm have u3f0_56 consuming [u3f0_48, u420] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 48 8 0x420 56)
    ipm have u3f0_64 consuming [u3f0_56, u428] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 56 8 0x428 64)
    ipm have u3f0_72 consuming [u3f0_64, u430] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 64 8 0x430 72)
    ipm have u3f0_80 consuming [u3f0_72, u438] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 72 8 0x438 80)
    ipm have u3f0_84 consuming [u3f0_80, u440] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 80 4 0x440 84)
    ipm have u3f0_88 consuming [u3f0_84, u444] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 84 4 0x444 88)
    ipm have ud8_448 consuming [hud8_318, u3f0_88] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x318 88 0x3f0 0x370)
    ipm have ud8_ba8 consuming [ud8_448, hu448_838] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x370 0x838 0x448 0xba8)
    ipm have [hud8_9c8, huaa0_1e0] consuming [ud8_ba8] by u_split_ab (ab 0) 0xd8 0x9c8 0x1e0 0xaa0
    ipm have [huaa0_72, huae8_198] consuming [huaa0_1e0] by u_split_ab (ab 0) 0xaa0 72 0x198 0xae8
    -- Step b182 and call curve::KeyPair::from_public_and_private (sym=26, cc=13, 4:sret)
    v5_ipm_do (prog_enter; prog_steps)
    have haa0_72 : (ab 0 + 0xaa0#64).toNat + 72 ≤ 2 ^ 64 := ab0_bound hab (off := 0xaa0) (len := 72) (by omega)
    mdp_sret 26, 13, 4,
      E.hproto.curve_kp_serde_ok (ab 0 + 0xaa0#64) pubPtr privPtr .full .full spkRec.publicKey spkRec.privateKey,
      curveKeyPairSerdeFromPubPrivSpec, [huaa0_72, hbsPub, hbsPriv] by
      ipm goal split left []
      · ipm goal pure
        exact ⟨rfl, rfl, rfl, rfl, rfl, by omega, by omega, haa0_72, by omega, by omega⟩
      · ipm frame
    ipm intro hkp_post
    ipm have [hkp_res, hbsPub, hbsPriv] from hyp hkp_post
    -- Advance past leading pure op so wpOps starts with Op.load (ElimBupd), then forget 3 vecs!
    v5_ipm_do prog_pure
    ipm update hblkPub consuming [hbsPub, htPub] by forget_vec_to_opt m.Block pubPtr spkRec.publicKey capPub hlePub hpub_bnd
    ipm update hblkPriv consuming [hbsPriv, htPriv] by forget_vec_to_opt m.Block privPtr spkRec.privateKey capPriv hlePriv hpriv_bnd
    ipm update hblkSig consuming [hbsSig, htSig] by forget_vec_to_opt m.Block sigPtr spkRec.signature capSig hleSig hsig_bnd
    -- Case split on curveKeyPairDecode
    cases hdec : curveKeyPairDecode spkRec.publicKey spkRec.privateKey with
    | error err =>
      dsimp only [CurveKeyPairSerdeResultOwn]
      ipm have ⟨pure p7, pure t16, pure he_p, htag1, hp7, hspe, ht16⟩ from hyp hkp_res
      v5_ipm_do prog_steps_block
      have : ∀ args, AtomSep.IPM.ElimBupd
          (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
            { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
            { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 183 args) :=
        fun _ => mdp_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 2728, [])] .w64 0 _ (by rfl) (by rfl)
      ipm update uaa0 consuming [htag1] by u_reclaim1 _ _
      ipm update uaa1 consuming [hp7] by forget_ptsTo_len ((ab 0 + 0xaa0#64) + 1#64) p7 7 he_p.2.1
      have huaa1_a : ptsToUninit ((ab 0 + 0xaa0#64) + 1#64) 7 = ptsToUninit (ab 0 + 0xaa1#64) 7 := by
        rw [show (ab 0 + 0xaa0#64) + 1#64 = ab 0 + 0xaa1#64 by bv_omega]
      ipm have uaa1 consuming [uaa1] by Entails.of_eq huaa1_a
      ipm have uaa0_8 consuming [uaa0, uaa1] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 1 7 0xaa1 8)
      ipm have hud8_9d0 consuming [hud8_9c8, uaa0_8] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x9c8 8 0xaa0 0x9d0)
      ipm update uad8 consuming [ht16] by forget_ptsTo_len ((ab 0 + 0xaa0#64) + 56#64) t16 16 he_p.2.2
      have huad8_a : ptsToUninit ((ab 0 + 0xaa0#64) + 56#64) 16 = ptsToUninit (ab 0 + 0xad8#64) 16 := by
        rw [show (ab 0 + 0xaa0#64) + 56#64 = ab 0 + 0xad8#64 by bv_omega]
      ipm have uad8 consuming [uad8] by Entails.of_eq huad8_a
      ipm have huad8_1a8 consuming [uad8, huae8_198] by Entails.of_eq (uninit_merge_off (ab 0) 0xad8 16 0x198 0xae8 0x1a8)
      ipm have hspe consuming [hspe] by
        Entails.of_eq (congrArg (fun p => SignalProtocolErrorOwn m.Block p .full err) (by bv_omega : (ab 0 + 0xaa0#64) + 8#64 = ab 0 + 0xaa8#64))
      ipm update ub8 consuming [hsb8] by u_reclaim8 _ _
      ipm update uc0 consuming [hsc0] by u_reclaim8 _ _
      ipm update uc8 consuming [hsc8] by u_reclaim8 _ _
      ipm have hub8_10 consuming [ub8, uc0] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 8 8 0xc0 16)
      ipm have hub8_18 consuming [hub8_10, uc8] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 16 8 0xc8 24)
      have h183 := mdp_spk_err_b183 E ab retPost tailPost a (pa := pa2) (sa := sa2)
        (capPub := capPub) (capPriv := capPriv) (capSig := capSig)
        (pubPtr := pubPtr) (privPtr := privPtr) (sigPtr := sigPtr)
        (curr' := curr') (err := err) ha hcPub63 hcPriv63 hcSig63 hpub_ne hpriv_ne hsig_ne
      dsimp only [mdpWpBlock] at h183
      ipm goal apply by h183
      ipm goal split left [hctx_h]; · dsimp only [HeldCtx] at *; ipm goal exact hctx_h
      ipm goal split left [hsret]; · ipm goal exact hsret
      ipm goal split left [hf0, hargs, hrec, h250, h2c0, h2c1, henv, h398, h488, h4f2, h4f3_all]
      · dsimp only [MdpPpiFutErrOwn]; ipm frame
      ipm goal split left [hu00_68]; · ipm goal exact hu00_68
      ipm goal split left [hs68]; · ipm goal exact hs68
      ipm goal split left [hu70_18]; · ipm goal exact hu70_18
      ipm goal split left [hs88]; · ipm goal exact hs88
      ipm goal split left [hs90]; · ipm goal exact hs90
      ipm goal split left [hu98_10]; · ipm goal exact hu98_10
      ipm goal split left [ha8]; · ipm goal exact ha8
      ipm goal split left [hsb0]; · ipm goal exact hsb0
      ipm goal split left [hub8_18]; · ipm goal exact hub8_18
      ipm goal split left [hsd0]; · ipm goal exact hsd0
      ipm goal split left [hud8_9d0]; · ipm goal exact hud8_9d0
      ipm goal split left [hspe]; · ipm goal exact hspe
      ipm goal split left [huad8_1a8]; · ipm goal exact huad8_1a8
      ipm goal split left [hblkPub]; · ipm goal exact hblkPub
      ipm goal split left [hblkPriv]; · ipm goal exact hblkPriv
      ipm goal split left [hblkSig]; · ipm goal exact hblkSig
      ipm goal split left [hheap2]; · ipm goal exact hheap2
      ipm intro hex
      ipm have herr1 consuming [herr_k] by AtomSep.sepForall_elim _ pa2
      ipm have herr2 consuming [herr1] by AtomSep.sepForall_elim _ sa2
      ipm goal apply hyp herr2
      ipm goal split left []
      · ipm goal pure; exact ⟨Or.inr (Or.inl ⟨spkRec, err, rfl, hdec⟩), by omega, by omega⟩
      · ipm frame
    | ok ourSpkKp =>
      dsimp only [CurveKeyPairSerdeResultOwn]
      ipm have ⟨pure p7, pure ho_p, htag0, hkp64, hp7⟩ from hyp hkp_res
      v5_ipm_do prog_steps_block
      have : ∀ args, AtomSep.IPM.ElimBupd
          (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
            { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
            { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 201 args) :=
        fun _ => mdp_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 2724, [])] .w32 0 _ (by rfl) (by rfl)
      ipm update uae1 consuming [hp7] by forget_ptsTo_len ((ab 0 + 0xaa0#64) + 65#64) p7 7 ho_p.2
      have huae1_a : ptsToUninit ((ab 0 + 0xaa0#64) + 65#64) 7 = ptsToUninit (ab 0 + 0xae1#64) 7 := by
        rw [show (ab 0 + 0xaa0#64) + 65#64 = ab 0 + 0xae1#64 by bv_omega]
      ipm have uae1 consuming [uae1] by Entails.of_eq huae1_a
      ipm have huae1_19f consuming [uae1, huae8_198] by Entails.of_eq (uninit_merge_off (ab 0) 0xae1 7 0x198 0xae8 0x19f)
      ipm have hkp64 consuming [hkp64] by
        Entails.of_eq (congrArg (fun p => KeyPairAt p .full ourSpkKp) (by bv_omega : (ab 0 + 0xaa0#64) + 1#64 = ab 0 + 0xaa1#64))
      have hpa2_21 : mallocPhysCost 21 ≤ pa2 := by
        have : mallocPhysCost 21 ≤ 500000 := by decide
        omega
      have hsa2_21 : mallocSlotsCost 21 ≤ sa2 := by
        have : mallocSlotsCost 21 ≤ 32 := by decide
        omega
      have hpa2_16 : mallocPhysCost 16 ≤ pa2 := by
        have : mallocPhysCost 16 ≤ 500000 := by decide
        omega
      have hsa2_16 : mallocSlotsCost 16 ≤ sa2 := by
        have : mallocSlotsCost 16 ≤ 32 := by decide
        omega
      have h201 := mdp_spk_ok_b201 E hab retPost tailPost a (pa := pa2) (sa := sa2)
        (capPub := capPub) (capPriv := capPriv) (capSig := capSig)
        (pubPtr := pubPtr) (privPtr := privPtr) (sigPtr := sigPtr)
        (dqCt := dqCt) (pm := pm) (innerAddrs := innerAddrs)
        (curr' := curr') (ourSpkKp := ourSpkKp)
        (Frame := DirOwn m.Block a.signedPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ Frame)
        ha hpa2_21 hsa2_21 hpa2_16 hsa2_16 hcPub63 hcPriv63 hcSig63 hpub_ne hpriv_ne hsig_ne
      dsimp only [mdpWpBlock] at h201
      ipm goal apply by h201
      ipm goal split left [hctx_h]; · ipm goal exact hctx_h
      ipm goal split left [hsret]; · ipm goal exact hsret
      ipm goal split left [hf0, hargs, hrec, h250, h2c0, h2c1, henv, h398, h488, h4f2, h4f3_all]
      · dsimp only [MdpPpiFutErrOwn]; ipm frame
      ipm goal split left [hpm]; · ipm goal exact hpm
      ipm goal split left [hu00_68]; · ipm goal exact hu00_68
      ipm goal split left [hs68]; · ipm goal exact hs68
      ipm goal split left [hu70_18]; · ipm goal exact hu70_18
      ipm goal split left [hs88]; · ipm goal exact hs88
      ipm goal split left [hs90]; · ipm goal exact hs90
      ipm goal split left [hu98_10]; · ipm goal exact hu98_10
      ipm goal split left [ha8]; · ipm goal exact ha8
      ipm goal split left [hsb0]; · ipm goal exact hsb0
      ipm goal split left [hsb8]; · ipm goal exact hsb8
      ipm goal split left [hsc0]; · ipm goal exact hsc0
      ipm goal split left [hsc8]; · ipm goal exact hsc8
      ipm goal split left [hsd0]; · ipm goal exact hsd0
      ipm goal split left [hud8_9c8]; · ipm goal exact hud8_9c8
      ipm goal split left [htag0]; · ipm goal exact htag0
      ipm goal split left [hkp64]; · ipm goal exact hkp64
      ipm goal split left [huae1_19f]; · ipm goal exact huae1_19f
      ipm goal split left [hblkPub]; · ipm goal exact hblkPub
      ipm goal split left [hblkPriv]; · ipm goal exact hblkPriv
      ipm goal split left [hblkSig]; · ipm goal exact hblkSig
      ipm goal split left [hheap2]; · ipm goal exact hheap2
      ipm goal split left [hdirSpk, hopen, hfs, hframe]; · ipm frame
      ipm goal split left [herr_k]
      · ipm intro pure hkp_none; ipm intro hex
        ipm have herr1 consuming [herr_k] by AtomSep.sepForall_elim _ (pa2 - mallocPhysCost 21)
        ipm have herr2 consuming [herr1] by AtomSep.sepForall_elim _ (sa2 - mallocSlotsCost 21)
        ipm goal apply hyp herr2
        ipm goal split left []
        · ipm goal pure
          have h1 : mallocPhysCost 21 ≤ 500000 := by decide
          have h2 : mallocSlotsCost 21 ≤ 32 := by decide
          exact ⟨Or.inr (Or.inr ⟨spkRec, ourSpkKp, rfl, hdec, hkp_none⟩), by omega, by omega⟩
        · ipm frame
      · ipm intro pure kp; ipm intro pure kpkFut; ipm intro pure hkp_some; ipm intro h114_in
        ipm have h1 consuming [hok_k] by AtomSep.sepForall_elim _ spkRec
        ipm have h2 consuming [h1] by AtomSep.sepForall_elim _ ourSpkKp
        ipm have h3 consuming [h2] by AtomSep.sepForall_elim _ kp
        ipm have h4 consuming [h3] by AtomSep.sepForall_elim _ kpkFut
        ipm have h5 consuming [h4] by AtomSep.sepForall_elim _ (BitVec.ofNat 64 capSig)
        ipm have h6 consuming [h5] by AtomSep.sepForall_elim _ privPtr
        ipm have h7 consuming [h6] by AtomSep.sepForall_elim _ (pa2 - mallocPhysCost 16)
        ipm have h8 consuming [h7] by AtomSep.sepForall_elim _ (sa2 - mallocSlotsCost 16)
        ipm goal apply hyp h8
        ipm goal split left []
        · ipm goal pure
          have h1 : mallocPhysCost 16 ≤ 500000 := by decide
          have h2 : mallocSlotsCost 16 ≤ 32 := by decide
          exact ⟨rfl, hdec, hkp_some, by omega, by omega⟩
        · ipm frame

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b
