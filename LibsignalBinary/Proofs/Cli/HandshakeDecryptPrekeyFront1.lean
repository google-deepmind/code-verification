/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import LibsignalBinary.Proofs.Cli.HandshakeInitiate1
import LibsignalBinary.Proofs.Common.IpmBalance
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `message_decrypt_prekey` Stage A Part 1 (`Cli.HandshakeDecryptPrekeyFront1`)

ProofLib V5 proofs of shared Stage-A `process_prekey_impl` exit/error bridges
(`b229 -> b234 -> b235 -> b239 -> b240/b241 -> b242 -> b243 / (b247 -> b252 -> b565)`)
and entry `load_session` + `is_trusted_identity` (`b0 -> b103`, plus `Err` exits to
`b574` and `b565`) for `messageDecryptPrekeyClosureAtom` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiCallOk
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fsTreeOwn
  emp_sepConj sepConj_emp sepConj_comm sepConj_assoc
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  sepImp_intro sepImp_mp ptsTo_append ptsTo_nil
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.IPM (ptsTo_reclaim_len)
open ProofLib.V4 (AllocaId Val wpOps)
open ProofLib.Arm64.V4 (arm64V4Arch)
open ProofLib.Core.V5 (MidProg progArch wpBlockTerm_bupd_of_absorbs_false)
open ProofLib.Arm64.V5 (aapcs64GprVals)
open GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecomp (
  cliHsMsgDecryptPrekey_hints cliHsMsgDecryptPrekey_l1
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress IdentityKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom
  libsignal_cli_handshake_cst16_off20Atom libsignal_cli_handshake_cst16_off20AtomId
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word speTagBaseWord isSpeStringTag
  RustVecU8Own RustBoxSliceOwn RustVecVecU8Own IdentityKeyAt KemKeyPairOwn
  SignalProtocolErrorAnyOwn ProtoSessionData OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliAddressOwn PollReadyVecResultOwn DirOwn addressTextBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom
  signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom
  loadSessionFutVtAtom isTrustedIdentityFutVtAtom
  loadSessionSym isTrustedIdentitySym
  DynFutureVtableLoaded noopRetSpec
  DirValidRead dirGetOpt identitiesDirBytes sessionsDirBytes
  evalLoadSession evalPeerIdentity LoadSessionPollResultOwn PollReadyBoolResultOwn
  BoxedFuture24AddrOwn BoxedFuture32TrustOwn
  stores_trait_vtables_of_hrm_ctx
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed16SelfTraitSpec boxed24AddrTraitSpec boxed32Ptr3TraitSpec
  loadSessionSpec loadSessionPollSpec isTrustedIdentitySpec isTrustedIdentityPollSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  dropGlueProcessPrekeyImplNoopSpec drop_glue_process_prekey_impl_noop_ok
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  mallocPhysCost_le_linear mallocSlotsCost_le_const
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  IsVecCapWord split_ptsTo_word64 split_ptsTo_word128 leBytes64_word64_exact
  relocHead_speAny
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (
  relocHead_sessionRecordRawOwn cliAddressOwn_as_ref
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  spe_withString_own stringCloneVecSpec string_clone_vec_ok
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  hrm_ctx_hs_cst16_20 BoxedFutRawOwn boxedFut24Addr_to_raw boxedFut32Trust_to_raw
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter (MdpFutureInitOwn)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpEnv MdpHab MdpArgs MdpArgsValid
  mdpMcs mdpSymAddr mdpEnvCtx mdpWpBlock mdpWpOps
  mdpCheckCalleeGpr mdpCheckCalleeSret mdpCheckIndGpr mdpCheckIndSret
  mdpRegsOfGprs mdpRegsOfSret
  mdp_wp_abi_0 mdp_wp_abi_1 mdp_wp_abi_2 mdp_wp_abi_sret
  mdp_wp_ind_0 mdp_wp_ind_1 mdp_wp_ind_2 mdp_wp_ind_sret
  mdp_envs_rhs mdp_wpBlock_elimBupd_of_pures_load mdp_blk574_exit mdp_blk565_drop_record_and_exit
  sepImp_mp_swap ab0_bound ab0_ne_zero ab0_mod8
  u_split u_merge u_split_ab u_merge_ab
  split_ptsTo_word32 ptsToU32_pair_u64 forget_ptsTo_len u_reclaim8
  ofNat64_ne_zero
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (MdpArgsBlock uninit_merge)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b (
  u_reclaim4 u_reclaim16 tail40_drop4_of_parts mdp_err_from_b247
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off)

/-! ## 1. Pure Bit/Word & Layout Helpers -/

/-- `is_trusted_identity` trust predicate matching `handshakeProcessPrekeyEval`. -/
@[expose] def peerTrustedBool (peerOpt : Option IdentityKey) (ik : IdentityKey) : Bool :=
  match peerOpt with
  | none => true
  | some known => known == ik

theorem u_reclaim1 (p : BitVec 64) (v : BitVec 8) :
    ptsToU8 p .full v ⊢ |==> ptsToUninit p 1 :=
  ptsTo_reclaim_len 1 rfl

theorem sepImp_mp_pair (A B Q : SepProp) : (A ∗ B ∗ ((A ∗ B) -∗ Q)) ⊢ Q :=
  Entails.trans (Entails.of_eq (sepConj_assoc A B _).symm) (sepImp_mp_swap (A ∗ B) Q)

theorem ptsTo_u128_eq_u64_pair (p a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) =
      ptsToU128 p .full (b ++ a) := by
  have h1 := ptsToU64_pair_eq p a b
  have hq : leBytes128 (b ++ a) = leBytes64 a ++ leBytes64 b := by
    rw [← (by simp : word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = b ++ a),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
      List.take_of_length_le (by simp)]
  dsimp only [ptsToU128]; rw [hq, ← h1]

theorem ptsTo_u128_split_u64_pair (p a b : BitVec 64) :
    ptsToU128 p .full (b ++ a) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) :=
  (ptsTo_u128_eq_u64_pair p a b).symm

theorem word64_cons_trunc8 (b : BitVec 8) {rest : List (BitVec 8)} (h : 7 ≤ rest.length) :
    (word64OfBytesLE (b :: rest) 0).truncate 8 = b := by
  rcases rest with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at h
  simp only [word64OfBytesLE, word32OfBytesLE, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  bv_solve

theorem word64_append_left (w : BitVec 64) (rest : List (BitVec 8)) :
    word64OfBytesLE (leBytes64 w ++ rest) 0 = w := by
  have h1 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := leBytes64 w ++ rest) (off := 0) (by simp)
  rw [List.drop_zero, show (leBytes64 w ++ rest).take 8 = leBytes64 w by
    rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]] at h1
  have h2 := congrArg (fun l => word64OfBytesLE l 0) h1
  rwa [AtomSep.Pure.word64OfBytesLE_leBytes64, AtomSep.Pure.word64OfBytesLE_leBytes64] at h2

theorem split_u64_1_4_2_1 (p : BitVec 64) (w : BitVec 64) :
    ptsToU64 p .full w =
      (ptsToU8 p .full (w.truncate 8) ∗
       ptsToU32 (p + 1#64) .full ((w >>> 8).truncate 32) ∗
       ptsToU16 (p + 5#64) .full ((w >>> 40).truncate 16) ∗
       ptsToU8 (p + 7#64) .full ((w >>> 56).truncate 8)) := by
  have heq : leBytes64 w =
      [w.truncate 8] ++
      (leBytes32 ((w >>> 8).truncate 32) ++
       (leBytes16 ((w >>> 40).truncate 16) ++ [((w >>> 56).truncate 8)])) := by
    simp only [leBytes64, leBytes32, leBytes16, List.cons_append, List.nil_append, List.cons.injEq]
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> bv_solve
  dsimp only [ptsToU64, ptsToU32, ptsToU16, ptsToU8]
  rw [heq, ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
  have hl4 : (leBytes32 ((w >>> 8).truncate 32)).length = 4 := rfl
  have hl2 : (leBytes16 ((w >>> 40).truncate 16)).length = 2 := rfl
  simp only [List.length_cons, List.length_nil, hl4, hl2]
  rw [show p + BitVec.ofNat 64 1 = p + 1#64 by rfl,
      show (p + 1#64) + BitVec.ofNat 64 4 = p + 5#64 by bv_omega,
      show (p + 5#64) + BitVec.ofNat 64 2 = p + 7#64 by bv_omega]

theorem split_tail40_words5 (p : BitVec 64) {tail40 : List (BitVec 8)} (hlen : tail40.length = 40) :
    ptsTo p .full tail40 =
      (ptsToU64 p .full (word64OfBytesLE tail40 0) ∗
       ptsToU64 (p + 8#64) .full (word64OfBytesLE (tail40.drop 8) 0) ∗
       ptsToU64 (p + 16#64) .full (word64OfBytesLE (tail40.drop 16) 0) ∗
       ptsToU64 (p + 24#64) .full (word64OfBytesLE (tail40.drop 24) 0) ∗
       ptsToU64 (p + 32#64) .full (word64OfBytesLE (tail40.drop 32) 0)) := by
  rw [split_ptsTo_word64 p (n := 32) (by omega),
      split_ptsTo_word64 (p + 8#64) (n := 24) (by simp [hlen]),
      split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 16) (by simp [hlen]),
      split_ptsTo_word64 (((p + 8#64) + 8#64) + 8#64) (n := 8) (by simp [hlen]),
      split_ptsTo_word64 ((((p + 8#64) + 8#64) + 8#64) + 8#64) (n := 0) (by simp [hlen])]
  have hnil : List.drop 8 (List.drop 8 (List.drop 8 (List.drop 8 (List.drop 8 tail40)))) = [] := by
    simp [hlen]
  rw [hnil, ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem split_tail40_for_exit (p : BitVec 64) {tail40 : List (BitVec 8)} (hlen : tail40.length = 40) :
    ptsTo p .full tail40 =
      (ptsToU32 p .full (word32OfBytesLE tail40 0) ∗
       ptsToU128 (p + 4#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
       ptsToU128 (p + 20#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
       ptsToU32 (p + 36#64) .full (word32OfBytesLE (tail40.drop 36) 0)) := by
  rw [split_ptsTo_word32 p (n := 36) (by omega),
      split_ptsTo_word128 (p + 4#64) (n := 20) (by simp [hlen]),
      split_ptsTo_word128 ((p + 4#64) + 16#64) (n := 4) (by simp [hlen]),
      split_ptsTo_word32 (((p + 4#64) + 16#64) + 16#64) (n := 0) (by simp [hlen])]
  have hnil : List.drop 4 (List.drop 16 (List.drop 16 (List.drop 4 tail40))) = [] := by simp [hlen]
  rw [hnil, ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem split_360_8_40_312 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 360) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
       ptsTo (p + 8#64) .full ((bs.drop 8).take 40) ∗
       ptsTo (p + 48#64) .full (bs.drop 48)) := by
  rw [split_ptsTo_word64 p (n := 352) (by omega)]
  have ht : bs.drop 8 = (bs.drop 8).take 40 ++ (bs.drop 8).drop 40 := (List.take_append_drop 40 _).symm
  have hl1 : ((bs.drop 8).take 40).length = 40 := by simp [h]
  have hl2 : ((bs.drop 8).drop 40).length = 312 := by simp [h]
  conv_lhs => rhs; rw [ht]
  rw [ptsTo_append (addr := p + 8#64) (by rw [hl1, hl2]; decide), hl1,
      show (p + 8#64) + BitVec.ofNat 64 40 = p + 48#64 by bv_omega, List.drop_drop]

theorem spe_withString_sret_wand (block : BitVec 64 → Nat → SepProp)
    (srcPtr dstPtr : BitVec 64) (tagOff : Nat) (s : List (BitVec 8)) (tail16 : List (BitVec 8))
    (hdst48 : dstPtr.toNat + 48 ≤ 2 ^ 64) (htag : isSpeStringTag tagOff = true)
    (ht16 : tail16.length = 16) :
    RustVecU8Own block srcPtr .full s ⊢
      ∃ₛ (tw0 : BitVec 64) (vt16 : List (BitVec 8)),
        ⌜vt16.length = 16⌝ ∗ ptsToU64 srcPtr .full tw0 ∗ ptsTo (srcPtr + 8#64) .full vt16 ∗
        ((ptsToU64 dstPtr .full (speTagBaseWord + BitVec.ofNat 64 tagOff) ∗
          ptsTo (dstPtr + 8#64) .full (leBytes64 tw0 ++ vt16 ++ tail16)) -∗
         SignalProtocolErrorAnyOwn block dstPtr .full) := by
  unfold RustVecU8Own
  refine sepExists_elim fun cap => sepExists_elim fun buf => pure_sepConj_elim_left fun hp => ?_
  have hlen16 : (leBytes64 buf ++ leBytes64 (BitVec.ofNat 64 s.length)).length = 16 := by simp
  refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap))
  refine Entails.trans ?_ (sepExists_intro _ (leBytes64 buf ++ leBytes64 (BitVec.ofNat 64 s.length)))
  rw [pure_eq_emp hlen16, emp_sepConj]
  have h16 := (ptsTo_append (addr := srcPtr + 8#64) (dq := .full) (bs1 := leBytes64 buf)
    (bs2 := leBytes64 (BitVec.ofNat 64 s.length)) (by simp)).symm
  rw [show (leBytes64 buf).length = 8 from rfl,
      show (srcPtr + 8#64) + 8#64 = srcPtr + 16#64 by bv_omega] at h16
  dsimp only [ptsToU64] at h16 ⊢
  simp only [↓reduceIte]
  refine Entails.trans (by sep_rw [Entails.of_eq h16]; sep_perm :
    _ ⊢ ptsTo srcPtr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
         ptsTo (srcPtr + 8#64) .full (leBytes64 buf ++ leBytes64 (BitVec.ofNat 64 s.length)) ∗
        (if cap = 0 then emp
         else ptsTo buf .full s ∗ ptsToUninit (buf + BitVec.ofNat 64 s.length) (cap - s.length) ∗
              block buf cap)) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
  have hdst24 : (dstPtr + 8#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hsp : ptsTo (dstPtr + 8#64) .full
      (leBytes64 (BitVec.ofNat 64 cap) ++ (leBytes64 buf ++ leBytes64 (BitVec.ofNat 64 s.length)) ++ tail16) =
      (ptsTo (dstPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
       ptsTo ((dstPtr + 8#64) + 8#64) .full (leBytes64 buf) ∗
       ptsTo ((dstPtr + 8#64) + 16#64) .full (leBytes64 (BitVec.ofNat 64 s.length)) ∗
       ptsTo (dstPtr + 32#64) .full tail16) := by
    simp only [List.append_assoc]
    rw [ptsTo_append (by simp [ht16]), show (leBytes64 (BitVec.ofNat 64 cap)).length = 8 from rfl,
        ptsTo_append (by simp [ht16]), show (leBytes64 buf).length = 8 from rfl,
        ptsTo_append (by simp [ht16]),
        show (leBytes64 (BitVec.ofNat 64 s.length)).length = 8 from rfl,
        show ((dstPtr + 8#64) + 8#64) + 8#64 = (dstPtr + 8#64) + 16#64 by bv_omega,
        show ((dstPtr + 8#64) + 16#64) + 8#64 = dstPtr + 32#64 by bv_omega]
  rw [hsp]
  have hvec : (ptsTo (dstPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
      ptsTo ((dstPtr + 8#64) + 8#64) .full (leBytes64 buf) ∗
      ptsTo ((dstPtr + 8#64) + 16#64) .full (leBytes64 (BitVec.ofNat 64 s.length)) ∗
      (if cap = 0 then emp
       else ptsTo buf .full s ∗ ptsToUninit (buf + BitVec.ofNat 64 s.length) (cap - s.length) ∗
            block buf cap)) ⊢ RustVecU8Own block (dstPtr + 8#64) .full s := by
    unfold RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ buf)
    rw [pure_eq_emp ⟨hdst24, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩, emp_sepConj]
    dsimp only [ptsToU64]; simp only [↓reduceIte]; sep_perm
  refine Entails.trans ?_ (spe_withString_own block dstPtr tagOff s tail16 hdst48 htag ht16)
  refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_left _ hvec))

private theorem trunc64_append_64 (hi lo : BitVec 64) : BitVec.truncate 64 (hi ++ lo) = lo := by bv_solve

theorem spe_withString_tail40_words (tw0 tw3 tw4 : BitVec 64) {vt16 : List (BitVec 8)}
    (h : vt16.length = 16) :
    let t40 := leBytes64 tw0 ++ vt16 ++ (leBytes64 tw3 ++ leBytes64 tw4)
    word64OfBytesLE t40 0 = tw0 ∧
    word64OfBytesLE (t40.drop 8) 0 = word64OfBytesLE vt16 0 ∧
    word64OfBytesLE (t40.drop 16) 0 = word64OfBytesLE (vt16.drop 8) 0 ∧
    word64OfBytesLE (t40.drop 24) 0 = tw3 ∧
    word64OfBytesLE (t40.drop 32) 0 = tw4 := by
  have hv1 : leBytes64 (word64OfBytesLE vt16 0) = vt16.take 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
  have hv2 : leBytes64 (word64OfBytesLE (vt16.drop 8) 0) = vt16.drop 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [h]), List.drop_zero,
        List.take_of_length_le (by simp [h])]
  have hvt_eq : vt16 = leBytes64 (word64OfBytesLE vt16 0) ++ leBytes64 (word64OfBytesLE (vt16.drop 8) 0) := by
    rw [hv1, hv2, List.take_append_drop]
  have hd8 : ∀ (x : BitVec 64) (r : List (BitVec 8)), (leBytes64 x ++ r).drop 8 = r :=
    fun x r => @List.drop_left _ (leBytes64 x) r
  have hd_add : ∀ (l : List (BitVec 8)) (n : Nat), l.drop (8 + n) = (l.drop 8).drop n :=
    fun l n => (@List.drop_drop _ n 8 l).symm
  dsimp only
  have ht40_assoc : leBytes64 tw0 ++ vt16 ++ (leBytes64 tw3 ++ leBytes64 tw4) =
      leBytes64 tw0 ++ (leBytes64 (word64OfBytesLE vt16 0) ++
        (leBytes64 (word64OfBytesLE (vt16.drop 8) 0) ++ (leBytes64 tw3 ++ leBytes64 tw4))) := by
    conv_lhs => rw [hvt_eq]
    simp only [List.append_assoc]
  rw [ht40_assoc]
  refine ⟨word64_append_left _ _, ?_, ?_, ?_, ?_⟩
  · rw [hd8]; exact word64_append_left _ _
  · rw [show (16 : Nat) = 8 + 8 from rfl, hd_add, hd8, hd8]; exact word64_append_left _ _
  · rw [show (24 : Nat) = 8 + (8 + 8) from rfl, hd_add, hd8, hd_add, hd8, hd8]
    exact word64_append_left _ _
  · rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl, hd_add, hd8, hd_add, hd8, hd_add, hd8, hd8]
    simpa only [List.append_nil] using word64_append_left tw4 []

theorem mdpSymAddr_5 (pl : LinkPlacement) :
    mdpSymAddr pl 5 = pl.atomAddr libsignal_cli_handshake_cst16_off20AtomId := by
  dsimp only [mdpSymAddr, cliHsMsgDecryptPrekey_hints, List.find?]
  simp only [Nat.reduceBEq]
  exact LinkPlacement.resolveTarget_atom_zero _ _

theorem cst16_20_u128 (pl : LinkPlacement) :
    ptsTo (pl.atomAddr libsignal_cli_handshake_cst16_off20AtomId) .discarded
      libsignal_cli_handshake_cst16_off20Atom.bytes =
      ptsToU128 (pl.atomAddr libsignal_cli_handshake_cst16_off20AtomId) .discarded
        (vecNoneNicheWord ++ 0#64) := by
  have heq : libsignal_cli_handshake_cst16_off20Atom.bytes =
      leBytes128 (vecNoneNicheWord ++ 0#64) := by decide
  dsimp only [ptsToU128]; rw [heq]

/-! ## 2. Spatial Bundles & `ElimBupd` Instances -/

/-- Non-persistent wrapper around `ctx` so `.discarded` read-only globals can be projected into
spatial context without `ipm` moving `ctx` into the persistent context prematurely. -/
@[expose] def HeldCtx (P : SepProp) : SepProp := P

/-- `process_prekey_impl` closure environment live in `a.futPtr + 0x2c8 .. 0x488`. -/
@[expose] def MdpPpiEnv (pl : LinkPlacement) (a : MdpArgs) : SepProp :=
  ptsToUninit (a.futPtr + 0x2c8#64) 0x68 ∗
  ptsToU64 (a.futPtr + 0x330#64) .full a.remoteAddrPtr ∗
  ptsToUninit (a.futPtr + 0x338#64) 0x50 ∗
  ptsToU64 (a.futPtr + 0x388#64) .full (a.ctPtr + 200#64) ∗
  ptsToU8 (a.futPtr + 0x390#64) .full 0#8 ∗
  ptsToUninit (a.futPtr + 0x391#64) 7 ∗
  ptsToU64 (a.futPtr + 0x3f8#64) .full a.kyberPreKeyStorePtr ∗
  ptsToU64 (a.futPtr + 0x400#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
  ptsToU64 (a.futPtr + 0x408#64) .full a.preKeyStorePtr ∗
  ptsToU64 (a.futPtr + 0x410#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
  ptsToU64 (a.futPtr + 0x418#64) .full a.identityStorePtr ∗
  ptsToU64 (a.futPtr + 0x420#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
  ptsToUninit (a.futPtr + 0x428#64) 0x40 ∗
  ptsToU64 (a.futPtr + 0x468#64) .full a.ctPtr ∗
  ptsToU64 (a.futPtr + 0x470#64) .full a.remoteAddrPtr ∗
  ptsToU64 (a.futPtr + 0x478#64) .full a.localAddrPtr ∗
  ptsToU64 (a.futPtr + 0x480#64) .full (a.futPtr + 0xe0#64)

/-- `a.futPtr` spatial state entering `mdp_ppi_err_from_b235` / `mdp_ppi_err_from_b234`. -/
@[expose] def MdpPpiFutErrOwn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (a : MdpArgs)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) : SepProp :=
  ptsToUninit a.futPtr 0x70 ∗
  MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
  SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev curr ∗
  ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
  ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
  ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
  MdpPpiEnv pl a ∗
  ptsToUninit (a.futPtr + 0x398#64) 0x60 ∗
  ptsToUninit (a.futPtr + 0x488#64) 0x6a ∗
  ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
  ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5

/-- `ab 0` stack spatial state entering `mdp_ppi_err_from_b235` / `mdp_ppi_err_from_b234`. -/
@[expose] def MdpPpiStackErrOwn (spF : BitVec 64) (a : MdpArgs) (tail40 : List (BitVec 8)) : SepProp :=
  ptsToUninit spF 0x90 ∗
  ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
  ptsToUninit (spF + 0x98#64) 0x18 ∗
  ptsToU64 (spF + 0xb0#64) .full (word64OfBytesLE (tail40.drop 32) 0) ∗
  ptsToUninit (spF + 0xb8#64) 0x18 ∗
  ptsToU64 (spF + 0xd0#64) .full (word64OfBytesLE (tail40.drop 16) 0) ∗
  ptsToUninit (spF + 0xd8#64) 0xba8

/-- `a.futPtr + 0x328 .. 0x391` initialized state during `is_trusted_identity`. -/
private def MdpTrust328Own (pl : LinkPlacement) (a : MdpArgs) : SepProp :=
  ptsToU64 (a.futPtr + 0x328#64) .full a.ctPtr ∗
  ptsToU64 (a.futPtr + 0x330#64) .full a.remoteAddrPtr ∗
  ptsToU64 (a.futPtr + 0x338#64) .full a.localAddrPtr ∗
  ptsToU64 (a.futPtr + 0x340#64) .full (a.futPtr + 0xe0#64) ∗
  ptsToU64 (a.futPtr + 0x348#64) .full a.identityStorePtr ∗
  ptsToU64 (a.futPtr + 0x350#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
  ptsToU64 (a.futPtr + 0x358#64) .full a.preKeyStorePtr ∗
  ptsToU64 (a.futPtr + 0x360#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
  ptsToU64 (a.futPtr + 0x368#64) .full a.signedPreKeyStorePtr ∗
  ptsToU64 (a.futPtr + 0x370#64) .full (pl.atomAddr signedPreKeyStoreVtAtom.id) ∗
  ptsToU64 (a.futPtr + 0x378#64) .full a.kyberPreKeyStorePtr ∗
  ptsToU64 (a.futPtr + 0x380#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
  ptsToU64 (a.futPtr + 0x388#64) .full (a.ctPtr + 200#64) ∗
  ptsToU8 (a.futPtr + 0x390#64) .full 0#8

private theorem reclaim_argsBlock (pl : LinkPlacement) (p : BitVec 64) (a : MdpArgs) :
    MdpArgsBlock pl p a ⊢ |==> ptsToUninit p 0x70 := by
  ipm enter as [h]
  dsimp only [MdpArgsBlock] at *
  ipm have [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13] from hyp h
  ipm update u0 consuming [h0] by u_reclaim8 _ _
  ipm update u1 consuming [h1] by u_reclaim8 _ _
  ipm update u2 consuming [h2] by u_reclaim8 _ _
  ipm update u3 consuming [h3] by u_reclaim8 _ _
  ipm update u4 consuming [h4] by u_reclaim8 _ _
  ipm update u5 consuming [h5] by u_reclaim8 _ _
  ipm update u6 consuming [h6] by u_reclaim8 _ _
  ipm update u7 consuming [h7] by u_reclaim8 _ _
  ipm update u8 consuming [h8] by u_reclaim8 _ _
  ipm update u9 consuming [h9] by u_reclaim8 _ _
  ipm update u10 consuming [h10] by u_reclaim8 _ _
  ipm update u11 consuming [h11] by u_reclaim8 _ _
  ipm update u12 consuming [h12] by u_reclaim8 _ _
  ipm update u13 consuming [h13] by u_reclaim8 _ _
  ipm have m1 consuming [u0, u1] by u_merge (m := 8) (n := 8) (k := 16) rfl rfl
  ipm have m2 consuming [m1, u2] by u_merge (m := 16) (n := 8) (k := 24) rfl rfl
  ipm have m3 consuming [m2, u3] by u_merge (m := 24) (n := 8) (k := 32) rfl rfl
  ipm have m4 consuming [m3, u4] by u_merge (m := 32) (n := 8) (k := 40) rfl rfl
  ipm have m5 consuming [m4, u5] by u_merge (m := 40) (n := 8) (k := 48) rfl rfl
  ipm have m6 consuming [m5, u6] by u_merge (m := 48) (n := 8) (k := 56) rfl rfl
  ipm have m7 consuming [m6, u7] by u_merge (m := 56) (n := 8) (k := 64) rfl rfl
  ipm have m8 consuming [m7, u8] by u_merge (m := 64) (n := 8) (k := 72) rfl rfl
  ipm have m9 consuming [m8, u9] by u_merge (m := 72) (n := 8) (k := 80) rfl rfl
  ipm have m10 consuming [m9, u10] by u_merge (m := 80) (n := 8) (k := 88) rfl rfl
  ipm have m11 consuming [m10, u11] by u_merge (m := 88) (n := 8) (k := 96) rfl rfl
  ipm have m12 consuming [m11, u12] by u_merge (m := 96) (n := 8) (k := 104) rfl rfl
  ipm have m13 consuming [m12, u13] by u_merge (m := 104) (n := 8) (k := 112) rfl rfl
  ipm goal apply by AtomSep.bupd_intro
  ipm goal exact m13

private theorem reclaim_argsBlock_flat (pl : LinkPlacement) (a : MdpArgs) :
    (ptsToU64 (a.futPtr + 0x70#64) .full a.ctPtr ∗
     ptsToU64 (a.futPtr + 0x78#64) .full a.remoteAddrPtr ∗
     ptsToU64 (a.futPtr + 0x80#64) .full a.localAddrPtr ∗
     ptsToU64 (a.futPtr + 0x88#64) .full a.sessionStorePtr ∗
     ptsToU64 (a.futPtr + 0x90#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
     ptsToU64 (a.futPtr + 0x98#64) .full a.identityStorePtr ∗
     ptsToU64 (a.futPtr + 0xa0#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
     ptsToU64 (a.futPtr + 0xa8#64) .full a.preKeyStorePtr ∗
     ptsToU64 (a.futPtr + 0xb0#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
     ptsToU64 (a.futPtr + 0xb8#64) .full a.signedPreKeyStorePtr ∗
     ptsToU64 (a.futPtr + 0xc0#64) .full (pl.atomAddr signedPreKeyStoreVtAtom.id) ∗
     ptsToU64 (a.futPtr + 0xc8#64) .full a.kyberPreKeyStorePtr ∗
     ptsToU64 (a.futPtr + 0xd0#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
     ptsToU64 (a.futPtr + 0xd8#64) .full a.csprngPtr) ⊢
    |==> ptsToUninit (a.futPtr + 0x70#64) 0x70 := by
  have h := reclaim_argsBlock pl (a.futPtr + 0x70#64) a
  simp only [MdpArgsBlock, BitVec.add_assoc, BitVec.reduceAdd] at h
  exact h

private theorem reclaim_trust328 (pl : LinkPlacement) (a : MdpArgs) :
    (ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ ptsToUninit (a.futPtr + 0x2c8#64) 0x60 ∗
     MdpTrust328Own pl a ∗ ptsToUninit (a.futPtr + 0x391#64) 7 ∗
     ptsToUninit (a.futPtr + 0x398#64) 16 ∗ ptsToUninit (a.futPtr + 0x3a8#64) 0x430) ⊢
    |==> (ptsToUninit (a.futPtr + 0x2c1#64) 0xcf ∗ ptsToUninit (a.futPtr + 0x390#64) 1 ∗
          ptsToUninit (a.futPtr + 0x391#64) 0x447) := by
  ipm enter as [u2c1, u2c8, htr, u391, u398, u3a8]
  dsimp only [MdpTrust328Own] at *
  ipm have [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13] from hyp htr
  ipm update v0 consuming [h0] by u_reclaim8 _ _
  ipm update v1 consuming [h1] by u_reclaim8 _ _
  ipm update v2 consuming [h2] by u_reclaim8 _ _
  ipm update v3 consuming [h3] by u_reclaim8 _ _
  ipm update v4 consuming [h4] by u_reclaim8 _ _
  ipm update v5 consuming [h5] by u_reclaim8 _ _
  ipm update v6 consuming [h6] by u_reclaim8 _ _
  ipm update v7 consuming [h7] by u_reclaim8 _ _
  ipm update v8 consuming [h8] by u_reclaim8 _ _
  ipm update v9 consuming [h9] by u_reclaim8 _ _
  ipm update v10 consuming [h10] by u_reclaim8 _ _
  ipm update v11 consuming [h11] by u_reclaim8 _ _
  ipm update v12 consuming [h12] by u_reclaim8 _ _
  ipm update v13 consuming [h13] by u_reclaim1 _ _
  ipm have m0 consuming [u2c1, u2c8] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 7 0x60 0x2c8 0x67)
  ipm have m1 consuming [m0, v0] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0x67 8 0x328 0x6f)
  ipm have m2 consuming [m1, v1] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0x6f 8 0x330 0x77)
  ipm have m3 consuming [m2, v2] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0x77 8 0x338 0x7f)
  ipm have m4 consuming [m3, v3] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0x7f 8 0x340 0x87)
  ipm have m5 consuming [m4, v4] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0x87 8 0x348 0x8f)
  ipm have m6 consuming [m5, v5] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0x8f 8 0x350 0x97)
  ipm have m7 consuming [m6, v6] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0x97 8 0x358 0x9f)
  ipm have m8 consuming [m7, v7] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0x9f 8 0x360 0xa7)
  ipm have m9 consuming [m8, v8] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0xa7 8 0x368 0xaf)
  ipm have m10 consuming [m9, v9] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0xaf 8 0x370 0xb7)
  ipm have m11 consuming [m10, v10] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0xb7 8 0x378 0xbf)
  ipm have m12 consuming [m11, v11] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0xbf 8 0x380 0xc7)
  ipm have m13 consuming [m12, v12] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0xc7 8 0x388 0xcf)
  ipm have n1 consuming [u391, u398] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 7 16 0x398 0x17)
  ipm have n2 consuming [n1, u3a8] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0x17 0x430 0x3a8 0x447)
  ipm goal apply by AtomSep.bupd_intro
  ipm frame

private theorem reclaim_trust328_flat (pl : LinkPlacement) (a : MdpArgs) :
    (ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ ptsToUninit (a.futPtr + 0x2c8#64) 0x60 ∗
     ptsTo (a.futPtr + 0x328#64) .full (leBytes64 a.ctPtr) ∗
     ptsToU64 (a.futPtr + 0x330#64) .full a.remoteAddrPtr ∗
     ptsToU64 (a.futPtr + 0x338#64) .full a.localAddrPtr ∗
     ptsToU64 (a.futPtr + 0x340#64) .full (a.futPtr + 0xe0#64) ∗
     ptsToU64 (a.futPtr + 0x348#64) .full a.identityStorePtr ∗
     ptsToU64 (a.futPtr + 0x350#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
     ptsToU64 (a.futPtr + 0x358#64) .full a.preKeyStorePtr ∗
     ptsToU64 (a.futPtr + 0x360#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
     ptsToU64 (a.futPtr + 0x368#64) .full a.signedPreKeyStorePtr ∗
     ptsToU64 (a.futPtr + 0x370#64) .full (pl.atomAddr signedPreKeyStoreVtAtom.id) ∗
     ptsToU64 (a.futPtr + 0x378#64) .full a.kyberPreKeyStorePtr ∗
     ptsTo (a.futPtr + 0x380#64) .full (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) ∗
     ptsTo (a.futPtr + 0x388#64) .full (leBytes64 (a.ctPtr + 0xc8#64)) ∗
     ptsToU8 (a.futPtr + 0x390#64) .full 0#8 ∗
     ptsToUninit (a.futPtr + 0x391#64) 7 ∗
     ptsToUninit (a.futPtr + 0x398#64) 16 ∗ ptsToUninit (a.futPtr + 0x3a8#64) 0x430) ⊢
    |==> (ptsToUninit (a.futPtr + 0x2c1#64) 0xcf ∗ ptsToUninit (a.futPtr + 0x390#64) 1 ∗
          ptsToUninit (a.futPtr + 0x391#64) 0x447) := by
  have h := reclaim_trust328 pl a
  dsimp only [MdpTrust328Own] at h
  exact Entails.trans (by dsimp only [ptsToU64] at h ⊢; sep_perm) h

private theorem reclaim_ppiEnv_err (pl : LinkPlacement) (a : MdpArgs) :
    (ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗
     ptsToUninit (a.futPtr + 0x398#64) 0x60 ∗ ptsToUninit (a.futPtr + 0x488#64) 0x6a ∗
     ptsToU8 (a.futPtr + 0x4f2#64) .full 1#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5) ⊢
    |==> (ptsToUninit (a.futPtr + 0x2c1#64) 0xcf ∗ ptsToUninit (a.futPtr + 0x390#64) 1 ∗
          ptsToUninit (a.futPtr + 0x391#64) 0x447) := by
  ipm enter as [u2c1, henv, u398, u488, h4f2, u4f3]
  dsimp only [MdpPpiEnv] at *
  ipm have [u2c8, h330, u338, h388, h390, u391, h3f8, h400, h408, h410, h418, h420, u428,
            h468, h470, h478, h480] from hyp henv
  ipm update v330 consuming [h330] by u_reclaim8 _ _
  ipm update v388 consuming [h388] by u_reclaim8 _ _
  ipm update v390 consuming [h390] by u_reclaim1 _ _
  ipm update v3f8 consuming [h3f8] by u_reclaim8 _ _
  ipm update v400 consuming [h400] by u_reclaim8 _ _
  ipm update v408 consuming [h408] by u_reclaim8 _ _
  ipm update v410 consuming [h410] by u_reclaim8 _ _
  ipm update v418 consuming [h418] by u_reclaim8 _ _
  ipm update v420 consuming [h420] by u_reclaim8 _ _
  ipm update v468 consuming [h468] by u_reclaim8 _ _
  ipm update v470 consuming [h470] by u_reclaim8 _ _
  ipm update v478 consuming [h478] by u_reclaim8 _ _
  ipm update v480 consuming [h480] by u_reclaim8 _ _
  ipm update v4f2 consuming [h4f2] by u_reclaim1 _ _
  ipm have m0 consuming [u2c1, u2c8] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 7 0x68 0x2c8 0x6f)
  ipm have m1 consuming [m0, v330] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0x6f 8 0x330 0x77)
  ipm have m2 consuming [m1, u338] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0x77 0x50 0x338 0xc7)
  ipm have m3 consuming [m2, v388] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0xc7 8 0x388 0xcf)
  ipm have n0 consuming [u391, u398] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 7 0x60 0x398 0x67)
  ipm have n1 consuming [n0, v3f8] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0x67 8 0x3f8 0x6f)
  ipm have n2 consuming [n1, v400] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0x6f 8 0x400 0x77)
  ipm have n3 consuming [n2, v408] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0x77 8 0x408 0x7f)
  ipm have n4 consuming [n3, v410] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0x7f 8 0x410 0x87)
  ipm have n5 consuming [n4, v418] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0x87 8 0x418 0x8f)
  ipm have n6 consuming [n5, v420] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0x8f 8 0x420 0x97)
  ipm have n7 consuming [n6, u428] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0x97 0x40 0x428 0xd7)
  ipm have n8 consuming [n7, v468] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0xd7 8 0x468 0xdf)
  ipm have n9 consuming [n8, v470] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0xdf 8 0x470 0xe7)
  ipm have n10 consuming [n9, v478] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0xe7 8 0x478 0xef)
  ipm have n11 consuming [n10, v480] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0xef 8 0x480 0xf7)
  ipm have n12 consuming [n11, u488] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0xf7 0x6a 0x488 0x161)
  ipm have n13 consuming [n12, v4f2] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0x161 1 0x4f2 0x162)
  ipm have n14 consuming [n13, u4f3] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0x162 0x2e5 0x4f3 0x447)
  ipm goal apply by AtomSep.bupd_intro
  ipm frame

private theorem bv_insert_8_56_eq (v27 v21 w : BitVec 64)
    (h27 : v27.truncate 8 = w.truncate 8) (h21 : v21.truncate 56 = (w >>> 8).truncate 56) :
    ProofLib.V4.bvInsertBits 8 56 v27 v21 = w := by
  dsimp only [ProofLib.V4.bvInsertBits]; bv_solve

private theorem bv_insert_32_32_eq (v10 v24 w : BitVec 64)
    (h10 : v10.truncate 32 = w.truncate 32) (h24 : v24.truncate 32 = (w >>> 32).truncate 32) :
    ProofLib.V4.bvInsertBits 32 32 v10 (BitVec.zeroExtend 64 (v24.truncate 32)) = w := by
  dsimp only [ProofLib.V4.bvInsertBits]; bv_solve

private theorem instMdpElimBupdBlk (blkId : Nat)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val}
    (h : ProofLib.Core.V5.blockAbsorbsBupd cliHsMsgDecryptPrekey_l1 16 blkId false = true) :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost blkId args) :=
  ⟨wpBlockTerm_bupd_of_absorbs_false (A := arm64V4Arch) (P := MidProg.empty)
    (ext := mdpEnvCtx pl ctx m pops sops) (cfg := { tlsBase := 0#64 })
    (fn := cliHsMsgDecryptPrekey_l1) (ab := ab) (post := retPost) (tailPost := tailPost)
    (onExit := fun o _ => onExit o) (fuel := 16) (blkId := blkId) (args := args) h⟩

local instance instMdpElimBupdBlk242 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 242 args) :=
  instMdpElimBupdBlk 242 (by decide +kernel)

local instance instMdpElimBupdBlk243 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 243 args) :=
  instMdpElimBupdBlk 243 (by decide +kernel)

local instance instMdpElimBupdBlk235 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 235 args) :=
  instMdpElimBupdBlk 235 (by decide +kernel)

local instance instMdpElimBupdBlk234 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 234 args) :=
  instMdpElimBupdBlk 234 (by decide +kernel)

local instance instMdpElimBupdBlk103 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 103 args) :=
  instMdpElimBupdBlk 103 (by decide +kernel)

/-! ## 3. Shared `process_prekey_impl` Exit & Error Bridges (`b229 .. b242`) -/

/-- `b242` (`+0x1680`) error bridge (`w0 ≠ resultOkNeg2Word`): writes the 48-byte error into
`a.futPtr + 0x250`, packs `SignalProtocolErrorAnyOwn`, and delegates to `mdp_err_from_b247`,
reclaiming the entire local frame `ab 0` (`3200` B) and future frame into `retPost []`. -/
theorem mdp_err_from_b242 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (pa sa : Nat) (w0 : BitVec 64) {v8 v20 v27 v28 v29 v21 v23 v10 v12 : BitVec 64}
    {tail40 : List (BitVec 8)}
    (ha : MdpArgsValid a) (hw0_ne : w0 ≠ resultOkNeg2Word) (ht40 : tail40.length = 40) :
    (⌜v23.truncate 8 = (word64OfBytesLE tail40 0).truncate 8 ∧
      v8.truncate 56 = (word64OfBytesLE tail40 0 >>> 8).truncate 56 ∧
      v20 = word64OfBytesLE (tail40.drop 8) 0 ∧
      v10.truncate 32 = (word64OfBytesLE (tail40.drop 16) 0).truncate 32 ∧
      v12.truncate 32 = (word64OfBytesLE (tail40.drop 16) 0 >>> 32).truncate 32 ∧
      v27 = word64OfBytesLE (tail40.drop 24) 0⌝ ∗
     ctx ∗
     ptsToUninit a.pollSretPtr 48 ∗
     ptsToUninit a.futPtr 0xe0 ∗
     SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev curr ∗
     ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
     ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
     ptsToUninit (a.futPtr + 0x2c1#64) 0xcf ∗
     ptsToUninit (a.futPtr + 0x390#64) 1 ∗
     ptsToUninit (a.futPtr + 0x391#64) 0x447 ∗
     ptsToUninit (ab 0) 0xb0 ∗
     ptsToU64 (ab 0 + 0xb0#64) .full (word64OfBytesLE (tail40.drop 32) 0) ∗
     ptsToUninit (ab 0 + 0xb8#64) 0xbc8 ∗
     ((ptsToU64 (a.futPtr + 0x250#64) .full w0 ∗ ptsTo (a.futPtr + 0x258#64) .full tail40) -∗
       SignalProtocolErrorAnyOwn m.Block (a.futPtr + 0x250#64) .full) ∗
     m.Heap pa sa ∗
     ((PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
       ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
       ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
       ptsToUninit (ab 0) 3200 ∗ m.Heap pa sa) -∗ retPost [])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 242
      [.int .w64 v8, .int .w64 a.futPtr, .int .w64 v20, .int .w64 (ab 0 + 0x380#64),
       .int .w64 v27, .int .w64 v28, .int .w64 v29, .int .w64 v21, .int .w64 w0,
       .int .w64 v23, .int .w64 a.pollSretPtr, .int .w64 v10, .int .w64 v12] := by
  ipm enter as [pure hws, hctx, hsret, hfut0, hrec, h250_70, h2c0, h2c1, h390, h391,
                hu00, hb0, hub8, hspe_w, hheap, hret]
  rcases hws with ⟨h23, h8, h20, h10, h12, h27⟩
  -- Split a.futPtr + 0x250 (0x70 = 48 + 0x40) into 8,8,8,4,4,8,8 + 0x40
  ipm have [h250_08, h258_68] consuming [h250_70] by u_split_ab a.futPtr 0x250 8 0x68 0x258
  ipm have [h258_08, h260_60] consuming [h258_68] by u_split_ab a.futPtr 0x258 8 0x60 0x260
  ipm have [h260_08, h268_58] consuming [h260_60] by u_split_ab a.futPtr 0x260 8 0x58 0x268
  ipm have [h268_04, h26c_54] consuming [h268_58] by u_split_ab a.futPtr 0x268 4 0x54 0x26c
  ipm have [h26c_04, h270_50] consuming [h26c_54] by u_split_ab a.futPtr 0x26c 4 0x50 0x270
  ipm have [h270_08, h278_48] consuming [h270_50] by u_split_ab a.futPtr 0x270 8 0x48 0x278
  ipm have [h278_08, h280_40] consuming [h278_48] by u_split_ab a.futPtr 0x278 8 0x40 0x280
  v5_ipm_do prog_steps_block
  have hne : (!(w0 + 2#64 == 0#64)) = true := by
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
    intro h; apply hw0_ne; dsimp only [resultOkNeg2Word]; bv_omega
  rw [hne]; simp only [↓reduceIte]
  dsimp only [Val.encodeLE, Val.asInt, Val.as64] at *
  have hbfi : ProofLib.V4.bvInsertBits 8 56 v23 v8 = word64OfBytesLE tail40 0 := by
    dsimp only [ProofLib.V4.bvInsertBits]; bv_solve
  have htw2 :
      (ptsTo (a.futPtr + 0x268#64) .full
          (leBytes32 (if _ : ProofLib.V4.W.w32 = ProofLib.V4.W.w32 then v10.truncate 32 else 0#32)) ∗
       ptsTo (a.futPtr + 0x26c#64) .full
          (leBytes32 (if _ : ProofLib.V4.W.w32 = ProofLib.V4.W.w32 then v12.truncate 32 else 0#32))) =
      ptsToU64 (a.futPtr + 0x268#64) .full (word64OfBytesLE (tail40.drop 16) 0) := by
    simp only [↓reduceDIte]
    rw [h10, h12]
    have h := (ptsToU32_pair_u64 (a.futPtr + 0x268#64) (word64OfBytesLE (tail40.drop 16) 0)).symm
    dsimp only [ptsToU32] at h
    rw [show (a.futPtr + 0x268#64) + 4#64 = a.futPtr + 0x26c#64 by bv_omega] at h
    exact h
  ipm have h268_q consuming [H111, H11] by Entails.of_eq htw2
  have h258_eq :
      (ptsTo (a.futPtr + 0x258#64) .full (leBytes64 (ProofLib.V4.bvInsertBits 8 56 v23 v8)) ∗
       ptsTo (a.futPtr + 0x260#64) .full (leBytes64 v20) ∗
       ptsToU64 (a.futPtr + 0x268#64) .full (word64OfBytesLE (tail40.drop 16) 0) ∗
       ptsTo (a.futPtr + 0x270#64) .full (leBytes64 v27) ∗
       ptsTo (a.futPtr + 0x278#64) .full (leBytes64 (word64OfBytesLE (tail40.drop 32) 0))) =
      ptsTo (a.futPtr + 0x258#64) .full tail40 := by
    have h := (split_tail40_words5 (a.futPtr + 0x258#64) ht40).symm
    rw [hbfi, h20, h27]
    dsimp only [ptsToU64] at h ⊢
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
    exact h
  ipm have h258_t40 consuming [H11111, H1111, h268_q, H1, H] by Entails.of_eq h258_eq
  ipm have hspe consuming [H111111, h258_t40, hspe_w] by
    sepImp_mp_pair _ _ _
  -- Split ab 0 + 0xb8 (0xbc8) into 0x2c8 + 36 (0x380..0x3a4) + 0x6fc + 48 (0xaa0..0xad0) + 0x1b0
  ipm have [hub8_2c8, hu380_900] consuming [hub8] by u_split_ab (ab 0) 0xb8 0x2c8 0x900 0x380
  ipm have [hu380_36, hu3a4_8dc] consuming [hu380_900] by u_split_ab (ab 0) 0x380 36 0x8dc 0x3a4
  ipm have [hu3a4_6fc, huaa0_1e0] consuming [hu3a4_8dc] by u_split_ab (ab 0) 0x3a4 0x6fc 0x1e0 0xaa0
  ipm have [huaa0_48, huad0_1b0] consuming [huaa0_1e0] by u_split_ab (ab 0) 0xaa0 48 0x1b0 0xad0
  ipm goal apply by mdp_err_from_b247 E ab retPost tailPost a prev curr pa sa ha
  ipm goal split left [hctx]; · ipm goal exact hctx
  ipm goal split left [hsret]; · ipm goal exact hsret
  ipm goal split left [hrec]; · ipm goal exact hrec
  ipm goal split left [hspe]; · ipm goal exact hspe
  ipm goal split left [h2c0]; · ipm goal exact h2c0
  ipm goal split left [hu380_36]; · ipm goal exact hu380_36
  ipm goal split left [huaa0_48]; · ipm goal exact huaa0_48
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm intro hex
  ipm have [hpoll, hurec, hu250_48, h2c0_1, hu380', huaa0', hheap'] from hyp hex
  -- Reclaim remaining stack & future pieces
  ipm update hub0 consuming [hb0] by u_reclaim8 _ _
  ipm update hu390' consuming [H1111111] by u_reclaim1 _ _
  ipm have hu00_b8 consuming [hu00, hub0] by Entails.of_eq (uninit_merge (ab 0) 0xb0 8 0xb8)
  ipm have hu00_380 consuming [hu00_b8, hub8_2c8] by Entails.of_eq (uninit_merge (ab 0) 0xb8 0x2c8 0x380)
  ipm have hu00_3a4 consuming [hu00_380, hu380'] by Entails.of_eq (uninit_merge (ab 0) 0x380 36 0x3a4)
  ipm have hu00_aa0 consuming [hu00_3a4, hu3a4_6fc] by Entails.of_eq (uninit_merge (ab 0) 0x3a4 0x6fc 0xaa0)
  ipm have hu00_ad0 consuming [hu00_aa0, huaa0'] by Entails.of_eq (uninit_merge (ab 0) 0xaa0 48 0xad0)
  ipm have hu00_3200 consuming [hu00_ad0, huad0_1b0] by Entails.of_eq (uninit_merge (ab 0) 0xad0 0x1b0 3200)
  ipm have hf_250 consuming [hfut0, hurec] by Entails.of_eq (uninit_merge a.futPtr 0xe0 368 0x250)
  ipm have hf_280 consuming [hf_250, hu250_48] by Entails.of_eq (uninit_merge a.futPtr 0x250 48 0x280)
  ipm have hf_2c0 consuming [hf_280, h280_40] by Entails.of_eq (uninit_merge a.futPtr 0x280 0x40 0x2c0)
  ipm have hf_391 consuming [h2c1, hu390'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0xcf 1 0x390 0xd0)
  ipm have hf_517 consuming [hf_391, h391] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0xd0 0x447 0x391 0x517)
  ipm goal apply hyp hret
  ipm frame

/-- `b235` (`+0x1600`) error bridge (`b235 -> b239 (drop_glue) -> b241 -> b242 -> b247 -> b252 -> b565`). -/
theorem mdp_ppi_err_from_b235 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (pa sa : Nat) (w0 v27 v28 v29 v24 v21 v22 v23 v10 : BitVec 64)
    {tail40 : List (BitVec 8)}
    (ha : MdpArgsValid a)
    (hw0_ne3 : w0 ≠ (-3#64 : BitVec 64)) (hw0_ne2 : w0 ≠ resultOkNeg2Word)
    (ht40 : tail40.length = 40)
    (h23 : v23.truncate 32 = (word64OfBytesLE tail40 0).truncate 32)
    (h22 : v22.truncate 32 = (word64OfBytesLE tail40 0 >>> 32).truncate 32)
    (h10 : v10.truncate 32 = (word64OfBytesLE (tail40.drop 8) 0).truncate 32)
    (h24 : v24.truncate 32 = (word64OfBytesLE (tail40.drop 8) 0 >>> 32).truncate 32)
    (h27 : v27.truncate 8 = (word64OfBytesLE (tail40.drop 24) 0).truncate 8)
    (h21 : v21.truncate 56 = (word64OfBytesLE (tail40.drop 24) 0 >>> 8).truncate 56) :
    (ctx ∗
     ptsToUninit a.pollSretPtr 48 ∗
     MdpPpiFutErrOwn m a prev curr ∗
     MdpPpiStackErrOwn (ab 0) a tail40 ∗
     ((ptsToU64 (a.futPtr + 0x250#64) .full w0 ∗ ptsTo (a.futPtr + 0x258#64) .full tail40) -∗
       SignalProtocolErrorAnyOwn m.Block (a.futPtr + 0x250#64) .full) ∗
     m.Heap pa sa ∗
     ((PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
       ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
       ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
       ptsToUninit (ab 0) 3200 ∗ m.Heap pa sa) -∗ retPost [])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 235
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 v27, .int .w64 v28, .int .w64 v29, .int .w64 v24, .int .w64 v21,
       .int .w64 v22, .int .w64 v23, .int .w64 (a.futPtr + 0x4f2#64),
       .int .w64 v10, .int .w64 w0] := by
  ipm enter as [hctx, hsret, hfut, hstk, hspe_w, hheap, hret]
  dsimp only [MdpPpiFutErrOwn, MdpPpiStackErrOwn] at *
  ipm have [hf0, hargs, hrec, h250, h2c0, h2c1, henv, h398, h488, h4f2, h4f3] from hyp hfut
  ipm have [hs0, hs90, hs98, hsb0, hsb8, hsd0, hsd8] from hyp hstk
  v5_ipm_do prog_steps_block
  have hne3 : (!(w0 + 3#64 == 0#64)) = true := by
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
    intro h; apply hw0_ne3; bv_omega
  rw [hne3]; simp only [↓reduceIte]
  v5_ipm_do (prog_enter; prog_steps)
  have h4f2_eq : (a.futPtr + 0x398#64) + 0x15a#64 = a.futPtr + 0x4f2#64 := by bv_omega
  mdp_exec 31, 9, 1, 1,
    drop_glue_process_prekey_impl_noop_ok (a.futPtr + 0x398#64) .full 1#8 E.hctx,
    dropGlueProcessPrekeyImplNoopSpec, [H] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, by decide⟩
    rw [h4f2_eq]; ipm frame
  ipm intro pure _r0; ipm intro h4f2'
  ipm have h4f2_at consuming [h4f2'] by
    Entails.of_eq (by rw [h4f2_eq] : ptsToU8 ((a.futPtr + 0x398#64) + 0x15a#64) .full 1#8 =
      ptsToU8 (a.futPtr + 0x4f2#64) .full 1#8)
  v5_ipm_do prog_steps
  have hne2 : (!(w0 + 2#64 == 0#64)) = true := by
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
    intro h; apply hw0_ne2; dsimp only [resultOkNeg2Word]; bv_omega
  rw [hne2]; simp only [↓reduceIte]
  v5_ipm_do prog_steps_block
  -- Reclaim future & stack into mdp_err_from_b242 shape
  ipm update hargs_u consuming [hargs] by reclaim_argsBlock pl (a.futPtr + 0x70#64) a
  ipm have hf_e0 consuming [hf0, hargs_u] by Entails.of_eq (uninit_merge a.futPtr 0x70 0x70 0xe0)
  ipm update [hu2c1, hu390, hu391] consuming [h2c1, henv, h398, h488, h4f2_at, h4f3] by
    reclaim_ppiEnv_err pl a
  ipm update hs90_u consuming [hs90] by u_reclaim8 _ _
  ipm update hsd0_u consuming [hsd0] by u_reclaim8 _ _
  ipm have hs0_98 consuming [hs0, hs90_u] by Entails.of_eq (uninit_merge (ab 0) 0x90 8 0x98)
  ipm have hs0_b0 consuming [hs0_98, hs98] by Entails.of_eq (uninit_merge (ab 0) 0x98 0x18 0xb0)
  ipm have hsb8_d8 consuming [hsb8, hsd0_u] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 0x18 8 0xd0 0x20)
  ipm have hsb8_bc8 consuming [hsb8_d8, hsd8] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 0x20 0xba8 0xd8 0xbc8)
  ipm goal apply by
    mdp_err_from_b242 E ab retPost tailPost a prev curr pa sa w0 (tail40 := tail40) ha hw0_ne2 ht40
  ipm goal split left []
  · ipm goal pure
    exact ⟨by bv_solve, by bv_solve,
      bv_insert_32_32_eq v10 v24 (word64OfBytesLE (tail40.drop 8) 0) h10 h24,
      by bv_solve, by bv_solve,
      bv_insert_8_56_eq v27 v21 (word64OfBytesLE (tail40.drop 24) 0) h27 h21⟩
  · ipm frame

/-- `b234` (`+0x15f8`) error bridge (`b234 -> b235 -> ... -> b565`). -/
theorem mdp_ppi_err_from_b234 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (pa sa : Nat) (w0 v27 v28 v29 v21 v22 v23 v10 : BitVec 64)
    {tail40 : List (BitVec 8)}
    (ha : MdpArgsValid a)
    (hw0_ne3 : w0 ≠ (-3#64 : BitVec 64)) (hw0_ne2 : w0 ≠ resultOkNeg2Word)
    (ht40 : tail40.length = 40)
    (h23 : v23.truncate 32 = (word64OfBytesLE tail40 0).truncate 32)
    (h22 : v22.truncate 32 = (word64OfBytesLE tail40 0 >>> 32).truncate 32)
    (h10 : v10 = word64OfBytesLE (tail40.drop 8) 0)
    (h27 : v27.truncate 8 = (word64OfBytesLE (tail40.drop 24) 0).truncate 8)
    (h21 : v21.truncate 56 = (word64OfBytesLE (tail40.drop 24) 0 >>> 8).truncate 56) :
    (ctx ∗
     ptsToUninit a.pollSretPtr 48 ∗
     MdpPpiFutErrOwn m a prev curr ∗
     MdpPpiStackErrOwn (ab 0) a tail40 ∗
     ((ptsToU64 (a.futPtr + 0x250#64) .full w0 ∗ ptsTo (a.futPtr + 0x258#64) .full tail40) -∗
       SignalProtocolErrorAnyOwn m.Block (a.futPtr + 0x250#64) .full) ∗
     m.Heap pa sa ∗
     ((PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
       ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
       ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
       ptsToUninit (ab 0) 3200 ∗ m.Heap pa sa) -∗ retPost [])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 234
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 v27, .int .w64 v28, .int .w64 v29, .int .w64 v21, .int .w64 v22,
       .int .w64 v23, .int .w64 (a.futPtr + 0x4f2#64), .int .w64 v10, .int .w64 w0] := by
  ipm enter as [hctx, hsret, hfut, hstk, hspe_w, hheap, hret]
  dsimp only [MdpPpiFutErrOwn] at *
  ipm have [hf0, hargs, hrec, h250, h2c0, h2c1, henv, h398, h488, h4f2, h4f3] from hyp hfut
  ipm have [h488_69, h4f1_1] consuming [h488] by u_split_ab a.futPtr 0x488 0x69 1 0x4f1
  v5_ipm_do prog_steps_block
  dsimp only [Val.encodeLE, Val.asInt] at *
  ipm update h4f1_u consuming [H] by u_reclaim1 _ _
  ipm have h488' consuming [h488_69, h4f1_u] by Entails.of_eq (uninit_merge_off a.futPtr 0x488 0x69 1 0x4f1 0x6a)
  ipm goal apply by
    mdp_ppi_err_from_b235 E ab retPost tailPost a prev curr pa sa w0 v27 v28 v29 (v10 >>> 32) v21 v22 v23 v10
      ha hw0_ne3 hw0_ne2 ht40 h23 h22 (congrArg (BitVec.truncate 32) h10) (by rw [h10]) h27 h21
  dsimp only [MdpPpiFutErrOwn]
  ipm frame

/-- `b229` (`+0x15b0`) `KemKeyPairOwn` drop & error bridge (`b229 -> b230..b233 -> b234 -> ... -> b565`). -/
theorem mdp_ppi_drop_kpk_err_b229 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (pa sa : Nat) (kpkPub kpkSec : List (BitVec 8))
    (w0 v27 v28 v29 v21 v22 v23 v10 : BitVec 64)
    {tail40 : List (BitVec 8)}
    (ha : MdpArgsValid a)
    (hw0_ne3 : w0 ≠ (-3#64 : BitVec 64)) (hw0_ne2 : w0 ≠ resultOkNeg2Word)
    (ht40 : tail40.length = 40)
    (h23 : v23.truncate 32 = (word64OfBytesLE tail40 0).truncate 32)
    (h22 : v22.truncate 32 = (word64OfBytesLE tail40 0 >>> 32).truncate 32)
    (h10 : v10 = word64OfBytesLE (tail40.drop 8) 0)
    (h27 : v27.truncate 8 = (word64OfBytesLE (tail40.drop 24) 0).truncate 8)
    (h21 : v21.truncate 56 = (word64OfBytesLE (tail40.drop 24) 0 >>> 8).truncate 56) :
    (ctx ∗
     ptsToUninit a.pollSretPtr 48 ∗
     ptsToUninit a.futPtr 0x70 ∗
     MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
     SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev curr ∗
     ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
     ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
     ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
     MdpPpiEnv pl a ∗
     ptsToUninit (a.futPtr + 0x398#64) 0x40 ∗
     KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗
     ptsToUninit (a.futPtr + 0x488#64) 0x6a ∗
     ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
     ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
     MdpPpiStackErrOwn (ab 0) a tail40 ∗
     ((ptsToU64 (a.futPtr + 0x250#64) .full w0 ∗ ptsTo (a.futPtr + 0x258#64) .full tail40) -∗
       SignalProtocolErrorAnyOwn m.Block (a.futPtr + 0x250#64) .full) ∗
     m.Heap pa sa ∗
     ((PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
       ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
       ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
       ptsToUninit (ab 0) 3200 ∗ m.Heap pa sa) -∗ retPost [])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 229
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 v27, .int .w64 v28, .int .w64 v29, .int .w64 v21, .int .w64 v22,
       .int .w64 v23, .int .w64 (a.futPtr + 0x4f2#64), .int .w64 v10, .int .w64 w0] := by
  ipm enter as [hctx, hsret, hf0, hargs, hrec, h250, h2c0, h2c1, henv, h398, hkpk,
                h488, h4f2, h4f3, hstk, hspe_w, hheap, hret]
  dsimp only [MdpPpiStackErrOwn, KemKeyPairOwn, RustBoxSliceOwn] at *
  ipm have [hs0, hs90, hs98, hsb0, hsb8, hsd0, hsd8] from hyp hstk
  ipm have [hs98_10, hsa8_8] consuming [hs98] by u_split_ab (ab 0) 0x98 16 8 0xa8
  ipm have [pure hkpk_p, hpub, hsec] from hyp hkpk
  rcases hkpk_p with ⟨_, hpub_len, hsec_len⟩
  ipm have ⟨pure pPub, pure hpPub, hpub_p, hpub_l, hpub_b⟩ from hyp hpub
  ipm have ⟨pure pSec, pure hpSec, hsec_p, hsec_l, hsec_b⟩ from hyp hsec
  simp only [hpub_len, hsec_len,
             show (1568 : Nat) = 0 ↔ False by decide, ↓reduceIte,
             show (3168 : Nat) = 0 ↔ False by decide]
  ipm have [hpub_data, hpub_blk] from hyp hpub_b
  ipm have [hsec_data, hsec_blk] from hyp hsec_b
  ipm have hsec_p' consuming [hsec_p] by
    Entails.of_eq (congrArg (fun p => ptsToU64 p .full pSec)
      (by bv_omega : (a.futPtr + 0x3d8#64) + 16#64 = a.futPtr + 0x3e8#64))
  ipm have hsec_l' consuming [hsec_l] by
    Entails.of_eq (congrArg (fun p => ptsToU64 p .full (BitVec.ofNat 64 3168))
      (by bv_omega : ((a.futPtr + 0x3d8#64) + 16#64) + 8#64 = a.futPtr + 0x3f0#64))
  v5_ipm_do prog_steps_block
  ipm ctx rename H to hsa8_v
  v5_ipm_do (prog_enter; prog_steps)
  ipm update hpub_u consuming [hpub_data] by forget_ptsTo_len pPub kpkPub 1568 hpub_len
  mdp_exec 1, 5, 3, 0, E.deallocOk pPub 1568 pa sa, freeBlockNoRefundSpec,
    [hpub_u, hpub_blk, hheap] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, hpPub.2.2.1⟩
    ipm frame
  ipm intro hheap1
  v5_ipm_do (dsimp only [wpOps]; prog_term)
  v5_ipm_do prog_steps_block
  v5_ipm_do (prog_enter; prog_steps)
  ipm update hsec_u consuming [hsec_data] by forget_ptsTo_len pSec kpkSec 3168 hsec_len
  mdp_exec 1, 5, 3, 0, E.deallocOk pSec 3168 pa sa, freeBlockNoRefundSpec,
    [hsec_u, hsec_blk, hheap1] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, hpSec.2.2.1⟩
    ipm frame
  ipm intro hheap2
  v5_ipm_do (dsimp only [wpOps]; prog_term)
  v5_ipm_do prog_steps_block
  -- Reclaim ab 0 + 0xa8 and futPtr + 0x3d8..0x3f8
  ipm update hsa8_u consuming [H2] by u_reclaim8 _ _
  ipm have hs98' consuming [hs98_10, hsa8_u] by Entails.of_eq (uninit_merge_off (ab 0) 0x98 16 8 0xa8 0x18)
  ipm update u3d8 consuming [hpub_p] by u_reclaim8 _ _
  ipm update u3e0_raw consuming [hpub_l] by u_reclaim8 _ _
  ipm have u3e0 consuming [u3e0_raw] by
    Entails.of_eq (congrArg (fun p => ptsToUninit p 8) (by bv_omega : (a.futPtr + 0x3d8#64) + 8#64 = a.futPtr + 0x3e0#64))
  ipm update u3e8 consuming [hsec_p'] by u_reclaim8 _ _
  ipm update u3f0 consuming [hsec_l'] by u_reclaim8 _ _
  ipm have u398_1 consuming [h398, u3d8] by Entails.of_eq (uninit_merge_off a.futPtr 0x398 0x40 8 0x3d8 0x48)
  ipm have u398_2 consuming [u398_1, u3e0] by Entails.of_eq (uninit_merge_off a.futPtr 0x398 0x48 8 0x3e0 0x50)
  ipm have u398_3 consuming [u398_2, u3e8] by Entails.of_eq (uninit_merge_off a.futPtr 0x398 0x50 8 0x3e8 0x58)
  ipm have u398_4 consuming [u398_3, u3f0] by Entails.of_eq (uninit_merge_off a.futPtr 0x398 0x58 8 0x3f0 0x60)
  ipm goal apply by
    mdp_ppi_err_from_b234 E ab retPost tailPost a prev curr pa sa w0 v27 v28 v29 v21 v22 v23 v10
      ha hw0_ne3 hw0_ne2 ht40 h23 h22 h10 h27 h21
  dsimp only [MdpPpiFutErrOwn, MdpPpiStackErrOwn]
  ipm frame

/-- `b235` (`+0x1600`) `Ok` bridge (`b235 -> b239 (drop_glue) -> b240 -> b242 -> b243`):
writes `pko20` into `a.futPtr + 0x258`, writes `a.ctPtr + 0xc8#64` into `ab 0 + 0xb0#64`,
reclaims all `process_prekey_impl` fut/stack slots, and hands off cleanly to Stage B `b243`! -/
theorem mdp_ppi_ok_from_b235 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (v27 v24 v21 v22 v23 v10 wB0 wD0 : BitVec 64) {pko20 : List (BitVec 8)}
    (hpko : pko20.length = 20)
    (h23 : v23.truncate 32 = (word64OfBytesLE pko20 0).truncate 32)
    (h22 : v22.truncate 32 = (word64OfBytesLE pko20 0 >>> 32).truncate 32)
    (h10 : v10.truncate 32 = (word64OfBytesLE (pko20.drop 8) 0).truncate 32)
    (h24 : v24.truncate 32 = (word64OfBytesLE (pko20.drop 8) 0 >>> 32).truncate 32)
    (hd0 : wD0.truncate 32 = word32OfBytesLE (pko20.drop 16) 0) :
    (MdpPpiFutErrOwn m a prev curr ∗
     ptsToUninit (ab 0) 0x90 ∗
     ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
     ptsToUninit (ab 0 + 0x98#64) 0x18 ∗
     ptsToU64 (ab 0 + 0xb0#64) .full wB0 ∗
     ptsToUninit (ab 0 + 0xb8#64) 0x18 ∗
     ptsToU64 (ab 0 + 0xd0#64) .full wD0 ∗
     ptsToUninit (ab 0 + 0xd8#64) 0xba8 ∗
     ((ptsToUninit a.futPtr 0x70 ∗
       MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev curr ∗
       ptsToUninit (a.futPtr + 0x250#64) 8 ∗
       ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
       ptsToUninit (a.futPtr + 0x26c#64) 0x2c ∗
       ptsToUninit (a.futPtr + 0x298#64) 20 ∗
       ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
       ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
       ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
       ptsToUninit (ab 0) 0xb0 ∗
       ptsToU64 (ab 0 + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
       ptsToUninit (ab 0 + 0xb8#64) 0xbc8) -∗
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 243
        [.int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64), .int .w64 a.remoteAddrPtr,
         .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64), .int .w64 v21,
         .int .w64 resultOkNeg2Word, .int .w64 a.pollSretPtr])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 235
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 v27, .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
       .int .w64 v24, .int .w64 v21, .int .w64 v22, .int .w64 v23,
       .int .w64 (a.futPtr + 0x4f2#64), .int .w64 v10, .int .w64 resultOkNeg2Word] := by
  ipm enter as [hfut, hs0, hs90, hs98, hsb0, hsb8, hsd0, hsd8, hk]
  dsimp only [MdpPpiFutErrOwn, MdpPpiEnv] at *
  ipm have [hf0, hargs, hrec, h250, h2c0, h2c1, henv, h398, h488, h4f2, h4f3] from hyp hfut
  ipm have [u2c8, h330, u338, h388, h390, u391, h3f8, h400, h408, h410, h418, h420, u428,
            h468, h470, h478, h480] from hyp henv
  v5_ipm_do prog_steps_block
  simp only [show (!(resultOkNeg2Word + 3#64 == 0#64)) = true by decide, ↓reduceIte]
  v5_ipm_do (prog_enter; prog_steps)
  have h4f2_eq : (a.futPtr + 0x398#64) + 0x15a#64 = a.futPtr + 0x4f2#64 := by bv_omega
  mdp_exec 31, 9, 1, 1,
    drop_glue_process_prekey_impl_noop_ok (a.futPtr + 0x398#64) .full 1#8 E.hctx,
    dropGlueProcessPrekeyImplNoopSpec, [H] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, by decide⟩
    rw [h4f2_eq]; ipm frame
  ipm intro pure _r0; ipm intro h4f2'
  ipm have h4f2_at consuming [h4f2'] by
    Entails.of_eq (by rw [h4f2_eq] : ptsToU8 ((a.futPtr + 0x398#64) + 0x15a#64) .full 1#8 =
      ptsToU8 (a.futPtr + 0x4f2#64) .full 1#8)
  v5_ipm_do prog_steps
  simp only [show (!(resultOkNeg2Word + 2#64 == 0#64)) = false by decide, Bool.false_eq_true, ↓reduceIte]
  -- Split a.futPtr + 0x250 (0x70) for b242 stores
  ipm have [h250_08, h258_68] consuming [h250] by u_split_ab a.futPtr 0x250 8 0x68 0x258
  ipm have [h258_08, h260_60] consuming [h258_68] by u_split_ab a.futPtr 0x258 8 0x60 0x260
  ipm have [h260_08, h268_58] consuming [h260_60] by u_split_ab a.futPtr 0x260 8 0x58 0x268
  ipm have [h268_04, h26c_54] consuming [h268_58] by u_split_ab a.futPtr 0x268 4 0x54 0x26c
  ipm have [h26c_04, h270_50] consuming [h26c_54] by u_split_ab a.futPtr 0x26c 4 0x50 0x270
  ipm have [h270_08, h278_48] consuming [h270_50] by u_split_ab a.futPtr 0x270 8 0x48 0x278
  ipm have [h278_08, h280_40] consuming [h278_48] by u_split_ab a.futPtr 0x278 8 0x40 0x280
  v5_ipm_do prog_steps_block
  v5_ipm_do prog_steps_block
  simp only [show (!(resultOkNeg2Word + 2#64 == 0#64)) = false by decide, Bool.false_eq_true, ↓reduceIte]
  dsimp only [Val.encodeLE, Val.asInt, Val.as64, ProofLib.V4.bvInsertBits, ↓reduceDIte] at *
  -- Pack pko20 at a.futPtr + 0x258..0x26c
  have hpko_eq : (ptsToU64 (a.futPtr + 0x258#64) .full (word64OfBytesLE pko20 0) ∗
      ptsToU64 (a.futPtr + 0x260#64) .full (word64OfBytesLE (pko20.drop 8) 0) ∗
      ptsToU32 (a.futPtr + 0x268#64) .full (word32OfBytesLE (pko20.drop 16) 0)) =
      ptsTo (a.futPtr + 0x258#64) .full pko20 := by
    rw [split_ptsTo_word64 (a.futPtr + 0x258#64) (n := 12) (by omega),
        split_ptsTo_word64 ((a.futPtr + 0x258#64) + 8#64) (n := 4) (by simp [hpko]),
        split_ptsTo_word32 (((a.futPtr + 0x258#64) + 8#64) + 8#64) (n := 0) (by simp [hpko])]
    have hnil : List.drop 4 (List.drop 8 (List.drop 8 pko20)) = [] := by simp [hpko]
    rw [hnil, ptsTo_nil, sepConj_emp]
    simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  have h258_w :
      (v23 &&& ~~~(BitVec.ofNat 64 (2 ^ 56 - 1) <<< 8) |||
        ((BitVec.zeroExtend 64 (BitVec.truncate 32 v23) ||| v22 <<< 32) >>> 8 &&&
          BitVec.ofNat 64 (2 ^ 56 - 1)) <<< 8) =
      word64OfBytesLE pko20 0 := by bv_solve
  have h260_w :
      (v10 &&& ~~~(BitVec.ofNat 64 (2 ^ 32 - 1) <<< 32) |||
        (BitVec.zeroExtend 64 (BitVec.truncate 32 v24) &&&
          BitVec.ofNat 64 (2 ^ 32 - 1)) <<< 32) =
      word64OfBytesLE (pko20.drop 8) 0 := by bv_solve
  have hpko_pts_eq :
      (ptsTo (a.futPtr + 600#64) .full
          (leBytes64 (v23 &&& ~~~(BitVec.ofNat 64 (2 ^ 56 - 1) <<< 8) |||
            ((BitVec.zeroExtend 64 (BitVec.truncate 32 v23) ||| v22 <<< 32) >>> 8 &&&
              BitVec.ofNat 64 (2 ^ 56 - 1)) <<< 8)) ∗
       ptsTo (a.futPtr + 608#64) .full
          (leBytes64 (v10 &&& ~~~(BitVec.ofNat 64 (2 ^ 32 - 1) <<< 32) |||
            (BitVec.zeroExtend 64 (BitVec.truncate 32 v24) &&&
              BitVec.ofNat 64 (2 ^ 32 - 1)) <<< 32)) ∗
       ptsTo (a.futPtr + 616#64) .full
          (leBytes32 (if _ : ProofLib.V4.W.w32 = ProofLib.V4.W.w32 then BitVec.truncate 32 wD0 else 0#32))) =
      ptsTo (a.futPtr + 600#64) .full pko20 := by
    simp only [↓reduceDIte]
    rw [h258_w, h260_w, hd0]
    exact hpko_eq
  ipm have hpko_pts consuming [H11111, H1111, H111] by Entails.of_eq hpko_pts_eq
  -- Reclaim unused future & stack slots
  ipm update u250_8 consuming [H111111] by u_reclaim8 _ _
  ipm update u26c_4 consuming [H11] by u_reclaim4 _ _
  ipm update u270_8 consuming [H1] by u_reclaim8 _ _
  ipm update u278_8 consuming [H] by u_reclaim8 _ _
  ipm have u26c_12 consuming [u26c_4, u270_8] by Entails.of_eq (uninit_merge_off a.futPtr 0x26c 4 8 0x270 12)
  ipm have u26c_20 consuming [u26c_12, u278_8] by Entails.of_eq (uninit_merge_off a.futPtr 0x26c 12 8 0x278 20)
  ipm have u26c_54 consuming [u26c_20, h280_40] by Entails.of_eq (uninit_merge_off a.futPtr 0x26c 20 0x40 0x280 0x54)
  ipm have [u26c_2c, u298_28] consuming [u26c_54] by u_split_ab a.futPtr 0x26c 0x2c 40 0x298
  ipm have [u298_20, u2ac_20] consuming [u298_28] by u_split_ab a.futPtr 0x298 20 20 0x2ac
  ipm update u390_1 consuming [H1111111] by u_reclaim1 _ _
  ipm update u330 consuming [h330] by u_reclaim8 _ _
  ipm update u388 consuming [h388] by u_reclaim8 _ _
  ipm update u3f8 consuming [h3f8] by u_reclaim8 _ _
  ipm update u400 consuming [h400] by u_reclaim8 _ _
  ipm update u408 consuming [h408] by u_reclaim8 _ _
  ipm update u410 consuming [h410] by u_reclaim8 _ _
  ipm update u418 consuming [h418] by u_reclaim8 _ _
  ipm update u420 consuming [h420] by u_reclaim8 _ _
  ipm update u468 consuming [h468] by u_reclaim8 _ _
  ipm update u470 consuming [h470] by u_reclaim8 _ _
  ipm update u478 consuming [h478] by u_reclaim8 _ _
  ipm update u480 consuming [h480] by u_reclaim8 _ _
  ipm update u4f2 consuming [h4f2_at] by u_reclaim1 _ _
  ipm have m0 consuming [h2c1, u2c8] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 7 0x68 0x2c8 0x6f)
  ipm have m1 consuming [m0, u330] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0x6f 8 0x330 0x77)
  ipm have m2 consuming [m1, u338] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0x77 0x50 0x338 0xc7)
  ipm have m3 consuming [m2, u388] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0xc7 8 0x388 0xcf)
  ipm have m4 consuming [m3, u390_1] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0xcf 1 0x390 0xd0)
  ipm have m5 consuming [m4, u391] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0xd0 7 0x391 0xd7)
  ipm have m6 consuming [m5, h398] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0xd7 0x60 0x398 0x137)
  ipm have m7 consuming [m6, u3f8] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0x137 8 0x3f8 0x13f)
  ipm have m8 consuming [m7, u400] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0x13f 8 0x400 0x147)
  ipm have m9 consuming [m8, u408] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0x147 8 0x408 0x14f)
  ipm have m10 consuming [m9, u410] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0x14f 8 0x410 0x157)
  ipm have m11 consuming [m10, u418] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0x157 8 0x418 0x15f)
  ipm have m12 consuming [m11, u420] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0x15f 8 0x420 0x167)
  ipm have m13 consuming [m12, u428] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0x167 0x40 0x428 0x1a7)
  ipm have m14 consuming [m13, u468] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0x1a7 8 0x468 0x1af)
  ipm have m15 consuming [m14, u470] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0x1af 8 0x470 0x1b7)
  ipm have m16 consuming [m15, u478] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0x1b7 8 0x478 0x1bf)
  ipm have m17 consuming [m16, u480] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0x1bf 8 0x480 0x1c7)
  ipm have m18 consuming [m17, h488] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0x1c7 0x6a 0x488 0x231)
  ipm have m19 consuming [m18, u4f2] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0x231 1 0x4f2 0x232)
  ipm have m20 consuming [m19, h4f3] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 0x232 0x2e5 0x4f3 0x517)
  ipm update us90 consuming [hs90] by u_reclaim8 _ _
  ipm update usd0 consuming [hsd0] by u_reclaim8 _ _
  ipm have us0_98 consuming [hs0, us90] by Entails.of_eq (uninit_merge (ab 0) 0x90 8 0x98)
  ipm have us0_b0 consuming [us0_98, hs98] by Entails.of_eq (uninit_merge (ab 0) 0x98 0x18 0xb0)
  ipm have usb8_d8 consuming [hsb8, usd0] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 0x18 8 0xd0 0x20)
  ipm have usb8_bc8 consuming [usb8_d8, hsd8] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 0x20 0xba8 0xd8 0xbc8)
  ipm goal apply hyp hk
  ipm frame

/-! ## 4. `is_trusted_identity` (`b82 -> b103 / b565`) & Entry `load_session` (`b0 -> b103 / b574 / b565`) -/

/-- Drops `isTrustedIdentityFut` (`b86 -> b87 -> b88 -> b89 -> b90`), preserving `bs40`
at `ab 0 + 0x3f8` and exposing the 6 saved u64 slots at `ab 0 + 0xa8..0xd8`. -/
private theorem mdp_drop_trust_fut_b86 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) (trFut w0 : BitVec 64) {bs40 : List (BitVec 8)}
    {paT saT : Nat} (hbs40_len : bs40.length = 40) :
    (ctx ∗
     ptsTo (ab 0 + 0x3f8#64) .full bs40 ∗
     ptsToUninit (ab 0 + 0xa8#64) 16 ∗
     ptsToUninit (ab 0 + 0xb8#64) 16 ∗
     ptsToUninit (ab 0 + 0xc8#64) 16 ∗
     ptsToU64 (a.futPtr + 0x398#64) .full trFut ∗
     ptsToU64 (a.futPtr + 0x3a0#64) .full (pl.atomAddr isTrustedIdentityFutVtAtom.id) ∗
     BoxedFuture32TrustOwn m.Block trFut a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 200#64) 1#8 1#8 ∗
     m.Heap paT saT ∗
     ((ptsTo (ab 0 + 0x3f8#64) .full bs40 ∗
       ptsToU64 (ab 0 + 0xa8#64) .full (((word64OfBytesLE (bs40.drop 16) 0 >>> 32).truncate 32).zeroExtend 64) ∗
       ptsToU64 (ab 0 + 0xb0#64) .full (word64OfBytesLE (bs40.drop 32) 0) ∗
       ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
       ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
       ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
       ptsToU64 (ab 0 + 0xd0#64) .full (((word64OfBytesLE (bs40.drop 16) 0).truncate 32).zeroExtend 64) ∗
       ptsToU64 (a.futPtr + 0x398#64) .full trFut ∗
       ptsToU64 (a.futPtr + 0x3a0#64) .full (pl.atomAddr isTrustedIdentityFutVtAtom.id) ∗
       m.Heap paT saT) -∗
       mdpWpBlock pl ctx m pops sops ab retPost tailPost 90
         [.int .w64 a.futPtr,
          .int .w64 (word64OfBytesLE (bs40.drop 8) 0),
          .int .w64 (((word64OfBytesLE bs40 0 >>> 8).truncate 32).zeroExtend 64),
          .int .w64 (word64OfBytesLE (bs40.drop 24) 0),
          .int .w64 (((word64OfBytesLE bs40 0 >>> 56).truncate 8).zeroExtend 64),
          .int .w64 (ab 0 + 3216#64),
          .int .w64 trFut,
          .int .w64 w0,
          .int .w64 (((word64OfBytesLE bs40 0).truncate 8).zeroExtend 64),
          .int .w64 (((word64OfBytesLE bs40 0 >>> 40).truncate 16).zeroExtend 64)])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 86
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64), .int .w64 (a.futPtr + 0x390#64),
       .int .w64 w0] := by
  ipm enter as [hctx, hbs40, hua8, hub8, huc8, h398_tr, h3a0_tr, htr_fut1, hheapT, hk]
  have hctx_split : ctx ⊢ HeldCtx ctx ∗
      DynFutureVtableLoaded pl isTrustedIdentityFutVtAtom
        LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.isTrustedIdentityPollAtom 32 :=
    Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono Entails.rfl E.hs.vt_is_trusted_id)
  ipm have [hctx_s, hfut_vt] consuming [hctx] by hctx_split
  dsimp only [DynFutureVtableLoaded] at *
  ipm have [pure _hvt_p, hvt0, hvt8, hvt10, hvt18] from hyp hfut_vt
  ipm have [h3f8, h400, h408, h410, h418] consuming [hbs40] by
    Entails.of_eq (by
      have h := split_tail40_words5 (ab 0 + 0x3f8#64) hbs40_len
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have [h3f8_b0, h3f9_w, h3fd_h, h3ff_b] consuming [h3f8] by
    Entails.of_eq (by
      have h := split_u64_1_4_2_1 (ab 0 + 0x3f8#64) (word64OfBytesLE bs40 0)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have [h408_lo, h40c_hi] consuming [h408] by
    Entails.of_eq (by
      have h := ptsToU32_pair_u64 (ab 0 + 0x408#64) (word64OfBytesLE (bs40.drop 16) 0)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have [hua8_8, hub0_8] consuming [hua8] by u_split_ab (ab 0) 0xa8 8 8 0xb0
  ipm have [hub8_8, huc0_8] consuming [hub8] by u_split_ab (ab 0) 0xb8 8 8 0xc0
  ipm have [huc8_8, hud0_8] consuming [huc8] by u_split_ab (ab 0) 0xc8 8 8 0xd0
  ipm have hvt0_s consuming [hvt0] by Entails.rfl
  v5_ipm_do (prog_enter; prog_steps)
  have hdrop_ne : pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.cliDropGlueGetIdentityClosureAtom.id ≠ 0#64 →
      (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.cliDropGlueGetIdentityClosureAtom.id == 0#64) = false :=
    beq_eq_false_iff_ne.mpr
  -- Either drop fn ptr is null (straight to b88) or non-null (b87 noop -> b88):
  suffices h88 :
      (ptsTo (ab 0 + 0xa8#64) .full (leBytes64 (((word64OfBytesLE (bs40.drop 16) 0 >>> 32).truncate 32).zeroExtend 64)) ∗
       ptsTo (ab 0 + 0xb0#64) .full (leBytes64 (word64OfBytesLE (bs40.drop 32) 0)) ∗
       ptsTo (ab 0 + 0xb8#64) .full (leBytes64 (a.futPtr + 0x390#64)) ∗
       ptsTo (ab 0 + 0xc0#64) .full (leBytes64 a.cxPtr) ∗
       ptsTo (ab 0 + 0xc8#64) .full (leBytes64 a.pollSretPtr) ∗
       ptsTo (ab 0 + 0xd0#64) .full (leBytes64 (((word64OfBytesLE (bs40.drop 16) 0).truncate 32).zeroExtend 64)) ∗
       ptsTo (ab 0 + 0x3f8#64) .full bs40 ∗
       ptsToU64 (a.futPtr + 0x398#64) .full trFut ∗
       ptsToU64 (a.futPtr + 0x3a0#64) .full (pl.atomAddr isTrustedIdentityFutVtAtom.id) ∗
       BoxedFuture32TrustOwn m.Block trFut a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 200#64) 1#8 1#8 ∗
       m.Heap paT saT ∗
       HeldCtx ctx ∗
       ((ptsTo (ab 0 + 0x3f8#64) .full bs40 ∗
         ptsToU64 (ab 0 + 0xa8#64) .full (((word64OfBytesLE (bs40.drop 16) 0 >>> 32).truncate 32).zeroExtend 64) ∗
         ptsToU64 (ab 0 + 0xb0#64) .full (word64OfBytesLE (bs40.drop 32) 0) ∗
         ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
         ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
         ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
         ptsToU64 (ab 0 + 0xd0#64) .full (((word64OfBytesLE (bs40.drop 16) 0).truncate 32).zeroExtend 64) ∗
         ptsToU64 (a.futPtr + 0x398#64) .full trFut ∗
         ptsToU64 (a.futPtr + 0x3a0#64) .full (pl.atomAddr isTrustedIdentityFutVtAtom.id) ∗
         m.Heap paT saT) -∗
         mdpWpBlock pl ctx m pops sops ab retPost tailPost 90
           [.int .w64 a.futPtr,
            .int .w64 (word64OfBytesLE (bs40.drop 8) 0),
            .int .w64 (((word64OfBytesLE bs40 0 >>> 8).truncate 32).zeroExtend 64),
            .int .w64 (word64OfBytesLE (bs40.drop 24) 0),
            .int .w64 (((word64OfBytesLE bs40 0 >>> 56).truncate 8).zeroExtend 64),
            .int .w64 (ab 0 + 3216#64),
            .int .w64 trFut,
            .int .w64 w0,
            .int .w64 (((word64OfBytesLE bs40 0).truncate 8).zeroExtend 64),
            .int .w64 (((word64OfBytesLE bs40 0 >>> 40).truncate 16).zeroExtend 64)])) ⊢
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 88
        [.int .w64 a.futPtr,
         .int .w64 (word64OfBytesLE (bs40.drop 8) 0),
         .int .w64 (((word64OfBytesLE bs40 0 >>> 8).truncate 32).zeroExtend 64),
         .int .w64 (word64OfBytesLE (bs40.drop 24) 0),
         .int .w64 (((word64OfBytesLE bs40 0 >>> 56).truncate 8).zeroExtend 64),
         .int .w64 (ab 0 + 3216#64),
         .int .w64 (pl.atomAddr isTrustedIdentityFutVtAtom.id),
         .int .w64 trFut,
         .int .w64 w0,
         .int .w64 (((word64OfBytesLE bs40 0).truncate 8).zeroExtend 64),
         .int .w64 (((word64OfBytesLE bs40 0 >>> 40).truncate 16).zeroExtend 64)] by
    dsimp only [Val.encodeLE, Val.asInt, Val.as64] at *
    have hbs40_eq :
        (ptsToU8 (ab 0 + 0x3f8#64) .full (BitVec.truncate 8 (word64OfBytesLE bs40 0)) ∗
         ptsToU32 (ab 0 + 0x3f9#64) .full (BitVec.truncate 32 (word64OfBytesLE bs40 0 >>> 8)) ∗
         ptsToU16 (ab 0 + 0x3fd#64) .full (BitVec.truncate 16 (word64OfBytesLE bs40 0 >>> 40)) ∗
         ptsToU8 (ab 0 + 0x3ff#64) .full (BitVec.truncate 8 (word64OfBytesLE bs40 0 >>> 56)) ∗
         ptsToU64 (ab 0 + 0x400#64) .full (word64OfBytesLE (bs40.drop 8) 0) ∗
         ptsToU32 (ab 0 + 0x408#64) .full (BitVec.truncate 32 (word64OfBytesLE (bs40.drop 16) 0)) ∗
         ptsToU32 (ab 0 + 0x40c#64) .full (BitVec.truncate 32 (word64OfBytesLE (bs40.drop 16) 0 >>> 32)) ∗
         ptsToU64 (ab 0 + 0x410#64) .full (word64OfBytesLE (bs40.drop 24) 0) ∗
         ptsToU64 (ab 0 + 0x418#64) .full (word64OfBytesLE (bs40.drop 32) 0)) =
        ptsTo (ab 0 + 0x3f8#64) .full bs40 := by
      have h1 := (split_u64_1_4_2_1 (ab 0 + 0x3f8#64) (word64OfBytesLE bs40 0)).symm
      have h2 := (ptsToU32_pair_u64 (ab 0 + 0x408#64) (word64OfBytesLE (bs40.drop 16) 0)).symm
      have h3 := (split_tail40_words5 (ab 0 + 0x3f8#64) hbs40_len).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3
      rw [← h1, ← h2] at h3
      simp only [sepConj_assoc] at h3
      exact h3
    ipm have hbs40_re consuming [h3f8_b0, h3f9_w, h3fd_h, h3ff_b, h400, h408_lo, h40c_hi, h410, h418] by
      Entails.of_eq hbs40_eq
    dsimp only [mdpWpBlock] at *
    cases (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.cliDropGlueGetIdentityClosureAtom.id == 0#64)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps)
      mdp_ind 4, 1, 1, E.hs.fut_drop_noop_ok, noopRetSpec, [] by ipm frame
      ipm intro pure _r0; ipm intro _
      v5_ipm_do (dsimp only [wpOps]; prog_term)
      ipm goal apply by h88
      ipm frame
    · simp only [↓reduceIte]
      ipm goal apply by h88
      ipm frame
  clear hdrop_ne
  ipm enter as [ha8, hb0, hb8, hc0, hc8, hd0, hbs40_re, h398_tr, h3a0_tr, htr_fut1, hheapT, hctx_s, hk]
  ipm have hfut_vt consuming [hctx_s] by
    Entails.trans (Entails.rfl : HeldCtx ctx ⊢ ctx) E.hs.vt_is_trusted_id
  dsimp only [DynFutureVtableLoaded] at *
  ipm have [pure _hvt_p2, _hvt0, hvt8, hvt10, _hvt18] from hyp hfut_vt
  ipm have hvt8_s consuming [hvt8] by Entails.rfl
  v5_ipm_do prog_steps_block
  ipm have hvt10_s consuming [hvt10] by Entails.rfl
  v5_ipm_do (prog_enter; prog_steps)
  ipm update htr_raw consuming [htr_fut1] by boxedFut32Trust_to_raw m.Block trFut _ _ _ _ _
  dsimp only [BoxedFutRawOwn] at *
  ipm have [pure htr_raw_p, htr_u32, htr_blk] from hyp htr_raw
  rcases htr_raw_p with ⟨htr_ne, _, _⟩
  mdp_exec 1, 5, 3, 0, E.deallocOk trFut 32 paT saT, freeBlockNoRefundSpec,
    [htr_u32, htr_blk, hheapT] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, htr_ne⟩
    ipm frame
  ipm intro hheapT'
  v5_ipm_do (dsimp only [wpOps]; prog_term)
  ipm goal apply hyp hk
  dsimp only [ptsToU64]
  ipm frame

set_option maxHeartbeats 600000 in
private theorem mdp_trust_from_b82 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) {pa1 sa1 : Nat} {w23 w25 : BitVec 64} {tail352 : List (BitVec 8)}
    {prev : List (List (BitVec 8))} {curr : Option ProtoSessionData}
    {dqCt dqR dqIdPeers dqFs : Dfrac} {tree : FsTree} {ik : IdentityKey}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chIdPeers : DirChanges}
    {Frame : SepProp}
    (ha : MdpArgsValid a) (hid_80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hrn_len : rName.length ≤ 8180)
    (hv_peers : DirValidRead tree identitiesDirBytes chIdPeers rName)
    (hpa1 : 1300000 + sops.pollPhys ≤ pa1) (hsa1 : 96 + sops.pollSlots ≤ sa1)
    (htl352 : tail352.length = 352) :
    (ctx ∗
     ptsToUninit a.pollSretPtr 48 ∗
     ptsToUninit a.futPtr 0x70 ∗
     MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
     ptsToUninit (a.futPtr + 0xe0#64) 16 ∗
     ptsTo (a.futPtr + 0xf0#64) .full tail352 ∗
     ((ptsToU64 (a.futPtr + 0xe0#64) .full w25 ∗
       ptsTo (a.futPtr + 0xe8#64) .full (leBytes64 w23 ++ tail352)) -∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev curr) ∗
     ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
     ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
     ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
     ptsToUninit (ab 0) 3200 ∗
     CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
     IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt ik ∗
     DirOwn m.Block (a.identityStorePtr + 40#64)
       (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dqIdPeers chIdPeers ∗
     openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa1 sa1 ∗ Frame ∗
     (∀ₛ (paE saE : Nat),
       ⌜(evalPeerIdentity tree.entries chIdPeers rName = none ∨
         ∃ pOpt, evalPeerIdentity tree.entries chIdPeers rName = some pOpt ∧
           peerTrustedBool pOpt ik = false) ∧
        pa1 - (1300000 + sops.pollPhys) ≤ paE ∧ sa1 - (96 + sops.pollSlots) ≤ saE⌝ -∗
       ((PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
         ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
         ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
         ptsToUninit (ab 0) 3200 ∗
         CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
         IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt ik ∗
         DirOwn m.Block (a.identityStorePtr + 40#64)
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dqIdPeers chIdPeers ∗
         openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap paE saE ∗ Frame) -∗ retPost [])) ∗
     (∀ₛ (peerOpt : Option IdentityKey) (pa2 sa2 : Nat) (wB0 wD0 : BitVec 64),
       ⌜evalPeerIdentity tree.entries chIdPeers rName = some peerOpt ∧
        peerTrustedBool peerOpt ik = true ∧
        pa1 - (1300000 + sops.pollPhys) ≤ pa2 ∧ sa1 - (96 + sops.pollSlots) ≤ sa2⌝ -∗
       ((ctx ∗
         ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗
         MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev curr ∗
         ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
         ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
         ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
         ptsToUninit (a.futPtr + 0x2c8#64) 0x68 ∗
         ptsToU64 (a.futPtr + 0x330#64) .full a.remoteAddrPtr ∗
         ptsToUninit (a.futPtr + 0x338#64) 0x50 ∗
         ptsToU64 (a.futPtr + 0x388#64) .full (a.ctPtr + 200#64) ∗
         ptsToU8 (a.futPtr + 0x390#64) .full 0#8 ∗
         ptsToUninit (a.futPtr + 0x391#64) 0x161 ∗
         ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
         ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
         ptsToUninit (ab 0) 0xa8 ∗
         ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
         ptsToU64 (ab 0 + 0xb0#64) .full wB0 ∗
         ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
         ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
         ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
         ptsToU64 (ab 0 + 0xd0#64) .full wD0 ∗
         ptsToUninit (ab 0 + 0xd8#64) 0xba8 ∗
         CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
         IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt ik ∗
         DirOwn m.Block (a.identityStorePtr + 40#64)
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dqIdPeers chIdPeers ∗
         openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2 ∗ Frame) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 103
          [.int .w64 a.kyberPreKeyStorePtr, .int .w64 a.futPtr, .int .w64 a.pollSretPtr,
           .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
           .int .w64 (pl.atomAddr signedPreKeyStoreVtAtom.id),
           .int .w64 a.signedPreKeyStorePtr, .int .w64 (a.futPtr + 0xe0#64),
           .int .w64 a.ctPtr, .int .w64 (pl.atomAddr kyberPreKeyStoreVtAtom.id),
           .int .w64 a.preKeyStorePtr, .int .w64 a.remoteAddrPtr,
           .int .w64 (pl.atomAddr preKeyStoreVtAtom.id), .int .w64 a.localAddrPtr,
           .int .w64 a.identityStorePtr, .int .w64 (pl.atomAddr identityStoreVtAtom.id)]))) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 82
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64), .int .w64 (a.futPtr + 0xe0#64),
       .int .w64 w23, .int .w64 w25] := by
  ipm enter as [hctx, hsret, hf0, hargs, he0_16, hf0_352, hrec_w, h250, h2c0, h2c1,
                hu_all, haddr, hik, hdirP, hocap, htree, hheap, hframe, herr_k, hok_k]
  ipm have hheld consuming [hctx] by (Entails.rfl : ctx ⊢ HeldCtx ctx)
  have hheld_id_vt : HeldCtx ctx ⊢ HeldCtx ctx ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x30#64) .discarded
        (pl.symAddr isTrustedIdentitySym) := by
    dsimp only [HeldCtx]
    refine Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right _ ?_)
    refine Entails.trans (stores_trait_vtables_of_hrm_ctx E.hctx) ?_
    dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.StoresTraitVtablesLoaded]
    sep_frame
  have hheld_fut_vt : HeldCtx ctx ⊢ HeldCtx ctx ∗
      DynFutureVtableLoaded pl isTrustedIdentityFutVtAtom
        LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.isTrustedIdentityPollAtom 32 := by
    dsimp only [HeldCtx]
    exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right _ E.hs.vt_is_trusted_id)
  -- Repack MdpArgsBlock at futPtr+0x70 into 128-bit chunks matching b82 loads:
  -- b82 loads q@[+0x70], x@[+0x80], q@[+0x98], q@[+0xa8], q@[+0xb8], q@[+0xc8]
  simp only [MdpArgsBlock, BitVec.add_assoc, BitVec.reduceAdd] at *
  ipm have [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13] from hyp hargs
  ipm have hq70 consuming [ha0, ha1] by
    Entails.of_eq (by
      have h := ptsTo_u128_eq_u64_pair (a.futPtr + 0x70#64) a.ctPtr a.remoteAddrPtr
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have hq98 consuming [ha5, ha6] by
    Entails.of_eq (by
      have h := ptsTo_u128_eq_u64_pair (a.futPtr + 0x98#64) a.identityStorePtr (pl.atomAddr identityStoreVtAtom.id)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have hqa8 consuming [ha7, ha8] by
    Entails.of_eq (by
      have h := ptsTo_u128_eq_u64_pair (a.futPtr + 0xa8#64) a.preKeyStorePtr (pl.atomAddr preKeyStoreVtAtom.id)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have hqb8 consuming [ha9, ha10] by
    Entails.of_eq (by
      have h := ptsTo_u128_eq_u64_pair (a.futPtr + 0xb8#64) a.signedPreKeyStorePtr (pl.atomAddr signedPreKeyStoreVtAtom.id)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have hqc8 consuming [ha11, ha12] by
    Entails.of_eq (by
      have h := ptsTo_u128_eq_u64_pair (a.futPtr + 0xc8#64) a.kyberPreKeyStorePtr (pl.atomAddr kyberPreKeyStoreVtAtom.id)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  -- Split futPtr + 0x2c1 (0x517) for b82..b83 stores
  ipm have [u2c1, u2c8_510] consuming [h2c1] by u_split_ab a.futPtr 0x2c1 7 0x510 0x2c8
  ipm have [u2c8_10, u2d8_500] consuming [u2c8_510] by u_split_ab a.futPtr 0x2c8 16 0x500 0x2d8
  ipm have [u2d8_08, u2e0_4f8] consuming [u2d8_500] by u_split_ab a.futPtr 0x2d8 8 0x4f8 0x2e0
  ipm have [u2e0_08, u2e8_4f0] consuming [u2e0_4f8] by u_split_ab a.futPtr 0x2e0 8 0x4f0 0x2e8
  ipm have [u2e8_10, u2f8_4e0] consuming [u2e8_4f0] by u_split_ab a.futPtr 0x2e8 16 0x4e0 0x2f8
  ipm have [u2f8_10, u308_4d0] consuming [u2f8_4e0] by u_split_ab a.futPtr 0x2f8 16 0x4d0 0x308
  ipm have [u308_10, u318_4c0] consuming [u308_4d0] by u_split_ab a.futPtr 0x308 16 0x4c0 0x318
  ipm have [u318_10, u328_4b0] consuming [u318_4c0] by u_split_ab a.futPtr 0x318 16 0x4b0 0x328
  ipm have [u328_08, u330_4a8] consuming [u328_4b0] by u_split_ab a.futPtr 0x328 8 0x4a8 0x330
  ipm have [u330_10, u340_498] consuming [u330_4a8] by u_split_ab a.futPtr 0x330 16 0x498 0x340
  ipm have [u340_10, u350_488] consuming [u340_498] by u_split_ab a.futPtr 0x340 16 0x488 0x350
  ipm have [u350_10, u360_478] consuming [u350_488] by u_split_ab a.futPtr 0x350 16 0x478 0x360
  ipm have [u360_10, u370_468] consuming [u360_478] by u_split_ab a.futPtr 0x360 16 0x468 0x370
  ipm have [u370_10, u380_458] consuming [u370_468] by u_split_ab a.futPtr 0x370 16 0x458 0x380
  ipm have [u380_08, u388_450] consuming [u380_458] by u_split_ab a.futPtr 0x380 8 0x450 0x388
  ipm have [u388_08, u390_448] consuming [u388_450] by u_split_ab a.futPtr 0x388 8 0x448 0x390
  ipm have [u390_01, u391_447] consuming [u390_448] by u_split_ab a.futPtr 0x390 1 0x447 0x391
  ipm have [u391_07, u398_440] consuming [u391_447] by u_split_ab a.futPtr 0x391 7 0x440 0x398
  ipm have [u398_08, u3a0_438] consuming [u398_440] by u_split_ab a.futPtr 0x398 8 0x438 0x3a0
  ipm have [u3a0_08, u3a8_430] consuming [u3a0_438] by u_split_ab a.futPtr 0x3a0 8 0x430 0x3a8
  ipm have [he0_8, he8_8] consuming [he0_16] by u_split_ab a.futPtr 0xe0 8 8 0xe8
  -- Step b82
  v5_ipm_do prog_steps_block
  dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128, ↓reduceDIte] at *
  ipm have h390_0 consuming [H] by (Entails.rfl : _ ⊢ ptsToU8 (a.futPtr + 0x390#64) .full 0#8)
  -- Repack SessionRecordRawOwn at futPtr + 0xe0
  ipm have he8_360 consuming [H11111111, hf0_352] by
    (show (ptsTo (a.futPtr + 0xe8#64) .full (leBytes64 w23) ∗ ptsTo (a.futPtr + 0xf0#64) .full tail352) ⊢
        ptsTo (a.futPtr + 0xe8#64) .full (leBytes64 w23 ++ tail352) from
      Entails.of_eq (by
        have hm := (ptsTo_append (addr := a.futPtr + 0xe8#64) (dq := .full)
          (bs1 := leBytes64 w23) (bs2 := tail352) (by simp [htl352])).symm
        rw [show (leBytes64 w23).length = 8 from rfl,
            show (a.futPtr + 0xe8#64) + 8#64 = a.futPtr + 0xf0#64 by bv_omega] at hm
        exact hm))
  ipm have hrec consuming [H111111111, he8_360, hrec_w] by
    sepImp_mp_pair _ _ _
  -- Split b82's 128-bit stores at futPtr + 0x2c8..0x328 so b83 can read aligned 128-bit & 64-bit chunks
  ipm have [h2c8, h2d0] consuming [H1111111] by
    Entails.of_eq (by
      have h := ptsTo_u128_split_u64_pair (a.futPtr + 0x2c8#64) a.ctPtr a.remoteAddrPtr
      dsimp only [ptsToU128] at h; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have [h2e8, h2f0] consuming [H11111] by
    Entails.of_eq (by
      have h := ptsTo_u128_split_u64_pair (a.futPtr + 0x2e8#64) a.identityStorePtr (pl.atomAddr identityStoreVtAtom.id)
      dsimp only [ptsToU128] at h; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have [h2f8, h300] consuming [H1111] by
    Entails.of_eq (by
      have h := ptsTo_u128_split_u64_pair (a.futPtr + 0x2f8#64) a.preKeyStorePtr (pl.atomAddr preKeyStoreVtAtom.id)
      dsimp only [ptsToU128] at h; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have [h308, h310] consuming [H11] by
    Entails.of_eq (by
      have h := ptsTo_u128_split_u64_pair (a.futPtr + 0x308#64) a.signedPreKeyStorePtr (pl.atomAddr signedPreKeyStoreVtAtom.id)
      dsimp only [ptsToU128] at h; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have [h318, h320] consuming [H1] by
    Entails.of_eq (by
      have h := ptsTo_u128_split_u64_pair (a.futPtr + 0x318#64) a.kyberPreKeyStorePtr (pl.atomAddr kyberPreKeyStoreVtAtom.id)
      dsimp only [ptsToU128] at h; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have hq2d0 consuming [h2d0, H111111] by
    Entails.of_eq (by
      have h := ptsTo_u128_eq_u64_pair (a.futPtr + 0x2d0#64) a.remoteAddrPtr a.localAddrPtr
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have hq2e0 consuming [H111, h2e8] by
    Entails.of_eq (by
      have h := ptsTo_u128_eq_u64_pair (a.futPtr + 0x2e0#64) (a.futPtr + 0xe0#64) a.identityStorePtr
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have hq2f0 consuming [h2f0, h2f8] by
    Entails.of_eq (by
      have h := ptsTo_u128_eq_u64_pair (a.futPtr + 0x2f0#64) (pl.atomAddr identityStoreVtAtom.id) a.preKeyStorePtr
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have hq300 consuming [h300, h308] by
    Entails.of_eq (by
      have h := ptsTo_u128_eq_u64_pair (a.futPtr + 0x300#64) (pl.atomAddr preKeyStoreVtAtom.id) a.signedPreKeyStorePtr
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have hq310 consuming [h310, h318] by
    Entails.of_eq (by
      have h := ptsTo_u128_eq_u64_pair (a.futPtr + 0x310#64) (pl.atomAddr signedPreKeyStoreVtAtom.id) a.kyberPreKeyStorePtr
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  -- Restore MdpArgsBlock at futPtr+0x70
  ipm have [ha0', ha1'] consuming [hq70] by
    Entails.of_eq (by
      have h := ptsTo_u128_split_u64_pair (a.futPtr + 0x70#64) a.ctPtr a.remoteAddrPtr
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have [ha5', ha6'] consuming [hq98] by
    Entails.of_eq (by
      have h := ptsTo_u128_split_u64_pair (a.futPtr + 0x98#64) a.identityStorePtr (pl.atomAddr identityStoreVtAtom.id)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have [ha7', ha8'] consuming [hqa8] by
    Entails.of_eq (by
      have h := ptsTo_u128_split_u64_pair (a.futPtr + 0xa8#64) a.preKeyStorePtr (pl.atomAddr preKeyStoreVtAtom.id)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have [ha9', ha10'] consuming [hqb8] by
    Entails.of_eq (by
      have h := ptsTo_u128_split_u64_pair (a.futPtr + 0xb8#64) a.signedPreKeyStorePtr (pl.atomAddr signedPreKeyStoreVtAtom.id)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have [ha11', ha12'] consuming [hqc8] by
    Entails.of_eq (by
      have h := ptsTo_u128_split_u64_pair (a.futPtr + 0xc8#64) a.kyberPreKeyStorePtr (pl.atomAddr kyberPreKeyStoreVtAtom.id)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  -- Step b83 up to Op.callInd is_trusted_identity (cc=7, 4 -> 2)
  v5_ipm_do (prog_enter; prog_steps)
  -- Need x0 = a.identityStorePtr from [futPtr + 0x2e8]: split hq2e0 temporarily for the load
  -- Wait: prog_steps stopped right before loading [futPtr + 0x2e8] because hq2e0 is u128!
  ipm have [h2e0', h2e8'] consuming [hq2e0] by
    Entails.of_eq (by
      have h := ptsTo_u128_split_u64_pair (a.futPtr + 0x2e0#64) (a.futPtr + 0xe0#64) a.identityStorePtr
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  v5_ipm_do prog_steps
  simp only [trunc64_append_64]
  ipm have [hheld, hid_vt_p] consuming [hheld] by hheld_id_vt
  ipm have hid_vt_s consuming [hid_vt_p] by Entails.rfl
  v5_ipm_do prog_steps
  -- Now re-combine hq2e0 for ldp q0, q1, [futPtr + 0x2d0] (which already ran before ldr x0? Let's check:
  -- b83 insns: 05bc ldp q0,q1 [2d0]; 05c0 mov w3,#1; 05c4 ldr x8 [2c8]; 05c8 ldr x9 [320]; 05cc ldr x0 [2e8]!)
  -- So ldp q0,q1 [2d0] already ran, then ldr x0 [2e8] ran!
  have hpa32 : mallocPhysCost 32 ≤ pa1 := Nat.le_trans (by decide : mallocPhysCost 32 ≤ 132608) (by omega)
  have hsa32 : mallocSlotsCost 32 ≤ sa1 := Nat.le_trans (by decide : mallocSlotsCost 32 ≤ 32) (by omega)
  mdp_ind 7, 4, 2,
    E.hs.is_trusted_id_ok a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 200#64) 1#8 pa1 sa1,
    isTrustedIdentitySpec, [hheap] by
    ipm goal split left []
    · ipm goal pure
      refine ⟨rfl, rfl, rfl, by decide, hpa32, hsa32⟩
    · ipm frame
  ipm intro pure trFut; ipm intro pure trVt; ipm intro htr_post
  ipm have [pure htr_vt_eq, htr_fut, hheap1] from hyp htr_post
  subst htr_vt_eq
  -- Unpack b83's 8 stores at futPtr + 0x328..0x388 right here while their H-names are unique
  dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128] at *
  ipm ctx rename H11111 to h328
  ipm ctx rename H1111 to h380
  ipm ctx rename H1 to h388
  ipm have [h330, h338] consuming [H1111111] by
    Entails.of_eq (by
      have h := ptsTo_u128_split_u64_pair (a.futPtr + 0x330#64) a.remoteAddrPtr a.localAddrPtr
      dsimp only [ptsToU128] at h; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have [h340, h348] consuming [H111111] by
    Entails.of_eq (by
      have h := ptsTo_u128_split_u64_pair (a.futPtr + 0x340#64) (a.futPtr + 0xe0#64) a.identityStorePtr
      dsimp only [ptsToU128] at h; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have [h350, h358] consuming [H111] by
    Entails.of_eq (by
      have h := ptsTo_u128_split_u64_pair (a.futPtr + 0x350#64) (pl.atomAddr identityStoreVtAtom.id) a.preKeyStorePtr
      dsimp only [ptsToU128] at h; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have [h360, h368] consuming [H11] by
    Entails.of_eq (by
      have h := ptsTo_u128_split_u64_pair (a.futPtr + 0x360#64) (pl.atomAddr preKeyStoreVtAtom.id) a.signedPreKeyStorePtr
      dsimp only [ptsToU128] at h; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have [h370, h378] consuming [H] by
    Entails.of_eq (by
      have h := ptsTo_u128_split_u64_pair (a.futPtr + 0x370#64) (pl.atomAddr signedPreKeyStoreVtAtom.id) a.kyberPreKeyStorePtr
      dsimp only [ptsToU128] at h; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  v5_ipm_do prog_steps
  dsimp only [Val.encodeLE, Val.asInt, Val.as64] at *
  ipm ctx rename H1 to h398_tr
  ipm ctx rename H to h3a0_tr
  -- Now in b84 (poll isTrustedFut): split ab 0 (3200) for ab 0 + 0x3f0 (48B) and ab 0 + 0xa8..0xd8 (48B)
  ipm have [hu00_a8, hua8_bd8] consuming [hu_all] by Entails.of_eq (uninit_merge (ab 0) 0xa8 0xbd8 3200).symm
  ipm have [hua8_10, hub8_bc8] consuming [hua8_bd8] by u_split_ab (ab 0) 0xa8 16 0xbc8 0xb8
  ipm have [hub8_10, huc8_bb8] consuming [hub8_bc8] by u_split_ab (ab 0) 0xb8 16 0xbb8 0xc8
  ipm have [huc8_10, hud8_ba8] consuming [huc8_bb8] by u_split_ab (ab 0) 0xc8 16 0xba8 0xd8
  ipm have [hud8_318, hu3f0_890] consuming [hud8_ba8] by u_split_ab (ab 0) 0xd8 0x318 0x890 0x3f0
  ipm have [hu3f0_48, hu420_860] consuming [hu3f0_890] by u_split_ab (ab 0) 0x3f0 48 0x860 0x420
  ipm have [hheld, hfut_vt] consuming [hheld] by hheld_fut_vt
  dsimp only [DynFutureVtableLoaded] at *
  ipm have [pure _hvt_p, hvt0, hvt8, hvt10, hvt18] from hyp hfut_vt
  ipm have hvt18_s consuming [hvt18] by Entails.rfl
  v5_ipm_do prog_steps
  have h3f0_48 : (ab 0 + 0x3f0#64).toNat + 48 ≤ 2 ^ 64 := ab0_bound hab (off := 0x3f0) (len := 48) (by omega)
  have h3f0_al : (ab 0 + 0x3f0#64).toNat % 8 = 0 := ab0_mod8 hab (off := 0x3f0) (by decide) (by omega)
  have h3f0_ne : ab 0 + 0x3f0#64 ≠ 0#64 := ab0_ne_zero hab (off := 0x3f0) (by decide) (by omega)
  have hpa1_poll : sops.pollPhys ≤ pa1 - mallocPhysCost 32 := by
    have : mallocPhysCost 32 ≤ 132608 := by decide
    omega
  have hsa1_poll : sops.pollSlots ≤ sa1 - mallocSlotsCost 32 := by
    have : mallocSlotsCost 32 ≤ 32 := by decide
    omega
  ipm have [haddr_ref, haddr_w] consuming [haddr] by
    cliAddressOwn_as_ref m.Block a.remoteAddrPtr dqR rName rDev
  mdp_ind_sret 1, 2,
    E.hs.poll_is_trusted_id_ok (ab 0 + 0x3f0#64) trFut a.identityStorePtr a.remoteAddrPtr
      (a.ctPtr + 200#64) 1#8 dqIdPeers dqR dqCt dqFs tree chIdPeers rName rDev ik
      (pa1 - mallocPhysCost 32) (sa1 - mallocSlotsCost 32),
    isTrustedIdentityPollSpec, [hu3f0_48, htr_fut, hdirP, haddr_ref, hik, hocap, htree, hheap1] by
    ipm goal split left []
    · ipm goal pure
      refine ⟨rfl, rfl, h3f0_al, h3f0_48, hid_80, hrn_len, hv_peers, hpa1_poll, hsa1_poll⟩
    · ipm frame
  ipm intro hpoll_post
  ipm have ⟨pure paT, pure saT, pure hpT, hpoll_res, htr_fut1, hdirP, haddr_ref, hik, hocap, htree, hheapT⟩
    from hyp hpoll_post
  rcases hpT with ⟨hpaT_ge, hsaT_ge⟩
  ipm have haddr consuming [haddr_ref, haddr_w] by sepImp_mp_swap _ _
  -- PollReadyBoolResultOwn produces either none (Err) or some b (Ok(b)):
  -- Unify PollReadyBoolResultOwn into w22 + bs40 so b86..b90 runs ONCE!
  have hpaT_bound : pa1 - (1300000 + sops.pollPhys) ≤ paT := by
    have : mallocPhysCost 32 ≤ 132608 := by decide
    omega
  have hsaT_bound : sa1 - (96 + sops.pollSlots) ≤ saT := by
    have : mallocSlotsCost 32 ≤ 32 := by decide
    omega
  -- Case split on evalPeerIdentity tree.entries chIdPeers rName
  cases hpeer : evalPeerIdentity tree.entries chIdPeers rName with
  | none =>
    have hpeer_eq : evalPeerIdentity tree.entries chIdPeers rName = none := hpeer
    rw [hpeer] at *
    dsimp only [PollReadyBoolResultOwn] at *
    ipm have hspe_rel consuming [hpoll_res] by
      relocHead_speAny m.Block (ab 0 + 0x3f0#64) (a.futPtr + 0x250#64) (by
        have hfut : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
        rw [BitVec.toNat_add, show (0x250#64 : BitVec 64).toNat = 0x250 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega)
    ipm have ⟨pure w0, pure bs40, pure hspe_p, hw0, hbs40_pts, hspe_w⟩ from hyp hspe_rel
    rcases hspe_p with ⟨⟨hw0_ne2, hw0_ne3⟩, hbs40_len⟩
    -- Step b84 -> b86 -> (mdp_drop_trust_fut_b86) -> b90 -> b93 -> b242
    v5_ipm_do prog_steps
    have hne3 : (!(w0 + 3#64 == 0#64)) = true := by
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; intro h; apply hw0_ne3; bv_omega
    rw [hne3]; simp only [↓reduceIte]
    ipm have [hheld, hctx_p] consuming [hheld] by
      (Entails.trans (Entails.rfl : HeldCtx ctx ⊢ ctx)
        (Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_left _ (Entails.rfl : ctx ⊢ HeldCtx ctx))) :
        HeldCtx ctx ⊢ HeldCtx ctx ∗ ctx)
    have h86 := mdp_drop_trust_fut_b86 E ab retPost tailPost a trFut w0 (paT := paT) (saT := saT) hbs40_len
    dsimp only [mdpWpBlock] at h86
    ipm goal apply by h86
    ipm goal split left [hctx_p]; · ipm goal exact hctx_p
    ipm goal split left [hbs40_pts]; · rw [show (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64 by bv_omega]; ipm goal exact hbs40_pts
    ipm goal split left [hua8_10]; · ipm goal exact hua8_10
    ipm goal split left [hub8_10]; · ipm goal exact hub8_10
    ipm goal split left [huc8_10]; · ipm goal exact huc8_10
    ipm goal split left [h398_tr]; · dsimp only [ptsToU64]; ipm goal exact h398_tr
    ipm goal split left [h3a0_tr]; · dsimp only [ptsToU64]; ipm goal exact h3a0_tr
    ipm goal split left [htr_fut1]; · ipm goal exact htr_fut1
    ipm goal split left [hheapT]; · ipm goal exact hheapT
    ipm intro hd90
    ipm have [hbs40_re, ha8_v, hb0_v, hb8_v, hc0_v, hc8_v, hd0_v, h398_tr, h3a0_tr, hheapT'] from hyp hd90
    v5_ipm_do prog_steps_block
    have hne2 : (!(w0 + 2#64 == 0#64)) = true := by
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
      intro h; apply hw0_ne2; dsimp only [resultOkNeg2Word]; bv_omega
    rw [hne2]; simp only [↓reduceIte]
    -- Step b93 -> b242!
    v5_ipm_do prog_steps_block
    -- Now at b242 (ElimBupd)! Reclaim all temp slots in futPtr and ab 0!
    ipm update u2c8' consuming [h2c8] by u_reclaim8 _ _
    ipm update u2d0' consuming [hq2d0] by u_reclaim16 _ _
    ipm update u2e0' consuming [h2e0'] by u_reclaim8 _ _
    ipm update u2e8' consuming [h2e8'] by u_reclaim8 _ _
    ipm update u2f0' consuming [hq2f0] by u_reclaim16 _ _
    ipm update u300' consuming [hq300] by u_reclaim16 _ _
    ipm update u310' consuming [hq310] by u_reclaim16 _ _
    ipm update u320' consuming [h320] by u_reclaim8 _ _
    ipm have u2c8_18 consuming [u2c8', u2d0'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c8 8 16 0x2d0 24)
    ipm have u2c8_20 consuming [u2c8_18, u2e0'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c8 24 8 0x2e0 32)
    ipm have u2c8_28 consuming [u2c8_20, u2e8'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c8 32 8 0x2e8 40)
    ipm have u2c8_38 consuming [u2c8_28, u2f0'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c8 40 16 0x2f0 56)
    ipm have u2c8_48 consuming [u2c8_38, u300'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c8 56 16 0x300 72)
    ipm have u2c8_58 consuming [u2c8_48, u310'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c8 72 16 0x310 88)
    ipm have u2c8_60 consuming [u2c8_58, u320'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c8 88 8 0x320 96)
    ipm update u398' consuming [h398_tr] by u_reclaim8 _ _
    ipm update u3a0' consuming [h3a0_tr] by u_reclaim8 _ _
    ipm have u398_16 consuming [u398', u3a0'] by Entails.of_eq (uninit_merge_off a.futPtr 0x398 8 8 0x3a0 16)
    ipm update hargs_u consuming [ha0', ha1', ha2, ha3, ha4, ha5', ha6', ha7', ha8', ha9', ha10', ha11', ha12', ha13] by
      reclaim_argsBlock_flat pl a
    ipm have hf_e0 consuming [hf0, hargs_u] by Entails.of_eq (uninit_merge a.futPtr 0x70 0x70 0xe0)
    ipm update [hu2c1, hu390, hu391] consuming [u2c1, u2c8_60, h328, h330, h338, h340, h348, h350, h358, h360, h368, h370, h378, h380, h388, h390_0, u391_07, u398_16, u3a8_430] by
      reclaim_trust328_flat pl a
    -- Reclaim ab 0 temp slots (0xa8, 0xb8..0xd8, 0x3f0..0x420)
    ipm update ua8' consuming [ha8_v] by u_reclaim8 _ _
    ipm update ub8' consuming [hb8_v] by u_reclaim8 _ _
    ipm update uc0' consuming [hc0_v] by u_reclaim8 _ _
    ipm update uc8' consuming [hc8_v] by u_reclaim8 _ _
    ipm update ud0' consuming [hd0_v] by u_reclaim8 _ _
    ipm update u3f0' consuming [hw0] by u_reclaim8 _ _
    ipm update u3f8' consuming [hbs40_re] by forget_ptsTo_len (ab 0 + 0x3f8#64) bs40 40 hbs40_len
    ipm have hu00_b0 consuming [hu00_a8, ua8'] by Entails.of_eq (uninit_merge (ab 0) 0xa8 8 0xb0)
    ipm have hub8_c8 consuming [ub8', uc0'] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 8 8 0xc0 16)
    ipm have hub8_d0 consuming [hub8_c8, uc8'] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 16 8 0xc8 24)
    ipm have hub8_d8 consuming [hub8_d0, ud0'] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 24 8 0xd0 32)
    ipm have hub8_3f0 consuming [hub8_d8, hud8_318] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 32 0x318 0xd8 0x338)
    ipm have hub8_3f8 consuming [hub8_3f0, u3f0'] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 0x338 8 0x3f0 0x340)
    ipm have hub8_420 consuming [hub8_3f8, u3f8'] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 0x340 40 0x3f8 0x368)
    ipm have hub8_bc8 consuming [hub8_420, hu420_860] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 0x368 0x860 0x420 0xbc8)
    ipm have hctx consuming [hheld] by (Entails.rfl : HeldCtx ctx ⊢ ctx)
    ipm goal apply by
      mdp_err_from_b242 E ab retPost tailPost a prev curr paT saT w0 (tail40 := bs40) ha hw0_ne2 hbs40_len
    ipm goal split left []
    · ipm goal pure; exact ⟨by bv_solve, by bv_solve, rfl, by bv_solve, by bv_solve, rfl⟩
    ipm goal split left [hctx]; · ipm goal exact hctx
    ipm goal split left [hsret]; · ipm goal exact hsret
    ipm goal split left [hf_e0]; · ipm goal exact hf_e0
    ipm goal split left [hrec]; · ipm goal exact hrec
    ipm goal split left [h250]; · ipm goal exact h250
    ipm goal split left [h2c0]; · ipm goal exact h2c0
    ipm goal split left [hu2c1]; · ipm goal exact hu2c1
    ipm goal split left [hu390]; · ipm goal exact hu390
    ipm goal split left [hu391]; · ipm goal exact hu391
    ipm goal split left [hu00_b0]; · ipm goal exact hu00_b0
    ipm goal split left [hb0_v]; · ipm goal exact hb0_v
    ipm goal split left [hub8_bc8]; · ipm goal exact hub8_bc8
    ipm goal split left [hspe_w]; · rw [show (a.futPtr + 0x250#64) + 8#64 = a.futPtr + 0x258#64 by bv_omega]; ipm goal exact hspe_w
    ipm goal split left [hheapT']; · ipm goal exact hheapT'
    ipm intro hex
    ipm have [hpoll, hf_2c0, h2c0_1, hf_517, hu3200, hheap_f] from hyp hex
    ipm have herr1 consuming [herr_k] by AtomSep.sepForall_elim _ paT
    ipm have herr2 consuming [herr1] by AtomSep.sepForall_elim _ saT
    ipm goal apply hyp herr2
    ipm goal split left []; · ipm goal pure; exact ⟨Or.inl trivial, hpaT_bound, hsaT_bound⟩
    ipm frame
  | some peerOpt =>
    have hpeer_eq : evalPeerIdentity tree.entries chIdPeers rName = some peerOpt := hpeer
    rw [hpeer] at *
    let trusted : Bool := peerTrustedBool peerOpt ik
    dsimp only [PollReadyBoolResultOwn, Option.map] at *
    ipm have ⟨pure tail39, pure h39, hw0, hb_tr, ht39⟩ from hyp hpoll_res
    rcases h39 with ⟨_, hl39⟩
    let bsT : List (BitVec 8) := (if trusted then 1#8 else 0#8) :: tail39
    have hlT : bsT.length = 40 := by simp [bsT, hl39]
    have hbsT_eq :
        (ptsToU8 (ab 0 + 0x3f8#64) .full (if trusted then 1#8 else 0#8) ∗
         ptsTo (ab 0 + 0x3f9#64) .full tail39) =
        ptsTo (ab 0 + 0x3f8#64) .full bsT := by
      have h := (ptsTo_append (addr := ab 0 + 0x3f8#64) (dq := .full)
        (bs1 := [if trusted then 1#8 else 0#8]) (bs2 := tail39) (by simp [hl39])).symm
      dsimp only [ptsToU8, bsT]
      rw [List.singleton_append,
          show ([if trusted then 1#8 else 0#8] : List (BitVec 8)).length = 1 from rfl,
          show (ab 0 + 0x3f8#64) + BitVec.ofNat 64 1 = ab 0 + 0x3f9#64 by bv_omega] at h
      exact h
    have hbsT_eq' :
        (ptsToU8 ((ab 0 + 0x3f0#64) + 8#64) .full (if (match peerOpt with | none => true | some known => known == ik) then 1#8 else 0#8) ∗
         ptsTo ((ab 0 + 0x3f0#64) + 9#64) .full tail39) =
        ptsTo (ab 0 + 0x3f8#64) .full bsT := by
      have h := hbsT_eq
      dsimp only [trusted, peerTrustedBool] at h
      rw [show (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64 by bv_omega,
          show (ab 0 + 0x3f0#64) + 9#64 = ab 0 + 0x3f9#64 by bv_omega]
      exact h
    ipm have hbsT_pts consuming [hb_tr, ht39] by Entails.of_eq hbsT_eq'
    -- Step b84 -> b86 -> (mdp_drop_trust_fut_b86) -> b90 -> b91
    v5_ipm_do prog_steps
    simp only [show (!(resultOkNeg2Word + 3#64 == 0#64)) = true by decide, ↓reduceIte]
    ipm have [hheld, hctx_p] consuming [hheld] by
      (Entails.trans (Entails.rfl : HeldCtx ctx ⊢ ctx)
        (Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_left _ (Entails.rfl : ctx ⊢ HeldCtx ctx))) :
        HeldCtx ctx ⊢ HeldCtx ctx ∗ ctx)
    have h86 := mdp_drop_trust_fut_b86 E ab retPost tailPost a trFut resultOkNeg2Word (paT := paT) (saT := saT) hlT
    dsimp only [mdpWpBlock] at h86
    ipm goal apply by h86
    ipm goal split left [hctx_p]; · ipm goal exact hctx_p
    ipm goal split left [hbsT_pts]; · ipm goal exact hbsT_pts
    ipm goal split left [hua8_10]; · ipm goal exact hua8_10
    ipm goal split left [hub8_10]; · ipm goal exact hub8_10
    ipm goal split left [huc8_10]; · ipm goal exact huc8_10
    ipm goal split left [h398_tr]; · dsimp only [ptsToU64]; ipm goal exact h398_tr
    ipm goal split left [h3a0_tr]; · dsimp only [ptsToU64]; ipm goal exact h3a0_tr
    ipm goal split left [htr_fut1]; · ipm goal exact htr_fut1
    ipm goal split left [hheapT]; · ipm goal exact hheapT
    ipm intro hd90
    ipm have [hbsT_re, ha8_v, hb0_v, hb8_v, hc0_v, hc8_v, hd0_v, h398_tr, h3a0_tr, hheapT'] from hyp hd90
    v5_ipm_do prog_steps_block
    simp only [show (!(resultOkNeg2Word + 2#64 == 0#64)) = false by decide, Bool.false_eq_true, ↓reduceIte]
    -- Step b91 (tbz w23, #0, b100 else b92)
    v5_ipm_do prog_steps_block
    have htr_b0 : (word64OfBytesLE bsT 0).truncate 8 = if trusted then 1#8 else 0#8 :=
      word64_cons_trunc8 _ (by omega)
    cases htr_eq : trusted with
    | false =>
      rw [htr_b0, htr_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [show ((0#8 : BitVec 8).zeroExtend 64 &&& 1#64 == 0#64) = true by decide, ↓reduceIte]
      -- Now at b100 (UntrustedIdentity: clones rName into ab 0 + 0x3f0)!
      -- Unpack CliAddressOwn and step b100 up to Op.call 6 (String::clone), which absorbs |==>
      dsimp only [CliAddressOwn] at *
      ipm have ⟨pure pad7R, pure hrem_p, hrName_vec, hrDev_pts, hrPad7⟩ from hyp haddr
      rcases hrem_p with ⟨hrem32, hl7R⟩
      v5_ipm_do (prog_enter; prog_steps)
      -- Split hbsT_re (40B at ab 0 + 0x3f8) into 16B (0x3f8..0x408), 1B (0x408), 7B (0x409..0x410), 16B (0x410..0x420)
      have hbsT_16_1_7_16 : ptsTo (ab 0 + 0x3f8#64) .full bsT =
          (ptsTo (ab 0 + 0x3f8#64) .full (bsT.take 16) ∗
           ptsToU8 (ab 0 + 0x408#64) .full (bsT[16]'(by omega)) ∗
           ptsTo (ab 0 + 0x409#64) .full ((bsT.drop 17).take 7) ∗
           ptsTo (ab 0 + 0x410#64) .full (bsT.drop 24)) := by
        have hsp1 : bsT = bsT.take 16 ++ bsT.drop 16 := (List.take_append_drop 16 bsT).symm
        have hsp2 : bsT.drop 16 = [bsT[16]'(by omega)] ++ bsT.drop 17 := by
          rw [List.singleton_append, List.cons_getElem_drop_succ]
        have hsp3 : bsT.drop 17 = (bsT.drop 17).take 7 ++ bsT.drop 24 := by
          conv_lhs => rw [← List.take_append_drop 7 (bsT.drop 17)]
          rw [List.drop_drop]
        conv_lhs => rw [hsp1, hsp2, hsp3]
        rw [ptsTo_append (by simp [hlT]), show (bsT.take 16).length = 16 by simp [hlT],
            show (ab 0 + 0x3f8#64) + BitVec.ofNat 64 16 = ab 0 + 0x408#64 by bv_omega,
            ptsTo_append (by simp [hlT]), show ([bsT[16]'(by omega)] : List (BitVec 8)).length = 1 from rfl,
            show (ab 0 + 0x408#64) + BitVec.ofNat 64 1 = ab 0 + 0x409#64 by bv_omega,
            ptsTo_append (by simp [hlT]), show ((bsT.drop 17).take 7).length = 7 by simp [hlT],
            show (ab 0 + 0x409#64) + BitVec.ofNat 64 7 = ab 0 + 0x410#64 by bv_omega]
        rfl
      let pad7S : List (BitVec 8) := (bsT.drop 17).take 7
      have hl7S : pad7S.length = 7 := by simp [pad7S, hlT]
      ipm have [hbsT_0_16, h408_b0, h409_p7, hbsT_24_16] consuming [hbsT_re] by
        Entails.of_eq hbsT_16_1_7_16
      ipm update u3f0_8 consuming [hw0] by u_reclaim8 _ _
      ipm update u3f8_16 consuming [hbsT_0_16] by forget_ptsTo_len (ab 0 + 0x3f8#64) (bsT.take 16) 16 (by simp [hlT])
      ipm have hu3f0_24 consuming [u3f0_8, u3f8_16] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 8 16 0x3f8 24)
      ipm update hu410_16 consuming [hbsT_24_16] by forget_ptsTo_len (ab 0 + 0x410#64) (bsT.drop 24) 16 (by simp [hlT])
      have hmc_rn : mallocPhysCost rName.length ≤ paT := by
        have : mallocPhysCost 32 ≤ 132608 := by decide
        have := mallocPhysCost_le_linear rName.length; omega
      have hsc_rn : mallocSlotsCost rName.length ≤ saT := by
        have : mallocSlotsCost 32 ≤ 32 := by decide
        have := mallocSlotsCost_le_const rName.length; omega
      have hrn_max : rName.length ≤ MAX_MALLOC_REQ := by dsimp [MAX_MALLOC_REQ]; omega
      have h3f0_24 : (ab 0 + 0x3f0#64).toNat + 24 ≤ 2 ^ 64 := ab0_bound hab (off := 0x3f0) (len := 24) (by omega)
      mdp_sret 6, 11, 1,
        string_clone_vec_ok m a.remoteAddrPtr (ab 0 + 0x3f0#64) dqR rName paT saT
          E.hs.runtime E.hs.runtimeCtx E.hm,
        stringCloneVecSpec, [hu3f0_24, hrName_vec, hheapT'] by
        ipm goal split left []
        · ipm goal pure
          refine ⟨rfl, rfl, ha.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            h3f0_ne, h3f0_al, h3f0_24, hrn_max, hmc_rn, hsc_rn⟩
        · ipm frame
      ipm intro hclone_post
      ipm have ⟨pure paC, pure saC, pure hpC, hrName_vec', hcloned, hheapC⟩ from hyp hclone_post
      rcases hpC with ⟨hpaC_ge, hsaC_ge⟩
      let tw3_u := word64OfBytesLE (rDev :: pad7S) 0
      let tw4_u := word64OfBytesLE (bsT.drop 32) 0
      have hfut250_48 : (a.futPtr + 0x250#64).toNat + 48 ≤ 2 ^ 64 := by
        have hfut : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
        rw [BitVec.toNat_add, show (0x250#64 : BitVec 64).toNat = 0x250 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
      ipm have hcloned_w consuming [hcloned] by
        spe_withString_sret_wand m.Block (ab 0 + 0x3f0#64) (a.futPtr + 0x250#64) 12 rName
          (leBytes64 tw3_u ++ leBytes64 tw4_u) hfut250_48 rfl (by simp)
      ipm have ⟨pure tw0_u, pure vt16, pure hvt16, htw0_pts, hvt16_pts, hspe_w⟩ from hyp hcloned_w
      have hvt16_eq : ptsTo ((ab 0 + 0x3f0#64) + 8#64) .full vt16 =
          (ptsToU64 (ab 0 + 0x3f8#64) .full (word64OfBytesLE vt16 0) ∗
           ptsToU32 (ab 0 + 0x400#64) .full (BitVec.truncate 32 (word64OfBytesLE (vt16.drop 8) 0)) ∗
           ptsToU32 (ab 0 + 0x404#64) .full (BitVec.truncate 32 (word64OfBytesLE (vt16.drop 8) 0 >>> 32))) := by
        rw [show (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64 by bv_omega,
            split_ptsTo_word64 (ab 0 + 0x3f8#64) (n := 8) (by omega),
            show (ab 0 + 0x3f8#64) + 8#64 = ab 0 + 0x400#64 by bv_omega,
            split_ptsTo_word64 (ab 0 + 0x400#64) (n := 0) (by simp [hvt16]),
            show List.drop 8 (List.drop 8 vt16) = [] by simp [hvt16], ptsTo_nil, sepConj_emp,
            ptsToU32_pair_u64 (ab 0 + 0x400#64) (word64OfBytesLE (vt16.drop 8) 0),
            show (ab 0 + 0x400#64) + 4#64 = ab 0 + 0x404#64 by bv_omega]
      ipm have [h3f8_q, h400_lo, h404_hi] consuming [hvt16_pts] by Entails.of_eq hvt16_eq
      -- Step b100 through strb w8, [sp, #0x408] and pack into ptsToU64 (ab 0 + 0x408) tw3_u
      v5_ipm_do prog_steps
      -- Now strb wrote rDev at ab 0 + 0x408, next insn is ldr x27, [sp, #0x408]; merge 1B + 7B -> u64!
      dsimp only [Val.encodeLE, Val.asInt] at *
      simp only [↓reduceDIte]
      have h408_eq :
          (ptsTo (ab 0 + 0x408#64) .full [rDev] ∗
           ptsTo (ab 0 + 0x409#64) .full ((bsT.drop 17).take 7)) =
          ptsToU64 (ab 0 + 0x408#64) .full tw3_u := by
        have h1 := ptsTo_append (addr := ab 0 + 0x408#64) (dq := .full) (bs1 := [rDev]) (bs2 := pad7S) (by simp [hl7S])
        rw [List.singleton_append, show ([rDev] : List (BitVec 8)).length = 1 from rfl,
            show (ab 0 + 0x408#64) + 1#64 = ab 0 + 0x409#64 by bv_omega] at h1
        dsimp only [ptsToU64, tw3_u]
        rw [← h1, leBytes64_word64_exact (by simp [hl7S])]
      ipm have h408_q consuming [H, h409_p7] by Entails.of_eq h408_eq
      v5_ipm_do prog_steps_block
      -- Now at b242 (ElimBupd)!
      let tail40_u := leBytes64 tw0_u ++ vt16 ++ (leBytes64 tw3_u ++ leBytes64 tw4_u)
      have htl40_u : tail40_u.length = 40 := by simp [tail40_u, hvt16]
      have htws := spe_withString_tail40_words tw0_u tw3_u tw4_u hvt16
      have hpaC_bound : pa1 - (1300000 + sops.pollPhys) ≤ paC := by
        have h1 := mallocPhysCost_le_linear rName.length
        have h2 : mallocPhysCost 32 ≤ 132608 := by decide
        omega
      have hsaC_bound : sa1 - (96 + sops.pollSlots) ≤ saC := by
        have h1 := mallocSlotsCost_le_const rName.length
        have h2 : mallocSlotsCost 32 ≤ 32 := by decide
        omega
      -- Repack CliAddressOwn
      have haddr_repack :
          (RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
           ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev ∗
           ptsTo (a.remoteAddrPtr + 25#64) dqR pad7R) ⊢
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev := by
        unfold CliAddressOwn; refine Entails.trans ?_ (sepExists_intro _ pad7R)
        rw [pure_eq_emp ⟨hrem32, hl7R⟩, emp_sepConj]; sep_perm
      ipm have haddr' consuming [hrName_vec', hrDev_pts, hrPad7] by haddr_repack
      -- Reclaim future & stack into mdp_err_from_b242
      ipm update u2c8' consuming [h2c8] by u_reclaim8 _ _
      ipm update u2d0' consuming [hq2d0] by u_reclaim16 _ _
      ipm update u2e0' consuming [h2e0'] by u_reclaim8 _ _
      ipm update u2e8' consuming [h2e8'] by u_reclaim8 _ _
      ipm update u2f0' consuming [hq2f0] by u_reclaim16 _ _
      ipm update u300' consuming [hq300] by u_reclaim16 _ _
      ipm update u310' consuming [hq310] by u_reclaim16 _ _
      ipm update u320' consuming [h320] by u_reclaim8 _ _
      ipm have u2c8_18 consuming [u2c8', u2d0'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c8 8 16 0x2d0 24)
      ipm have u2c8_20 consuming [u2c8_18, u2e0'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c8 24 8 0x2e0 32)
      ipm have u2c8_28 consuming [u2c8_20, u2e8'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c8 32 8 0x2e8 40)
      ipm have u2c8_38 consuming [u2c8_28, u2f0'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c8 40 16 0x2f0 56)
      ipm have u2c8_48 consuming [u2c8_38, u300'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c8 56 16 0x300 72)
      ipm have u2c8_58 consuming [u2c8_48, u310'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c8 72 16 0x310 88)
      ipm have u2c8_60 consuming [u2c8_58, u320'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c8 88 8 0x320 96)
      ipm update u398' consuming [h398_tr] by u_reclaim8 _ _
      ipm update u3a0' consuming [h3a0_tr] by u_reclaim8 _ _
      ipm have u398_16 consuming [u398', u3a0'] by Entails.of_eq (uninit_merge_off a.futPtr 0x398 8 8 0x3a0 16)
      ipm update hargs_u consuming [ha0', ha1', ha2, ha3, ha4, ha5', ha6', ha7', ha8', ha9', ha10', ha11', ha12', ha13] by
        reclaim_argsBlock_flat pl a
      ipm have hf_e0 consuming [hf0, hargs_u] by Entails.of_eq (uninit_merge a.futPtr 0x70 0x70 0xe0)
      ipm update [hu2c1, hu390, hu391] consuming [u2c1, u2c8_60, h328, h330, h338, h340, h348, h350, h358, h360, h368, h370, h378, h380, h388, h390_0, u391_07, u398_16, u3a8_430] by
        reclaim_trust328_flat pl a
      -- Reclaim stack
      ipm update ua8' consuming [ha8_v] by u_reclaim8 _ _
      ipm update ub8' consuming [hb8_v] by u_reclaim8 _ _
      ipm update uc0' consuming [hc0_v] by u_reclaim8 _ _
      ipm update uc8' consuming [hc8_v] by u_reclaim8 _ _
      ipm update ud0' consuming [hd0_v] by u_reclaim8 _ _
      ipm update u3f0_8 consuming [htw0_pts] by u_reclaim8 _ _
      ipm update u3f8_8 consuming [h3f8_q] by u_reclaim8 _ _
      ipm update u400_4 consuming [h400_lo] by u_reclaim4 _ _
      ipm update u404_4 consuming [h404_hi] by u_reclaim4 _ _
      ipm update u408_8 consuming [h408_q] by u_reclaim8 _ _
      ipm have hu00_b0 consuming [hu00_a8, ua8'] by Entails.of_eq (uninit_merge (ab 0) 0xa8 8 0xb0)
      ipm have hub8_c8 consuming [ub8', uc0'] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 8 8 0xc0 16)
      ipm have hub8_d0 consuming [hub8_c8, uc8'] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 16 8 0xc8 24)
      ipm have hub8_d8 consuming [hub8_d0, ud0'] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 24 8 0xd0 32)
      ipm have hub8_3f0 consuming [hub8_d8, hud8_318] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 32 0x318 0xd8 0x338)
      ipm have hub8_3f8 consuming [hub8_3f0, u3f0_8] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 0x338 8 0x3f0 0x340)
      ipm have hub8_400 consuming [hub8_3f8, u3f8_8] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 0x340 8 0x3f8 0x348)
      ipm have hub8_404 consuming [hub8_400, u400_4] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 0x348 4 0x400 0x34c)
      ipm have hub8_408 consuming [hub8_404, u404_4] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 0x34c 4 0x404 0x350)
      ipm have hub8_410 consuming [hub8_408, u408_8] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 0x350 8 0x408 0x358)
      ipm have hub8_420 consuming [hub8_410, hu410_16] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 0x358 16 0x410 0x368)
      ipm have hub8_bc8 consuming [hub8_420, hu420_860] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 0x368 0x860 0x420 0xbc8)
      have hb0_v_eq :
          ptsToU64 (ab 0 + 0xb0#64) .full tw4_u =
          ptsToU64 (ab 0 + 0xb0#64) .full (word64OfBytesLE (tail40_u.drop 32) 0) := by
        rw [htws.2.2.2.2]
      ipm have hb0_v' consuming [hb0_v] by Entails.of_eq hb0_v_eq
      ipm have hctx consuming [hheld] by (Entails.rfl : HeldCtx ctx ⊢ ctx)
      ipm goal apply by
        mdp_err_from_b242 E ab retPost tailPost a prev curr paC saC
          (speTagBaseWord + 12#64) (tail40 := tail40_u) ha (by decide) htl40_u
      ipm goal split left []
      · ipm goal pure
        exact ⟨by rw [htws.1], by rw [htws.1], by rw [htws.2.1],
               by rw [htws.2.2.1]; bv_omega, by rw [htws.2.2.1]; bv_omega, by rw [htws.2.2.2.1]⟩
      ipm goal split left [hctx]; · ipm goal exact hctx
      ipm goal split left [hsret]; · ipm goal exact hsret
      ipm goal split left [hf_e0]; · ipm goal exact hf_e0
      ipm goal split left [hrec]; · ipm goal exact hrec
      ipm goal split left [h250]; · ipm goal exact h250
      ipm goal split left [h2c0]; · ipm goal exact h2c0
      ipm goal split left [hu2c1]; · ipm goal exact hu2c1
      ipm goal split left [hu390]; · ipm goal exact hu390
      ipm goal split left [hu391]; · ipm goal exact hu391
      ipm goal split left [hu00_b0]; · ipm goal exact hu00_b0
      ipm goal split left [hb0_v']; · ipm goal exact hb0_v'
      ipm goal split left [hub8_bc8]; · ipm goal exact hub8_bc8
      ipm goal split left [hspe_w]
      · rw [show (a.futPtr + 0x250#64) + 8#64 = a.futPtr + 0x258#64 by bv_omega]; ipm goal exact hspe_w
      ipm goal split left [hheapC]; · ipm goal exact hheapC
      ipm intro hex
      ipm have [hpoll, hf_2c0, h2c0_1, hf_517, hu3200, hheap_f] from hyp hex
      ipm have herr1 consuming [herr_k] by AtomSep.sepForall_elim _ paC
      ipm have herr2 consuming [herr1] by AtomSep.sepForall_elim _ saC
      ipm goal apply hyp herr2
      ipm goal split left []
      · ipm goal pure; exact ⟨Or.inr ⟨peerOpt, rfl, htr_eq⟩, hpaC_bound, hsaC_bound⟩
      · dsimp only [CliAddressOwn] at *
        ipm frame
    | true =>
      rw [htr_b0, htr_eq]; simp only [↓reduceIte]
      simp only [show ((1#8 : BitVec 8).zeroExtend 64 &&& 1#64 == 0#64) = false by decide,
                 Bool.false_eq_true, ↓reduceIte]
      -- Step b92 -> b103! Split u3a8_430 for b92's 12 stores at 0x428..0x468, 0x490..0x4b0, and 0x4f2
      ipm have [u3a8_80, u428_3b0] consuming [u3a8_430] by u_split_ab a.futPtr 0x3a8 0x80 0x3b0 0x428
      ipm have [u428_08, u430_3a8] consuming [u428_3b0] by u_split_ab a.futPtr 0x428 8 0x3a8 0x430
      ipm have [u430_08, u438_3a0] consuming [u430_3a8] by u_split_ab a.futPtr 0x430 8 0x3a0 0x438
      ipm have [u438_08, u440_398] consuming [u438_3a0] by u_split_ab a.futPtr 0x438 8 0x398 0x440
      ipm have [u440_08, u448_390] consuming [u440_398] by u_split_ab a.futPtr 0x440 8 0x390 0x448
      ipm have [u448_08, u450_388] consuming [u448_390] by u_split_ab a.futPtr 0x448 8 0x388 0x450
      ipm have [u450_08, u458_380] consuming [u450_388] by u_split_ab a.futPtr 0x450 8 0x380 0x458
      ipm have [u458_08, u460_378] consuming [u458_380] by u_split_ab a.futPtr 0x458 8 0x378 0x460
      ipm have [u460_08, u468_370] consuming [u460_378] by u_split_ab a.futPtr 0x460 8 0x370 0x468
      ipm have [u468_28, u490_348] consuming [u468_370] by u_split_ab a.futPtr 0x468 0x28 0x348 0x490
      ipm have [u490_08, u498_340] consuming [u490_348] by u_split_ab a.futPtr 0x490 8 0x340 0x498
      ipm have [u498_08, u4a0_338] consuming [u498_340] by u_split_ab a.futPtr 0x498 8 0x338 0x4a0
      ipm have [u4a0_08, u4a8_330] consuming [u4a0_338] by u_split_ab a.futPtr 0x4a0 8 0x330 0x4a8
      ipm have [u4a8_08, u4b0_328] consuming [u4a8_330] by u_split_ab a.futPtr 0x4a8 8 0x328 0x4b0
      ipm have [u4b0_42, u4f2_2e6] consuming [u4b0_328] by u_split_ab a.futPtr 0x4b0 0x42 0x2e6 0x4f2
      ipm have [u4f2_01, u4f3_2e5] consuming [u4f2_2e6] by u_split_ab a.futPtr 0x4f2 1 0x2e5 0x4f3
      v5_ipm_do prog_steps_block
      -- Now at b103 (ElimBupd)! Reclaim all dead slots in futPtr and ab 0!
      dsimp only [Val.encodeLE, Val.asInt] at *
      ipm update u2c8' consuming [h2c8] by u_reclaim8 _ _
      ipm update u2d0' consuming [hq2d0] by u_reclaim16 _ _
      ipm update u2e0' consuming [h2e0'] by u_reclaim8 _ _
      ipm update u2e8' consuming [h2e8'] by u_reclaim8 _ _
      ipm update u2f0' consuming [hq2f0] by u_reclaim16 _ _
      ipm update u300' consuming [hq300] by u_reclaim16 _ _
      ipm update u310' consuming [hq310] by u_reclaim16 _ _
      ipm update u320' consuming [h320] by u_reclaim8 _ _
      ipm update u328' consuming [h328] by u_reclaim8 _ _
      ipm have u2c8_18 consuming [u2c8', u2d0'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c8 8 16 0x2d0 24)
      ipm have u2c8_20 consuming [u2c8_18, u2e0'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c8 24 8 0x2e0 32)
      ipm have u2c8_28 consuming [u2c8_20, u2e8'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c8 32 8 0x2e8 40)
      ipm have u2c8_38 consuming [u2c8_28, u2f0'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c8 40 16 0x2f0 56)
      ipm have u2c8_48 consuming [u2c8_38, u300'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c8 56 16 0x300 72)
      ipm have u2c8_58 consuming [u2c8_48, u310'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c8 72 16 0x310 88)
      ipm have u2c8_60 consuming [u2c8_58, u320'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c8 88 8 0x320 96)
      ipm have u2c8_68 consuming [u2c8_60, u328'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c8 96 8 0x328 0x68)
      ipm update u338' consuming [h338] by u_reclaim8 _ _
      ipm update u340' consuming [h340] by u_reclaim8 _ _
      ipm update u348' consuming [h348] by u_reclaim8 _ _
      ipm update u350' consuming [h350] by u_reclaim8 _ _
      ipm update u358' consuming [h358] by u_reclaim8 _ _
      ipm update u360' consuming [h360] by u_reclaim8 _ _
      ipm update u368' consuming [h368] by u_reclaim8 _ _
      ipm update u370' consuming [h370] by u_reclaim8 _ _
      ipm update u378' consuming [h378] by u_reclaim8 _ _
      ipm update u380' consuming [h380] by u_reclaim8 _ _
      ipm have u338_10 consuming [u338', u340'] by Entails.of_eq (uninit_merge_off a.futPtr 0x338 8 8 0x340 16)
      ipm have u338_18 consuming [u338_10, u348'] by Entails.of_eq (uninit_merge_off a.futPtr 0x338 16 8 0x348 24)
      ipm have u338_20 consuming [u338_18, u350'] by Entails.of_eq (uninit_merge_off a.futPtr 0x338 24 8 0x350 32)
      ipm have u338_28 consuming [u338_20, u358'] by Entails.of_eq (uninit_merge_off a.futPtr 0x338 32 8 0x358 40)
      ipm have u338_30 consuming [u338_28, u360'] by Entails.of_eq (uninit_merge_off a.futPtr 0x338 40 8 0x360 48)
      ipm have u338_38 consuming [u338_30, u368'] by Entails.of_eq (uninit_merge_off a.futPtr 0x338 48 8 0x368 56)
      ipm have u338_40 consuming [u338_38, u370'] by Entails.of_eq (uninit_merge_off a.futPtr 0x338 56 8 0x370 64)
      ipm have u338_48 consuming [u338_40, u378'] by Entails.of_eq (uninit_merge_off a.futPtr 0x338 64 8 0x378 72)
      ipm have u338_50 consuming [u338_48, u380'] by Entails.of_eq (uninit_merge_off a.futPtr 0x338 72 8 0x380 0x50)
      -- Reclaim futPtr + 0x398..0x4f2 (0x101 from 0x391!)
      ipm update u398' consuming [h398_tr] by u_reclaim8 _ _
      ipm update u3a0' consuming [h3a0_tr] by u_reclaim8 _ _
      ipm update u428' consuming [H1111111111111] by u_reclaim8 _ _
      ipm update u430' consuming [H111111111111] by u_reclaim8 _ _
      ipm update u438' consuming [H11111111111] by u_reclaim8 _ _
      ipm update u440' consuming [H1111111111] by u_reclaim8 _ _
      ipm update u448' consuming [H111111111] by u_reclaim8 _ _
      ipm update u450' consuming [H11111111] by u_reclaim8 _ _
      ipm update u458' consuming [H1111111] by u_reclaim8 _ _
      ipm update u460' consuming [H111111] by u_reclaim8 _ _
      ipm update u490' consuming [H11111] by u_reclaim8 _ _
      ipm update u498' consuming [H1111] by u_reclaim8 _ _
      ipm update u4a0' consuming [H111] by u_reclaim8 _ _
      ipm update u4a8' consuming [H11] by u_reclaim8 _ _
      ipm have h4f2_0 consuming [H] by
        Entails.of_eq (by
          show ptsTo (a.futPtr + 0x4f2#64) .full [if _ : ProofLib.V4.W.w8 = ProofLib.V4.W.w8 then 0#8 else 0#8] =
            ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8
          simp only [↓reduceDIte]; rfl)
      ipm have ha8_4f2 consuming [H1] by
        Entails.of_eq (by
          show ptsTo (ab 0 + 0xa8#64) .full (leBytes64 (Val.int ProofLib.V4.W.w64 (a.futPtr + 0x4f2#64)).as64) =
            ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64)
          rfl)
      ipm have n0 consuming [u391_07, u398'] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 7 8 0x398 15)
      ipm have n1 consuming [n0, u3a0'] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 15 8 0x3a0 23)
      ipm have n2 consuming [n1, u3a8_80] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 23 0x80 0x3a8 0x97)
      ipm have n3 consuming [n2, u428'] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0x97 8 0x428 0x9f)
      ipm have n4 consuming [n3, u430'] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0x9f 8 0x430 0xa7)
      ipm have n5 consuming [n4, u438'] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0xa7 8 0x438 0xaf)
      ipm have n6 consuming [n5, u440'] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0xaf 8 0x440 0xb7)
      ipm have n7 consuming [n6, u448'] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0xb7 8 0x448 0xbf)
      ipm have n8 consuming [n7, u450'] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0xbf 8 0x450 0xc7)
      ipm have n9 consuming [n8, u458'] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0xc7 8 0x458 0xcf)
      ipm have n10 consuming [n9, u460'] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0xcf 8 0x460 0xd7)
      ipm have n11 consuming [n10, u468_28] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0xd7 0x28 0x468 0xff)
      ipm have n12 consuming [n11, u490'] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0xff 8 0x490 0x107)
      ipm have n13 consuming [n12, u498'] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0x107 8 0x498 0x10f)
      ipm have n14 consuming [n13, u4a0'] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0x10f 8 0x4a0 0x117)
      ipm have n15 consuming [n14, u4a8'] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0x117 8 0x4a8 0x11f)
      ipm have n16 consuming [n15, u4b0_42] by Entails.of_eq (uninit_merge_off a.futPtr 0x391 0x11f 0x42 0x4b0 0x161)
      -- Wait: 0x4f2 - 0x391 = 0x161! Check signature: ptsToUninit (a.futPtr + 0x391#64) 0x161!
      -- Reclaim ab 0 + 0x3f0..0x420 back into ab 0 + 0xd8 (0xba8)
      ipm update u3f0' consuming [hw0] by u_reclaim8 _ _
      ipm update u3f8' consuming [hbsT_re] by forget_ptsTo_len (ab 0 + 0x3f8#64) bsT 40 hlT
      ipm have hud8_3f8 consuming [hud8_318, u3f0'] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x318 8 0x3f0 0x320)
      ipm have hud8_420 consuming [hud8_3f8, u3f8'] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x320 40 0x3f8 0x348)
      ipm have hud8_ba8 consuming [hud8_420, hu420_860] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x348 0x860 0x420 0xba8)
      ipm have hctx consuming [hheld] by (Entails.rfl : HeldCtx ctx ⊢ ctx)
      ipm have hok1 consuming [hok_k] by AtomSep.sepForall_elim _ peerOpt
      ipm have hok2 consuming [hok1] by AtomSep.sepForall_elim _ paT
      ipm have hok3 consuming [hok2] by AtomSep.sepForall_elim _ saT
      ipm have hok4 consuming [hok3] by AtomSep.sepForall_elim _ (word64OfBytesLE (bsT.drop 32) 0)
      ipm have hok5 consuming [hok4] by AtomSep.sepForall_elim _ (((word64OfBytesLE (bsT.drop 16) 0).truncate 32).zeroExtend 64)
      ipm goal apply hyp hok5
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, htr_eq, hpaT_bound, hsaT_bound⟩
      · dsimp only [MdpArgsBlock, HeldCtx, ptsToU64]
        ipm frame

private theorem mdp_drop_load_sess_fut_b27 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) {lsFut wHead w1 : BitVec 64} {t40 t312 : List (BitVec 8)} {paL saL : Nat}
    (ht40 : t40.length = 40) (ht312 : t312.length = 312) :
    (HeldCtx ctx ∗
     ptsToU64 (ab 0 + 0x3f8#64) .full w1 ∗
     ptsTo (ab 0 + 0x400#64) .full t40 ∗
     ptsTo (ab 0 + 0x428#64) .full t312 ∗
     ptsToUninit (ab 0 + 0xe8#64) 312 ∗
     ptsToUninit (ab 0 + 0x220#64) 16 ∗
     ptsToUninit (ab 0 + 0x230#64) 16 ∗
     ptsToUninit (ab 0 + 0x240#64) 4 ∗
     ptsToU64 (a.futPtr + 0x2c8#64) .full lsFut ∗
     ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr loadSessionFutVtAtom.id) ∗
     BoxedFuture24AddrOwn m.Block lsFut a.sessionStorePtr a.remoteAddrPtr 1#8 ∗
     m.Heap paL saL ∗
     ((ptsToU64 (ab 0 + 0x3f8#64) .full w1 ∗
       ptsTo (ab 0 + 0x400#64) .full t40 ∗
       ptsTo (ab 0 + 0x428#64) .full t312 ∗
       ptsTo (ab 0 + 0xe8#64) .full t312 ∗
       ptsToU128 (ab 0 + 0x220#64) .full (word128OfBytesLE (t40.drop 4) 0) ∗
       ptsToU128 (ab 0 + 0x230#64) .full (word128OfBytesLE (t40.drop 20) 0) ∗
       ptsToU32 (ab 0 + 0x240#64) .full (word32OfBytesLE (t40.drop 36) 0) ∗
       ptsToU64 (a.futPtr + 0x2c8#64) .full lsFut ∗
       ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr loadSessionFutVtAtom.id) ∗
       m.Heap paL saL) -∗
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 31
        [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
         .int .w64 (ab 0 + 0x220#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
         .int .w64 ((word32OfBytesLE t40 0).zeroExtend 64), .int .w64 w1, .int .w64 wHead])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 27
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 (ab 0 + 0x220#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
       .int .w64 (ab 0 + 0x3f0#64), .int .w64 wHead] := by
  ipm enter as [hheld, hw1, ht40_pts, ht312_pts, hue8_138, hu220_10, hu230_10, hu240_04,
                h2c8_ls, h2d0_ls, hls_fut1, hheapL, hk]
  have ht40_eq :
      ptsTo (ab 0 + 0x400#64) .full t40 =
      (ptsToU32 (ab 0 + 0x400#64) .full (word32OfBytesLE t40 0) ∗
       ptsToU128 (ab 0 + 0x404#64) .full (word128OfBytesLE (t40.drop 4) 0) ∗
       ptsToU128 (ab 0 + 0x414#64) .full (word128OfBytesLE (t40.drop 20) 0) ∗
       ptsToU32 (ab 0 + 0x424#64) .full (word32OfBytesLE (t40.drop 36) 0)) := by
    have h := split_tail40_for_exit (ab 0 + 0x400#64) ht40
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h
  ipm have [ht40_0, ht40_4, ht40_20, ht40_36] consuming [ht40_pts] by Entails.of_eq ht40_eq
  v5_ipm_do (prog_enter; prog_steps)
  have he8_312 : (ab 0 + 0xe8#64).toNat + 312 ≤ 2 ^ 64 := ab0_bound hab (off := 0xe8) (len := 312) (by omega)
  have h428_312 : (ab 0 + 0x428#64).toNat + 312 ≤ 2 ^ 64 := ab0_bound hab (off := 0x428) (len := 312) (by omega)
  mdp_exec 0, 3, 3, 1, E.memcpyOk .full t312, memcpyUninitSpec, [hue8_138, ht312_pts] by
    ipm goal split left []; · ipm goal pure; exact ⟨ht312, he8_312, h428_312⟩
    ipm frame
  ipm intro pure _r0; ipm intro hmc_post
  ipm have [he8_pts, h428_pts, _] from hyp hmc_post
  have hheld_vt : HeldCtx ctx ⊢ HeldCtx ctx ∗
      DynFutureVtableLoaded pl loadSessionFutVtAtom
        LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.loadSessionPollAtom 24 := by
    dsimp only [HeldCtx]
    exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right _ E.hs.vt_load_session)
  ipm have [hheld, hfut_vt] consuming [hheld] by hheld_vt
  dsimp only [DynFutureVtableLoaded] at *
  ipm have [pure _hvt_p, hvt0, _hvt8, _hvt10, _hvt18] from hyp hfut_vt
  ipm have hvt0_s consuming [hvt0] by Entails.rfl
  v5_ipm_do prog_steps
  ipm have ht40_re consuming [ht40_0, ht40_4, ht40_20, ht40_36] by Entails.of_eq ht40_eq.symm
  dsimp only [Val.encodeLE, Val.asInt, Val.as128] at *
  suffices h29 :
      (HeldCtx ctx ∗
       ptsToU64 (ab 0 + 0x3f8#64) .full w1 ∗
       ptsTo (ab 0 + 0x400#64) .full t40 ∗
       ptsTo (ab 0 + 0x428#64) .full t312 ∗
       ptsTo (ab 0 + 0xe8#64) .full t312 ∗
       ptsTo (ab 0 + 0x220#64) .full (leBytes128 (word128OfBytesLE (t40.drop 4) 0)) ∗
       ptsTo (ab 0 + 0x230#64) .full (leBytes128 (word128OfBytesLE (t40.drop 20) 0)) ∗
       ptsTo (ab 0 + 0x240#64) .full (leBytes32 (((word32OfBytesLE (t40.drop 36) 0).zeroExtend 64).truncate 32)) ∗
       ptsToU64 (a.futPtr + 0x2c8#64) .full lsFut ∗
       ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr loadSessionFutVtAtom.id) ∗
       BoxedFuture24AddrOwn m.Block lsFut a.sessionStorePtr a.remoteAddrPtr 1#8 ∗
       m.Heap paL saL ∗
       ((ptsToU64 (ab 0 + 0x3f8#64) .full w1 ∗
         ptsTo (ab 0 + 0x400#64) .full t40 ∗
         ptsTo (ab 0 + 0x428#64) .full t312 ∗
         ptsTo (ab 0 + 0xe8#64) .full t312 ∗
         ptsToU128 (ab 0 + 0x220#64) .full (word128OfBytesLE (t40.drop 4) 0) ∗
         ptsToU128 (ab 0 + 0x230#64) .full (word128OfBytesLE (t40.drop 20) 0) ∗
         ptsToU32 (ab 0 + 0x240#64) .full (word32OfBytesLE (t40.drop 36) 0) ∗
         ptsToU64 (a.futPtr + 0x2c8#64) .full lsFut ∗
         ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr loadSessionFutVtAtom.id) ∗
         m.Heap paL saL) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 31
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (ab 0 + 0x220#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
           .int .w64 ((word32OfBytesLE t40 0).zeroExtend 64), .int .w64 w1, .int .w64 wHead])) ⊢
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 29
        [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
         .int .w64 (ab 0 + 0x220#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
         .int .w64 (pl.atomAddr loadSessionFutVtAtom.id), .int .w64 lsFut,
         .int .w64 ((word32OfBytesLE t40 0).zeroExtend 64), .int .w64 w1, .int .w64 wHead] by
    dsimp only [mdpWpBlock] at *
    cases (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.cliDropGlueGetIdentityClosureAtom.id == 0#64)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps)
      mdp_ind 4, 1, 1, E.hs.fut_drop_noop_ok, noopRetSpec, [] by ipm frame
      ipm intro pure _r0; ipm intro _
      v5_ipm_do (dsimp only [wpOps]; prog_term)
      ipm goal apply by h29
      ipm frame
    · simp only [↓reduceIte]
      ipm goal apply by h29
      ipm frame
  ipm enter as [hheld, hw1, ht40_re, h428_pts, he8_pts, h220_q, h230_q, h240_w,
                h2c8_ls, h2d0_ls, hls_fut1, hheapL, hk]
  ipm have hfut_vt consuming [hheld] by
    Entails.trans (Entails.rfl : HeldCtx ctx ⊢ ctx) E.hs.vt_load_session
  dsimp only [DynFutureVtableLoaded] at *
  ipm have [pure _hvt_p2, _hvt0, hvt8, hvt10, _hvt18] from hyp hfut_vt
  ipm have hvt8_s consuming [hvt8] by Entails.rfl
  v5_ipm_do prog_steps_block
  ipm have hvt10_s consuming [hvt10] by Entails.rfl
  v5_ipm_do (prog_enter; prog_steps)
  ipm update hls_raw consuming [hls_fut1] by boxedFut24Addr_to_raw m.Block lsFut _ _ _
  dsimp only [BoxedFutRawOwn] at *
  ipm have [pure hls_raw_p, hls_u24, hls_blk] from hyp hls_raw
  rcases hls_raw_p with ⟨hls_ne, _, _⟩
  mdp_exec 1, 5, 3, 0, E.deallocOk lsFut 24 paL saL, freeBlockNoRefundSpec,
    [hls_u24, hls_blk, hheapL] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, hls_ne⟩
    ipm frame
  ipm intro hheapL'
  v5_ipm_do (dsimp only [wpOps]; prog_term)
  have htr32 : ((word32OfBytesLE (t40.drop 36) 0).zeroExtend 64).truncate 32 = word32OfBytesLE (t40.drop 36) 0 := by bv_omega
  rw [htr32] at *
  ipm goal apply hyp hk
  dsimp only [ptsToU128, ptsToU32]
  ipm frame

set_option maxHeartbeats 800000 in
/-- Verifies `messageDecryptPrekeyClosureAtom` from entry `b0` (initial poll state `0#8`)
through `load_session` (`b32 -> b574` on `Err`), `SessionRecordRawOwn` materialization, and
`is_trusted_identity` (`b93/b100 -> b242 -> b247 -> b252 -> b565` on `Err` or `UntrustedIdentity`)
to `b103` (`+0x0800`). -/
theorem mdp_front_load_and_trust_b0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) {pa0 sa0 : Nat}
    {dqCt dqR dqSess dqIdPeers dqFs : Dfrac} {tree : FsTree} {ik : IdentityKey}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chIdPeers chSess : DirChanges}
    {Frame : SepProp}
    (ha : MdpArgsValid a) (hid_80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hrn_len : rName.length ≤ 8180)
    (hv_sess : DirValidRead tree sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hv_peers : DirValidRead tree identitiesDirBytes chIdPeers rName)
    (hbs_deser : ∀ bs, dirGetOpt tree.entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → sops.sessDeserBounded bs)
    (hpa0 : 1500000 + sops.sessPollPhys + sops.pollPhys ≤ pa0)
    (hsa0 : 128 + sops.sessPollSlots + sops.pollSlots ≤ sa0)
    (hload_prev_nil : ∀ prev curr, evalLoadSession sops.sessDec tree.entries chSess rName rDev =
      some (some (prev, curr)) → prev = []) :
    (ctx ∗
     ptsToUninit a.pollSretPtr 48 ∗
     MdpFutureInitOwn pl a.futPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
       a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
       a.kyberPreKeyStorePtr a.csprngPtr ∗
     ptsToUninit (ab 0) 3200 ∗
     CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
     IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt ik ∗
     DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 dqSess chSess ∗
     DirOwn m.Block (a.identityStorePtr + 40#64)
       (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dqIdPeers chIdPeers ∗
     openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa0 sa0 ∗ Frame ∗
     (∀ₛ (paE saE : Nat),
       ⌜(evalLoadSession sops.sessDec tree.entries chSess rName rDev = none ∨
         ∃ loadOpt, evalLoadSession sops.sessDec tree.entries chSess rName rDev = some loadOpt ∧
           (evalPeerIdentity tree.entries chIdPeers rName = none ∨
            ∃ pOpt, evalPeerIdentity tree.entries chIdPeers rName = some pOpt ∧
              peerTrustedBool pOpt ik = false)) ∧
        pa0 - (1500000 + sops.sessPollPhys + sops.pollPhys) ≤ paE ∧
        sa0 - (128 + sops.sessPollSlots + sops.pollSlots) ≤ saE⌝ -∗
       ((PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
         ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
         ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
         ptsToUninit (ab 0) 3200 ∗
         CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
         IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt ik ∗
         DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 dqSess chSess ∗
         DirOwn m.Block (a.identityStorePtr + 40#64)
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dqIdPeers chIdPeers ∗
         openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap paE saE ∗ Frame) -∗ retPost [])) ∗
     (∀ₛ (loadOpt : Option (List (List (BitVec 8)) × Option ProtoSessionData))
         (curr : Option ProtoSessionData) (peerOpt : Option IdentityKey)
         (pa2 sa2 : Nat) (wB0 wD0 : BitVec 64),
       ⌜evalLoadSession sops.sessDec tree.entries chSess rName rDev = some loadOpt ∧
        curr = (match loadOpt with | none => none | some (_, cu) => cu) ∧
        evalPeerIdentity tree.entries chIdPeers rName = some peerOpt ∧
        peerTrustedBool peerOpt ik = true ∧
        pa0 - (1500000 + sops.sessPollPhys + sops.pollPhys) ≤ pa2 ∧
        sa0 - (128 + sops.sessPollSlots + sops.pollSlots) ≤ sa2⌝ -∗
       ((ctx ∗
         ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗
         MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr ∗
         ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
         ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
         ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
         ptsToUninit (a.futPtr + 0x2c8#64) 0x68 ∗
         ptsToU64 (a.futPtr + 0x330#64) .full a.remoteAddrPtr ∗
         ptsToUninit (a.futPtr + 0x338#64) 0x50 ∗
         ptsToU64 (a.futPtr + 0x388#64) .full (a.ctPtr + 200#64) ∗
         ptsToU8 (a.futPtr + 0x390#64) .full 0#8 ∗
         ptsToUninit (a.futPtr + 0x391#64) 0x161 ∗
         ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
         ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
         ptsToUninit (ab 0) 0xa8 ∗
         ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
         ptsToU64 (ab 0 + 0xb0#64) .full wB0 ∗
         ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
         ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
         ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
         ptsToU64 (ab 0 + 0xd0#64) .full wD0 ∗
         ptsToUninit (ab 0 + 0xd8#64) 0xba8 ∗
         CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
         IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt ik ∗
         DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 dqSess chSess ∗
         DirOwn m.Block (a.identityStorePtr + 40#64)
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dqIdPeers chIdPeers ∗
         openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2 ∗ Frame) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 103
          [.int .w64 a.kyberPreKeyStorePtr, .int .w64 a.futPtr, .int .w64 a.pollSretPtr,
           .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
           .int .w64 (pl.atomAddr signedPreKeyStoreVtAtom.id),
           .int .w64 a.signedPreKeyStorePtr, .int .w64 (a.futPtr + 0xe0#64),
           .int .w64 a.ctPtr, .int .w64 (pl.atomAddr kyberPreKeyStoreVtAtom.id),
           .int .w64 a.preKeyStorePtr, .int .w64 a.remoteAddrPtr,
           .int .w64 (pl.atomAddr preKeyStoreVtAtom.id), .int .w64 a.localAddrPtr,
           .int .w64 a.identityStorePtr, .int .w64 (pl.atomAddr identityStoreVtAtom.id)]))) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 0
      [.int .w64 a.pollSretPtr, .int .w64 a.futPtr, .int .w64 a.cxPtr] := by
  ipm enter as [hctx, hsret, hfutInit, hu_all, haddr, hik, hdirS, hdirP, hocap, htree, hheap, hframe, herr_k, hok_k]
  have hto_held : ctx ⊢ HeldCtx ctx := Entails.rfl
  ipm have hheld consuming [hctx] by hto_held
  have hheld_sess_vt : HeldCtx ctx ⊢ HeldCtx ctx ∗
      ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x18#64) .discarded
        (pl.symAddr loadSessionSym) := by
    dsimp only [HeldCtx]
    refine Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right _ ?_)
    refine Entails.trans (stores_trait_vtables_of_hrm_ctx E.hctx) ?_
    dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.StoresTraitVtablesLoaded]
    sep_frame
  have hheld_fut_vt : HeldCtx ctx ⊢ HeldCtx ctx ∗
      DynFutureVtableLoaded pl loadSessionFutVtAtom
        LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.loadSessionPollAtom 24 := by
    dsimp only [HeldCtx]
    exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right _ E.hs.vt_load_session)
  have hheld_cst20 : HeldCtx ctx ⊢ HeldCtx ctx ∗
      ptsToU128 (pl.atomAddr libsignal_cli_handshake_cst16_off20AtomId) .discarded
        (vecNoneNicheWord ++ 0#64) := by
    dsimp only [HeldCtx]
    refine Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right _ ?_)
    rw [← cst16_20_u128 pl]
    exact hrm_ctx_hs_cst16_20 E.hctx
  -- Split MdpFutureInitOwn and ab 0 (3200)
  dsimp only [MdpFutureInitOwn] at *
  ipm have [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12, hf13,
            hu70_250, hf2c0, hu2c1_517] from hyp hfutInit
  ipm have [hu0_08, hu08_c78] consuming [hu_all] by Entails.of_eq (uninit_merge (ab 0) 8 0xc78 3200).symm
  -- Step b0 -> b6 -> b7 -> b13 -> b14
  v5_ipm_do prog_steps_block
  ipm have hs0_zero consuming [H] by Entails.rfl
  simp only [Bool.not_false, Bool.not_true, ↓reduceIte]
  v5_ipm_do prog_steps_block
  simp only [Bool.not_false, Bool.not_true, ↓reduceIte]
  v5_ipm_do prog_steps_block
  v5_ipm_do prog_steps_block
  -- Prepare futPtr + 0x00..0x70 as 128-bit pairs for b14's ldp q0,q1 [0], ldr q3 [0x60], etc.
  ipm have hq00 consuming [hf0, hf1] by Entails.of_eq (ptsTo_u128_eq_u64_pair a.futPtr _ _)
  ipm have hq10 consuming [hf2, hf3] by
    Entails.of_eq (by
      have h := ptsTo_u128_eq_u64_pair (a.futPtr + 0x10#64) a.localAddrPtr a.sessionStorePtr
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have hq20 consuming [hf4, hf5] by
    Entails.of_eq (by
      have h := ptsTo_u128_eq_u64_pair (a.futPtr + 0x20#64) (pl.atomAddr sessionStoreVtAtom.id) a.identityStorePtr
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have hq30 consuming [hf6, hf7] by
    Entails.of_eq (by
      have h := ptsTo_u128_eq_u64_pair (a.futPtr + 0x30#64) (pl.atomAddr identityStoreVtAtom.id) a.preKeyStorePtr
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have hq40 consuming [hf8, hf9] by
    Entails.of_eq (by
      have h := ptsTo_u128_eq_u64_pair (a.futPtr + 0x40#64) (pl.atomAddr preKeyStoreVtAtom.id) a.signedPreKeyStorePtr
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have hq50 consuming [hf10, hf11] by
    Entails.of_eq (by
      have h := ptsTo_u128_eq_u64_pair (a.futPtr + 0x50#64) (pl.atomAddr signedPreKeyStoreVtAtom.id) a.kyberPreKeyStorePtr
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have hq60 consuming [hf12, hf13] by
    Entails.of_eq (by
      have h := ptsTo_u128_eq_u64_pair (a.futPtr + 0x60#64) (pl.atomAddr kyberPreKeyStoreVtAtom.id) a.csprngPtr
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  -- Split hu70_250 into 16B × 7 + 0x170 + 0x70
  ipm have [u70_10, u80_240] consuming [hu70_250] by u_split_ab a.futPtr 0x70 16 0x240 0x80
  ipm have [u80_10, u90_230] consuming [u80_240] by u_split_ab a.futPtr 0x80 16 0x230 0x90
  ipm have [u90_10, ua0_220] consuming [u90_230] by u_split_ab a.futPtr 0x90 16 0x220 0xa0
  ipm have [ua0_10, ub0_210] consuming [ua0_220] by u_split_ab a.futPtr 0xa0 16 0x210 0xb0
  ipm have [ub0_10, uc0_200] consuming [ub0_210] by u_split_ab a.futPtr 0xb0 16 0x200 0xc0
  ipm have [uc0_10, ud0_1f0] consuming [uc0_200] by u_split_ab a.futPtr 0xc0 16 0x1f0 0xd0
  ipm have [ud0_10, ue0_1e0] consuming [ud0_1f0] by u_split_ab a.futPtr 0xd0 16 0x1e0 0xe0
  ipm have [ue0_170, u250_70] consuming [ue0_1e0] by u_split_ab a.futPtr 0xe0 0x170 0x70 0x250
  -- Split hu2c1_517 for futPtr + 0x2c8, 0x2d0
  ipm have [u2c1_7, u2c8_510] consuming [hu2c1_517] by u_split_ab a.futPtr 0x2c1 7 0x510 0x2c8
  ipm have [u2c8_8, u2d0_508] consuming [u2c8_510] by u_split_ab a.futPtr 0x2c8 8 0x508 0x2d0
  ipm have [u2d0_8, u2d8_500] consuming [u2d0_508] by u_split_ab a.futPtr 0x2d0 8 0x500 0x2d8
  -- Enter b14: step ldp q0, q1 [0] and ldr q3 [0x60], then split hq00/hq10 for ldr x1 [8] / ldr x0 [0x18]
  v5_ipm_do prog_steps
  ipm have [hf0', hf1'] consuming [hq00] by Entails.of_eq (ptsTo_u128_split_u64_pair a.futPtr _ _)
  ipm have [hf2', hf3'] consuming [hq10] by
    Entails.of_eq (by
      have h := ptsTo_u128_split_u64_pair (a.futPtr + 0x10#64) a.localAddrPtr a.sessionStorePtr
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  v5_ipm_do prog_steps
  simp only [trunc64_append_64]
  dsimp only [Val.encodeLE, Val.asInt, Val.as128] at *
  ipm have [ha10, ha11] consuming [H] by
    Entails.of_eq (by
      have h := ptsTo_u128_split_u64_pair (a.futPtr + 0xc0#64) (pl.atomAddr signedPreKeyStoreVtAtom.id) a.kyberPreKeyStorePtr
      dsimp only [ptsToU128] at h; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have [ha8, ha9] consuming [H1] by
    Entails.of_eq (by
      have h := ptsTo_u128_split_u64_pair (a.futPtr + 0xb0#64) (pl.atomAddr preKeyStoreVtAtom.id) a.signedPreKeyStorePtr
      dsimp only [ptsToU128] at h; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have [ha6, ha7] consuming [H11] by
    Entails.of_eq (by
      have h := ptsTo_u128_split_u64_pair (a.futPtr + 0xa0#64) (pl.atomAddr identityStoreVtAtom.id) a.preKeyStorePtr
      dsimp only [ptsToU128] at h; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have [ha4, ha5] consuming [H111] by
    Entails.of_eq (by
      have h := ptsTo_u128_split_u64_pair (a.futPtr + 0x90#64) (pl.atomAddr sessionStoreVtAtom.id) a.identityStorePtr
      dsimp only [ptsToU128] at h; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have [ha2, ha3] consuming [H1111] by
    Entails.of_eq (by
      have h := ptsTo_u128_split_u64_pair (a.futPtr + 0x80#64) a.localAddrPtr a.sessionStorePtr
      dsimp only [ptsToU128] at h; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have [ha0, ha1] consuming [H11111] by
    Entails.of_eq (by
      have h := ptsTo_u128_split_u64_pair (a.futPtr + 0x70#64) a.ctPtr a.remoteAddrPtr
      dsimp only [ptsToU128] at h; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have [ha12, ha13] consuming [H111111] by
    Entails.of_eq (by
      have h := ptsTo_u128_split_u64_pair (a.futPtr + 0xd0#64) (pl.atomAddr kyberPreKeyStoreVtAtom.id) a.csprngPtr
      dsimp only [ptsToU128] at h; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h)
  ipm have [hheld, hsess_vt_p] consuming [hheld] by hheld_sess_vt
  ipm have hsess_vt_s consuming [hsess_vt_p] by Entails.rfl
  v5_ipm_do prog_steps
  -- Call load_session (cc=2, 2 -> 2)
  have hpa24 : mallocPhysCost 24 ≤ pa0 := Nat.le_trans (by decide : mallocPhysCost 24 ≤ 132608) (by omega)
  have hsa24 : mallocSlotsCost 24 ≤ sa0 := Nat.le_trans (by decide : mallocSlotsCost 24 ≤ 32) (by omega)
  mdp_ind 2, 2, 2, E.hs.load_session_ok a.sessionStorePtr a.remoteAddrPtr pa0 sa0,
    loadSessionSpec, [hheap] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, hpa24, hsa24⟩
    ipm frame
  ipm intro pure lsFut; ipm intro pure lsVt; ipm intro hls_post
  ipm have [pure hls_vt_eq, hls_fut, hheap1] from hyp hls_post
  subst hls_vt_eq
  v5_ipm_do prog_steps
  ipm have h2d0_ls consuming [H] by Entails.rfl
  ipm have h2c8_ls consuming [H1] by Entails.rfl
  -- Now in b15 (poll loadSessionFut): split ab 0 + 8 (0xc78) for ab 0 + 0x3f0 (368B)
  ipm have [hu08_e0, hue8_b98] consuming [hu08_c78] by u_split_ab (ab 0) 8 0xe0 0xb98 0xe8
  ipm have [hue8_138, hu220_a60] consuming [hue8_b98] by u_split_ab (ab 0) 0xe8 0x138 0xa60 0x220
  ipm have [hu220_10, hu230_a50] consuming [hu220_a60] by u_split_ab (ab 0) 0x220 16 0xa50 0x230
  ipm have [hu230_10, hu240_a40] consuming [hu230_a50] by u_split_ab (ab 0) 0x230 16 0xa40 0x240
  ipm have [hu240_04, hu244_a3c] consuming [hu240_a40] by u_split_ab (ab 0) 0x240 4 0xa3c 0x244
  ipm have [hu244_1ac, hu3f0_890] consuming [hu244_a3c] by u_split_ab (ab 0) 0x244 0x1ac 0x890 0x3f0
  ipm have [hu3f0_368, hu560_720] consuming [hu3f0_890] by u_split_ab (ab 0) 0x3f0 368 0x720 0x560
  ipm have [hheld, hfut_vt] consuming [hheld] by hheld_fut_vt
  dsimp only [DynFutureVtableLoaded] at *
  ipm have [pure _hvt_p, _hvt0, _hvt8, _hvt10, hvt18] from hyp hfut_vt
  ipm have hvt18_s consuming [hvt18] by Entails.rfl
  v5_ipm_do prog_steps
  have h3f0_368 : (ab 0 + 0x3f0#64).toNat + 368 ≤ 2 ^ 64 := ab0_bound hab (off := 0x3f0) (len := 368) (by omega)
  have h3f0_al : (ab 0 + 0x3f0#64).toNat % 8 = 0 := ab0_mod8 hab (off := 0x3f0) (by decide) (by omega)
  have hpa0_poll : sops.sessPollPhys ≤ pa0 - mallocPhysCost 24 := by
    have : mallocPhysCost 24 ≤ 132608 := by decide
    omega
  have hsa0_poll : sops.sessPollSlots ≤ sa0 - mallocSlotsCost 24 := by
    have : mallocSlotsCost 24 ≤ 32 := by decide
    omega
  ipm have [haddr_ref, haddr_w] consuming [haddr] by
    cliAddressOwn_as_ref m.Block a.remoteAddrPtr dqR rName rDev
  mdp_ind_sret 1, 2,
    E.hs.poll_load_session_ok (ab 0 + 0x3f0#64) lsFut a.sessionStorePtr a.remoteAddrPtr
      dqSess dqR dqFs tree chSess rName rDev
      (pa0 - mallocPhysCost 24) (sa0 - mallocSlotsCost 24),
    loadSessionPollSpec, [hu3f0_368, hls_fut, hdirS, haddr_ref, hocap, htree, hheap1] by
    ipm goal split left []
    · ipm goal pure
      refine ⟨rfl, rfl, h3f0_al, h3f0_368, hrn_len, hv_sess, hbs_deser, hpa0_poll, hsa0_poll⟩
    · ipm frame
  ipm intro hls_poll
  ipm have ⟨pure paL, pure saL, pure hpL, hls_res, hls_fut1, hdirS, haddr_ref, hocap, htree, hheapL⟩
    from hyp hls_poll
  rcases hpL with ⟨hpaL_ge, hsaL_ge⟩
  ipm have haddr consuming [haddr_ref, haddr_w] by sepImp_mp_swap _ _
  have hpaL_tr : 1300000 + sops.pollPhys ≤ paL := by
    have : mallocPhysCost 24 ≤ 132608 := by decide
    omega
  have hsaL_tr : 96 + sops.pollSlots ≤ saL := by
    have : mallocSlotsCost 24 ≤ 32 := by decide
    omega
  have hpaL_err : pa0 - (1500000 + sops.sessPollPhys + sops.pollPhys) ≤ paL := by
    have : mallocPhysCost 24 ≤ 132608 := by decide
    omega
  have hsaL_err : sa0 - (128 + sops.sessPollSlots + sops.pollSlots) ≤ saL := by
    have : mallocSlotsCost 24 ≤ 32 := by decide
    omega
  -- Case split on evalLoadSession
  cases hload : evalLoadSession sops.sessDec tree.entries chSess rName rDev with
  | none =>
    dsimp only [LoadSessionPollResultOwn] at *
    ipm have ⟨pure tail312, pure h312, hwHead, hspe, ht312⟩ from hyp hls_res
    rcases h312 with ⟨_, htl312⟩
    have hsret48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1
    ipm have hspe_rel consuming [hspe] by
      relocHead_speAny m.Block ((ab 0 + 0x3f0#64) + 8#64) a.pollSretPtr hsret48
    ipm have ⟨pure w0, pure tail40, pure hspe_p, hw0, ht40_pts, hspe_w⟩ from hyp hspe_rel
    rcases hspe_p with ⟨_, ht40⟩
    -- Step b15 -> b27 (drop loadSessionFut via helper) -> b31 -> b32 -> b574!
    v5_ipm_do prog_steps
    simp only [show (!(resultOkNeg2Word + 3#64 == 0#64)) = true by decide, ↓reduceIte]
    have hw0_eq : ptsToU64 ((ab 0 + 0x3f0#64) + 8#64) .full w0 = ptsToU64 (ab 0 + 0x3f8#64) .full w0 := by
      rw [show (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64 by bv_omega]
    ipm have hw0' consuming [hw0] by Entails.of_eq hw0_eq
    have ht40_a : ptsTo (((ab 0 + 0x3f0#64) + 8#64) + 8#64) .full tail40 = ptsTo (ab 0 + 0x400#64) .full tail40 := by
      rw [show ((ab 0 + 0x3f0#64) + 8#64) + 8#64 = ab 0 + 0x400#64 by bv_omega]
    ipm have ht40_pts' consuming [ht40_pts] by Entails.of_eq ht40_a
    have ht312_a : ptsTo ((ab 0 + 0x3f0#64) + 56#64) .full tail312 = ptsTo (ab 0 + 0x428#64) .full tail312 := by
      rw [show (ab 0 + 0x3f0#64) + 56#64 = ab 0 + 0x428#64 by bv_omega]
    ipm have ht312' consuming [ht312] by Entails.of_eq ht312_a
    ipm have [hheld, hheld2] consuming [hheld] by
      (show HeldCtx ctx ⊢ HeldCtx ctx ∗ HeldCtx ctx from
        Entails.of_eq (AtomSep.pers_dup ctx))
    have hdrop27 := mdp_drop_load_sess_fut_b27 E hab retPost tailPost a
      (lsFut := lsFut) (wHead := resultOkNeg2Word) (w1 := w0) (t40 := tail40) (t312 := tail312)
      (paL := paL) (saL := saL) ht40 htl312
    dsimp only [mdpWpBlock] at hdrop27
    ipm goal apply by hdrop27
    ipm goal split left [hheld2]; · ipm goal exact hheld2
    ipm goal split left [hw0']; · ipm goal exact hw0'
    ipm goal split left [ht40_pts']; · ipm goal exact ht40_pts'
    ipm goal split left [ht312']; · ipm goal exact ht312'
    ipm goal split left [hue8_138]; · ipm goal exact hue8_138
    ipm goal split left [hu220_10]; · ipm goal exact hu220_10
    ipm goal split left [hu230_10]; · ipm goal exact hu230_10
    ipm goal split left [hu240_04]; · ipm goal exact hu240_04
    ipm goal split left [h2c8_ls]; · dsimp only [Val.encodeLE, Val.asInt, ptsToU64]; ipm goal exact h2c8_ls
    ipm goal split left [h2d0_ls]; · dsimp only [Val.encodeLE, Val.asInt, ptsToU64]; ipm goal exact h2d0_ls
    ipm goal split left [hls_fut1]; · ipm goal exact hls_fut1
    ipm goal split left [hheapL]; · ipm goal exact hheapL
    ipm intro h27_post
    ipm have [hw0', ht40_pts', h428_pts, he8_pts, h220_q, h230_q, h240_w, h2c8_ls, h2d0_ls, hheapL']
      from hyp h27_post
    v5_ipm_do prog_steps_block
    simp only [show (!(resultOkNeg2Word + 2#64 == 0#64)) = false by decide, Bool.false_eq_true, ↓reduceIte]
    -- Now at b32 (ElimBupd)! Split hu244_1ac for ab 0 + 0x380..0x3a4 (36B)
    ipm have [hu244_13c, hu380_70] consuming [hu244_1ac] by u_split_ab (ab 0) 0x244 0x13c 0x70 0x380
    ipm have [hu380_10, hu390_60] consuming [hu380_70] by u_split_ab (ab 0) 0x380 16 0x60 0x390
    ipm have [hu390_10, hu3a0_50] consuming [hu390_60] by u_split_ab (ab 0) 0x390 16 0x50 0x3a0
    ipm have [hu3a0_04, hu3a4_4c] consuming [hu3a0_50] by u_split_ab (ab 0) 0x3a0 4 0x4c 0x3a4
    v5_ipm_do prog_steps_block
    dsimp only [Val.encodeLE, Val.asInt, Val.as128] at *
    simp only [↓reduceDIte]
    have htl36_eq :
        (ptsTo (ab 0 + 0x380#64) .full (leBytes128 (word128OfBytesLE (tail40.drop 4) 0)) ∗
         ptsTo (ab 0 + 0x390#64) .full (leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
         ptsTo (ab 0 + 0x3a0#64) .full (leBytes32 (word32OfBytesLE (tail40.drop 36) 0))) =
        ptsTo (ab 0 + 0x380#64) .full (tail40.drop 4) := by
      have h1 := tail40_drop4_of_parts (ab 0 + 0x380#64) ht40
      dsimp only [ptsToU128, ptsToU32] at h1
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 ⊢
      exact h1
    ipm have htl36 consuming [H1, H, H11] by Entails.of_eq htl36_eq
    have : ∀ args, AtomSep.IPM.ElimBupd
        (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
          { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
          { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 574 args) :=
      fun _ => mdp_wpBlock_elimBupd_of_pures_load
        [(.const .w64 352#64, []), (.bin .add .w64, [3, 0])] .w128 0 _ (by rfl) (by rfl)
    ipm update u2c0_1 consuming [hf2c0] by u_reclaim1 _ _
    have h574 := mdp_blk574_exit (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) (pops := pops) (sops := sops)
      ab retPost tailPost a.futPtr a.pollSretPtr w0
      ((word32OfBytesLE tail40 0).zeroExtend 64) ht40 (by bv_omega)
    dsimp only [mdpWpBlock] at h574
    ipm goal apply by h574
    ipm goal split left [hsret]; · ipm goal exact hsret
    ipm goal split left [u2c0_1]; · ipm goal exact u2c0_1
    ipm goal split left [htl36]; · ipm goal exact htl36
    ipm intro hex
    ipm have [hsrw0, hsrt40, hst1, htl36'] from hyp hex
    ipm have hpoll consuming [hsrw0, hsrt40, hspe_w] by sepImp_mp_pair _ _ _
    -- Reclaim all futPtr & ab 0 slots!
    ipm update uf0' consuming [hf0'] by u_reclaim8 _ _
    ipm update uf1' consuming [hf1'] by u_reclaim8 _ _
    ipm update uf2' consuming [hf2'] by u_reclaim8 _ _
    ipm update uf3' consuming [hf3'] by u_reclaim8 _ _
    ipm update uq20 consuming [hq20] by u_reclaim16 _ _
    ipm update uq30 consuming [hq30] by u_reclaim16 _ _
    ipm update uq40 consuming [hq40] by u_reclaim16 _ _
    ipm update uq50 consuming [hq50] by u_reclaim16 _ _
    ipm update uq60 consuming [hq60] by u_reclaim16 _ _
    ipm have uf_10 consuming [uf0', uf1'] by Entails.of_eq (uninit_merge a.futPtr 8 8 16)
    ipm have uf_18 consuming [uf_10, uf2'] by Entails.of_eq (uninit_merge a.futPtr 16 8 24)
    ipm have uf_20 consuming [uf_18, uf3'] by Entails.of_eq (uninit_merge a.futPtr 24 8 32)
    ipm have uf_30 consuming [uf_20, uq20] by Entails.of_eq (uninit_merge a.futPtr 32 16 48)
    ipm have uf_40 consuming [uf_30, uq30] by Entails.of_eq (uninit_merge a.futPtr 48 16 64)
    ipm have uf_50 consuming [uf_40, uq40] by Entails.of_eq (uninit_merge a.futPtr 64 16 80)
    ipm have uf_60 consuming [uf_50, uq50] by Entails.of_eq (uninit_merge a.futPtr 80 16 96)
    ipm have uf_70 consuming [uf_60, uq60] by Entails.of_eq (uninit_merge a.futPtr 96 16 0x70)
    ipm update uargs consuming [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13] by
      reclaim_argsBlock_flat pl a
    ipm have uf_e0 consuming [uf_70, uargs] by Entails.of_eq (uninit_merge a.futPtr 0x70 0x70 0xe0)
    ipm have uf_250 consuming [uf_e0, ue0_170] by Entails.of_eq (uninit_merge a.futPtr 0xe0 0x170 0x250)
    ipm have uf_2c0 consuming [uf_250, u250_70] by Entails.of_eq (uninit_merge a.futPtr 0x250 0x70 0x2c0)
    ipm update u2c8' consuming [h2c8_ls] by u_reclaim8 _ _
    ipm update u2d0' consuming [h2d0_ls] by u_reclaim8 _ _
    ipm have uf_2d0 consuming [u2c1_7, u2c8'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 7 8 0x2c8 15)
    ipm have uf_2d8 consuming [uf_2d0, u2d0'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 15 8 0x2d0 23)
    ipm have uf_517 consuming [uf_2d8, u2d8_500] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 23 0x500 0x2d8 0x517)
    -- Reclaim ab 0 (3200 B)
    ipm update us0_8 consuming [hs0_zero] by u_reclaim8 _ _
    ipm update use8 consuming [he8_pts] by forget_ptsTo_len (ab 0 + 0xe8#64) tail312 312 htl312
    ipm update us220 consuming [h220_q] by u_reclaim16 _ _
    ipm update us230 consuming [h230_q] by u_reclaim16 _ _
    ipm update us240 consuming [h240_w] by u_reclaim4 _ _
    ipm update us380 consuming [htl36'] by forget_ptsTo_len (ab 0 + 0x380#64) (tail40.drop 4) 36 (by simp [ht40])
    ipm update us3f0 consuming [hwHead] by u_reclaim8 _ _
    ipm update us3f8 consuming [hw0'] by u_reclaim8 _ _
    ipm update us400 consuming [ht40_pts'] by forget_ptsTo_len (ab 0 + 0x400#64) tail40 40 ht40
    ipm update us428 consuming [h428_pts] by forget_ptsTo_len (ab 0 + 0x428#64) tail312 312 htl312
    ipm have um1 consuming [us0_8, hu08_e0] by Entails.of_eq (uninit_merge (ab 0) 8 0xe0 0xe8)
    ipm have um2 consuming [um1, use8] by Entails.of_eq (uninit_merge (ab 0) 0xe8 0x138 0x220)
    ipm have um3 consuming [um2, us220] by Entails.of_eq (uninit_merge (ab 0) 0x220 16 0x230)
    ipm have um4 consuming [um3, us230] by Entails.of_eq (uninit_merge (ab 0) 0x230 16 0x240)
    ipm have um5 consuming [um4, us240] by Entails.of_eq (uninit_merge (ab 0) 0x240 4 0x244)
    ipm have um6 consuming [um5, hu244_13c] by Entails.of_eq (uninit_merge (ab 0) 0x244 0x13c 0x380)
    ipm have um7 consuming [um6, us380] by Entails.of_eq (uninit_merge (ab 0) 0x380 36 0x3a4)
    ipm have um8 consuming [um7, hu3a4_4c] by Entails.of_eq (uninit_merge (ab 0) 0x3a4 0x4c 0x3f0)
    ipm have um9 consuming [um8, us3f0] by Entails.of_eq (uninit_merge (ab 0) 0x3f0 8 0x3f8)
    ipm have um10 consuming [um9, us3f8] by Entails.of_eq (uninit_merge (ab 0) 0x3f8 8 0x400)
    ipm have um11 consuming [um10, us400] by Entails.of_eq (uninit_merge (ab 0) 0x400 40 0x428)
    ipm have um12 consuming [um11, us428] by Entails.of_eq (uninit_merge (ab 0) 0x428 312 0x560)
    ipm have um13 consuming [um12, hu560_720] by Entails.of_eq (uninit_merge (ab 0) 0x560 0x720 3200)
    ipm have herr1 consuming [herr_k] by AtomSep.sepForall_elim _ paL
    ipm have herr2 consuming [herr1] by AtomSep.sepForall_elim _ saL
    ipm goal apply hyp herr2
    ipm goal split left []; · ipm goal pure; exact ⟨Or.inl trivial, hpaL_err, hsaL_err⟩
    dsimp only [PollReadyVecResultOwn]
    ipm frame
  | some loadOpt =>
    cases loadOpt with
    | none =>
      dsimp only [LoadSessionPollResultOwn] at *
      ipm have ⟨pure tail360, pure h360, hwHead, ht360⟩ from hyp hls_res
      rcases h360 with ⟨_, htl360⟩
      let w1 := word64OfBytesLE tail360 0
      let t40 := (tail360.drop 8).take 40
      let t312 := tail360.drop 48
      have hl40 : t40.length = 40 := by simp [t40, htl360]
      have hl312 : t312.length = 312 := by simp [t312, htl360]
      have h360_eq :
          ptsTo ((ab 0 + 0x3f0#64) + 8#64) .full tail360 =
          (ptsToU64 (ab 0 + 0x3f8#64) .full w1 ∗
           ptsTo (ab 0 + 0x400#64) .full t40 ∗
           ptsTo (ab 0 + 0x428#64) .full t312) := by
        have h := split_360_8_40_312 (ab 0 + 0x3f8#64) htl360
        rw [show (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64 by bv_omega]
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h
      ipm have [hw1, ht40_pts, ht312_pts] consuming [ht360] by Entails.of_eq h360_eq
      -- Step b15 -> b27 (drop loadSessionFut) -> b31 -> b69 -> b81 -> b82!
      v5_ipm_do prog_steps
      simp only [show (!(vecNoneNicheWord + 3#64 == 0#64)) = true by decide, ↓reduceIte]
      ipm have [hheld, hheld2] consuming [hheld] by
        (show HeldCtx ctx ⊢ HeldCtx ctx ∗ HeldCtx ctx from
          Entails.of_eq (AtomSep.pers_dup ctx))
      have hdrop27 := mdp_drop_load_sess_fut_b27 E hab retPost tailPost a
        (lsFut := lsFut) (wHead := vecNoneNicheWord) (w1 := w1) (t40 := t40) (t312 := t312)
        (paL := paL) (saL := saL) hl40 hl312
      dsimp only [mdpWpBlock] at hdrop27
      ipm goal apply by hdrop27
      ipm goal split left [hheld2]; · ipm goal exact hheld2
      ipm goal split left [hw1]; · ipm goal exact hw1
      ipm goal split left [ht40_pts]; · ipm goal exact ht40_pts
      ipm goal split left [ht312_pts]; · ipm goal exact ht312_pts
      ipm goal split left [hue8_138]; · ipm goal exact hue8_138
      ipm goal split left [hu220_10]; · ipm goal exact hu220_10
      ipm goal split left [hu230_10]; · ipm goal exact hu230_10
      ipm goal split left [hu240_04]; · ipm goal exact hu240_04
      ipm goal split left [h2c8_ls]; · dsimp only [Val.encodeLE, Val.asInt, ptsToU64]; ipm goal exact h2c8_ls
      ipm goal split left [h2d0_ls]; · dsimp only [Val.encodeLE, Val.asInt, ptsToU64]; ipm goal exact h2d0_ls
      ipm goal split left [hls_fut1]; · ipm goal exact hls_fut1
      ipm goal split left [hheapL]; · ipm goal exact hheapL
      ipm intro h27_post
      ipm have [hw1, ht40_pts, h428_pts, he8_pts, h220_q, h230_q, h240_w, h2c8_ls, h2d0_ls, hheapL']
        from hyp h27_post
      v5_ipm_do prog_steps_block
      simp only [show (!(vecNoneNicheWord + 2#64 == 0#64)) = true by decide, ↓reduceIte]
      -- Now at b69 -> b81 (loads cst16_off20 into futPtr + 0xf0) -> b82!
      ipm have [he0_16, hf0_352_u] consuming [ue0_170] by u_split_ab a.futPtr 0xe0 16 352 0xf0
      ipm have [hf0_16_u, h100_336_u] consuming [hf0_352_u] by u_split_ab a.futPtr 0xf0 16 336 0x100
      v5_ipm_do prog_steps_block
      simp only [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide, ↓reduceIte]
      -- Enter b81 up to ldr q0 [cst16_off20] so goal has ElimUninit!
      v5_ipm_do (prog_enter; repeat prog_pure)
      ipm update exists tail336, [pure hl336, h100_336] from hyp h100_336_u
      ipm have [hheld, hcst20] consuming [hheld] by hheld_cst20
      have hcst20_eq :
          ptsToU128 (pl.atomAddr libsignal_cli_handshake_cst16_off20AtomId) .discarded (vecNoneNicheWord ++ 0#64) =
          ptsToU128 ((progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 }
            (fun o _ => onExit o)).symAddr (mdpEnvCtx pl ctx m pops sops) 5) .discarded (vecNoneNicheWord ++ 0#64) := by
        rw [← mdpSymAddr_5 pl]; rfl
      ipm have hcst20' consuming [hcst20] by Entails.of_eq hcst20_eq
      ipm have hcst20_s consuming [hcst20'] by Entails.rfl
      v5_ipm_do prog_steps_block
      -- Now at b82 (ElimBupd)! Reclaim all dead fut & stack slots and pack wand for SessionRecordRawOwn [] none!
      dsimp only [Val.encodeLE, Val.asInt, Val.as128] at *
      let tail352_n := leBytes64 0#64 ++ leBytes64 vecNoneNicheWord ++ tail336
      have htl352_n : tail352_n.length = 352 := by simp [tail352_n, hl336]
      have hle128_cst : leBytes128 (vecNoneNicheWord ++ 0#64) = leBytes64 0#64 ++ leBytes64 vecNoneNicheWord := by decide
      have hf0_352_eq :
          (ptsTo (a.futPtr + 0xf0#64) .full (leBytes128 (vecNoneNicheWord ++ 0#64)) ∗
           ptsTo (a.futPtr + 0x100#64) .full tail336) =
          ptsTo (a.futPtr + 0xf0#64) .full tail352_n := by
        rw [hle128_cst]
        have hm := (ptsTo_append (addr := a.futPtr + 0xf0#64) (dq := .full)
          (bs1 := leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) (bs2 := tail336) (by simp [hl336])).symm
        rw [show (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord).length = 16 from rfl,
            show (a.futPtr + 0xf0#64) + 16#64 = a.futPtr + 0x100#64 by bv_omega] at hm
        exact hm
      ipm have hf0_352 consuming [H, h100_336] by Entails.of_eq hf0_352_eq
      have : ∀ args, AtomSep.IPM.ElimBupd
          (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
            { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
            { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 82 args) :=
        fun _ => mdp_wpBlock_elimBupd_of_pures_load
          [(.const .w64 112#64, []), (.bin .add .w64, [8, 0])] .w128 0 _ (by rfl) (by rfl)
      have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
      have hwand0 : emp ⊢ ((ptsToU64 (a.futPtr + 0xe0#64) .full 0#64 ∗
          ptsTo (a.futPtr + 0xe8#64) .full (leBytes64 8#64 ++ tail352_n)) -∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none) := by
        refine sepImp_intro ?_; rw [emp_sepConj]; dsimp only [tail352_n]; simp only [List.append_assoc]
        rw [ptsTo_append (addr := a.futPtr + 0xe8#64) (by simp [hl336]),
            show (leBytes64 8#64).length = 8 from rfl,
            show (a.futPtr + 0xe8#64) + BitVec.ofNat 64 8 = a.futPtr + 0xf0#64 by bv_omega,
            ptsTo_append (addr := a.futPtr + 0xf0#64) (by simp [hl336]),
            show (leBytes64 0#64).length = 8 from rfl,
            show (a.futPtr + 0xf0#64) + 8#64 = a.futPtr + 0xf8#64 by bv_omega,
            ptsTo_append (addr := a.futPtr + 0xf8#64) (by simp [hl336]),
            show (leBytes64 vecNoneNicheWord).length = 8 from rfl]
        have hvv : (ptsToU64 (a.futPtr + 0xe0#64) .full 0#64 ∗
            ptsTo (a.futPtr + 0xe8#64) .full (leBytes64 8#64) ∗
            ptsTo (a.futPtr + 0xf0#64) .full (leBytes64 0#64)) ⊢
            RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [] := by
          unfold RustVecVecU8Own
          refine Entails.trans ?_ (sepExists_intro _ 0)
          refine Entails.trans ?_ (sepExists_intro _ 8#64)
          rw [pure_eq_emp ⟨by bv_omega, by decide, by decide, by decide, by decide, by decide, by decide⟩,
              emp_sepConj]
          simp only [↓reduceIte, sepConj_emp, List.length_nil]
          dsimp only [ptsToU64]
          rw [show (a.futPtr + 0xe0#64) + 8#64 = a.futPtr + 0xe8#64 by bv_omega,
              show (a.futPtr + 0xe0#64) + 16#64 = a.futPtr + 0xf0#64 by bv_omega]; sep_perm
        have hopt : (ptsTo (a.futPtr + 0xf8#64) .full (leBytes64 vecNoneNicheWord) ∗
            ptsTo ((a.futPtr + 0xf8#64) + 8#64) .full tail336) ⊢
            OptSessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full none := by
          dsimp only [OptSessionStructureOwn, ptsToU64]
          refine Entails.trans ?_ (sepExists_intro _ tail336)
          rw [pure_eq_emp ⟨by bv_omega, hl336⟩, emp_sepConj]; exact Entails.rfl
        dsimp only [SessionRecordRawOwn]
        rw [pure_eq_emp (by bv_omega), emp_sepConj,
            show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]
        exact Entails.trans (by sep_perm) (sepConj_mono hvv hopt)
      ipm have hrec_w by hwand0
      -- Reclaim futPtr 0..0x70, 0x2c0, 0x2c1..0x7d8, and ab 0 (3200 B)
      ipm update uf0' consuming [hf0'] by u_reclaim8 _ _
      ipm update uf1' consuming [hf1'] by u_reclaim8 _ _
      ipm update uf2' consuming [hf2'] by u_reclaim8 _ _
      ipm update uf3' consuming [hf3'] by u_reclaim8 _ _
      ipm update uq20 consuming [hq20] by u_reclaim16 _ _
      ipm update uq30 consuming [hq30] by u_reclaim16 _ _
      ipm update uq40 consuming [hq40] by u_reclaim16 _ _
      ipm update uq50 consuming [hq50] by u_reclaim16 _ _
      ipm update uq60 consuming [hq60] by u_reclaim16 _ _
      ipm have uf_10 consuming [uf0', uf1'] by Entails.of_eq (uninit_merge a.futPtr 8 8 16)
      ipm have uf_18 consuming [uf_10, uf2'] by Entails.of_eq (uninit_merge a.futPtr 16 8 24)
      ipm have uf_20 consuming [uf_18, uf3'] by Entails.of_eq (uninit_merge a.futPtr 24 8 32)
      ipm have uf_30 consuming [uf_20, uq20] by Entails.of_eq (uninit_merge a.futPtr 32 16 48)
      ipm have uf_40 consuming [uf_30, uq30] by Entails.of_eq (uninit_merge a.futPtr 48 16 64)
      ipm have uf_50 consuming [uf_40, uq40] by Entails.of_eq (uninit_merge a.futPtr 64 16 80)
      ipm have uf_60 consuming [uf_50, uq50] by Entails.of_eq (uninit_merge a.futPtr 80 16 96)
      ipm have uf_70 consuming [uf_60, uq60] by Entails.of_eq (uninit_merge a.futPtr 96 16 0x70)
      ipm update u2c0_1 consuming [hf2c0] by u_reclaim1 _ _
      ipm update u2c8' consuming [h2c8_ls] by u_reclaim8 _ _
      ipm update u2d0' consuming [h2d0_ls] by u_reclaim8 _ _
      ipm have uf_2d0 consuming [u2c1_7, u2c8'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 7 8 0x2c8 15)
      ipm have uf_2d8 consuming [uf_2d0, u2d0'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 15 8 0x2d0 23)
      ipm have uf_517 consuming [uf_2d8, u2d8_500] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 23 0x500 0x2d8 0x517)
      ipm update us0_8 consuming [hs0_zero] by u_reclaim8 _ _
      ipm update use8 consuming [he8_pts] by forget_ptsTo_len (ab 0 + 0xe8#64) t312 312 hl312
      ipm update us220 consuming [h220_q] by u_reclaim16 _ _
      ipm update us230 consuming [h230_q] by u_reclaim16 _ _
      ipm update us240 consuming [h240_w] by u_reclaim4 _ _
      ipm update us3f0 consuming [hwHead] by u_reclaim8 _ _
      ipm update us3f8 consuming [hw1] by u_reclaim8 _ _
      ipm update us400 consuming [ht40_pts] by forget_ptsTo_len (ab 0 + 0x400#64) t40 40 hl40
      ipm update us428 consuming [h428_pts] by forget_ptsTo_len (ab 0 + 0x428#64) t312 312 hl312
      ipm have um1 consuming [us0_8, hu08_e0] by Entails.of_eq (uninit_merge (ab 0) 8 0xe0 0xe8)
      ipm have um2 consuming [um1, use8] by Entails.of_eq (uninit_merge (ab 0) 0xe8 0x138 0x220)
      ipm have um3 consuming [um2, us220] by Entails.of_eq (uninit_merge (ab 0) 0x220 16 0x230)
      ipm have um4 consuming [um3, us230] by Entails.of_eq (uninit_merge (ab 0) 0x230 16 0x240)
      ipm have um5 consuming [um4, us240] by Entails.of_eq (uninit_merge (ab 0) 0x240 4 0x244)
      ipm have um6 consuming [um5, hu244_1ac] by Entails.of_eq (uninit_merge (ab 0) 0x244 0x1ac 0x3f0)
      ipm have um7 consuming [um6, us3f0] by Entails.of_eq (uninit_merge (ab 0) 0x3f0 8 0x3f8)
      ipm have um8 consuming [um7, us3f8] by Entails.of_eq (uninit_merge (ab 0) 0x3f8 8 0x400)
      ipm have um9 consuming [um8, us400] by Entails.of_eq (uninit_merge (ab 0) 0x400 40 0x428)
      ipm have um10 consuming [um9, us428] by Entails.of_eq (uninit_merge (ab 0) 0x428 312 0x560)
      ipm have um11 consuming [um10, hu560_720] by Entails.of_eq (uninit_merge (ab 0) 0x560 0x720 3200)
      ipm have hctx consuming [hheld] by (Entails.rfl : HeldCtx ctx ⊢ ctx)
      have htr82 := mdp_trust_from_b82 E hab retPost tailPost a (pa1 := paL) (sa1 := saL)
        (w23 := 8#64) (w25 := 0#64) (tail352 := tail352_n) (prev := []) (curr := none)
        (dqCt := dqCt) (dqR := dqR) (dqIdPeers := dqIdPeers) (dqFs := dqFs) (tree := tree)
        (ik := ik) (rName := rName) (rDev := rDev) (chIdPeers := chIdPeers)
        (Frame := DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 dqSess chSess ∗ Frame)
        ha hid_80 hrn_len hv_peers hpaL_tr hsaL_tr htl352_n
      dsimp only [mdpWpBlock] at htr82
      ipm goal apply by htr82
      ipm goal split left [hctx]; · ipm goal exact hctx
      ipm goal split left [hsret]; · ipm goal exact hsret
      ipm goal split left [uf_70]; · ipm goal exact uf_70
      ipm goal split left [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13]
      · dsimp only [MdpArgsBlock]; ipm frame
      ipm goal split left [he0_16]; · ipm goal exact he0_16
      ipm goal split left [hf0_352]; · ipm goal exact hf0_352
      ipm goal split left [hrec_w]; · ipm goal exact hrec_w
      ipm goal split left [u250_70]; · ipm goal exact u250_70
      ipm goal split left [u2c0_1]; · ipm goal exact u2c0_1
      ipm goal split left [uf_517]; · ipm goal exact uf_517
      ipm goal split left [um11]; · ipm goal exact um11
      ipm goal split left [haddr]; · ipm goal exact haddr
      ipm goal split left [hik]; · ipm goal exact hik
      ipm goal split left [hdirP]; · ipm goal exact hdirP
      ipm goal split left [hocap]; · ipm goal exact hocap
      ipm goal split left [htree]; · ipm goal exact htree
      ipm goal split left [hheapL']; · ipm goal exact hheapL'
      ipm goal split left [hdirS, hframe]; · ipm frame
      ipm goal split left [herr_k]
      · ipm intro pure paE; ipm intro pure saE; ipm intro pure hpE
        ipm intro hex
        ipm have herr1 consuming [herr_k] by AtomSep.sepForall_elim _ paE
        ipm have herr2 consuming [herr1] by AtomSep.sepForall_elim _ saE
        ipm goal apply hyp herr2
        ipm goal split left []
        · ipm goal pure
          have hpa_m : mallocPhysCost 24 ≤ 132608 := by decide
          have hsa_m : mallocSlotsCost 24 ≤ 32 := by decide
          exact ⟨Or.inr ⟨none, rfl, hpE.1⟩, by omega, by omega⟩
        · ipm frame
      · ipm intro pure peerOpt; ipm intro pure pa2; ipm intro pure sa2
        ipm intro pure wB0; ipm intro pure wD0; ipm intro pure hpOk
        ipm intro hok_in
        ipm have h1 consuming [hok_k] by AtomSep.sepForall_elim _ (none : Option (List (List (BitVec 8)) × Option ProtoSessionData))
        ipm have h2 consuming [h1] by AtomSep.sepForall_elim _ (none : Option ProtoSessionData)
        ipm have h3 consuming [h2] by AtomSep.sepForall_elim _ peerOpt
        ipm have h4 consuming [h3] by AtomSep.sepForall_elim _ pa2
        ipm have h5 consuming [h4] by AtomSep.sepForall_elim _ sa2
        ipm have h6 consuming [h5] by AtomSep.sepForall_elim _ wB0
        ipm have h7 consuming [h6] by AtomSep.sepForall_elim _ wD0
        ipm goal apply hyp h7
        ipm goal split left []
        · ipm goal pure
          have hpa_m : mallocPhysCost 24 ≤ 132608 := by decide
          have hsa_m : mallocSlotsCost 24 ≤ 32 := by decide
          exact ⟨rfl, rfl, hpOk.1, hpOk.2.1, by omega, by omega⟩
        · ipm frame
    | some p =>
      rcases p with ⟨prevL, curr⟩
      have hprev_nil : prevL = [] := hload_prev_nil prevL curr hload
      subst hprev_nil
      dsimp only [LoadSessionPollResultOwn] at *
      have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
      have hfe0_368 : (a.futPtr + 0xe0#64).toNat + 368 ≤ 2 ^ 64 := by bv_omega
      ipm have hrec_rel consuming [hls_res] by
        relocHead_sessionRecordRawOwn m.Block [] curr (ab 0 + 0x3f0#64) (a.futPtr + 0xe0#64) hfe0_368
      ipm have ⟨pure wHead, pure bs360, pure hrec_p, hwHead, hbs360_pts, hrec_w⟩ from hyp hrec_rel
      rcases hrec_p with ⟨hwHead_cap, hbs360_len⟩
      let w1 := word64OfBytesLE bs360 0
      let t40 := (bs360.drop 8).take 40
      let t312 := bs360.drop 48
      have hl40 : t40.length = 40 := by simp [t40, hbs360_len]
      have hl312 : t312.length = 312 := by simp [t312, hbs360_len]
      have h360_eq :
          ptsTo ((ab 0 + 0x3f0#64) + 8#64) .full bs360 =
          (ptsToU64 (ab 0 + 0x3f8#64) .full w1 ∗
           ptsTo (ab 0 + 0x400#64) .full t40 ∗
           ptsTo (ab 0 + 0x428#64) .full t312) := by
        have h := split_360_8_40_312 (ab 0 + 0x3f8#64) hbs360_len
        rw [show (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64 by bv_omega]
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h
      ipm have [hw1, ht40_pts, ht312_pts] consuming [hbs360_pts] by Entails.of_eq h360_eq
      -- Step b15 -> b27 (drop loadSessionFut) -> b31 -> b69 -> b70 -> b82!
      v5_ipm_do prog_steps
      have hne3 : (!(wHead + 3#64 == 0#64)) = true := by
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
        intro h; apply hwHead_cap.2.2; bv_omega
      rw [hne3]; simp only [↓reduceIte]
      ipm have [hheld, hheld2] consuming [hheld] by
        (show HeldCtx ctx ⊢ HeldCtx ctx ∗ HeldCtx ctx from
          Entails.of_eq (AtomSep.pers_dup ctx))
      have hdrop27 := mdp_drop_load_sess_fut_b27 E hab retPost tailPost a
        (lsFut := lsFut) (wHead := wHead) (w1 := w1) (t40 := t40) (t312 := t312)
        (paL := paL) (saL := saL) hl40 hl312
      dsimp only [mdpWpBlock] at hdrop27
      ipm goal apply by hdrop27
      ipm goal split left [hheld2]; · ipm goal exact hheld2
      ipm goal split left [hw1]; · ipm goal exact hw1
      ipm goal split left [ht40_pts]; · ipm goal exact ht40_pts
      ipm goal split left [ht312_pts]; · ipm goal exact ht312_pts
      ipm goal split left [hue8_138]; · ipm goal exact hue8_138
      ipm goal split left [hu220_10]; · ipm goal exact hu220_10
      ipm goal split left [hu230_10]; · ipm goal exact hu230_10
      ipm goal split left [hu240_04]; · ipm goal exact hu240_04
      ipm goal split left [h2c8_ls]; · dsimp only [Val.encodeLE, Val.asInt, ptsToU64]; ipm goal exact h2c8_ls
      ipm goal split left [h2d0_ls]; · dsimp only [Val.encodeLE, Val.asInt, ptsToU64]; ipm goal exact h2d0_ls
      ipm goal split left [hls_fut1]; · ipm goal exact hls_fut1
      ipm goal split left [hheapL]; · ipm goal exact hheapL
      ipm intro h27_post
      ipm have [hw1, ht40_pts, h428_pts, he8_pts, h220_q, h230_q, h240_w, h2c8_ls, h2d0_ls, hheapL']
        from hyp h27_post
      v5_ipm_do prog_steps_block
      have hne2 : (!(wHead + 2#64 == 0#64)) = true := by
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
        intro h; apply hwHead_cap.2.1; dsimp only [resultOkNeg2Word]; bv_solve
      rw [hne2]; simp only [↓reduceIte]
      -- Now at b69 -> b70! Split futPtr + 0xe0 (0x170) for b70 stores + memcpy 312 B
      ipm have [he0_16, hf0_352_u] consuming [ue0_170] by u_split_ab a.futPtr 0xe0 16 352 0xf0
      ipm have [hf0_04, hf4_348] consuming [hf0_352_u] by u_split_ab a.futPtr 0xf0 4 348 0xf4
      ipm have [hf4_10, h104_332] consuming [hf4_348] by u_split_ab a.futPtr 0xf4 16 332 0x104
      ipm have [h104_10, h114_316] consuming [h104_332] by u_split_ab a.futPtr 0x104 16 316 0x114
      ipm have [h114_04, h118_312] consuming [h114_316] by u_split_ab a.futPtr 0x114 4 312 0x118
      v5_ipm_do prog_steps_block
      have hne1 : (wHead + 1#64 == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; apply hwHead_cap.1; dsimp only [vecNoneNicheWord]; bv_solve
      rw [hne1]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps)
      ipm have hf104_q consuming [H] by Entails.rfl
      ipm have hf114_w consuming [H1] by Entails.rfl
      ipm have hf0f4_q consuming [H11] by Entails.rfl
      ipm have hf0f0_w consuming [H111] by Entails.rfl
      have he8_312 : (ab 0 + 0xe8#64).toNat + 312 ≤ 2 ^ 64 := ab0_bound hab (off := 0xe8) (len := 312) (by omega)
      have hf118_312 : (a.futPtr + 0x118#64).toNat + 312 ≤ 2 ^ 64 := by bv_omega
      mdp_exec 0, 3, 3, 1, E.memcpyOk .full t312, memcpyUninitSpec, [h118_312, he8_pts] by
        ipm goal split left []; · ipm goal pure; exact ⟨hl312, hf118_312, he8_312⟩
        ipm frame
      ipm intro pure _r0; ipm intro hmc2_post
      ipm have [hf118_pts, he8_pts', _] from hyp hmc2_post
      v5_ipm_do (dsimp only [wpOps]; prog_term)
      -- Now at b82 (ElimBupd)! Pack futPtr + 0xf0 (t40 ++ t312) and reclaim!
      dsimp only [Val.encodeLE, Val.asInt, Val.as128] at *
      simp only [↓reduceDIte]
      have htl352_s : (t40 ++ t312).length = 352 := by simp [hl40, hl312]
      have hf0_352_eq :
          (ptsTo (a.futPtr + 0xf0#64) .full (leBytes32 (word32OfBytesLE t40 0)) ∗
           ptsTo (a.futPtr + 0xf4#64) .full (leBytes128 (word128OfBytesLE (t40.drop 4) 0)) ∗
           ptsTo (a.futPtr + 0x114#64) .full (leBytes32 (word32OfBytesLE (t40.drop 36) 0)) ∗
           ptsTo (a.futPtr + 0x104#64) .full (leBytes128 (word128OfBytesLE (t40.drop 20) 0)) ∗
           ptsTo (a.futPtr + 0x118#64) .full t312) =
          ptsTo (a.futPtr + 0xf0#64) .full (t40 ++ t312) := by
        have ht := (split_tail40_for_exit (a.futPtr + 0xf0#64) hl40).symm
        dsimp only [ptsToU32, ptsToU128] at ht
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht
        have hm := (ptsTo_append (addr := a.futPtr + 0xf0#64) (dq := .full)
          (bs1 := t40) (bs2 := t312) (by simp [hl40, hl312])).symm
        rw [hl40, show (a.futPtr + 0xf0#64) + 40#64 = a.futPtr + 0x118#64 by bv_omega] at hm
        rw [← hm, ← ht]
        sep_perm
      ipm have hf0_352 consuming [hf0f0_w, hf0f4_q, hf114_w, hf104_q, hf118_pts] by Entails.of_eq hf0_352_eq
      have hbs360_eq : leBytes64 w1 ++ (t40 ++ t312) = bs360 := by
        have h8 : leBytes64 w1 = bs360.take 8 := by
          dsimp only [w1]; rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
        have h40 : t40 ++ t312 = bs360.drop 8 := by
          dsimp only [t40, t312]; rw [show (48 : Nat) = 8 + 40 from rfl, ← List.drop_drop]
          exact List.take_append_drop 40 _
        rw [h8, h40, List.take_append_drop]
      have hrec_w_eq :
          ((ptsToU64 (a.futPtr + 0xe0#64) .full wHead ∗ ptsTo ((a.futPtr + 0xe0#64) + 8#64) .full bs360) -∗
            SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr) =
          ((ptsToU64 (a.futPtr + 0xe0#64) .full wHead ∗ ptsTo (a.futPtr + 0xe8#64) .full (leBytes64 w1 ++ (t40 ++ t312))) -∗
            SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr) := by
        rw [hbs360_eq, show (a.futPtr + 0xe0#64) + 8#64 = a.futPtr + 0xe8#64 by bv_omega]
      ipm have hrec_w' consuming [hrec_w] by Entails.of_eq hrec_w_eq
      have : ∀ args, AtomSep.IPM.ElimBupd
          (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
            { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
            { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 82 args) :=
        fun _ => mdp_wpBlock_elimBupd_of_pures_load
          [(.const .w64 112#64, []), (.bin .add .w64, [8, 0])] .w128 0 _ (by rfl) (by rfl)
      -- Reclaim futPtr 0..0x70, 0x2c0, 0x2c1..0x7d8, and ab 0 (3200 B)
      ipm update uf0' consuming [hf0'] by u_reclaim8 _ _
      ipm update uf1' consuming [hf1'] by u_reclaim8 _ _
      ipm update uf2' consuming [hf2'] by u_reclaim8 _ _
      ipm update uf3' consuming [hf3'] by u_reclaim8 _ _
      ipm update uq20 consuming [hq20] by u_reclaim16 _ _
      ipm update uq30 consuming [hq30] by u_reclaim16 _ _
      ipm update uq40 consuming [hq40] by u_reclaim16 _ _
      ipm update uq50 consuming [hq50] by u_reclaim16 _ _
      ipm update uq60 consuming [hq60] by u_reclaim16 _ _
      ipm have uf_10 consuming [uf0', uf1'] by Entails.of_eq (uninit_merge a.futPtr 8 8 16)
      ipm have uf_18 consuming [uf_10, uf2'] by Entails.of_eq (uninit_merge a.futPtr 16 8 24)
      ipm have uf_20 consuming [uf_18, uf3'] by Entails.of_eq (uninit_merge a.futPtr 24 8 32)
      ipm have uf_30 consuming [uf_20, uq20] by Entails.of_eq (uninit_merge a.futPtr 32 16 48)
      ipm have uf_40 consuming [uf_30, uq30] by Entails.of_eq (uninit_merge a.futPtr 48 16 64)
      ipm have uf_50 consuming [uf_40, uq40] by Entails.of_eq (uninit_merge a.futPtr 64 16 80)
      ipm have uf_60 consuming [uf_50, uq50] by Entails.of_eq (uninit_merge a.futPtr 80 16 96)
      ipm have uf_70 consuming [uf_60, uq60] by Entails.of_eq (uninit_merge a.futPtr 96 16 0x70)
      ipm update u2c0_1 consuming [hf2c0] by u_reclaim1 _ _
      ipm update u2c8' consuming [h2c8_ls] by u_reclaim8 _ _
      ipm update u2d0' consuming [h2d0_ls] by u_reclaim8 _ _
      ipm have uf_2d0 consuming [u2c1_7, u2c8'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 7 8 0x2c8 15)
      ipm have uf_2d8 consuming [uf_2d0, u2d0'] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 15 8 0x2d0 23)
      ipm have uf_517 consuming [uf_2d8, u2d8_500] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c1 23 0x500 0x2d8 0x517)
      ipm update us0_8 consuming [hs0_zero] by u_reclaim8 _ _
      ipm update use8 consuming [he8_pts'] by forget_ptsTo_len (ab 0 + 0xe8#64) t312 312 hl312
      ipm update us220 consuming [h220_q] by u_reclaim16 _ _
      ipm update us230 consuming [h230_q] by u_reclaim16 _ _
      ipm update us240 consuming [h240_w] by u_reclaim4 _ _
      ipm update us3f0 consuming [hwHead] by u_reclaim8 _ _
      ipm update us3f8 consuming [hw1] by u_reclaim8 _ _
      ipm update us400 consuming [ht40_pts] by forget_ptsTo_len (ab 0 + 0x400#64) t40 40 hl40
      ipm update us428 consuming [h428_pts] by forget_ptsTo_len (ab 0 + 0x428#64) t312 312 hl312
      ipm have um1 consuming [us0_8, hu08_e0] by Entails.of_eq (uninit_merge (ab 0) 8 0xe0 0xe8)
      ipm have um2 consuming [um1, use8] by Entails.of_eq (uninit_merge (ab 0) 0xe8 0x138 0x220)
      ipm have um3 consuming [um2, us220] by Entails.of_eq (uninit_merge (ab 0) 0x220 16 0x230)
      ipm have um4 consuming [um3, us230] by Entails.of_eq (uninit_merge (ab 0) 0x230 16 0x240)
      ipm have um5 consuming [um4, us240] by Entails.of_eq (uninit_merge (ab 0) 0x240 4 0x244)
      ipm have um6 consuming [um5, hu244_1ac] by Entails.of_eq (uninit_merge (ab 0) 0x244 0x1ac 0x3f0)
      ipm have um7 consuming [um6, us3f0] by Entails.of_eq (uninit_merge (ab 0) 0x3f0 8 0x3f8)
      ipm have um8 consuming [um7, us3f8] by Entails.of_eq (uninit_merge (ab 0) 0x3f8 8 0x400)
      ipm have um9 consuming [um8, us400] by Entails.of_eq (uninit_merge (ab 0) 0x400 40 0x428)
      ipm have um10 consuming [um9, us428] by Entails.of_eq (uninit_merge (ab 0) 0x428 312 0x560)
      ipm have um11 consuming [um10, hu560_720] by Entails.of_eq (uninit_merge (ab 0) 0x560 0x720 3200)
      ipm have hctx consuming [hheld] by (Entails.rfl : HeldCtx ctx ⊢ ctx)
      have htr82 := mdp_trust_from_b82 E hab retPost tailPost a (pa1 := paL) (sa1 := saL)
        (w23 := w1) (w25 := wHead) (tail352 := t40 ++ t312) (prev := []) (curr := curr)
        (dqCt := dqCt) (dqR := dqR) (dqIdPeers := dqIdPeers) (dqFs := dqFs) (tree := tree)
        (ik := ik) (rName := rName) (rDev := rDev) (chIdPeers := chIdPeers)
        (Frame := DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 dqSess chSess ∗ Frame)
        ha hid_80 hrn_len hv_peers hpaL_tr hsaL_tr htl352_s
      dsimp only [mdpWpBlock] at htr82
      ipm goal apply by htr82
      ipm goal split left [hctx]; · ipm goal exact hctx
      ipm goal split left [hsret]; · ipm goal exact hsret
      ipm goal split left [uf_70]; · ipm goal exact uf_70
      ipm goal split left [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13]
      · dsimp only [MdpArgsBlock]; ipm frame
      ipm goal split left [he0_16]; · ipm goal exact he0_16
      ipm goal split left [hf0_352]; · ipm goal exact hf0_352
      ipm goal split left [hrec_w']; · ipm goal exact hrec_w'
      ipm goal split left [u250_70]; · ipm goal exact u250_70
      ipm goal split left [u2c0_1]; · ipm goal exact u2c0_1
      ipm goal split left [uf_517]; · ipm goal exact uf_517
      ipm goal split left [um11]; · ipm goal exact um11
      ipm goal split left [haddr]; · ipm goal exact haddr
      ipm goal split left [hik]; · ipm goal exact hik
      ipm goal split left [hdirP]; · ipm goal exact hdirP
      ipm goal split left [hocap]; · ipm goal exact hocap
      ipm goal split left [htree]; · ipm goal exact htree
      ipm goal split left [hheapL']; · ipm goal exact hheapL'
      ipm goal split left [hdirS, hframe]; · ipm frame
      ipm goal split left [herr_k]
      · ipm intro pure paE; ipm intro pure saE; ipm intro pure hpE
        ipm intro hex
        ipm have herr1 consuming [herr_k] by AtomSep.sepForall_elim _ paE
        ipm have herr2 consuming [herr1] by AtomSep.sepForall_elim _ saE
        ipm goal apply hyp herr2
        ipm goal split left []
        · ipm goal pure
          have hpa_m : mallocPhysCost 24 ≤ 132608 := by decide
          have hsa_m : mallocSlotsCost 24 ≤ 32 := by decide
          exact ⟨Or.inr ⟨some ([], curr), rfl, hpE.1⟩, by omega, by omega⟩
        · ipm frame
      · ipm intro pure peerOpt; ipm intro pure pa2; ipm intro pure sa2
        ipm intro pure wB0; ipm intro pure wD0; ipm intro pure hpOk
        ipm intro hok_in
        ipm have h1 consuming [hok_k] by AtomSep.sepForall_elim _ (some ([], curr))
        ipm have h2 consuming [h1] by AtomSep.sepForall_elim _ curr
        ipm have h3 consuming [h2] by AtomSep.sepForall_elim _ peerOpt
        ipm have h4 consuming [h3] by AtomSep.sepForall_elim _ pa2
        ipm have h5 consuming [h4] by AtomSep.sepForall_elim _ sa2
        ipm have h6 consuming [h5] by AtomSep.sepForall_elim _ wB0
        ipm have h7 consuming [h6] by AtomSep.sepForall_elim _ wD0
        ipm goal apply hyp h7
        ipm goal split left []
        · ipm goal pure
          have hpa_m : mallocPhysCost 24 ≤ 132608 := by decide
          have hsa_m : mallocSlotsCost 24 ≤ 32 := by decide
          exact ⟨rfl, rfl, hpOk.1, hpOk.2.1, by omega, by omega⟩
        · ipm frame

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
