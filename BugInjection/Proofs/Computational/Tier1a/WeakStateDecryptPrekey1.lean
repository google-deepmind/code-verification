/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a
public import LibsignalBinary.Proofs.Cli.RatchetClone0
public import LibsignalBinary.Proofs.Cli.RatchetDrop1
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
public import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyBase
public import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey1
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase

/-!
# `Historical/WeakState` `message_decrypt_prekey` Stage A Part 1 (`WeakStateDecryptPrekey1`)

Verifies `WeakState`'s `message_decrypt_prekey<Coins>` closure from entry `+0x0000`
through `load_session = Ok(Some([], curr))`, `is_trusted_identity = Ok(true)`, and
`promote_matching_session = Ok(false)` (`pm.messageVersion ≠ 3#8`) to `+0x0ea8`
(`get_signed_pre_key`).
-/

@[expose] public section

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

namespace BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec CalleeSavedPreserved CodeAtomLoaded Dfrac Entails MachineRegs
  Reaches SepPersistent SepProp StackBelow emp fdCredit fsEntries ptsTo ptsToU8
  ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append
  pure_sepConj_elim_left regsOwn sepConj_assoc sepConj_comm sepConj_elim_left
  sepConj_elim_right sepConj_emp sepConj_mono sepConj_mono_left
  sepConj_mono_right sepExists_elim sepExists_intro sepExists_mono
  sepImp_intro sepImp_mp emp_sepConj
)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open CryptoGames.LibsignalSession (IdentityKey ShaCompress)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimePlacement)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  IdentityKeyAt OptSessionStructureOwn ProtoSessionData PublicKeyAt
  RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own SessionRecordRawOwn
  resultOkNeg2Word vecNoneNicheWord
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliAddressOwn CliAddressRef DirOwn PreKeySignalMessageOwn addressTextBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  BoxedFuture24AddrOwn BoxedFuture32TrustOwn DirValidRead
  LoadSessionPollResultOwn PollReadyBoolResultOwn StoresTraitVtablesLoaded
  cliDropGlueGetIdentityClosureAtom dirGetOpt evalLoadSession evalPeerIdentity
  identitiesDirBytes identityStoreVtAtom isTrustedIdentityFutVtAtom
  kyberPreKeyStoreVtAtom loadSessionFutVtAtom noopRetSpec noopRetSpec_frameX16
  noopRetSpec_frameX30 preKeyStoreVtAtom sessionStoreVtAtom sessionsDirBytes
  signedPreKeyStoreVtAtom
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed24AddrTraitSpec boxed24AddrTraitSpec_frameX16
  boxed24AddrTraitSpec_frameX30 isTrustedIdentityPollSpec
  isTrustedIdentityPollSpec_frameX16 isTrustedIdentityPollSpec_frameX30
  isTrustedIdentitySpec isTrustedIdentitySpec_frameX16
  isTrustedIdentitySpec_frameX30 loadSessionPollSpec
  loadSessionPollSpec_frameX16 loadSessionPollSpec_frameX30 loadSessionSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  BoxSliceRegsOwn PromoteMatchingResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (
  CliExtProtocol CliProtocolModelOps
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionRecordPromoteMatchingSpec_frameX16
  sessionRecordPromoteMatchingSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (
  CliExtStoresSpqr CliStoresSpqrOps
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  messageDecryptPrekeyClosureAtom
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  BoxedFutRawOwn MdpSavedRegs SimdV10To15Eq boxedFut24Addr_to_raw
  boxedFut32Trust_to_raw simdV10To15Eq_refl simdV10To15Eq_step
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpArgsBlock MdpFrontArgs MdpFrontArgsValid MdpPpiEnv cs_of_fields
  neg1_add1_ne_zero neg2_add2_ne_zero neg3_add3_ne_zero peerTrustedBool
  reaches_bupd_sub reaches_forget_argsBlock reaches_forget_u64s_4
  reaches_pers_extract reaches_with_fut_vt regs_eq_of_fields
  simdV10To15Eq_upd split_tail40_for_exit split_uninit split_ptsTo_word32
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (
  reaches_forget_u16 reaches_forget_u32 split_ptsTo_word16
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  RelocAt ptsToU64_pair_eq pure_eq_emp reloc_pair
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  IsVecCapWord RelocHead reaches_blr_call reaches_ptsTo_lt_pow64
  relocAt_of_relocHead relocHead_exists relocHead_frame_r
  relocHead_of_word_tail relocHead_pair relocHead_sessionStructure
  reloc_ptsTo_len reloc_u64 split_ptsTo_word64
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  ptsToU128_pair_eq reaches_apply_sub readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_ne
)
open BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer (
  liftSubAtomOk liftSubSymOk
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyBase (
  bug33_memcpy_uninit_ok vt_slot_is_trusted_id_of_vt vt_slot_load_session_of_vt
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey1 (
  ptsTo_drop_future_dealloc ptsTo_pair64_split ptsTo_quad64_split
  reaches_forget_u128
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms (
  WeakStateDecryptPrekeyCtx wsMdpWin_0000 wsMdpWin_0090 wsMdpWin_00ec
  wsMdpWin_01ec wsMdpWin_04bc wsMdpWin_0588 wsMdpWin_0638 wsMdpWin_0818
  wsMdpWin_08c4 wsMdpWin_09b8
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase (
  reaches_with_wsMdp
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  isTrustedIdentitySpec_frameX16 isTrustedIdentitySpec_frameX30
  boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  loadSessionPollSpec_frameX16 loadSessionPollSpec_frameX30
  isTrustedIdentityPollSpec_frameX16 isTrustedIdentityPollSpec_frameX30
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  sessionRecordPromoteMatchingSpec_frameX16
  sessionRecordPromoteMatchingSpec_frameX30
  readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

/-! ## 1. Shared Combinators & `SessionRecordRawOwn` Relocation -/

@[local simp] private theorem leBytes128_word128_pair64 (x y : BitVec 64) :
    leBytes128 (word128OfBytesLE (leBytes64 x ++ leBytes64 y) 0) =
      leBytes64 x ++ leBytes64 y := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
    List.take_of_length_le (by simp)]

@[local simp] private theorem readSlice32_leBytes64_quad (a b c d : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 0 32 =
      leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d) := by
  unfold AtomSep.Pure.readSlice leBytes64; rfl

@[local simp] private theorem word128_quad64_0 (a b c d : BitVec 64) :
    word128OfBytesLE (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 0 =
      word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 := by
  have h : leBytes128 (word128OfBytesLE
      (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 0) =
      leBytes64 a ++ leBytes64 b := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128, leBytes128_word128_pair64] using
    congrArg (fun bs => word128OfBytesLE bs 0) h

@[local simp] private theorem word128_quad64_16 (a b c d : BitVec 64) :
    word128OfBytesLE (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 16 =
      word128OfBytesLE (leBytes64 c ++ leBytes64 d) 0 := by
  have h : leBytes128 (word128OfBytesLE
      (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 16) =
      leBytes64 c ++ leBytes64 d := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp),
      List.drop_append_of_le_length (by simp)]
    change (List.drop 0 (leBytes64 c ++ leBytes64 d)).take 16 = leBytes64 c ++ leBytes64 d
    rw [List.drop_zero, List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128, leBytes128_word128_pair64] using
    congrArg (fun bs => word128OfBytesLE bs 0) h

@[local simp] private theorem word128_quad64_0_r (a b c d : BitVec 64) :
    word128OfBytesLE (leBytes64 a ++ (leBytes64 b ++ (leBytes64 c ++ leBytes64 d))) 0 =
      word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 := by
  simpa only [List.append_assoc] using word128_quad64_0 a b c d

@[local simp] private theorem word128_quad64_16_r (a b c d : BitVec 64) :
    word128OfBytesLE (leBytes64 a ++ (leBytes64 b ++ (leBytes64 c ++ leBytes64 d))) 16 =
      word128OfBytesLE (leBytes64 c ++ leBytes64 d) 0 := by
  simpa only [List.append_assoc] using word128_quad64_16 a b c d

@[local simp] private theorem truncate64_append64 (b a : BitVec 64) :
    (b ++ a).truncate 64 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]; simp [hi]

@[local simp] private theorem leBytes128_append64 (b a : BitVec 64) :
    leBytes128 (b ++ a) = leBytes64 a ++ leBytes64 b := by
  have h : word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = b ++ a := by simp
  rw [← h, leBytes128_word128_pair64]

@[local simp] private theorem word128_pair64_trunc64 (a b : BitVec 64) :
    (word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0).truncate 64 = a := by simp

theorem liftWsMdpSymOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {sym : String} {spec : AbiSpec}
    (subAtom : CodeAtom) (startOff : Nat)
    (hok : AbiCallOk onExit (pl.symAddr sym) ctx spec) :
    AbiCallOk onExit
      ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff).symAddr sym)
      (CodeAtomLoaded subAtom
        (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff) ∗ ctx) spec :=
  liftSubSymOk (parentId := messageDecryptPrekeyClosureAtom.id) subAtom startOff hok

theorem liftWsMdpAtomOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {tgtId : AtomId} {spec : AbiSpec}
    (subAtom : CodeAtom) (startOff : Nat)
    (hne : tgtId ≠ subAtom.id := by decide)
    (hok : AbiCallOk onExit (pl.atomAddr tgtId) ctx spec) :
    AbiCallOk onExit
      ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff).atomAddr tgtId)
      (CodeAtomLoaded subAtom
        (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff) ∗ ctx) spec :=
  liftSubAtomOk (parentId := messageDecryptPrekeyClosureAtom.id) subAtom startOff hok hne

private theorem split_360_8_40_312 (p : BitVec 64) {bs : List (BitVec 8)}
    (h : bs.length = 360) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
       ptsTo (p + 8#64) .full ((bs.drop 8).take 40) ∗
       ptsTo (p + 48#64) .full (bs.drop 48)) := by
  rw [split_ptsTo_word64 p (n := 352) (by omega)]
  have ht : bs.drop 8 = (bs.drop 8).take 40 ++ (bs.drop 8).drop 40 :=
    (List.take_append_drop 40 _).symm
  have hl1 : ((bs.drop 8).take 40).length = 40 := by simp [h]
  have hl2 : ((bs.drop 8).drop 40).length = 312 := by simp [h]
  conv_lhs => rhs; rw [ht]
  rw [ptsTo_append (addr := p + 8#64) (by rw [hl1, hl2]; decide), hl1,
    show (p + 8#64) + BitVec.ofNat 64 40 = p + 48#64 by bv_omega,
    List.drop_drop]

private theorem split_ptsTo_word8 (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = 1 + n) (hbnd : 1 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p .full bs =
      (ptsToU8 p .full (bs.head (by intro h; simp [h] at hlen; omega)) ∗
       ptsTo (p + 1#64) .full (bs.drop 1)) := by
  cases bs with
  | nil => simp at hlen; omega
  | cons b tl =>
    have h := ptsTo_append (addr := p) (dq := .full) (bs1 := [b]) (bs2 := tl)
      (by simp at hlen ⊢; omega)
    rw [List.singleton_append,
      show BitVec.ofNat 64 ([b] : List (BitVec 8)).length = 1#64 from rfl] at h
    simpa [ptsToU8] using h

private theorem split_tail39_trust (p : BitVec 64) {bs : List (BitVec 8)}
    (hlen : bs.length = 39) :
    ptsTo p .full bs =
      (ptsToU32 p .full (word32OfBytesLE bs 0) ∗
       ptsToU16 (p + 4#64) .full (word16OfBytesLE (bs.drop 4) 0) ∗
       ptsToU8 (p + 6#64) .full
         ((bs.drop 6).head (by intro h; have := congrArg List.length h; simp [hlen] at this)) ∗
       ptsToU64 (p + 7#64) .full (word64OfBytesLE (bs.drop 7) 0) ∗
       ptsToU32 (p + 15#64) .full (word32OfBytesLE (bs.drop 15) 0) ∗
       ptsToU32 (p + 19#64) .full (word32OfBytesLE (bs.drop 19) 0) ∗
       ptsToU64 (p + 23#64) .full (word64OfBytesLE (bs.drop 23) 0) ∗
       ptsToU64 (p + 31#64) .full (word64OfBytesLE (bs.drop 31) 0)) := by
  rw [split_ptsTo_word32 p (n := 35) (by omega),
    split_ptsTo_word16 (p + 4#64) (n := 33) (by simp [hlen]),
    split_ptsTo_word8 ((p + 4#64) + 2#64) (n := 32) (by simp [hlen]),
    split_ptsTo_word64 (((p + 4#64) + 2#64) + 1#64) (n := 24) (by simp [hlen]),
    split_ptsTo_word32 ((((p + 4#64) + 2#64) + 1#64) + 8#64) (n := 20) (by simp [hlen]),
    split_ptsTo_word32 (((((p + 4#64) + 2#64) + 1#64) + 8#64) + 4#64) (n := 16) (by simp [hlen]),
    split_ptsTo_word64 ((((((p + 4#64) + 2#64) + 1#64) + 8#64) + 4#64) + 4#64) (n := 8) (by simp [hlen]),
    split_ptsTo_word64 (((((((p + 4#64) + 2#64) + 1#64) + 8#64) + 4#64) + 4#64) + 8#64) (n := 0) (by simp [hlen])]
  have hnil : List.drop 8 (List.drop 8 (List.drop 4 (List.drop 4 (List.drop 8 (List.drop 1 (List.drop 2 (List.drop 4 bs))))))) = [] := by
    simp [hlen]
  rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem relocHead_sessionRecordRawOwn (block : BitVec 64 → Nat → SepProp)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) :
    RelocHead (fun p => SessionRecordRawOwn block p .full prev curr) 360 IsVecCapWord := by
  have hvec : RelocHead (fun p => RustVecVecU8Own block p .full prev) 16 IsVecCapWord := by
    unfold RustVecVecU8Own
    refine relocHead_exists fun cap => relocHead_exists fun bufPtr => ?_
    intro src dst hdst; simp only [↓reduceIte]
    refine pure_sepConj_elim_left fun ⟨_, hle, hc63, hc24, hne, hal, hbnd⟩ => ?_
    have hw0 : IsVecCapWord (BitVec.ofNat 64 cap) := by
      unfold IsVecCapWord vecNoneNicheWord resultOkNeg2Word
      refine ⟨?_, ?_, ?_⟩ <;> bv_omega
    let HeapRest :=
      if cap = 0 then emp
      else RustVecU8SliceOwn block bufPtr .full prev ∗
        (ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * prev.length)) (24 * (cap - prev.length)) ∗
         block bufPtr (24 * cap))
    have hp := relocHead_frame_r HeapRest
      (relocHead_of_word_tail hw0
        (reloc_pair (reloc_u64 .full bufPtr) (reloc_u64 .full (BitVec.ofNat 64 prev.length))))
      src dst hdst
    dsimp only [HeapRest] at hp
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp
    refine Entails.trans (by sep_perm) (Entails.trans hp
      (sepExists_mono fun w0 => sepExists_mono fun bs16 => ?_))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    rw [pure_eq_emp ⟨hdst, hle, hc63, hc24, hne, hal, hbnd⟩, emp_sepConj]
    exact Entails.trans (sepImp_mp _ _) (by sep_perm)
  have hopt : RelocAt (fun q => OptSessionStructureOwn block q .full curr) .full 344 := by
    cases curr with
    | none =>
      intro src dst hdst; dsimp only [OptSessionStructureOwn]
      refine sepExists_elim fun t336 => pure_sepConj_elim_left fun ⟨_, hl⟩ => ?_
      have hp := reloc_pair (reloc_u64 .full vecNoneNicheWord)
        (reloc_ptsTo_len .full t336 336 hl) src dst hdst
      dsimp only at hp
      refine Entails.trans hp (sepExists_mono fun bs =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
      refine Entails.trans (sepImp_mp _ _) (Entails.trans ?_ (sepExists_intro _ t336))
      rw [pure_eq_emp ⟨hdst, hl⟩, emp_sepConj]; exact Entails.rfl
    | some sd => exact relocAt_of_relocHead (relocHead_sessionStructure block sd)
  intro src dst hdst; dsimp only [SessionRecordRawOwn]
  refine pure_sepConj_elim_left fun _ => ?_
  have hp := relocHead_pair hvec hopt (by decide) src dst hdst
  dsimp only at hp
  simp only [show BitVec.ofNat 64 (8 + 16) = 0x18#64 from rfl] at hp
  refine Entails.trans hp (sepExists_mono fun w0 => sepExists_mono fun bs360 => ?_)
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  rw [pure_eq_emp hdst, emp_sepConj]; exact sepImp_mp _ _

/-! ## 2. Step 1: Entry `+0x0000` through `load_session = Ok(Some([], curr))` to `+0x0588` -/

set_option maxHeartbeats 600000 in
theorem ws_step1_load_some {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 : MachineRegs} {rem pa0 sa0 : Nat}
    {dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chSess : DirChanges}
    {curr : Option ProtoSessionData}
    {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hx0 : rb0.x0 = a.pollSretPtr) (hx1 : rb0.x1 = a.futPtr)
    (hx2 : rb0.x2 = a.cxPtr)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hrn_len : rName.length ≤ 8180)
    (hv_sess : DirValidRead entries sessionsDirBytes chSess
      (addressTextBytes rName rDev))
    (hbs_deser : ∀ bs, dirGetOpt entries sessionsDirBytes chSess
      (addressTextBytes rName rDev) = some bs → bs ≠ [] →
      sops.sessDeserBounded bs)
    (hload_some : evalLoadSession sops.sessDec entries chSess rName rDev =
      some (some ([], curr)))
    (hpa0 : 200000 + sops.sessPollPhys ≤ pa0)
    (hsa0 : 64 + sops.sessPollSlots ≤ sa0)
    (hk : 3296 ≤ rb0.sp.toNat →
      ∀ paL saL (wHead w1 : BitVec 64) (tail352 : List (BitVec 8)) (r1 : MachineRegs),
      pa0 - (200000 + sops.sessPollPhys) ≤ paL →
      sa0 - (64 + sops.sessPollSlots) ≤ saL →
      tail352.length = 352 →
      r1.sp = rb0.sp - 0xce0#64 →
      r1.x19 = a.futPtr → r1.x21 = a.futPtr + 0xe0#64 →
      r1.x23 = w1 → r1.x25 = wHead →
      r1.x26 = (rb0.sp - 0xce0#64) + 0x370#64 →
      r1.x27 = (rb0.sp - 0xce0#64) + 0x210#64 →
      r1.x28 = a.cxPtr → r1.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 r1 →
      let spF := rb0.sp - 0xce0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0588#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         ptsToUninit (a.futPtr + 0xe0#64) 16 ∗
         ptsTo (a.futPtr + 0xf0#64) .full tail352 ∗
         ((ptsToU64 (a.futPtr + 0xe0#64) .full wHead ∗
           ptsTo (a.futPtr + 0xe8#64) .full (leBytes64 w1 ++ tail352)) -∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr) ∗
         ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
         ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
         ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
         ptsToUninit spF 0xd0 ∗
         ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
         ptsToUninit (spF + 0xd8#64) 0xb98 ∗
         MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
         CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
         DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8
           .full chSess ∗
         fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap paL saL ∗ Keep) post) :
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (rem + 3296) ∗
       ptsToUninit a.pollSretPtr 48 ∗ MdpArgsBlock pl a.futPtr a ∗
       ptsToUninit (a.futPtr + 0x70#64) 0x250 ∗
       ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗
       ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
       DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8
         .full chSess ∗
       fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa0 sa0 ∗ Keep) post := by
  apply Reaches.assert_pure (φ := 3296 ≤ rb0.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame)
  intro hf_le
  let spF := rb0.sp - 0xce0#64
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc70 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3e0_al : (spF + 0x3e0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3e0_368 : (spF + 0x3e0#64).toNat + 368 ≤ 2 ^ 64 := by
    dsimp only [spF]; bv_omega
  have he0_368 : (a.futPtr + 0xe0#64).toNat + 368 ≤ 2 ^ 64 := by bv_omega
  have hpa24 : mallocPhysCost 24 ≤ pa0 :=
    Nat.le_trans (by decide : mallocPhysCost 24 ≤ 132608) (by omega)
  have hsa24 : mallocSlotsCost 24 ≤ sa0 :=
    Nat.le_trans (by decide : mallocSlotsCost 24 ≤ 32) (by omega)
  have h70_sp : ptsToUninit (a.futPtr + 0x70#64) 0x250 =
      (ptsToUninit (a.futPtr + 0x70#64) 32 ∗
       ptsToUninit (a.futPtr + 0x90#64) 32 ∗
       ptsToUninit (a.futPtr + 0xb0#64) 32 ∗
       ptsToUninit (a.futPtr + 0xd0#64) 16 ∗
       ptsToUninit (a.futPtr + 0xe0#64) 0x170 ∗
       ptsToUninit (a.futPtr + 0x250#64) 0x70) := by
    rw [split_uninit (a.futPtr + 0x70#64) 32 0x230 0x250,
      show (a.futPtr + 0x70#64) + 32#64 = a.futPtr + 0x90#64 by bv_omega,
      split_uninit (a.futPtr + 0x90#64) 32 0x210 0x230,
      show (a.futPtr + 0x90#64) + 32#64 = a.futPtr + 0xb0#64 by bv_omega,
      split_uninit (a.futPtr + 0xb0#64) 32 0x1f0 0x210,
      show (a.futPtr + 0xb0#64) + 32#64 = a.futPtr + 0xd0#64 by bv_omega,
      split_uninit (a.futPtr + 0xd0#64) 16 0x1e0 0x1f0,
      show (a.futPtr + 0xd0#64) + 16#64 = a.futPtr + 0xe0#64 by bv_omega,
      split_uninit (a.futPtr + 0xe0#64) 0x170 0x70 0x1e0,
      show (a.futPtr + 0xe0#64) + 0x170#64 = a.futPtr + 0x250#64 by bv_omega]
  have h2c1_sp : ptsToUninit (a.futPtr + 0x2c1#64) 0x517 =
      (ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
       ptsToUninit (a.futPtr + 0x2c8#64) 8 ∗
       ptsToUninit (a.futPtr + 0x2d0#64) 8 ∗
       ptsToUninit (a.futPtr + 0x2d8#64) 0x500) := by
    rw [split_uninit (a.futPtr + 0x2c1#64) 7 0x510 0x517,
      show (a.futPtr + 0x2c1#64) + 7#64 = a.futPtr + 0x2c8#64 by bv_omega,
      split_uninit (a.futPtr + 0x2c8#64) 8 0x508 0x510,
      show (a.futPtr + 0x2c8#64) + 8#64 = a.futPtr + 0x2d0#64 by bv_omega,
      split_uninit (a.futPtr + 0x2d0#64) 8 0x500 0x508,
      show (a.futPtr + 0x2d0#64) + 8#64 = a.futPtr + 0x2d8#64 by bv_omega]
  sep_rw [Entails.of_eq h70_sp]
  sep_rw [Entails.of_eq h2c1_sp]
  dsimp only [MdpArgsBlock, CliAddressOwn]
  sym_open_inv as ⟨pad7R, hrem32, hl7R⟩
  have hrepack_addr :
      (RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
       ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev ∗
       ptsTo (a.remoteAddrPtr + 25#64) dqR pad7R) ⊢
      CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev := by
    unfold CliAddressOwn
    refine Entails.trans ?_ (sepExists_intro _ pad7R)
    rw [pure_eq_emp ⟨hrem32, hl7R⟩, emp_sepConj]
    exact Entails.rfl
  rw [← BitVec.add_zero (pl.atomAddr messageDecryptPrekeyClosureAtom.id)]
  refine reaches_with_wsMdp wsMdpWin_0000 0 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields rb0
    { rb0 with x0 := a.pollSretPtr, x1 := a.futPtr, x2 := a.cxPtr }
    (h0 := hx0) (h1 := hx1) (h2 := hx2)]
  (conv => arg 3; simp only [show rem + 3296 = 3296 + rem by omega])
  sym_stack_alloc 3296
  sym_steps to 0x28
  rw [show (rb0.sp - 112#64) - 3184#64 = spF by dsimp only [spF]; bv_omega]
  refine reaches_forget_u64 spF 0#64
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 8 3176 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  have hfold_saved :
      (ptsTo (rb0.sp - 112#64) .full
        (leBytes64 (rb0.simd.v9.truncate 64) ++ leBytes64 (rb0.simd.v8.truncate 64)) ∗
       ptsTo ((rb0.sp - 112#64) + 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       ptsTo ((rb0.sp - 112#64) + 32#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
       ptsTo ((rb0.sp - 112#64) + 48#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
       ptsTo ((rb0.sp - 112#64) + 64#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
       ptsTo ((rb0.sp - 112#64) + 80#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
       ptsTo ((rb0.sp - 112#64) + 96#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
      MdpSavedRegs (rb0.sp - 0x70#64) rb0 := by
    rw [show rb0.sp - 112#64 = rb0.sp - 0x70#64 from rfl]
    dsimp only [MdpSavedRegs]; sep_perm
  refine reaches_apply_sub hfold_saved (by sep_frame; exact Entails.rfl) ?_
  have hsp_ls : ptsToUninit spF 0xc70 =
      (ptsToUninit spF 0xd0 ∗ ptsToUninit (spF + 0xd0#64) 8 ∗
       ptsToUninit (spF + 0xd8#64) 0x138 ∗ ptsToUninit (spF + 0x210#64) 32 ∗
       ptsToUninit (spF + 0x230#64) 4 ∗ ptsToUninit (spF + 0x234#64) 0x1ac ∗
       ptsToUninit (spF + 0x3e0#64) 368 ∗ ptsToUninit (spF + 0x550#64) 0x720) := by
    rw [split_uninit spF 0xd0 0xba0 0xc70,
      split_uninit (spF + 0xd0#64) 8 0xb98 0xba0,
      show (spF + 0xd0#64) + 8#64 = spF + 0xd8#64 by bv_omega,
      split_uninit (spF + 0xd8#64) 0x138 0xa60 0xb98,
      show (spF + 0xd8#64) + 0x138#64 = spF + 0x210#64 by bv_omega,
      split_uninit (spF + 0x210#64) 32 0xa40 0xa60,
      show (spF + 0x210#64) + 32#64 = spF + 0x230#64 by bv_omega,
      split_uninit (spF + 0x230#64) 4 0xa3c 0xa40,
      show (spF + 0x230#64) + 4#64 = spF + 0x234#64 by bv_omega,
      split_uninit (spF + 0x234#64) 0x1ac 0x890 0xa3c,
      show (spF + 0x234#64) + 0x1ac#64 = spF + 0x3e0#64 by bv_omega,
      split_uninit (spF + 0x3e0#64) 368 0x720 0x890,
      show (spF + 0x3e0#64) + 0x170#64 = spF + 0x550#64 by bv_omega]
  sep_rw [Entails.of_eq hsp_ls]
  sym_steps; sym_bind_regs r90
  have hsimd90 : SimdV10To15Eq rb0 r90 := simdV10To15Eq_upd (simdV10To15Eq_refl rb0)
  exit_mdp_to ctx 0x0090#64
  refine reaches_with_wsMdp wsMdpWin_0090 0x90 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode90 _ => ?_
  have _ := hcode90
  sym_steps; sym_bind_regs rEc
  have hsimdEc : SimdV10To15Eq rb0 rEc := simdV10To15Eq_upd hsimd90
  exit_mdp_to ctx 0x00ec#64
  refine reaches_pers_extract (vt_slot_load_session_of_vt hvt) (hk := ?_)
  refine reaches_with_fut_vt hs.vt_load_session (hk := ?_)
  dsimp only
  refine reaches_with_wsMdp wsMdpWin_00ec 0xec 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode1 _ => ?_
  have _ := hcode1
  have hq00 := (ptsTo_quad64_split a.futPtr a.ctPtr a.remoteAddrPtr
    a.localAddrPtr a.sessionStorePtr).symm
  have hp60 := (ptsTo_pair64_split (a.futPtr + 0x60#64)
    (pl.atomAddr kyberPreKeyStoreVtAtom.id) a.csprngPtr).symm
  have hq20 := (ptsTo_quad64_split (a.futPtr + 0x20#64)
    (pl.atomAddr sessionStoreVtAtom.id) a.identityStorePtr
    (pl.atomAddr identityStoreVtAtom.id) a.preKeyStorePtr).symm
  have hq40 := (ptsTo_quad64_split (a.futPtr + 0x40#64)
    (pl.atomAddr preKeyStoreVtAtom.id) a.signedPreKeyStorePtr
    (pl.atomAddr signedPreKeyStoreVtAtom.id) a.kyberPreKeyStorePtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq00 hp60 hq20 hq40
  sep_rw [Entails.of_eq hq00]; sep_rw [Entails.of_eq hp60]
  sym_steps to 0x1c
  sep_rw [Entails.of_eq hq00.symm]
  sep_rw [Entails.of_eq hq20]; sep_rw [Entails.of_eq hq40]
  sym_steps to 0x30
  simp only [truncate64_append64]
  sym_steps to 0x34; sym_step; sym_bind_regs rCallL
  sep_rw [Entails.of_eq hq20.symm]; sep_rw [Entails.of_eq hq40.symm]
  sep_rw [Entails.of_eq hp60.symm]
  have hsimdCL : SimdV10To15Eq rb0 rCallL := simdV10To15Eq_upd hsimdEc
  simp only [leBytes128_append64, word128_quad64_16_r, leBytes128_word128_pair64]
  have hfold_args70 :
      (ptsTo (a.futPtr + 0x70#64) .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr ++
          (leBytes64 a.localAddrPtr ++ leBytes64 a.sessionStorePtr)) ∗
       ptsTo (a.futPtr + 0x90#64) .full (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++
          leBytes64 a.identityStorePtr ++
          (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr)) ∗
       ptsTo (a.futPtr + 0xb0#64) .full (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++
          leBytes64 a.signedPreKeyStorePtr ++
          (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 a.kyberPreKeyStorePtr)) ∗
       ptsTo (a.futPtr + 0xd0#64) .full
          (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++ leBytes64 a.csprngPtr)) ⊢
      MdpArgsBlock pl (a.futPtr + 0x70#64) a := by
    rw [ptsTo_quad64_split (a.futPtr + 0x70#64),
      ptsTo_quad64_split (a.futPtr + 0x90#64),
      ptsTo_quad64_split (a.futPtr + 0xb0#64),
      ptsTo_pair64_split (a.futPtr + 0xd0#64)]
    dsimp only [MdpArgsBlock]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_apply_sub hfold_args70 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_argsBlock a.futPtr a
    (by dsimp only [MdpArgsBlock]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (a.futPtr + 0x2c0#64) 0#8
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_blr_call (rb := rCallL) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      wsMdpWin_00ec.id 0xec).atomAddr wsMdpWin_00ec.id + 0x38#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.load_session_ok a.sessionStorePtr a.remoteAddrPtr pa0 sa0))
    (by dsimp only [rCallL]; exact hspF_al) rfl
    (by dsimp [loadSessionSpec, boxed24AddrTraitSpec]; omega)
    (by dsimp only [loadSessionSpec, boxed24AddrTraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, hpa24, hsa24⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rL1 hcsL1 => ?_
  dsimp only [loadSessionSpec, boxed24AddrTraitSpec]
  sym_open_inv as ⟨hvt_l1⟩
  have hsimdL1 : SimdV10To15Eq rb0 rL1 := simdV10To15Eq_step hsimdCL hcsL1
  have hx29_init : (rb0.sp - 112#64) + 16#64 = rb0.sp - 0x60#64 := by bv_omega
  rw [regs_eq_of_fields rL1
    { rL1 with
      sp := spF, x1 := pl.atomAddr loadSessionFutVtAtom.id, x19 := a.futPtr,
      x26 := spF + 0x370#64, x27 := spF + 0x210#64, x28 := a.cxPtr,
      x29 := rb0.sp - 0x60#64 }
    (hsp := hcsL1.sp_eq) (h1 := hvt_l1) (h19 := hcsL1.x19_eq)
    (h26 := hcsL1.x26_eq) (h27 := hcsL1.x27_eq) (h28 := hcsL1.x28_eq)
    (h29 := hcsL1.x29_eq.trans hx29_init)]
  sym_steps to 0x50; sym_step; sym_bind_regs rPollL
  have hmc24 : mallocPhysCost 24 ≤ 132608 ∧ mallocSlotsCost 24 ≤ 32 := by decide
  have hpaPL : sops.sessPollPhys ≤ pa0 - mallocPhysCost 24 := by omega
  have hsaPL : sops.sessPollSlots ≤ sa0 - mallocSlotsCost 24 := by omega
  have href_in :
      (RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
       ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev) ⊢
      CliAddressRef m.Block a.remoteAddrPtr dqR rName rDev := by
    unfold CliAddressRef; rw [pure_eq_emp hrem32, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub href_in (by sep_frame; exact Entails.rfl) ?_
  refine reaches_blr_call (rb := rPollL) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      wsMdpWin_00ec.id 0xec).atomAddr wsMdpWin_00ec.id + 0x54#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.poll_load_session_ok (spF + 0x3e0#64) rL1.x0 a.sessionStorePtr
        a.remoteAddrPtr .full dqR dqFs entries chSess rName rDev
        (pa0 - mallocPhysCost 24) (sa0 - mallocSlotsCost 24)))
    hspF_al rfl (by dsimp [loadSessionPollSpec]; omega)
    (by dsimp only [loadSessionPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3e0_al, h3e0_368, hrn_len, hv_sess,
          hbs_deser, hpaPL, hsaPL⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rL2 hcsL2 => ?_
  dsimp only [loadSessionPollSpec, CliAddressRef]
  sym_open_inv as ⟨paL, saL, hpaL, hsaL, _⟩
  have hsimdL2 : SimdV10To15Eq rb0 rL2 := simdV10To15Eq_step hsimdL1 hcsL2
  refine reaches_apply_sub hrepack_addr (by sep_frame; try exact Entails.rfl) ?_
  rw [hload_some]
  dsimp only [LoadSessionPollResultOwn]
  refine reaches_apply_sub
    (relocHead_sessionRecordRawOwn m.Block [] curr (spF + 0x3e0#64) (a.futPtr + 0xe0#64) he0_368)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wHead, bs360, hwHead, hbs360⟩
  have h360_sp := split_360_8_40_312 ((spF + 0x3e0#64) + 8#64) hbs360
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h360_sp
  sep_rw [Entails.of_eq h360_sp]
  rw [regs_eq_of_fields rL2
    { rL2 with
      sp := spF, x19 := a.futPtr, x21 := spF + 0x3e0#64,
      x26 := spF + 0x370#64, x27 := spF + 0x210#64, x28 := a.cxPtr,
      x29 := rb0.sp - 0x60#64 }
    (hsp := hcsL2.sp_eq) (h19 := hcsL2.x19_eq) (h21 := hcsL2.x21_eq)
    (h26 := hcsL2.x26_eq) (h27 := hcsL2.x27_eq) (h28 := hcsL2.x28_eq)
    (h29 := hcsL2.x29_eq)]
  dsimp only [spF]; sym_steps; sym_branch hbr3; swap
  · exact False.elim (neg3_add3_ne_zero hwHead.2.2 (by simpa using hbr3))
  · sym_bind_regs rP0
    have hsimdP0 : SimdV10To15Eq rb0 rP0 := simdV10To15Eq_upd hsimdL2
    exit_mdp_to ctx 0x01ec#64
    let w1 := word64OfBytesLE bs360 0
    let t40 := (bs360.drop 8).take 40
    let t312 := bs360.drop 48
    have hl40 : t40.length = 40 := by simp [t40, hbs360]
    have hl312 : t312.length = 312 := by simp [t312, hbs360]
    have ht40_sp := split_tail40_for_exit ((rb0.sp - 0xce0#64) + 0x3f0#64) hl40
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht40_sp
    sep_rw [Entails.of_eq ht40_sp]
    have hraw := boxedFut24Addr_to_raw m.Block rL1.x0 a.sessionStorePtr a.remoteAddrPtr 1#8
    refine reaches_bupd_sub hraw (by sep_frame; exact Entails.rfl) ?_
    dsimp only [BoxedFutRawOwn]
    sym_open_inv as ⟨hls_ne, _, _⟩
    refine reaches_with_fut_vt hs.vt_load_session (hk := ?_)
    dsimp only
    refine reaches_with_wsMdp wsMdpWin_01ec 0x1ec 0 hven hctx (by decide) rfl
      (by sep_frame; exact Entails.rfl) fun [_] hcode2 hven2 => ?_
    have _ := hcode2
    have hv28 := hven2 wsMdpWin_01ec.id 0x28
    have hv54 := hven2 wsMdpWin_01ec.id 0x54
    have _ := hv28; have _ := hv54
    have hmc1 : t312.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat :=
      hl312
    have hmc2 : ((rb0.sp - 0xce0#64) + 0xd8#64).toNat +
        (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤ 2 ^ 64 := by
      bv_omega
    have hmc3 : ((rb0.sp - 0xce0#64) + 0x418#64).toNat +
        (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤ 2 ^ 64 := by
      bv_omega
    sym_steps
    sym_call (liftWsMdpSymOk wsMdpWin_01ec 0x1ec
      (bug33_memcpy_uninit_ok .full t312 hpl hrt))
    sym_bind_regs rMc; have hcsMc := ‹CalleeSavedPreserved _ _›
    have hsimdMc : SimdV10To15Eq rb0 rMc :=
      simdV10To15Eq_upd (simdV10To15Eq_step hsimdP0 hcsMc)
    sym_steps to 0x38; sym_bind_regs rPreD
    have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd hsimdMc
    have hjoinD : ∀ rD : MachineRegs, CalleeSavedPreserved rPreD rD →
        Reaches onExit
          ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
            wsMdpWin_01ec.id 0x1ec).atomAddr wsMdpWin_01ec.id + 0x44#64)
          ((CodeAtomLoaded wsMdpWin_01ec (shiftAtomPl pl
              messageDecryptPrekeyClosureAtom.id wsMdpWin_01ec.id 0x1ec) ∗ ctx) ∗
           regsOwn rD ∗ StackBelow (rb0.sp - 0xce0#64) rem ∗
           ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id) .discarded
             (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
           ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 0x08#64) .discarded 24#64 ∗
           ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 0x10#64) .discarded 8#64 ∗
           ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 0x18#64) .discarded
             (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.loadSessionPollAtom.id) ∗
           ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
           MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
           ptsToUninit (a.futPtr + 0xe0#64) 0x170 ∗
           ((ptsToU64 (a.futPtr + 0xe0#64) .full wHead ∗
             ptsTo ((a.futPtr + 0xe0#64) + 8#64) .full bs360) -∗
            SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr) ∗
           ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
           ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
           ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
           ptsToU64 (a.futPtr + 0x2c8#64) .full rL1.x0 ∗
           ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr loadSessionFutVtAtom.id) ∗
           ptsToUninit (a.futPtr + 0x2d8#64) 0x500 ∗
           ptsToUninit rL1.x0 24 ∗ m.Block rL1.x0 24 ∗
           ptsToUninit (rb0.sp - 0xce0#64) 0xd0 ∗
           ptsToU64 ((rb0.sp - 0xce0#64) + 0xd0#64) .full a.pollSretPtr ∗
           ptsTo ((rb0.sp - 0xce0#64) + 0xd8#64) .full t312 ∗
           ptsTo ((rb0.sp - 0xce0#64) + 0x210#64) .full
             (leBytes128 (word128OfBytesLE (t40.drop 4) 0) ++
              leBytes128 (word128OfBytesLE (t40.drop 20) 0)) ∗
           ptsToU32 ((rb0.sp - 0xce0#64) + 0x230#64) .full (word32OfBytesLE (t40.drop 36) 0) ∗
           ptsToUninit ((rb0.sp - 0xce0#64) + 0x234#64) 0x1ac ∗
           ptsToU64 ((rb0.sp - 0xce0#64) + 0x3e0#64) .full wHead ∗
           ptsToU64 ((rb0.sp - 0xce0#64) + 0x3e8#64) .full w1 ∗
           ptsToU32 ((rb0.sp - 0xce0#64) + 0x3f0#64) .full (word32OfBytesLE t40 0) ∗
           ptsToU128 ((rb0.sp - 0xce0#64) + 0x3f4#64) .full (word128OfBytesLE (t40.drop 4) 0) ∗
           ptsToU128 ((rb0.sp - 0xce0#64) + 0x404#64) .full (word128OfBytesLE (t40.drop 20) 0) ∗
           ptsToU32 ((rb0.sp - 0xce0#64) + 0x414#64) .full (word32OfBytesLE (t40.drop 36) 0) ∗
           ptsTo ((rb0.sp - 0xce0#64) + 0x418#64) .full t312 ∗
           ptsToUninit ((rb0.sp - 0xce0#64) + 0x550#64) 0x720 ∗
           MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
           CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
           DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
           fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap paL saL ∗ Keep) post := by
      intro rD hcsD
      have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
      have hw22_pre : rD.x22 = (word32OfBytesLE t40 0).zeroExtend 64 := hcsD.x22_eq
      rw [regs_eq_of_fields rD
        { rD with
          sp := rb0.sp - 0xce0#64, x19 := a.futPtr, x21 := rL1.x0,
          x22 := (word32OfBytesLE t40 0).zeroExtend 64,
          x23 := w1, x24 := pl.atomAddr loadSessionFutVtAtom.id,
          x25 := wHead, x26 := (rb0.sp - 0xce0#64) + 0x370#64,
          x27 := (rb0.sp - 0xce0#64) + 0x210#64, x28 := a.cxPtr,
          x29 := rb0.sp - 0x60#64 }
        (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h21 := hcsD.x21_eq)
        (h22 := hw22_pre) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq)
        (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq)
        (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
      have hfree_rem : m.freeStackNeed ≤ rem := by omega
      sym_steps
      sym_call (liftWsMdpSymOk wsMdpWin_01ec 0x1ec
        (ptsTo_drop_future_dealloc m rL1.x0 24 paL saL hpl hrt hm))
      sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›
      have hsimdF : SimdV10To15Eq rb0 rF :=
        simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsF)
      sym_steps; sym_branch hbr2; swap
      · exact False.elim (neg2_add2_ne_zero hwHead.2.1 (by simpa using hbr2))
      · sym_bind_regs r4bc
        exit_mdp_to ctx 0x04bc#64
        have he0_sp : ptsToUninit (a.futPtr + 0xe0#64) 0x170 =
            (ptsToUninit (a.futPtr + 0xe0#64) 16 ∗ ptsToUninit (a.futPtr + 0xf0#64) 4 ∗
             ptsToUninit (a.futPtr + 0xf4#64) 16 ∗ ptsToUninit (a.futPtr + 0x104#64) 16 ∗
             ptsToUninit (a.futPtr + 0x114#64) 4 ∗ ptsToUninit (a.futPtr + 0x118#64) 312) := by
          rw [split_uninit (a.futPtr + 0xe0#64) 16 352 0x170,
            show (a.futPtr + 0xe0#64) + 16#64 = a.futPtr + 0xf0#64 by bv_omega,
            split_uninit (a.futPtr + 0xf0#64) 4 348 352,
            show (a.futPtr + 0xf0#64) + 4#64 = a.futPtr + 0xf4#64 by bv_omega,
            split_uninit (a.futPtr + 0xf4#64) 16 332 348,
            show (a.futPtr + 0xf4#64) + 16#64 = a.futPtr + 0x104#64 by bv_omega,
            split_uninit (a.futPtr + 0x104#64) 16 316 332,
            show (a.futPtr + 0x104#64) + 16#64 = a.futPtr + 0x114#64 by bv_omega,
            split_uninit (a.futPtr + 0x114#64) 4 312 316,
            show (a.futPtr + 0x114#64) + 4#64 = a.futPtr + 0x118#64 by bv_omega]
        sep_rw [Entails.of_eq he0_sp]
        refine reaches_with_wsMdp wsMdpWin_04bc 0x4bc 0 hven hctx (by decide) rfl
          (by sep_frame; exact Entails.rfl) fun [_] hcode4 hven4 => ?_
        have _ := hcode4
        have hv34 := hven4 wsMdpWin_04bc.id 0x34
        have _ := hv34
        have hmc4_1 : t312.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat :=
          hl312
        have hmc4_2 : (a.futPtr + 280#64).toNat +
            (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤ 2 ^ 64 := by
          bv_omega
        have hmc4_3 : ((rb0.sp - 0xce0#64) + 216#64).toNat +
            (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤ 2 ^ 64 := by
          bv_omega
        sym_steps; sym_branch hbr1
        · exact False.elim (neg1_add1_ne_zero hwHead.1 (by simpa using hbr1))
        · sym_steps
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          sym_call (liftWsMdpSymOk wsMdpWin_04bc 0x4bc
            (bug33_memcpy_uninit_ok .full t312 hpl hrt))
          sym_bind_regs rM4; have hcsM4 := ‹CalleeSavedPreserved _ _›
          have hsimdM4 : SimdV10To15Eq rb0 rM4 :=
            simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdF) hcsM4)
          sym_steps; sym_bind_regs r588
          exit_mdp_to ctx 0x0588#64
          have hf0_pack :
              (ptsToU32 (a.futPtr + 0xf0#64) .full (word32OfBytesLE t40 0) ∗
               ptsTo (a.futPtr + 0xf4#64) .full (leBytes128 (word128OfBytesLE (t40.drop 4) 0)) ∗
               ptsToU128 (a.futPtr + 0x104#64) .full (word128OfBytesLE (t40.drop 20) 0) ∗
               ptsToU32 (a.futPtr + 0x114#64) .full (word32OfBytesLE (t40.drop 36) 0) ∗
               ptsTo (a.futPtr + 0x118#64) .full t312) =
              ptsTo (a.futPtr + 0xf0#64) .full (t40 ++ t312) := by
            dsimp only [ptsToU128]
            have ht := (split_tail40_for_exit (a.futPtr + 0xf0#64) hl40).symm
            dsimp only [ptsToU128] at ht
            simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht
            have hm := (ptsTo_append (addr := a.futPtr + 0xf0#64) (dq := .full)
              (bs1 := t40) (bs2 := t312) (by simp [hl40, hl312])).symm
            rw [hl40, show (a.futPtr + 0xf0#64) + 40#64 = a.futPtr + 0x118#64 by bv_omega] at hm
            rw [← hm, ← ht]; simp only [sepConj_assoc]
          have hbs360_eq : leBytes64 w1 ++ (t40 ++ t312) = bs360 := by
            have h8 : leBytes64 w1 = bs360.take 8 := by
              dsimp only [w1]; rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
            have h40 : t40 ++ t312 = bs360.drop 8 := by
              dsimp only [t40, t312]; rw [show (48 : Nat) = 8 + 40 from rfl, ← List.drop_drop]
              exact List.take_append_drop 40 _
            rw [h8, h40, List.take_append_drop]
          have htl352 : (t40 ++ t312).length = 352 := by simp [hl40, hl312]
          dsimp only [ptsToU32, ptsToU128] at hf0_pack
          sep_rw [Entails.of_eq hf0_pack]
          rw [← hbs360_eq]
          refine reaches_forget_u64 (a.futPtr + 0x2c8#64) _
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64 (a.futPtr + 0x2d0#64) _
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 7 8 (by decide)
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 15 8 (by decide)
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (a.futPtr + 0x2c1#64) 23 0x500 (by decide)
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_ptsTo_len ((rb0.sp - 0xce0#64) + 0xd8#64) 312 hl312
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_ptsTo_len ((rb0.sp - 0xce0#64) + 0x210#64) 32 rfl
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u32 ((rb0.sp - 0xce0#64) + 0x230#64) _
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64 ((rb0.sp - 0xce0#64) + 0x3e0#64) _
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u64 ((rb0.sp - 0xce0#64) + 0x3e8#64) _
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u32 ((rb0.sp - 0xce0#64) + 0x3f0#64) _
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u128 ((rb0.sp - 0xce0#64) + 0x3f4#64) _
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u128 ((rb0.sp - 0xce0#64) + 0x404#64) _
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u32 ((rb0.sp - 0xce0#64) + 0x414#64) _
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_ptsTo_len ((rb0.sp - 0xce0#64) + 0x418#64) 312 hl312
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit ((rb0.sp - 0xce0#64) + 0xd8#64) 0x138 32 (by decide)
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit ((rb0.sp - 0xce0#64) + 0xd8#64) 0x158 4 (by decide)
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit ((rb0.sp - 0xce0#64) + 0xd8#64) 0x15c 0x1ac (by decide)
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit ((rb0.sp - 0xce0#64) + 0xd8#64) 0x308 8 (by decide)
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit ((rb0.sp - 0xce0#64) + 0xd8#64) 0x310 8 (by decide)
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit ((rb0.sp - 0xce0#64) + 0xd8#64) 0x318 4 (by decide)
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit ((rb0.sp - 0xce0#64) + 0xd8#64) 0x31c 16 (by decide)
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit ((rb0.sp - 0xce0#64) + 0xd8#64) 0x32c 16 (by decide)
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit ((rb0.sp - 0xce0#64) + 0xd8#64) 0x33c 4 (by decide)
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit ((rb0.sp - 0xce0#64) + 0xd8#64) 0x340 312 (by decide)
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit ((rb0.sp - 0xce0#64) + 0xd8#64) 0x478 0x720 (by decide)
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          exact Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_cancel)
            (hk hf_le paL saL wHead w1 (t40 ++ t312) r588 (by omega) (by omega) htl352
              rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdM4))
    sym_branch hdz
    · sym_bind_regs rD0
      exact Reaches.mono_pre
        (by dsimp only [MdpArgsBlock, ptsToU64, ptsToU32, ptsToU128]; sep_cancel)
        (hjoinD rD0 cs_of_fields)
    · sym_steps to 0x40; sym_step; sym_bind_regs rCallD
      have hcsPre : CalleeSavedPreserved rPreD rCallD := cs_of_fields
      exact reaches_blr_call (rb := rCallD) (cap := rem)
        (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
          wsMdpWin_01ec.id 0x1ec).atomAddr wsMdpWin_01ec.id + 0x44#64)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok)
        hspF_al rfl (by dsimp [noopRetSpec]; omega)
        (by dsimp only [noopRetSpec]; sep_frame; try exact Entails.rfl)
        fun rD1 hcsD1 =>
          Reaches.mono_pre
            (by dsimp only [noopRetSpec, rCallD, MdpArgsBlock, ptsToU64, ptsToU32, ptsToU128]
                sep_cancel)
            (hjoinD rD1 (CalleeSavedPreserved.trans hcsPre hcsD1))

/-! ## 3. Step 2: `0x0588` through `is_trusted_identity = Ok(true)` to `0x0818` -/

set_option maxHeartbeats 600000 in
theorem ws_step2_is_trusted {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 r1 : MachineRegs} {rem pa1 sa1 : Nat}
    {wHead w1 : BitVec 64} {tail352 : List (BitVec 8)}
    {curr : Option ProtoSessionData}
    {dqCt dqR dqIdPeers dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {ik : IdentityKey} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdPeers : DirChanges} {peerOpt : Option IdentityKey}
    {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3296 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (htl352 : tail352.length = 352)
    (hrn_len : rName.length ≤ 8180)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (htrusted : peerTrustedBool peerOpt ik = true)
    (hpa1 : 200000 + sops.pollPhys ≤ pa1) (hsa1 : 64 + sops.pollSlots ≤ sa1)
    (hsp1 : r1.sp = rb0.sp - 0xce0#64) (hx19 : r1.x19 = a.futPtr)
    (hx21 : r1.x21 = a.futPtr + 0xe0#64) (hx23 : r1.x23 = w1)
    (hx25 : r1.x25 = wHead) (hx26 : r1.x26 = (rb0.sp - 0xce0#64) + 0x370#64)
    (hx28 : r1.x28 = a.cxPtr) (hx29 : r1.x29 = rb0.sp - 0x60#64)
    (hsimd1 : SimdV10To15Eq rb0 r1)
    (hk : ∀ pa2 sa2 (r2 : MachineRegs),
      pa1 - (200000 + sops.pollPhys) ≤ pa2 →
      sa1 - (64 + sops.pollSlots) ≤ sa2 →
      r2.sp = rb0.sp - 0xce0#64 →
      r2.x8 = a.kyberPreKeyStorePtr → r2.x9 = a.ctPtr →
      r2.x10 = pl.atomAddr kyberPreKeyStoreVtAtom.id →
      r2.x11 = a.preKeyStorePtr → r2.x12 = a.remoteAddrPtr →
      r2.x13 = pl.atomAddr preKeyStoreVtAtom.id →
      r2.x14 = a.localAddrPtr → r2.x15 = a.identityStorePtr →
      r2.x16 = pl.atomAddr identityStoreVtAtom.id →
      r2.x19 = a.futPtr → r2.x22 = a.signedPreKeyStorePtr →
      r2.x23 = a.futPtr + 0xe0#64 →
      r2.x24 = pl.atomAddr signedPreKeyStoreVtAtom.id →
      r2.x27 = a.futPtr + 0x4f2#64 → r2.x28 = a.cxPtr →
      r2.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r2 →
      let spF := rb0.sp - 0xce0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0818#64)
        (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr ∗
         ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
         ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
         ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
         ptsToUninit (a.futPtr + 0x2c8#64) 0x68 ∗
         ptsToU64 (a.futPtr + 0x330#64) .full a.remoteAddrPtr ∗
         ptsToUninit (a.futPtr + 0x338#64) 0x50 ∗
         ptsToU64 (a.futPtr + 0x388#64) .full (a.ctPtr + 200#64) ∗
         ptsToU8 (a.futPtr + 0x390#64) .full 0#8 ∗
         ptsToUninit (a.futPtr + 0x391#64) 7 ∗
         ptsToUninit (a.futPtr + 0x398#64) 0x60 ∗
         ptsToUninit (a.futPtr + 0x3f8#64) 0x30 ∗
         ptsToUninit (a.futPtr + 0x428#64) 0x40 ∗
         ptsToUninit (a.futPtr + 0x468#64) 0x20 ∗
         ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
         ptsToUninit (a.futPtr + 0x4f1#64) 1 ∗
         ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
         ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
         ptsToUninit spF 0x90 ∗
         ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
         ptsToUninit (spF + 0x98#64) 8 ∗
         ptsToUninit (spF + 0xa0#64) 8 ∗
         ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x390#64) ∗
         ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
         ptsToUninit (spF + 0xb8#64) 0x18 ∗
         ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
         ptsToUninit (spF + 0xd8#64) 0xb98 ∗
         MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
         CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
         IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt ik ∗
         DirOwn m.Block (a.identityStorePtr + 40#64)
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10
           dqIdPeers chIdPeers ∗
         fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Keep) post) :
    let spF := rb0.sp - 0xce0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0588#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       ptsToUninit (a.futPtr + 0xe0#64) 16 ∗
       ptsTo (a.futPtr + 0xf0#64) .full tail352 ∗
       ((ptsToU64 (a.futPtr + 0xe0#64) .full wHead ∗
         ptsTo (a.futPtr + 0xe8#64) .full (leBytes64 w1 ++ tail352)) -∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr) ∗
       ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
       ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
       ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
       ptsToUninit spF 0xd0 ∗
       ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
       ptsToUninit (spF + 0xd8#64) 0xb98 ∗
       MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
       IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt ik ∗
       DirOwn m.Block (a.identityStorePtr + 40#64)
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10
         dqIdPeers chIdPeers ∗
       fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Keep) post := by
  dsimp only
  set spF := rb0.sp - 0xce0#64
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hid_80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64 := by
    unfold MdpFrontArgsValid at ha; omega
  have hsp_lt : spF.toNat + 0xc70 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3e0_al : (spF + 0x3e0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3e0_48 : (spF + 0x3e0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hpa32 : mallocPhysCost 32 ≤ pa1 :=
    Nat.le_trans (by decide : mallocPhysCost 32 ≤ 132608) (by omega)
  have hsa32 : mallocSlotsCost 32 ≤ sa1 :=
    Nat.le_trans (by decide : mallocSlotsCost 32 ≤ 32) (by omega)
  have h2c1_sp : ptsToUninit (a.futPtr + 0x2c1#64) 0x517 =
      (ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ ptsToUninit (a.futPtr + 0x2c8#64) 16 ∗
       ptsToUninit (a.futPtr + 0x2d8#64) 8 ∗ ptsToUninit (a.futPtr + 0x2e0#64) 8 ∗
       ptsToUninit (a.futPtr + 0x2e8#64) 32 ∗ ptsToUninit (a.futPtr + 0x308#64) 32 ∗
       ptsToUninit (a.futPtr + 0x328#64) 8 ∗ ptsToUninit (a.futPtr + 0x330#64) 32 ∗
       ptsToUninit (a.futPtr + 0x350#64) 32 ∗ ptsToUninit (a.futPtr + 0x370#64) 16 ∗
       ptsToUninit (a.futPtr + 0x380#64) 8 ∗ ptsToUninit (a.futPtr + 0x388#64) 8 ∗
       ptsToUninit (a.futPtr + 0x390#64) 1 ∗ ptsToUninit (a.futPtr + 0x391#64) 7 ∗
       ptsToUninit (a.futPtr + 0x398#64) 8 ∗ ptsToUninit (a.futPtr + 0x3a0#64) 8 ∗
       ptsToUninit (a.futPtr + 0x3a8#64) 0x50 ∗ ptsToUninit (a.futPtr + 0x3f8#64) 0x30 ∗
       ptsToUninit (a.futPtr + 0x428#64) 8 ∗ ptsToUninit (a.futPtr + 0x430#64) 8 ∗
       ptsToUninit (a.futPtr + 0x438#64) 8 ∗ ptsToUninit (a.futPtr + 0x440#64) 8 ∗
       ptsToUninit (a.futPtr + 0x448#64) 8 ∗ ptsToUninit (a.futPtr + 0x450#64) 8 ∗
       ptsToUninit (a.futPtr + 0x458#64) 8 ∗ ptsToUninit (a.futPtr + 0x460#64) 8 ∗
       ptsToUninit (a.futPtr + 0x468#64) 0x20 ∗ ptsToUninit (a.futPtr + 0x488#64) 8 ∗
       ptsToUninit (a.futPtr + 0x490#64) 8 ∗ ptsToUninit (a.futPtr + 0x498#64) 8 ∗
       ptsToUninit (a.futPtr + 0x4a0#64) 8 ∗ ptsToUninit (a.futPtr + 0x4a8#64) 8 ∗
       ptsToUninit (a.futPtr + 0x4b0#64) 0x41 ∗ ptsToUninit (a.futPtr + 0x4f1#64) 1 ∗
       ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5) := by
    rw [split_uninit (a.futPtr + 0x2c1#64) 7 0x510 0x517,
      show (a.futPtr + 0x2c1#64) + 7#64 = a.futPtr + 0x2c8#64 by bv_omega,
      split_uninit (a.futPtr + 0x2c8#64) 16 0x500 0x510,
      show (a.futPtr + 0x2c8#64) + 16#64 = a.futPtr + 0x2d8#64 by bv_omega,
      split_uninit (a.futPtr + 0x2d8#64) 8 0x4f8 0x500,
      show (a.futPtr + 0x2d8#64) + 8#64 = a.futPtr + 0x2e0#64 by bv_omega,
      split_uninit (a.futPtr + 0x2e0#64) 8 0x4f0 0x4f8,
      show (a.futPtr + 0x2e0#64) + 8#64 = a.futPtr + 0x2e8#64 by bv_omega,
      split_uninit (a.futPtr + 0x2e8#64) 32 0x4d0 0x4f0,
      show (a.futPtr + 0x2e8#64) + 32#64 = a.futPtr + 0x308#64 by bv_omega,
      split_uninit (a.futPtr + 0x308#64) 32 0x4b0 0x4d0,
      show (a.futPtr + 0x308#64) + 32#64 = a.futPtr + 0x328#64 by bv_omega,
      split_uninit (a.futPtr + 0x328#64) 8 0x4a8 0x4b0,
      show (a.futPtr + 0x328#64) + 8#64 = a.futPtr + 0x330#64 by bv_omega,
      split_uninit (a.futPtr + 0x330#64) 32 0x488 0x4a8,
      show (a.futPtr + 0x330#64) + 32#64 = a.futPtr + 0x350#64 by bv_omega,
      split_uninit (a.futPtr + 0x350#64) 32 0x468 0x488,
      show (a.futPtr + 0x350#64) + 32#64 = a.futPtr + 0x370#64 by bv_omega,
      split_uninit (a.futPtr + 0x370#64) 16 0x458 0x468,
      show (a.futPtr + 0x370#64) + 16#64 = a.futPtr + 0x380#64 by bv_omega,
      split_uninit (a.futPtr + 0x380#64) 8 0x450 0x458,
      show (a.futPtr + 0x380#64) + 8#64 = a.futPtr + 0x388#64 by bv_omega,
      split_uninit (a.futPtr + 0x388#64) 8 0x448 0x450,
      show (a.futPtr + 0x388#64) + 8#64 = a.futPtr + 0x390#64 by bv_omega,
      split_uninit (a.futPtr + 0x390#64) 1 0x447 0x448,
      show (a.futPtr + 0x390#64) + 1#64 = a.futPtr + 0x391#64 by bv_omega,
      split_uninit (a.futPtr + 0x391#64) 7 0x440 0x447,
      show (a.futPtr + 0x391#64) + 7#64 = a.futPtr + 0x398#64 by bv_omega,
      split_uninit (a.futPtr + 0x398#64) 8 0x438 0x440,
      show (a.futPtr + 0x398#64) + 8#64 = a.futPtr + 0x3a0#64 by bv_omega,
      split_uninit (a.futPtr + 0x3a0#64) 8 0x430 0x438,
      show (a.futPtr + 0x3a0#64) + 8#64 = a.futPtr + 0x3a8#64 by bv_omega,
      split_uninit (a.futPtr + 0x3a8#64) 0x50 0x3e0 0x430,
      show (a.futPtr + 0x3a8#64) + 0x50#64 = a.futPtr + 0x3f8#64 by bv_omega,
      split_uninit (a.futPtr + 0x3f8#64) 0x30 0x3b0 0x3e0,
      show (a.futPtr + 0x3f8#64) + 0x30#64 = a.futPtr + 0x428#64 by bv_omega,
      split_uninit (a.futPtr + 0x428#64) 8 0x3a8 0x3b0,
      show (a.futPtr + 0x428#64) + 8#64 = a.futPtr + 0x430#64 by bv_omega,
      split_uninit (a.futPtr + 0x430#64) 8 0x3a0 0x3a8,
      show (a.futPtr + 0x430#64) + 8#64 = a.futPtr + 0x438#64 by bv_omega,
      split_uninit (a.futPtr + 0x438#64) 8 0x398 0x3a0,
      show (a.futPtr + 0x438#64) + 8#64 = a.futPtr + 0x440#64 by bv_omega,
      split_uninit (a.futPtr + 0x440#64) 8 0x390 0x398,
      show (a.futPtr + 0x440#64) + 8#64 = a.futPtr + 0x448#64 by bv_omega,
      split_uninit (a.futPtr + 0x448#64) 8 0x388 0x390,
      show (a.futPtr + 0x448#64) + 8#64 = a.futPtr + 0x450#64 by bv_omega,
      split_uninit (a.futPtr + 0x450#64) 8 0x380 0x388,
      show (a.futPtr + 0x450#64) + 8#64 = a.futPtr + 0x458#64 by bv_omega,
      split_uninit (a.futPtr + 0x458#64) 8 0x378 0x380,
      show (a.futPtr + 0x458#64) + 8#64 = a.futPtr + 0x460#64 by bv_omega,
      split_uninit (a.futPtr + 0x460#64) 8 0x370 0x378,
      show (a.futPtr + 0x460#64) + 8#64 = a.futPtr + 0x468#64 by bv_omega,
      split_uninit (a.futPtr + 0x468#64) 0x20 0x350 0x370,
      show (a.futPtr + 0x468#64) + 0x20#64 = a.futPtr + 0x488#64 by bv_omega,
      split_uninit (a.futPtr + 0x488#64) 8 0x348 0x350,
      show (a.futPtr + 0x488#64) + 8#64 = a.futPtr + 0x490#64 by bv_omega,
      split_uninit (a.futPtr + 0x490#64) 8 0x340 0x348,
      show (a.futPtr + 0x490#64) + 8#64 = a.futPtr + 0x498#64 by bv_omega,
      split_uninit (a.futPtr + 0x498#64) 8 0x338 0x340,
      show (a.futPtr + 0x498#64) + 8#64 = a.futPtr + 0x4a0#64 by bv_omega,
      split_uninit (a.futPtr + 0x4a0#64) 8 0x330 0x338,
      show (a.futPtr + 0x4a0#64) + 8#64 = a.futPtr + 0x4a8#64 by bv_omega,
      split_uninit (a.futPtr + 0x4a8#64) 8 0x328 0x330,
      show (a.futPtr + 0x4a8#64) + 8#64 = a.futPtr + 0x4b0#64 by bv_omega,
      split_uninit (a.futPtr + 0x4b0#64) 0x41 0x2e7 0x328,
      show (a.futPtr + 0x4b0#64) + 0x41#64 = a.futPtr + 0x4f1#64 by bv_omega,
      split_uninit (a.futPtr + 0x4f1#64) 1 0x2e6 0x2e7,
      show (a.futPtr + 0x4f1#64) + 1#64 = a.futPtr + 0x4f2#64 by bv_omega,
      split_uninit (a.futPtr + 0x4f2#64) 1 0x2e5 0x2e6,
      show (a.futPtr + 0x4f2#64) + 1#64 = a.futPtr + 0x4f3#64 by bv_omega]
  have hsp_lo : ptsToUninit spF 0xd0 =
      (ptsToUninit spF 0x90 ∗ ptsToUninit (spF + 0x90#64) 8 ∗
       ptsToUninit (spF + 0x98#64) 8 ∗ ptsToUninit (spF + 0xa0#64) 8 ∗
       ptsToUninit (spF + 0xa8#64) 16 ∗ ptsToUninit (spF + 0xb8#64) 16 ∗
       ptsToUninit (spF + 0xc8#64) 8) := by
    rw [split_uninit spF 0x90 0x40 0xd0,
      split_uninit (spF + 0x90#64) 8 0x38 0x40,
      show (spF + 0x90#64) + 8#64 = spF + 0x98#64 by bv_omega,
      split_uninit (spF + 0x98#64) 8 0x30 0x38,
      show (spF + 0x98#64) + 8#64 = spF + 0xa0#64 by bv_omega,
      split_uninit (spF + 0xa0#64) 8 0x28 0x30,
      show (spF + 0xa0#64) + 8#64 = spF + 0xa8#64 by bv_omega,
      split_uninit (spF + 0xa8#64) 16 0x18 0x28,
      show (spF + 0xa8#64) + 16#64 = spF + 0xb8#64 by bv_omega,
      split_uninit (spF + 0xb8#64) 16 8 0x18,
      show (spF + 0xb8#64) + 16#64 = spF + 0xc8#64 by bv_omega]
  have hsp_hi : ptsToUninit (spF + 0xd8#64) 0xb98 =
      (ptsToUninit (spF + 0xd8#64) 0x308 ∗ ptsToUninit (spF + 0x3e0#64) 48 ∗
       ptsToUninit (spF + 0x410#64) 0x860) := by
    rw [split_uninit (spF + 0xd8#64) 0x308 0x890 0xb98,
      show (spF + 0xd8#64) + 0x308#64 = spF + 0x3e0#64 by bv_omega,
      split_uninit (spF + 0x3e0#64) 48 0x860 0x890,
      show (spF + 0x3e0#64) + 48#64 = spF + 0x410#64 by bv_omega]
  sep_rw [Entails.of_eq h2c1_sp]
  sep_rw [Entails.of_eq hsp_lo]
  sep_rw [Entails.of_eq hsp_hi]
  refine reaches_pers_extract (vt_slot_is_trusted_id_of_vt hvt) (hk := ?_)
  refine reaches_with_fut_vt hs.vt_is_trusted_id (hk := ?_)
  dsimp only
  dsimp only [MdpArgsBlock, CliAddressOwn]
  sym_open_inv as ⟨pad7R, hrem32, hl7R⟩
  have hrepack_addr :
      (RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
       ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev ∗
       ptsTo (a.remoteAddrPtr + 25#64) dqR pad7R) ⊢
      CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev := by
    unfold CliAddressOwn
    refine Entails.trans ?_ (sepExists_intro _ pad7R)
    rw [pure_eq_emp ⟨hrem32, hl7R⟩, emp_sepConj]
    exact Entails.rfl
  refine reaches_with_wsMdp wsMdpWin_0588 0x588 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode _ => ?_
  have _ := hcode
  have hp70 := (ptsTo_pair64_split (a.futPtr + 0x70#64) a.ctPtr a.remoteAddrPtr).symm
  have hp98 := (ptsTo_pair64_split (a.futPtr + 0x98#64) a.identityStorePtr
    (pl.atomAddr identityStoreVtAtom.id)).symm
  have hpa8 := (ptsTo_pair64_split (a.futPtr + 0xa8#64) a.preKeyStorePtr
    (pl.atomAddr preKeyStoreVtAtom.id)).symm
  have hpb8 := (ptsTo_pair64_split (a.futPtr + 0xb8#64) a.signedPreKeyStorePtr
    (pl.atomAddr signedPreKeyStoreVtAtom.id)).symm
  have hpc8 := (ptsTo_pair64_split (a.futPtr + 0xc8#64) a.kyberPreKeyStorePtr
    (pl.atomAddr kyberPreKeyStoreVtAtom.id)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp70 hp98 hpa8 hpb8 hpc8
  sep_rw [Entails.of_eq hp70]; sep_rw [Entails.of_eq hp98]
  sep_rw [Entails.of_eq hpa8]; sep_rw [Entails.of_eq hpb8]
  sep_rw [Entails.of_eq hpc8]
  rw [regs_eq_of_fields r1
    { r1 with
      sp := spF, x19 := a.futPtr, x21 := a.futPtr + 0xe0#64, x23 := w1,
      x25 := wHead, x26 := spF + 0x370#64, x28 := a.cxPtr,
      x29 := rb0.sp - 0x60#64 }
    (hsp := hsp1) (h19 := hx19) (h21 := hx21) (h23 := hx23) (h25 := hx25)
    (h26 := hx26) (h28 := hx28) (h29 := hx29)]
  sym_steps to 0x3c
  sep_rw [Entails.of_eq hp70.symm]; sep_rw [Entails.of_eq hp98.symm]
  sep_rw [Entails.of_eq hpa8.symm]; sep_rw [Entails.of_eq hpb8.symm]
  sep_rw [Entails.of_eq hpc8.symm]
  have hpack_rec :
      (ptsTo (a.futPtr + 0xe0#64) .full (leBytes64 wHead ++ leBytes64 w1) ∗
       ptsTo (a.futPtr + 0xf0#64) .full tail352 ∗
       ((ptsToU64 (a.futPtr + 0xe0#64) .full wHead ∗
         ptsTo (a.futPtr + 0xe8#64) .full (leBytes64 w1 ++ tail352)) -∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr)) ⊢
      SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr := by
    rw [ptsTo_pair64_split (a.futPtr + 0xe0#64) wHead w1,
      show (a.futPtr + 0xe0#64) + 8#64 = a.futPtr + 0xe8#64 by bv_omega]
    have hm := (ptsTo_append (addr := a.futPtr + 0xe8#64) (dq := .full)
      (bs1 := leBytes64 w1) (bs2 := tail352) (by simp [htl352])).symm
    rw [show (leBytes64 w1).length = 8 from rfl,
      show (a.futPtr + 0xe8#64) + 8#64 = a.futPtr + 0xf0#64 by bv_omega] at hm
    dsimp only [ptsToU64] at hm ⊢
    sep_rw [Entails.of_eq hm]
    exact Entails.trans (by sep_perm)
      (sepImp_mp (ptsTo (a.futPtr + 0xe0#64) .full (leBytes64 wHead) ∗
        ptsTo (a.futPtr + 0xe8#64) .full (leBytes64 w1 ++ tail352)) _)
  refine reaches_apply_sub hpack_rec (by sep_frame; exact Entails.rfl) ?_
  simp only [leBytes128_append64]
  rw [ptsTo_pair64_split (a.futPtr + 0x2c8#64),
    ptsTo_quad64_split (a.futPtr + 0x2e8#64),
    ptsTo_quad64_split (a.futPtr + 0x308#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hq2d0 := (ptsTo_quad64_split (a.futPtr + 0x2d0#64) a.remoteAddrPtr
    a.localAddrPtr (a.futPtr + 0xe0#64) a.identityStorePtr).symm
  have hq2f0 := (ptsTo_quad64_split (a.futPtr + 0x2f0#64)
    (pl.atomAddr identityStoreVtAtom.id) a.preKeyStorePtr
    (pl.atomAddr preKeyStoreVtAtom.id) a.signedPreKeyStorePtr).symm
  have hp310 := (ptsTo_pair64_split (a.futPtr + 0x310#64)
    (pl.atomAddr signedPreKeyStoreVtAtom.id) a.kyberPreKeyStorePtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq2d0 hq2f0 hp310
  sep_rw [Entails.of_eq hq2d0]
  sym_steps to 0x40
  sep_rw [Entails.of_eq hq2d0.symm]
  sep_rw [Entails.of_eq hq2f0]; sep_rw [Entails.of_eq hp310]
  sym_steps to 0x7c
  simp only [truncate64_append64, word128_quad64_16_r, leBytes128_word128_pair64]
  sym_steps to 0x80; sym_step; sym_bind_regs rCallT
  sep_rw [Entails.of_eq hq2f0.symm]; sep_rw [Entails.of_eq hp310.symm]
  have hsimdCT : SimdV10To15Eq rb0 rCallT := simdV10To15Eq_upd hsimd1
  refine reaches_blr_call (rb := rCallT) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      wsMdpWin_0588.id 0x588).atomAddr wsMdpWin_0588.id + 0x84#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.is_trusted_id_ok a.identityStorePtr a.remoteAddrPtr
        (a.ctPtr + 0xc8#64) 1#8 pa1 sa1))
    hspF_al rfl (by dsimp [isTrustedIdentitySpec]; omega)
    (by dsimp only [isTrustedIdentitySpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, hpa32, hsa32⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rT1 hcsT1 => ?_
  dsimp only [isTrustedIdentitySpec]
  sym_open_inv as ⟨hvt_t1⟩
  have hsimdT1 : SimdV10To15Eq rb0 rT1 := simdV10To15Eq_step hsimdCT hcsT1
  rw [regs_eq_of_fields rT1
    { rT1 with
      sp := spF, x1 := pl.atomAddr isTrustedIdentityFutVtAtom.id,
      x19 := a.futPtr, x21 := a.futPtr + 0x390#64, x26 := spF + 0x370#64,
      x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsT1.sp_eq) (h1 := hvt_t1) (h19 := hcsT1.x19_eq)
    (h21 := hcsT1.x21_eq) (h26 := hcsT1.x26_eq) (h28 := hcsT1.x28_eq)
    (h29 := hcsT1.x29_eq)]
  sym_steps to 0x98; sym_step; sym_bind_regs rPollT
  have hmc32 : mallocPhysCost 32 = 132608 ∧ mallocSlotsCost 32 = 32 := by decide
  have hpaPT : sops.pollPhys ≤ pa1 - mallocPhysCost 32 := by omega
  have hsaPT : sops.pollSlots ≤ sa1 - mallocSlotsCost 32 := by omega
  have href_in :
      (RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
       ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev) ⊢
      CliAddressRef m.Block a.remoteAddrPtr dqR rName rDev := by
    unfold CliAddressRef; rw [pure_eq_emp hrem32, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub href_in (by sep_frame; exact Entails.rfl) ?_
  refine reaches_blr_call (rb := rPollT) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      wsMdpWin_0588.id 0x588).atomAddr wsMdpWin_0588.id + 0x9c#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.poll_is_trusted_id_ok (spF + 0x3e0#64) rT1.x0 a.identityStorePtr
        a.remoteAddrPtr (a.ctPtr + 0xc8#64) 1#8 dqIdPeers dqR dqCt dqFs
        entries chIdPeers rName rDev ik
        (pa1 - mallocPhysCost 32) (sa1 - mallocSlotsCost 32)))
    hspF_al rfl (by dsimp [isTrustedIdentityPollSpec]; omega)
    (by dsimp only [isTrustedIdentityPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3e0_al, h3e0_48, hid_80, hrn_len, hv_peers,
          hpaPT, hsaPT⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rT2 hcsT2 => ?_
  dsimp only [isTrustedIdentityPollSpec, CliAddressRef]
  sym_open_inv as ⟨paT, saT, hpaT, hsaT, _⟩
  have hsimdT2 : SimdV10To15Eq rb0 rT2 := simdV10To15Eq_step hsimdT1 hcsT2
  refine reaches_apply_sub hrepack_addr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_sub
    (boxedFut32Trust_to_raw m.Block rT1.x0 a.identityStorePtr a.remoteAddrPtr
      (a.ctPtr + 0xc8#64) 1#8 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]
  sym_open_inv as ⟨htr_ne, _, _⟩
  rw [hpeer]; dsimp only [Option.map]
  have htr_eq :
      PollReadyBoolResultOwn m.Block (spF + 0x3e0#64) (some (peerTrustedBool peerOpt ik)) ⊢
      PollReadyBoolResultOwn m.Block (spF + 0x3e0#64) (some true) := by
    rw [htrusted]; exact Entails.rfl
  refine reaches_apply_sub htr_eq (by sep_frame; exact Entails.rfl) ?_
  dsimp only [PollReadyBoolResultOwn]
  simp only [↓reduceIte]
  sym_open_inv as ⟨tail39, _, hl39⟩
  have ht39_sp := split_tail39_trust ((spF + 0x3e0#64) + 9#64) hl39
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht39_sp
  sep_rw [Entails.of_eq ht39_sp]
  rw [regs_eq_of_fields rT2
    { rT2 with
      sp := spF, x19 := a.futPtr, x21 := a.futPtr + 0x390#64,
      x26 := spF + 0x370#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsT2.sp_eq) (h19 := hcsT2.x19_eq) (h21 := hcsT2.x21_eq)
    (h26 := hcsT2.x26_eq) (h28 := hcsT2.x28_eq) (h29 := hcsT2.x29_eq)]
  dsimp only [spF]
  sym_steps; sym_bind_regs r638
  have hsimd638 : SimdV10To15Eq rb0 r638 := simdV10To15Eq_upd hsimdT2
  exit_mdp_to ctx 0x0638#64
  refine reaches_with_fut_vt hs.vt_is_trusted_id (hk := ?_)
  dsimp only
  refine reaches_with_wsMdp wsMdpWin_0638 0x638 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode6 hven6 => ?_
  have _ := hcode6
  have hv5c := hven6 wsMdpWin_0638.id 0x5c
  have _ := hv5c
  sym_steps to 0x40; sym_bind_regs rPreD
  have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd hsimd638
  have hjoinD : ∀ rD : MachineRegs, CalleeSavedPreserved rPreD rD →
      Reaches onExit
        ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
          wsMdpWin_0638.id 0x638).atomAddr wsMdpWin_0638.id + 0x4c#64)
        ((CodeAtomLoaded wsMdpWin_0638 (shiftAtomPl pl
            messageDecryptPrekeyClosureAtom.id wsMdpWin_0638.id 0x638) ∗ ctx) ∗
         regsOwn rD ∗ StackBelow (rb0.sp - 0xce0#64) rem ∗
         ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id) .discarded
           (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
         ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 0x08#64) .discarded 32#64 ∗
         ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 0x10#64) .discarded 8#64 ∗
         ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 0x18#64) .discarded
           (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.isTrustedIdentityPollAtom.id) ∗
         ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
         MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr ∗
         ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
         ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
         ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
         ptsToU64 (a.futPtr + 0x2c8#64) .full a.ctPtr ∗
         ptsToU64 (a.futPtr + 0x2d0#64) .full a.remoteAddrPtr ∗
         ptsToU64 (a.futPtr + 0x2d8#64) .full a.localAddrPtr ∗
         ptsToU64 (a.futPtr + 0x2e0#64) .full (a.futPtr + 0xe0#64) ∗
         ptsToU64 (a.futPtr + 0x2e8#64) .full a.identityStorePtr ∗
         ptsToU64 (a.futPtr + 0x2f0#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
         ptsToU64 (a.futPtr + 0x2f8#64) .full a.preKeyStorePtr ∗
         ptsToU64 (a.futPtr + 0x300#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
         ptsToU64 (a.futPtr + 0x308#64) .full a.signedPreKeyStorePtr ∗
         ptsToU64 (a.futPtr + 0x310#64) .full (pl.atomAddr signedPreKeyStoreVtAtom.id) ∗
         ptsToU64 (a.futPtr + 0x318#64) .full a.kyberPreKeyStorePtr ∗
         ptsToU64 (a.futPtr + 0x320#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
         ptsToU64 (a.futPtr + 0x328#64) .full a.ctPtr ∗
         ptsTo (a.futPtr + 0x330#64) .full
           (leBytes64 a.remoteAddrPtr ++ leBytes64 a.localAddrPtr ++
            (leBytes64 (a.futPtr + 0xe0#64) ++ leBytes64 a.identityStorePtr)) ∗
         ptsTo (a.futPtr + 0x350#64) .full
           (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr ++
            (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 a.signedPreKeyStorePtr)) ∗
         ptsTo (a.futPtr + 0x370#64) .full
           (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 a.kyberPreKeyStorePtr) ∗
         ptsToU64 (a.futPtr + 0x380#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
         ptsToU64 (a.futPtr + 0x388#64) .full (a.ctPtr + 200#64) ∗
         ptsToU8 (a.futPtr + 0x390#64) .full 0#8 ∗
         ptsToUninit (a.futPtr + 0x391#64) 7 ∗
         ptsToU64 (a.futPtr + 0x398#64) .full rT1.x0 ∗
         ptsToU64 (a.futPtr + 0x3a0#64) .full (pl.atomAddr isTrustedIdentityFutVtAtom.id) ∗
         ptsToUninit (a.futPtr + 0x3a8#64) 0x50 ∗
         ptsToUninit (a.futPtr + 0x3f8#64) 0x30 ∗
         ptsToUninit (a.futPtr + 0x428#64) 8 ∗ ptsToUninit (a.futPtr + 0x430#64) 8 ∗
         ptsToUninit (a.futPtr + 0x438#64) 8 ∗ ptsToUninit (a.futPtr + 0x440#64) 8 ∗
         ptsToUninit (a.futPtr + 0x448#64) 8 ∗ ptsToUninit (a.futPtr + 0x450#64) 8 ∗
         ptsToUninit (a.futPtr + 0x458#64) 8 ∗ ptsToUninit (a.futPtr + 0x460#64) 8 ∗
         ptsToUninit (a.futPtr + 0x468#64) 0x20 ∗
         ptsToUninit (a.futPtr + 0x488#64) 8 ∗
         ptsToUninit (a.futPtr + 0x490#64) 8 ∗ ptsToUninit (a.futPtr + 0x498#64) 8 ∗
         ptsToUninit (a.futPtr + 0x4a0#64) 8 ∗ ptsToUninit (a.futPtr + 0x4a8#64) 8 ∗
         ptsToUninit (a.futPtr + 0x4b0#64) 0x41 ∗
         ptsToUninit (a.futPtr + 0x4f1#64) 1 ∗
         ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
         ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
         ptsToUninit rT1.x0 32 ∗ m.Block rT1.x0 32 ∗
         ptsToUninit (rb0.sp - 0xce0#64) 0x90 ∗
         ptsToUninit ((rb0.sp - 0xce0#64) + 0x90#64) 8 ∗
         ptsToUninit ((rb0.sp - 0xce0#64) + 0x98#64) 8 ∗
         ptsToU64 ((rb0.sp - 0xce0#64) + 0xa0#64) .full
           ((word32OfBytesLE (tail39.drop 19) 0).zeroExtend 64) ∗
         ptsTo ((rb0.sp - 0xce0#64) + 0xa8#64) .full
           (leBytes64 (a.futPtr + 0x390#64) ++ leBytes64 a.cxPtr) ∗
         ptsTo ((rb0.sp - 0xce0#64) + 0xb8#64) .full
           (leBytes64 ((word32OfBytesLE (tail39.drop 15) 0).zeroExtend 64) ++
            leBytes64 (word64OfBytesLE (tail39.drop 7) 0)) ∗
         ptsToUninit ((rb0.sp - 0xce0#64) + 0xc8#64) 8 ∗
         ptsToU64 ((rb0.sp - 0xce0#64) + 0xd0#64) .full a.pollSretPtr ∗
         ptsToUninit ((rb0.sp - 0xce0#64) + 0xd8#64) 0x308 ∗
         ptsToU64 ((rb0.sp - 0xce0#64) + 0x3e0#64) .full resultOkNeg2Word ∗
         ptsToU8 ((rb0.sp - 0xce0#64) + 0x3e8#64) .full 1#8 ∗
         ptsToU32 ((rb0.sp - 0xce0#64) + 0x3e9#64) .full (word32OfBytesLE tail39 0) ∗
         ptsToU16 ((rb0.sp - 0xce0#64) + 0x3ed#64) .full (word16OfBytesLE (tail39.drop 4) 0) ∗
         ptsToU8 ((rb0.sp - 0xce0#64) + 0x3ef#64) .full
           ((tail39.drop 6).head (by intro h; have := congrArg List.length h; simp [hl39] at this)) ∗
         ptsToU64 ((rb0.sp - 0xce0#64) + 0x3f0#64) .full (word64OfBytesLE (tail39.drop 7) 0) ∗
         ptsToU32 ((rb0.sp - 0xce0#64) + 0x3f8#64) .full (word32OfBytesLE (tail39.drop 15) 0) ∗
         ptsToU32 ((rb0.sp - 0xce0#64) + 0x3fc#64) .full (word32OfBytesLE (tail39.drop 19) 0) ∗
         ptsToU64 ((rb0.sp - 0xce0#64) + 0x400#64) .full (word64OfBytesLE (tail39.drop 23) 0) ∗
         ptsToU64 ((rb0.sp - 0xce0#64) + 0x408#64) .full (word64OfBytesLE (tail39.drop 31) 0) ∗
         ptsToUninit ((rb0.sp - 0xce0#64) + 0x410#64) 0x860 ∗
         MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
         CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
         IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt ik ∗
         DirOwn m.Block (a.identityStorePtr + 40#64)
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10
           dqIdPeers chIdPeers ∗
         fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap paT saT ∗ Keep) post := by
    intro rD hcsD
    have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
    rw [regs_eq_of_fields rD
      { rD with
        sp := rb0.sp - 0xce0#64, x19 := a.futPtr, x21 := rT1.x0,
        x22 := resultOkNeg2Word, x23 := 1#64,
        x24 := pl.atomAddr isTrustedIdentityFutVtAtom.id,
        x29 := rb0.sp - 0x60#64 }
      (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h21 := hcsD.x21_eq)
      (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq)
      (h29 := hcsD.x29_eq)]
    have hfree_rem : m.freeStackNeed ≤ rem := by omega
    sym_steps
    sym_call (liftWsMdpSymOk wsMdpWin_0638 0x638
      (ptsTo_drop_future_dealloc m rT1.x0 32 paT saT hpl hrt hm))
    sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›
    have hsimdF : SimdV10To15Eq rb0 rF :=
      simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsF)
    rw [ptsTo_quad64_split (a.futPtr + 0x330#64),
      ptsTo_quad64_split (a.futPtr + 0x350#64),
      ptsTo_pair64_split (a.futPtr + 0x370#64),
      ptsTo_pair64_split ((rb0.sp - 0xce0#64) + 0xa8#64),
      ptsTo_pair64_split ((rb0.sp - 0xce0#64) + 0xb8#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps; sym_bind_regs r818
    exit_mdp_to ctx 0x0818#64
    refine reaches_forget_u64s_4 (a.futPtr + 0x2c8#64)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64s_4 (a.futPtr + 0x2e8#64)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64s_4 (a.futPtr + 0x308#64)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x328#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2c8#64) 32 32 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2c8#64) 64 32 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2c8#64) 96 8 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64s_4 (a.futPtr + 0x338#64)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64s_4 (a.futPtr + 0x358#64)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x378#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x380#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x338#64) 32 32 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x338#64) 64 8 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x338#64) 72 8 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x398#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x3a0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x398#64) 8 8 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x398#64) 16 0x50 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64s_4 (a.futPtr + 0x428#64)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64s_4 (a.futPtr + 0x448#64)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x428#64) 32 32 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64s_4 (a.futPtr + 0x490#64)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x488#64) 8 32 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x488#64) 40 0x41 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 0xce0#64) + 0xa0#64) _
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 0xce0#64) + 0xb8#64) _
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 0xce0#64) + 0xc0#64) _
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 0xce0#64) + 0xb8#64) 8 8 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 0xce0#64) + 0xb8#64) 16 8 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 0xce0#64) + 0x3e0#64) _
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u8 ((rb0.sp - 0xce0#64) + 0x3e8#64) _
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 ((rb0.sp - 0xce0#64) + 0x3e9#64) _
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u16 ((rb0.sp - 0xce0#64) + 0x3ed#64) _
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u8 ((rb0.sp - 0xce0#64) + 0x3ef#64) _
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 0xce0#64) + 0x3f0#64) _
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 ((rb0.sp - 0xce0#64) + 0x3f8#64) _
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 ((rb0.sp - 0xce0#64) + 0x3fc#64) _
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 0xce0#64) + 0x400#64) _
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 0xce0#64) + 0x408#64) _
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 0xce0#64) + 0xd8#64) 0x308 8 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 0xce0#64) + 0xd8#64) 0x310 1 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 0xce0#64) + 0xd8#64) 0x311 4 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 0xce0#64) + 0xd8#64) 0x315 2 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 0xce0#64) + 0xd8#64) 0x317 1 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 0xce0#64) + 0xd8#64) 0x318 8 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 0xce0#64) + 0xd8#64) 0x320 4 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 0xce0#64) + 0xd8#64) 0x324 4 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 0xce0#64) + 0xd8#64) 0x328 8 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 0xce0#64) + 0xd8#64) 0x330 8 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 0xce0#64) + 0xd8#64) 0x338 0x860 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre
      (by dsimp only [MdpArgsBlock, ptsToU8, ptsToU64]
          simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
          sep_cancel)
      (hk paT saT r818 (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdF))
  sym_branch hdz
  · sym_bind_regs rD0
    exact Reaches.mono_pre
      (by dsimp only [MdpArgsBlock, ptsToU8, ptsToU16, ptsToU32, ptsToU64]
          simp only [leBytes128_append64]; sep_cancel)
      (hjoinD rD0 cs_of_fields)
  · sym_steps to 0x48; sym_step; sym_bind_regs rCallD
    have hcsPre : CalleeSavedPreserved rPreD rCallD := cs_of_fields
    exact reaches_blr_call (rb := rCallD) (cap := rem)
      (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
        wsMdpWin_0638.id 0x638).atomAddr wsMdpWin_0638.id + 0x4c#64)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok)
      hspF_al rfl (by dsimp [noopRetSpec]; omega)
      (by dsimp only [noopRetSpec]; sep_frame; try exact Entails.rfl)
      fun rD1 hcsD1 =>
        Reaches.mono_pre
          (by dsimp only [noopRetSpec, rCallD, MdpArgsBlock, ptsToU8, ptsToU16, ptsToU32, ptsToU64]
              simp only [leBytes128_append64]; sep_cancel)
          (hjoinD rD1 (CalleeSavedPreserved.trans hcsPre hcsD1))

/-! ## 4. Step 3: `0x0818` through `promote_matching_session = Ok(false)` to `0x0ea8` -/

set_option maxHeartbeats 600000 in
theorem ws_step3_promote_matching {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {abortPre Keep : SepProp} {rb0 r2 : MachineRegs} {rem pa2 sa2 : Nat}
    {dqCt : Dfrac} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))}
    {curr : Option ProtoSessionData}
    {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (ha : MdpFrontArgsValid a)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3296 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem)
    (hpa2 : 200000 + pops.callPhys ≤ pa2) (hsa2 : 64 + pops.callSlots ≤ sa2)
    (hpm_bnd : pops.promoteMatchingBounded [] curr)
    (hpm_false : pops.promoteMatch [] curr pm.messageVersion.toNat
      pm.baseKey.serialize = some (false, [], curr))
    (hver_ne3 : pm.messageVersion ≠ 3#8)
    (hsp2 : r2.sp = rb0.sp - 0xce0#64)
    (hx8 : r2.x8 = a.kyberPreKeyStorePtr) (hx9 : r2.x9 = a.ctPtr)
    (hx10 : r2.x10 = pl.atomAddr kyberPreKeyStoreVtAtom.id)
    (hx11 : r2.x11 = a.preKeyStorePtr) (hx12 : r2.x12 = a.remoteAddrPtr)
    (hx13 : r2.x13 = pl.atomAddr preKeyStoreVtAtom.id)
    (hx14 : r2.x14 = a.localAddrPtr) (hx15 : r2.x15 = a.identityStorePtr)
    (hx16 : r2.x16 = pl.atomAddr identityStoreVtAtom.id)
    (hx19 : r2.x19 = a.futPtr) (hx22 : r2.x22 = a.signedPreKeyStorePtr)
    (hx23 : r2.x23 = a.futPtr + 0xe0#64)
    (hx24 : r2.x24 = pl.atomAddr signedPreKeyStoreVtAtom.id)
    (hx27 : r2.x27 = a.futPtr + 0x4f2#64) (hx28 : r2.x28 = a.cxPtr)
    (hx29 : r2.x29 = rb0.sp - 0x60#64) (hsimd2 : SimdV10To15Eq rb0 r2)
    (hk : ∀ pa3 sa3 (r3 : MachineRegs),
      pa2 - (200000 + pops.callPhys) ≤ pa3 →
      sa2 - (64 + pops.callSlots) ≤ sa3 →
      r3.sp = rb0.sp - 0xce0#64 → r3.x8 = a.ctPtr →
      r3.x19 = a.futPtr → r3.x22 = a.signedPreKeyStorePtr →
      r3.x23 = a.futPtr + 0x398#64 →
      r3.x24 = pl.atomAddr signedPreKeyStoreVtAtom.id →
      r3.x27 = a.futPtr + 0x4f2#64 → r3.x28 = a.cxPtr →
      r3.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r3 →
      let spF := rb0.sp - 0xce0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0ea8#64)
        (ctx ∗ regsOwn r3 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr ∗
         ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
         ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
         ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
         MdpPpiEnv pl a ∗
         ptsToUninit (a.futPtr + 0x398#64) 0x60 ∗
         ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
         ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
         ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
         ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         ptsToUninit spF 0x90 ∗
         ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
         ptsToUninit (spF + 0x98#64) 8 ∗
         ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4f2#64) ∗
         ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x390#64) ∗
         ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
         ptsToUninit (spF + 0xb8#64) 0x18 ∗
         ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
         ptsToUninit (spF + 0xd8#64) 0xb98 ∗
         MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa3 sa3 ∗ Keep) post) :
    let spF := rb0.sp - 0xce0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0818#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr ∗
       ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
       ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
       ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
       ptsToUninit (a.futPtr + 0x2c8#64) 0x68 ∗
       ptsToU64 (a.futPtr + 0x330#64) .full a.remoteAddrPtr ∗
       ptsToUninit (a.futPtr + 0x338#64) 0x50 ∗
       ptsToU64 (a.futPtr + 0x388#64) .full (a.ctPtr + 200#64) ∗
       ptsToU8 (a.futPtr + 0x390#64) .full 0#8 ∗
       ptsToUninit (a.futPtr + 0x391#64) 7 ∗
       ptsToUninit (a.futPtr + 0x398#64) 0x60 ∗
       ptsToUninit (a.futPtr + 0x3f8#64) 0x30 ∗
       ptsToUninit (a.futPtr + 0x428#64) 0x40 ∗
       ptsToUninit (a.futPtr + 0x468#64) 0x20 ∗
       ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
       ptsToUninit (a.futPtr + 0x4f1#64) 1 ∗
       ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
       ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       ptsToUninit spF 0x90 ∗
       ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
       ptsToUninit (spF + 0x98#64) 8 ∗
       ptsToUninit (spF + 0xa0#64) 8 ∗
       ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x390#64) ∗
       ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
       ptsToUninit (spF + 0xb8#64) 0x18 ∗
       ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
       ptsToUninit (spF + 0xd8#64) 0xb98 ∗
       MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa2 sa2 ∗ Keep) post := by
  dsimp only
  set spF := rb0.sp - 0xce0#64
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc70 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3e0_al : (spF + 0x3e0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3e0_16 : (spF + 0x3e0#64).toNat + 16 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h3f8_sp : ptsToUninit (a.futPtr + 0x3f8#64) 0x30 =
      (ptsToUninit (a.futPtr + 0x3f8#64) 8 ∗ ptsToUninit (a.futPtr + 0x400#64) 8 ∗
       ptsToUninit (a.futPtr + 0x408#64) 8 ∗ ptsToUninit (a.futPtr + 0x410#64) 8 ∗
       ptsToUninit (a.futPtr + 0x418#64) 8 ∗ ptsToUninit (a.futPtr + 0x420#64) 8) := by
    rw [split_uninit (a.futPtr + 0x3f8#64) 8 40 48,
      show (a.futPtr + 0x3f8#64) + 8#64 = a.futPtr + 0x400#64 by bv_omega,
      split_uninit (a.futPtr + 0x400#64) 8 32 40,
      show (a.futPtr + 0x400#64) + 8#64 = a.futPtr + 0x408#64 by bv_omega,
      split_uninit (a.futPtr + 0x408#64) 8 24 32,
      show (a.futPtr + 0x408#64) + 8#64 = a.futPtr + 0x410#64 by bv_omega,
      split_uninit (a.futPtr + 0x410#64) 8 16 24,
      show (a.futPtr + 0x410#64) + 8#64 = a.futPtr + 0x418#64 by bv_omega,
      split_uninit (a.futPtr + 0x418#64) 8 8 16,
      show (a.futPtr + 0x418#64) + 8#64 = a.futPtr + 0x420#64 by bv_omega]
  have h468_sp : ptsToUninit (a.futPtr + 0x468#64) 0x20 =
      (ptsToUninit (a.futPtr + 0x468#64) 8 ∗ ptsToUninit (a.futPtr + 0x470#64) 8 ∗
       ptsToUninit (a.futPtr + 0x478#64) 8 ∗ ptsToUninit (a.futPtr + 0x480#64) 8) := by
    rw [split_uninit (a.futPtr + 0x468#64) 8 24 32,
      show (a.futPtr + 0x468#64) + 8#64 = a.futPtr + 0x470#64 by bv_omega,
      split_uninit (a.futPtr + 0x470#64) 8 16 24,
      show (a.futPtr + 0x470#64) + 8#64 = a.futPtr + 0x478#64 by bv_omega,
      split_uninit (a.futPtr + 0x478#64) 8 8 16,
      show (a.futPtr + 0x478#64) + 8#64 = a.futPtr + 0x480#64 by bv_omega]
  have hsp_pm : ptsToUninit (spF + 0xd8#64) 0xb98 =
      (ptsToUninit (spF + 0xd8#64) 0x308 ∗ ptsToUninit (spF + 0x3e0#64) 16 ∗
       ptsToUninit (spF + 0x3f0#64) 0x880) := by
    rw [split_uninit (spF + 0xd8#64) 0x308 0x890 0xb98,
      show (spF + 0xd8#64) + 0x308#64 = spF + 0x3e0#64 by bv_omega,
      split_uninit (spF + 0x3e0#64) 16 0x880 0x890,
      show (spF + 0x3e0#64) + 16#64 = spF + 0x3f0#64 by bv_omega]
  sep_rw [Entails.of_eq h3f8_sp]
  sep_rw [Entails.of_eq h468_sp]
  sep_rw [Entails.of_eq hsp_pm]
  dsimp only [PreKeySignalMessageOwn]
  sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  have hrepack_pm :
      (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt
          pm.message innerAddrs ∗
       LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt
          pm.preKeyId ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block
          (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
       LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block
          (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
       PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
       IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
       ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
       ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
       ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
       ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
      PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
    unfold PreKeySignalMessageOwn
    refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
    rw [pure_eq_emp ⟨hct_248, hpad7Pm⟩, emp_sepConj]
    exact Entails.rfl
  refine reaches_with_wsMdp wsMdpWin_0818 0x818 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode1 hven1 => ?_
  have _ := hcode1
  have hv34 := hven1 wsMdpWin_0818.id 0x34
  have hv54 := hven1 wsMdpWin_0818.id 0x54
  have _ := hv34; have _ := hv54
  rw [regs_eq_of_fields r2
    { r2 with
      sp := spF, x8 := a.kyberPreKeyStorePtr, x9 := a.ctPtr,
      x10 := pl.atomAddr kyberPreKeyStoreVtAtom.id, x11 := a.preKeyStorePtr,
      x12 := a.remoteAddrPtr, x13 := pl.atomAddr preKeyStoreVtAtom.id,
      x14 := a.localAddrPtr, x15 := a.identityStorePtr,
      x16 := pl.atomAddr identityStoreVtAtom.id, x19 := a.futPtr,
      x22 := a.signedPreKeyStorePtr, x23 := a.futPtr + 0xe0#64,
      x24 := pl.atomAddr signedPreKeyStoreVtAtom.id,
      x27 := a.futPtr + 0x4f2#64, x28 := a.cxPtr,
      x29 := rb0.sp - 0x60#64 }
    (hsp := hsp2) (h8 := hx8) (h9 := hx9) (h10 := hx10) (h11 := hx11)
    (h12 := hx12) (h13 := hx13) (h14 := hx14) (h15 := hx15) (h16 := hx16)
    (h19 := hx19) (h22 := hx22) (h23 := hx23) (h24 := hx24)
    (h27 := hx27) (h28 := hx28) (h29 := hx29)]
  have hpa33 : mallocPhysCost 33 ≤ pa2 :=
    Nat.le_trans (by decide : mallocPhysCost 33 ≤ 200000) (by omega)
  have hsa33 : mallocSlotsCost 33 ≤ sa2 :=
    Nat.le_trans (by decide : mallocSlotsCost 33 ≤ 64) (by omega)
  have hst33 : 32 + m.mallocStackNeed ≤ rem := by omega
  sym_steps
  sym_call (liftWsMdpSymOk wsMdpWin_0818 0x818
    (hp.public_key_serialize_ok (a.ctPtr + 168#64) dqCt pm.baseKey pa2 sa2))
  sym_bind_regs rSer; have hcsSer := ‹CalleeSavedPreserved _ _›
  have hsimdSer : SimdV10To15Eq rb0 rSer :=
    simdV10To15Eq_upd (simdV10To15Eq_step hsimd2 hcsSer)
  dsimp only [BoxSliceRegsOwn]
  sym_open_inv as ⟨hbk_lt63, hbk_ne, hbk_lt, hbk_len_reg⟩
  have hser33 : pm.baseKey.serialize.length = 33 := by
    simp [CryptoGames.LibsignalSession.PublicKey.serialize]
  rw [hser33] at hbk_len_reg
  simp only [hser33, show ¬(33 = 0) by decide, ↓reduceIte]
  have hbk_ne0 : (33#64 : BitVec 64) ≠ 0#64 := by decide
  rw [regs_eq_of_fields rSer { rSer with x1 := 33#64 } (h1 := hbk_len_reg)]
  sym_steps
  have hw1_ver : ((pm.messageVersion.zeroExtend 64).truncate 32).zeroExtend 64 =
      BitVec.ofNat 64 pm.messageVersion.toNat := by
    apply BitVec.eq_of_toNat_eq
    have hlt : pm.messageVersion.toNat < 256 := pm.messageVersion.isLt
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : pm.messageVersion.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : pm.messageVersion.toNat < 2 ^ 32)]
  have hver_lt63 : pm.messageVersion.toNat < 2 ^ 63 :=
    Nat.lt_trans pm.messageVersion.isLt (by decide)
  have hbk_lt63 : pm.baseKey.serialize.length < 2 ^ 63 := by rw [hser33]; decide
  have hmc33 : mallocPhysCost 33 ≤ 200000 ∧ mallocSlotsCost 33 ≤ 64 := by decide
  have hpa_pm : pops.callPhys ≤ pa2 - mallocPhysCost 33 := by omega
  have hsa_pm : pops.callSlots ≤ sa2 - mallocSlotsCost 33 := by omega
  have hst_pm : pops.callStack ≤ rem := by omega
  have hrec_ne : a.futPtr + 0xe0#64 ≠ 0#64 := by bv_omega
  have hrec_al : (a.futPtr + 0xe0#64).toNat % 8 = 0 := by
    have := ha.2.2.2.2.1; bv_omega
  have hx3_ser : (33#64 : BitVec 64) = BitVec.ofNat 64 pm.baseKey.serialize.length := by
    rw [hser33]
  sym_call (liftWsMdpSymOk wsMdpWin_0818 0x818
    (hp.session_record_promote_matching_ok (spF + 0x3e0#64) (a.futPtr + 0xe0#64)
      rSer.x0 .full [] curr pm.messageVersion.toNat pm.baseKey.serialize
      (pa2 - mallocPhysCost 33) (sa2 - mallocSlotsCost 33)))
  sym_bind_regs rPm; have hcsPm := ‹CalleeSavedPreserved _ _›
  have hsimdPm : SimdV10To15Eq rb0 rPm :=
    simdV10To15Eq_upd (simdV10To15Eq_step hsimdSer hcsPm)
  sym_open_inv as ⟨paP, saP, hpaP, hsaP⟩
  rw [hpm_false]
  dsimp only [PromoteMatchingResultOwn, Bool.false_eq_true, ↓reduceIte]
  sym_open_inv as ⟨pad7M, _, hpad7M⟩
  refine reaches_forget_ptsTo_len rSer.x0 (bs := pm.baseKey.serialize) 33 hser33
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps; sym_bind_regs r8c4
  exit_mdp_to ctx 0x08c4#64
  refine reaches_with_wsMdp wsMdpWin_08c4 0x8c4 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode2 _ => ?_
  have _ := hcode2
  sym_steps; sym_bind_regs r9b8
  exit_mdp_to ctx 0x09b8#64
  refine reaches_with_wsMdp wsMdpWin_09b8 0x9b8 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode3 hven3 => ?_
  have _ := hcode3
  have hv14 := hven3 wsMdpWin_09b8.id 0x14
  have _ := hv14
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  sym_steps
  sym_call (liftWsMdpSymOk wsMdpWin_09b8 0x9b8
    (ptsTo_drop_future_dealloc m rSer.x0 33 paP saP hpl hrt hm))
  sym_bind_regs rD; have hcsD := ‹CalleeSavedPreserved _ _›
  have hsimdD : SimdV10To15Eq rb0 rD :=
    simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_upd hsimdPm)) hcsD)
  sym_steps; sym_branch hv3
  · sym_bind_regs rEa8
    exit_mdp_to ctx 0x0ea8#64
    refine reaches_apply_sub hrepack_pm
      (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x3e0#64) 0#64 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u8 ((spF + 0x3e0#64) + 8#64) 0#8 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len ((spF + 0x3e0#64) + 9#64) 7 hpad7M
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x3e0#64) 8 1 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x3e0#64) 9 7 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xd8#64) 0x308 16 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xd8#64) 0x318 0x880 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre
      (by dsimp only [MdpPpiEnv, ptsToU8, ptsToU64, spF]; sep_cancel)
      (hk paP saP rEa8 (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (simdV10To15Eq_upd hsimdD))
  · exfalso
    apply hver_ne3
    have hz : BitVec.zeroExtend 32 pm.messageVersion = 3#32 := bne_eq_false_iff_eq.mp hv3
    apply BitVec.eq_of_toNat_eq
    have ht := congrArg BitVec.toNat hz
    have hlt32 : pm.messageVersion.toNat < 2 ^ 32 := by have := pm.messageVersion.isLt; omega
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt32, BitVec.toNat_ofNat] at ht
    exact ht

/-! ## 5. Composed Stage A Part 1 (`0x0000 -> 0x0ea8`) -/

theorem ws_mdp_front1 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 : MachineRegs} {rem pa0 sa0 : Nat}
    {dqCt dqR dqIdPeers dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chSess chIdPeers : DirChanges}
    {curr : Option ProtoSessionData} {peerOpt : Option IdentityKey}
    {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hx0 : rb0.x0 = a.pollSretPtr) (hx1 : rb0.x1 = a.futPtr)
    (hx2 : rb0.x2 = a.cxPtr)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack + pops.callStack ≤ rem)
    (hrn_len : rName.length ≤ 8180)
    (hv_sess : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hbs_deser : ∀ bs, dirGetOpt entries sessionsDirBytes chSess
      (addressTextBytes rName rDev) = some bs → bs ≠ [] → sops.sessDeserBounded bs)
    (hload_some : evalLoadSession sops.sessDec entries chSess rName rDev =
      some (some ([], curr)))
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (htrusted : peerTrustedBool peerOpt pm.identityKey = true)
    (hpm_bnd : pops.promoteMatchingBounded [] curr)
    (hpm_false : pops.promoteMatch [] curr pm.messageVersion.toNat
      pm.baseKey.serialize = some (false, [], curr))
    (hver_ne3 : pm.messageVersion ≠ 3#8)
    (hpa0 : 600000 + sops.sessPollPhys + sops.pollPhys + pops.callPhys ≤ pa0)
    (hsa0 : 192 + sops.sessPollSlots + sops.pollSlots + pops.callSlots ≤ sa0)
    (hk : 3296 ≤ rb0.sp.toNat → ∀ pa3 sa3 (r3 : MachineRegs),
      pa0 - (600000 + sops.sessPollPhys + sops.pollPhys + pops.callPhys) ≤ pa3 →
      sa0 - (192 + sops.sessPollSlots + sops.pollSlots + pops.callSlots) ≤ sa3 →
      r3.sp = rb0.sp - 0xce0#64 → r3.x8 = a.ctPtr →
      r3.x19 = a.futPtr → r3.x22 = a.signedPreKeyStorePtr →
      r3.x23 = a.futPtr + 0x398#64 →
      r3.x24 = pl.atomAddr signedPreKeyStoreVtAtom.id →
      r3.x27 = a.futPtr + 0x4f2#64 → r3.x28 = a.cxPtr →
      r3.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r3 →
      let spF := rb0.sp - 0xce0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0ea8#64)
        (ctx ∗ regsOwn r3 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr ∗
         ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
         ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
         ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
         MdpPpiEnv pl a ∗
         ptsToUninit (a.futPtr + 0x398#64) 0x60 ∗
         ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
         ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
         ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
         ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         ptsToUninit spF 0x90 ∗
         ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
         ptsToUninit (spF + 0x98#64) 8 ∗
         ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4f2#64) ∗
         ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x390#64) ∗
         ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
         ptsToUninit (spF + 0xb8#64) 0x18 ∗
         ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
         ptsToUninit (spF + 0xd8#64) 0xb98 ∗
         MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
         CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
         DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8
           .full chSess ∗
         DirOwn m.Block (a.identityStorePtr + 40#64)
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10
           dqIdPeers chIdPeers ∗
         fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa3 sa3 ∗ Keep) post) :
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (rem + 3296) ∗
       ptsToUninit a.pollSretPtr 48 ∗ MdpArgsBlock pl a.futPtr a ∗
       ptsToUninit (a.futPtr + 0x70#64) 0x250 ∗
       ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗
       ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
       DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8
         .full chSess ∗
       DirOwn m.Block (a.identityStorePtr + 40#64)
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10
         dqIdPeers chIdPeers ∗
       fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa0 sa0 ∗ Keep) post := by
  refine Reaches.mono_pre (by sep_perm)
    (ws_step1_load_some (rem := rem) (pa0 := pa0) (sa0 := sa0) (dqR := dqR) (dqFs := dqFs)
      (Keep :=
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10
          dqIdPeers chIdPeers ∗ Keep)
      m a hpl hven hctx hvt hrt hm hs ha hsp0 hx0 hx1 hx2 (by omega) hrn_len
      hv_sess hbs_deser hload_some (by omega) (by omega)
      fun hf_le paL saL wHead w1 tail352 r1 hpaL hsaL htl352 hsp1 hx19_1 hx21_1
        hx23_1 hx25_1 hx26_1 _ hx28_1 hx29_1 hsimd1 => ?_)
  dsimp only [PreKeySignalMessageOwn]
  sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  have hrepack_pm :
      (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt
          pm.message innerAddrs ∗
       LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt
          pm.preKeyId ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block
          (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
       LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block
          (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
       PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
       IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
       ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
       ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
       ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
       ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
      PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
    unfold PreKeySignalMessageOwn
    refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
    rw [pure_eq_emp ⟨hct_248, hpad7Pm⟩, emp_sepConj]
    exact Entails.rfl
  refine Reaches.mono_pre (by sep_perm)
    (ws_step2_is_trusted (rem := rem) (pa1 := paL) (sa1 := saL)
      (curr := curr) (rDev := rDev)
      (dqCt := dqCt) (dqR := dqR) (dqIdPeers := dqIdPeers) (dqFs := dqFs)
      (Keep :=
        LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt
        pm.message innerAddrs ∗
      LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt
        pm.preKeyId ∗
      LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block
        (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
      LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block
        (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
      PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
      ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
      ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
      ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
      ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm ∗
      DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ Keep)
      m a hpl hven hctx hvt hrt hm hs ha hsp0 hf_le (by omega) htl352 hrn_len
      hv_peers hpeer htrusted (by omega) (by omega) hsp1 hx19_1 hx21_1 hx23_1
      hx25_1 hx26_1 hx28_1 hx29_1 hsimd1
      fun pa2 sa2 r2 hpa2 hsa2 hsp2 hx8 hx9 hx10 hx11 hx12 hx13 hx14 hx15 hx16
        hx19_2 hx22 hx23_2 hx24 hx27 hx28_2 hx29_2 hsimd2 => ?_)
  refine reaches_apply_sub hrepack_pm (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by sep_perm)
    (ws_step3_promote_matching (rem := rem) (pa2 := pa2) (sa2 := sa2) (dqCt := dqCt)
      (innerAddrs := innerAddrs)
      (Keep :=
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
      DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
      DirOwn m.Block (a.identityStorePtr + 40#64)
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10
        dqIdPeers chIdPeers ∗
      fdCredit 1 ∗ fsEntries dqFs entries ∗ Keep)
      m a hpl hven hctx hrt hm hp ha hsp0 hf_le (by omega) (by omega) (by omega)
      hpm_bnd hpm_false hver_ne3 hsp2 hx8 hx9 hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx19_2
      hx22 hx23_2 hx24 hx27 hx28_2 hx29_2 hsimd2
      fun pa3 sa3 r3 hpa3 hsa3 hsp3 hx8_3 hx19_3 hx22_3 hx23_3 hx24_3 hx27_3 hx28_3
        hx29_3 hsimd3 => ?_)
  exact Reaches.mono_pre (by sep_perm)
    (hk hf_le pa3 sa3 r3 (by omega) (by omega) hsp3 hx8_3 hx19_3 hx22_3 hx23_3 hx24_3
      hx27_3 hx28_3 hx29_3 hsimd3)

end BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey1
