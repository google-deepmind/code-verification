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

/-!
# `Natural/Bug33` `message_decrypt_prekey` Stage A Part 1 (`Bug33DecryptPrekey1`)

Verifies `Bug33`'s `message_decrypt_prekey<Coins>` closure from entry `+0x0000`
through `load_session = Ok(None)`, `is_trusted_identity = Ok(true)`, and
`promote_matching_session = Ok(false)` (`pm.messageVersion ≠ 3#8`) to `+0x0ddc`
(`get_signed_pre_key`).
-/

@[expose] public section

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

namespace BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec CalleeSavedPreserved Dfrac Entails MachineRegs Reaches
  SepPersistent SepProp StackBelow emp fdCredit fsEntries ptsTo ptsToU8
  ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToUninit_add
  pure_sepConj_elim_left pure_sepConj_intro_left regsOwn sepConj_assoc
  sepConj_comm sepConj_elim_left sepConj_elim_right sepConj_emp sepConj_mono
  sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro
  emp_sepConj
)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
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
  libsignal_cli_handshake_cst16_off20Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimePlacement)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  IdentityKeyAt OptSessionStructureOwn ProtoSessionData PublicKeyAt
  RustVecU8Own RustVecVecU8Own SessionRecordRawOwn resultOkNeg2Word
  vecNoneNicheWord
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
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  exit_mdpSub
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpArgsBlock MdpFrontArgs MdpFrontArgsValid cs_of_fields neg1_add1_ne_zero
  neg2_add2_ne_zero neg3_add3_ne_zero peerTrustedBool reaches_bupd_sub
  reaches_forget_argsBlock reaches_forget_u64s_4 reaches_pers_extract
  reaches_with_fut_vt regs_eq_of_fields simdV10To15Eq_upd split_tail40_for_exit
  split_tail40_words5 split_u64_1_4_2_1 split_uninit split_ptsTo_word32
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (
  reaches_forget_u16 reaches_forget_u32 split_ptsTo_word16
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (ptsToU64_pair_eq pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  dealloc_no_refund_in_rt_ctx freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  reaches_blr_call reaches_materialize_uninit reaches_ptsTo_lt_pow64
  split_ptsTo_word64
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  ptsToU128_pair_eq reaches_apply_sub readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomAddr shiftAtomPl shiftAtomPl_atomAddr_ne
)
open BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer (
  liftSubAtomOk liftSubSymOk
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyAtoms (
  Bug33DecryptPrekeyCtx bug33MdpWin_0000 bug33MdpWin_007c bug33MdpWin_0164
  bug33MdpWin_03d4 bug33MdpWin_048c bug33MdpWin_0724 bug33MdpWin_07d8
  bug33MdpWin_08ec
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyBase (
  bug33_ctx_cst16_20 bug33_memcpy_uninit_ok reaches_with_bug33Mdp
  vt_slot_is_trusted_id_of_vt vt_slot_load_session_of_vt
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

/-! ## 1. `Bug33` Future Environment Layout & Shared Helpers -/

@[local simp] theorem leBytes128_word128_pair64 (x y : BitVec 64) :
    leBytes128 (word128OfBytesLE (leBytes64 x ++ leBytes64 y) 0) =
      leBytes64 x ++ leBytes64 y := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
    List.take_of_length_le (by simp)]

@[local simp] theorem readSlice32_leBytes64_quad (a b c d : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 0 32 =
      leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d) := by
  unfold AtomSep.Pure.readSlice leBytes64; rfl

@[local simp] theorem word128_quad64_0 (a b c d : BitVec 64) :
    word128OfBytesLE (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 0 =
      word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 := by
  have h : leBytes128 (word128OfBytesLE
      (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 0) =
      leBytes64 a ++ leBytes64 b := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128, leBytes128_word128_pair64] using
    congrArg (fun bs => word128OfBytesLE bs 0) h

@[local simp] theorem word128_quad64_16 (a b c d : BitVec 64) :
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

@[local simp] theorem word128_quad64_0_r (a b c d : BitVec 64) :
    word128OfBytesLE (leBytes64 a ++ (leBytes64 b ++ (leBytes64 c ++ leBytes64 d))) 0 =
      word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 := by
  simpa only [List.append_assoc] using word128_quad64_0 a b c d

@[local simp] theorem word128_quad64_16_r (a b c d : BitVec 64) :
    word128OfBytesLE (leBytes64 a ++ (leBytes64 b ++ (leBytes64 c ++ leBytes64 d))) 16 =
      word128OfBytesLE (leBytes64 c ++ leBytes64 d) 0 := by
  simpa only [List.append_assoc] using word128_quad64_16 a b c d

@[local simp] theorem truncate64_append64 (b a : BitVec 64) :
    (b ++ a).truncate 64 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]; simp [hi]

@[local simp] theorem leBytes128_append64 (b a : BitVec 64) :
    leBytes128 (b ++ a) = leBytes64 a ++ leBytes64 b := by
  have h : word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = b ++ a := by simp
  rw [← h, leBytes128_word128_pair64]

@[local simp] theorem word128_pair64_trunc64 (a b : BitVec 64) :
    (word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0).truncate 64 = a := by simp

theorem ptsTo_pair64_split (p x y : BitVec 64) :
    ptsTo p .full (leBytes64 x ++ leBytes64 y) =
      (ptsToU64 p .full x ∗ ptsToU64 (p + 8#64) .full y) :=
  (ptsToU64_pair_eq p x y).symm

theorem ptsTo_quad64_split (p a b c d : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b ∗
       ptsToU64 (p + 16#64) .full c ∗ ptsToU64 (p + 24#64) .full d) := by
  rw [ptsTo_append (addr := p) (by simp),
    show (leBytes64 a ++ leBytes64 b).length = 16 from rfl,
    show p + BitVec.ofNat 64 16 = p + 16#64 from rfl,
    ptsTo_pair64_split p a b, ptsTo_pair64_split (p + 16#64) c d,
    show (p + 16#64) + 8#64 = p + 24#64 by bv_omega]
  simp only [sepConj_assoc]

theorem reaches_forget_u128 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) (v : BitVec 128) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToU128 p .full v ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 16 ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_forget_ptsTo_len p 16 rfl (by dsimp only [ptsToU128] at hperm; exact hperm) hk

/-- `process_prekey_impl` saved pointer block inside `Bug33`'s `0x7b8`-byte
future (`+0x2a8..+0x488`), shifted `-0x20` from clean `MdpPpiEnv`. -/
def Bug33PpiEnv (pl : LinkPlacement) (a : MdpFrontArgs) : SepProp :=
  ptsToUninit (a.futPtr + 0x2a8#64) 0x68 ∗
  ptsToU64 (a.futPtr + 0x310#64) .full a.remoteAddrPtr ∗
  ptsToUninit (a.futPtr + 0x318#64) 0x50 ∗
  ptsToU64 (a.futPtr + 0x368#64) .full (a.ctPtr + 200#64) ∗
  ptsToU8 (a.futPtr + 0x370#64) .full 0#8 ∗
  ptsToUninit (a.futPtr + 0x371#64) 7 ∗
  ptsToU64 (a.futPtr + 0x3d8#64) .full a.kyberPreKeyStorePtr ∗
  ptsToU64 (a.futPtr + 0x3e0#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
  ptsToU64 (a.futPtr + 0x3e8#64) .full a.preKeyStorePtr ∗
  ptsToU64 (a.futPtr + 0x3f0#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
  ptsToU64 (a.futPtr + 0x3f8#64) .full a.identityStorePtr ∗
  ptsToU64 (a.futPtr + 0x400#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
  ptsToUninit (a.futPtr + 0x408#64) 0x40 ∗
  ptsToU64 (a.futPtr + 0x448#64) .full a.ctPtr ∗
  ptsToU64 (a.futPtr + 0x450#64) .full a.remoteAddrPtr ∗
  ptsToU64 (a.futPtr + 0x458#64) .full a.localAddrPtr ∗
  ptsToU64 (a.futPtr + 0x460#64) .full (a.futPtr + 0xe0#64)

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

theorem liftBug33MdpSymOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {sym : String} {spec : AbiSpec}
    (subAtom : CodeAtom) (startOff : Nat)
    (hok : AbiCallOk onExit (pl.symAddr sym) ctx spec) :
    AbiCallOk onExit
      ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff).symAddr sym)
      (CodeAtomLoaded subAtom
        (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff) ∗ ctx) spec :=
  liftSubSymOk (parentId := messageDecryptPrekeyClosureAtom.id) subAtom startOff hok

theorem liftBug33MdpAtomOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {tgtId : AtomSep.ObjLink.AtomId} {spec : AbiSpec}
    (subAtom : CodeAtom) (startOff : Nat)
    (hne : tgtId ≠ subAtom.id)
    (hok : AbiCallOk onExit (pl.atomAddr tgtId) ctx spec) :
    AbiCallOk onExit
      ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff).atomAddr tgtId)
      (CodeAtomLoaded subAtom
        (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff) ∗ ctx) spec :=
  liftSubAtomOk (parentId := messageDecryptPrekeyClosureAtom.id) subAtom startOff hok hne

private theorem word64_cons_trunc8 (b : BitVec 8) (tl : List (BitVec 8))
    (h : 7 ≤ tl.length) :
    (word64OfBytesLE (b :: tl) 0).truncate 8 = b := by
  have h8 : leBytes64 (word64OfBytesLE (b :: tl) 0) = b :: tl.take 7 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp; omega), List.drop_zero]
    rfl
  have h0 := congrArg List.head? h8
  simp [leBytes64] at h0
  exact h0

theorem ptsTo_drop_future_dealloc {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (futPtr : BitVec 64) (sz pa sa : Nat)
    (hpl : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc")
      ctx (LibsignalBinary.Proofs.Cli.RatchetDrop1.freeBlockNoRefundSpec
        m.Heap m.Block futPtr sz pa sa m.freeStackNeed) :=
  dealloc_no_refund_in_rt_ctx m futPtr sz pa sa hpl hrt hm

/-! ## 2. Step 1: Entry `+0x0000` through `load_session = Ok(None)` to `+0x048c` -/

set_option maxHeartbeats 400000 in
theorem bug33_step1_load_none {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 : MachineRegs} {rem pa0 sa0 : Nat}
    {dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chSess : DirChanges}
    {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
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
    (hload_none : evalLoadSession sops.sessDec entries chSess rName rDev =
      some none)
    (hpa0 : 200000 + sops.sessPollPhys ≤ pa0)
    (hsa0 : 64 + sops.sessPollSlots ≤ sa0)
    (hk : 3280 ≤ rb0.sp.toNat → ∀ paL saL (r1 : MachineRegs),
      pa0 - (200000 + sops.sessPollPhys) ≤ paL →
      sa0 - (64 + sops.sessPollSlots) ≤ saL →
      r1.sp = rb0.sp - 0xcd0#64 →
      r1.x19 = a.futPtr → r1.x21 = a.futPtr + 0xe0#64 →
      r1.x24 = a.cxPtr → r1.x26 = (rb0.sp - 0xcd0#64) + 0x230#64 →
      r1.x27 = a.pollSretPtr → r1.x28 = (rb0.sp - 0xcd0#64) + 0x360#64 →
      r1.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r1 →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x048c#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         ptsToUninit (a.futPtr + 0xe0#64) 0x170 ∗
         ptsToUninit (a.futPtr + 0x250#64) 0x54 ∗
         ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗
         ptsToUninit (a.futPtr + 0x2a5#64) 0x513 ∗
         ptsToUninit spF 0xc60 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
         CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
         DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8
           .full chSess ∗
         fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap paL saL ∗ Keep) post) :
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (rem + 3280) ∗
       ptsToUninit a.pollSretPtr 48 ∗ MdpArgsBlock pl a.futPtr a ∗
       ptsToUninit (a.futPtr + 0x70#64) 0x234 ∗
       ptsToU8 (a.futPtr + 0x2a4#64) .full 0#8 ∗
       ptsToUninit (a.futPtr + 0x2a5#64) 0x513 ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
       DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8
         .full chSess ∗
       fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa0 sa0 ∗ Keep) post := by
  apply Reaches.assert_pure (φ := 3280 ≤ rb0.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame)
  intro hf_le
  let spF := rb0.sp - 0xcd0#64
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_al : (spF + 0x3d0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_368 : (spF + 0x3d0#64).toNat + 368 ≤ 2 ^ 64 := by
    dsimp only [spF]; bv_omega
  have hpa24 : mallocPhysCost 24 ≤ pa0 :=
    Nat.le_trans (by decide : mallocPhysCost 24 ≤ 132608) (by omega)
  have hsa24 : mallocSlotsCost 24 ≤ sa0 :=
    Nat.le_trans (by decide : mallocSlotsCost 24 ≤ 32) (by omega)
  have h70_sp : ptsToUninit (a.futPtr + 0x70#64) 0x234 =
      (ptsToUninit (a.futPtr + 0x70#64) 32 ∗
       ptsToUninit (a.futPtr + 0x90#64) 32 ∗
       ptsToUninit (a.futPtr + 0xb0#64) 32 ∗
       ptsToUninit (a.futPtr + 0xd0#64) 16 ∗
       ptsToUninit (a.futPtr + 0xe0#64) 0x170 ∗
       ptsToUninit (a.futPtr + 0x250#64) 0x54) := by
    rw [split_uninit (a.futPtr + 0x70#64) 32 0x214 0x234,
      show (a.futPtr + 0x70#64) + 32#64 = a.futPtr + 0x90#64 by bv_omega,
      split_uninit (a.futPtr + 0x90#64) 32 0x1f4 0x214,
      show (a.futPtr + 0x90#64) + 32#64 = a.futPtr + 0xb0#64 by bv_omega,
      split_uninit (a.futPtr + 0xb0#64) 32 0x1d4 0x1f4,
      show (a.futPtr + 0xb0#64) + 32#64 = a.futPtr + 0xd0#64 by bv_omega,
      split_uninit (a.futPtr + 0xd0#64) 16 0x1c4 0x1d4,
      show (a.futPtr + 0xd0#64) + 16#64 = a.futPtr + 0xe0#64 by bv_omega,
      split_uninit (a.futPtr + 0xe0#64) 0x170 0x54 0x1c4,
      show (a.futPtr + 0xe0#64) + 0x170#64 = a.futPtr + 0x250#64 by bv_omega]
  have h2a5_sp : ptsToUninit (a.futPtr + 0x2a5#64) 0x513 =
      (ptsToUninit (a.futPtr + 0x2a5#64) 3 ∗
       ptsToUninit (a.futPtr + 0x2a8#64) 8 ∗
       ptsToUninit (a.futPtr + 0x2b0#64) 8 ∗
       ptsToUninit (a.futPtr + 0x2b8#64) 0x500) := by
    rw [split_uninit (a.futPtr + 0x2a5#64) 3 0x510 0x513,
      show (a.futPtr + 0x2a5#64) + 3#64 = a.futPtr + 0x2a8#64 by bv_omega,
      split_uninit (a.futPtr + 0x2a8#64) 8 0x508 0x510,
      show (a.futPtr + 0x2a8#64) + 8#64 = a.futPtr + 0x2b0#64 by bv_omega,
      split_uninit (a.futPtr + 0x2b0#64) 8 0x500 0x508,
      show (a.futPtr + 0x2b0#64) + 8#64 = a.futPtr + 0x2b8#64 by bv_omega]
  sep_rw [Entails.of_eq h70_sp]
  sep_rw [Entails.of_eq h2a5_sp]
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
  refine reaches_with_bug33Mdp bug33MdpWin_0000 0 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields rb0
    { rb0 with x0 := a.pollSretPtr, x1 := a.futPtr, x2 := a.cxPtr }
    (h0 := hx0) (h1 := hx1) (h2 := hx2)]
  (conv => arg 3; simp only [show rem + 3280 = 3280 + rem by omega])
  sym_stack_alloc 3280
  sym_steps to 0x28
  rw [show (rb0.sp - 112#64) - 3168#64 = spF by dsimp only [spF]; bv_omega]
  refine reaches_forget_u64 spF 0#64
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 8 3160 (by decide)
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
  sym_steps; sym_bind_regs rA8
  have hsimdA8 : SimdV10To15Eq rb0 rA8 := simdV10To15Eq_upd (simdV10To15Eq_refl rb0)
  exit_mdp_to ctx 0x00a8#64
  refine reaches_pers_extract (vt_slot_load_session_of_vt hvt) (hk := ?_)
  refine reaches_with_fut_vt hs.vt_load_session (hk := ?_)
  dsimp only
  refine reaches_with_bug33Mdp bug33MdpWin_007c 0x7c 0x2c hven hctx (by decide) rfl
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
  sym_steps to 0x48
  sep_rw [Entails.of_eq hq00.symm]
  sep_rw [Entails.of_eq hq20]; sep_rw [Entails.of_eq hq40]
  sym_steps to 0x5c
  simp only [truncate64_append64]
  sym_steps to 0x60; sym_step; sym_bind_regs rCallL
  sep_rw [Entails.of_eq hq20.symm]; sep_rw [Entails.of_eq hq40.symm]
  sep_rw [Entails.of_eq hp60.symm]
  have hsimdCL : SimdV10To15Eq rb0 rCallL := simdV10To15Eq_upd hsimdA8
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
  refine reaches_forget_u8 (a.futPtr + 0x2a4#64) 0#8
    (by sep_frame; exact Entails.rfl) ?_
  have hsp_ls : ptsToUninit spF 0xc60 =
      (ptsToUninit spF 0xf8 ∗ ptsToUninit (spF + 0xf8#64) 0x138 ∗
       ptsToUninit (spF + 0x230#64) 32 ∗ ptsToUninit (spF + 0x250#64) 4 ∗
       ptsToUninit (spF + 0x254#64) 0x17c ∗ ptsToUninit (spF + 0x3d0#64) 368 ∗
       ptsToUninit (spF + 0x540#64) 0x720) := by
    rw [split_uninit spF 0xf8 0xb68 0xc60,
      split_uninit (spF + 0xf8#64) 0x138 0xa30 0xb68,
      show (spF + 0xf8#64) + 0x138#64 = spF + 0x230#64 by bv_omega,
      split_uninit (spF + 0x230#64) 32 0xa10 0xa30,
      show (spF + 0x230#64) + 32#64 = spF + 0x250#64 by bv_omega,
      split_uninit (spF + 0x250#64) 4 0xa0c 0xa10,
      show (spF + 0x250#64) + 4#64 = spF + 0x254#64 by bv_omega,
      split_uninit (spF + 0x254#64) 0x17c 0x890 0xa0c,
      show (spF + 0x254#64) + 0x17c#64 = spF + 0x3d0#64 by bv_omega,
      split_uninit (spF + 0x3d0#64) 368 0x720 0x890,
      show (spF + 0x3d0#64) + 0x170#64 = spF + 0x540#64 by bv_omega]
  sep_rw [Entails.of_eq hsp_ls]
  refine reaches_blr_call (rb := rCallL) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      bug33MdpWin_007c.id 0x7c).atomAddr bug33MdpWin_007c.id + 0x64#64)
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
      x24 := a.cxPtr, x26 := spF + 0x230#64, x27 := a.pollSretPtr,
      x28 := spF + 0x360#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsL1.sp_eq) (h1 := hvt_l1) (h19 := hcsL1.x19_eq)
    (h24 := hcsL1.x24_eq) (h26 := hcsL1.x26_eq) (h27 := hcsL1.x27_eq)
    (h28 := hcsL1.x28_eq) (h29 := hcsL1.x29_eq.trans hx29_init)]
  sym_steps to 0x7c; sym_step; sym_bind_regs rPollL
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
      bug33MdpWin_007c.id 0x7c).atomAddr bug33MdpWin_007c.id + 0x80#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.poll_load_session_ok (spF + 0x3d0#64) rL1.x0 a.sessionStorePtr
        a.remoteAddrPtr .full dqR dqFs entries chSess rName rDev
        (pa0 - mallocPhysCost 24) (sa0 - mallocSlotsCost 24)))
    hspF_al rfl (by dsimp [loadSessionPollSpec]; omega)
    (by dsimp only [loadSessionPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3d0_al, h3d0_368, hrn_len, hv_sess,
          hbs_deser, hpaPL, hsaPL⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rL2 hcsL2 => ?_
  dsimp only [loadSessionPollSpec, CliAddressRef]
  sym_open_inv as ⟨paL, saL, hpaL, hsaL, _⟩
  have hsimdL2 : SimdV10To15Eq rb0 rL2 := simdV10To15Eq_step hsimdL1 hcsL2
  refine reaches_apply_sub hrepack_addr (by sep_frame; try exact Entails.rfl) ?_
  rw [hload_none]
  dsimp only [LoadSessionPollResultOwn]
  sym_open_inv as ⟨tail360, _, ht360⟩
  have h360_sp := split_360_8_40_312 ((spF + 0x3d0#64) + 8#64) ht360
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h360_sp
  sep_rw [Entails.of_eq h360_sp]
  rw [regs_eq_of_fields rL2
    { rL2 with
      sp := spF, x19 := a.futPtr, x21 := spF + 0x3d0#64, x24 := a.cxPtr,
      x26 := spF + 0x230#64, x27 := a.pollSretPtr, x28 := spF + 0x360#64,
      x29 := rb0.sp - 0x60#64 }
    (hsp := hcsL2.sp_eq) (h19 := hcsL2.x19_eq) (h21 := hcsL2.x21_eq)
    (h24 := hcsL2.x24_eq) (h26 := hcsL2.x26_eq) (h27 := hcsL2.x27_eq)
    (h28 := hcsL2.x28_eq) (h29 := hcsL2.x29_eq)]
  dsimp only [spF]; sym_steps; sym_bind_regs rP0
  have hsimdP0 : SimdV10To15Eq rb0 rP0 := simdV10To15Eq_upd hsimdL2
  exit_mdp_to ctx 0x0164#64
  let t40 := (tail360.drop 8).take 40
  let t312 := tail360.drop 48
  have hl40 : t40.length = 40 := by simp [t40, ht360]
  have hl312 : t312.length = 312 := by simp [t312, ht360]
  have ht40_sp := split_tail40_for_exit ((rb0.sp - 0xcd0#64) + 0x3e0#64) hl40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht40_sp
  sep_rw [Entails.of_eq ht40_sp]
  have hraw := LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.boxedFut24Addr_to_raw
    m.Block rL1.x0 a.sessionStorePtr a.remoteAddrPtr 1#8
  refine reaches_bupd_sub hraw (by sep_frame; exact Entails.rfl) ?_
  dsimp only [LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.BoxedFutRawOwn]
  sym_open_inv as ⟨hls_ne, _, _⟩
  refine reaches_with_fut_vt hs.vt_load_session (hk := ?_)
  dsimp only
  refine reaches_with_bug33Mdp bug33MdpWin_0164 0x164 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode2 hven2 => ?_
  have _ := hcode2
  have hv28 := hven2 bug33MdpWin_0164.id 0x28
  have hv54 := hven2 bug33MdpWin_0164.id 0x54
  have _ := hv28; have _ := hv54
  have hmc1 : t312.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat :=
    hl312
  have hmc2 : ((rb0.sp - 0xcd0#64) + 0xf8#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤ 2 ^ 64 := by
    bv_omega
  have hmc3 : ((rb0.sp - 0xcd0#64) + 0x408#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤ 2 ^ 64 := by
    bv_omega
  sym_steps
  sym_call (liftBug33MdpSymOk bug33MdpWin_0164 0x164
    (bug33_memcpy_uninit_ok .full t312 hpl hrt))
  sym_bind_regs rMc; have hcsMc := ‹CalleeSavedPreserved _ _›
  have hsimdMc : SimdV10To15Eq rb0 rMc :=
    simdV10To15Eq_upd (simdV10To15Eq_step hsimdP0 hcsMc)
  sym_steps to 0x38; sym_bind_regs rPreD
  have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd hsimdMc
  have hjoinD : ∀ rD : MachineRegs, CalleeSavedPreserved rPreD rD →
      Reaches onExit
        ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
          bug33MdpWin_0164.id 0x164).atomAddr bug33MdpWin_0164.id + 0x44#64)
        ((CodeAtomLoaded bug33MdpWin_0164 (shiftAtomPl pl
            messageDecryptPrekeyClosureAtom.id bug33MdpWin_0164.id 0x164) ∗ ctx) ∗
         regsOwn rD ∗ StackBelow (rb0.sp - 0xcd0#64) rem ∗
         ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id) .discarded
           (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
         ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 0x08#64) .discarded 24#64 ∗
         ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 0x10#64) .discarded 8#64 ∗
         ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 0x18#64) .discarded
           (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.loadSessionPollAtom.id) ∗
         ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
         MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         ptsToUninit (a.futPtr + 0xe0#64) 0x170 ∗
         ptsToUninit (a.futPtr + 0x250#64) 0x54 ∗
         ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗
         ptsToUninit (a.futPtr + 0x2a5#64) 3 ∗
         ptsToU64 (a.futPtr + 0x2a8#64) .full rL1.x0 ∗
         ptsToU64 (a.futPtr + 0x2b0#64) .full (pl.atomAddr loadSessionFutVtAtom.id) ∗
         ptsToUninit (a.futPtr + 0x2b8#64) 0x500 ∗
         ptsToUninit rL1.x0 24 ∗ m.Block rL1.x0 24 ∗
         ptsToUninit (rb0.sp - 0xcd0#64) 0xf8 ∗
         ptsTo ((rb0.sp - 0xcd0#64) + 0xf8#64) .full t312 ∗
         ptsTo ((rb0.sp - 0xcd0#64) + 0x230#64) .full
           (leBytes128 (word128OfBytesLE (t40.drop 4) 0) ++
            leBytes128 (word128OfBytesLE (t40.drop 20) 0)) ∗
         ptsToU32 ((rb0.sp - 0xcd0#64) + 0x250#64) .full (word32OfBytesLE (t40.drop 36) 0) ∗
         ptsToUninit ((rb0.sp - 0xcd0#64) + 0x254#64) 0x17c ∗
         ptsToU64 ((rb0.sp - 0xcd0#64) + 0x3d0#64) .full vecNoneNicheWord ∗
         ptsToU64 ((rb0.sp - 0xcd0#64) + 0x3d8#64) .full (word64OfBytesLE tail360 0) ∗
         ptsToU32 ((rb0.sp - 0xcd0#64) + 0x3e0#64) .full (word32OfBytesLE t40 0) ∗
         ptsToU128 ((rb0.sp - 0xcd0#64) + 0x3e4#64) .full (word128OfBytesLE (t40.drop 4) 0) ∗
         ptsToU128 ((rb0.sp - 0xcd0#64) + 0x3f4#64) .full (word128OfBytesLE (t40.drop 20) 0) ∗
         ptsToU32 ((rb0.sp - 0xcd0#64) + 0x404#64) .full (word32OfBytesLE (t40.drop 36) 0) ∗
         ptsTo ((rb0.sp - 0xcd0#64) + 0x408#64) .full t312 ∗
         ptsToUninit ((rb0.sp - 0xcd0#64) + 0x540#64) 0x720 ∗
         MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
         CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
         DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
         fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap paL saL ∗ Keep) post := by
    intro rD hcsD
    have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
    rw [regs_eq_of_fields rD
      { rD with
        sp := rb0.sp - 0xcd0#64, x19 := a.futPtr, x20 := vecNoneNicheWord,
        x21 := rL1.x0, x24 := a.cxPtr,
        x25 := pl.atomAddr loadSessionFutVtAtom.id,
        x26 := (rb0.sp - 0xcd0#64) + 0x230#64, x27 := a.pollSretPtr,
        x28 := (rb0.sp - 0xcd0#64) + 0x360#64, x29 := rb0.sp - 0x60#64 }
      (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq)
      (h21 := hcsD.x21_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq)
      (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq)
      (h29 := hcsD.x29_eq)]
    have hfree_rem : m.freeStackNeed ≤ rem := by omega
    sym_steps
    sym_call (liftBug33MdpSymOk bug33MdpWin_0164 0x164
      (ptsTo_drop_future_dealloc m rL1.x0 24 paL saL hpl hrt hm))
    sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›
    have hsimdF : SimdV10To15Eq rb0 rF :=
      simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsF)
    sym_steps; sym_bind_regs r3d4
    exit_mdp_to ctx 0x03d4#64
    refine reaches_with_bug33Mdp bug33MdpWin_03d4 0x3d4 0 hven hctx
      (by decide) rfl (by sep_frame; exact Entails.rfl) fun [_] hcode3 _ => ?_
    have _ := hcode3
    sym_steps; sym_bind_regs r48c
    exit_mdp_to ctx 0x048c#64
    refine reaches_forget_u64 (a.futPtr + 0x2a8#64) _
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x2b0#64) _
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 3 8 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 11 8 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2a5#64) 19 0x500 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len ((rb0.sp - 0xcd0#64) + 0xf8#64) 312 hl312
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len ((rb0.sp - 0xcd0#64) + 0x230#64) 32 rfl
      (by sep_frame; exact Entails.rfl) ?_
    refine LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a.reaches_forget_u32
      ((rb0.sp - 0xcd0#64) + 0x250#64) _
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 0xcd0#64) + 0x3d0#64) _
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 0xcd0#64) + 0x3d8#64) _
      (by sep_frame; exact Entails.rfl) ?_
    refine LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a.reaches_forget_u32
      ((rb0.sp - 0xcd0#64) + 0x3e0#64) _
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u128 ((rb0.sp - 0xcd0#64) + 0x3e4#64) _
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u128 ((rb0.sp - 0xcd0#64) + 0x3f4#64) _
      (by sep_frame; exact Entails.rfl) ?_
    refine LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a.reaches_forget_u32
      ((rb0.sp - 0xcd0#64) + 0x404#64) _
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len ((rb0.sp - 0xcd0#64) + 0x408#64) 312 hl312
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb0.sp - 0xcd0#64) 0xf8 0x138 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb0.sp - 0xcd0#64) 0x230 32 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb0.sp - 0xcd0#64) 0x250 4 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb0.sp - 0xcd0#64) 0x254 0x17c (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb0.sp - 0xcd0#64) 0x3d0 8 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb0.sp - 0xcd0#64) 0x3d8 8 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb0.sp - 0xcd0#64) 0x3e0 4 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb0.sp - 0xcd0#64) 0x3e4 16 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb0.sp - 0xcd0#64) 0x3f4 16 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb0.sp - 0xcd0#64) 0x404 4 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb0.sp - 0xcd0#64) 0x408 312 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb0.sp - 0xcd0#64) 0x540 0x720 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_cancel)
      (hk hf_le paL saL r48c (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl
        rfl (simdV10To15Eq_upd (simdV10To15Eq_upd hsimdF)))
  sym_branch hdz
  · sym_bind_regs rD0
    exact Reaches.mono_pre
      (by dsimp only [MdpArgsBlock, ptsToU64, ptsToU32, ptsToU128]; sep_cancel)
      (hjoinD rD0 cs_of_fields)
  · sym_steps to 0x40; sym_step; sym_bind_regs rCallD
    have hcsPre : CalleeSavedPreserved rPreD rCallD := cs_of_fields
    exact reaches_blr_call (rb := rCallD) (cap := rem)
      (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
        bug33MdpWin_0164.id 0x164).atomAddr bug33MdpWin_0164.id + 0x44#64)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok)
      hspF_al rfl (by dsimp [noopRetSpec]; omega)
      (by dsimp only [noopRetSpec]; sep_frame; try exact Entails.rfl)
      fun rD1 hcsD1 =>
        Reaches.mono_pre
          (by dsimp only [noopRetSpec, rCallD, MdpArgsBlock, ptsToU64, ptsToU32, ptsToU128]
              sep_cancel)
          (hjoinD rD1 (CalleeSavedPreserved.trans hcsPre hcsD1))

/-! ## 3. Step 2: `0x048c` through `is_trusted_identity = Ok(true)` to `0x0724` -/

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
    rw [List.singleton_append, show BitVec.ofNat 64 ([b] : List (BitVec 8)).length = 1#64 from rfl] at h
    simpa [ptsToU8] using h

private theorem split_tail39_trust (p : BitVec 64) {bs : List (BitVec 8)}
    (hlen : bs.length = 39) :
    ptsTo p .full bs =
      (ptsToU32 p .full (word32OfBytesLE bs 0) ∗
       ptsToU16 (p + 4#64) .full (word16OfBytesLE (bs.drop 4) 0) ∗
       ptsToU8 (p + 6#64) .full ((bs.drop 6).head (by intro h; have := congrArg List.length h; simp [hlen] at this)) ∗
       ptsToU32 (p + 7#64) .full (word32OfBytesLE (bs.drop 7) 0) ∗
       ptsToU32 (p + 11#64) .full (word32OfBytesLE (bs.drop 11) 0) ∗
       ptsToU64 (p + 15#64) .full (word64OfBytesLE (bs.drop 15) 0) ∗
       ptsToU64 (p + 23#64) .full (word64OfBytesLE (bs.drop 23) 0) ∗
       ptsToU64 (p + 31#64) .full (word64OfBytesLE (bs.drop 31) 0)) := by
  rw [split_ptsTo_word32 p (n := 35) (by omega),
    split_ptsTo_word16 (p + 4#64) (n := 33) (by simp [hlen]),
    split_ptsTo_word8 ((p + 4#64) + 2#64) (n := 32) (by simp [hlen]),
    split_ptsTo_word32 (((p + 4#64) + 2#64) + 1#64) (n := 28) (by simp [hlen]),
    split_ptsTo_word32 ((((p + 4#64) + 2#64) + 1#64) + 4#64) (n := 24) (by simp [hlen]),
    split_ptsTo_word64 (((((p + 4#64) + 2#64) + 1#64) + 4#64) + 4#64) (n := 16) (by simp [hlen]),
    split_ptsTo_word64 ((((((p + 4#64) + 2#64) + 1#64) + 4#64) + 4#64) + 8#64) (n := 8) (by simp [hlen]),
    split_ptsTo_word64 (((((((p + 4#64) + 2#64) + 1#64) + 4#64) + 4#64) + 8#64) + 8#64) (n := 0) (by simp [hlen])]
  have hnil : List.drop 8 (List.drop 8 (List.drop 8 (List.drop 4 (List.drop 4 (List.drop 1 (List.drop 2 (List.drop 4 bs))))))) = [] := by
    simp [hlen]
  rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

private theorem pack_empty_session_record {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (p : BitVec 64)
    (tail336 : List (BitVec 8)) (hlt : p.toNat + 368 ≤ 2 ^ 64)
    (hl336 : tail336.length = 336) :
    (ptsTo p .full (leBytes64 0#64 ++ leBytes64 8#64) ∗
     ptsTo (p + 16#64) .full (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) ∗
     ptsTo (p + 32#64) .full tail336) ⊢
      SessionRecordRawOwn m.Block p .full [] none := by
  rw [ptsTo_pair64_split p 0#64 8#64, ptsTo_pair64_split (p + 16#64) 0#64 vecNoneNicheWord]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hvv :
      (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 8#64 ∗
       ptsToU64 (p + 16#64) .full 0#64) ⊢
      RustVecVecU8Own m.Block p .full [] := by
    unfold RustVecVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ 8#64)
    rw [pure_eq_emp ⟨by bv_omega, by decide, by decide, by decide, by decide,
      by decide, by decide⟩, emp_sepConj]
    simp only [↓reduceIte, sepConj_emp, List.length_nil]
    sep_perm
  have hopt :
      (ptsToU64 (p + 24#64) .full vecNoneNicheWord ∗
       ptsTo (p + 32#64) .full tail336) ⊢
      OptSessionStructureOwn m.Block (p + 0x18#64) .full none := by
    dsimp only [OptSessionStructureOwn]
    refine Entails.trans ?_ (sepExists_intro _ tail336)
    rw [pure_eq_emp ⟨by bv_omega, hl336⟩, emp_sepConj,
      show (p + 0x18#64) + 8#64 = p + 32#64 by bv_omega,
      show p + 0x18#64 = p + 24#64 from rfl]
    exact Entails.rfl
  dsimp only [SessionRecordRawOwn]
  rw [pure_eq_emp hlt, emp_sepConj]
  exact Entails.trans (by sep_perm) (sepConj_mono hvv hopt)

set_option maxHeartbeats 600000 in
theorem bug33_step2_is_trusted {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 r1 : MachineRegs} {rem pa1 sa1 : Nat}
    {dqCt dqR dqIdPeers dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {ik : IdentityKey} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdPeers : DirChanges} {peerOpt : Option IdentityKey}
    {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hrn_len : rName.length ≤ 8180)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (htrusted : peerTrustedBool peerOpt ik = true)
    (hpa1 : 200000 + sops.pollPhys ≤ pa1) (hsa1 : 64 + sops.pollSlots ≤ sa1)
    (hsp1 : r1.sp = rb0.sp - 0xcd0#64) (hx19 : r1.x19 = a.futPtr)
    (hx21 : r1.x21 = a.futPtr + 0xe0#64) (hx24 : r1.x24 = a.cxPtr)
    (hx27 : r1.x27 = a.pollSretPtr) (hx29 : r1.x29 = rb0.sp - 0x60#64)
    (hsimd1 : SimdV10To15Eq rb0 r1)
    (hk : ∀ pa2 sa2 (wD0 : BitVec 64) (r2 : MachineRegs),
      pa1 - (200000 + sops.pollPhys) ≤ pa2 →
      sa1 - (64 + sops.pollSlots) ≤ sa2 →
      r2.sp = rb0.sp - 0xcd0#64 →
      r2.x8 = a.kyberPreKeyStorePtr → r2.x9 = a.ctPtr →
      r2.x10 = pl.atomAddr kyberPreKeyStoreVtAtom.id →
      r2.x11 = a.preKeyStorePtr → r2.x12 = a.remoteAddrPtr →
      r2.x13 = pl.atomAddr preKeyStoreVtAtom.id →
      r2.x14 = a.localAddrPtr → r2.x15 = a.identityStorePtr →
      r2.x16 = pl.atomAddr identityStoreVtAtom.id →
      r2.x19 = a.futPtr → r2.x20 = pl.atomAddr signedPreKeyStoreVtAtom.id →
      r2.x22 = a.signedPreKeyStorePtr → r2.x23 = a.futPtr + 0xe0#64 →
      r2.x24 = a.futPtr + 0x4d2#64 → r2.x26 = a.futPtr + 0x378#64 →
      r2.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r2 →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0724#64)
        (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
         ptsToUninit (a.futPtr + 0x250#64) 0x54 ∗
         ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗
         ptsToUninit (a.futPtr + 0x2a5#64) 3 ∗
         ptsToUninit (a.futPtr + 0x2a8#64) 0x68 ∗
         ptsToU64 (a.futPtr + 0x310#64) .full a.remoteAddrPtr ∗
         ptsToUninit (a.futPtr + 0x318#64) 0x50 ∗
         ptsToU64 (a.futPtr + 0x368#64) .full (a.ctPtr + 200#64) ∗
         ptsToU8 (a.futPtr + 0x370#64) .full 0#8 ∗
         ptsToUninit (a.futPtr + 0x371#64) 7 ∗
         ptsToUninit (a.futPtr + 0x378#64) 0x60 ∗
         ptsToUninit (a.futPtr + 0x3d8#64) 0x30 ∗
         ptsToUninit (a.futPtr + 0x408#64) 0x40 ∗
         ptsToUninit (a.futPtr + 0x448#64) 0x20 ∗
         ptsToUninit (a.futPtr + 0x468#64) 0x69 ∗
         ptsToUninit (a.futPtr + 0x4d1#64) 1 ∗
         ptsToU8 (a.futPtr + 0x4d2#64) .full 0#8 ∗
         ptsToUninit (a.futPtr + 0x4d3#64) 0x2e5 ∗
         ptsToUninit spF 0xb0 ∗ ptsToUninit (spF + 0xb0#64) 8 ∗
         ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
         ptsToUninit (spF + 0xc0#64) 8 ∗
         ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
         ptsToU64 (spF + 0xd0#64) .full wD0 ∗
         ptsToU64 (spF + 0xd8#64) .full (a.futPtr + 0x370#64) ∗
         ptsToUninit (spF + 0xe0#64) 0xb80 ∗
         MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
         CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
         IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt ik ∗
         DirOwn m.Block (a.identityStorePtr + 40#64)
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10
           dqIdPeers chIdPeers ∗
         fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Keep) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x048c#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       ptsToUninit (a.futPtr + 0xe0#64) 0x170 ∗
       ptsToUninit (a.futPtr + 0x250#64) 0x54 ∗
       ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗
       ptsToUninit (a.futPtr + 0x2a5#64) 0x513 ∗
       ptsToUninit spF 0xc60 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
       IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt ik ∗
       DirOwn m.Block (a.identityStorePtr + 40#64)
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10
         dqIdPeers chIdPeers ∗
       fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Keep) post := by
  dsimp only
  set spF := rb0.sp - 0xcd0#64
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hid_80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64 := by
    unfold MdpFrontArgsValid at ha; omega
  have hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_al : (spF + 0x3d0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_48 : (spF + 0x3d0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hpa32 : mallocPhysCost 32 ≤ pa1 :=
    Nat.le_trans (by decide : mallocPhysCost 32 ≤ 132608) (by omega)
  have hsa32 : mallocSlotsCost 32 ≤ sa1 :=
    Nat.le_trans (by decide : mallocSlotsCost 32 ≤ 32) (by omega)
  have he0_sp : ptsToUninit (a.futPtr + 0xe0#64) 0x170 =
      (ptsToUninit (a.futPtr + 0xe0#64) 16 ∗ ptsToUninit (a.futPtr + 0xf0#64) 16 ∗
       ptsToUninit (a.futPtr + 0x100#64) 336) := by
    rw [split_uninit (a.futPtr + 0xe0#64) 16 352 0x170,
      show (a.futPtr + 0xe0#64) + 16#64 = a.futPtr + 0xf0#64 by bv_omega,
      split_uninit (a.futPtr + 0xf0#64) 16 336 352,
      show (a.futPtr + 0xf0#64) + 16#64 = a.futPtr + 0x100#64 by bv_omega]
  have h2a5_sp : ptsToUninit (a.futPtr + 0x2a5#64) 0x513 =
      (ptsToUninit (a.futPtr + 0x2a5#64) 3 ∗ ptsToUninit (a.futPtr + 0x2a8#64) 16 ∗
       ptsToUninit (a.futPtr + 0x2b8#64) 8 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 8 ∗
       ptsToUninit (a.futPtr + 0x2c8#64) 32 ∗ ptsToUninit (a.futPtr + 0x2e8#64) 32 ∗
       ptsToUninit (a.futPtr + 0x308#64) 8 ∗ ptsToUninit (a.futPtr + 0x310#64) 32 ∗
       ptsToUninit (a.futPtr + 0x330#64) 32 ∗ ptsToUninit (a.futPtr + 0x350#64) 16 ∗
       ptsToUninit (a.futPtr + 0x360#64) 8 ∗ ptsToUninit (a.futPtr + 0x368#64) 8 ∗
       ptsToUninit (a.futPtr + 0x370#64) 1 ∗ ptsToUninit (a.futPtr + 0x371#64) 7 ∗
       ptsToUninit (a.futPtr + 0x378#64) 8 ∗ ptsToUninit (a.futPtr + 0x380#64) 8 ∗
       ptsToUninit (a.futPtr + 0x388#64) 0x50 ∗ ptsToUninit (a.futPtr + 0x3d8#64) 0x30 ∗
       ptsToUninit (a.futPtr + 0x408#64) 8 ∗ ptsToUninit (a.futPtr + 0x410#64) 8 ∗
       ptsToUninit (a.futPtr + 0x418#64) 8 ∗ ptsToUninit (a.futPtr + 0x420#64) 8 ∗
       ptsToUninit (a.futPtr + 0x428#64) 8 ∗ ptsToUninit (a.futPtr + 0x430#64) 8 ∗
       ptsToUninit (a.futPtr + 0x438#64) 8 ∗ ptsToUninit (a.futPtr + 0x440#64) 8 ∗
       ptsToUninit (a.futPtr + 0x448#64) 0x20 ∗ ptsToUninit (a.futPtr + 0x468#64) 8 ∗
       ptsToUninit (a.futPtr + 0x470#64) 8 ∗ ptsToUninit (a.futPtr + 0x478#64) 8 ∗
       ptsToUninit (a.futPtr + 0x480#64) 8 ∗ ptsToUninit (a.futPtr + 0x488#64) 8 ∗
       ptsToUninit (a.futPtr + 0x490#64) 0x41 ∗ ptsToUninit (a.futPtr + 0x4d1#64) 1 ∗
       ptsToUninit (a.futPtr + 0x4d2#64) 1 ∗ ptsToUninit (a.futPtr + 0x4d3#64) 0x2e5) := by
    rw [split_uninit (a.futPtr + 0x2a5#64) 3 0x510 0x513,
      show (a.futPtr + 0x2a5#64) + 3#64 = a.futPtr + 0x2a8#64 by bv_omega,
      split_uninit (a.futPtr + 0x2a8#64) 16 0x500 0x510,
      show (a.futPtr + 0x2a8#64) + 16#64 = a.futPtr + 0x2b8#64 by bv_omega,
      split_uninit (a.futPtr + 0x2b8#64) 8 0x4f8 0x500,
      show (a.futPtr + 0x2b8#64) + 8#64 = a.futPtr + 0x2c0#64 by bv_omega,
      split_uninit (a.futPtr + 0x2c0#64) 8 0x4f0 0x4f8,
      show (a.futPtr + 0x2c0#64) + 8#64 = a.futPtr + 0x2c8#64 by bv_omega,
      split_uninit (a.futPtr + 0x2c8#64) 32 0x4d0 0x4f0,
      show (a.futPtr + 0x2c8#64) + 32#64 = a.futPtr + 0x2e8#64 by bv_omega,
      split_uninit (a.futPtr + 0x2e8#64) 32 0x4b0 0x4d0,
      show (a.futPtr + 0x2e8#64) + 32#64 = a.futPtr + 0x308#64 by bv_omega,
      split_uninit (a.futPtr + 0x308#64) 8 0x4a8 0x4b0,
      show (a.futPtr + 0x308#64) + 8#64 = a.futPtr + 0x310#64 by bv_omega,
      split_uninit (a.futPtr + 0x310#64) 32 0x488 0x4a8,
      show (a.futPtr + 0x310#64) + 32#64 = a.futPtr + 0x330#64 by bv_omega,
      split_uninit (a.futPtr + 0x330#64) 32 0x468 0x488,
      show (a.futPtr + 0x330#64) + 32#64 = a.futPtr + 0x350#64 by bv_omega,
      split_uninit (a.futPtr + 0x350#64) 16 0x458 0x468,
      show (a.futPtr + 0x350#64) + 16#64 = a.futPtr + 0x360#64 by bv_omega,
      split_uninit (a.futPtr + 0x360#64) 8 0x450 0x458,
      show (a.futPtr + 0x360#64) + 8#64 = a.futPtr + 0x368#64 by bv_omega,
      split_uninit (a.futPtr + 0x368#64) 8 0x448 0x450,
      show (a.futPtr + 0x368#64) + 8#64 = a.futPtr + 0x370#64 by bv_omega,
      split_uninit (a.futPtr + 0x370#64) 1 0x447 0x448,
      show (a.futPtr + 0x370#64) + 1#64 = a.futPtr + 0x371#64 by bv_omega,
      split_uninit (a.futPtr + 0x371#64) 7 0x440 0x447,
      show (a.futPtr + 0x371#64) + 7#64 = a.futPtr + 0x378#64 by bv_omega,
      split_uninit (a.futPtr + 0x378#64) 8 0x438 0x440,
      show (a.futPtr + 0x378#64) + 8#64 = a.futPtr + 0x380#64 by bv_omega,
      split_uninit (a.futPtr + 0x380#64) 8 0x430 0x438,
      show (a.futPtr + 0x380#64) + 8#64 = a.futPtr + 0x388#64 by bv_omega,
      split_uninit (a.futPtr + 0x388#64) 0x50 0x3e0 0x430,
      show (a.futPtr + 0x388#64) + 0x50#64 = a.futPtr + 0x3d8#64 by bv_omega,
      split_uninit (a.futPtr + 0x3d8#64) 0x30 0x3b0 0x3e0,
      show (a.futPtr + 0x3d8#64) + 0x30#64 = a.futPtr + 0x408#64 by bv_omega,
      split_uninit (a.futPtr + 0x408#64) 8 0x3a8 0x3b0,
      show (a.futPtr + 0x408#64) + 8#64 = a.futPtr + 0x410#64 by bv_omega,
      split_uninit (a.futPtr + 0x410#64) 8 0x3a0 0x3a8,
      show (a.futPtr + 0x410#64) + 8#64 = a.futPtr + 0x418#64 by bv_omega,
      split_uninit (a.futPtr + 0x418#64) 8 0x398 0x3a0,
      show (a.futPtr + 0x418#64) + 8#64 = a.futPtr + 0x420#64 by bv_omega,
      split_uninit (a.futPtr + 0x420#64) 8 0x390 0x398,
      show (a.futPtr + 0x420#64) + 8#64 = a.futPtr + 0x428#64 by bv_omega,
      split_uninit (a.futPtr + 0x428#64) 8 0x388 0x390,
      show (a.futPtr + 0x428#64) + 8#64 = a.futPtr + 0x430#64 by bv_omega,
      split_uninit (a.futPtr + 0x430#64) 8 0x380 0x388,
      show (a.futPtr + 0x430#64) + 8#64 = a.futPtr + 0x438#64 by bv_omega,
      split_uninit (a.futPtr + 0x438#64) 8 0x378 0x380,
      show (a.futPtr + 0x438#64) + 8#64 = a.futPtr + 0x440#64 by bv_omega,
      split_uninit (a.futPtr + 0x440#64) 8 0x370 0x378,
      show (a.futPtr + 0x440#64) + 8#64 = a.futPtr + 0x448#64 by bv_omega,
      split_uninit (a.futPtr + 0x448#64) 0x20 0x350 0x370,
      show (a.futPtr + 0x448#64) + 0x20#64 = a.futPtr + 0x468#64 by bv_omega,
      split_uninit (a.futPtr + 0x468#64) 8 0x348 0x350,
      show (a.futPtr + 0x468#64) + 8#64 = a.futPtr + 0x470#64 by bv_omega,
      split_uninit (a.futPtr + 0x470#64) 8 0x340 0x348,
      show (a.futPtr + 0x470#64) + 8#64 = a.futPtr + 0x478#64 by bv_omega,
      split_uninit (a.futPtr + 0x478#64) 8 0x338 0x340,
      show (a.futPtr + 0x478#64) + 8#64 = a.futPtr + 0x480#64 by bv_omega,
      split_uninit (a.futPtr + 0x480#64) 8 0x330 0x338,
      show (a.futPtr + 0x480#64) + 8#64 = a.futPtr + 0x488#64 by bv_omega,
      split_uninit (a.futPtr + 0x488#64) 8 0x328 0x330,
      show (a.futPtr + 0x488#64) + 8#64 = a.futPtr + 0x490#64 by bv_omega,
      split_uninit (a.futPtr + 0x490#64) 0x41 0x2e7 0x328,
      show (a.futPtr + 0x490#64) + 0x41#64 = a.futPtr + 0x4d1#64 by bv_omega,
      split_uninit (a.futPtr + 0x4d1#64) 1 0x2e6 0x2e7,
      show (a.futPtr + 0x4d1#64) + 1#64 = a.futPtr + 0x4d2#64 by bv_omega,
      split_uninit (a.futPtr + 0x4d2#64) 1 0x2e5 0x2e6,
      show (a.futPtr + 0x4d2#64) + 1#64 = a.futPtr + 0x4d3#64 by bv_omega]
  have hsp_tr : ptsToUninit spF 0xc60 =
      (ptsToUninit spF 0xb0 ∗ ptsToUninit (spF + 0xb0#64) 8 ∗
       ptsToUninit (spF + 0xb8#64) 16 ∗ ptsToUninit (spF + 0xc8#64) 8 ∗
       ptsToUninit (spF + 0xd0#64) 8 ∗ ptsToUninit (spF + 0xd8#64) 16 ∗
       ptsToUninit (spF + 0xe8#64) 0x2e8 ∗ ptsToUninit (spF + 0x3d0#64) 48 ∗
       ptsToUninit (spF + 0x400#64) 0x860) := by
    rw [split_uninit spF 0xb0 0xbb0 0xc60,
      split_uninit (spF + 0xb0#64) 8 0xba8 0xbb0,
      show (spF + 0xb0#64) + 8#64 = spF + 0xb8#64 by bv_omega,
      split_uninit (spF + 0xb8#64) 16 0xb98 0xba8,
      show (spF + 0xb8#64) + 16#64 = spF + 0xc8#64 by bv_omega,
      split_uninit (spF + 0xc8#64) 8 0xb90 0xb98,
      show (spF + 0xc8#64) + 8#64 = spF + 0xd0#64 by bv_omega,
      split_uninit (spF + 0xd0#64) 8 0xb88 0xb90,
      show (spF + 0xd0#64) + 8#64 = spF + 0xd8#64 by bv_omega,
      split_uninit (spF + 0xd8#64) 16 0xb78 0xb88,
      show (spF + 0xd8#64) + 16#64 = spF + 0xe8#64 by bv_omega,
      split_uninit (spF + 0xe8#64) 0x2e8 0x890 0xb78,
      show (spF + 0xe8#64) + 0x2e8#64 = spF + 0x3d0#64 by bv_omega,
      split_uninit (spF + 0x3d0#64) 48 0x860 0x890,
      show (spF + 0x3d0#64) + 48#64 = spF + 0x400#64 by bv_omega]
  sep_rw [Entails.of_eq he0_sp]
  sep_rw [Entails.of_eq h2a5_sp]
  sep_rw [Entails.of_eq hsp_tr]
  refine reaches_materialize_uninit (a.futPtr + 0x100#64) 336
    (by sep_frame; exact Entails.rfl) fun tail336 hl336 => ?_
  refine reaches_pers_extract (bug33_ctx_cst16_20 hctx) (hk := ?_)
  have hcst_eq : libsignal_cli_handshake_cst16_off20Atom.bytes =
      leBytes64 0#64 ++ leBytes64 vecNoneNicheWord := by decide
  rw [hcst_eq]
  refine reaches_ptsTo_lt_pow64
    (ptr := pl.atomAddr libsignal_cli_handshake_cst16_off20Atom.id)
    (dq := .discarded) (bs := leBytes64 0#64 ++ leBytes64 vecNoneNicheWord)
    (by sep_frame; exact Entails.rfl) fun _ => ?_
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
  refine reaches_with_bug33Mdp bug33MdpWin_048c 0x48c 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode hvenW => ?_
  have _ := hcode
  have hv124 := hvenW bug33MdpWin_048c.id 0x124
  have _ := hv124
  have hcst_pl :
      (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_048c.id 0x48c).atomAddr
        libsignal_cli_handshake_cst16_off20Atom.id =
      pl.atomAddr libsignal_cli_handshake_cst16_off20Atom.id :=
    shiftAtomPl_atomAddr_ne pl messageDecryptPrekeyClosureAtom.id
      bug33MdpWin_048c.id libsignal_cli_handshake_cst16_off20Atom.id 0x48c (by decide)
  sep_rw [Entails.of_eq (congrArg
    (fun p => ptsTo p .discarded (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord))
    hcst_pl.symm)]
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
      sp := spF, x19 := a.futPtr, x21 := a.futPtr + 0xe0#64, x24 := a.cxPtr,
      x27 := a.pollSretPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hsp1) (h19 := hx19) (h21 := hx21) (h24 := hx24) (h27 := hx27)
    (h29 := hx29)]
  sym_steps to 0x50
  sep_rw [Entails.of_eq hp70.symm]; sep_rw [Entails.of_eq hp98.symm]
  sep_rw [Entails.of_eq hpa8.symm]; sep_rw [Entails.of_eq hpb8.symm]
  sep_rw [Entails.of_eq hpc8.symm]
  have hpack_rec := pack_empty_session_record m (a.futPtr + 0xe0#64) tail336
    (by bv_omega) hl336
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_rec
  refine reaches_apply_sub hpack_rec (by sep_frame; exact Entails.rfl) ?_
  simp only [leBytes128_append64]
  rw [ptsTo_pair64_split (a.futPtr + 0x2a8#64),
    ptsTo_quad64_split (a.futPtr + 0x2c8#64),
    ptsTo_quad64_split (a.futPtr + 0x2e8#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hq2b0 := (ptsTo_quad64_split (a.futPtr + 0x2b0#64) a.remoteAddrPtr
    a.localAddrPtr (a.futPtr + 0xe0#64) a.identityStorePtr).symm
  have hq2d0 := (ptsTo_quad64_split (a.futPtr + 0x2d0#64)
    (pl.atomAddr identityStoreVtAtom.id) a.preKeyStorePtr
    (pl.atomAddr preKeyStoreVtAtom.id) a.signedPreKeyStorePtr).symm
  have hp2f0 := (ptsTo_pair64_split (a.futPtr + 0x2f0#64)
    (pl.atomAddr signedPreKeyStoreVtAtom.id) a.kyberPreKeyStorePtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq2b0 hq2d0 hp2f0
  sep_rw [Entails.of_eq hq2b0]
  sym_steps to 0x54
  sep_rw [Entails.of_eq hq2b0.symm]
  sep_rw [Entails.of_eq hq2d0]; sep_rw [Entails.of_eq hp2f0]
  sym_steps to 0x90
  simp only [truncate64_append64, word128_quad64_16_r, leBytes128_word128_pair64]
  sym_steps to 0x94; sym_step; sym_bind_regs rCallT
  sep_rw [Entails.of_eq hq2d0.symm]; sep_rw [Entails.of_eq hp2f0.symm]
  have hsimdCT : SimdV10To15Eq rb0 rCallT := simdV10To15Eq_upd hsimd1
  refine reaches_blr_call (rb := rCallT) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      bug33MdpWin_048c.id 0x48c).atomAddr bug33MdpWin_048c.id + 0x98#64)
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
      x19 := a.futPtr, x21 := a.futPtr + 0x370#64, x24 := a.cxPtr,
      x27 := a.pollSretPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsT1.sp_eq) (h1 := hvt_t1) (h19 := hcsT1.x19_eq)
    (h21 := hcsT1.x21_eq) (h24 := hcsT1.x24_eq) (h27 := hcsT1.x27_eq)
    (h29 := hcsT1.x29_eq)]
  sym_steps to 0xac; sym_step; sym_bind_regs rPollT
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
      bug33MdpWin_048c.id 0x48c).atomAddr bug33MdpWin_048c.id + 0xb0#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.poll_is_trusted_id_ok (spF + 0x3d0#64) rT1.x0 a.identityStorePtr
        a.remoteAddrPtr (a.ctPtr + 0xc8#64) 1#8 dqIdPeers dqR dqCt dqFs
        entries chIdPeers rName rDev ik
        (pa1 - mallocPhysCost 32) (sa1 - mallocSlotsCost 32)))
    hspF_al rfl (by dsimp [isTrustedIdentityPollSpec]; omega)
    (by dsimp only [isTrustedIdentityPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3d0_al, h3d0_48, hid_80, hrn_len, hv_peers,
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
      PollReadyBoolResultOwn m.Block (spF + 0x3d0#64) (some (peerTrustedBool peerOpt ik)) ⊢
      PollReadyBoolResultOwn m.Block (spF + 0x3d0#64) (some true) := by
    rw [htrusted]; exact Entails.rfl
  refine reaches_apply_sub htr_eq (by sep_frame; exact Entails.rfl) ?_
  dsimp only [PollReadyBoolResultOwn]
  simp only [↓reduceIte]
  sym_open_inv as ⟨tail39, _, hl39⟩
  have ht39_sp := split_tail39_trust ((spF + 0x3d0#64) + 9#64) hl39
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht39_sp
  sep_rw [Entails.of_eq ht39_sp]
  rw [regs_eq_of_fields rT2
    { rT2 with
      sp := spF, x19 := a.futPtr, x21 := a.futPtr + 0x370#64, x24 := a.cxPtr,
      x27 := a.pollSretPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsT2.sp_eq) (h19 := hcsT2.x19_eq) (h21 := hcsT2.x21_eq)
    (h24 := hcsT2.x24_eq) (h27 := hcsT2.x27_eq) (h29 := hcsT2.x29_eq)]
  dsimp only [spF]
  sym_steps to 0x108; sym_bind_regs rPreD
  have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd hsimdT2
  have hjoinD : ∀ rD : MachineRegs, CalleeSavedPreserved rPreD rD →
      Reaches onExit
        ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
          bug33MdpWin_048c.id 0x48c).atomAddr bug33MdpWin_048c.id + 0x114#64)
        ((CodeAtomLoaded bug33MdpWin_048c (shiftAtomPl pl
            messageDecryptPrekeyClosureAtom.id bug33MdpWin_048c.id 0x48c) ∗ ctx) ∗
         regsOwn rD ∗ StackBelow (rb0.sp - 0xcd0#64) rem ∗
         ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id) .discarded
           (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
         ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 0x08#64) .discarded 32#64 ∗
         ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 0x10#64) .discarded 8#64 ∗
         ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 0x18#64) .discarded
           (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.isTrustedIdentityPollAtom.id) ∗
         ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
         MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
         ptsToUninit (a.futPtr + 0x250#64) 0x54 ∗
         ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗
         ptsToUninit (a.futPtr + 0x2a5#64) 3 ∗
         ptsToU64 (a.futPtr + 0x2a8#64) .full a.ctPtr ∗
         ptsToU64 (a.futPtr + 0x2b0#64) .full a.remoteAddrPtr ∗
         ptsToU64 (a.futPtr + 0x2b8#64) .full a.localAddrPtr ∗
         ptsToU64 (a.futPtr + 0x2c0#64) .full (a.futPtr + 0xe0#64) ∗
         ptsToU64 (a.futPtr + 0x2c8#64) .full a.identityStorePtr ∗
         ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
         ptsToU64 (a.futPtr + 0x2d8#64) .full a.preKeyStorePtr ∗
         ptsToU64 (a.futPtr + 0x2e0#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
         ptsToU64 (a.futPtr + 0x2e8#64) .full a.signedPreKeyStorePtr ∗
         ptsToU64 (a.futPtr + 0x2f0#64) .full (pl.atomAddr signedPreKeyStoreVtAtom.id) ∗
         ptsToU64 (a.futPtr + 0x2f8#64) .full a.kyberPreKeyStorePtr ∗
         ptsToU64 (a.futPtr + 0x300#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
         ptsToU64 (a.futPtr + 0x308#64) .full a.ctPtr ∗
         ptsTo (a.futPtr + 0x310#64) .full
           (leBytes64 a.remoteAddrPtr ++ leBytes64 a.localAddrPtr ++
            (leBytes64 (a.futPtr + 0xe0#64) ++ leBytes64 a.identityStorePtr)) ∗
         ptsTo (a.futPtr + 0x330#64) .full
           (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr ++
            (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 a.signedPreKeyStorePtr)) ∗
         ptsTo (a.futPtr + 0x350#64) .full
           (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 a.kyberPreKeyStorePtr) ∗
         ptsToU64 (a.futPtr + 0x360#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
         ptsToU64 (a.futPtr + 0x368#64) .full (a.ctPtr + 200#64) ∗
         ptsToU8 (a.futPtr + 0x370#64) .full 0#8 ∗
         ptsToUninit (a.futPtr + 0x371#64) 7 ∗
         ptsToU64 (a.futPtr + 0x378#64) .full rT1.x0 ∗
         ptsToU64 (a.futPtr + 0x380#64) .full (pl.atomAddr isTrustedIdentityFutVtAtom.id) ∗
         ptsToUninit (a.futPtr + 0x388#64) 0x50 ∗
         ptsToUninit (a.futPtr + 0x3d8#64) 0x30 ∗
         ptsToUninit (a.futPtr + 0x408#64) 8 ∗ ptsToUninit (a.futPtr + 0x410#64) 8 ∗
         ptsToUninit (a.futPtr + 0x418#64) 8 ∗ ptsToUninit (a.futPtr + 0x420#64) 8 ∗
         ptsToUninit (a.futPtr + 0x428#64) 8 ∗ ptsToUninit (a.futPtr + 0x430#64) 8 ∗
         ptsToUninit (a.futPtr + 0x438#64) 8 ∗ ptsToUninit (a.futPtr + 0x440#64) 8 ∗
         ptsToUninit (a.futPtr + 0x448#64) 0x20 ∗
         ptsToUninit (a.futPtr + 0x468#64) 8 ∗
         ptsToUninit (a.futPtr + 0x470#64) 8 ∗ ptsToUninit (a.futPtr + 0x478#64) 8 ∗
         ptsToUninit (a.futPtr + 0x480#64) 8 ∗ ptsToUninit (a.futPtr + 0x488#64) 8 ∗
         ptsToUninit (a.futPtr + 0x490#64) 0x41 ∗
         ptsToUninit (a.futPtr + 0x4d1#64) 1 ∗
         ptsToUninit (a.futPtr + 0x4d2#64) 1 ∗
         ptsToUninit (a.futPtr + 0x4d3#64) 0x2e5 ∗
         ptsToUninit rT1.x0 32 ∗ m.Block rT1.x0 32 ∗
         ptsToUninit (rb0.sp - 0xcd0#64) 0xb0 ∗
         ptsToUninit ((rb0.sp - 0xcd0#64) + 0xb0#64) 8 ∗
         ptsTo ((rb0.sp - 0xcd0#64) + 0xb8#64) .full
           (leBytes64 a.cxPtr ++ leBytes64 ((word32OfBytesLE (tail39.drop 11) 0).zeroExtend 64)) ∗
         ptsToU64 ((rb0.sp - 0xcd0#64) + 0xc8#64) .full a.pollSretPtr ∗
         ptsToU64 ((rb0.sp - 0xcd0#64) + 0xd0#64) .full (word64OfBytesLE (tail39.drop 15) 0) ∗
         ptsTo ((rb0.sp - 0xcd0#64) + 0xd8#64) .full
           (leBytes64 (a.futPtr + 0x370#64) ++ leBytes64 ((word32OfBytesLE (tail39.drop 7) 0).zeroExtend 64)) ∗
         ptsToUninit ((rb0.sp - 0xcd0#64) + 0xe8#64) 0x2e8 ∗
         ptsToU64 ((rb0.sp - 0xcd0#64) + 0x3d0#64) .full resultOkNeg2Word ∗
         ptsToU8 ((rb0.sp - 0xcd0#64) + 0x3d8#64) .full 1#8 ∗
         ptsToU32 ((rb0.sp - 0xcd0#64) + 0x3d9#64) .full (word32OfBytesLE tail39 0) ∗
         ptsToU16 ((rb0.sp - 0xcd0#64) + 0x3dd#64) .full (word16OfBytesLE (tail39.drop 4) 0) ∗
         ptsToU8 ((rb0.sp - 0xcd0#64) + 0x3df#64) .full
           ((tail39.drop 6).head (by intro h; have := congrArg List.length h; simp [hl39] at this)) ∗
         ptsToU32 ((rb0.sp - 0xcd0#64) + 0x3e0#64) .full (word32OfBytesLE (tail39.drop 7) 0) ∗
         ptsToU32 ((rb0.sp - 0xcd0#64) + 0x3e4#64) .full (word32OfBytesLE (tail39.drop 11) 0) ∗
         ptsToU64 ((rb0.sp - 0xcd0#64) + 0x3e8#64) .full (word64OfBytesLE (tail39.drop 15) 0) ∗
         ptsToU64 ((rb0.sp - 0xcd0#64) + 0x3f0#64) .full (word64OfBytesLE (tail39.drop 23) 0) ∗
         ptsToU64 ((rb0.sp - 0xcd0#64) + 0x3f8#64) .full (word64OfBytesLE (tail39.drop 31) 0) ∗
         ptsToUninit ((rb0.sp - 0xcd0#64) + 0x400#64) 0x860 ∗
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
        sp := rb0.sp - 0xcd0#64, x19 := a.futPtr, x21 := rT1.x0, x23 := 1#64,
        x25 := pl.atomAddr isTrustedIdentityFutVtAtom.id,
        x28 := resultOkNeg2Word, x29 := rb0.sp - 0x60#64 }
      (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h21 := hcsD.x21_eq)
      (h23 := hcsD.x23_eq) (h25 := hcsD.x25_eq) (h28 := hcsD.x28_eq)
      (h29 := hcsD.x29_eq)]
    have hfree_rem : m.freeStackNeed ≤ rem := by omega
    sym_steps
    sym_call (liftBug33MdpSymOk bug33MdpWin_048c 0x48c
      (ptsTo_drop_future_dealloc m rT1.x0 32 paT saT hpl hrt hm))
    sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›
    have hsimdF : SimdV10To15Eq rb0 rF :=
      simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsF)
    rw [ptsTo_quad64_split (a.futPtr + 0x310#64),
      ptsTo_quad64_split (a.futPtr + 0x330#64),
      ptsTo_pair64_split (a.futPtr + 0x350#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps; sym_bind_regs r724
    exit_mdp_to ctx 0x0724#64
    rw [ptsTo_pair64_split ((rb0.sp - 0xcd0#64) + 0xb8#64),
      ptsTo_pair64_split ((rb0.sp - 0xcd0#64) + 0xd8#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_forget_u64 (a.futPtr + 0x2a8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x2b0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x2b8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x2c0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x2c8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x2d0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x2d8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x2e0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x2e8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x2f0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x2f8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x300#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x308#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x318#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x320#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x328#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x330#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x338#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x340#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x348#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x350#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x358#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x360#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x378#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x380#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x408#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x410#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x418#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x420#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x428#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x430#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x438#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x440#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x470#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x478#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x480#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x488#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 0xcd0#64) + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 0xcd0#64) + 0xe0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 0xcd0#64) + 0x3d0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u8 ((rb0.sp - 0xcd0#64) + 0x3d8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 ((rb0.sp - 0xcd0#64) + 0x3d9#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u16 ((rb0.sp - 0xcd0#64) + 0x3dd#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u8 ((rb0.sp - 0xcd0#64) + 0x3df#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 ((rb0.sp - 0xcd0#64) + 0x3e0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 ((rb0.sp - 0xcd0#64) + 0x3e4#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 0xcd0#64) + 0x3e8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 0xcd0#64) + 0x3f0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 0xcd0#64) + 0x3f8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2a8#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2a8#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2a8#64) 24 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2a8#64) 32 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2a8#64) 40 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2a8#64) 48 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2a8#64) 56 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2a8#64) 64 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2a8#64) 72 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2a8#64) 80 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2a8#64) 88 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x2a8#64) 96 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x318#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x318#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x318#64) 24 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x318#64) 32 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x318#64) 40 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x318#64) 48 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x318#64) 56 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x318#64) 64 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x318#64) 72 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x378#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x378#64) 16 0x50 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x408#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x408#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x408#64) 24 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x408#64) 32 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x408#64) 40 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x408#64) 48 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x408#64) 56 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x468#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x468#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x468#64) 24 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x468#64) 32 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x468#64) 40 0x41 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 0xcd0#64) + 0xe0#64) 8 0x2e8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 0xcd0#64) + 0xe0#64) 0x2f0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 0xcd0#64) + 0xe0#64) 0x2f8 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 0xcd0#64) + 0xe0#64) 0x2f9 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 0xcd0#64) + 0xe0#64) 0x2fd 2 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 0xcd0#64) + 0xe0#64) 0x2ff 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 0xcd0#64) + 0xe0#64) 0x300 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 0xcd0#64) + 0xe0#64) 0x304 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 0xcd0#64) + 0xe0#64) 0x308 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 0xcd0#64) + 0xe0#64) 0x310 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 0xcd0#64) + 0xe0#64) 0x318 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 0xcd0#64) + 0xe0#64) 0x320 0x860 (by decide) (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by dsimp only [ptsToU8, ptsToU64]; sep_cancel)
      (hk paT saT (word64OfBytesLE (tail39.drop 15) 0) r724 (by omega) (by omega)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (simdV10To15Eq_upd hsimdF))
  sym_branch hdz
  · sym_bind_regs rD0
    exact Reaches.mono_pre
      (by dsimp only [ptsToU8, ptsToU16, ptsToU32, ptsToU64, MdpArgsBlock]
          simp only [BitVec.add_assoc, BitVec.reduceAdd, leBytes128_append64]; sep_cancel)
      (hjoinD rD0 cs_of_fields)
  · sym_steps to 0x110; sym_step; sym_bind_regs rCallD
    have hcsPre : CalleeSavedPreserved rPreD rCallD := cs_of_fields
    exact reaches_blr_call (rb := rCallD) (cap := rem)
      (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
        bug33MdpWin_048c.id 0x48c).atomAddr bug33MdpWin_048c.id + 0x114#64)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok)
      hspF_al rfl (by dsimp [noopRetSpec]; omega)
      (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl)
      fun rD1 hcsD1 =>
        Reaches.mono_pre
          (by dsimp only [noopRetSpec, rCallD, ptsToU8, ptsToU16, ptsToU32,
                ptsToU64, MdpArgsBlock]
              simp only [BitVec.add_assoc, BitVec.reduceAdd, leBytes128_append64]; sep_cancel)
          (hjoinD rD1 (CalleeSavedPreserved.trans hcsPre hcsD1))

/-! ## 4. Step 3: `0x0724` through `promote_matching = Ok(false)` to `0x0ddc` -/

set_option maxHeartbeats 500000 in
theorem bug33_step3_promote_false {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {abortPre Keep : SepProp}
    {rb0 r2 : MachineRegs} {rem pa2 sa2 : Nat} {wD0 : BitVec 64}
    {dqCt : Dfrac} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))}
    {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (ha : MdpFrontArgsValid a)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem)
    (hpa2 : 200000 + pops.callPhys ≤ pa2) (hsa2 : 64 + pops.callSlots ≤ sa2)
    (hpm_bnd : pops.promoteMatchingBounded [] none)
    (hpm_false : pops.promoteMatch [] none pm.messageVersion.toNat
      pm.baseKey.serialize = some (false, [], none))
    (hver_ne3 : pm.messageVersion ≠ 3#8)
    (hsp2 : r2.sp = rb0.sp - 0xcd0#64)
    (hx8 : r2.x8 = a.kyberPreKeyStorePtr) (hx9 : r2.x9 = a.ctPtr)
    (hx10 : r2.x10 = pl.atomAddr kyberPreKeyStoreVtAtom.id)
    (hx11 : r2.x11 = a.preKeyStorePtr) (hx12 : r2.x12 = a.remoteAddrPtr)
    (hx13 : r2.x13 = pl.atomAddr preKeyStoreVtAtom.id)
    (hx14 : r2.x14 = a.localAddrPtr) (hx15 : r2.x15 = a.identityStorePtr)
    (hx16 : r2.x16 = pl.atomAddr identityStoreVtAtom.id)
    (hx19 : r2.x19 = a.futPtr) (hx20 : r2.x20 = pl.atomAddr signedPreKeyStoreVtAtom.id)
    (hx22 : r2.x22 = a.signedPreKeyStorePtr) (hx23 : r2.x23 = a.futPtr + 0xe0#64)
    (hx24 : r2.x24 = a.futPtr + 0x4d2#64) (hx26 : r2.x26 = a.futPtr + 0x378#64)
    (hx29 : r2.x29 = rb0.sp - 0x60#64) (hsimd2 : SimdV10To15Eq rb0 r2)
    (hk : ∀ pa3 sa3 (r3 : MachineRegs),
      pa2 - (200000 + pops.callPhys) ≤ pa3 →
      sa2 - (64 + pops.callSlots) ≤ sa3 →
      r3.sp = rb0.sp - 0xcd0#64 → r3.x8 = a.ctPtr →
      r3.x19 = a.futPtr → r3.x20 = pl.atomAddr signedPreKeyStoreVtAtom.id →
      r3.x22 = a.signedPreKeyStorePtr → r3.x24 = a.futPtr + 0x4d2#64 →
      r3.x26 = a.futPtr + 0x378#64 → r3.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 r3 →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0ddc#64)
        (ctx ∗ regsOwn r3 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
         ptsToUninit (a.futPtr + 0x250#64) 0x54 ∗
         ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗
         ptsToUninit (a.futPtr + 0x2a5#64) 3 ∗
         Bug33PpiEnv pl a ∗
         ptsToUninit (a.futPtr + 0x378#64) 0x60 ∗
         ptsToUninit (a.futPtr + 0x468#64) 0x69 ∗
         ptsToU8 (a.futPtr + 0x4d1#64) .full 0#8 ∗
         ptsToU8 (a.futPtr + 0x4d2#64) .full 0#8 ∗
         ptsToUninit (a.futPtr + 0x4d3#64) 0x2e5 ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         ptsToUninit spF 0xb0 ∗
         ptsToU64 (spF + 0xb0#64) .full (a.futPtr + 0x378#64) ∗
         ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
         ptsToUninit (spF + 0xc0#64) 8 ∗
         ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
         ptsToU64 (spF + 0xd0#64) .full wD0 ∗
         ptsToU64 (spF + 0xd8#64) .full (a.futPtr + 0x370#64) ∗
         ptsToUninit (spF + 0xe0#64) 0xb80 ∗
         MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa3 sa3 ∗ Keep) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0724#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
       ptsToUninit (a.futPtr + 0x250#64) 0x54 ∗
       ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗
       ptsToUninit (a.futPtr + 0x2a5#64) 3 ∗
       ptsToUninit (a.futPtr + 0x2a8#64) 0x68 ∗
       ptsToU64 (a.futPtr + 0x310#64) .full a.remoteAddrPtr ∗
       ptsToUninit (a.futPtr + 0x318#64) 0x50 ∗
       ptsToU64 (a.futPtr + 0x368#64) .full (a.ctPtr + 200#64) ∗
       ptsToU8 (a.futPtr + 0x370#64) .full 0#8 ∗
       ptsToUninit (a.futPtr + 0x371#64) 7 ∗
       ptsToUninit (a.futPtr + 0x378#64) 0x60 ∗
       ptsToUninit (a.futPtr + 0x3d8#64) 0x30 ∗
       ptsToUninit (a.futPtr + 0x408#64) 0x40 ∗
       ptsToUninit (a.futPtr + 0x448#64) 0x20 ∗
       ptsToUninit (a.futPtr + 0x468#64) 0x69 ∗
       ptsToUninit (a.futPtr + 0x4d1#64) 1 ∗
       ptsToU8 (a.futPtr + 0x4d2#64) .full 0#8 ∗
       ptsToUninit (a.futPtr + 0x4d3#64) 0x2e5 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       ptsToUninit spF 0xb0 ∗ ptsToUninit (spF + 0xb0#64) 8 ∗
       ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
       ptsToUninit (spF + 0xc0#64) 8 ∗
       ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
       ptsToU64 (spF + 0xd0#64) .full wD0 ∗
       ptsToU64 (spF + 0xd8#64) .full (a.futPtr + 0x370#64) ∗
       ptsToUninit (spF + 0xe0#64) 0xb80 ∗
       MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa2 sa2 ∗ Keep) post := by
  dsimp only
  set spF := rb0.sp - 0xcd0#64
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_al : (spF + 0x3d0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_16 : (spF + 0x3d0#64).toNat + 16 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h3d8_sp : ptsToUninit (a.futPtr + 0x3d8#64) 0x30 =
      (ptsToUninit (a.futPtr + 0x3d8#64) 8 ∗ ptsToUninit (a.futPtr + 0x3e0#64) 8 ∗
       ptsToUninit (a.futPtr + 0x3e8#64) 8 ∗ ptsToUninit (a.futPtr + 0x3f0#64) 8 ∗
       ptsToUninit (a.futPtr + 0x3f8#64) 8 ∗ ptsToUninit (a.futPtr + 0x400#64) 8) := by
    rw [split_uninit (a.futPtr + 0x3d8#64) 8 40 48,
      show (a.futPtr + 0x3d8#64) + 8#64 = a.futPtr + 0x3e0#64 by bv_omega,
      split_uninit (a.futPtr + 0x3e0#64) 8 32 40,
      show (a.futPtr + 0x3e0#64) + 8#64 = a.futPtr + 0x3e8#64 by bv_omega,
      split_uninit (a.futPtr + 0x3e8#64) 8 24 32,
      show (a.futPtr + 0x3e8#64) + 8#64 = a.futPtr + 0x3f0#64 by bv_omega,
      split_uninit (a.futPtr + 0x3f0#64) 8 16 24,
      show (a.futPtr + 0x3f0#64) + 8#64 = a.futPtr + 0x3f8#64 by bv_omega,
      split_uninit (a.futPtr + 0x3f8#64) 8 8 16,
      show (a.futPtr + 0x3f8#64) + 8#64 = a.futPtr + 0x400#64 by bv_omega]
  have h448_sp : ptsToUninit (a.futPtr + 0x448#64) 0x20 =
      (ptsToUninit (a.futPtr + 0x448#64) 8 ∗ ptsToUninit (a.futPtr + 0x450#64) 8 ∗
       ptsToUninit (a.futPtr + 0x458#64) 8 ∗ ptsToUninit (a.futPtr + 0x460#64) 8) := by
    rw [split_uninit (a.futPtr + 0x448#64) 8 24 32,
      show (a.futPtr + 0x448#64) + 8#64 = a.futPtr + 0x450#64 by bv_omega,
      split_uninit (a.futPtr + 0x450#64) 8 16 24,
      show (a.futPtr + 0x450#64) + 8#64 = a.futPtr + 0x458#64 by bv_omega,
      split_uninit (a.futPtr + 0x458#64) 8 8 16,
      show (a.futPtr + 0x458#64) + 8#64 = a.futPtr + 0x460#64 by bv_omega]
  have hsp_pm : ptsToUninit (spF + 0xe0#64) 0xb80 =
      (ptsToUninit (spF + 0xe0#64) 0x2f0 ∗ ptsToUninit (spF + 0x3d0#64) 16 ∗
       ptsToUninit (spF + 0x3e0#64) 0x880) := by
    rw [split_uninit (spF + 0xe0#64) 0x2f0 0x890 0xb80,
      show (spF + 0xe0#64) + 0x2f0#64 = spF + 0x3d0#64 by bv_omega,
      split_uninit (spF + 0x3d0#64) 16 0x880 0x890,
      show (spF + 0x3d0#64) + 16#64 = spF + 0x3e0#64 by bv_omega]
  sep_rw [Entails.of_eq h3d8_sp]
  sep_rw [Entails.of_eq h448_sp]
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
  refine reaches_with_bug33Mdp bug33MdpWin_0724 0x724 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode1 hven1 => ?_
  have _ := hcode1
  have hv34 := hven1 bug33MdpWin_0724.id 0x34
  have hv54 := hven1 bug33MdpWin_0724.id 0x54
  have _ := hv34; have _ := hv54
  rw [regs_eq_of_fields r2
    { r2 with
      sp := spF, x8 := a.kyberPreKeyStorePtr, x9 := a.ctPtr,
      x10 := pl.atomAddr kyberPreKeyStoreVtAtom.id, x11 := a.preKeyStorePtr,
      x12 := a.remoteAddrPtr, x13 := pl.atomAddr preKeyStoreVtAtom.id,
      x14 := a.localAddrPtr, x15 := a.identityStorePtr,
      x16 := pl.atomAddr identityStoreVtAtom.id, x19 := a.futPtr,
      x20 := pl.atomAddr signedPreKeyStoreVtAtom.id,
      x22 := a.signedPreKeyStorePtr, x23 := a.futPtr + 0xe0#64,
      x24 := a.futPtr + 0x4d2#64, x26 := a.futPtr + 0x378#64,
      x29 := rb0.sp - 0x60#64 }
    (hsp := hsp2) (h8 := hx8) (h9 := hx9) (h10 := hx10) (h11 := hx11)
    (h12 := hx12) (h13 := hx13) (h14 := hx14) (h15 := hx15) (h16 := hx16)
    (h19 := hx19) (h20 := hx20) (h22 := hx22) (h23 := hx23) (h24 := hx24)
    (h26 := hx26) (h29 := hx29)]
  have hpa33 : mallocPhysCost 33 ≤ pa2 :=
    Nat.le_trans (by decide : mallocPhysCost 33 ≤ 200000) (by omega)
  have hsa33 : mallocSlotsCost 33 ≤ sa2 :=
    Nat.le_trans (by decide : mallocSlotsCost 33 ≤ 64) (by omega)
  have hst33 : 32 + m.mallocStackNeed ≤ rem := by omega
  sym_steps
  sym_call (liftBug33MdpSymOk bug33MdpWin_0724 0x724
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
  sym_call (liftBug33MdpSymOk bug33MdpWin_0724 0x724
    (hp.session_record_promote_matching_ok (spF + 0x3d0#64) (a.futPtr + 0xe0#64)
      rSer.x0 .full [] none pm.messageVersion.toNat pm.baseKey.serialize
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
  sym_steps; sym_bind_regs r7d8
  exit_mdp_to ctx 0x07d8#64
  refine reaches_with_bug33Mdp bug33MdpWin_07d8 0x7d8 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode2 _ => ?_
  have _ := hcode2
  sym_steps; sym_bind_regs r8ec
  exit_mdp_to ctx 0x08ec#64
  refine reaches_with_bug33Mdp bug33MdpWin_08ec 0x8ec 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode3 hven3 => ?_
  have _ := hcode3
  have hv10 := hven3 bug33MdpWin_08ec.id 0x10
  have _ := hv10
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  sym_steps
  sym_call (liftBug33MdpSymOk bug33MdpWin_08ec 0x8ec
    (ptsTo_drop_future_dealloc m rSer.x0 33 paP saP hpl hrt hm))
  sym_bind_regs rD; have hcsD := ‹CalleeSavedPreserved _ _›
  have hsimdD : SimdV10To15Eq rb0 rD :=
    simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_upd hsimdPm)) hcsD)
  sym_steps; sym_branch hv3
  · sym_bind_regs rDdc
    exit_mdp_to ctx 0x0ddc#64
    refine reaches_apply_sub hrepack_pm (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x3d0#64) 0#64 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u8 ((spF + 0x3d0#64) + 8#64) 0#8 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len ((spF + 0x3d0#64) + 9#64) 7 hpad7M
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x3d0#64) 8 1 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x3d0#64) 9 7 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xe0#64) 0x2f0 16 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xe0#64) 0x300 0x880 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre
      (by dsimp only [Bug33PpiEnv, ptsToU8, ptsToU64, spF]; sep_cancel)
      (hk paP saP rDdc (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl
        (simdV10To15Eq_upd hsimdD))
  · exfalso
    apply hver_ne3
    have hz : BitVec.zeroExtend 32 pm.messageVersion = 3#32 := bne_eq_false_iff_eq.mp hv3
    apply BitVec.eq_of_toNat_eq
    have ht := congrArg BitVec.toNat hz
    have hlt32 : pm.messageVersion.toNat < 2 ^ 32 := by have := pm.messageVersion.isLt; omega
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt32, BitVec.toNat_ofNat] at ht
    exact ht

end BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey1
