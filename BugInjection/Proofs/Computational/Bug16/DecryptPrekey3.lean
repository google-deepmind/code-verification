/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Bug16.DecryptPrekey0 -- proof-setup: allow-public-import
import BugInjection.Proofs.Computational.Bug16.DecryptPrekey1
import BugInjection.Proofs.Computational.Bug16.DecryptPrekey2
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.StoresDropSpe

/-!
# `Synthetic/Bug16` `message_decrypt_prekey::{closure#0}` Phase 3 & Outer `decrypt_prekey`

Proves Phase 3 (`+0x1784 → ret`: session clone, `bobSd1.sessionVersion ≠ pm.message.messageVersion`
version mismatch, `try_decrypt_from_record` error accumulation/drop, `"decryption failed"` error
packing, `SessionRecord` drop, and `Poll::Ready(Err)` return), composes Phases 1–3 into
`bug16_message_decrypt_prekey_closure_ok`, and wraps the `600`-byte outer
`bug16DecryptPrekeyAtom` into `bug16_decrypt_prekey_ok`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace BugInjection.Proofs.Computational.Bug16.DecryptPrekey3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  CodeAtomLoaded StackBelow Reaches emp regsOwn
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fdCredit fsEntries
  emp_sepConj sepConj_emp sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left
  sepConj_mono_right sepConj_elim_left sepConj_elim_right sepExists_intro sepExists_elim
  pure_sepConj_elim_left pure_sepConj_intro_left sepImp_intro sepImp_mp pers_dup ptsTo_append
  stackBelow_free_uninit
)
open AtomSep.ObjLink (CodeAtom LinkPlacement roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec rustDeallocSym)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.LibsignalSession (ShaCompress KeyPair IdentityKey PrivateKey)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage KyberPayload)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_f338034f43cf1bed19add95adef97012_20Atom
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word speTagBaseWord
  RustVecU8Own RustVecVecU8Own ProtoChainData ProtoChainOwn OptProtoChainOwn VecProtoChainOwn
  OptPendingPreKeyOwn OptPendingKyberOwn ProtoSessionData SessionStructureOwn
  OptSessionStructureOwn SessionRecordRawOwn SignalProtocolErrorAnyOwn
)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureSpec)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  DirOwn CliAddressOwn PreKeySignalMessageOwn PollReadyVecResultOwn
  addressTextBytes decimalBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom
  signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom
  DirValidRead SpkFileBounded dirGetOpt
  sessionsDirBytes identitiesDirBytes signedPreKeysDirBytes oneTimeKyberDirBytes
  lastResortKyberDirBytes idKeyPairFileBytes regIdFileBytes
  evalLoadSession evalPeerIdentity evalGetSignedPreKey evalGetKyberPreKey
  evalGetIdentityKeyPair evalGetLocalRegId
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (curveKeyPairDecode)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool kemKeyPairOpt)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (MdpArgsBlock peerTrustedBool)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (pair32_word64_bytes)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (rawVecGrowOneSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne shiftAtomPl_symAddr_apply
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  reaches_forget_ptsTo reaches_merge_uninit ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (
  dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  ptsToU64_pair_eq tryDecryptFromRecordClosureSpec
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  pure_eq_emp ofNat64_toNat ClonedVecParts pack_clonedVecParts
  max_malloc_req_lt_pow63 alloc_u8_pure memcpy_u8_pure
  ProtoChainCloneBounded
  reloc_protoChain
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  MdpSavedRegs SimdV10To15Eq simdV10To15Eq_step
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  reaches_pers_extract sepImp_mp_swap simdV10To15Eq_upd
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (
  Words96At ptsTo_eq_words96 peek_rustVecU8_len unpack_rustVecU8_nonempty
  repack_vec_empty repack_vec_nonempty peek_vecProtoChain_len protoChain_peek_cap
  pksm_peek_msgVer ClonedOptPpkParts ClonedOptPkpParts
  pack_clonedOptPpkParts pack_clonedOptPkpParts uninit_merge
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 (
  split_tail40_34ec repack_tail36_3558 split_ptsTo_48_q3
  pack_dec_failed_spe_wand lanon20_bytes_q0_b16
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpFrontArgs peerTrustedBool cs_of_fields
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter (MdpWakerCtxOwn)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word64 split_ptsTo_word128)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  spe_copy_tag_own reaches_forget_u8 reaches_forget_u64
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  ptsToU128_pair_eq readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  reaches_apply_sub
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open BugInjection.Proofs.Computational.Bug16.StoreSession (
  Bug16WritePre bug16WriteEntries bug16StoreSessionStackNeed
  bug16StoreSessionPhys bug16StoreSessionSlots
)
open BugInjection.Proofs.Computational.Bug16.DecryptPrekey0 (
  bug16ChainClonePhys bug16ChainCloneSlots
  bug16ChainCloneSpec_frameX16 bug16ChainCloneSpec_frameX30
  bug16MdpClosureAtom bug16DecryptPrekeyAtom
  b16Cst16Off40Atom b16Lanon20Atom
  b16DropSsAtomId b16DropSpeAtomId b16TryDecClosureAtomId b16ChainCloneAtomId
  Bug16MdpArgsValid Bug16MdpFutureInitOwn Bug16MdpDeps
  liftB16SymOk liftB16AtomOk reaches_with_b16Sub exit_b16Sub
  b16Win1784Atom b16Win1784Atom_ok b16Win195cAtom b16Win195cAtom_ok
  b16Win1ad8Atom b16Win1ad8Atom_ok b16Win1b30Atom b16Win1b30Atom_ok
  b16Win1b48Atom b16Win1b48Atom_ok b16Win1b94Atom b16Win1b94Atom_ok
  b16Win1ba4Atom b16Win1ba4Atom_ok b16Win1e80Atom b16Win1e80Atom_ok
  b16Win2da8Atom b16Win2da8Atom_ok b16Win3128Atom b16Win3128Atom_ok
  b16Win3364Atom b16Win3364Atom_ok b16Win3450Atom b16Win3450Atom_ok
  b16Win3584Atom b16Win3584Atom_ok b16Win35f4Atom b16Win35f4Atom_ok
)
open BugInjection.Proofs.Computational.Bug16.DecryptPrekey1 (
  b16_phase1a_load_session_ok b16_phase1b_trust_and_promote_ok
  b16_phase1c_get_spk_ok b16_phase1d_get_kpk_ok
)
open BugInjection.Proofs.Computational.Bug16.DecryptPrekey2 (
  b16_phase2a_id_kp_and_bob_ok b16_phase2b_bob_and_promote_ok
  b16_phase2c_drop_ppi_and_store_session_ok
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30
  bug16ChainCloneSpec_frameX16 bug16ChainCloneSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16

/-! ## 1. Small Pure & Spatial Helpers -/

private theorem regs_eq_of_fields (r r' : MachineRegs)
    (h0 : r.x0 = r'.x0 := by rfl) (h1 : r.x1 = r'.x1 := by rfl) (h2 : r.x2 = r'.x2 := by rfl)
    (h3 : r.x3 = r'.x3 := by rfl) (h4 : r.x4 = r'.x4 := by rfl) (h5 : r.x5 = r'.x5 := by rfl)
    (h6 : r.x6 = r'.x6 := by rfl) (h7 : r.x7 = r'.x7 := by rfl) (h8 : r.x8 = r'.x8 := by rfl)
    (h9 : r.x9 = r'.x9 := by rfl) (h10 : r.x10 = r'.x10 := by rfl) (h11 : r.x11 = r'.x11 := by rfl)
    (h12 : r.x12 = r'.x12 := by rfl) (h13 : r.x13 = r'.x13 := by rfl) (h14 : r.x14 = r'.x14 := by rfl)
    (h15 : r.x15 = r'.x15 := by rfl) (h16 : r.x16 = r'.x16 := by rfl) (h17 : r.x17 = r'.x17 := by rfl)
    (h18 : r.x18 = r'.x18 := by rfl) (h19 : r.x19 = r'.x19 := by rfl) (h20 : r.x20 = r'.x20 := by rfl)
    (h21 : r.x21 = r'.x21 := by rfl) (h22 : r.x22 = r'.x22 := by rfl) (h23 : r.x23 = r'.x23 := by rfl)
    (h24 : r.x24 = r'.x24 := by rfl) (h25 : r.x25 = r'.x25 := by rfl) (h26 : r.x26 = r'.x26 := by rfl)
    (h27 : r.x27 = r'.x27 := by rfl) (h28 : r.x28 = r'.x28 := by rfl) (h29 : r.x29 = r'.x29 := by rfl)
    (h30 : r.x30 = r'.x30 := by rfl) (hsp : r.sp = r'.sp := by rfl)
    (hps : r.pstate = r'.pstate := by rfl) (hfp : r.fpsr = r'.fpsr := by rfl)
    (hs : r.simd = r'.simd := by rfl) : r = r' := by
  cases r; cases r'; simp only [MachineRegs.mk.injEq]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, hsp, hps, hfp, hs⟩

private theorem split_uninit (p : BitVec 64) (m n mn : Nat) (h : m + n = mn := by decide)
    (hb : m + n ≤ 2 ^ 64 := by decide) :
    ptsToUninit p mn = (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) := by
  subst h; exact AtomSep.ptsToUninit_add (addr := p) (m := m) (n := n) hb

private theorem reaches_forget_ptsTo_len {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (p : BitVec 64) (n : Nat) {bs : List (BitVec 8)} (hl : bs.length = n)
    (hperm : P ⊢ ptsTo p .full bs ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p n ∗ R) post) : Reaches onExit pc P post :=
  reaches_forget_ptsTo p n hperm hl hk

private theorem reaches_forget_u32 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64) (v : BitVec 32)
    (hperm : P ⊢ ptsToU32 p .full v ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 4 ∗ R) post) : Reaches onExit pc P post :=
  reaches_forget_ptsTo p 4 (by dsimp only [ptsToU32] at hperm; exact hperm) (by simp) hk

private theorem reaches_mat_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64) (n : Nat)
    (hperm : P ⊢ ptsToUninit p n ∗ R)
    (hk : ∀ bs : List (BitVec 8), bs.length = n → Reaches onExit pc (ptsTo p .full bs ∗ R) post) :
    Reaches onExit pc P post :=
  LibsignalBinary.Proofs.Cli.RatchetEncrypt1.reaches_materialize_uninit p n hperm hk

private theorem reaches_mat_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64)
    (hperm : P ⊢ ptsToUninit p 8 ∗ R)
    (hk : ∀ w : BitVec 64, Reaches onExit pc (ptsToU64 p .full w ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_mat_uninit p 8 hperm fun bs hl => by
    have heq : ptsTo p .full bs = ptsToU64 p .full (word64OfBytesLE bs 0) := by
      dsimp only [ptsToU64]
      rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero,
        List.take_of_length_le (by omega)]
    rw [heq]; exact hk (word64OfBytesLE bs 0)

private theorem reaches_mat_u32 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64)
    (hperm : P ⊢ ptsToUninit p 4 ∗ R)
    (hk : ∀ w : BitVec 32, Reaches onExit pc (ptsToU32 p .full w ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_mat_uninit p 4 hperm fun bs hl => by
    have heq : ptsTo p .full bs = ptsToU32 p .full (word32OfBytesLE bs 0) := by
      dsimp only [ptsToU32]
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero,
        List.take_of_length_le (by omega)]
    rw [heq]; exact hk (word32OfBytesLE bs 0)

private theorem regIds_u32_pair_eq_u64 (p : BitVec 64) (r l : BitVec 32) :
    (ptsToU32 p .full r ∗ ptsToU32 (p + 4#64) .full l) =
      ptsToU64 p .full (BitVec.zeroExtend 64 r ||| (BitVec.zeroExtend 64 l <<< 32)) := by
  dsimp only [ptsToU32, ptsToU64]
  have h1 := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 r) (bs2 := leBytes32 l) (by simp)
  rw [show (leBytes32 r).length = 4 from rfl, show p + BitVec.ofNat 64 4 = p + 4#64 from rfl] at h1
  rw [← h1, (pair32_word64_bytes r l).2.2]

private theorem b16_lanon20_bytes_eq :
    b16Lanon20Atom.bytes = lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes := by decide

private theorem b16_cst16_40_bytes_eq :
    b16Cst16Off40Atom.bytes = leBytes64 0x8000000000000018#64 ++ leBytes64 17#64 := by decide

private theorem b16_leBytes128_word128_exact {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

private theorem b16_mul48_shift {n : Nat} (h48 : 48 * n < 2 ^ 63) :
    ((BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) <<< 4) = BitVec.ofNat 64 (48 * n) := by
  have h1 : (BitVec.ofNat 64 n).toNat = n := ofNat64_toNat (by omega)
  have h2 : (BitVec.ofNat 64 (48 * n)).toNat = 48 * n := ofNat64_toNat (by omega)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, h1, h2, Nat.shiftLeft_eq, Nat.reducePow]
  omega

private theorem b16_mul24_shift {n : Nat} (h24 : 24 * n < 2 ^ 64) :
    ((BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) <<< 3) = BitVec.ofNat 64 (24 * n) := by
  have h1 : (BitVec.ofNat 64 n).toNat = n := ofNat64_toNat (by omega)
  have h2 : (BitVec.ofNat 64 (24 * n)).toNat = 24 * n := ofNat64_toNat (by omega)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, h1, h2, Nat.shiftLeft_eq, Nat.reducePow]
  omega

private theorem b16_pack_empty_vecProtoChain (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (hbnd : p.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 8#64 ∗ ptsToU64 (p + 16#64) .full 0#64) ⊢
      VecProtoChainOwn block p .full [] := by
  unfold VecProtoChainOwn
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 8#64)
  rw [pure_eq_emp ⟨hbnd, Nat.le_refl 0, by decide, by decide, by decide, by decide, by decide⟩, emp_sepConj]
  simp only [↓reduceIte, sepConj_emp]; exact Entails.rfl

private theorem b16_pack_u64_tail40_eq_u128x3 (p w0 : BitVec 64) {bs40 : List (BitVec 8)}
    (hl40 : bs40.length = 40) :
    (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full bs40) =
      (ptsToU128 p .full (word128OfBytesLE (leBytes64 w0 ++ bs40) 0) ∗
        ptsToU128 (p + 16#64) .full (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 16) 0) ∗
        ptsToU128 (p + 32#64) .full (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 32) 0)) := by
  have hl48 : (leBytes64 w0 ++ bs40).length = 48 := by simp [hl40]
  have happ := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0) (bs2 := bs40) (by simp [hl40])
  rw [show (leBytes64 w0).length = 8 from rfl, show p + BitVec.ofNat 64 8 = p + 8#64 from rfl] at happ
  dsimp only [ptsToU64]; rw [← happ, split_ptsTo_48_q3 p hl48]

/-- Heap cost for Phase 3's single `SessionStructure` clone + `grow_one` + `"decryption failed"`. -/
@[expose] def bug16Phase3Phys (sd : ProtoSessionData) (sc : ProtoChainData)
    (pops : CliProtocolModelOps) : Nat :=
  mallocPhysCost sd.localIdentityPublic.length +
  mallocPhysCost sd.remoteIdentityPublic.length +
  mallocPhysCost sd.rootKey.length +
  bug16ChainClonePhys sc +
  mallocPhysCost sd.aliceBaseKey.length +
  mallocPhysCost sd.pqRatchetState.length +
  pops.callPhys +
  mallocPhysCost 17

/-- Slot cost for Phase 3. -/
@[expose] def bug16Phase3Slots (sd : ProtoSessionData) (sc : ProtoChainData)
    (pops : CliProtocolModelOps) : Nat :=
  mallocSlotsCost sd.localIdentityPublic.length +
  mallocSlotsCost sd.remoteIdentityPublic.length +
  mallocSlotsCost sd.rootKey.length +
  bug16ChainCloneSlots sc +
  mallocSlotsCost sd.aliceBaseKey.length +
  mallocSlotsCost sd.pqRatchetState.length +
  pops.callSlots +
  mallocSlotsCost 17

/-- Stack budget for Phase 3 (post-`sub sp, #0xca0`). -/
@[expose] def bug16Phase3Stack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) : Nat :=
  432 + pops.callStack + m.mallocStackNeed + m.freeStackNeed + m.reallocStackNeed

/-! ## 2. Phase 3a1: Clone Front (`+0x1784 → +0x1ba4`) -/

set_option maxHeartbeats 600000 in
/-- Steps `+0x1784 → +0x1ba4`: initializes `errs`, reads `pm.message.messageVersion`, clones
`localIdentityPublic`, `remoteIdentityPublic`, `rootKey`, and `senderChain = some sc`, and skips
empty `receiverChains`, `pendingPreKey = none`, and `pendingKyberPreKey = none`. -/
private theorem b16_phase3a1_clone_front_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp}
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 r7 : MachineRegs} {rem pa7 sa7 : Nat} {dqCt : Dfrac}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {bobSd1 : ProtoSessionData} {sc : ProtoChainData}
    {post : BitVec 64 → SepProp}
    (ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : bug16Phase3Stack m pops ≤ rem)
    (hpa7 : bug16Phase3Phys bobSd1 sc pops ≤ pa7) (hsa7 : bug16Phase3Slots bobSd1 sc pops ≤ sa7)
    (hsc : bobSd1.senderChain = some sc) (hrc : bobSd1.receiverChains = [])
    (hppk : bobSd1.pendingPreKey = none) (hpkp : bobSd1.pendingKyberPreKey = none)
    (hsc_bnd : ProtoChainCloneBounded sc)
    (hloc_ne : bobSd1.localIdentityPublic.length ≠ 0) (hloc_max : bobSd1.localIdentityPublic.length ≤ MAX_MALLOC_REQ)
    (hrem_ne : bobSd1.remoteIdentityPublic.length ≠ 0) (hrem_max : bobSd1.remoteIdentityPublic.length ≤ MAX_MALLOC_REQ)
    (hrk_ne : bobSd1.rootKey.length ≠ 0) (hrk_max : bobSd1.rootKey.length ≤ MAX_MALLOC_REQ)
    (hsp : r7.sp = rb0.sp - 0xd10#64) (hx19 : r7.x19 = a.futPtr) (hx20 : r7.x20 = a.pollSretPtr)
    (hx25 : r7.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64) (hx27 : r7.x27 = a.cxPtr)
    (hx28 : r7.x28 = (rb0.sp - 0xd10#64) + 0x210#64) (hx29 : r7.x29 = rb0.sp - 0x60#64)
    (hsimd7 : SimdV10To15Eq rb0 r7)
    (hk : ∀ o1 o2 o3 scW0 (scTail96 : List (BitVec 8)) (rBa4 : MachineRegs),
      scTail96.length = 96 →
      rBa4.sp = rb0.sp - 0xd10#64 → rBa4.x19 = a.futPtr → rBa4.x20 = a.pollSretPtr →
      rBa4.x22 = vecNoneNicheWord → rBa4.x23 = 8#64 → rBa4.x24 = vecNoneNicheWord →
      rBa4.x27 = 0#64 → rBa4.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rBa4 →
      let spF := rb0.sp - 0xd10#64
      let pa8 := pa7 - mallocPhysCost bobSd1.localIdentityPublic.length -
        mallocPhysCost bobSd1.remoteIdentityPublic.length -
        mallocPhysCost bobSd1.rootKey.length - bug16ChainClonePhys sc
      let sa8 := sa7 - mallocSlotsCost bobSd1.localIdentityPublic.length -
        mallocSlotsCost bobSd1.remoteIdentityPublic.length -
        mallocSlotsCost bobSd1.rootKey.length - bug16ChainCloneSlots sc
      Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x1ba4#64)
        (ctx ∗ regsOwn rBa4 ∗ StackBelow spF rem ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd1) ∗
          ptsToUninit spF 0x28 ∗
          ptsToU64 (spF + 0x28#64) .full (BitVec.ofNat 64 bobSd1.remoteIdentityPublic.length) ∗
          ptsToU64 (spF + 0x30#64) .full scW0 ∗
          ptsToU64 (spF + 0x38#64) .full o3 ∗
          ptsToUninit (spF + 0x40#64) 4 ∗
          ptsToU32 (spF + 0x44#64) .full bobSd1.previousCounter ∗
          ptsToU64 (spF + 0x48#64) .full (BitVec.ofNat 64 bobSd1.rootKey.length) ∗
          ptsToU64 (spF + 0x50#64) .full (a.futPtr + 0xf8#64) ∗
          ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xe0#64) ∗
          ptsToU64 (spF + 0x60#64) .full (BitVec.ofNat 64 bobSd1.localIdentityPublic.length) ∗
          ptsToUninit (spF + 0x68#64) 16 ∗
          ptsToU64 (spF + 0x78#64) .full a.localAddrPtr ∗
          ptsToU32 (spF + 0x80#64) .full bobSd1.sessionVersion ∗
          ptsToUninit (spF + 0x84#64) 0x14 ∗
          ptsToU64 (spF + 0x98#64) .full a.ctPtr ∗
          ptsToUninit (spF + 0xa0#64) 8 ∗
          ptsToU32 (spF + 0xa8#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
          ptsToUninit (spF + 0xac#64) 4 ∗
          ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
          ptsToU64 (spF + 0xb8#64) .full o2 ∗
          ptsToU64 (spF + 0xc0#64) .full o1 ∗
          ptsToUninit (spF + 0xc8#64) 0x308 ∗
          ptsToU64 (spF + 0x3d0#64) .full a.remoteAddrPtr ∗
          ptsToUninit (spF + 0x3d8#64) 4 ∗
          ptsToU8 (spF + 0x3dc#64) .full 3#8 ∗
          ptsToUninit (spF + 0x3dd#64) 3 ∗
          ptsToU64 (spF + 0x3e0#64) .full (spF + 0x3dc#64) ∗
          ptsToU64 (spF + 0x3e8#64) .full a.ctPtr ∗
          ptsToU64 (spF + 0x3f0#64) .full (spF + 0x3d0#64) ∗
          ptsToU64 (spF + 0x3f8#64) .full 0#64 ∗
          ptsToU64 (spF + 0x400#64) .full 8#64 ∗
          ptsToU64 (spF + 0x408#64) .full 0#64 ∗
          ptsToUninit (spF + 0x410#64) 0x550 ∗
          Words96At (spF + 0x960#64) scTail96 ∗
          ptsToUninit (spF + 0x9c0#64) 0x2e0 ∗
          ClonedVecParts m.Block o1 bobSd1.localIdentityPublic ∗
          ClonedVecParts m.Block o2 bobSd1.remoteIdentityPublic ∗
          ClonedVecParts m.Block o3 bobSd1.rootKey ∗
          ((ptsToU64 (spF + 0xb50#64) .full scW0 ∗ Words96At (spF + 0xb58#64) scTail96) -∗
            OptProtoChainOwn m.Block (spF + 0xb50#64) .full (some sc)) ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          m.Heap pa8 sa8 ∗ Frame) post) :
    let spF := rb0.sp - 0xd10#64
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x1784#64)
      (ctx ∗ regsOwn r7 ∗ StackBelow spF rem ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd1) ∗
        ptsToUninit spF 0xca0 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        m.Heap pa7 sa7 ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xd10#64
  have hloc_63 : bobSd1.localIdentityPublic.length < 2 ^ 63 := Nat.lt_of_le_of_lt hloc_max max_malloc_req_lt_pow63
  have hrem_63 : bobSd1.remoteIdentityPublic.length < 2 ^ 63 := Nat.lt_of_le_of_lt hrem_max max_malloc_req_lt_pow63
  have hrk_63 : bobSd1.rootKey.length < 2 ^ 63 := Nat.lt_of_le_of_lt hrk_max max_malloc_req_lt_pow63
  have hfut_lt : a.futPtr.toNat + 0x7e8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hrem_a : m.mallocStackNeed ≤ rem := by dsimp only [bug16Phase3Stack] at hrem; omega
  have hrem_ch : 208 + m.mallocStackNeed ≤ rem := by dsimp only [bug16Phase3Stack] at hrem; omega
  have hpa_c : mallocPhysCost bobSd1.localIdentityPublic.length +
      mallocPhysCost bobSd1.remoteIdentityPublic.length +
      mallocPhysCost bobSd1.rootKey.length + bug16ChainClonePhys sc ≤ pa7 := by
    dsimp only [bug16Phase3Phys] at hpa7; omega
  have hsa_c : mallocSlotsCost bobSd1.localIdentityPublic.length +
      mallocSlotsCost bobSd1.remoteIdentityPublic.length +
      mallocSlotsCost bobSd1.rootKey.length + bug16ChainCloneSlots sc ≤ sa7 := by
    dsimp only [bug16Phase3Slots] at hsa7; omega
  -- Split MdpArgsBlock [0x70..0x88] for ldp x10, x8, [x19, #0x70] and ldr x9, [x19, #0x80]
  have harg70 : MdpArgsBlock pl (a.futPtr + 0x70#64) a =
      (ptsTo (a.futPtr + 0x70#64) .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr) ∗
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
        ptsToU64 (a.futPtr + 0xd8#64) .full a.csprngPtr) := by
    dsimp only [MdpArgsBlock]
    rw [← ptsToU64_pair_eq (a.futPtr + 0x70#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  sep_rw [Entails.of_eq harg70]
  -- Split stack[0..0xca0] into all Phase 3a1 target slots
  have hsp_sp : ptsToUninit spF 0xca0 =
      (ptsToUninit spF 0x28 ∗ ptsToUninit (spF + 0x28#64) 8 ∗ ptsToUninit (spF + 0x30#64) 8 ∗
        ptsToUninit (spF + 0x38#64) 8 ∗ ptsToUninit (spF + 0x40#64) 4 ∗
        ptsToUninit (spF + 0x44#64) 4 ∗ ptsToUninit (spF + 0x48#64) 8 ∗
        ptsToUninit (spF + 0x50#64) 16 ∗ ptsToUninit (spF + 0x60#64) 8 ∗
        ptsToUninit (spF + 0x68#64) 16 ∗ ptsToUninit (spF + 0x78#64) 8 ∗
        ptsToUninit (spF + 0x80#64) 4 ∗ ptsToUninit (spF + 0x84#64) 0x14 ∗
        ptsToUninit (spF + 0x98#64) 8 ∗ ptsToUninit (spF + 0xa0#64) 8 ∗
        ptsToUninit (spF + 0xa8#64) 4 ∗ ptsToUninit (spF + 0xac#64) 4 ∗
        ptsToUninit (spF + 0xb0#64) 8 ∗ ptsToUninit (spF + 0xb8#64) 8 ∗
        ptsToUninit (spF + 0xc0#64) 8 ∗ ptsToUninit (spF + 0xc8#64) 0x308 ∗
        ptsToUninit (spF + 0x3d0#64) 8 ∗ ptsToUninit (spF + 0x3d8#64) 4 ∗
        ptsToUninit (spF + 0x3dc#64) 1 ∗ ptsToUninit (spF + 0x3dd#64) 3 ∗
        ptsToUninit (spF + 0x3e0#64) 8 ∗ ptsToUninit (spF + 0x3e8#64) 8 ∗
        ptsToUninit (spF + 0x3f0#64) 8 ∗ ptsToUninit (spF + 0x3f8#64) 8 ∗
        ptsToUninit (spF + 0x400#64) 8 ∗ ptsToUninit (spF + 0x408#64) 8 ∗
        ptsToUninit (spF + 0x410#64) 104 ∗ ptsToUninit (spF + 0x478#64) 0x4e8 ∗
        ptsToUninit (spF + 0x960#64) 32 ∗ ptsToUninit (spF + 0x980#64) 32 ∗
        ptsToUninit (spF + 0x9a0#64) 32 ∗ ptsToUninit (spF + 0x9c0#64) 0x2e0) := by
    rw [split_uninit spF 0x28 0xc78 0xca0,
      split_uninit (spF + 0x28#64) 8 0xc70 0xc78, show (spF + 0x28#64) + 8#64 = spF + 0x30#64 by bv_omega,
      split_uninit (spF + 0x30#64) 8 0xc68 0xc70, show (spF + 0x30#64) + 8#64 = spF + 0x38#64 by bv_omega,
      split_uninit (spF + 0x38#64) 8 0xc60 0xc68, show (spF + 0x38#64) + 8#64 = spF + 0x40#64 by bv_omega,
      split_uninit (spF + 0x40#64) 4 0xc5c 0xc60, show (spF + 0x40#64) + 4#64 = spF + 0x44#64 by bv_omega,
      split_uninit (spF + 0x44#64) 4 0xc58 0xc5c, show (spF + 0x44#64) + 4#64 = spF + 0x48#64 by bv_omega,
      split_uninit (spF + 0x48#64) 8 0xc50 0xc58, show (spF + 0x48#64) + 8#64 = spF + 0x50#64 by bv_omega,
      split_uninit (spF + 0x50#64) 16 0xc40 0xc50, show (spF + 0x50#64) + 16#64 = spF + 0x60#64 by bv_omega,
      split_uninit (spF + 0x60#64) 8 0xc38 0xc40, show (spF + 0x60#64) + 8#64 = spF + 0x68#64 by bv_omega,
      split_uninit (spF + 0x68#64) 16 0xc28 0xc38, show (spF + 0x68#64) + 16#64 = spF + 0x78#64 by bv_omega,
      split_uninit (spF + 0x78#64) 8 0xc20 0xc28, show (spF + 0x78#64) + 8#64 = spF + 0x80#64 by bv_omega,
      split_uninit (spF + 0x80#64) 4 0xc1c 0xc20, show (spF + 0x80#64) + 4#64 = spF + 0x84#64 by bv_omega,
      split_uninit (spF + 0x84#64) 0x14 0xc08 0xc1c, show (spF + 0x84#64) + 0x14#64 = spF + 0x98#64 by bv_omega,
      split_uninit (spF + 0x98#64) 8 0xc00 0xc08, show (spF + 0x98#64) + 8#64 = spF + 0xa0#64 by bv_omega,
      split_uninit (spF + 0xa0#64) 8 0xbf8 0xc00, show (spF + 0xa0#64) + 8#64 = spF + 0xa8#64 by bv_omega,
      split_uninit (spF + 0xa8#64) 4 0xbf4 0xbf8, show (spF + 0xa8#64) + 4#64 = spF + 0xac#64 by bv_omega,
      split_uninit (spF + 0xac#64) 4 0xbf0 0xbf4, show (spF + 0xac#64) + 4#64 = spF + 0xb0#64 by bv_omega,
      split_uninit (spF + 0xb0#64) 8 0xbe8 0xbf0, show (spF + 0xb0#64) + 8#64 = spF + 0xb8#64 by bv_omega,
      split_uninit (spF + 0xb8#64) 8 0xbe0 0xbe8, show (spF + 0xb8#64) + 8#64 = spF + 0xc0#64 by bv_omega,
      split_uninit (spF + 0xc0#64) 8 0xbd8 0xbe0, show (spF + 0xc0#64) + 8#64 = spF + 0xc8#64 by bv_omega,
      split_uninit (spF + 0xc8#64) 0x308 0x8d0 0xbd8, show (spF + 0xc8#64) + 0x308#64 = spF + 0x3d0#64 by bv_omega,
      split_uninit (spF + 0x3d0#64) 8 0x8c8 0x8d0, show (spF + 0x3d0#64) + 8#64 = spF + 0x3d8#64 by bv_omega,
      split_uninit (spF + 0x3d8#64) 4 0x8c4 0x8c8, show (spF + 0x3d8#64) + 4#64 = spF + 0x3dc#64 by bv_omega,
      split_uninit (spF + 0x3dc#64) 1 0x8c3 0x8c4, show (spF + 0x3dc#64) + 1#64 = spF + 0x3dd#64 by bv_omega,
      split_uninit (spF + 0x3dd#64) 3 0x8c0 0x8c3, show (spF + 0x3dd#64) + 3#64 = spF + 0x3e0#64 by bv_omega,
      split_uninit (spF + 0x3e0#64) 8 0x8b8 0x8c0, show (spF + 0x3e0#64) + 8#64 = spF + 0x3e8#64 by bv_omega,
      split_uninit (spF + 0x3e8#64) 8 0x8b0 0x8b8, show (spF + 0x3e8#64) + 8#64 = spF + 0x3f0#64 by bv_omega,
      split_uninit (spF + 0x3f0#64) 8 0x8a8 0x8b0, show (spF + 0x3f0#64) + 8#64 = spF + 0x3f8#64 by bv_omega,
      split_uninit (spF + 0x3f8#64) 8 0x8a0 0x8a8, show (spF + 0x3f8#64) + 8#64 = spF + 0x400#64 by bv_omega,
      split_uninit (spF + 0x400#64) 8 0x898 0x8a0, show (spF + 0x400#64) + 8#64 = spF + 0x408#64 by bv_omega,
      split_uninit (spF + 0x408#64) 8 0x890 0x898, show (spF + 0x408#64) + 8#64 = spF + 0x410#64 by bv_omega,
      split_uninit (spF + 0x410#64) 104 0x828 0x890, show (spF + 0x410#64) + 104#64 = spF + 0x478#64 by bv_omega,
      split_uninit (spF + 0x478#64) 0x4e8 0x340 0x828, show (spF + 0x478#64) + 0x4e8#64 = spF + 0x960#64 by bv_omega,
      split_uninit (spF + 0x960#64) 32 0x320 0x340, show (spF + 0x960#64) + 32#64 = spF + 0x980#64 by bv_omega,
      split_uninit (spF + 0x980#64) 32 0x300 0x320, show (spF + 0x980#64) + 32#64 = spF + 0x9a0#64 by bv_omega,
      split_uninit (spF + 0x9a0#64) 32 0x2e0 0x300, show (spF + 0x9a0#64) + 32#64 = spF + 0x9c0#64 by bv_omega]
  sep_rw [Entails.of_eq hsp_sp]
  -- Unpack SessionRecordRawOwn & peek pm.message.messageVersion
  refine reaches_apply_sub (pksm_peek_msgVer m.Block a.ctPtr dqCt pm innerAddrs)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, SessionStructureOwn]
  sym_open_inv as ⟨hsr_368, hss_344⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Peek localIdentityPublic cap (non-niche) and unpack nonempty buf/len
  have hloc_unp : RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full bobSd1.localIdentityPublic ⊢
      ∃ₛ cap1 buf1, ⌜cap1 < 2 ^ 63 ∧ buf1.toNat + bobSd1.localIdentityPublic.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 cap1) ∗
        ptsToU64 (a.futPtr + 0x100#64) .full buf1 ∗
        ptsToU64 (a.futPtr + 0x108#64) .full (BitVec.ofNat 64 bobSd1.localIdentityPublic.length) ∗
        ptsTo buf1 .full bobSd1.localIdentityPublic ∗
        ((ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 cap1) ∗
          ptsToU64 (a.futPtr + 0x100#64) .full buf1 ∗
          ptsToU64 (a.futPtr + 0x108#64) .full (BitVec.ofNat 64 bobSd1.localIdentityPublic.length) ∗
          ptsTo buf1 .full bobSd1.localIdentityPublic) -∗
          RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full bobSd1.localIdentityPublic) := by
    unfold RustVecU8Own; refine sepExists_elim fun cap1 => sepExists_elim fun buf1 => ?_
    refine pure_sepConj_elim_left fun ⟨hp24, hle, hc63, hne, hbnd⟩ => ?_
    have hcnz : cap1 ≠ 0 := by omega
    simp only [hcnz, ↓reduceIte]
    refine Entails.trans ?_ (sepExists_intro _ cap1); refine Entails.trans ?_ (sepExists_intro _ buf1)
    rw [pure_eq_emp ⟨hc63, by omega⟩, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
      ptsToU64 (a.futPtr + 248#64) .full _ ∗ ptsToU64 (a.futPtr + 256#64) .full _ ∗
      ptsToU64 (a.futPtr + 264#64) .full _ ∗ ptsTo buf1 .full _ ∗ _)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))))
    refine Entails.trans ?_ (sepExists_intro _ cap1); refine Entails.trans ?_ (sepExists_intro _ buf1)
    rw [pure_eq_emp ⟨hp24, hle, hc63, hne, hbnd⟩, emp_sepConj]
    simp only [hcnz, ↓reduceIte]; sep_perm
  refine reaches_apply_sub hloc_unp (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨cap1, buf1, hcap1_63, hbuf1_bnd⟩
  -- Window 1: +0x1784..+0x1820
  refine reaches_with_b16Sub b16Win1784Atom 0x1784 0 d.mdp_code d.no_veneers b16Win1784Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode1 hven1 => ?_
  have _ := hcode1
  have hv74 := hven1 b16Win1784Atom.id 0x74; have hv80 := hven1 b16Win1784Atom.id 0x80
  have hv94 := hven1 b16Win1784Atom.id 0x94
  have _ := hv74; have _ := hv80; have _ := hv94
  rw [regs_eq_of_fields r7
    { r7 with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x25 := spF + 0x3a0#64, x27 := a.cxPtr, x28 := spF + 0x210#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hsp) (h19 := hx19) (h20 := hx20) (h25 := hx25) (h27 := hx27) (h28 := hx28) (h29 := hx29)]
  have hcap1_n1 : BitVec.ofNat 64 cap1 + 1#64 ≠ 0#64 := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, ofNat64_toNat (by omega)] at ht; simp at ht; omega
  have hloc_nz64 : BitVec.ofNat 64 bobSd1.localIdentityPublic.length ≠ 0#64 :=
    fun h => hloc_ne ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr h))
  sym_steps to 0x60; sym_branch hbr_none
  · exact False.elim (hcap1_n1 (by simpa using hbr_none))
  sym_steps to 0x6c; sym_branch hbr_l1z
  · exact False.elim (hloc_nz64 (by simpa using hbr_l1z))
  sym_steps to 0x74
  sym_call (liftB16SymOk b16Win1784Atom 0x1784 d.no_alloc_shim_ok)
  sym_bind_regs rS1; have hcsS1 := ‹CalleeSavedPreserved _ _›
  have hsimdS1 : SimdV10To15Eq rb0 rS1 := simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimd7) hcsS1)
  sym_steps to 0x80
  have ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (by omega) hloc_max (by omega : mallocPhysCost bobSd1.localIdentityPublic.length ≤ pa7)
    (by omega : mallocSlotsCost bobSd1.localIdentityPublic.length ≤ sa7)
  sym_call (liftB16SymOk b16Win1784Atom 0x1784 (d.alloc_ok pa7 sa7))
  sym_bind_regs rA1; have hcsA1 := ‹CalleeSavedPreserved _ _›
  have hsimdA1 : SimdV10To15Eq rb0 rA1 := simdV10To15Eq_upd (simdV10To15Eq_step hsimdS1 hcsA1)
  sym_open_inv as ⟨ho1_ne, ho1_al, _, ho1_bnd⟩
  rw [ofNat64_toNat (by omega : bobSd1.localIdentityPublic.length < 2 ^ 64)] at ho1_bnd ⊢
  have ⟨_, _, _⟩ := memcpy_u8_pure hloc_max ho1_bnd hbuf1_bnd
  sym_steps to 0x84; sym_branch hbr_a1z
  · exact False.elim (ho1_ne (by simpa using hbr_a1z))
  sym_steps to 0x94
  sym_call (liftB16SymOk b16Win1784Atom 0x1784 (d.memcpy_uninit_ok .full bobSd1.localIdentityPublic))
  sym_bind_regs rM1; have hcsM1 := ‹CalleeSavedPreserved _ _›
  have hsimdM1 : SimdV10To15Eq rb0 rM1 := simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdA1) hcsM1)
  sym_steps; sym_bind_regs r95c
  exit_b16_to ctx 0x195c#64
  -- Repack localIdentityPublic & build ClonedVecParts o1
  refine reaches_apply_sub (sepImp_mp_swap
      (ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 cap1) ∗
        ptsToU64 (a.futPtr + 0x100#64) .full buf1 ∗
        ptsToU64 (a.futPtr + 0x108#64) .full (BitVec.ofNat 64 bobSd1.localIdentityPublic.length) ∗
        ptsTo buf1 .full bobSd1.localIdentityPublic)
      (RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full bobSd1.localIdentityPublic))
    (by sep_frame; exact Entails.rfl) ?_
  have hcl1 : (ptsTo rA1.x0 .full bobSd1.localIdentityPublic ∗
      m.Block rA1.x0 bobSd1.localIdentityPublic.length) ⊢
      ClonedVecParts m.Block rA1.x0 bobSd1.localIdentityPublic :=
    LibsignalBinary.Proofs.Cli.HandshakeClone0.clonedVecParts_nonempty hloc_ne hloc_63 ho1_ne ho1_bnd
  refine reaches_apply_sub hcl1 (by sep_frame; exact Entails.rfl) ?_
  -- Unpack remoteIdentityPublic & rootKey, peek senderChain cap and receiverChains len
  refine reaches_apply_sub (unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x110#64)
      bobSd1.remoteIdentityPublic hrem_ne) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨buf2, hbuf2_bnd⟩
  refine reaches_apply_sub (unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x128#64)
      bobSd1.rootKey hrk_ne) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨buf3, hbuf3_bnd⟩
  rw [hsc, hrc]; dsimp only [OptProtoChainOwn]
  refine reaches_apply_sub (protoChain_peek_cap m.Block (a.futPtr + 0x188#64) sc)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨scCap, hscCap63⟩
  refine reaches_apply_sub (peek_vecProtoChain_len m.Block (a.futPtr + 0x140#64) [])
    (by sep_frame; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Window 2: +0x195c..+0x1a40
  refine reaches_with_b16Sub b16Win195cAtom 0x195c 0 d.mdp_code d.no_veneers b16Win195cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode2 hven2 => ?_
  have _ := hcode2
  have hv10 := hven2 b16Win195cAtom.id 0x10; have hv1c := hven2 b16Win195cAtom.id 0x1c
  have hv30 := hven2 b16Win195cAtom.id 0x30; have hv4c := hven2 b16Win195cAtom.id 0x4c
  have hv58 := hven2 b16Win195cAtom.id 0x58; have hv6c := hven2 b16Win195cAtom.id 0x6c
  have hv98 := hven2 b16Win195cAtom.id 0x98
  have _ := hv10; have _ := hv1c; have _ := hv30; have _ := hv4c
  have _ := hv58; have _ := hv6c; have _ := hv98
  have hrem_nz64 : BitVec.ofNat 64 bobSd1.remoteIdentityPublic.length ≠ 0#64 :=
    fun h => hrem_ne ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr h))
  have hrk_nz64 : BitVec.ofNat 64 bobSd1.rootKey.length ≠ 0#64 :=
    fun h => hrk_ne ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr h))
  have hscCap_n1 : BitVec.ofNat 64 scCap + 1#64 ≠ 0#64 := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, ofNat64_toNat (by omega)] at ht; simp at ht; omega
  sym_steps to 0x08; sym_branch hbr_l2z
  · exact False.elim (hrem_nz64 (by simpa using hbr_l2z))
  sym_steps to 0x10
  sym_call (liftB16SymOk b16Win195cAtom 0x195c d.no_alloc_shim_ok)
  sym_bind_regs rS2; have hcsS2 := ‹CalleeSavedPreserved _ _›
  have hsimdS2 : SimdV10To15Eq rb0 rS2 := simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdM1) hcsS2)
  sym_steps to 0x1c
  set pa7_1 := pa7 - mallocPhysCost bobSd1.localIdentityPublic.length
  set sa7_1 := sa7 - mallocSlotsCost bobSd1.localIdentityPublic.length
  have ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (by omega) hrem_max (by omega : mallocPhysCost bobSd1.remoteIdentityPublic.length ≤ pa7_1)
    (by omega : mallocSlotsCost bobSd1.remoteIdentityPublic.length ≤ sa7_1)
  sym_call (liftB16SymOk b16Win195cAtom 0x195c (d.alloc_ok pa7_1 sa7_1))
  sym_bind_regs rA2; have hcsA2 := ‹CalleeSavedPreserved _ _›
  have hsimdA2 : SimdV10To15Eq rb0 rA2 := simdV10To15Eq_upd (simdV10To15Eq_step hsimdS2 hcsA2)
  sym_open_inv as ⟨ho2_ne, ho2_al, _, ho2_bnd⟩
  rw [ofNat64_toNat (by omega : bobSd1.remoteIdentityPublic.length < 2 ^ 64)] at ho2_bnd ⊢
  have ⟨_, _, _⟩ := memcpy_u8_pure hrem_max ho2_bnd hbuf2_bnd
  sym_steps to 0x20; sym_branch hbr_a2z
  · exact False.elim (ho2_ne (by simpa using hbr_a2z))
  sym_steps to 0x30
  sym_call (liftB16SymOk b16Win195cAtom 0x195c (d.memcpy_uninit_ok .full bobSd1.remoteIdentityPublic))
  sym_bind_regs rM2; have hcsM2 := ‹CalleeSavedPreserved _ _›
  have hsimdM2 : SimdV10To15Eq rb0 rM2 := simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdA2) hcsM2)
  sym_steps to 0x44; sym_branch hbr_l3z
  · exact False.elim (hrk_nz64 (by simpa using hbr_l3z))
  sym_steps to 0x4c
  sym_call (liftB16SymOk b16Win195cAtom 0x195c d.no_alloc_shim_ok)
  sym_bind_regs rS3; have hcsS3 := ‹CalleeSavedPreserved _ _›
  have hsimdS3 : SimdV10To15Eq rb0 rS3 := simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdM2) hcsS3)
  sym_steps to 0x58
  set pa7_2 := pa7_1 - mallocPhysCost bobSd1.remoteIdentityPublic.length
  set sa7_2 := sa7_1 - mallocSlotsCost bobSd1.remoteIdentityPublic.length
  have ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (by omega) hrk_max (by omega : mallocPhysCost bobSd1.rootKey.length ≤ pa7_2)
    (by omega : mallocSlotsCost bobSd1.rootKey.length ≤ sa7_2)
  sym_call (liftB16SymOk b16Win195cAtom 0x195c (d.alloc_ok pa7_2 sa7_2))
  sym_bind_regs rA3; have hcsA3 := ‹CalleeSavedPreserved _ _›
  have hsimdA3 : SimdV10To15Eq rb0 rA3 := simdV10To15Eq_upd (simdV10To15Eq_step hsimdS3 hcsA3)
  sym_open_inv as ⟨ho3_ne, ho3_al, _, ho3_bnd⟩
  rw [ofNat64_toNat (by omega : bobSd1.rootKey.length < 2 ^ 64)] at ho3_bnd ⊢
  have ⟨_, _, _⟩ := memcpy_u8_pure hrk_max ho3_bnd hbuf3_bnd
  sym_steps to 0x5c; sym_branch hbr_a3z
  · exact False.elim (ho3_ne (by simpa using hbr_a3z))
  sym_steps to 0x6c
  sym_call (liftB16SymOk b16Win195cAtom 0x195c (d.memcpy_uninit_ok .full bobSd1.rootKey))
  sym_bind_regs rM3; have hcsM3 := ‹CalleeSavedPreserved _ _›
  have hsimdM3 : SimdV10To15Eq rb0 rM3 := simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdA3) hcsM3)
  sym_steps to 0x8c; sym_branch hbr_sc
  · exact False.elim (hscCap_n1 (by simpa using hbr_sc))
  -- Restore ProtoChainOwn at a.futPtr + 0x188 before calling d.chain_clone_ok
  refine reaches_apply_sub (sepImp_mp_swap
      (ptsToU64 (a.futPtr + 0x188#64) .full (BitVec.ofNat 64 scCap))
      (ProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc))
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x98
  set pa7_3 := pa7_2 - mallocPhysCost bobSd1.rootKey.length
  set sa7_3 := sa7_2 - mallocSlotsCost bobSd1.rootKey.length
  sym_call (liftB16AtomOk b16Win195cAtom 0x195c
    (d.chain_clone_ok (spF + 0x410#64) (a.futPtr + 0x188#64) .full sc pa7_3 sa7_3))
  sym_bind_regs rCh; have hcsCh := ‹CalleeSavedPreserved _ _›
  have hsimdCh : SimdV10To15Eq rb0 rCh := simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdM3) hcsCh)
  -- Relocate cloned ProtoChainOwn from spF + 0x410 to spF + 0xb50 via reloc_protoChain
  have hrel_sc := reloc_protoChain m.Block .full sc (spF + 0x410#64) (spF + 0xb50#64) (by bv_omega)
  refine reaches_apply_sub hrel_sc (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨scBs, hscBs_len⟩
  have hsc_sp : ptsTo (spF + 0x410#64) .full scBs =
      (ptsToU64 (spF + 0x410#64) .full (word64OfBytesLE scBs 0) ∗
        Words96At (spF + 0x418#64) (scBs.drop 8)) := by
    rw [split_ptsTo_word64 (spF + 0x410#64) (n := 96) hscBs_len,
      show (spF + 0x410#64) + 8#64 = spF + 0x418#64 by bv_omega,
      ptsTo_eq_words96 (spF + 0x418#64) (by simp [hscBs_len])]
  sep_rw [Entails.of_eq hsc_sp]
  dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Note: x25 = spF + 0x3a0, so [x25 + 0x78..0xc8] = [spF + 0x418..0x468]!
  sym_steps; sym_bind_regs rAd8
  exit_b16_to ctx 0x1ad8#64
  -- Repack remoteIdentityPublic, rootKey, receiverChains, & build ClonedVecParts o2/o3 + wand for OptProtoChainOwn
  refine reaches_apply_sub (repack_vec_nonempty m.Block (a.futPtr + 0x110#64) buf2 rA2.x0
      hrem_ne hrem_63 ho2_ne ho2_bnd)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (repack_vec_nonempty m.Block (a.futPtr + 0x128#64) buf3 rA3.x0
      hrk_ne hrk_63 ho3_ne ho3_bnd)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (sepImp_mp_swap
      (ptsToU64 (a.futPtr + 0x150#64) .full 0#64)
      (VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full []))
    (by sep_frame; exact Entails.rfl) ?_
  -- Forget spF + 0x410..0x478 (104 B) and merge into ptsToUninit (spF + 0x410) 0x550
  have hsc_re := hsc_sp.symm
  dsimp only [Words96At] at hsc_re; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsc_re
  sep_rw [Entails.of_eq hsc_re]
  refine reaches_forget_ptsTo_len (spF + 0x410#64) 104 hscBs_len (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 104 0x4e8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- Fold spF + 0x960..0x9c0 into Words96At (spF + 0x960) (scBs.drop 8)
  have hw96_dst : (ptsTo (spF + 0x960#64) .full
      (leBytes128 (word128OfBytesLE (scBs.drop 8) 0) ++
        leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 0x10) 0)) ∗
      ptsTo (spF + 0x980#64) .full
        (leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 0x20) 0) ++
          leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 0x30) 0)) ∗
      ptsTo (spF + 0x9a0#64) .full
        (leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 0x40) 0) ++
          leBytes128 (word128OfBytesLE ((scBs.drop 8).drop 0x50) 0))) =
      Words96At (spF + 0x960#64) (scBs.drop 8) := by
    have hlen96 : (scBs.drop 8).length = 96 := by simp [hscBs_len]
    rw [← ptsTo_eq_words96 (spF + 0x960#64) hlen96,
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.ptsTo_eq_pairs96 (spF + 0x960#64) hlen96]
    dsimp only [LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.Pairs96At]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq hw96_dst]
  -- Adapt reloc_protoChain wand to Words96At (spF + 0xb58) (scBs.drop 8)
  have hsc_wand : (ptsTo (spF + 0xb50#64) .full scBs -∗ ProtoChainOwn m.Block (spF + 0xb50#64) .full sc) ⊢
      ((ptsToU64 (spF + 0xb50#64) .full (word64OfBytesLE scBs 0) ∗
        Words96At (spF + 0xb58#64) (scBs.drop 8)) -∗
        OptProtoChainOwn m.Block (spF + 0xb50#64) .full (some sc)) := by
    refine sepImp_intro ?_
    have hjoin : (ptsToU64 (spF + 0xb50#64) .full (word64OfBytesLE scBs 0) ∗
        Words96At (spF + 0xb58#64) (scBs.drop 8)) = ptsTo (spF + 0xb50#64) .full scBs := by
      rw [split_ptsTo_word64 (spF + 0xb50#64) (n := 96) hscBs_len,
        show (spF + 0xb50#64) + 8#64 = spF + 0xb58#64 by bv_omega,
        ptsTo_eq_words96 (spF + 0xb58#64) (by simp [hscBs_len])]
    rw [hjoin]; exact sepImp_mp _ _
  refine reaches_apply_sub hsc_wand (by sep_frame; exact Entails.rfl) ?_
  -- Expose pendingPreKey = none & pendingKyberPreKey = none niche words for Windows 3..6
  rw [hppk, hpkp]; dsimp only [OptPendingPreKeyOwn, OptPendingKyberOwn]
  sym_open_inv as ⟨ppkTail, pkpTail, hppk48, hppkTl, hpkp32, hpkpTl⟩
  -- Windows 3..6: +0x1ad8 → +0x1b30 → +0x1b48 → +0x1b94 → +0x1ba4
  refine reaches_with_b16Sub b16Win1ad8Atom 0x1ad8 0 d.mdp_code d.no_veneers b16Win1ad8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hc3 _ => ?_
  have _ := hc3; sym_steps; sym_bind_regs rB30; exit_b16_to ctx 0x1b30#64
  refine reaches_with_b16Sub b16Win1b30Atom 0x1b30 0 d.mdp_code d.no_veneers b16Win1b30Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hc4 _ => ?_
  have _ := hc4; sym_steps; sym_bind_regs rB48; exit_b16_to ctx 0x1b48#64
  refine reaches_with_b16Sub b16Win1b48Atom 0x1b48 0 d.mdp_code d.no_veneers b16Win1b48Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hc5 _ => ?_
  have _ := hc5; sym_steps; sym_bind_regs rB94; exit_b16_to ctx 0x1b94#64
  refine reaches_with_b16Sub b16Win1b94Atom 0x1b94 0 d.mdp_code d.no_veneers b16Win1b94Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hc6 _ => ?_
  have _ := hc6; sym_steps; sym_bind_regs rBa4; exit_b16_to ctx 0x1ba4#64
  -- Re-wrap PreKeySignalMessageOwn, MdpArgsBlock, & SessionRecordRawOwn
  refine reaches_apply_sub (sepImp_mp_swap
      (ptsToU8 (a.ctPtr + 0x70#64) dqCt pm.message.messageVersion)
      (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs))
    (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq harg70.symm]
  have hre_sr : (RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [] ∗
      RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full bobSd1.localIdentityPublic ∗
      RustVecU8Own m.Block (a.futPtr + 0x110#64) .full bobSd1.remoteIdentityPublic ∗
      RustVecU8Own m.Block (a.futPtr + 0x128#64) .full bobSd1.rootKey ∗
      VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full [] ∗
      RustVecU8Own m.Block (a.futPtr + 0x158#64) .full bobSd1.aliceBaseKey ∗
      RustVecU8Own m.Block (a.futPtr + 0x170#64) .full bobSd1.pqRatchetState ∗
      ProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc ∗
      ptsToU64 (a.futPtr + 0x1f0#64) .full vecNoneNicheWord ∗ ptsTo (a.futPtr + 0x1f8#64) .full ppkTail ∗
      ptsToU64 (a.futPtr + 0x220#64) .full vecNoneNicheWord ∗ ptsTo (a.futPtr + 0x228#64) .full pkpTail ∗
      ptsToU32 (a.futPtr + 0x240#64) .full bobSd1.sessionVersion ∗
      ptsToU32 (a.futPtr + 0x244#64) .full bobSd1.previousCounter ∗
      ptsToU32 (a.futPtr + 0x248#64) .full bobSd1.remoteRegistrationId ∗
      ptsToU32 (a.futPtr + 0x24c#64) .full bobSd1.localRegistrationId) ⊢
      SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd1) := by
    unfold SessionRecordRawOwn OptSessionStructureOwn; dsimp only; unfold SessionStructureOwn
    rw [hsc, hrc, hppk, hpkp]; unfold OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hss_344 ⊢
    simp only [pure_eq_emp hsr_368, pure_eq_emp hss_344, emp_sepConj]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ ppkTail))))))))))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ pkpTail)))))))))))
    simp only [pure_eq_emp (And.intro hppk48 hppkTl), pure_eq_emp (And.intro hpkp32 hpkpTl), emp_sepConj]; sep_perm
  refine reaches_apply_sub hre_sr (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- Split stp x11, x8, [sp, #0x50] into two ptsToU64s
  rw [show (a.futPtr + 248#64) - 24#64 = a.futPtr + 0xe0#64 by bv_omega]
  have hp50 : ptsTo (spF + 0x50#64) .full (leBytes64 (a.futPtr + 0xf8#64) ++ leBytes64 (a.futPtr + 0xe0#64)) =
      (ptsToU64 (spF + 0x50#64) .full (a.futPtr + 0xf8#64) ∗
        ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xe0#64)) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      (ptsToU64_pair_eq (spF + 0x50#64) (a.futPtr + 0xf8#64) (a.futPtr + 0xe0#64)).symm
  sep_rw [Entails.of_eq hp50]
  have hsimdBa4 : SimdV10To15Eq rb0 rBa4 :=
    simdV10To15Eq_upd (simdV10To15Eq_upd (simdV10To15Eq_upd (simdV10To15Eq_upd (simdV10To15Eq_upd hsimdCh))))
  exact Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU32, ptsToU8, spF, pa7_1, sa7_1, pa7_2, sa7_2, pa7_3, sa7_3]; sep_perm)
    (hk rA1.x0 rA2.x0 rA3.x0 (word64OfBytesLE scBs 0) (scBs.drop 8) rBa4
      (by simp [hscBs_len]) rfl rfl rfl rfl rfl rfl rfl rfl hsimdBa4)

/-! ## 3. Phase 3a2: Clone Tail, Assemble `SessionStructure`, & Version Mismatch (`+0x1ba4 → +0x1e80`) -/

set_option maxHeartbeats 600000 in
/-- Steps `+0x1ba4 → +0x1e80`: clones `aliceBaseKey` and `pqRatchetState`, packs the cloned
`SessionStructureOwn` at `spF + 0xac0`, and takes the `bobSd1.sessionVersion ≠ pm.message.messageVersion`
branch to `+0x1e80`. -/
private theorem b16_phase3a2_clone_assemble_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp}
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 rBa4 : MachineRegs} {rem pa8 sa8 : Nat}
    {o1 o2 o3 scW0 : BitVec 64} {scTail96 : List (BitVec 8)}
    {bobSd1 : ProtoSessionData} {sc : ProtoChainData} {msgVer : BitVec 8}
    {post : BitVec 64 → SepProp}
    (ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : m.mallocStackNeed ≤ rem)
    (hpa8 : mallocPhysCost bobSd1.aliceBaseKey.length + mallocPhysCost bobSd1.pqRatchetState.length ≤ pa8)
    (hsa8 : mallocSlotsCost bobSd1.aliceBaseKey.length + mallocSlotsCost bobSd1.pqRatchetState.length ≤ sa8)
    (hsc : bobSd1.senderChain = some sc) (hrc : bobSd1.receiverChains = [])
    (hppk : bobSd1.pendingPreKey = none) (hpkp : bobSd1.pendingKyberPreKey = none)
    (habk_ne : bobSd1.aliceBaseKey.length ≠ 0) (habk_max : bobSd1.aliceBaseKey.length ≤ MAX_MALLOC_REQ)
    (hpq_ne : bobSd1.pqRatchetState.length ≠ 0) (hpq_max : bobSd1.pqRatchetState.length ≤ MAX_MALLOC_REQ)
    (hver_nz : bobSd1.sessionVersion ≠ 0#32)
    (hver_ne : bobSd1.sessionVersion ≠ msgVer.zeroExtend 32)
    (hsc96 : scTail96.length = 96)
    (hsp : rBa4.sp = rb0.sp - 0xd10#64) (hx19 : rBa4.x19 = a.futPtr) (hx20 : rBa4.x20 = a.pollSretPtr)
    (hx22 : rBa4.x22 = vecNoneNicheWord) (hx23 : rBa4.x23 = 8#64) (hx24 : rBa4.x24 = vecNoneNicheWord)
    (hx27 : rBa4.x27 = 0#64) (hx29 : rBa4.x29 = rb0.sp - 0x60#64)
    (hsimdBa4 : SimdV10To15Eq rb0 rBa4)
    (hk : ∀ rE80 : MachineRegs,
      rE80.sp = rb0.sp - 0xd10#64 → rE80.x9 = msgVer.zeroExtend 64 →
      rE80.x19 = a.futPtr → rE80.x20 = a.pollSretPtr → rE80.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 rE80 →
      let spF := rb0.sp - 0xd10#64
      let pa9 := pa8 - mallocPhysCost bobSd1.aliceBaseKey.length -
        mallocPhysCost bobSd1.pqRatchetState.length
      let sa9 := sa8 - mallocSlotsCost bobSd1.aliceBaseKey.length -
        mallocSlotsCost bobSd1.pqRatchetState.length
      Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x1e80#64)
        (ctx ∗ regsOwn rE80 ∗ StackBelow spF rem ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd1) ∗
          ptsToUninit spF 0x50 ∗
          ptsToU64 (spF + 0x50#64) .full (a.futPtr + 0xf8#64) ∗
          ptsToUninit (spF + 0x58#64) 0x58 ∗
          ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
          ptsToUninit (spF + 0xb8#64) 0x324 ∗
          ptsToU8 (spF + 0x3dc#64) .full 3#8 ∗
          ptsToUninit (spF + 0x3dd#64) 3 ∗
          ptsToU64 (spF + 0x3e0#64) .full (spF + 0x3dc#64) ∗
          ptsToU64 (spF + 0x3e8#64) .full a.ctPtr ∗
          ptsToU64 (spF + 0x3f0#64) .full (spF + 0x3d0#64) ∗
          ptsToU64 (spF + 0x3f8#64) .full 0#64 ∗
          ptsToU64 (spF + 0x400#64) .full 8#64 ∗
          ptsToU64 (spF + 0x408#64) .full 0#64 ∗
          ptsToUninit (spF + 0x410#64) 0x6b0 ∗
          SessionStructureOwn m.Block (spF + 0xac0#64) .full bobSd1 ∗
          ptsToUninit (spF + 0xc18#64) 0x88 ∗
          m.Heap pa9 sa9 ∗ Frame) post) :
    let spF := rb0.sp - 0xd10#64
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x1ba4#64)
      (ctx ∗ regsOwn rBa4 ∗ StackBelow spF rem ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd1) ∗
        ptsToUninit spF 0x28 ∗
        ptsToU64 (spF + 0x28#64) .full (BitVec.ofNat 64 bobSd1.remoteIdentityPublic.length) ∗
        ptsToU64 (spF + 0x30#64) .full scW0 ∗
        ptsToU64 (spF + 0x38#64) .full o3 ∗
        ptsToUninit (spF + 0x40#64) 4 ∗
        ptsToU32 (spF + 0x44#64) .full bobSd1.previousCounter ∗
        ptsToU64 (spF + 0x48#64) .full (BitVec.ofNat 64 bobSd1.rootKey.length) ∗
        ptsToU64 (spF + 0x50#64) .full (a.futPtr + 0xf8#64) ∗
        ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xe0#64) ∗
        ptsToU64 (spF + 0x60#64) .full (BitVec.ofNat 64 bobSd1.localIdentityPublic.length) ∗
        ptsToUninit (spF + 0x68#64) 16 ∗
        ptsToU64 (spF + 0x78#64) .full a.localAddrPtr ∗
        ptsToU32 (spF + 0x80#64) .full bobSd1.sessionVersion ∗
        ptsToUninit (spF + 0x84#64) 0x14 ∗
        ptsToU64 (spF + 0x98#64) .full a.ctPtr ∗
        ptsToUninit (spF + 0xa0#64) 8 ∗
        ptsToU32 (spF + 0xa8#64) .full (msgVer.zeroExtend 32) ∗
        ptsToUninit (spF + 0xac#64) 4 ∗
        ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xb8#64) .full o2 ∗
        ptsToU64 (spF + 0xc0#64) .full o1 ∗
        ptsToUninit (spF + 0xc8#64) 0x308 ∗
        ptsToU64 (spF + 0x3d0#64) .full a.remoteAddrPtr ∗
        ptsToUninit (spF + 0x3d8#64) 4 ∗
        ptsToU8 (spF + 0x3dc#64) .full 3#8 ∗
        ptsToUninit (spF + 0x3dd#64) 3 ∗
        ptsToU64 (spF + 0x3e0#64) .full (spF + 0x3dc#64) ∗
        ptsToU64 (spF + 0x3e8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0x3f0#64) .full (spF + 0x3d0#64) ∗
        ptsToU64 (spF + 0x3f8#64) .full 0#64 ∗
        ptsToU64 (spF + 0x400#64) .full 8#64 ∗
        ptsToU64 (spF + 0x408#64) .full 0#64 ∗
        ptsToUninit (spF + 0x410#64) 0x550 ∗
        Words96At (spF + 0x960#64) scTail96 ∗
        ptsToUninit (spF + 0x9c0#64) 0x2e0 ∗
        ClonedVecParts m.Block o1 bobSd1.localIdentityPublic ∗
        ClonedVecParts m.Block o2 bobSd1.remoteIdentityPublic ∗
        ClonedVecParts m.Block o3 bobSd1.rootKey ∗
        ((ptsToU64 (spF + 0xb50#64) .full scW0 ∗ Words96At (spF + 0xb58#64) scTail96) -∗
          OptProtoChainOwn m.Block (spF + 0xb50#64) .full (some sc)) ∗
        m.Heap pa8 sa8 ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xd10#64
  have habk_63 : bobSd1.aliceBaseKey.length < 2 ^ 63 := Nat.lt_of_le_of_lt habk_max max_malloc_req_lt_pow63
  have hpq_63 : bobSd1.pqRatchetState.length < 2 ^ 63 := Nat.lt_of_le_of_lt hpq_max max_malloc_req_lt_pow63
  have hfut_lt : a.futPtr.toNat + 0x7e8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  -- Materialize undef stack[0..0x28] & split spF + 0x9c0..0xca0 for SessionStructureOwn at spF + 0xac0
  have hu28 : ptsToUninit spF 0x28 =
      (ptsToUninit spF 8 ∗ ptsToUninit (spF + 8#64) 8 ∗ ptsToUninit (spF + 0x10#64) 8 ∗
        ptsToUninit (spF + 0x18#64) 4 ∗ ptsToUninit (spF + 0x1c#64) 4 ∗
        ptsToUninit (spF + 0x20#64) 4 ∗ ptsToUninit (spF + 0x24#64) 4) := by
    rw [split_uninit spF 8 0x20 0x28,
      split_uninit (spF + 8#64) 8 0x18 0x20, show (spF + 8#64) + 8#64 = spF + 0x10#64 by bv_omega,
      split_uninit (spF + 0x10#64) 8 0x10 0x18, show (spF + 0x10#64) + 8#64 = spF + 0x18#64 by bv_omega,
      split_uninit (spF + 0x18#64) 4 12 0x10, show (spF + 0x18#64) + 4#64 = spF + 0x1c#64 by bv_omega,
      split_uninit (spF + 0x1c#64) 4 8 12, show (spF + 0x1c#64) + 4#64 = spF + 0x20#64 by bv_omega,
      split_uninit (spF + 0x20#64) 4 4 8, show (spF + 0x20#64) + 4#64 = spF + 0x24#64 by bv_omega]
  sep_rw [Entails.of_eq hu28]
  refine reaches_mat_u64 spF (by sep_frame; exact Entails.rfl) fun u0 => ?_
  refine reaches_mat_u64 (spF + 8#64) (by sep_frame; exact Entails.rfl) fun u8 => ?_
  refine reaches_mat_u64 (spF + 0x10#64) (by sep_frame; exact Entails.rfl) fun u10 => ?_
  refine reaches_mat_u32 (spF + 0x18#64) (by sep_frame; exact Entails.rfl) fun u18 => ?_
  refine reaches_mat_u32 (spF + 0x1c#64) (by sep_frame; exact Entails.rfl) fun u1c => ?_
  refine reaches_mat_u32 (spF + 0x20#64) (by sep_frame; exact Entails.rfl) fun u20 => ?_
  refine reaches_mat_u32 (spF + 0x24#64) (by sep_frame; exact Entails.rfl) fun u24 => ?_
  have hp20 : (ptsToU32 (spF + 0x20#64) .full u20 ∗ ptsToU32 (spF + 0x24#64) .full u24) =
      ptsTo (spF + 0x20#64) .full (leBytes32 u20 ++ leBytes32 u24) := by
    dsimp only [ptsToU32]
    have h := ptsTo_append (addr := spF + 0x20#64) (dq := .full) (bs1 := leBytes32 u20) (bs2 := leBytes32 u24) (by simp)
    rw [show (leBytes32 u20).length = 4 from rfl, show (spF + 0x20#64) + 4#64 = spF + 0x24#64 by bv_omega] at h
    exact h.symm
  sep_rw [Entails.of_eq hp20]
  -- Pair spF+0xb8/0xc0 for ldp x9, x10, [sp, #0xb8]
  have hpb8 : (ptsToU64 (spF + 0xb8#64) .full o2 ∗ ptsToU64 (spF + 0xc0#64) .full o1) =
      ptsTo (spF + 0xb8#64) .full (leBytes64 o2 ++ leBytes64 o1) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ptsToU64_pair_eq (spF + 0xb8#64) o2 o1
  sep_rw [Entails.of_eq hpb8]
  -- Split spF + 0x9c0..0xca0 into 0x100 + 344 (all dst slots at spF + 0xac0) + 0x88
  have hdst_sp : ptsToUninit (spF + 0x9c0#64) 0x2e0 =
      (ptsToUninit (spF + 0x9c0#64) 0x100 ∗
        ptsToUninit (spF + 0xac0#64) 8 ∗ ptsToUninit (spF + 0xac8#64) 8 ∗ ptsToUninit (spF + 0xad0#64) 8 ∗
        ptsToUninit (spF + 0xad8#64) 8 ∗ ptsToUninit (spF + 0xae0#64) 8 ∗ ptsToUninit (spF + 0xae8#64) 8 ∗
        ptsToUninit (spF + 0xaf0#64) 8 ∗ ptsToUninit (spF + 0xaf8#64) 8 ∗ ptsToUninit (spF + 0xb00#64) 8 ∗
        ptsToUninit (spF + 0xb08#64) 8 ∗ ptsToUninit (spF + 0xb10#64) 8 ∗ ptsToUninit (spF + 0xb18#64) 8 ∗
        ptsToUninit (spF + 0xb20#64) 8 ∗ ptsToUninit (spF + 0xb28#64) 8 ∗ ptsToUninit (spF + 0xb30#64) 8 ∗
        ptsToUninit (spF + 0xb38#64) 8 ∗ ptsToUninit (spF + 0xb40#64) 8 ∗ ptsToUninit (spF + 0xb48#64) 8 ∗
        ptsToUninit (spF + 0xb50#64) 8 ∗ ptsToUninit (spF + 0xb58#64) 16 ∗ ptsToUninit (spF + 0xb68#64) 16 ∗
        ptsToUninit (spF + 0xb78#64) 16 ∗ ptsToUninit (spF + 0xb88#64) 16 ∗ ptsToUninit (spF + 0xb98#64) 16 ∗
        ptsToUninit (spF + 0xba8#64) 16 ∗ ptsToUninit (spF + 0xbb8#64) 8 ∗ ptsToUninit (spF + 0xbc0#64) 8 ∗
        ptsToUninit (spF + 0xbc8#64) 8 ∗ ptsToUninit (spF + 0xbd0#64) 4 ∗ ptsToUninit (spF + 0xbd4#64) 4 ∗
        ptsToUninit (spF + 0xbd8#64) 8 ∗ ptsToUninit (spF + 0xbe0#64) 4 ∗ ptsToUninit (spF + 0xbe4#64) 4 ∗
        ptsToUninit (spF + 0xbe8#64) 8 ∗ ptsToUninit (spF + 0xbf0#64) 8 ∗ ptsToUninit (spF + 0xbf8#64) 8 ∗
        ptsToUninit (spF + 0xc00#64) 4 ∗ ptsToUninit (spF + 0xc04#64) 4 ∗ ptsToUninit (spF + 0xc08#64) 4 ∗
        ptsToUninit (spF + 0xc0c#64) 4 ∗ ptsToUninit (spF + 0xc10#64) 8 ∗ ptsToUninit (spF + 0xc18#64) 0x88) := by
    rw [split_uninit (spF + 0x9c0#64) 0x100 0x1e0 0x2e0, show (spF + 0x9c0#64) + 0x100#64 = spF + 0xac0#64 by bv_omega,
      split_uninit (spF + 0xac0#64) 8 0x1d8 0x1e0, show (spF + 0xac0#64) + 8#64 = spF + 0xac8#64 by bv_omega,
      split_uninit (spF + 0xac8#64) 8 0x1d0 0x1d8, show (spF + 0xac8#64) + 8#64 = spF + 0xad0#64 by bv_omega,
      split_uninit (spF + 0xad0#64) 8 0x1c8 0x1d0, show (spF + 0xad0#64) + 8#64 = spF + 0xad8#64 by bv_omega,
      split_uninit (spF + 0xad8#64) 8 0x1c0 0x1c8, show (spF + 0xad8#64) + 8#64 = spF + 0xae0#64 by bv_omega,
      split_uninit (spF + 0xae0#64) 8 0x1b8 0x1c0, show (spF + 0xae0#64) + 8#64 = spF + 0xae8#64 by bv_omega,
      split_uninit (spF + 0xae8#64) 8 0x1b0 0x1b8, show (spF + 0xae8#64) + 8#64 = spF + 0xaf0#64 by bv_omega,
      split_uninit (spF + 0xaf0#64) 8 0x1a8 0x1b0, show (spF + 0xaf0#64) + 8#64 = spF + 0xaf8#64 by bv_omega,
      split_uninit (spF + 0xaf8#64) 8 0x1a0 0x1a8, show (spF + 0xaf8#64) + 8#64 = spF + 0xb00#64 by bv_omega,
      split_uninit (spF + 0xb00#64) 8 0x198 0x1a0, show (spF + 0xb00#64) + 8#64 = spF + 0xb08#64 by bv_omega,
      split_uninit (spF + 0xb08#64) 8 0x190 0x198, show (spF + 0xb08#64) + 8#64 = spF + 0xb10#64 by bv_omega,
      split_uninit (spF + 0xb10#64) 8 0x188 0x190, show (spF + 0xb10#64) + 8#64 = spF + 0xb18#64 by bv_omega,
      split_uninit (spF + 0xb18#64) 8 0x180 0x188, show (spF + 0xb18#64) + 8#64 = spF + 0xb20#64 by bv_omega,
      split_uninit (spF + 0xb20#64) 8 0x178 0x180, show (spF + 0xb20#64) + 8#64 = spF + 0xb28#64 by bv_omega,
      split_uninit (spF + 0xb28#64) 8 0x170 0x178, show (spF + 0xb28#64) + 8#64 = spF + 0xb30#64 by bv_omega,
      split_uninit (spF + 0xb30#64) 8 0x168 0x170, show (spF + 0xb30#64) + 8#64 = spF + 0xb38#64 by bv_omega,
      split_uninit (spF + 0xb38#64) 8 0x160 0x168, show (spF + 0xb38#64) + 8#64 = spF + 0xb40#64 by bv_omega,
      split_uninit (spF + 0xb40#64) 8 0x158 0x160, show (spF + 0xb40#64) + 8#64 = spF + 0xb48#64 by bv_omega,
      split_uninit (spF + 0xb48#64) 8 0x150 0x158, show (spF + 0xb48#64) + 8#64 = spF + 0xb50#64 by bv_omega,
      split_uninit (spF + 0xb50#64) 8 0x148 0x150, show (spF + 0xb50#64) + 8#64 = spF + 0xb58#64 by bv_omega,
      split_uninit (spF + 0xb58#64) 16 0x138 0x148, show (spF + 0xb58#64) + 16#64 = spF + 0xb68#64 by bv_omega,
      split_uninit (spF + 0xb68#64) 16 0x128 0x138, show (spF + 0xb68#64) + 16#64 = spF + 0xb78#64 by bv_omega,
      split_uninit (spF + 0xb78#64) 16 0x118 0x128, show (spF + 0xb78#64) + 16#64 = spF + 0xb88#64 by bv_omega,
      split_uninit (spF + 0xb88#64) 16 0x108 0x118, show (spF + 0xb88#64) + 16#64 = spF + 0xb98#64 by bv_omega,
      split_uninit (spF + 0xb98#64) 16 0xf8 0x108, show (spF + 0xb98#64) + 16#64 = spF + 0xba8#64 by bv_omega,
      split_uninit (spF + 0xba8#64) 16 0xe8 0xf8, show (spF + 0xba8#64) + 16#64 = spF + 0xbb8#64 by bv_omega,
      split_uninit (spF + 0xbb8#64) 8 0xe0 0xe8, show (spF + 0xbb8#64) + 8#64 = spF + 0xbc0#64 by bv_omega,
      split_uninit (spF + 0xbc0#64) 8 0xd8 0xe0, show (spF + 0xbc0#64) + 8#64 = spF + 0xbc8#64 by bv_omega,
      split_uninit (spF + 0xbc8#64) 8 0xd0 0xd8, show (spF + 0xbc8#64) + 8#64 = spF + 0xbd0#64 by bv_omega,
      split_uninit (spF + 0xbd0#64) 4 0xcc 0xd0, show (spF + 0xbd0#64) + 4#64 = spF + 0xbd4#64 by bv_omega,
      split_uninit (spF + 0xbd4#64) 4 0xc8 0xcc, show (spF + 0xbd4#64) + 4#64 = spF + 0xbd8#64 by bv_omega,
      split_uninit (spF + 0xbd8#64) 8 0xc0 0xc8, show (spF + 0xbd8#64) + 8#64 = spF + 0xbe0#64 by bv_omega,
      split_uninit (spF + 0xbe0#64) 4 0xbc 0xc0, show (spF + 0xbe0#64) + 4#64 = spF + 0xbe4#64 by bv_omega,
      split_uninit (spF + 0xbe4#64) 4 0xb8 0xbc, show (spF + 0xbe4#64) + 4#64 = spF + 0xbe8#64 by bv_omega,
      split_uninit (spF + 0xbe8#64) 8 0xb0 0xb8, show (spF + 0xbe8#64) + 8#64 = spF + 0xbf0#64 by bv_omega,
      split_uninit (spF + 0xbf0#64) 8 0xa8 0xb0, show (spF + 0xbf0#64) + 8#64 = spF + 0xbf8#64 by bv_omega,
      split_uninit (spF + 0xbf8#64) 8 0xa0 0xa8, show (spF + 0xbf8#64) + 8#64 = spF + 0xc00#64 by bv_omega,
      split_uninit (spF + 0xc00#64) 4 0x9c 0xa0, show (spF + 0xc00#64) + 4#64 = spF + 0xc04#64 by bv_omega,
      split_uninit (spF + 0xc04#64) 4 0x98 0x9c, show (spF + 0xc04#64) + 4#64 = spF + 0xc08#64 by bv_omega,
      split_uninit (spF + 0xc08#64) 4 0x94 0x98, show (spF + 0xc08#64) + 4#64 = spF + 0xc0c#64 by bv_omega,
      split_uninit (spF + 0xc0c#64) 4 0x90 0x94, show (spF + 0xc0c#64) + 4#64 = spF + 0xc10#64 by bv_omega,
      split_uninit (spF + 0xc10#64) 8 0x88 0x90, show (spF + 0xc10#64) + 8#64 = spF + 0xc18#64 by bv_omega]
  sep_rw [Entails.of_eq hdst_sp]
  refine reaches_mat_uninit (spF + 0xbe4#64) 4 (by sep_frame; exact Entails.rfl) fun padPpk hpPpk => ?_
  refine reaches_mat_uninit (spF + 0xc04#64) 4 (by sep_frame; exact Entails.rfl) fun padPkp hpPkp => ?_
  -- Prepare Words96At (spF + 0x960) as 3 pairs of 128-bit words for ldp q0, q1
  have hsc96_pairs : Words96At (spF + 0x960#64) scTail96 =
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.Pairs96At (spF + 0x960#64) scTail96 := by
    rw [← ptsTo_eq_words96 (spF + 0x960#64) hsc96,
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.ptsTo_eq_pairs96 (spF + 0x960#64) hsc96]
  sep_rw [Entails.of_eq hsc96_pairs]
  dsimp only [LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a.Pairs96At]
  -- Unpack aliceBaseKey, pqRatchetState, and regIds from SessionRecordRawOwn
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, SessionStructureOwn]
  sym_open_inv as ⟨hsr_368, hss_344⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_apply_sub (unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x158#64)
      bobSd1.aliceBaseKey habk_ne) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨bufA, hbufA_bnd⟩
  refine reaches_apply_sub (unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x170#64)
      bobSd1.pqRatchetState hpq_ne) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨bufPq, hbufPq_bnd⟩
  have hreg_u64 := regIds_u32_pair_eq_u64 (a.futPtr + 0x248#64)
    bobSd1.remoteRegistrationId bobSd1.localRegistrationId
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hreg_u64 ⊢
  sep_rw [Entails.of_eq hreg_u64]
  -- Window 7: +0x1ba4..+0x1d30
  refine reaches_with_b16Sub b16Win1ba4Atom 0x1ba4 0 d.mdp_code d.no_veneers b16Win1ba4Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hc7 hven7 => ?_
  have _ := hc7
  have hv14 := hven7 b16Win1ba4Atom.id 0x14; have hv20 := hven7 b16Win1ba4Atom.id 0x20
  have hv34 := hven7 b16Win1ba4Atom.id 0x34; have hv54 := hven7 b16Win1ba4Atom.id 0x54
  have hv60 := hven7 b16Win1ba4Atom.id 0x60; have hv74 := hven7 b16Win1ba4Atom.id 0x74
  have _ := hv14; have _ := hv20; have _ := hv34; have _ := hv54; have _ := hv60; have _ := hv74
  rw [regs_eq_of_fields rBa4
    { rBa4 with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x22 := vecNoneNicheWord,
      x23 := 8#64, x24 := vecNoneNicheWord, x27 := 0#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hsp) (h19 := hx19) (h20 := hx20) (h22 := hx22) (h23 := hx23) (h24 := hx24)
    (h27 := hx27) (h29 := hx29)]
  have habk_nz64 : BitVec.ofNat 64 bobSd1.aliceBaseKey.length ≠ 0#64 :=
    fun h => habk_ne ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr h))
  have hpq_nz64 : BitVec.ofNat 64 bobSd1.pqRatchetState.length ≠ 0#64 :=
    fun h => hpq_ne ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr h))
  sym_steps to 0x0c; sym_branch hbr_az
  · exact False.elim (habk_nz64 (by simpa using hbr_az))
  sym_steps to 0x14
  sym_call (liftB16SymOk b16Win1ba4Atom 0x1ba4 d.no_alloc_shim_ok)
  sym_bind_regs rSA; have hcsSA := ‹CalleeSavedPreserved _ _›
  have hsimdSA : SimdV10To15Eq rb0 rSA := simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdBa4) hcsSA)
  sym_steps to 0x20
  have ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (by omega) habk_max (by omega : mallocPhysCost bobSd1.aliceBaseKey.length ≤ pa8)
    (by omega : mallocSlotsCost bobSd1.aliceBaseKey.length ≤ sa8)
  sym_call (liftB16SymOk b16Win1ba4Atom 0x1ba4 (d.alloc_ok pa8 sa8))
  sym_bind_regs rAA; have hcsAA := ‹CalleeSavedPreserved _ _›
  have hsimdAA : SimdV10To15Eq rb0 rAA := simdV10To15Eq_upd (simdV10To15Eq_step hsimdSA hcsAA)
  sym_open_inv as ⟨hoA_ne, hoA_al, _, hoA_bnd⟩
  rw [ofNat64_toNat (by omega : bobSd1.aliceBaseKey.length < 2 ^ 64)] at hoA_bnd ⊢
  have ⟨_, _, _⟩ := memcpy_u8_pure habk_max hoA_bnd hbufA_bnd
  sym_steps to 0x24; sym_branch hbr_aaz
  · exact False.elim (hoA_ne (by simpa using hbr_aaz))
  sym_steps to 0x34
  sym_call (liftB16SymOk b16Win1ba4Atom 0x1ba4 (d.memcpy_uninit_ok .full bobSd1.aliceBaseKey))
  sym_bind_regs rMA; have hcsMA := ‹CalleeSavedPreserved _ _›
  have hsimdMA : SimdV10To15Eq rb0 rMA := simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdAA) hcsMA)
  sym_steps to 0x44; sym_branch hbr_pqz
  · exact False.elim (hpq_nz64 (by simpa using hbr_pqz))
  sym_steps to 0x54
  sym_call (liftB16SymOk b16Win1ba4Atom 0x1ba4 d.no_alloc_shim_ok)
  sym_bind_regs rSPq; have hcsSPq := ‹CalleeSavedPreserved _ _›
  have hsimdSPq : SimdV10To15Eq rb0 rSPq := simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdMA) hcsSPq)
  sym_steps to 0x60
  set pa8_1 := pa8 - mallocPhysCost bobSd1.aliceBaseKey.length
  set sa8_1 := sa8 - mallocSlotsCost bobSd1.aliceBaseKey.length
  have ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (by omega) hpq_max (by omega : mallocPhysCost bobSd1.pqRatchetState.length ≤ pa8_1)
    (by omega : mallocSlotsCost bobSd1.pqRatchetState.length ≤ sa8_1)
  sym_call (liftB16SymOk b16Win1ba4Atom 0x1ba4 (d.alloc_ok pa8_1 sa8_1))
  sym_bind_regs rAPq; have hcsAPq := ‹CalleeSavedPreserved _ _›
  have hsimdAPq : SimdV10To15Eq rb0 rAPq := simdV10To15Eq_upd (simdV10To15Eq_step hsimdSPq hcsAPq)
  sym_open_inv as ⟨hoPq_ne, hoPq_al, _, hoPq_bnd⟩
  rw [ofNat64_toNat (by omega : bobSd1.pqRatchetState.length < 2 ^ 64)] at hoPq_bnd ⊢
  have ⟨_, _, _⟩ := memcpy_u8_pure hpq_max hoPq_bnd hbufPq_bnd
  sym_steps to 0x64; sym_branch hbr_apqz
  · exact False.elim (hoPq_ne (by simpa using hbr_apqz))
  sym_steps to 0x74
  sym_call (liftB16SymOk b16Win1ba4Atom 0x1ba4 (d.memcpy_uninit_ok .full bobSd1.pqRatchetState))
  sym_bind_regs rMPq; have hcsMPq := ‹CalleeSavedPreserved _ _›
  have hsimdMPq : SimdV10To15Eq rb0 rMPq := simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdAPq) hcsMPq)
  -- Step through assembly of spF + 0xac0..0xc18 and version mismatch cmp w8, w9 -> b.ne +0x1e80!
  sym_steps to 0x188
  sym_branch hbr_ver
  swap
  · exfalso; simp [hver_nz] at hbr_ver; exact hver_ne (by bv_omega)
  sym_bind_regs rE80
  exit_b16_to ctx 0x1e80#64
  -- Repack original SessionRecordRawOwn at a.futPtr + 0xe0
  refine reaches_apply_sub (repack_vec_nonempty m.Block (a.futPtr + 0x158#64) bufA rAA.x0
      habk_ne habk_63 hoA_ne hoA_bnd)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (repack_vec_nonempty m.Block (a.futPtr + 0x170#64) bufPq rAPq.x0
      hpq_ne hpq_63 hoPq_ne hoPq_bnd)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq hreg_u64.symm]
  have hre_sr : (RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [] ∗
      RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full bobSd1.localIdentityPublic ∗
      RustVecU8Own m.Block (a.futPtr + 0x110#64) .full bobSd1.remoteIdentityPublic ∗
      RustVecU8Own m.Block (a.futPtr + 0x128#64) .full bobSd1.rootKey ∗
      VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full bobSd1.receiverChains ∗
      RustVecU8Own m.Block (a.futPtr + 0x158#64) .full bobSd1.aliceBaseKey ∗
      RustVecU8Own m.Block (a.futPtr + 0x170#64) .full bobSd1.pqRatchetState ∗
      OptProtoChainOwn m.Block (a.futPtr + 0x188#64) .full bobSd1.senderChain ∗
      OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full bobSd1.pendingPreKey ∗
      OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full bobSd1.pendingKyberPreKey ∗
      ptsToU32 (a.futPtr + 0x240#64) .full bobSd1.sessionVersion ∗
      ptsToU32 (a.futPtr + 0x244#64) .full bobSd1.previousCounter ∗
      ptsToU32 (a.futPtr + 0x248#64) .full bobSd1.remoteRegistrationId ∗
      ptsToU32 (a.futPtr + 0x24c#64) .full bobSd1.localRegistrationId) ⊢
      SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd1) := by
    unfold SessionRecordRawOwn OptSessionStructureOwn SessionStructureOwn
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hss_344 ⊢
    rw [pure_eq_emp hsr_368, pure_eq_emp hss_344, emp_sepConj]; sep_perm
  refine reaches_apply_sub hre_sr (by sep_frame; exact Entails.rfl) ?_
  -- Pack cloned SessionStructureOwn at spF + 0xac0!
  have hd8_eq : BitVec.truncate 64 rMPq.simd.v8 =
      (BitVec.zeroExtend 64 bobSd1.remoteRegistrationId |||
        BitVec.zeroExtend 64 bobSd1.localRegistrationId <<< 32) := by
    rw [hcsMPq.d8_eq, hcsAPq.d8_eq, hcsSPq.d8_eq, hcsMA.d8_eq, hcsAA.d8_eq, hcsSA.d8_eq]
    simp
  rw [hd8_eq]
  have hdst_reg := (regIds_u32_pair_eq_u64 (spF + 0xc10#64)
    bobSd1.remoteRegistrationId bobSd1.localRegistrationId).symm
  dsimp only [ptsToU64] at hdst_reg; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hdst_reg
  sep_rw [Entails.of_eq hdst_reg]
  have hpack_ss :
      (ptsToU64 (spF + 0xac0#64) .full (BitVec.ofNat 64 bobSd1.localIdentityPublic.length) ∗
        ptsToU64 (spF + 0xac8#64) .full o1 ∗
        ptsToU64 (spF + 0xad0#64) .full (BitVec.ofNat 64 bobSd1.localIdentityPublic.length) ∗
        ClonedVecParts m.Block o1 bobSd1.localIdentityPublic ∗
        ptsToU64 (spF + 0xad8#64) .full (BitVec.ofNat 64 bobSd1.remoteIdentityPublic.length) ∗
        ptsToU64 (spF + 0xae0#64) .full o2 ∗
        ptsToU64 (spF + 0xae8#64) .full (BitVec.ofNat 64 bobSd1.remoteIdentityPublic.length) ∗
        ClonedVecParts m.Block o2 bobSd1.remoteIdentityPublic ∗
        ptsToU64 (spF + 0xaf0#64) .full (BitVec.ofNat 64 bobSd1.rootKey.length) ∗
        ptsToU64 (spF + 0xaf8#64) .full o3 ∗
        ptsToU64 (spF + 0xb00#64) .full (BitVec.ofNat 64 bobSd1.rootKey.length) ∗
        ClonedVecParts m.Block o3 bobSd1.rootKey ∗
        ptsToU64 (spF + 0xb08#64) .full 0#64 ∗ ptsToU64 (spF + 0xb10#64) .full 8#64 ∗
        ptsToU64 (spF + 0xb18#64) .full 0#64 ∗
        ptsToU64 (spF + 0xb20#64) .full (BitVec.ofNat 64 bobSd1.aliceBaseKey.length) ∗
        ptsToU64 (spF + 0xb28#64) .full rAA.x0 ∗
        ptsToU64 (spF + 0xb30#64) .full (BitVec.ofNat 64 bobSd1.aliceBaseKey.length) ∗
        ClonedVecParts m.Block rAA.x0 bobSd1.aliceBaseKey ∗
        ptsToU64 (spF + 0xb38#64) .full (BitVec.ofNat 64 bobSd1.pqRatchetState.length) ∗
        ptsToU64 (spF + 0xb40#64) .full rAPq.x0 ∗
        ptsToU64 (spF + 0xb48#64) .full (BitVec.ofNat 64 bobSd1.pqRatchetState.length) ∗
        ClonedVecParts m.Block rAPq.x0 bobSd1.pqRatchetState ∗
        ptsToU64 (spF + 0xb50#64) .full scW0 ∗ Words96At (spF + 0xb58#64) scTail96 ∗
        ((ptsToU64 (spF + 0xb50#64) .full scW0 ∗ Words96At (spF + 0xb58#64) scTail96) -∗
          OptProtoChainOwn m.Block (spF + 0xb50#64) .full (some sc)) ∗
        ptsToU64 (spF + 0xbb8#64) .full vecNoneNicheWord ∗ ptsToU64 (spF + 0xbc0#64) .full u10 ∗
        ptsToU64 (spF + 0xbc8#64) .full vecNoneNicheWord ∗
        ptsToU32 (spF + 0xbd0#64) .full u20 ∗ ptsToU32 (spF + 0xbd4#64) .full u24 ∗
        ptsToU64 (spF + 0xbd8#64) .full u8 ∗ ptsToU32 (spF + 0xbe0#64) .full u1c ∗
        ptsTo (spF + 0xbe4#64) .full padPpk ∗
        ptsToU64 (spF + 0xbe8#64) .full vecNoneNicheWord ∗ ptsToU64 (spF + 0xbf0#64) .full u0 ∗
        ptsToU64 (spF + 0xbf8#64) .full vecNoneNicheWord ∗
        ptsToU32 (spF + 0xc00#64) .full u18 ∗ ptsTo (spF + 0xc04#64) .full padPkp ∗
        ptsToU32 (spF + 0xc08#64) .full bobSd1.sessionVersion ∗
        ptsToU32 (spF + 0xc0c#64) .full bobSd1.previousCounter ∗
        ptsToU32 (spF + 0xc10#64) .full bobSd1.remoteRegistrationId ∗
        ptsToU32 (spF + 0xc14#64) .full bobSd1.localRegistrationId) ⊢
      SessionStructureOwn m.Block (spF + 0xac0#64) .full bobSd1 := by
    unfold SessionStructureOwn; rw [hsc, hrc, hppk, hpkp]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp (by bv_omega : (spF + 0xac0#64).toNat + 344 ≤ 2 ^ 64), emp_sepConj]
    have hv1 := pack_clonedVecParts (block := m.Block) (hdrPtr := spF + 0xac0#64) (outBuf := o1) (bs := bobSd1.localIdentityPublic) (by bv_omega)
    have hv2 := pack_clonedVecParts (block := m.Block) (hdrPtr := spF + 0xad8#64) (outBuf := o2) (bs := bobSd1.remoteIdentityPublic) (by bv_omega)
    have hv3 := pack_clonedVecParts (block := m.Block) (hdrPtr := spF + 0xaf0#64) (outBuf := o3) (bs := bobSd1.rootKey) (by bv_omega)
    have hv4 := b16_pack_empty_vecProtoChain m.Block (spF + 0xb08#64) (by bv_omega)
    have hv5 := pack_clonedVecParts (block := m.Block) (hdrPtr := spF + 0xb20#64) (outBuf := rAA.x0) (bs := bobSd1.aliceBaseKey) (by bv_omega)
    have hv6 := pack_clonedVecParts (block := m.Block) (hdrPtr := spF + 0xb38#64) (outBuf := rAPq.x0) (bs := bobSd1.pqRatchetState) (by bv_omega)
    have hv7 := sepImp_mp_swap
      (ptsToU64 (spF + 0xb50#64) .full scW0 ∗ Words96At (spF + 0xb58#64) scTail96)
      (OptProtoChainOwn m.Block (spF + 0xb50#64) .full (some sc))
    have hv8 := pack_clonedOptPpkParts (block := m.Block) (p := spF + 0xbb8#64)
      (wCap := vecNoneNicheWord) (wBuf := u10) (wTs := u8) (wOpt0 := u20) (wOpt1 := u24)
      (wSpk := u1c) (padEnd := padPpk) (opt := none) (by bv_omega) hpPpk
    have hv9 := pack_clonedOptPkpParts (block := m.Block) (p := spF + 0xbe8#64)
      (wCap := vecNoneNicheWord) (wBuf := u0) (wId := u18) (pad := padPkp) (opt := none)
      (by bv_omega) hpPkp
    dsimp only [ClonedOptPpkParts, ClonedOptPkpParts] at hv8 hv9
    rw [pure_eq_emp rfl, sepConj_emp] at hv8 hv9
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hv9
    sep_rw [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9]; sep_perm
  refine reaches_apply_sub hpack_ss
    (by dsimp only [Words96At, ptsToU64, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- Forget all temporary stack slots back to clean uninit layout!
  refine reaches_forget_u64 spF _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x10#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x18#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x1c#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (spF + 0x20#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_u64 (spF + 0x28#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x30#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x38#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x44#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x48#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x58#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x60#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x78#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x80#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x98#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xa0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0xa8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (spF + 0xb8#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_u64 (spF + 0x3d0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (spF + 0x960#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x980#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x9a0#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  -- Merge uninit blocks cleanly
  refine reaches_merge_uninit spF 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 24 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 28 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 32 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 40 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 48 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 56 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 64 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 68 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 72 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x58#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x58#64) 16 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x58#64) 32 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x58#64) 40 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x58#64) 44 0x14 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x58#64) 0x40 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x58#64) 0x48 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x58#64) 0x50 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x58#64) 0x54 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xb8#64) 16 0x308 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xb8#64) 0x318 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xb8#64) 0x320 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 0x550 32 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 0x570 32 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 0x590 32 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 0x5b0 0x100 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have hx9_eq : rE80.x9 = msgVer.zeroExtend 64 := by dsimp only [rE80]
  exact Reaches.mono_pre (by dsimp only [spF, pa8_1, sa8_1]; sep_perm)
    (hk rE80 rfl hx9_eq rfl rfl rfl (simdV10To15Eq_upd hsimdMPq))

/-! ## 4. Phase 3b: Error Path, Cleanup, `Poll::Ready(Err)`, & Return (`+0x1e80 → ret`) -/

set_option maxHeartbeats 1200000 in
/-- Steps `+0x1e80 → ret`: runs `try_decrypt_from_record::{closure#0}`, pushes the version-mismatch
error via `grow_one`, drops the cloned `SessionStructure`, checks `MAX_LOG_LEVEL_FILTER = 0`,
allocates `"decryption failed"`, drops `errs` and the live `SessionRecord`, writes
`Poll::Ready(Err)` to `a.pollSretPtr`, sets state `1#8` at `a.futPtr + 0x2d0`, restores
`MdpSavedRegs`, frees the `3344`-byte frame, and returns to `rb0.x30`. -/
private theorem b16_phase3b_err_and_ret_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp}
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 rE80 : MachineRegs} {rem pa9 sa9 : Nat} {bobSd1 : ProtoSessionData} {msgVer : BitVec 8}
    (ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : bug16Phase3Stack m pops ≤ rem)
    (hpa9 : pops.callPhys + mallocPhysCost 17 ≤ pa9)
    (hsa9 : pops.callSlots + mallocSlotsCost 17 ≤ sa9)
    (hsp : rE80.sp = rb0.sp - 0xd10#64) (hx9 : rE80.x9 = msgVer.zeroExtend 64)
    (hx19 : rE80.x19 = a.futPtr) (hx20 : rE80.x20 = a.pollSretPtr)
    (hx29 : rE80.x29 = rb0.sp - 0x60#64) (hsimdE80 : SimdV10To15Eq rb0 rE80)
    (hwand : ∀ paF saF,
      pa9 - pops.callPhys - mallocPhysCost 17 ≤ paF →
      sa9 - pops.callSlots - mallocSlotsCost 17 ≤ saF →
      (PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
        ptsToUninit a.futPtr 0x2d0 ∗ ptsToU8 (a.futPtr + 0x2d0#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2d1#64) 0x517 ∗ m.Heap paF saF) ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 0xd10#64
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x1e80#64)
      (ctx ∗ regsOwn rE80 ∗ StackBelow spF rem ∗
        ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd1) ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x598 ∗
        ptsToUninit spF 0x50 ∗
        ptsToU64 (spF + 0x50#64) .full (a.futPtr + 0xf8#64) ∗
        ptsToUninit (spF + 0x58#64) 0x58 ∗
        ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
        ptsToUninit (spF + 0xb8#64) 0x324 ∗
        ptsToU8 (spF + 0x3dc#64) .full 3#8 ∗
        ptsToUninit (spF + 0x3dd#64) 3 ∗
        ptsToU64 (spF + 0x3e0#64) .full (spF + 0x3dc#64) ∗
        ptsToU64 (spF + 0x3e8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0x3f0#64) .full (spF + 0x3d0#64) ∗
        ptsToU64 (spF + 0x3f8#64) .full 0#64 ∗
        ptsToU64 (spF + 0x400#64) .full 8#64 ∗
        ptsToU64 (spF + 0x408#64) .full 0#64 ∗
        ptsToUninit (spF + 0x410#64) 0x6b0 ∗
        SessionStructureOwn m.Block (spF + 0xac0#64) .full bobSd1 ∗
        ptsToUninit (spF + 0xc18#64) 0x88 ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        m.Heap pa9 sa9 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3344) ∗ Out) := by
  dsimp only; set spF := rb0.sp - 0xd10#64
  have hsret_48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1
  have hfut_lt : a.futPtr.toNat + 0x7e8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hrem_432 : 432 ≤ rem := by dsimp only [bug16Phase3Stack] at hrem; omega
  have hrem_cs : pops.callStack ≤ rem := by dsimp only [bug16Phase3Stack] at hrem; omega
  have hrem_ma : m.mallocStackNeed ≤ rem := by dsimp only [bug16Phase3Stack] at hrem; omega
  have hrem_fr : m.freeStackNeed ≤ rem := by dsimp only [bug16Phase3Stack] at hrem; omega
  have hrem_ds : 128 + m.freeStackNeed ≤ rem := by dsimp only [bug16Phase3Stack] at hrem; omega
  have hrem_de : 32 + m.freeStackNeed ≤ rem := by dsimp only [bug16Phase3Stack] at hrem; omega
  -- Split spF + 0x410..0xac0 for the 48-byte SPE constructed at spF + 0x410
  have h410_sp : ptsToUninit (spF + 0x410#64) 0x6b0 =
      (ptsToUninit (spF + 0x410#64) 8 ∗ ptsToUninit (spF + 0x418#64) 4 ∗
        ptsToUninit (spF + 0x41c#64) 36 ∗ ptsToUninit (spF + 0x440#64) 0x680) := by
    rw [split_uninit (spF + 0x410#64) 8 0x6a8 0x6b0, show (spF + 0x410#64) + 8#64 = spF + 0x418#64 by bv_omega,
      split_uninit (spF + 0x418#64) 4 0x6a4 0x6a8, show (spF + 0x418#64) + 4#64 = spF + 0x41c#64 by bv_omega,
      split_uninit (spF + 0x41c#64) 36 0x680 0x6a4, show (spF + 0x41c#64) + 36#64 = spF + 0x440#64 by bv_omega]
  sep_rw [Entails.of_eq h410_sp]
  refine reaches_mat_uninit (spF + 0x41c#64) 36 (by sep_frame; exact Entails.rfl) fun spePad36 hspe36 => ?_
  -- Expose SessionRecordRawOwn prev (empty) for [x19, #0xf0] = 0
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
  sym_open_inv as ⟨hsr_368⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  dsimp only [RustVecVecU8Own]; sym_open_inv as ⟨prevCap, prevBuf, hprev_24, _, hprevCap63, hprev_ne, hprev_bnd⟩
  simp only [List.length_nil, BitVec.add_assoc, BitVec.reduceAdd]
  -- Window 8: +0x1e80..+0x1f04
  refine reaches_with_b16Sub b16Win1e80Atom 0x1e80 0 d.mdp_code d.no_veneers b16Win1e80Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hc8 hven8 => ?_
  have _ := hc8
  have hv28 := hven8 b16Win1e80Atom.id 0x28; have hv40 := hven8 b16Win1e80Atom.id 0x40
  have hv70 := hven8 b16Win1e80Atom.id 0x70
  have _ := hv28; have _ := hv40; have _ := hv70
  rw [regs_eq_of_fields rE80
    { rE80 with
      sp := spF, x9 := msgVer.zeroExtend 64, x19 := a.futPtr, x20 := a.pollSretPtr,
      x29 := rb0.sp - 0x60#64 }
    (hsp := hsp) (h9 := hx9) (h19 := hx19) (h20 := hx20) (h29 := hx29)]
  sym_steps to 0x28
  sym_call (liftB16AtomOk b16Win1e80Atom 0x1e80 d.try_dec_closure_ok)
  sym_bind_regs rTc; have hcsTc := ‹CalleeSavedPreserved _ _›
  have hsimdTc : SimdV10To15Eq rb0 rTc := simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdE80) hcsTc)
  sym_steps to 0x40
  -- Call d.hp.grow_one_spe_ok on empty RawVec at spF + 0x3f8
  sym_call (liftB16SymOk b16Win1e80Atom 0x1e80
    (d.hp.grow_one_spe_ok (spF + 0x3f8#64) 8#64 0 [] pa9 sa9 (by omega)))
  sym_bind_regs rGr; have hcsGr := ‹CalleeSavedPreserved _ _›
  have hsimdGr : SimdV10To15Eq rb0 rGr := simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdTc) hcsGr)
  sym_open_inv as ⟨errCap, errBuf, pa10, sa10, herrCap_pos, herrCap63, herr48_63, herrBuf_ne, herrBuf_al, herrBuf_bnd, hpa10, hsa10⟩
  simp only [Nat.sub_zero, AtomSep.ptsTo_nil, emp_sepConj]
  -- Prepare 48-byte SPE at spF + 0x410 as 3 qwords (for ldp q0, q1; ldr q2) and split errBuf[0..48]
  let spe40 : List (BitVec 8) := leBytes32 (msgVer.zeroExtend 32) ++ spePad36
  have hspe40_len : spe40.length = 40 := by dsimp only [spe40]; simp [hspe36]
  have hspe_eq : (ptsToU64 (spF + 0x410#64) .full 0x8000000000000006#64 ∗
      ptsToU32 (spF + 0x418#64) .full (msgVer.zeroExtend 32) ∗
      ptsTo (spF + 0x41c#64) .full spePad36) =
      (ptsToU128 (spF + 0x410#64) .full (word128OfBytesLE (leBytes64 0x8000000000000006#64 ++ spe40) 0) ∗
        ptsToU128 (spF + 0x420#64) .full (word128OfBytesLE ((leBytes64 0x8000000000000006#64 ++ spe40).drop 16) 0) ∗
        ptsToU128 (spF + 0x430#64) .full (word128OfBytesLE ((leBytes64 0x8000000000000006#64 ++ spe40).drop 32) 0)) := by
    have h40 : (ptsToU32 (spF + 0x418#64) .full (msgVer.zeroExtend 32) ∗
        ptsTo (spF + 0x41c#64) .full spePad36) = ptsTo (spF + 0x418#64) .full spe40 := by
      dsimp only [spe40, ptsToU32]
      have h := ptsTo_append (addr := spF + 0x418#64) (dq := .full)
        (bs1 := leBytes32 (msgVer.zeroExtend 32)) (bs2 := spePad36) (by simp [hspe36])
      rw [show (leBytes32 (msgVer.zeroExtend 32)).length = 4 from rfl,
        show (spF + 0x418#64) + 4#64 = spF + 0x41c#64 by bv_omega] at h
      exact h.symm
    rw [h40]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      b16_pack_u64_tail40_eq_u128x3 (spF + 0x410#64) 0x8000000000000006#64 hspe40_len
  sep_rw [Entails.of_eq hspe_eq]
  have herr_sp : ptsToUninit errBuf (48 * errCap) =
      (ptsToUninit errBuf 32 ∗ ptsToUninit (errBuf + 32#64) 16 ∗
        ptsToUninit (errBuf + 48#64) (48 * errCap - 48)) := by
    have h1 := AtomSep.ptsToUninit_add (addr := errBuf) (m := 48) (n := 48 * errCap - 48) (by omega)
    have h2 := AtomSep.ptsToUninit_add (addr := errBuf) (m := 32) (n := 16) (by decide)
    rw [show 48 + (48 * errCap - 48) = 48 * errCap by omega] at h1
    rw [h1, h2, sepConj_assoc]
  sep_rw [Entails.of_eq herr_sp]
  sym_steps to 0x70
  sym_call (liftB16AtomOk b16Win1e80Atom 0x1e80 (d.drop_ss_ok (spF + 0xac0#64) bobSd1 pa10 sa10))
  sym_bind_regs rDs; have hcsDs := ‹CalleeSavedPreserved _ _›
  have hsimdDs : SimdV10To15Eq rb0 rDs := simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdGr) hcsDs)
  -- Pack errBuf[0..48] into SignalProtocolErrorAnyOwn for drop_spe_ok later!
  have herr0_spe : (ptsTo errBuf .full
      (leBytes128 (word128OfBytesLE (leBytes64 0x8000000000000006#64 ++ spe40) 0) ++
        leBytes128 (word128OfBytesLE ((leBytes64 0x8000000000000006#64 ++ spe40).drop 16) 0)) ∗
      ptsTo (errBuf + 32#64) .full
        (leBytes128 (word128OfBytesLE ((leBytes64 0x8000000000000006#64 ++ spe40).drop 32) 0))) ⊢
      SignalProtocolErrorAnyOwn m.Block errBuf .full := by
    rw [← ptsToU128_pair_eq]
    have hq3 := (b16_pack_u64_tail40_eq_u128x3 errBuf 0x8000000000000006#64 hspe40_len).symm
    dsimp only [ptsToU128] at hq3 ⊢
    rw [sepConj_assoc, hq3]
    have htag : speTagBaseWord + BitVec.ofNat 64 6 = 0x8000000000000006#64 := rfl
    rw [← htag]
    exact spe_copy_tag_own m.Block errBuf 6 (by omega) (by decide) hspe40_len
  refine reaches_apply_sub herr0_spe (by sep_frame; exact Entails.rfl) ?_
  -- Forget spF + 0x410..0x440 (48 B) back to uninit 8 + 40 so str x9 (-1), [sp, #0x410] fits!
  refine reaches_forget_ptsTo (spF + 0x410#64) 16 (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x420#64) 16 (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x430#64) 16 (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) (by simp) ?_
  have h410_8_8 : ptsToUninit (spF + 0x410#64) 16 =
      (ptsToUninit (spF + 0x410#64) 8 ∗ ptsToUninit (spF + 0x418#64) 8) := by
    rw [split_uninit (spF + 0x410#64) 8 8 16, show (spF + 0x410#64) + 8#64 = spF + 0x418#64 by bv_omega]
  sep_rw [Entails.of_eq h410_8_8]
  sym_steps; sym_bind_regs rDa8
  exit_b16_to ctx 0x2da8#64
  -- Window 9: +0x2da8..+0x2dc0
  refine reaches_with_b16Sub b16Win2da8Atom 0x2da8 0 d.mdp_code d.no_veneers b16Win2da8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hc9 _ => ?_
  have _ := hc9; sym_steps; sym_bind_regs r128; exit_b16_to ctx 0x3128#64
  -- Expose MAX_LOG_LEVEL_FILTER = 0 & currentSession cap (non-niche)
  have hss_cap : SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full bobSd1 ⊢
      ∃ₛ c0 : Nat, ⌜c0 < 2 ^ 63⌝ ∗ ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 c0) ∗
        (ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 c0) -∗
          SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full bobSd1) := by
    conv => lhs; unfold SessionStructureOwn
    refine pure_sepConj_elim_left fun hb344 => ?_
    conv => lhs; arg 1; unfold RustVecU8Own
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun c0 => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun b0 => ?_
    simp only [sepConj_assoc, ↓reduceIte]; refine pure_sepConj_elim_left fun hpv => ?_
    refine Entails.trans ?_ (sepExists_intro _ c0); rw [pure_eq_emp hpv.2.2.1, emp_sepConj]
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 (a.futPtr + 0xf8#64) .full _ ∗ _)
      (sepConj_mono_right _ (sepImp_intro ?_))
    unfold SessionStructureOwn; rw [pure_eq_emp hb344, emp_sepConj]
    have hv : (ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 c0) ∗
        ptsToU64 ((a.futPtr + 0xf8#64) + 8#64) .full b0 ∗
        ptsToU64 ((a.futPtr + 0xf8#64) + 16#64) .full (BitVec.ofNat 64 bobSd1.localIdentityPublic.length) ∗
        (if c0 = 0 then emp else ptsTo b0 .full bobSd1.localIdentityPublic ∗
          ptsToUninit (b0 + BitVec.ofNat 64 bobSd1.localIdentityPublic.length)
            (c0 - bobSd1.localIdentityPublic.length) ∗ m.Block b0 c0)) ⊢
        RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full bobSd1.localIdentityPublic := by
      unfold RustVecU8Own; refine Entails.trans ?_ (sepExists_intro _ c0)
      refine Entails.trans ?_ (sepExists_intro _ b0)
      rw [pure_eq_emp hpv, emp_sepConj]; simp only [↓reduceIte]; sep_perm
    refine Entails.trans (by sep_frame; exact Entails.rfl)
      (Entails.trans (sepConj_mono_left _ hv) (by sep_perm))
  refine reaches_apply_sub hss_cap (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨c0, hc0_63⟩
  have hc0_n1 : BitVec.ofNat 64 c0 + 1#64 ≠ 0#64 := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, ofNat64_toNat (by omega)] at ht; simp at ht; omega
  -- Window 10: +0x3128..+0x3144
  refine reaches_with_b16Sub b16Win3128Atom 0x3128 0 d.mdp_code d.no_veneers b16Win3128Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hc10 _ => ?_
  have _ := hc10
  have hlog10 : CodeAtomLoaded b16Win3128Atom
      (shiftAtomPl pl bug16MdpClosureAtom.id b16Win3128Atom.id 0x3128) ∗ ctx ⊢
      ptsToU64 ((shiftAtomPl pl bug16MdpClosureAtom.id b16Win3128Atom.id 0x3128).symAddr
        maxLogLevelFilterSym) .discarded 0#64 := by
    rw [shiftAtomPl_symAddr_apply]; exact Entails.trans (sepConj_elim_right _ _) d.max_log_off
  refine reaches_pers_extract hlog10 (hk := ?_)
  sym_steps to 0x14; sym_branch hbr_snone
  · exact False.elim (hc0_n1 (by simpa using hbr_snone))
  have hsym_log_eq : (shiftAtomPl pl bug16MdpClosureAtom.id b16Win3128Atom.id 0x3128).symAddr maxLogLevelFilterSym =
      (shiftAtomPl pl bug16MdpClosureAtom.id b16Win3364Atom.id 0x3364).symAddr maxLogLevelFilterSym := by
    rw [shiftAtomPl_symAddr_apply, shiftAtomPl_symAddr_apply]
  dsimp only [maxLogLevelFilterSym] at hsym_log_eq
  sym_steps
  rw [hsym_log_eq]
  sym_bind_regs r364
  exit_b16_to ctx 0x3364#64
  -- Window 11: +0x3364..+0x336c
  refine reaches_with_b16Sub b16Win3364Atom 0x3364 0 d.mdp_code d.no_veneers b16Win3364Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hc11 _ => ?_
  have _ := hc11
  have hlog11 : CodeAtomLoaded b16Win3364Atom
      (shiftAtomPl pl bug16MdpClosureAtom.id b16Win3364Atom.id 0x3364) ∗ ctx ⊢
      ptsToU64 ((shiftAtomPl pl bug16MdpClosureAtom.id b16Win3364Atom.id 0x3364).symAddr
        maxLogLevelFilterSym) .discarded 0#64 := by
    rw [shiftAtomPl_symAddr_apply]; exact Entails.trans (sepConj_elim_right _ _) d.max_log_off
  refine reaches_pers_extract hlog11 (hk := ?_)
  sym_steps; sym_bind_regs r450
  exit_b16_to ctx 0x3450#64
  -- Restore SessionStructureOwn at a.futPtr + 0xf8 before Window 12
  refine reaches_apply_sub (sepImp_mp_swap
      (ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 c0))
      (SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full bobSd1))
    (by sep_frame; exact Entails.rfl) ?_
  -- Split spF + 0xb8..0x3dc for the "decryption failed" error staging at spF + 0x280..0x2d0 & 0x3a0..0x3c4
  have hspb8_sp : ptsToUninit (spF + 0xb8#64) 0x324 =
      (ptsToUninit (spF + 0xb8#64) 0x1c8 ∗ ptsToUninit (spF + 0x280#64) 16 ∗
        ptsToUninit (spF + 0x290#64) 4 ∗ ptsToUninit (spF + 0x294#64) 12 ∗
        ptsToUninit (spF + 0x2a0#64) 16 ∗ ptsToUninit (spF + 0x2b0#64) 8 ∗
        ptsToUninit (spF + 0x2b8#64) 8 ∗ ptsToUninit (spF + 0x2c0#64) 1 ∗
        ptsToUninit (spF + 0x2c1#64) 15 ∗ ptsToUninit (spF + 0x2d0#64) 0xd0 ∗
        ptsToUninit (spF + 0x3a0#64) 16 ∗ ptsToUninit (spF + 0x3b0#64) 4 ∗
        ptsToUninit (spF + 0x3b4#64) 16 ∗ ptsToUninit (spF + 0x3c4#64) 0x18) := by
    rw [split_uninit (spF + 0xb8#64) 0x1c8 0x15c 0x324, show (spF + 0xb8#64) + 0x1c8#64 = spF + 0x280#64 by bv_omega,
      split_uninit (spF + 0x280#64) 16 0x14c 0x15c, show (spF + 0x280#64) + 16#64 = spF + 0x290#64 by bv_omega,
      split_uninit (spF + 0x290#64) 4 0x148 0x14c, show (spF + 0x290#64) + 4#64 = spF + 0x294#64 by bv_omega,
      split_uninit (spF + 0x294#64) 12 0x13c 0x148, show (spF + 0x294#64) + 12#64 = spF + 0x2a0#64 by bv_omega,
      split_uninit (spF + 0x2a0#64) 16 0x12c 0x13c, show (spF + 0x2a0#64) + 16#64 = spF + 0x2b0#64 by bv_omega,
      split_uninit (spF + 0x2b0#64) 8 0x124 0x12c, show (spF + 0x2b0#64) + 8#64 = spF + 0x2b8#64 by bv_omega,
      split_uninit (spF + 0x2b8#64) 8 0x11c 0x124, show (spF + 0x2b8#64) + 8#64 = spF + 0x2c0#64 by bv_omega,
      split_uninit (spF + 0x2c0#64) 1 0x11b 0x11c, show (spF + 0x2c0#64) + 1#64 = spF + 0x2c1#64 by bv_omega,
      split_uninit (spF + 0x2c1#64) 15 0x10c 0x11b, show (spF + 0x2c1#64) + 15#64 = spF + 0x2d0#64 by bv_omega,
      split_uninit (spF + 0x2d0#64) 0xd0 0x3c 0x10c, show (spF + 0x2d0#64) + 0xd0#64 = spF + 0x3a0#64 by bv_omega,
      split_uninit (spF + 0x3a0#64) 16 0x2c 0x3c, show (spF + 0x3a0#64) + 16#64 = spF + 0x3b0#64 by bv_omega,
      split_uninit (spF + 0x3b0#64) 4 0x28 0x2c, show (spF + 0x3b0#64) + 4#64 = spF + 0x3b4#64 by bv_omega,
      split_uninit (spF + 0x3b4#64) 16 0x18 0x28, show (spF + 0x3b4#64) + 16#64 = spF + 0x3c4#64 by bv_omega]
  sep_rw [Entails.of_eq hspb8_sp]
  -- Window 12: +0x3450..+0x34d0
  refine reaches_with_b16Sub b16Win3450Atom 0x3450 0 d.mdp_code d.no_veneers b16Win3450Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hc12 hven12 => ?_
  have _ := hc12
  have hv0 := hven12 b16Win3450Atom.id 0x0; have hvc := hven12 b16Win3450Atom.id 0xc
  have hv6c := hven12 b16Win3450Atom.id 0x6c
  have _ := hv0; have _ := hvc; have _ := hv6c
  have hro20 : CodeAtomLoaded b16Win3450Atom
      (shiftAtomPl pl bug16MdpClosureAtom.id b16Win3450Atom.id 0x3450) ∗ ctx ⊢
      ptsTo ((shiftAtomPl pl bug16MdpClosureAtom.id b16Win3450Atom.id 0x3450).atomAddr
        b16Lanon20Atom.id) .discarded b16Lanon20Atom.bytes := by
    rw [shiftAtomPl_atomAddr_ne pl bug16MdpClosureAtom.id b16Win3450Atom.id b16Lanon20Atom.id 0x3450 (by decide)]
    exact Entails.trans (sepConj_elim_right _ _)
      (Entails.trans d.lanon_20_ro (roDataAtomLoaded_noRelocs rfl (by decide)))
  have hro40 : CodeAtomLoaded b16Win3450Atom
      (shiftAtomPl pl bug16MdpClosureAtom.id b16Win3450Atom.id 0x3450) ∗ ctx ⊢
      ptsTo ((shiftAtomPl pl bug16MdpClosureAtom.id b16Win3450Atom.id 0x3450).atomAddr
        b16Cst16Off40Atom.id) .discarded b16Cst16Off40Atom.bytes := by
    rw [shiftAtomPl_atomAddr_ne pl bug16MdpClosureAtom.id b16Win3450Atom.id b16Cst16Off40Atom.id 0x3450 (by decide)]
    exact Entails.trans (sepConj_elim_right _ _)
      (Entails.trans d.cst16_40_ro (roDataAtomLoaded_noRelocs rfl (by decide)))
  refine reaches_pers_extract hro20 (hk := ?_)
  refine reaches_pers_extract hro40 (hk := ?_)
  sym_call (liftB16SymOk b16Win3450Atom 0x3450 d.no_alloc_shim_ok)
  sym_bind_regs rS17; have hcsS17 := ‹CalleeSavedPreserved _ _›
  have hsimdS17 : SimdV10To15Eq rb0 rS17 :=
    simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_upd (simdV10To15Eq_upd (simdV10To15Eq_upd hsimdDs)))) hcsS17)
  sym_steps to 0xc
  sym_call (liftB16SymOk b16Win3450Atom 0x3450 (d.alloc_ok pa10 sa10))
  sym_bind_regs rA17; have hcsA17 := ‹CalleeSavedPreserved _ _›
  have hsimdA17 : SimdV10To15Eq rb0 rA17 := simdV10To15Eq_upd (simdV10To15Eq_step hsimdS17 hcsA17)
  sym_open_inv as ⟨hb17_ne, hb17_al, _, hb17_bnd⟩
  rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 17#64)).toNat = 17 by decide] at hb17_bnd
  sym_steps to 0x10; sym_branch hbr_17z
  · exact False.elim (hb17_ne (by simpa using hbr_17z))
  have hb17_sp : ptsToUninit rA17.x0 17 =
      (ptsToUninit rA17.x0 16 ∗ ptsToUninit (rA17.x0 + 16#64) 1) :=
    split_uninit rA17.x0 16 1 17
  sep_rw [Entails.of_eq hb17_sp]
  sym_steps to 0x6c
  set paF := pa10 - mallocPhysCost 17
  set saF := sa10 - mallocSlotsCost 17
  sym_call (liftB16AtomOk b16Win3450Atom 0x3450 (d.drop_spe_ok errBuf paF saF))
  sym_bind_regs rDsp; have hcsDsp := ‹CalleeSavedPreserved _ _›
  have hsimdDsp : SimdV10To15Eq rb0 rDsp := simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdA17) hcsDsp)
  sym_steps; sym_bind_regs r584
  exit_b16_to ctx 0x3584#64
  -- Merge errBuf[0..48] + errBuf[48..48*errCap] back into ptsToUninit errBuf (48 * errCap)
  have herr_merge : (ptsToUninit errBuf 48 ∗ ptsToUninit (errBuf + 48#64) (48 * errCap - 48)) =
      ptsToUninit errBuf (48 * errCap) := by
    rw [← AtomSep.ptsToUninit_add (addr := errBuf) (m := 48) (n := 48 * errCap - 48) (by omega),
      show 48 + (48 * errCap - 48) = 48 * errCap by omega]
  sep_rw [Entails.of_eq herr_merge]
  -- Prepare tail40 at spF + 0x2a8..0x2d0 & build pack_dec_failed_spe_wand!
  refine reaches_mat_uninit (spF + 0x2c1#64) 15 (by sep_frame; exact Entails.rfl) fun tail15 ht15 => ?_
  have hc40_sp : ptsToU128 (spF + 0x2a0#64) .full (word128OfBytesLE b16Cst16Off40Atom.bytes 0) =
      (ptsToU64 (spF + 0x2a0#64) .full 0x8000000000000018#64 ∗ ptsToU64 (spF + 0x2a8#64) .full 17#64) := by
    dsimp only [ptsToU128, ptsToU64]
    rw [b16_leBytes128_word128_exact (by decide), b16_cst16_40_bytes_eq,
      ptsTo_append (addr := spF + 0x2a0#64) (by simp),
      show (leBytes64 0x8000000000000018#64).length = 8 from rfl,
      show (spF + 0x2a0#64) + 8#64 = spF + 0x2a8#64 by bv_omega]
  sep_rw [Entails.of_eq hc40_sp]
  let tail40 := leBytes64 17#64 ++ leBytes64 rA17.x0 ++ leBytes64 17#64 ++ ([3#8] ++ tail15)
  have htail40_len : tail40.length = 40 := by dsimp only [tail40]; simp [ht15]
  have hpack40 : (ptsToU64 (spF + 0x2a8#64) .full 17#64 ∗
      ptsToU64 (spF + 0x2b0#64) .full rA17.x0 ∗
      ptsToU64 (spF + 0x2b8#64) .full 17#64 ∗
      ptsToU8 (spF + 0x2c0#64) .full 3#8 ∗
      ptsTo (spF + 0x2c1#64) .full tail15) = ptsTo (spF + 0x2a8#64) .full tail40 := by
    dsimp only [tail40, ptsToU64, ptsToU8]
    have h1 := ptsTo_append (addr := spF + 0x2a8#64) (dq := .full) (bs1 := leBytes64 17#64) (bs2 := leBytes64 rA17.x0) (by simp)
    have h2 := ptsTo_append (addr := spF + 0x2a8#64) (dq := .full) (bs1 := leBytes64 17#64 ++ leBytes64 rA17.x0) (bs2 := leBytes64 17#64) (by simp)
    have h3 := ptsTo_append (addr := spF + 0x2c0#64) (dq := .full) (bs1 := [3#8]) (bs2 := tail15) (by simp [ht15])
    have h4 := ptsTo_append (addr := spF + 0x2a8#64) (dq := .full) (bs1 := leBytes64 17#64 ++ leBytes64 rA17.x0 ++ leBytes64 17#64) (bs2 := [3#8] ++ tail15) (by simp [ht15])
    simp only [List.length_append, List.length_singleton, AtomSep.length_leBytes64, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4
    rw [h4, h2, h1, h3]; sep_perm
  sep_rw [Entails.of_eq hpack40]
  sep_rw [Entails.of_eq (split_tail40_34ec (spF + 0x2a8#64) htail40_len)]
  rw [b16_lanon20_bytes_eq]
  have hb17_join := lanon20_bytes_q0_b16 rA17.x0 hb17_bnd
  sep_rw [Entails.of_eq hb17_join]
  refine reaches_apply_sub (pack_dec_failed_spe_wand m.Block a.pollSretPtr rA17.x0 tail15
      hsret_48 hb17_ne hb17_bnd ht15) (by sep_frame; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Window 13: +0x3584..+0x35bc
  refine reaches_with_b16Sub b16Win3584Atom 0x3584 0 d.mdp_code d.no_veneers b16Win3584Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hc13 hven13 => ?_
  have _ := hc13; have hv18 := hven13 b16Win3584Atom.id 0x18; have _ := hv18
  have herrCap_nz64 : BitVec.ofNat 64 errCap ≠ 0#64 :=
    fun h => Nat.ne_of_gt herrCap_pos ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr h))
  sym_steps to 0x04; sym_branch hbr_ec0
  · exact False.elim (herrCap_nz64 (by simpa using hbr_ec0))
  sym_steps to 0x18
  rw [b16_mul48_shift herr48_63]
  sym_call (liftB16SymOk b16Win3584Atom 0x3584 (d.dealloc_ok errBuf (48 * errCap) paF saF))
  sym_bind_regs rDe; have hcsDe := ‹CalleeSavedPreserved _ _›
  have hsimdDe : SimdV10To15Eq rb0 rDe := simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdDsp) hcsDe)
  sym_steps; sym_bind_regs r5f4
  exit_b16_to ctx 0x35f4#64
  -- Window 14: +0x35f4..+0x36b8 (ret!)
  refine reaches_with_b16Sub b16Win35f4Atom 0x35f4 0 d.mdp_code d.no_veneers b16Win35f4Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hc14 hven14 => ?_
  have _ := hc14
  have hv28 := hven14 b16Win35f4Atom.id 0x28; have hv78 := hven14 b16Win35f4Atom.id 0x78
  have _ := hv28; have _ := hv78
  -- Peek currentSession cap at a.futPtr + 0xf8 (non-niche) for cmn x8, #1
  refine reaches_apply_sub hss_cap (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨c1, hc1_63⟩
  have hc1_n1 : BitVec.ofNat 64 c1 + 1#64 ≠ 0#64 := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, ofNat64_toNat (by omega)] at ht; simp at ht; omega
  sym_steps to 0x24; sym_branch hbr_ss_none
  · exact False.elim (hc1_n1 (by simpa using hbr_ss_none))
  refine reaches_apply_sub (sepImp_mp_swap
      (ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 c1))
      (SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full bobSd1))
    (by sep_frame; exact Entails.rfl) ?_
  sym_call (liftB16AtomOk b16Win35f4Atom 0x35f4 (d.drop_ss_ok (a.futPtr + 0xf8#64) bobSd1 paF saF))
  sym_bind_regs rDss; have hcsDss := ‹CalleeSavedPreserved _ _›
  have hsimdDss : SimdV10To15Eq rb0 rDss := simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdDe) hcsDss)
  -- Repack tail36 at spF + 0x3a0..0x3c4 for ldp q0, q1; ldr w9, and split pollSretPtr 48 B
  sep_rw [Entails.of_eq (repack_tail36_3558 (spF + 0x3a0#64) htail40_len)]
  have hsret_sp : ptsToUninit a.pollSretPtr 48 =
      (ptsToUninit a.pollSretPtr 8 ∗ ptsToUninit (a.pollSretPtr + 8#64) 4 ∗
        ptsToUninit (a.pollSretPtr + 12#64) 16 ∗ ptsToUninit (a.pollSretPtr + 28#64) 16 ∗
        ptsToUninit (a.pollSretPtr + 44#64) 4) := by
    rw [split_uninit a.pollSretPtr 8 40 48,
      split_uninit (a.pollSretPtr + 8#64) 4 36 40, show (a.pollSretPtr + 8#64) + 4#64 = a.pollSretPtr + 12#64 by bv_omega,
      split_uninit (a.pollSretPtr + 12#64) 16 20 36, show (a.pollSretPtr + 12#64) + 16#64 = a.pollSretPtr + 28#64 by bv_omega,
      split_uninit (a.pollSretPtr + 28#64) 16 4 20, show (a.pollSretPtr + 28#64) + 16#64 = a.pollSretPtr + 44#64 by bv_omega]
  sep_rw [Entails.of_eq hsret_sp]
  -- Split a.futPtr + 0x250..0x7e8 for strb w8 (1#8), [x19, #0x2d0]
  have hf250_sp : ptsToUninit (a.futPtr + 0x250#64) 0x598 =
      (ptsToUninit (a.futPtr + 0x250#64) 0x80 ∗ ptsToUninit (a.futPtr + 0x2d0#64) 1 ∗
        ptsToUninit (a.futPtr + 0x2d1#64) 0x517) := by
    rw [split_uninit (a.futPtr + 0x250#64) 0x80 0x518 0x598,
      show (a.futPtr + 0x250#64) + 0x80#64 = a.futPtr + 0x2d0#64 by bv_omega,
      split_uninit (a.futPtr + 0x2d0#64) 1 0x517 0x518,
      show (a.futPtr + 0x2d0#64) + 1#64 = a.futPtr + 0x2d1#64 by bv_omega]
  sep_rw [Entails.of_eq hf250_sp]
  -- Pair a.futPtr + 0xe8 / 0xf0 for ldp x21, x24, [x19, #0xe8]
  have hp_e8 : (ptsToU64 (a.futPtr + 0xe8#64) .full prevBuf ∗ ptsToU64 (a.futPtr + 0xf0#64) .full 0#64) =
      ptsTo (a.futPtr + 0xe8#64) .full (leBytes64 prevBuf ++ leBytes64 0#64) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ptsToU64_pair_eq (a.futPtr + 0xe8#64) prevBuf 0#64
  sep_rw [Entails.of_eq hp_e8]
  -- Branch on prevCap = 0 vs prevCap ≠ 0 for prev Vec dealloc at +0x3654..+0x3670
  sym_steps to 0x64
  -- Common continuation at +0x3670 (local offset 0x7c) after prev Vec dealloc
  have hfin : ∀ rP : MachineRegs,
      rP.sp = spF → rP.x19 = a.futPtr → rP.x20 = a.pollSretPtr →
      rP.x22 = (word32OfBytesLE tail40 0).zeroExtend 64 → rP.x23 = 0x8000000000000018#64 →
      rP.x28 = spF + 0x210#64 → rP.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rP →
      Reaches onExit ((shiftAtomPl pl bug16MdpClosureAtom.id b16Win35f4Atom.id 0x35f4).atomAddr
          b16Win35f4Atom.id + 0x7c#64)
        ((CodeAtomLoaded b16Win35f4Atom
            (shiftAtomPl pl bug16MdpClosureAtom.id b16Win35f4Atom.id 0x35f4) ∗ ctx) ∗
          regsOwn rP ∗ StackBelow spF rem ∗
          ptsToUninit a.pollSretPtr 8 ∗ ptsToUninit (a.pollSretPtr + 8#64) 4 ∗
          ptsToUninit (a.pollSretPtr + 12#64) 16 ∗ ptsToUninit (a.pollSretPtr + 28#64) 16 ∗
          ptsToUninit (a.pollSretPtr + 44#64) 4 ∗
          ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          ptsToU64 (a.futPtr + 0xe0#64) .full (BitVec.ofNat 64 prevCap) ∗
          ptsTo (a.futPtr + 0xe8#64) .full (leBytes64 prevBuf ++ leBytes64 0#64) ∗
          ptsToUninit (a.futPtr + 0xf8#64) 344 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x80 ∗
          ptsToUninit (a.futPtr + 0x2d0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2d1#64) 0x517 ∗
          ptsToUninit spF 0x50 ∗ ptsToU64 (spF + 0x50#64) .full (a.futPtr + 0xf8#64) ∗
          ptsToUninit (spF + 0x58#64) 0x58 ∗ ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
          ptsToUninit (spF + 0xb8#64) 0x1c8 ∗
          ptsTo (spF + 0x280#64) .full (leBytes128 (word128OfBytesLE (tail40.drop 4) 0)) ∗
          ptsToU32 (spF + 0x290#64) .full (word32OfBytesLE (tail40.drop 20) 0) ∗
          ptsToUninit (spF + 0x294#64) 12 ∗
          ptsToU64 (spF + 0x2a0#64) .full 0x8000000000000018#64 ∗
          ptsToU32 (spF + 0x2a8#64) .full (word32OfBytesLE tail40 0) ∗
          ptsToU128 (spF + 0x2ac#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
          ptsToU32 (spF + 0x2bc#64) .full (word32OfBytesLE (tail40.drop 20) 0) ∗
          ptsToU128 (spF + 0x2c0#64) .full (word128OfBytesLE (tail40.drop 24) 0) ∗
          ptsToUninit (spF + 0x2d0#64) 0xd0 ∗
          ptsTo (spF + 0x3a0#64) .full
            (leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++
              leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
          ptsToU32 (spF + 0x3c0#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
          ptsToUninit (spF + 0x3c4#64) 0x18 ∗
          ptsToU8 (spF + 0x3dc#64) .full 3#8 ∗ ptsToUninit (spF + 0x3dd#64) 3 ∗
          ptsToU64 (spF + 0x3e0#64) .full (spF + 0x3dc#64) ∗
          ptsToU64 (spF + 0x3e8#64) .full a.ctPtr ∗
          ptsToU64 (spF + 0x3f0#64) .full (spF + 0x3d0#64) ∗
          ptsToU64 (spF + 0x3f8#64) .full (BitVec.ofNat 64 errCap) ∗
          ptsToU64 (spF + 0x400#64) .full errBuf ∗
          ptsToU64 (spF + 0x408#64) .full 1#64 ∗
          ptsToU64 (spF + 0x410#64) .full vecNoneNicheWord ∗
          ptsToUninit (spF + 0x418#64) 8 ∗ ptsToUninit (spF + 0x420#64) 16 ∗
          ptsToUninit (spF + 0x430#64) 16 ∗ ptsToUninit (spF + 0x440#64) 0x680 ∗
          ptsToUninit (spF + 0xac0#64) 344 ∗ ptsToUninit (spF + 0xc18#64) 0x88 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paF saF ∗
          ((ptsToU64 a.pollSretPtr .full 0x8000000000000018#64 ∗
            ptsTo (a.pollSretPtr + 8#64) .full tail40) -∗
            PollReadyVecResultOwn m.Block a.pollSretPtr none) ∗ Frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3344) ∗ Out) := by
    intro rP hp_sp hp_19 hp_20 hp_22 hp_23 hp_28 hp_29 hp_simd
    rw [regs_eq_of_fields rP
      { rP with
        sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
        x22 := (word32OfBytesLE tail40 0).zeroExtend 64, x23 := 0x8000000000000018#64,
        x28 := spF + 0x210#64, x29 := rb0.sp - 0x60#64 }
      (hsp := hp_sp) (h19 := hp_19) (h20 := hp_20) (h22 := hp_22) (h23 := hp_23)
      (h28 := hp_28) (h29 := hp_29)]
    dsimp only [MdpSavedRegs]
    have hsp_add : spF + 0xca0#64 = rb0.sp - 0x70#64 := by dsimp only [spF]; bv_omega
    sym_steps to 0xa4
    rw [hsp_add]
    sym_steps to 0xc0; sym_step; sym_bind_regs rRet
    -- Reassemble PollReadyVecResultOwn at a.pollSretPtr!
    have hsret_join : (ptsToU32 (a.pollSretPtr + 8#64) .full (word32OfBytesLE tail40 0) ∗
        ptsToU128 (a.pollSretPtr + 12#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
        ptsToU128 (a.pollSretPtr + 28#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
        ptsToU32 (a.pollSretPtr + 44#64) .full (word32OfBytesLE (tail40.drop 36) 0)) =
        ptsTo (a.pollSretPtr + 8#64) .full tail40 := by
      dsimp only [ptsToU32, ptsToU128]
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [htail40_len]),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [htail40_len]),
        AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [htail40_len])]
      simp only [List.drop_zero]
      have h1 := ptsTo_append (addr := a.pollSretPtr + 8#64) (dq := .full)
        (bs1 := tail40.take 4) (bs2 := (tail40.drop 4).take 16 ++ ((tail40.drop 20).take 16 ++ (tail40.drop 36).take 4)) (by simp [htail40_len])
      have h2 := ptsTo_append (addr := a.pollSretPtr + 12#64) (dq := .full)
        (bs1 := (tail40.drop 4).take 16) (bs2 := (tail40.drop 20).take 16 ++ (tail40.drop 36).take 4) (by simp [htail40_len])
      have h3 := ptsTo_append (addr := a.pollSretPtr + 28#64) (dq := .full)
        (bs1 := (tail40.drop 20).take 16) (bs2 := (tail40.drop 36).take 4) (by simp [htail40_len])
      have hl : tail40.take 4 ++ ((tail40.drop 4).take 16 ++ ((tail40.drop 20).take 16 ++ (tail40.drop 36).take 4)) = tail40 := by
        have ht36 : (tail40.drop 36).take 4 = tail40.drop 36 := List.take_of_length_le (by simp [htail40_len])
        rw [ht36, show tail40.drop 36 = (tail40.drop 20).drop 16 by simp [List.drop_drop], List.take_append_drop,
          show tail40.drop 20 = (tail40.drop 4).drop 16 by simp [List.drop_drop], List.take_append_drop, List.take_append_drop]
      rw [show (tail40.take 4).length = 4 by simp [htail40_len],
        show ((a.pollSretPtr + 8#64) + BitVec.ofNat 64 4) = a.pollSretPtr + 12#64 by bv_omega, hl] at h1
      rw [show ((tail40.drop 4).take 16).length = 16 by simp [htail40_len],
        show ((a.pollSretPtr + 12#64) + BitVec.ofNat 64 16) = a.pollSretPtr + 28#64 by bv_omega] at h2
      rw [show ((tail40.drop 20).take 16).length = 16 by simp [htail40_len],
        show ((a.pollSretPtr + 28#64) + BitVec.ofNat 64 16) = a.pollSretPtr + 44#64 by bv_omega] at h3
      rw [h1, h2, h3]
    sep_rw [Entails.of_eq hsret_join]
    refine reaches_apply_sub (sepImp_mp_swap
        (ptsToU64 a.pollSretPtr .full 0x8000000000000018#64 ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40)
        (PollReadyVecResultOwn m.Block a.pollSretPtr none))
      (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    -- Forget MdpArgsBlock + fut[0xe0..0x250] into ptsToUninit a.futPtr 0x2d0
    dsimp only [MdpArgsBlock]
    refine reaches_forget_u64 (a.futPtr + 0x70#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x78#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x80#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x88#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x90#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x98#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0xa0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0xa8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0xb0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0xc8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0xd0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0xd8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0xe0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (a.futPtr + 0xe8#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_merge_uninit a.futPtr 0x70 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0x78 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0x80 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0x88 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0x90 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0x98 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0xa0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0xa8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0xb0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0xb8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0xc0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0xc8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0xd0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0xd8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0xe0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0xe8 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0xf8 344 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit a.futPtr 0x250 0x80 (by decide) (by sep_frame; exact Entails.rfl) ?_
    -- Forget entire 3344-byte stack frame and free StackBelow
    refine reaches_forget_u64 (spF + 0x50#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xb0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x280#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (spF + 0x290#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x2a0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (spF + 0x2a8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x2ac#64) 16 (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_u32 (spF + 0x2bc#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x2c0#64) 16 (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (spF + 0x3a0#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_u32 (spF + 0x3c0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u8 (spF + 0x3dc#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x3e0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x3e8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x3f0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x3f8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x400#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x408#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x410#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (rb0.sp - 0x70#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo ((rb0.sp - 0x70#64) + 16#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo ((rb0.sp - 0x70#64) + 32#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo ((rb0.sp - 0x70#64) + 48#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo ((rb0.sp - 0x70#64) + 64#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo ((rb0.sp - 0x70#64) + 80#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo ((rb0.sp - 0x70#64) + 96#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_merge_uninit spF 0x50 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x58 0x58 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0xb0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0xb8 0x1c8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x280 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x290 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x294 12 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x2a0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x2a8 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x2ac 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x2bc 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x2c0 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x2d0 0xd0 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x3a0 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x3c0 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x3c4 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x3dc 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x3dd 3 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x3e0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x3e8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x3f0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x3f8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x400 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x408 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x410 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x418 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x420 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x430 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x440 0x680 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0xac0 344 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0xc18 0x88 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0xca0 16 (by decide) (by rw [hsp_add]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0xcb0 16 (by decide) (by rw [show spF + 0xcb0#64 = (rb0.sp - 0x70#64) + 16#64 by dsimp only [spF]; bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0xcc0 16 (by decide) (by rw [show spF + 0xcc0#64 = (rb0.sp - 0x70#64) + 32#64 by dsimp only [spF]; bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0xcd0 16 (by decide) (by rw [show spF + 0xcd0#64 = (rb0.sp - 0x70#64) + 48#64 by dsimp only [spF]; bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0xce0 16 (by decide) (by rw [show spF + 0xce0#64 = (rb0.sp - 0x70#64) + 64#64 by dsimp only [spF]; bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0xcf0 16 (by decide) (by rw [show spF + 0xcf0#64 = (rb0.sp - 0x70#64) + 80#64 by dsimp only [spF]; bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0xd00 16 (by decide) (by rw [show spF + 0xd00#64 = (rb0.sp - 0x70#64) + 96#64 by dsimp only [spF]; bv_omega]; sep_frame; exact Entails.rfl) ?_
    have hfree := stackBelow_free_uninit (sp := rb0.sp) (rem := rem) (frame := 3344) hf_le
    have hst_free : (StackBelow spF rem ∗ ptsToUninit spF (0xd00 + 16)) ⊢ StackBelow rb0.sp (rem + 3344) :=
      Entails.of_eq hfree
    refine reaches_apply_sub hst_free (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
    have hfin_out := hwand paF saF (by omega) (by omega)
    refine reaches_apply_sub hfin_out (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
    have hcs_ret : CalleeSavedPreserved rb0 rRet :=
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
        x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
        x29_eq := rfl, sp_eq := rfl,
        d8_eq := by simp [rRet], d9_eq := by simp [rRet],
        d10_eq := hp_simd.1, d11_eq := hp_simd.2.1, d12_eq := hp_simd.2.2.1,
        d13_eq := hp_simd.2.2.2.1, d14_eq := hp_simd.2.2.2.2.1, d15_eq := hp_simd.2.2.2.2.2 }
    refine Reaches.mono_pre ?_ (Reaches.refl onExit rb0.x30 _)
    refine Entails.trans ?_ (sepExists_intro _ rRet)
    refine Entails.trans ?_ (pure_sepConj_intro_left hcs_ret Entails.rfl)
    sep_perm
  -- Branch on prevCap == 0 vs prevCap ≠ 0
  sym_branch hbr_pc0
  · have hpc0 : prevCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_pc0)
    subst hpc0; simp only [↓reduceIte, emp_sepConj]; sym_bind_regs rP0
    exact Reaches.mono_pre (by dsimp only [ptsToU32, ptsToU64]; sep_perm)
      (hfin rP0 rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdDss))
  · have hpc_ne : prevCap ≠ 0 := fun h0 => by subst h0; simp at hbr_pc0
    simp only [hpc_ne, ↓reduceIte, Nat.mul_zero, BitVec.add_zero]
    sym_steps to 0x78
    rw [b16_mul24_shift (by omega : 24 * prevCap < 2 ^ 64)]
    sym_call (liftB16SymOk b16Win35f4Atom 0x35f4 (d.dealloc_ok prevBuf (24 * prevCap) paF saF))
    sym_bind_regs rP1; have hcsP1 := ‹CalleeSavedPreserved _ _›
    exact Reaches.mono_pre (by dsimp only [ptsToU32, ptsToU64]; sep_perm)
      (hfin rP1 rfl rfl rfl (by simp [rP1]) rfl rfl rfl
        (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdDss) hcsP1)))

/-! ## 5. Composed Closure Spec (`bug16_message_decrypt_prekey_closure_ok`) -/

/-- Total stack budget for `bug16MdpClosureAtom` on our witness path. -/
@[expose] def bug16MdpClosureStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  3344 + 1184 + m.mallocStackNeed + m.freeStackNeed + m.reallocStackNeed +
    sops.pollStack + pops.callStack + bug16StoreSessionStackNeed m

/-- Physical heap budget for Phase 1 (`+0x0000 → +0x36e8`). -/
@[expose] def bug16Phase1Phys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  mallocPhysCost 24 + sops.sessPollPhys +
  mallocPhysCost 32 + sops.pollPhys + mallocPhysCost 33 + pops.callPhys +
  mallocPhysCost 16 + sops.spkPollPhys + mallocPhysCost 16 +
  sops.kpkPollPhys + mallocPhysCost 1568 + mallocPhysCost 3168 + mallocPhysCost 21

/-- Heap slot budget for Phase 1 (`+0x0000 → +0x36e8`). -/
@[expose] def bug16Phase1Slots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  mallocSlotsCost 24 + sops.sessPollSlots +
  mallocSlotsCost 32 + sops.pollSlots + mallocSlotsCost 33 + pops.callSlots +
  mallocSlotsCost 16 + sops.spkPollSlots + mallocSlotsCost 16 +
  sops.kpkPollSlots + mallocSlotsCost 1568 + mallocSlotsCost 3168 + mallocSlotsCost 21

/-- Physical heap budget for Phase 2 (`+0x36e8 → +0x1784`). -/
@[expose] def bug16Phase2Phys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  mallocPhysCost 16 + sops.keyPollPhys + pops.callPhys +
  mallocPhysCost 16 + sops.pollPhys + pops.callPhys +
  mallocPhysCost 32 + bug16StoreSessionPhys sops.sessPollPhys

/-- Heap slot budget for Phase 2 (`+0x36e8 → +0x1784`). -/
@[expose] def bug16Phase2Slots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  mallocSlotsCost 16 + sops.keyPollSlots + pops.callSlots +
  mallocSlotsCost 16 + sops.pollSlots + pops.callSlots +
  mallocSlotsCost 32 + bug16StoreSessionSlots sops.sessPollSlots

/-- Physical heap budget for Phases 1–2 (`+0x0000 → +0x1784`). -/
@[expose] def bug16Phases12Phys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  bug16Phase1Phys pops sops + bug16Phase2Phys pops sops

/-- Heap slot budget for Phases 1–2 (`+0x0000 → +0x1784`). -/
@[expose] def bug16Phases12Slots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  bug16Phase1Slots pops sops + bug16Phase2Slots pops sops

/-- Total physical heap budget for `bug16MdpClosureAtom` on our witness path. -/
@[expose] def bug16MdpClosurePhys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (bobSd1 : ProtoSessionData) (sc : ProtoChainData) : Nat :=
  bug16Phases12Phys pops sops + bug16Phase3Phys bobSd1 sc pops

/-- Total heap slot budget for `bug16MdpClosureAtom` on our witness path. -/
@[expose] def bug16MdpClosureSlots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (bobSd1 : ProtoSessionData) (sc : ProtoChainData) : Nat :=
  bug16Phases12Slots pops sops + bug16Phase3Slots bobSd1 sc pops

/-- Witness preconditions for `Bug16`'s single concrete path through `message_decrypt_prekey`. -/
structure Bug16MdpWitnessHyps (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chOt chLr : DirChanges)
    (spkRec kpkRec : SignedPreKeyRecordStructure) (ourSpkKp : KeyPair) (kp : KyberPayload)
    (kpkPub kpkSec : List (BitVec 8)) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (bobSd0 bobSd1 : ProtoSessionData) (sc : ProtoChainData)
    (localRegId : BitVec 32) (serBytes : List (BitVec 8)) : Prop where
  allow_mlkem : pops.allowMlKem
  rn_len : rName.length ≤ 8180
  ln_len : lName.length ≤ 8180
  v_sess : DirValidRead entries sessionsDirBytes [] (addressTextBytes rName rDev)
  b_sess : ∀ bs, dirGetOpt entries sessionsDirBytes [] (addressTextBytes rName rDev) = some bs →
    bs ≠ [] → sops.sessDeserBounded bs
  hload : evalLoadSession sops.sessDec entries [] rName rDev = some none
  v_id_peers : DirValidRead entries identitiesDirBytes chIdPeers rName
  peer_opt : ∃ peerOpt, evalPeerIdentity entries chIdPeers rName = some peerOpt ∧
    peerTrustedBool peerOpt pm.identityKey = true
  pm_bnd : pops.promoteMatchingBounded [] none
  pm_eval : pops.promoteMatch [] none pm.messageVersion.toNat pm.baseKey.serialize = some (false, [], none)
  ver_ne3 : pm.messageVersion ≠ 3#8
  v_spk : DirValidRead entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat)
  b_spk : SpkFileBounded entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat)
  spk_eval : evalGetSignedPreKey entries chSpk pm.signedPreKeyId = some spkRec
  spk_kp : curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .ok ourSpkKp
  kp_some : pm.kyberPayload = some kp
  v_ot : DirValidRead entries oneTimeKyberDirBytes chOt (decimalBytes kp.preKeyId.toNat)
  v_lr : DirValidRead entries lastResortKyberDirBytes chLr (decimalBytes kp.preKeyId.toNat)
  b_ot : SpkFileBounded entries oneTimeKyberDirBytes chOt (decimalBytes kp.preKeyId.toNat)
  b_lr : SpkFileBounded entries lastResortKyberDirBytes chLr (decimalBytes kp.preKeyId.toNat)
  kpk_eval : evalGetKyberPreKey entries chOt chLr kp.preKeyId = some kpkRec
  kpk_kem : kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec)
  opk_none : pm.preKeyId = none
  v_id_kp : DirValidRead entries [] chIdOwn idKeyPairFileBytes
  id_kp_eval : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk)
  dec_term : Kyber1024DecapsTerminates kpkSec
  bob_pre : pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kp.ciphertext none
  bob_eval : pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec
    kp.ciphertext none (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp = .ok bobSd0
  v_reg : DirValidRead entries [] chIdOwn regIdFileBytes
  reg_eval : evalGetLocalRegId entries chIdOwn = some localRegId
  bob_sd1_eq : bobSd1 = { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId }
  archive_bnd : pops.archiveCurrBounded none
  prom_prev : pops.promotePrev [] none = []
  sess_ser_bnd : sops.sessSerBounded [] (some bobSd1)
  sess_enc : sops.sessEnc [] (some bobSd1) = some serBytes
  write_pre : Bug16WritePre entries sessionsDirBytes (addressTextBytes rName rDev) serBytes
  sc_some : bobSd1.senderChain = some sc
  rc_nil : bobSd1.receiverChains = []
  ppk_none : bobSd1.pendingPreKey = none
  pkp_none : bobSd1.pendingKyberPreKey = none
  sc_bnd : ProtoChainCloneBounded sc
  loc_ne : bobSd1.localIdentityPublic.length ≠ 0
  loc_max : bobSd1.localIdentityPublic.length ≤ MAX_MALLOC_REQ
  rem_ne : bobSd1.remoteIdentityPublic.length ≠ 0
  rem_max : bobSd1.remoteIdentityPublic.length ≤ MAX_MALLOC_REQ
  rk_ne : bobSd1.rootKey.length ≠ 0
  rk_max : bobSd1.rootKey.length ≤ MAX_MALLOC_REQ
  abk_ne : bobSd1.aliceBaseKey.length ≠ 0
  abk_max : bobSd1.aliceBaseKey.length ≤ MAX_MALLOC_REQ
  pq_ne : bobSd1.pqRatchetState.length ≠ 0
  pq_max : bobSd1.pqRatchetState.length ≤ MAX_MALLOC_REQ
  ver_nz : bobSd1.sessionVersion ≠ 0#32
  ver_ne : bobSd1.sessionVersion ≠ pm.message.messageVersion.zeroExtend 32

/-- `AbiSpec` for `bug16MdpClosureAtom` on the `Bug16` witness path:
mutates `DirOwn ... [] ↦ [(addrTxt, serBytes)]` AND `fsEntries .full entries ↦ fsEntries .full dirtyEntries`,
then returns `Poll::Ready(Err)` with state `1#8` at `a.futPtr + 0x2d0`. -/
@[expose] def bug16MdpClosureSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (a : MdpFrontArgs) (dqCt dqR dqL dqIdOwn dqIdPeers dqSpk dqOt dqLr : Dfrac)
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chOt chLr : DirChanges)
    (bobSd1 : ProtoSessionData) (sc : ProtoChainData) (serBytes : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := bug16MdpClosureStack m pops sops
  pre := fun rb =>
    ⌜rb.x0 = a.pollSretPtr ∧ rb.x1 = a.futPtr ∧ rb.x2 = a.cxPtr ∧
      Bug16MdpArgsValid a ∧
      bug16MdpClosurePhys pops sops bobSd1 sc ≤ physAvail ∧
      bug16MdpClosureSlots pops sops bobSd1 sc ≤ slotsAvail⌝ ∗
    ptsToUninit a.pollSretPtr 48 ∗
    Bug16MdpFutureInitOwn pl a.futPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr a.sessionStorePtr
      a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr a.kyberPreKeyStorePtr a.csprngPtr ∗
    PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
    CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
    CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
    DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
    DirOwn m.Block (a.identityStorePtr + 40#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dqIdPeers chIdPeers ∗
    DirOwn m.Block a.signedPreKeyStorePtr
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
    DirOwn m.Block a.kyberPreKeyStorePtr
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqOt chOt ∗
    DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqLr chLr ∗
    DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full [] ∗
    fdCredit 1 ∗ fsEntries .full entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    let addrTxt := addressTextBytes rName rDev
    let dirtyEntries := bug16WriteEntries entries sessionsDirBytes addrTxt serBytes
    ∃ₛ paF saF : Nat,
      ⌜physAvail - bug16MdpClosurePhys pops sops bobSd1 sc ≤ paF ∧
        slotsAvail - bug16MdpClosureSlots pops sops bobSd1 sc ≤ saF⌝ ∗
      PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
      ptsToUninit a.futPtr 0x2d0 ∗ ptsToU8 (a.futPtr + 0x2d0#64) .full 1#8 ∗
      ptsToUninit (a.futPtr + 0x2d1#64) 0x517 ∗
      PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
      CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
      CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
      DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
      DirOwn m.Block (a.identityStorePtr + 40#64)
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dqIdPeers chIdPeers ∗
      DirOwn m.Block a.signedPreKeyStorePtr
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
      DirOwn m.Block a.kyberPreKeyStorePtr
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqOt chOt ∗
      DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqLr chLr ∗
      DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full [(addrTxt, serBytes)] ∗
      fdCredit 1 ∗ fsEntries .full dirtyEntries ∗ m.Heap paF saF

#derive_abi_frames bug16MdpClosureSpec

attribute [local irreducible] mallocPhysCost mallocSlotsCost

private theorem b16_reaches_forget_kp_60 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (ptr : BitVec 64) (kp : KeyPair)
    (hperm : P ⊢ (LibsignalBinary.Proofs.Protocol.DefsLayout.KeyPairAt ptr .full kp ∗
      ptsToUninit (ptr + 0x40#64) 0x20) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit ptr 0x60 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.KeyPairAt,
    LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt,
    LibsignalBinary.Proofs.Protocol.DefsLayout.PrivateKeyAt]
  sym_open_inv as ⟨_, _, _⟩
  refine reaches_forget_ptsTo ptr 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (ptr + 32#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit ptr 32 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ptr 64 0x20 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm) hk

set_option maxHeartbeats 600000 in
/-- Composes Phases 1a–1d (`+0x0000 → +0x36e8`). -/
private theorem b16_phase1_all_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre : SepProp}
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 : MachineRegs} {rem physAvail slotsAvail : Nat}
    {dqCt dqR dqL dqIdOwn dqIdPeers dqSpk dqOt dqLr : Dfrac}
    {entries : FsPath → Option FsEntry} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSpk chOt chLr : DirChanges}
    {spkRec kpkRec : SignedPreKeyRecordStructure} {ourSpkKp : KeyPair} {kp : KyberPayload}
    {kpkPub kpkSec : List (BitVec 8)} {ourIk : IdentityKey} {ourIdSk : PrivateKey}
    {bobSd0 bobSd1 : ProtoSessionData} {sc : ProtoChainData}
    {localRegId : BitVec 32} {serBytes : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : bug16MdpClosureStack m pops sops - 3344 ≤ rem)
    (hpa0 : bug16Phase1Phys pops sops ≤ physAvail)
    (hsa0 : bug16Phase1Slots pops sops ≤ slotsAvail)
    (hx0 : rb0.x0 = a.pollSretPtr) (hx1 : rb0.x1 = a.futPtr) (hx2 : rb0.x2 = a.cxPtr)
    (hw : Bug16MdpWitnessHyps pops sops entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chOt chLr spkRec kpkRec ourSpkKp kp kpkPub kpkSec
      ourIk ourIdSk bobSd0 bobSd1 sc localRegId serBytes)
    (hk : ∀ pa4 sa4 (r4 : MachineRegs),
      physAvail - bug16Phase1Phys pops sops ≤ pa4 →
      slotsAvail - bug16Phase1Slots pops sops ≤ sa4 →
      r4.sp = rb0.sp - 0xd10#64 → r4.x8 = 0#64 → r4.x19 = a.futPtr →
      r4.x20 = a.pollSretPtr → r4.x23 = a.futPtr + 0x502#64 →
      r4.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64 → r4.x26 = a.futPtr + 0x3a0#64 →
      r4.x27 = a.cxPtr → r4.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r4 →
      let spF := rb0.sp - 0xd10#64
      Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x36e8#64)
        (ctx ∗ regsOwn r4 ∗ StackBelow spF rem ∗
          ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x88 ∗
          DecryptPrekey0.Bug16PpiEnv pl a ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.KeyPairAt (a.futPtr + 0x3a8#64) .full ourSpkKp ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.KemKeyPairOwn m.Block (a.futPtr + 0x3e8#64) .full kpkPub kpkSec ∗
          ptsToU64 (a.futPtr + 0x498#64) .full (a.ctPtr + 0x90#64) ∗
          ptsToUninit (a.futPtr + 0x4a0#64) 0x61 ∗
          ptsToU8 (a.futPtr + 0x501#64) .full 1#8 ∗
          ptsToU8 (a.futPtr + 0x502#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x503#64) 0x2e5 ∗
          ptsToUninit spF 0x80 ∗
          ptsToU64 (spF + 0x80#64) .full (a.futPtr + 0x3a8#64) ∗
          ptsToUninit (spF + 0x88#64) 0x18 ∗
          ptsToU64 (spF + 0xa0#64) .full a.pollSretPtr ∗
          ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x502#64) ∗
          ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
          ptsToUninit (spF + 0xb8#64) 0xbe8 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
          DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
          DirOwn m.Block (a.identityStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dqIdPeers chIdPeers ∗
          DirOwn m.Block a.signedPreKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
          DirOwn m.Block a.kyberPreKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqOt chOt ∗
          DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqLr chLr ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full [] ∗
          fdCredit 1 ∗ fsEntries .full entries ∗ m.Heap pa4 sa4) post) :
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (rem + 3344) ∗
        ptsToUninit a.pollSretPtr 48 ∗
        Bug16MdpFutureInitOwn pl a.futPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr a.sessionStorePtr
          a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr a.kyberPreKeyStorePtr a.csprngPtr ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dqIdPeers chIdPeers ∗
        DirOwn m.Block a.signedPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
        DirOwn m.Block a.kyberPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqOt chOt ∗
        DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqLr chLr ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full [] ∗
        fdCredit 1 ∗ fsEntries .full entries ∗ m.Heap physAvail slotsAvail) post := by
  rcases hw.peer_opt with ⟨peerOpt, hpeer, htrusted⟩
  let CT := PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs
  let REM := CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev
  let LOC := CliAddressOwn m.Block a.localAddrPtr dqL lName lDev
  let ID_O := DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn
  let ID_P := DirOwn m.Block (a.identityStorePtr + 40#64)
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dqIdPeers chIdPeers
  let SPK := DirOwn m.Block a.signedPreKeyStorePtr
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk
  let KOT := DirOwn m.Block a.kyberPreKeyStorePtr
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqOt chOt
  let KLR := DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqLr chLr
  let SESS0 := DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full []
  refine Reaches.mono_pre (by dsimp only [CT, LOC, ID_O, ID_P, SPK, KOT, KLR]; sep_frame)
    (b16_phase1a_load_session_ok (Frame := CT ∗ LOC ∗ ID_O ∗ ID_P ∗ SPK ∗ KOT ∗ KLR) m d a ha hsp0 hf_le
      (by dsimp only [bug16MdpClosureStack] at hrem; omega)
      (by dsimp only [bug16Phase1Phys] at hpa0; omega)
      (by dsimp only [bug16Phase1Slots] at hsa0; omega)
      hw.rn_len hw.v_sess hw.b_sess hw.hload hx0 hx1 hx2
      fun pa1 sa1 r1 hpa1 hsa1 hsp1 h19_1 h20_1 h21_1 h26_1 h27_1 h29_1 hsimd1 => ?_)
  rw [Nat.add_sub_cancel]
  refine Reaches.mono_pre (by dsimp only [CT, ID_P, SESS0]; sep_frame)
    (b16_phase1b_trust_and_promote_ok (Frame := SESS0 ∗ LOC ∗ ID_O ∗ SPK ∗ KOT ∗ KLR) m d a ha hsp0 hf_le
      (by dsimp only [bug16MdpClosureStack] at hrem; omega)
      (by dsimp only [bug16Phase1Phys] at hpa0; omega)
      (by dsimp only [bug16Phase1Slots] at hsa0; omega)
      hw.rn_len hw.v_id_peers hpeer htrusted hw.pm_bnd hw.pm_eval hw.ver_ne3
      hsp1 h19_1 h20_1 h21_1 h26_1 h27_1 h29_1 hsimd1
      fun pa2 sa2 r2 hpa2 hsa2 hsp2 h8_2 h19_2 h20_2 h23_2 h26_2 h27_2 h28_2 h29_2 hsimd2 => ?_)
  refine Reaches.mono_pre (by dsimp only [SPK, REM, ID_P]; sep_frame)
    (b16_phase1c_get_spk_ok (Frame := SESS0 ∗ REM ∗ LOC ∗ ID_O ∗ ID_P ∗ KOT ∗ KLR) m d a ha hsp0 hf_le
      (by dsimp only [bug16MdpClosureStack] at hrem; omega)
      (by dsimp only [bug16Phase1Phys] at hpa0; omega)
      (by dsimp only [bug16Phase1Slots] at hsa0; omega)
      hw.v_spk hw.b_spk hw.spk_eval hw.spk_kp hw.kp_some
      hsp2 h8_2 h19_2 h20_2 h23_2 h26_2 h27_2 h28_2 h29_2 hsimd2
      fun kpkFut pa3 sa3 r3 hpa3 hsa3 hsp3 h0_3 h1_3 h19_3 h20_3 h21_3 h23_3 h25_3 h26_3 h27_3 h29_3 hsimd3 => ?_)
  refine Reaches.mono_pre (by dsimp only [KOT, KLR, SPK]; sep_frame)
    (b16_phase1d_get_kpk_ok (Frame := SESS0 ∗ REM ∗ LOC ∗ ID_O ∗ ID_P ∗ SPK) m d a ha hsp0 hf_le
      (by dsimp only [bug16MdpClosureStack] at hrem; omega)
      (by dsimp only [bug16Phase1Phys] at hpa0; omega)
      (by dsimp only [bug16Phase1Slots] at hsa0; omega)
      hw.v_ot hw.v_lr hw.b_ot hw.b_lr hw.kpk_eval hw.kpk_kem hw.kp_some hw.opk_none
      hsp3 h0_3 h1_3 h19_3 h20_3 h21_3 h23_3 h25_3 h26_3 h27_3 h29_3 hsimd3
      fun pa4 sa4 r4 hpa4 hsa4 hsp4 h8_4 h19_4 h20_4 h23_4 h25_4 h26_4 h27_4 h29_4 hsimd4 => ?_)
  exact Reaches.mono_pre (by dsimp only [SESS0, REM, LOC, ID_O, ID_P, SPK]; sep_perm)
    (hk pa4 sa4 r4 (by dsimp only [bug16Phase1Phys]; omega) (by dsimp only [bug16Phase1Slots]; omega)
      hsp4 h8_4 h19_4 h20_4 h23_4 h25_4 h26_4 h27_4 h29_4 hsimd4)

set_option maxHeartbeats 600000 in
/-- Composes Phases 2a–2c (`+0x36e8 → +0x1784`) up to session commit. -/
private theorem b16_phase2_all_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre : SepProp}
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 r4 : MachineRegs} {rem pa4 sa4 : Nat}
    {dqCt dqR dqL dqIdOwn dqIdPeers dqSpk dqOt dqLr : Dfrac}
    {entries : FsPath → Option FsEntry} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSpk chOt chLr : DirChanges}
    {spkRec kpkRec : SignedPreKeyRecordStructure} {ourSpkKp : KeyPair} {kp : KyberPayload}
    {kpkPub kpkSec : List (BitVec 8)} {ourIk : IdentityKey} {ourIdSk : PrivateKey}
    {bobSd0 bobSd1 : ProtoSessionData} {sc : ProtoChainData}
    {localRegId : BitVec 32} {serBytes : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : bug16MdpClosureStack m pops sops - 3344 ≤ rem)
    (hpa4 : bug16Phase2Phys pops sops ≤ pa4)
    (hsa4 : bug16Phase2Slots pops sops ≤ sa4)
    (hsp4 : r4.sp = rb0.sp - 0xd10#64) (h8_4 : r4.x8 = 0#64) (h19_4 : r4.x19 = a.futPtr)
    (h20_4 : r4.x20 = a.pollSretPtr) (h23_4 : r4.x23 = a.futPtr + 0x502#64)
    (h25_4 : r4.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64) (h26_4 : r4.x26 = a.futPtr + 0x3a0#64)
    (h27_4 : r4.x27 = a.cxPtr) (h29_4 : r4.x29 = rb0.sp - 0x60#64) (hsimd4 : SimdV10To15Eq rb0 r4)
    (hcst8_ro : ctx ⊢ ptsTo (pl.atomAddr cst8Atom.id) .discarded sessionsDirBytes)
    (hcst8_bnd : (pl.atomAddr cst8Atom.id).toNat + sessionsDirBytes.length ≤ 2 ^ 64)
    (hw : Bug16MdpWitnessHyps pops sops entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chOt chLr spkRec kpkRec ourSpkKp kp kpkPub kpkSec
      ourIk ourIdSk bobSd0 bobSd1 sc localRegId serBytes)
    (hk : ∀ pa7 sa7 (r7 : MachineRegs),
      pa4 - bug16Phase2Phys pops sops ≤ pa7 →
      sa4 - bug16Phase2Slots pops sops ≤ sa7 →
      r7.sp = rb0.sp - 0xd10#64 → r7.x19 = a.futPtr → r7.x20 = a.pollSretPtr →
      r7.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64 → r7.x27 = a.cxPtr →
      r7.x28 = (rb0.sp - 0xd10#64) + 0x210#64 → r7.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 r7 →
      let spF := rb0.sp - 0xd10#64
      let addrTxt := addressTextBytes rName rDev
      let dirtyEntries := bug16WriteEntries entries sessionsDirBytes addrTxt serBytes
      Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x1784#64)
        (ctx ∗ regsOwn r7 ∗ StackBelow spF rem ∗
          ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some bobSd1) ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x598 ∗
          ptsToUninit spF 0xca0 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
          DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
          DirOwn m.Block (a.identityStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dqIdPeers chIdPeers ∗
          DirOwn m.Block a.signedPreKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
          DirOwn m.Block a.kyberPreKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqOt chOt ∗
          DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqLr chLr ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full [(addrTxt, serBytes)] ∗
          fdCredit 1 ∗ fsEntries .full dirtyEntries ∗ m.Heap pa7 sa7) post) :
    let spF := rb0.sp - 0xd10#64
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x36e8#64)
      (ctx ∗ regsOwn r4 ∗ StackBelow spF rem ∗
        ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x88 ∗
        DecryptPrekey0.Bug16PpiEnv pl a ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.KeyPairAt (a.futPtr + 0x3a8#64) .full ourSpkKp ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.KemKeyPairOwn m.Block (a.futPtr + 0x3e8#64) .full kpkPub kpkSec ∗
        ptsToU64 (a.futPtr + 0x498#64) .full (a.ctPtr + 0x90#64) ∗
        ptsToUninit (a.futPtr + 0x4a0#64) 0x61 ∗
        ptsToU8 (a.futPtr + 0x501#64) .full 1#8 ∗
        ptsToU8 (a.futPtr + 0x502#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x503#64) 0x2e5 ∗
        ptsToUninit spF 0x80 ∗
        ptsToU64 (spF + 0x80#64) .full (a.futPtr + 0x3a8#64) ∗
        ptsToUninit (spF + 0x88#64) 0x18 ∗
        ptsToU64 (spF + 0xa0#64) .full a.pollSretPtr ∗
        ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x502#64) ∗
        ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
        ptsToUninit (spF + 0xb8#64) 0xbe8 ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dqIdPeers chIdPeers ∗
        DirOwn m.Block a.signedPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
        DirOwn m.Block a.kyberPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqOt chOt ∗
        DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqLr chLr ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full [] ∗
        fdCredit 1 ∗ fsEntries .full entries ∗ m.Heap pa4 sa4) post := by
  dsimp only
  let CT := PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs
  let REM := CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev
  let LOC := CliAddressOwn m.Block a.localAddrPtr dqL lName lDev
  let ID_O := DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn
  let ID_P := DirOwn m.Block (a.identityStorePtr + 40#64)
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dqIdPeers chIdPeers
  let SPK := DirOwn m.Block a.signedPreKeyStorePtr
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk
  let KOT := DirOwn m.Block a.kyberPreKeyStorePtr
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqOt chOt
  let KLR := DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqLr chLr
  let SESS0 := DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full []
  let F2a := ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
    MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
    SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
    ptsToUninit (a.futPtr + 0x250#64) 0x88 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
    SESS0 ∗ ID_P ∗ SPK ∗ KOT ∗ KLR
  refine Reaches.mono_pre (by dsimp only [F2a, SESS0, ID_P, SPK, KOT, KLR]; sep_frame)
    (b16_phase2a_id_kp_and_bob_ok (Frame := F2a) m d a ha hsp0 hf_le
      (by dsimp only [bug16MdpClosureStack] at hrem; omega)
      (by dsimp only [bug16Phase2Phys] at hpa4; omega)
      (by dsimp only [bug16Phase2Slots] at hsa4; omega)
      hw.v_id_kp hw.id_kp_eval hw.kp_some hw.allow_mlkem hw.dec_term hw.bob_pre hw.bob_eval
      hsp4 h8_4 h19_4 h20_4 h23_4 h25_4 h26_4 h27_4 h29_4 hsimd4
      fun pa5 sa5 r5 hpa5 hsa5 hsp5 h19_5 h20_5 h25_5 h26_5 h29_5 hsimd5 => ?_)
  let F2b := ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
    MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ ptsToUninit (a.futPtr + 0x250#64) 0x88 ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.KeyPairAt (a.futPtr + 0x3a8#64) .full ourSpkKp ∗
    ptsToUninit (a.futPtr + 0x3e8#64) 0x20 ∗ ptsToU8 (a.futPtr + 0x502#64) .full 0#8 ∗
    ptsToUninit (a.futPtr + 0x503#64) 5 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
    SESS0 ∗ REM ∗ LOC ∗ ID_P ∗ SPK ∗ KOT ∗ KLR
  refine Reaches.mono_pre (by dsimp only [F2a, F2b, REM, LOC]; sep_frame)
    (b16_phase2b_bob_and_promote_ok (Frame := F2b) m d a ha hsp0 hf_le
      (by dsimp only [bug16MdpClosureStack] at hrem; omega)
      (by dsimp only [bug16Phase2Phys] at hpa4; omega)
      (by dsimp only [bug16Phase2Slots] at hsa4; omega)
      hw.v_reg hw.reg_eval hw.kp_some hw.opk_none hw.archive_bnd hw.prom_prev
      hsp5 h19_5 h20_5 h25_5 h26_5 h29_5 hsimd5
      fun pa6 sa6 r6 hpa6 hsa6 hsp6 h10_6 h11_6 h19_6 h20_6 h21_6 h22_6 h23_6 h24_6 h25_6 h26_6 h28_6 h29_6 hsimd6 => ?_)
  rw [← hw.bob_sd1_eq]
  refine b16_reaches_forget_kp_60 (a.futPtr + 0x3a8#64) ourSpkKp
    (by dsimp only [F2b]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  let F2c := ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
    MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ CT ∗ LOC ∗ ID_O ∗ ID_P ∗ SPK ∗ KOT ∗ KLR
  refine Reaches.mono_pre (by dsimp only [F2c, CT, ID_O, REM, SESS0]; sep_frame)
    (b16_phase2c_drop_ppi_and_store_session_ok (Frame := F2c) m d a ha hsp0 hf_le
      (by dsimp only [bug16MdpClosureStack] at hrem; omega)
      (by dsimp only [bug16Phase2Phys] at hpa4; omega)
      (by dsimp only [bug16Phase2Slots] at hsa4; omega)
      hw.rn_len hw.sess_ser_bnd hw.sess_enc hw.write_pre hcst8_ro hcst8_bnd
      hsp6 h10_6 h11_6 h19_6 h20_6 h21_6 h22_6 h23_6 h24_6 h25_6 h26_6 h28_6 h29_6 hsimd6
      fun pa7 sa7 r7 hpa7 hsa7 hsp7 h19_7 h20_7 h25_7 h27_7 h28_7 h29_7 hsimd7 => ?_)
  exact Reaches.mono_pre (by dsimp only [F2c, CT, LOC, ID_O, ID_P, SPK, KOT, KLR]; sep_perm)
    (hk pa7 sa7 r7 (by dsimp only [bug16Phase2Phys]; omega) (by dsimp only [bug16Phase2Slots]; omega)
      hsp7 h19_7 h20_7 h25_7 h27_7 h28_7 h29_7 hsimd7)

set_option maxHeartbeats 600000 in
/-- Composes Phases 1–3 into a full `AbiCallOk` on `bug16MdpClosureAtom`. -/
theorem bug16_message_decrypt_prekey_closure_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre : SepProp}
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {dqCt dqR dqL dqIdOwn dqIdPeers dqSpk dqOt dqLr : Dfrac}
    {entries : FsPath → Option FsEntry} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSpk chOt chLr : DirChanges}
    {spkRec kpkRec : SignedPreKeyRecordStructure} {ourSpkKp : KeyPair} {kp : KyberPayload}
    {kpkPub kpkSec : List (BitVec 8)} {ourIk : IdentityKey} {ourIdSk : PrivateKey}
    {bobSd0 bobSd1 : ProtoSessionData} {sc : ProtoChainData}
    {localRegId : BitVec 32} {serBytes : List (BitVec 8)} {physAvail slotsAvail : Nat}
    (hcst8_ro : ctx ⊢ ptsTo (pl.atomAddr cst8Atom.id) .discarded sessionsDirBytes)
    (hcst8_bnd : (pl.atomAddr cst8Atom.id).toNat + sessionsDirBytes.length ≤ 2 ^ 64)
    (hw : Bug16MdpWitnessHyps pops sops entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chOt chLr spkRec kpkRec ourSpkKp kp kpkPub kpkSec
      ourIk ourIdSk bobSd0 bobSd1 sc localRegId serBytes) :
    AbiCallOk onExit (pl.atomAddr bug16MdpClosureAtom.id) ctx
      (bug16MdpClosureSpec m pops sops a dqCt dqR dqL dqIdOwn dqIdPeers dqSpk dqOt dqLr
        entries pm innerAddrs rName rDev lName lDev chIdOwn chIdPeers chSpk chOt chLr
        bobSd1 sc serBytes physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  let rem := bug16MdpClosureStack m pops sops - 3344
  have hrem_eq : bug16MdpClosureStack m pops sops = rem + 3344 := by
    dsimp only [rem, bug16MdpClosureStack]; omega
  dsimp only [bug16MdpClosureSpec]; rw [hrem_eq]
  apply Reaches.assert_pure (φ := rem + 3344 ≤ rb0.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame); intro hsp_bnd
  sym_open_inv as ⟨hx0, hx1, hx2, ha, hpa0, hsa0⟩
  have hf_le : 3344 ≤ rb0.sp.toNat := by omega
  let CT := PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs
  let REM := CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev
  let LOC := CliAddressOwn m.Block a.localAddrPtr dqL lName lDev
  let ID_O := DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn
  let ID_P := DirOwn m.Block (a.identityStorePtr + 40#64)
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dqIdPeers chIdPeers
  let SPK := DirOwn m.Block a.signedPreKeyStorePtr
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk
  let KOT := DirOwn m.Block a.kyberPreKeyStorePtr
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqOt chOt
  let KLR := DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqLr chLr
  let SESS1 := DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full
    [(addressTextBytes rName rDev, serBytes)]
  let FS1 := fsEntries .full (bug16WriteEntries entries sessionsDirBytes (addressTextBytes rName rDev) serBytes)
  refine b16_phase1_all_ok m d a ha hsp0 hf_le (Nat.le_refl _)
    (by dsimp only [bug16MdpClosurePhys, bug16Phases12Phys] at hpa0; omega)
    (by dsimp only [bug16MdpClosureSlots, bug16Phases12Slots] at hsa0; omega)
    hx0 hx1 hx2 hw
    fun pa4 sa4 r4 hpa4 hsa4 hsp4 h8_4 h19_4 h20_4 h23_4 h25_4 h26_4 h27_4 h29_4 hsimd4 => ?_
  refine b16_phase2_all_ok m d a ha hsp0 hf_le (Nat.le_refl _)
    (by dsimp only [bug16MdpClosurePhys, bug16Phases12Phys] at hpa0; omega)
    (by dsimp only [bug16MdpClosureSlots, bug16Phases12Slots] at hsa0; omega)
    hsp4 h8_4 h19_4 h20_4 h23_4 h25_4 h26_4 h27_4 h29_4 hsimd4 hcst8_ro hcst8_bnd hw
    fun pa7 sa7 r7 hpa7 hsa7 hsp7 h19_7 h20_7 h25_7 h27_7 h28_7 h29_7 hsimd7 => ?_
  let F3a1 := ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
    ptsToUninit (a.futPtr + 0x250#64) 0x598 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
    REM ∗ LOC ∗ ID_O ∗ ID_P ∗ SPK ∗ KOT ∗ KLR ∗ SESS1 ∗ fdCredit 1 ∗ FS1
  refine Reaches.mono_pre (by dsimp only [F3a1, REM, LOC, ID_O, ID_P, SPK, KOT, KLR, SESS1, FS1]; sep_frame)
    (b16_phase3a1_clone_front_ok (Frame := F3a1) m d a ha hsp0 hf_le
      (by dsimp only [rem, bug16MdpClosureStack, bug16Phase3Stack]; omega)
      (by dsimp only [bug16MdpClosurePhys, bug16Phases12Phys] at hpa0; omega)
      (by dsimp only [bug16MdpClosureSlots, bug16Phases12Slots] at hsa0; omega)
      hw.sc_some hw.rc_nil hw.ppk_none hw.pkp_none hw.sc_bnd
      hw.loc_ne hw.loc_max hw.rem_ne hw.rem_max hw.rk_ne hw.rk_max
      hsp7 h19_7 h20_7 h25_7 h27_7 h28_7 h29_7 hsimd7
      fun o1 o2 o3 scW0 scTail96 rBa4 hsc96 hspB h19_B h20_B h22_B h23_B h24_B h27_B h29_B hsimdB => ?_)
  let F3a2 := MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ CT ∗ F3a1
  refine Reaches.mono_pre (by dsimp only [F3a2, CT]; sep_frame)
    (b16_phase3a2_clone_assemble_ok (Frame := F3a2) m d a ha hsp0 hf_le
      (by dsimp only [rem, bug16MdpClosureStack]; omega)
      (by dsimp only [bug16MdpClosurePhys, bug16Phases12Phys, bug16Phase3Phys] at hpa0; omega)
      (by dsimp only [bug16MdpClosureSlots, bug16Phases12Slots, bug16Phase3Slots] at hsa0; omega)
      hw.sc_some hw.rc_nil hw.ppk_none hw.pkp_none
      hw.abk_ne hw.abk_max hw.pq_ne hw.pq_max hw.ver_nz hw.ver_ne
      hsc96 hspB h19_B h20_B h22_B h23_B h24_B h27_B h29_B hsimdB
      fun rE80 hspE h9_E h19_E h20_E h29_E hsimdE => ?_)
  let F3b := CT ∗ REM ∗ LOC ∗ ID_O ∗ ID_P ∗ SPK ∗ KOT ∗ KLR ∗ SESS1 ∗ fdCredit 1 ∗ FS1
  refine Reaches.mono_pre (by dsimp only [F3a2, F3a1, F3b]; sep_frame)
    (b16_phase3b_err_and_ret_ok (Frame := F3b) m d a ha hsp0 hf_le
      (by dsimp only [rem, bug16MdpClosureStack, bug16Phase3Stack]; omega)
      (by dsimp only [bug16MdpClosurePhys, bug16Phases12Phys, bug16Phase3Phys] at hpa0; omega)
      (by dsimp only [bug16MdpClosureSlots, bug16Phases12Slots, bug16Phase3Slots] at hsa0; omega)
      hspE h9_E h19_E h20_E h29_E hsimdE
      fun paF saF hpaF hsaF => ?_)
  refine Entails.trans ?_ (sepExists_intro _ paF)
  refine Entails.trans ?_ (sepExists_intro _ saF)
  rw [pure_eq_emp ⟨by dsimp only [bug16MdpClosurePhys, bug16Phases12Phys, bug16Phase3Phys] at *; omega,
    by dsimp only [bug16MdpClosureSlots, bug16Phases12Slots, bug16Phase3Slots] at *; omega⟩, emp_sepConj]
  dsimp only [F3b, CT, REM, LOC, ID_O, ID_P, SPK, KOT, KLR, SESS1, FS1]; sep_perm

/-! ## 6. Outer `bug16DecryptPrekeyAtom` Wrapper (`600` B, `2160` B Frame) -/

/-- `AbiSpec` for `bug16DecryptPrekeyAtom` (`libsignal_cli_handshake::decrypt_prekey`) on the
`Bug16` witness path — identical calling convention to `HrmSpecs.handshakeDecryptPrekeySpec`,
returning `PollReadyVecResultOwn ... none` with `fsEntries .full dirtyEntries` committed! -/
@[expose] def bug16DecryptPrekeySpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr : BitVec 64)
    (dqCt dqR dqL dqIdOwn dqIdPeers dqSpk dqOt dqLr : Dfrac)
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chOt chLr : DirChanges)
    (bobSd1 : ProtoSessionData) (sc : ProtoChainData) (serBytes : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 2160 + bug16MdpClosureStack m pops sops
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = ctPtr ∧ rb.x1 = remotePtr ∧ rb.x2 = localPtr ∧
      rb.x3 = sessPtr ∧ rb.x4 = pl.atomAddr sessionStoreVtAtom.id ∧
      rb.x5 = idPtr ∧ rb.x6 = pl.atomAddr identityStoreVtAtom.id ∧ rb.x7 = opkPtr ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      ctPtr ≠ 0#64 ∧ ctPtr.toNat % 8 = 0 ∧ ctPtr.toNat + 248 ≤ 2 ^ 64 ∧
      remotePtr ≠ 0#64 ∧ remotePtr.toNat % 8 = 0 ∧
      localPtr ≠ 0#64 ∧ localPtr.toNat % 8 = 0 ∧
      sessPtr ≠ 0#64 ∧ sessPtr.toNat % 8 = 0 ∧
      idPtr ≠ 0#64 ∧ idPtr.toNat % 8 = 0 ∧ idPtr.toNat + 80 ≤ 2 ^ 64 ∧
      opkPtr ≠ 0#64 ∧ opkPtr.toNat % 8 = 0 ∧
      spkPtr ≠ 0#64 ∧ spkPtr.toNat % 8 = 0 ∧
      kpkPtr ≠ 0#64 ∧ kpkPtr.toNat % 8 = 0 ∧ kpkPtr.toNat + 80 ≤ 2 ^ 64 ∧
      bug16MdpClosurePhys pops sops bobSd1 sc ≤ physAvail ∧
      bug16MdpClosureSlots pops sops bobSd1 sc ≤ slotsAvail⌝ ∗
    ptsTo rb.sp .full
      (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr ++
        leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr ++
        leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) ∗
    ptsToUninit sretPtr 48 ∗
    PreKeySignalMessageOwn m.Block ctPtr dqCt pm innerAddrs ∗
    CliAddressOwn m.Block remotePtr dqR rName rDev ∗
    CliAddressOwn m.Block localPtr dqL lName lDev ∗
    DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
    DirOwn m.Block (idPtr + 40#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dqIdPeers chIdPeers ∗
    DirOwn m.Block spkPtr
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
    DirOwn m.Block kpkPtr
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqOt chOt ∗
    DirOwn m.Block (kpkPtr + 40#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqLr chLr ∗
    DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full [] ∗
    fdCredit 1 ∗ fsEntries .full entries ∗ m.Heap physAvail slotsAvail
  post := fun rb _ =>
    let addrTxt := addressTextBytes rName rDev
    let dirtyEntries := bug16WriteEntries entries sessionsDirBytes addrTxt serBytes
    ∃ₛ paF saF : Nat,
      ⌜physAvail - bug16MdpClosurePhys pops sops bobSd1 sc ≤ paF ∧
        slotsAvail - bug16MdpClosureSlots pops sops bobSd1 sc ≤ saF⌝ ∗
      ptsTo rb.sp .full
        (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr ++
          leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr ++
          leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) ∗
      PollReadyVecResultOwn m.Block sretPtr none ∗
      PreKeySignalMessageOwn m.Block ctPtr dqCt pm innerAddrs ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗
      CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 dqIdOwn chIdOwn ∗
      DirOwn m.Block (idPtr + 40#64)
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dqIdPeers chIdPeers ∗
      DirOwn m.Block spkPtr
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
      DirOwn m.Block kpkPtr
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqOt chOt ∗
      DirOwn m.Block (kpkPtr + 40#64)
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqLr chLr ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full [(addrTxt, serBytes)] ∗
      fdCredit 1 ∗ fsEntries .full dirtyEntries ∗ m.Heap paF saF

#derive_abi_frames bug16DecryptPrekeySpec

set_option maxHeartbeats 400000 in
/-- Verifies `bug16DecryptPrekeyAtom` (`600` B) on the `Bug16` witness path via
`bug16_message_decrypt_prekey_closure_ok`. -/
theorem bug16_decrypt_prekey_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre : SepProp}
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre)
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr : BitVec 64)
    {dqCt dqR dqL dqIdOwn dqIdPeers dqSpk dqOt dqLr : Dfrac}
    {entries : FsPath → Option FsEntry} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSpk chOt chLr : DirChanges}
    {spkRec kpkRec : SignedPreKeyRecordStructure} {ourSpkKp : KeyPair} {kp : KyberPayload}
    {kpkPub kpkSec : List (BitVec 8)} {ourIk : IdentityKey} {ourIdSk : PrivateKey}
    {bobSd0 bobSd1 : ProtoSessionData} {sc : ProtoChainData}
    {localRegId : BitVec 32} {serBytes : List (BitVec 8)} {physAvail slotsAvail : Nat}
    (hcst8_ro : ctx ⊢ ptsTo (pl.atomAddr cst8Atom.id) .discarded sessionsDirBytes)
    (hcst8_bnd : (pl.atomAddr cst8Atom.id).toNat + sessionsDirBytes.length ≤ 2 ^ 64)
    (hw : Bug16MdpWitnessHyps pops sops entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chOt chLr spkRec kpkRec ourSpkKp kp kpkPub kpkSec
      ourIk ourIdSk bobSd0 bobSd1 sc localRegId serBytes) :
    AbiCallOk onExit (pl.atomAddr bug16DecryptPrekeyAtom.id) ctx
      (bug16DecryptPrekeySpec m pops sops sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr
        spkPtr kpkPtr dqCt dqR dqL dqIdOwn dqIdPeers dqSpk dqOt dqLr entries pm innerAddrs
        rName rDev lName lDev chIdOwn chIdPeers chSpk chOt chLr bobSd1 sc serBytes
        physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [bug16DecryptPrekeySpec]
  apply Reaches.assert_pure (φ := 2160 + bug16MdpClosureStack m pops sops ≤ rb0.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame); intro hsp_bnd
  sym_open_inv as ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7,
    hsret_ne, hsret_al, hsret_48, hct_ne, hct_al, hct_248, hrem_ne, hrem_al,
    hloc_ne, hloc_al, hsess_ne, hsess_al, hid_ne, hid_al, hid_80,
    hopk_ne, hopk_al, hspk_ne, hspk_al, hkpk_ne, hkpk_al, hkpk_80, hpa0, hsa0⟩
  have hcode : ctx ⊢ CodeAtomLoaded bug16DecryptPrekeyAtom pl := d.dec_code
  have hv60 := d.no_veneers bug16DecryptPrekeyAtom.id 0x60; have _ := hv60
  have hf_le : 2160 ≤ rb0.sp.toNat := by omega
  set spF := rb0.sp - 2160#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_ne : spF ≠ 0#64 := by
    dsimp only [spF, bug16MdpClosureStack] at hsp_bnd ⊢; bv_omega
  -- Allocate 0x870 = 2160 B frame (0x30 saved + 0x840 body)
  sym_stack_alloc 2160
  have hstk_sp : ptsToUninit spF 2160 =
      (ptsToUninit spF 16 ∗ ptsToUninit (spF + 16#64) 16 ∗ ptsToUninit (spF + 32#64) 16 ∗
        ptsToUninit (spF + 48#64) 16 ∗ ptsToUninit (spF + 64#64) 32 ∗ ptsToUninit (spF + 96#64) 16 ∗
        ptsToUninit (spF + 0x70#64) 0x260 ∗ ptsToUninit (spF + 0x2d0#64) 1 ∗
        ptsToUninit (spF + 0x2d1#64) 0x517 ∗ ptsToUninit (spF + 0x7e8#64) 16 ∗
        ptsToUninit (spF + 0x7f8#64) 8 ∗ ptsToUninit (spF + 0x800#64) 8 ∗
        ptsToUninit (spF + 0x808#64) 48 ∗ ptsToUninit (spF + 0x838#64) 8 ∗
        ptsToUninit (spF + 0x840#64) 16 ∗ ptsToUninit (spF + 0x850#64) 16 ∗
        ptsToUninit (spF + 0x860#64) 16) := by
    rw [split_uninit spF 16 2144 2160,
      split_uninit (spF + 16#64) 16 2128 2144, show (spF + 16#64) + 16#64 = spF + 32#64 by bv_omega,
      split_uninit (spF + 32#64) 16 2112 2128, show (spF + 32#64) + 16#64 = spF + 48#64 by bv_omega,
      split_uninit (spF + 48#64) 16 2096 2112, show (spF + 48#64) + 16#64 = spF + 64#64 by bv_omega,
      split_uninit (spF + 64#64) 32 2064 2096, show (spF + 64#64) + 32#64 = spF + 96#64 by bv_omega,
      split_uninit (spF + 96#64) 16 2048 2064, show (spF + 96#64) + 16#64 = spF + 0x70#64 by bv_omega,
      split_uninit (spF + 0x70#64) 0x260 0x5a0 2048, show (spF + 0x70#64) + 0x260#64 = spF + 0x2d0#64 by bv_omega,
      split_uninit (spF + 0x2d0#64) 1 0x59f 0x5a0, show (spF + 0x2d0#64) + 1#64 = spF + 0x2d1#64 by bv_omega,
      split_uninit (spF + 0x2d1#64) 0x517 0x88 0x59f, show (spF + 0x2d1#64) + 0x517#64 = spF + 0x7e8#64 by bv_omega,
      split_uninit (spF + 0x7e8#64) 16 0x78 0x88, show (spF + 0x7e8#64) + 16#64 = spF + 0x7f8#64 by bv_omega,
      split_uninit (spF + 0x7f8#64) 8 0x70 0x78, show (spF + 0x7f8#64) + 8#64 = spF + 0x800#64 by bv_omega,
      split_uninit (spF + 0x800#64) 8 0x68 0x70, show (spF + 0x800#64) + 8#64 = spF + 0x808#64 by bv_omega,
      split_uninit (spF + 0x808#64) 48 0x38 0x68, show (spF + 0x808#64) + 48#64 = spF + 0x838#64 by bv_omega,
      split_uninit (spF + 0x838#64) 8 0x30 0x38, show (spF + 0x838#64) + 8#64 = spF + 0x840#64 by bv_omega,
      split_uninit (spF + 0x840#64) 16 0x20 0x30, show (spF + 0x840#64) + 16#64 = spF + 0x850#64 by bv_omega,
      split_uninit (spF + 0x850#64) 16 0x10 0x20, show (spF + 0x850#64) + 16#64 = spF + 0x860#64 by bv_omega]
  sep_rw [Entails.of_eq hstk_sp]
  -- Split caller's 40-byte stack args into 32 B + 8 B for ldp q0, q1; ldr x8
  have harg40 : ptsTo rb0.sp .full
      (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr ++
        leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr ++
        leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) =
      (ptsTo rb0.sp .full
          (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++
            (leBytes64 spkPtr ++ (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr))) ∗
        ptsToU64 (rb0.sp + 32#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id)) := by
    dsimp only [ptsToU64]
    have h := ptsTo_append (addr := rb0.sp) (dq := .full)
      (bs1 := leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr ++
        leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr)
      (bs2 := leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) (by simp)
    rw [show (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr ++
        leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr).length = 32 by simp,
      show rb0.sp + BitVec.ofNat 64 32 = rb0.sp + 32#64 from rfl] at h
    rw [h]; simp only [List.append_assoc]
  sep_rw [Entails.of_eq harg40]
  let rbIn : MachineRegs :=
    { rb0 with
      x0 := ctPtr, x1 := remotePtr, x2 := localPtr, x3 := sessPtr,
      x4 := pl.atomAddr sessionStoreVtAtom.id, x5 := idPtr,
      x6 := pl.atomAddr identityStoreVtAtom.id, x7 := opkPtr, x8 := sretPtr }
  rw [regs_eq_of_fields rb0 rbIn
    (h0 := hx0) (h1 := hx1) (h2 := hx2) (h3 := hx3) (h4 := hx4)
    (h5 := hx5) (h6 := hx6) (h7 := hx7) (h8 := hx8)]
  have hsp840 : spF + 0x840#64 = rb0.sp - 48#64 := by dsimp only [spF]; bv_omega
  have hsp850 : spF + 0x850#64 = (rb0.sp - 48#64) + 16#64 := by dsimp only [spF]; bv_omega
  have hsp860 : spF + 0x860#64 = (rb0.sp - 48#64) + 32#64 := by dsimp only [spF]; bv_omega
  rw [hsp840, hsp850, hsp860]
  sym_steps to 0x24
  have hsp_sub1 : (rb0.sp - 48#64) - 2112#64 = spF := by dsimp only [spF]; bv_omega
  have hsp_sub2 : (rb0.sp - 48#64) - 1#64 = spF + 0x83f#64 := by dsimp only [spF]; bv_omega
  rw [hsp_sub1, hsp_sub2, ← hsp850, ← hsp860, ← hsp840]
  sym_steps to 0x28
  refine reaches_forget_u64 spF 0#64 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x60
  -- Pack Bug16MdpFutureInitOwn at spF
  let a : MdpFrontArgs :=
    { pollSretPtr := spF + 0x808#64, futPtr := spF, cxPtr := spF + 0x7e8#64,
      ctPtr := ctPtr, remoteAddrPtr := remotePtr, localAddrPtr := localPtr,
      sessionStorePtr := sessPtr, identityStorePtr := idPtr, preKeyStorePtr := opkPtr,
      signedPreKeyStorePtr := spkPtr, kyberPreKeyStorePtr := kpkPtr,
      csprngPtr := spF + 0x83f#64,
      wakerVt := pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_1AtomId }
  have ha_valid : Bug16MdpArgsValid a := by
    dsimp only [Bug16MdpArgsValid, a, spF]
    exact ⟨by bv_omega, by bv_omega, by bv_omega, hspF_ne, hspF_al, by bv_omega,
      by bv_omega, by bv_omega, by bv_omega, hct_ne, hct_al, hct_248,
      hrem_ne, hrem_al, hloc_ne, hloc_al, hsess_ne, hsess_al, hid_ne, hid_al, hid_80,
      hopk_ne, hopk_al, hspk_ne, hspk_al, hkpk_ne, hkpk_al, hkpk_80, by bv_omega⟩
  have hq0 (x y : BitVec 64) : leBytes128 (y ++ x) = leBytes64 x ++ leBytes64 y := by
    rw [← (by simp : word128OfBytesLE (leBytes64 x ++ leBytes64 y) 0 = y ++ x),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
      List.take_of_length_le (by simp)]
  have hq1 (w0 w1 w2 w3 : BitVec 64) :
      leBytes128 (word128OfBytesLE (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ leBytes64 w3))) 16) =
        leBytes64 w2 ++ leBytes64 w3 := by
    rw [← List.append_assoc, ← hq0 w0 w1, ← hq0 w2 w3, word128OfBytesLE_leBytes128_pair_16, hq0]
  have hfut_fold :
      (ptsTo spF .full (leBytes64 ctPtr ++ leBytes64 remotePtr) ∗
        ptsTo (spF + 16#64) .full (leBytes64 localPtr ++ leBytes64 sessPtr) ∗
        ptsTo (spF + 32#64) .full (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++ leBytes64 idPtr) ∗
        ptsTo (spF + 48#64) .full (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 opkPtr) ∗
        ptsTo (spF + 64#64) .full (leBytes128 (spkPtr ++ pl.atomAddr preKeyStoreVtAtom.id) ++
          leBytes128 (word128OfBytesLE (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++
            (leBytes64 spkPtr ++ (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr))) 16)) ∗
        ptsTo (spF + 96#64) .full (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++ leBytes64 (spF + 0x83f#64)) ∗
        ptsToUninit (spF + 0x70#64) 0x260 ∗ ptsTo (spF + 0x2d0#64) .full [BitVec.truncate 8 0#64] ∗
        ptsToUninit (spF + 0x2d1#64) 0x517) ⊢
      Bug16MdpFutureInitOwn pl spF ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr (spF + 0x83f#64) := by
    rw [← ptsToU128_pair_eq]; dsimp only [Bug16MdpFutureInitOwn, ptsToU128, ptsToU8]
    rw [hq0, hq1, show BitVec.truncate 8 0#64 = 0#8 from rfl]
    simp only [← ptsToU64_pair_eq, BitVec.add_assoc, BitVec.reduceAdd]; dsimp only [ptsToU64]; sep_perm
  refine reaches_apply_sub hfut_fold
    (by sep_frame; exact Entails.rfl) ?_
  -- Call bug16_message_decrypt_prekey_closure_ok!
  sym_call (bug16_message_decrypt_prekey_closure_ok m d a hcst8_ro hcst8_bnd hw)
  sym_bind_regs rMdp; have hcsMdp := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨paF, saF, hpaF, hsaF⟩
  -- Relocate PollReadyVecResultOwn (none) from spF + 0x808 to sretPtr!
  refine reaches_apply_sub
    (LibsignalBinary.Proofs.Cli.RatchetEncrypt1.relocHead_speAny m.Block (spF + 0x808#64) sretPtr hsret_48)
    (by dsimp only [PollReadyVecResultOwn, a]; sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bs40, hw0_ne, hl40⟩
  -- Step +0x064..+0x06c (w0 ≠ -3 -> +0x09c) → copy 48 B to sretPtr → w8 = 1 → +0x20c → ret!
  sym_steps to 0x6c; sym_branch hpend; swap
  · exact False.elim ((by intro h; apply hw0_ne.2; bv_omega : w0 + 3#64 ≠ 0#64) (by simpa using hpend))
  have hpack_src := b16_pack_u64_tail40_eq_u128x3 (spF + 0x808#64) w0 hl40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_src ⊢
  sep_rw [Entails.of_eq hpack_src]
  sep_rw [Entails.of_eq (split_uninit sretPtr 32 16 48)]
  sym_steps to 0xb0
  rw [← ptsToU128_pair_eq]
  sep_rw [Entails.of_eq (b16_pack_u64_tail40_eq_u128x3 sretPtr w0 hl40).symm]
  refine reaches_apply_sub (sepImp_mp_swap
      (ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40)
      (SignalProtocolErrorAnyOwn m.Block sretPtr .full))
    (by dsimp only [ptsToU64, ptsToU128]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x21c; sym_step; sym_bind_regs rOut
  -- Restore caller's 40-byte stack args & free 2160-byte stack frame
  sep_rw [Entails.of_eq harg40.symm]
  refine reaches_forget_u8 (spF + 0x2d0#64) 1#8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (spF + 0x7e8#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_u64 (spF + 0x7f8#64) 0#64 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (spF + 0x808#64) 16 (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x818#64) 16 (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x828#64) 16 (by (try dsimp only [ptsToU128]); sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x840#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x850#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x860#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit spF 0x2d0 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x2d1 0x517 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x7e8 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x7f8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x800 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x808 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x818 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x828 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x838 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x840 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x850 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x860 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  have hfree := stackBelow_free_uninit (sp := rb0.sp) (rem := bug16MdpClosureStack m pops sops) (frame := 2160) hf_le
  have hfree' : (StackBelow (rb0.sp - 2160#64) (2160 + bug16MdpClosureStack m pops sops - 2160) ∗
      ptsToUninit (rb0.sp - 2160#64) (2144 + 16)) =
      StackBelow rb0.sp (2160 + bug16MdpClosureStack m pops sops) := by
    rw [Nat.add_sub_cancel_left, show (2144 + 16 : Nat) = 2160 from rfl, hfree, Nat.add_comm]
  have hcs_out : CalleeSavedPreserved rbIn rOut :=
    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl,
      x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
      x25_eq := rfl, x26_eq := rfl, x27_eq := rfl,
      x28_eq := rfl, x29_eq := rfl, sp_eq := by dsimp only [rOut, rbIn, spF]; bv_omega,
      d8_eq := by dsimp only [rOut, rbIn]; exact hcsMdp.d8_eq,
      d9_eq := by dsimp only [rOut, rbIn]; exact hcsMdp.d9_eq,
      d10_eq := by dsimp only [rOut, rbIn]; exact hcsMdp.d10_eq,
      d11_eq := by dsimp only [rOut, rbIn]; exact hcsMdp.d11_eq,
      d12_eq := by dsimp only [rOut, rbIn]; exact hcsMdp.d12_eq,
      d13_eq := by dsimp only [rOut, rbIn]; exact hcsMdp.d13_eq,
      d14_eq := by dsimp only [rOut, rbIn]; exact hcsMdp.d14_eq,
      d15_eq := by dsimp only [rOut, rbIn]; exact hcsMdp.d15_eq }
  refine Reaches.mono_pre ?_ (Reaches.refl onExit rb0.x30 _)
  refine Entails.trans ?_ (sepExists_intro _ rOut)
  refine Entails.trans ?_ (pure_sepConj_intro_left hcs_out Entails.rfl)
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ paF)))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ saF)))
  rw [pure_eq_emp ⟨hpaF, hsaF⟩, emp_sepConj]
  refine Entails.trans (by dsimp only [spF]; sep_frame; exact Entails.rfl : _ ⊢
      (StackBelow (rb0.sp - 2160#64) (2160 + bug16MdpClosureStack m pops sops - 2160) ∗
        ptsToUninit (rb0.sp - 2160#64) (2144 + 16)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (Entails.of_eq hfree')) ?_
  dsimp only [PollReadyVecResultOwn]; sep_perm

end BugInjection.Proofs.Computational.Bug16.DecryptPrekey3
