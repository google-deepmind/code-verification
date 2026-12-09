/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Bug16.DecryptPrekey0 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2c

/-!
# `Synthetic/Bug16` `message_decrypt_prekey::{closure#0}` Phase 1 (`+0x0000 → +0x36e8`)

Proves the concrete witness front-half (`load_session = Ok(None)` → `is_trusted = Ok(true)` →
`promote_matching_session = Ok(false)` → `get_signed_pre_key = Ok` → `get_kyber_pre_key = Ok` →
dummy error alloc/drop → `pm.preKeyId = none` → `+0x36e8`) on `bug16MdpClosureAtom`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace BugInjection.Proofs.Computational.Bug16.DecryptPrekey1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk
  CodeAtomLoaded StackBelow Reaches emp regsOwn
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fdCredit fsEntries
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepConj_elim_right sepExists_intro sepExists_elim
  pure_sepConj_elim_left pure_sepConj_intro_left sepImp_intro pers_dup ptsTo_append
  stackBelow_free_uninit
)
open AtomSep.ObjLink (CodeAtom LinkPlacement roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.LibsignalSession (ShaCompress KeyPair IdentityKey)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word speTagBaseWord
  RustVecU8Own RustVecVecU8Own RustBoxSliceOwn PublicKeyAt IdentityKeyAt KeyPairAt
  KemKeyPairOwn SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn
  OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes decimalBytes SignedPreKeyRecordStructureOwn
  OptPreKeyIdAt OptKyberPayloadOwn PreKeySignalMessageOwn
  CliAddressRef CliAddressOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom
  signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom
  loadSessionFutVtAtom isTrustedIdentityFutVtAtom
  getSignedPreKeyFutVtAtom getKyberPreKeyFutVtAtom
  cliDropGlueGetIdentityClosureAtom
  noopRetSpec noopRetSpec_frameX16 noopRetSpec_frameX30
  DirValidRead SpkFileBounded dirGetOpt
  sessionsDirBytes identitiesDirBytes signedPreKeysDirBytes
  oneTimeKyberDirBytes lastResortKyberDirBytes
  evalLoadSession evalPeerIdentity evalGetSignedPreKey evalGetKyberPreKey
  LoadSessionPollResultOwn PollReadyBoolResultOwn PollReadySignedPreKeyResultOwn
  BoxedFuture24AddrOwn BoxedFuture32TrustOwn BoxedFuture16IdOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed24AddrTraitSpec boxed16IdTraitSpec
  loadSessionSpec loadSessionPollSpec
  isTrustedIdentitySpec isTrustedIdentityPollSpec
  getSignedPreKeySpec getSignedPreKeyPollSpec
  getKyberPreKeySpec getKyberPreKeyPollSpec
  boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  isTrustedIdentitySpec_frameX16 isTrustedIdentitySpec_frameX30
  boxed16IdTraitSpec_frameX16 boxed16IdTraitSpec_frameX30
  loadSessionPollSpec_frameX16 loadSessionPollSpec_frameX30
  isTrustedIdentityPollSpec_frameX16 isTrustedIdentityPollSpec_frameX30
  getSignedPreKeyPollSpec_frameX16 getSignedPreKeyPollSpec_frameX30
  getKyberPreKeyPollSpec_frameX16 getKyberPreKeyPollSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  curveKeyPairDecode BoxSliceRegsOwn PromoteMatchingResultOwn CurveKeyPairSerdeResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  kemKeyPairOpt kemKeyPairHeapAfter
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  curveKeyPairSerdeFromPubPrivSpec_frameX16 curveKeyPairSerdeFromPubPrivSpec_frameX30
  kemKeyPairFromPubPrivSpec_frameX16 kemKeyPairFromPubPrivSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionRecordPromoteMatchingSpec_frameX16 sessionRecordPromoteMatchingSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (
  dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomPl shiftAtomAddr shiftAtomPl_atomAddr_ne shiftAtomPl_no_veneers
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (pack_rustVecU8Own_full_exact)
open LibsignalBinary.Proofs.Cli.RatchetDefs (mallocPhysCost_le_linear mallocSlotsCost_le_const)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp ptsToU64_pair_eq reaches_forget_ptsTo)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  split_ptsTo_word64 split_ptsTo_word128 reaches_materialize_uninit reaches_blr_call
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  ptsToU128_pair_eq reaches_apply_sub
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  MdpSavedRegs SimdV10To15Eq simdV10To15Eq_refl simdV10To15Eq_step
  BoxedFutRawOwn boxedFut24Addr_to_raw boxedFut32Trust_to_raw boxedFut16Id_to_raw
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpFrontArgs MdpArgsBlock peerTrustedBool
  regs_eq_of_fields simdV10To15Eq_upd cs_of_fields sepImp_mp_swap
  reaches_pers_extract reaches_bupd_sub reaches_with_fut_vt
  split_ptsTo_word32 split_uninit
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (
  reaches_forget_u32 reaches_bind_framed
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b (
  readSlice_7_0_4 readSlice_7_3_4 readSlice_8_1_4 readSlice_8_4_4
  writeSlice_7_0 writeSlice_7_3 zext64_trunc32
  leBytes32_word32_4 orr_wzr_trunc32 trunc8_zext64 obtain_bytes7
  cap64_not_niche cap64_zero_iff VecTailOwn OptBlockOwn
  unpack_vecU8_full reaches_forget_vec_to_opt rustBoxSlice_ptr_lens split_kp_sret_1
)
open BugInjection.Proofs.Computational.Bug16.DecryptPrekey0

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  isTrustedIdentitySpec_frameX16 isTrustedIdentitySpec_frameX30
  boxed16IdTraitSpec_frameX16 boxed16IdTraitSpec_frameX30
  loadSessionPollSpec_frameX16 loadSessionPollSpec_frameX30
  isTrustedIdentityPollSpec_frameX16 isTrustedIdentityPollSpec_frameX30
  getSignedPreKeyPollSpec_frameX16 getSignedPreKeyPollSpec_frameX30
  getKyberPreKeyPollSpec_frameX16 getKyberPreKeyPollSpec_frameX30
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  sessionRecordPromoteMatchingSpec_frameX16 sessionRecordPromoteMatchingSpec_frameX30
  curveKeyPairSerdeFromPubPrivSpec_frameX16 curveKeyPairSerdeFromPubPrivSpec_frameX30
  kemKeyPairFromPubPrivSpec_frameX16 kemKeyPairFromPubPrivSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30
  readSlice_7_0_4 readSlice_7_3_4 readSlice_8_1_4 readSlice_8_4_4
  writeSlice_7_0 writeSlice_7_3 leBytes32_word32_4 zext64_trunc32 trunc8_zext64 orr_wzr_trunc32

/-! ## 1. Shared Sub-Block Combinators for `bug16MdpClosureAtom` -/

theorem b16_reaches_with_maxLogSub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (subAtom : CodeAtom) (startOff : Nat) {ctx P R : SepProp} [SepPersistent ctx]
    {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hperm : P ⊢ ctx ∗ R := by sep_frame; exact Entails.rfl)
    (hk : Reaches onExit pc
      (ctx ∗ ptsToU64
        ((shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff).symAddr
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER") .discarded 0#64 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (reaches_pers_extract hlog Entails.rfl ?_)
  dsimp only [MaxLogOffCtx, LibsignalBinary.Proofs.Protocol.Placement.maxLogLevelFilterSym]
  exact hk

theorem b16_reaches_step_sub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (subAtom : CodeAtom) (startOff : Nat)
    (r : MachineRegs) (spF : BitVec 64) (rem : Nat)
    {pcStart pcEnd : BitVec 64} {Pre Frame : SepProp} {post : BitVec 64 → SepProp}
    (hframe : Pre ⊢ ((CodeAtomLoaded subAtom
      (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx) ∗
      regsOwn r ∗ StackBelow spF rem) ∗ Frame)
    (hstep : ∀ [SepPersistent (CodeAtomLoaded subAtom
      (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx)],
      Reaches onExit pcStart
        ((CodeAtomLoaded subAtom
          (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx) ∗
          regsOwn r ∗ StackBelow spF rem)
        (fun pc' => ⌜pc' = pcEnd⌝ ∗ ∃ₛ r', ⌜CalleeSavedPreserved r r'⌝ ∗
          regsOwn r' ∗ StackBelow spF rem))
    (hcont : ∀ r', CalleeSavedPreserved r r' →
      Reaches onExit pcEnd ((CodeAtomLoaded subAtom
        (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx) ∗
        regsOwn r' ∗ StackBelow spF rem ∗ Frame) post) :
    Reaches onExit pcStart Pre post := by
  let c := CodeAtomLoaded subAtom
    (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx
  have hframe' : Pre ⊢ (c ∗ regsOwn r ∗ StackBelow spF rem) ∗ (c ∗ Frame) :=
    Entails.trans hframe
      (by dsimp only [c]; (conv_lhs => rw [pers_dup (CodeAtomLoaded _ _ ∗ ctx)]); sep_perm)
  refine reaches_bind_framed hframe' (@hstep inferInstance) fun pc' => ?_
  sym_open_inv as ⟨r', hpc', hcs'⟩; rw [hpc']
  exact Reaches.mono_pre (by dsimp only [c]; sep_perm) (hcont r' hcs')

theorem b16_reaches_cond_dealloc_sub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (subAtom : CodeAtom) (startOff : Nat)
    (m : MallocngIface onExit pl) (r : MachineRegs) (spF bufPtr : BitVec 64)
    (cap pa sa rem : Nat) {pcStart pcEnd : BitVec 64} {Pre Frame : SepProp}
    {post : BitVec 64 → SepProp}
    (hframe : Pre ⊢ ((CodeAtomLoaded subAtom
      (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx) ∗
      regsOwn r ∗ StackBelow spF rem ∗ OptBlockOwn m.Block bufPtr cap ∗ m.Heap pa sa) ∗ Frame)
    (hstep : ∀ [SepPersistent (CodeAtomLoaded subAtom
      (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx)],
      Reaches onExit pcStart
        ((CodeAtomLoaded subAtom
          (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx) ∗
          regsOwn r ∗ StackBelow spF rem ∗ OptBlockOwn m.Block bufPtr cap ∗ m.Heap pa sa)
        (fun pc' => ⌜pc' = pcEnd⌝ ∗ ∃ₛ r', ⌜CalleeSavedPreserved r r'⌝ ∗
          regsOwn r' ∗ StackBelow spF rem ∗ m.Heap pa sa))
    (hcont : ∀ r', CalleeSavedPreserved r r' →
      Reaches onExit pcEnd ((CodeAtomLoaded subAtom
        (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx) ∗
        regsOwn r' ∗ StackBelow spF rem ∗ m.Heap pa sa ∗ Frame) post) :
    Reaches onExit pcStart Pre post := by
  let c := CodeAtomLoaded subAtom
    (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx
  have hframe' : Pre ⊢ (c ∗ regsOwn r ∗ StackBelow spF rem ∗
      OptBlockOwn m.Block bufPtr cap ∗ m.Heap pa sa) ∗ (c ∗ Frame) :=
    Entails.trans hframe
      (by dsimp only [c]; (conv_lhs => rw [pers_dup (CodeAtomLoaded _ _ ∗ ctx)]); sep_perm)
  refine reaches_bind_framed hframe' (@hstep inferInstance) fun pc' => ?_
  sym_open_inv as ⟨r', hpc', hcs'⟩; rw [hpc']
  exact Reaches.mono_pre (by dsimp only [c]; sep_perm) (hcont r' hcs')

theorem b16_reaches_cond_dealloc_slot {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (subAtom : CodeAtom) (startOff : Nat)
    (m : MallocngIface onExit pl) (r : MachineRegs) (spF slotPtr bufPtr : BitVec 64)
    (cap pa sa rem : Nat) {pcStart pcEnd : BitVec 64} {Pre Frame : SepProp}
    {post : BitVec 64 → SepProp}
    (hframe : Pre ⊢ ((CodeAtomLoaded subAtom
      (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx) ∗
      regsOwn r ∗ StackBelow spF rem ∗ ptsToU64 slotPtr .full bufPtr ∗
      OptBlockOwn m.Block bufPtr cap ∗ m.Heap pa sa) ∗ Frame)
    (hstep : ∀ [SepPersistent (CodeAtomLoaded subAtom
      (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx)],
      Reaches onExit pcStart
        ((CodeAtomLoaded subAtom
          (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx) ∗
          regsOwn r ∗ StackBelow spF rem ∗ ptsToU64 slotPtr .full bufPtr ∗
          OptBlockOwn m.Block bufPtr cap ∗ m.Heap pa sa)
        (fun pc' => ⌜pc' = pcEnd⌝ ∗ ∃ₛ r', ⌜CalleeSavedPreserved r r'⌝ ∗
          regsOwn r' ∗ StackBelow spF rem ∗ ptsToU64 slotPtr .full bufPtr ∗ m.Heap pa sa))
    (hcont : ∀ r', CalleeSavedPreserved r r' →
      Reaches onExit pcEnd ((CodeAtomLoaded subAtom
        (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx) ∗
        regsOwn r' ∗ StackBelow spF rem ∗ ptsToU64 slotPtr .full bufPtr ∗
        m.Heap pa sa ∗ Frame) post) :
    Reaches onExit pcStart Pre post := by
  let c := CodeAtomLoaded subAtom
    (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx
  have hframe' : Pre ⊢ (c ∗ regsOwn r ∗ StackBelow spF rem ∗
      ptsToU64 slotPtr .full bufPtr ∗ OptBlockOwn m.Block bufPtr cap ∗ m.Heap pa sa) ∗
      (c ∗ Frame) :=
    Entails.trans hframe
      (by dsimp only [c]; (conv_lhs => rw [pers_dup (CodeAtomLoaded _ _ ∗ ctx)]); sep_perm)
  refine reaches_bind_framed hframe' (@hstep inferInstance) fun pc' => ?_
  sym_open_inv as ⟨r', hpc', hcs'⟩; rw [hpc']
  exact Reaches.mono_pre (by dsimp only [c]; sep_perm) (hcont r' hcs')

theorem b16_cond_dealloc_tac_help {cap : Nat} (h63 : cap < 2 ^ 63) :
    ((BitVec.ofNat 64 cap == 0#64) = true ↔ cap = 0) := by
  rw [beq_iff_eq]; exact cap64_zero_iff h63

macro "b16_cond_dealloc " d:ident subAtom:ident startOff:term:max cap:ident hcap63:ident
    bufPtr:ident pa:ident sa:ident : tactic =>
  `(tactic| (
    dsimp only [OptBlockOwn]
    sym_branch hbr_z
    · have hcz : $cap = 0 := (cap64_zero_iff $hcap63).mp (by simpa using hbr_z)
      subst hcz; simp only [↓reduceIte]; sym_bind_regs rOut
      refine Reaches.mono_pre ?_ (Reaches.refl _ _ _)
      refine Entails.trans ?_ (sepExists_intro _ rOut)
      exact pure_sepConj_intro_left cs_of_fields
        (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))
    · have hcnz : $cap ≠ 0 := fun h0 => by subst h0; simp at hbr_z
      simp only [hcnz, ↓reduceIte]; sym_steps
      sym_call (liftB16SymOk $subAtom $startOff (Bug16MdpDeps.dealloc_ok $d $bufPtr $cap $pa $sa))
      sym_bind_regs rOut
      have hcsDealloc := ‹CalleeSavedPreserved _ _›
      refine Reaches.mono_pre ?_ (Reaches.refl _ _ _)
      refine Entails.trans ?_ (sepExists_intro _ rOut)
      exact pure_sepConj_intro_left
        (cs_of_fields (hd8 := hcsDealloc.d8_eq) (hd9 := hcsDealloc.d9_eq)
          (hd10 := hcsDealloc.d10_eq) (hd11 := hcsDealloc.d11_eq)
          (hd12 := hcsDealloc.d12_eq) (hd13 := hcsDealloc.d13_eq)
          (hd14 := hcsDealloc.d14_eq) (hd15 := hcsDealloc.d15_eq))
        (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))))

theorem b16_drop_fut_noop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (subAtom : CodeAtom) (startOff : Nat)
    (r : MachineRegs) (spF : BitVec 64) (rem : Nat)
    {pcStart pcEnd : BitVec 64} {Pre Frame : SepProp} {post : BitVec 64 → SepProp}
    (hframe : Pre ⊢ ((CodeAtomLoaded subAtom
      (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx) ∗
      regsOwn r ∗ StackBelow spF rem) ∗ Frame)
    (hstep : ∀ [SepPersistent (CodeAtomLoaded subAtom
      (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx)],
      Reaches onExit pcStart
        ((CodeAtomLoaded subAtom
          (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx) ∗
          regsOwn r ∗ StackBelow spF rem)
        (fun pc' => ⌜pc' = pcEnd⌝ ∗ ∃ₛ r', ⌜CalleeSavedPreserved r r'⌝ ∗
          regsOwn r' ∗ StackBelow spF rem))
    (hcont : ∀ r', CalleeSavedPreserved r r' →
      Reaches onExit pcEnd ((CodeAtomLoaded subAtom
        (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx) ∗
        regsOwn r' ∗ StackBelow spF rem ∗ Frame) post) :
    Reaches onExit pcStart Pre post :=
  b16_reaches_step_sub ctx subAtom startOff r spF rem hframe hstep hcont

theorem cliAddressOwn_split (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (nm : List (BitVec 8)) (dev : BitVec 8) :
    CliAddressOwn block ptr dq nm dev ⊢
      ∃ₛ pad7 : List (BitVec 8), ⌜pad7.length = 7⌝ ∗
        CliAddressRef block ptr dq nm dev ∗
        ((CliAddressRef block ptr dq nm dev ∗ ptsTo (ptr + 25#64) dq pad7) -∗
          CliAddressOwn block ptr dq nm dev) ∗
        ptsTo (ptr + 25#64) dq pad7 := by
  unfold CliAddressOwn CliAddressRef
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨hp32, hl7⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  simp only [pure_eq_emp hl7, pure_eq_emp hp32, emp_sepConj]
  have hwand : emp ⊢
      ((RustVecU8Own block ptr dq nm ∗ ptsToU8 (ptr + 24#64) dq dev) ∗
          ptsTo (ptr + 25#64) dq pad7) -∗
        (∃ₛ p7 : List (BitVec 8), ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ p7.length = 7⌝ ∗
          RustVecU8Own block ptr dq nm ∗ ptsToU8 (ptr + 24#64) dq dev ∗
          ptsTo (ptr + 25#64) dq p7) := by
    refine sepImp_intro ?_
    rw [emp_sepConj]
    refine Entails.trans ?_ (sepExists_intro _ pad7)
    rw [pure_eq_emp ⟨hp32, hl7⟩, emp_sepConj]; sep_perm
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  exact Entails.trans (sepConj_mono_right _ hwand) (by sep_perm)

private theorem kemKeyPairHeapAfter_eq_some {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {pubBs privBs ek dk : List (BitVec 8)} (pa sa : Nat)
    (hsome : kemKeyPairOpt pubBs privBs = some (ek, dk)) :
    kemKeyPairHeapAfter m pubBs privBs pa sa =
      m.Heap (pa - mallocPhysCost 1568 - mallocPhysCost 3168)
        (sa - mallocSlotsCost 1568 - mallocSlotsCost 3168) := by
  unfold kemKeyPairOpt at hsome; split at hsome
  · rename_i hc; simp only [Bool.and_eq_true] at hc
    unfold kemKeyPairHeapAfter; simp [hc.1.1.1, hc.1.1.2, hc.1.2, hc.2]
  · cases hsome

@[local simp] private theorem b16_setWidth64_append64 (b a : BitVec 64) :
    BitVec.setWidth 64 (b ++ a) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]; simp [hi]

@[local simp] private theorem b16_truncate64_append64 (b a : BitVec 64) :
    (b ++ a).truncate 64 = a := b16_setWidth64_append64 b a

@[local simp] private theorem b16_leBytes128_word128_pair64 (x y : BitVec 64) :
    leBytes128 (word128OfBytesLE (leBytes64 x ++ leBytes64 y) 0) = leBytes64 x ++ leBytes64 y := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
    List.take_of_length_le (by simp)]

@[local simp] private theorem b16_leBytes128_append64 (b a : BitVec 64) :
    leBytes128 (b ++ a) = leBytes64 a ++ leBytes64 b := by
  have h : word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = b ++ a := by simp
  rw [← h, b16_leBytes128_word128_pair64]

private theorem b16_readSlice16_pair64 (x y : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 x ++ leBytes64 y) 0 16 = leBytes64 x ++ leBytes64 y := by
  unfold AtomSep.Pure.readSlice leBytes64; rfl

private theorem b16_word64_pair64_0 (x y : BitVec 64) :
    word64OfBytesLE (leBytes64 x ++ leBytes64 y) 0 = x := by
  have h : leBytes64 (word64OfBytesLE (leBytes64 x ++ leBytes64 y) 0) = leBytes64 x := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp), List.drop_zero,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word64OfBytesLE_leBytes64] using
    congrArg (fun bs => word64OfBytesLE bs 0) h

private theorem b16_word64_pair64_8 (x y : BitVec 64) :
    word64OfBytesLE (leBytes64 x ++ leBytes64 y) 8 = y := by
  have h : leBytes64 (word64OfBytesLE (leBytes64 x ++ leBytes64 y) 8) = leBytes64 y := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp), List.drop_append_of_le_length (by simp)]
    change (List.drop 0 (leBytes64 y)).take 8 = leBytes64 y
    rw [List.drop_zero, List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word64OfBytesLE_leBytes64] using
    congrArg (fun bs => word64OfBytesLE bs 0) h

private theorem b16_zext128_trunc64 (x : BitVec 64) : (x.zeroExtend 128).truncate 64 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, show i < 128 by omega, decide_true, Bool.true_and]

private theorem b16_word128_leBytes64_4_16 (w0 w1 w2 w3 : BitVec 64) :
    leBytes128 (word128OfBytesLE
      (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ leBytes64 w3))) 16) =
    leBytes64 w2 ++ leBytes64 w3 := by
  have hl0 : (leBytes64 w0).length = 8 := by simp
  have hl1 : (leBytes64 w1).length = 8 := by simp
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_append, hl0,
    List.drop_eq_nil_of_le (by omega), List.nil_append, show (16 : Nat) - 8 = 8 from rfl,
    List.drop_append, hl1, List.drop_eq_nil_of_le (by omega), List.nil_append,
    show (8 : Nat) - 8 = 0 from rfl, List.drop_zero, List.take_of_length_le (by simp)]

attribute [local simp]
  b16_readSlice16_pair64 b16_word64_pair64_0 b16_word64_pair64_8 b16_zext128_trunc64

/-! ## 2. Phase 1a: Entry & `load_session = Ok(None)` (`+0x0000 → +0x057c`) -/

private theorem split_tail360_for_load (p : BitVec 64) {bs : List (BitVec 8)}
    (hl : bs.length = 360) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
        ptsToU32 (p + 8#64) .full (word32OfBytesLE (bs.drop 8) 0) ∗
        ptsToU128 (p + 12#64) .full (word128OfBytesLE (bs.drop 12) 0) ∗
        ptsToU128 (p + 28#64) .full (word128OfBytesLE (bs.drop 28) 0) ∗
        ptsToU32 (p + 44#64) .full (word32OfBytesLE (bs.drop 44) 0) ∗
        ptsTo (p + 48#64) .full (bs.drop 48)) := by
  rw [split_ptsTo_word64 p (n := 352) (by omega),
    split_ptsTo_word32 (p + 8#64) (n := 348) (by simp [hl]),
    split_ptsTo_word128 ((p + 8#64) + 4#64) (n := 332) (by simp [hl]),
    split_ptsTo_word128 (((p + 8#64) + 4#64) + 16#64) (n := 316) (by simp [hl]),
    split_ptsTo_word32 ((((p + 8#64) + 4#64) + 16#64) + 16#64) (n := 312) (by simp [hl])]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

set_option maxHeartbeats 400000 in
/-- Steps `+0x0000 → +0x057c`: prologue, `load_session`, `poll_load_session = Ok(None)`,
`memcpy 312`, `loadSessionFut` drop, and `cmn x24, #1` branch to `+0x057c`. -/
theorem b16_phase1a_load_session_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp}
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 : MachineRegs} {rem pa sa : Nat} {dqR dqSess dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {chSess : DirChanges}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {post : BitVec 64 → SepProp}
    (ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : 3344 + 48 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hpa : mallocPhysCost 24 + sops.sessPollPhys ≤ pa)
    (hsa : mallocSlotsCost 24 + sops.sessPollSlots ≤ sa)
    (hrn_len : rName.length ≤ 8180)
    (hv_sess : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hb_sess : ∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → sops.sessDeserBounded bs)
    (hload : evalLoadSession sops.sessDec entries chSess rName rDev = some none)
    (hx0 : rb0.x0 = a.pollSretPtr) (hx1 : rb0.x1 = a.futPtr) (hx2 : rb0.x2 = a.cxPtr)
    (hk : ∀ pa1 sa1 (r1 : MachineRegs),
      pa - (mallocPhysCost 24 + sops.sessPollPhys) ≤ pa1 →
      sa - (mallocSlotsCost 24 + sops.sessPollSlots) ≤ sa1 →
      r1.sp = rb0.sp - 0xd10#64 → r1.x19 = a.futPtr → r1.x20 = a.pollSretPtr →
      r1.x21 = a.futPtr + 0xe0#64 → r1.x26 = a.futPtr + 0x2d8#64 →
      r1.x27 = a.cxPtr → r1.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r1 →
      let spF := rb0.sp - 0xd10#64
      Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x057c#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow spF (rem - 3344) ∗
          ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ ptsToUninit (a.futPtr + 0xe0#64) 0x708 ∗
          ptsToUninit spF 0xca0 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 dqSess chSess ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp rem ∗
        ptsToUninit a.pollSretPtr 48 ∗
        Bug16MdpFutureInitOwn pl a.futPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
          a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
          a.kyberPreKeyStorePtr a.csprngPtr ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 dqSess chSess ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ Frame) post := by
  let spF := rb0.sp - 0xd10#64
  have hfut_lt : a.futPtr.toNat + 0x7e8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h410_al : (spF + 0x410#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h410_368 : (spF + 0x410#64).toNat + 368 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  -- Carve 3344 = 0x70 + 0xca0 stack bytes
  have hcarve : StackBelow rb0.sp rem ⊢
      StackBelow spF (rem - 3344) ∗ ptsToUninit spF 0xca0 ∗
      ptsToUninit (rb0.sp - 0x70#64) 0x70 := by
    have h1 : StackBelow rb0.sp rem ⊢
        StackBelow (rb0.sp - 0x70#64) (rem - 0x70) ∗ ptsToUninit (rb0.sp - 0x70#64) 0x70 := by
      have heq := stackBelow_free_uninit (sp := rb0.sp) (rem := rem - 0x70) (frame := 0x70) (by omega)
      rw [show rem - 0x70 + 0x70 = rem by omega] at heq
      exact Entails.of_eq heq.symm
    have h2 : StackBelow (rb0.sp - 0x70#64) (rem - 0x70) ⊢
        StackBelow spF (rem - 3344) ∗ ptsToUninit spF 0xca0 := by
      have heq := stackBelow_free_uninit (sp := rb0.sp - 0x70#64) (rem := rem - 3344)
        (frame := 0xca0) (by bv_omega)
      rw [show (rb0.sp - 0x70#64) - 0xca0#64 = spF by dsimp only [spF]; bv_omega,
        show rem - 3344 + 0xca0 = rem - 0x70 by omega] at heq
      exact Entails.of_eq heq.symm
    exact Entails.trans h1 (Entails.trans (sepConj_mono_left _ h2) (by sep_perm))
  refine reaches_apply_sub hcarve (by sep_frame; exact Entails.rfl) ?_
  have hsave_sp : ptsToUninit (rb0.sp - 0x70#64) 0x70 =
      (ptsToUninit (rb0.sp - 0x70#64) 16 ∗ ptsToUninit (rb0.sp - 0x60#64) 16 ∗
        ptsToUninit (rb0.sp - 0x50#64) 16 ∗ ptsToUninit (rb0.sp - 0x40#64) 16 ∗
        ptsToUninit (rb0.sp - 0x30#64) 16 ∗ ptsToUninit (rb0.sp - 0x20#64) 16 ∗
        ptsToUninit (rb0.sp - 0x10#64) 16) := by
    rw [split_uninit (rb0.sp - 0x70#64) 16 96 0x70,
      show (rb0.sp - 0x70#64) + 16#64 = rb0.sp - 0x60#64 by bv_omega,
      split_uninit (rb0.sp - 0x60#64) 16 80 96,
      show (rb0.sp - 0x60#64) + 16#64 = rb0.sp - 0x50#64 by bv_omega,
      split_uninit (rb0.sp - 0x50#64) 16 64 80,
      show (rb0.sp - 0x50#64) + 16#64 = rb0.sp - 0x40#64 by bv_omega,
      split_uninit (rb0.sp - 0x40#64) 16 48 64,
      show (rb0.sp - 0x40#64) + 16#64 = rb0.sp - 0x30#64 by bv_omega,
      split_uninit (rb0.sp - 0x30#64) 16 32 48,
      show (rb0.sp - 0x30#64) + 16#64 = rb0.sp - 0x20#64 by bv_omega,
      split_uninit (rb0.sp - 0x20#64) 16 16 32,
      show (rb0.sp - 0x20#64) + 16#64 = rb0.sp - 0x10#64 by bv_omega]
  have hsp_sp : ptsToUninit spF 0xca0 =
      (ptsToUninit spF 8 ∗ ptsToUninit (spF + 8#64) 0xd0 ∗
        ptsToUninit (spF + 0xd8#64) 312 ∗ ptsToUninit (spF + 0x210#64) 32 ∗
        ptsToUninit (spF + 0x230#64) 4 ∗ ptsToUninit (spF + 0x234#64) 0x1dc ∗
        ptsToUninit (spF + 0x410#64) 368 ∗ ptsToUninit (spF + 0x580#64) 0x720) := by
    rw [split_uninit spF 8 0xc98 0xca0,
      split_uninit (spF + 8#64) 0xd0 0xbc8 0xc98,
      show (spF + 8#64) + 0xd0#64 = spF + 0xd8#64 by bv_omega,
      split_uninit (spF + 0xd8#64) 312 0xa90 0xbc8,
      show (spF + 0xd8#64) + 312#64 = spF + 0x210#64 by bv_omega,
      split_uninit (spF + 0x210#64) 32 0xa70 0xa90,
      show (spF + 0x210#64) + 32#64 = spF + 0x230#64 by bv_omega,
      split_uninit (spF + 0x230#64) 4 0xa6c 0xa70,
      show (spF + 0x230#64) + 4#64 = spF + 0x234#64 by bv_omega,
      split_uninit (spF + 0x234#64) 0x1dc 0x890 0xa6c,
      show (spF + 0x234#64) + 0x1dc#64 = spF + 0x410#64 by bv_omega,
      split_uninit (spF + 0x410#64) 368 0x720 0x890,
      show (spF + 0x410#64) + 368#64 = spF + 0x580#64 by bv_omega]
  sep_rw [Entails.of_eq hsave_sp]; sep_rw [Entails.of_eq hsp_sp]
  dsimp only [Bug16MdpFutureInitOwn]
  -- Window 1: +0x0000..+0x0058
  rw [show pl.atomAddr bug16MdpClosureAtom.id =
    pl.atomAddr bug16MdpClosureAtom.id + 0#64 by bv_omega]
  refine reaches_with_b16Sub b16Win0000Atom 0 0 d.mdp_code d.no_veneers b16Win0000Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields rb0 { rb0 with x0 := a.pollSretPtr, x1 := a.futPtr, x2 := a.cxPtr }
    (h0 := hx0) (h1 := hx1) (h2 := hx2)]
  sym_steps to 0x24
  rw [show (rb0.sp - 112#64) - 3232#64 = spF by dsimp only [spF]; bv_omega]
  sym_steps; sym_bind_regs r0
  exit_b16_to ctx 0x018c#64
  -- Pack MdpSavedRegs
  have hsaved : (ptsTo (rb0.sp - 112#64) .full
      (leBytes64 (rb0.simd.v9.truncate 64) ++ leBytes64 (rb0.simd.v8.truncate 64)) ∗
      ptsTo ((rb0.sp - 112#64) + 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo ((rb0.sp - 112#64) + 32#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
      ptsTo ((rb0.sp - 112#64) + 48#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
      ptsTo ((rb0.sp - 112#64) + 64#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
      ptsTo ((rb0.sp - 112#64) + 80#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
      ptsTo ((rb0.sp - 112#64) + 96#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) =
      MdpSavedRegs (rb0.sp - 0x70#64) rb0 := rfl
  sep_rw [Entails.of_eq hsaved]
  refine reaches_forget_u64 spF 0#64 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  -- Prepare futPtr[0..0x70] as pairs, futPtr[0x70..0xe0] uninit, futPtr[0x2d8..0x2e8] uninit
  have hargs0 : (ptsToU64 a.futPtr .full a.ctPtr ∗ ptsToU64 (a.futPtr + 0x08#64) .full a.remoteAddrPtr ∗
      ptsToU64 (a.futPtr + 0x10#64) .full a.localAddrPtr ∗ ptsToU64 (a.futPtr + 0x18#64) .full a.sessionStorePtr ∗
      ptsToU64 (a.futPtr + 0x20#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
      ptsToU64 (a.futPtr + 0x28#64) .full a.identityStorePtr ∗
      ptsToU64 (a.futPtr + 0x30#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
      ptsToU64 (a.futPtr + 0x38#64) .full a.preKeyStorePtr ∗
      ptsToU64 (a.futPtr + 0x40#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
      ptsToU64 (a.futPtr + 0x48#64) .full a.signedPreKeyStorePtr ∗
      ptsToU64 (a.futPtr + 0x50#64) .full (pl.atomAddr signedPreKeyStoreVtAtom.id) ∗
      ptsToU64 (a.futPtr + 0x58#64) .full a.kyberPreKeyStorePtr ∗
      ptsToU64 (a.futPtr + 0x60#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
      ptsToU64 (a.futPtr + 0x68#64) .full a.csprngPtr) =
      (ptsTo a.futPtr .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr) ∗
        ptsTo (a.futPtr + 0x10#64) .full (leBytes64 a.localAddrPtr ++ leBytes64 a.sessionStorePtr) ∗
        ptsTo (a.futPtr + 0x20#64) .full (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++ leBytes64 a.identityStorePtr) ∗
        ptsTo (a.futPtr + 0x30#64) .full (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr) ∗
        ptsTo (a.futPtr + 0x40#64) .full (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 a.signedPreKeyStorePtr) ∗
        ptsTo (a.futPtr + 0x50#64) .full (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 a.kyberPreKeyStorePtr) ∗
        ptsTo (a.futPtr + 0x60#64) .full (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++ leBytes64 a.csprngPtr)) := by
    rw [← ptsToU64_pair_eq a.futPtr, ← ptsToU64_pair_eq (a.futPtr + 0x10#64),
      ← ptsToU64_pair_eq (a.futPtr + 0x20#64), ← ptsToU64_pair_eq (a.futPtr + 0x30#64),
      ← ptsToU64_pair_eq (a.futPtr + 0x40#64), ← ptsToU64_pair_eq (a.futPtr + 0x50#64),
      ← ptsToU64_pair_eq (a.futPtr + 0x60#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  have hf70_sp : ptsToUninit (a.futPtr + 0x70#64) 0x260 =
      (ptsToUninit (a.futPtr + 0x70#64) 32 ∗ ptsToUninit (a.futPtr + 0x90#64) 32 ∗
        ptsToUninit (a.futPtr + 0xb0#64) 32 ∗ ptsToUninit (a.futPtr + 0xd0#64) 16 ∗
        ptsToUninit (a.futPtr + 0xe0#64) 0x1f0) := by
    rw [split_uninit (a.futPtr + 0x70#64) 32 0x240 0x260,
      show (a.futPtr + 0x70#64) + 32#64 = a.futPtr + 0x90#64 by bv_omega,
      split_uninit (a.futPtr + 0x90#64) 32 0x220 0x240,
      show (a.futPtr + 0x90#64) + 32#64 = a.futPtr + 0xb0#64 by bv_omega,
      split_uninit (a.futPtr + 0xb0#64) 32 0x200 0x220,
      show (a.futPtr + 0xb0#64) + 32#64 = a.futPtr + 0xd0#64 by bv_omega,
      split_uninit (a.futPtr + 0xd0#64) 16 0x1f0 0x200,
      show (a.futPtr + 0xd0#64) + 16#64 = a.futPtr + 0xe0#64 by bv_omega]
  have hf2d1_sp : ptsToUninit (a.futPtr + 0x2d1#64) 0x517 =
      (ptsToUninit (a.futPtr + 0x2d1#64) 7 ∗ ptsToUninit (a.futPtr + 0x2d8#64) 8 ∗
        ptsToUninit (a.futPtr + 0x2e0#64) 8 ∗ ptsToUninit (a.futPtr + 0x2e8#64) 0x500) := by
    rw [split_uninit (a.futPtr + 0x2d1#64) 7 0x510 0x517,
      show (a.futPtr + 0x2d1#64) + 7#64 = a.futPtr + 0x2d8#64 by bv_omega,
      split_uninit (a.futPtr + 0x2d8#64) 8 0x508 0x510,
      show (a.futPtr + 0x2d8#64) + 8#64 = a.futPtr + 0x2e0#64 by bv_omega,
      split_uninit (a.futPtr + 0x2e0#64) 8 0x500 0x508,
      show (a.futPtr + 0x2e0#64) + 8#64 = a.futPtr + 0x2e8#64 by bv_omega]
  sep_rw [Entails.of_eq hargs0]; sep_rw [Entails.of_eq hf70_sp]; sep_rw [Entails.of_eq hf2d1_sp]
  refine reaches_pers_extract d.vt_sess_load (hk := ?_)
  refine reaches_with_fut_vt d.vt_load_session (hk := ?_)
  refine reaches_apply_sub (cliAddressOwn_split m.Block a.remoteAddrPtr dqR rName rDev)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨pad7R, hpad7R⟩
  -- Window 2: +0x018c..+0x0258
  refine reaches_with_b16Sub b16Win018cAtom 0x18c 0 d.mdp_code d.no_veneers b16Win018cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode1 hven1 => ?_
  have _ := hcode1; have hv94 := hven1 b16Win018cAtom.id 0x94; have hvc0 := hven1 b16Win018cAtom.id 0xc0
  have _ := hv94; have _ := hvc0
  have hsimd0 : SimdV10To15Eq rb0 r0 := simdV10To15Eq_upd (simdV10To15Eq_refl rb0)
  rw [regs_eq_of_fields r0
    { r0 with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x25 := spF + 0x3a0#64, x26 := a.futPtr + 0x2d8#64, x27 := a.cxPtr,
      x28 := spF + 0x210#64, x29 := rb0.sp - 0x60#64 }
    (h29 := by dsimp only [r0]; bv_omega)]
  sym_steps to 0x28; simp only [b16_truncate64_append64]
  sym_steps to 0x30; sym_step; sym_bind_regs rCallL
  have hsimdCL : SimdV10To15Eq rb0 rCallL := simdV10To15Eq_upd hsimd0
  have hmc24 : mallocPhysCost 24 ≤ pa ∧ mallocSlotsCost 24 ≤ sa := ⟨by omega, by omega⟩
  refine reaches_blr_call (rb := rCallL) (cap := rem - 3344)
    (nextPc := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win018cAtom.id 0x18c).atomAddr
      b16Win018cAtom.id + 0x34#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (d.load_session_ok a.sessionStorePtr a.remoteAddrPtr pa sa))
    hspF_al rfl (by dsimp [loadSessionSpec, boxed24AddrTraitSpec]; omega)
    (by dsimp only [loadSessionSpec, boxed24AddrTraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, hmc24.1, hmc24.2⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rL hcsL => ?_
  dsimp only [loadSessionSpec, boxed24AddrTraitSpec]; sym_open_inv as ⟨hvt_l⟩
  have hsimdL : SimdV10To15Eq rb0 rL := simdV10To15Eq_step hsimdCL hcsL
  rw [regs_eq_of_fields rL
    { rL with
      sp := spF, x1 := pl.atomAddr loadSessionFutVtAtom.id,
      x19 := a.futPtr, x20 := a.pollSretPtr, x25 := spF + 0x3a0#64, x26 := a.futPtr + 0x2d8#64,
      x27 := a.cxPtr, x28 := spF + 0x210#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsL.sp_eq) (h1 := hvt_l) (h19 := hcsL.x19_eq) (h20 := hcsL.x20_eq)
    (h25 := hcsL.x25_eq) (h26 := hcsL.x26_eq) (h27 := hcsL.x27_eq) (h28 := hcsL.x28_eq)
    (h29 := hcsL.x29_eq)]
  sym_steps to 0x4c; sym_step; sym_bind_regs rCallP
  have hsimdCP : SimdV10To15Eq rb0 rCallP := simdV10To15Eq_upd hsimdL
  refine reaches_blr_call (rb := rCallP) (cap := rem - 3344)
    (nextPc := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win018cAtom.id 0x18c).atomAddr
      b16Win018cAtom.id + 0x50#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (d.poll_load_session_ok (spF + 0x410#64) rL.x0 a.sessionStorePtr a.remoteAddrPtr
        dqSess dqR dqFs entries chSess rName rDev
        (pa - mallocPhysCost 24) (sa - mallocSlotsCost 24)))
    hspF_al rfl (by dsimp [loadSessionPollSpec]; omega)
    (by dsimp only [loadSessionPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h410_al, h410_368, hrn_len, hv_sess, hb_sess, by omega, by omega⟩,
          emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rP hcsP => ?_
  dsimp only [loadSessionPollSpec]; sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
  rw [hload]; dsimp only [LoadSessionPollResultOwn]; sym_open_inv as ⟨tail360, _, htl360⟩
  have hsimdP : SimdV10To15Eq rb0 rP := simdV10To15Eq_step hsimdCP hcsP
  have h360_sp := split_tail360_for_load ((spF + 0x410#64) + 8#64) htl360
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h360_sp
  sep_rw [Entails.of_eq h360_sp]
  refine reaches_bupd_sub (boxedFut24Addr_to_raw m.Block rL.x0 a.sessionStorePtr a.remoteAddrPtr 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hls_ne, hls_al, hls_lt⟩
  rw [regs_eq_of_fields rP
    { rP with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x21 := spF + 0x410#64, x25 := spF + 0x3a0#64, x26 := a.futPtr + 0x2d8#64,
      x27 := a.cxPtr, x28 := spF + 0x210#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsP.sp_eq) (h19 := hcsP.x19_eq) (h20 := hcsP.x20_eq) (h21 := hcsP.x21_eq)
    (h25 := hcsP.x25_eq) (h26 := hcsP.x26_eq) (h27 := hcsP.x27_eq) (h28 := hcsP.x28_eq)
    (h29 := hcsP.x29_eq)]
  -- Step through cmn x24, #3 (not -3 since -1 != -3), loads, memcpy 312
  have htail312_len : (tail360.drop 48).length = 312 := by simp [htl360]
  sym_steps to 0x94
  sym_call (liftB16SymOk b16Win018cAtom 0x18c (d.memcpy_uninit_ok .full (tail360.drop 48)))
  sym_bind_regs rM; have hcsM := ‹CalleeSavedPreserved _ _›
  have hsimdM : SimdV10To15Eq rb0 rM := simdV10To15Eq_upd (simdV10To15Eq_step hsimdP hcsM)
  sym_steps to 0xa4; sym_bind_regs rPreD
  refine b16_drop_fut_noop ctx b16Win018cAtom 0x18c rPreD spF (rem - 3344)
    (pcEnd := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win018cAtom.id 0x18c).atomAddr
      b16Win018cAtom.id + 0xb0#64)
    (by sep_frame; exact Entails.rfl)
    (fun [_] => by
      sym_branch hdz
      · sym_bind_regs rD0; refine Reaches.mono_pre ?_ (Reaches.refl _ _ _)
        refine Entails.trans ?_ (sepExists_intro _ rD0)
        exact pure_sepConj_intro_left cs_of_fields
          (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))
      · sym_steps; sym_step; sym_bind_regs rCD
        exact reaches_blr_call (rb := rCD) (cap := rem - 3344)
          (nextPc := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win018cAtom.id 0x18c).atomAddr
            b16Win018cAtom.id + 0xb0#64)
          (AbiCallOk.mono_ctx (sepConj_elim_right _ _) d.noop_drop_ok)
          hspF_al rfl (by dsimp [noopRetSpec]; omega)
          (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl)
          fun rD1 hcsD1 => by
            refine Reaches.mono_pre ?_ (Reaches.refl _ _ _)
            refine Entails.trans ?_ (sepExists_intro _ rD1)
            exact pure_sepConj_intro_left (CalleeSavedPreserved.trans cs_of_fields hcsD1)
              (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _)))
    fun rD hcsD => ?_
  have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdM hcsD
  rw [regs_eq_of_fields rD
    { rD with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x21 := rL.x0, x24 := vecNoneNicheWord, x25 := pl.atomAddr loadSessionFutVtAtom.id,
      x26 := a.futPtr + 0x2d8#64, x27 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq)
    (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq)
    (h29 := hcsD.x29_eq)]
  sym_steps
  sym_call (liftB16SymOk b16Win018cAtom 0x18c (d.dealloc_ok rL.x0 24 pa1 sa1))
  sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›
  have hsimdF : SimdV10To15Eq rb0 rF := simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsF)
  sym_steps; sym_bind_regs r4c4
  exit_b16_to ctx 0x04c4#64
  -- Window 3: +0x04c4..+0x04d0
  refine reaches_with_b16Sub b16Win04c4Atom 0x4c4 0 d.mdp_code d.no_veneers b16Win04c4Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode4 _ => ?_
  have _ := hcode4
  sym_steps; sym_bind_regs r1
  exit_b16_to ctx 0x057c#64
  -- Repack CliAddressOwn & forget temporary stack/future slots
  refine reaches_apply_sub (sepImp_mp_swap
    (CliAddressRef m.Block a.remoteAddrPtr dqR rName rDev ∗ ptsTo (a.remoteAddrPtr + 25#64) dqR pad7R)
    (CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev))
    (by sep_frame; exact Entails.rfl) ?_
  -- Pack MdpArgsBlock at a.futPtr + 0x70
  have hargs70 : (ptsTo (a.futPtr + 0x70#64) .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr ++
        (leBytes64 a.localAddrPtr ++ leBytes64 a.sessionStorePtr)) ∗
      ptsTo (a.futPtr + 0x90#64) .full (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++
        leBytes64 a.identityStorePtr ++ (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++
        leBytes64 a.preKeyStorePtr)) ∗
      ptsTo (a.futPtr + 0xb0#64) .full (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++
        leBytes64 a.signedPreKeyStorePtr ++ (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++
        leBytes64 a.kyberPreKeyStorePtr)) ∗
      ptsTo (a.futPtr + 0xd0#64) .full (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++
        leBytes64 a.csprngPtr)) = MdpArgsBlock pl (a.futPtr + 0x70#64) a := by
    have p32 : ∀ (q w0 w1 w2 w3 : BitVec 64),
        ptsTo q .full (leBytes64 w0 ++ leBytes64 w1 ++ (leBytes64 w2 ++ leBytes64 w3)) =
        (ptsToU64 q .full w0 ∗ ptsToU64 (q + 8#64) .full w1 ∗
          ptsToU64 (q + 16#64) .full w2 ∗ ptsToU64 (q + 24#64) .full w3) := fun q w0 w1 w2 w3 => by
      rw [ptsTo_append (addr := q) (by simp),
        show (leBytes64 w0 ++ leBytes64 w1).length = 16 from rfl,
        ← ptsToU64_pair_eq q w0 w1, ← ptsToU64_pair_eq (q + 16#64) w2 w3]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
    rw [p32, p32, p32, ← ptsToU64_pair_eq (a.futPtr + 0xd0#64)]
    dsimp only [MdpArgsBlock]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  simp only [b16_leBytes128_append64, b16_word128_leBytes64_4_16]
  sep_rw [Entails.of_eq hargs70]
  -- Forget a.futPtr[0..0x70] back to ptsToUninit a.futPtr 0x70
  refine reaches_forget_ptsTo a.futPtr 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (a.futPtr + 0x10#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (a.futPtr + 0x20#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (a.futPtr + 0x30#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (a.futPtr + 0x40#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (a.futPtr + 0x50#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (a.futPtr + 0x60#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit a.futPtr 0x10 0x10 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit a.futPtr 0x20 0x10 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit a.futPtr 0x30 0x10 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit a.futPtr 0x40 0x10 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit a.futPtr 0x50 0x10 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit a.futPtr 0x60 0x10 (by decide) (by sep_frame; exact Entails.rfl) ?_
  -- Forget a.futPtr[0x2d0..0x2e8] and merge a.futPtr[0xe0..0x7e8]
  refine reaches_forget_u8 (a.futPtr + 0x2d0#64) 0#8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x2d8#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x2e0#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0xe0#64) 0x1f0 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0xe0#64) 0x1f1 7 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0xe0#64) 0x1f8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0xe0#64) 0x200 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0xe0#64) 0x208 0x500 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- Forget stack temporaries back to ptsToUninit spF 0xca0
  sep_rw [Entails.of_eq h360_sp.symm]
  refine reaches_forget_u64 (spF + 0x410#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x418#64) 360 htl360 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 8 360 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xd8#64) 312 htail312_len (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (spF + 0x210#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_u32 (spF + 0x230#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq hsp_sp.symm]
  exact Reaches.mono_pre (by dsimp only [spF]; sep_perm)
    (hk pa1 sa1 r1 (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl
      (simdV10To15Eq_upd (simdV10To15Eq_upd hsimdF)))

/-! ## 3. Phase 1b: `is_trusted = Ok(true)` & `promote_matching_session = Ok(false)` (`+0x057c → +0x0ee0`) -/

set_option maxHeartbeats 400000 in
/-- Steps `+0x057c → +0x0ee0`: initializes empty `SessionRecord`, runs `is_trusted_identity = Ok(true)`,
populates `Bug16PpiEnv`, calls `PublicKey::serialize` + `promote_matching_session = Ok(false)`,
frees the serialized base key, and branches on `pm.messageVersion ≠ 3` to `+0x0ee0`. -/
theorem b16_phase1b_trust_and_promote_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp}
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 r1 : MachineRegs} {rem pa1 sa1 : Nat} {dqCt dqR dqIdPeers dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {chIdPeers : DirChanges}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {peerOpt : Option IdentityKey}
    {post : BitVec 64 → SepProp}
    (ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack + pops.callStack ≤ rem)
    (hpa1 : mallocPhysCost 32 + sops.pollPhys + mallocPhysCost 33 + pops.callPhys ≤ pa1)
    (hsa1 : mallocSlotsCost 32 + sops.pollSlots + mallocSlotsCost 33 + pops.callSlots ≤ sa1)
    (hrn_len : rName.length ≤ 8180)
    (hv_id : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (htrusted : peerTrustedBool peerOpt pm.identityKey = true)
    (hpm_bnd : pops.promoteMatchingBounded [] none)
    (hpm_eval : pops.promoteMatch [] none pm.messageVersion.toNat pm.baseKey.serialize =
      some (false, [], none))
    (hver_ne3 : pm.messageVersion ≠ 3#8)
    (hsp : r1.sp = rb0.sp - 0xd10#64) (hx19 : r1.x19 = a.futPtr)
    (hx20 : r1.x20 = a.pollSretPtr) (hx21 : r1.x21 = a.futPtr + 0xe0#64)
    (hx26 : r1.x26 = a.futPtr + 0x2d8#64) (hx27 : r1.x27 = a.cxPtr)
    (hx29 : r1.x29 = rb0.sp - 0x60#64) (hsimd1 : SimdV10To15Eq rb0 r1)
    (hk : ∀ pa2 sa2 (r2 : MachineRegs),
      pa1 - (mallocPhysCost 32 + sops.pollPhys + mallocPhysCost 33 + pops.callPhys) ≤ pa2 →
      sa1 - (mallocSlotsCost 32 + sops.pollSlots + mallocSlotsCost 33 + pops.callSlots) ≤ sa2 →
      r2.sp = rb0.sp - 0xd10#64 → r2.x8 = a.ctPtr → r2.x19 = a.futPtr →
      r2.x20 = a.pollSretPtr → r2.x23 = a.signedPreKeyStorePtr →
      r2.x26 = pl.atomAddr signedPreKeyStoreVtAtom.id → r2.x27 = a.cxPtr →
      r2.x28 = (rb0.sp - 0xd10#64) + 0xac0#64 → r2.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 r2 →
      let spF := rb0.sp - 0xd10#64
      Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x0ee0#64)
        (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗
          ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x88 ∗
          Bug16PpiEnv pl a ∗
          ptsToUninit (a.futPtr + 0x3a8#64) 0x60 ∗
          ptsToUninit (a.futPtr + 0x498#64) 0x69 ∗
          ptsToU8 (a.futPtr + 0x501#64) .full 0#8 ∗
          ptsToU8 (a.futPtr + 0x502#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x503#64) 0x2e5 ∗
          ptsToUninit spF 0x80 ∗
          ptsToU64 (spF + 0x80#64) .full (a.futPtr + 0x3a8#64) ∗
          ptsToUninit (spF + 0x88#64) 0x10 ∗
          ptsToU64 (spF + 0x98#64) .full (a.futPtr + 0x3a0#64) ∗
          ptsToU64 (spF + 0xa0#64) .full a.pollSretPtr ∗
          ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x502#64) ∗
          ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
          ptsToUninit (spF + 0xb8#64) 0xbe8 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          DirOwn m.Block (a.identityStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dqIdPeers chIdPeers ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Frame) post) :
    let spF := rb0.sp - 0xd10#64
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x057c#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗
        ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ ptsToUninit (a.futPtr + 0xe0#64) 0x708 ∗
        ptsToUninit spF 0xca0 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dqIdPeers chIdPeers ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Frame) post := by
  dsimp only; let spF := rb0.sp - 0xd10#64
  have hfut_lt : a.futPtr.toNat + 0x7e8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hfut_al : a.futPtr.toNat % 16 = 0 := ha.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h410_al : (spF + 0x410#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h410_48 : (spF + 0x410#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h410_16 : (spF + 0x410#64).toNat + 16 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hid_80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64 := by
    dsimp only [Bug16MdpArgsValid] at ha; omega
  have he0_ne : a.futPtr + 0xe0#64 ≠ 0#64 := by bv_omega
  have he0_al : (a.futPtr + 0xe0#64).toNat % 8 = 0 := by bv_omega
  -- Split PreKeySignalMessageOwn & CliAddressOwn
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  have hrepack_pm : (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr
      dqCt pm.message innerAddrs ∗ OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
      RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
      OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
      PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
      IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
      ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
      ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
      ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
      ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
      PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
    unfold PreKeySignalMessageOwn
    refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
    rw [pure_eq_emp ⟨hct_248, hpad7Pm⟩, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub (cliAddressOwn_split m.Block a.remoteAddrPtr dqR rName rDev)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨pad7R, hpad7R⟩
  -- Split MdpArgsBlock at a.futPtr + 0x70 into qword chunks used by 0x0590..0x05bc
  have hargs70_sp : MdpArgsBlock pl (a.futPtr + 0x70#64) a =
      (ptsTo (a.futPtr + 0x70#64) .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr) ∗
        ptsToU64 (a.futPtr + 0x80#64) .full a.localAddrPtr ∗
        ptsToU64 (a.futPtr + 0x88#64) .full a.sessionStorePtr ∗
        ptsToU64 (a.futPtr + 0x90#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
        ptsTo (a.futPtr + 0x98#64) .full (leBytes64 a.identityStorePtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
        ptsTo (a.futPtr + 0xa8#64) .full (leBytes64 a.preKeyStorePtr ++ leBytes64 (pl.atomAddr preKeyStoreVtAtom.id)) ∗
        ptsTo (a.futPtr + 0xb8#64) .full (leBytes64 a.signedPreKeyStorePtr ++ leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id)) ∗
        ptsTo (a.futPtr + 0xc8#64) .full (leBytes64 a.kyberPreKeyStorePtr ++ leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) ∗
        ptsToU64 (a.futPtr + 0xd8#64) .full a.csprngPtr) := by
    dsimp only [MdpArgsBlock]
    rw [← ptsToU64_pair_eq (a.futPtr + 0x70#64), ← ptsToU64_pair_eq (a.futPtr + 0x98#64),
      ← ptsToU64_pair_eq (a.futPtr + 0xa8#64), ← ptsToU64_pair_eq (a.futPtr + 0xb8#64),
      ← ptsToU64_pair_eq (a.futPtr + 0xc8#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  sep_rw [Entails.of_eq hargs70_sp]
  -- Split a.futPtr[0xe0..0x7e8]
  have hfe0_sp : ptsToUninit (a.futPtr + 0xe0#64) 0x708 =
      (ptsToUninit (a.futPtr + 0xe0#64) 16 ∗ ptsToUninit (a.futPtr + 0xf0#64) 16 ∗
        ptsToUninit (a.futPtr + 0x100#64) 336 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x88 ∗
        ptsToUninit (a.futPtr + 0x2d8#64) 16 ∗ ptsToUninit (a.futPtr + 0x2e8#64) 8 ∗
        ptsToUninit (a.futPtr + 0x2f0#64) 8 ∗ ptsToUninit (a.futPtr + 0x2f8#64) 32 ∗
        ptsToUninit (a.futPtr + 0x318#64) 32 ∗ ptsToUninit (a.futPtr + 0x338#64) 8 ∗
        ptsToUninit (a.futPtr + 0x340#64) 32 ∗ ptsToUninit (a.futPtr + 0x360#64) 32 ∗
        ptsToUninit (a.futPtr + 0x380#64) 16 ∗ ptsToUninit (a.futPtr + 0x390#64) 8 ∗
        ptsToUninit (a.futPtr + 0x398#64) 8 ∗ ptsToUninit (a.futPtr + 0x3a0#64) 1 ∗
        ptsToUninit (a.futPtr + 0x3a1#64) 7 ∗ ptsToUninit (a.futPtr + 0x3a8#64) 8 ∗
        ptsToUninit (a.futPtr + 0x3b0#64) 8 ∗ ptsToUninit (a.futPtr + 0x3b8#64) 0x50 ∗
        ptsToUninit (a.futPtr + 0x408#64) 0x90 ∗ ptsToUninit (a.futPtr + 0x498#64) 8 ∗
        ptsToUninit (a.futPtr + 0x4a0#64) 0x20 ∗ ptsToUninit (a.futPtr + 0x4c0#64) 0x41 ∗
        ptsToUninit (a.futPtr + 0x501#64) 1 ∗ ptsToUninit (a.futPtr + 0x502#64) 1 ∗
        ptsToUninit (a.futPtr + 0x503#64) 0x2e5) := by
    rw [split_uninit (a.futPtr + 0xe0#64) 16 0x6f8 0x708,
      show (a.futPtr + 0xe0#64) + 16#64 = a.futPtr + 0xf0#64 by bv_omega,
      split_uninit (a.futPtr + 0xf0#64) 16 0x6e8 0x6f8,
      show (a.futPtr + 0xf0#64) + 16#64 = a.futPtr + 0x100#64 by bv_omega,
      split_uninit (a.futPtr + 0x100#64) 336 0x598 0x6e8,
      show (a.futPtr + 0x100#64) + 336#64 = a.futPtr + 0x250#64 by bv_omega,
      split_uninit (a.futPtr + 0x250#64) 0x88 0x510 0x598,
      show (a.futPtr + 0x250#64) + 0x88#64 = a.futPtr + 0x2d8#64 by bv_omega,
      split_uninit (a.futPtr + 0x2d8#64) 16 0x500 0x510,
      show (a.futPtr + 0x2d8#64) + 16#64 = a.futPtr + 0x2e8#64 by bv_omega,
      split_uninit (a.futPtr + 0x2e8#64) 8 0x4f8 0x500,
      show (a.futPtr + 0x2e8#64) + 8#64 = a.futPtr + 0x2f0#64 by bv_omega,
      split_uninit (a.futPtr + 0x2f0#64) 8 0x4f0 0x4f8,
      show (a.futPtr + 0x2f0#64) + 8#64 = a.futPtr + 0x2f8#64 by bv_omega,
      split_uninit (a.futPtr + 0x2f8#64) 32 0x4d0 0x4f0,
      show (a.futPtr + 0x2f8#64) + 32#64 = a.futPtr + 0x318#64 by bv_omega,
      split_uninit (a.futPtr + 0x318#64) 32 0x4b0 0x4d0,
      show (a.futPtr + 0x318#64) + 32#64 = a.futPtr + 0x338#64 by bv_omega,
      split_uninit (a.futPtr + 0x338#64) 8 0x4a8 0x4b0,
      show (a.futPtr + 0x338#64) + 8#64 = a.futPtr + 0x340#64 by bv_omega,
      split_uninit (a.futPtr + 0x340#64) 32 0x488 0x4a8,
      show (a.futPtr + 0x340#64) + 32#64 = a.futPtr + 0x360#64 by bv_omega,
      split_uninit (a.futPtr + 0x360#64) 32 0x468 0x488,
      show (a.futPtr + 0x360#64) + 32#64 = a.futPtr + 0x380#64 by bv_omega,
      split_uninit (a.futPtr + 0x380#64) 16 0x458 0x468,
      show (a.futPtr + 0x380#64) + 16#64 = a.futPtr + 0x390#64 by bv_omega,
      split_uninit (a.futPtr + 0x390#64) 8 0x450 0x458,
      show (a.futPtr + 0x390#64) + 8#64 = a.futPtr + 0x398#64 by bv_omega,
      split_uninit (a.futPtr + 0x398#64) 8 0x448 0x450,
      show (a.futPtr + 0x398#64) + 8#64 = a.futPtr + 0x3a0#64 by bv_omega,
      split_uninit (a.futPtr + 0x3a0#64) 1 0x447 0x448,
      show (a.futPtr + 0x3a0#64) + 1#64 = a.futPtr + 0x3a1#64 by bv_omega,
      split_uninit (a.futPtr + 0x3a1#64) 7 0x440 0x447,
      show (a.futPtr + 0x3a1#64) + 7#64 = a.futPtr + 0x3a8#64 by bv_omega,
      split_uninit (a.futPtr + 0x3a8#64) 8 0x438 0x440,
      show (a.futPtr + 0x3a8#64) + 8#64 = a.futPtr + 0x3b0#64 by bv_omega,
      split_uninit (a.futPtr + 0x3b0#64) 8 0x430 0x438,
      show (a.futPtr + 0x3b0#64) + 8#64 = a.futPtr + 0x3b8#64 by bv_omega,
      split_uninit (a.futPtr + 0x3b8#64) 0x50 0x3e0 0x430,
      show (a.futPtr + 0x3b8#64) + 0x50#64 = a.futPtr + 0x408#64 by bv_omega,
      split_uninit (a.futPtr + 0x408#64) 0x90 0x350 0x3e0,
      show (a.futPtr + 0x408#64) + 0x90#64 = a.futPtr + 0x498#64 by bv_omega,
      split_uninit (a.futPtr + 0x498#64) 8 0x348 0x350,
      show (a.futPtr + 0x498#64) + 8#64 = a.futPtr + 0x4a0#64 by bv_omega,
      split_uninit (a.futPtr + 0x4a0#64) 0x20 0x328 0x348,
      show (a.futPtr + 0x4a0#64) + 0x20#64 = a.futPtr + 0x4c0#64 by bv_omega,
      split_uninit (a.futPtr + 0x4c0#64) 0x41 0x2e7 0x328,
      show (a.futPtr + 0x4c0#64) + 0x41#64 = a.futPtr + 0x501#64 by bv_omega,
      split_uninit (a.futPtr + 0x501#64) 1 0x2e6 0x2e7,
      show (a.futPtr + 0x501#64) + 1#64 = a.futPtr + 0x502#64 by bv_omega,
      split_uninit (a.futPtr + 0x502#64) 1 0x2e5 0x2e6,
      show (a.futPtr + 0x502#64) + 1#64 = a.futPtr + 0x503#64 by bv_omega]
  have hf408_sp : ptsToUninit (a.futPtr + 0x408#64) 0x90 =
      (ptsToUninit (a.futPtr + 0x408#64) 8 ∗ ptsToUninit (a.futPtr + 0x410#64) 8 ∗
        ptsToUninit (a.futPtr + 0x418#64) 8 ∗ ptsToUninit (a.futPtr + 0x420#64) 8 ∗
        ptsToUninit (a.futPtr + 0x428#64) 8 ∗ ptsToUninit (a.futPtr + 0x430#64) 8 ∗
        ptsToUninit (a.futPtr + 0x438#64) 8 ∗ ptsToUninit (a.futPtr + 0x440#64) 8 ∗
        ptsToUninit (a.futPtr + 0x448#64) 8 ∗ ptsToUninit (a.futPtr + 0x450#64) 8 ∗
        ptsToUninit (a.futPtr + 0x458#64) 8 ∗ ptsToUninit (a.futPtr + 0x460#64) 8 ∗
        ptsToUninit (a.futPtr + 0x468#64) 8 ∗ ptsToUninit (a.futPtr + 0x470#64) 8 ∗
        ptsToUninit (a.futPtr + 0x478#64) 8 ∗ ptsToUninit (a.futPtr + 0x480#64) 8 ∗
        ptsToUninit (a.futPtr + 0x488#64) 8 ∗ ptsToUninit (a.futPtr + 0x490#64) 8) := by
    rw [split_uninit (a.futPtr + 0x408#64) 8 0x88 0x90, show (a.futPtr + 0x408#64) + 8#64 = a.futPtr + 0x410#64 by bv_omega,
      split_uninit (a.futPtr + 0x410#64) 8 0x80 0x88, show (a.futPtr + 0x410#64) + 8#64 = a.futPtr + 0x418#64 by bv_omega,
      split_uninit (a.futPtr + 0x418#64) 8 0x78 0x80, show (a.futPtr + 0x418#64) + 8#64 = a.futPtr + 0x420#64 by bv_omega,
      split_uninit (a.futPtr + 0x420#64) 8 0x70 0x78, show (a.futPtr + 0x420#64) + 8#64 = a.futPtr + 0x428#64 by bv_omega,
      split_uninit (a.futPtr + 0x428#64) 8 0x68 0x70, show (a.futPtr + 0x428#64) + 8#64 = a.futPtr + 0x430#64 by bv_omega,
      split_uninit (a.futPtr + 0x430#64) 8 0x60 0x68, show (a.futPtr + 0x430#64) + 8#64 = a.futPtr + 0x438#64 by bv_omega,
      split_uninit (a.futPtr + 0x438#64) 8 0x58 0x60, show (a.futPtr + 0x438#64) + 8#64 = a.futPtr + 0x440#64 by bv_omega,
      split_uninit (a.futPtr + 0x440#64) 8 0x50 0x58, show (a.futPtr + 0x440#64) + 8#64 = a.futPtr + 0x448#64 by bv_omega,
      split_uninit (a.futPtr + 0x448#64) 8 0x48 0x50, show (a.futPtr + 0x448#64) + 8#64 = a.futPtr + 0x450#64 by bv_omega,
      split_uninit (a.futPtr + 0x450#64) 8 0x40 0x48, show (a.futPtr + 0x450#64) + 8#64 = a.futPtr + 0x458#64 by bv_omega,
      split_uninit (a.futPtr + 0x458#64) 8 0x38 0x40, show (a.futPtr + 0x458#64) + 8#64 = a.futPtr + 0x460#64 by bv_omega,
      split_uninit (a.futPtr + 0x460#64) 8 0x30 0x38, show (a.futPtr + 0x460#64) + 8#64 = a.futPtr + 0x468#64 by bv_omega,
      split_uninit (a.futPtr + 0x468#64) 8 0x28 0x30, show (a.futPtr + 0x468#64) + 8#64 = a.futPtr + 0x470#64 by bv_omega,
      split_uninit (a.futPtr + 0x470#64) 8 0x20 0x28, show (a.futPtr + 0x470#64) + 8#64 = a.futPtr + 0x478#64 by bv_omega,
      split_uninit (a.futPtr + 0x478#64) 8 0x18 0x20, show (a.futPtr + 0x478#64) + 8#64 = a.futPtr + 0x480#64 by bv_omega,
      split_uninit (a.futPtr + 0x480#64) 8 0x10 0x18, show (a.futPtr + 0x480#64) + 8#64 = a.futPtr + 0x488#64 by bv_omega,
      split_uninit (a.futPtr + 0x488#64) 8 8 0x10, show (a.futPtr + 0x488#64) + 8#64 = a.futPtr + 0x490#64 by bv_omega]
  have hf4a0_sp : ptsToUninit (a.futPtr + 0x4a0#64) 0x20 =
      (ptsToUninit (a.futPtr + 0x4a0#64) 8 ∗ ptsToUninit (a.futPtr + 0x4a8#64) 8 ∗
        ptsToUninit (a.futPtr + 0x4b0#64) 8 ∗ ptsToUninit (a.futPtr + 0x4b8#64) 8) := by
    rw [split_uninit (a.futPtr + 0x4a0#64) 8 0x18 0x20, show (a.futPtr + 0x4a0#64) + 8#64 = a.futPtr + 0x4a8#64 by bv_omega,
      split_uninit (a.futPtr + 0x4a8#64) 8 0x10 0x18, show (a.futPtr + 0x4a8#64) + 8#64 = a.futPtr + 0x4b0#64 by bv_omega,
      split_uninit (a.futPtr + 0x4b0#64) 8 8 0x10, show (a.futPtr + 0x4b0#64) + 8#64 = a.futPtr + 0x4b8#64 by bv_omega]
  have hsp_sp : ptsToUninit spF 0xca0 =
      (ptsToUninit spF 0x80 ∗ ptsToUninit (spF + 0x80#64) 8 ∗
        ptsToUninit (spF + 0x88#64) 0x10 ∗ ptsToUninit (spF + 0x98#64) 16 ∗
        ptsToUninit (spF + 0xa8#64) 8 ∗ ptsToUninit (spF + 0xb0#64) 8 ∗
        ptsToUninit (spF + 0xb8#64) 8 ∗ ptsToUninit (spF + 0xc0#64) 8 ∗
        ptsToUninit (spF + 0xc8#64) 0x348 ∗ ptsToUninit (spF + 0x410#64) 48 ∗
        ptsToUninit (spF + 0x440#64) 0x860) := by
    rw [split_uninit spF 0x80 0xc20 0xca0,
      split_uninit (spF + 0x80#64) 8 0xc18 0xc20, show (spF + 0x80#64) + 8#64 = spF + 0x88#64 by bv_omega,
      split_uninit (spF + 0x88#64) 0x10 0xc08 0xc18, show (spF + 0x88#64) + 0x10#64 = spF + 0x98#64 by bv_omega,
      split_uninit (spF + 0x98#64) 16 0xbf8 0xc08, show (spF + 0x98#64) + 16#64 = spF + 0xa8#64 by bv_omega,
      split_uninit (spF + 0xa8#64) 8 0xbf0 0xbf8, show (spF + 0xa8#64) + 8#64 = spF + 0xb0#64 by bv_omega,
      split_uninit (spF + 0xb0#64) 8 0xbe8 0xbf0, show (spF + 0xb0#64) + 8#64 = spF + 0xb8#64 by bv_omega,
      split_uninit (spF + 0xb8#64) 8 0xbe0 0xbe8, show (spF + 0xb8#64) + 8#64 = spF + 0xc0#64 by bv_omega,
      split_uninit (spF + 0xc0#64) 8 0xbd8 0xbe0, show (spF + 0xc0#64) + 8#64 = spF + 0xc8#64 by bv_omega,
      split_uninit (spF + 0xc8#64) 0x348 0x890 0xbd8, show (spF + 0xc8#64) + 0x348#64 = spF + 0x410#64 by bv_omega,
      split_uninit (spF + 0x410#64) 48 0x860 0x890, show (spF + 0x410#64) + 48#64 = spF + 0x440#64 by bv_omega]
  sep_rw [Entails.of_eq hfe0_sp]; sep_rw [Entails.of_eq hf408_sp]
  sep_rw [Entails.of_eq hf4a0_sp]; sep_rw [Entails.of_eq hsp_sp]
  refine reaches_pers_extract d.vt_id_trusted (hk := ?_)
  refine reaches_with_fut_vt d.vt_is_trusted_id (hk := ?_)
  -- Window 4: +0x057c..+0x0738
  refine reaches_with_b16Sub b16Win057cAtom 0x57c 0 d.mdp_code d.no_veneers b16Win057cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode5 hven5 => ?_
  have _ := hcode5; have hv124 := hven5 b16Win057cAtom.id 0x124; have _ := hv124
  have hro20 : CodeAtomLoaded b16Win057cAtom
      (shiftAtomPl pl bug16MdpClosureAtom.id b16Win057cAtom.id 0x57c) ∗ ctx ⊢
      ptsTo ((shiftAtomPl pl bug16MdpClosureAtom.id b16Win057cAtom.id 0x57c).atomAddr
        b16Cst16Off20Atom.id) .discarded b16Cst16Off20Atom.bytes := by
    rw [shiftAtomPl_atomAddr_ne pl bug16MdpClosureAtom.id b16Win057cAtom.id
      b16Cst16Off20Atom.id 0x57c (by decide)]
    exact Entails.trans (sepConj_elim_right _ _)
      (Entails.trans d.cst16_20_ro (roDataAtomLoaded_noRelocs rfl (by decide)))
  refine reaches_pers_extract hro20 (hk := ?_)
  rw [regs_eq_of_fields r1
    { r1 with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x21 := a.futPtr + 0xe0#64, x26 := a.futPtr + 0x2d8#64, x27 := a.cxPtr,
      x29 := rb0.sp - 0x60#64 }
    (hsp := hsp) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h26 := hx26) (h27 := hx27) (h29 := hx29)]
  sym_steps to 0x4c
  simp only [b16_leBytes128_append64]
  -- Split futPtr[0x2d8..0x338] into 16-byte / 8-byte slots for the second copy
  have hre2d8 : (ptsTo (a.futPtr + 0x2d8#64) .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr) ∗
      ptsTo (a.futPtr + 0x2e8#64) .full (leBytes64 a.localAddrPtr) ∗
      ptsTo (a.futPtr + 0x2f0#64) .full (leBytes64 (a.futPtr + 0xe0#64)) ∗
      ptsTo (a.futPtr + 0x2f8#64) .full (leBytes64 a.identityStorePtr ++
        leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++
        (leBytes64 a.preKeyStorePtr ++ leBytes64 (pl.atomAddr preKeyStoreVtAtom.id))) ∗
      ptsTo (a.futPtr + 0x318#64) .full (leBytes64 a.signedPreKeyStorePtr ++
        leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++
        (leBytes64 a.kyberPreKeyStorePtr ++ leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)))) =
      (ptsToU64 (a.futPtr + 0x2d8#64) .full a.ctPtr ∗
        ptsTo (a.futPtr + 0x2e0#64) .full (leBytes64 a.remoteAddrPtr ++ leBytes64 a.localAddrPtr ++
          (leBytes64 (a.futPtr + 0xe0#64) ++ leBytes64 a.identityStorePtr)) ∗
        ptsTo (a.futPtr + 0x300#64) .full (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++
          leBytes64 a.preKeyStorePtr ++ (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++
          leBytes64 a.signedPreKeyStorePtr)) ∗
        ptsTo (a.futPtr + 0x320#64) .full (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++
          leBytes64 a.kyberPreKeyStorePtr) ∗
        ptsToU64 (a.futPtr + 0x330#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id)) := by
    have sp16 : ∀ (q x y : BitVec 64),
        ptsTo q .full (leBytes64 x ++ leBytes64 y) = (ptsToU64 q .full x ∗ ptsToU64 (q + 8#64) .full y) :=
      fun q x y => (ptsToU64_pair_eq q x y).symm
    have sp32 : ∀ (q w0 w1 w2 w3 : BitVec 64),
        ptsTo q .full (leBytes64 w0 ++ leBytes64 w1 ++ (leBytes64 w2 ++ leBytes64 w3)) =
        (ptsToU64 q .full w0 ∗ ptsToU64 (q + 8#64) .full w1 ∗
          ptsToU64 (q + 16#64) .full w2 ∗ ptsToU64 (q + 24#64) .full w3) := fun q w0 w1 w2 w3 => by
      rw [ptsTo_append (addr := q) (by simp),
        show (leBytes64 w0 ++ leBytes64 w1).length = 16 from rfl, sp16, sp16]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
    rw [sp16, sp32, sp32, sp32, sp32, sp16]
    dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  sep_rw [Entails.of_eq hre2d8]
  -- Also unpack futPtr[0x2f8] into individual u64s? Wait: 0x05d8 reads ldr x0, [x19, #0x2f8],
  -- which is inside the 32-byte block at 0x2e0 (offset 24)! sym_steps reads through it directly!
  sym_steps to 0x84; simp only [b16_truncate64_append64]
  sym_steps to 0x90; sym_step; sym_bind_regs rCallT
  have hsimdCT : SimdV10To15Eq rb0 rCallT := simdV10To15Eq_upd hsimd1
  have hmc32 : mallocPhysCost 32 ≤ pa1 ∧ mallocSlotsCost 32 ≤ sa1 := ⟨by omega, by omega⟩
  refine reaches_blr_call (rb := rCallT) (cap := rem)
    (nextPc := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win057cAtom.id 0x57c).atomAddr
      b16Win057cAtom.id + 0x94#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (d.is_trusted_id_ok a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) 1#8 pa1 sa1))
    hspF_al rfl (by dsimp [isTrustedIdentitySpec]; omega)
    (by dsimp only [isTrustedIdentitySpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, by simp [rCallT], hmc32.1, hmc32.2⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rT hcsT => ?_
  dsimp only [isTrustedIdentitySpec]; sym_open_inv as ⟨hvt_t⟩
  have hsimdT : SimdV10To15Eq rb0 rT := simdV10To15Eq_step hsimdCT hcsT
  rw [regs_eq_of_fields rT
    { rT with
      sp := spF, x1 := pl.atomAddr isTrustedIdentityFutVtAtom.id,
      x19 := a.futPtr, x20 := a.pollSretPtr, x26 := a.futPtr + 0x3a0#64, x27 := a.cxPtr,
      x29 := rb0.sp - 0x60#64 }
    (hsp := hcsT.sp_eq) (h1 := hvt_t) (h19 := hcsT.x19_eq) (h20 := hcsT.x20_eq)
    (h26 := hcsT.x26_eq) (h27 := hcsT.x27_eq) (h29 := hcsT.x29_eq)]
  sym_steps to 0xac; sym_step; sym_bind_regs rCallTP
  have hsimdCTP : SimdV10To15Eq rb0 rCallTP := simdV10To15Eq_upd hsimdT
  refine reaches_blr_call (rb := rCallTP) (cap := rem)
    (nextPc := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win057cAtom.id 0x57c).atomAddr
      b16Win057cAtom.id + 0xb0#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (d.poll_is_trusted_id_ok (spF + 0x410#64) rT.x0 a.identityStorePtr a.remoteAddrPtr
        (a.ctPtr + 0xc8#64) 1#8 dqIdPeers dqR dqCt dqFs entries chIdPeers rName rDev
        pm.identityKey (pa1 - mallocPhysCost 32) (sa1 - mallocSlotsCost 32)))
    hspF_al rfl (by dsimp [isTrustedIdentityPollSpec]; omega)
    (by dsimp only [isTrustedIdentityPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h410_al, h410_48, hid_80, hrn_len, hv_id, by omega, by omega⟩,
          emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rTP hcsTP => ?_
  dsimp only [isTrustedIdentityPollSpec]; sym_open_inv as ⟨paT, saT, hpaT, hsaT⟩
  have htr_sub : ∀ {pc : BitVec 64} {P R : SepProp} {f : Option IdentityKey → Bool},
      (P ⊢ PollReadyBoolResultOwn m.Block (spF + 0x410#64) (Option.map f (some peerOpt)) ∗ R) →
      f peerOpt = true →
      Reaches onExit pc (PollReadyBoolResultOwn m.Block (spF + 0x410#64) (some true) ∗ R) post →
      Reaches onExit pc P post := by
    intro pc P R f hperm hf hk
    exact Reaches.mono_pre (Entails.trans hperm (by rw [Option.map_some, hf]; exact Entails.rfl)) hk
  rw [hpeer]
  refine htr_sub (by sep_frame; exact Entails.rfl)
    (by cases peerOpt with | none => rfl | some known => exact htrusted) ?_
  dsimp only [PollReadyBoolResultOwn]; sym_open_inv as ⟨tail39, _, htl39⟩
  have hsimdTP : SimdV10To15Eq rb0 rTP := simdV10To15Eq_step hsimdCTP hcsTP
  refine reaches_bupd_sub
    (boxedFut32Trust_to_raw m.Block rT.x0 a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) 1#8 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨htf_ne, htf_al, htf_lt⟩
  rw [regs_eq_of_fields rTP
    { rTP with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x26 := a.futPtr + 0x3a0#64, x27 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsTP.sp_eq) (h19 := hcsTP.x19_eq) (h20 := hcsTP.x20_eq) (h26 := hcsTP.x26_eq)
    (h27 := hcsTP.x27_eq) (h29 := hcsTP.x29_eq)]
  -- Step through cmn x24, #3 (not -3), loads from tail39, to drop of isTrustedFut
  sym_steps to 0x108; sym_bind_regs rPreTD
  refine b16_drop_fut_noop ctx b16Win057cAtom 0x57c rPreTD spF rem
    (pcEnd := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win057cAtom.id 0x57c).atomAddr
      b16Win057cAtom.id + 0x114#64)
    (by sep_frame; exact Entails.rfl)
    (fun [_] => by
      sym_branch hdz
      · sym_bind_regs rD0; refine Reaches.mono_pre ?_ (Reaches.refl _ _ _)
        refine Entails.trans ?_ (sepExists_intro _ rD0)
        exact pure_sepConj_intro_left cs_of_fields
          (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))
      · sym_steps; sym_step; sym_bind_regs rCD
        exact reaches_blr_call (rb := rCD) (cap := rem)
          (nextPc := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win057cAtom.id 0x57c).atomAddr
            b16Win057cAtom.id + 0x114#64)
          (AbiCallOk.mono_ctx (sepConj_elim_right _ _) d.noop_drop_ok)
          hspF_al rfl (by dsimp [noopRetSpec]; omega)
          (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl)
          fun rD1 hcsD1 => by
            refine Reaches.mono_pre ?_ (Reaches.refl _ _ _)
            refine Entails.trans ?_ (sepExists_intro _ rD1)
            exact pure_sepConj_intro_left (CalleeSavedPreserved.trans cs_of_fields hcsD1)
              (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _)))
    fun rTD hcsTD => ?_
  have hsimdTD : SimdV10To15Eq rb0 rTD := simdV10To15Eq_step (simdV10To15Eq_upd hsimdTP) hcsTD
  rw [regs_eq_of_fields rTD
    { rTD with
      sp := spF, x19 := a.futPtr, x21 := rT.x0,
      x22 := (1#8 : BitVec 8).zeroExtend 64, x24 := resultOkNeg2Word,
      x28 := pl.atomAddr isTrustedIdentityFutVtAtom.id, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsTD.sp_eq) (h19 := hcsTD.x19_eq) (h21 := hcsTD.x21_eq)
    (h22 := hcsTD.x22_eq) (h24 := hcsTD.x24_eq) (h28 := hcsTD.x28_eq) (h29 := hcsTD.x29_eq)]
  sym_steps
  sym_call (liftB16SymOk b16Win057cAtom 0x57c (d.dealloc_ok rT.x0 32 paT saT))
  sym_bind_regs rTF; have hcsTF := ‹CalleeSavedPreserved _ _›
  have hsimdTF : SimdV10To15Eq rb0 rTF := simdV10To15Eq_upd (simdV10To15Eq_step hsimdTD hcsTF)
  -- Split futPtr[0x340..0x390] into u64s so 0x06b4..0x06e8 loads are immediate
  have hre340 : (ptsTo (a.futPtr + 0x340#64) .full (leBytes64 a.remoteAddrPtr ++
        (leBytes64 a.localAddrPtr ++ (leBytes64 (a.futPtr + 0xe0#64) ++ leBytes64 a.identityStorePtr))) ∗
      ptsTo (a.futPtr + 0x360#64) .full (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++
        (leBytes64 a.preKeyStorePtr ++ (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++
        leBytes64 a.signedPreKeyStorePtr))) ∗
      ptsTo (a.futPtr + 0x380#64) .full (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++
        leBytes64 a.kyberPreKeyStorePtr)) =
      (ptsToU64 (a.futPtr + 0x340#64) .full a.remoteAddrPtr ∗
        ptsToU64 (a.futPtr + 0x348#64) .full a.localAddrPtr ∗
        ptsToU64 (a.futPtr + 0x350#64) .full (a.futPtr + 0xe0#64) ∗
        ptsToU64 (a.futPtr + 0x358#64) .full a.identityStorePtr ∗
        ptsToU64 (a.futPtr + 0x360#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
        ptsToU64 (a.futPtr + 0x368#64) .full a.preKeyStorePtr ∗
        ptsToU64 (a.futPtr + 0x370#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
        ptsToU64 (a.futPtr + 0x378#64) .full a.signedPreKeyStorePtr ∗
        ptsToU64 (a.futPtr + 0x380#64) .full (pl.atomAddr signedPreKeyStoreVtAtom.id) ∗
        ptsToU64 (a.futPtr + 0x388#64) .full a.kyberPreKeyStorePtr) := by
    have sp16 : ∀ (q x y : BitVec 64),
        ptsTo q .full (leBytes64 x ++ leBytes64 y) = (ptsToU64 q .full x ∗ ptsToU64 (q + 8#64) .full y) :=
      fun q x y => (ptsToU64_pair_eq q x y).symm
    have sp32 : ∀ (q w0 w1 w2 w3 : BitVec 64),
        ptsTo q .full (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ leBytes64 w3))) =
        (ptsToU64 q .full w0 ∗ ptsToU64 (q + 8#64) .full w1 ∗
          ptsToU64 (q + 16#64) .full w2 ∗ ptsToU64 (q + 24#64) .full w3) := fun q w0 w1 w2 w3 => by
      rw [← List.append_assoc, ptsTo_append (addr := q) (by simp),
        show (leBytes64 w0 ++ leBytes64 w1).length = 16 from rfl, sp16, sp16]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
    rw [sp32, sp32, sp16]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  simp only [b16_leBytes128_append64, List.append_assoc, b16_word128_leBytes64_4_16]
  sep_rw [Entails.of_eq hre340]
  have hsp98 : ptsTo (spF + 0x98#64) .full (leBytes64 (a.futPtr + 0x3a0#64) ++ leBytes64 a.pollSretPtr) =
      (ptsToU64 (spF + 0x98#64) .full (a.futPtr + 0x3a0#64) ∗
        ptsToU64 (spF + 0xa0#64) .full a.pollSretPtr) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      (ptsToU64_pair_eq (spF + 0x98#64) (a.futPtr + 0x3a0#64) a.pollSretPtr).symm
  sep_rw [Entails.of_eq hsp98]
  sym_steps; sym_bind_regs r838
  exit_b16_to ctx 0x0838#64
  -- Pack empty SessionRecordRawOwn at a.futPtr + 0xe0
  refine reaches_materialize_uninit (a.futPtr + 0x100#64) 336 (by sep_frame; exact Entails.rfl)
    fun t336 ht336 => ?_
  have hsr_empty : (ptsTo (a.futPtr + 0xe0#64) .full (leBytes64 0#64 ++ leBytes64 8#64) ∗
      ptsTo (a.futPtr + 0xf0#64) .full (leBytes128 (word128OfBytesLE
        (AtomSep.Pure.readSlice b16Cst16Off20Atom.bytes 0 16) 0)) ∗
      ptsTo (a.futPtr + 0x100#64) .full t336) ⊢
      SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none := by
    have hc20 : leBytes128 (word128OfBytesLE
        (AtomSep.Pure.readSlice b16Cst16Off20Atom.bytes 0 16) 0) =
        leBytes64 0#64 ++ leBytes64 vecNoneNicheWord := by decide
    rw [hc20, ← ptsToU64_pair_eq (a.futPtr + 0xe0#64), ← ptsToU64_pair_eq (a.futPtr + 0xf0#64)]
    unfold SessionRecordRawOwn RustVecVecU8Own OptSessionStructureOwn
    simp only [List.length_nil, BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp (by bv_omega : (a.futPtr + 0xe0#64).toNat + 368 ≤ 2 ^ 64), emp_sepConj]
    refine Entails.trans ?_ (sepConj_mono (sepExists_intro _ (0 : Nat)) (sepExists_intro _ t336))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ 8#64))
    simp only [↓reduceIte, sepConj_emp]
    rw [pure_eq_emp (⟨by bv_omega, Nat.le_refl 0, by decide, by decide, by decide, by decide, by decide⟩),
      emp_sepConj, pure_eq_emp (⟨by bv_omega, ht336⟩), emp_sepConj]
    sep_perm
  refine reaches_apply_sub hsr_empty (by sep_frame; exact Entails.rfl) ?_
  -- Forget spF + 0x410..0x440 back to uninit 16 + 32
  refine reaches_forget_u64 (spF + 0x410#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (spF + 0x418#64) _ (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x419#64) 39 htl39 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 8 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 9 39 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have h410_16_32 : ptsToUninit (spF + 0x410#64) 48 =
      (ptsToUninit (spF + 0x410#64) 16 ∗ ptsToUninit (spF + 0x420#64) 32) := by
    rw [split_uninit (spF + 0x410#64) 16 32 48, show (spF + 0x410#64) + 16#64 = spF + 0x420#64 by bv_omega]
  sep_rw [Entails.of_eq h410_16_32]
  -- Window 5: +0x0838..+0x089c
  refine reaches_with_b16Sub b16Win0838Atom 0x838 0 d.mdp_code d.no_veneers b16Win0838Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode8 hven8 => ?_
  have _ := hcode8; have hv34 := hven8 b16Win0838Atom.id 0x34; have hv54 := hven8 b16Win0838Atom.id 0x54
  have _ := hv34; have _ := hv54
  sym_steps
  sym_call (liftB16SymOk b16Win0838Atom 0x838
    (d.hp.public_key_serialize_ok (a.ctPtr + 0xa8#64) dqCt pm.baseKey paT saT))
  sym_bind_regs rSer; have hcsSer := ‹CalleeSavedPreserved _ _›
  have hsimdSer : SimdV10To15Eq rb0 rSer := simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdTF) hcsSer)
  dsimp only [BoxSliceRegsOwn]; sym_open_inv as ⟨hser_len, hser_ne, hser_lt, hser_x1⟩
  have hbk_len : pm.baseKey.serialize.length = 33 := by
    unfold CryptoGames.LibsignalSession.PublicKey.serialize; simp
  rw [hbk_len] at hser_len hser_lt hser_x1 ⊢
  simp only [show ¬(33 = 0) by decide, ↓reduceIte]
  rw [regs_eq_of_fields rSer { rSer with x1 := 33#64 } (h1 := hser_x1)]
  sym_steps
  have hver_lt : pm.messageVersion.toNat < 2 ^ 63 := by omega
  have hbk_lt63 : pm.baseKey.serialize.length < 2 ^ 63 := by rw [hbk_len]; decide
  have hbk_lt2 : rSer.x0.toNat + pm.baseKey.serialize.length ≤ 2 ^ 64 := by rw [hbk_len]; exact hser_lt
  have hbk_bv : (33#64 : BitVec 64) = BitVec.ofNat 64 pm.baseKey.serialize.length := by
    rw [hbk_len]
  sym_call (liftB16SymOk b16Win0838Atom 0x838
    (d.hp.session_record_promote_matching_ok (spF + 0x410#64) (a.futPtr + 0xe0#64) rSer.x0 .full
      [] none pm.messageVersion.toNat pm.baseKey.serialize
      (paT - mallocPhysCost 33) (saT - mallocSlotsCost 33)))
  sym_bind_regs rPm; have hcsPm := ‹CalleeSavedPreserved _ _›
  have hsimdPm : SimdV10To15Eq rb0 rPm := simdV10To15Eq_upd (simdV10To15Eq_step hsimdSer hcsPm)
  sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩
  rw [hpm_eval]; dsimp only [PromoteMatchingResultOwn]; sym_open_inv as ⟨pad7PmRes, _, hpad7Res⟩
  sym_steps; sym_bind_regs r8f8
  exit_b16_to ctx 0x08f8#64
  -- Window 6: +0x08f8..+0x0900
  refine reaches_with_b16Sub b16Win08f8Atom 0x8f8 0 d.mdp_code d.no_veneers b16Win08f8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode8f _ => ?_
  have _ := hcode8f
  sym_steps; sym_bind_regs r9f0
  exit_b16_to ctx 0x09f0#64
  -- Window 7: +0x09f0..+0x0a14
  refine reaches_with_b16Sub b16Win09f0Atom 0x9f0 0 d.mdp_code d.no_veneers b16Win09f0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode9f hven9f => ?_
  have _ := hcode9f; have hv10 := hven9f b16Win09f0Atom.id 0x10; have _ := hv10
  refine reaches_forget_ptsTo_len rSer.x0 33 hbk_len (by sep_frame; exact Entails.rfl) ?_
  sym_steps
  sym_call (liftB16SymOk b16Win09f0Atom 0x9f0 (d.dealloc_ok rSer.x0 33 pa2 sa2))
  sym_bind_regs rDF; have hcsDF := ‹CalleeSavedPreserved _ _›
  have hsimdDF : SimdV10To15Eq rb0 rDF := simdV10To15Eq_upd (simdV10To15Eq_step hsimdPm hcsDF)
  sym_steps; sym_branch hbr_v3; swap
  · simp at hbr_v3; exfalso; apply hver_ne3; bv_omega
  sym_bind_regs r2
  exit_b16_to ctx 0x0ee0#64
  -- Repack PreKeySignalMessageOwn, CliAddressOwn, MdpArgsBlock, Bug16PpiEnv, stack
  refine reaches_apply_sub hrepack_pm (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (sepImp_mp_swap
    (CliAddressRef m.Block a.remoteAddrPtr dqR rName rDev ∗ ptsTo (a.remoteAddrPtr + 25#64) dqR pad7R)
    (CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev))
    (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq hargs70_sp.symm]
  -- Forget unused future slots into Bug16PpiEnv + uninit ranges
  refine reaches_forget_u64 (a.futPtr + 0x2d8#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (a.futPtr + 0x2e0#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (a.futPtr + 0x300#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (a.futPtr + 0x320#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_u64 (a.futPtr + 0x330#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x338#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2d8#64) 8 32 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2d8#64) 0x28 32 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2d8#64) 0x48 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2d8#64) 0x58 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x2d8#64) 0x60 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- Forget 0x348..0x398 (0x50 B)
  refine reaches_forget_u64 (a.futPtr + 0x348#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x350#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x358#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x360#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x368#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x370#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x378#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x380#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x388#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x390#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x348#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x348#64) 0x10 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x348#64) 0x18 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x348#64) 0x20 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x348#64) 0x28 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x348#64) 0x30 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x348#64) 0x38 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x348#64) 0x40 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x348#64) 0x48 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- Forget 0x3a8..0x408 (0x60 B), 0x438..0x478 (0x40 B), 0x498..0x501 (0x69 B)
  refine reaches_forget_u64 (a.futPtr + 0x3a8#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x3b0#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x3a8#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x3a8#64) 0x10 0x50 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x438#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x440#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x448#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x450#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x458#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x460#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x468#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x470#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x438#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x438#64) 0x10 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x438#64) 0x18 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x438#64) 0x20 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x438#64) 0x28 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x438#64) 0x30 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x438#64) 0x38 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x4a0#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x4a8#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x4b0#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x4b8#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x498#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x498#64) 0x10 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x498#64) 0x18 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x498#64) 0x20 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x498#64) 0x28 0x41 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- Forget stack temporaries [spF+0xb8..spF+0xca0]
  refine reaches_forget_u64 (spF + 0xb8#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xc0#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x410#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (spF + 0x418#64) _ (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x419#64) 7 hpad7Res (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xb8#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xb8#64) 0x10 0x348 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xb8#64) 0x358 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xb8#64) 0x360 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xb8#64) 0x361 7 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xb8#64) 0x368 32 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xb8#64) 0x388 0x860 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by dsimp only [Bug16PpiEnv, ptsToU8, ptsToU64, spF]; sep_perm)
    (hk pa2 sa2 r2 (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (simdV10To15Eq_upd hsimdDF))

/-! ## 4. Phase 1c: `get_signed_pre_key = Ok`, `KeyPair`, `get_kyber_pre_key` (`+0x0ee0 → +0x0970`) -/

set_option maxHeartbeats 400000 in
/-- Unaligned 64-byte `ourSpkKp` copy (`b16Win1364Atom` `+0x00..+0x70`: `spF + 0xac1` → `a.futPtr + 0x3a8`). -/
private theorem b16_copy_spk_1364 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp)
    [SepPersistent (CodeAtomLoaded b16Win1364Atom
      (shiftAtomPl pl bug16MdpClosureAtom.id b16Win1364Atom.id 0x1364) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) (rb0 r : MachineRegs) (spF : BitVec 64)
    (ourSpkKp : KeyPair)
    (ha : Bug16MdpArgsValid a) (_hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64)
    (hspF_al : spF.toNat % 16 = 0)
    (hr_sp : r.sp = spF) (hr_12 : r.x12 = spF + 0x960#64) (hr_19 : r.x19 = a.futPtr)
    (hr_28 : r.x28 = spF + 0xac0#64)
    (hsimd : SimdV10To15Eq rb0 r) :
    let plS := shiftAtomPl pl bug16MdpClosureAtom.id b16Win1364Atom.id 0x1364
    Reaches onExit (plS.atomAddr b16Win1364Atom.id)
      ((CodeAtomLoaded b16Win1364Atom plS ∗ ctx) ∗ regsOwn r ∗
        CurveKeyPairSerdeResultOwn m.Block (spF + 0xac0#64) .full (.ok ourSpkKp) ∗
        ptsToU64 (spF + 0x80#64) .full (a.futPtr + 0x3a8#64) ∗
        ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x502#64) ∗
        ptsToUninit (spF + 0x410#64) 8 ∗ ptsToUninit (spF + 0x418#64) 1 ∗
        ptsToUninit (spF + 0x960#64) 7 ∗ ptsToUninit (a.futPtr + 0x3a8#64) 64)
      (fun pc' => ⌜pc' = plS.atomAddr b16Win1364Atom.id + 0x70#64⌝ ∗
        ∃ₛ r', ⌜r'.sp = spF ∧ r'.x19 = a.futPtr ∧ r'.x20 = r.x20 ∧
          r'.x21 = a.futPtr + 0x3a8#64 ∧ r'.x22 = r.x22 ∧ r'.x23 = a.futPtr + 0x502#64 ∧
          r'.x25 = r.x25 ∧ r'.x26 = r.x26 ∧ r'.x27 = r.x27 ∧ r'.x28 = spF + 0xac0#64 ∧
          r'.x29 = r.x29 ∧ SimdV10To15Eq rb0 r'⌝ ∗
        (CodeAtomLoaded b16Win1364Atom plS ∗ ctx) ∗
        regsOwn r' ∗ KeyPairAt (a.futPtr + 0x3a8#64) .full ourSpkKp ∗
        ptsToU64 (spF + 0x80#64) .full (a.futPtr + 0x3a8#64) ∗
        ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x502#64) ∗
        ptsToUninit (spF + 0x410#64) 8 ∗ ptsToUninit (spF + 0x418#64) 1 ∗
        ptsToUninit (spF + 0x960#64) 7 ∗ ptsToUninit (spF + 0xac0#64) 72) := by
  dsimp only; have hfut_lt : a.futPtr.toNat + 0x7e8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have h3a8_sp : ptsToUninit (a.futPtr + 0x3a8#64) 64 =
      (ptsToUninit (a.futPtr + 0x3a8#64) 7 ∗ ptsToUninit (a.futPtr + 0x3af#64) 16 ∗
        ptsToUninit (a.futPtr + 0x3bf#64) 8 ∗ ptsToUninit (a.futPtr + 0x3c7#64) 8 ∗
        ptsToUninit (a.futPtr + 0x3cf#64) 16 ∗ ptsToUninit (a.futPtr + 0x3df#64) 8 ∗
        ptsToUninit (a.futPtr + 0x3e7#64) 1) := by
    rw [split_uninit (a.futPtr + 0x3a8#64) 7 57 64, show (a.futPtr + 0x3a8#64) + 7#64 = a.futPtr + 0x3af#64 by bv_omega,
      split_uninit (a.futPtr + 0x3af#64) 16 41 57, show (a.futPtr + 0x3af#64) + 16#64 = a.futPtr + 0x3bf#64 by bv_omega,
      split_uninit (a.futPtr + 0x3bf#64) 8 33 41, show (a.futPtr + 0x3bf#64) + 8#64 = a.futPtr + 0x3c7#64 by bv_omega,
      split_uninit (a.futPtr + 0x3c7#64) 8 25 33, show (a.futPtr + 0x3c7#64) + 8#64 = a.futPtr + 0x3cf#64 by bv_omega,
      split_uninit (a.futPtr + 0x3cf#64) 16 9 25, show (a.futPtr + 0x3cf#64) + 16#64 = a.futPtr + 0x3df#64 by bv_omega,
      split_uninit (a.futPtr + 0x3df#64) 8 1 9, show (a.futPtr + 0x3df#64) + 8#64 = a.futPtr + 0x3e7#64 by bv_omega]
  dsimp only [CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7K, _, hl7K⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, qMid0, wMid2, wMid3, qMid4, w55, a63, hsp_kp, hfold_kp⟩ :=
    split_kp_sret_1 (spF + 0xac0#64) (a.futPtr + 0x3a8#64) ourSpkKp (by bv_omega)
  refine reaches_apply_sub hsp_kp (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq h3a8_sp]
  refine reaches_materialize_uninit (spF + 0x960#64) 7 (by sep_frame; exact Entails.rfl) fun u7 hu7 => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  refine reaches_materialize_uninit (a.futPtr + 0x3a8#64) 7 (by sep_frame; exact Entails.rfl) fun d7 hd7 => ?_
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, rfl⟩ := obtain_bytes7 hd7
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields r
    { r with
      sp := spF, x12 := spF + 0x960#64, x19 := a.futPtr, x28 := spF + 0xac0#64 }
    (hsp := hr_sp) (h12 := hr_12) (h19 := hr_19) (h28 := hr_28)]
  sym_steps to 0x70
  simp only [AtomSep.Pure.readSlice, AtomSep.Pure.writeSlice, orr_wzr_trunc32, trunc8_zext64,
    leBytes32_word32_4, List.take, List.drop]
  refine reaches_apply_sub hfold_kp
    (by dsimp only [ptsToU8, ptsToU64, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rOut
  refine reaches_forget_ptsTo_len (spF + 0x410#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x418#64) 1 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x960#64) 7 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xac0#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xac8#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xad8#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xae0#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xae8#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xaf8#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xb00#64) 1 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xb01#64) 7 hl7K (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xac0#64) 8 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xac0#64) 24 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xac0#64) 32 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xac0#64) 40 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xac0#64) 56 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xac0#64) 64 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xac0#64) 65 7 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rOut)
  exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimd⟩
    (by dsimp only [ptsToU64]; sep_frame)

set_option maxHeartbeats 400000 in
/-- Part 1 of Phase 1c (`+0x0ee0 → +0x1364`): `get_signed_pre_key = Ok`,
`curve::KeyPair::from_public_and_private = Ok`, drops future and exits to `+0x1364`. -/
private theorem b16_phase1c1_get_spk_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp}
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 r2 : MachineRegs} {rem pa2 sa2 : Nat} {dqCt dqSpk dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {chSpk : DirChanges}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {spkRec : SignedPreKeyRecordStructure} {ourSpkKp : KeyPair}
    {post : BitVec 64 → SepProp}
    (ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : 304 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hpa2 : mallocPhysCost 16 + sops.spkPollPhys + mallocPhysCost 16 ≤ pa2)
    (hsa2 : mallocSlotsCost 16 + sops.spkPollSlots + mallocSlotsCost 16 ≤ sa2)
    (hv_spk : DirValidRead entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat))
    (hb_spk : SpkFileBounded entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat))
    (hspk_eval : evalGetSignedPreKey entries chSpk pm.signedPreKeyId = some spkRec)
    (hspk_kp : curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .ok ourSpkKp)
    (hsp : r2.sp = rb0.sp - 0xd10#64) (hx8 : r2.x8 = a.ctPtr) (hx19 : r2.x19 = a.futPtr)
    (hx20 : r2.x20 = a.pollSretPtr) (hx23 : r2.x23 = a.signedPreKeyStorePtr)
    (hx26 : r2.x26 = pl.atomAddr signedPreKeyStoreVtAtom.id) (hx27 : r2.x27 = a.cxPtr)
    (hx28 : r2.x28 = (rb0.sp - 0xd10#64) + 0xac0#64) (hx29 : r2.x29 = rb0.sp - 0x60#64)
    (hsimd2 : SimdV10To15Eq rb0 r2)
    (hk : ∀ paS saS capPub capPriv capSig (pubPtr privPtr sigPtr : BitVec 64) (r1364 : MachineRegs),
      pa2 - (mallocPhysCost 16 + sops.spkPollPhys) ≤ paS →
      sa2 - (mallocSlotsCost 16 + sops.spkPollSlots) ≤ saS →
      capPub < 2 ^ 63 → capPriv < 2 ^ 63 → capSig < 2 ^ 63 →
      pubPtr ≠ 0#64 → privPtr ≠ 0#64 → sigPtr ≠ 0#64 →
      r1364.sp = rb0.sp - 0xd10#64 → r1364.x12 = (rb0.sp - 0xd10#64) + 0x960#64 →
      r1364.x19 = a.futPtr → r1364.x20 = a.pollSretPtr →
      r1364.x22 = BitVec.ofNat 64 capPub → r1364.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64 →
      r1364.x26 = a.futPtr + 0x3a0#64 → r1364.x27 = a.cxPtr →
      r1364.x28 = (rb0.sp - 0xd10#64) + 0xac0#64 → r1364.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 r1364 →
      let spF := rb0.sp - 0xd10#64
      Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x1364#64)
        (ctx ∗ regsOwn r1364 ∗ StackBelow spF rem ∗
          ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x88 ∗
          Bug16PpiEnv pl a ∗
          ptsToUninit (a.futPtr + 0x3a8#64) 64 ∗
          ptsToUninit (a.futPtr + 0x3e8#64) 0x20 ∗
          ptsToUninit (a.futPtr + 0x498#64) 0x69 ∗
          ptsToU8 (a.futPtr + 0x501#64) .full 0#8 ∗
          ptsToU8 (a.futPtr + 0x502#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x503#64) 5 ∗
          ptsToUninit (a.futPtr + 0x508#64) 8 ∗
          ptsToUninit (a.futPtr + 0x510#64) 8 ∗
          ptsToUninit (a.futPtr + 0x518#64) 0x2d0 ∗
          ptsToUninit spF 0x58 ∗
          ptsToU64 (spF + 0x58#64) .full sigPtr ∗
          ptsToU64 (spF + 0x60#64) .full (BitVec.ofNat 64 spkRec.publicKey.length) ∗
          ptsToUninit (spF + 0x68#64) 16 ∗
          ptsToU64 (spF + 0x78#64) .full pubPtr ∗
          ptsToU64 (spF + 0x80#64) .full (a.futPtr + 0x3a8#64) ∗
          ptsToUninit (spF + 0x88#64) 0x10 ∗
          ptsToU64 (spF + 0x98#64) .full (BitVec.ofNat 64 capPriv) ∗
          ptsToU64 (spF + 0xa0#64) .full a.pollSretPtr ∗
          ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x502#64) ∗
          ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
          ptsToU64 (spF + 0xb8#64) .full (BitVec.ofNat 64 capSig) ∗
          ptsToU64 (spF + 0xc0#64) .full privPtr ∗
          ptsToUninit (spF + 0xc8#64) 0x348 ∗
          ptsToUninit (spF + 0x410#64) 8 ∗
          ptsToUninit (spF + 0x418#64) 1 ∗
          ptsToUninit (spF + 0x419#64) 79 ∗
          ptsToUninit (spF + 0x468#64) 0x4f8 ∗
          ptsToUninit (spF + 0x960#64) 7 ∗
          ptsToUninit (spF + 0x967#64) 0x159 ∗
          CurveKeyPairSerdeResultOwn m.Block (spF + 0xac0#64) .full (.ok ourSpkKp) ∗
          ptsToUninit (spF + 0xb08#64) 0x198 ∗
          OptBlockOwn m.Block pubPtr capPub ∗
          OptBlockOwn m.Block privPtr capPriv ∗
          OptBlockOwn m.Block sigPtr capSig ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          DirOwn m.Block a.signedPreKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap paS saS ∗ Frame) post) :
    let spF := rb0.sp - 0xd10#64
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x0ee0#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗
        ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x88 ∗
        Bug16PpiEnv pl a ∗
        ptsToUninit (a.futPtr + 0x3a8#64) 0x60 ∗
        ptsToUninit (a.futPtr + 0x498#64) 0x69 ∗
        ptsToU8 (a.futPtr + 0x501#64) .full 0#8 ∗
        ptsToU8 (a.futPtr + 0x502#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x503#64) 0x2e5 ∗
        ptsToUninit spF 0x80 ∗
        ptsToU64 (spF + 0x80#64) .full (a.futPtr + 0x3a8#64) ∗
        ptsToUninit (spF + 0x88#64) 0x10 ∗
        ptsToU64 (spF + 0x98#64) .full (a.futPtr + 0x3a0#64) ∗
        ptsToU64 (spF + 0xa0#64) .full a.pollSretPtr ∗
        ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x502#64) ∗
        ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
        ptsToUninit (spF + 0xb8#64) 0xbe8 ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.signedPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Frame) post := by
  dsimp only; let spF := rb0.sp - 0xd10#64
  have hfut_lt : a.futPtr.toNat + 0x7e8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h410_al : (spF + 0x410#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h410_88 : (spF + 0x410#64).toNat + 88 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hac0_72 : (spF + 0xac0#64).toNat + 72 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  have hrepack_pm : (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr
      dqCt pm.message innerAddrs ∗ OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
      RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
      OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
      PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
      IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
      ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
      ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
      ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
      ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
      PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
    unfold PreKeySignalMessageOwn
    refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
    rw [pure_eq_emp ⟨hct_248, hpad7Pm⟩, emp_sepConj]; exact Entails.rfl
  -- Split future & stack regions
  have hf3a8_sp : ptsToUninit (a.futPtr + 0x3a8#64) 0x60 =
      (ptsToUninit (a.futPtr + 0x3a8#64) 64 ∗ ptsToUninit (a.futPtr + 0x3e8#64) 0x20) := by
    rw [split_uninit (a.futPtr + 0x3a8#64) 64 0x20 0x60,
      show (a.futPtr + 0x3a8#64) + 64#64 = a.futPtr + 0x3e8#64 by bv_omega]
  have hf503_sp : ptsToUninit (a.futPtr + 0x503#64) 0x2e5 =
      (ptsToUninit (a.futPtr + 0x503#64) 5 ∗ ptsToUninit (a.futPtr + 0x508#64) 8 ∗
        ptsToUninit (a.futPtr + 0x510#64) 8 ∗ ptsToUninit (a.futPtr + 0x518#64) 0x2d0) := by
    rw [split_uninit (a.futPtr + 0x503#64) 5 0x2e0 0x2e5, show (a.futPtr + 0x503#64) + 5#64 = a.futPtr + 0x508#64 by bv_omega,
      split_uninit (a.futPtr + 0x508#64) 8 0x2d8 0x2e0, show (a.futPtr + 0x508#64) + 8#64 = a.futPtr + 0x510#64 by bv_omega,
      split_uninit (a.futPtr + 0x510#64) 8 0x2d0 0x2d8, show (a.futPtr + 0x510#64) + 8#64 = a.futPtr + 0x518#64 by bv_omega]
  have hsp0_sp : ptsToUninit spF 0x80 =
      (ptsToUninit spF 0x58 ∗ ptsToUninit (spF + 0x58#64) 16 ∗
        ptsToUninit (spF + 0x68#64) 16 ∗ ptsToUninit (spF + 0x78#64) 8) := by
    rw [split_uninit spF 0x58 0x28 0x80,
      split_uninit (spF + 0x58#64) 16 0x18 0x28, show (spF + 0x58#64) + 16#64 = spF + 0x68#64 by bv_omega,
      split_uninit (spF + 0x68#64) 16 8 0x18, show (spF + 0x68#64) + 16#64 = spF + 0x78#64 by bv_omega]
  have hspb8_sp : ptsToUninit (spF + 0xb8#64) 0xbe8 =
      (ptsToUninit (spF + 0xb8#64) 16 ∗ ptsToUninit (spF + 0xc8#64) 0x348 ∗
        ptsToUninit (spF + 0x410#64) 88 ∗ ptsToUninit (spF + 0x468#64) 0x4f8 ∗
        ptsToUninit (spF + 0x960#64) 7 ∗ ptsToUninit (spF + 0x967#64) 0x159 ∗
        ptsToUninit (spF + 0xac0#64) 72 ∗ ptsToUninit (spF + 0xb08#64) 0x198) := by
    rw [split_uninit (spF + 0xb8#64) 16 0xbd8 0xbe8, show (spF + 0xb8#64) + 16#64 = spF + 0xc8#64 by bv_omega,
      split_uninit (spF + 0xc8#64) 0x348 0x890 0xbd8, show (spF + 0xc8#64) + 0x348#64 = spF + 0x410#64 by bv_omega,
      split_uninit (spF + 0x410#64) 88 0x838 0x890, show (spF + 0x410#64) + 88#64 = spF + 0x468#64 by bv_omega,
      split_uninit (spF + 0x468#64) 0x4f8 0x340 0x838, show (spF + 0x468#64) + 0x4f8#64 = spF + 0x960#64 by bv_omega,
      split_uninit (spF + 0x960#64) 7 0x339 0x340, show (spF + 0x960#64) + 7#64 = spF + 0x967#64 by bv_omega,
      split_uninit (spF + 0x967#64) 0x159 0x1e0 0x339, show (spF + 0x967#64) + 0x159#64 = spF + 0xac0#64 by bv_omega,
      split_uninit (spF + 0xac0#64) 72 0x198 0x1e0, show (spF + 0xac0#64) + 72#64 = spF + 0xb08#64 by bv_omega]
  sep_rw [Entails.of_eq hf3a8_sp]; sep_rw [Entails.of_eq hf503_sp]
  sep_rw [Entails.of_eq hsp0_sp]; sep_rw [Entails.of_eq hspb8_sp]
  refine reaches_pers_extract d.vt_spk_get (hk := ?_)
  refine reaches_with_fut_vt d.vt_get_spk (hk := ?_)
  -- Window 8: +0x0ee0..+0x0fbc
  refine reaches_with_b16Sub b16Win0ee0Atom 0xee0 0 d.mdp_code d.no_veneers b16Win0ee0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcodeE hvenE => ?_
  have _ := hcodeE; have hva8 := hvenE b16Win0ee0Atom.id 0xa8; have hvc8 := hvenE b16Win0ee0Atom.id 0xc8
  have _ := hva8; have _ := hvc8
  rw [regs_eq_of_fields r2
    { r2 with
      sp := spF, x8 := a.ctPtr, x19 := a.futPtr,
      x20 := a.pollSretPtr, x23 := a.signedPreKeyStorePtr,
      x26 := pl.atomAddr signedPreKeyStoreVtAtom.id, x27 := a.cxPtr,
      x28 := spF + 0xac0#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hsp) (h8 := hx8) (h19 := hx19) (h20 := hx20) (h23 := hx23) (h26 := hx26)
    (h27 := hx27) (h28 := hx28) (h29 := hx29)]
  sym_steps to 0x0c; sym_step; sym_bind_regs rCallSpk
  have hsimdCS : SimdV10To15Eq rb0 rCallSpk := simdV10To15Eq_upd hsimd2
  refine reaches_blr_call (rb := rCallSpk) (cap := rem)
    (nextPc := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win0ee0Atom.id 0xee0).atomAddr
      b16Win0ee0Atom.id + 0x10#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (d.get_spk_ok a.signedPreKeyStorePtr pm.signedPreKeyId pa2 sa2))
    hspF_al rfl (by dsimp [getSignedPreKeySpec, boxed16IdTraitSpec]; omega)
    (by dsimp only [getSignedPreKeySpec, boxed16IdTraitSpec]
        rw [pure_eq_emp ⟨rfl, by simp [rCallSpk], by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rS hcsS => ?_
  dsimp only [getSignedPreKeySpec, boxed16IdTraitSpec]; sym_open_inv as ⟨hvt_s⟩
  have hsimdS : SimdV10To15Eq rb0 rS := simdV10To15Eq_step hsimdCS hcsS
  rw [regs_eq_of_fields rS
    { rS with
      sp := spF, x1 := pl.atomAddr getSignedPreKeyFutVtAtom.id,
      x19 := a.futPtr, x20 := a.pollSretPtr, x27 := a.cxPtr, x28 := spF + 0xac0#64,
      x29 := rb0.sp - 0x60#64 }
    (hsp := hcsS.sp_eq) (h1 := hvt_s) (h19 := hcsS.x19_eq) (h20 := hcsS.x20_eq)
    (h27 := hcsS.x27_eq) (h28 := hcsS.x28_eq) (h29 := hcsS.x29_eq)]
  sym_steps to 0x34; sym_step; sym_bind_regs rCallSP
  have hsimdCSP : SimdV10To15Eq rb0 rCallSP := simdV10To15Eq_upd hsimdS
  refine reaches_blr_call (rb := rCallSP) (cap := rem)
    (nextPc := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win0ee0Atom.id 0xee0).atomAddr
      b16Win0ee0Atom.id + 0x38#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (d.poll_get_spk_ok (spF + 0x410#64) rS.x0 a.signedPreKeyStorePtr pm.signedPreKeyId
        dqSpk dqFs entries chSpk (pa2 - mallocPhysCost 16) (sa2 - mallocSlotsCost 16)))
    hspF_al rfl (by dsimp [getSignedPreKeyPollSpec]; omega)
    (by dsimp only [getSignedPreKeyPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h410_al, h410_88, hv_spk, hb_spk, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rSP hcsSP => ?_
  dsimp only [getSignedPreKeyPollSpec]; sym_open_inv as ⟨paS, saS, hpaS, hsaS⟩
  rw [hspk_eval]; dsimp only [PollReadySignedPreKeyResultOwn, SignedPreKeyRecordStructureOwn]
  sym_open_inv as ⟨pad4Spk, _, hpad4Spk⟩
  have hsimdSP : SimdV10To15Eq rb0 rSP := simdV10To15Eq_step hsimdCSP hcsSP
  refine reaches_apply_sub (unpack_vecU8_full m.Block (spF + 0x410#64) spkRec.publicKey)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capPub, pubPtr, hpub_le, hcapPub63, hpub_ne, hpub_bnd⟩
  refine reaches_apply_sub (unpack_vecU8_full m.Block ((spF + 0x410#64) + 24#64) spkRec.privateKey)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capPriv, privPtr, hpriv_le, hcapPriv63, hpriv_ne, hpriv_bnd⟩
  refine reaches_apply_sub (unpack_vecU8_full m.Block ((spF + 0x410#64) + 48#64) spkRec.signature)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capSig, sigPtr, hsig_le, hcapSig63, hsig_ne, hsig_bnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_bupd_sub (boxedFut16Id_to_raw m.Block rS.x0 a.signedPreKeyStorePtr pm.signedPreKeyId 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hsf_ne, hsf_al, hsf_lt⟩
  have hcapPub_nn := cap64_not_niche hcapPub63
  refine reaches_forget_u64 (spF + 0x80#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x78#64) 8 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields rSP
    { rSP with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x21 := a.futPtr + 0x3a8#64, x23 := a.futPtr + 0x502#64, x25 := spF + 0x3a0#64,
      x26 := a.futPtr + 0x3a0#64, x27 := a.cxPtr, x28 := spF + 0xac0#64,
      x29 := rb0.sp - 0x60#64 }
    (hsp := hcsSP.sp_eq) (h19 := hcsSP.x19_eq) (h20 := hcsSP.x20_eq) (h21 := hcsSP.x21_eq)
    (h23 := hcsSP.x23_eq) (h25 := hcsSP.x25_eq) (h26 := hcsSP.x26_eq) (h27 := hcsSP.x27_eq)
    (h28 := hcsSP.x28_eq) (h29 := hcsSP.x29_eq)]
  have hpub_n2 : BitVec.ofNat 64 capPub + 2#64 ≠ 0#64 := by
    intro h; apply hcapPub_nn.1; dsimp only [resultOkNeg2Word]; bv_omega
  have hpub_n1 : BitVec.ofNat 64 capPub + 1#64 ≠ 0#64 := by
    intro h; apply hcapPub_nn.2; dsimp only [vecNoneNicheWord]; bv_omega
  sym_steps to 0x40; sym_branch hbrS2
  swap
  · exact False.elim (hpub_n2 (by simpa using hbrS2))
  sym_steps to 0x8c; sym_bind_regs rPreSD
  refine b16_drop_fut_noop ctx b16Win0ee0Atom 0xee0 rPreSD spF rem
    (pcEnd := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win0ee0Atom.id 0xee0).atomAddr
      b16Win0ee0Atom.id + 0x98#64)
    (by sep_frame; exact Entails.rfl)
    (fun [_] => by
      sym_branch hdz
      · sym_bind_regs rD0; refine Reaches.mono_pre ?_ (Reaches.refl _ _ _)
        refine Entails.trans ?_ (sepExists_intro _ rD0)
        exact pure_sepConj_intro_left cs_of_fields
          (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))
      · sym_steps; sym_step; sym_bind_regs rCD
        exact reaches_blr_call (rb := rCD) (cap := rem)
          (nextPc := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win0ee0Atom.id 0xee0).atomAddr
            b16Win0ee0Atom.id + 0x98#64)
          (AbiCallOk.mono_ctx (sepConj_elim_right _ _) d.noop_drop_ok)
          hspF_al rfl (by dsimp [noopRetSpec]; omega)
          (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl)
          fun rD1 hcsD1 => by
            refine Reaches.mono_pre ?_ (Reaches.refl _ _ _)
            refine Entails.trans ?_ (sepExists_intro _ rD1)
            exact pure_sepConj_intro_left (CalleeSavedPreserved.trans cs_of_fields hcsD1)
              (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _)))
    fun rSD hcsSD => ?_
  have hsimdSD : SimdV10To15Eq rb0 rSD := simdV10To15Eq_step (simdV10To15Eq_upd hsimdSP) hcsSD
  rw [regs_eq_of_fields rSD
    { rSD with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x21 := rS.x0, x22 := BitVec.ofNat 64 capPub, x23 := pl.atomAddr getSignedPreKeyFutVtAtom.id,
      x24 := BitVec.ofNat 64 spkRec.privateKey.length, x25 := spF + 0x3a0#64,
      x26 := a.futPtr + 0x3a0#64, x27 := a.cxPtr, x28 := spF + 0xac0#64,
      x29 := rb0.sp - 0x60#64 }
    (hsp := hcsSD.sp_eq) (h19 := hcsSD.x19_eq) (h20 := hcsSD.x20_eq) (h21 := hcsSD.x21_eq)
    (h22 := hcsSD.x22_eq) (h23 := hcsSD.x23_eq) (h24 := hcsSD.x24_eq) (h25 := hcsSD.x25_eq)
    (h26 := hcsSD.x26_eq) (h27 := hcsSD.x27_eq) (h28 := hcsSD.x28_eq) (h29 := hcsSD.x29_eq)]
  sym_steps
  sym_call (liftB16SymOk b16Win0ee0Atom 0xee0 (d.dealloc_ok rS.x0 16 paS saS))
  sym_bind_regs rSF; have hcsSF := ‹CalleeSavedPreserved _ _›
  have hsimdSF : SimdV10To15Eq rb0 rSF := simdV10To15Eq_upd (simdV10To15Eq_step hsimdSD hcsSF)
  -- Split stp pairs at spF+0x58, 0x78, 0xb8 so loads at +0x60, +0x78, +0xc0 match
  have hp58 : ptsTo (spF + 0x58#64) .full (leBytes64 sigPtr ++ leBytes64 (BitVec.ofNat 64 spkRec.publicKey.length)) =
      (ptsToU64 (spF + 0x58#64) .full sigPtr ∗ ptsToU64 (spF + 0x60#64) .full (BitVec.ofNat 64 spkRec.publicKey.length)) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      (ptsToU64_pair_eq (spF + 0x58#64) sigPtr (BitVec.ofNat 64 spkRec.publicKey.length)).symm
  have hp78 : ptsTo (spF + 0x78#64) .full (leBytes64 pubPtr ++ leBytes64 (a.futPtr + 0x3a8#64)) =
      (ptsToU64 (spF + 0x78#64) .full pubPtr ∗ ptsToU64 (spF + 0x80#64) .full (a.futPtr + 0x3a8#64)) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      (ptsToU64_pair_eq (spF + 0x78#64) pubPtr (a.futPtr + 0x3a8#64)).symm
  have hpb8 : ptsTo (spF + 0xb8#64) .full (leBytes64 (BitVec.ofNat 64 capSig) ++ leBytes64 privPtr) =
      (ptsToU64 (spF + 0xb8#64) .full (BitVec.ofNat 64 capSig) ∗ ptsToU64 (spF + 0xc0#64) .full privPtr) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      (ptsToU64_pair_eq (spF + 0xb8#64) (BitVec.ofNat 64 capSig) privPtr).symm
  sep_rw [Entails.of_eq hp58]; sep_rw [Entails.of_eq hp78]; sep_rw [Entails.of_eq hpb8]
  sym_steps; sym_branch hbrS1
  · exact False.elim (hpub_n1 (by simpa using hbrS1))
  sym_steps
  have hpub_lt63 : spkRec.publicKey.length < 2 ^ 63 := by omega
  have hpriv_lt63 : spkRec.privateKey.length < 2 ^ 63 := by omega
  have hpub_bnd' : pubPtr.toNat + spkRec.publicKey.length ≤ 2 ^ 64 := by omega
  have hpriv_bnd' : privPtr.toNat + spkRec.privateKey.length ≤ 2 ^ 64 := by omega
  sym_call (liftB16SymOk b16Win0ee0Atom 0xee0
    (d.hp.curve_kp_serde_ok (spF + 0xac0#64) pubPtr privPtr .full .full
      spkRec.publicKey spkRec.privateKey))
  sym_bind_regs rKp; have hcsKp := ‹CalleeSavedPreserved _ _›
  have hsimdKp : SimdV10To15Eq rb0 rKp := simdV10To15Eq_upd (simdV10To15Eq_step hsimdSF hcsKp)
  rw [hspk_kp]
  -- Peek leading tag byte 0#8 of CurveKeyPairSerdeResultOwn (.ok ourSpkKp)
  dsimp only [CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7Kp, _, hl7Kp⟩
  sym_steps; sym_bind_regs r1364
  exit_b16_to ctx 0x1364#64
  -- Re-wrap CurveKeyPairSerdeResultOwn, PreKeySignalMessageOwn, & forget spkRec stack/vec data
  have hre_kp : (ptsToU8 (spF + 0xac0#64) .full 0#8 ∗ KeyPairAt ((spF + 0xac0#64) + 1#64) .full ourSpkKp ∗
      ptsTo ((spF + 0xac0#64) + 65#64) .full pad7Kp) ⊢
      CurveKeyPairSerdeResultOwn m.Block (spF + 0xac0#64) .full (.ok ourSpkKp) := by
    unfold CurveKeyPairSerdeResultOwn
    refine Entails.trans ?_ (sepExists_intro _ pad7Kp)
    rw [pure_eq_emp ⟨hac0_72, hl7Kp⟩, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hre_kp (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hrepack_pm (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_vec_to_opt m.Block pubPtr spkRec.publicKey capPub hpub_le hpub_bnd
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_vec_to_opt m.Block privPtr spkRec.privateKey capPriv hpriv_le hpriv_bnd
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_vec_to_opt m.Block sigPtr spkRec.signature capSig hsig_le hsig_bnd
    (by sep_frame; exact Entails.rfl) ?_
  -- Forget spF + 0x410..0x468 back to uninit 8 + 1 + 79
  refine reaches_forget_u64 (spF + 0x410#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x418#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x420#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x428#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x430#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x438#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x440#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x448#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x450#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x458#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x460#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x464#64) 4 hpad4Spk (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x418#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x418#64) 16 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x418#64) 24 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x418#64) 32 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x418#64) 40 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x418#64) 48 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x418#64) 56 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x418#64) 64 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x418#64) 72 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x418#64) 76 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have h418_1_79 : ptsToUninit (spF + 0x418#64) 80 =
      (ptsToUninit (spF + 0x418#64) 1 ∗ ptsToUninit (spF + 0x419#64) 79) := by
    rw [split_uninit (spF + 0x418#64) 1 79 80, show (spF + 0x418#64) + 1#64 = spF + 0x419#64 by bv_omega]
  sep_rw [Entails.of_eq h418_1_79]
  refine reaches_forget_u64 (a.futPtr + 0x508#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x510#64) _ (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by dsimp only [ptsToU64, spF]; sep_perm)
    (hk paS saS capPub capPriv capSig pubPtr privPtr sigPtr r1364
      (by omega) (by omega) hcapPub63 hcapPriv63 hcapSig63 hpub_ne hpriv_ne hsig_ne
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdKp))

set_option maxHeartbeats 800000 in
/-- Steps `b16Win1364Atom` `+0x70..+0xac`: conditionally deallocates the 3 `spkRec` Vec buffers. -/
private theorem b16_dealloc_spk_3_13d4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx]
    [SepPersistent (CodeAtomLoaded b16Win1364Atom
      (shiftAtomPl pl bug16MdpClosureAtom.id b16Win1364Atom.id 0x1364) ∗ ctx)]
    (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre : SepProp}
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    (rb0 rD1P : MachineRegs) (spF pubPtr privPtr sigPtr : BitVec 64)
    (capPub capPriv capSig paS saS rem : Nat)
    (hspF_al : spF.toNat % 16 = 0) (hfree_rem : m.freeStackNeed ≤ rem)
    (hcapPub63 : capPub < 2 ^ 63) (hcapPriv63 : capPriv < 2 ^ 63) (hcapSig63 : capSig < 2 ^ 63)
    (hpub_ne : pubPtr ≠ 0#64) (hpriv_ne : privPtr ≠ 0#64) (hsig_ne : sigPtr ≠ 0#64)
    (hsp : rD1P.sp = spF) (h19 : rD1P.x19 = a.futPtr) (h20 : rD1P.x20 = a.pollSretPtr)
    (h21 : rD1P.x21 = a.futPtr + 0x3a8#64) (h22 : rD1P.x22 = BitVec.ofNat 64 capPub)
    (h23 : rD1P.x23 = a.futPtr + 0x502#64) (h25 : rD1P.x25 = spF + 0x3a0#64)
    (h26 : rD1P.x26 = a.futPtr + 0x3a0#64) (h27 : rD1P.x27 = a.cxPtr)
    (h28 : rD1P.x28 = spF + 0xac0#64) (h29 : rD1P.x29 = rb0.sp - 0x60#64)
    (hsimd : SimdV10To15Eq rb0 rD1P)
    (hven : ∀ id off, (shiftAtomPl pl bug16MdpClosureAtom.id b16Win1364Atom.id 0x1364).veneerAt id off = none) :
    let plS := shiftAtomPl pl bug16MdpClosureAtom.id b16Win1364Atom.id 0x1364
    Reaches onExit (plS.atomAddr b16Win1364Atom.id + 0x70#64)
      ((CodeAtomLoaded b16Win1364Atom plS ∗ ctx) ∗ regsOwn rD1P ∗ StackBelow spF rem ∗
        ptsToU64 (spF + 0x58#64) .full sigPtr ∗ ptsToU64 (spF + 0x78#64) .full pubPtr ∗
        ptsToU64 (spF + 0x98#64) .full (BitVec.ofNat 64 capPriv) ∗
        ptsToU64 (spF + 0xb8#64) .full (BitVec.ofNat 64 capSig) ∗
        ptsToU64 (spF + 0xc0#64) .full privPtr ∗
        OptBlockOwn m.Block pubPtr capPub ∗ OptBlockOwn m.Block privPtr capPriv ∗
        OptBlockOwn m.Block sigPtr capSig ∗ m.Heap paS saS)
      (fun pc' => ⌜pc' = plS.atomAddr b16Win1364Atom.id + 0xac#64⌝ ∗
        ∃ₛ rD3, ⌜rD3.sp = spF ∧ rD3.x19 = a.futPtr ∧ rD3.x20 = a.pollSretPtr ∧
          rD3.x21 = a.futPtr + 0x3a8#64 ∧ rD3.x23 = a.futPtr + 0x502#64 ∧
          rD3.x25 = spF + 0x3a0#64 ∧ rD3.x26 = a.futPtr + 0x3a0#64 ∧
          rD3.x27 = a.cxPtr ∧ rD3.x29 = rb0.sp - 0x60#64 ∧ SimdV10To15Eq rb0 rD3⌝ ∗
        (CodeAtomLoaded b16Win1364Atom plS ∗ ctx) ∗
        regsOwn rD3 ∗ StackBelow spF rem ∗
        ptsToU64 (spF + 0x58#64) .full sigPtr ∗ ptsToU64 (spF + 0x78#64) .full pubPtr ∗
        ptsToU64 (spF + 0x98#64) .full (BitVec.ofNat 64 capPriv) ∗
        ptsToU64 (spF + 0xb8#64) .full (BitVec.ofNat 64 capSig) ∗
        ptsToU64 (spF + 0xc0#64) .full privPtr ∗ m.Heap paS saS) := by
  dsimp only
  have hv80 := hven b16Win1364Atom.id 0x80; have hv94 := hven b16Win1364Atom.id 0x94
  have hva8 := hven b16Win1364Atom.id 0xa8; have _ := hv80; have _ := hv94; have _ := hva8
  rw [regs_eq_of_fields rD1P
    { rD1P with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x21 := a.futPtr + 0x3a8#64, x22 := BitVec.ofNat 64 capPub, x23 := a.futPtr + 0x502#64,
      x25 := spF + 0x3a0#64, x26 := a.futPtr + 0x3a0#64, x27 := a.cxPtr,
      x28 := spF + 0xac0#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hsp) (h19 := h19) (h20 := h20) (h21 := h21) (h22 := h22) (h23 := h23)
    (h25 := h25) (h26 := h26) (h27 := h27) (h28 := h28) (h29 := h29)]
  sym_bind_regs rD1P'
  refine b16_reaches_cond_dealloc_slot ctx b16Win1364Atom 0x1364 m rD1P' spF (spF + 0x78#64)
    pubPtr capPub paS saS rem
    (pcEnd := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win1364Atom.id 0x1364).atomAddr
      b16Win1364Atom.id + 0x84#64)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    (fun [_] => by b16_cond_dealloc d b16Win1364Atom 0x1364 capPub hcapPub63 pubPtr paS saS)
    fun rD1 hcsD1 => ?_
  have hsimdD1 : SimdV10To15Eq rb0 rD1 := simdV10To15Eq_step hsimd hcsD1
  rw [regs_eq_of_fields rD1
    { rD1 with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x21 := a.futPtr + 0x3a8#64, x23 := a.futPtr + 0x502#64, x25 := spF + 0x3a0#64,
      x26 := a.futPtr + 0x3a0#64, x27 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD1.sp_eq) (h19 := hcsD1.x19_eq) (h20 := hcsD1.x20_eq) (h21 := hcsD1.x21_eq)
    (h23 := hcsD1.x23_eq) (h25 := hcsD1.x25_eq) (h26 := hcsD1.x26_eq) (h27 := hcsD1.x27_eq)
    (h29 := hcsD1.x29_eq)]
  sym_steps to 0x88; sym_bind_regs rD2P
  refine b16_reaches_cond_dealloc_slot ctx b16Win1364Atom 0x1364 m rD2P spF (spF + 0xc0#64)
    privPtr capPriv paS saS rem
    (pcEnd := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win1364Atom.id 0x1364).atomAddr
      b16Win1364Atom.id + 0x98#64)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    (fun [_] => by b16_cond_dealloc d b16Win1364Atom 0x1364 capPriv hcapPriv63 privPtr paS saS)
    fun rD2 hcsD2 => ?_
  have hsimdD2 : SimdV10To15Eq rb0 rD2 := simdV10To15Eq_step (simdV10To15Eq_upd hsimdD1) hcsD2
  rw [regs_eq_of_fields rD2
    { rD2 with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x21 := a.futPtr + 0x3a8#64, x23 := a.futPtr + 0x502#64, x25 := spF + 0x3a0#64,
      x26 := a.futPtr + 0x3a0#64, x27 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsD2.sp_eq) (h19 := hcsD2.x19_eq) (h20 := hcsD2.x20_eq) (h21 := hcsD2.x21_eq)
    (h23 := hcsD2.x23_eq) (h25 := hcsD2.x25_eq) (h26 := hcsD2.x26_eq) (h27 := hcsD2.x27_eq)
    (h29 := hcsD2.x29_eq)]
  sym_steps to 0x9c; sym_bind_regs rD3P
  refine b16_reaches_cond_dealloc_slot ctx b16Win1364Atom 0x1364 m rD3P spF (spF + 0x58#64)
    sigPtr capSig paS saS rem
    (pcEnd := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win1364Atom.id 0x1364).atomAddr
      b16Win1364Atom.id + 0xac#64)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    (fun [_] => by b16_cond_dealloc d b16Win1364Atom 0x1364 capSig hcapSig63 sigPtr paS saS)
    fun rD3 hcsD3 => ?_
  have hsimdD3 : SimdV10To15Eq rb0 rD3 := simdV10To15Eq_step (simdV10To15Eq_upd hsimdD2) hcsD3
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rD3)
  exact pure_sepConj_intro_left
    ⟨hcsD3.sp_eq, hcsD3.x19_eq, hcsD3.x20_eq, hcsD3.x21_eq, hcsD3.x23_eq, hcsD3.x25_eq,
      hcsD3.x26_eq, hcsD3.x27_eq, hcsD3.x29_eq, hsimdD3⟩
    (by dsimp only [ptsToU64]; sep_frame)

set_option maxHeartbeats 800000 in
/-- Part 2 of Phase 1c (`+0x1364 → +0x0970`): copies `ourSpkKp`, frees 3 `spkRec` buffers,
and dispatches `get_kyber_pre_key`. -/
private theorem b16_phase1c2_copy_spk_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp}
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 r1364 : MachineRegs} {rem paS saS capPub capPriv capSig pubLen : Nat}
    {pubPtr privPtr sigPtr : BitVec 64} {dqCt dqSpk dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {chSpk : DirChanges}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {ourSpkKp : KeyPair} {kp : KyberPayload}
    {post : BitVec 64 → SepProp}
    (ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : 304 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hpaS : mallocPhysCost 16 ≤ paS) (hsaS : mallocSlotsCost 16 ≤ saS)
    (hcapPub63 : capPub < 2 ^ 63) (hcapPriv63 : capPriv < 2 ^ 63) (hcapSig63 : capSig < 2 ^ 63)
    (hpub_ne : pubPtr ≠ 0#64) (hpriv_ne : privPtr ≠ 0#64) (hsig_ne : sigPtr ≠ 0#64)
    (hkp : pm.kyberPayload = some kp)
    (hsp : r1364.sp = rb0.sp - 0xd10#64) (hx12 : r1364.x12 = (rb0.sp - 0xd10#64) + 0x960#64)
    (hx19 : r1364.x19 = a.futPtr) (hx20 : r1364.x20 = a.pollSretPtr)
    (hx22 : r1364.x22 = BitVec.ofNat 64 capPub)
    (hx25 : r1364.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64) (hx26 : r1364.x26 = a.futPtr + 0x3a0#64)
    (hx27 : r1364.x27 = a.cxPtr) (hx28 : r1364.x28 = (rb0.sp - 0xd10#64) + 0xac0#64)
    (hx29 : r1364.x29 = rb0.sp - 0x60#64) (hsimdKp : SimdV10To15Eq rb0 r1364)
    (hk : ∀ kpkFut pa3 sa3 (r3 : MachineRegs),
      paS - mallocPhysCost 16 ≤ pa3 → saS - mallocSlotsCost 16 ≤ sa3 →
      r3.sp = rb0.sp - 0xd10#64 → r3.x0 = kpkFut →
      r3.x1 = pl.atomAddr getKyberPreKeyFutVtAtom.id → r3.x19 = a.futPtr →
      r3.x20 = a.pollSretPtr → r3.x21 = a.futPtr + 0x3a8#64 →
      r3.x23 = a.futPtr + 0x502#64 → r3.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64 →
      r3.x26 = a.futPtr + 0x3a0#64 → r3.x27 = a.cxPtr →
      r3.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r3 →
      let spF := rb0.sp - 0xd10#64
      Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x0970#64)
        (ctx ∗ regsOwn r3 ∗ StackBelow spF rem ∗
          ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x88 ∗
          Bug16PpiEnv pl a ∗
          KeyPairAt (a.futPtr + 0x3a8#64) .full ourSpkKp ∗
          ptsToUninit (a.futPtr + 0x3e8#64) 0x20 ∗
          ptsToUninit (a.futPtr + 0x498#64) 0x69 ∗
          ptsToU8 (a.futPtr + 0x501#64) .full 0#8 ∗
          ptsToU8 (a.futPtr + 0x502#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x503#64) 5 ∗
          ptsToU64 (a.futPtr + 0x508#64) .full kpkFut ∗
          ptsToU64 (a.futPtr + 0x510#64) .full (pl.atomAddr getKyberPreKeyFutVtAtom.id) ∗
          ptsToUninit (a.futPtr + 0x518#64) 0x2d0 ∗
          BoxedFuture16IdOwn m.Block kpkFut a.kyberPreKeyStorePtr kp.preKeyId 0#8 ∗
          ptsToUninit spF 0x80 ∗
          ptsToU64 (spF + 0x80#64) .full (a.futPtr + 0x3a8#64) ∗
          ptsToUninit (spF + 0x88#64) 0x18 ∗
          ptsToU64 (spF + 0xa0#64) .full a.pollSretPtr ∗
          ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x502#64) ∗
          ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
          ptsToUninit (spF + 0xb8#64) 0xbe8 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          DirOwn m.Block a.signedPreKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa3 sa3 ∗ Frame) post) :
    let spF := rb0.sp - 0xd10#64
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x1364#64)
      (ctx ∗ regsOwn r1364 ∗ StackBelow spF rem ∗
        ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x88 ∗
        Bug16PpiEnv pl a ∗
        ptsToUninit (a.futPtr + 0x3a8#64) 64 ∗
        ptsToUninit (a.futPtr + 0x3e8#64) 0x20 ∗
        ptsToUninit (a.futPtr + 0x498#64) 0x69 ∗
        ptsToU8 (a.futPtr + 0x501#64) .full 0#8 ∗
        ptsToU8 (a.futPtr + 0x502#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x503#64) 5 ∗
        ptsToUninit (a.futPtr + 0x508#64) 8 ∗
        ptsToUninit (a.futPtr + 0x510#64) 8 ∗
        ptsToUninit (a.futPtr + 0x518#64) 0x2d0 ∗
        ptsToUninit spF 0x58 ∗
        ptsToU64 (spF + 0x58#64) .full sigPtr ∗
        ptsToU64 (spF + 0x60#64) .full (BitVec.ofNat 64 pubLen) ∗
        ptsToUninit (spF + 0x68#64) 16 ∗
        ptsToU64 (spF + 0x78#64) .full pubPtr ∗
        ptsToU64 (spF + 0x80#64) .full (a.futPtr + 0x3a8#64) ∗
        ptsToUninit (spF + 0x88#64) 0x10 ∗
        ptsToU64 (spF + 0x98#64) .full (BitVec.ofNat 64 capPriv) ∗
        ptsToU64 (spF + 0xa0#64) .full a.pollSretPtr ∗
        ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x502#64) ∗
        ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xb8#64) .full (BitVec.ofNat 64 capSig) ∗
        ptsToU64 (spF + 0xc0#64) .full privPtr ∗
        ptsToUninit (spF + 0xc8#64) 0x348 ∗
        ptsToUninit (spF + 0x410#64) 8 ∗
        ptsToUninit (spF + 0x418#64) 1 ∗
        ptsToUninit (spF + 0x419#64) 79 ∗
        ptsToUninit (spF + 0x468#64) 0x4f8 ∗
        ptsToUninit (spF + 0x960#64) 7 ∗
        ptsToUninit (spF + 0x967#64) 0x159 ∗
        CurveKeyPairSerdeResultOwn m.Block (spF + 0xac0#64) .full (.ok ourSpkKp) ∗
        ptsToUninit (spF + 0xb08#64) 0x198 ∗
        OptBlockOwn m.Block pubPtr capPub ∗
        OptBlockOwn m.Block privPtr capPriv ∗
        OptBlockOwn m.Block sigPtr capSig ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.signedPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap paS saS ∗ Frame) post := by
  dsimp only; let spF := rb0.sp - 0xd10#64
  have hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  have hspb8_sp : ptsToUninit (spF + 0xb8#64) 0xbe8 =
      (ptsToUninit (spF + 0xb8#64) 16 ∗ ptsToUninit (spF + 0xc8#64) 0x348 ∗
        ptsToUninit (spF + 0x410#64) 88 ∗ ptsToUninit (spF + 0x468#64) 0x4f8 ∗
        ptsToUninit (spF + 0x960#64) 7 ∗ ptsToUninit (spF + 0x967#64) 0x159 ∗
        ptsToUninit (spF + 0xac0#64) 72 ∗ ptsToUninit (spF + 0xb08#64) 0x198) := by
    rw [split_uninit (spF + 0xb8#64) 16 0xbd8 0xbe8, show (spF + 0xb8#64) + 16#64 = spF + 0xc8#64 by bv_omega,
      split_uninit (spF + 0xc8#64) 0x348 0x890 0xbd8, show (spF + 0xc8#64) + 0x348#64 = spF + 0x410#64 by bv_omega,
      split_uninit (spF + 0x410#64) 88 0x838 0x890, show (spF + 0x410#64) + 88#64 = spF + 0x468#64 by bv_omega,
      split_uninit (spF + 0x468#64) 0x4f8 0x340 0x838, show (spF + 0x468#64) + 0x4f8#64 = spF + 0x960#64 by bv_omega,
      split_uninit (spF + 0x960#64) 7 0x339 0x340, show (spF + 0x960#64) + 7#64 = spF + 0x967#64 by bv_omega,
      split_uninit (spF + 0x967#64) 0x159 0x1e0 0x339, show (spF + 0x967#64) + 0x159#64 = spF + 0xac0#64 by bv_omega,
      split_uninit (spF + 0xac0#64) 72 0x198 0x1e0, show (spF + 0xac0#64) + 72#64 = spF + 0xb08#64 by bv_omega]
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  have hrepack_pm : (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr
      dqCt pm.message innerAddrs ∗ OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
      RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
      OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
      PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
      IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
      ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
      ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
      ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
      ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
      PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
    unfold PreKeySignalMessageOwn
    refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
    rw [pure_eq_emp ⟨hct_248, hpad7Pm⟩, emp_sepConj]; exact Entails.rfl
  refine reaches_pers_extract d.vt_kpk_get (hk := ?_)
  -- Window 9: +0x1364..+0x143c
  refine reaches_with_b16Sub b16Win1364Atom 0x1364 0 d.mdp_code d.no_veneers b16Win1364Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode13 hven13 => ?_
  have _ := hcode13
  have hv80 := hven13 b16Win1364Atom.id 0x80; have hv94 := hven13 b16Win1364Atom.id 0x94
  have hva8 := hven13 b16Win1364Atom.id 0xa8
  have _ := hv80; have _ := hv94; have _ := hva8
  rw [BitVec.add_zero]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (b16_copy_spk_1364 ctx m a rb0 r1364 spF ourSpkKp ha hsp_lt hspF_al hsp
      hx12 hx19 hx28 hsimdKp)
    fun pc' => ?_
  sym_open_inv as ⟨rD1P, hpc', hspD1, h19D1, h20D1, h21D1, h22D1, h23D1, h25D1, h26D1, h27D1, h28D1, h29D1, hsimdD1P⟩
  rw [hpc']
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (b16_dealloc_spk_3_13d4 ctx m d a rb0 rD1P spF pubPtr privPtr sigPtr
      capPub capPriv capSig paS saS rem hspF_al hfree_rem hcapPub63 hcapPriv63 hcapSig63
      hpub_ne hpriv_ne hsig_ne
      hspD1 h19D1 (h20D1.trans hx20) h21D1 (h22D1.trans hx22) h23D1 (h25D1.trans hx25)
      (h26D1.trans hx26) (h27D1.trans hx27) h28D1 (h29D1.trans hx29) hsimdD1P hven13)
    fun pc' => ?_
  sym_open_inv as ⟨rD3, hpc3, hsp3, h19_3, h20_3, h21_3, h23_3, h25_3, h26_3, h27_3, h29_3, hsimdD3⟩
  rw [hpc3]
  rw [regs_eq_of_fields rD3
    { rD3 with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x21 := a.futPtr + 0x3a8#64, x23 := a.futPtr + 0x502#64, x25 := spF + 0x3a0#64,
      x26 := a.futPtr + 0x3a0#64, x27 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hsp3) (h19 := h19_3) (h20 := h20_3) (h21 := h21_3)
    (h23 := h23_3) (h25 := h25_3) (h26 := h26_3) (h27 := h27_3) (h29 := h29_3)]
  -- Unpack OptKyberPayloadOwn (some kp) & dispatch get_kyber_pre_key
  rw [hkp]; dsimp only [OptKyberPayloadOwn, Bug16PpiEnv]; sym_open_inv as ⟨pad4Kp, hkp24, hl4Kp⟩
  refine reaches_apply_sub (rustBoxSlice_ptr_lens m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨ctBoxPtr, hct_ne⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps; sym_branch hbr_kpz
  · exact False.elim (hct_ne (by simpa using hbr_kpz))
  · sym_steps to 0xc8; sym_step; sym_bind_regs rCallKpk
    have hsimdCK : SimdV10To15Eq rb0 rCallKpk := simdV10To15Eq_upd hsimdD3
    refine reaches_blr_call (rb := rCallKpk) (cap := rem)
      (nextPc := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win1364Atom.id 0x1364).atomAddr
        b16Win1364Atom.id + 0xcc#64)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
        (d.get_kpk_ok a.kyberPreKeyStorePtr kp.preKeyId paS saS))
      hspF_al rfl (by dsimp [getKyberPreKeySpec, boxed16IdTraitSpec]; omega)
      (by dsimp only [getKyberPreKeySpec, boxed16IdTraitSpec]
          rw [pure_eq_emp ⟨rfl, by simp [rCallKpk], by omega, by omega⟩, emp_sepConj]
          sep_frame; exact Entails.rfl)
      fun rK hcsK => ?_
    dsimp only [getKyberPreKeySpec, boxed16IdTraitSpec]; sym_open_inv as ⟨hvt_k⟩
    have hsimdK : SimdV10To15Eq rb0 rK := simdV10To15Eq_step hsimdCK hcsK
    rw [regs_eq_of_fields rK
      { rK with
        sp := spF, x1 := pl.atomAddr getKyberPreKeyFutVtAtom.id,
        x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x3a8#64,
        x23 := a.futPtr + 0x502#64, x25 := spF + 0x3a0#64, x26 := a.futPtr + 0x3a0#64,
        x27 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
      (hsp := hcsK.sp_eq) (h1 := hvt_k) (h19 := hcsK.x19_eq) (h20 := hcsK.x20_eq)
      (h21 := hcsK.x21_eq) (h23 := hcsK.x23_eq) (h25 := hcsK.x25_eq) (h26 := hcsK.x26_eq)
      (h27 := hcsK.x27_eq) (h29 := hcsK.x29_eq)]
    sym_steps; sym_bind_regs r3
    exit_b16_to ctx 0x0970#64
    -- Repack OptKyberPayloadOwn & PreKeySignalMessageOwn
    refine reaches_apply_sub (sepImp_mp_swap
      (ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr)
      (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext))
      (by sep_frame; exact Entails.rfl) ?_
    have hre_kpOpt : (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
        ptsToU32 (a.ctPtr + 0xa0#64) dqCt kp.preKeyId ∗ ptsTo (a.ctPtr + 0xa4#64) dqCt pad4Kp) ⊢
        OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload := by
      rw [hkp]; unfold OptKyberPayloadOwn; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine Entails.trans ?_ (sepExists_intro _ pad4Kp)
      rw [pure_eq_emp ⟨hkp24, hl4Kp⟩, emp_sepConj]; exact Entails.rfl
    refine reaches_apply_sub hre_kpOpt (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub hrepack_pm (by sep_frame; exact Entails.rfl) ?_
    -- Forget stack scratch slots back to clean layout
    refine reaches_forget_u64 (spF + 0x58#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x60#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x78#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x98#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x58 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x60 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x68 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 0x78 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x88#64) 0x10 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xb8#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x410#64) 8 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x410#64) 9 79 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sep_rw [Entails.of_eq hspb8_sp.symm]
    exact Reaches.mono_pre (by dsimp only [Bug16PpiEnv, ptsToU64, spF]; sep_perm)
      (hk rK.x0 (paS - mallocPhysCost 16) (saS - mallocSlotsCost 16) r3
        (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (simdV10To15Eq_upd hsimdK))

/-- Steps `+0x0ee0 → +0x0970`: `get_signed_pre_key = Ok`, `curve::KeyPair::from_public_and_private = Ok`,
copies `ourSpkKp` to `a.futPtr + 0x3a8`, frees `spkRec` buffers, and dispatches `get_kyber_pre_key`. -/
theorem b16_phase1c_get_spk_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp}
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 r2 : MachineRegs} {rem pa2 sa2 : Nat} {dqCt dqSpk dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {chSpk : DirChanges}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {spkRec : SignedPreKeyRecordStructure} {ourSpkKp : KeyPair} {kp : KyberPayload}
    {post : BitVec 64 → SepProp}
    (ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : 304 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hpa2 : mallocPhysCost 16 + sops.spkPollPhys + mallocPhysCost 16 ≤ pa2)
    (hsa2 : mallocSlotsCost 16 + sops.spkPollSlots + mallocSlotsCost 16 ≤ sa2)
    (hv_spk : DirValidRead entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat))
    (hb_spk : SpkFileBounded entries signedPreKeysDirBytes chSpk (decimalBytes pm.signedPreKeyId.toNat))
    (hspk_eval : evalGetSignedPreKey entries chSpk pm.signedPreKeyId = some spkRec)
    (hspk_kp : curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .ok ourSpkKp)
    (hkp : pm.kyberPayload = some kp)
    (hsp : r2.sp = rb0.sp - 0xd10#64) (hx8 : r2.x8 = a.ctPtr) (hx19 : r2.x19 = a.futPtr)
    (hx20 : r2.x20 = a.pollSretPtr) (hx23 : r2.x23 = a.signedPreKeyStorePtr)
    (hx26 : r2.x26 = pl.atomAddr signedPreKeyStoreVtAtom.id) (hx27 : r2.x27 = a.cxPtr)
    (hx28 : r2.x28 = (rb0.sp - 0xd10#64) + 0xac0#64) (hx29 : r2.x29 = rb0.sp - 0x60#64)
    (hsimd2 : SimdV10To15Eq rb0 r2)
    (hk : ∀ kpkFut pa3 sa3 (r3 : MachineRegs),
      pa2 - (mallocPhysCost 16 + sops.spkPollPhys + mallocPhysCost 16) ≤ pa3 →
      sa2 - (mallocSlotsCost 16 + sops.spkPollSlots + mallocSlotsCost 16) ≤ sa3 →
      r3.sp = rb0.sp - 0xd10#64 → r3.x0 = kpkFut →
      r3.x1 = pl.atomAddr getKyberPreKeyFutVtAtom.id → r3.x19 = a.futPtr →
      r3.x20 = a.pollSretPtr → r3.x21 = a.futPtr + 0x3a8#64 →
      r3.x23 = a.futPtr + 0x502#64 → r3.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64 →
      r3.x26 = a.futPtr + 0x3a0#64 → r3.x27 = a.cxPtr →
      r3.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r3 →
      let spF := rb0.sp - 0xd10#64
      Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x0970#64)
        (ctx ∗ regsOwn r3 ∗ StackBelow spF rem ∗
          ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x88 ∗
          Bug16PpiEnv pl a ∗
          KeyPairAt (a.futPtr + 0x3a8#64) .full ourSpkKp ∗
          ptsToUninit (a.futPtr + 0x3e8#64) 0x20 ∗
          ptsToUninit (a.futPtr + 0x498#64) 0x69 ∗
          ptsToU8 (a.futPtr + 0x501#64) .full 0#8 ∗
          ptsToU8 (a.futPtr + 0x502#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x503#64) 5 ∗
          ptsToU64 (a.futPtr + 0x508#64) .full kpkFut ∗
          ptsToU64 (a.futPtr + 0x510#64) .full (pl.atomAddr getKyberPreKeyFutVtAtom.id) ∗
          ptsToUninit (a.futPtr + 0x518#64) 0x2d0 ∗
          BoxedFuture16IdOwn m.Block kpkFut a.kyberPreKeyStorePtr kp.preKeyId 0#8 ∗
          ptsToUninit spF 0x80 ∗
          ptsToU64 (spF + 0x80#64) .full (a.futPtr + 0x3a8#64) ∗
          ptsToUninit (spF + 0x88#64) 0x18 ∗
          ptsToU64 (spF + 0xa0#64) .full a.pollSretPtr ∗
          ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x502#64) ∗
          ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
          ptsToUninit (spF + 0xb8#64) 0xbe8 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          DirOwn m.Block a.signedPreKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa3 sa3 ∗ Frame) post) :
    let spF := rb0.sp - 0xd10#64
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x0ee0#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗
        ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x88 ∗
        Bug16PpiEnv pl a ∗
        ptsToUninit (a.futPtr + 0x3a8#64) 0x60 ∗
        ptsToUninit (a.futPtr + 0x498#64) 0x69 ∗
        ptsToU8 (a.futPtr + 0x501#64) .full 0#8 ∗
        ptsToU8 (a.futPtr + 0x502#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x503#64) 0x2e5 ∗
        ptsToUninit spF 0x80 ∗
        ptsToU64 (spF + 0x80#64) .full (a.futPtr + 0x3a8#64) ∗
        ptsToUninit (spF + 0x88#64) 0x10 ∗
        ptsToU64 (spF + 0x98#64) .full (a.futPtr + 0x3a0#64) ∗
        ptsToU64 (spF + 0xa0#64) .full a.pollSretPtr ∗
        ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x502#64) ∗
        ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
        ptsToUninit (spF + 0xb8#64) 0xbe8 ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.signedPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Frame) post :=
  b16_phase1c1_get_spk_ok m d a ha hsp0 hf_le hrem hpa2 hsa2 hv_spk hb_spk hspk_eval hspk_kp
    hsp hx8 hx19 hx20 hx23 hx26 hx27 hx28 hx29 hsimd2
    fun paS saS capPub capPriv capSig pubPtr privPtr sigPtr r1364 hpaS hsaS hcp hcpr hcs
      hpn hprn hsn hsp' h12' h19' h20' h22' h25' h26' h27' h28' h29' hsimd' =>
    b16_phase1c2_copy_spk_ok m d a ha hsp0 hf_le hrem (by omega) (by omega) hcp hcpr hcs
      hpn hprn hsn hkp hsp' h12' h19' h20' h22' h25' h26' h27' h28' h29' hsimd'
      fun kpkFut pa3 sa3 r3 hpa3 hsa3 => hk kpkFut pa3 sa3 r3 (by omega) (by omega)

/-! ## 5. Phase 1d: `get_kyber_pre_key = Ok`, `KemKeyPair`, Dummy SPE, `pm.preKeyId = none` (`+0x0970 → +0x36e8`) -/

set_option maxHeartbeats 400000 in
/-- Steps `b16Win0be4Atom` `+0xf8..+0x15c`: allocates, initializes, and immediately drops the
eager 21-byte `"missing pq ciphertext"` `SignalProtocolError` (since `ctBoxPtr ≠ 0#64`). -/
private theorem b16_alloc_drop_dummy_spe_0cdc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx]
    [SepPersistent (CodeAtomLoaded b16Win0be4Atom
      (shiftAtomPl pl bug16MdpClosureAtom.id b16Win0be4Atom.id 0xbe4) ∗ ctx)]
    (m : MallocngIface onExit pl) {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre : SepProp}
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    (rb0 r : MachineRegs) (spF ctBoxPtr : BitVec 64) (dqCt : Dfrac) (pa sa rem : Nat)
    (ha : Bug16MdpArgsValid a) (hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64) (hspF_al : spF.toNat % 16 = 0)
    (hrem : 32 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hpa21 : mallocPhysCost 21 ≤ pa) (hsa21 : mallocSlotsCost 21 ≤ sa) (hct_ne : ctBoxPtr ≠ 0#64)
    (hr_sp : r.sp = spF) (hr_19 : r.x19 = a.futPtr) (hr_20 : r.x20 = a.pollSretPtr)
    (hr_23 : r.x23 = a.futPtr + 0x502#64) (hr_25 : r.x25 = spF + 0x3a0#64)
    (hr_26 : r.x26 = a.futPtr + 0x3a0#64) (hr_27 : r.x27 = a.cxPtr)
    (hr_29 : r.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 r) :
    let plS := shiftAtomPl pl bug16MdpClosureAtom.id b16Win0be4Atom.id 0xbe4
    Reaches onExit (plS.atomAddr b16Win0be4Atom.id + 0xf8#64)
      ((CodeAtomLoaded b16Win0be4Atom plS ∗ ctx) ∗ regsOwn r ∗ StackBelow spF rem ∗
        ptsToU64 (a.futPtr + 0x478#64) .full a.ctPtr ∗
        ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr ∗
        ptsToUninit (spF + 0x410#64) 48 ∗ m.Heap pa sa)
      (fun pc' => ⌜pc' = plS.atomAddr b16Win0be4Atom.id + 0x15c#64⌝ ∗
        ∃ₛ r', ⌜r'.sp = spF ∧ r'.x19 = a.futPtr ∧ r'.x20 = a.pollSretPtr ∧
          r'.x21 = a.ctPtr + 0x90#64 ∧ r'.x23 = a.futPtr + 0x502#64 ∧
          r'.x25 = spF + 0x3a0#64 ∧ r'.x26 = a.futPtr + 0x3a0#64 ∧ r'.x27 = a.cxPtr ∧
          r'.x29 = rb0.sp - 0x60#64 ∧ SimdV10To15Eq rb0 r'⌝ ∗
        regsOwn r' ∗ StackBelow spF rem ∗
        ptsToU64 (a.futPtr + 0x478#64) .full a.ctPtr ∗
        ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr ∗
        ptsToUninit (spF + 0x410#64) 48 ∗
        m.Heap (pa - mallocPhysCost 21) (sa - mallocSlotsCost 21)) := by
  dsimp only; let plS := shiftAtomPl pl bug16MdpClosureAtom.id b16Win0be4Atom.id 0xbe4
  have hfut_lt : a.futPtr.toNat + 0x7e8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hct_248 : a.ctPtr.toNat + 248 ≤ 2 ^ 64 := by dsimp only [Bug16MdpArgsValid] at ha; omega
  have h410_48 : (spF + 0x410#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have hro89 : CodeAtomLoaded b16Win0be4Atom plS ∗ ctx ⊢
      ptsTo (plS.atomAddr b16Lanon89Atom.id) .discarded b16Lanon89Atom.bytes := by
    rw [shiftAtomPl_atomAddr_ne pl bug16MdpClosureAtom.id b16Win0be4Atom.id b16Lanon89Atom.id 0xbe4 (by decide)]
    exact Entails.trans (sepConj_elim_right _ _)
      (Entails.trans d.lanon_89_ro (roDataAtomLoaded_noRelocs rfl (by decide)))
  have hroc30 : CodeAtomLoaded b16Win0be4Atom plS ∗ ctx ⊢
      ptsTo (plS.atomAddr b16Cst16Off30Atom.id) .discarded b16Cst16Off30Atom.bytes := by
    rw [shiftAtomPl_atomAddr_ne pl bug16MdpClosureAtom.id b16Win0be4Atom.id b16Cst16Off30Atom.id 0xbe4 (by decide)]
    exact Entails.trans (sepConj_elim_right _ _)
      (Entails.trans d.cst16_30_ro (roDataAtomLoaded_noRelocs rfl (by decide)))
  refine reaches_pers_extract hro89 (hk := ?_)
  refine reaches_pers_extract hroc30 (hk := ?_)
  have h410_sp : ptsToUninit (spF + 0x410#64) 48 =
      (ptsToUninit (spF + 0x410#64) 16 ∗ ptsToUninit (spF + 0x420#64) 8 ∗
        ptsToUninit (spF + 0x428#64) 8 ∗ ptsToUninit (spF + 0x430#64) 1 ∗
        ptsToUninit (spF + 0x431#64) 15) := by
    rw [split_uninit (spF + 0x410#64) 16 32 48, show (spF + 0x410#64) + 16#64 = spF + 0x420#64 by bv_omega,
      split_uninit (spF + 0x420#64) 8 24 32, show (spF + 0x420#64) + 8#64 = spF + 0x428#64 by bv_omega,
      split_uninit (spF + 0x428#64) 8 16 24, show (spF + 0x428#64) + 8#64 = spF + 0x430#64 by bv_omega,
      split_uninit (spF + 0x430#64) 1 15 16, show (spF + 0x430#64) + 1#64 = spF + 0x431#64 by bv_omega]
  sep_rw [Entails.of_eq h410_sp]
  refine reaches_materialize_uninit (spF + 0x431#64) 15 (by sep_frame; exact Entails.rfl) fun pad15 hl15 => ?_
  have hcode : CodeAtomLoaded b16Win0be4Atom plS ∗ ctx ⊢ CodeAtomLoaded b16Win0be4Atom plS :=
    sepConj_elim_left _ _
  have hv100 := shiftAtomPl_no_veneers (parentId := bug16MdpClosureAtom.id) (subId := b16Win0be4Atom.id)
    (startOff := 0xbe4) d.no_veneers b16Win0be4Atom.id 0x100
  have hv10c := shiftAtomPl_no_veneers (parentId := bug16MdpClosureAtom.id) (subId := b16Win0be4Atom.id)
    (startOff := 0xbe4) d.no_veneers b16Win0be4Atom.id 0x10c
  have hv158 := shiftAtomPl_no_veneers (parentId := bug16MdpClosureAtom.id) (subId := b16Win0be4Atom.id)
    (startOff := 0xbe4) d.no_veneers b16Win0be4Atom.id 0x158
  have _ := hcode; have _ := hv100; have _ := hv10c; have _ := hv158
  rw [regs_eq_of_fields r
    { r with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x23 := a.futPtr + 0x502#64, x25 := spF + 0x3a0#64, x26 := a.futPtr + 0x3a0#64,
      x27 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hr_sp) (h19 := hr_19) (h20 := hr_20) (h23 := hr_23) (h25 := hr_25)
    (h26 := hr_26) (h27 := hr_27) (h29 := hr_29)]
  have hshim_rem : 0 ≤ rem := Nat.zero_le _
  have halloc_rem : m.mallocStackNeed ≤ rem := by omega
  have hdrop_rem : 32 + m.freeStackNeed ≤ rem := by omega
  sym_steps; sym_call (liftB16SymOk b16Win0be4Atom 0xbe4 d.no_alloc_shim_ok)
  sym_bind_regs rSh; have hcsSh := ‹CalleeSavedPreserved _ _›
  have hsimdSh : SimdV10To15Eq rb0 rSh := simdV10To15Eq_upd (simdV10To15Eq_step hsimd hcsSh)
  sym_steps
  have hpure_alloc : 1 ≤ (BitVec.zeroExtend 64 21#32).toNat ∧
      (BitVec.zeroExtend 64 21#32).toNat ≤ MAX_MALLOC_REQ ∧
      (BitVec.zeroExtend 64 1#32).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 1#32).toNat ≤ (BitVec.zeroExtend 64 21#32).toNat ∧
      mallocPhysCost (BitVec.zeroExtend 64 21#32).toNat ≤ pa ∧
      mallocSlotsCost (BitVec.zeroExtend 64 21#32).toNat ≤ sa := by
    change 1 ≤ 21 ∧ 21 ≤ MAX_MALLOC_REQ ∧ 1 ≤ 16 ∧ 1 ≤ 21 ∧ mallocPhysCost 21 ≤ pa ∧ mallocSlotsCost 21 ≤ sa
    dsimp [MAX_MALLOC_REQ]; exact ⟨by omega, by omega, by omega, by omega, hpa21, hsa21⟩
  sym_call (liftB16SymOk b16Win0be4Atom 0xbe4 (d.alloc_ok pa sa))
  sym_bind_regs rAl; have hcsAl := ‹CalleeSavedPreserved _ _›
  have hsimdAl : SimdV10To15Eq rb0 rAl := simdV10To15Eq_upd (simdV10To15Eq_step hsimdSh hcsAl)
  have h21_eq : (BitVec.zeroExtend 64 (BitVec.truncate 32 21#64)).toNat = 21 := rfl
  rw [h21_eq]
  refine Reaches.assert_pure
    (φ := rAl.x0 ≠ 0#64 ∧ rAl.x0.toNat % 16 = 0 ∧ rAl.x0.toNat + 21 ≤ USER_VA_LIMIT ∧ rAl.x0.toNat + 21 ≤ 2 ^ 64)
    (by sep_cancel) fun ⟨hbuf_nz, _, _, hbuf_bnd⟩ => ?_
  sym_branch hbr_oom
  · exact False.elim (hbuf_nz (beq_iff_eq.mp hbr_oom))
  · refine reaches_materialize_uninit rAl.x0 21 (by sep_frame; exact Entails.rfl) fun u21 hu21 => ?_
    dsimp only [rAl] at hbuf_nz hbuf_bnd ⊢
    sym_steps to 0x13c
    have hw1_len : (AtomSep.Pure.writeSlice u21 0
        (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice b16Lanon89Atom.bytes 0 16) 0))).length = 21 := by
      rw [AtomSep.Pure.writeSlice_length (by simp [hu21]), hu21]
    have _ := hw1_len
    sym_steps to 0x150; sym_branch hbr_ctz
    · exact False.elim (hct_ne (by simpa using hbr_ctz))
    · sym_step; sym_bind_regs rPreDrop
      let str21 := AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice u21 0
          (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice b16Lanon89Atom.bytes 0 16) 0)))
        13 (leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice b16Lanon89Atom.bytes 13 8) 0))
      have hstr21 : str21.length = 21 := by
        dsimp only [str21]; rw [AtomSep.Pure.writeSlice_length (by simp [hw1_len]), hw1_len]
      have hc30_eq : leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice b16Cst16Off30Atom.bytes 0 16) 0) =
          leBytes64 (speTagBaseWord + 24#64) ++ leBytes64 21#64 := by decide
      have hspe_pack : (ptsTo ((spF + 0x3a0#64) + 112#64) .full
            (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice b16Cst16Off30Atom.bytes 0 16) 0)) ∗
          ptsTo (spF + 1056#64) .full (leBytes64 rAl.x0) ∗
          ptsTo (spF + 1064#64) .full (leBytes64 (BitVec.zeroExtend 64 21#32)) ∗
          ptsTo (spF + 1072#64) .full [BitVec.truncate 8 3#64] ∗
          ptsTo (spF + 0x431#64) .full pad15 ∗ ptsTo rAl.x0 .full str21 ∗ m.Block rAl.x0 21) ⊢
          SignalProtocolErrorAnyOwn m.Block (spF + 0x410#64) .full := by
        rw [hc30_eq, ← ptsToU64_pair_eq ((spF + 0x3a0#64) + 112#64) (speTagBaseWord + 24#64) 21#64]
        have ht16 : (ptsTo (spF + 1072#64) .full [3#8] ∗ ptsTo (spF + 0x431#64) .full pad15) =
            ptsTo ((spF + 0x410#64) + 32#64) .full (3#8 :: pad15) := by
          have hp := (ptsTo_append (addr := spF + 1072#64) (dq := .full) (bs1 := [3#8]) (bs2 := pad15)
            (by simp [hl15])).symm
          simpa only [List.singleton_append, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using hp
        have hvec := pack_rustVecU8Own_full_exact (block := m.Block) (hdrPtr := (spF + 0x410#64) + 8#64)
          (bufPtr := rAl.x0) (bs := str21)
          ⟨by bv_omega, Nat.le_refl _, by rw [hstr21]; decide, hbuf_nz, by rw [hstr21]; exact hbuf_bnd⟩
          (by rw [hstr21]; decide)
        rw [hstr21] at hvec
        dsimp only [SignalProtocolErrorAnyOwn]
        refine Entails.trans ?_ (sepExists_intro _ (.withString 24 str21 (3#8 :: pad15)))
        dsimp only [SignalProtocolErrorValOwn]
        rw [pure_eq_emp ⟨h410_48, by decide, by simp [hl15]⟩, emp_sepConj]
        dsimp only [ptsToU64] at hvec ⊢
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht16 hvec ⊢
        exact Entails.trans (by sep_rw [Entails.of_eq ht16]; sep_perm)
          (sepConj_mono_right _ (sepConj_mono_left _ hvec))
      refine reaches_apply_sub hspe_pack (by sep_frame; exact Entails.rfl) ?_
      sym_call (liftB16AtomOk b16Win0be4Atom 0xbe4
        (d.drop_spe_ok (spF + 0x410#64) (pa - mallocPhysCost 21) (sa - mallocSlotsCost 21)))
      sym_bind_regs rOut; have hcsOut := ‹CalleeSavedPreserved _ _›
      have hsimdOut : SimdV10To15Eq rb0 rOut :=
        simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdAl) hcsOut)
      refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
      refine Entails.trans ?_ (sepExists_intro _ rOut)
      exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimdOut⟩
        (Entails.trans (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))

set_option maxHeartbeats 800000 in
/-- Steps `+0x0970 → +0x36e8`: `poll_get_kyber_pre_key = Ok`, `kem::KeyPair::from_public_and_private = Ok`,
stores `KemKeyPairOwn` at `a.futPtr + 0x3e8`, frees `kpkRec` buffers, runs the eager dummy SPE
alloc+drop, stores `a.ctPtr + 0x90` at `a.futPtr + 0x498`, and branches on `pm.preKeyId = none` to `+0x36e8`. -/
theorem b16_phase1d_get_kpk_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp}
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre) (a : MdpFrontArgs)
    {rb0 r3 : MachineRegs} {rem pa3 sa3 : Nat} {kpkFut : BitVec 64}
    {dqCt dqOt dqLr dqFs : Dfrac} {entries : FsPath → Option FsEntry} {chOt chLr : DirChanges}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {ourSpkKp : KeyPair} {kp : KyberPayload}
    {kpkRec : SignedPreKeyRecordStructure} {kpkPub kpkSec : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (ha : Bug16MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3344 ≤ rb0.sp.toNat)
    (hrem : 64 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hpa3 : sops.kpkPollPhys + mallocPhysCost 1568 + mallocPhysCost 3168 + mallocPhysCost 21 ≤ pa3)
    (hsa3 : sops.kpkPollSlots + mallocSlotsCost 1568 + mallocSlotsCost 3168 + mallocSlotsCost 21 ≤ sa3)
    (hv_ot : DirValidRead entries oneTimeKyberDirBytes chOt (decimalBytes kp.preKeyId.toNat))
    (hv_lr : DirValidRead entries lastResortKyberDirBytes chLr (decimalBytes kp.preKeyId.toNat))
    (hb_ot : SpkFileBounded entries oneTimeKyberDirBytes chOt (decimalBytes kp.preKeyId.toNat))
    (hb_lr : SpkFileBounded entries lastResortKyberDirBytes chLr (decimalBytes kp.preKeyId.toNat))
    (hkpk_eval : evalGetKyberPreKey entries chOt chLr kp.preKeyId = some kpkRec)
    (hkpk_kem : kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec))
    (hkp : pm.kyberPayload = some kp) (hopk_none : pm.preKeyId = none)
    (hsp : r3.sp = rb0.sp - 0xd10#64) (hx0 : r3.x0 = kpkFut)
    (hx1 : r3.x1 = pl.atomAddr getKyberPreKeyFutVtAtom.id) (hx19 : r3.x19 = a.futPtr)
    (hx20 : r3.x20 = a.pollSretPtr) (hx21 : r3.x21 = a.futPtr + 0x3a8#64)
    (hx23 : r3.x23 = a.futPtr + 0x502#64) (hx25 : r3.x25 = (rb0.sp - 0xd10#64) + 0x3a0#64)
    (hx26 : r3.x26 = a.futPtr + 0x3a0#64) (hx27 : r3.x27 = a.cxPtr)
    (hx29 : r3.x29 = rb0.sp - 0x60#64) (hsimd3 : SimdV10To15Eq rb0 r3)
    (hk : ∀ pa4 sa4 (r4 : MachineRegs),
      pa3 - (sops.kpkPollPhys + mallocPhysCost 1568 + mallocPhysCost 3168 + mallocPhysCost 21) ≤ pa4 →
      sa3 - (sops.kpkPollSlots + mallocSlotsCost 1568 + mallocSlotsCost 3168 + mallocSlotsCost 21) ≤ sa4 →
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
          Bug16PpiEnv pl a ∗
          KeyPairAt (a.futPtr + 0x3a8#64) .full ourSpkKp ∗
          KemKeyPairOwn m.Block (a.futPtr + 0x3e8#64) .full kpkPub kpkSec ∗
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
          DirOwn m.Block a.kyberPreKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqOt chOt ∗
          DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqLr chLr ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa4 sa4 ∗ Frame) post) :
    let spF := rb0.sp - 0xd10#64
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + 0x0970#64)
      (ctx ∗ regsOwn r3 ∗ StackBelow spF rem ∗
        ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x88 ∗
        Bug16PpiEnv pl a ∗
        KeyPairAt (a.futPtr + 0x3a8#64) .full ourSpkKp ∗
        ptsToUninit (a.futPtr + 0x3e8#64) 0x20 ∗
        ptsToUninit (a.futPtr + 0x498#64) 0x69 ∗
        ptsToU8 (a.futPtr + 0x501#64) .full 0#8 ∗
        ptsToU8 (a.futPtr + 0x502#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x503#64) 5 ∗
        ptsToU64 (a.futPtr + 0x508#64) .full kpkFut ∗
        ptsToU64 (a.futPtr + 0x510#64) .full (pl.atomAddr getKyberPreKeyFutVtAtom.id) ∗
        ptsToUninit (a.futPtr + 0x518#64) 0x2d0 ∗
        BoxedFuture16IdOwn m.Block kpkFut a.kyberPreKeyStorePtr kp.preKeyId 0#8 ∗
        ptsToUninit spF 0x80 ∗
        ptsToU64 (spF + 0x80#64) .full (a.futPtr + 0x3a8#64) ∗
        ptsToUninit (spF + 0x88#64) 0x18 ∗
        ptsToU64 (spF + 0xa0#64) .full a.pollSretPtr ∗
        ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x502#64) ∗
        ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
        ptsToUninit (spF + 0xb8#64) 0xbe8 ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.kyberPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqOt chOt ∗
        DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqLr chLr ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa3 sa3 ∗ Frame) post := by
  dsimp only; let spF := rb0.sp - 0xd10#64
  have hfut_lt : a.futPtr.toNat + 0x7e8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xca0 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h410_al : (spF + 0x410#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h410_88 : (spF + 0x410#64).toNat + 88 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hac0_48 : (spF + 0xac0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hkpk_80 : a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64 := by
    dsimp only [Bug16MdpArgsValid] at ha; omega
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  have hrepack_pm : (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr
      dqCt pm.message innerAddrs ∗ OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
      RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
      OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
      PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
      IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
      ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
      ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
      ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
      ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
      PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
    unfold PreKeySignalMessageOwn
    refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
    rw [pure_eq_emp ⟨hct_248, hpad7Pm⟩, emp_sepConj]; exact Entails.rfl
  -- Split future & stack regions
  have hf3e8_sp : ptsToUninit (a.futPtr + 0x3e8#64) 0x20 =
      (ptsToUninit (a.futPtr + 0x3e8#64) 8 ∗ ptsToUninit (a.futPtr + 0x3f0#64) 8 ∗
        ptsToUninit (a.futPtr + 0x3f8#64) 8 ∗ ptsToUninit (a.futPtr + 0x400#64) 8) := by
    rw [split_uninit (a.futPtr + 0x3e8#64) 8 24 0x20, show (a.futPtr + 0x3e8#64) + 8#64 = a.futPtr + 0x3f0#64 by bv_omega,
      split_uninit (a.futPtr + 0x3f0#64) 8 16 24, show (a.futPtr + 0x3f0#64) + 8#64 = a.futPtr + 0x3f8#64 by bv_omega,
      split_uninit (a.futPtr + 0x3f8#64) 8 8 16, show (a.futPtr + 0x3f8#64) + 8#64 = a.futPtr + 0x400#64 by bv_omega]
  have hf498_sp : ptsToUninit (a.futPtr + 0x498#64) 0x69 =
      (ptsToUninit (a.futPtr + 0x498#64) 8 ∗ ptsToUninit (a.futPtr + 0x4a0#64) 0x61) := by
    rw [split_uninit (a.futPtr + 0x498#64) 8 0x61 0x69, show (a.futPtr + 0x498#64) + 8#64 = a.futPtr + 0x4a0#64 by bv_omega]
  have hsp0_sp : ptsToUninit spF 0x80 =
      (ptsToUninit spF 0x58 ∗ ptsToUninit (spF + 0x58#64) 16 ∗ ptsToUninit (spF + 0x68#64) 0x18) := by
    rw [split_uninit spF 0x58 0x28 0x80,
      split_uninit (spF + 0x58#64) 16 0x18 0x28, show (spF + 0x58#64) + 16#64 = spF + 0x68#64 by bv_omega]
  have hsp88_sp : ptsToUninit (spF + 0x88#64) 0x18 =
      (ptsToUninit (spF + 0x88#64) 0x10 ∗ ptsToUninit (spF + 0x98#64) 8) := by
    rw [split_uninit (spF + 0x88#64) 0x10 8 0x18, show (spF + 0x88#64) + 0x10#64 = spF + 0x98#64 by bv_omega]
  have hspb8_sp : ptsToUninit (spF + 0xb8#64) 0xbe8 =
      (ptsToUninit (spF + 0xb8#64) 16 ∗ ptsToUninit (spF + 0xc8#64) 0x348 ∗
        ptsToUninit (spF + 0x410#64) 88 ∗ ptsToUninit (spF + 0x468#64) 0x658 ∗
        ptsToUninit (spF + 0xac0#64) 48 ∗ ptsToUninit (spF + 0xaf0#64) 0x1b0) := by
    rw [split_uninit (spF + 0xb8#64) 16 0xbd8 0xbe8, show (spF + 0xb8#64) + 16#64 = spF + 0xc8#64 by bv_omega,
      split_uninit (spF + 0xc8#64) 0x348 0x890 0xbd8, show (spF + 0xc8#64) + 0x348#64 = spF + 0x410#64 by bv_omega,
      split_uninit (spF + 0x410#64) 88 0x838 0x890, show (spF + 0x410#64) + 88#64 = spF + 0x468#64 by bv_omega,
      split_uninit (spF + 0x468#64) 0x658 0x1e0 0x838, show (spF + 0x468#64) + 0x658#64 = spF + 0xac0#64 by bv_omega,
      split_uninit (spF + 0xac0#64) 48 0x1b0 0x1e0, show (spF + 0xac0#64) + 48#64 = spF + 0xaf0#64 by bv_omega]
  sep_rw [Entails.of_eq hf3e8_sp]; sep_rw [Entails.of_eq hf498_sp]
  sep_rw [Entails.of_eq hsp0_sp]; sep_rw [Entails.of_eq hsp88_sp]; sep_rw [Entails.of_eq hspb8_sp]
  refine reaches_with_fut_vt d.vt_get_kpk (hk := ?_)
  -- Window 10: +0x0970..+0x098c
  refine reaches_with_b16Sub b16Win0970Atom 0x970 0 d.mdp_code d.no_veneers b16Win0970Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode9 _ => ?_
  have _ := hcode9
  rw [regs_eq_of_fields r3
    { r3 with
      sp := spF, x0 := kpkFut,
      x1 := pl.atomAddr getKyberPreKeyFutVtAtom.id, x19 := a.futPtr, x20 := a.pollSretPtr,
      x21 := a.futPtr + 0x3a8#64, x23 := a.futPtr + 0x502#64, x25 := spF + 0x3a0#64,
      x26 := a.futPtr + 0x3a0#64, x27 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hsp) (h0 := hx0) (h1 := hx1) (h19 := hx19) (h20 := hx20) (h21 := hx21)
    (h23 := hx23) (h25 := hx25) (h26 := hx26) (h27 := hx27) (h29 := hx29)]
  sym_steps to 0x0c; sym_step; sym_bind_regs rCallKP
  have hsimdCKP : SimdV10To15Eq rb0 rCallKP := simdV10To15Eq_upd hsimd3
  refine reaches_blr_call (rb := rCallKP) (cap := rem)
    (nextPc := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win0970Atom.id 0x970).atomAddr
      b16Win0970Atom.id + 0x10#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (d.poll_get_kpk_ok (spF + 0x410#64) kpkFut a.kyberPreKeyStorePtr kp.preKeyId
        dqOt dqLr dqFs entries chOt chLr pa3 sa3))
    hspF_al rfl (by dsimp [getKyberPreKeyPollSpec]; omega)
    (by dsimp only [getKyberPreKeyPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h410_al, h410_88, hkpk_80, hv_ot, hv_lr, hb_ot, hb_lr, by omega, by omega⟩,
          emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rKP hcsKP => ?_
  dsimp only [getKyberPreKeyPollSpec]; sym_open_inv as ⟨paK, saK, hpaK, hsaK⟩
  rw [hkpk_eval]; dsimp only [PollReadySignedPreKeyResultOwn, SignedPreKeyRecordStructureOwn]
  sym_open_inv as ⟨pad4Kpk, _, hpad4Kpk⟩
  have hsimdKP : SimdV10To15Eq rb0 rKP := simdV10To15Eq_step hsimdCKP hcsKP
  refine reaches_apply_sub (unpack_vecU8_full m.Block (spF + 0x410#64) kpkRec.publicKey)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capPub, pubPtr, hpub_le, hcapPub63, hpub_ne, hpub_bnd⟩
  refine reaches_apply_sub (unpack_vecU8_full m.Block ((spF + 0x410#64) + 24#64) kpkRec.privateKey)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capPriv, privPtr, hpriv_le, hcapPriv63, hpriv_ne, hpriv_bnd⟩
  refine reaches_apply_sub (unpack_vecU8_full m.Block ((spF + 0x410#64) + 48#64) kpkRec.signature)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capSig, sigPtr, hsig_le, hcapSig63, hsig_ne, hsig_bnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hcapPub_nn := cap64_not_niche hcapPub63
  have hpub_n2 : BitVec.ofNat 64 capPub + 2#64 ≠ 0#64 := by
    intro h; apply hcapPub_nn.1; dsimp only [resultOkNeg2Word]; bv_omega
  have hpub_n1 : BitVec.ofNat 64 capPub + 1#64 ≠ 0#64 := by
    intro h; apply hcapPub_nn.2; dsimp only [vecNoneNicheWord]; bv_omega
  rw [regs_eq_of_fields rKP
    { rKP with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x21 := a.futPtr + 0x3a8#64, x23 := a.futPtr + 0x502#64, x25 := spF + 0x3a0#64,
      x26 := a.futPtr + 0x3a0#64, x27 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsKP.sp_eq) (h19 := hcsKP.x19_eq) (h20 := hcsKP.x20_eq) (h21 := hcsKP.x21_eq)
    (h23 := hcsKP.x23_eq) (h25 := hcsKP.x25_eq) (h26 := hcsKP.x26_eq) (h27 := hcsKP.x27_eq)
    (h29 := hcsKP.x29_eq)]
  sym_steps; sym_branch hbrK2
  swap
  · exact False.elim (hpub_n2 (by simpa using hbrK2))
  sym_bind_regs rBe4
  exit_b16_to ctx 0x0be4#64
  refine reaches_with_fut_vt d.vt_get_kpk (hk := ?_)
  refine reaches_bupd_sub (boxedFut16Id_to_raw m.Block kpkFut a.kyberPreKeyStorePtr kp.preKeyId 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hkf_ne, hkf_al, hkf_lt⟩
  -- Window 11: +0x0be4..+0x0d5c
  refine reaches_with_b16Sub b16Win0be4Atom 0xbe4 0 d.mdp_code d.no_veneers b16Win0be4Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcodeB hvenB => ?_
  have _ := hcodeB
  have hv58 := hvenB b16Win0be4Atom.id 0x58; have hv80 := hvenB b16Win0be4Atom.id 0x80
  have hvc8 := hvenB b16Win0be4Atom.id 0xc8; have hve0 := hvenB b16Win0be4Atom.id 0xe0
  have hvf4 := hvenB b16Win0be4Atom.id 0xf4
  have _ := hv58; have _ := hv80; have _ := hvc8; have _ := hve0; have _ := hvf4
  sym_steps to 0x3c; sym_bind_regs rPreKD
  refine b16_drop_fut_noop ctx b16Win0be4Atom 0xbe4 rPreKD spF rem
    (pcEnd := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win0be4Atom.id 0xbe4).atomAddr
      b16Win0be4Atom.id + 0x48#64)
    (by sep_frame; exact Entails.rfl)
    (fun [_] => by
      sym_branch hdz
      · sym_bind_regs rD0; refine Reaches.mono_pre ?_ (Reaches.refl _ _ _)
        refine Entails.trans ?_ (sepExists_intro _ rD0)
        exact pure_sepConj_intro_left cs_of_fields
          (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))
      · sym_steps; sym_step; sym_bind_regs rCD
        exact reaches_blr_call (rb := rCD) (cap := rem)
          (nextPc := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win0be4Atom.id 0xbe4).atomAddr
            b16Win0be4Atom.id + 0x48#64)
          (AbiCallOk.mono_ctx (sepConj_elim_right _ _) d.noop_drop_ok)
          hspF_al rfl (by dsimp [noopRetSpec]; omega)
          (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl)
          fun rD1 hcsD1 => by
            refine Reaches.mono_pre ?_ (Reaches.refl _ _ _)
            refine Entails.trans ?_ (sepExists_intro _ rD1)
            exact pure_sepConj_intro_left (CalleeSavedPreserved.trans cs_of_fields hcsD1)
              (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _)))
    fun rKD hcsKD => ?_
  have hsimdKD : SimdV10To15Eq rb0 rKD :=
    simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_upd hsimdKP)) hcsKD
  rw [regs_eq_of_fields rKD
    { rKD with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x21 := kpkFut, x22 := BitVec.ofNat 64 capPub, x23 := pl.atomAddr getKyberPreKeyFutVtAtom.id,
      x24 := BitVec.ofNat 64 kpkRec.privateKey.length, x25 := spF + 0x3a0#64,
      x26 := a.futPtr + 0x3a0#64, x27 := a.cxPtr, x28 := BitVec.ofNat 64 kpkRec.publicKey.length,
      x29 := rb0.sp - 0x60#64 }
    (hsp := hcsKD.sp_eq) (h19 := hcsKD.x19_eq) (h20 := hcsKD.x20_eq) (h21 := hcsKD.x21_eq)
    (h22 := hcsKD.x22_eq) (h23 := hcsKD.x23_eq) (h24 := hcsKD.x24_eq) (h25 := hcsKD.x25_eq)
    (h26 := hcsKD.x26_eq) (h27 := hcsKD.x27_eq) (h28 := hcsKD.x28_eq) (h29 := hcsKD.x29_eq)]
  sym_steps
  sym_call (liftB16SymOk b16Win0be4Atom 0xbe4 (d.dealloc_ok kpkFut 16 paK saK))
  sym_bind_regs rKF; have hcsKF := ‹CalleeSavedPreserved _ _›
  have hsimdKF : SimdV10To15Eq rb0 rKF := simdV10To15Eq_upd (simdV10To15Eq_step hsimdKD hcsKF)
  have hp58 : ptsTo (spF + 0x58#64) .full (leBytes64 sigPtr ++ leBytes64 pubPtr) =
      (ptsToU64 (spF + 0x58#64) .full sigPtr ∗ ptsToU64 (spF + 0x60#64) .full pubPtr) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      (ptsToU64_pair_eq (spF + 0x58#64) sigPtr pubPtr).symm
  have hpb8 : ptsTo (spF + 0xb8#64) .full (leBytes64 (BitVec.ofNat 64 capSig) ++ leBytes64 privPtr) =
      (ptsToU64 (spF + 0xb8#64) .full (BitVec.ofNat 64 capSig) ∗ ptsToU64 (spF + 0xc0#64) .full privPtr) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      (ptsToU64_pair_eq (spF + 0xb8#64) (BitVec.ofNat 64 capSig) privPtr).symm
  sep_rw [Entails.of_eq hp58]; sep_rw [Entails.of_eq hpb8]
  sym_steps; sym_branch hbrK1
  · exact False.elim (hpub_n1 (by simpa using hbrK1))
  sym_steps
  have hpub_lt63 : kpkRec.publicKey.length < 2 ^ 63 := by omega
  have hpriv_lt63 : kpkRec.privateKey.length < 2 ^ 63 := by omega
  have hpub_bnd' : pubPtr.toNat + kpkRec.publicKey.length ≤ 2 ^ 64 := by omega
  have hpriv_bnd' : privPtr.toNat + kpkRec.privateKey.length ≤ 2 ^ 64 := by omega
  sym_call (liftB16SymOk b16Win0be4Atom 0xbe4
    (d.hp.kem_kp_serde_ok (spF + 0xac0#64) pubPtr privPtr .full .full
      kpkRec.publicKey kpkRec.privateKey paK saK))
  sym_bind_regs rKem; have hcsKem := ‹CalleeSavedPreserved _ _›
  have hsimdKem : SimdV10To15Eq rb0 rKem := simdV10To15Eq_upd (simdV10To15Eq_step hsimdKF hcsKem)
  rw [hkpk_kem, kemKeyPairHeapAfter_eq_some m paK saK hkpk_kem]
  set paK2 := paK - mallocPhysCost 1568 - mallocPhysCost 3168
  set saK2 := saK - mallocSlotsCost 1568 - mallocSlotsCost 3168
  dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.ResultNeg2AnyErrOwn, KemKeyPairOwn]
  sym_open_inv as ⟨tail8Kem, _, _, hl8Kem, _, hek_len, hdk_len⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have unpack_box : ∀ (p : BitVec 64) (bs : List (BitVec 8)), bs.length ≠ 0 →
      RustBoxSliceOwn m.Block p .full bs ⊢
      ∃ₛ bp, ⌜bp ≠ 0#64 ∧ bp.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full bp ∗ ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo bp .full bs ∗ m.Block bp bs.length := fun p bs hnz => by
    unfold RustBoxSliceOwn
    refine sepExists_elim fun bp => pure_sepConj_elim_left fun ⟨_, _, hne, hb⟩ => ?_
    simp only [hnz, ↓reduceIte]
    refine Entails.trans ?_ (sepExists_intro _ bp)
    rw [pure_eq_emp ⟨hne, hb⟩, emp_sepConj]; sep_perm
  refine reaches_apply_sub (unpack_box (spF + 0xac8#64) kpkPub (by omega))
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨ekPtr, hek_ne, hek_bnd⟩
  refine reaches_apply_sub (unpack_box (spF + 0xad8#64) kpkSec (by omega))
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨dkPtr, hdk_ne, hdk_bnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0xb8; sym_bind_regs rKD1P
  -- Repack KemKeyPairOwn at a.futPtr + 0x3e8
  have hkem_pack : (ptsToU64 (a.futPtr + 0x3e8#64) .full ekPtr ∗
      ptsToU64 (a.futPtr + 0x3f0#64) .full (BitVec.ofNat 64 kpkPub.length) ∗
      ptsToU64 (a.futPtr + 0x3f8#64) .full dkPtr ∗
      ptsToU64 (a.futPtr + 0x400#64) .full (BitVec.ofNat 64 kpkSec.length) ∗
      ptsTo ekPtr .full kpkPub ∗ m.Block ekPtr kpkPub.length ∗
      ptsTo dkPtr .full kpkSec ∗ m.Block dkPtr kpkSec.length) ⊢
      KemKeyPairOwn m.Block (a.futPtr + 0x3e8#64) .full kpkPub kpkSec := by
    unfold KemKeyPairOwn RustBoxSliceOwn
    simp only [BitVec.add_assoc, BitVec.reduceAdd, hek_len, hdk_len,
      OfNat.ofNat_ne_zero, ↓reduceIte]
    rw [pure_eq_emp ⟨by bv_omega, trivial, trivial⟩, emp_sepConj]
    refine Entails.trans ?_ (sepConj_mono (sepExists_intro _ ekPtr) (sepExists_intro _ dkPtr))
    rw [pure_eq_emp ⟨by bv_omega, by omega, hek_ne, by omega⟩, emp_sepConj,
      pure_eq_emp ⟨by bv_omega, by omega, hdk_ne, by omega⟩, emp_sepConj]
    sep_perm
  refine reaches_apply_sub hkem_pack (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  -- Forget kpkRec Vec data into OptBlockOwn and conditionally dealloc 3 buffers
  refine reaches_forget_vec_to_opt m.Block pubPtr kpkRec.publicKey capPub hpub_le hpub_bnd
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_vec_to_opt m.Block privPtr kpkRec.privateKey capPriv hpriv_le hpriv_bnd
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_vec_to_opt m.Block sigPtr kpkRec.signature capSig hsig_le hsig_bnd
    (by sep_frame; exact Entails.rfl) ?_
  refine b16_reaches_cond_dealloc_slot ctx b16Win0be4Atom 0xbe4 m rKD1P spF (spF + 0x60#64)
    pubPtr capPub paK2 saK2 rem
    (pcEnd := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win0be4Atom.id 0xbe4).atomAddr
      b16Win0be4Atom.id + 0xcc#64)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    (fun [_] => by b16_cond_dealloc d b16Win0be4Atom 0xbe4 capPub hcapPub63 pubPtr paK2 saK2)
    fun rKD1 hcsKD1 => ?_
  have hsimdKD1 : SimdV10To15Eq rb0 rKD1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimdKem) hcsKD1
  rw [regs_eq_of_fields rKD1
    { rKD1 with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x23 := a.futPtr + 0x502#64, x25 := spF + 0x3a0#64, x26 := a.futPtr + 0x3a0#64,
      x29 := rb0.sp - 0x60#64 }
    (hsp := hcsKD1.sp_eq) (h19 := hcsKD1.x19_eq) (h20 := hcsKD1.x20_eq)
    (h23 := hcsKD1.x23_eq) (h25 := hcsKD1.x25_eq) (h26 := hcsKD1.x26_eq) (h29 := hcsKD1.x29_eq)]
  -- Join spF+0xb0 & spF+0xb8 for ldp x27, x21, [sp, #0xb0]
  have hpb0 : (ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
      ptsToU64 (spF + 0xb8#64) .full (BitVec.ofNat 64 capSig)) =
      ptsTo (spF + 0xb0#64) .full (leBytes64 a.cxPtr ++ leBytes64 (BitVec.ofNat 64 capSig)) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      ptsToU64_pair_eq (spF + 0xb0#64) a.cxPtr (BitVec.ofNat 64 capSig)
  sep_rw [Entails.of_eq hpb0]
  sym_steps to 0xd4; sym_bind_regs rKD2P
  refine b16_reaches_cond_dealloc_slot ctx b16Win0be4Atom 0xbe4 m rKD2P spF (spF + 0xc0#64)
    privPtr capPriv paK2 saK2 rem
    (pcEnd := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win0be4Atom.id 0xbe4).atomAddr
      b16Win0be4Atom.id + 0xe4#64)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    (fun [_] => by b16_cond_dealloc d b16Win0be4Atom 0xbe4 capPriv hcapPriv63 privPtr paK2 saK2)
    fun rKD2 hcsKD2 => ?_
  have hsimdKD2 : SimdV10To15Eq rb0 rKD2 := simdV10To15Eq_step (simdV10To15Eq_upd hsimdKD1) hcsKD2
  rw [regs_eq_of_fields rKD2
    { rKD2 with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x21 := BitVec.ofNat 64 capSig, x23 := a.futPtr + 0x502#64, x25 := spF + 0x3a0#64,
      x26 := a.futPtr + 0x3a0#64, x27 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsKD2.sp_eq) (h19 := hcsKD2.x19_eq) (h20 := hcsKD2.x20_eq) (h21 := hcsKD2.x21_eq)
    (h23 := hcsKD2.x23_eq) (h25 := hcsKD2.x25_eq) (h26 := hcsKD2.x26_eq) (h27 := hcsKD2.x27_eq)
    (h29 := hcsKD2.x29_eq)]
  sym_bind_regs rKD2'
  refine b16_reaches_cond_dealloc_slot ctx b16Win0be4Atom 0xbe4 m rKD2' spF (spF + 0x58#64)
    sigPtr capSig paK2 saK2 rem
    (pcEnd := (shiftAtomPl pl bug16MdpClosureAtom.id b16Win0be4Atom.id 0xbe4).atomAddr
      b16Win0be4Atom.id + 0xf8#64)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
    (fun [_] => by b16_cond_dealloc d b16Win0be4Atom 0xbe4 capSig hcapSig63 sigPtr paK2 saK2)
    fun rKD3 hcsKD3 => ?_
  have hsimdKD3 : SimdV10To15Eq rb0 rKD3 := simdV10To15Eq_step hsimdKD2 hcsKD3
  -- Forget spF + 0x410..0x468 back to uninit 48 + 40
  refine reaches_forget_u64 (spF + 0x410#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x418#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x420#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x428#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x430#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x438#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x440#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x448#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x450#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x458#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x460#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x464#64) 4 hpad4Kpk (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 16 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 24 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 32 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 40 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x440#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x440#64) 16 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x440#64) 24 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x440#64) 32 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x440#64) 36 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- Expose ctBoxPtr & call b16_alloc_drop_dummy_spe_0cdc
  rw [hkp]; dsimp only [OptKyberPayloadOwn, Bug16PpiEnv]; sym_open_inv as ⟨pad4Kp, hkp24, hl4Kp⟩
  refine reaches_apply_sub (rustBoxSlice_ptr_lens m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨ctBoxPtr, hct_ne⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (b16_alloc_drop_dummy_spe_0cdc ctx m d a rb0 rKD3 spF ctBoxPtr dqCt paK2 saK2 rem
      ha hsp_lt hspF_al (by omega) (by omega) (by omega) hct_ne
      hcsKD3.sp_eq hcsKD3.x19_eq hcsKD3.x20_eq hcsKD3.x23_eq hcsKD3.x25_eq hcsKD3.x26_eq
      hcsKD3.x27_eq hcsKD3.x29_eq hsimdKD3)
    fun pc' => ?_
  sym_open_inv as ⟨rPost, hpc', hspP, h19P, h20P, h21P, h23P, h25P, h26P, h27P, h29P, hsimdPost⟩
  rw [hpc']
  -- Step +0x15c..+0x178: store a.ctPtr+0x90 at a.futPtr+0x498, read OptPreKeyIdAt = none, MAX_LOG = 0, branch to +0x36e8
  rw [hopk_none]; dsimp only [OptPreKeyIdAt]; sym_open_inv as ⟨opkPad4, _, hopkPad4⟩
  refine b16_reaches_with_maxLogSub b16Win0be4Atom 0xbe4 d.max_log_off (hk := ?_)
  rw [regs_eq_of_fields rPost
    { rPost with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
      x21 := a.ctPtr + 0x90#64, x23 := a.futPtr + 0x502#64, x25 := spF + 0x3a0#64,
      x26 := a.futPtr + 0x3a0#64, x27 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hspP) (h19 := h19P) (h20 := h20P) (h21 := h21P) (h23 := h23P) (h25 := h25P)
    (h26 := h26P) (h27 := h27P) (h29 := h29P)]
  -- Join [0#32, opkPad4] into 8 bytes for ldp w9, w21, [x8, #0x78]
  have hopk8 : (ptsToU32 (a.ctPtr + 0x78#64) dqCt 0#32 ∗ ptsTo ((a.ctPtr + 0x78#64) + 4#64) dqCt opkPad4) =
      ptsTo (a.ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ opkPad4) := by
    have h1 := (ptsTo_append (addr := a.ctPtr + 0x78#64) (dq := dqCt) (bs1 := leBytes32 0#32)
      (bs2 := opkPad4) (by simp [hopkPad4])).symm
    dsimp only [ptsToU32]; simpa only [show (leBytes32 0#32).length = 4 from rfl] using h1
  sep_rw [Entails.of_eq hopk8]
  sym_steps; sym_branch hbr_opk; swap
  · exfalso
    simp only [AtomSep.Pure.readSlice, List.drop_zero,
      List.take_of_length_le (by simp [hopkPad4] : (leBytes32 0#32 ++ opkPad4).length ≤ 8)] at hbr_opk
    have h1 := AtomSep.Pure.leBytes32_word32OfBytesLE (by simp : 0 + 4 ≤ (leBytes32 0#32 ++ opkPad4).length)
    rw [List.drop_zero, List.take_append_of_le_length (by simp),
      List.take_of_length_le (by simp)] at h1
    have h0 : word32OfBytesLE (leBytes32 0#32 ++ opkPad4) 0 = 0#32 := by
      simpa only [AtomSep.Pure.word32OfBytesLE_leBytes32] using
        congrArg (fun bs => word32OfBytesLE bs 0) h1
    rw [h0] at hbr_opk
    exact absurd hbr_opk (by decide)
  sym_bind_regs r4
  exit_b16_to ctx 0x36e8#64
  -- Repack OptPreKeyIdAt, OptKyberPayloadOwn, PreKeySignalMessageOwn
  sep_rw [Entails.of_eq hopk8.symm]
  have hre_opk : (ptsToU32 (a.ctPtr + 0x78#64) dqCt 0#32 ∗ ptsTo ((a.ctPtr + 0x78#64) + 4#64) dqCt opkPad4) ⊢
      OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId := by
    rw [hopk_none]; unfold OptPreKeyIdAt; refine Entails.trans ?_ (sepExists_intro _ opkPad4)
    rw [pure_eq_emp ⟨by bv_omega, hopkPad4⟩, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hre_opk (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (sepImp_mp_swap
    (ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr)
    (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext))
    (by sep_frame; exact Entails.rfl) ?_
  have hre_kpOpt : (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
      ptsToU32 (a.ctPtr + 0xa0#64) dqCt kp.preKeyId ∗ ptsTo (a.ctPtr + 0xa4#64) dqCt pad4Kp) ⊢
      OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload := by
    rw [hkp]; unfold OptKyberPayloadOwn; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans ?_ (sepExists_intro _ pad4Kp)
    rw [pure_eq_emp ⟨hkp24, hl4Kp⟩, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hre_kpOpt (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hrepack_pm (by sep_frame; exact Entails.rfl) ?_
  -- Forget future 0x508..0x518 and stack temporaries
  refine reaches_forget_u64 (a.futPtr + 0x508#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x510#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x503#64) 5 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x503#64) 13 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x503#64) 21 0x2d0 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq hpb0.symm]
  refine reaches_forget_u64 (spF + 0x58#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x60#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x98#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xac0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xac8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xad0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xad8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xae0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xae8#64) 8 hl8Kem (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x58 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x60 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x68 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x88#64) 0x10 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xb8#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x410#64) 48 40 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xac0#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xac0#64) 16 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xac0#64) 24 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xac0#64) 32 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xac0#64) 40 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq hspb8_sp.symm]
  exact Reaches.mono_pre (by dsimp only [Bug16PpiEnv, ptsToU8, ptsToU64, spF]; sep_perm)
    (hk (paK2 - mallocPhysCost 21) (saK2 - mallocSlotsCost 21) r4
      (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdPost))

end BugInjection.Proofs.Computational.Bug16.DecryptPrekey1
