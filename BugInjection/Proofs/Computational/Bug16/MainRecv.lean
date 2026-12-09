/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
public import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecParse7
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.MainExecMain4 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Bug16.StoreSession
public import BugInjection.Proofs.Computational.Bug16.DecryptPrekey0
public import BugInjection.Proofs.Computational.Bug16.DecryptPrekey3
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.Utf8Step
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.ParseConcat2
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresDropRec
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.MainRunReloc2
import LibsignalBinary.Proofs.Cli.MainRunReloc3
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves
import LibsignalBinary.Proofs.Cli.MainRunEpilogue1
import LibsignalBinary.Proofs.Cli.MainRunInit1
import LibsignalBinary.Proofs.Cli.MainRunInit2
import LibsignalBinary.Proofs.Cli.MainRunInit5
import LibsignalBinary.Proofs.Cli.MainRun1
import LibsignalBinary.Proofs.Cli.MainRunRecv1
import LibsignalBinary.Proofs.Cli.MainExecParse1
import LibsignalBinary.Proofs.Cli.MainExecParse2
import LibsignalBinary.Proofs.Cli.MainExecParse3
import LibsignalBinary.Proofs.Cli.MainExecParse
import LibsignalBinary.Proofs.Cli.MainExecCommit
import LibsignalBinary.Proofs.Cli.MainExecMain2a
import LibsignalBinary.Proofs.Cli.MainExecMain2
import LibsignalBinary.Proofs.Cli.MainExecMain3
import GeneratedLean.CliAtoms

/-!
# `Bug16` `libsignal_cli::run` & `main` `Call::Recv` Dirty-Session Error Path

Verifies the end-to-end `Call::Recv(alice)` `3#8 :: body` execution through clean
`libsignal_cli::run` (`cliRunAtom`) and clean `main` (`mainAtom`) calling the mutated
`bug16DecryptPrekeyAtom`: `store_session` eagerly writes `sessions/<alice>` to disk
(`fsEntries .full dirtyEntries`), `decrypt_prekey` returns `Err` (`PollReadyVecResultOwn none`),
`libsignal_cli::run` drops the in-memory `Stores` and returns `Err`, and `main` exits with
code `1`, empty `stdout`, and `fsEntries .full dirtyEntries` still committed on disk.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Bug16.MainRecv

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome bytesOfString)
open AtomSep (
  SepProp SepPersistent CalleeSavedPreserved Dfrac Qp Entails AbiSpec AbiCallOk
  Reaches ReachesAt MachineRegs regsOwn StackBelow emp ptsTo ptsToU8 ptsToU32
  ptsToU64 ptsToU128 ptsToUninit ptsTo_nil ptsTo_append ptsToUninit_add
  fdCredit fsEntries stdinStream stdoutStream cStringOfBytes emp_sepConj
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepConj_elim_right pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_intro sepExists_elim
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress IdentityKey PrivateKey KeyPair)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage KyberPayload)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (PrintableAsciiArg ArgvShapeOk ArgvFitsInitialStack)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (pksmParse)
open LibsignalBinary.Proofs.Runtime.Defs (
  utf8Validate FromUtf8ResultOwn fromUtf8Spec_frameX16 fromUtf8Spec_frameX30
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.Utf8Step (from_utf8_sym_ok)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word speTagBaseWord ProtoSessionData ProtoChainData
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsGlobalsOwn CoinsState)
open LibsignalBinary.Proofs.Cli.IoDefs (
  STDIN_CAP FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS IO_CALL_PHYS IO_CALL_SLOTS
  RustVecU8Buf readSavedFrame reaches_bupd_focus
)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Cli.ParseAlloc (reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  DIR_GET_PHYS DIR_GET_SLOTS DirValidRead dirGetOpt dirGetSpec_frameX16 dirGetSpec_frameX30
  sessionsDirBytes
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_bind_framed reaches_forget_ptsTo
  reaches_merge_uninit ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.StoresDropRec (
  dropGluePreKeySignalMessageSpec_frameX16 dropGluePreKeySignalMessageSpec_frameX30
  cli_drop_glue_pre_key_signal_message_atom_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_ne shiftAtomPl_no_veneers
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes parseCliAddress CliAddressOwn CliOptAddressOwn DirEntrySliceOwn DirOwn
  StoresState StoresOwn CliCallVal CliCallOwn CliRunResultOwn PreKeySignalMessageOwn
  PreKeySignalMessageOptOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (handshakeDecryptPrekeySym)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom
  signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (pksmTryFromSym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  pksmTryFromSpec pksmTryFromSpec_frameX16 pksmTryFromSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  DirChanges CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_storesDrop cliRunAtom
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  addressFileBytes optAllocSlotsCost_le_32 optAllocPhysCost_le_bound
  cliAddressSpec_frameX16 cliAddressSpec_frameX30 CliMainRunLeafDeps
  VecU8Tail rustVecU8Own_open_slice
)
open LibsignalBinary.Proofs.Cli.MainRunReloc2 (
  cliAddr_detach_qpair cliAddr_borrow_half reaches_cliAddr_unborrow_raw
  reaches_open_cliAddr_raw storesOwn_split7 storesOwn_unsplit7
)
open LibsignalBinary.Proofs.Cli.MainRunReloc3 (
  leBytes64_readSlice0 ptsTo_join_slice64 ptsTo_join_slice128
  pksmOwn_detach pksmOwn_reattach
)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (
  aligned_off_props pers_pair reaches_drop_ro readSlice_leBytes64_pair
)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (
  RunSimdSaved runSimdSaved_refl runSimdSaved_step RunSavedRegs AbiRetPost
  RawHeapBuf rawHeapBuf_zero reaches_raw_ne_zero reaches_vecTail_to_raw
)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (
  sp_off_props hrm_to_cli_run extract_ro_pts_bnd hrm_ro_54
  reaches_forget_u64 reaches_forget_u32 reaches_forget_u64_2 reaches_forget_u64_3
  liftRunSymOk liftRunAtomOk reaches_enter_cliRunSub
)
open LibsignalBinary.Proofs.Cli.MainRunInit2 (ptsToU64_eq_u32_pair le128_w128_le128)
open LibsignalBinary.Proofs.Cli.MainRunInit5 (reaches_exit_cliRunSub_bv)
open LibsignalBinary.Proofs.Cli.MainRun1 (
  cliRunSub0000Atom cliRunSub0000Atom_ok cliRunSub04b0Atom cliRunSub04b0Atom_ok
  cliAddressAllocLen_le_40 run_finish_2c84 repack_call_recv
)
open LibsignalBinary.Proofs.Cli.MainRunRecv1 (
  cliAddr_reattach_stp reaches_reclaim_call56
  run_recv_post_decrypt_0d94_at
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  coinsPathBytes mainStackNeed MainCalleeDeps MainSimdPreserved
)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (CliArgvCstrsOwn MainCstrBufOwn)
open LibsignalBinary.Proofs.Cli.MainExecParse2 (mainSimdPreserved_step)
open LibsignalBinary.Proofs.Cli.MainExecParse3 (mainStackRem spF_props)
open LibsignalBinary.Proofs.Cli.MainExecParse7 (ValidCliArgv)
open LibsignalBinary.Proofs.Cli.MainExecParse (main_parse_valid_ok)
open LibsignalBinary.Proofs.Cli.MainExecCommit (reaches_inspect_any reaches_ent1)
open LibsignalBinary.Proofs.Cli.MainExecMain2a (
  MAX_SEND_PLAINTEXT reaches_perm main_run_err_at_b28
)
open LibsignalBinary.Proofs.Cli.MainExecMain2 (spF_off_props)
open LibsignalBinary.Proofs.Cli.MainExecMain3 (
  validEffInput validWithinStdinCap validIsSend main_post_parse_to_7ac
)
open LibsignalBinary.Proofs.Cli.MainExecMain4 (cliMainSym mainCalleeDeps_mono_ctx)
open LibsignalBinary.Generated.Cli (
  mainAtom cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_003f00a79e91920624d59726495b7b90_53Atom
  lanon_003f00a79e91920624d59726495b7b90_54Atom
)
open BugInjection.Proofs.Computational.Bug16.StoreSession (bug16WriteEntries)
open BugInjection.Proofs.Computational.Bug16.DecryptPrekey0 (
  bug16DecryptPrekeyAtom Bug16MdpDeps
)
open BugInjection.Proofs.Computational.Bug16.DecryptPrekey3 (
  Bug16MdpWitnessHyps bug16MdpClosurePhys bug16MdpClosureSlots bug16MdpClosureStack
  bug16DecryptPrekeySpec bug16DecryptPrekeySpec_frameX16 bug16DecryptPrekeySpec_frameX30
  bug16_decrypt_prekey_ok
)

attribute [local irreducible] CliHwStorageInv

attribute [local simp]
  dirGetSpec_frameX16 dirGetSpec_frameX30
  fromUtf8Spec_frameX16 fromUtf8Spec_frameX30
  cliAddressSpec_frameX16 cliAddressSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  pksmTryFromSpec_frameX16 pksmTryFromSpec_frameX30
  dropGluePreKeySignalMessageSpec_frameX16 dropGluePreKeySignalMessageSpec_frameX30
  bug16DecryptPrekeySpec_frameX16 bug16DecryptPrekeySpec_frameX30
  readSlice_leBytes64_pair le128_w128_le128

/-! ## 1. Slice, Frame-Merge, & `PreKeySignalMessage` Relocation Helpers -/

private theorem pksmOwn_eq_drop (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (pm : PreKeySignalMessage) (ia : Option (List (BitVec 8))) :
    PreKeySignalMessageOwn block ptr .full pm ia =
      LibsignalBinary.Proofs.Cli.StoresDrop1.PreKeySignalMessageOwn block ptr .full pm ia := rfl

private theorem dirEntrySliceOwn_to_drop (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (dq : Dfrac) :
    ∀ es, DirEntrySliceOwn block basePtr dq es =
      LibsignalBinary.Proofs.Cli.StoresDrop1.DirEntrySliceOwn block basePtr dq es
  | [] => rfl
  | (_, _) :: rest => by
    dsimp only [DirEntrySliceOwn, LibsignalBinary.Proofs.Cli.StoresDrop1.DirEntrySliceOwn]
    rw [dirEntrySliceOwn_to_drop block (basePtr + 48#64) dq rest]

private theorem dirOwn_to_drop (block : BitVec 64 → Nat → SepProp)
    (ptr pathPtr : BitVec 64) (pathLen : Nat) (dq : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8))) :
    DirOwn block ptr pathPtr pathLen dq changed =
      LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn block ptr pathPtr pathLen dq changed := by
  unfold DirOwn LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn; congr 1; ext cap; congr 1; ext bufPtr
  by_cases hc : cap = 0 <;> simp [hc, dirEntrySliceOwn_to_drop]

private theorem readSlice0_8_word64 {bs : List (BitVec 8)} (h8 : 8 ≤ bs.length) :
    word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0 = word64OfBytesLE bs 0 := by
  have h1 := leBytes64_readSlice0 (bs := bs) (off := 0) (by omega)
  have h2 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  simpa only [AtomSep.Pure.word64OfBytesLE_leBytes64] using
    congrArg (fun xs => word64OfBytesLE xs 0) (h1.trans h2.symm)

private theorem readSlice_drop (bs : List (BitVec 8)) (d k m : Nat) :
    AtomSep.Pure.readSlice (bs.drop d) k m = AtomSep.Pure.readSlice bs (d + k) m := by
  unfold AtomSep.Pure.readSlice; rw [List.drop_drop]

private theorem reaches_merge_uninit2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (a b : BitVec 64) (m n : Nat)
    (h : m + n ≤ 2 ^ 64) (hb : a + BitVec.ofNat 64 m = b)
    (hperm : P ⊢ (ptsToUninit a m ∗ ptsToUninit b n) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit a (m + n) ∗ R) post) : Reaches onExit pc P post := by
  subst hb; exact reaches_merge_uninit a m n h hperm hk

local macro "forget_m" base:term:max ptr:term:max m:term:max n:term:max : tactic =>
  `(tactic| refine reaches_forget_ptsTo $ptr $n (by sep_frame; exact Entails.rfl) rfl
    (reaches_merge_uninit2 $base $ptr $m $n (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_))

local macro "merge_u" base:term:max m:term:max n:term:max : tactic =>
  `(tactic| refine reaches_merge_uninit $base $m $n (by decide) (by sep_frame; exact Entails.rfl) ?_)

@[local simp] private theorem word128_readSlice_pair0 (a b : BitVec 128) :
    word128OfBytesLE (AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 16) 0 = a := by
  have h : AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 16 = leBytes128 a := by
    unfold AtomSep.Pure.readSlice; dsimp only [List.drop]
    exact List.take_left' (AtomSep.length_leBytes128 a)
  rw [h, AtomSep.Pure.word128OfBytesLE_leBytes128]

@[local simp] private theorem word128_readSlice_pair16 (a b : BitVec 128) :
    word128OfBytesLE (AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 16 16) 0 = b := by
  have h : AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 16 16 = leBytes128 b := by
    unfold AtomSep.Pure.readSlice
    rw [List.drop_left' (AtomSep.length_leBytes128 a),
      List.take_of_length_le (Nat.le_of_eq (AtomSep.length_leBytes128 b))]
  rw [h, AtomSep.Pure.word128OfBytesLE_leBytes128]

private theorem join_copied_200 {dst : BitVec 64} {tl : List (BitVec 8)}
    (hdst : dst.toNat + 200 ≤ 2 ^ 64) (hlen : tl.length = 200) :
    (ptsToU64 dst .full (word64OfBytesLE (AtomSep.Pure.readSlice tl 0 8) 0) ∗
      ptsToU128 (dst + 0x08#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice tl 8 16) 0) ∗
      ptsToU128 (dst + 0x18#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice tl 24 16) 0) ∗
      ptsToU128 (dst + 0x28#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice tl 40 16) 0) ∗
      ptsToU128 (dst + 0x38#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice tl 56 16) 0) ∗
      ptsToU128 (dst + 0x48#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice tl 72 16) 0) ∗
      ptsToU128 (dst + 0x58#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice tl 88 16) 0) ∗
      ptsToU128 (dst + 0x68#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice tl 104 16) 0) ∗
      ptsToU128 (dst + 0x78#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice tl 120 16) 0) ∗
      ptsToU128 (dst + 0x88#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice tl 136 16) 0) ∗
      ptsToU128 (dst + 0x98#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice tl 152 16) 0) ∗
      ptsToU128 (dst + 0xa8#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice tl 168 16) 0) ∗
      ptsToU128 (dst + 0xb8#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice tl 184 16) 0)) =
      ptsTo dst .full tl := by
  have h0 : ptsToU64 dst .full (word64OfBytesLE (AtomSep.Pure.readSlice tl 0 8) 0) =
      ptsTo dst .full (tl.take 8) := by
    simpa [ptsTo_nil, emp_sepConj] using
      ptsTo_join_slice64 (dst := dst) (bs := tl) (off := 0) (by omega) (by omega)
  rw [h0]
  iterate 11
    (rw [← sepConj_assoc, ptsTo_join_slice128 (dst := dst) (bs := tl) (by omega) (by omega)]
     dsimp only [Nat.reduceAdd])
  rw [ptsTo_join_slice128 (dst := dst) (bs := tl) (off := 184) (by omega) (by omega),
    List.take_of_length_le (by omega)]

private theorem join_copied_248_pksm {dst : BitVec 64} {bs : List (BitVec 8)}
    (hdst : dst.toNat + 248 ≤ 2 ^ 64) (hlen : bs.length = 248) :
    (ptsToU64 dst .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0) ∗
      ptsToU64 (dst + 0x08#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 8 8) 0) ∗
      ptsToU128 (dst + 0x10#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 16 16) 0) ∗
      ptsToU128 (dst + 0x20#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 32 16) 0) ∗
      ptsToU128 (dst + 0x30#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 48 16) 0) ∗
      ptsToU128 (dst + 0x40#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 64 16) 0) ∗
      ptsToU128 (dst + 0x50#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 80 16) 0) ∗
      ptsToU128 (dst + 0x60#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 96 16) 0) ∗
      ptsToU128 (dst + 0x70#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 112 16) 0) ∗
      ptsToU128 (dst + 0x80#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 128 16) 0) ∗
      ptsToU128 (dst + 0x90#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 144 16) 0) ∗
      ptsToU128 (dst + 0xa0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 160 16) 0) ∗
      ptsToU128 (dst + 0xb0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 176 16) 0) ∗
      ptsToU128 (dst + 0xc0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 192 16) 0) ∗
      ptsToU128 (dst + 0xd0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 208 16) 0) ∗
      ptsToU128 (dst + 0xe0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 224 16) 0) ∗
      ptsToU64 (dst + 0xf0#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 240 8) 0)) =
      ptsTo dst .full bs := by
  have h0 : ptsToU64 dst .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0) =
      ptsTo dst .full (bs.take 8) := by
    simpa [ptsTo_nil, emp_sepConj] using
      ptsTo_join_slice64 (dst := dst) (bs := bs) (off := 0) (by omega) (by omega)
  rw [h0, ← sepConj_assoc,
    ptsTo_join_slice64 (dst := dst) (bs := bs) (off := 8) (by omega) (by omega)]
  dsimp only [Nat.reduceAdd]
  iterate 14
    (rw [← sepConj_assoc, ptsTo_join_slice128 (dst := dst) (bs := bs) (by omega) (by omega)]
     dsimp only [Nat.reduceAdd])
  rw [ptsTo_join_slice64 (dst := dst) (bs := bs) (off := 240) (by omega) (by omega),
    List.take_of_length_le (by omega)]

private theorem join_stackArgs_40 (spF a b c d e : BitVec 64) (_hsp40 : spF.toNat + 40 ≤ 2 ^ 64) :
    (ptsTo spF .full (leBytes64 a) ∗ ptsTo (spF + 8#64) .full (leBytes64 b ++ leBytes64 c) ∗
      ptsTo (spF + 0x18#64) .full (leBytes64 d ++ leBytes64 e)) =
      ptsTo spF .full
        (leBytes64 a ++ leBytes64 b ++ leBytes64 c ++ leBytes64 d ++ leBytes64 e) := by
  symm
  have h1 : spF + BitVec.ofNat 64 (leBytes64 a ++ leBytes64 b ++ leBytes64 c).length =
      spF + 0x18#64 := by simp only [List.length_append, AtomSep.length_leBytes64]
  have h2 : spF + BitVec.ofNat 64 (leBytes64 a).length = spF + 8#64 := by
    simp only [AtomSep.length_leBytes64]
  rw [show leBytes64 a ++ leBytes64 b ++ leBytes64 c ++ leBytes64 d ++ leBytes64 e =
        (leBytes64 a ++ leBytes64 b ++ leBytes64 c) ++ (leBytes64 d ++ leBytes64 e) by
        simp [List.append_assoc],
    ptsTo_append (addr := spF) (by simp only [List.length_append, AtomSep.length_leBytes64]; omega),
    h1,
    show leBytes64 a ++ leBytes64 b ++ leBytes64 c = leBytes64 a ++ (leBytes64 b ++ leBytes64 c) by
      simp [List.append_assoc],
    ptsTo_append (addr := spF) (by simp only [List.length_append, AtomSep.length_leBytes64]; omega),
    h2, sepConj_assoc]

private abbrev ScratchSlotsC1 (spF : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  let tl := bs.drop 48
  ptsTo (spF + 0x3f0#64) .full
    (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice tl 96 16) 0) ++
      leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice tl 112 16) 0)) ∗
  ptsTo (spF + 0x410#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice tl 128 16) 0)) ∗
  ptsTo (spF + 0x430#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice tl 160 16) 0)) ∗
  ptsTo (spF + 0x450#64) .full (leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice tl 192 8) 0)) ∗
  ptsTo (spF + 0x460#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice tl 16 16) 0)) ∗
  ptsTo (spF + 0x470#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice tl 32 16) 0)) ∗
  ptsTo (spF + 0x480#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice tl 48 16) 0)) ∗
  ptsTo (spF + 0x4a0#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 16 16) 0)) ∗
  ptsTo (spF + 0x4b0#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 32 16) 0)) ∗
  ptsTo (spF + 0x4c0#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice tl 0 16) 0))

private abbrev ScratchSlotsC2 (spF : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  let tl := bs.drop 48
  ptsTo (spF + 0x3e0#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice tl 80 16) 0)) ∗
  ptsTo (spF + 0x420#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice tl 144 16) 0)) ∗
  ptsTo (spF + 0x440#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice tl 176 16) 0)) ∗
  ptsTo (spF + 0x490#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice tl 64 16) 0))

private abbrev ScratchSlots3e0 (spF : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ScratchSlotsC1 spF bs ∗ ScratchSlotsC2 spF bs ∗ ptsToUninit (spF + 0x458#64) 8

private theorem reaches_reclaim_3e0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (spF : BitVec 64) (bs : List (BitVec 8))
    (hperm : P ⊢ ScratchSlots3e0 spF bs ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x3e0#64) 240 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [ScratchSlots3e0, ScratchSlotsC1, ScratchSlotsC2]
  refine reaches_forget_ptsTo (spF + 0x3e0#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (spF + 0x3f0#64) 32 (by sep_frame; exact Entails.rfl) (by simp)
    (reaches_merge_uninit2 (spF + 0x3e0#64) (spF + 0x3f0#64) 16 32 (by decide) (by bv_omega)
      (by sep_frame; exact Entails.rfl) ?_)
  forget_m (spF + 0x3e0#64) (spF + 0x410#64) 48 16
  forget_m (spF + 0x3e0#64) (spF + 0x420#64) 64 16
  forget_m (spF + 0x3e0#64) (spF + 0x430#64) 80 16
  forget_m (spF + 0x3e0#64) (spF + 0x440#64) 96 16
  forget_m (spF + 0x3e0#64) (spF + 0x450#64) 112 8
  refine reaches_merge_uninit2 (spF + 0x3e0#64) (spF + 0x458#64) 120 8 (by decide) (by bv_omega)
    (by sep_frame; exact Entails.rfl) ?_
  forget_m (spF + 0x3e0#64) (spF + 0x460#64) 128 16
  forget_m (spF + 0x3e0#64) (spF + 0x470#64) 144 16
  forget_m (spF + 0x3e0#64) (spF + 0x480#64) 160 16
  forget_m (spF + 0x3e0#64) (spF + 0x490#64) 176 16
  forget_m (spF + 0x3e0#64) (spF + 0x4a0#64) 192 16
  forget_m (spF + 0x3e0#64) (spF + 0x4b0#64) 208 16
  refine reaches_forget_ptsTo (spF + 0x4c0#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  exact reaches_merge_uninit2 (spF + 0x3e0#64) (spF + 0x4c0#64) 224 16 (by decide) (by bv_omega)
    (by sep_perm) hk

private def RecvFrameGap (spF : BitVec 64) : SepProp :=
  ptsToUninit (spF + 40#64) (0x1d0 - 40) ∗ ptsToUninit (spF + 0x1e0#64) 0x28 ∗
  ptsToUninit (spF + 0x240#64) 0x20 ∗ ptsToUninit (spF + 0x280#64) 0x20 ∗
  ptsToUninit (spF + 0x2c8#64) 0x58 ∗ ptsToUninit (spF + 0x350#64) 0x30 ∗
  ptsToUninit (spF + 0x390#64) 0x50 ∗ ptsToUninit (spF + 0x628#64) 0x1128 ∗
  ptsToUninit (spF + 0x1838#64) 0xb78 ∗ ptsToUninit (spF + 0x23e0#64) 1552

private theorem carve_recv_frame (spF : BitVec 64) :
    (ptsToUninit spF 0x1d0 ∗ ptsToUninit (spF + 0x1e0#64) (10736 - 0x1e0)) ⊢
      ptsToUninit spF 40 ∗ ptsToUninit (spF + 0x208#64) 24 ∗ ptsToUninit (spF + 0x220#64) 32 ∗
      ptsToUninit (spF + 0x260#64) 8 ∗ ptsToUninit (spF + 0x268#64) 8 ∗
      ptsToUninit (spF + 0x270#64) 16 ∗ ptsToUninit (spF + 0x2a0#64) 40 ∗
      ptsToUninit (spF + 0x320#64) 48 ∗ ptsToUninit (spF + 0x380#64) 16 ∗
      ptsToUninit (spF + 0x3e0#64) 240 ∗ ptsToUninit (spF + 0x4d0#64) 344 ∗
      ptsToUninit (spF + 0x1750#64) 232 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
      RecvFrameGap spF := by
  unfold RecvFrameGap
  rw [ptsToUninit_add (addr := spF) (m := 40) (n := 0x1d0 - 40) (by decide),
      ptsToUninit_add (addr := spF + 0x1e0#64) (m := 0x28) (n := 10736 - 0x208) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x208#64) (m := 24) (n := 10736 - 0x220) (by decide),
      ptsToUninit_add (m := 32) (n := 10736 - 0x240) (by decide),
      ptsToUninit_add (m := 0x20) (n := 10736 - 0x260) (by decide),
      ptsToUninit_add (m := 32) (n := 10736 - 0x280) (by decide),
      ptsToUninit_add (m := 0x20) (n := 10736 - 0x2a0) (by decide),
      ptsToUninit_add (m := 40) (n := 10736 - 0x2c8) (by decide),
      ptsToUninit_add (m := 0x58) (n := 10736 - 0x320) (by decide),
      ptsToUninit_add (m := 48) (n := 10736 - 0x350) (by decide),
      ptsToUninit_add (m := 0x30) (n := 10736 - 0x380) (by decide),
      ptsToUninit_add (m := 16) (n := 10736 - 0x390) (by decide),
      ptsToUninit_add (m := 0x50) (n := 10736 - 0x3e0) (by decide),
      ptsToUninit_add (m := 240) (n := 10736 - 0x4d0) (by decide),
      ptsToUninit_add (m := 344) (n := 10736 - 0x628) (by decide),
      ptsToUninit_add (m := 0x1128) (n := 10736 - 0x1750) (by decide),
      ptsToUninit_add (m := 232) (n := 10736 - 0x1838) (by decide),
      ptsToUninit_add (m := 0xb78) (n := 10736 - 0x23b0) (by decide),
      ptsToUninit_add (m := 48) (n := 1552) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x260#64) (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := spF + 0x260#64) (m := 8) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem reaches_merge_recv_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (spF : BitVec 64)
    (hperm : P ⊢ (ptsToUninit spF 40 ∗ ptsToUninit (spF + 0x1d0#64) 16 ∗
      ptsToUninit (spF + 0x208#64) 24 ∗ ptsToUninit (spF + 0x220#64) 32 ∗
      ptsToUninit (spF + 0x260#64) 32 ∗ ptsToUninit (spF + 0x2a0#64) 40 ∗
      ptsToUninit (spF + 0x320#64) 48 ∗ ptsToUninit (spF + 0x380#64) 16 ∗
      ptsToUninit (spF + 0x3e0#64) 240 ∗ ptsToUninit (spF + 0x4d0#64) 344 ∗
      ptsToUninit (spF + 0x1750#64) 232 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
      RecvFrameGap spF) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit spF 10736 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [RecvFrameGap]
  merge_u spF 40 (0x1d0 - 40); merge_u spF 0x1d0 16; merge_u spF 0x1e0 0x28
  merge_u spF 0x208 24; merge_u spF 0x220 32; merge_u spF 0x240 0x20; merge_u spF 0x260 32
  merge_u spF 0x280 0x20; merge_u spF 0x2a0 40; merge_u spF 0x2c8 0x58; merge_u spF 0x320 48
  merge_u spF 0x350 0x30; merge_u spF 0x380 16; merge_u spF 0x390 0x50; merge_u spF 0x3e0 240
  merge_u spF 0x4d0 344; merge_u spF 0x628 0x1128; merge_u spF 0x1750 232
  merge_u spF 0x1838 0xb78; dsimp only [Nat.reduceAdd]; merge_u spF 0x23b0 48
  dsimp only [Nat.reduceAdd]; merge_u spF 0x23e0 1552; dsimp only [Nat.reduceAdd]; exact hk

/-! ## 2. `cliRunAtom` `wirePrekey` Setup & `PreKeySignalMessage` Relocation (`+0x07a4..+0x0b74`) -/

private theorem b16_recv_setup_07a4_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp) (rb0 rb : MachineRegs)
    (spF sretPtr callPtr storesPtr inputPtr lPtr : BitVec 64)
    (lCap inLen remCap : Nat) (qTail : BitVec 128) (rName : List (BitVec 8)) (rDev : BitVec 8)
    (hsp_al : spF.toNat % 16 = 0) (h220_bnd : (spF + 0x220#64).toNat + 32 ≤ 2 ^ 64)
    (hl63 : lCap < 2 ^ 63)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx23 : rb.x23 = inputPtr)
    (hx24 : rb.x24 = BitVec.ofNat 64 inLen) (hx25 : rb.x25 = callPtr)
    (hx26 : rb.x26 = spF + 0x4d0#64) (hx27 : rb.x27 = spF + 0x1750#64) (hx28 : rb.x28 = lPtr)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x07a4#64) (pl.atomAddr cliRunAtom.id + 0x07c8#64)
      (CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToU128 (spF + 0x1d0#64) .full qTail ∗ ptsToUninit (spF + 0x220#64) 32 ∗
        ptsToUninit (spF + 0x260#64) 8 ∗ ptsToUninit (spF + 0x268#64) 8 ∗
        ptsToUninit (spF + 0x270#64) 16 ∗ CliCallOwn block callPtr .full (.recv rName rDev))
      (∃ₛ rbS : MachineRegs,
        ⌜rbS.sp = spF ∧ rbS.x19 = storesPtr ∧ rbS.x20 = sretPtr ∧
          rbS.x21 = BitVec.ofNat 64 lCap ∧ rbS.x23 = inputPtr ∧
          rbS.x24 = BitVec.ofNat 64 inLen ∧ rbS.x26 = spF + 0x4d0#64 ∧
          rbS.x27 = spF + 0x1750#64 ∧ rbS.x28 = lPtr ∧ RunSimdSaved rb0 rbS⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbS ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x1d0#64) 16 ∗ CliAddressOwn block (spF + 0x220#64) .full rName rDev ∗
        ptsToU64 (spF + 0x260#64) .full (BitVec.ofNat 64 lCap) ∗
        ptsToU64 (spF + 0x268#64) .full lPtr ∗
        ptsToU128 (spF + 0x270#64) .full qTail ∗ ptsToUninit callPtr 56) := by
  unfold ReachesAt
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr,
                            x21 := BitVec.ofNat 64 lCap, x23 := inputPtr,
                            x24 := BitVec.ofNat 64 inLen, x25 := callPtr,
                            x26 := spF + 0x4d0#64, x27 := spF + 0x1750#64, x28 := lPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx27 hx28
    rw [hsp, hx19, hx20, hx21, hx23, hx24, hx25, hx26, hx27, hx28]
  rw [hrb]; dsimp only [CliCallOwn]; sym_open_inv as ⟨tail16, _, htail16⟩
  sep_rw [cliAddr_detach_qpair block (callPtr + 8#64) rName rDev]; sym_open_inv as ⟨q0, q1, _, _⟩
  have hl_ne_neg1 : BitVec.ofNat 64 lCap + 1#64 ≠ 0#64 := by bv_omega
  sym_steps to 0x07b4; sym_branch hme_eq
  · exfalso; exact hl_ne_neg1 (beq_iff_eq.mp hme_eq)
  · refine reaches_reclaim_call56 callPtr (speTagBaseWord + 3#64) q0 q1 htail16
      (by sep_frame; exact Entails.rfl) ?_
    sep_rw [cliAddr_reattach_stp block (dst := spF + 0x220#64) (name := rName) (dev := rDev)
      (q0 := q0) (q1 := q1) h220_bnd]
    sym_steps to 0x07c8
    refine reaches_forget_ptsTo (spF + 0x1d0#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
    dsimp only [ptsToU64, ptsToU128]; sym_bind_regs rbS; sym_pack_post [rbS]

set_option maxHeartbeats 400000 in
private theorem b16_reloc_pksm_a_0994_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 rb : MachineRegs) (spF storesPtr sretPtr lPtr : BitVec 64)
    (lCap pqCap remCap : Nat) (bs248 : List (BitVec 8))
    (hsp_al : spF.toNat % 16 = 0) (h1770_bnd : (spF + 0x1770#64).toNat + 200 ≤ 2 ^ 64)
    (hbs248 : bs248.length = 248) (hpq63 : pqCap < 2 ^ 63)
    (hw0_pq : word64OfBytesLE bs248 0 = BitVec.ofNat 64 pqCap)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx26 : rb.x26 = spF + 0x4d0#64)
    (hx27 : rb.x27 = spF + 0x1750#64) (hx28 : rb.x28 = lPtr) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0994#64) (pl.atomAddr cliRunAtom.id + 0x0a24#64)
      (CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x2a0#64) 40 ∗ ptsTo (spF + 0x4d0#64) .full bs248 ∗
        ptsToUninit (spF + 0x1770#64) 200)
      (∃ₛ r1 : MachineRegs,
        ⌜r1.x8 = word64OfBytesLE (AtomSep.Pure.readSlice bs248 8 8) 0 ∧
          r1.x9 = word64OfBytesLE (AtomSep.Pure.readSlice bs248 0 8) 0 ∧
          r1.simd.v0 = word128OfBytesLE (AtomSep.Pure.readSlice bs248 16 16) 0 ∧
          r1.simd.v1 = word128OfBytesLE (AtomSep.Pure.readSlice bs248 32 16) 0 ∧
          r1.sp = spF ∧ r1.x19 = storesPtr ∧ r1.x20 = sretPtr ∧
          r1.x21 = BitVec.ofNat 64 lCap ∧ r1.x26 = spF + 0x4d0#64 ∧ r1.x28 = lPtr ∧
          RunSimdSaved rb0 r1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn r1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x2a0#64) 40 ∗ ptsToUninit (spF + 0x4d0#64) 248 ∗
        ptsTo (spF + 0x1770#64) .full (bs248.drop 48)) := by
  unfold ReachesAt
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr,
                            x21 := BitVec.ofNat 64 lCap, x26 := spF + 0x4d0#64,
                            x27 := spF + 0x1750#64, x28 := lPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx26 hx27 hx28
    rw [hsp, hx19, hx20, hx21, hx26, hx27, hx28]
  rw [hrb]
  have hw0 := (readSlice0_8_word64 (bs := bs248) (by clear * - hbs248; omega)).trans hw0_pq
  have hpq_ne_neg1 : BitVec.ofNat 64 pqCap + 1#64 ≠ 0#64 := by bv_omega
  rw [ptsToUninit_add (addr := spF + 0x1770#64) (m := 8) (n := 192) (by decide),
      ptsToUninit_add (m := 16) (n := 176) (by decide),
      ptsToUninit_add (m := 16) (n := 160) (by decide),
      ptsToUninit_add (m := 16) (n := 144) (by decide),
      ptsToUninit_add (m := 16) (n := 128) (by decide),
      ptsToUninit_add (m := 16) (n := 112) (by decide),
      ptsToUninit_add (m := 16) (n := 96) (by decide),
      ptsToUninit_add (m := 16) (n := 80) (by decide),
      ptsToUninit_add (m := 16) (n := 64) (by decide),
      ptsToUninit_add (m := 16) (n := 48) (by decide),
      ptsToUninit_add (m := 16) (n := 32) (by decide),
      ptsToUninit_add (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := spF + 0x2a0#64) (m := 32) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x09b4; sym_branch hb_err
  · exfalso; rw [hw0] at hb_err; exact hpq_ne_neg1 (beq_iff_eq.mp hb_err)
  · sym_steps to 0x0a24
    refine reaches_forget_ptsTo (spF + 0x4d0#64) 248 (by sep_frame; exact Entails.rfl) hbs248 ?_
    refine reaches_forget_ptsTo (spF + 0x2a0#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
    forget_m (spF + 0x2a0#64) (spF + 0x2c0#64) 32 8
    have hjoin := join_copied_200 (dst := spF + 0x1770#64) (tl := bs248.drop 48)
      h1770_bnd (by simp [hbs248])
    simp only [readSlice_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hjoin
    refine Reaches.mono_pre (P' := ptsTo (spF + 0x1770#64) .full (bs248.drop 48) ∗ _)
      (by rw [← hjoin]; dsimp (config := { failIfUnchanged := false }) only [ptsToU64, ptsToU128]
          sep_frame; exact Entails.rfl) ?_
    sym_bind_regs r1; sym_pack_post [r1]

set_option maxHeartbeats 400000 in
private theorem b16_reloc_pksm_b_0a24_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 r1 : MachineRegs) (spF storesPtr sretPtr lPtr : BitVec 64)
    (lCap pqCap remCap : Nat) (bs248 : List (BitVec 8))
    (hsp_al : spF.toNat % 16 = 0) (hbs248 : bs248.length = 248) (hpq63 : pqCap < 2 ^ 63)
    (hw0_pq : word64OfBytesLE bs248 0 = BitVec.ofNat 64 pqCap)
    (hx8 : r1.x8 = word64OfBytesLE (AtomSep.Pure.readSlice bs248 8 8) 0)
    (hx9 : r1.x9 = word64OfBytesLE (AtomSep.Pure.readSlice bs248 0 8) 0)
    (hv0 : r1.simd.v0 = word128OfBytesLE (AtomSep.Pure.readSlice bs248 16 16) 0)
    (hv1 : r1.simd.v1 = word128OfBytesLE (AtomSep.Pure.readSlice bs248 32 16) 0)
    (hsp : r1.sp = spF) (hx19 : r1.x19 = storesPtr) (hx20 : r1.x20 = sretPtr)
    (hx21 : r1.x21 = BitVec.ofNat 64 lCap) (hx26 : r1.x26 = spF + 0x4d0#64)
    (hx28 : r1.x28 = lPtr) (hsimd : RunSimdSaved rb0 r1) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0a24#64) (pl.atomAddr cliRunAtom.id + 0x0aa0#64)
      (CodeAtomLoaded cliRunAtom pl ∗ regsOwn r1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x3e0#64) 240 ∗ ptsToUninit (spF + 0x1750#64) 32 ∗
        ptsTo (spF + 0x1770#64) .full (bs248.drop 48))
      (∃ₛ r2 : MachineRegs,
        ⌜r2.x8 = word64OfBytesLE (AtomSep.Pure.readSlice bs248 8 8) 0 ∧
          r2.x9 = word64OfBytesLE (AtomSep.Pure.readSlice bs248 0 8) 0 ∧
          r2.sp = spF ∧ r2.x19 = storesPtr ∧ r2.x20 = sretPtr ∧
          r2.x21 = BitVec.ofNat 64 lCap ∧ r2.x26 = spF + 0x4d0#64 ∧ r2.x28 = lPtr ∧
          RunSimdSaved rb0 r2⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn r2 ∗ StackBelow spF remCap ∗
        ScratchSlots3e0 spF bs248 ∗ ptsToUninit (spF + 0x1750#64) 232) := by
  unfold ReachesAt
  have hr1 : r1 =
      { r1 with
        x8 := word64OfBytesLE (AtomSep.Pure.readSlice bs248 8 8) 0,
        x9 := word64OfBytesLE (AtomSep.Pure.readSlice bs248 0 8) 0,
        sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
        x26 := spF + 0x4d0#64, x28 := lPtr,
        simd := { r1.simd with
          v0 := word128OfBytesLE (AtomSep.Pure.readSlice bs248 16 16) 0,
          v1 := word128OfBytesLE (AtomSep.Pure.readSlice bs248 32 16) 0 } } := by
    have hs : r1.simd = { r1.simd with
        v0 := word128OfBytesLE (AtomSep.Pure.readSlice bs248 16 16) 0,
        v1 := word128OfBytesLE (AtomSep.Pure.readSlice bs248 32 16) 0 } := by
      revert hv0 hv1; cases r1.simd; intro hv0 hv1; dsimp only at hv0 hv1 ⊢; rw [hv0, hv1]
    cases r1; dsimp only at hx8 hx9 hs hsp hx19 hx20 hx21 hx26 hx28 ⊢
    rw [hx8, hx9, hsp, hx19, hx20, hx21, hx26, hx28, ← hs]
  rw [hr1]
  have hw0 := (readSlice0_8_word64 (bs := bs248) (by clear * - hbs248; omega)).trans hw0_pq
  have hpq_ne_neg1 : BitVec.ofNat 64 pqCap + 1#64 ≠ 0#64 := by bv_omega
  rw [ptsToUninit_add (addr := spF + 0x1750#64) (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := spF + 0x3e0#64) (m := 16) (n := 224) (by decide),
      ptsToUninit_add (m := 32) (n := 192) (by decide),
      ptsToUninit_add (m := 16) (n := 176) (by decide),
      ptsToUninit_add (m := 16) (n := 160) (by decide),
      ptsToUninit_add (m := 16) (n := 144) (by decide),
      ptsToUninit_add (m := 16) (n := 128) (by decide),
      ptsToUninit_add (m := 8) (n := 120) (by decide),
      ptsToUninit_add (m := 8) (n := 112) (by decide),
      ptsToUninit_add (m := 16) (n := 96) (by decide),
      ptsToUninit_add (m := 16) (n := 80) (by decide),
      ptsToUninit_add (m := 16) (n := 64) (by decide),
      ptsToUninit_add (m := 16) (n := 48) (by decide),
      ptsToUninit_add (m := 16) (n := 32) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x4b0#64) (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x0a9c; sym_branch hb_err
  · exfalso; rw [hw0] at hb_err; exact hpq_ne_neg1 (beq_iff_eq.mp hb_err)
  · refine reaches_forget_ptsTo (spF + 0x1750#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
    forget_m (spF + 0x1750#64) (spF + 0x1760#64) 16 16
    refine reaches_forget_ptsTo (spF + 0x1770#64) 200
      (by sep_frame; exact Entails.rfl) (by simp [hbs248])
      (reaches_merge_uninit2 (spF + 0x1750#64) (spF + 0x1770#64) 32 200 (by decide) (by bv_omega)
        (by sep_frame; exact Entails.rfl) ?_)
    sym_bind_regs r2; dsimp only [ScratchSlots3e0, ScratchSlotsC1, ScratchSlotsC2]
    sym_pack_post [r2]

set_option maxHeartbeats 400000 in
private theorem b16_reloc_pksm_c1_0aa0_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 r2 : MachineRegs) (spF storesPtr sretPtr lPtr : BitVec 64) (lCap remCap : Nat)
    (bs248 : List (BitVec 8)) (hsp_al : spF.toNat % 16 = 0)
    (hx8 : r2.x8 = word64OfBytesLE (AtomSep.Pure.readSlice bs248 8 8) 0)
    (hx9 : r2.x9 = word64OfBytesLE (AtomSep.Pure.readSlice bs248 0 8) 0) (hsp : r2.sp = spF)
    (hx19 : r2.x19 = storesPtr) (hx20 : r2.x20 = sretPtr)
    (hx21 : r2.x21 = BitVec.ofNat 64 lCap) (hx26 : r2.x26 = spF + 0x4d0#64)
    (hx28 : r2.x28 = lPtr) (hsimd : RunSimdSaved rb0 r2) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0aa0#64) (pl.atomAddr cliRunAtom.id + 0x0b08#64)
      (CodeAtomLoaded cliRunAtom pl ∗ regsOwn r2 ∗ StackBelow spF remCap ∗
        ScratchSlotsC1 spF bs248 ∗ ptsToUninit (spF + 0x4d0#64) 48 ∗
        ptsToUninit (spF + 0x510#64) 32 ∗ ptsToUninit (spF + 0x580#64) 16)
      (∃ₛ rM : MachineRegs,
        ⌜rM.x4 = pl.atomAddr sessionStoreVtAtom.id ∧ rM.x6 = pl.atomAddr identityStoreVtAtom.id ∧
          rM.x8 = word64OfBytesLE (AtomSep.Pure.readSlice bs248 240 8) 0 ∧
          rM.x9 = storesPtr + 120#64 ∧ rM.x10 = pl.atomAddr kyberPreKeyStoreVtAtom.id ∧
          rM.x11 = pl.atomAddr preKeyStoreVtAtom.id ∧
          rM.simd.v0 = word128OfBytesLE (AtomSep.Pure.readSlice bs248 96 16) 0 ∧
          rM.simd.v1 = word128OfBytesLE (AtomSep.Pure.readSlice bs248 144 16) 0 ∧
          rM.simd.v2 = word128OfBytesLE (AtomSep.Pure.readSlice bs248 48 16) 0 ∧
          rM.simd.v3 = word128OfBytesLE (AtomSep.Pure.readSlice bs248 160 16) 0 ∧
          rM.simd.v4 = word128OfBytesLE (AtomSep.Pure.readSlice bs248 208 16) 0 ∧
          rM.sp = spF ∧ rM.x19 = storesPtr ∧ rM.x20 = sretPtr ∧
          rM.x21 = BitVec.ofNat 64 lCap ∧ rM.x26 = spF + 0x4d0#64 ∧ rM.x28 = lPtr ∧
          RunSimdSaved rb0 rM⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rM ∗ StackBelow spF remCap ∗
        ScratchSlotsC1 spF bs248 ∗
        ptsToU64 (spF + 0x4d0#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice bs248 0 8) 0) ∗
        ptsToU64 (spF + 0x4d8#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice bs248 8 8) 0) ∗
        ptsToU128 (spF + 0x4e0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 16 16) 0) ∗
        ptsToU128 (spF + 0x4f0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 32 16) 0) ∗
        ptsToU128 (spF + 0x510#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 64 16) 0) ∗
        ptsToU128 (spF + 0x520#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 80 16) 0) ∗
        ptsToU128 (spF + 0x580#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 176 16) 0)) := by
  unfold ReachesAt; dsimp only [ScratchSlotsC1]
  have hr2 : r2 = { r2 with x8 := word64OfBytesLE (AtomSep.Pure.readSlice bs248 8 8) 0,
                            x9 := word64OfBytesLE (AtomSep.Pure.readSlice bs248 0 8) 0,
                            sp := spF, x19 := storesPtr, x20 := sretPtr,
                            x21 := BitVec.ofNat 64 lCap, x26 := spF + 0x4d0#64, x28 := lPtr } := by
    cases r2; dsimp only at hx8 hx9 hsp hx19 hx20 hx21 hx26 hx28
    rw [hx8, hx9, hsp, hx19, hx20, hx21, hx26, hx28]
  rw [hr2, ptsToUninit_add (addr := spF + 0x4d0#64) (m := 8) (n := 40) (by decide),
      ptsToUninit_add (m := 8) (n := 32) (by decide),
      ptsToUninit_add (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := spF + 0x510#64) (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0b08
  simp only [readSlice_drop, Nat.reduceAdd]; dsimp only [ptsToU64, ptsToU128]
  sym_bind_regs rM; sym_pack_post [rM]

set_option maxHeartbeats 400000 in
private theorem b16_reloc_pksm_c2_0b08_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 rM : MachineRegs) (spF storesPtr sretPtr lPtr : BitVec 64) (lCap remCap : Nat)
    (bs248 : List (BitVec 8)) (hsp_al : spF.toNat % 16 = 0) (hsp40 : spF.toNat + 40 ≤ 2 ^ 64)
    (hx4 : rM.x4 = pl.atomAddr sessionStoreVtAtom.id)
    (hx6 : rM.x6 = pl.atomAddr identityStoreVtAtom.id)
    (hx8 : rM.x8 = word64OfBytesLE (AtomSep.Pure.readSlice bs248 240 8) 0)
    (hx9 : rM.x9 = storesPtr + 120#64)
    (hx10 : rM.x10 = pl.atomAddr kyberPreKeyStoreVtAtom.id)
    (hx11 : rM.x11 = pl.atomAddr preKeyStoreVtAtom.id)
    (hv0 : rM.simd.v0 = word128OfBytesLE (AtomSep.Pure.readSlice bs248 96 16) 0)
    (hv1 : rM.simd.v1 = word128OfBytesLE (AtomSep.Pure.readSlice bs248 144 16) 0)
    (hv2 : rM.simd.v2 = word128OfBytesLE (AtomSep.Pure.readSlice bs248 48 16) 0)
    (hv3 : rM.simd.v3 = word128OfBytesLE (AtomSep.Pure.readSlice bs248 160 16) 0)
    (hv4 : rM.simd.v4 = word128OfBytesLE (AtomSep.Pure.readSlice bs248 208 16) 0)
    (hsp : rM.sp = spF) (hx19 : rM.x19 = storesPtr) (hx20 : rM.x20 = sretPtr)
    (hx21 : rM.x21 = BitVec.ofNat 64 lCap) (hx26 : rM.x26 = spF + 0x4d0#64)
    (hx28 : rM.x28 = lPtr) (hsimd : RunSimdSaved rb0 rM) :
    let stackArgs := leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 (storesPtr + 80#64) ++
      leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 (storesPtr + 120#64) ++
      leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0b08#64) (pl.atomAddr cliRunAtom.id + 0x0b74#64)
      (CodeAtomLoaded cliRunAtom pl ∗ regsOwn rM ∗ StackBelow spF remCap ∗
        ScratchSlotsC2 spF bs248 ∗ ptsToUninit spF 40 ∗ ptsToUninit (spF + 0x500#64) 16 ∗
        ptsToUninit (spF + 0x530#64) 80 ∗ ptsToUninit (spF + 0x590#64) 56)
      (∃ₛ r3 : MachineRegs,
        ⌜r3.x8 = spF + 0x320#64 ∧ r3.x0 = spF + 0x4d0#64 ∧ r3.x1 = spF + 0x220#64 ∧
          r3.x2 = spF + 0x260#64 ∧ r3.x3 = storesPtr + 240#64 ∧
          r3.x4 = pl.atomAddr sessionStoreVtAtom.id ∧ r3.x5 = storesPtr ∧
          r3.x6 = pl.atomAddr identityStoreVtAtom.id ∧ r3.x7 = storesPtr + 200#64 ∧
          r3.sp = spF ∧ r3.x19 = storesPtr ∧ r3.x20 = sretPtr ∧
          r3.x21 = BitVec.ofNat 64 lCap ∧ r3.x26 = spF + 0x4d0#64 ∧ r3.x28 = lPtr ∧
          RunSimdSaved rb0 r3⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn r3 ∗ StackBelow spF remCap ∗
        ptsTo spF .full stackArgs ∗ ScratchSlotsC2 spF bs248 ∗
        ptsToU128 (spF + 0x500#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 48 16) 0) ∗
        ptsToU128 (spF + 0x530#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 96 16) 0) ∗
        ptsToU128 (spF + 0x540#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 112 16) 0) ∗
        ptsToU128 (spF + 0x550#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 128 16) 0) ∗
        ptsToU128 (spF + 0x560#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 144 16) 0) ∗
        ptsToU128 (spF + 0x570#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 160 16) 0) ∗
        ptsToU128 (spF + 0x590#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 192 16) 0) ∗
        ptsToU128 (spF + 0x5a0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 208 16) 0) ∗
        ptsToU128 (spF + 0x5b0#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 224 16) 0) ∗
        ptsToU64 (spF + 0x5c0#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice bs248 240 8) 0)) := by
  intro stackArgs; unfold ReachesAt; dsimp only [ScratchSlotsC2]
  have hs : rM.simd = { rM.simd with
      v0 := word128OfBytesLE (AtomSep.Pure.readSlice bs248 96 16) 0,
      v1 := word128OfBytesLE (AtomSep.Pure.readSlice bs248 144 16) 0,
      v2 := word128OfBytesLE (AtomSep.Pure.readSlice bs248 48 16) 0,
      v3 := word128OfBytesLE (AtomSep.Pure.readSlice bs248 160 16) 0,
      v4 := word128OfBytesLE (AtomSep.Pure.readSlice bs248 208 16) 0 } := by
    revert hv0 hv1 hv2 hv3 hv4; cases rM.simd; intro hv0 hv1 hv2 hv3 hv4
    dsimp only at hv0 hv1 hv2 hv3 hv4 ⊢; rw [hv0, hv1, hv2, hv3, hv4]
  have hrM : rM =
      { rM with
        x4 := pl.atomAddr sessionStoreVtAtom.id, x6 := pl.atomAddr identityStoreVtAtom.id,
        x8 := word64OfBytesLE (AtomSep.Pure.readSlice bs248 240 8) 0,
        x9 := storesPtr + 120#64, x10 := pl.atomAddr kyberPreKeyStoreVtAtom.id,
        x11 := pl.atomAddr preKeyStoreVtAtom.id, sp := spF, x19 := storesPtr, x20 := sretPtr,
        x21 := BitVec.ofNat 64 lCap, x26 := spF + 0x4d0#64, x28 := lPtr,
        simd := { rM.simd with
          v0 := word128OfBytesLE (AtomSep.Pure.readSlice bs248 96 16) 0,
          v1 := word128OfBytesLE (AtomSep.Pure.readSlice bs248 144 16) 0,
          v2 := word128OfBytesLE (AtomSep.Pure.readSlice bs248 48 16) 0,
          v3 := word128OfBytesLE (AtomSep.Pure.readSlice bs248 160 16) 0,
          v4 := word128OfBytesLE (AtomSep.Pure.readSlice bs248 208 16) 0 } } := by
    cases rM; dsimp only at hx4 hx6 hx8 hx9 hx10 hx11 hs hsp hx19 hx20 hx21 hx26 hx28 ⊢
    rw [hx4, hx6, hx8, hx9, hx10, hx11, hsp, hx19, hx20, hx21, hx26, hx28, ← hs]
  rw [hrM, ptsToUninit_add (addr := spF) (m := 8) (n := 32) (by decide),
      ptsToUninit_add (addr := spF + 8#64) (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := spF + 0x530#64) (m := 16) (n := 64) (by decide),
      ptsToUninit_add (m := 16) (n := 48) (by decide),
      ptsToUninit_add (m := 16) (n := 32) (by decide),
      ptsToUninit_add (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := spF + 0x590#64) (m := 16) (n := 40) (by decide),
      ptsToUninit_add (m := 16) (n := 24) (by decide),
      ptsToUninit_add (m := 16) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0b74
  simp only [readSlice_drop, Nat.reduceAdd]
  have hsa := join_stackArgs_40 spF (pl.atomAddr preKeyStoreVtAtom.id) (storesPtr + 80#64)
    (pl.atomAddr signedPreKeyStoreVtAtom.id) (storesPtr + 120#64)
    (pl.atomAddr kyberPreKeyStoreVtAtom.id) hsp40
  refine Reaches.mono_pre (P' := ptsTo spF .full stackArgs ∗ _)
    (by dsimp only [stackArgs]; rw [← hsa]; sep_frame; exact Entails.rfl) ?_
  dsimp only [ptsToU64, ptsToU128]; sym_bind_regs r3; sym_pack_post [r3]

set_option maxHeartbeats 400000 in
private theorem b16_reloc_pksm_c_0aa0_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 r2 : MachineRegs) (spF storesPtr sretPtr lPtr : BitVec 64) (lCap remCap : Nat)
    (bs248 : List (BitVec 8)) (hsp_al : spF.toNat % 16 = 0)
    (hsp40 : spF.toNat + 40 ≤ 2 ^ 64) (h4d0_248 : (spF + 0x4d0#64).toNat + 248 ≤ 2 ^ 64)
    (hbs248 : bs248.length = 248)
    (hx8 : r2.x8 = word64OfBytesLE (AtomSep.Pure.readSlice bs248 8 8) 0)
    (hx9 : r2.x9 = word64OfBytesLE (AtomSep.Pure.readSlice bs248 0 8) 0)
    (hsp : r2.sp = spF) (hx19 : r2.x19 = storesPtr) (hx20 : r2.x20 = sretPtr)
    (hx21 : r2.x21 = BitVec.ofNat 64 lCap) (hx26 : r2.x26 = spF + 0x4d0#64)
    (hx28 : r2.x28 = lPtr) (hsimd : RunSimdSaved rb0 r2) :
    let stackArgs := leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 (storesPtr + 80#64) ++
      leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 (storesPtr + 120#64) ++
      leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0aa0#64) (pl.atomAddr cliRunAtom.id + 0x0b74#64)
      (CodeAtomLoaded cliRunAtom pl ∗ regsOwn r2 ∗ StackBelow spF remCap ∗ ptsToUninit spF 40 ∗
        ScratchSlots3e0 spF bs248 ∗ ptsToUninit (spF + 0x4d0#64) 248)
      (∃ₛ r3 : MachineRegs,
        ⌜r3.x8 = spF + 0x320#64 ∧ r3.x0 = spF + 0x4d0#64 ∧ r3.x1 = spF + 0x220#64 ∧
          r3.x2 = spF + 0x260#64 ∧ r3.x3 = storesPtr + 240#64 ∧
          r3.x4 = pl.atomAddr sessionStoreVtAtom.id ∧ r3.x5 = storesPtr ∧
          r3.x6 = pl.atomAddr identityStoreVtAtom.id ∧ r3.x7 = storesPtr + 200#64 ∧
          r3.sp = spF ∧ r3.x19 = storesPtr ∧ r3.x20 = sretPtr ∧
          r3.x21 = BitVec.ofNat 64 lCap ∧ r3.x26 = spF + 0x4d0#64 ∧ r3.x28 = lPtr ∧
          RunSimdSaved rb0 r3⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn r3 ∗ StackBelow spF remCap ∗
        ptsTo spF .full stackArgs ∗ ptsToUninit (spF + 0x3e0#64) 240 ∗
        ptsTo (spF + 0x4d0#64) .full bs248) := by
  intro stackArgs; unfold ReachesAt; dsimp only [ScratchSlots3e0]
  rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 48) (n := 200) (by decide),
      ptsToUninit_add (m := 16) (n := 184) (by decide),
      ptsToUninit_add (m := 32) (n := 152) (by decide),
      ptsToUninit_add (m := 80) (n := 72) (by decide),
      ptsToUninit_add (m := 16) (n := 56) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (b16_reloc_pksm_c1_0aa0_at rb0 r2 spF storesPtr sretPtr lPtr lCap remCap bs248
      hsp_al hx8 hx9 hsp hx19 hx20 hx21 hx26 hx28 hsimd) ?_
  sym_open_inv as ⟨rM, hx4M, hx6M, hx8M, hx9M, hx10M, hx11M, hv0M, hv1M, hv2M, hv3M, hv4M,
    hspM, hx19M, hx20M, hx21M, hx26M, hx28M, hsimdM⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (b16_reloc_pksm_c2_0b08_at rb0 rM spF storesPtr sretPtr lPtr lCap remCap bs248
      hsp_al hsp40 hx4M hx6M hx8M hx9M hx10M hx11M hv0M hv1M hv2M hv3M hv4M
      hspM hx19M hx20M hx21M hx26M hx28M hsimdM) ?_
  sym_open_inv as ⟨r3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  have hjoin := join_copied_248_pksm (dst := spF + 0x4d0#64) (bs := bs248) h4d0_248 hbs248
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoin
  refine Reaches.mono_pre (P' := ptsTo (spF + 0x4d0#64) .full bs248 ∗ _)
    (by rw [← hjoin]; dsimp (config := { failIfUnchanged := false }) only [ptsToU64, ptsToU128]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_reclaim_3e0 spF bs248
    (by dsimp only [ScratchSlots3e0]; sep_frame; exact Entails.rfl) ?_
  sym_pack_post [r3]

/-! ## 3. `libsignal_cli::run` `Call::Recv` Dirty-Session Error Contract -/

/-- Physical heap budget for `bug16CliRunRecvSpec`. -/
@[expose] def bug16CliRunPhys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (bobSd1 : ProtoSessionData) (sc : ProtoChainData) : Nat :=
  DIR_GET_PHYS + 1200040 + pops.tryFromPhys + bug16MdpClosurePhys pops sops bobSd1 sc

/-- VA-slot budget for `bug16CliRunRecvSpec`. -/
@[expose] def bug16CliRunSlots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (bobSd1 : ProtoSessionData) (sc : ProtoChainData) : Nat :=
  DIR_GET_SLOTS + 32 + pops.tryFromSlots + bug16MdpClosureSlots pops sops bobSd1 sc

/-- Hardware stack budget for `bug16CliRunRecvSpec`. -/
@[expose] def bug16CliRunStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  10832 + 16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed +
    pops.callStack + (2160 + bug16MdpClosureStack m pops sops)

/-- `AbiSpec` for clean `cliRunAtom` on the `Bug16` `Call::Recv(alice)` `3#8 :: body` path:
returns `Err` (`CliRunResultOwn ... none`) while leaving `fsEntries .full dirtyEntries` on disk. -/
@[expose] def bug16CliRunRecvSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (body tape : List (BitVec 8))
    (bobSd1 : ProtoSessionData) (sc : ProtoChainData) (serBytes : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := bug16CliRunStack m pops sops
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = callPtr ∧ rb.x2 = storesPtr ∧
      rb.x3 = inputPtr ∧ rb.x4 = BitVec.ofNat 64 (3#8 :: body).length ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
      callPtr ≠ 0#64 ∧ callPtr.toNat % 8 = 0 ∧ callPtr.toNat + 56 ≤ 2 ^ 64 ∧
      storesPtr ≠ 0#64 ∧ storesPtr.toNat % 8 = 0 ∧ storesPtr.toNat + 320 ≤ 2 ^ 64 ∧
      inputPtr.toNat + (3#8 :: body).length ≤ 2 ^ 64 ∧
      (3#8 :: body).length < 2 ^ 30 ∧ body.length ≤ 2097152 ∧
      bug16CliRunPhys pops sops bobSd1 sc ≤ physAvail ∧
      bug16CliRunSlots pops sops bobSd1 sc ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 344 ∗
    CliCallOwn m.Block callPtr .full (.recv rName rDev) ∗
    StoresOwn pl m.Block storesPtr .full {} ∗
    ptsTo inputPtr dqIn (3#8 :: body) ∗
    CoinsState pl dqTape nextPtr tape ∗
    CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries .full entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    let addrTxt := addressTextBytes rName rDev
    let dirtyEntries := bug16WriteEntries entries sessionsDirBytes addrTxt serBytes
    ∃ₛ (pa sa : Nat),
      ⌜physAvail - bug16CliRunPhys pops sops bobSd1 sc ≤ pa ∧
        slotsAvail - bug16CliRunSlots pops sops bobSd1 sc ≤ sa⌝ ∗
      CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit callPtr 56 ∗
      ptsToUninit storesPtr 320 ∗ ptsTo inputPtr dqIn (3#8 :: body) ∗
      CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
      fdCredit 1 ∗ fsEntries .full dirtyEntries ∗ m.Heap pa sa

#derive_abi_frames bug16CliRunRecvSpec

attribute [local simp] bug16CliRunRecvSpec_frameX16 bug16CliRunRecvSpec_frameX30

private theorem bug16_decrypt_prekey_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre : SepProp}
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre)
    (hsym_dec : pl.symAddr handshakeDecryptPrekeySym = pl.atomAddr bug16DecryptPrekeyAtom.id)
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
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (bug16DecryptPrekeySpec m pops sops sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr
        spkPtr kpkPtr dqCt dqR dqL dqIdOwn dqIdPeers dqSpk dqOt dqLr entries pm innerAddrs
        rName rDev lName lDev chIdOwn chIdPeers chSpk chOt chLr bobSd1 sc serBytes
        physAvail slotsAvail) := by
  rw [hsym_dec]
  exact bug16_decrypt_prekey_ok m d sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr
    spkPtr kpkPtr hcst8_ro hcst8_bnd hw

set_option maxHeartbeats 600000 in
private theorem b16_recv_07a4_to_2c84_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre)
    (hpksm : ∀ sretPtr slicePtr dq bs pa sa,
      AbiCallOk onExit (pl.symAddr pksmTryFromSym) ctx
        (pksmTryFromSpec m.Heap m.Block sretPtr slicePtr dq bs pa sa
          pops.tryFromPhys pops.tryFromSlots pops.callStack))
    (hsym_dec : pl.symAddr handshakeDecryptPrekeySym = pl.atomAddr bug16DecryptPrekeyAtom.id)
    (hcst8_ro : ctx ⊢ ptsTo (pl.atomAddr cst8Atom.id) .discarded sessionsDirBytes)
    (hcst8_bnd : (pl.atomAddr cst8Atom.id).toNat + sessionsDirBytes.length ≤ 2 ^ 64)
    (rb0 rb : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr : BitVec 64)
    (lCap : Nat) (qTail : BitVec 128) (padMe7 : List (BitVec 8))
    (dqIn dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (body tape : List (BitVec 8)) (pm : PreKeySignalMessage)
    (spkRec kpkRec : SignedPreKeyRecordStructure) (ourSpkKp : KeyPair) (kp : KyberPayload)
    (kpkPub kpkSec : List (BitVec 8)) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (bobSd0 bobSd1 : ProtoSessionData) (sc : ProtoChainData)
    (localRegId : BitVec 32) (serBytes : List (BitVec 8))
    (paCur saCur physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores_nz : storesPtr ≠ 0#64) (hstores_al : storesPtr.toNat % 8 = 0)
    (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hin_bnd : inputPtr.toNat + (3#8 :: body).length ≤ 2 ^ 64)
    (hin_lt : (3#8 :: body).length < 2 ^ 30) (hbody_cap : body.length ≤ 2097152)
    (hpadMe7 : padMe7.length = 7) (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63)
    (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hqTail : leBytes128 qTail = leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7))
    (hstack : 96 + m.freeStackNeed + pops.callStack + (2160 + bug16MdpClosureStack m pops sops) ≤ remCap)
    (hparse : pksmParse body = some pm)
    (hw : Bug16MdpWitnessHyps pops sops entries pm rName rDev lName lDev
      [] [] [] [] [] spkRec kpkRec ourSpkKp kp kpkPub kpkSec
      ourIk ourIdSk bobSd0 bobSd1 sc localRegId serBytes)
    (hpa_in : pops.tryFromPhys + bug16MdpClosurePhys pops sops bobSd1 sc ≤ paCur)
    (hsa_in : pops.tryFromSlots + bug16MdpClosureSlots pops sops bobSd1 sc ≤ saCur)
    (hpa_fl : physFloor ≤ paCur - pops.tryFromPhys - bug16MdpClosurePhys pops sops bobSd1 sc)
    (hsa_fl : slotsFloor ≤ saCur - pops.tryFromSlots - bug16MdpClosureSlots pops sops bobSd1 sc)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx23 : rb.x23 = inputPtr)
    (hx24 : rb.x24 = BitVec.ofNat 64 (3#8 :: body).length) (hx25 : rb.x25 = callPtr)
    (hx26 : rb.x26 = spF + 0x4d0#64) (hx27 : rb.x27 = spF + 0x1750#64) (hx28 : rb.x28 = lPtr)
    (hsimd : RunSimdSaved rb0 rb) :
    let addrTxt := addressTextBytes rName rDev
    let dirtyEntries := bug16WriteEntries entries sessionsDirBytes addrTxt serBytes
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x07a4#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit spF 0x1d0 ∗ ptsToU128 (spF + 0x1d0#64) .full qTail ∗
        ptsToUninit (spF + 0x1e0#64) (10736 - 0x1e0) ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsToUninit sretPtr 344 ∗ CliCallOwn m.Block callPtr .full (.recv rName rDev) ∗
        StoresOwn pl m.Block storesPtr .full {} ∗ ptsTo inputPtr dqIn (3#8 :: body) ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗
        fsEntries .full entries ∗ m.Heap paCur saCur)
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit spF 10736 ∗
        ∃ₛ paF saF : Nat, ⌜physFloor ≤ paF ∧ slotsFloor ≤ saF⌝ ∗
          CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit callPtr 56 ∗
          ptsToUninit storesPtr 320 ∗ ptsTo inputPtr dqIn (3#8 :: body) ∗
          CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗
          fsEntries .full dirtyEntries ∗ m.Heap paF saF) := by
  intro addrTxt dirtyEntries; unfold ReachesAt
  rcases sp_off_props 0x320 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with
    ⟨h320_nz, h320_al, h320_bnd⟩
  rcases sp_off_props 0x4d0 248 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with
    ⟨h4d0_nz, h4d0_al, h4d0_248⟩
  rcases sp_off_props 0x220 32 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with
    ⟨h220_nz, h220_al, h220_bnd⟩
  rcases sp_off_props 0x260 32 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with
    ⟨h260_nz, h260_al, h260_bnd⟩
  rcases sp_off_props 0x1770 200 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with
    ⟨_, _, h1770_bnd⟩
  rcases aligned_off_props (base := storesPtr) (off := 80) (sz := 40) hstores_al (by decide)
    (by decide) (by clear * - hstores; omega) (Or.inl hstores_nz) with ⟨hspk_nz, hspk_al, _⟩
  rcases aligned_off_props (base := storesPtr) (off := 120) (sz := 80) hstores_al (by decide)
    (by decide) (by clear * - hstores; omega) (Or.inl hstores_nz) with ⟨hkpk_nz, hkpk_al, hkpk80⟩
  rcases aligned_off_props (base := storesPtr) (off := 200) (sz := 40) hstores_al (by decide)
    (by decide) (by clear * - hstores; omega) (Or.inl hstores_nz) with ⟨hopk_nz, hopk_al, _⟩
  rcases aligned_off_props (base := storesPtr) (off := 240) (sz := 40) hstores_al (by decide)
    (by decide) (by clear * - hstores; omega) (Or.inl hstores_nz) with ⟨hsess_nz, hsess_al, _⟩
  have hstores80 : storesPtr.toNat + 80 ≤ 2 ^ 64 := by clear * - hstores; omega
  have hsp40 : spF.toNat + 40 ≤ 2 ^ 64 := by clear * - hsp_bnd; omega
  have hbody_lt32 : body.length < 2 ^ 32 := by
    clear * - hin_lt; simp only [List.length_cons] at hin_lt; omega
  have hbody_bnd : (inputPtr + 1#64).toNat + body.length ≤ 2 ^ 64 := by
    clear * - hin_bnd; simp only [List.length_cons] at hin_bnd; bv_omega
  have hsub1 : BitVec.ofNat 64 (body.length + 1) - 1#64 = BitVec.ofNat 64 body.length := by
    clear * - hbody_lt32; bv_omega
  have hlen_ne : BitVec.ofNat 64 (3#8 :: body).length ≠ 0#64 := by
    simp only [List.length_cons] at hin_lt ⊢; clear * - hin_lt; bv_omega
  have v0990 := hpl.hrm.no_veneers cliRunAtom.id 0x0990
  have v0b74 := hpl.hrm.no_veneers cliRunAtom.id 0x0b74
  have v0b7c := hpl.storesDrop.no_veneers cliRunAtom.id 0x0b7c
  sep_rw [carve_recv_frame spF]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (b16_recv_setup_07a4_at m.Block rb0 rb spF sretPtr callPtr storesPtr inputPtr lPtr
      lCap (3#8 :: body).length remCap qTail rName rDev hsp_al h220_bnd hl63
      hsp hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx27 hx28 hsimd) ?_
  sym_open_inv as ⟨rbS, hspS, hx19S, hx20S, hx21S, hx23S, hx24S, hx26S, hx27S, hx28S, hsimdS⟩
  have hrbS : rbS = { rbS with sp := spF, x19 := storesPtr, x20 := sretPtr,
                               x21 := BitVec.ofNat 64 lCap, x23 := inputPtr,
                               x24 := BitVec.ofNat 64 (3#8 :: body).length,
                               x26 := spF + 0x4d0#64, x27 := spF + 0x1750#64, x28 := lPtr } := by
    cases rbS; dsimp only at hspS hx19S hx20S hx21S hx23S hx24S hx26S hx27S hx28S
    rw [hspS, hx19S, hx20S, hx21S, hx23S, hx24S, hx26S, hx27S, hx28S]
  rw [hrbS]
  have hin_split : ptsTo inputPtr dqIn (3#8 :: body) =
      (ptsTo inputPtr dqIn [3#8] ∗ ptsTo (inputPtr + 1#64) dqIn body) := by
    simpa using ptsTo_append (addr := inputPtr) (dq := dqIn) (bs1 := [3#8]) (bs2 := body)
      (by clear * - hbody_lt32; simp; omega)
  sym_branch hcbz
  · exfalso; exact hlen_ne (beq_iff_eq.mp hcbz)
  · sep_rw [Entails.of_eq hin_split]
    rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 248) (n := 96) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, List.length_cons]
    sym_steps to 0x07d4; sym_branch _hb3
    sym_steps to 0x0990; rw [hsub1]
    have hpa_tf : pops.tryFromPhys ≤ paCur := by clear * - hpa_in; omega
    have hsa_tf : pops.tryFromSlots ≤ saCur := by clear * - hsa_in; omega
    have hstk_tf : pops.callStack ≤ remCap := by clear * - hstack; omega
    sym_call (hpksm (spF + 0x4d0#64) (inputPtr + 1#64) dqIn body paCur saCur)
    have hcs_tf := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbT
    have hsimd_tf : RunSimdSaved rb0 rbT := runSimdSaved_step hcs_tf hsimdS
    sym_open_inv as ⟨paT, saT, hpaT, hsaT⟩
    sep_rw [Entails.of_eq hin_split.symm]
    rw [hparse]; dsimp only [PreKeySignalMessageOptOwn]
    sep_rw [pksmOwn_detach m.Block (spF + 0x4d0#64) pm pm.message.addresses]
    sym_open_inv as ⟨pqCap, bs248, _, hbs248, hpq63, hw0_pq⟩
    rw [ptsToUninit_add (addr := spF + 0x1750#64) (m := 32) (n := 200) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (b16_reloc_pksm_a_0994_at rb0 rbT spF storesPtr sretPtr lPtr lCap pqCap remCap bs248
        hsp_al h1770_bnd hbs248 hpq63 hw0_pq rfl rfl rfl rfl rfl rfl rfl hsimd_tf) ?_
    sym_open_inv as ⟨r1, hx8_1, hx9_1, hv0_1, hv1_1, hsp_1, hx19_1, hx20_1, hx21_1, hx26_1,
      hx28_1, hsimd_1⟩
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (b16_reloc_pksm_b_0a24_at rb0 r1 spF storesPtr sretPtr lPtr lCap pqCap remCap bs248
        hsp_al hbs248 hpq63 hw0_pq hx8_1 hx9_1 hv0_1 hv1_1 hsp_1 hx19_1 hx20_1 hx21_1 hx26_1
        hx28_1 hsimd_1) ?_
    sym_open_inv as ⟨r2, hx8_2, hx9_2, hsp_2, hx19_2, hx20_2, hx21_2, hx26_2, hx28_2, hsimd_2⟩
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (b16_reloc_pksm_c_0aa0_at rb0 r2 spF storesPtr sretPtr lPtr lCap remCap bs248
        hsp_al hsp40 h4d0_248 hbs248 hx8_2 hx9_2 hsp_2 hx19_2 hx20_2 hx21_2 hx26_2
        hx28_2 hsimd_2) ?_
    sym_open_inv as ⟨r3, hx8_3, hx0_3, hx1_3, hx2_3, hx3_3, hx4_3, hx5_3, hx6_3, hx7_3,
      hsp_3, hx19_3, hx20_3, hx21_3, hx26_3, hx28_3, hsimd_3⟩
    sep_rw [pksmOwn_reattach m.Block (dst := spF + 0x4d0#64) (pm := pm)
      (innerAddrs := pm.message.addresses) (bs248 := bs248) h4d0_248]
    have hr3 : r3 = { r3 with
        x8 := spF + 0x320#64, x0 := spF + 0x4d0#64, x1 := spF + 0x220#64, x2 := spF + 0x260#64,
        x3 := storesPtr + 240#64, x4 := pl.atomAddr sessionStoreVtAtom.id, x5 := storesPtr,
        x6 := pl.atomAddr identityStoreVtAtom.id, x7 := storesPtr + 200#64,
        sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
        x26 := spF + 0x4d0#64, x28 := lPtr } := by
      cases r3; dsimp only at *
      rw [hx8_3, hx0_3, hx1_3, hx2_3, hx3_3, hx4_3, hx5_3, hx6_3, hx7_3, hsp_3,
        hx19_3, hx20_3, hx21_3, hx26_3, hx28_3]
    rw [hr3]
    have hbor_me := cliAddr_borrow_half m.Block (ptr := spF + 0x260#64) (lPtr := lPtr)
      (lCap := lCap) (qTail := qTail) (lName := lName) (lDev := lDev) (pad7 := padMe7)
      h260_bnd hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbor_me; sep_rw [hbor_me]
    sep_rw [storesOwn_split7 pl m.Block storesPtr {}]
    have hstk_dec : 2160 + bug16MdpClosureStack m pops sops ≤ remCap := by
      clear * - hstack; omega
    have hpa_dec : bug16MdpClosurePhys pops sops bobSd1 sc ≤ paT := by
      clear * - hpa_in hpaT; omega
    have hsa_dec : bug16MdpClosureSlots pops sops bobSd1 sc ≤ saT := by
      clear * - hsa_in hsaT; omega
    have hcall_dec := bug16_decrypt_prekey_sym_ok m d hsym_dec
      (spF + 0x320#64) (spF + 0x4d0#64) (spF + 0x220#64) (spF + 0x260#64)
      (storesPtr + 240#64) storesPtr (storesPtr + 200#64) (storesPtr + 80#64) (storesPtr + 120#64)
      (dqCt := .full) (dqR := .full) (dqL := .own Qp.half)
      (dqIdOwn := .full) (dqIdPeers := .full) (dqSpk := .full) (dqOt := .full) (dqLr := .full)
      (entries := entries) (pm := pm) (innerAddrs := pm.message.addresses)
      (rName := rName) (rDev := rDev) (lName := lName) (lDev := lDev)
      (chIdOwn := []) (chIdPeers := []) (chSpk := []) (chOt := []) (chLr := [])
      (physAvail := paT) (slotsAvail := saT) hcst8_ro hcst8_bnd hw
    unfold handshakeDecryptPrekeySym at hcall_dec
    sym_call hcall_dec
    have hcs_dec := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbD
    have hsimd_dec : RunSimdSaved rb0 rbD := runSimdSaved_step hcs_dec hsimd_3
    sym_open_inv as ⟨paF, saF, hpaF, hsaF⟩
    refine reaches_forget_ptsTo spF 40 (by sep_frame; exact Entails.rfl) (by simp) ?_
    sep_rw [storesOwn_unsplit7 pl m.Block storesPtr {} [] [] [] [] [] [(addrTxt, serBytes)]]
    refine reaches_cliAddr_unborrow_raw m.Block (spF + 0x260#64) lCap lPtr lName lDev padMe7
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_open_cliAddr_raw m.Block (spF + 0x220#64) rName rDev
      (by sep_frame; exact Entails.rfl) fun pCap pPtr hp63 _ => ?_
    rw [pksmOwn_eq_drop]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0b7c
    have hstk_drop : 32 + m.freeStackNeed ≤ remCap := by clear * - hstack; omega
    sym_call (cli_drop_glue_pre_key_signal_message_atom_ok m (spF + 0x4d0#64) pm
      pm.message.addresses paF saF hpl.storesDrop (cliAllLoadedCtx_to_storesDrop hctx) hrt hm)
    have hcs_dr := ‹CalleeSavedPreserved _ _›; sym_step; sym_bind_regs rbDr
    refine reaches_merge_uninit2 (spF + 0x4d0#64) (spF + 0x5c8#64) 248 96 (by decide) (by bv_omega)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_recv_post_decrypt_0d94_at (ctx := ctx) m rb0 rbDr spF sretPtr storesPtr lPtr pPtr
        lCap pCap { sessions := [(addrTxt, serBytes)] } none paF saF remCap
        hpl hctx hrt hm hsp_al hsp_bnd hsret hstores (by clear * - hstack; omega) hl63 hp63
        rfl rfl rfl rfl rfl rfl (runSimdSaved_step hcs_dr hsimd_dec)) ?_
    sym_open_inv as ⟨rb1, hsp1, hsimd1⟩
    refine reaches_forget_u64_2 (spF + 0x220#64) (BitVec.ofNat 64 pCap) pPtr
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit2 (spF + 0x220#64) (spF + 0x230#64) 16 16 (by decide) (by bv_omega)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_recv_frame spF (by sep_frame; exact Entails.rfl) ?_
    dsimp only [Option.map]
    have hpa_fin : physFloor ≤ paF := by clear * - hpa_fl hpaT hpaF; omega
    have hsa_fin : slotsFloor ≤ saF := by clear * - hsa_fl hsaT hsaF; omega
    have hpack :
        (CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit callPtr 56 ∗
          ptsToUninit storesPtr 320 ∗ ptsTo inputPtr dqIn (3#8 :: body) ∗
          CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗
          fsEntries .full dirtyEntries ∗ m.Heap paF saF) ⊢
        ∃ₛ pa sa : Nat, ⌜physFloor ≤ pa ∧ slotsFloor ≤ sa⌝ ∗
          CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit callPtr 56 ∗
          ptsToUninit storesPtr 320 ∗ ptsTo inputPtr dqIn (3#8 :: body) ∗
          CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗
          fsEntries .full dirtyEntries ∗ m.Heap pa sa := by
      refine Entails.trans ?_ (sepExists_intro _ paF)
      refine Entails.trans ?_ (sepExists_intro _ saF)
      exact pure_sepConj_intro_left ⟨hpa_fin, hsa_fin⟩ Entails.rfl
    refine Reaches.mono_pre (by sep_rw [hpack]; exact Entails.rfl) ?_
    sym_pack_post [rb1]

set_option maxHeartbeats 600000 in
/-- Verifies clean `cliRunAtom` on the `Bug16` `Call::Recv(alice)` `3#8 :: body` witness path:
returns `Err` (`CliRunResultOwn ... none`) with `fsEntries .full dirtyEntries` committed on disk. -/
theorem bug16_cli_run_recv_prekey_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre)
    (deps : CliMainRunLeafDeps onExit pl ctx m)
    (hpksm : ∀ sretPtr slicePtr dq bs pa sa,
      AbiCallOk onExit (pl.symAddr pksmTryFromSym) ctx
        (pksmTryFromSpec m.Heap m.Block sretPtr slicePtr dq bs pa sa
          pops.tryFromPhys pops.tryFromSlots pops.callStack))
    (hsym_dec : pl.symAddr handshakeDecryptPrekeySym = pl.atomAddr bug16DecryptPrekeyAtom.id)
    (hcst8_ro : ctx ⊢ ptsTo (pl.atomAddr cst8Atom.id) .discarded sessionsDirBytes)
    (hcst8_bnd : (pl.atomAddr cst8Atom.id).toNat + sessionsDirBytes.length ≤ 2 ^ 64)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (addrBs body tape : List (BitVec 8)) (pm : PreKeySignalMessage)
    (spkRec kpkRec : SignedPreKeyRecordStructure) (ourSpkKp : KeyPair) (kp : KyberPayload)
    (kpkPub kpkSec : List (BitVec 8)) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (bobSd0 bobSd1 : ProtoSessionData) (sc : ProtoChainData)
    (localRegId : BitVec 32) (serBytes : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hvalid_id : DirValidRead entries [] [] addressFileBytes)
    (hdg : dirGetOpt entries [] [] addressFileBytes = some addrBs)
    (hutf : utf8Validate addrBs = none)
    (haddr : parseCliAddress uuidTryParse addrBs = some (lName, lDev))
    (hparse : pksmParse body = some pm)
    (hw : Bug16MdpWitnessHyps pops sops entries pm rName rDev lName lDev
      [] [] [] [] [] spkRec kpkRec ourSpkKp kp kpkPub kpkSec
      ourIk ourIdSk bobSd0 bobSd1 sc localRegId serBytes) :
    AbiCallOk onExit (pl.atomAddr cliRunAtom.id) ctx
      (bug16CliRunRecvSpec m pops sops sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqTape
        entries rName rDev body tape bobSd1 sc serBytes physAvail slotsAvail) := by
  have hcode := hrm_to_cli_run hctx
  have vSub := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub0000Atom.id) (startOff := 0x0000) hpl.hrm.no_veneers
  have v05c := vSub cliRunSub0000Atom.id 0x005c; have v084 := vSub cliRunSub0000Atom.id 0x0084
  have v1c8 := vSub cliRunSub0000Atom.id 0x01c8; have v1f4 := vSub cliRunSub0000Atom.id 0x01f4
  have h54_eq :
      (shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000).atomAddr
          lanon_003f00a79e91920624d59726495b7b90_54Atom.id =
        pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id :=
    shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub0000Atom.id
      lanon_003f00a79e91920624d59726495b7b90_54Atom.id 0x0000
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [bug16CliRunRecvSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hx3, hx4, hsret_nz, hsret_al, hsret, hcall_nz, hcall_al, hcall56,
    hstores_nz, hstores_al, hstores, hin_bnd, hin_lt, hbody_cap, hphys_req, hslots_req⟩
  set remCap := bug16CliRunStack m pops sops - 10832
  have hrem_lb : 16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed +
      pops.callStack + (2160 + bug16MdpClosureStack m pops sops) ≤ remCap := by
    dsimp only [remCap, bug16CliRunStack]; omega
  have hstk_free : 96 + m.freeStackNeed ≤ remCap := by clear * - hrem_lb; omega
  have hstk_ca : 1200 + m.mallocStackNeed ≤ remCap := by clear * - hrem_lb; omega
  have hstk_eq : bug16CliRunStack m pops sops = (remCap + 10736) + 96 := by
    dsimp only [remCap, bug16CliRunStack]; omega
  rw [hstk_eq, show pl.atomAddr cliRunAtom.id = pl.atomAddr cliRunAtom.id + 0#64 from
    (BitVec.add_zero _).symm]
  refine Reaches.mono_pre
    (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _)
      (sepConj_mono_left _ (pers_pair Entails.rfl hcode))) ?_
  refine reaches_enter_cliRunSub cliRunSub0000Atom 0x0000 0x000 cliRunSub0000Atom_ok (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  have hrb0 : rb0 = { rb0 with x0 := sretPtr, x1 := callPtr, x2 := storesPtr,
                               x3 := inputPtr, x4 := BitVec.ofNat 64 (3#8 :: body).length } := by
    cases rb0; dsimp only at *; rw [hx0, hx1, hx2, hx3, hx4]
  conv_lhs => rw [show regsOwn rb0 = regsOwn { rb0 with
    x0 := sretPtr, x1 := callPtr, x2 := storesPtr, x3 := inputPtr,
    x4 := BitVec.ofNat 64 (3#8 :: body).length } from congrArg regsOwn hrb0]
  have hstk_split : (remCap + 10736) + 96 = 96 + (4096 + (4096 + (2544 + remCap))) := by
    generalize (remCap : Nat) = rc; clear * -; omega
  sep_rw [Entails.of_eq (congrArg (StackBelow rb0.sp) hstk_split)]
  sym_stack_alloc 96; have hsp96 : 96 ≤ rb0.sp.toNat := by omega
  sym_steps to 0x001c
  sep_rw [show (ptsTo (rb0.sp - 96#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
    ptsTo ((rb0.sp - 96#64) + 16#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
    ptsTo ((rb0.sp - 96#64) + 32#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
    ptsTo ((rb0.sp - 96#64) + 48#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
    ptsTo ((rb0.sp - 96#64) + 64#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
    ptsTo ((rb0.sp - 96#64) + 80#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
    RunSavedRegs (rb0.sp - 96#64) rb0 from Entails.rfl]
  sym_stack_alloc 4096; have ha1 : 4096 ≤ (rb0.sp - 96#64).toNat := by omega
  sym_steps to 0x0024
  refine reaches_forget_ptsTo ((rb0.sp - 96#64) - 4096#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit ((rb0.sp - 96#64) - 4096#64) 8 4088 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  sym_stack_alloc 4096; have ha2 : 4096 ≤ ((rb0.sp - 96#64) - 4096#64).toNat := by omega
  sym_steps to 0x002c
  refine reaches_forget_ptsTo (((rb0.sp - 96#64) - 4096#64) - 4096#64) 8
    (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit (((rb0.sp - 96#64) - 4096#64) - 4096#64) 8 4088 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (((rb0.sp - 96#64) - 4096#64) - 4096#64) 4096 4096 (by decide)
    (by rw [show (((rb0.sp - 96#64) - 4096#64) - 4096#64) + 4096#64 =
      (rb0.sp - 96#64) - 4096#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  sym_stack_alloc 2544
  have ha3 : 2544 ≤ (((rb0.sp - 96#64) - 4096#64) - 4096#64).toNat := by omega
  sym_step
  set spF := (rb0.sp - 96#64) - 10736#64
  have hspF_eq : (((rb0.sp - 96#64) - 4096#64) - 4096#64) - 2544#64 = spF := by
    dsimp only [spF]; bv_omega
  have hstk_cap : 96 + (4096 + (4096 + (2544 + remCap))) - 96 - 4096 - 4096 - 2544 = remCap := by
    generalize (remCap : Nat) = rc; clear * -; omega
  rw [hspF_eq, hstk_cap]
  refine reaches_merge_uninit spF 2544 8192 (by decide)
    (by rw [show spF + 2544#64 = ((rb0.sp - 96#64) - 4096#64) - 4096#64 by
      dsimp only [spF]; bv_omega]; sep_frame; exact Entails.rfl) ?_
  dsimp only [Nat.reduceAdd]
  apply Reaches.assert_pure (φ := remCap ≤ spF.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hspF_rem
  have hsp10736 : 10736 ≤ (rb0.sp - 96#64).toNat := by clear * - ha1 ha2 ha3; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0 hsp96 hsp10736; bv_omega
  have hspF_bnd : spF.toNat + 10736 ≤ 2 ^ 64 := by dsimp only [spF]; clear * - hsp10736; bv_omega
  have hspF_nz : spF ≠ 0#64 := fun h0 => by
    rw [h0] at hspF_rem; clear * - hspF_rem hrem_lb; simp at hspF_rem; omega
  rcases sp_off_props 0x4d0 48 hspF_nz hspF_al hspF_bnd (by decide) (by decide) (by decide) with
    ⟨h4d0_nz, h4d0_al, h4d0_bnd⟩
  rcases sp_off_props 0x1750 32 hspF_nz hspF_al hspF_bnd (by decide) (by decide) (by decide) with
    ⟨_, _, h1750_bnd⟩
  have hro54 := extract_ro_pts_bnd (hrm_ro_54 hctx)
  refine Reaches.mono_pre
    (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _)
      (sepConj_mono_left _ (pers_pair Entails.rfl hro54))) ?_
  sym_open_inv as ⟨h54_bnd⟩
  rw [show lanon_003f00a79e91920624d59726495b7b90_54Atom.bytes = addressFileBytes from rfl] at h54_bnd ⊢
  rw [ptsToUninit_add (addr := spF) (m := 0x4d0) (n := 10736 - 0x4d0) (by decide),
      ptsToUninit_add (addr := spF + 0x4d0#64) (m := 48) (n := 10736 - 0x500) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x005c
  refine reaches_forget_ptsTo spF 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit spF 8 (0x4d0 - 8) (by decide) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [Nat.reduceAdd, StoresOwn]; sym_open_inv as ⟨_⟩
  rw [dirOwn_to_drop m.Block storesPtr 1#64 0 .full [],
      ← emp_sepConj (LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn m.Block storesPtr 1#64 0 .full []),
      ← ptsTo_nil 1#64 .discarded]
  have hpure_path : (1#64 : BitVec 64).toNat + ([] : List (BitVec 8)).length ≤ 2 ^ 64 := by decide
  have hpure_dg : DIR_GET_PHYS ≤ physAvail ∧ DIR_GET_SLOTS ≤ slotsAvail := by
    dsimp only [bug16CliRunPhys, bug16CliRunSlots] at hphys_req hslots_req; omega
  have hstk_dg :
      (LibsignalBinary.Proofs.Cli.StoresDefs.dirGetSpec m (spF + 0x4d0#64) storesPtr 1#64
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id)
        .full .discarded .discarded .full entries [] [] addressFileBytes
        physAvail slotsAvail).stackNeed ≤ remCap := by
    dsimp only [LibsignalBinary.Proofs.Cli.StoresDefs.dirGetSpec]; clear * - hrem_lb
    generalize (remCap : Nat) = rc at hrem_lb ⊢; simp only [Nat.max_def]; split_ifs <;> omega
  simp only [h54_eq]
  sym_call (liftRunAtomOk cliRunSub0000Atom 0x0000
    (deps.dir_get_ok (spF + 0x4d0#64) storesPtr 1#64
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id)
      .full .discarded .discarded .full entries [] [] addressFileBytes physAvail slotsAvail))
  have hcs_dg := ‹CalleeSavedPreserved _ _›
  have hsimd_dg := runSimdSaved_step hcs_dg (runSimdSaved_refl rb0)
  rw [ptsTo_nil 1#64 .discarded, ← dirOwn_to_drop m.Block storesPtr 1#64 0 .full []]
  refine reaches_drop_ro
    (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) .discarded addressFileBytes)
    (by sep_frame; exact Entails.rfl) ?_
  have hfold_st :
      (DirOwn m.Block storesPtr 1#64 0 .full [] ∗
        DirOwn m.Block (storesPtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full [] ∗
        DirOwn m.Block (storesPtr + 80#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full [] ∗
        DirOwn m.Block (storesPtr + 120#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full [] ∗
        DirOwn m.Block (storesPtr + 160#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full [] ∗
        DirOwn m.Block (storesPtr + 200#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full [] ∗
        DirOwn m.Block (storesPtr + 240#64) (pl.atomAddr cst8Atom.id) 8 .full [] ∗
        DirOwn m.Block (storesPtr + 280#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full []) ⊢
      StoresOwn pl m.Block storesPtr .full {} := pure_sepConj_intro_left hstores (by sep_cancel)
  sep_rw [hfold_st]
  set pa1 := physAvail - DIR_GET_PHYS; set sa1 := slotsAvail - DIR_GET_SLOTS
  rw [hdg]; dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.ResultNeg2AnyErrOwn]
  sym_open_inv as ⟨tail16, _, _, htail16⟩
  sep_rw [rustVecU8Own_open_slice m.Block ((spF + 0x4d0#64) + 8#64) .full addrBs]
  sym_open_inv as ⟨aCap, aPtr, _, ha_le, ha63, ha_ne, ha_bnd, ha_sl_bnd⟩
  have ha64 : aCap < 2 ^ 64 := Nat.lt_trans ha63 (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd,
    show resultOkNeg2Word = 0xfffffffffffffffe#64 from rfl]
  sym_steps to 0x0074; sym_branch _hbr_ok; sym_steps to 0x0084
  refine reaches_forget_u64 (spF + 0x4d0#64) 0xfffffffffffffffe#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64_3 (spF + 0x4d8#64) (BitVec.ofNat 64 aCap) aPtr
    (BitVec.ofNat 64 addrBs.length)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (spF + 0x4f0#64) 16 (by sep_frame; exact Entails.rfl) htail16 ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 8 24 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 24) (n := 8) (by decide)]
  refine reaches_merge_uninit ((spF + 0x4d0#64) + 24#64) 8 16 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_call (liftRunSymOk cliRunSub0000Atom 0x0000
    (from_utf8_sym_ok aPtr (spF + 0x4d0#64) .full addrBs hpl.hrm.runtime hrt))
  have hcs_u8 := ‹CalleeSavedPreserved _ _›; have hsimd_u8 := runSimdSaved_step hcs_u8 hsimd_dg
  rw [hutf]; dsimp only [FromUtf8ResultOwn]
  rw [ptsToU64_eq_u32_pair (spF + 0x4d0#64) .full 0#64]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, show (0#64 : BitVec 64).truncate 32 = 0#32 from rfl]
  sym_steps to 0x008c; sym_branch _htbz
  refine reaches_forget_u32 (spF + 0x4d0#64) 0#32 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x4d4#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64_2 (spF + 0x4d8#64) aPtr (BitVec.ofNat 64 addrBs.length)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 4 4 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 8 16 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 24 24 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 48 (10736 - 0x500) (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x4d0 (10736 - 0x4d0) (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  rw [ptsToUninit_add (addr := spF) (m := 0x1750) (n := 10736 - 0x1750) (by decide),
      ptsToUninit_add (addr := spF + 0x1750#64) (m := 32) (n := 10736 - 0x1770) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x01c8; try dsimp only [Nat.reduceAdd]
  have hal_p := optAllocPhysCost_le_bound (cliAddressAllocLen_le_40 addrBs)
  have hal_s := optAllocSlotsCost_le_32 (LibsignalBinary.Proofs.Cli.MainRunDefs.cliAddressAllocLen addrBs)
  have hpure_ca : addrBs.length < 2 ^ 63 ∧ (spF + 0x1750#64).toNat + 32 ≤ 2 ^ 64 ∧
      aPtr.toNat + addrBs.length ≤ 2 ^ 64 ∧
      optAllocPhysCost (LibsignalBinary.Proofs.Cli.MainRunDefs.cliAddressAllocLen addrBs) ≤ pa1 ∧
      optAllocSlotsCost (LibsignalBinary.Proofs.Cli.MainRunDefs.cliAddressAllocLen addrBs) ≤ sa1 :=
    ⟨Nat.lt_of_le_of_lt ha_le ha63, h1750_bnd, ha_sl_bnd,
      by dsimp only [pa1, bug16CliRunPhys] at hphys_req ⊢; omega,
      by dsimp only [sa1, bug16CliRunSlots] at hslots_req ⊢; omega⟩
  sym_call (liftRunAtomOk cliRunSub0000Atom 0x0000
    (deps.cli_address_ok (spF + 0x1750#64) aPtr .full addrBs pa1 sa1))
  have hcs_ca := ‹CalleeSavedPreserved _ _›; have hsimd_ca := runSimdSaved_step hcs_ca hsimd_u8
  set pa2 := pa1 - optAllocPhysCost (LibsignalBinary.Proofs.Cli.MainRunDefs.cliAddressAllocLen addrBs)
  set sa2 := sa1 - optAllocSlotsCost (LibsignalBinary.Proofs.Cli.MainRunDefs.cliAddressAllocLen addrBs)
  refine reaches_vecTail_to_raw m.Block aCap aPtr addrBs ha_le ha_ne ha_bnd
    (by sep_frame; exact Entails.rfl) ?_
  rw [haddr]; dsimp only [CliOptAddressOwn, CliAddressOwn]; sym_open_inv as ⟨padMe7, _, hpadMe7⟩
  sep_rw [rustVecU8Own_open_slice m.Block (spF + 0x1750#64) .full lName]
  sym_open_inv as ⟨lCap, lPtr, _, hl_le, hl63, hl_ne, hl_bnd, _⟩
  have hl16 : (leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7)).length = 16 := by
    simp [hpadMe7]
  have hqTail :
      leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7)) 0) =
        leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7) := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by rw [Nat.zero_add, hl16]),
      List.drop_zero, List.take_of_length_le (Nat.le_of_eq hl16)]
  generalize word128OfBytesLE (leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7)) 0 =
    qTail at hqTail
  have h1760_eq :
      ptsToU64 ((spF + 0x1750#64) + 16#64) .full (BitVec.ofNat 64 lName.length) ∗
        ptsToU8 ((spF + 0x1750#64) + 24#64) .full lDev ∗
        ptsTo ((spF + 0x1750#64) + 25#64) .full padMe7 =
      ptsTo (spF + 0x1760#64) .full (leBytes128 qTail) := by
    rw [hqTail]; dsimp only [ptsToU64, ptsToU8]
    have hcat : [lDev] ++ padMe7 = lDev :: padMe7 := rfl; symm
    rw [← hcat, ptsTo_append (addr := spF + 0x1760#64) (by simp [hpadMe7]),
      ptsTo_append (addr := (spF + 0x1760#64) +
        BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 lName.length)).length) (by simp [hpadMe7])]
    simp only [AtomSep.length_leBytes64, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq h1760_eq]
  rw [ptsToUninit_add (addr := spF) (m := 0x1d0) (n := 0x1750 - 0x1d0) (by decide),
      ptsToUninit_add (addr := spF + 0x1d0#64) (m := 16) (n := 0x1750 - 0x1e0) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x01d4; sym_branch hcmn_l
  · exfalso; have : BitVec.ofNat 64 lCap + 1#64 ≠ 0#64 := by bv_omega
    exact this (beq_iff_eq.mp hcmn_l)
  · sym_steps to 0x01e4
    refine reaches_forget_u64_2 (spF + 0x1750#64) (BitVec.ofNat 64 lCap) lPtr
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x1760#64) 16 (by sep_frame; exact Entails.rfl)
      (AtomSep.length_leBytes128 qTail) ?_
    refine reaches_merge_uninit (spF + 0x1750#64) 16 16 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x1750#64) 32 (10736 - 0x1770) (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x1e0#64) (0x1750 - 0x1e0) (10736 - 0x1750) (by decide)
      (by simp only [BitVec.add_assoc]; sep_frame; exact Entails.rfl) ?_
    have hdisp : ∀ (rbDisp : MachineRegs),
        rbDisp.sp = spF → rbDisp.x19 = storesPtr → rbDisp.x20 = sretPtr →
        rbDisp.x21 = BitVec.ofNat 64 lCap → rbDisp.x23 = inputPtr →
        rbDisp.x24 = BitVec.ofNat 64 (3#8 :: body).length → rbDisp.x25 = callPtr →
        rbDisp.x28 = lPtr → RunSimdSaved rb0 rbDisp →
        Reaches onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000).atomAddr
            cliRunSub0000Atom.id + 0x01f8#64)
          (ctx ∗ CodeAtomLoaded cliRunSub0000Atom
              (shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000) ∗
            CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbDisp ∗ StackBelow spF remCap ∗
            RunSavedRegs (rb0.sp - 96#64) rb0 ∗
            ptsToUninit spF 0x1d0 ∗ ptsToU128 (spF + 0x1d0#64) .full qTail ∗
            ptsToUninit (spF + 0x1e0#64) (10736 - 0x1e0) ∗
            ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
            ptsToUninit sretPtr 344 ∗ CliCallOwn m.Block callPtr .full (.recv rName rDev) ∗
            StoresOwn pl m.Block storesPtr .full {} ∗ ptsTo inputPtr dqIn (3#8 :: body) ∗
            CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
            fdCredit 1 ∗ fsEntries .full entries ∗ m.Heap pa2 sa2)
          (AbiRetPost rb0 ((remCap + 10736) + 96)
            (let addrTxt := addressTextBytes rName rDev
             let dirtyEntries := bug16WriteEntries entries sessionsDirBytes addrTxt serBytes
             ∃ₛ paF saF : Nat,
               ⌜physAvail - bug16CliRunPhys pops sops bobSd1 sc ≤ paF ∧
                 slotsAvail - bug16CliRunSlots pops sops bobSd1 sc ≤ saF⌝ ∗
               CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit callPtr 56 ∗
               ptsToUninit storesPtr 320 ∗ ptsTo inputPtr dqIn (3#8 :: body) ∗
               CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗
               fsEntries .full dirtyEntries ∗ m.Heap paF saF)) := by
      intro rbDisp hspD hx19D hx20D hx21D hx23D hx24D hx25D hx28D hsimdD
      have hrbD : rbDisp = { rbDisp with
          sp := spF, x19 := storesPtr, x20 := sretPtr,
          x21 := BitVec.ofNat 64 lCap, x23 := inputPtr,
          x24 := BitVec.ofNat 64 (3#8 :: body).length, x25 := callPtr, x28 := lPtr } := by
        cases rbDisp; dsimp only at *; rw [hspD, hx19D, hx20D, hx21D, hx23D, hx24D, hx25D, hx28D]
      rw [hrbD]; dsimp only [CliCallOwn]; sym_open_inv as ⟨tailC, _, htailC⟩
      simp only [show speTagBaseWord + 3#64 = 0x8000000000000003#64 from rfl]
      sym_steps to 0x0218; sym_branch _hgt
      refine reaches_exit_cliRunSub_bv cliRunSub0000Atom 0x0000 0x04b0#64 0x04b0#64 rfl
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_enter_cliRunSub cliRunSub04b0Atom 0x04b0 0x000 cliRunSub04b0Atom_ok
        (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x004; sym_branch _hne
      refine reaches_exit_cliRunSub_bv cliRunSub04b0Atom 0x04b0 0x2f4#64 0x07a4#64 rfl
        (by sep_frame; exact Entails.rfl) ?_
      rw [show (0x8000000000000003#64 : BitVec 64) = speTagBaseWord + 3#64 from rfl]
      sep_rw [repack_call_recv m.Block hcall56 htailC]; sym_bind_regs rbRec
      refine Reaches.mono_pre (by sep_perm)
        (run_finish_2c84 rb0 remCap hsp0 hsp96 hsp10736
          (b16_recv_07a4_to_2c84_at m pops sops d hpksm hsym_dec hcst8_ro hcst8_bnd
            rb0 rbRec spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr lCap qTail padMe7
            dqIn dqTape entries rName rDev lName lDev body tape pm
            spkRec kpkRec ourSpkKp kp kpkPub kpkSec ourIk ourIdSk bobSd0 bobSd1 sc
            localRegId serBytes pa2 sa2
            (physAvail - bug16CliRunPhys pops sops bobSd1 sc)
            (slotsAvail - bug16CliRunSlots pops sops bobSd1 sc) remCap
            hpl hctx hrt hm hspF_nz hspF_al hspF_bnd hsret hstores_nz hstores_al hstores
            hin_bnd hin_lt hbody_cap hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail
            (by clear * - hrem_lb; omega) hparse hw
            (by dsimp only [pa2, pa1, bug16CliRunPhys] at hphys_req hal_p ⊢; omega)
            (by dsimp only [sa2, sa1, bug16CliRunSlots] at hslots_req hal_s ⊢; omega)
            (by dsimp only [pa2, pa1, bug16CliRunPhys] at hphys_req hal_p ⊢; omega)
            (by dsimp only [sa2, sa1, bug16CliRunSlots] at hslots_req hal_s ⊢; omega)
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimdD))
    sym_branch hcbzA
    · have ha0 : aCap = 0 := (ofNat64_eq_zero_iff ha64).mp hcbzA
      subst ha0; rw [rawHeapBuf_zero, emp_sepConj]; sym_bind_regs rbDisp
      exact Reaches.mono_pre (by dsimp only [ptsToU128]; sep_cancel)
        (hdisp rbDisp rfl rfl rfl rfl rfl rfl rfl rfl hsimd_ca)
    · have ha_nz : aCap ≠ 0 := fun h0 => by subst h0; simp at hcbzA
      refine reaches_raw_ne_zero m.Block aPtr ha_nz (by sep_frame; exact Entails.rfl) fun _ => ?_
      sym_steps to 0x01f4
      sym_call (liftRunSymOk cliRunSub0000Atom 0x0000
        (dealloc_no_refund_in_runtime_ctx m aPtr aCap pa2 sa2 hpl.storesDrop hrt hm))
      have hcs_da := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbDisp
      exact Reaches.mono_pre (by dsimp only [ptsToU128]; sep_cancel)
        (hdisp rbDisp rfl rfl rfl rfl rfl rfl rfl rfl (runSimdSaved_step hcs_da hsimd_ca))

/-! ## 4. Clean `main` Wrapper (`+0x000 → +0x7ac → bug16_cli_run → +0xb28 → exit 1`) -/

private def RustVecU8BufTail (block : BitVec 64 → Nat → SepProp) (cap : Nat) (ptr : BitVec 64)
    (bs : List (BitVec 8)) : SepProp :=
  if cap = 0 then ⌜bs = [] ∧ ptr ≠ 0#64⌝
  else ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + cap ≤ USER_VA_LIMIT ∧ ptr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap

private theorem rustVecU8Buf_open_ptsTo (block : BitVec 64 → Nat → SepProp) (cap : Nat)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Buf block cap ptr bs ⊢
      ⌜ptr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length ≤ cap⌝ ∗
      ptsTo ptr .full bs ∗ RustVecU8BufTail block cap ptr bs := by
  unfold RustVecU8Buf RustVecU8BufTail; by_cases hc : cap = 0
  · subst hc; simp only [↓reduceIte]; refine AtomSep.pure_elim fun ⟨hbs, hnz⟩ => ?_; subst hbs
    exact pure_sepConj_intro_left ⟨by have := ptr.isLt; simp; omega, Nat.zero_le _⟩
      (by rw [ptsTo_nil, emp_sepConj]; exact AtomSep.pure_intro ⟨rfl, hnz⟩)
  · simp only [hc, ↓reduceIte]; apply pure_sepConj_elim_left; intro ⟨hle, hc63, hnz, hal, hva, hbnd⟩
    refine pure_sepConj_intro_left ⟨by omega, hle⟩ ?_
    refine Entails.trans ?_
      (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hle, hc63, hnz, hal, hva, hbnd⟩ Entails.rfl))
    sep_cancel

private theorem rustVecU8Buf_close_ptsTo (block : BitVec 64 → Nat → SepProp) (cap : Nat)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    (ptsTo ptr .full bs ∗ RustVecU8BufTail block cap ptr bs) ⊢ RustVecU8Buf block cap ptr bs := by
  unfold RustVecU8Buf RustVecU8BufTail; by_cases hc : cap = 0
  · subst hc; simp only [↓reduceIte]; rw [AtomSep.sepConj_comm]
    apply pure_sepConj_elim_left; intro ⟨hbs, hnz⟩; subst hbs; rw [ptsTo_nil]
    exact AtomSep.pure_intro ⟨rfl, hnz⟩
  · simp only [hc, ↓reduceIte]; rw [AtomSep.sepConj_comm, sepConj_assoc]
    apply pure_sepConj_elim_left; intro hp; exact pure_sepConj_intro_left hp (by sep_perm)

private theorem forget_err_frame (spF w40 w48 w58 : BitVec 64) {tail336 : List (BitVec 8)}
    (htail : tail336.length = 336) :
    (ptsTo (spF + 0x40#64) .full (leBytes64 w40) ∗ ptsTo (spF + 0x48#64) .full (leBytes64 w48) ∗
      ptsTo (spF + 0x58#64) .full (leBytes64 w58) ∗ ptsToUninit (spF + 0x60#64) 24 ∗
      ptsToUninit (spF + 0x78#64) 56 ∗ ptsToUninit (spF + 0xb0#64) 264 ∗
      ptsToU64 (spF + 0x1b8#64) .full vecNoneNicheWord ∗
      ptsTo ((spF + 0x1b8#64) + 8#64) .full tail336 ∗
      ptsToUninit (spF + 0x310#64) 320 ∗ ptsToUninit (spF + 0x450#64) 48) ⊢
      |==> (ptsToUninit (spF + 0x40#64) 16 ∗ ptsToUninit (spF + 0x58#64) 1064) := by
  unfold ptsToU64
  have u40 := AtomSep.ptsTo_uninit_of_full (spF + 0x40#64) (leBytes64 w40)
  have u48 := AtomSep.ptsTo_uninit_of_full (spF + 0x48#64) (leBytes64 w48)
  have u58 := AtomSep.ptsTo_uninit_of_full (spF + 0x58#64) (leBytes64 w58)
  have u1b8 := AtomSep.ptsTo_uninit_of_full (spF + 0x1b8#64) (leBytes64 vecNoneNicheWord)
  have u1c0 := AtomSep.ptsTo_uninit_of_full ((spF + 0x1b8#64) + 8#64) tail336
  rw [show (leBytes64 w40).length = 8 from rfl] at u40
  rw [show (leBytes64 w48).length = 8 from rfl] at u48
  rw [show (leBytes64 w58).length = 8 from rfl] at u58
  rw [show (leBytes64 vecNoneNicheWord).length = 8 from rfl] at u1b8
  rw [htail] at u1c0
  rw [ptsToUninit_add (addr := spF + 0x40#64) (m := 8) (n := 8) (by decide),
      show (spF + 0x40#64) + 8#64 = spF + 0x48#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 0x58#64) (m := 8) (n := 1056) (by decide),
      show (spF + 0x58#64) + 8#64 = spF + 0x60#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 0x60#64) (m := 24) (n := 1032) (by decide),
      show (spF + 0x60#64) + BitVec.ofNat 64 24 = spF + 0x78#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 0x78#64) (m := 56) (n := 976) (by decide),
      show (spF + 0x78#64) + BitVec.ofNat 64 56 = spF + 0xb0#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 0xb0#64) (m := 264) (n := 712) (by decide),
      show (spF + 0xb0#64) + BitVec.ofNat 64 264 = spF + 0x1b8#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 0x1b8#64) (m := 8) (n := 704) (by decide),
      ptsToUninit_add (addr := (spF + 0x1b8#64) + 8#64) (m := 336) (n := 368) (by decide),
      show ((spF + 0x1b8#64) + 8#64) + BitVec.ofNat 64 336 = spF + 0x310#64 by
        rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 0x310#64) (m := 320) (n := 48) (by decide),
      show (spF + 0x310#64) + BitVec.ofNat 64 320 = spF + 0x450#64 by rw [BitVec.add_assoc]; rfl]
  sep_frame

private theorem msp_inspect {rb0 a b : MachineRegs} (h : MainSimdPreserved rb0 a)
    (hs : b.simd = a.simd) : MainSimdPreserved rb0 b := by
  unfold MainSimdPreserved at h ⊢; rwa [hs]

/-- Physical heap budget for `bug16MainRecvSpec`. -/
@[expose] def bug16MainPhys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (bobSd1 : ProtoSessionData) (sc : ProtoChainData) : Nat :=
  4 * IO_STEP_PHYS + 2 * IO_CALL_PHYS + bug16CliRunPhys pops sops bobSd1 sc

/-- VA-slot budget for `bug16MainRecvSpec`. -/
@[expose] def bug16MainSlots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (bobSd1 : ProtoSessionData) (sc : ProtoChainData) : Nat :=
  4 * IO_STEP_SLOTS + 2 * IO_CALL_SLOTS + bug16CliRunSlots pops sops bobSd1 sc

/-- `AbiSpec` for `main` (`pl.symAddr cliMainSym`) on the `Bug16` `recv <alice>` witness:
returns exit code `1#64`, empty `stdout` (`prevOut`), and `fsEntries .full dirtyEntries`! -/
@[expose] def bug16MainRecvSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (argv0Ptr : BitVec 64) (peerAddrText : String)
    (pairs : List (BitVec 64 × List (BitVec 8))) (entries : FsPath → Option FsEntry)
    (coinsBs body prevOut : List (BitVec 8))
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (bobSd1 : ProtoSessionData) (sc : ProtoChainData) (serBytes : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := mainStackNeed m (bug16CliRunStack m pops sops)
  pre := fun rb =>
    let v : ValidCliArgv := .recv peerAddrText
    ⌜rb.x0 = BitVec.ofNat 64 (pairs.length + 1) ∧ rb.x1 = argv0Ptr ∧
      pairs.length = v.rawArgs.length ∧
      (∀ k (hk : k < pairs.length) (hk' : k < v.rawArgs.length),
        pairs[k].2 = bytesOfString v.rawArgs[k]) ∧
      (∀ a ∈ v.rawArgs, PrintableAsciiArg a) ∧ ArgvFitsInitialStack v.rawArgs ∧
      (argv0Ptr + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 ∧
      entries (normalizePath (cStringOfBytes coinsPathBytes)) = some (.file coinsBs) ∧
      parseCliAddress uuidTryParse v.addrBytes = some (rName, rDev) ∧
      coinsBs.length ≤ FILE_CAP ∧ (3#8 :: body).length ≤ STDIN_CAP ∧
      bug16MainPhys pops sops bobSd1 sc ≤ physAvail ∧
      bug16MainSlots pops sops bobSd1 sc ≤ slotsAvail⌝ ∗
    CliArgvCstrsOwn (argv0Ptr + 8#64) pairs ∗ CoinsGlobalsOwn pl 1#64 0 ∗
    stdinStream (3#8 :: body) ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗
    fsEntries .full entries ∗ stdoutStream prevOut ∗ m.Heap physAvail slotsAvail
  post := fun _ rbOut =>
    let addrTxt := addressTextBytes rName rDev
    let dirtyEntries := bug16WriteEntries entries sessionsDirBytes addrTxt serBytes
    ∃ₛ (pa' sa' : Nat) (cPtr : BitVec 64) (stdinRem : SepProp),
      ⌜physAvail - bug16MainPhys pops sops bobSd1 sc ≤ pa' ∧
        slotsAvail - bug16MainSlots pops sops bobSd1 sc ≤ sa' ∧
        rbOut.x0 = 1#64⌝ ∗
      m.Heap pa' sa' ∗ CoinsState pl .discarded cPtr coinsBs ∗ stdinRem ∗
      CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries .full dirtyEntries ∗ stdoutStream prevOut

#derive_abi_frames bug16MainRecvSpec

set_option maxHeartbeats 600000 in
/-- Verifies `main` (`pl.symAddr cliMainSym`) on the `Bug16` `recv <alice>` witness: exits with
`x0 = 1#64`, unchanged `stdout`, and `fsEntries .full dirtyEntries` committed on disk! -/
theorem bug16_cli_exec_main_recv_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    {rd re rp rs abortRunEnv}
    (mainDeps : MainCalleeDeps onExit pl ctx m rd re rp rs (bug16CliRunStack m pops sops) abortRunEnv)
    (d : Bug16MdpDeps pl ctx m F K pops sops abortPre)
    (leafDeps : CliMainRunLeafDeps onExit pl ctx m)
    (hpksm : ∀ sretPtr slicePtr dq bs pa sa,
      AbiCallOk onExit (pl.symAddr pksmTryFromSym) ctx
        (pksmTryFromSpec m.Heap m.Block sretPtr slicePtr dq bs pa sa
          pops.tryFromPhys pops.tryFromSlots pops.callStack))
    (hsym_dec : pl.symAddr handshakeDecryptPrekeySym = pl.atomAddr bug16DecryptPrekeyAtom.id)
    (hcst8_ro : ctx ⊢ ptsTo (pl.atomAddr cst8Atom.id) .discarded sessionsDirBytes)
    (hcst8_bnd : (pl.atomAddr cst8Atom.id).toNat + sessionsDirBytes.length ≤ 2 ^ 64)
    (argv0Ptr : BitVec 64) (peerAddrText : String)
    (pairs : List (BitVec 64 × List (BitVec 8))) (entries : FsPath → Option FsEntry)
    (coinsBs body prevOut : List (BitVec 8))
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (addrBs : List (BitVec 8)) (pm : PreKeySignalMessage)
    (spkRec kpkRec : SignedPreKeyRecordStructure) (ourSpkKp : KeyPair) (kp : KyberPayload)
    (kpkPub kpkSec : List (BitVec 8)) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (bobSd0 bobSd1 : ProtoSessionData) (sc : ProtoChainData)
    (localRegId : BitVec 32) (serBytes : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hvalid_id : DirValidRead entries [] [] addressFileBytes)
    (hdg : dirGetOpt entries [] [] addressFileBytes = some addrBs)
    (hutf : utf8Validate addrBs = none)
    (haddr : parseCliAddress uuidTryParse addrBs = some (lName, lDev))
    (hparse : pksmParse body = some pm)
    (hw : Bug16MdpWitnessHyps pops sops entries pm rName rDev lName lDev
      [] [] [] [] [] spkRec kpkRec ourSpkKp kp kpkPub kpkSec
      ourIk ourIdSk bobSd0 bobSd1 sc localRegId serBytes) :
    AbiCallOk onExit (pl.symAddr cliMainSym) ctx
      (bug16MainRecvSpec m pops sops argv0Ptr peerAddrText pairs entries coinsBs body prevOut
        rName rDev bobSd1 sc serBytes physAvail slotsAvail) := by
  unfold cliMainSym; rw [mainDeps.placement.cli.sym_main]
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0_al; dsimp only [bug16MainRecvSpec]
  apply Reaches.assert_pure
    (φ := mainStackNeed m (bug16CliRunStack m pops sops) ≤ rb0.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame); intro hsp0_bnd
  refine reaches_pure_4th fun ⟨hx0, hx1, hpairs_len, hpairs_bs, hascii, hfit, hargv_bnd,
      hcoins_ent, hparse_addr, hcoins_cap, hstdin_cap, hphys_all, hslots_all⟩ => ?_
  let v : ValidCliArgv := .recv peerAddrText
  let ctx' : SepProp := ctx ∗ CliArgvCstrsOwn (argv0Ptr + 8#64) pairs
  have deps' := mainCalleeDeps_mono_ctx
    (sepConj_elim_left ctx (CliArgvCstrsOwn (argv0Ptr + 8#64) pairs)) mainDeps
  have hctx_argv : ctx' ⊢ CliArgvCstrsOwn (argv0Ptr + 8#64) pairs := sepConj_elim_right _ _
  have hne : 1 ≤ pairs.length := by simp [ValidCliArgv.rawArgs] at hpairs_len; omega
  have hn_le : pairs.length ≤ 2048 := by simp [ValidCliArgv.rawArgs] at hpairs_len; omega
  unfold bug16MainPhys at hphys_all; unfold bug16MainSlots at hslots_all
  let addrTxt := addressTextBytes rName rDev
  let dirtyEntries := bug16WriteEntries entries sessionsDirBytes addrTxt serBytes
  let postRes : MachineRegs → SepProp := fun rbOut =>
    ∃ₛ (pa' sa' : Nat) (cPtr : BitVec 64) (stdinRem : SepProp),
      ⌜physAvail - bug16MainPhys pops sops bobSd1 sc ≤ pa' ∧
        slotsAvail - bug16MainSlots pops sops bobSd1 sc ≤ sa' ∧
        rbOut.x0 = 1#64⌝ ∗
      m.Heap pa' sa' ∗ CoinsState pl .discarded cPtr coinsBs ∗ stdinRem ∗
      CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries .full dirtyEntries ∗ stdoutStream prevOut
  refine reaches_perm (main_parse_valid_ok deps' v (rb0 := rb0) (argv0Ptr := argv0Ptr)
    (pairs := pairs) (physAvail := physAvail) (slotsAvail := slotsAvail)
    (rest := CoinsGlobalsOwn pl 1#64 0 ∗ stdinStream (3#8 :: body) ∗ CliHwStorageInv pl ∗
      fdCredit 1 ∗ fsEntries .full entries ∗ stdoutStream prevOut)
    (postRes := postRes)
    hsp0_al hsp0_bnd hx0 hx1 hpairs_len (fun k hk => hpairs_bs k hk (hpairs_len ▸ hk))
    hascii hfit hargv_bnd hctx_argv (by omega) (by omega)
    (fun hnone => by rw [hparse_addr] at hnone; cases hnone)
    (fun peerName peerDev hsome cstrBufPtr strBufPtr strCap pa1 sa1 rb550 hpa1 hsa1
        hs5 h29_5 h19_5 h20_5 h23_5 h24_5 hsm5 => ?_)) (by sep_perm)
  have hpeq : peerName = rName ∧ peerDev = rDev := by
    rw [hsome] at hparse_addr; simpa using hparse_addr
  rcases hpeq with ⟨hpn, hpd⟩; subst peerName; subst peerDev
  refine reaches_perm (main_post_parse_to_7ac deps' v (rb0 := rb0) (rb550 := rb550)
    (cstrBufPtr := cstrBufPtr) (strBufPtr := strBufPtr) (strCap := strCap)
    (pa0 := pa1) (sa0 := sa1) (peerName := rName) (origStdin := 3#8 :: body) (peerDev := rDev)
    (entries := entries) (rawCoins? := some coinsBs) (pairs := pairs)
    (rest := CliHwStorageInv pl ∗ stdoutStream prevOut) (postRes := postRes)
    hsp0_al hsp0_bnd hne hn_le (by omega) (by omega) hcoins_ent
    hs5 h29_5 h19_5 h20_5 h23_5 h24_5 hsm5
    (fun hbad => by
      exfalso; rcases hbad with hnc | hnw
      · exact hnc hcoins_cap
      · simp [v, validWithinStdinCap] at hnw; simp only [List.length_cons] at hstdin_cap; omega)
    (fun _ _ hvs => by simp [v, validIsSend] at hvs)
    (fun _ _ _ inCap pa2 sa2 inPtr cPtr w40 w48 w58 stdinRem rb7ac hic hpa2 hsa2
        hs7 a0 a1 a2 a3 a4 a19 a20 a22 a23 a24 a29 hsm7 => ?_)) (by sep_perm)
  have hcode_ctx : ctx ⊢ CodeAtomLoaded mainAtom pl := mainDeps.mainCode
  have hcode : (ctx ∗ CliArgvCstrsOwn (argv0Ptr + 8#64) pairs) ⊢ CodeAtomLoaded mainAtom pl :=
    deps'.mainCode
  have hven_7ac := deps'.placement.hrm.no_veneers mainAtom.id 0x7ac
  obtain ⟨_, hspF_al, hspF_ge, _, hspF_bnd⟩ := spF_props m (bug16CliRunStack m pops sops)
    hsp0_al hsp0_bnd
  set spF := rb0.sp - 1248#64
  obtain ⟨hsret_nz, hsret_al, hsret_bnd⟩ := spF_off_props 0x1b8 344 hspF_al hspF_ge hspF_bnd
  obtain ⟨hcall_nz, hcall_al, hcall_bnd⟩ := spF_off_props 0x78 56 hspF_al hspF_ge hspF_bnd
  obtain ⟨hst_nz, hst_al, hst_bnd⟩ := spF_off_props 0x310 320 hspF_al hspF_ge hspF_bnd
  have hrun_stk : bug16CliRunStack m pops sops ≤ mainStackRem m (bug16CliRunStack m pops sops) := by
    dsimp [mainStackRem]; omega
  have hcin_lt : inCap < 2 ^ 63 := by unfold STDIN_CAP at hic; omega
  have hbody_cap : body.length ≤ 2097152 := by
    unfold STDIN_CAP at hstdin_cap; simp only [List.length_cons] at hstdin_cap; omega
  have hin30 : (3#8 :: body).length < 2 ^ 30 := by
    unfold STDIN_CAP at hstdin_cap; omega
  dsimp only [v, validEffInput, ValidCliArgv.toCallVal, Option.getD] at a4 ⊢
  refine reaches_ent1 (rustVecU8Buf_open_ptsTo m.Block inCap inPtr (3#8 :: body))
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hin_bnd, _⟩
  let rb_in : MachineRegs := { rb7ac with
    sp := spF, x0 := spF + 0x1b8#64, x1 := spF + 0x78#64, x2 := spF + 0x310#64,
    x3 := inPtr, x4 := BitVec.ofNat 64 (3#8 :: body).length, x19 := cstrBufPtr,
    x20 := spF + 0x310#64, x22 := spF + 0x310#64, x23 := spF + 0x78#64,
    x24 := BitVec.ofNat 64 pairs.length, x29 := rb0.sp - 96#64 }
  have hrb_eq : rb7ac = rb_in := by
    cases rb7ac; dsimp only [rb_in] at hs7 a0 a1 a2 a3 a4 a19 a20 a22 a23 a24 a29 ⊢
    rw [hs7, a0, a1, a2, a3, a4, a19, a20, a22, a23, a24, a29]
  rw [show regsOwn rb7ac = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  have hpa_run : bug16CliRunPhys pops sops bobSd1 sc ≤ pa2 := by omega
  have hsa_run : bug16CliRunSlots pops sops bobSd1 sc ≤ sa2 := by omega
  sym_call (AbiCallOk.mono_ctx
    (sepConj_elim_left ctx (CliArgvCstrsOwn (argv0Ptr + 8#64) pairs))
    (bug16_cli_run_recv_prekey_err_ok m pops sops d leafDeps hpksm hsym_dec hcst8_ro hcst8_bnd
      mainDeps.placement mainDeps.loadedCtx mainDeps.runtimeCtx mainDeps.mallocCtx
      (spF + 0x1b8#64) (spF + 0x78#64) (spF + 0x310#64) inPtr cPtr .full .discarded
      entries rName rDev lName lDev addrBs body coinsBs pm spkRec kpkRec ourSpkKp kp
      kpkPub kpkSec ourIk ourIdSk bobSd0 bobSd1 sc localRegId serBytes pa2 sa2
      hvalid_id hdg hutf haddr hparse hw))
  have hsm7b0 := mainSimdPreserved_step hsm7 hcs; clear hcs
  dsimp only [CliRunResultOwn]
  sym_open_inv as ⟨pa3, sa3, tail336, hpa3, hsa3, _, htail336⟩
  refine reaches_ent1 (rustVecU8Buf_close_ptsTo m.Block inCap inPtr (3#8 :: body))
    (by sep_frame; exact Entails.rfl) ?_
  unfold ptsToU64; sym_steps 2; sym_branch hbr_err
  refine reaches_bupd_focus (forget_err_frame spF w40 w48 w58 htail336)
    (by unfold ptsToU64; sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbB28 hrbB28 => ?_
  exact reaches_perm (main_run_err_at_b28 (rb := rbB28) (cstrBufPtr := cstrBufPtr)
    (stdinPtr := inPtr) (stdinCap := inCap) (pa := pa3) (sa := sa3) (stdinBs := 3#8 :: body)
    (pairs := pairs)
    (rest := CoinsState pl .discarded cPtr coinsBs ∗ stdinRem ∗ CliHwStorageInv pl ∗
      fdCredit 1 ∗ fsEntries .full dirtyEntries ∗ stdoutStream prevOut)
    deps' hsp0_al hsp0_bnd hne hn_le hcin_lt
    (by rw [hrbB28]) (by rw [hrbB28]) (by rw [hrbB28]) (msp_inspect hsm7b0 (by rw [hrbB28]))
    (fun pa' rb' hle hr0 => by
      dsimp only [postRes, bug16MainPhys, bug16MainSlots]
      refine Entails.trans ?_ (sepExists_intro _ pa')
      refine Entails.trans ?_ (sepExists_intro _ sa3)
      refine Entails.trans ?_ (sepExists_intro _ cPtr)
      refine Entails.trans ?_ (sepExists_intro _ stdinRem)
      exact pure_sepConj_intro_left ⟨by omega, by omega, hr0⟩ (by sep_perm))) (by sep_perm)

end BugInjection.Proofs.Computational.Bug16.MainRecv
