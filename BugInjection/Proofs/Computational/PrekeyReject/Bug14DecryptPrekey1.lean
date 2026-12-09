/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynOpk.Ops -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynOpk.MdpCommon -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.PrekeyReject.Bug14Atoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Cli.AutoCliTransfer
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.StoresDropSpe
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1

/-!
# `Synthetic/Bug14` Narrow Helpers & Stage 1 (`PrekeyReject.Bug14DecryptPrekey1`)

First part of the VDec proof for `Synthetic/Bug14` (`synthetic-prekey-start-v3-accept`),
with zero dependence on monolithic `CliHrmLoadedCtx` or `CliHrmPlacement`:
1. Shared narrow helpers, `drop_glue<process_prekey_impl>` and `drop_glue<SignalProtocolError>`
   twin transfers, `.rodata` byte-equality lemmas, and `b14_exit_to` / `b14_free_mdpStack`
   (`3328 = 0xcf0` B frame).
2. `b14_stage1_load_trust_promote_ok`: entry (`+0x0000`) -> `load_session = none` ->
   `SessionRecord::new_fresh` -> `is_trusted_identity = true` ->
   `promote_matching_session = false` -> `dealloc(33)` -> `+0x09c0` (version check removed).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace BugInjection.Proofs.Computational.PrekeyReject.Bug14DecryptPrekey1

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  CodeAtomLoaded RODataAtomLoaded StackBelow stackBelow_free_uninit Reaches
  emp regsOwn ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fdCredit fsEntries
  emp_sepConj sepConj_emp sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left
  sepConj_mono_right sepConj_elim_left sepConj_elim_right sepExists_intro sepExists_elim
  pure_sepConj_intro_left pure_sepConj_elim_left pers_dup ptsTo_append
)
open AtomSep.ObjLink (AtomId CodeAtom ObjDataAtom LinkPlacement roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open CryptoGames.LibsignalSession (PublicKey IdentityKey)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open LibsignalBinary.Generated.Cli (
  cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word RustVecU8Own RustVecVecU8Own
  PublicKeyAt IdentityKeyAt ProtoSessionData OptSessionStructureOwn SessionRecordRawOwn
  SignalProtocolErrorAnyOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (
  PlRemap checkTwinCodeAtom checkTwinDataAtom
  ctx_codeAtomLoaded_of_checkTwin ctx_roDataAtomLoaded_of_checkTwin abiCallOk_of_twin_entry
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes PreKeySignalMessageOwn CliAddressOwn CliAddressRef DirOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  PromoteMatchingResultOwn BoxSliceRegsOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionRecordPromoteMatchingSpec_frameX16 sessionRecordPromoteMatchingSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  StoresTraitVtablesLoaded sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom
  signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom loadSessionSym isTrustedIdentitySym
  loadSessionFutVtAtom isTrustedIdentityFutVtAtom loadSessionPollAtom isTrustedIdentityPollAtom
  cliDropGlueGetIdentityClosureAtom noopRetSpec noopRetSpec_frameX16 noopRetSpec_frameX30
  DirValidRead dirGetOpt sessionsDirBytes identitiesDirBytes
  evalLoadSession evalPeerIdentity LoadSessionPollResultOwn PollReadyBoolResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  loadSessionSpec isTrustedIdentitySpec loadSessionPollSpec isTrustedIdentityPollSpec
  boxed24AddrTraitSpec boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  isTrustedIdentitySpec_frameX16 isTrustedIdentitySpec_frameX30
  loadSessionPollSpec_frameX16 loadSessionPollSpec_frameX30
  isTrustedIdentityPollSpec_frameX16 isTrustedIdentityPollSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomAddr shiftAtomPl)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_rt_ctx
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  split_ptsTo_word64 reaches_blr_call
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq reaches_apply_sub
)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (
  dropGlueSpeValSpec dropGlueSpeAnySpec handshake_drop_glue_spe_val_raw_ok
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDropGlueSpeAtom handshakeDropGlueSpeJtAtom dropGlueProcessPrekeyImplNoopSpec
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (reaches_mat_uninit)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  MdpSavedRegs SimdV10To15Eq simdV10To15Eq_refl simdV10To15Eq_step
  BoxedFutRawOwn boxedFut24Addr_to_raw boxedFut32Trust_to_raw
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpArgs MdpArgsValid simdV10To15Eq_upd split_tail40_for_exit
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (
  MdpArgsBlock uninit_merge reaches_forget_at
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter (MdpFutureInitOwn)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  regs_eq_of_fields cs_of_fields reaches_pers_extract reaches_bupd_sub reaches_with_fut_vt
  split_tail40_words5 split_u64_1_4_2_1 ptsToU32_pair_u64
)
open BugInjection.Proofs.Computational.SynOpk.Ops (synOpkProtocolOps)
open BugInjection.Proofs.Computational.SynOpk.MdpCommon (
  memcpy_uninit_of_code reaches_with_sub liftSubSymOk liftSubAtomOk exit_sub
)
open BugInjection.Proofs.Computational.PrekeyReject.Bug14Atoms (
  bug14MdpAtom bug14DropSpeAtom bug14DropSpeId bug14DropSpeJtAtom bug14DropPpiAtom
  bug14Cst16Off20Atom bug14Cst16Off30Atom bug14Lanon88Atom
  b14Win0000Atom b14Win0000Atom_ok b14Win01e4Atom b14Win01e4Atom_ok
  b14Win04b0Atom b14Win04b0Atom_ok b14Win0568Atom b14Win0568Atom_ok
  b14Win0800Atom b14Win0800Atom_ok b14Win08a8Atom b14Win08a8Atom_ok
  b14Win09a8Atom b14Win09a8Atom_ok
)

attribute [local irreducible] CliHwStorageInv mallocPhysCost mallocSlotsCost RuntimeLoadedCtx

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  isTrustedIdentitySpec_frameX16 isTrustedIdentitySpec_frameX30
  loadSessionPollSpec_frameX16 loadSessionPollSpec_frameX30
  isTrustedIdentityPollSpec_frameX16 isTrustedIdentityPollSpec_frameX30
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  sessionRecordPromoteMatchingSpec_frameX16 sessionRecordPromoteMatchingSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16

/-! ## 1. Narrow Helpers, Twin Transfers, & `Bug14` Layouts -/

/-- `MdpArgsValid` plus the 80-byte store-struct bounds required by `identityStore` /
`kyberPreKeyStore`. -/
@[expose] def B14MdpArgsValid (a : MdpArgs) : Prop :=
  MdpArgsValid a ∧
  a.identityStorePtr.toNat + 80 ≤ 2 ^ 64 ∧
  a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64

/-- `process_prekey_impl` live environment slots in `a.futPtr + 0x2c8 .. +0x488`
(matching clean `MdpPpiEnv` using `MdpArgs`). -/
@[expose] def B14PpiEnv (pl : LinkPlacement) (a : MdpArgs) : SepProp :=
  ptsToUninit (a.futPtr + 0x2c8#64) 0x68 ∗
  ptsToU64 (a.futPtr + 0x330#64) .full a.remoteAddrPtr ∗
  ptsToUninit (a.futPtr + 0x338#64) 0x50 ∗
  ptsToU64 (a.futPtr + 0x388#64) .full (a.ctPtr + 0xc8#64) ∗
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

@[expose] def bug14DropSpeRemap : PlRemap :=
  { atoms := [
      (handshakeDropGlueSpeAtom.id, .atom bug14DropSpeId 0),
      (handshakeDropGlueSpeJtAtom.id, .atom bug14DropSpeJtAtom.id 0)
    ] }

theorem bug14DropSpeAtom_twin_ok :
    checkTwinCodeAtom bug14DropSpeRemap bug14DropSpeAtom handshakeDropGlueSpeAtom = true := by
  rfl_kernel

theorem bug14DropSpeJtAtom_twin_ok :
    checkTwinDataAtom bug14DropSpeRemap bug14DropSpeJtAtom handshakeDropGlueSpeJtAtom = true := by
  rfl_kernel

theorem b14_drop_ppi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (futPtr : BitVec 64) (dq : Dfrac) (state : BitVec 8)
    (hcode : ctx ⊢ CodeAtomLoaded bug14DropPpiAtom pl) :
    AbiCallOk onExit (pl.atomAddr bug14DropPpiAtom.id) ctx
      (dropGlueProcessPrekeyImplNoopSpec futPtr dq state) := by
  have _ := hcode
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [dropGlueProcessPrekeyImplNoopSpec]
  sym_open_inv as ⟨hx0, hst⟩
  subst hx0
  have hcases : state = 0#8 ∨ state = 1#8 ∨ state = 2#8 := by
    have : state.toNat = 0 ∨ state.toNat = 1 ∨ state.toNat = 2 := by omega
    rcases this with h | h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; exact BitVec.eq_of_toNat_eq h
  rcases hcases with rfl | rfl | rfl <;>
    (sym_stack_alloc 48; sym_steps; sym_stack_free; sym_ret)

theorem b14_drop_spe_val_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (rv : LibsignalBinary.Proofs.Protocol.DefsLayout.SpeRuntimeVal)
    (pa sa : Nat)
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded bug14DropSpeAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded bug14DropSpeJtAtom pl) :
    AbiCallOk onExit (pl.atomAddr bug14DropSpeAtom.id) ctx
      (dropGlueSpeValSpec m.Heap m.Block selfPtr rv pa sa m.freeStackNeed) := by
  have hdealloc : ∀ ptr req,
      AbiCallOk onExit ((bug14DropSpeRemap.apply pl).symAddr VerifiedLibraries.RustStd.rustDeallocSym)
        ctx (LibsignalBinary.Proofs.Cli.RatchetDrop1.freeBlockNoRefundSpec
          (bug14DropSpeRemap.liftMallocng m).Heap (bug14DropSpeRemap.liftMallocng m).Block
          ptr req pa sa (bug14DropSpeRemap.liftMallocng m).freeStackNeed) :=
    fun ptr req => dealloc_no_refund_in_rt_ctx m ptr req pa sa hplR hrt hm
  exact abiCallOk_of_twin_entry (m := bug14DropSpeRemap) (aSrc := bug14DropSpeAtom)
    (aDst := handshakeDropGlueSpeAtom) (by decide)
    (handshake_drop_glue_spe_val_raw_ok (pl := bug14DropSpeRemap.apply pl)
      (bug14DropSpeRemap.liftMallocng m) selfPtr rv pa sa
      (bug14DropSpeRemap.apply_no_veneers hno_ven)
      (ctx_codeAtomLoaded_of_checkTwin hcode bug14DropSpeAtom_twin_ok)
      (ctx_roDataAtomLoaded_of_checkTwin hjt bug14DropSpeJtAtom_twin_ok)
      hdealloc)

theorem b14_with_maxLog {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (baseOff : Nat) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hperm : P ⊢ ctx ∗ R)
    (hk : Reaches onExit pc
      (ctx ∗ ptsToU64 ((shiftAtomPl pl bug14MdpAtom.id subAtom.id baseOff).symAddr maxLogLevelFilterSym)
        .discarded 0#64 ∗ R) post) :
    Reaches onExit pc P post := by
  have hdup : ctx ⊢ ctx ∗ ptsToU64
      ((shiftAtomPl pl bug14MdpAtom.id subAtom.id baseOff).symAddr maxLogLevelFilterSym)
      .discarded 0#64 :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hlog)
  exact Reaches.mono_pre (Entails.trans hperm
    (Entails.trans (sepConj_mono_left R hdup) (by rw [sepConj_assoc]; exact Entails.rfl))) hk

theorem b14_with_rodata {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (baseOff : Nat) (d : ObjDataAtom) (hd_ne : d.id ≠ subAtom.id)
    (hro : ctx ⊢ RODataAtomLoaded d pl) (hperm : P ⊢ ctx ∗ R)
    (hk : Reaches onExit pc
      (ctx ∗ ptsTo ((shiftAtomPl pl bug14MdpAtom.id subAtom.id baseOff).atomAddr d.id)
        .discarded d.bytes ∗ R) post)
    (hnorel : d.relocs = [] := by decide) (hlen : d.bytes.length = d.size := by decide) :
    Reaches onExit pc P post := by
  have haddr : (shiftAtomPl pl bug14MdpAtom.id subAtom.id baseOff).atomAddr d.id = pl.atomAddr d.id := by
    simp [shiftAtomPl, shiftAtomAddr, hd_ne]
  have hpts : RODataAtomLoaded d pl ⊢ ptsTo (pl.atomAddr d.id) .discarded d.bytes :=
    roDataAtomLoaded_noRelocs (hnorel := hnorel) (hlen := hlen)
  have hdup : ctx ⊢ ctx ∗ ptsTo (pl.atomAddr d.id) .discarded d.bytes :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx (Entails.trans hro hpts))
  rw [haddr] at hk
  exact Reaches.mono_pre (Entails.trans hperm
    (Entails.trans (sepConj_mono_left R hdup) (by rw [sepConj_assoc]; exact Entails.rfl))) hk

macro "b14_exit_to " c:term:max targetOff:term : tactic =>
  `(tactic| (apply exit_sub bug14MdpAtom.id $c $targetOff
             on_goal 1 => (dsimp only [shiftAtomPl, shiftAtomAddr]
                           simp only [BEq.rfl, ↓reduceIte, BitVec.sub_eq_add_neg,
                             BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
                           first | rfl | bv_omega)))

theorem b14_cst16_off20_bytes_eq :
    bug14Cst16Off20Atom.bytes = leBytes64 0#64 ++ leBytes64 vecNoneNicheWord := by
  decide

theorem b14_cst16_off30_bytes_eq :
    bug14Cst16Off30Atom.bytes = leBytes64 0x8000000000000018#64 ++ leBytes64 21#64 := by
  decide

theorem b14_lanon88_bytes_len : bug14Lanon88Atom.bytes.length = 21 := by
  decide

theorem b14_free_mdpStack {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    {rb0 : MachineRegs} {rem : Nat} {post : BitVec 64 → SepProp}
    (hf_le : 3328 ≤ rb0.sp.toNat)
    (hperm : P ⊢ StackBelow (rb0.sp - 0xd00#64) rem ∗ ptsToUninit (rb0.sp - 0xd00#64) 0xc90 ∗
      MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ R)
    (hk : Reaches onExit pc (StackBelow rb0.sp (rem + 3328) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [MdpSavedRegs]
  let sb := rb0.sp - 0x70#64
  refine reaches_forget_at sb 16 (hlen := rfl) ?_
  refine reaches_forget_at (sb + 0x10#64) 16 (hlen := rfl) ?_
  refine reaches_forget_at (sb + 0x20#64) 16 (hlen := rfl) ?_
  refine reaches_forget_at (sb + 0x30#64) 16 (hlen := rfl) ?_
  refine reaches_forget_at (sb + 0x40#64) 16 (hlen := rfl) ?_
  refine reaches_forget_at (sb + 0x50#64) 16 (hlen := rfl) ?_
  refine reaches_forget_at (sb + 0x60#64) 16 (hlen := rfl) ?_
  sep_rw [uninit_merge sb 16 16 32, uninit_merge sb 32 16 48, uninit_merge sb 48 16 64,
    uninit_merge sb 64 16 80, uninit_merge sb 80 16 96, uninit_merge sb 96 16 112]
  have hsb : (rb0.sp - 0xd00#64) + 0xc90#64 = sb := by dsimp only [sb]; bv_omega
  rw [← hsb]
  sep_rw [uninit_merge (rb0.sp - 0xd00#64) 0xc90 112 3328]
  have hfree := stackBelow_free_uninit (sp := rb0.sp) (rem := rem) (frame := 3328) hf_le
  refine Reaches.mono_pre (Entails.trans (by sep_perm : _ ⊢
    (StackBelow (rb0.sp - 3328#64) rem ∗ ptsToUninit (rb0.sp - 3328#64) 3328) ∗ R) ?_) hk
  rw [hfree]; exact Entails.rfl

theorem b14_simd_after_call {r0 r1 r2 r3 r4 : MachineRegs}
    (h : SimdV10To15Eq r0 r1) (hcs : CalleeSavedPreserved r2 r3)
    (a10 : r2.simd.v10 = r1.simd.v10 := by rfl) (a11 : r2.simd.v11 = r1.simd.v11 := by rfl)
    (a12 : r2.simd.v12 = r1.simd.v12 := by rfl) (a13 : r2.simd.v13 = r1.simd.v13 := by rfl)
    (a14 : r2.simd.v14 = r1.simd.v14 := by rfl) (a15 : r2.simd.v15 = r1.simd.v15 := by rfl)
    (b10 : r4.simd.v10 = r3.simd.v10 := by rfl) (b11 : r4.simd.v11 = r3.simd.v11 := by rfl)
    (b12 : r4.simd.v12 = r3.simd.v12 := by rfl) (b13 : r4.simd.v13 = r3.simd.v13 := by rfl)
    (b14 : r4.simd.v14 = r3.simd.v14 := by rfl) (b15 : r4.simd.v15 = r3.simd.v15 := by rfl) :
    SimdV10To15Eq r0 r4 :=
  simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd h a10 a11 a12 a13 a14 a15) hcs)
    b10 b11 b12 b13 b14 b15

theorem b14_vt_load_session {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 24#64) .discarded
      (pl.symAddr loadSessionSym) :=
  Entails.trans h (by unfold StoresTraitVtablesLoaded; dsimp only; exact pure_sepConj_elim_left fun _ => by sep_cancel)

theorem b14_vt_is_trusted {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 48#64) .discarded
      (pl.symAddr isTrustedIdentitySym) :=
  Entails.trans h (by unfold StoresTraitVtablesLoaded; dsimp only; exact pure_sepConj_elim_left fun _ => by sep_cancel)

private theorem b14_cliAddressOwn_split_ref (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (nm : List (BitVec 8)) (dv : BitVec 8) :
    CliAddressOwn block p dq nm dv ⊢
      ∃ₛ pad7 : List (BitVec 8), ⌜pad7.length = 7⌝ ∗
        CliAddressRef block p dq nm dv ∗ ptsTo (p + 25#64) dq pad7 := by
  unfold CliAddressOwn CliAddressRef
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨h32, h7⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  rw [pure_eq_emp h7, emp_sepConj, pure_eq_emp h32, emp_sepConj]; sep_perm

private theorem b14_cliAddressOwn_of_ref (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (nm : List (BitVec 8)) (dv : BitVec 8)
    {pad7 : List (BitVec 8)} (h7 : pad7.length = 7) :
    CliAddressRef block p dq nm dv ∗ ptsTo (p + 25#64) dq pad7 ⊢
      CliAddressOwn block p dq nm dv := by
  unfold CliAddressRef CliAddressOwn
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ⌜p.toNat + 32 ≤ 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun h32 => ?_)
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  rw [pure_eq_emp ⟨h32, h7⟩, emp_sepConj]; sep_perm

private theorem b14_publicKey_serialize_len (pk : PublicKey) : pk.serialize.length = 33 := by
  unfold PublicKey.serialize; simp [pk.bytes.toList_length]

private theorem b14_split_bs360 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 360) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
        ptsTo (p + 8#64) .full ((bs.drop 8).take 40) ∗
        ptsTo (p + 48#64) .full (bs.drop 48)) := by
  rw [split_ptsTo_word64 p (n := 352) h]
  have hdrop : bs.drop 8 = (bs.drop 8).take 40 ++ bs.drop 48 := by
    have := (List.take_append_drop 40 (bs.drop 8)).symm
    simpa [List.drop_drop] using this
  have ht40 : ((bs.drop 8).take 40).length = 40 := by simp [h]
  have hd312 : (bs.drop 48).length = 312 := by simp [h]
  conv_lhs => rw [hdrop]
  rw [ptsTo_append (addr := p + 8#64) (by rw [ht40, hd312]; decide), ht40,
    show (p + 8#64) + BitVec.ofNat 64 40 = p + 48#64 by bv_omega]

private theorem b14_fold_mdpArgsBlock_q (pl : LinkPlacement) (p : BitVec 64) (a : MdpArgs) :
    (ptsTo p .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr) ∗
      ptsTo (p + 0x10#64) .full (leBytes64 a.localAddrPtr ++ leBytes64 a.sessionStorePtr) ∗
      ptsTo (p + 0x20#64) .full
        (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++ leBytes64 a.identityStorePtr) ∗
      ptsTo (p + 0x30#64) .full
        (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr) ∗
      ptsTo (p + 0x40#64) .full
        (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 a.signedPreKeyStorePtr) ∗
      ptsTo (p + 0x50#64) .full
        (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 a.kyberPreKeyStorePtr) ∗
      ptsTo (p + 0x60#64) .full
        (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++ leBytes64 a.csprngPtr)) =
      MdpArgsBlock pl p a := by
  dsimp only [MdpArgsBlock]
  rw [← ptsToU64_pair_eq p, ← ptsToU64_pair_eq (p + 0x10#64), ← ptsToU64_pair_eq (p + 0x20#64),
    ← ptsToU64_pair_eq (p + 0x30#64), ← ptsToU64_pair_eq (p + 0x40#64),
    ← ptsToU64_pair_eq (p + 0x50#64), ← ptsToU64_pair_eq (p + 0x60#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

@[local simp] private theorem b14_leBytes128_append (b a : BitVec 64) :
    leBytes128 (b ++ a) = leBytes64 a ++ leBytes64 b := by
  have h : word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = b ++ a := by simp
  rw [← h, AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
    List.take_of_length_le (by simp)]

@[local simp] private theorem b14_leBytes128_quad64_hi (a b c d : BitVec 64) :
    leBytes128 (word128OfBytesLE
      (leBytes64 a ++ (leBytes64 b ++ (leBytes64 c ++ leBytes64 d))) 16) =
      leBytes64 c ++ leBytes64 d := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp),
    ← List.append_assoc (leBytes64 a), List.drop_append_of_le_length (by simp)]
  change (List.drop 0 (leBytes64 c ++ leBytes64 d)).take 16 = leBytes64 c ++ leBytes64 d
  rw [List.drop_zero, List.take_of_length_le (by simp)]

@[local simp] private theorem b14_word128_quad64_0 (a b c d : BitVec 64) :
    word128OfBytesLE (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 0 = b ++ a := by
  have h : leBytes128 (word128OfBytesLE
      (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 0) =
      leBytes64 a ++ leBytes64 b := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have h2 := congrArg (fun bs => word128OfBytesLE bs 0) h
  rw [AtomSep.Pure.word128OfBytesLE_leBytes128] at h2
  exact h2.trans (by simp)

@[local simp] private theorem b14_readSlice32_quad64 (a b c d : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 0 32 =
      leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d) := by
  unfold AtomSep.Pure.readSlice leBytes64; rfl

private theorem b14_ptsTo32_pair16_split (p : BitVec 64) (a b c d : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) =
      (ptsTo p .full (leBytes64 a ++ leBytes64 b) ∗
        ptsTo (p + 0x10#64) .full (leBytes64 c ++ leBytes64 d)) := by
  have h := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 a ++ leBytes64 b) (bs2 := leBytes64 c ++ leBytes64 d) (by simp)
  rw [show (leBytes64 a ++ leBytes64 b).length = 16 from rfl,
    show p + BitVec.ofNat 64 16 = p + 0x10#64 from rfl] at h
  exact h

private theorem b14_word64_cons_trunc8 (b : BitVec 8) {rest : List (BitVec 8)}
    (h : 7 ≤ rest.length) : (word64OfBytesLE (b :: rest) 0).truncate 8 = b := by
  have hb : leBytes64 (word64OfBytesLE (b :: rest) 0) = b :: rest.take 7 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp; omega), List.drop_zero]; rfl
  unfold leBytes64 at hb
  have h0 := List.head_eq_of_cons_eq hb
  have h1 : BitVec.extractLsb' 0 8 (word64OfBytesLE (b :: rest) 0) =
      (word64OfBytesLE (b :: rest) 0).truncate 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, Nat.zero_add, hi,
      decide_true, Bool.true_and]
  exact h1.symm.trans h0

/-! ## 2. Stage 1 (`+0x0000 -> +0x0ec0`): `load_session`, `is_trusted`, `promote_matching`, v3 -/

set_option maxHeartbeats 600000 in
/-- Stage 1a (`+0x0000 -> +0x0568`): prologue (`3328 = 0xcf0` B), `load_session = none`,
drop/dealloc `load_session` future, and branch to `+0x0568`. -/
private theorem b14_stage1a_load_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (a : MdpArgs) {abortEnv Frame : SepProp}
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps
      cliStoresSpqrOps abortEnv)
    {rb0 : MachineRegs} {rem pa0 sa0 : Nat}
    {dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chSess : DirChanges}
    {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug14MdpAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (ha : B14MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hrx0 : rb0.x0 = a.pollSretPtr) (hrx1 : rb0.x1 = a.futPtr) (hrx2 : rb0.x2 = a.cxPtr)
    (hrem : 3328 + 48 + m.mallocStackNeed + m.freeStackNeed + cliStoresSpqrOps.pollStack ≤ rem)
    (hrn : rName.length ≤ 8180)
    (hdvr_s : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hdeser_b : ∀ bs,
      dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → cliStoresSpqrOps.sessDeserBounded bs)
    (hload : evalLoadSession cliStoresSpqrOps.sessDec entries chSess rName rDev = some none)
    (hpa0 : mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys ≤ pa0)
    (hsa0 : mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots ≤ sa0)
    (hcont : 3328 ≤ rb0.sp.toNat → ∀ (r568 : MachineRegs) (pa1 sa1 : Nat),
      r568.sp = rb0.sp - 0xd00#64 → r568.x19 = a.futPtr → r568.x20 = a.pollSretPtr →
      r568.x21 = a.futPtr + 0xe0#64 → r568.x26 = a.cxPtr →
      r568.x28 = a.futPtr + 0x2c8#64 → r568.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 r568 →
      pa0 - (mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys) ≤ pa1 →
      sa0 - (mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots) ≤ sa1 →
      let spF := rb0.sp - 0xd00#64
      Reaches onExit (pl.atomAddr bug14MdpAtom.id + 0x0568#64)
        (ctx ∗ regsOwn r568 ∗ StackBelow spF (rem - 3328) ∗
          ptsToUninit a.futPtr 0x70 ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          ptsToUninit (a.futPtr + 0xe0#64) 0x170 ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
          ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
          ptsToU64 spF .full 0#64 ∗
          ptsToUninit (spF + 8#64) 0xc88 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug14MdpAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp rem ∗
        MdpFutureInitOwn pl a.futPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
          a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
          a.kyberPreKeyStorePtr a.csprngPtr ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa0 sa0 ∗ Frame) post := by
  have hmem_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  have hdealloc_ok : ∀ ptr req pa' sa',
      AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustDeallocSym) ctx
        (LibsignalBinary.Proofs.Cli.RatchetDrop1.freeBlockNoRefundSpec
          m.Heap m.Block ptr req pa' sa' m.freeStackNeed) :=
    fun ptr req pa' sa' => dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  apply Reaches.assert_pure (φ := rem ≤ rb0.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hrem_le_sp
  have hf_le : 3328 ≤ rb0.sp.toNat := by omega
  have hstack_sp :
      StackBelow rb0.sp rem ⊢
      StackBelow (rb0.sp - 0xd00#64) (rem - 3328) ∗
        ptsToUninit (rb0.sp - 0xd00#64) 3328 := by
    conv_lhs =>
      rw [show rem = (rem - 3328) + 3328 by omega,
        ← stackBelow_free_uninit (sp := rb0.sp) (rem := rem - 3328) (frame := 3328) hf_le]
    exact Entails.rfl
  refine reaches_apply_sub hstack_sp (by sep_frame; exact Entails.rfl) ?_
  let spF := rb0.sp - 0xd00#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc90 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h400_al : (spF + 0x400#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h400_368 : (spF + 0x400#64).toNat + 368 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1
  dsimp only [MdpFutureInitOwn]
  have hinit_q :
      (ptsToU64 a.futPtr .full a.ctPtr ∗ ptsToU64 (a.futPtr + 0x08#64) .full a.remoteAddrPtr ∗
        ptsToU64 (a.futPtr + 0x10#64) .full a.localAddrPtr ∗
        ptsToU64 (a.futPtr + 0x18#64) .full a.sessionStorePtr ∗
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
        ptsTo (a.futPtr + 0x20#64) .full
          (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++ leBytes64 a.identityStorePtr) ∗
        ptsTo (a.futPtr + 0x30#64) .full
          (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr) ∗
        ptsTo (a.futPtr + 0x40#64) .full
          (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 a.signedPreKeyStorePtr) ∗
        ptsTo (a.futPtr + 0x50#64) .full
          (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 a.kyberPreKeyStorePtr) ∗
        ptsTo (a.futPtr + 0x60#64) .full
          (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++ leBytes64 a.csprngPtr)) := by
    have hf := (b14_fold_mdpArgsBlock_q pl a.futPtr a).symm
    dsimp only [MdpArgsBlock] at hf; exact hf
  sep_rw [Entails.of_eq hinit_q]
  sep_rw [
    ← uninit_merge_off a.futPtr 0x70 32 0x230 0x90 0x250,
    ← uninit_merge_off a.futPtr 0x90 32 0x210 0xb0 0x230,
    ← uninit_merge_off a.futPtr 0xb0 32 0x1f0 0xd0 0x210,
    ← uninit_merge_off a.futPtr 0xd0 16 0x1e0 0xe0 0x1f0,
    ← uninit_merge_off a.futPtr 0xe0 0x170 0x70 0x250 0x1e0,
    ← uninit_merge_off a.futPtr 0x2c1 7 0x510 0x2c8 0x517,
    ← uninit_merge_off a.futPtr 0x2c8 8 0x508 0x2d0 0x510,
    ← uninit_merge_off a.futPtr 0x2d0 8 0x500 0x2d8 0x508,
    ← uninit_merge spF 8 0xcf8 3328,
    ← uninit_merge_off spF 8 0x3f8 0x900 0x400 0xcf8,
    ← uninit_merge_off spF 0x400 368 0x790 0x570 0x900,
    ← uninit_merge_off spF 0x570 0x720 112 0xc90 0x790
  ]
  rw [show spF + 0xc90#64 = rb0.sp - 0x70#64 by dsimp only [spF]; bv_omega]
  sep_rw [
    ← uninit_merge (rb0.sp - 0x70#64) 16 96 112,
    ← uninit_merge_off (rb0.sp - 0x70#64) 0x10 16 80 0x20 96,
    ← uninit_merge_off (rb0.sp - 0x70#64) 0x20 16 64 0x30 80,
    ← uninit_merge_off (rb0.sp - 0x70#64) 0x30 16 48 0x40 64,
    ← uninit_merge_off (rb0.sp - 0x70#64) 0x40 16 32 0x50 48,
    ← uninit_merge_off (rb0.sp - 0x70#64) 0x50 16 16 0x60 32
  ]
  refine reaches_pers_extract (b14_vt_load_session hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_fut_vt sdeps.vt_load_session (by sep_frame; exact Entails.rfl) ?_
  dsimp only
  rw [show pl.atomAddr bug14MdpAtom.id = pl.atomAddr bug14MdpAtom.id + 0#64 by bv_omega]
  refine reaches_with_sub bug14MdpAtom b14Win0000Atom 0x0000 0 hmdp hno_ven b14Win0000Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields rb0 { rb0 with x0 := a.pollSretPtr, x1 := a.futPtr, x2 := a.cxPtr }
    (h0 := hrx0) (h1 := hrx1) (h2 := hrx2)]
  sym_steps to 0x24
  have hsp_norm : (rb0.sp - 112#64) - 0xc90#64 = spF := by dsimp only [spF]; bv_omega
  rw [hsp_norm]
  -- Pair `[x19, #0x00..#0x60]` as 32-B quads for `ldp q0, q1` at `0xec`, `0x104`, `0x10c`
  have hq00 := (b14_ptsTo32_pair16_split a.futPtr a.ctPtr a.remoteAddrPtr
    a.localAddrPtr a.sessionStorePtr).symm
  have hq20 := (b14_ptsTo32_pair16_split (a.futPtr + 0x20#64)
    (pl.atomAddr sessionStoreVtAtom.id) a.identityStorePtr
    (pl.atomAddr identityStoreVtAtom.id) a.preKeyStorePtr).symm
  have hq40 := (b14_ptsTo32_pair16_split (a.futPtr + 0x40#64)
    (pl.atomAddr preKeyStoreVtAtom.id) a.signedPreKeyStorePtr
    (pl.atomAddr signedPreKeyStoreVtAtom.id) a.kyberPreKeyStorePtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq00 hq20 hq40
  sep_rw [Entails.of_eq hq00]
  sym_steps to 0xf4
  sep_rw [Entails.of_eq hq00.symm, Entails.of_eq hq20, Entails.of_eq hq40]
  have hp00 := (ptsToU64_pair_eq a.futPtr a.ctPtr a.remoteAddrPtr).symm
  have hp10 := (ptsToU64_pair_eq (a.futPtr + 0x10#64) a.localAddrPtr a.sessionStorePtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp00 hp10
  sep_rw [Entails.of_eq hp00, Entails.of_eq hp10]
  sym_steps to 0x114
  rw [show BitVec.truncate 64 (a.identityStorePtr ++ pl.atomAddr sessionStoreVtAtom.id) =
      pl.atomAddr sessionStoreVtAtom.id by ext i hi; simp]
  sym_steps to 0x11c
  -- Call `load_session` via `blr x8` (`0x11c`)
  sym_step; sym_bind_regs rL0
  have hsimd0 : SimdV10To15Eq rb0 rL0 := simdV10To15Eq_upd (simdV10To15Eq_refl rb0)
  sep_rw [Entails.of_eq hq20.symm, Entails.of_eq hq40.symm]
  sep_rw [Entails.of_eq hp00.symm, Entails.of_eq hp10.symm]
  refine reaches_blr_call (rb := rL0) (cap := rem - 3328)
    (nextPc := (shiftAtomPl pl bug14MdpAtom.id b14Win0000Atom.id 0x0000).atomAddr
      b14Win0000Atom.id + 0x120#64)
    (liftSubSymOk bug14MdpAtom.id b14Win0000Atom 0x0000
      (sdeps.load_session_ok a.sessionStorePtr a.remoteAddrPtr pa0 sa0))
    hspF_al rfl (by dsimp [loadSessionSpec, boxed24AddrTraitSpec]; omega)
    (by dsimp only [rL0, loadSessionSpec, boxed24AddrTraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rL1 hcsL1 => ?_
  dsimp only [loadSessionSpec, boxed24AddrTraitSpec]
  sym_open_inv as ⟨hlVt⟩
  have hsimd1 : SimdV10To15Eq rb0 rL1 := simdV10To15Eq_step hsimd0 hcsL1
  rw [regs_eq_of_fields rL1
    { rL1 with sp := spF, x1 := pl.atomAddr loadSessionFutVtAtom.id, x19 := a.futPtr,
               x20 := a.pollSretPtr, x25 := spF + 0x390#64, x26 := a.cxPtr,
               x27 := spF + 0x230#64, x28 := a.futPtr + 0x2c8#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsL1.sp_eq) (h1 := hlVt) (h19 := hcsL1.x19_eq) (h20 := hcsL1.x20_eq)
    (h25 := hcsL1.x25_eq) (h26 := hcsL1.x26_eq) (h27 := hcsL1.x27_eq) (h28 := hcsL1.x28_eq)
    (h29 := by rw [hcsL1.x29_eq]; dsimp only [rL0]; bv_omega)]
  sym_steps to 0x138; sym_step; sym_bind_regs rP0
  -- Call `load_session::poll` via `blr x9` (`0x138`)
  sep_rw [b14_cliAddressOwn_split_ref m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨pad7R, hpad7R⟩
  refine reaches_blr_call (rb := rP0) (cap := rem - 3328)
    (nextPc := (shiftAtomPl pl bug14MdpAtom.id b14Win0000Atom.id 0x0000).atomAddr
      b14Win0000Atom.id + 0x13c#64)
    (liftSubAtomOk bug14MdpAtom.id b14Win0000Atom 0x0000
      (sdeps.poll_load_session_ok (spF + 0x400#64) rL1.x0 a.sessionStorePtr a.remoteAddrPtr
        .full dqR dqFs entries chSess rName rDev
        (pa0 - mallocPhysCost 24) (sa0 - mallocSlotsCost 24)))
    hspF_al rfl (by dsimp [loadSessionPollSpec]; omega)
    (by dsimp only [rP0, loadSessionPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h400_al, h400_368, hrn, hdvr_s, hdeser_b, by omega, by omega⟩,
          emp_sepConj]
        sep_frame; exact Entails.rfl) fun rP1 hcsP1 => ?_
  dsimp only [loadSessionPollSpec]
  sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
  have hsimd2 : SimdV10To15Eq rb0 rP1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimd1) hcsP1
  sep_rw [b14_cliAddressOwn_of_ref m.Block a.remoteAddrPtr dqR rName rDev hpad7R]
  rw [hload]; dsimp only [LoadSessionPollResultOwn]
  sym_open_inv as ⟨tail360, _, htl360⟩
  sep_rw [Entails.of_eq (b14_split_bs360 ((spF + 0x400#64) + 8#64) htl360)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have htl40 : ((tail360.drop 8).take 40).length = 40 := by simp [htl360]
  have htl312 : (tail360.drop 48).length = 312 := by simp [htl360]
  sep_rw [Entails.of_eq (split_tail40_for_exit (spF + 0x410#64) htl40)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields rP1
    { rP1 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := spF + 0x400#64,
               x25 := spF + 0x390#64, x26 := a.cxPtr, x27 := spF + 0x230#64,
               x28 := a.futPtr + 0x2c8#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsP1.sp_eq) (h19 := hcsP1.x19_eq) (h20 := hcsP1.x20_eq) (h21 := hcsP1.x21_eq)
    (h25 := hcsP1.x25_eq) (h26 := hcsP1.x26_eq) (h27 := hcsP1.x27_eq) (h28 := hcsP1.x28_eq)
    (h29 := hcsP1.x29_eq)]
  dsimp only [vecNoneNicheWord]
  sym_steps 3; sym_bind_regs r1e4
  have hsimd3 : SimdV10To15Eq rb0 r1e4 := simdV10To15Eq_upd hsimd2
  b14_exit_to ctx 0x01e4#64
  -- Step `b14Win01e4Atom` (`+0x01e4 -> +0x04b0`): copy tail, drop `load_session` future
  sep_rw [
    ← uninit_merge_off spF 8 0xf0 0x308 0xf8 0x3f8,
    ← uninit_merge_off spF 0xf8 312 0x1d0 0x230 0x308,
    ← uninit_merge_off spF 0x230 32 0x1b0 0x250 0x1d0,
    ← uninit_merge_off spF 0x250 4 0x1ac 0x254 0x1b0
  ]
  refine reaches_with_fut_vt sdeps.vt_load_session (by sep_frame; exact Entails.rfl) ?_
  dsimp only
  refine reaches_bupd_sub (boxedFut24Addr_to_raw m.Block rL1.x0 a.sessionStorePtr a.remoteAddrPtr 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfp_nz, hfp_al, hfp_24⟩
  refine reaches_with_sub bug14MdpAtom b14Win01e4Atom 0x01e4 0 hmdp hno_ven b14Win01e4Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode1e8 hven1e8 => ?_
  have _ := hcode1e8
  have _ := hven1e8 b14Win01e4Atom.id 0x28; have _ := hven1e8 b14Win01e4Atom.id 0x54
  sym_steps to 0x28
  have hmc_len : (tail360.drop 48).length = (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat :=
    htl312
  have hmc_dst : (spF + 0xf8#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤
      2 ^ 64 := by dsimp only [spF]; bv_omega
  have hmc_src : ((spF + 0x400#64) + 0x38#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤ 2 ^ 64 := by
    dsimp only [spF]; bv_omega
  sym_call (liftSubSymOk bug14MdpAtom.id b14Win01e4Atom 0x01e4 (hmem_ok .full (tail360.drop 48)))
  have hcsMc := ‹CalleeSavedPreserved _ _›
  sym_steps 3; sym_bind_regs rPreD
  have hsimdPreD : SimdV10To15Eq rb0 rPreD := b14_simd_after_call hsimd3 hcsMc
  have hjoinD : ∀ (rD : MachineRegs), CalleeSavedPreserved rPreD rD →
      Reaches onExit ((shiftAtomPl pl bug14MdpAtom.id b14Win01e4Atom.id 0x01e4).atomAddr
          b14Win01e4Atom.id + 0x44#64)
        (CodeAtomLoaded b14Win01e4Atom (shiftAtomPl pl bug14MdpAtom.id b14Win01e4Atom.id 0x01e4) ∗
          ctx ∗ regsOwn rD ∗ StackBelow spF (rem - 3328) ∗
          ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id) .discarded
            (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
          ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 0x08#64) .discarded 24#64 ∗
          ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 0x10#64) .discarded 8#64 ∗
          ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 0x18#64) .discarded
            (pl.atomAddr loadSessionPollAtom.id) ∗
          ptsToUninit rL1.x0 24 ∗ m.Block rL1.x0 24 ∗ m.Heap pa1 sa1 ∗
          ptsTo (spF + 0xf8#64) .full (tail360.drop 48) ∗
          ptsTo (spF + 0x230#64) .full
            (leBytes128 (word128OfBytesLE (((tail360.drop 8).take 40).drop 4) 0) ++
              leBytes128 (word128OfBytesLE (((tail360.drop 8).take 40).drop 20) 0)) ∗
          ptsToU32 (spF + 0x250#64) .full (word32OfBytesLE (((tail360.drop 8).take 40).drop 36) 0) ∗
          ptsToU64 spF .full 0#64 ∗
          ptsToUninit (spF + 8#64) 0xf0 ∗ ptsToUninit (spF + 0x254#64) 0x1ac ∗
          ptsToU64 (spF + 0x400#64) .full (-1#64) ∗
          ptsToU64 (spF + 0x408#64) .full (word64OfBytesLE tail360 0) ∗
          ptsToU32 (spF + 0x410#64) .full (word32OfBytesLE ((tail360.drop 8).take 40) 0) ∗
          ptsToU128 (spF + 0x414#64) .full (word128OfBytesLE (((tail360.drop 8).take 40).drop 4) 0) ∗
          ptsToU128 (spF + 0x424#64) .full
            (word128OfBytesLE (((tail360.drop 8).take 40).drop 20) 0) ∗
          ptsToU32 (spF + 0x434#64) .full (word32OfBytesLE (((tail360.drop 8).take 40).drop 36) 0) ∗
          ptsTo (spF + 0x438#64) .full (tail360.drop 48) ∗
          ptsToUninit (spF + 0x570#64) 0x720 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          ptsTo a.futPtr .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr) ∗
          ptsTo (a.futPtr + 0x10#64) .full
            (leBytes64 a.localAddrPtr ++ leBytes64 a.sessionStorePtr) ∗
          ptsTo (a.futPtr + 0x20#64) .full
            (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++ leBytes64 a.identityStorePtr) ∗
          ptsTo (a.futPtr + 0x30#64) .full
            (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr) ∗
          ptsTo (a.futPtr + 0x40#64) .full
            (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 a.signedPreKeyStorePtr) ∗
          ptsTo (a.futPtr + 0x50#64) .full
            (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 a.kyberPreKeyStorePtr) ∗
          ptsTo (a.futPtr + 0x60#64) .full
            (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++ leBytes64 a.csprngPtr) ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          ptsToUninit (a.futPtr + 0xe0#64) 0x170 ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
          ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
          ptsToU64 (a.futPtr + 0x2c8#64) .full rL1.x0 ∗
          ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr loadSessionFutVtAtom.id) ∗
          ptsToUninit (a.futPtr + 0x2d8#64) 0x500 ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ Frame) post := by
    intro rD hcsD
    have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPreD hcsD
    rw [regs_eq_of_fields rD
      { rD with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := rL1.x0,
                x24 := (-1#64 : BitVec 64), x25 := pl.atomAddr loadSessionFutVtAtom.id,
                x26 := a.cxPtr, x28 := a.futPtr + 0x2c8#64, x29 := rb0.sp - 0x60#64 }
      (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq)
      (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq) (h28 := hcsD.x28_eq)
      (h29 := hcsD.x29_eq)]
    sym_steps 4
    sym_call (liftSubSymOk bug14MdpAtom.id b14Win01e4Atom 0x01e4 (hdealloc_ok rL1.x0 24 pa1 sa1))
    have hcsDe := ‹CalleeSavedPreserved _ _›
    sym_steps 2; sym_bind_regs r4b0
    have hsimd4 : SimdV10To15Eq rb0 r4b0 := b14_simd_after_call hsimdD hcsDe
    b14_exit_to ctx 0x04b0#64
    -- Step `b14Win04b0Atom` (`+0x04b0 -> +0x0568`)
    refine reaches_with_sub bug14MdpAtom b14Win04b0Atom 0x04b0 0 hmdp hno_ven b14Win04b0Atom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hcode4b0 _ => ?_
    have _ := hcode4b0
    sym_steps 3; sym_bind_regs r568
    have hsimd5 : SimdV10To15Eq rb0 r568 := simdV10To15Eq_upd hsimd4
    b14_exit_to ctx 0x0568#64
    -- Forget dead `a.futPtr + 0x00..0x70`, `a.futPtr + 0x2c8..0x2d8`, and `spF + 0xf8..0x570`
    refine reaches_forget_at a.futPtr 16 ?_ (hlen := by simp)
    refine reaches_forget_at (a.futPtr + 0x10#64) 16 ?_ (hlen := by simp)
    refine reaches_forget_at (a.futPtr + 0x20#64) 16 ?_ (hlen := by simp)
    refine reaches_forget_at (a.futPtr + 0x30#64) 16 ?_ (hlen := by simp)
    refine reaches_forget_at (a.futPtr + 0x40#64) 16 ?_ (hlen := by simp)
    refine reaches_forget_at (a.futPtr + 0x50#64) 16 ?_ (hlen := by simp)
    refine reaches_forget_at (a.futPtr + 0x60#64) 16 ?_ (hlen := by simp)
    refine reaches_forget_at (a.futPtr + 0x2c8#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x2d0#64) 8 ?_
    refine reaches_forget_at (spF + 0xf8#64) 312 ?_ (hlen := htl312)
    refine reaches_forget_at (spF + 0x230#64) 32 ?_ (hlen := by simp)
    refine reaches_forget_at (spF + 0x250#64) 4 ?_
    refine reaches_forget_at (spF + 0x400#64) 8 ?_
    refine reaches_forget_at (spF + 0x408#64) 8 ?_
    refine reaches_forget_at (spF + 0x410#64) 4 ?_
    refine reaches_forget_at (spF + 0x414#64) 16 ?_
    refine reaches_forget_at (spF + 0x424#64) 16 ?_
    refine reaches_forget_at (spF + 0x434#64) 4 ?_
    refine reaches_forget_at (spF + 0x438#64) 312 ?_ (hlen := htl312)
    sep_rw [
      uninit_merge a.futPtr 16 16 32, uninit_merge a.futPtr 32 16 48,
      uninit_merge a.futPtr 48 16 64, uninit_merge a.futPtr 64 16 80,
      uninit_merge a.futPtr 80 16 96, uninit_merge a.futPtr 96 16 0x70,
      uninit_merge_off a.futPtr 0x2c1 7 8 0x2c8 15,
      uninit_merge_off a.futPtr 0x2c1 15 8 0x2d0 23,
      uninit_merge_off a.futPtr 0x2c1 23 0x500 0x2d8 0x517,
      uninit_merge_off spF 8 0xf0 312 0xf8 0x228,
      uninit_merge_off spF 8 0x228 32 0x230 0x248,
      uninit_merge_off spF 8 0x248 4 0x250 0x24c,
      uninit_merge_off spF 8 0x24c 0x1ac 0x254 0x3f8,
      uninit_merge_off spF 8 0x3f8 8 0x400 0x400,
      uninit_merge_off spF 8 0x400 8 0x408 0x408,
      uninit_merge_off spF 8 0x408 4 0x410 0x40c,
      uninit_merge_off spF 8 0x40c 16 0x414 0x41c,
      uninit_merge_off spF 8 0x41c 16 0x424 0x42c,
      uninit_merge_off spF 8 0x42c 4 0x434 0x430,
      uninit_merge_off spF 8 0x430 312 0x438 0x568,
      uninit_merge_off spF 8 0x568 0x720 0x570 0xc88
    ]
    exact Reaches.mono_pre (by sep_perm)
      (hcont hf_le r568 pa1 sa1 rfl rfl rfl rfl rfl rfl rfl hsimd5 (by omega) (by omega))
  -- Dispatch `cbz x8` for `load_session` future drop
  have hfold_70 := b14_fold_mdpArgsBlock_q pl (a.futPtr + 0x70#64) a
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfold_70
  have hfold_saved :
      (ptsTo (rb0.sp - 0x70#64) .full
          (leBytes64 (rb0.simd.v9.truncate 64) ++ leBytes64 (rb0.simd.v8.truncate 64)) ∗
        ptsTo ((rb0.sp - 0x70#64) + 0x10#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo ((rb0.sp - 0x70#64) + 0x20#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
        ptsTo ((rb0.sp - 0x70#64) + 0x30#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
        ptsTo ((rb0.sp - 0x70#64) + 0x40#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo ((rb0.sp - 0x70#64) + 0x50#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo ((rb0.sp - 0x70#64) + 0x60#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) =
      MdpSavedRegs (rb0.sp - 0x70#64) rb0 := rfl
  sym_branch hdz
  · sym_bind_regs rD0
    exact Reaches.mono_pre
      (by simp only [b14_leBytes128_append, b14_leBytes128_quad64_hi, b14_ptsTo32_pair16_split,
            BitVec.add_assoc, BitVec.reduceAdd]
          sep_rw [Entails.of_eq hfold_70, Entails.of_eq hfold_saved]; sep_perm)
      (hjoinD rD0 cs_of_fields)
  · sym_steps 1; sym_step; sym_bind_regs rCallD
    have hcsPre : CalleeSavedPreserved rPreD rCallD := cs_of_fields
    exact reaches_blr_call (rb := rCallD) (cap := rem - 3328)
      (nextPc := (shiftAtomPl pl bug14MdpAtom.id b14Win01e4Atom.id 0x01e4).atomAddr
        b14Win01e4Atom.id + 0x44#64)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _) sdeps.fut_drop_noop_ok) hspF_al rfl
      (by dsimp [noopRetSpec]; omega) (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl)
      fun rD1 hcsD1 =>
        Reaches.mono_pre
          (by dsimp only [noopRetSpec, rCallD]
              simp only [b14_leBytes128_append, b14_leBytes128_quad64_hi, b14_ptsTo32_pair16_split,
                BitVec.add_assoc, BitVec.reduceAdd]
              sep_rw [Entails.of_eq hfold_70, Entails.of_eq hfold_saved]; sep_perm)
          (hjoinD rD1 (CalleeSavedPreserved.trans hcsPre hcsD1))

set_option maxHeartbeats 600000 in
/-- Stage 1 (`+0x0000 -> +0x09c0`): `load_session = none` -> empty `SessionRecord` ->
`is_trusted_identity = true` -> `promote_matching_session = false` -> `dealloc(33)` ->
direct fallthrough to `+0x09c0` (version check removed in `Synthetic/Bug14`). -/
theorem b14_stage1_load_trust_promote_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (a : MdpArgs) {abortEnv Frame : SepProp}
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps abortEnv)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K synOpkProtocolOps
      cliStoresSpqrOps abortEnv)
    {rb0 : MachineRegs} {rem pa0 sa0 : Nat}
    {dqCt dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chIdPeers chSess : DirChanges}
    {post : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hmdp : ctx ⊢ CodeAtomLoaded bug14MdpAtom pl)
    (hcst20 : ctx ⊢ RODataAtomLoaded bug14Cst16Off20Atom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (ha : B14MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hrx0 : rb0.x0 = a.pollSretPtr) (hrx1 : rb0.x1 = a.futPtr) (hrx2 : rb0.x2 = a.cxPtr)
    (hrem : 3328 + 48 + m.mallocStackNeed + m.freeStackNeed + cliStoresSpqrOps.pollStack +
      synOpkProtocolOps.callStack ≤ rem)
    (hrn : rName.length ≤ 8180)
    (hdvr_s : DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hdvr_p : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hdeser_b : ∀ bs,
      dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → cliStoresSpqrOps.sessDeserBounded bs)
    (hload : evalLoadSession cliStoresSpqrOps.sessDec entries chSess rName rDev = some none)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some none)
    (hprom_bnd : synOpkProtocolOps.promoteMatchingBounded [] none)
    (hprom_false :
      synOpkProtocolOps.promoteMatch [] none pm.messageVersion.toNat pm.baseKey.serialize =
        some (false, [], none))
    (hpa0 : mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys + mallocPhysCost 32 +
      cliStoresSpqrOps.pollPhys + mallocPhysCost 33 + synOpkProtocolOps.callPhys ≤ pa0)
    (hsa0 : mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots + mallocSlotsCost 32 +
      cliStoresSpqrOps.pollSlots + mallocSlotsCost 33 + synOpkProtocolOps.callSlots ≤ sa0)
    (hcont : 3328 ≤ rb0.sp.toNat → ∀ (r9c0 : MachineRegs) (pa2 sa2 : Nat),
      r9c0.sp = rb0.sp - 0xd00#64 → r9c0.x19 = a.futPtr → r9c0.x20 = a.pollSretPtr →
      r9c0.x22 = pl.atomAddr signedPreKeyStoreVtAtom.id → r9c0.x26 = a.cxPtr →
      r9c0.x27 = a.futPtr + 0x390#64 → r9c0.x28 = a.signedPreKeyStorePtr →
      r9c0.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 r9c0 →
      pa0 - (mallocPhysCost 24 + cliStoresSpqrOps.sessPollPhys + mallocPhysCost 32 +
        cliStoresSpqrOps.pollPhys + mallocPhysCost 33 + synOpkProtocolOps.callPhys) ≤ pa2 →
      sa0 - (mallocSlotsCost 24 + cliStoresSpqrOps.sessPollSlots + mallocSlotsCost 32 +
        cliStoresSpqrOps.pollSlots + mallocSlotsCost 33 + synOpkProtocolOps.callSlots) ≤ sa2 →
      let spF := rb0.sp - 0xd00#64
      Reaches onExit (pl.atomAddr bug14MdpAtom.id + 0x09c0#64)
        (ctx ∗ regsOwn r9c0 ∗ StackBelow spF (rem - 3328) ∗
          ptsToUninit a.futPtr 0x70 ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
          ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
          B14PpiEnv pl a ∗
          ptsToUninit (a.futPtr + 0x398#64) 0x60 ∗
          ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
          ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
          ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
          ptsToU64 spF .full 0#64 ∗
          ptsToUninit (spF + 8#64) 0x98 ∗
          ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4f2#64) ∗
          ptsToUninit (spF + 0xa8#64) 0x10 ∗
          ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x398#64) ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToUninit (spF + 0xc8#64) 0xbc8 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          DirOwn m.Block (a.identityStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug14MdpAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp rem ∗
        MdpFutureInitOwn pl a.futPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr
          a.sessionStorePtr a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr
          a.kyberPreKeyStorePtr a.csprngPtr ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa0 sa0 ∗ Frame) post := by
  have hdealloc_ok : ∀ ptr req pa' sa',
      AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustDeallocSym) ctx
        (LibsignalBinary.Proofs.Cli.RatchetDrop1.freeBlockNoRefundSpec
          m.Heap m.Block ptr req pa' sa' m.freeStackNeed) :=
    fun ptr req pa' sa' => dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b14_stage1a_load_ok m a sdeps hplR hno_ven hmc_sym hmc_code hmdp hrt hm hvt ha hsp0
      hrx0 hrx1 hrx2 (by omega) hrn hdvr_s hdeser_b hload (by omega) (by omega)
      fun hf_le r568 pa1 sa1 hr_sp hr_19 hr_20 hr_21 hr_26 hr_28 hr_29 hsimd1 hpa1 hsa1 => ?_)
  dsimp only
  let spF := rb0.sp - 0xd00#64
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bnd : spF.toNat + 0xc90 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.1
  have hid80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64 := ha.2.1
  have h400_al : (spF + 0x400#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h400_48 : (spF + 0x400#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hct_248 : a.ctPtr.toNat + 248 ≤ 2 ^ 64 := ha.1.2.2.2.2.2.2.2.2.2.2.2.1
  -- Split `a.futPtr` (`0xe0..0x250`, `0x2c1..0x7d8`) and `spF` (`8..0xc90`) for `b14Win0568Atom`
  sep_rw [
    ← uninit_merge_off a.futPtr 0xe0 16 0x160 0xf0 0x170,
    ← uninit_merge_off a.futPtr 0xf0 16 0x150 0x100 0x160,
    ← uninit_merge_off a.futPtr 0x2c1 7 0x510 0x2c8 0x517,
    ← uninit_merge_off a.futPtr 0x2c8 16 0x500 0x2d8 0x510,
    ← uninit_merge_off a.futPtr 0x2d8 8 0x4f8 0x2e0 0x500,
    ← uninit_merge_off a.futPtr 0x2e0 8 0x4f0 0x2e8 0x4f8,
    ← uninit_merge_off a.futPtr 0x2e8 32 0x4d0 0x308 0x4f0,
    ← uninit_merge_off a.futPtr 0x308 32 0x4b0 0x328 0x4d0,
    ← uninit_merge_off a.futPtr 0x328 8 0x4a8 0x330 0x4b0,
    ← uninit_merge_off a.futPtr 0x330 32 0x488 0x350 0x4a8,
    ← uninit_merge_off a.futPtr 0x350 32 0x468 0x370 0x488,
    ← uninit_merge_off a.futPtr 0x370 16 0x458 0x380 0x468,
    ← uninit_merge_off a.futPtr 0x380 8 0x450 0x388 0x458,
    ← uninit_merge_off a.futPtr 0x388 8 0x448 0x390 0x450,
    ← uninit_merge_off a.futPtr 0x390 1 0x447 0x391 0x448,
    ← uninit_merge_off a.futPtr 0x391 7 0x440 0x398 0x447,
    ← uninit_merge_off a.futPtr 0x398 8 0x438 0x3a0 0x440,
    ← uninit_merge_off a.futPtr 0x3a0 8 0x430 0x3a8 0x438,
    ← uninit_merge_off a.futPtr 0x3a8 0x50 0x3e0 0x3f8 0x430,
    ← uninit_merge_off a.futPtr 0x3f8 8 0x3d8 0x400 0x3e0,
    ← uninit_merge_off a.futPtr 0x400 8 0x3d0 0x408 0x3d8,
    ← uninit_merge_off a.futPtr 0x408 8 0x3c8 0x410 0x3d0,
    ← uninit_merge_off a.futPtr 0x410 8 0x3c0 0x418 0x3c8,
    ← uninit_merge_off a.futPtr 0x418 8 0x3b8 0x420 0x3c0,
    ← uninit_merge_off a.futPtr 0x420 8 0x3b0 0x428 0x3b8,
    ← uninit_merge_off a.futPtr 0x428 8 0x3a8 0x430 0x3b0,
    ← uninit_merge_off a.futPtr 0x430 8 0x3a0 0x438 0x3a8,
    ← uninit_merge_off a.futPtr 0x438 8 0x398 0x440 0x3a0,
    ← uninit_merge_off a.futPtr 0x440 8 0x390 0x448 0x398,
    ← uninit_merge_off a.futPtr 0x448 8 0x388 0x450 0x390,
    ← uninit_merge_off a.futPtr 0x450 8 0x380 0x458 0x388,
    ← uninit_merge_off a.futPtr 0x458 8 0x378 0x460 0x380,
    ← uninit_merge_off a.futPtr 0x460 8 0x370 0x468 0x378,
    ← uninit_merge_off a.futPtr 0x468 8 0x368 0x470 0x370,
    ← uninit_merge_off a.futPtr 0x470 8 0x360 0x478 0x368,
    ← uninit_merge_off a.futPtr 0x478 8 0x358 0x480 0x360,
    ← uninit_merge_off a.futPtr 0x480 8 0x350 0x488 0x358,
    ← uninit_merge_off a.futPtr 0x488 8 0x348 0x490 0x350,
    ← uninit_merge_off a.futPtr 0x490 8 0x340 0x498 0x348,
    ← uninit_merge_off a.futPtr 0x498 8 0x338 0x4a0 0x340,
    ← uninit_merge_off a.futPtr 0x4a0 8 0x330 0x4a8 0x338,
    ← uninit_merge_off a.futPtr 0x4a8 8 0x328 0x4b0 0x330,
    ← uninit_merge_off a.futPtr 0x4b0 0x41 0x2e7 0x4f1 0x328,
    ← uninit_merge_off a.futPtr 0x4f1 1 0x2e6 0x4f2 0x2e7,
    ← uninit_merge_off a.futPtr 0x4f2 1 0x2e5 0x4f3 0x2e6,
    ← uninit_merge_off spF 8 0x98 0xbf0 0xa0 0xc88,
    ← uninit_merge_off spF 0xa0 8 0xbe8 0xa8 0xbf0,
    ← uninit_merge_off spF 0xa8 0x10 0xbd8 0xb8 0xbe8,
    ← uninit_merge_off spF 0xb8 8 0xbd0 0xc0 0xbd8,
    ← uninit_merge_off spF 0xc0 8 0xbc8 0xc8 0xbd0,
    ← uninit_merge_off spF 0xc8 8 0xbc0 0xd0 0xbc8,
    ← uninit_merge_off spF 0xd0 16 0xbb0 0xe0 0xbc0,
    ← uninit_merge_off spF 0xe0 8 0xba8 0xe8 0xbb0,
    ← uninit_merge_off spF 0xe8 0x318 0x890 0x400 0xba8,
    ← uninit_merge_off spF 0x400 48 0x860 0x430 0x890
  ]
  -- Pair `MdpArgsBlock` at `a.futPtr + 0x70` for 128-bit loads in `0x580..0x5a8`
  have hargs70_q : MdpArgsBlock pl (a.futPtr + 0x70#64) a =
      (ptsTo (a.futPtr + 0x70#64) .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr) ∗
        ptsToU64 (a.futPtr + 0x80#64) .full a.localAddrPtr ∗
        ptsToU64 (a.futPtr + 0x88#64) .full a.sessionStorePtr ∗
        ptsToU64 (a.futPtr + 0x90#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
        ptsTo (a.futPtr + 0x98#64) .full
          (leBytes64 a.identityStorePtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
        ptsTo (a.futPtr + 0xa8#64) .full
          (leBytes64 a.preKeyStorePtr ++ leBytes64 (pl.atomAddr preKeyStoreVtAtom.id)) ∗
        ptsTo (a.futPtr + 0xb8#64) .full
          (leBytes64 a.signedPreKeyStorePtr ++ leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id)) ∗
        ptsTo (a.futPtr + 0xc8#64) .full
          (leBytes64 a.kyberPreKeyStorePtr ++ leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) ∗
        ptsToU64 (a.futPtr + 0xd8#64) .full a.csprngPtr) := by
    symm
    dsimp only [MdpArgsBlock]
    rw [← ptsToU64_pair_eq (a.futPtr + 0x70#64), ← ptsToU64_pair_eq (a.futPtr + 0x98#64),
      ← ptsToU64_pair_eq (a.futPtr + 0xa8#64), ← ptsToU64_pair_eq (a.futPtr + 0xb8#64),
      ← ptsToU64_pair_eq (a.futPtr + 0xc8#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  sep_rw [Entails.of_eq hargs70_q]
  -- Materialize 336 B at `a.futPtr + 0x100` for empty `SessionRecordRawOwn`
  refine reaches_mat_uninit (a.futPtr + 0x100#64) 336 (by sep_frame; exact Entails.rfl)
    fun tail336 htl336 => ?_
  refine b14_with_rodata b14Win0568Atom 0x0568 bug14Cst16Off20Atom (by decide) hcst20
    (by sep_frame; exact Entails.rfl) ?_
  rw [b14_cst16_off20_bytes_eq]
  refine reaches_pers_extract (b14_vt_is_trusted hvt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_fut_vt sdeps.vt_is_trusted_id (by sep_frame; exact Entails.rfl) ?_
  dsimp only
  -- Step `b14Win0568Atom` (`+0x0568..+0x0714`)
  refine reaches_with_sub bug14MdpAtom b14Win0568Atom 0x0568 0 hmdp hno_ven b14Win0568Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode568 hven568 => ?_
  have _ := hcode568; have _ := hven568 b14Win0568Atom.id 0x124
  rw [regs_eq_of_fields r568
    { r568 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0xe0#64,
                x26 := a.cxPtr, x28 := a.futPtr + 0x2c8#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hr_sp) (h19 := hr_19) (h20 := hr_20) (h21 := hr_21) (h26 := hr_26)
    (h28 := hr_28) (h29 := hr_29)]
  sym_steps to 0x4c
  -- Regroup `a.futPtr + 0x2c8..0x328` for `ldp q0, q1, [x19, #0x2d0]` (`0x5bc`), `0x2f0`, `0x310`
  have hp2c8 := (ptsToU64_pair_eq (a.futPtr + 0x2c8#64) a.ctPtr a.remoteAddrPtr).symm
  have hq2e8 := b14_ptsTo32_pair16_split (a.futPtr + 0x2e8#64)
    a.identityStorePtr (pl.atomAddr identityStoreVtAtom.id)
    a.preKeyStorePtr (pl.atomAddr preKeyStoreVtAtom.id)
  have hq308 := b14_ptsTo32_pair16_split (a.futPtr + 0x308#64)
    a.signedPreKeyStorePtr (pl.atomAddr signedPreKeyStoreVtAtom.id)
    a.kyberPreKeyStorePtr (pl.atomAddr kyberPreKeyStoreVtAtom.id)
  have hp2e8 := (ptsToU64_pair_eq (a.futPtr + 0x2e8#64)
    a.identityStorePtr (pl.atomAddr identityStoreVtAtom.id)).symm
  have hp2f8 := (ptsToU64_pair_eq (a.futPtr + 0x2f8#64)
    a.preKeyStorePtr (pl.atomAddr preKeyStoreVtAtom.id)).symm
  have hp308 := (ptsToU64_pair_eq (a.futPtr + 0x308#64)
    a.signedPreKeyStorePtr (pl.atomAddr signedPreKeyStoreVtAtom.id)).symm
  have hp318 := (ptsToU64_pair_eq (a.futPtr + 0x318#64)
    a.kyberPreKeyStorePtr (pl.atomAddr kyberPreKeyStoreVtAtom.id)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq2e8 hq308
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp2c8 hp2e8 hp2f8 hp308 hp318
  simp only [b14_leBytes128_append]
  sep_rw [Entails.of_eq hp2c8]
  sep_rw [Entails.of_eq hq2e8, Entails.of_eq hq308]
  sep_rw [Entails.of_eq hp2e8, Entails.of_eq hp2f8, Entails.of_eq hp308, Entails.of_eq hp318]
  -- Now form the exact 32-B / 16-B slices loaded at `0x2d0`, `0x2f0`, `0x310`
  have hl2d0 :
      (ptsToU64 (a.futPtr + 0x2d0#64) .full a.remoteAddrPtr ∗
        ptsToU64 (a.futPtr + 0x2d8#64) .full a.localAddrPtr ∗
        ptsToU64 (a.futPtr + 0x2e0#64) .full (a.futPtr + 0xe0#64) ∗
        ptsToU64 (a.futPtr + 0x2e8#64) .full a.identityStorePtr) =
      ptsTo (a.futPtr + 0x2d0#64) .full
        (leBytes64 a.remoteAddrPtr ++ leBytes64 a.localAddrPtr ++
          (leBytes64 (a.futPtr + 0xe0#64) ++ leBytes64 a.identityStorePtr)) := by
    rw [b14_ptsTo32_pair16_split, ← ptsToU64_pair_eq, ← ptsToU64_pair_eq]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  have hl2f0 :
      (ptsToU64 (a.futPtr + 0x2f0#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
        ptsToU64 (a.futPtr + 0x2f8#64) .full a.preKeyStorePtr ∗
        ptsToU64 (a.futPtr + 0x300#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
        ptsToU64 (a.futPtr + 0x308#64) .full a.signedPreKeyStorePtr) =
      ptsTo (a.futPtr + 0x2f0#64) .full
        (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr ++
          (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 a.signedPreKeyStorePtr)) := by
    rw [b14_ptsTo32_pair16_split, ← ptsToU64_pair_eq, ← ptsToU64_pair_eq]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  have hl310 := ptsToU64_pair_eq (a.futPtr + 0x310#64)
    (pl.atomAddr signedPreKeyStoreVtAtom.id) a.kyberPreKeyStorePtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hl310
  sep_rw [Entails.of_eq hl2d0]
  sym_steps to 0x5c
  sep_rw [Entails.of_eq hl2d0.symm]
  sym_steps to 0x64
  sep_rw [Entails.of_eq hl2f0]
  sym_steps to 0x68
  sep_rw [Entails.of_eq hl2f0.symm]
  sym_steps to 0x74
  rw [show BitVec.truncate 64 (a.localAddrPtr ++ a.remoteAddrPtr) = a.remoteAddrPtr by
    ext i hi; simp]
  sym_steps to 0x7c
  sep_rw [Entails.of_eq hl310]
  sym_steps to 0x84
  rw [show BitVec.truncate 64 (a.preKeyStorePtr ++ pl.atomAddr identityStoreVtAtom.id) =
      pl.atomAddr identityStoreVtAtom.id by ext i hi; simp]
  sym_steps to 0x90
  sep_rw [Entails.of_eq hl310.symm]
  -- Call `is_trusted_identity` via `blr x8` (`0x5f8`, localOff `0x90`)
  sym_step; sym_bind_regs rT0
  have hsimdT0 : SimdV10To15Eq rb0 rT0 := simdV10To15Eq_upd hsimd1
  refine reaches_blr_call (rb := rT0) (cap := rem - 3328)
    (nextPc := (shiftAtomPl pl bug14MdpAtom.id b14Win0568Atom.id 0x0568).atomAddr
      b14Win0568Atom.id + 0x94#64)
    (liftSubSymOk bug14MdpAtom.id b14Win0568Atom 0x0568
      (sdeps.is_trusted_id_ok a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) 1#8 pa1 sa1))
    hspF_al rfl (by dsimp [isTrustedIdentitySpec]; omega)
    (by dsimp only [rT0, isTrustedIdentitySpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rT1 hcsT1 => ?_
  dsimp only [isTrustedIdentitySpec]
  sym_open_inv as ⟨htVt⟩
  have hsimdT1 : SimdV10To15Eq rb0 rT1 := simdV10To15Eq_step hsimdT0 hcsT1
  rw [regs_eq_of_fields rT1
    { rT1 with sp := spF, x1 := pl.atomAddr isTrustedIdentityFutVtAtom.id, x19 := a.futPtr,
               x20 := a.pollSretPtr, x26 := a.cxPtr, x27 := a.futPtr + 0x390#64,
               x29 := rb0.sp - 0x60#64 }
    (hsp := hcsT1.sp_eq) (h1 := htVt) (h19 := hcsT1.x19_eq) (h20 := hcsT1.x20_eq)
    (h26 := hcsT1.x26_eq) (h27 := hcsT1.x27_eq) (h29 := hcsT1.x29_eq)]
  sym_steps to 0xa8; sym_step; sym_bind_regs rPT0
  -- Call `is_trusted_identity::poll` via `blr x9` (`0x610`, localOff `0xa8`)
  sep_rw [b14_cliAddressOwn_split_ref m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨pad7R2, hpad7R2⟩
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, _, hpad7Pm⟩
  refine reaches_blr_call (rb := rPT0) (cap := rem - 3328)
    (nextPc := (shiftAtomPl pl bug14MdpAtom.id b14Win0568Atom.id 0x0568).atomAddr
      b14Win0568Atom.id + 0xac#64)
    (liftSubAtomOk bug14MdpAtom.id b14Win0568Atom 0x0568
      (sdeps.poll_is_trusted_id_ok (spF + 0x400#64) rT1.x0 a.identityStorePtr a.remoteAddrPtr
        (a.ctPtr + 0xc8#64) 1#8 .full dqR dqCt dqFs entries chIdPeers rName rDev pm.identityKey
        (pa1 - mallocPhysCost 32) (sa1 - mallocSlotsCost 32)))
    hspF_al rfl (by dsimp [isTrustedIdentityPollSpec]; omega)
    (by dsimp only [rPT0, isTrustedIdentityPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h400_al, h400_48, hid80, hrn, hdvr_p, by omega, by omega⟩,
          emp_sepConj]
        sep_frame; exact Entails.rfl) fun rT2 hcsT2 => ?_
  dsimp only [isTrustedIdentityPollSpec]
  sym_open_inv as ⟨paT, saT, hpaT, hsaT⟩
  have hsimdT2 : SimdV10To15Eq rb0 rT2 := simdV10To15Eq_step (simdV10To15Eq_upd hsimdT1) hcsT2
  sep_rw [b14_cliAddressOwn_of_ref m.Block a.remoteAddrPtr dqR rName rDev hpad7R2]
  rw [hpeer]; dsimp only [Option.map, PollReadyBoolResultOwn]
  simp only [↓reduceIte, resultOkNeg2Word]
  sym_open_inv as ⟨tail39, _, hl39⟩
  let bs40T : List (BitVec 8) := 1#8 :: tail39
  have hbs40T : bs40T.length = 40 := by simp [bs40T, hl39]
  have hjoinT : (ptsToU8 ((spF + 0x400#64) + 8#64) .full 1#8 ∗
      ptsTo ((spF + 0x400#64) + 9#64) .full tail39) = ptsTo (spF + 0x408#64) .full bs40T := by
    dsimp only [ptsToU8, bs40T]
    have h := ptsTo_append (addr := spF + 0x408#64) (dq := .full)
      (bs1 := [1#8]) (bs2 := tail39) (by simp [hl39])
    rw [List.singleton_append, show BitVec.ofNat 64 ([1#8] : List (BitVec 8)).length = 1#64 from rfl]
      at h
    rw [show (spF + 0x400#64) + 8#64 = spF + 0x408#64 by bv_omega,
      show (spF + 0x400#64) + 9#64 = (spF + 0x408#64) + 1#64 by bv_omega]
    exact h.symm
  sep_rw [Entails.of_eq hjoinT]
  have hsp40T := split_tail40_words5 (spF + 0x408#64) hbs40T
  rw [split_u64_1_4_2_1 (spF + 0x408#64) (word64OfBytesLE bs40T 0),
    ← ptsToU32_pair_u64 ((spF + 0x408#64) + 16#64) (word64OfBytesLE (bs40T.drop 16) 0)] at hsp40T
  have htrunc1 : (word64OfBytesLE bs40T 0).truncate 8 = 1#8 :=
    b14_word64_cons_trunc8 1#8 (by omega : 7 ≤ tail39.length)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, htrunc1] at hsp40T
  sep_rw [Entails.of_eq hsp40T]
  refine reaches_bupd_sub
    (boxedFut32Trust_to_raw m.Block rT1.x0 a.identityStorePtr a.remoteAddrPtr
      (a.ctPtr + 0xc8#64) 1#8 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfpT_nz, hfpT_al, hfpT_32⟩
  rw [regs_eq_of_fields rT2
    { rT2 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x26 := a.cxPtr,
               x27 := a.futPtr + 0x390#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsT2.sp_eq) (h19 := hcsT2.x19_eq) (h20 := hcsT2.x20_eq)
    (h26 := hcsT2.x26_eq) (h27 := hcsT2.x27_eq) (h29 := hcsT2.x29_eq)]
  sym_steps to 0x108; sym_bind_regs rPreT
  have hsimdPreT : SimdV10To15Eq rb0 rPreT := simdV10To15Eq_upd hsimdT2
  let wB8_t : BitVec 64 := ((word64OfBytesLE (bs40T.drop 16) 0 >>> 32).truncate 32).zeroExtend 64
  let wC8_t : BitVec 64 := word64OfBytesLE (bs40T.drop 32) 0
  let wE0_t : BitVec 64 := ((word64OfBytesLE (bs40T.drop 16) 0).truncate 32).zeroExtend 64
  have hjoinT2 : ∀ (rDT : MachineRegs), CalleeSavedPreserved rPreT rDT →
      Reaches onExit ((shiftAtomPl pl bug14MdpAtom.id b14Win0568Atom.id 0x0568).atomAddr
          b14Win0568Atom.id + 0x114#64)
        (CodeAtomLoaded b14Win0568Atom (shiftAtomPl pl bug14MdpAtom.id b14Win0568Atom.id 0x0568) ∗
          ctx ∗ regsOwn rDT ∗ StackBelow spF (rem - 3328) ∗
          ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id) .discarded
            (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
          ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 0x08#64) .discarded 32#64 ∗
          ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 0x10#64) .discarded 8#64 ∗
          ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 0x18#64) .discarded
            (pl.atomAddr isTrustedIdentityPollAtom.id) ∗
          ptsToUninit rT1.x0 32 ∗ m.Block rT1.x0 32 ∗ m.Heap paT saT ∗
          ptsTo (a.futPtr + 0xe0#64) .full (leBytes64 0#64 ++ leBytes64 8#64) ∗
          ptsTo (a.futPtr + 0xf0#64) .full (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) ∗
          ptsTo (a.futPtr + 0x100#64) .full tail336 ∗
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
          ptsToU64 (a.futPtr + 0x388#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToU8 (a.futPtr + 0x390#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x391#64) 7 ∗
          ptsToU64 (a.futPtr + 0x398#64) .full rT1.x0 ∗
          ptsToU64 (a.futPtr + 0x3a0#64) .full (pl.atomAddr isTrustedIdentityFutVtAtom.id) ∗
          ptsToUninit (a.futPtr + 0x3a8#64) 0x50 ∗
          ptsToUninit (a.futPtr + 0x3f8#64) 8 ∗ ptsToUninit (a.futPtr + 0x400#64) 8 ∗
          ptsToUninit (a.futPtr + 0x408#64) 8 ∗ ptsToUninit (a.futPtr + 0x410#64) 8 ∗
          ptsToUninit (a.futPtr + 0x418#64) 8 ∗ ptsToUninit (a.futPtr + 0x420#64) 8 ∗
          ptsToUninit (a.futPtr + 0x428#64) 8 ∗ ptsToUninit (a.futPtr + 0x430#64) 8 ∗
          ptsToUninit (a.futPtr + 0x438#64) 8 ∗ ptsToUninit (a.futPtr + 0x440#64) 8 ∗
          ptsToUninit (a.futPtr + 0x448#64) 8 ∗ ptsToUninit (a.futPtr + 0x450#64) 8 ∗
          ptsToUninit (a.futPtr + 0x458#64) 8 ∗ ptsToUninit (a.futPtr + 0x460#64) 8 ∗
          ptsToUninit (a.futPtr + 0x468#64) 8 ∗ ptsToUninit (a.futPtr + 0x470#64) 8 ∗
          ptsToUninit (a.futPtr + 0x478#64) 8 ∗ ptsToUninit (a.futPtr + 0x480#64) 8 ∗
          ptsToUninit (a.futPtr + 0x488#64) 8 ∗ ptsToUninit (a.futPtr + 0x490#64) 8 ∗
          ptsToUninit (a.futPtr + 0x498#64) 8 ∗ ptsToUninit (a.futPtr + 0x4a0#64) 8 ∗
          ptsToUninit (a.futPtr + 0x4a8#64) 8 ∗ ptsToUninit (a.futPtr + 0x4b0#64) 0x41 ∗
          ptsToUninit (a.futPtr + 0x4f1#64) 1 ∗ ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
          ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
          ptsToU64 (spF + 0xb8#64) .full wB8_t ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToU64 (spF + 0xc8#64) .full wC8_t ∗
          ptsTo (spF + 0xd0#64) .full (leBytes64 (a.futPtr + 0x390#64) ++ leBytes64 a.pollSretPtr) ∗
          ptsToU64 (spF + 0xe0#64) .full wE0_t ∗
          ptsToUninit (spF + 0xe8#64) 0x318 ∗
          ptsToU64 (spF + 0x400#64) .full (-2#64) ∗
          ptsToU8 (spF + 0x408#64) .full 1#8 ∗
          ptsToU32 (spF + 0x409#64) .full ((word64OfBytesLE bs40T 0 >>> 8).truncate 32) ∗
          ptsToU16 (spF + 0x40d#64) .full ((word64OfBytesLE bs40T 0 >>> 40).truncate 16) ∗
          ptsToU8 (spF + 0x40f#64) .full ((word64OfBytesLE bs40T 0 >>> 56).truncate 8) ∗
          ptsToU64 (spF + 0x410#64) .full (word64OfBytesLE (bs40T.drop 8) 0) ∗
          ptsToU32 (spF + 0x418#64) .full ((word64OfBytesLE (bs40T.drop 16) 0).truncate 32) ∗
          ptsToU32 (spF + 0x41c#64) .full ((word64OfBytesLE (bs40T.drop 16) 0 >>> 32).truncate 32) ∗
          ptsToU64 (spF + 0x420#64) .full (word64OfBytesLE (bs40T.drop 24) 0) ∗
          ptsToU64 (spF + 0x428#64) .full (word64OfBytesLE (bs40T.drop 32) 0) ∗
          ptsToUninit (spF + 0x430#64) 0x860 ∗
          ptsTo (a.futPtr + 0x70#64) .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr) ∗
          ptsToU64 (a.futPtr + 0x80#64) .full a.localAddrPtr ∗
          ptsToU64 (a.futPtr + 0x88#64) .full a.sessionStorePtr ∗
          ptsToU64 (a.futPtr + 0x90#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
          ptsTo (a.futPtr + 0x98#64) .full
            (leBytes64 a.identityStorePtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
          ptsTo (a.futPtr + 0xa8#64) .full
            (leBytes64 a.preKeyStorePtr ++ leBytes64 (pl.atomAddr preKeyStoreVtAtom.id)) ∗
          ptsTo (a.futPtr + 0xb8#64) .full
            (leBytes64 a.signedPreKeyStorePtr ++ leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id)) ∗
          ptsTo (a.futPtr + 0xc8#64) .full
            (leBytes64 a.kyberPreKeyStorePtr ++ leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) ∗
          ptsToU64 (a.futPtr + 0xd8#64) .full a.csprngPtr ∗
          ptsToUninit a.futPtr 0x70 ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
          ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
          ptsToU64 spF .full 0#64 ∗ ptsToUninit (spF + 8#64) 0x98 ∗
          ptsToUninit (spF + 0xa0#64) 8 ∗ ptsToUninit (spF + 0xa8#64) 0x10 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt
            pm.message innerAddrs ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt
            pm.preKeyId ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64)
            dqCt pm.serialized ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64)
            dqCt pm.kyberPayload ∗
          PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
          IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
          ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
          ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
          ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
          ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          DirOwn m.Block (a.identityStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ Frame) post := by
    intro rDT hcsDT
    have hsimdDT : SimdV10To15Eq rb0 rDT := simdV10To15Eq_step hsimdPreT hcsDT
    rw [regs_eq_of_fields rDT
      { rDT with sp := spF, x19 := a.futPtr, x21 := rT1.x0, x22 := (-2#64 : BitVec 64),
                 x26 := pl.atomAddr isTrustedIdentityFutVtAtom.id, x28 := 1#64,
                 x29 := rb0.sp - 0x60#64 }
      (hsp := hcsDT.sp_eq) (h19 := hcsDT.x19_eq) (h21 := hcsDT.x21_eq) (h22 := hcsDT.x22_eq)
      (h26 := hcsDT.x26_eq) (h28 := by rw [hcsDT.x28_eq]; dsimp only [rPreT]; bv_omega)
      (h29 := hcsDT.x29_eq)]
    sym_steps 4
    sym_call (liftSubSymOk bug14MdpAtom.id b14Win0568Atom 0x0568 (hdealloc_ok rT1.x0 32 paT saT))
    have hcsDeT := ‹CalleeSavedPreserved _ _›
    -- Split `0x330..0x380` and `spF + 0xd0` into u64s for `0x690..0x714`
    have hs330 :
        ptsTo (a.futPtr + 0x330#64) .full
          (leBytes64 a.remoteAddrPtr ++ leBytes64 a.localAddrPtr ++
            (leBytes64 (a.futPtr + 0xe0#64) ++ leBytes64 a.identityStorePtr)) =
        (ptsToU64 (a.futPtr + 0x330#64) .full a.remoteAddrPtr ∗
          ptsToU64 (a.futPtr + 0x338#64) .full a.localAddrPtr ∗
          ptsToU64 (a.futPtr + 0x340#64) .full (a.futPtr + 0xe0#64) ∗
          ptsToU64 (a.futPtr + 0x348#64) .full a.identityStorePtr) := by
      rw [b14_ptsTo32_pair16_split, ← ptsToU64_pair_eq, ← ptsToU64_pair_eq]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
    have hs350 :
        ptsTo (a.futPtr + 0x350#64) .full
          (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr ++
            (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 a.signedPreKeyStorePtr)) =
        (ptsToU64 (a.futPtr + 0x350#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
          ptsToU64 (a.futPtr + 0x358#64) .full a.preKeyStorePtr ∗
          ptsToU64 (a.futPtr + 0x360#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
          ptsToU64 (a.futPtr + 0x368#64) .full a.signedPreKeyStorePtr) := by
      rw [b14_ptsTo32_pair16_split, ← ptsToU64_pair_eq, ← ptsToU64_pair_eq]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
    have hs370 := (ptsToU64_pair_eq (a.futPtr + 0x370#64)
      (pl.atomAddr signedPreKeyStoreVtAtom.id) a.kyberPreKeyStorePtr).symm
    have hsp_d0 := (ptsToU64_pair_eq (spF + 0xd0#64) (a.futPtr + 0x390#64) a.pollSretPtr).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs370 hsp_d0
    sep_rw [Entails.of_eq hs330, Entails.of_eq hs350, Entails.of_eq hs370, Entails.of_eq hsp_d0]
    sym_steps 34; sym_bind_regs r800
    have hsimd800 : SimdV10To15Eq rb0 r800 := b14_simd_after_call hsimdDT hcsDeT
    b14_exit_to ctx 0x0800#64
    -- Pack empty `SessionRecordRawOwn` at `a.futPtr + 0xe0`
    have hpack_empty_sr :
        (ptsTo (a.futPtr + 0xe0#64) .full (leBytes64 0#64 ++ leBytes64 8#64) ∗
          ptsTo (a.futPtr + 0xf0#64) .full (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) ∗
          ptsTo (a.futPtr + 0x100#64) .full tail336) ⊢
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none := by
      have hp1 := (ptsToU64_pair_eq (a.futPtr + 0xe0#64) 0#64 8#64).symm
      have hp2 := (ptsToU64_pair_eq (a.futPtr + 0xf0#64) 0#64 vecNoneNicheWord).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp1 hp2
      rw [hp1, hp2]
      have hvv : (ptsToU64 (a.futPtr + 0xe0#64) .full 0#64 ∗
          ptsToU64 (a.futPtr + 0xe8#64) .full 8#64 ∗ ptsToU64 (a.futPtr + 0xf0#64) .full 0#64) ⊢
          RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [] := by
        unfold RustVecVecU8Own
        refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 8#64)
        rw [pure_eq_emp ⟨by bv_omega, by decide, by decide, by decide, by decide, by decide, by decide⟩,
          emp_sepConj]
        simp only [↓reduceIte, sepConj_emp, List.length_nil]
        rw [show (a.futPtr + 0xe0#64) + 8#64 = a.futPtr + 0xe8#64 by bv_omega,
          show (a.futPtr + 0xe0#64) + 16#64 = a.futPtr + 0xf0#64 by bv_omega]; sep_perm
      have hopt : (ptsToU64 (a.futPtr + 0xf8#64) .full vecNoneNicheWord ∗
          ptsTo (a.futPtr + 0x100#64) .full tail336) ⊢
          OptSessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full none := by
        dsimp only [OptSessionStructureOwn]
        refine Entails.trans ?_ (sepExists_intro _ tail336)
        rw [pure_eq_emp ⟨by bv_omega, htl336⟩, emp_sepConj,
          show (a.futPtr + 0xf8#64) + 8#64 = a.futPtr + 0x100#64 by bv_omega]; exact Entails.rfl
      dsimp only [SessionRecordRawOwn]
      rw [pure_eq_emp (by bv_omega), emp_sepConj,
        show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]
      exact Entails.trans (by sep_perm) (sepConj_mono hvv hopt)
    refine reaches_apply_sub hpack_empty_sr (by sep_frame; exact Entails.rfl) ?_
    -- Forget dead `spF + 0xc8`, `0xd8`, `0xe0`, `0x400..0x430` and `a.futPtr` scratch slots
    refine reaches_forget_at (spF + 0xc8#64) 8 ?_
    refine reaches_forget_at (spF + 0xd8#64) 8 ?_
    refine reaches_forget_at (spF + 0xe0#64) 8 ?_
    refine reaches_forget_at (spF + 0x400#64) 8 ?_
    refine reaches_forget_at (spF + 0x408#64) 1 ?_
    refine reaches_forget_at (spF + 0x409#64) 4 ?_
    refine reaches_forget_at (spF + 0x40d#64) 2 ?_
    refine reaches_forget_at (spF + 0x40f#64) 1 ?_
    refine reaches_forget_at (spF + 0x410#64) 8 ?_
    refine reaches_forget_at (spF + 0x418#64) 4 ?_
    refine reaches_forget_at (spF + 0x41c#64) 4 ?_
    refine reaches_forget_at (spF + 0x420#64) 8 ?_
    refine reaches_forget_at (spF + 0x428#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x2c8#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x2d0#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x2d8#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x2e0#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x2e8#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x2f0#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x2f8#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x300#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x308#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x310#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x318#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x320#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x328#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x338#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x340#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x348#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x350#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x358#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x360#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x368#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x370#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x378#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x380#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x398#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x3a0#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x428#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x430#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x438#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x440#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x448#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x450#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x458#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x460#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x490#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x498#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x4a0#64) 8 ?_
    refine reaches_forget_at (a.futPtr + 0x4a8#64) 8 ?_
    sep_rw [
      uninit_merge_off spF 0xd8 8 8 0xe0 16,
      uninit_merge_off spF 0xd8 16 0x318 0xe8 0x328,
      uninit_merge_off spF 0x400 8 1 0x408 9,
      uninit_merge_off spF 0x400 9 4 0x409 13,
      uninit_merge_off spF 0x400 13 2 0x40d 15,
      uninit_merge_off spF 0x400 15 1 0x40f 16,
      uninit_merge_off spF 0x410 8 4 0x418 12,
      uninit_merge_off spF 0x410 12 4 0x41c 16,
      uninit_merge_off spF 0x410 16 8 0x420 24,
      uninit_merge_off spF 0x410 24 8 0x428 32,
      uninit_merge_off spF 0x410 32 0x860 0x430 0x880,
      uninit_merge_off a.futPtr 0x2c8 8 8 0x2d0 16,
      uninit_merge_off a.futPtr 0x2c8 16 8 0x2d8 24,
      uninit_merge_off a.futPtr 0x2c8 24 8 0x2e0 32,
      uninit_merge_off a.futPtr 0x2c8 32 8 0x2e8 40,
      uninit_merge_off a.futPtr 0x2c8 40 8 0x2f0 48,
      uninit_merge_off a.futPtr 0x2c8 48 8 0x2f8 56,
      uninit_merge_off a.futPtr 0x2c8 56 8 0x300 64,
      uninit_merge_off a.futPtr 0x2c8 64 8 0x308 72,
      uninit_merge_off a.futPtr 0x2c8 72 8 0x310 80,
      uninit_merge_off a.futPtr 0x2c8 80 8 0x318 88,
      uninit_merge_off a.futPtr 0x2c8 88 8 0x320 96,
      uninit_merge_off a.futPtr 0x2c8 96 8 0x328 0x68,
      uninit_merge_off a.futPtr 0x338 8 8 0x340 16,
      uninit_merge_off a.futPtr 0x338 16 8 0x348 24,
      uninit_merge_off a.futPtr 0x338 24 8 0x350 32,
      uninit_merge_off a.futPtr 0x338 32 8 0x358 40,
      uninit_merge_off a.futPtr 0x338 40 8 0x360 48,
      uninit_merge_off a.futPtr 0x338 48 8 0x368 56,
      uninit_merge_off a.futPtr 0x338 56 8 0x370 64,
      uninit_merge_off a.futPtr 0x338 64 8 0x378 72,
      uninit_merge_off a.futPtr 0x338 72 8 0x380 0x50,
      uninit_merge_off a.futPtr 0x398 8 8 0x3a0 16,
      uninit_merge_off a.futPtr 0x398 16 0x50 0x3a8 0x60,
      uninit_merge_off a.futPtr 0x428 8 8 0x430 16,
      uninit_merge_off a.futPtr 0x428 16 8 0x438 24,
      uninit_merge_off a.futPtr 0x428 24 8 0x440 32,
      uninit_merge_off a.futPtr 0x428 32 8 0x448 40,
      uninit_merge_off a.futPtr 0x428 40 8 0x450 48,
      uninit_merge_off a.futPtr 0x428 48 8 0x458 56,
      uninit_merge_off a.futPtr 0x428 56 8 0x460 0x40,
      uninit_merge_off a.futPtr 0x488 8 8 0x490 16,
      uninit_merge_off a.futPtr 0x488 16 8 0x498 24,
      uninit_merge_off a.futPtr 0x488 24 8 0x4a0 32,
      uninit_merge_off a.futPtr 0x488 32 8 0x4a8 40,
      uninit_merge_off a.futPtr 0x488 40 0x41 0x4b0 0x69
    ]
    -- Step `b14Win0800Atom` (`+0x0800 -> +0x08a8`): PPI env, `PublicKey::serialize`, `promote_matching`
    refine reaches_with_sub bug14MdpAtom b14Win0800Atom 0x0800 0 hmdp hno_ven b14Win0800Atom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hcode800 hven800 => ?_
    have _ := hcode800
    have _ := hven800 b14Win0800Atom.id 0x34; have _ := hven800 b14Win0800Atom.id 0x54
    sym_steps to 0x34
    sym_call (liftSubSymOk bug14MdpAtom.id b14Win0800Atom 0x0800
      (pext.public_key_serialize_ok (a.ctPtr + 0xa8#64) dqCt pm.baseKey paT saT))
    have hcsSer := ‹CalleeSavedPreserved _ _›
    sym_bind_regs rSer
    dsimp only [BoxSliceRegsOwn]; sym_open_inv as ⟨_, hser_ne, hser_bnd, hser_len⟩
    have hbk_len : pm.baseKey.serialize.length = 33 := b14_publicKey_serialize_len pm.baseKey
    simp only [hbk_len, Nat.reduceEqDiff, ↓reduceIte]
    sym_steps 7
    have hpm_ver : pm.messageVersion.toNat < 2 ^ 63 := by have := pm.messageVersion.isLt; omega
    have hpm_bk : pm.baseKey.serialize.length < 2 ^ 63 := by omega
    have hrec_ne : a.futPtr + 0xe0#64 ≠ 0#64 := by bv_omega
    have hrec_al : (a.futPtr + 0xe0#64).toNat % 8 = 0 := by have := ha.1.2.2.2.2.1; bv_omega
    have h400_16 : (spF + 0x400#64).toNat + 16 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
    have hcall_p : synOpkProtocolOps.callPhys = 5500000 := rfl
    have hcall_s : synOpkProtocolOps.callSlots = 896 := rfl
    have hcall_stk : synOpkProtocolOps.callStack = 262144 := rfl
    sym_call (liftSubSymOk bug14MdpAtom.id b14Win0800Atom 0x0800
      (pext.session_record_promote_matching_ok (spF + 0x400#64) (a.futPtr + 0xe0#64) rSer.x0 .full
        [] none pm.messageVersion.toNat pm.baseKey.serialize
        (paT - mallocPhysCost 33) (saT - mallocSlotsCost 33)))
    have hcsProm := ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩
    have hprom_f : LibsignalBinary.Proofs.Protocol.SessionRecord1.promoteMatch [] none
        pm.messageVersion.toNat pm.baseKey.serialize = some (false, [], none) := hprom_false
    rw [hprom_f]; dsimp only [PromoteMatchingResultOwn, Bool.false_eq_true, ↓reduceIte]
    sym_open_inv as ⟨pad7P, _, hpad7P⟩
    sym_steps 2; sym_bind_regs r8a8
    have hsimd8a8 : SimdV10To15Eq rb0 r8a8 :=
      b14_simd_after_call (b14_simd_after_call hsimd800 hcsSer) hcsProm
    b14_exit_to ctx 0x08a8#64
    -- Step `b14Win08a8Atom` (`+0x08a8 -> +0x09a8`): `matched = false` -> `tbz w8, #0, +0x09a8`
    refine reaches_with_sub bug14MdpAtom b14Win08a8Atom 0x08a8 0 hmdp hno_ven b14Win08a8Atom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hcode8a8 _ => ?_
    have _ := hcode8a8
    sym_steps 3; sym_bind_regs r9a8
    have hsimd9a8 : SimdV10To15Eq rb0 r9a8 := simdV10To15Eq_upd hsimd8a8
    b14_exit_to ctx 0x09a8#64
    -- Step `b14Win09a8Atom@0..0x18` (`+0x09a8 -> +0x09c0`): `dealloc(33)` and fall straight through
    refine reaches_with_sub bug14MdpAtom b14Win09a8Atom 0x09a8 0 hmdp hno_ven b14Win09a8Atom_ok
      rfl (by sep_frame; exact Entails.rfl) fun hcode9a8 hven9a8 => ?_
    have _ := hcode9a8; have _ := hven9a8 b14Win09a8Atom.id 0x14
    dsimp only [r9a8, r8a8]
    rw [hser_len, hbk_len]
    refine reaches_forget_at rSer.x0 33 ?_ (hlen := hbk_len)
    sym_steps 5
    sym_call (liftSubSymOk bug14MdpAtom.id b14Win09a8Atom 0x09a8 (hdealloc_ok rSer.x0 33 pa2 sa2))
    have hcsDe33 := ‹CalleeSavedPreserved _ _›
    sym_bind_regs r9c0
    have hsimd9c0 : SimdV10To15Eq rb0 r9c0 := b14_simd_after_call hsimd9a8 hcsDe33
    b14_exit_to ctx 0x09c0#64
    -- Forget `spF + 0xd0`, `spF + 0x400..0x410`, repack `MdpArgsBlock`, `PreKeySignalMessageOwn`, `B14PpiEnv`
    refine reaches_forget_at (spF + 0xd0#64) 8 ?_
    refine reaches_forget_at (spF + 0x400#64) 8 ?_
    refine reaches_forget_at (spF + 0x408#64) 1 ?_
    refine reaches_forget_at (spF + 0x409#64) 7 ?_ (hlen := hpad7P)
    sep_rw [
      uninit_merge_off spF 0xc8 8 8 0xd0 16,
      uninit_merge_off spF 0xc8 16 0x328 0xd8 0x338,
      uninit_merge_off spF 0x400 8 1 0x408 9,
      uninit_merge_off spF 0x400 9 7 0x409 16,
      uninit_merge_off spF 0xc8 0x338 16 0x400 0x348,
      uninit_merge_off spF 0xc8 0x348 0x880 0x410 0xbc8
    ]
    sep_rw [Entails.of_eq hargs70_q.symm]
    have hrepack_pm :
        (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt
            pm.message innerAddrs ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt
            pm.preKeyId ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64)
            dqCt pm.serialized ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64)
            dqCt pm.kyberPayload ∗
          PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
          IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
          ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
          ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
          ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
          ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
      dsimp only [PreKeySignalMessageOwn]
      refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
      exact pure_sepConj_intro_left ⟨hct_248, hpad7Pm⟩ (by sep_perm)
    refine reaches_apply_sub hrepack_pm (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre
      (by dsimp only [B14PpiEnv, ptsToU64, ptsToU8]
          rw [show BitVec.truncate 8 0#64 = 0#8 from rfl]
          sep_perm)
      (hcont hf_le r9c0 pa2 sa2 rfl rfl rfl rfl rfl rfl rfl rfl
        hsimd9c0 (by omega) (by omega))
  -- Dispatch `cbz x8` for `is_trusted_identity` future drop
  sym_branch hdzT
  · sym_bind_regs rDT0
    exact Reaches.mono_pre
      (by dsimp only [rPT0, ptsToU64, ptsToU32, ptsToU16, ptsToU8, wB8_t, wC8_t, wE0_t]
          simp only [b14_leBytes128_append, b14_leBytes128_quad64_hi,
            show BitVec.truncate 8 0#64 = 0#8 from rfl]
          sep_perm)
      (hjoinT2 rDT0 cs_of_fields)
  · sym_steps 1; sym_step; sym_bind_regs rCallDT
    have hcsPreT : CalleeSavedPreserved rPreT rCallDT := cs_of_fields
    exact reaches_blr_call (rb := rCallDT) (cap := rem - 3328)
      (nextPc := (shiftAtomPl pl bug14MdpAtom.id b14Win0568Atom.id 0x0568).atomAddr
        b14Win0568Atom.id + 0x114#64)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _) sdeps.fut_drop_noop_ok) hspF_al rfl
      (by dsimp [noopRetSpec]; omega) (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl)
      fun rDT1 hcsDT1 =>
        Reaches.mono_pre
          (by dsimp only [noopRetSpec, rCallDT, rPT0, ptsToU64, ptsToU32, ptsToU16, ptsToU8,
                wB8_t, wC8_t, wE0_t]
              simp only [b14_leBytes128_append, b14_leBytes128_quad64_hi,
                show BitVec.truncate 8 0#64 = 0#8 from rfl]
              sep_perm)
          (hjoinT2 rDT1 (CalleeSavedPreserved.trans hcsPreT hcsDT1))

end BugInjection.Proofs.Computational.PrekeyReject.Bug14DecryptPrekey1
