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
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2i -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop
import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow
import LibsignalBinary.Proofs.Spqr.KeyHistory
import LibsignalBinary.Proofs.Spqr.ChainNewPure
import LibsignalBinary.Proofs.Spqr.ChainAddEpochPure
import LibsignalBinary.Proofs.Spqr.ChainSendPure
import LibsignalBinary.Proofs.Spqr.ChainSendLoop
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.ChainRecv
meta import LibsignalBinary.Proofs.Spqr.ChainNewPure

/-!
# Location-Aware `ChainKey` & SPQR `Chain::send_key` Panic Contracts (`Cli.LinkSpqrPanicsAux`)

Machine-code `AbiCallOk` divergence contracts under `CliPanicLocContracts` for
[LibsignalBinary](../../../README.md):
1. `ck_next_chain_key_panic_loc_ok` (`chainKeyNextChainKeySym` at `ck.index = u32::MAX`),
2. `chain_send_key_panic_loc_ok` & `chain_send_key_panic_loc_of_chainOk` (`spqrChainSendKeySym`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux

open Arm64
open Arm64.Process (ProcessOutcome bytesOfString)
open AtomSep (AbiSpec AbiCallOk Dfrac Entails MachineRegs Reaches SepPersistent SepProp StackBelow
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono sepConj_mono_left pers_dup)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec memsetUninitSpec_frameX16 memsetUninitSpec_frameX30)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.Ratchet (chainKeySeed)
open CryptoGames.LibsignalSession (ShaCompress ChainKey)
open CryptoVerification.LibsignalSpqrV1 (Epoch Direction ChainPanic ChainResult ChainEpochDirection
  ChainEpoch Chain EPOCHS_TO_KEEP_PRIOR_TO_SEND_EPOCH spqrHkdfWith)
open CryptoVerification.SpqrV1Sync.ChainSync (ChainOk)
open LibsignalBinary.Proofs.SpqrV1Sync.ChainSyncBase (length_nextAt length_seedAt)
open CryptoVerification.SpqrV1Sync.SendTotal (crcv_epochIdx_eq)
open LibsignalBinary.Proofs.Runtime.Defs (panicConstAddSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicConstLocationCtx PANIC_HOOK_STACK CliPanicLocContracts)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCryptoCtx
  ProtocolRatchetPqxdhCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolChainKeyNextCtx protocolRatchetPqxdhCtx_to_ckNext
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ChainKeyAt)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (EdPointRep ProtocolExtCrypto)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (hmacSha256Spec_frameX16 hmacSha256Spec_frameX30
  hmac_sha256_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_pure_4th memcpy_in_rt)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (ProtocolRatchetPanicPlacement
  ProtocolRatchetPanicCoreRoCtx panicConstAtSpec panicConstAtSpec_frameX16 panicConstAtSpec_frameX30
  panicConstLocationCtx_of_roAtoms)
open LibsignalBinary.Proofs.Spqr.Defs (spqrChainSendKeySym SpqrByteVecOwn ChainEpochDirOwn
  ChainEpochOwn ChainEpochSliceOwn ChainOwn)
open LibsignalBinary.Proofs.Spqr.ChainDefs (nextKeyInternalAtom chainSendKeyAtom chainRecvKeyAtom
  SpqrChainPlacement SpqrChainCodeCtx vecDequeChainEpochOwn_eq_exists_cap add_ofNat_bound
  addr_add_nat_add)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (ekSentCt1RecvRecvCt2ChunkAtom)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (reaches_bind_framed reaches_forget_ptsTo
  reaches_merge_uninit ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (reaches_split_uninit reaches_join_ptsTo
  reaches_split_ptsTo)
open LibsignalBinary.Proofs.Spqr.ChainNewPure (SimdPreserved)
open LibsignalBinary.Proofs.Spqr.ChainAddEpochPure (VecTail spqrByteVec_body_eq csel_slotIdx_madd)
open LibsignalBinary.Proofs.Spqr.ChainSendPure (VecDequeAt vecDequeWithCap_eq_exists_at
  vecDequeAt_focus_nth sendKey_target_link_eq mvn_add_epochIdx length_clearSendNextPrefix)
open LibsignalBinary.Proofs.Spqr.ChainSendLoop (sendkey_pop_loop sendkey_clear_link0)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (chainKeyNextChainKeySym)
open LibsignalBinary.Generated.Protocol (
  rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey14next_chain_keyAtom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom str1_1_off5a1Atom)
open LibsignalBinary.Generated.Spqr (lanon_ee2a7c9dd87421076c4efda6f1cccc03_145Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_155Atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_160Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_164Atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_166Atom
  str1_1_off761Atom str1_1_off811Atom)

abbrev chainKeyNextChainKeyAtom :=
  rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_8ChainKey14next_chain_keyAtom

attribute [local simp]
  hmacSha256Spec_frameX16 hmacSha256Spec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
  panicConstAtSpec_frameX16 panicConstAtSpec_frameX30
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30

/-! ## 1. Placement, `.rodata` Location Context, & Panic `AbiSpec`s -/

/-- Placement hypotheses for `ChainKey::next_chain_key` and SPQR panic call sites. -/
structure CliSpqrPanicPlacement (pl : LinkPlacement) : Prop where
  sym_ck_next_chain_key :
    pl.symAddr chainKeyNextChainKeySym = pl.atomAddr chainKeyNextChainKeyAtom.id := by decide
  no_ven_ck_panic : pl.veneerAt chainKeyNextChainKeyAtom.id 0x70 = none := by decide
  no_ven_nki_panic : pl.veneerAt nextKeyInternalAtom.id 0x10c = none := by decide
  no_ven_recv_panic_166 : pl.veneerAt chainRecvKeyAtom.id 0x4c0 = none := by decide
  no_ven_recv_panic_155 : pl.veneerAt chainRecvKeyAtom.id 0x4d8 = none := by decide
  no_ven_recv_panic_164 : pl.veneerAt chainRecvKeyAtom.id 0x4f0 = none := by decide
  no_ven_ek_ct2_panic : pl.veneerAt ekSentCt1RecvRecvCt2ChunkAtom.id 0x8e4 = none := by decide
  ro145_nz : pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_145Atom.id ≠ 0#64 := by decide
  ro155_nz : pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_155Atom.id ≠ 0#64 := by decide
  ro160_nz : pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_160Atom.id ≠ 0#64 := by decide
  ro164_nz : pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_164Atom.id ≠ 0#64 := by decide
  ro166_nz : pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_166Atom.id ≠ 0#64 := by decide
  ro_str761_nz : pl.atomAddr str1_1_off761Atom.id ≠ 0#64 := by decide
  ro_str811_nz : pl.atomAddr str1_1_off811Atom.id ≠ 0#64 := by decide

/-- Persistent `.rodata` `Location` and filename atoms for reachable SPQR panics. -/
@[expose] def CliSpqrPanicRoCtx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_145Atom pl ∗
  RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_155Atom pl ∗
  RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_160Atom pl ∗
  RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_164Atom pl ∗
  RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_166Atom pl ∗
  RODataAtomLoaded str1_1_off761Atom pl ∗
  RODataAtomLoaded str1_1_off811Atom pl

instance instSepPersistentCliSpqrPanicRoCtx (pl : LinkPlacement) :
    SepPersistent (CliSpqrPanicRoCtx pl) := by
  unfold CliSpqrPanicRoCtx; infer_instance

@[expose] def chainSendKeyPanicSpec (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr sretPtr : BitVec 64) (ch : Chain) (ep : Epoch)
    (cp : ChainPanic) (abortPre : SepProp) (pa sa pn sln sn : Nat) : AbiSpec where
  stackNeed := sn
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = ep ∧ rb.x8 = sretPtr ∧
      Chain.sendKey (spqrHkdfWith F) ch ep = .error (.panic cp) ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x28 ≤ 2 ^ 64 ∧ pn ≤ pa ∧ sln ≤ sa⌝ ∗
    ptsToUninit sretPtr 0x28 ∗ ChainOwn block selfPtr .full ch ∗ heap pa sa ∗ abortPre
  post := fun _ _ => ⌜False⌝

#derive_abi_frames chainSendKeyPanicSpec

@[expose] def chainKeyNextChainKeyPanicSpec (heap : Nat → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac)
    (ck : ChainKey) (abortPre : SepProp) (pa sa sn : Nat) : AbiSpec where
  stackNeed := sn
  pre := fun rb =>
    ⌜rb.x0 = ckPtr ∧ rb.x8 = sretPtr ∧ ck.index = BitVec.allOnes 32 ∧
      sretPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 36 ∗ ChainKeyAt ckPtr dqCk ck ∗ heap pa sa ∗ abortPre
  post := fun _ _ => ⌜False⌝

#derive_abi_frames chainKeyNextChainKeyPanicSpec

theorem panicConstAddAt_of_loc' {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp}
    {stackNeed : Nat} {locPtr : BitVec 64} {abortPre : SepProp}
    (hloc : ctx ⊢ PanicConstLocationCtx (bytesOfString "attempt to add with overflow") locPtr)
    (hstk : PANIC_HOOK_STACK ≤ stackNeed)
    (hp : CliPanicLocContracts onExit pl ctx heap abortPre) :
    AbiCallOk onExit (pl.symAddr panicConstAddSym) ctx
      (panicConstAtSpec stackNeed locPtr abortPre) := by
  intro rb cap hsp hle
  refine Reaches.mono_pre ?_ (hp.panic_const_add_loc_ok stackNeed locPtr rb cap hsp hle)
  dsimp only [panicConstAtSpec, LibsignalBinary.Proofs.Runtime.PanicHookSpec.panicConstLocSpec]
  have hc : ctx ⊢ ctx ∗ PanicConstLocationCtx (bytesOfString "attempt to add with overflow") locPtr :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono Entails.rfl hloc)
  refine Entails.trans (sepConj_mono_left _ hc) ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜rb.x0 = locPtr⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        PanicConstLocationCtx (bytesOfString "attempt to add with overflow") locPtr ∗ abortPre)) ?_
  refine pure_sepConj_elim_left fun h0 => ?_
  rw [pure_eq_emp ⟨h0, hstk⟩]; sep_perm

theorem cliSpqrPanic_loc_contexts {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hpl : CliSpqrPanicPlacement pl) (hro : ctx ⊢ CliSpqrPanicRoCtx pl) :
    (ctx ⊢ PanicConstLocationCtx (bytesOfString "attempt to add with overflow")
      (pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_155Atom.id)) ∧
    (ctx ⊢ PanicConstLocationCtx (bytesOfString "attempt to add with overflow")
      (pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_160Atom.id)) ∧
    (ctx ⊢ PanicConstLocationCtx (bytesOfString "attempt to add with overflow")
      (pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_164Atom.id)) ∧
    (ctx ⊢ PanicConstLocationCtx (bytesOfString "attempt to add with overflow")
      (pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_166Atom.id)) ∧
    (ctx ⊢ PanicConstLocationCtx (bytesOfString "attempt to add with overflow")
      (pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_145Atom.id)) := by
  have h145 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_145Atom pl :=
    Entails.trans hro (by unfold CliSpqrPanicRoCtx; sep_cancel)
  have h155 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_155Atom pl :=
    Entails.trans hro (by unfold CliSpqrPanicRoCtx; sep_cancel)
  have h160 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_160Atom pl :=
    Entails.trans hro (by unfold CliSpqrPanicRoCtx; sep_cancel)
  have h164 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_164Atom pl :=
    Entails.trans hro (by unfold CliSpqrPanicRoCtx; sep_cancel)
  have h166 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_166Atom pl :=
    Entails.trans hro (by unfold CliSpqrPanicRoCtx; sep_cancel)
  have hf761 : ctx ⊢ RODataAtomLoaded str1_1_off761Atom pl :=
    Entails.trans hro (by unfold CliSpqrPanicRoCtx; sep_cancel)
  have hf811 : ctx ⊢ RODataAtomLoaded str1_1_off811Atom pl :=
    Entails.trans hro (by unfold CliSpqrPanicRoCtx; sep_cancel)
  exact ⟨panicConstLocationCtx_of_roAtoms (bytesOfString "attempt to add with overflow") _ str1_1_off811Atom 73 0x000000c0#32 0x0000000c#32 h155 hf811 hpl.ro155_nz hpl.ro_str811_nz,
    panicConstLocationCtx_of_roAtoms (bytesOfString "attempt to add with overflow") _ str1_1_off811Atom 73 0x000000e7#32 0x00000009#32 h160 hf811 hpl.ro160_nz hpl.ro_str811_nz,
    panicConstLocationCtx_of_roAtoms (bytesOfString "attempt to add with overflow") _ str1_1_off811Atom 73 0x0000010a#32 0x00000011#32 h164 hf811 hpl.ro164_nz hpl.ro_str811_nz,
    panicConstLocationCtx_of_roAtoms (bytesOfString "attempt to add with overflow") _ str1_1_off811Atom 73 0x00000118#32 0x00000010#32 h166 hf811 hpl.ro166_nz hpl.ro_str811_nz,
    panicConstLocationCtx_of_roAtoms (bytesOfString "attempt to add with overflow") _ str1_1_off761Atom 88 0x000000a4#32 0x00000018#32 h145 hf761 hpl.ro145_nz hpl.ro_str761_nz⟩

theorem reaches_false_of_call {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp} (hpull : P ⊢ ⌜False⌝ ∗ emp := by sep_frame) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hpull (Reaches.pure_left False.elim)

/-! ## 2. `ck_next_chain_key_panic_loc_ok` (`ChainKey::next_chain_key`) -/

/-- Location-aware `AbiCallOk` panic contract for `chainKeyNextChainKeySym` (`ck.index = u32::MAX`)
from focused `ProtocolChainKeyNextCtx`. -/
theorem ck_next_chain_key_panic_loc_of_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp}
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (F : ShaCompress) (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
    (abortPre : SepProp) (pa sa stackNeed : Nat) (hstack : 80 + PANIC_HOOK_STACK ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (hpl_rat : ProtocolRatchetPanicPlacement pl)
    (hpl_spqr : CliSpqrPanicPlacement pl)
    (hck : ctx ⊢ ProtocolChainKeyNextCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hro_rat : ctx ⊢ ProtocolRatchetPanicCoreRoCtx pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hp : CliPanicLocContracts onExit pl ctx heap abortPre) :
    AbiCallOk onExit (pl.symAddr chainKeyNextChainKeySym) ctx
      (chainKeyNextChainKeyPanicSpec heap ckPtr sretPtr dqCk ck abortPre pa sa stackNeed) := by
  rw [hpl_spqr.sym_ck_next_chain_key]
  have hstk0 : 80 + Nat.max 5120 PANIC_HOOK_STACK ≤ stackNeed := by
    change 80 + max 5120 16384 ≤ stackNeed; dsimp only [PANIC_HOOK_STACK] at hstack; omega
  refine AbiCallOk.conseq
    (spec := chainKeyNextChainKeyPanicSpec heap ckPtr sretPtr dqCk ck abortPre pa sa
      (80 + Nat.max 5120 PANIC_HOOK_STACK))
    hstk0 (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  have hcode : ctx ⊢ CodeAtomLoaded chainKeyNextChainKeyAtom pl := hck
  have hven34 := hpl.no_veneers chainKeyNextChainKeyAtom.id 0x34
  have hven70 := hpl_spqr.no_ven_ck_panic
  have hmemcpy := fun dq srcBs => memcpy_in_rt (onExit := onExit) dq srcBs hpl hrt
  have h321 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom pl :=
    Entails.trans hro_rat (by unfold ProtocolRatchetPanicCoreRoCtx; sep_cancel)
  have hf5a1 : ctx ⊢ RODataAtomLoaded str1_1_off5a1Atom pl :=
    Entails.trans hro_rat (by unfold ProtocolRatchetPanicCoreRoCtx; sep_cancel)
  have hloc321 := panicConstLocationCtx_of_roAtoms (bytesOfString "attempt to add with overflow") _ str1_1_off5a1Atom 50 0x000000a8#32 0x00000014#32
    h321 hf5a1 hpl_rat.ro321_nz hpl_rat.ro_str5a1_nz
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [chainKeyNextChainKeyPanicSpec]
  refine reaches_pure_4th fun ⟨hx0, hx8, hidxMax, _⟩ => ?_
  subst hx0 hx8
  conv => enter [3]; conv in ChainKeyAt _ _ _ => unfold ChainKeyAt
  have hperm_ck :
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + Nat.max 5120 PANIC_HOOK_STACK) ∗
        ptsToUninit rb0.x8 36 ∗
        (⌜rb0.x0.toNat + 36 ≤ 2 ^ 64⌝ ∗ ptsTo rb0.x0 dqCk (keyToBytes32 ck.key) ∗
          ptsToU32 (rb0.x0 + 0x20#64) dqCk ck.index) ∗ heap pa sa ∗ abortPre) =
      (⌜rb0.x0.toNat + 36 ≤ 2 ^ 64⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + Nat.max 5120 PANIC_HOOK_STACK) ∗
          ptsToUninit rb0.x8 36 ∗ ptsTo rb0.x0 dqCk (keyToBytes32 ck.key) ∗
          ptsToU32 (rb0.x0 + 0x20#64) dqCk ck.index ∗ heap pa sa ∗ abortPre)) := by sep_perm
  rw [hperm_ck]; refine Reaches.pure_left fun _ => ?_
  have hkey32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  have hkey32_bv : BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) =
      BitVec.ofNat 64 (keyToBytes32 ck.key).length := by rw [hkey32]; rfl
  sym_stack_alloc 80
  sym_steps
  have hhmac := hmac_sha256_atom_ok F (heap pa sa) ((rb0.sp - 80#64) + 12#64) rb0.x0
    ((rb0.sp - 80#64) + 44#64) dqCk .full (keyToBytes32 ck.key) [chainKeySeed]
    hcrypto hpl.no_veneers (hextCrypto.sha256_compress_ok pa sa) hmemcpy hmemset
  rw [show (rb0.sp - 80#64) + 48#64 - 4#64 = (rb0.sp - 80#64) + 44#64 by bv_omega]
  conv in regsOwn _ => rw [hkey32_bv]
  sym_call hhmac
  sym_steps
  sym_branch hbr_ovf
  · sym_steps
    sym_call (panicConstAddAt_of_loc' hloc321
      (stackNeed := Nat.max 5120 PANIC_HOOK_STACK) (Nat.le_max_right _ _) hp)
    exact reaches_false_of_call
  · exfalso; rw [hidxMax] at hbr_ovf; exact Bool.noConfusion hbr_ovf

/-- Location-aware `AbiCallOk` panic contract for `chainKeyNextChainKeySym` (`ck.index = u32::MAX`). -/
theorem ck_next_chain_key_panic_loc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp}
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (F : ShaCompress) (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
    (abortPre : SepProp) (pa sa stackNeed : Nat) (hstack : 80 + PANIC_HOOK_STACK ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (hpl_rat : ProtocolRatchetPanicPlacement pl)
    (hpl_spqr : CliSpqrPanicPlacement pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hro_rat : ctx ⊢ ProtocolRatchetPanicCoreRoCtx pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hp : CliPanicLocContracts onExit pl ctx heap abortPre) :
    AbiCallOk onExit (pl.symAddr chainKeyNextChainKeySym) ctx
      (chainKeyNextChainKeyPanicSpec heap ckPtr sretPtr dqCk ck abortPre pa sa stackNeed) :=
  ck_next_chain_key_panic_loc_of_ctx_ok F ckPtr sretPtr dqCk ck abortPre pa sa stackNeed hstack
    hpl hpl_rat hpl_spqr (Entails.trans hrat protocolRatchetPqxdhCtx_to_ckNext)
    hcrypto hrt hro_rat hextCrypto hmemset hp

/-! ## 3. `next_key_internal_panic_loc_ok` & `chain_send_key_panic_loc_ok` -/

theorem sendKey_panic_ctrOverflow_extract {F : ShaCompress} {ch : Chain} {ep : Epoch}
    (hsk : Chain.sendKey (spqrHkdfWith F) ch ep = .error (.panic .ctrOverflow)) :
    ¬ ep < ch.sendEpoch ∧
    ∃ idx0 targetLink, ch.epochIdx ep = .ok idx0 ∧ ch.links[idx0]? = some targetLink ∧
      targetLink.send.next.length = 32 ∧ targetLink.send.ctr = 0xffffffff#32 := by
  unfold Chain.sendKey at hsk
  split at hsk
  · cases hsk
  · rename_i hnlt
    rcases heidx : ch.epochIdx ep with e | idx0
    · simp [heidx, ChainResult.ofError, Bind.bind, Except.bind] at hsk
    · have hidx0_lt : idx0 < ch.links.length := by
        unfold Chain.epochIdx at heidx; split at heidx <;> [cases heidx; skip]
        dsimp only at heidx; split at heidx <;> [cases heidx; skip]
        cases heidx; omega
      let targetLink := ch.links[idx0]'hidx0_lt
      have hget0 : ch.links[idx0]? = some targetLink := List.getElem?_eq_getElem hidx0_lt
      have htgt := sendKey_target_link_eq (ch := ch) (epoch := ep) hidx0_lt
      simp only [heidx, ChainResult.ofError, Bind.bind, Except.bind] at hsk
      by_cases hne : (ch.sendEpoch != ep) = true
      · simp only [hne, ↓reduceIte] at htgt hsk
        rw [htgt.2.trans hget0] at hsk
        dsimp only [ChainEpochDirection.nextKey, ChainEpochDirection.nextKeyInternal,
          ChainResult.ofPanic] at hsk
        by_cases hlen : targetLink.send.next.length != 32
        · simp [hlen] at hsk
        · have hlen32 : targetLink.send.next.length = 32 := by simpa using hlen
          by_cases hctr : targetLink.send.ctr == 0xffffffff#32
          · exact ⟨hnlt, idx0, targetLink, rfl, hget0, hlen32, beq_iff_eq.mp hctr⟩
          · simp [hlen, hctr, Bind.bind, Except.bind, Pure.pure, Except.pure] at hsk
      · have hf : (ch.sendEpoch != ep) = false := Bool.eq_false_iff.mpr hne
        simp only [hf, Bool.false_eq_true, ↓reduceIte, hget0] at hsk
        dsimp only [ChainEpochDirection.nextKey, ChainEpochDirection.nextKeyInternal,
          ChainResult.ofPanic] at hsk
        by_cases hlen : targetLink.send.next.length != 32
        · simp [hlen] at hsk
        · have hlen32 : targetLink.send.next.length = 32 := by simpa using hlen
          by_cases hctr : targetLink.send.ctr == 0xffffffff#32
          · exact ⟨hnlt, idx0, targetLink, rfl, hget0, hlen32, beq_iff_eq.mp hctr⟩
          · simp [hlen, hctr, Bind.bind, Except.bind, Pure.pure, Except.pure] at hsk

theorem sendKey_panic_eq_ctrOverflow_of_chainOk {F : ShaCompress} {authKey : List (BitVec 8)}
    {dir : Direction} {secret : Nat → List (BitVec 8)} {sendCtr : Nat → Nat}
    {recvSet : Nat → Finset Nat} {ch : Chain} {ep : Epoch} {cp : ChainPanic}
    (hok : ChainOk F authKey dir secret sendCtr recvSet ch)
    (hsk : Chain.sendKey (spqrHkdfWith F) ch ep = .error (.panic cp)) :
    cp = .ctrOverflow := by
  unfold Chain.sendKey at hsk
  split at hsk
  · cases hsk
  · rename_i hnlt
    have hlo : ch.sendEpoch.toNat ≤ ep.toNat := by bv_omega
    rcases heidx : ch.epochIdx ep with e | idx0
    · simp [heidx, ChainResult.ofError, Bind.bind, Except.bind] at hsk
    · obtain ⟨_, hhi, hidx_eq⟩ := crcv_epochIdx_eq hok.hsend_le hok.hlen heidx
      obtain ⟨l, hl_get, hsok⟩ := hok.hsendDir ep.toNat hlo hhi
      rw [← hidx_eq] at hl_get
      have hidx0_lt : idx0 < ch.links.length := by rw [hok.hlen, hidx_eq]; omega
      have htgt := sendKey_target_link_eq (ch := ch) (epoch := ep) hidx0_lt
      have hlen32 : l.send.next.length = 32 := by
        rw [hsok.hnext]; exact length_nextAt F _ (length_seedAt F authKey secret dir ep.toNat) _
      have hlen_f : (l.send.next.length != 32) = false := by simp [hlen32]
      simp only [heidx, ChainResult.ofError, Bind.bind, Except.bind] at hsk
      by_cases hne : (ch.sendEpoch != ep) = true
      · simp only [hne, ↓reduceIte] at htgt hsk
        rw [htgt.2.trans hl_get] at hsk
        dsimp only [ChainEpochDirection.nextKey, ChainEpochDirection.nextKeyInternal] at hsk
        rw [hlen_f] at hsk; simp only [Bool.false_eq_true, ↓reduceIte] at hsk
        by_cases hctr : l.send.ctr == 0xffffffff#32
        · simp [hctr, ChainResult.ofPanic] at hsk; exact hsk.symm
        · simp [hctr, ChainResult.ofPanic, Bind.bind, Except.bind, Pure.pure, Except.pure] at hsk
      · have hf : (ch.sendEpoch != ep) = false := Bool.eq_false_iff.mpr hne
        simp only [hf, Bool.false_eq_true, ↓reduceIte, hl_get] at hsk
        dsimp only [ChainEpochDirection.nextKey, ChainEpochDirection.nextKeyInternal] at hsk
        rw [hlen_f] at hsk; simp only [Bool.false_eq_true, ↓reduceIte] at hsk
        by_cases hctr : l.send.ctr == 0xffffffff#32
        · simp [hctr, ChainResult.ofPanic] at hsk; exact hsk.symm
        · simp [hctr, ChainResult.ofPanic, Bind.bind, Except.bind, Pure.pure, Except.pure] at hsk

@[expose] def nextKeyInternalPanicSpec (outPairPtr nextBufPtr ctrPtr : BitVec 64)
    (dqCtr : Dfrac) (abortPre : SepProp) (sn : Nat) : AbiSpec where
  stackNeed := sn
  pre := fun rb =>
    ⌜rb.x0 = outPairPtr ∧ rb.x1 = nextBufPtr ∧ rb.x2 = 32#64 ∧ rb.x3 = ctrPtr ∧
      ctrPtr.toNat + 4 ≤ 2 ^ 64⌝ ∗
    ptsToU32 ctrPtr dqCtr 0xffffffff#32 ∗ abortPre
  post := fun _ _ => ⌜False⌝

#derive_abi_frames nextKeyInternalPanicSpec

attribute [local simp] nextKeyInternalPanicSpec_frameX16 nextKeyInternalPanicSpec_frameX30

theorem next_key_internal_panic_loc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp}
    (outPairPtr nextBufPtr ctrPtr : BitVec 64) (dqCtr : Dfrac) (abortPre : SepProp) (sn : Nat)
    (hstack : 176 + PANIC_HOOK_STACK ≤ sn) (hpl_spqr : CliSpqrPanicPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl) (hro : ctx ⊢ CliSpqrPanicRoCtx pl)
    (hp : CliPanicLocContracts onExit pl ctx heap abortPre) :
    AbiCallOk onExit (pl.atomAddr nextKeyInternalAtom.id) ctx
      (nextKeyInternalPanicSpec outPairPtr nextBufPtr ctrPtr dqCtr abortPre sn) := by
  refine AbiCallOk.conseq
    (spec := nextKeyInternalPanicSpec outPairPtr nextBufPtr ctrPtr dqCtr abortPre
      (176 + PANIC_HOOK_STACK))
    hstack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  have hcode : ctx ⊢ CodeAtomLoaded nextKeyInternalAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hven := hpl_spqr.no_ven_nki_panic
  have hloc160 := (cliSpqrPanic_loc_contexts hpl_spqr hro).2.1
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [nextKeyInternalPanicSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hx3, hctr_bnd⟩
  subst hx0 hx1 hx3
  have hrb0 : rb0 = { rb0 with x2 := 32#64 } := by cases rb0; subst hx2; rfl
  conv in AtomSep.regsOwn _ => rw [hrb0]
  sym_stack_alloc 176
  sym_steps to 0x10c
  sym_call (panicConstAddAt_of_loc' hloc160 (Nat.le_refl _) hp)
  exact reaches_false_of_call

private theorem sendkey_derive_panic_17c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortPre : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp}
    (m : MallocngIface onExit pl) (hpl : SpqrChainPlacement pl) (hpl_spqr : CliSpqrPanicPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl) (hcode : ctx ⊢ CodeAtomLoaded chainSendKeyAtom pl)
    (hro : ctx ⊢ CliSpqrPanicRoCtx pl) (hp : CliPanicLocContracts onExit pl ctx heap abortPre)
    (selfPtr bufPtr : BitVec 64) (cap head epochIndex sb : Nat)
    (links : List ChainEpoch) (targetLink : ChainEpoch) (R_extra : SepProp)
    (rb0 rb : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 208 ≤ rb0.sp.toNat)
    (hsb_nki : 176 + PANIC_HOOK_STACK ≤ sb)
    (hepochIdx_lt : epochIndex < links.length) (hget_target : links[epochIndex]? = some targetLink)
    (hnext_len : targetLink.send.next.length = 32) (hctr_max : targetLink.send.ctr = 0xffffffff#32)
    (hsp_rb : rb.sp = rb0.sp - 208#64) (hx20_rb : rb.x20 = selfPtr)
    (hx27_rb : rb.x27 = BitVec.ofNat 64 links.length)
    (hx28_rb : rb.x28 = BitVec.ofNat 64 epochIndex)
    (hx29_rb : rb.x29 = rb0.sp - 208#64 + 0x70#64) {post : BitVec 64 → SepProp} :
    Reaches onExit (pl.atomAddr chainSendKeyAtom.id + 0x17c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 208#64) sb ∗
        ptsToUninit (rb0.sp - 208#64) 112 ∗
        VecDequeAt m.Block selfPtr bufPtr cap head links ∗ abortPre ∗ R_extra) post := by
  have hven_nki := hpl.ven_send_nki
  let spF := rb0.sp - 208#64
  have hsp0_lt := rb0.sp.isLt
  have hspF_toNat : spF.toNat = rb0.sp.toNat - 208 := by
    dsimp only [spF]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 208 ≤ rb0.sp.toNat; omega)]; rfl
  have hspF_al : spF.toNat % 16 = 0 := by omega
  have hspF_bnd112 : spF.toNat + 112 ≤ 2 ^ 64 := by omega
  sym_open_inv [VecDequeAt] as ⟨hhdr_bnd, hlen_le, hcap_lt63, _, hhd_pos, hbuf_ne, hbuf_al, hbuf_bnd⟩
  have hhd_lt : head < cap := hhd_pos (by omega)
  have hepochIdx_lt_cap : epochIndex < cap := Nat.lt_of_lt_of_le hepochIdx_lt hlen_le
  obtain ⟨helem_lt, Rfocus, hex_focus, _⟩ :=
    vecDequeAt_focus_nth m.Block selfPtr bufPtr cap head epochIndex links
      hhdr_bnd hlen_le hcap_lt63 hhd_lt hbuf_ne hbuf_al hbuf_bnd hget_target
  sep_rw [hex_focus]
  let elemIdx := if head + epochIndex < cap then head + epochIndex else head + epochIndex - cap
  let elemPtr := bufPtr + BitVec.ofNat 64 (elemIdx * 112)
  have helem_bnd : elemPtr.toNat + 0x70 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := elemIdx * 112) (n2 := 112) (by omega)
  dsimp only [ChainEpochOwn]
  conv in ChainEpochDirOwn _ elemPtr _ _ => unfold ChainEpochDirOwn
  conv in SpqrByteVecOwn _ elemPtr _ _ => unfold SpqrByteVecOwn
  sym_open_inv as ⟨padS, capN, bufN, _, _, _, _, hcN_le, _, _, _⟩
  rw [spqrByteVec_body_eq m.Block hcN_le]
  have hrb : rb = { rb with
      sp := spF, x20 := selfPtr, x27 := BitVec.ofNat 64 links.length,
      x28 := BitVec.ofNat 64 epochIndex, x29 := spF + 0x70#64 } := by
    cases rb; dsimp only at *; simp only [hsp_rb, hx20_rb, hx27_rb, hx28_rb, hx29_rb, spF]
  conv in regsOwn rb => rw [hrb]
  have hbhs_false :
      decide (BitVec.ofNat 64 links.length ≤ BitVec.ofNat 64 epochIndex) = false := by
    rw [decide_eq_false_iff_not, BitVec.le_def,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨_, hcsel_madd⟩ := csel_slotIdx_madd (bufPtr := bufPtr) hhd_lt hepochIdx_lt_cap hcap_lt63
  refine reaches_join_ptsTo (selfPtr + 8#64)
    (leBytes64 bufPtr) (leBytes64 (BitVec.ofNat 64 head)) (by simp)
    (by rw [show selfPtr + 8#64 + BitVec.ofNat 64 (leBytes64 bufPtr).length = selfPtr + 0x10#64 from
            addr_add_nat_add selfPtr 8 8]; sep_frame; exact Entails.rfl) ?_
  refine reaches_join_ptsTo (elemPtr + 8#64)
    (leBytes64 bufN) (leBytes64 (BitVec.ofNat 64 targetLink.send.next.length)) (by simp)
    (by rw [show elemPtr + 8#64 + BitVec.ofNat 64 (leBytes64 bufN).length = elemPtr + 16#64 from
            addr_add_nat_add elemPtr 8 8]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x1a8
  have hx8_elem :
      bufPtr +
        ((BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex) -
          (if decide (BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex < BitVec.ofNat 64 cap) =
              true then 0#64 else BitVec.ofNat 64 cap)) *
          BitVec.zeroExtend 64 (BitVec.truncate 32 112#64) = elemPtr := by
    change bufPtr + (_ - (if _ = true then _ else _)) * 112#64 = _
    rw [show ∀ (b : Bool) (x y : BitVec 64), (if b = true then x else y) = cond b x y by
          intro b x y; cases b <;> rfl]
    exact hcsel_madd
  have hx0_pair : spF + 0x70#64 - 0x24#64 = spF + 0x4c#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  conv in regsOwn _ => rw [hx8_elem, hx0_pair]
  sym_steps to 0x1b0
  conv in regsOwn _ =>
    rw [hnext_len, show BitVec.ofNat 64 32 = 32#64 from rfl]; dsimp only [spF]
  rw [hctr_max]
  have hctr_bnd : (elemPtr + 0x30#64).toNat + 4 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 48) (n2 := 4) (by omega)
  sym_call (next_key_internal_panic_loc_ok (spF + 0x4c#64) bufN (elemPtr + 0x30#64)
    .full abortPre sb hsb_nki hpl_spqr hctx hro hp)
  exact reaches_false_of_call

set_option maxHeartbeats 600000 in
/-- Location-aware `AbiCallOk` panic contract for `spqrChainSendKeySym` (`cp = .ctrOverflow`). -/
theorem chain_send_key_panic_loc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (m : MallocngIface onExit pl)
    (selfPtr sretPtr : BitVec 64) (ch : Chain) (ep : Epoch) (abortPre : SepProp)
    (pa sa pn sln freeStackNeed stackNeed : Nat)
    (hstack : Nat.max (384 + PANIC_HOOK_STACK) (208 + freeStackNeed) ≤ stackNeed)
    (hpl : SpqrChainPlacement pl) (hpl_spqr : CliSpqrPanicPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl) (hro : ctx ⊢ CliSpqrPanicRoCtx pl)
    (hdealloc : ∀ ptr req pa' sa',
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa' sa' freeStackNeed))
    (hp : CliPanicLocContracts onExit pl ctx m.Heap abortPre) :
    AbiCallOk onExit (pl.symAddr spqrChainSendKeySym) ctx
      (chainSendKeyPanicSpec F m.Heap m.Block selfPtr sretPtr ch ep .ctrOverflow
        abortPre pa sa pn sln stackNeed) := by
  rw [hpl.sym_chain_send_key]
  have hcode : ctx ⊢ CodeAtomLoaded chainSendKeyAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hstack' : max (384 + PANIC_HOOK_STACK) (208 + freeStackNeed) ≤ stackNeed := hstack
  have hsb_nki : 176 + PANIC_HOOK_STACK ≤ stackNeed - 208 := by omega
  have hsb_fr : freeStackNeed ≤ stackNeed - 208 := by omega
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [chainSendKeyPanicSpec]
  sym_open_inv as ⟨hx0, hx1, hx8, hsk, _, _, _, _, _, _⟩
  obtain ⟨hnlt_send, idx0, targetLink, hidx0_ok, hget0, hnext_len, hctr_max⟩ :=
    sendKey_panic_ctrOverflow_extract hsk
  sym_open_inv [ChainOwn] as ⟨padSelf, _, _⟩
  subst hx0 hx1 hx8
  sym_stack_alloc 208
  have hsp_bnd : 208 ≤ rb0.sp.toNat := by omega
  let spF := rb0.sp - 208#64
  have hsp0_lt := rb0.sp.isLt
  have hspF_toNat : spF.toNat = rb0.sp.toNat - 208 := by
    dsimp only [spF]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 208 ≤ rb0.sp.toNat; omega)]; rfl
  have hspF_al : spF.toNat % 16 = 0 := by omega
  have hspF_bnd32 : spF.toNat + 32 ≤ 2 ^ 64 := by omega
  have hbhs : decide (ch.sendEpoch ≤ rb0.x1) = true := by rw [decide_eq_true_iff]; bv_omega
  have hgt_cur : ¬ (ch.currentEpoch < rb0.x1) := by
    intro hgt; unfold Chain.epochIdx at hidx0_ok; simp [show rb0.x1 > ch.currentEpoch from hgt] at hidx0_ok
  have hblo : decide (ch.currentEpoch < rb0.x1) = false := decide_eq_false hgt_cur
  have hle_cur : rb0.x1 ≤ ch.currentEpoch := by bv_omega
  simp only [vecDequeChainEpochOwn_eq_exists_cap, vecDequeWithCap_eq_exists_at]
  sym_open_inv [VecDequeAt] as ⟨cap, head, bufPtr, hhdr_bnd, hlen_le, hcap_lt63, hhd0, hhd_pos, hbuf_ne, hbuf_al, hbuf_bnd⟩
  let back := (ch.currentEpoch - rb0.x1).toNat
  have hback_lt : back < ch.links.length ∧ idx0 = ch.links.length - 1 - back := by
    unfold Chain.epochIdx at hidx0_ok; dsimp only [GT.gt, GE.ge] at hidx0_ok
    simp only [hgt_cur, ↓reduceIte] at hidx0_ok
    split at hidx0_ok <;> [cases hidx0_ok; (cases hidx0_ok; rename_i hbg; exact ⟨by dsimp only [back]; omega, rfl⟩)]
  rcases hback_lt with ⟨hback_lt, hidx0_def⟩
  have hidx0_lt : idx0 < ch.links.length := by omega
  have hbhs60 : decide (BitVec.ofNat 64 ch.links.length ≤ ch.currentEpoch - rb0.x1) = false := by
    rw [decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hpack_at0 :
      (ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (rb0.x0 + 8#64) .full bufPtr ∗
        ptsToU64 (rb0.x0 + 0x10#64) .full (BitVec.ofNat 64 head) ∗
        ptsToU64 (rb0.x0 + 0x18#64) .full (BitVec.ofNat 64 ch.links.length) ∗
        (if cap = 0 then emp
         else if head + ch.links.length ≤ cap then
           ChainEpochSliceOwn m.Block (bufPtr + BitVec.ofNat 64 (head * 112)) .full ch.links ∗
           (if Dfrac.full = .full then
              ptsToUninit bufPtr (head * 112) ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 ((head + ch.links.length) * 112))
                ((cap - (head + ch.links.length)) * 112) ∗ m.Block bufPtr (cap * 112)
            else emp)
         else
           let firstLen := cap - head
           let wrapLen := ch.links.length - firstLen
           ChainEpochSliceOwn m.Block (bufPtr + BitVec.ofNat 64 (head * 112)) .full (ch.links.take firstLen) ∗
           ChainEpochSliceOwn m.Block bufPtr .full (ch.links.drop firstLen) ∗
           (if Dfrac.full = .full then
              ptsToUninit (bufPtr + BitVec.ofNat 64 (wrapLen * 112)) ((head - wrapLen) * 112) ∗
              m.Block bufPtr (cap * 112)
            else emp))) ⊢ VecDequeAt m.Block rb0.x0 bufPtr cap head ch.links := by
    unfold VecDequeAt
    exact pure_sepConj_intro_left ⟨hhdr_bnd, hlen_le, hcap_lt63, hhd0, hhd_pos, hbuf_ne, hbuf_al, hbuf_bnd⟩ Entails.rfl
  sym_steps to 0x70
  conv in regsOwn _ => rw [mvn_add_epochIdx hle_cur hback_lt (by omega)]
  by_cases heq_send : ch.sendEpoch = rb0.x1
  · have hbeq_send : (ch.sendEpoch == rb0.x1) = true := by simp [heq_send]
    sym_steps to 0x17c; sep_rw [hpack_at0]; sym_bind_regs rb17c
    exact Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (sendkey_derive_panic_17c m hpl hpl_spqr hctx hcode hro hp rb0.x0 bufPtr cap head idx0
        (stackNeed - 208) ch.links targetLink _ rb0 rb17c hsp0 hsp_bnd hsb_nki
        hidx0_lt hget0 hnext_len hctr_max rfl rfl rfl
        (by dsimp only [rb17c]; rw [← hidx0_def]) rfl)
  · have hbeq_send : (ch.sendEpoch == rb0.x1) = false := beq_false_of_ne heq_send
    have hne_send : (ch.sendEpoch != rb0.x1) = true := bne_iff_ne.mpr heq_send
    by_cases hidx_lt2 : idx0 < 2
    · have hblo7c : decide (BitVec.ofNat 64 (ch.links.length - 1 - (ch.currentEpoch - rb0.x1).toNat) < 2#64) = true := by
        rw [← hidx0_def, decide_eq_true_iff, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hidx_lt2
      sym_steps to 0x14c
      by_cases hidx0_z : idx0 = 0
      · have hcbnz : (BitVec.ofNat 64 (ch.links.length - 1 - (ch.currentEpoch - rb0.x1).toNat) != 0#64) = false := by
          rw [← hidx0_def, hidx0_z]; rfl
        sym_steps to 0x17c; sep_rw [hpack_at0]; sym_bind_regs rb17c
        exact Reaches.mono_pre (by sep_frame; exact Entails.rfl)
          (sendkey_derive_panic_17c m hpl hpl_spqr hctx hcode hro hp rb0.x0 bufPtr cap head 0
            (stackNeed - 208) ch.links targetLink _ rb0 rb17c hsp0 hsp_bnd hsb_nki
            (by omega) (by simpa [hidx0_z] using hget0) hnext_len hctr_max rfl rfl rfl
            (by dsimp only [rb17c]; rw [← hidx0_def, hidx0_z]) rfl)
      · have hidx0_1 : idx0 = 1 := by omega
        have hcbnz : (BitVec.ofNat 64 (ch.links.length - 1 - (ch.currentEpoch - rb0.x1).toNat) != 0#64) = true := by
          rw [← hidx0_def, hidx0_1]; rfl
        sym_steps to 0x158; sep_rw [hpack_at0]; sym_bind_regs rb158
        have hclr := sendkey_clear_link0 (onExit := onExit) m hcode spF rb0.x8 rb0.x0
          bufPtr cap head ch.links rb0 rb158 (by omega) rfl rfl rfl rfl rfl (by by_cs_preserved)
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hclr ?_
        sym_open_inv as ⟨rb17c, hsp17c, _, hx20_17c, hx27_17c, hx28_17c, hx29_17c, _⟩
        have hget1 : (Chain.clearSendNextPrefix 1 ch.links)[1]? = some targetLink := by
          have htgt := sendKey_target_link_eq (ch := ch) (epoch := rb0.x1) hidx0_lt
          simp only [hne_send, ↓reduceIte, EPOCHS_TO_KEEP_PRIOR_TO_SEND_EPOCH, hidx0_1] at htgt
          exact htgt.2.trans (hidx0_1 ▸ hget0)
        exact Reaches.mono_pre (by sep_frame; exact Entails.rfl)
          (sendkey_derive_panic_17c m hpl hpl_spqr hctx hcode hro hp rb0.x0 bufPtr cap head 1
            (stackNeed - 208) (Chain.clearSendNextPrefix 1 ch.links) targetLink _ rb0 rb17c
            hsp0 hsp_bnd hsb_nki (by rw [length_clearSendNextPrefix]; omega) hget1 hnext_len hctr_max
            hsp17c hx20_17c hx27_17c hx28_17c hx29_17c)
    · have hblo7c : decide (BitVec.ofNat 64 (ch.links.length - 1 - (ch.currentEpoch - rb0.x1).toNat) < 2#64) = false := by
        rw [← hidx0_def, decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hidx_lt2
      let rem := idx0 - 1
      have hrem_pos : 1 ≤ rem := by omega
      have hrem1_eq : rem + 1 = idx0 := by omega
      refine reaches_split_uninit spF 8 104 (by decide) (by sep_frame; exact Entails.rfl) ?_
      rw [show spF + BitVec.ofNat 64 8 = spF + 8#64 from rfl]
      refine reaches_split_uninit (spF + 8#64) 16 88 (by decide) (by sep_frame; exact Entails.rfl) ?_
      rw [show spF + 8#64 + BitVec.ofNat 64 16 = spF + 0x18#64 from addr_add_nat_add spF 8 16]
      refine reaches_split_uninit (spF + 0x18#64) 8 80 (by decide) (by sep_frame; exact Entails.rfl) ?_
      rw [show spF + 0x18#64 + BitVec.ofNat 64 8 = spF + 0x20#64 from addr_add_nat_add spF 24 8]
      refine reaches_join_ptsTo rb0.x0 (leBytes64 (BitVec.ofNat 64 cap)) (leBytes64 bufPtr) (by simp)
        (by rw [show BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 cap)).length = 8#64 from rfl]
            sep_frame; exact Entails.rfl) ?_
      dsimp only [spF]
      sym_steps to 0xa4
      refine reaches_split_ptsTo rb0.x0 (leBytes64 (BitVec.ofNat 64 cap)) (leBytes64 bufPtr) (by simp)
        (by sep_frame; exact Entails.rfl) ?_
      rw [show BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 cap)).length = 8#64 from rfl]
      sep_rw [hpack_at0]; sym_bind_regs rbA4
      have hpop := sendkey_pop_loop m pa sa freeStackNeed (stackNeed - 208) hsb_fr
        hpl hcode hdealloc spF rb0.x8 rb0.x0 bufPtr cap rb0 hspF_al hspF_bnd32
        rem ch.links head rbA4 hrem_pos (by omega) rfl rfl rfl rfl rfl rfl
        (by dsimp only [rbA4]; rw [← hidx0_def, ← hrem1_eq]) rfl (by by_cs_preserved)
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hpop ?_
      sym_open_inv as ⟨head1, rb154, hsp154, hx19_154, hx20_154, hx27_154, _, hx29_154, _⟩
      let links1 := ch.links.drop rem
      have hlinks1_gt1 : 1 < links1.length := by dsimp only [links1]; rw [List.length_drop]; omega
      have hcbz27 : (BitVec.ofNat 64 links1.length == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro heq
        have hz := (ofNat64_eq_zero_iff (by dsimp only [links1]; rw [List.length_drop]; omega)).mp heq; omega
      have hrb154 : rb154 = { rb154 with
          sp := spF, x19 := rb0.x8, x20 := rb0.x0,
          x27 := BitVec.ofNat 64 links1.length, x29 := spF + 0x70#64 } := by
        cases rb154; dsimp only at *; simp only [hsp154, hx19_154, hx20_154, hx27_154, hx29_154, links1]
      conv in regsOwn rb154 => rw [hrb154]
      sym_steps to 0x158
      refine reaches_forget_ptsTo (spF + 8#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_merge_uninit (spF + 0x18#64) 8 80 (by decide)
        (by rw [show spF + 0x18#64 + BitVec.ofNat 64 8 = spF + 0x20#64 from addr_add_nat_add spF 24 8]
            sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 8#64) 16 88 (by decide)
        (by rw [show spF + 8#64 + BitVec.ofNat 64 16 = spF + 0x18#64 from addr_add_nat_add spF 8 16]
            sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit spF 8 104 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rb158
      have hclr := sendkey_clear_link0 (onExit := onExit) m hcode spF rb0.x8 rb0.x0
        bufPtr cap head1 links1 rb0 rb158 hlinks1_gt1 rfl rfl rfl rfl rfl (by by_cs_preserved)
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hclr ?_
      sym_open_inv as ⟨rb17c, hsp17c, _, hx20_17c, hx27_17c, hx28_17c, hx29_17c, _⟩
      have hget1 : (Chain.clearSendNextPrefix 1 links1)[1]? = some targetLink := by
        have htgt := sendKey_target_link_eq (ch := ch) (epoch := rb0.x1) hidx0_lt
        simp only [hne_send, ↓reduceIte, EPOCHS_TO_KEEP_PRIOR_TO_SEND_EPOCH] at htgt
        have hsub : idx0 - rem = 1 := by omega
        have h1 : (Chain.clearSendNextPrefix (idx0 - rem) links1)[idx0 - rem]? = ch.links[idx0]? := htgt.2
        rw [hsub] at h1; exact h1.trans hget0
      exact Reaches.mono_pre (by sep_frame; exact Entails.rfl)
        (sendkey_derive_panic_17c m hpl hpl_spqr hctx hcode hro hp rb0.x0 bufPtr cap head1 1
          (stackNeed - 208) (Chain.clearSendNextPrefix 1 links1) targetLink _ rb0 rb17c
          hsp0 hsp_bnd hsb_nki (by rw [length_clearSendNextPrefix]; omega) hget1 hnext_len hctr_max
          hsp17c hx20_17c hx27_17c hx28_17c hx29_17c)

/-- Location-aware `AbiCallOk` panic contract for `spqrChainSendKeySym` for any `cp : ChainPanic`
under `ChainOk`. -/
theorem chain_send_key_panic_loc_of_chainOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {authKey : List (BitVec 8)} {dir : Direction}
    {secret : Nat → List (BitVec 8)} {sendCtr : Nat → Nat} {recvSet : Nat → Finset Nat}
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (selfPtr sretPtr : BitVec 64) (ch : Chain) (ep : Epoch) (cp : ChainPanic) (abortPre : SepProp)
    (pa sa pn sln freeStackNeed stackNeed : Nat)
    (hok : ChainOk F authKey dir secret sendCtr recvSet ch)
    (hstack : Nat.max (384 + PANIC_HOOK_STACK) (208 + freeStackNeed) ≤ stackNeed)
    (hpl : SpqrChainPlacement pl) (hpl_spqr : CliSpqrPanicPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl) (hro : ctx ⊢ CliSpqrPanicRoCtx pl)
    (hdealloc : ∀ ptr req pa' sa',
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa' sa' freeStackNeed))
    (hp : CliPanicLocContracts onExit pl ctx m.Heap abortPre) :
    AbiCallOk onExit (pl.symAddr spqrChainSendKeySym) ctx
      (chainSendKeyPanicSpec F m.Heap m.Block selfPtr sretPtr ch ep cp
        abortPre pa sa pn sln stackNeed) := by
  refine AbiCallOk.conseq
    (spec := chainSendKeyPanicSpec F m.Heap m.Block selfPtr sretPtr ch ep .ctrOverflow
      abortPre pa sa pn sln stackNeed)
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl)
    (chain_send_key_panic_loc_ok F m selfPtr sretPtr ch ep abortPre pa sa pn sln
      freeStackNeed stackNeed hstack hpl hpl_spqr hctx hro hdealloc hp)
  dsimp only [chainSendKeyPanicSpec]
  refine pure_sepConj_elim_left fun ⟨h0, h1, h8, hsk, h2, h3, h4, h5, h6, h7⟩ => ?_
  have hcp := sendKey_panic_eq_ctrOverflow_of_chainOk hok hsk; subst hcp
  exact pure_sepConj_intro_left ⟨h0, h1, h8, hsk, h2, h3, h4, h5, h6, h7⟩ Entails.rfl

end LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux
