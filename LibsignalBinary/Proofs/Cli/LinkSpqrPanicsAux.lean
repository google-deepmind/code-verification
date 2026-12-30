/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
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
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Spqr.ChainAddEpochPure
import LibsignalBinary.Proofs.Spqr.ChainSendPure
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.ChainRecv
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5ProtoChainKeyNextDecomp
import GeneratedLean.VDec.CliV5SpqrNextKeyInternalDecomp
import GeneratedLean.VDec.SpqrV5ChainSendKeyDecomp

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
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.MuslRust (memsetUninitSpec)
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
open LibsignalBinary.Proofs.Protocol.CryptoHmac (hmac_sha256_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp memcpy_in_rt)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (ProtocolRatchetPanicPlacement
  ProtocolRatchetPanicCoreRoCtx panicConstAtSpec panicConstLocationCtx_of_roAtoms)
open LibsignalBinary.Proofs.Spqr.Defs (spqrChainSendKeySym SpqrByteVecOwn ChainEpochDirOwn
  ChainEpochOwn ChainEpochSliceOwn ChainOwn)
open LibsignalBinary.Proofs.Spqr.ChainDefs (nextKeyInternalAtom chainSendKeyAtom chainRecvKeyAtom
  SpqrChainPlacement SpqrChainCodeCtx vecDequeChainEpochOwn_eq_exists_cap add_ofNat_bound
  addr_add_nat_add)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (ekSentCt1RecvRecvCt2ChunkAtom)
open LibsignalBinary.Proofs.Spqr.ChainAddEpochPure (csel_slotIdx_madd)
open LibsignalBinary.Proofs.Spqr.ChainSendPure (VecDequeAt vecDequeWithCap_eq_exists_at
  vecDequeAt_focus_nth sendKey_target_link_eq mvn_add_epochIdx length_clearSendNextPrefix)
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
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5 in
  open GeneratedLean.VDec.CliV5ProtoChainKeyNextDecomp (cliProtoChainKeyNext_ccTable
    cliProtoChainKeyNext_hints cliProtoChainKeyNext_l2 cliProtoChainKeyNext_lowerSoundWith) in
  rw [hpl_spqr.sym_ck_next_chain_key]
  have hcode : ctx ⊢ CodeAtomLoaded chainKeyNextChainKeyAtom pl := hck
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded chainKeyNextChainKeyAtom pl :=
    Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  have hmemcpy := fun dq srcBs => memcpy_in_rt (onExit := onExit) dq srcBs hpl hrt
  have h321 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom pl :=
    Entails.trans hro_rat (by unfold ProtocolRatchetPanicCoreRoCtx; sep_cancel)
  have hf5a1 : ctx ⊢ RODataAtomLoaded str1_1_off5a1Atom pl :=
    Entails.trans hro_rat (by unfold ProtocolRatchetPanicCoreRoCtx; sep_cancel)
  have hloc321 := panicConstLocationCtx_of_roAtoms (bytesOfString "attempt to add with overflow") _
    str1_1_off5a1Atom 50 0x000000a8#32 0x00000014#32 h321 hf5a1 hpl_rat.ro321_nz hpl_rat.ro_str5a1_nz
  let loc321 := pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom.id
  let maxCS := Nat.max 5120 PANIC_HOOK_STACK
  have hstk0 : 80 + maxCS ≤ stackNeed := by
    change 80 + max 5120 16384 ≤ stackNeed; dsimp only [PANIC_HOOK_STACK] at hstack; omega
  let symAddr : SymId → BitVec 64
    | 0 => pl.atomAddr LibsignalBinary.Generated.Protocol.rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId
    | 1 => loc321
    | 2 => pl.symAddr panicConstAddSym
    | 3 => pl.atomAddr chainKeyNextChainKeyAtom.id
    | _ => 0#64
  let stackOf : SymId → Nat
    | 0 => 5120
    | 2 => PANIC_HOOK_STACK
    | 3 => 80 + maxCS
    | _ => 0
  let ext0 := Arm64EnvCtx.empty symAddr cliProtoChainKeyNext_ccTable
  let ext1 := ext0.withCallFam 0 1 fun p : BitVec 64 × BitVec 64 =>
    mkV4GprSpec 1 5 1
      (fun xs => match xs with
        | [o, k, kl, d, dl] =>
            ⌜o = p.1 ∧ k = ckPtr ∧ kl = 32#64 ∧ d = p.2 ∧ dl = 1#64 ∧
              p.1.toNat + 32 ≤ 2 ^ 64 ∧ ckPtr.toNat + 32 ≤ 2 ^ 64 ∧ p.2.toNat + 1 ≤ 2 ^ 64⌝ ∗
            ptsToUninit p.1 32 ∗ ptsTo ckPtr dqCk (keyToBytes32 ck.key) ∗
            ptsTo p.2 .full [chainKeySeed] ∗ heap pa sa
        | _ => ⌜False⌝)
      (fun _ _ =>
        ptsTo p.1 .full (CryptoGames.HMAC.hmacWith F (keyToBytes32 ck.key) [chainKeySeed]) ∗
        ptsTo ckPtr dqCk (keyToBytes32 ck.key) ∗ ptsTo p.2 .full [chainKeySeed] ∗ heap pa sa)
  let ext := ext1.withCall 2 2
    (mkV4GprSpec 2 2 1
      (fun xs => match xs with
        | [loc, _] => ⌜loc = loc321⌝ ∗ abortPre
        | _ => ⌜False⌝)
      (fun _ _ => ⌜False⌝))
  have hExtSym : ext.symAddr = symAddr := rfl
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr (arm64ExtSound_empty symAddr cliProtoChainKeyNext_ccTable stackOf)
      rfl (fun _ => Nat.le_refl _)
      (fun p rb => by
        dsimp only [LibsignalBinary.Proofs.Protocol.CryptoHmac.hmacSha256Spec, aapcs64GprVals]
        refine pure_sepConj_elim_left fun ⟨ho, hk, hkl, hd, hdl, h1, h2, h3⟩ => ?_
        have hkey32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
        refine pure_sepConj_intro_left ?_ Entails.rfl
        exact ⟨ho, hk, by rw [hkl, hkey32], hd, hdl, h1, by omega, by omega, h3, by decide⟩)
      (fun _ _ _ => Entails.rfl)
      (fun p => hmac_sha256_atom_ok F (heap pa sa) p.1 ckPtr p.2 dqCk .full
        (keyToBytes32 ck.key) [chainKeySeed] hcrypto hpl.no_veneers
        (hextCrypto.sha256_compress_ok pa sa) hmemcpy hmemset)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr hExt1 rfl (Nat.le_refl _)
      (fun rb => by dsimp only [panicConstAtSpec, aapcs64GprVals]; exact Entails.rfl)
      (fun _ _ => Entails.rfl)
      (panicConstAddAt_of_loc' hloc321 (Nat.le_refl _) hp)
  let prog := MidProg.add MidProg.empty 3
    { fn := cliProtoChainKeyNext_l2, cc := 0,
      abPred := FrameChunksAbLayout cliProtoChainKeyNext_hints.frameSize cliProtoChainKeyNext_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv :=
    (arm64ProgLinked_empty hExt).add rfl fun envCtx hSym _ hConv hCalls => by
      have hLower := cliProtoChainKeyNext_lowerSoundWith onExit pl ctx envCtx maxCS
        (fun d => stackOf d.sym) hcode hven
        (by intro d hd; simp only [cliProtoChainKeyNext_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl
            · exact Nat.le_max_left _ _
            · exact Nat.le_max_right _ _)
        (by intro d cCc sig sp hd hLk hSig hCall
            simp only [cliProtoChainKeyNext_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl
            · refine ⟨rfl, ?_⟩
              have hFn := hCalls 0 1 cCc sig sp hLk hSig hCall
              rw [hExtSym] at hFn; simpa [symAddr, LinkPlacement.resolveTarget] using hFn
            · refine ⟨rfl, ?_⟩
              have hFn := hCalls 2 2 cCc sig sp hLk hSig hCall
              rw [hExtSym] at hFn; simpa [symAddr, LinkPlacement.resolveTarget] using hFn)
        (by intro d hd; simp only [cliProtoChainKeyNext_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl
            rw [hSym, hExtSym]; simp [LinkPlacement.resolveTarget, symAddr, loc321]; rfl)
      rw [hExtSym]; exact hLower
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun sp xs =>
    match xs with
    | [x0] =>
        ⌜x0 = ckPtr ∧ sp = sretPtr ∧ ck.index = BitVec.allOnes 32 ∧ sretPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗
        ptsToUninit sretPtr 36 ∗ ChainKeyAt ckPtr dqCk ck ∗ heap pa sa ∗ abortPre
    | _ => ⌜False⌝
  have hRes := abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := 3) (ccId := 0) (nArgs := 1)
    (abiSpec := chainKeyNextChainKeyPanicSpec heap ckPtr sretPtr dqCk ck abortPre pa sa stackNeed)
    hLinked rfl hstk0 preFn (fun _ _ => ⌜False⌝)
    (fun rb => by dsimp only [chainKeyNextChainKeyPanicSpec, preFn, aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun sretP xs hLen => by
      match xs with
      | [x0] =>
          dsimp only [preFn, ChainKeyAt]
          refine Entails.trans (by sep_perm : _ ⊢ ⌜x0 = ckPtr ∧ sretP = sretPtr ∧
            ck.index = BitVec.allOnes 32 ∧ sretPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗
            (⌜ckPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗ _)) ?_
          refine pure_sepConj_elim_left fun ⟨hx0, hsret, hidxMax, _⟩ => ?_
          subst hx0; subst hsret
          refine pure_sepConj_elim_left fun hckBnd => ?_
          prog_inline
          intro ab _
          prog_alloca_split (ab 0) into [12, 32, 1, 3]
          refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ _) ?_
          refine pure_sepConj_elim_left fun hab0 => ?_
          prog_enter
          prog_steps_block
          have hseed : Val.encodeLE MemW.w8 (Val.int W.w8 2#8) = [chainKeySeed] := rfl
          rw [hseed]
          have hCallHmac : ext.calls 0 1 _ :=
            Or.inr (Or.inl ⟨rfl, rfl, (ab 0 + 12#64, ab 0 + 44#64), rfl⟩)
          dsimp only at hCallHmac
          prog_ext_call! hCallHmac => r0
          · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, by omega, ?_⟩
            · exact add_ofNat_bound (n1 := 12) (n2 := 32) (by omega)
            · exact add_ofNat_bound (n1 := 44) (n2 := 1) (by omega)
          rw [hidxMax]
          prog_steps_block
          prog_branch
          prog_enter; prog_steps_block
          rename_i vUndef hUndefTy
          cases vUndef with
          | int w v =>
              cases hUndefTy
              prog_ext_call! => r1
              exact pure_sepConj_elim_left False.elim
          | _ => cases hUndefTy)
    rfl
  rw [hExtSym] at hRes; exact hRes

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

private def nkiPanicHints : ProofLib.Arm64.V4.Arm64AtomHints :=
  { GeneratedLean.VDec.CliV5SpqrNextKeyInternalDecomp.cliSpqrNextKeyInternal_hints with
    blocks := GeneratedLean.VDec.CliV5SpqrNextKeyInternalDecomp.cliSpqrNextKeyInternal_hints.blocks.map fun b =>
      if b.off == 0 || b.off == 32 || b.off == 260 then b else { b with insnsLen := 0, dead := true } }

private def nkiPanicL1 : ProofLib.V4.V4Fn :=
  { GeneratedLean.VDec.CliV5SpqrNextKeyInternalDecomp.cliSpqrNextKeyInternal_l1 with
    blocks := GeneratedLean.VDec.CliV5SpqrNextKeyInternalDecomp.cliSpqrNextKeyInternal_l1.blocks.mapIdx fun i b =>
      if i == 0 || i == 1 || i == 6 then b else { b with ops := [], term := .unreachable } }

private theorem nkiPanic_atom_ok :
    ProofLib.Arm64.V4.checkArm64Atom nextKeyInternalAtom
      GeneratedLean.VDec.CliV5SpqrNextKeyInternalDecomp.cliSpqrNextKeyInternal_ccTable
      nkiPanicHints nkiPanicL1 = true := by
  decide +kernel

private theorem nkiPanic_no_tls : ProofLib.Arm64.V4.fnUsesTlsBase nkiPanicL1 = false := by
  decide +kernel

private theorem nkiPanic_live_relocs :
    ∀ r ∈ nextKeyInternalAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      ProofLib.Arm64.V4.isLiveAtomOffset nkiPanicHints r.offset → r.offset = 0x10c := by
  have hall : (nextKeyInternalAtom.relocs.all fun r =>
      !(decide (r.kind = .call26 ∨ r.kind = .jump26)) ||
      !(nkiPanicHints.blocks.any fun b => !b.dead && decide (b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4)) ||
      r.offset == 0x10c) = true := by decide +kernel
  intro r hr hkind hlive
  have h1 := List.all_eq_true.mp hall r hr
  have hliveB : (nkiPanicHints.blocks.any fun b =>
      !b.dead && decide (b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4)) = true := by
    obtain ⟨b, hb, hnd, hlo, hhi⟩ := hlive
    exact List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hlo, hhi]⟩
  rw [hliveB] at h1; simp [hkind] at h1; exact h1

theorem next_key_internal_panic_loc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp}
    (outPairPtr nextBufPtr ctrPtr : BitVec 64) (dqCtr : Dfrac) (abortPre : SepProp) (sn : Nat)
    (hstack : 176 + PANIC_HOOK_STACK ≤ sn) (hpl_spqr : CliSpqrPanicPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl) (hro : ctx ⊢ CliSpqrPanicRoCtx pl)
    (hp : CliPanicLocContracts onExit pl ctx heap abortPre) :
    AbiCallOk onExit (pl.atomAddr nextKeyInternalAtom.id) ctx
      (nextKeyInternalPanicSpec outPairPtr nextBufPtr ctrPtr dqCtr abortPre sn) := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5 in
  open GeneratedLean.VDec.CliV5SpqrNextKeyInternalDecomp (cliSpqrNextKeyInternal_ccTable
    cliSpqrNextKeyInternal_cc cliSpqrNextKeyInternal_hints) in
  have hcode : ctx ⊢ CodeAtomLoaded nextKeyInternalAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hven : ctx ⊢ AtomLiveVeneersLoaded nextKeyInternalAtom nkiPanicHints pl :=
    Entails.trans (by sep_cancel) (atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => by
      rw [nkiPanic_live_relocs r hr hkind hlive]; exact hpl_spqr.no_ven_nki_panic)
  have hloc160 := (cliSpqrPanic_loc_contexts hpl_spqr hro).2.1
  let loc160 := pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_160Atom.id
  let symAddr : SymId → BitVec 64
    | 0 => pl.atomAddr LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_161AtomId
    | 1 => pl.atomAddr LibsignalBinary.Generated.Spqr.rNvXs0_NtCshlmZ2E5RoO1_5alloc5sliceSRShINtB5_6ConcathE6concatCs9vWyNfiRYgx_4spqrAtomId
    | 2 => pl.atomAddr LibsignalBinary.Generated.Spqr.cst32_off0AtomId
    | 3 => pl.atomAddr LibsignalBinary.Generated.Spqr.rNvNtCs9vWyNfiRYgx_4spqr3kdf13hkdf_to_sliceAtomId
    | 4 => pl.symAddr rustDeallocSym
    | 5 => pl.atomAddr LibsignalBinary.Generated.Spqr.cst8_off58AtomId
    | 6 => pl.atomAddr LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_162AtomId
    | 7 => pl.symAddr "_RINvNtCs2kXltWtc1W_4core9panicking13assert_failedjjEB4_"
    | 8 => pl.atomAddr LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_160AtomId
    | 9 => pl.symAddr panicConstAddSym
    | 10 => pl.atomAddr nextKeyInternalAtom.id
    | _ => 0#64
  let stackOf : SymId → Nat
    | 9 => PANIC_HOOK_STACK
    | 10 => 176 + PANIC_HOOK_STACK
    | _ => 0
  let ext0 := Arm64EnvCtx.empty symAddr cliSpqrNextKeyInternal_ccTable
  let ext := ext0.withCall 9 4
    (mkV4GprSpec 4 2 1
      (fun xs => match xs with
        | [loc, _] => ⌜loc = loc160⌝ ∗ abortPre
        | _ => ⌜False⌝)
      (fun _ _ => ⌜False⌝))
  have hExtSym : ext.symAddr = symAddr := rfl
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (arm64ExtSound_empty symAddr cliSpqrNextKeyInternal_ccTable stackOf)
      rfl (Nat.le_refl _)
      (fun rb => by dsimp only [panicConstAtSpec, aapcs64GprVals]; exact Entails.rfl)
      (fun _ _ => Entails.rfl)
      (panicConstAddAt_of_loc' hloc160 (Nat.le_refl _) hp)
  let prog := MidProg.add MidProg.empty 10
    { fn := nkiPanicL1, cc := 0,
      abPred := FrameChunksAbLayout nkiPanicHints.frameSize nkiPanicHints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv :=
    (arm64ProgLinked_empty hExt).add rfl fun envCtx hSym _ _ hCalls => by
      have hLower := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
        onExit nextKeyInternalAtom pl ctx cliSpqrNextKeyInternal_ccTable cliSpqrNextKeyInternal_cc
        nkiPanicHints nkiPanicL1 envCtx PANIC_HOOK_STACK (fun d => stackOf d.sym)
        rfl (fun _ h => h) nkiPanic_no_tls hcode hven nkiPanic_atom_ok
        (by intro d hd; simp only [nkiPanicHints, cliSpqrNextKeyInternal_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl
            · exact Nat.zero_le _
            · exact Nat.zero_le _
            · exact Nat.zero_le _
            · exact Nat.zero_le _
            · exact Nat.le_refl _)
        (by intro d cCc sig sp hd hLk hSig hCall
            simp only [nkiPanicHints, cliSpqrNextKeyInternal_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            have hFn : ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (symAddr d.sym) (V4CallSpec.toCallSpec sig sp) := by
              rw [← hExtSym]; exact hCalls d.sym d.ccId cCc sig sp hLk (by rcases hd with rfl | rfl | rfl | rfl | rfl <;> exact hSig) hCall
            rcases hd with rfl | rfl | rfl | rfl | rfl <;>
              exact ⟨rfl, by simpa [symAddr, LinkPlacement.resolveTarget, rustDeallocSym] using hFn⟩)
        (hSyms := by
            intro d hd; simp only [nkiPanicHints, cliSpqrNextKeyInternal_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl <;>
              (rw [hSym, hExtSym]; simp [LinkPlacement.resolveTarget, symAddr]))
      rw [hExtSym]; exact hLower
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0, x1, x2, x3] =>
        ⌜x0 = outPairPtr ∧ x1 = nextBufPtr ∧ x2 = 32#64 ∧ x3 = ctrPtr ∧ ctrPtr.toNat + 4 ≤ 2 ^ 64⌝ ∗
        ptsToU32 ctrPtr dqCtr 0xffffffff#32 ∗ abortPre
    | _ => ⌜False⌝
  have hRes := abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 4) (nRets := 0)
    (abiSpec := nextKeyInternalPanicSpec outPairPtr nextBufPtr ctrPtr dqCtr abortPre sn)
    hLinked rfl hstack preFn (fun _ _ => ⌜False⌝)
    (fun rb => by dsimp only [nextKeyInternalPanicSpec, preFn, aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun xs hLen => by
      match xs with
      | [x0, x1, x2, x3] =>
          dsimp only [preFn]
          refine Entails.trans (by sep_perm : _ ⊢ ⌜x0 = outPairPtr ∧ x1 = nextBufPtr ∧ x2 = 32#64 ∧
            x3 = ctrPtr ∧ ctrPtr.toNat + 4 ≤ 2 ^ 64⌝ ∗ _) ?_
          refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hctr_bnd⟩ => ?_
          subst hx0; subst hx1; subst hx2; subst hx3
          prog_inline
          intro ab _
          prog_alloca_split (ab 0) into [8, 120]
          prog_enter
          prog_steps_block
          prog_enter; prog_steps_block
          prog_enter; prog_steps_block
          prog_ext_call! => r1
          exact pure_sepConj_elim_left False.elim)
  rw [hExtSym] at hRes; exact hRes

private def sendKeyPanicHints : ProofLib.Arm64.V4.Arm64AtomHints :=
  { GeneratedLean.VDec.SpqrV5ChainSendKeyDecomp.spqrChainSendKey_hints with
    blocks := GeneratedLean.VDec.SpqrV5ChainSendKeyDecomp.spqrChainSendKey_hints.blocks.map fun b =>
      if b.off < 468 then b else { b with insnsLen := 0, dead := true } }

private def sendKeyPanicL1 : ProofLib.V4.V4Fn :=
  { GeneratedLean.VDec.SpqrV5ChainSendKeyDecomp.spqrChainSendKey_l1 with
    blocks := GeneratedLean.VDec.SpqrV5ChainSendKeyDecomp.spqrChainSendKey_l1.blocks.mapIdx fun i b =>
      if i < 26 then b else { b with ops := [], term := .unreachable } }

private theorem sendKeyPanic_atom_ok :
    ProofLib.Arm64.V4.checkArm64Atom chainSendKeyAtom
      GeneratedLean.VDec.SpqrV5ChainSendKeyDecomp.spqrChainSendKey_ccTable
      sendKeyPanicHints sendKeyPanicL1 = true := by
  decide +kernel

private theorem sendKeyPanic_no_tls : ProofLib.Arm64.V4.fnUsesTlsBase sendKeyPanicL1 = false := by
  decide +kernel

private theorem spqrChainSendKey_live_relocs :
    ∀ r ∈ chainSendKeyAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      ProofLib.Arm64.V4.isLiveAtomOffset sendKeyPanicHints r.offset →
      r.offset = 0xf4 ∨ r.offset = 0x108 ∨ r.offset = 0x11c ∨ r.offset = 0x130 ∨
      r.offset = 0x1b0 ∨ r.offset = 0x1c0 ∨ r.offset = 0x1cc := by
  have hall : (chainSendKeyAtom.relocs.all fun r =>
      !(decide (r.kind = .call26 ∨ r.kind = .jump26)) ||
      !(sendKeyPanicHints.blocks.any fun b =>
          !b.dead && decide (b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4)) ||
      (r.offset == 0xf4 || r.offset == 0x108 || r.offset == 0x11c || r.offset == 0x130 ||
       r.offset == 0x1b0 || r.offset == 0x1c0 || r.offset == 0x1cc)) = true := by decide +kernel
  intro r hr hkind hlive
  have h1 := List.all_eq_true.mp hall r hr
  have hliveB : (sendKeyPanicHints.blocks.any fun b =>
      !b.dead && decide (b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4)) = true := by
    obtain ⟨b, hb, hnd, hlo, hhi⟩ := hlive
    exact List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hlo, hhi]⟩
  rw [hliveB] at h1; simp [hkind] at h1
  rcases h1 with (((((h | h) | h) | h) | h) | h) | h <;> simp [h]

set_option maxHeartbeats 200000 in
/-- Location-aware `AbiCallOk` panic contract for `spqrChainSendKeySym` (`cp = .ctrOverflow`). -/
private def sendKeyRingSlice (block : BitVec 64 → Nat → SepProp) (bufPtr : BitVec 64) (cap hd : Nat)
    (ls : List ChainEpoch) : SepProp :=
  if hd + ls.length ≤ cap then
    ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (hd * 112)) .full ls
  else
    ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (hd * 112)) .full (ls.take (cap - hd)) ∗
    ChainEpochSliceOwn block bufPtr .full (ls.drop (cap - hd))

private theorem sendKeyRingSlice_cons {block : BitVec 64 → Nat → SepProp} {bufPtr : BitVec 64}
    {cap hd : Nat} (e0 : ChainEpoch) (rest : List ChainEpoch)
    (hhd_lt : hd < cap) (hlen : (e0 :: rest).length ≤ cap) :
    sendKeyRingSlice block bufPtr cap hd (e0 :: rest) ⊢
      ChainEpochOwn block (bufPtr + BitVec.ofNat 64 (hd * 112)) .full e0 ∗
      sendKeyRingSlice block bufPtr cap (if hd + 1 < cap then hd + 1 else 0) rest := by
  dsimp only [sendKeyRingSlice]
  have hadd : bufPtr + BitVec.ofNat 64 (hd * 112) + 0x70#64 =
      bufPtr + BitVec.ofNat 64 ((hd + 1) * 112) := by
    rw [show (0x70#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, addr_add_nat_add]
    congr 2; omega
  by_cases h1 : hd + (e0 :: rest).length ≤ cap
  · simp only [h1, ↓reduceIte, ChainEpochSliceOwn]
    by_cases h2 : hd + 1 < cap
    · simp only [h2, ↓reduceIte, show hd + 1 + rest.length ≤ cap by simp at h1; omega, hadd]
      exact Entails.rfl
    · have hrest_nil : rest = [] := by
        cases rest with | nil => rfl | cons _ _ => simp at h1; omega
      subst hrest_nil
      simp only [h2, ↓reduceIte, List.length_nil, Nat.add_zero, Nat.zero_le, ChainEpochSliceOwn]
      exact Entails.rfl
  · simp only [h1, ↓reduceIte]
    have hcm : cap - hd = (cap - hd - 1) + 1 := by omega
    rw [hcm, List.take_succ_cons, List.drop_succ_cons]
    simp only [ChainEpochSliceOwn, hadd]
    by_cases h2 : hd + 1 < cap
    · have hnotle : ¬ (hd + 1 + rest.length ≤ cap) := by simp at h1; omega
      have hcm2 : cap - (hd + 1) = cap - hd - 1 := by omega
      simp only [h2, ↓reduceIte, hnotle, hcm2]
      sep_perm
    · have hcm0 : cap - hd - 1 = 0 := by omega
      simp only [h2, ↓reduceIte, hcm0, List.take_zero, List.drop_zero, ChainEpochSliceOwn,
        Nat.zero_add, Nat.zero_mul, show rest.length ≤ cap by simp at hlen; omega, BitVec.add_zero]
      sep_perm

private theorem ule_ofNat_false {a b : Nat} (hlt : b < a) (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = false := by
  rw [BitVec.ule_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp [Nat.not_le.mpr hlt]

private theorem sendKeyPanic_derive25 {onExit : ProcessOutcome → Prop}
    {block : BitVec 64 → Nat → SepProp}
    {prog : ProofLib.Core.V5.MidProg} {ext : ProofLib.Arm64.V4.Arm64EnvCtx}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {postK : List ProofLib.V4.Val → SepProp}
    {sretP x0 bufPtr : BitVec 64} {cap hd' idx' : Nat}
    {targetLink : ChainEpoch} {abortPre : SepProp}
    (hnext_len : targetLink.send.next.length = 32)
    (hctr_max : targetLink.send.ctr = 0xffffffff#32)
    (hcap_lt63 : cap * 112 < 2 ^ 63) (hbuf_bnd : bufPtr.toNat + cap * 112 ≤ 2 ^ 64)
    (hhd'_lt : hd' < cap) (hidx'_lt_cap : idx' < cap)
    (hProg1 : prog.fns 1 = none)
    (hCallNki : ∀ o n c : BitVec 64, ext.calls 1 2 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 2 4 0
      (fun xs => match xs with
        | [o', n', len', c'] =>
            ⌜o' = o ∧ n' = n ∧ len' = 32#64 ∧ c' = c ∧ c.toNat + 4 ≤ 2 ^ 64⌝ ∗
            ptsToU32 c .full 0xffffffff#32 ∗ abortPre
        | _ => ⌜False⌝)
      (fun _ _ => ⌜False⌝))) :
    let elemIdx := if hd' + idx' < cap then hd' + idx' else hd' + idx' - cap
    (ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full bufPtr ∗
      ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 hd') ∗
      ChainEpochOwn block (bufPtr + BitVec.ofNat 64 (elemIdx * 112)) .full targetLink ∗ abortPre) ⊢
      ProofLib.V4.wpBlockTerm
        (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased prog ext { tlsBase := 0#64 }
          fun o _ => onExit o)
        .erased ext { tlsBase := 0#64 } sendKeyPanicL1 ab postK postK (fun o _ => onExit o) 25
        [ProofLib.V4.Val.int .w64 sretP, ProofLib.V4.Val.int .w64 (ab 0 + 112#64),
         ProofLib.V4.Val.int .w64 x0, ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 idx')] := by
  dsimp only
  let elemIdx := if hd' + idx' < cap then hd' + idx' else hd' + idx' - cap
  let elemPtr := bufPtr + BitVec.ofNat 64 (elemIdx * 112)
  have helem_lt : elemIdx < cap := by dsimp only [elemIdx]; split <;> omega
  have helem_bnd : elemPtr.toNat + 0x70 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := elemIdx * 112) (n2 := 112) (by omega)
  simp only [ChainEpochOwn, ChainEpochDirOwn, SpqrByteVecOwn]
  ipm enter as [hcap2, hbuf2, hhd2, [_, exists padS, [_, exists capN, exists bufN, [_, _, hbufN_p, hlenN_p, _], _, hctr_p, _], _], hab2]
  ipm exit
  obtain ⟨_, hcsel_madd⟩ := csel_slotIdx_madd (bufPtr := bufPtr) hhd'_lt hidx'_lt_cap hcap_lt63
  prog_enter
  prog_steps_block 7
  have hx8_elem :
      bufPtr +
        (BitVec.ofNat 64 hd' + BitVec.ofNat 64 idx' -
          if (!(BitVec.ofNat 64 cap).ule (BitVec.ofNat 64 hd' + BitVec.ofNat 64 idx')) = true then 0#64
          else BitVec.ofNat 64 cap) * 112#64 = elemPtr := by
    have hule : ∀ a b : BitVec 64, (!b.ule a) = decide (a < b) := by
      intro a b
      rw [BitVec.ule_eq_decide]
      by_cases h : b.toNat ≤ a.toNat
      · simp [h, BitVec.lt_def, Nat.not_lt.mpr h]
      · simp [h, BitVec.lt_def, Nat.lt_of_not_ge h]
    rw [hule]
    rw [show ∀ (b : Bool) (x y : BitVec 64), (if b = true then x else y) = cond b x y by
          intro b x y; cases b <;> rfl]
    exact hcsel_madd
  rw [hx8_elem]
  have hctr_bnd : (elemPtr + 0x30#64).toNat + 4 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 48) (n2 := 4) (by omega)
  prog_steps_block
  have hCall := hCallNki (ab 0 + 76#64) bufN (elemPtr + 0x30#64)
  rw [hctr_max, hnext_len]
  prog_ext_call! hCall => _
  exact pure_sepConj_elim_left False.elim

private theorem sendKeyPanic_clear0 {onExit : ProcessOutcome → Prop}
    {block : BitVec 64 → Nat → SepProp}
    {prog : ProofLib.Core.V5.MidProg} {ext : ProofLib.Arm64.V4.Arm64EnvCtx}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {postK : List ProofLib.V4.Val → SepProp}
    {sretP x0 bufPtr : BitVec 64} {cap hd' : Nat} {e0 : ChainEpoch} {rest : List ChainEpoch}
    {targetLink : ChainEpoch} {abortPre : SepProp}
    (hnext_len : targetLink.send.next.length = 32)
    (hctr_max : targetLink.send.ctr = 0xffffffff#32)
    (hcap_lt63 : cap * 112 < 2 ^ 63) (hbuf_bnd : bufPtr.toNat + cap * 112 ≤ 2 ^ 64)
    (hhd'_lt : hd' < cap) (h1_lt : 1 < (e0 :: rest).length) (hlen' : (e0 :: rest).length ≤ cap)
    (hget1 : (e0 :: rest)[1]? = some targetLink)
    (hProg1 : prog.fns 1 = none)
    (hCallNki : ∀ o n c : BitVec 64, ext.calls 1 2 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 2 4 0
      (fun xs => match xs with
        | [o', n', len', c'] =>
            ⌜o' = o ∧ n' = n ∧ len' = 32#64 ∧ c' = c ∧ c.toNat + 4 ≤ 2 ^ 64⌝ ∗
            ptsToU32 c .full 0xffffffff#32 ∗ abortPre
        | _ => ⌜False⌝)
      (fun _ _ => ⌜False⌝))) :
    (ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full bufPtr ∗
      ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 hd') ∗
      sendKeyRingSlice block bufPtr cap hd' (e0 :: rest) ∗ abortPre) ⊢
      ProofLib.V4.wpBlockTerm
        (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased prog ext { tlsBase := 0#64 }
          fun o _ => onExit o)
        .erased ext { tlsBase := 0#64 } sendKeyPanicL1 ab postK postK (fun o _ => onExit o) 23
        [ProofLib.V4.Val.int .w64 sretP, ProofLib.V4.Val.int .w64 (ab 0 + 112#64),
         ProofLib.V4.Val.int .w64 x0, ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 (e0 :: rest).length)] := by
  cases rest with
  | nil => simp at h1_lt
  | cons e1 rest2 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget1
    subst hget1
    have hstep1 := sendKeyRingSlice_cons (block := block) (bufPtr := bufPtr) (cap := cap) e0 (e1 :: rest2) hhd'_lt hlen'
    let hd1 := if hd' + 1 < cap then hd' + 1 else 0
    have hhd1_eq : hd1 = (if hd' + 1 < cap then hd' + 1 else hd' + 1 - cap) := by
      dsimp only [hd1]; split <;> omega
    have hstep2 := sendKeyRingSlice_cons (block := block) (bufPtr := bufPtr) (cap := cap) (hd := hd1) e1 rest2
      (by dsimp only [hd1]; split <;> omega) (by simp at hlen' ⊢; omega)
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hstep1) ?_)
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hstep2) ?_)
    rw [hhd1_eq]
    let elemPtr0 := bufPtr + BitVec.ofNat 64 (hd' * 112)
    refine Entails.trans (by sep_perm : _ ⊢ ChainEpochOwn block elemPtr0 .full e0 ∗ _) ?_
    conv => lhs; arg 1; simp only [ChainEpochOwn, ChainEpochDirOwn]
    ipm enter as [[_, exists padS, [_, hnext0, _, _, _], _], hrest0]
    ipm exit
    refine Entails.trans (by sep_perm : _ ⊢ SpqrByteVecOwn block elemPtr0 .full e0.send.next ∗ _) ?_
    conv => lhs; arg 1; dsimp only [SpqrByteVecOwn]
    ipm enter as [[exists capN, exists bufN, [_, _, _, hlenN, _]], hrest1]
    ipm exit
    prog_enter
    prog_steps_block 7
    have haddr0 :
        bufPtr +
          (BitVec.ofNat 64 hd' -
            if (!(BitVec.ofNat 64 cap).ule (BitVec.ofNat 64 hd')) = true then 0#64
            else BitVec.ofNat 64 cap) * 112#64 = elemPtr0 := by
      rw [ule_ofNat_false hhd'_lt (by omega)]; simp only [Bool.not_false, ↓reduceIte, BitVec.sub_zero, elemPtr0]
      congr 1; rw [show (112#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, ← BitVec.ofNat_mul]
    rw [haddr0]
    prog_steps_block
    prog_enter; prog_steps_block
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ule_ofNat_false h1_lt (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hD := sendKeyPanic_derive25 (onExit := onExit) (block := block) (prog := prog) (ext := ext)
      (ab := ab) (postK := postK) (sretP := sretP) (x0 := x0) (hd' := hd') (idx' := 1)
      hnext_len hctr_max hcap_lt63 hbuf_bnd hhd'_lt (by omega) hProg1 hCallNki
    dsimp only at hD
    exact Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_elim_left _ _) hD)

private theorem spqrByteVec_to_uninit_bupd {block : BitVec 64 → Nat → SepProp}
    {buf : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hle : bs.length ≤ cap) (hcap : cap < 2 ^ 63) :
    (ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) ⊢
      |==> (ptsToUninit buf cap ∗ block buf cap) := by
  have h1 : ptsTo buf .full bs ⊢ |==> ptsToUninit buf bs.length :=
    AtomSep.spatial_ptsTo_bupd_uninit_0 Entails.rfl rfl rfl
  refine Entails.trans (sepConj_mono_left _ h1)
    (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
  have hsplit : ptsToUninit buf cap =
      (ptsToUninit buf bs.length ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length)) := by
    conv => lhs; rw [show cap = bs.length + (cap - bs.length) by omega]
    exact AtomSep.ptsToUninit_split buf bs.length (cap - bs.length) (by omega)
  rw [hsplit]; sep_perm

private theorem sendKeyPanic_popStep {onExit : ProcessOutcome → Prop}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {prog : ProofLib.Core.V5.MidProg} {ext : ProofLib.Arm64.V4.Arm64EnvCtx}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {postK : List ProofLib.V4.Val → SepProp}
    {sretP x0 bufPtr : BitVec 64} {cap sa rem hd' pa' : Nat}
    {v24 : Option (BitVec 64)} {e0 : ChainEpoch} {rest : List ChainEpoch} {abortPre : SepProp}
    (hcap_lt63 : cap * 112 < 2 ^ 63)
    (hhd'_lt : hd' < cap) (hlen_le : (e0 :: rest).length ≤ cap)
    (hProg0 : prog.fns 0 = none)
    (hCallDealloc : ∀ (ptr : BitVec 64) (req pa'' sa' : Nat), ext.calls 0 1 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 1 3 0
      (fun xs => match xs with
        | [ptr', _, _] =>
            ⌜ptr' = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap pa'' sa'
        | _ => ⌜False⌝)
      (fun _ _ => heap (pa'' + VerifiedLibraries.Mallocng.Pure.freePhysRefund req) sa')))
    (hCont : ∀ (pa4 : Nat) (b4 : BitVec 64),
      let hd1 := if hd' + 1 < cap then hd' + 1 else 0
      (ptsToU64 (ab 0 + 8#64) .full bufPtr ∗ ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 24#64) .full b4 ∗
        ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full bufPtr ∗
        ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 hd1) ∗ ptsToU64 (x0 + 24#64) .full (BitVec.ofNat 64 rest.length) ∗
        sendKeyRingSlice block bufPtr cap hd1 rest ∗ heap pa4 sa ∗ abortPre) ⊢
        ProofLib.V4.wpBlockTerm
          (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased prog ext { tlsBase := 0#64 }
            fun o _ => onExit o)
          .erased ext { tlsBase := 0#64 } sendKeyPanicL1 ab postK postK (fun o _ => onExit o) 8
          [ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 rest.length),
           ProofLib.V4.Val.int .w64 sretP, ProofLib.V4.Val.int .w64 (ab 0 + 112#64),
           ProofLib.V4.Val.int .w64 x0, ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 rest.length),
           ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 (rem + 2)),
           ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 hd1)]) :
    (ptsToU64 (ab 0 + 8#64) .full bufPtr ∗ ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 cap) ∗
      (match v24 with | none => ptsToUninit (ab 0 + 24#64) 8 | some v => ptsToU64 (ab 0 + 24#64) .full v) ∗
      ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full bufPtr ∗
      ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 hd') ∗ ptsToU64 (x0 + 24#64) .full (BitVec.ofNat 64 (e0 :: rest).length) ∗
      sendKeyRingSlice block bufPtr cap hd' (e0 :: rest) ∗ heap pa' sa ∗ abortPre) ⊢
      ProofLib.V4.wpBlockTerm
        (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased prog ext { tlsBase := 0#64 }
          fun o _ => onExit o)
        .erased ext { tlsBase := 0#64 } sendKeyPanicL1 ab postK postK (fun o _ => onExit o) 9
        [ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 (e0 :: rest).length),
         ProofLib.V4.Val.int .w64 sretP, ProofLib.V4.Val.int .w64 (ab 0 + 112#64),
         ProofLib.V4.Val.int .w64 x0, ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 (e0 :: rest).length),
         ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 (rem + 2)),
         ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 hd')] := by
  have hcons := sendKeyRingSlice_cons (block := block) (bufPtr := bufPtr) (cap := cap) e0 rest hhd'_lt hlen_le
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hcons) ?_)
  let elemPtr0 := bufPtr + BitVec.ofNat 64 (hd' * 112)
  let hd1 := if hd' + 1 < cap then hd' + 1 else 0
  refine Entails.trans (by sep_perm : _ ⊢ ChainEpochOwn block elemPtr0 .full e0 ∗ _) ?_
  conv => lhs; arg 1; simp only [ChainEpochOwn, ChainEpochDirOwn, SpqrByteVecOwn]
  ipm enter as [[_, exists padS, [_, exists c1, exists b1, [hp1, hc1, hb1, hl1, hv1],
    exists c2, exists b2, [hp2, hc2, hb2, hl2, hv2], _, _],
    exists padR, [_, exists c3, exists b3, [hp3, hc3, hb3, hl3, hv3],
    exists c4, exists b4, [hp4, hc4, hb4, hl4, hv4], _, _]], hrest_all]
  ipm exit
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜elemPtr0.toNat + 0x18 ≤ 2 ^ 64 ∧ e0.send.next.length ≤ c1 ∧ c1 < 2 ^ 63 ∧ b1 ≠ 0#64 ∧ b1.toNat + c1 ≤ 2 ^ 64⌝ ∗
    ⌜(elemPtr0 + 0x18#64).toNat + 0x18 ≤ 2 ^ 64 ∧ e0.send.prev.data.length ≤ c2 ∧ c2 < 2 ^ 63 ∧ b2 ≠ 0#64 ∧ b2.toNat + c2 ≤ 2 ^ 64⌝ ∗
    ⌜(elemPtr0 + 0x38#64).toNat + 0x18 ≤ 2 ^ 64 ∧ e0.recv.next.length ≤ c3 ∧ c3 < 2 ^ 63 ∧ b3 ≠ 0#64 ∧ b3.toNat + c3 ≤ 2 ^ 64⌝ ∗
    ⌜(elemPtr0 + 0x38#64 + 0x18#64).toNat + 0x18 ≤ 2 ^ 64 ∧ e0.recv.prev.data.length ≤ c4 ∧ c4 < 2 ^ 63 ∧ b4 ≠ 0#64 ∧ b4.toNat + c4 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨_, hle1, hc1_lt, hb1_ne, _⟩ =>
    pure_sepConj_elim_left fun ⟨_, hle2, hc2_lt, hb2_ne, _⟩ =>
    pure_sepConj_elim_left fun ⟨_, hle3, hc3_lt, hb3_ne, _⟩ =>
    pure_sepConj_elim_left fun ⟨_, hle4, hc4_lt, hb4_ne, _⟩ => ?_
  have hlen_nz : (BitVec.ofNat 64 (e0 :: rest).length == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_zero] at h1; simp at h1
  prog_enter; prog_steps_block
  rw [hlen_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_enter; prog_steps_block 5
  have hmul0 : bufPtr + BitVec.ofNat 64 hd' * 112#64 = elemPtr0 := by
    dsimp only [elemPtr0]; congr 1
    rw [show (112#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, ← BitVec.ofNat_mul]
  rw [hmul0]
  prog_steps_block
  have hc1_niche : (BitVec.ofNat 64 c1 + 1#64 == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_zero] at h1
    omega
  rw [hc1_niche]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hlen_sub : BitVec.ofNat 64 (e0 :: rest).length - 1#64 = BitVec.ofNat 64 rest.length := by
    rw [List.length_cons, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ 1#64
  have hhd_next :
      BitVec.ofNat 64 hd' + 1#64 -
        (if (!(BitVec.ofNat 64 cap).ule (BitVec.ofNat 64 hd' + 1#64)) = true then 0#64
         else BitVec.ofNat 64 cap) = BitVec.ofNat 64 hd1 := by
    have hsum : BitVec.ofNat 64 hd' + 1#64 = BitVec.ofNat 64 (hd' + 1) := by
      rw [BitVec.ofNat_add]
    rw [hsum]
    dsimp only [hd1]
    by_cases hlt : hd' + 1 < cap
    · rw [ule_ofNat_false hlt (by omega)]; simp [hlt]
    · have heq : hd' + 1 = cap := by omega
      rw [heq, BitVec.ule_eq_decide]; simp
  rw [hlen_sub, hhd_next]
  have h32 : elemPtr0 + 24#64 + 8#64 = elemPtr0 + 32#64 := by rw [BitVec.add_assoc]; rfl
  have h64 : elemPtr0 + 56#64 + 8#64 = elemPtr0 + 64#64 := by rw [BitVec.add_assoc]; rfl
  have h80 : elemPtr0 + 0x38#64 + 0x18#64 = elemPtr0 + 80#64 := by rw [BitVec.add_assoc]; rfl
  have h88 : elemPtr0 + 80#64 + 8#64 = elemPtr0 + 88#64 := by rw [BitVec.add_assoc]; rfl
  rw [h32, h64, h80, h88]
  let blk (bid : ProofLib.V4.BlockId) (args : List ProofLib.V4.Val) : SepProp :=
    ProofLib.V4.wpBlockTerm
      (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased prog ext { tlsBase := 0#64 } fun o _ => onExit o)
      .erased ext { tlsBase := 0#64 } sendKeyPanicL1 ab postK postK (fun o _ => onExit o) bid args
  have hbase : ∀ pa4,
      (ptsToU64 (x0 + 24#64) .full (BitVec.ofNat 64 rest.length) ∗
        ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 hd1) ∗
        ptsToU64 (ab 0 + 8#64) .full bufPtr ∗ ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 24#64) .full b4 ∗
        ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full bufPtr ∗
        sendKeyRingSlice block bufPtr cap hd1 rest ∗ heap pa4 sa ∗ abortPre) ⊢
      blk 8 [ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 rest.length),
         ProofLib.V4.Val.int .w64 sretP, ProofLib.V4.Val.int .w64 (ab 0 + 112#64),
         ProofLib.V4.Val.int .w64 x0, ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 rest.length),
         ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 (rem + 2)), ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 hd1)] :=
    fun pa4 => Entails.trans (by sep_perm) (hCont pa4 b4)
  have h17 : ∀ pa3,
      (ptsToU64 (x0 + 24#64) .full (BitVec.ofNat 64 rest.length) ∗
        ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 hd1) ∗
        ptsToU64 (ab 0 + 8#64) .full bufPtr ∗ ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 24#64) .full b4 ∗
        ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full bufPtr ∗
        (if c4 = 0 then emp else ptsTo b4 .full e0.recv.prev.data ∗ ptsToUninit (b4 + BitVec.ofNat 64 e0.recv.prev.data.length) (c4 - e0.recv.prev.data.length) ∗ block b4 c4) ∗
        sendKeyRingSlice block bufPtr cap hd1 rest ∗ heap pa3 sa ∗ abortPre) ⊢
      blk 17 [ProofLib.V4.Val.int .w64 sretP, ProofLib.V4.Val.int .w64 (ab 0 + 112#64),
         ProofLib.V4.Val.int .w64 x0, ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 rest.length),
         ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 (rem + 2)), ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 hd1),
         ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 c4)] := by
    intro pa3
    dsimp only [blk]; prog_enter; prog_steps_block
    by_cases hc4z : c4 = 0
    · subst hc4z; rw [show (BitVec.ofNat 64 0 == 0#64) = true by decide]; simp only [↓reduceIte]
      prog_enter; prog_steps_block
      exact Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_elim_left _ _) (hbase pa3))
    · rw [show (BitVec.ofNat 64 c4 == 0#64) = false by
        rw [beq_eq_false_iff_ne]; intro h
        have h1 := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_zero] at h1; exact hc4z h1]
      simp only [Bool.false_eq_true, ↓reduceIte, hc4z]
      prog_enter; prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo b4 .full e0.recv.prev.data ∗ ptsToUninit (b4 + BitVec.ofNat 64 e0.recv.prev.data.length) (c4 - e0.recv.prev.data.length) ∗ block b4 c4) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (spqrByteVec_to_uninit_bupd hle4 hc4_lt)) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
      refine Entails.trans (AtomSep.bupd_mono ?_)
        (ProofLib.Arm64.V5.instElimBupdArm64WpOpsProgCall ..).elim_bupd
      have hCall := hCallDealloc b4 c4 pa3 sa
      prog_ext_call! hCall => _
      prog_steps_block
      exact Entails.trans (by sep_perm) (hbase (pa3 + VerifiedLibraries.Mallocng.Pure.freePhysRefund c4))
  have h15 : ∀ pa2,
      (ptsToU64 (x0 + 24#64) .full (BitVec.ofNat 64 rest.length) ∗
        ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 hd1) ∗
        ptsToU64 (ab 0 + 8#64) .full bufPtr ∗ ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 24#64) .full b4 ∗
        ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full bufPtr ∗
        (if c3 = 0 then emp else ptsTo b3 .full e0.recv.next ∗ ptsToUninit (b3 + BitVec.ofNat 64 e0.recv.next.length) (c3 - e0.recv.next.length) ∗ block b3 c3) ∗
        (if c4 = 0 then emp else ptsTo b4 .full e0.recv.prev.data ∗ ptsToUninit (b4 + BitVec.ofNat 64 e0.recv.prev.data.length) (c4 - e0.recv.prev.data.length) ∗ block b4 c4) ∗
        sendKeyRingSlice block bufPtr cap hd1 rest ∗ heap pa2 sa ∗ abortPre) ⊢
      blk 15 [ProofLib.V4.Val.int .w64 sretP, ProofLib.V4.Val.int .w64 (ab 0 + 112#64),
         ProofLib.V4.Val.int .w64 x0, ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 rest.length),
         ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 (rem + 2)), ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 hd1),
         ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 c4), ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 c3),
         ProofLib.V4.Val.int .w64 b3] := by
    intro pa2
    dsimp only [blk]; prog_enter; prog_steps_block
    by_cases hc3z : c3 = 0
    · subst hc3z; rw [show (BitVec.ofNat 64 0 == 0#64) = true by decide]; simp only [↓reduceIte]
      exact Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_elim_left _ _) (h17 pa2))
    · rw [show (BitVec.ofNat 64 c3 == 0#64) = false by
        rw [beq_eq_false_iff_ne]; intro h
        have h1 := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_zero] at h1; exact hc3z h1]
      simp only [Bool.false_eq_true, ↓reduceIte, hc3z]
      prog_enter; prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo b3 .full e0.recv.next ∗ ptsToUninit (b3 + BitVec.ofNat 64 e0.recv.next.length) (c3 - e0.recv.next.length) ∗ block b3 c3) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (spqrByteVec_to_uninit_bupd hle3 hc3_lt)) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
      refine Entails.trans (AtomSep.bupd_mono ?_)
        (ProofLib.Arm64.V5.instElimBupdArm64WpOpsProgCall ..).elim_bupd
      have hCall := hCallDealloc b3 c3 pa2 sa
      prog_ext_call! hCall => _
      exact Entails.trans (by sep_perm) (h17 (pa2 + VerifiedLibraries.Mallocng.Pure.freePhysRefund c3))
  have h13 : ∀ pa1,
      (ptsToU64 (x0 + 24#64) .full (BitVec.ofNat 64 rest.length) ∗
        ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 hd1) ∗
        ptsToU64 (ab 0 + 8#64) .full bufPtr ∗ ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 24#64) .full b4 ∗
        ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full bufPtr ∗
        (if c2 = 0 then emp else ptsTo b2 .full e0.send.prev.data ∗ ptsToUninit (b2 + BitVec.ofNat 64 e0.send.prev.data.length) (c2 - e0.send.prev.data.length) ∗ block b2 c2) ∗
        (if c3 = 0 then emp else ptsTo b3 .full e0.recv.next ∗ ptsToUninit (b3 + BitVec.ofNat 64 e0.recv.next.length) (c3 - e0.recv.next.length) ∗ block b3 c3) ∗
        (if c4 = 0 then emp else ptsTo b4 .full e0.recv.prev.data ∗ ptsToUninit (b4 + BitVec.ofNat 64 e0.recv.prev.data.length) (c4 - e0.recv.prev.data.length) ∗ block b4 c4) ∗
        sendKeyRingSlice block bufPtr cap hd1 rest ∗ heap pa1 sa ∗ abortPre) ⊢
      blk 13 [ProofLib.V4.Val.int .w64 sretP, ProofLib.V4.Val.int .w64 (ab 0 + 112#64),
         ProofLib.V4.Val.int .w64 x0, ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 rest.length),
         ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 (rem + 2)), ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 hd1),
         ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 c4), ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 c3),
         ProofLib.V4.Val.int .w64 b3, ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 c2),
         ProofLib.V4.Val.int .w64 b2] := by
    intro pa1
    dsimp only [blk]; prog_enter; prog_steps_block
    by_cases hc2z : c2 = 0
    · subst hc2z; rw [show (BitVec.ofNat 64 0 == 0#64) = true by decide]; simp only [↓reduceIte]
      exact Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_elim_left _ _) (h15 pa1))
    · rw [show (BitVec.ofNat 64 c2 == 0#64) = false by
        rw [beq_eq_false_iff_ne]; intro h
        have h1 := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_zero] at h1; exact hc2z h1]
      simp only [Bool.false_eq_true, ↓reduceIte, hc2z]
      prog_enter; prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo b2 .full e0.send.prev.data ∗ ptsToUninit (b2 + BitVec.ofNat 64 e0.send.prev.data.length) (c2 - e0.send.prev.data.length) ∗ block b2 c2) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (spqrByteVec_to_uninit_bupd hle2 hc2_lt)) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
      refine Entails.trans (AtomSep.bupd_mono ?_)
        (ProofLib.Arm64.V5.instElimBupdArm64WpOpsProgCall ..).elim_bupd
      have hCall := hCallDealloc b2 c2 pa1 sa
      prog_ext_call! hCall => _
      exact Entails.trans (by sep_perm) (h15 (pa1 + VerifiedLibraries.Mallocng.Pure.freePhysRefund c2))
  have h11_step :
      (ptsToU64 (x0 + 24#64) .full (BitVec.ofNat 64 rest.length) ∗
        ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 hd1) ∗
        ptsToU64 (ab 0 + 8#64) .full bufPtr ∗ ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 24#64) .full b4 ∗
        ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full bufPtr ∗
        ptsToU64 (elemPtr0 + 8#64) .full b1 ∗
        (if c1 = 0 then emp else ptsTo b1 .full e0.send.next ∗ ptsToUninit (b1 + BitVec.ofNat 64 e0.send.next.length) (c1 - e0.send.next.length) ∗ block b1 c1) ∗
        (if c2 = 0 then emp else ptsTo b2 .full e0.send.prev.data ∗ ptsToUninit (b2 + BitVec.ofNat 64 e0.send.prev.data.length) (c2 - e0.send.prev.data.length) ∗ block b2 c2) ∗
        (if c3 = 0 then emp else ptsTo b3 .full e0.recv.next ∗ ptsToUninit (b3 + BitVec.ofNat 64 e0.recv.next.length) (c3 - e0.recv.next.length) ∗ block b3 c3) ∗
        (if c4 = 0 then emp else ptsTo b4 .full e0.recv.prev.data ∗ ptsToUninit (b4 + BitVec.ofNat 64 e0.recv.prev.data.length) (c4 - e0.recv.prev.data.length) ∗ block b4 c4) ∗
        sendKeyRingSlice block bufPtr cap hd1 rest ∗ heap pa' sa ∗ abortPre) ⊢
      (if (BitVec.ofNat 64 c1 == 0#64) = true then
        blk 13 [ProofLib.V4.Val.int .w64 sretP, ProofLib.V4.Val.int .w64 (ab 0 + 112#64),
           ProofLib.V4.Val.int .w64 x0, ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 rest.length),
           ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 (rem + 2)), ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 hd1),
           ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 c4), ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 c3),
           ProofLib.V4.Val.int .w64 b3, ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 c2),
           ProofLib.V4.Val.int .w64 b2]
      else
        blk 12 [ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 c1), ProofLib.V4.Val.int .w64 elemPtr0,
           ProofLib.V4.Val.int .w64 sretP, ProofLib.V4.Val.int .w64 (ab 0 + 112#64),
           ProofLib.V4.Val.int .w64 x0, ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 rest.length),
           ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 (rem + 2)), ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 hd1),
           ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 c4), ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 c3),
           ProofLib.V4.Val.int .w64 b3, ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 c2),
           ProofLib.V4.Val.int .w64 b2]) := by
    by_cases hc1z : c1 = 0
    · subst hc1z
      rw [show (BitVec.ofNat 64 0 == 0#64) = true by decide]; simp only [↓reduceIte]
      exact Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_elim_left _ _) (h13 pa'))
    · rw [show (BitVec.ofNat 64 c1 == 0#64) = false by
        rw [beq_eq_false_iff_ne]; intro h
        have h1 := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_zero] at h1; exact hc1z h1]
      simp only [Bool.false_eq_true, ↓reduceIte, hc1z]
      dsimp only [blk]; prog_enter; prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo b1 .full e0.send.next ∗ ptsToUninit (b1 + BitVec.ofNat 64 e0.send.next.length) (c1 - e0.send.next.length) ∗ block b1 c1) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (spqrByteVec_to_uninit_bupd hle1 hc1_lt)) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
      refine Entails.trans (AtomSep.bupd_mono ?_)
        (ProofLib.Arm64.V5.instElimBupdArm64WpOpsProgCall ..).elim_bupd
      have hCall := hCallDealloc b1 c1 pa' sa
      prog_ext_call! hCall => _
      exact Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_elim_left _ _)
        (h13 (pa' + VerifiedLibraries.Mallocng.Pure.freePhysRefund c1)))
  cases v24 <;>
    (dsimp only; prog_enter; prog_steps_block
     exact Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_elim_left _ _) h11_step))

private theorem sendKeyPanic_popLoop {onExit : ProcessOutcome → Prop}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {prog : ProofLib.Core.V5.MidProg} {ext : ProofLib.Arm64.V4.Arm64EnvCtx}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {postK : List ProofLib.V4.Val → SepProp}
    {sretP x0 bufPtr : BitVec 64} {cap sa : Nat}
    {targetLink : ChainEpoch} {abortPre : SepProp}
    (hnext_len : targetLink.send.next.length = 32)
    (hctr_max : targetLink.send.ctr = 0xffffffff#32)
    (hcap_lt63 : cap * 112 < 2 ^ 63) (hbuf_bnd : bufPtr.toNat + cap * 112 ≤ 2 ^ 64)
    (hProg0 : prog.fns 0 = none) (hProg1 : prog.fns 1 = none)
    (hCallDealloc : ∀ (ptr : BitVec 64) (req pa' sa' : Nat), ext.calls 0 1 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 1 3 0
      (fun xs => match xs with
        | [ptr', _, _] =>
            ⌜ptr' = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap pa' sa'
        | _ => ⌜False⌝)
      (fun _ _ => heap (pa' + VerifiedLibraries.Mallocng.Pure.freePhysRefund req) sa')))
    (hCallNki : ∀ o n c : BitVec 64, ext.calls 1 2 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 2 4 0
      (fun xs => match xs with
        | [o', n', len', c'] =>
            ⌜o' = o ∧ n' = n ∧ len' = 32#64 ∧ c' = c ∧ c.toNat + 4 ≤ 2 ^ 64⌝ ∗
            ptsToU32 c .full 0xffffffff#32 ∗ abortPre
        | _ => ⌜False⌝)
      (fun _ _ => ⌜False⌝))) :
    ∀ (rem : Nat) (hd' pa' : Nat) (v24 : Option (BitVec 64)) (ls : List ChainEpoch),
      hd' < cap → rem + 2 < ls.length → ls.length ≤ cap → ls[rem + 2]? = some targetLink →
      (ptsToU64 (ab 0 + 8#64) .full bufPtr ∗ ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 cap) ∗
        (match v24 with | none => ptsToUninit (ab 0 + 24#64) 8 | some v => ptsToU64 (ab 0 + 24#64) .full v) ∗
        ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full bufPtr ∗
        ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 hd') ∗ ptsToU64 (x0 + 24#64) .full (BitVec.ofNat 64 ls.length) ∗
        sendKeyRingSlice block bufPtr cap hd' ls ∗ heap pa' sa ∗ abortPre) ⊢
        ProofLib.V4.wpBlockTerm
          (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased prog ext { tlsBase := 0#64 }
            fun o _ => onExit o)
          .erased ext { tlsBase := 0#64 } sendKeyPanicL1 ab postK postK (fun o _ => onExit o) 9
          [ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 ls.length),
           ProofLib.V4.Val.int .w64 sretP, ProofLib.V4.Val.int .w64 (ab 0 + 112#64),
           ProofLib.V4.Val.int .w64 x0, ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 ls.length),
           ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 (rem + 2)),
           ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 hd')] := by
  intro rem
  induction rem with
  | zero =>
    intro hd' pa' v24 ls hhd'_lt hrem_lt hlen_le hget
    cases ls with
    | nil => simp at hrem_lt
    | cons e0 rest =>
      refine sendKeyPanic_popStep hcap_lt63 hhd'_lt hlen_le hProg0 hCallDealloc fun pa4 b4 => ?_
      dsimp only
      prog_enter; prog_steps_block
      prog_enter; prog_steps_block
      cases rest with
      | nil => simp at hrem_lt
      | cons e1 rest2 =>
        have hhd1_lt : (if hd' + 1 < cap then hd' + 1 else 0) < cap := by split <;> omega
        have hlen1_le : (e1 :: rest2).length ≤ cap := by simp at hlen_le ⊢; omega
        have h1_lt : 1 < (e1 :: rest2).length := by simp at hrem_lt ⊢; omega
        have hget1 : (e1 :: rest2)[1]? = some targetLink := by simpa using hget
        rw [show (BitVec.ofNat 64 (e1 :: rest2).length == 0#64) = false by
          rw [beq_eq_false_iff_ne]; intro h
          have h1 := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_zero] at h1; simp at h1]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hC := sendKeyPanic_clear0 (onExit := onExit) (block := block) (prog := prog) (ext := ext)
          (ab := ab) (postK := postK) (sretP := sretP) (x0 := x0)
          hnext_len hctr_max hcap_lt63 hbuf_bnd hhd1_lt h1_lt hlen1_le hget1 hProg1 hCallNki
        exact Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_elim_left _ _) hC)
  | succ rem ih =>
    intro hd' pa' v24 ls hhd'_lt hrem_lt hlen_le hget
    cases ls with
    | nil => simp at hrem_lt
    | cons e0 rest =>
      refine sendKeyPanic_popStep hcap_lt63 hhd'_lt hlen_le hProg0 hCallDealloc fun pa4 b4 => ?_
      dsimp only
      prog_enter; prog_steps_block
      have hsub1 : BitVec.ofNat 64 (rem + 1 + 2) - 1#64 = BitVec.ofNat 64 (rem + 2) := by
        rw [show rem + 1 + 2 = (rem + 2) + 1 by omega, BitVec.ofNat_add]
        exact BitVec.add_sub_cancel _ 1#64
      have hsub2 : BitVec.ofNat 64 (rem + 1 + 2) - 2#64 = BitVec.ofNat 64 (rem + 1) := by
        rw [show rem + 1 + 2 = (rem + 1) + 2 by omega, BitVec.ofNat_add]
        exact BitVec.add_sub_cancel _ 2#64
      have hcond_f :
          (!((1#64).ule (BitVec.ofNat 64 (rem + 1 + 2) - 1#64) &&
            !(BitVec.ofNat 64 (rem + 1 + 2) - 2#64 == 0#64))) = false := by
        rw [hsub1, hsub2, BitVec.ule_eq_decide]
        have hule1 : decide ((1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 (rem + 2)).toNat) = true := by
          rw [decide_eq_true_eq, show (1#64 : BitVec 64).toNat = 1 from rfl,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        have hnz : (BitVec.ofNat 64 (rem + 1) == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro h
          have h1 := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_zero] at h1; omega
        rw [hule1, hnz]; rfl
      rw [hcond_f, hsub1]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hhd1_lt : (if hd' + 1 < cap then hd' + 1 else 0) < cap := by split <;> omega
      have hrem1_lt : rem + 2 < rest.length := by simp at hrem_lt; omega
      have hlen1_le : rest.length ≤ cap := by simp at hlen_le; omega
      have hget1 : rest[rem + 2]? = some targetLink := by simpa using hget
      exact ih (if hd' + 1 < cap then hd' + 1 else 0) pa4 (some b4) rest hhd1_lt hrem1_lt hlen1_le hget1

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
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5 in
  open GeneratedLean.VDec.SpqrV5ChainSendKeyDecomp (spqrChainSendKey_ccTable
    spqrChainSendKey_cc spqrChainSendKey_hints) in
  rw [hpl.sym_chain_send_key]
  have hcode : ctx ⊢ CodeAtomLoaded chainSendKeyAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hven : ctx ⊢ AtomLiveVeneersLoaded chainSendKeyAtom sendKeyPanicHints pl :=
    Entails.trans (by sep_cancel) (atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => by
      rcases spqrChainSendKey_live_relocs r hr hkind hlive with h | h | h | h | h | h | h <;> rw [h]
      · exact hpl.ven_send_dealloc1
      · exact hpl.ven_send_dealloc2
      · exact hpl.ven_send_dealloc3
      · exact hpl.ven_send_dealloc4
      · exact hpl.ven_send_nki
      · exact hpl.ven_send_shim
      · exact hpl.ven_send_alloc)
  let maxCS := Nat.max (176 + PANIC_HOOK_STACK) freeStackNeed
  have hstk0 : 208 + maxCS ≤ stackNeed := by
    have hstack' : max (384 + PANIC_HOOK_STACK) (208 + freeStackNeed) ≤ stackNeed := hstack
    change 208 + max (176 + PANIC_HOOK_STACK) freeStackNeed ≤ stackNeed; omega
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr rustDeallocSym
    | 1 => pl.atomAddr LibsignalBinary.Generated.Spqr.rNvMs5_NtCs9vWyNfiRYgx_4spqr5chainNtB5_19ChainEpochDirection17next_key_internalAtomId
    | 2 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"
    | 3 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"
    | 4 => pl.atomAddr LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_168AtomId
    | 5 => pl.atomAddr LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_170AtomId
    | 6 => pl.symAddr "_RNvNtCs2kXltWtc1W_4core6option13expect_failed"
    | 7 => pl.atomAddr LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_171AtomId
    | 8 => pl.atomAddr chainSendKeyAtom.id
    | _ => 0#64
  let stackOf : SymId → Nat
    | 0 => freeStackNeed
    | 1 => 176 + PANIC_HOOK_STACK
    | 8 => 208 + maxCS
    | _ => 0
  let ext0 := Arm64EnvCtx.empty symAddr spqrChainSendKey_ccTable
  let ext1 := ext0.withCallFam 0 1 fun p : BitVec 64 × Nat × Nat × Nat =>
    mkV4GprSpec 1 3 0
      (fun xs => match xs with
        | [ptr, _, _] =>
            ⌜ptr = p.1 ∧ p.1 ≠ 0#64⌝ ∗ ptsToUninit p.1 p.2.1 ∗ m.Block p.1 p.2.1 ∗ m.Heap p.2.2.1 p.2.2.2
        | _ => ⌜False⌝)
      (fun _ _ => m.Heap (p.2.2.1 + VerifiedLibraries.Mallocng.Pure.freePhysRefund p.2.1) p.2.2.2)
  let ext := ext1.withCallFam 1 2 fun p : BitVec 64 × BitVec 64 × BitVec 64 =>
    mkV4GprSpec 2 4 0
      (fun xs => match xs with
        | [o, n, len, c] =>
            ⌜o = p.1 ∧ n = p.2.1 ∧ len = 32#64 ∧ c = p.2.2 ∧ p.2.2.toNat + 4 ≤ 2 ^ 64⌝ ∗
            ptsToU32 p.2.2 .full 0xffffffff#32 ∗ abortPre
        | _ => ⌜False⌝)
      (fun _ _ => ⌜False⌝)
  have hExtSym : ext.symAddr = symAddr := rfl
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr (arm64ExtSound_empty symAddr spqrChainSendKey_ccTable stackOf)
      rfl (fun _ => Nat.le_refl _)
      (fun p rb => by dsimp only [freeBlockBudgetSpec, aapcs64GprVals]; exact Entails.rfl)
      (fun _ _ _ => Entails.rfl)
      (fun p => hdealloc p.1 p.2.1 p.2.2.1 p.2.2.2)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr hExt1 rfl (fun _ => Nat.le_refl _)
      (fun p rb => by dsimp only [nextKeyInternalPanicSpec, aapcs64GprVals]; exact Entails.rfl)
      (fun _ _ _ => Entails.rfl)
      (fun p => next_key_internal_panic_loc_ok p.1 p.2.1 p.2.2 .full abortPre (176 + PANIC_HOOK_STACK)
        (Nat.le_refl _) hpl_spqr hctx hro hp)
  let prog := MidProg.add MidProg.empty 8
    { fn := sendKeyPanicL1, cc := 0,
      abPred := FrameChunksAbLayout sendKeyPanicHints.frameSize sendKeyPanicHints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv :=
    (arm64ProgLinked_empty hExt).add rfl fun envCtx hSym _ _ hCalls => by
      have hLower := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
        onExit chainSendKeyAtom pl ctx spqrChainSendKey_ccTable spqrChainSendKey_cc
        sendKeyPanicHints sendKeyPanicL1 envCtx maxCS (fun d => stackOf d.sym)
        rfl (fun _ h => h) sendKeyPanic_no_tls hcode hven sendKeyPanic_atom_ok
        (by intro d hd; simp only [sendKeyPanicHints, spqrChainSendKey_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl
            · exact Nat.le_max_right _ _
            · exact Nat.le_max_left _ _
            · exact Nat.zero_le _
            · exact Nat.zero_le _
            · exact Nat.zero_le _)
        (by intro d cCc sig sp hd hLk hSig hCall
            simp only [sendKeyPanicHints, spqrChainSendKey_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            have hFn : ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (symAddr d.sym) (V4CallSpec.toCallSpec sig sp) := by
              rw [← hExtSym]
              exact hCalls d.sym d.ccId cCc sig sp hLk
                (by rcases hd with rfl | rfl | rfl | rfl | rfl <;> exact hSig) hCall
            rcases hd with rfl | rfl | rfl | rfl | rfl <;>
              exact ⟨rfl, by simpa [symAddr, LinkPlacement.resolveTarget, rustDeallocSym] using hFn⟩)
        (hSyms := by
            intro d hd; simp only [sendKeyPanicHints, spqrChainSendKey_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl <;>
              (rw [hSym, hExtSym]; simp [LinkPlacement.resolveTarget, symAddr]))
      rw [hExtSym]; exact hLower
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun sp xs =>
    match xs with
    | [x0, x1] =>
        ⌜x0 = selfPtr ∧ x1 = ep ∧ sp = sretPtr ∧
          Chain.sendKey (spqrHkdfWith F) ch ep = .error (.panic .ctrOverflow) ∧
          selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
          sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x28 ≤ 2 ^ 64 ∧ pn ≤ pa ∧ sln ≤ sa⌝ ∗
        ptsToUninit sretPtr 0x28 ∗ ChainOwn m.Block selfPtr .full ch ∗ m.Heap pa sa ∗ abortPre
    | _ => ⌜False⌝
  have hRes := abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := 8) (ccId := 0) (nArgs := 2)
    (abiSpec := chainSendKeyPanicSpec F m.Heap m.Block selfPtr sretPtr ch ep .ctrOverflow
      abortPre pa sa pn sln stackNeed)
    hLinked rfl hstk0 preFn (fun _ _ => ⌜False⌝)
    (fun rb => by dsimp only [chainSendKeyPanicSpec, preFn, aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun sretP xs hLen => by
      match xs with
      | [x0, x1] =>
          dsimp only [preFn]
          refine Entails.trans (by sep_perm : _ ⊢ ⌜x0 = selfPtr ∧ x1 = ep ∧ sretP = sretPtr ∧
            Chain.sendKey (spqrHkdfWith F) ch ep = .error (.panic .ctrOverflow) ∧
            selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
            sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x28 ≤ 2 ^ 64 ∧ pn ≤ pa ∧ sln ≤ sa⌝ ∗ _) ?_
          refine pure_sepConj_elim_left fun ⟨hx0, hx1, hsret, hsk, hself_al, hself_bnd, hsret_al, hsret_bnd, _, _⟩ => ?_
          subst hx0; subst hx1; subst hsret
          obtain ⟨hnlt_send, idx0, targetLink, hidx0_ok, hget0, hnext_len, hctr_max⟩ :=
            sendKey_panic_ctrOverflow_extract hsk
          simp only [ChainOwn, vecDequeChainEpochOwn_eq_exists_cap, vecDequeWithCap_eq_exists_at, VecDequeAt]
          ipm enter as [hctx0, _, hsretU, exists padSelf, [_, exists cap, exists head, exists bufPtr, [hvdP, hcap0, hbuf0, hhd0_m, hlen0_m, hbody0], hnextR, hcur, hsend, hmj, hmoo, hdir, hpad], hheap, habort]
          ipm exit
          refine Entails.trans (by sep_perm : _ ⊢
            ⌜x0.toNat + 32 ≤ 2 ^ 64 ∧ ch.links.length ≤ cap ∧ cap * 112 < 2 ^ 63 ∧
              (cap = 0 → head = 0) ∧ (0 < cap → head < cap) ∧ bufPtr ≠ 0#64 ∧
              bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 112 ≤ 2 ^ 64⌝ ∗ _) ?_
          refine pure_sepConj_elim_left fun ⟨hhdr_bnd, hlen_le, hcap_lt63, hhd0, hhd_pos, hbuf_ne, hbuf_al, hbuf_bnd⟩ => ?_
          have hgt_cur : ¬ (ch.currentEpoch < x1) := by
            intro hgt; unfold Chain.epochIdx at hidx0_ok
            simp [show x1 > ch.currentEpoch from hgt] at hidx0_ok
          have hle_cur : x1 ≤ ch.currentEpoch := by bv_omega
          let back := (ch.currentEpoch - x1).toNat
          have hback_lt : back < ch.links.length ∧ idx0 = ch.links.length - 1 - back := by
            unfold Chain.epochIdx at hidx0_ok; dsimp only [GT.gt, GE.ge] at hidx0_ok
            simp only [hgt_cur, ↓reduceIte] at hidx0_ok
            split at hidx0_ok <;> [cases hidx0_ok; (cases hidx0_ok; rename_i hbg; exact ⟨by dsimp only [back]; omega, rfl⟩)]
          rcases hback_lt with ⟨hback_lt, hidx0_def⟩
          have hidx0_lt : idx0 < ch.links.length := by omega
          have hle_send : ch.sendEpoch ≤ x1 := by bv_omega
          have hnot_le_back : ¬ BitVec.ofNat 64 ch.links.length ≤ ch.currentEpoch - x1 := by
            rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          prog_inline
          intro ab _
          let postK : List Val → SepProp := fun rets =>
            |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep sendKeyPanicL1.allocas ab ∗
              matchGprList 0 rets fun _ => ⌜False⌝)
          let blk (bid : BlockId) (args : List Val) : SepProp :=
            wpBlockTerm (progArch arm64V4Arch .erased prog ext { tlsBase := 0#64 } fun o _ => onExit o)
              .erased ext { tlsBase := 0#64 } sendKeyPanicL1 ab postK postK (fun o _ => onExit o) bid args
          have hCallNkiAll : ∀ o n c : BitVec 64, ext.calls 1 2 (mkV4GprSpec 2 4 0
              (fun xs => match xs with
                | [o', n', len', c'] =>
                    ⌜o' = o ∧ n' = n ∧ len' = 32#64 ∧ c' = c ∧ c.toNat + 4 ≤ 2 ^ 64⌝ ∗
                    ptsToU32 c .full 0xffffffff#32 ∗ abortPre
                | _ => ⌜False⌝)
              (fun _ _ => ⌜False⌝)) := fun o n c => Or.inl ⟨rfl, rfl, (o, n, c), rfl⟩
          have hDerive25_vd : ∀ (hd' idx' : Nat) (links' : List ChainEpoch),
              idx' < links'.length → links'[idx']? = some targetLink →
              (VecDequeAt m.Block x0 bufPtr cap hd' links' ∗ abortPre) ⊢
                blk 25 [Val.int .w64 sretP, Val.int .w64 (ab 0 + 112#64), Val.int .w64 x0,
                  Val.int .w64 (BitVec.ofNat 64 idx')] := by
            intro hd' idx' links' hidx'_lt hget'
            unfold VecDequeAt
            ipm enter as [[hvdP', hcap', hbuf', hhd', hlen', hbody'], hab']
            ipm exit
            refine Entails.trans (by sep_perm : _ ⊢
              ⌜x0.toNat + 32 ≤ 2 ^ 64 ∧ links'.length ≤ cap ∧ cap * 112 < 2 ^ 63 ∧
                (cap = 0 → hd' = 0) ∧ (0 < cap → hd' < cap) ∧ bufPtr ≠ 0#64 ∧
                bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 112 ≤ 2 ^ 64⌝ ∗ _) ?_
            refine pure_sepConj_elim_left fun ⟨hhdr', hlen_le', hcap_lt63', _, hhd_pos', hbuf_ne', hbuf_al', hbuf_bnd'⟩ => ?_
            have hhd'_lt : hd' < cap := hhd_pos' (by omega)
            have hidx'_lt_cap : idx' < cap := Nat.lt_of_lt_of_le hidx'_lt hlen_le'
            obtain ⟨_, _, hex_focus, _⟩ :=
              vecDequeAt_focus_nth m.Block x0 bufPtr cap hd' idx' links'
                hhdr' hlen_le' hcap_lt63' hhd'_lt hbuf_ne' hbuf_al' hbuf_bnd' hget'
            refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hex_focus) ?_)
            have hD := sendKeyPanic_derive25 (onExit := onExit) (block := m.Block) (prog := prog) (ext := ext)
              (ab := ab) (postK := postK) (sretP := sretP) (x0 := x0)
              hnext_len hctr_max hcap_lt63 hbuf_bnd hhd'_lt hidx'_lt_cap rfl hCallNkiAll
            dsimp only at hD
            exact Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_elim_left _ _) hD)
          have hDerive : ∀ (hd' idx' : Nat) (links' : List ChainEpoch),
              idx' < links'.length → links'.length ≤ cap → links'[idx']? = some targetLink →
              (VecDequeAt m.Block x0 bufPtr cap hd' links' ∗ abortPre) ⊢
                blk 24 [Val.int .w64 sretP, Val.int .w64 (ab 0 + 112#64), Val.int .w64 x0,
                  Val.int .w64 (BitVec.ofNat 64 links'.length), Val.int .w64 (BitVec.ofNat 64 idx')] := by
            intro hd' idx' links' hidx'_lt hlen_le' hget'
            dsimp only [blk]; prog_enter; prog_steps_block
            rw [ule_ofNat_false hidx'_lt (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
            exact hDerive25_vd hd' idx' links' hidx'_lt hget'
          have hvd0 :
              (ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full bufPtr ∗
                ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 head) ∗
                ptsToU64 (x0 + 24#64) .full (BitVec.ofNat 64 ch.links.length) ∗
                (if cap = 0 then emp
                 else if head + ch.links.length ≤ cap then
                   ChainEpochSliceOwn m.Block (bufPtr + BitVec.ofNat 64 (head * 112)) .full ch.links ∗
                   (if True then
                      ptsToUninit bufPtr (head * 112) ∗
                      ptsToUninit (bufPtr + BitVec.ofNat 64 ((head + ch.links.length) * 112))
                        ((cap - (head + ch.links.length)) * 112) ∗ m.Block bufPtr (cap * 112)
                    else emp)
                 else
                   ChainEpochSliceOwn m.Block (bufPtr + BitVec.ofNat 64 (head * 112)) .full (ch.links.take (cap - head)) ∗
                   ChainEpochSliceOwn m.Block bufPtr .full (ch.links.drop (cap - head)) ∗
                   (if True then
                      ptsToUninit (bufPtr + BitVec.ofNat 64 ((ch.links.length - (cap - head)) * 112))
                        ((head - (ch.links.length - (cap - head))) * 112) ∗ m.Block bufPtr (cap * 112)
                    else emp))) ⊢ VecDequeAt m.Block x0 bufPtr cap head ch.links := by
            unfold VecDequeAt
            exact pure_sepConj_intro_left ⟨hhdr_bnd, hlen_le, hcap_lt63, hhd0, hhd_pos, hbuf_ne, hbuf_al, hbuf_bnd⟩
              (by simp only [↓reduceIte]; exact Entails.rfl)
          prog_enter; prog_steps_block
          prog_branch
          prog_enter; prog_steps_block
          prog_branch
          prog_enter; prog_steps_block
          prog_branch
          prog_enter; prog_steps_block
          rw [mvn_add_epochIdx hle_cur hback_lt (by omega), ← hidx0_def]
          by_cases heq_send : ch.sendEpoch = x1
          · rw [show (ch.sendEpoch - x1 == 0#64) = true by simp [heq_send]]
            dsimp only [↓reduceIte]
            exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hvd0))
              (Entails.trans (AtomSep.sepConj_elim_left _ _) (hDerive head idx0 ch.links hidx0_lt hlen_le hget0)))
          · rw [show (ch.sendEpoch - x1 == 0#64) = false by
              rw [beq_eq_false_iff_ne]; intro h
              have h1 := congrArg (· + x1) h
              rw [BitVec.sub_add_cancel, BitVec.zero_add] at h1; exact heq_send h1]
            simp only [Bool.false_eq_true, ↓reduceIte]
            prog_enter; prog_steps_block
            refine Entails.trans (by sep_perm : _ ⊢
                (_ ∗ m.Heap pa sa ∗ abortPre ∗ midAllocaRes AtomSep.IPM.instIpmLogicAtomSep sendKeyPanicL1.allocas ab) ∗ _)
              (Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hvd0))
                (Entails.trans (AtomSep.sepConj_elim_left _ _) ?_))
            have hule2 : (!(2#64).ule (BitVec.ofNat 64 idx0)) = decide (idx0 < 2) := by
              rw [BitVec.ule_eq_decide]
              have hmod : (BitVec.ofNat 64 idx0).toNat = idx0 := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              rw [hmod]
              by_cases h : idx0 < 2
              · simp [h, show ¬ (2 ≤ idx0) by omega]
              · simp [h, show 2 ≤ idx0 by omega]
            rw [hule2]
            by_cases hlt2 : idx0 < 2
            · simp only [hlt2, decide_true, ↓reduceIte]
              prog_enter; prog_steps_block
              by_cases hidx0_z : idx0 = 0
              · subst hidx0_z
                rw [show (BitVec.ofNat 64 0 != 0#64) = false by decide]
                simp only [Bool.false_eq_true, ↓reduceIte]
                prog_enter; prog_steps_block
                rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, ule_ofNat_false hidx0_lt (by omega)]
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_elim_left _ _)
                  (hDerive25_vd head 0 ch.links hidx0_lt hget0))
              · have hidx0_1 : idx0 = 1 := by omega
                subst hidx0_1
                rw [show (BitVec.ofNat 64 1 != 0#64) = true by decide]
                simp only [↓reduceIte]
                cases hch_links : ch.links with
                | nil => rw [hch_links] at hidx0_lt; simp at hidx0_lt
                | cons e0 rest =>
                  rw [hch_links] at hidx0_lt hlen_le hget0
                  have hhd_lt : head < cap := hhd_pos (by simp at hlen_le; omega)
                  have hcap_nz : cap ≠ 0 := by omega
                  unfold VecDequeAt
                  simp only [hcap_nz, ↓reduceIte]
                  refine Entails.trans (by
                    by_cases h1 : head + (e0 :: rest).length ≤ cap
                    · simp only [h1, ↓reduceIte, sendKeyRingSlice]; sep_cancel
                    · simp only [h1, ↓reduceIte, sendKeyRingSlice]; sep_cancel :
                    _ ⊢ ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full bufPtr ∗
                      ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 head) ∗
                      sendKeyRingSlice m.Block bufPtr cap head (e0 :: rest) ∗ abortPre) ?_
                  exact sendKeyPanic_clear0 hnext_len hctr_max hcap_lt63 hbuf_bnd hhd_lt hidx0_lt hlen_le hget0 rfl hCallNkiAll
            · simp only [hlt2, decide_false, Bool.false_eq_true, ↓reduceIte]
              dsimp only [VecDequeAt]
              ipm enter as [[hvdP6, hcap6, hbuf6, hhd6, hlen6, hbody6], hheap6, habort6, halloca6]
              ipm exit
              have ⟨al0, hal0⟩ : ∃ al, sendKeyPanicL1.allocas = [{ size := 112, align := al }] := ⟨_, rfl⟩
              have hall_eq : midAllocaRes AtomSep.IPM.instIpmLogicAtomSep sendKeyPanicL1.allocas ab =
                  (⌜(ab 0).toNat + 112 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 112 ∗ emp) := by
                rw [hal0, ProofLib.Core.V5.midAllocaRes_singleton]; rfl
              conv => lhs; rw [hall_eq]
              refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 112 ≤ 2 ^ 64⌝ ∗ _) ?_
              refine pure_sepConj_elim_left fun hab0_bnd => ?_
              have hab_split : ptsToUninit (ab 0) 112 =
                  (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
                   ptsToUninit (ab 0 + 8#64 + 8#64) 8 ∗ ptsToUninit (ab 0 + 8#64 + 8#64 + 8#64) 8 ∗
                   ptsToUninit (ab 0 + 8#64 + 8#64 + 8#64 + 8#64) 80) := by
                rw [show (112 : Nat) = 8 + (8 + (8 + (8 + 80))) by rfl,
                  AtomSep.ptsToUninit_split (ab 0) 8 (8 + (8 + (8 + 80))) (by omega),
                  AtomSep.ptsToUninit_split (ab 0 + 8#64) 8 (8 + (8 + 80)) (by omega),
                  AtomSep.ptsToUninit_split (ab 0 + 8#64 + 8#64) 8 (8 + 80) (by omega),
                  AtomSep.ptsToUninit_split (ab 0 + 8#64 + 8#64 + 8#64) 8 80 (by omega)]
              rw [hab_split]
              prog_enter; prog_steps_block
              have hCallDeallocAll : ∀ (ptr : BitVec 64) (req pa' sa' : Nat), ext.calls 0 1 (mkV4GprSpec 1 3 0
                  (fun xs => match xs with
                    | [ptr', _, _] =>
                        ⌜ptr' = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa' sa'
                    | _ => ⌜False⌝)
                  (fun _ _ => m.Heap (pa' + VerifiedLibraries.Mallocng.Pure.freePhysRefund req) sa')) :=
                fun ptr req pa' sa' => Or.inr (Or.inl ⟨rfl, rfl, (ptr, req, pa', sa'), rfl⟩)
              have hhd_lt : head < cap := hhd_pos (by omega)
              have hcap_nz : cap ≠ 0 := by omega
              have hidx0_eq : idx0 = (idx0 - 2) + 2 := by omega
              have hrem_lt : (idx0 - 2) + 2 < ch.links.length := by omega
              have hget_rem : ch.links[(idx0 - 2) + 2]? = some targetLink := by rwa [← hidx0_eq]
              have hab16 : ab 0 + 8#64 + 8#64 = ab 0 + 16#64 := by rw [BitVec.add_assoc]; rfl
              have hab24 : ab 0 + 16#64 + 8#64 = ab 0 + 24#64 := by rw [BitVec.add_assoc]; rfl
              conv => lhs; rw [hab16, hab24]
              conv => lhs; simp only [hcap_nz, ↓reduceIte,
                show ∀ a v, ptsTo a .full (leBytes64 v) = ptsToU64 a .full v from fun _ _ => rfl]
              conv => rhs; rw [hidx0_eq]
              refine Entails.trans (by
                by_cases h1 : head + ch.links.length ≤ cap
                · simp only [h1, ↓reduceIte, sendKeyRingSlice]; sep_cancel
                · simp only [h1, ↓reduceIte, sendKeyRingSlice]; sep_cancel :
                _ ⊢ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗ ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 cap) ∗
                  ptsToUninit (ab 0 + 24#64) 8 ∗
                  ptsToU64 x0 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 8#64) .full bufPtr ∗
                  ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 head) ∗
                  ptsToU64 (x0 + 24#64) .full (BitVec.ofNat 64 ch.links.length) ∗
                  sendKeyRingSlice m.Block bufPtr cap head ch.links ∗ m.Heap pa sa ∗ abortPre) ?_
              exact sendKeyPanic_popLoop (onExit := onExit) (heap := m.Heap) (block := m.Block)
                (prog := prog) (ext := ext) (ab := ab) (postK := postK) (sretP := sretP) (x0 := x0)
                (bufPtr := bufPtr) (cap := cap) (sa := sa)
                hnext_len hctr_max hcap_lt63 hbuf_bnd rfl rfl hCallDeallocAll hCallNkiAll
                (idx0 - 2) head pa none ch.links hhd_lt hrem_lt hlen_le hget_rem)
    rfl
  rw [hExtSym] at hRes; exact hRes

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
