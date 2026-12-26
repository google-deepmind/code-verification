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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
import VerifiedLibraries.RustStd
import GeneratedLean.ProtocolAtoms
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5SignalMsgVerifyMacDecomp
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit

/-!
# `SignalMessage::verify_mac_with_addresses` (`Protocol.CodecsWireMsg4`)

Proves `0-sorry` layout-generic `AbiCallOk` contracts `signal_message_verify_mac_atom_ok`,
`signal_message_verify_mac_sym_ok`, and `signal_message_verify_mac_valid_sym_ok` for `P040`
(`SignalMessage::verify_mac_with_addresses`) via ProofLib V5 Tier-0 `MidProg`
(`GeneratedLean.VDec.ProtoV5SignalMsgVerifyMacDecomp`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg4

export LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a (
  verifyMacAtom signalMessageVerifyMacSym verifyMacPhysNeed verifyMacSlotsNeed verifyMacStackNeed)
export LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a (
  signalMessageVerifyMacSpec signalMessageVerifyMacSpec_frameX16 signalMessageVerifyMacSpec_frameX30)

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk CodeAtomLoaded
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add
  sepConj_mono_right sepExists sepExists_intro sepExists_elim
  pure_sepConj_intro_left pure_sepConj_elim_left sepImp_intro sepImp_mp)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memsetUninitSpec)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalAead (addressCheckPasses)
open CryptoGames.LibsignalSession (ShaCompress IdentityKey SignalMessage computeMac)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open VerifiedLibraries.RustStd (rustDeallocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCoreCtx
  ProtocolCryptoCtx ProtocolCodecsCtx maxLogLevelFilterSym subtleBlackBoxHpkeSym sha256CompressSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word
  RustBoxSliceOwn OptBoxSliceOwn RustVecU8Own PublicKeyAt IdentityKeyAt ProtocolAddressOwn
  ResultNeg2AnyErrOwn SignalMessageOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (sha256CompressBlocksCallSpec)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (subtleBlackBoxU8Spec)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (ptsTo_demote_eq)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 (serializeAddressesAtom
  serializeProtocolAddresses SerializeAddressesPost serializeAddressesSpec
  serialize_addresses_atom_of_code_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 (computeMacAtom computeMacSpec
  computeMacPhysAfter computeMacSlotsAfter compute_mac_atom_of_code_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a (list_beq_symm pack_result_bool)
open ProofLib.V4 (SymId AllocaId Val wpBlockTerm)
open ProofLib.Core.V5 (MidProg MidBlockCtx wpProgCall)
open ProofLib.Arm64.V4 (Arm64EnvCtx FrameChunksAbLayout arm64V4Arch
  atomLiveVeneersLoaded_of_noVeneers)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked Arm64ExtCallee matchGprList
  aapcs64GprVals arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr
  arm64ExtSound_withCallFam_abiCallOk_gpr arm64ProgLinked_empty
  abiCallOk_of_wpProgCall_sret_first)
open GeneratedLean.VDec.ProtoV5SignalMsgVerifyMacDecomp (
  signalMsgVerifyMac_cc signalMsgVerifyMac_ccTable signalMsgVerifyMac_hints
  signalMsgVerifyMac_l2 signalMsgVerifyMac_lowerSoundWith_liveVeneers)

/-! ## 1. ProofLib V5 External Environment & Program Linking -/

section V5Setup

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}

private def freeNoRefundSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req pa sa sn : Nat) : AbiSpec where
  stackNeed := sn
  pre := fun rb => ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap pa sa
  post := fun _ _ => heap pa sa

private theorem dealloc_no_refund_ok {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) :=
  AbiCallOk.conseq (spec := freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl)
    (fun _ _ => m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _))
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)

private def verifyMacSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr computeMacAtom.id | 1 => pl.symAddr subtleBlackBoxHpkeSym
  | 2 => pl.atomAddr serializeAddressesAtom.id | 3 => pl.symAddr maxLogLevelFilterSym
  | 4 => pl.symAddr rustDeallocSym | 10 => pl.atomAddr verifyMacAtom.id | _ => 0#64

private def verifyMacMcs (m : MallocngIface onExit pl) : Nat :=
  496 + Nat.max 4640 (Nat.max 1104 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed))

private def verifyMacStackOf (m : MallocngIface onExit pl) : SymId → Nat
  | 10 => signalMsgVerifyMac_hints.frameSize + verifyMacMcs m | _ => verifyMacMcs m

private structure ComputeMacArg where
  (sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr : BitVec 64)
  (dqS dqR dqKey dqMsg : Dfrac) (senderIk receiverIk : IdentityKey)
  (macKey : BitVec 256) (msg : List (BitVec 8)) (physAvail slotsAvail : Nat)

private def computeMacPre (m : MallocngIface onExit pl) (a : ComputeMacArg) : List (BitVec 64) → SepProp
  | [x0, x1, x2, x3, x4, x5, x6] =>
      ⌜x0 = a.sretPtr ∧ x1 = a.senderIkPtr ∧ x2 = a.receiverIkPtr ∧ x3 = a.macKeyPtr ∧ x4 = 32#64 ∧
        x5 = a.msgPtr ∧ x6 = BitVec.ofNat 64 a.msg.length ∧ a.sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
        a.macKeyPtr.toNat + 32 ≤ 2 ^ 64 ∧ a.msgPtr.toNat + a.msg.length ≤ 2 ^ 64 ∧
        a.msg.length < 2 ^ 58 ∧ 2 * mallocPhysCost 33 ≤ a.physAvail ∧ 2 * mallocSlotsCost 33 ≤ a.slotsAvail⌝ ∗
      ptsToUninit a.sretPtr 48 ∗ IdentityKeyAt a.senderIkPtr a.dqS a.senderIk ∗
      IdentityKeyAt a.receiverIkPtr a.dqR a.receiverIk ∗ ptsTo a.macKeyPtr a.dqKey (keyToBytes32 a.macKey) ∗
      ptsTo a.msgPtr a.dqMsg a.msg ∗ m.Heap a.physAvail a.slotsAvail
  | _ => ⌜False⌝

private def computeMacPost (F : ShaCompress) (m : MallocngIface onExit pl) (a : ComputeMacArg)
    (_ _ : List (BitVec 64)) : SepProp :=
  IdentityKeyAt a.senderIkPtr a.dqS a.senderIk ∗ IdentityKeyAt a.receiverIkPtr a.dqR a.receiverIk ∗
  ptsTo a.macKeyPtr a.dqKey (keyToBytes32 a.macKey) ∗ ptsTo a.msgPtr a.dqMsg a.msg ∗
  ptsToU64 a.sretPtr .full resultOkNeg2Word ∗
  ptsTo (a.sretPtr + 8#64) .full (computeMac F a.senderIk a.receiverIk a.macKey a.msg) ∗
  ptsToUninit (a.sretPtr + 16#64) 32 ∗
  m.Heap (computeMacPhysAfter a.physAvail) (computeMacSlotsAfter a.slotsAvail)

private structure SerAddrArg where
  (sretPtr senderPtr recipientPtr : BitVec 64) (dqS dqR : Dfrac)
  (sName rName : List (BitVec 8)) (sDev rDev : BitVec 32) (physAvail slotsAvail : Nat)

private def serAddrPre (m : MallocngIface onExit pl) (a : SerAddrArg) : List (BitVec 64) → SepProp
  | [x0, x1, x2] =>
      ⌜x0 = a.sretPtr ∧ x1 = a.senderPtr ∧ x2 = a.recipientPtr ∧ a.sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
        mallocPhysCost 36 ≤ a.physAvail ∧ mallocSlotsCost 36 ≤ a.slotsAvail⌝ ∗
      ptsToUninit a.sretPtr 24 ∗ ProtocolAddressOwn m.Block a.senderPtr a.dqS a.sName a.sDev ∗
      ProtocolAddressOwn m.Block a.recipientPtr a.dqR a.rName a.rDev ∗ m.Heap a.physAvail a.slotsAvail
  | _ => ⌜False⌝

private def serAddrPost (m : MallocngIface onExit pl) (a : SerAddrArg)
    (_ _ : List (BitVec 64)) : SepProp :=
  ProtocolAddressOwn m.Block a.senderPtr a.dqS a.sName a.sDev ∗
  ProtocolAddressOwn m.Block a.recipientPtr a.dqR a.rName a.rDev ∗
  SerializeAddressesPost m a.sretPtr
    (serializeProtocolAddresses uuidTryParse a.sName a.sDev a.rName a.rDev) a.physAvail a.slotsAvail

private def freePre (m : MallocngIface onExit pl) (a : BitVec 64 × Nat × Nat × Nat) : List (BitVec 64) → SepProp
  | [x0, _, _] => ⌜x0 = a.1 ∧ a.1 ≠ 0#64⌝ ∗ ptsToUninit a.1 a.2.1 ∗ m.Block a.1 a.2.1 ∗ m.Heap a.2.2.1 a.2.2.2
  | _ => ⌜False⌝

private def freePost (m : MallocngIface onExit pl) (a : BitVec 64 × Nat × Nat × Nat)
    (_ _ : List (BitVec 64)) : SepProp := m.Heap a.2.2.1 a.2.2.2

private def bbPre : List (BitVec 64) → SepProp := fun _ => emp

private def bbPost : List (BitVec 64) → List (BitVec 64) → SepProp
  | [x0], [r0] => ⌜r0 = (x0.truncate 8).zeroExtend 64⌝ | _, _ => ⌜False⌝

private def verifyMacExt (F : ShaCompress) (m : MallocngIface onExit pl) : Arm64EnvCtx :=
  ((((Arm64EnvCtx.empty (verifyMacSymAddr pl) signalMsgVerifyMac_ccTable)
      |>.withCallFam 0 1 (fun a => mkV4GprSpec 1 7 1 (computeMacPre m a) (computeMacPost F m a)))
      |>.withCallFam 2 3 (fun a => mkV4GprSpec 3 3 0 (serAddrPre m a) (serAddrPost m a)))
      |>.withCallFam 4 3 (fun a => mkV4GprSpec 3 3 0 (freePre m a) (freePost m a)))
      |>.withCall 1 2 (mkV4GprSpec 2 1 1 bbPre bbPost)

private theorem verifyMacExt_computeMac (F : ShaCompress) (m : MallocngIface onExit pl) (a : ComputeMacArg) :
    (verifyMacExt F m).calls 0 1 (mkV4GprSpec 1 7 1 (computeMacPre m a) (computeMacPost F m a)) :=
  Or.inr (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 0 1 _ a)))

private theorem verifyMacExt_serAddr (F : ShaCompress) (m : MallocngIface onExit pl) (a : SerAddrArg) :
    (verifyMacExt F m).calls 2 3 (mkV4GprSpec 3 3 0 (serAddrPre m a) (serAddrPost m a)) :=
  Or.inr (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 2 3 _ a))

private theorem verifyMacExt_free (F : ShaCompress) (m : MallocngIface onExit pl) (a : BitVec 64 × Nat × Nat × Nat) :
    (verifyMacExt F m).calls 4 3 (mkV4GprSpec 3 3 0 (freePre m a) (freePost m a)) :=
  Or.inr (Arm64EnvCtx.withCallFam_self _ 4 3 _ a)

private def verifyMacProg : MidProg :=
  MidProg.add MidProg.empty 10
    { fn := signalMsgVerifyMac_l2, cc := 0
      abPred := FrameChunksAbLayout signalMsgVerifyMac_hints.frameSize signalMsgVerifyMac_hints.chunks }

private theorem verifyMacExt_sound {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress)
    (m : MallocngIface onExit pl) (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (wire : ProtocolExtWire onExit pl ctx m) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hcompute : ctx ⊢ CodeAtomLoaded computeMacAtom pl)
    (hser : ctx ⊢ CodeAtomLoaded serializeAddressesAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
      (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    Arm64ExtSound onExit ctx (verifyMacExt F m) (verifyMacStackOf m) .sysv := by
  unfold verifyMacExt
  have h0 : Arm64ExtSound onExit ctx (Arm64EnvCtx.empty (verifyMacSymAddr pl) signalMsgVerifyMac_ccTable)
      (verifyMacStackOf m) .sysv := arm64ExtSound_empty _ _ _
  have h1 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 0) (ccId := 1) (nArgs := 7) (nRets := 1)
    (abiSpec := fun a : ComputeMacArg => computeMacSpec F m a.sretPtr a.senderIkPtr a.receiverIkPtr a.macKeyPtr
      a.msgPtr a.dqS a.dqR a.dqKey a.dqMsg a.senderIk a.receiverIk a.macKey a.msg a.physAvail a.slotsAvail)
    (preFn := computeMacPre m) (postFn := computeMacPost F m) h0 rfl
    (fun _ => by
      dsimp [computeMacSpec, verifyMacStackOf, verifyMacMcs]
      exact Nat.add_le_add_left (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩) _)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun a => compute_mac_atom_of_code_ok F m a.sretPtr a.senderIkPtr a.receiverIkPtr a.macKeyPtr a.msgPtr
      a.dqS a.dqR a.dqKey a.dqMsg a.senderIk a.receiverIk a.macKey a.msg a.physAvail a.slotsAvail
      hpl rt hcore hcrypto hcompute hrt hm hsha256 hmemcpy hmemset)
  have h2 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 2) (ccId := 3) (nArgs := 3) (nRets := 0)
    (abiSpec := fun a : SerAddrArg => serializeAddressesSpec m a.sretPtr a.senderPtr a.recipientPtr
      a.dqS a.dqR a.sName a.rName a.sDev a.rDev a.physAvail a.slotsAvail)
    (preFn := serAddrPre m) (postFn := serAddrPost m) h1 rfl
    (fun _ => by
      dsimp [serializeAddressesSpec, verifyMacStackOf, verifyMacMcs]
      exact Nat.add_le_add (by omega) (Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
        Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_max_left _ _))
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩))
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun a => serialize_addresses_atom_of_code_ok m a.sretPtr a.senderPtr a.recipientPtr
      a.dqS a.dqR a.sName a.rName a.sDev a.rDev a.physAvail a.slotsAvail hpl rt wire hcore hser hrt hm)
  have h3 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 4) (ccId := 3) (nArgs := 3) (nRets := 0)
    (abiSpec := fun a : BitVec 64 × Nat × Nat × Nat =>
      freeNoRefundSpec m.Heap m.Block a.1 a.2.1 a.2.2.1 a.2.2.2 m.freeStackNeed)
    (preFn := freePre m) (postFn := freePost m) h2 rfl
    (fun _ => by
      dsimp [freeNoRefundSpec, verifyMacStackOf, verifyMacMcs]
      exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ _))))
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun a => dealloc_no_refund_ok m a.1 a.2.1 a.2.2.1 a.2.2.2 hpl hrt hm)
  exact arm64ExtSound_withCall_abiCallOk_gpr (sym := 1) (ccId := 2) (nArgs := 1) (nRets := 1)
    (abiSpec := subtleBlackBoxU8Spec) (preFn := bbPre) (postFn := bbPost) h3 rfl
    (by dsimp [subtleBlackBoxU8Spec, verifyMacStackOf, verifyMacMcs]; exact Nat.le_trans (by omega) (Nat.le_add_right _ _))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hbb

private theorem verifyMacProg_linked {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress)
    (m : MallocngIface onExit pl) (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (wire : ProtocolExtWire onExit pl ctx m) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hverify : ctx ⊢ CodeAtomLoaded verifyMacAtom pl)
    (hcompute : ctx ⊢ CodeAtomLoaded computeMacAtom pl) (hser : ctx ⊢ CodeAtomLoaded serializeAddressesAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
      (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    Arm64ProgLinked onExit ctx verifyMacProg (verifyMacExt F m) (verifyMacStackOf m) .sysv := by
  unfold verifyMacProg
  refine (arm64ProgLinked_empty
    (verifyMacExt_sound F m hpl rt wire hcore hcrypto hcompute hser hrt hm hbb hsha256 hmemcpy hmemset)).add
    (cc := signalMsgVerifyMac_cc) rfl ?_
  intro envCtx hSym _ hCc hCalls
  refine signalMsgVerifyMac_lowerSoundWith_liveVeneers onExit pl ctx envCtx
    (verifyMacMcs m) (fun d => verifyMacStackOf m d.sym) hverify
    (Entails.trans (by sep_cancel) (atomLiveVeneersLoaded_of_noVeneers (atom := verifyMacAtom)
      (hints := signalMsgVerifyMac_hints) (hpl.no_veneers verifyMacAtom.id)))
    (fun d hd => by
      simp only [signalMsgVerifyMac_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> exact Nat.le_refl _)
    (Arm64ExtCallee.lowerCallsBridge (ccTable := signalMsgVerifyMac_ccTable)
      (symAddr := verifyMacSymAddr pl) (stackOf := verifyMacStackOf m)
      (calleesDesc := signalMsgVerifyMac_hints.callees) hCalls (fun desc hd => by
        simp only [signalMsgVerifyMac_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl
        · exact ⟨rfl, rfl, by
            change pl.atomAddr computeMacAtom.id + BitVec.ofInt 64 0 + BitVec.ofInt 64 0 = pl.atomAddr computeMacAtom.id; simp⟩
        · exact ⟨rfl, rfl, by simp [verifyMacSymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget, subtleBlackBoxHpkeSym]⟩
        · exact ⟨rfl, rfl, by
            change pl.atomAddr serializeAddressesAtom.id + BitVec.ofInt 64 0 + BitVec.ofInt 64 0 = pl.atomAddr serializeAddressesAtom.id; simp⟩
        · exact ⟨rfl, rfl, by simp [verifyMacSymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget, rustDeallocSym]⟩))
    (fun desc hd => by
      simp only [signalMsgVerifyMac_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl; rw [hSym]; rfl)

end V5Setup

private theorem list_len8_expand {bs : List (BitVec 8)} (h : bs.length = 8) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7, bs = [b0, b1, b2, b3, b4, b5, b6, b7] :=
  match bs, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ => ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h => by simp at h

private theorem ptsTo_cons_split (p : BitVec 64) (dq : Dfrac) (x : BitVec 8) (xs : List (BitVec 8))
    (hlt : xs.length + 1 ≤ 2 ^ 64) :
    ptsTo p dq (x :: xs) = (ptsToU8 p dq x ∗ ptsTo (p + 1#64) dq xs) := by
  unfold ptsToU8; change ptsTo p dq ([x] ++ xs) = _
  rw [ptsTo_append (by simp; omega), List.length_singleton]

private theorem ptsTo_eq_u64_of_len8 (p : BitVec 64) (dq : Dfrac) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ptsTo p dq [b0, b1, b2, b3, b4, b5, b6, b7] =
      ptsToU64 p dq (word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0) := by
  unfold ptsToU64
  have h : leBytes64 (word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
    simp only [leBytes64, word64OfBytesLE, word32OfBytesLE, List.getD_cons_zero, List.getD_cons_succ,
      List.cons.injEq, and_true]
    exact ⟨by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve⟩
  rw [h]

private theorem ptsTo_split8_u8 (p : BitVec 64) (dq : Dfrac) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ptsTo p dq [b0, b1, b2, b3, b4, b5, b6, b7] =
      (ptsToU8 p dq b0 ∗ ptsToU8 (p + 1#64) dq b1 ∗ ptsToU8 (p + 2#64) dq b2 ∗
       ptsToU8 (p + 3#64) dq b3 ∗ ptsToU8 (p + 4#64) dq b4 ∗ ptsToU8 (p + 5#64) dq b5 ∗
       ptsToU8 (p + 6#64) dq b6 ∗ ptsToU8 (p + 7#64) dq b7) := by
  rw [ptsTo_cons_split _ _ b0 _ (by simp), ptsTo_cons_split _ _ b1 _ (by simp),
      ptsTo_cons_split _ _ b2 _ (by simp), ptsTo_cons_split _ _ b3 _ (by simp),
      ptsTo_cons_split _ _ b4 _ (by simp), ptsTo_cons_split _ _ b5 _ (by simp),
      ptsTo_cons_split _ _ b6 _ (by simp)]
  unfold ptsToU8; simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem word64_bytes8_shifts (m0 m1 m2 m3 m4 m5 m6 m7 : BitVec 8) :
    let w := word64OfBytesLE [m0, m1, m2, m3, m4, m5, m6, m7] 0
    BitVec.truncate 8 w = m0 ∧ BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 w >>> 8)) = m1 ∧
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 w >>> 16)) = m2 ∧
    (BitVec.truncate 32 w >>> 24) = m3.zeroExtend 32 ∧ BitVec.truncate 8 (w >>> 32) = m4 ∧
    BitVec.truncate 8 (w >>> 40) = m5 ∧ BitVec.truncate 8 (w >>> 48) = m6 ∧
    BitVec.truncate 32 (w >>> 56) = m7.zeroExtend 32 := by
  simp only [word64OfBytesLE, word32OfBytesLE, List.getD_cons_zero, List.getD_cons_succ]
  exact ⟨by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve⟩

private theorem ct_bb_ne_eq (a b : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64
      (if (BitVec.zeroExtend 32 a != BitVec.zeroExtend 32 b) = true then 0#32 else 1#32))) =
    if a == b then 1#64 else 0#64 := by
  by_cases h : a = b
  · subst h; simp
  · have hz : BitVec.zeroExtend 32 a ≠ BitVec.zeroExtend 32 b := fun he =>
      h (by simpa using congrArg (BitVec.truncate 8) he)
    simp [h, hz]

private theorem ct_and32_raw (c1 c2 : Bool) :
    (BitVec.truncate 32 (if c1 then 1#64 else 0#64) &&& BitVec.truncate 32 (if c2 then 1#64 else 0#64)) =
    BitVec.truncate 32 (if (c1 && c2) then 1#64 else 0#64) := by cases c1 <;> cases c2 <;> rfl

private theorem ct_bb_bool (c : Bool) :
    BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (if c then 1#64 else 0#64) &&& 1#32))) =
    if c then 1#64 else 0#64 := by cases c <;> rfl

private theorem ct_mac_zero_iff (c : Bool) :
    ((BitVec.truncate 32 (if c then 1#64 else 0#64) &&& 255#32) == 0#32) = !c := by cases c <;> rfl

private theorem ct_bb_zero_eq (c : Bool) :
    ((BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 8
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (if c then 1#64 else 0#64))))) &&& 255#32) == 0#32) = !c := by
  cases c <;> rfl

private theorem pack_boxSlice (block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8))
    (h1 : hdrPtr.toNat + 16 ≤ 2 ^ 64) (h2 : bs.length < 2 ^ 63)
    (h3 : bufPtr ≠ 0#64) (h4 : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr dq bufPtr ∗ ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
      if bs.length = 0 then emp else ptsTo bufPtr dq bs ∗
        if dq = .full then block bufPtr bs.length else emp) ⊢ RustBoxSliceOwn block hdrPtr dq bs := by
  dsimp only [RustBoxSliceOwn]
  refine Entails.trans ?_ (sepExists_intro _ bufPtr); exact pure_sepConj_intro_left ⟨h1, h2, h3, h4⟩ Entails.rfl

private theorem pack_optBoxSlice_none (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    (dq : Dfrac) (tail : List (BitVec 8)) (h1 : hdrPtr.toNat + 16 ≤ 2 ^ 64) (h2 : tail.length = 8) :
    (ptsToU64 hdrPtr dq 0#64 ∗ ptsTo (hdrPtr + 8#64) dq tail) ⊢ OptBoxSliceOwn block hdrPtr dq none := by
  dsimp only [OptBoxSliceOwn]
  refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left ⟨h1, h2⟩ Entails.rfl

private theorem bupd_ptsToUninit_join (p : BitVec 64) (n k : Nat) (P Q : SepProp)
    (h1 : P ⊢ |==> ptsToUninit p n) (h2 : Q ⊢ |==> ptsToUninit (p + BitVec.ofNat 64 n) k)
    (hle : n + k ≤ 2 ^ 64 := by omega) : (P ∗ Q) ⊢ |==> ptsToUninit p (n + k) :=
  Entails.trans (AtomSep.bupd_pair h1 h2) (AtomSep.bupd_mono (by rw [ptsToUninit_add hle]; exact Entails.rfl))

private theorem reclaim_u64_bytes_uninit (p w : BitVec 64) (bs : List (BitVec 8)) (n k total : Nat)
    (hbs : bs.length = n) (htot : 8 + n + k = total := by omega) (hle : total ≤ 2 ^ 64 := by omega) :
    (ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full bs ∗ ptsToUninit (p + BitVec.ofNat 64 (8 + n)) k) ⊢
    |==> ptsToUninit p total := by
  subst htot
  exact Entails.trans (by sep_perm)
    (bupd_ptsToUninit_join p (8 + n) k _ _
      (bupd_ptsToUninit_join p 8 n _ _ (ProofLib.Arm64.V5.ptsToU64_to_uninit p w)
        (ptsTo_demote_eq _ _ hbs) (by omega))
      (AtomSep.bupd_intro _) hle)

private theorem reclaim_3u64_uninit (p w0 w1 w2 : BitVec 64) (k total : Nat)
    (htot : 24 + k = total := by omega) (hle : total ≤ 2 ^ 64 := by omega) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      ptsToUninit (p + 24#64) k) ⊢ |==> ptsToUninit p total := by
  subst htot
  exact Entails.trans (by sep_perm)
    (bupd_ptsToUninit_join p 24 k _ _
      (bupd_ptsToUninit_join p 16 8 _ _
        (bupd_ptsToUninit_join p 8 8 _ _ (ProofLib.Arm64.V5.ptsToU64_to_uninit p w0)
          (ProofLib.Arm64.V5.ptsToU64_to_uninit (p + 8#64) w1))
        (ProofLib.Arm64.V5.ptsToU64_to_uninit (p + 16#64) w2))
      (AtomSep.bupd_intro _) hle)

/-! ## 2. ProofLib V5 Block & Stage Lemmas -/

section BlockProofs

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
variable (F : ShaCompress) (m : MallocngIface onExit pl)
variable (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)

private abbrev verifyMacBlkCtx : MidBlockCtx arm64V4Arch .erased where
  prog := verifyMacProg
  ext := verifyMacExt F m
  cfg := {}
  onExit := fun o _ => onExit o
  fn := signalMsgVerifyMac_l2
  ab := ab
  post := post
  tailPost := tailPost

/-- Stage lemma for Block 2: 8-byte constant-time MAC comparison via 9 `subtle::black_box` calls. -/
private theorem verify_mac_b2_cmp8 (sretPtr smPtr senderAddrPtr recipientAddrPtr serBufPtr : BitVec 64)
    (contentLen : Nat) (dqSm : Dfrac) (myMac theirMac : List (BitVec 8)) (R : SepProp)
    (hmyLen : myMac.length = 8) (hthLen : theirMac.length = 8)
    (hMismatch : (myMac == theirMac) = false →
      (ptsTo (ab 0 + 88#64) .full myMac ∗ ptsTo (serBufPtr + BitVec.ofNat 64 contentLen) dqSm theirMac ∗
        ptsToU64 (ab 0 + 24#64) .full sretPtr ∗
        ptsToU64 (ab 0 + 8#64) .full (word64OfBytesLE myMac 0 >>> 48) ∗
        ptsToU64 (ab 0 + 16#64) .full (word64OfBytesLE myMac 0 >>> 56) ∗ R) ⊢
      (verifyMacBlkCtx F m ab post tailPost).wpBlk 13 [])
    (hMatch : (myMac == theirMac) = true →
      (ptsTo (ab 0 + 88#64) .full myMac ∗ ptsTo (serBufPtr + BitVec.ofNat 64 contentLen) dqSm theirMac ∗
        ptsToU64 (ab 0 + 24#64) .full sretPtr ∗
        ptsToU64 (ab 0 + 8#64) .full (word64OfBytesLE myMac 0 >>> 48) ∗
        ptsToU64 (ab 0 + 16#64) .full (word64OfBytesLE myMac 0 >>> 56) ∗ R) ⊢
      (verifyMacBlkCtx F m ab post tailPost).wpBlk 3
        [.int .w64 smPtr, .int .w64 recipientAddrPtr, .int .w64 senderAddrPtr]) :
    (ptsTo (ab 0 + 88#64) .full myMac ∗ ptsTo (serBufPtr + BitVec.ofNat 64 contentLen) dqSm theirMac ∗
      ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗ R) ⊢
    (verifyMacBlkCtx F m ab post tailPost).wpBlk 2
      [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 contentLen), .int .w64 smPtr,
       .int .w64 recipientAddrPtr, .int .w64 senderAddrPtr, .int .w64 serBufPtr] := by
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, hmyEq⟩ := list_len8_expand hmyLen
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, hthEq⟩ := list_len8_expand hthLen
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := word64_bytes8_shifts m0 m1 m2 m3 m4 m5 m6 m7
  set macPtr := serBufPtr + BitVec.ofNat 64 contentLen
  have hmyU64 : ptsTo (ab 0 + 88#64) .full myMac =
      ptsToU64 (ab 0 + 88#64) .full (word64OfBytesLE [m0, m1, m2, m3, m4, m5, m6, m7] 0) := by
    rw [hmyEq, ptsTo_eq_u64_of_len8]
  have hthSplit : ptsTo macPtr dqSm theirMac =
      (ptsToU8 macPtr dqSm t0 ∗ ptsToU8 (macPtr + 1#64) dqSm t1 ∗ ptsToU8 (macPtr + 2#64) dqSm t2 ∗
       ptsToU8 (macPtr + 3#64) dqSm t3 ∗ ptsToU8 (macPtr + 4#64) dqSm t4 ∗ ptsToU8 (macPtr + 5#64) dqSm t5 ∗
       ptsToU8 (macPtr + 6#64) dqSm t6 ∗ ptsToU8 (macPtr + 7#64) dqSm t7) := by
    rw [hthEq, ptsTo_split8_u8]
  refine Entails.trans (by rw [hmyU64, hthSplit]; exact Entails.rfl) ?_
  prog_enter
  prog_steps_block; prog_ext_call! => bb0; refine pure_sepConj_elim_left fun h => ?_; rw [s0, ct_bb_ne_eq] at h; subst h
  prog_steps_block; prog_ext_call! => bb1; refine pure_sepConj_elim_left fun h => ?_; rw [s1, ct_bb_ne_eq] at h; subst h
  prog_steps_block; prog_ext_call! => bb2; refine pure_sepConj_elim_left fun h => ?_; rw [s2, ct_bb_ne_eq] at h; subst h
  prog_steps_block; prog_ext_call! => bb3; refine pure_sepConj_elim_left fun h => ?_; rw [s3, ct_bb_ne_eq] at h; subst h
  prog_steps_block; prog_ext_call! => bb4; refine pure_sepConj_elim_left fun h => ?_; rw [s4, ct_bb_ne_eq] at h; subst h
  prog_steps_block; prog_ext_call! => bb5; refine pure_sepConj_elim_left fun h => ?_; rw [s5, ct_bb_ne_eq] at h; subst h
  prog_steps_block; prog_ext_call! => bb6; refine pure_sepConj_elim_left fun h => ?_; rw [s6, ct_bb_ne_eq] at h; subst h
  prog_steps_block; prog_ext_call! => bb7; refine pure_sepConj_elim_left fun h => ?_; rw [s7, ct_bb_ne_eq] at h; subst h
  prog_steps_block; prog_ext_call! => bb8; refine pure_sepConj_elim_left fun h => ?_
  simp only [ct_and32_raw, ct_bb_bool] at h; subst h
  prog_steps_block
  generalize hb : ((((t0 == m0) && (t1 == m1)) && ((t2 == m2) && (t3 == m3))) &&
    (((t4 == m4) && (t5 == m5)) && (t6 == m6)) && (t7 == m7)) = b
  have hlistEq : (myMac == theirMac) = b := by
    rw [hmyEq, hthEq, ← hb]; simp only [BEq.beq, List.beq, Bool.and_true, Bool.and_assoc, eq_comm]
  rw [ct_mac_zero_iff]
  prog_branch
  · rename_i hbr
    refine Entails.trans ?_ (hMismatch (by rw [hlistEq]; cases b <;> simp_all))
    rw [hmyU64, hthSplit, hmyEq]; unfold ptsToU64; sep_perm
  · rename_i hbr
    refine Entails.trans ?_ (hMatch (by rw [hlistEq]; cases b <;> simp_all))
    rw [hmyU64, hthSplit, hmyEq]; unfold ptsToU64; sep_perm

/-- Stage lemma for Block 22 → Block 23: frees `expBufPtr` (`36`B) via `__rust_dealloc` and returns. -/
private theorem verify_mac_b22_free (expBufPtr : BitVec 64) (expAddrs : List (BitVec 8))
    (pa2 sa2 : Nat) (R : SepProp) (hexp36 : expAddrs.length = 36) (hexpNe : expBufPtr ≠ 0#64)
    (hCont : (m.Heap pa2 sa2 ∗ R) ⊢ post []) :
    (ptsTo expBufPtr .full expAddrs ∗ m.Block expBufPtr 36 ∗ m.Heap pa2 sa2 ∗ R) ⊢
    (verifyMacBlkCtx F m ab post tailPost).wpBlk 22 [.int .w64 expBufPtr, .int .w64 36#64] := by
  prog_enter; prog_steps_block
  prog_ext_call! (verifyMacExt_free F m (expBufPtr, 36, pa2, sa2)) => _
  prog_steps_block; exact hCont

/-- Stage lemma for Block 19 → Block 21 → Block 22: shared address-mismatch path (`MAX_LOG_LEVEL_FILTER = 0`). -/
private theorem verify_mac_b19_mismatch (sretPtr expBufPtr : BitVec 64) (R : SepProp)
    (hCont : (ptsToU64 sretPtr .full resultOkNeg2Word ∗ ptsToU8 (sretPtr + 8#64) .full 0#8 ∗
        ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 ∗ R) ⊢
      (verifyMacBlkCtx F m ab post tailPost).wpBlk 22 [.int .w64 expBufPtr, .int .w64 36#64]) :
    (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 1 ∗
      ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 ∗ R) ⊢
    (verifyMacBlkCtx F m ab post tailPost).wpBlk 19
      [.int .w64 sretPtr, .int .w64 expBufPtr, .int .w64 36#64] := by
  prog_enter; prog_steps_block; prog_enter; prog_steps_block
  refine Entails.trans ?_ hCont
  unfold ptsToU64 ptsToU8 resultOkNeg2Word; dsimp only [ProofLib.V4.Val.encodeLE]; sep_perm

/-- Stage lemma for Block 8: constant-time byte-by-byte equality loop jumping to Block 9. -/
private theorem ct_eq_loop_b8 (dqA dqB : Dfrac) (v0 v2 v3 : BitVec 64) :
    ∀ (xs ys : List (BitVec 8)) (pA pB : BitVec 64) (acc : Bool) (R : SepProp),
      xs ≠ [] → ys.length = xs.length → xs.length < 2 ^ 64 →
      ((ptsTo pA dqA xs ∗ ptsTo pB dqB ys ∗ R) ⊢
        (verifyMacBlkCtx F m ab post tailPost).wpBlk 9
          [.int .w64 v0, .int .w64 v2, .int .w64 v3, .int .w64 (if acc && (xs == ys) then 1#64 else 0#64)]) →
      ((ptsTo pA dqA xs ∗ ptsTo pB dqB ys ∗ R) ⊢
        (verifyMacBlkCtx F m ab post tailPost).wpBlk 8
          [.int .w64 v0, .int .w64 pB, .int .w64 v2, .int .w64 v3,
           .int .w64 (if acc then 1#64 else 0#64), .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 pA])
  | [], _, _, _, _, _, hne => absurd rfl hne
  | a :: xs', ys, pA, pB, acc, R, _ => by
    intro hlen hlt64 hk
    rcases ys with _ | ⟨b, ys'⟩; · simp at hlen
    have hlen' : ys'.length = xs'.length := by simp at hlen; omega
    have hsplitA := ptsTo_cons_split pA dqA a xs' (by simp at hlt64; omega)
    have hsplitB := ptsTo_cons_split pB dqB b ys' (by simp at hlt64; omega)
    refine Entails.trans (by rw [hsplitA, hsplitB]; exact Entails.rfl) ?_
    prog_enter; prog_steps_block; prog_ext_call! => bb
    refine pure_sepConj_elim_left fun hbb => ?_; rw [ct_bb_ne_eq] at hbb; subst hbb
    prog_steps_block
    have hacc' : BitVec.zeroExtend 64 (BitVec.truncate 32 (if a == b then 1#64 else 0#64) &&&
        BitVec.truncate 32 (if acc then 1#64 else 0#64)) = if acc && (a == b) then 1#64 else 0#64 := by
      cases acc <;> cases (a == b) <;> rfl
    have hsub1 : BitVec.ofNat 64 (a :: xs').length - 1#64 = BitVec.ofNat 64 xs'.length := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat] at hlt64 ⊢; omega
    prog_branch
    · rename_i hnz
      cases xs' with
      | nil => exfalso; simp at hnz
      | cons a' rest =>
        rw [hsub1, hacc']
        refine Entails.trans (by sep_perm)
          (ct_eq_loop_b8 dqA dqB v0 v2 v3 (a' :: rest) ys' (pA + 1#64) (pB + 1#64)
            (acc && (a == b)) (ptsToU8 pA dqA a ∗ ptsToU8 pB dqB b ∗ R)
            (List.cons_ne_nil _ _) hlen' (by simp at hlt64 ⊢; omega) ?_)
        rw [show ((acc && (a == b)) && ((a' :: rest) == ys')) =
          (acc && ((a :: a' :: rest) == (b :: ys'))) by cases acc <;> simp [BEq.beq, List.beq]]
        exact Entails.trans (by rw [hsplitA, hsplitB]; sep_perm) hk
    · rename_i hz
      cases xs' with
      | nil =>
        cases ys' with
        | nil =>
          rw [hacc', show (acc && (a == b)) = (acc && ([a] == [b])) by cases acc <;> simp]
          exact Entails.trans (by rw [hsplitA, hsplitB]; sep_perm) hk
        | cons _ _ => simp at hlen'
      | cons a' rest =>
        exfalso
        have hnat := congrArg BitVec.toNat (by simpa using hz : BitVec.ofNat 64 (a :: a' :: rest).length = 1#64)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnat; simp at hnat

/-- Stage lemma for Block 5: compares `msgAddrs` against serialized `expAddrs` (`36`B), frees `expBufPtr`, and returns. -/
private theorem verify_mac_b5_cmp_addrs (sretPtr smPtr msgAddrPtr expBufPtr : BitVec 64) (dqSm : Dfrac)
    (msgAddrs expAddrs : List (BitVec 8)) (pa2 sa2 : Nat) (R : SepProp)
    (hmaHdr : (smPtr + 88#64).toNat + 16 ≤ 2 ^ 64) (hma63 : msgAddrs.length < 2 ^ 63)
    (hmaNe : msgAddrPtr ≠ 0#64) (hmaBnd : msgAddrPtr.toNat + msgAddrs.length ≤ 2 ^ 64)
    (hexp36 : expAddrs.length = 36) (hexpNe : expBufPtr ≠ 0#64)
    (hCont : ∀ (ok : Bool), ok = (msgAddrs == expAddrs) →
      (ptsToU64 sretPtr .full resultOkNeg2Word ∗ ptsToU8 (sretPtr + 8#64) .full (if ok then 1#8 else 0#8) ∗
       OptBoxSliceOwn m.Block (smPtr + 88#64) dqSm (some msgAddrs) ∗
       ptsToU64 (ab 0 + 88#64) .full expBufPtr ∗ ptsToU64 (ab 0 + 96#64) .full 36#64 ∗
       ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 ∗ m.Heap pa2 sa2 ∗ R) ⊢ post []) :
    (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 1 ∗
     ptsToU64 (smPtr + 88#64) dqSm msgAddrPtr ∗ ptsToU64 (smPtr + 96#64) dqSm (BitVec.ofNat 64 msgAddrs.length) ∗
     (if msgAddrs.length = 0 then emp else ptsTo msgAddrPtr dqSm msgAddrs ∗
       if dqSm = .full then m.Block msgAddrPtr msgAddrs.length else emp) ∗
     ptsToU64 (ab 0 + 88#64) .full expBufPtr ∗ ptsToU64 (ab 0 + 96#64) .full 36#64 ∗
     ptsTo expBufPtr .full expAddrs ∗ m.Block expBufPtr 36 ∗
     ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 ∗ m.Heap pa2 sa2 ∗ R) ⊢
    (verifyMacBlkCtx F m ab post tailPost).wpBlk 5
      [.int .w64 sretPtr, .int .w64 msgAddrPtr, .int .w64 smPtr, .int .w64 36#64] := by
  prog_enter; prog_steps_block
  by_cases hlenNe : (36#64 != BitVec.ofNat 64 msgAddrs.length) = true <;>
    simp only [hlenNe, Bool.false_eq_true, ↓reduceIte]
  · have hbeq_false : (msgAddrs == expAddrs) = false :=
      beq_eq_false_iff_ne.mpr fun h => by simp [congrArg List.length h, hexp36] at hlenNe
    prog_enter; prog_steps_block; prog_ext_call! => bb18
    refine pure_sepConj_elim_left fun hbb18 => ?_; subst hbb18; prog_steps_block
    refine Entails.trans (by sep_perm) (verify_mac_b19_mismatch F m ab post tailPost sretPtr expBufPtr _ ?_)
    refine Entails.trans (by sep_perm) (verify_mac_b22_free F m ab post tailPost expBufPtr expAddrs pa2 sa2 _ hexp36 hexpNe ?_)
    have hpBox := pack_boxSlice m.Block (smPtr + 88#64) msgAddrPtr dqSm msgAddrs hmaHdr hma63 hmaNe hmaBnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpBox
    refine Entails.trans ?_ (hCont false hbeq_false.symm)
    dsimp only [OptBoxSliceOwn]; sep_rw [hpBox]; sep_perm
  · have hmsgLen36 : msgAddrs.length = 36 := by
      have := congrArg BitVec.toNat (by simpa using hlenNe : 36#64 = BitVec.ofNat 64 msgAddrs.length).symm
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : msgAddrs.length < 2 ^ 64)] at this; simpa using this
    have hmsgNe0 : msgAddrs.length ≠ 0 := by omega
    simp only [hmsgNe0, ↓reduceIte]
    prog_enter; prog_steps_block; prog_enter; prog_steps_block
    rw [show (36#64 : BitVec 64) = BitVec.ofNat 64 expAddrs.length by rw [hexp36]]
    refine Entails.trans (by sep_perm)
      (ct_eq_loop_b8 F m ab post tailPost .full dqSm sretPtr expBufPtr (BitVec.ofNat 64 expAddrs.length)
        expAddrs msgAddrs expBufPtr msgAddrPtr true _ (by intro h; simp [h] at hexp36) (by omega) (by omega) ?_)
    prog_enter; prog_steps_block; prog_ext_call! => bb9
    refine pure_sepConj_elim_left fun hbb9 => ?_; subst hbb9; prog_steps_block
    rw [Bool.true_and, list_beq_symm expAddrs msgAddrs, ct_bb_zero_eq,
      show BitVec.ofNat 64 expAddrs.length = 36#64 by rw [hexp36]]
    have hpBox := pack_boxSlice m.Block (smPtr + 88#64) msgAddrPtr dqSm msgAddrs hmaHdr hma63 hmaNe hmaBnd
    simp only [hmsgNe0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at hpBox
    cases heq : (msgAddrs == expAddrs)
    · simp only [Bool.not_false, ↓reduceIte]
      refine Entails.trans (by sep_perm) (verify_mac_b19_mismatch F m ab post tailPost sretPtr expBufPtr _ ?_)
      refine Entails.trans (by sep_perm) (verify_mac_b22_free F m ab post tailPost expBufPtr expAddrs pa2 sa2 _ hexp36 hexpNe ?_)
      refine Entails.trans ?_ (hCont false heq.symm); dsimp only [OptBoxSliceOwn]; sep_rw [hpBox]; sep_perm
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      refine Entails.trans (by sep_perm) (verify_mac_b22_free F m ab post tailPost expBufPtr expAddrs pa2 sa2 _ hexp36 hexpNe ?_)
      refine Entails.trans ?_ (hCont true heq.symm)
      dsimp only [OptBoxSliceOwn]; sep_rw [hpBox]; unfold ptsToU64 ptsToU8 resultOkNeg2Word; sep_perm

end BlockProofs

private theorem sep_unpack_exists_pure {α : Sort _} {P : α → Prop} {Φ : α → SepProp} {Q R : SepProp}
    (h : ∀ x, P x → (Φ x ∗ Q) ⊢ R) : ((∃ₛ x, ⌜P x⌝ ∗ Φ x) ∗ Q) ⊢ R := by
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun x => ?_
  rw [AtomSep.sepConj_assoc]; exact pure_sepConj_elim_left (h x)

private theorem sep_unpack_mid {α : Sort _} {P : α → Prop} {Φ : α → SepProp} {A B R : SepProp}
    (h : ∀ x, P x → (A ∗ Φ x ∗ B) ⊢ R) : (A ∗ (∃ₛ x, ⌜P x⌝ ∗ Φ x) ∗ B) ⊢ R := by
  simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun x =>
    Entails.trans (by sep_perm : _ ⊢ ⌜P x⌝ ∗ (A ∗ Φ x ∗ B)) (pure_sepConj_elim_left (h x))

private theorem wpOps_call_bupd_self {P : MidProg} {ext : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {sym : SymId} {cc : ProofLib.V4.CallConvId} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp} {Pre : SepProp}
    (h : Pre ⊢ |==> ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit)
      .erased ext cfg ab onExit (.call sym cc argVars :: rest) env k) :
    Pre ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit)
      .erased ext cfg ab onExit (.call sym cc argVars :: rest) env k :=
  Entails.trans h
    (ProofLib.Core.V5.instElimBupdWpOpsProgCall arm64V4Arch P ext cfg ab onExit sym cc argVars rest env k).elim_bupd

/-- Stage lemma for Block 3: checks `sm.addresses`, calls `serialize_addresses` when present,
reclaims `[ab 0 + 80 .. ab 0 + 128)` into `ptsToUninit (ab 0 + 80#64) 48`, and exits to `post []`. -/
private theorem verify_mac_b3_addresses {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (sretPtr smPtr senderAddrPtr recipientAddrPtr : BitVec 64) (dqSm : Dfrac)
    (smAddrs serializedAddrs : Option (List (BitVec 8))) (addrOwn : SepProp)
    (myMac : List (BitVec 8)) (pa1 sa1 : Nat) (R : SepProp)
    (hab80_24 : (ab 0 + 80#64).toNat + 24 ≤ 2 ^ 64) (hmyLen : myMac.length = 8)
    (hpa1_36 : mallocPhysCost 36 ≤ pa1) (hsa1_36 : mallocSlotsCost 36 ≤ sa1)
    (hPostBupd : (|==> post []) ⊢ post [])
    (haddr : smAddrs ≠ none →
      addrOwn ⊢ ∃ₛ dqS dqR : Dfrac, ∃ₛ sName rName : List (BitVec 8), ∃ₛ sDev rDev : BitVec 32,
        ⌜serializedAddrs = serializeProtocolAddresses uuidTryParse sName sDev rName rDev⌝ ∗
        ProtocolAddressOwn m.Block senderAddrPtr dqS sName sDev ∗
        ProtocolAddressOwn m.Block recipientAddrPtr dqR rName rDev ∗
        ((ProtocolAddressOwn m.Block senderAddrPtr dqS sName sDev ∗
          ProtocolAddressOwn m.Block recipientAddrPtr dqR rName rDev) -∗ addrOwn))
    (hCont : ∀ (ok : Bool) (pa sa : Nat),
      pa1 - mallocPhysCost 36 ≤ pa → sa1 - mallocSlotsCost 36 ≤ sa →
      ok = addressCheckPasses smAddrs serializedAddrs →
      (ptsToU64 sretPtr .full resultOkNeg2Word ∗
       ptsToU8 (sretPtr + 8#64) .full (if ok then 1#8 else 0#8) ∗
       ptsToU64 (ab 0 + 24#64) .full sretPtr ∗ ptsToUninit (ab 0 + 80#64) 48 ∗
       OptBoxSliceOwn m.Block (smPtr + 88#64) dqSm smAddrs ∗ addrOwn ∗
       ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 ∗ m.Heap pa sa ∗ R) ⊢ post []) :
    (OptBoxSliceOwn m.Block (smPtr + 88#64) dqSm smAddrs ∗ addrOwn ∗
     ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 1 ∗
     ptsToU64 (ab 0 + 24#64) .full sretPtr ∗ ptsToU64 (ab 0 + 80#64) .full resultOkNeg2Word ∗
     ptsTo (ab 0 + 88#64) .full myMac ∗ ptsToUninit (ab 0 + 96#64) 32 ∗
     ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 ∗ m.Heap pa1 sa1 ∗ R) ⊢
    (verifyMacBlkCtx F m ab post tailPost).wpBlk 3
      [.int .w64 smPtr, .int .w64 recipientAddrPtr, .int .w64 senderAddrPtr] := by
  have h88 : ab 0 + 80#64 + 8#64 = ab 0 + 88#64 := by bv_solve
  have h96 : ab 0 + 80#64 + 16#64 = ab 0 + 96#64 := by bv_solve
  cases smAddrs with
  | none =>
    dsimp only [OptBoxSliceOwn]
    refine sep_unpack_exists_pure fun addrTail ⟨haddrHdr, haddrTail⟩ => ?_
    prog_enter; prog_steps_block; prog_enter; prog_steps_block; prog_enter; prog_steps_block
    have hrec48 := reclaim_u64_bytes_uninit (ab 0 + 80#64) resultOkNeg2Word myMac 8 32 48 hmyLen
    rw [h88, show ab 0 + 80#64 + BitVec.ofNat 64 (8 + 8) = ab 0 + 96#64 by bv_solve] at hrec48
    refine Entails.trans ?_ hPostBupd
    sep_rw [pack_optBoxSlice_none m.Block (smPtr + 88#64) dqSm addrTail haddrHdr haddrTail, hrec48]
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    refine Entails.trans ?_ (hCont true pa1 sa1 (Nat.sub_le _ _) (Nat.sub_le _ _) rfl)
    unfold ptsToU64 ptsToU8 resultOkNeg2Word; dsimp only [ProofLib.V4.Val.encodeLE]; sep_perm
  | some msgAddrs =>
    dsimp only [OptBoxSliceOwn, RustBoxSliceOwn]
    refine sep_unpack_exists_pure fun msgAddrPtr ⟨hmaHdr, hma63, hmaNe, hmaBnd⟩ => ?_
    prog_enter; prog_steps_block
    simp only [beq_eq_false_iff_ne.mpr hmaNe, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_rw [haddr (by simp)]; exact Entails.rfl) ?_
    simp only [AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun dqS => sepExists_elim fun dqR => sepExists_elim fun sName =>
      sepExists_elim fun rName => sepExists_elim fun sDev => sepExists_elim fun rDev => ?_
    rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun hserEq => ?_
    have hwand : (ProtocolAddressOwn m.Block senderAddrPtr dqS sName sDev ∗
        ProtocolAddressOwn m.Block recipientAddrPtr dqR rName rDev ∗
        ((ProtocolAddressOwn m.Block senderAddrPtr dqS sName sDev ∗
          ProtocolAddressOwn m.Block recipientAddrPtr dqR rName rDev) -∗ addrOwn)) ⊢ addrOwn :=
      Entails.trans (by sep_perm)
        (sepImp_mp (ProtocolAddressOwn m.Block senderAddrPtr dqS sName sDev ∗
          ProtocolAddressOwn m.Block recipientAddrPtr dqR rName rDev) addrOwn)
    prog_alloca_split (ab 0 + 96#64) into [8, 24]
    prog_enter; prog_steps_block
    have hrec24 := reclaim_u64_bytes_uninit (ab 0 + 80#64) resultOkNeg2Word myMac 8 8 24 hmyLen
    rw [h88, show ab 0 + 80#64 + BitVec.ofNat 64 (8 + 8) = ab 0 + 96#64 by bv_solve] at hrec24
    refine wpOps_call_bupd_self ?_; sep_rw [hrec24]; refine Entails.trans ?_ (AtomSep.bupd_intro _)
    prog_ext_call! (verifyMacExt_serAddr F m {
      sretPtr := ab 0 + 80#64, senderPtr := senderAddrPtr, recipientPtr := recipientAddrPtr,
      dqS, dqR, sName, rName, sDev, rDev, physAvail := pa1, slotsAvail := sa1 }) => _
    dsimp only; rw [hserEq] at hCont
    rw [← AtomSep.sepConj_assoc (ProtocolAddressOwn m.Block senderAddrPtr dqS sName sDev),
      AtomSep.sepConj_assoc (ProtocolAddressOwn m.Block senderAddrPtr dqS sName sDev ∗
        ProtocolAddressOwn m.Block recipientAddrPtr dqR rName rDev)]
    cases hserVal : serializeProtocolAddresses uuidTryParse sName sDev rName rDev with
    | none =>
      rw [hserVal] at hCont; dsimp only [SerializeAddressesPost]
      refine sep_unpack_mid fun serTail16 ⟨_, hserTail16⟩ => ?_
      prog_steps_block
      have hnv : (vecNoneNicheWord + 1#64 == 0#64) = true := rfl
      simp only [hnv, ↓reduceIte]
      prog_enter; prog_steps_block; prog_enter; prog_steps_block; prog_enter; prog_steps_block
      have hrec48 := reclaim_u64_bytes_uninit (ab 0 + 80#64) vecNoneNicheWord serTail16 16 24 48 hserTail16
      rw [show ab 0 + 80#64 + BitVec.ofNat 64 (8 + 16) = ab 0 + 96#64 + 8#64 by bv_solve] at hrec48
      have hpBox := pack_boxSlice m.Block (smPtr + 88#64) msgAddrPtr dqSm msgAddrs hmaHdr hma63 hmaNe hmaBnd
      refine Entails.trans ?_ hPostBupd
      sep_rw [hpBox, hwand, hrec48]; refine Entails.trans ?_ (AtomSep.bupd_intro _)
      refine Entails.trans ?_ (hCont false pa1 sa1 (Nat.sub_le _ _) (Nat.sub_le _ _) rfl)
      dsimp only [OptBoxSliceOwn, ProofLib.V4.Val.encodeLE]; unfold ptsToU64 ptsToU8 resultOkNeg2Word; sep_perm
    | some expAddrs =>
      rw [hserVal] at hCont; dsimp only [SerializeAddressesPost]
      refine sep_unpack_mid fun expBufPtr ⟨_, hexp36, hexpNe, _⟩ => ?_
      rw [h88, h96, show smPtr + 88#64 + 8#64 = smPtr + 96#64 by bv_solve]
      prog_steps_block
      refine Entails.trans (by sep_perm)
        (verify_mac_b5_cmp_addrs F m ab post tailPost sretPtr smPtr msgAddrPtr expBufPtr dqSm
          msgAddrs expAddrs (pa1 - mallocPhysCost 36) (sa1 - mallocSlotsCost 36) _
          hmaHdr hma63 hmaNe hmaBnd hexp36 hexpNe ?_)
      intro ok hok
      have hrec48 := reclaim_3u64_uninit (ab 0 + 80#64) 36#64 expBufPtr 36#64 24 48
      rw [h88, h96, show ab 0 + 80#64 + 24#64 = ab 0 + 96#64 + 8#64 by bv_solve] at hrec48
      refine Entails.trans ?_ hPostBupd
      sep_rw [hwand, hrec48]; refine Entails.trans ?_ (AtomSep.bupd_intro _)
      exact Entails.trans (by sep_perm)
        (hCont ok (pa1 - mallocPhysCost 36) (sa1 - mallocSlotsCost 36)
          (Nat.le_refl _) (Nat.le_refl _) (by simpa [addressCheckPasses] using hok))

private theorem reclaim_alloca192 (ab : AllocaId → BitVec 64)
    (w8 w16 w24 w32 w40 : BitVec 64) (hbnd : (ab 0).toNat + 192 ≤ 2 ^ 64) :
    (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full w8 ∗
     ptsToU64 (ab 0 + 16#64) .full w16 ∗ ptsToU64 (ab 0 + 24#64) .full w24 ∗
     ptsTo (ab 0 + 32#64) .full (leBytes64 w32) ∗ ptsTo (ab 0 + 40#64) .full (leBytes64 w40) ∗
     ptsToUninit (ab 0 + 48#64) 32 ∗ ptsToUninit (ab 0 + 80#64) 48 ∗
     ptsToUninit (ab 0 + 128#64) 64) ⊢
    |==> ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep signalMsgVerifyMac_l2.allocas ab := by
  have h16 := bupd_ptsToUninit_join (ab 0) 8 8 _ _ (AtomSep.bupd_intro _) (ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 8#64) w8)
  have h24 := bupd_ptsToUninit_join (ab 0) 16 8 _ _ h16 (ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 16#64) w16)
  have h32 := bupd_ptsToUninit_join (ab 0) 24 8 _ _ h24 (ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 24#64) w24)
  have h40 := bupd_ptsToUninit_join (ab 0) 32 8 _ _ h32 (ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 32#64) w32)
  have h48 := bupd_ptsToUninit_join (ab 0) 40 8 _ _ h40 (ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 40#64) w40)
  have h80 := bupd_ptsToUninit_join (ab 0) 48 32 _ _ h48 (AtomSep.bupd_intro _)
  have h128 := bupd_ptsToUninit_join (ab 0) 80 48 _ _ h80 (AtomSep.bupd_intro _)
  have h192 := bupd_ptsToUninit_join (ab 0) 128 64 _ _ h128 (AtomSep.bupd_intro _)
  refine Entails.trans (Entails.trans (by sep_perm) h192) (AtomSep.bupd_mono ?_)
  change ptsToUninit (ab 0) 192 ⊢ ⌜(ab 0).toNat + 192 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 192 ∗ emp
  exact pure_sepConj_intro_left hbnd (by sep_cancel)

private theorem signal_message_verify_mac_core_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (m : MallocngIface onExit pl)
    (sretPtr smPtr senderAddrPtr recipientAddrPtr senderIkPtr receiverIkPtr macKeyPtr : BitVec 64)
    (dqSm dqSik dqRik dqMac : Dfrac) (sm : SignalMessage) (addrOwn : SepProp)
    (serializedAddrs : Option (List (BitVec 8))) (senderIk receiverIk : IdentityKey)
    (macKey : BitVec 256) (physAvail slotsAvail : Nat)
    (haddr : sm.addresses ≠ none →
      addrOwn ⊢ ∃ₛ dqS dqR : Dfrac, ∃ₛ sName rName : List (BitVec 8), ∃ₛ sDev rDev : BitVec 32,
        ⌜serializedAddrs = serializeProtocolAddresses uuidTryParse sName sDev rName rDev⌝ ∗
        ProtocolAddressOwn m.Block senderAddrPtr dqS sName sDev ∗
        ProtocolAddressOwn m.Block recipientAddrPtr dqR rName rDev ∗
        ((ProtocolAddressOwn m.Block senderAddrPtr dqS sName sDev ∗
          ProtocolAddressOwn m.Block recipientAddrPtr dqR rName rDev) -∗ addrOwn))
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (wire : ProtocolExtWire onExit pl ctx m) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hverify : ctx ⊢ CodeAtomLoaded verifyMacAtom pl)
    (hcompute : ctx ⊢ CodeAtomLoaded computeMacAtom pl)
    (hser : ctx ⊢ CodeAtomLoaded serializeAddressesAtom pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
      (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (_hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (_hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) :
    AbiCallOk onExit (pl.atomAddr verifyMacAtom.id) ctx
      (signalMessageVerifyMacSpec F m sretPtr smPtr senderAddrPtr recipientAddrPtr
        senderIkPtr receiverIkPtr macKeyPtr dqSm dqSik dqRik dqMac
        sm addrOwn serializedAddrs senderIk receiverIk macKey physAvail slotsAvail) := by
  let baseSpec := signalMessageVerifyMacSpec F m sretPtr smPtr senderAddrPtr recipientAddrPtr
    senderIkPtr receiverIkPtr macKeyPtr dqSm dqSik dqRik dqMac
    sm addrOwn serializedAddrs senderIk receiverIk macKey physAvail slotsAvail
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun sretV xs =>
    match xs with
    | [smV, saV, raV, sikV, rikV, mkV, mklV] =>
        ⌜sretV = sretPtr ∧ smV = smPtr ∧ saV = senderAddrPtr ∧ raV = recipientAddrPtr ∧
          sikV = senderIkPtr ∧ rikV = receiverIkPtr ∧ mkV = macKeyPtr ∧ mklV = 32#64 ∧
          sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ macKeyPtr.toNat + 32 ≤ 2 ^ 64 ∧
          8 ≤ sm.serialized.length ∧ sm.serialized.length < 2 ^ 58 ∧
          verifyMacPhysNeed ≤ physAvail ∧ verifyMacSlotsNeed ≤ slotsAvail⌝ ∗
        ptsToUninit sretPtr 48 ∗ SignalMessageOwn m.Block smPtr dqSm sm sm.addresses ∗ addrOwn ∗
        IdentityKeyAt senderIkPtr dqSik senderIk ∗ IdentityKeyAt receiverIkPtr dqRik receiverIk ∗
        ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : BitVec 64 → List (BitVec 64) → SepProp := fun _ _ => baseSpec.post default default
  refine abiCallOk_of_wpProgCall_sret_first
    (P := verifyMacProg) (ext := verifyMacExt F m) (tp := 0#64)
    (stackOf := verifyMacStackOf m) (sym := 10) (ccId := 0) (cc := signalMsgVerifyMac_cc) (nArgs := 7)
    (abiSpec := baseSpec)
    (verifyMacProg_linked F m hpl rt wire hcore hcrypto hverify hcompute hser hrt hm
      hbb hsha256 hmemcpy hmemset)
    rfl (Nat.le_refl _) preFn postFn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro sretV xs hxsLen
  match xs, hxsLen with
  | [smV, saV, raV, sikV, rikV, mkV, mklV], _ =>
    dsimp only [preFn]
    prog_inline; intro ab _hab
    prog_alloca_split (ab 0) into [8, 8, 8, 8, 8, 8, 32, 48, 64]
    prog_alloca_split sretPtr into [8, 1, 39]
    ipm enter as [[hCtx, pure hEntry, [hSret0, hSret8, hSret9], hSm, hAddr, hSik, hRik, hMac, hHeap],
      [pure hab0_bnd, [hAb0, hAb8, hAb16, hAb24, hAb32, hAb40, hAb48, hAb80, hAb128], drop]]
    rcases hEntry with ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6,
      hsretAl, hsret48, hkeyNw, hserGe8, hserMax, hphys, hslots⟩
    subst sretV smV saV raV sikV rikV mkV mklV
    have hab80_48 : (ab 0 + 80#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
    have hab80_24 : (ab 0 + 80#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
    ipm ctx unfold [SignalMessageOwn]
    ipm have exists smPad, [pure hsm_pair, hPq, hCtBox, hSerBox, hSrk, hAddrs, hCnt, hPrev, hVer, hPad] from hyp hSm
    rcases hsm_pair with ⟨hsm120, hsmPad7⟩
    ipm ctx unfold [RustBoxSliceOwn]
    ipm have exists ctBufPtr, [pure hct_tup, hCtPtr, hCtLen, hCtData] from hyp hCtBox
    ipm have exists serBufPtr, [pure hser_tup, hSerPtr, hSerLen, hSerData] from hyp hSerBox
    rcases hct_tup with ⟨hctHdr, hct63, hctNe, hctBnd⟩
    rcases hser_tup with ⟨hserHdr, hser63, hserNe, hserBnd⟩
    have hserNeZero : sm.serialized.length ≠ 0 := by omega
    simp only [hserNeZero, ↓reduceIte]
    ipm have [hSerBytes, hSerBlk] from hyp hSerData
    set contentLen := sm.serialized.length - 8
    set content := sm.serialized.take contentLen
    set theirMac := sm.serialized.drop contentLen
    set macPtr := serBufPtr + BitVec.ofNat 64 contentLen
    have hcLen : content.length = contentLen := List.length_take_of_le (by omega)
    have htLen : theirMac.length = 8 := by simp [theirMac, contentLen]; omega
    have hserSplitEq : ptsTo serBufPtr dqSm sm.serialized = (ptsTo serBufPtr dqSm content ∗ ptsTo macPtr dqSm theirMac) := by
      conv_lhs => rw [← List.take_append_drop contentLen sm.serialized]
      rw [ptsTo_append (by change content.length + theirMac.length ≤ 2 ^ 64; omega), hcLen]
    ipm have [hContent, hTheirMac] consuming hSerBytes by (Entails.of_eq hserSplitEq)
    ipm exit
    -- Block 0 -> Block 1 -> compute_mac
    prog_enter; prog_steps_block; prog_branch
    prog_enter; prog_steps_block
    prog_materialize (sretPtr + 9#64); intro tail39 htail39
    rw [show BitVec.ofNat 64 sm.serialized.length - 8#64 = BitVec.ofNat 64 content.length by
      apply BitVec.eq_of_toNat_eq; simp [hcLen, contentLen, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega]
    prog_ext_call! (verifyMacExt_computeMac F m {
      sretPtr := ab 0 + 80#64, senderIkPtr, receiverIkPtr, macKeyPtr, msgPtr := serBufPtr,
      dqS := dqSik, dqR := dqRik, dqKey := dqMac, dqMsg := dqSm,
      senderIk, receiverIk, macKey, msg := content, physAvail, slotsAvail }) => _rvCm
    · dsimp only; unfold verifyMacPhysNeed at hphys; unfold verifyMacSlotsNeed at hslots
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hab80_48, hkeyNw, by rw [hcLen]; omega, by rw [hcLen]; omega,
        by omega, by omega⟩
    prog_steps_block; prog_branch
    -- Block 2: 8-byte constant-time MAC compare
    let myMac := computeMac F senderIk receiverIk macKey content
    have hmyLen : myMac.length = 8 := by
      simp only [myMac, computeMac, CryptoGames.HMAC.hmacSha256Trunc8, List.length_take,
        LibsignalBinary.Proofs.Protocol.CryptoHmacInit.hmacWith_length]; rfl
    let pa1 := computeMacPhysAfter physAvail
    let sa1 := computeMacSlotsAfter slotsAvail
    have hpa1_36 : mallocPhysCost 36 ≤ pa1 := by unfold pa1 computeMacPhysAfter; unfold verifyMacPhysNeed at hphys; omega
    have hsa1_36 : mallocSlotsCost 36 ≤ sa1 := by unfold sa1 computeMacSlotsAfter; unfold verifyMacSlotsNeed at hslots; omega
    have hpa1_post : physAvail - verifyMacPhysNeed ≤ pa1 := by unfold pa1 computeMacPhysAfter verifyMacPhysNeed; omega
    have hsa1_post : slotsAvail - verifyMacSlotsNeed ≤ sa1 := by unfold sa1 computeMacSlotsAfter verifyMacSlotsNeed; omega
    have hvMac_eq : sm.verifyMac F senderIk receiverIk macKey = (myMac == theirMac) := rfl
    have h88 : ab 0 + 80#64 + 8#64 = ab 0 + 88#64 := by bv_solve
    have h96 : ab 0 + 80#64 + 16#64 = ab 0 + 96#64 := by bv_solve
    have hctxLog : ctx ⊢ ctx ∗ ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 :=
      Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right ctx hlog)
    have finish_post : ∀ (ok : Bool) (pa sa : Nat),
        physAvail - verifyMacPhysNeed ≤ pa → slotsAvail - verifyMacSlotsNeed ≤ sa →
        ok = sm.verifyMacWithAddresses F serializedAddrs senderIk receiverIk macKey →
        (ptsToU64 sretPtr .full resultOkNeg2Word ∗ ptsToU8 (sretPtr + 8#64) .full (if ok then 1#8 else 0#8) ∗
         ptsTo (sretPtr + 9#64) .full tail39 ∗ OptBoxSliceOwn m.Block (smPtr + 88#64) dqSm sm.addresses ∗
         RustVecU8Own m.Block smPtr dqSm sm.pqRatchet ∗
         ptsToU64 (smPtr + 24#64) dqSm ctBufPtr ∗ ptsToU64 (smPtr + 32#64) dqSm (BitVec.ofNat 64 sm.ciphertext.length) ∗
         (if sm.ciphertext.length = 0 then emp else ptsTo ctBufPtr dqSm sm.ciphertext ∗
           if dqSm = .full then m.Block ctBufPtr sm.ciphertext.length else emp) ∗
         ptsToU64 (smPtr + 40#64) dqSm serBufPtr ∗ ptsToU64 (smPtr + 48#64) dqSm (BitVec.ofNat 64 sm.serialized.length) ∗
         ptsTo serBufPtr dqSm content ∗ ptsTo macPtr dqSm theirMac ∗
         (if dqSm = .full then m.Block serBufPtr sm.serialized.length else emp) ∗
         PublicKeyAt (smPtr + 56#64) dqSm sm.senderRatchetKey ∗
         ptsToU32 (smPtr + 104#64) dqSm sm.counter ∗ ptsToU32 (smPtr + 108#64) dqSm sm.previousCounter ∗
         ptsToU8 (smPtr + 112#64) dqSm sm.messageVersion ∗ ptsTo (smPtr + 113#64) dqSm smPad ∗
         addrOwn ∗ IdentityKeyAt senderIkPtr dqSik senderIk ∗ IdentityKeyAt receiverIkPtr dqRik receiverIk ∗
         ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ m.Heap pa sa) ⊢
        postFn sretPtr [smPtr, senderAddrPtr, recipientAddrPtr, senderIkPtr, receiverIkPtr, macKeyPtr, 32#64] :=
      fun ok pa sa hpa hsa hokEq => by
        dsimp only [postFn, baseSpec, signalMessageVerifyMacSpec]; simp only [← hokEq]
        refine Entails.trans ?_ (sepExists_intro _ pa); refine Entails.trans ?_ (sepExists_intro _ sa)
        have hres := pack_result_bool m.Block sretPtr ok tail39 hsret48 htail39
        have hctPack := pack_boxSlice m.Block (smPtr + 24#64) ctBufPtr dqSm sm.ciphertext hctHdr hct63 hctNe hctBnd
        have hserPack := pack_boxSlice m.Block (smPtr + 40#64) serBufPtr dqSm sm.serialized hserHdr hser63 hserNe hserBnd
        simp only [hserNeZero, ↓reduceIte, hserSplitEq, BitVec.add_assoc, BitVec.reduceAdd,
          AtomSep.sepConj_assoc] at hserPack
        have hsmPack : (RustVecU8Own m.Block smPtr dqSm sm.pqRatchet ∗
            RustBoxSliceOwn m.Block (smPtr + 24#64) dqSm sm.ciphertext ∗
            RustBoxSliceOwn m.Block (smPtr + 40#64) dqSm sm.serialized ∗
            PublicKeyAt (smPtr + 56#64) dqSm sm.senderRatchetKey ∗
            OptBoxSliceOwn m.Block (smPtr + 88#64) dqSm sm.addresses ∗
            ptsToU32 (smPtr + 104#64) dqSm sm.counter ∗ ptsToU32 (smPtr + 108#64) dqSm sm.previousCounter ∗
            ptsToU8 (smPtr + 112#64) dqSm sm.messageVersion ∗ ptsTo (smPtr + 113#64) dqSm smPad) ⊢
            SignalMessageOwn m.Block smPtr dqSm sm sm.addresses := by
          unfold SignalMessageOwn; refine Entails.trans ?_ (sepExists_intro _ smPad)
          exact pure_sepConj_intro_left ⟨hsm120, hsmPad7⟩ (by sep_perm)
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hctPack hsmPack ⊢
        sep_rw [hres, hctPack, hserPack]; sep_rw [hsmPack]
        exact pure_sepConj_intro_left ⟨hpa, hsa⟩ (by sep_cancel)
    rw [h88, h96, hcLen]
    set retPost : List Val → SepProp := fun rets =>
      |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep signalMsgVerifyMac_l2.allocas ab ∗
        matchGprList 0 rets fun _ =>
          postFn sretPtr [smPtr, senderAddrPtr, recipientAddrPtr, senderIkPtr, receiverIkPtr, macKeyPtr, 32#64])
    have hPostBupd : (|==> retPost []) ⊢ retPost [] := Entails.of_eq (AtomSep.bupd_trans _)
    refine Entails.trans (by sep_rw [hctxLog]; sep_perm)
      (verify_mac_b2_cmp8 F m ab retPost retPost sretPtr smPtr senderAddrPtr recipientAddrPtr serBufPtr
        contentLen dqSm myMac theirMac _ hmyLen htLen ?_ ?_)
    · -- Path A: MAC mismatch -> b13 -> b23
      intro hmacFalse
      prog_enter; prog_steps_block; prog_enter; prog_steps_block
      dsimp only [retPost, matchGprList]
      have hrec48 := reclaim_u64_bytes_uninit (ab 0 + 80#64) resultOkNeg2Word myMac 8 32 48 hmyLen
      rw [h88, show ab 0 + 80#64 + BitVec.ofNat 64 (8 + 8) = ab 0 + 96#64 by bv_solve] at hrec48
      sep_rw [hrec48]
      sep_rw [reclaim_alloca192 ab (word64OfBytesLE myMac 0 >>> 48) (word64OfBytesLE myMac 0 >>> 56)
        sretPtr senderAddrPtr recipientAddrPtr hab0_bnd]
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      refine Entails.trans ?_ (AtomSep.sepConj_mono_right _ (finish_post false pa1 sa1 hpa1_post hsa1_post
        (by simp [SignalMessage.verifyMacWithAddresses, hvMac_eq, hmacFalse])))
      unfold ptsToU64 ptsToU8 resultOkNeg2Word; dsimp only [ProofLib.V4.Val.encodeLE]; sep_cancel
    · -- Paths B–E: MAC matched -> b3 (verify_mac_b3_addresses)
      intro hmacTrue
      refine Entails.trans (by sep_perm)
        (verify_mac_b3_addresses F m ab retPost retPost sretPtr smPtr senderAddrPtr recipientAddrPtr dqSm
          sm.addresses serializedAddrs addrOwn myMac pa1 sa1 _ hab80_24 hmyLen hpa1_36 hsa1_36 hPostBupd haddr ?_)
      intro ok pa sa hpa hsa hok
      dsimp only [retPost, matchGprList]
      sep_rw [reclaim_alloca192 ab (word64OfBytesLE myMac 0 >>> 48) (word64OfBytesLE myMac 0 >>> 56)
        sretPtr senderAddrPtr recipientAddrPtr hab0_bnd]
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      have hpaPost : physAvail - verifyMacPhysNeed ≤ pa := by
        dsimp only [pa1] at hpa; unfold computeMacPhysAfter at hpa; unfold verifyMacPhysNeed; omega
      have hsaPost : slotsAvail - verifyMacSlotsNeed ≤ sa := by
        dsimp only [sa1] at hsa; unfold computeMacSlotsAfter at hsa; unfold verifyMacSlotsNeed; omega
      refine Entails.trans ?_ (AtomSep.sepConj_mono_right _ (finish_post ok pa sa hpaPost hsaPost
        (by simp [SignalMessage.verifyMacWithAddresses, hvMac_eq, hmacTrue, hok])))
      sep_cancel

/-- `P040`: `SignalMessage::verify_mac_with_addresses` satisfies `signalMessageVerifyMacSpec` (`0-sorry`). -/
theorem signal_message_verify_mac_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (m : MallocngIface onExit pl)
    (sretPtr smPtr senderAddrPtr recipientAddrPtr senderIkPtr receiverIkPtr macKeyPtr : BitVec 64)
    (dqSm dqSik dqRik dqMac : Dfrac) (sm : SignalMessage) (addrOwn : SepProp)
    (serializedAddrs : Option (List (BitVec 8))) (senderIk receiverIk : IdentityKey)
    (macKey : BitVec 256) (physAvail slotsAvail : Nat)
    (haddr : sm.addresses ≠ none →
      addrOwn = ∃ₛ dqS dqR : Dfrac, ∃ₛ sName rName : List (BitVec 8), ∃ₛ sDev rDev : BitVec 32,
        ⌜serializedAddrs = serializeProtocolAddresses uuidTryParse sName sDev rName rDev⌝ ∗
        ProtocolAddressOwn m.Block senderAddrPtr dqS sName sDev ∗
        ProtocolAddressOwn m.Block recipientAddrPtr dqR rName rDev)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (wire : ProtocolExtWire onExit pl ctx m) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
      (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr verifyMacAtom.id) ctx
      (signalMessageVerifyMacSpec F m sretPtr smPtr senderAddrPtr recipientAddrPtr
        senderIkPtr receiverIkPtr macKeyPtr dqSm dqSik dqRik dqMac
        sm addrOwn serializedAddrs senderIk receiverIk macKey physAvail slotsAvail) := by
  refine signal_message_verify_mac_core_ok F m sretPtr smPtr senderAddrPtr recipientAddrPtr
    senderIkPtr receiverIkPtr macKeyPtr dqSm dqSik dqRik dqMac sm addrOwn serializedAddrs
    senderIk receiverIk macKey physAvail slotsAvail (fun hsm => ?_) hpl rt wire hcore hcrypto
    (Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel))
    (Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel))
    (Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel))
    hlog hrt hm hbb hsha256 hmemcpy hmemset hlog_align hlog_bnd
  have heq := haddr hsm
  conv_lhs => rw [heq]
  refine sepExists_elim fun dqS => sepExists_elim fun dqR =>
    sepExists_elim fun sName => sepExists_elim fun rName =>
    sepExists_elim fun sDev => sepExists_elim fun rDev =>
    pure_sepConj_elim_left fun hser => ?_
  refine Entails.trans ?_ (sepExists_intro _ dqS); refine Entails.trans ?_ (sepExists_intro _ dqR)
  refine Entails.trans ?_ (sepExists_intro _ sName); refine Entails.trans ?_ (sepExists_intro _ rName)
  refine Entails.trans ?_ (sepExists_intro _ sDev); refine Entails.trans ?_ (sepExists_intro _ rDev)
  refine pure_sepConj_intro_left hser ?_
  have hw : emp ⊢ ((ProtocolAddressOwn m.Block senderAddrPtr dqS sName sDev ∗
      ProtocolAddressOwn m.Block recipientAddrPtr dqR rName rDev) -∗ addrOwn) := by
    refine sepImp_intro ?_
    rw [AtomSep.emp_sepConj, heq]
    refine Entails.trans ?_ (sepExists_intro _ dqS); refine Entails.trans ?_ (sepExists_intro _ dqR)
    refine Entails.trans ?_ (sepExists_intro _ sName); refine Entails.trans ?_ (sepExists_intro _ rName)
    refine Entails.trans ?_ (sepExists_intro _ sDev); refine Entails.trans ?_ (sepExists_intro _ rDev)
    exact pure_sepConj_intro_left hser (by sep_cancel)
  exact Entails.trans (Entails.of_eq (AtomSep.sepConj_emp _).symm)
    (Entails.trans (sepConj_mono_right _ hw) (by sep_cancel))

/-- Symbol-addressed `AbiCallOk` wrapper for `SignalMessage::verify_mac_with_addresses` (`P040`). -/
theorem signal_message_verify_mac_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (m : MallocngIface onExit pl)
    (sretPtr smPtr senderAddrPtr recipientAddrPtr senderIkPtr receiverIkPtr macKeyPtr : BitVec 64)
    (dqSm dqSik dqRik dqMac : Dfrac) (sm : SignalMessage) (addrOwn : SepProp)
    (serializedAddrs : Option (List (BitVec 8))) (senderIk receiverIk : IdentityKey) (macKey : BitVec 256)
    (physAvail slotsAvail : Nat)
    (haddr : sm.addresses ≠ none →
      addrOwn = ∃ₛ dqS dqR : Dfrac, ∃ₛ sName rName : List (BitVec 8), ∃ₛ sDev rDev : BitVec 32,
        ⌜serializedAddrs = serializeProtocolAddresses uuidTryParse sName sDev rName rDev⌝ ∗
        ProtocolAddressOwn m.Block senderAddrPtr dqS sName sDev ∗
        ProtocolAddressOwn m.Block recipientAddrPtr dqR rName rDev)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (wire : ProtocolExtWire onExit pl ctx m) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
      (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr signalMessageVerifyMacSym) ctx
      (signalMessageVerifyMacSpec F m sretPtr smPtr senderAddrPtr recipientAddrPtr
        senderIkPtr receiverIkPtr macKeyPtr dqSm dqSik dqRik dqMac
        sm addrOwn serializedAddrs senderIk receiverIk macKey physAvail slotsAvail) := by
  dsimp only [signalMessageVerifyMacSym]; rw [hpl.sym_41]
  exact signal_message_verify_mac_atom_ok F m sretPtr smPtr senderAddrPtr recipientAddrPtr senderIkPtr
    receiverIkPtr macKeyPtr dqSm dqSik dqRik dqMac sm addrOwn serializedAddrs senderIk receiverIk
    macKey physAvail slotsAvail haddr hpl rt wire hcore hcrypto hcodecs hlog hrt hm hbb hsha256
    hmemcpy hmemset hlog_align hlog_bnd

/-- Non-existential `SignalMessage::verify_mac_with_addresses` wrapper taking individual
`CodeAtomLoaded` hypotheses for `verifyMacAtom`, `computeMacAtom`, and `serializeAddressesAtom`
(without requiring clean `SignalMessage::try_from` in `ProtocolCodecsCtx`). -/
theorem signal_message_verify_mac_valid_sym_of_atoms_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (sretPtr smPtr senderAddrPtr recipientAddrPtr senderIkPtr receiverIkPtr macKeyPtr : BitVec 64)
    (dqSm dqSik dqRik dqMac : Dfrac) (sm : SignalMessage) (addrOwn : SepProp)
    (serializedAddrs : Option (List (BitVec 8))) (senderIk receiverIk : IdentityKey)
    (macKey : BitVec 256) (physAvail slotsAvail : Nat)
    (haddr : sm.addresses ≠ none →
      ∃ dqS dqR sName rName sDev rDev,
        serializedAddrs = serializeProtocolAddresses uuidTryParse sName sDev rName rDev ∧
        addrOwn = (ProtocolAddressOwn m.Block senderAddrPtr dqS sName sDev ∗
          ProtocolAddressOwn m.Block recipientAddrPtr dqR rName rDev))
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (wire : ProtocolExtWire onExit pl ctx m) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hverify : ctx ⊢ CodeAtomLoaded verifyMacAtom pl)
    (hcompute : ctx ⊢ CodeAtomLoaded computeMacAtom pl)
    (hser : ctx ⊢ CodeAtomLoaded serializeAddressesAtom pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
      (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr signalMessageVerifyMacSym) ctx
      (signalMessageVerifyMacSpec F m sretPtr smPtr senderAddrPtr recipientAddrPtr
        senderIkPtr receiverIkPtr macKeyPtr dqSm dqSik dqRik dqMac
        sm addrOwn serializedAddrs senderIk receiverIk macKey physAvail slotsAvail) := by
  dsimp only [signalMessageVerifyMacSym]; rw [hpl.sym_41]
  refine signal_message_verify_mac_core_ok F m sretPtr smPtr senderAddrPtr recipientAddrPtr
    senderIkPtr receiverIkPtr macKeyPtr dqSm dqSik dqRik dqMac sm addrOwn serializedAddrs
    senderIk receiverIk macKey physAvail slotsAvail (fun hsm => ?_) hpl rt wire hcore hcrypto
    hverify hcompute hser hlog hrt hm hbb hsha256 hmemcpy hmemset hlog_align hlog_bnd
  rcases haddr hsm with ⟨dqS, dqR, sName, rName, sDev, rDev, hserEq, heq⟩
  conv_lhs => rw [heq]
  refine Entails.trans ?_ (sepExists_intro _ dqS); refine Entails.trans ?_ (sepExists_intro _ dqR)
  refine Entails.trans ?_ (sepExists_intro _ sName); refine Entails.trans ?_ (sepExists_intro _ rName)
  refine Entails.trans ?_ (sepExists_intro _ sDev); refine Entails.trans ?_ (sepExists_intro _ rDev)
  refine pure_sepConj_intro_left hserEq ?_
  have hw : emp ⊢ ((ProtocolAddressOwn m.Block senderAddrPtr dqS sName sDev ∗
      ProtocolAddressOwn m.Block recipientAddrPtr dqR rName rDev) -∗ addrOwn) := by
    refine sepImp_intro ?_
    rw [AtomSep.emp_sepConj, heq]; sep_cancel
  exact Entails.trans (Entails.of_eq (AtomSep.sepConj_emp _).symm)
    (Entails.trans (sepConj_mono_right _ hw) (by sep_cancel))

/-- Non-existential `SignalMessage::verify_mac_with_addresses` wrapper preserving concrete
`ProtocolAddressOwn ∗ ProtocolAddressOwn` ownership directly (`P040`). -/
theorem signal_message_verify_mac_valid_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (m : MallocngIface onExit pl)
    (sretPtr smPtr senderAddrPtr recipientAddrPtr senderIkPtr receiverIkPtr macKeyPtr : BitVec 64)
    (dqSm dqSik dqRik dqMac : Dfrac) (sm : SignalMessage) (addrOwn : SepProp)
    (serializedAddrs : Option (List (BitVec 8))) (senderIk receiverIk : IdentityKey) (macKey : BitVec 256)
    (physAvail slotsAvail : Nat)
    (haddr : sm.addresses ≠ none →
      ∃ dqS dqR sName rName sDev rDev,
        serializedAddrs = serializeProtocolAddresses uuidTryParse sName sDev rName rDev ∧
        addrOwn = (ProtocolAddressOwn m.Block senderAddrPtr dqS sName sDev ∗
          ProtocolAddressOwn m.Block recipientAddrPtr dqR rName rDev))
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (wire : ProtocolExtWire onExit pl ctx m) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
      (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr signalMessageVerifyMacSym) ctx
      (signalMessageVerifyMacSpec F m sretPtr smPtr senderAddrPtr recipientAddrPtr
        senderIkPtr receiverIkPtr macKeyPtr dqSm dqSik dqRik dqMac
        sm addrOwn serializedAddrs senderIk receiverIk macKey physAvail slotsAvail) :=
  signal_message_verify_mac_valid_sym_of_atoms_ok F m sretPtr smPtr senderAddrPtr recipientAddrPtr
    senderIkPtr receiverIkPtr macKeyPtr dqSm dqSik dqRik dqMac sm addrOwn serializedAddrs
    senderIk receiverIk macKey physAvail slotsAvail haddr hpl rt wire hcore hcrypto
    (Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel))
    (Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel))
    (Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel))
    hlog hrt hm hbb hsha256 hmemcpy hmemset hlog_align hlog_bnd

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg4
