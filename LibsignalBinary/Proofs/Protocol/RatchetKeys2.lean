/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1 -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
import ProofLib.VDec
import VerifiedLibraries.MuslRust
import GeneratedLean.VDec.ProtoRootKeyCreateChainDecomp
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
import LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# `RootKey::create_chain` & Shared HKDF Helpers (`Protocol.RatchetKeys2`)

Proves `0-sorry` `AbiCallOk` contracts for `RootKey::create_chain` (`P110`) via `ProofLib.VDec`
(`GeneratedLean.VDec.ProtoRootKeyCreateChainDecomp`) and exports shared deallocation and 144-byte
HMAC copy helpers for `Protocol.RatchetKeys` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.RatchetKeys2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails emp
  ptsTo ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToUninit_add
  sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc emp_sepConj sepConj_mono_left sepConj_mono_right pers_dup
)
open AtomSep.ObjLink (
  LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs
)
open CryptoGames.HKDF (hkdfExpand)
open CryptoGames.Ratchet (whisperRatchetInfo)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey ChainKey SignalProtocolError)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memsetUninitSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx ProtocolCryptoCtx ProtocolRatchetPqxdhCtx
  ProtocolMergedRoCtx subtleBlackBoxDalekSym
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolRootKeyCreateChainCtx protocolRatchetPqxdhCtx_to_rootKeyCreateChain
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord SpeRuntimeVal SpeMatchesModel SignalProtocolErrorValOwn SignalProtocolErrorOwn
  RustBoxSliceOwn PublicKeyAt PrivateKeyAt ChainKeyAt
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (EdPointRep ProtocolExtCrypto)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (subtleBlackBoxU8Spec hkdfExpandMultiInfoSpec)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  CurveAgreementResultOwn privateKeyCalculateAgreementSpec private_key_calculate_agreement_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (
  hmacSha256Bytes hmacSha256Bytes_length HmacSha256At HmacSha256Own
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  hkdfExtractRawBytes hkdfExtractRawBytes_length HkdfSaltRegs HkdfSaltMem hkdfExtractSpec
  hkdf_extract_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand (hkdf_expand_multi_info_atom_ok)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp memcpy_in_rt)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1 (
  rootKeyCreateChainAtom rootKeyCreateChainSym CreateChainResultOwn createChainEval
  hkdfExpand_length_64 keyToBytes32_bytesToKey32_of_len32 leBytes128_pair_of_len32
)
open LibsignalBinary.Generated.Protocol (lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom)
open VDec.IR (IRReaches)
open VDec.Lift (
  abiCallSpec abiCallSpecSret abiCallOk_conseq_ctx calleeEnvOfList calleeAbiEnv_ofList
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_abi_sret calleeEntryOk_data
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
)
open GeneratedLean.VDec.ProtoRootKeyCreateChainDecomp (
  protoRootKeyCreateChainMachCFG protoRootKeyCreateChainHints protoRootKeyCreateChainIR
  protoRootKeyCreateChain_decompiled protoRootKeyCreateChain_all64
)

/-! ## 0. Shared Deallocation, `.rodata`, & Byte-Split Helpers -/

theorem dealloc_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq
    (spec := freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)
  dsimp only [freeBlockBudgetSpec, freeBlockNoRefundSpec]
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

theorem ptsTo_bytes32_split16 (addr : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 32) :
    ptsTo addr .full bs =
      (ptsTo addr .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (addr + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) := by
  conv_lhs => rw [← leBytes128_pair_of_len32 h]
  rw [ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]),
      show (leBytes128 (word128OfBytesLE bs 0)).length = 16 by simp [AtomSep.Pure.leBytes128_length]]

/-- Split any 144-byte `ptsTo` into 9 contiguous 16-byte `ptsToU128` chunks (shared with `RatchetKeys3`). -/
theorem ptsTo_split144_u128 (addr : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 144) :
    ptsTo addr .full bs =
      (ptsToU128 addr .full (word128OfBytesLE bs 0) ∗
       ptsToU128 (addr + 16#64) .full (word128OfBytesLE bs 16) ∗
       ptsToU128 (addr + 32#64) .full (word128OfBytesLE bs 32) ∗
       ptsToU128 (addr + 48#64) .full (word128OfBytesLE bs 48) ∗
       ptsToU128 (addr + 64#64) .full (word128OfBytesLE bs 64) ∗
       ptsToU128 (addr + 80#64) .full (word128OfBytesLE bs 80) ∗
       ptsToU128 (addr + 96#64) .full (word128OfBytesLE bs 96) ∗
       ptsToU128 (addr + 112#64) .full (word128OfBytesLE bs 112) ∗
       ptsToU128 (addr + 128#64) .full (word128OfBytesLE bs 128)) := by
  have hslice : ∀ (k : Nat), k + 16 ≤ 144 →
      leBytes128 (word128OfBytesLE bs k) = (bs.drop k).take 16 := fun k hk =>
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
  have hjoin : bs = (bs.drop 0).take 16 ++ (bs.drop 16).take 16 ++ (bs.drop 32).take 16 ++
      (bs.drop 48).take 16 ++ (bs.drop 64).take 16 ++ (bs.drop 80).take 16 ++
      (bs.drop 96).take 16 ++ (bs.drop 112).take 16 ++ (bs.drop 128).take 16 := by
    have hstep : ∀ k n, k + n ≤ 144 →
        (bs.drop k).take n ++ bs.drop (k + n) = bs.drop k := fun k n _ => by
      rw [← List.drop_drop, List.take_append_drop]
    have h128 : (bs.drop 128).take 16 = bs.drop 128 := List.take_of_length_le (by simp [h])
    simp only [List.append_assoc, h128, hstep 112 16 (by omega), hstep 96 16 (by omega),
      hstep 80 16 (by omega), hstep 64 16 (by omega), hstep 48 16 (by omega),
      hstep 32 16 (by omega), hstep 16 16 (by omega), List.drop_zero, List.take_append_drop]
  unfold ptsToU128
  conv_lhs => rw [hjoin]
  simp only [List.append_assoc, ← hslice 0 (by omega), ← hslice 16 (by omega),
    ← hslice 32 (by omega), ← hslice 48 (by omega), ← hslice 64 (by omega),
    ← hslice 80 (by omega), ← hslice 96 (by omega), ← hslice 112 (by omega), ← hslice 128 (by omega)]
  repeat (rw [ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.Pure.leBytes128_length]
          try rw [BitVec.add_assoc]
          try simp only [BitVec.reduceAdd])

private theorem whisperRatchet_ro_bytes :
    lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom.bytes = whisperRatchetInfo := by decide

private theorem intro_ro_whisperRatchet {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hrk : ctx ⊢ ProtocolRootKeyCreateChainCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom.id).toNat + 14 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom.id) .discarded whisperRatchetInfo := by
  let a := lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom
  have hro : ctx ⊢ RODataAtomLoaded a pl := Entails.trans hrk (by unfold ProtocolRootKeyCreateChainCtx; sep_cancel)
  have hpts : RODataAtomLoaded a pl ⊢ ptsTo (pl.atomAddr a.id) .discarded whisperRatchetInfo := by
    rw [← whisperRatchet_ro_bytes]; exact roDataAtomLoaded_noRelocs (atom := a) (pl := pl) rfl rfl
  have hbnd : RODataAtomLoaded a pl ⊢ ⌜(pl.atomAddr a.id).toNat + 14 ≤ 2 ^ 64⌝ ∗ RODataAtomLoaded a pl :=
    AtomSep.assert_pure_left (Entails.trans (roDataAtomLoaded_bounds a pl)
      (by rw [← AtomSep.sepConj_emp ⌜_⌝]
          exact pure_sepConj_elim_left fun ⟨_, hb⟩ => by
            rw [pure_eq_emp (by have : a.size = 14 := rfl; omega)]; exact Entails.rfl))
  exact Entails.trans hro (Entails.trans hbnd (sepConj_mono_right _ hpts))

/-! ## 1. `RootKey::create_chain` (`P110`, `0x2666a8`, `115i`) -/

/-- `RootKey::create_chain(rkPtr @ x0 : 32 B, theirRk @ x1, ourPriv @ x2, sret @ x8 : 72 B)`
(`rfl`-identical to `Cli.ExtDepsProtocol3.rootKeyCreateChainSpec`). -/
@[expose] def rootKeyCreateChainSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (createChainEval : List (BitVec 8) → PublicKey → PrivateKey →
      Except SignalProtocolError (List (BitVec 8) × ChainKey))
    (sretPtr rkPtr theirRkPtr ourPrivPtr : BitVec 64) (dqRk dqTrk dqPriv : Dfrac)
    (rk : List (BitVec 8)) (theirRk : PublicKey) (ourPriv : PrivateKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = rkPtr ∧ rb.x1 = theirRkPtr ∧ rb.x2 = ourPrivPtr ∧
      rk.length = 32 ∧ rkPtr.toNat + 32 ≤ 2 ^ 64 ∧
      sretPtr.toNat % 4 = 0 ∧ sretPtr.toNat + 72 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 72 ∗
    ptsTo rkPtr dqRk rk ∗
    PublicKeyAt theirRkPtr dqTrk theirRk ∗
    PrivateKeyAt ourPrivPtr dqPriv ourPriv ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      CreateChainResultOwn block sretPtr .full (createChainEval rk theirRk ourPriv) ∗
      ptsTo rkPtr dqRk rk ∗
      PublicKeyAt theirRkPtr dqTrk theirRk ∗
      PrivateKeyAt ourPrivPtr dqPriv ourPriv ∗
      heap pa sa

#derive_abi_frames rootKeyCreateChainSpec

attribute [local irreducible] hmacSha256Bytes hkdfExtractRawBytes hkdfExpand

set_option maxHeartbeats 400000 in
theorem root_key_create_chain_atom_of_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (sretPtr rkPtr theirRkPtr ourPrivPtr : BitVec 64) (dqRk dqTrk dqPriv : Dfrac)
    (rk : List (BitVec 8)) (theirRk : PublicKey) (ourPriv : PrivateKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hrkNe : rkPtr ≠ 0#64)
    (hphys : mallocPhysCost 32 ≤ physNeed)
    (hslots : mallocSlotsCost 32 ≤ slotsNeed)
    (hstack : 576 + max (4256 + m.mallocStackNeed) (max 5120 m.freeStackNeed) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (rt : RuntimeSatisfiesModule pl)
    (hrkCtx : ctx ⊢ ProtocolRootKeyCreateChainCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.atomAddr rootKeyCreateChainAtom.id) ctx
      (rootKeyCreateChainSpec m.Heap m.Block (createChainEval F)
        sretPtr rkPtr theirRkPtr ourPrivPtr dqRk dqTrk dqPriv rk theirRk ourPriv
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  let mcs := max (4256 + m.mallocStackNeed) (max 5120 m.freeStackNeed)
  let baseSpec := rootKeyCreateChainSpec m.Heap m.Block (createChainEval F)
    sretPtr rkPtr theirRkPtr ourPrivPtr dqRk dqTrk dqPriv rk theirRk ourPriv
    physAvail slotsAvail physNeed slotsNeed (576 + mcs)
  let roAddr := pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom.id
  let roMem : SepProp := ⌜roAddr.toNat + 14 ≤ 2 ^ 64⌝ ∗ ptsTo roAddr .discarded whisperRatchetInfo
  let spec0 : AbiSpec := { stackNeed := 576 + mcs, pre := fun rb => roMem ∗ baseSpec.pre rb, post := baseSpec.post }
  refine abiCallOk_conseq_ctx (spec := spec0) hstack
    (fun rb => sepConj_mono_left _ (intro_ro_whisperRatchet hrkCtx)) (fun _ _ => Entails.rfl) ?_
  have hcode : ctx ⊢ CodeAtomLoaded rootKeyCreateChainAtom pl :=
    Entails.trans hrkCtx (by unfold ProtocolRootKeyCreateChainCtx; sep_cancel)
  have hmemcpy := fun dq srcBs => memcpy_in_rt (onExit := onExit) dq srcBs hpl hrt
  let dhBytes := (x25519Ref ourPriv.bytes theirRk.bytes).toList
  have hdh32 : dhBytes.length = 32 := by simp [dhBytes]
  let pa1 := physAvail - mallocPhysCost 32
  let sa1 := slotsAvail - mallocSlotsCost 32
  let prk := hkdfExtractRawBytes F (some rk) dhBytes
  let okm := hkdfExpand F prk whisperRatchetInfo 64
  let callees := calleeEnvOfList pl protoRootKeyCreateChainMachCFG.symSigs
    [ fun spec => ∃ ptr, spec = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr 32 pa1 sa1 m.freeStackNeed),
      fun spec => ∃ dst, spec = abiCallSpecSret 2 0 (privateKeyCalculateAgreementSpec m dst ourPrivPtr theirRkPtr dqPriv dqTrk ourPriv theirRk physAvail slotsAvail),
      fun spec => ∃ hp ip op, spec = abiCallSpec 4 1 (hkdfExpandMultiInfoSpec F (m.Heap pa1 sa1) hp ip roAddr op .full .full .discarded prk whisperRatchetInfo 64),
      fun spec => ∃ op dp, spec = abiCallSpec 5 1 (hkdfExtractSpec F (m.Heap pa1 sa1) op rkPtr dp dqRk .full (some rk) dhBytes),
      fun _ => False ]
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
    rootKeyCreateChainAtom protoRootKeyCreateChainMachCFG protoRootKeyCreateChainHints protoRootKeyCreateChainIR
    callees spec0 3 0 mcs hcode
    protoRootKeyCreateChain_decompiled protoRootKeyCreateChain_all64 rfl rfl rfl (hstack := rfl)
    ⟨fun _ => rfl, fun _ _ => rfl⟩
    (calleeAbiEnv_ofList fun i _ h => match i with
      | 0 => by
        cases h
        exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers rootKeyCreateChainAtom.id r.offset)
          fun _ ⟨ptr, hs⟩ => ⟨_, hs, {}, by dsimp [freeBlockNoRefundSpec, mcs]; omega,
            dealloc_no_refund_ok m ptr 32 pa1 sa1 hpl hrt hm⟩
      | 1 => by
        cases h
        exact calleeEntryOk_abi_sret rfl (fun r _ _ _ => hpl.no_veneers rootKeyCreateChainAtom.id r.offset)
          fun _ ⟨dst, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
            by dsimp [privateKeyCalculateAgreementSpec, mcs]; omega,
            private_key_calculate_agreement_sym_ok m dst ourPrivPtr theirRkPtr dqPriv dqTrk ourPriv theirRk
              physAvail slotsAvail hpl rt hextCrypto hcore hro hrt hm hbb⟩
      | 2 => by
        cases h
        exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers rootKeyCreateChainAtom.id r.offset)
          fun _ ⟨hp, ip, op, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
            by dsimp [hkdfExpandMultiInfoSpec, mcs]; omega,
            hkdf_expand_multi_info_atom_ok F (m.Heap pa1 sa1) hp ip roAddr op .full .full .discarded
              prk whisperRatchetInfo 64 hcrypto hpl.no_veneers (hextCrypto.sha256_compress_ok pa1 sa1) hmemcpy hmemset⟩
      | 3 => by
        cases h
        exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers rootKeyCreateChainAtom.id r.offset)
          fun _ ⟨op, dp, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
            by dsimp [hkdfExtractSpec, mcs]; omega,
            hkdf_extract_atom_ok F (m.Heap pa1 sa1) op rkPtr dp dqRk .full (some rk) dhBytes
              hcrypto hpl.no_veneers (hextCrypto.sha256_compress_ok pa1 sa1) hmemcpy hmemset⟩
      | 4 => by cases h; exact calleeEntryOk_data
      | _ + 5 => by cases h)
    ?_ (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp [mcs]; omega))
  intro ab args hab
  have hmain : ∀ sret a0 a1 a2 : BitVec 64,
      IRReaches protoRootKeyCreateChainIR callees ab
        (fun rv => VDec.Lift.abiCallPostSret spec0 [.i64 sret, .i64 a0, .i64 a1, .i64 a2] 0 rv ∗
          VDec.IR.allocasUninit ab protoRootKeyCreateChainIR.allocas 0)
        0 [.i64 sret, .i64 a0, .i64 a1, .i64 a2]
        (spec0.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2 } ∗
          VDec.IR.allocasUninit ab protoRootKeyCreateChainIR.allocas 0)
        (tailPost := VDec.Lift.abiCallPostSret spec0 [.i64 sret, .i64 a0, .i64 a1, .i64 a2] 0) := by
    intro sret a0 a1 a2
    rw [show protoRootKeyCreateChainIR.allocas = [448] from rfl]
    dsimp only [spec0, baseSpec, roMem, rootKeyCreateChainSpec, VDec.IR.allocasUninit]
    ir_pure_left hroBnd
    ir_pure_left ⟨hx8, hx0, hx1, hx2, hrk32, hrkBnd, hsretAl, hsret72, hpa, hsa⟩
    subst hx8 hx0 hx1 hx2
    have hpa32 : mallocPhysCost 32 ≤ physAvail := Nat.le_trans hphys hpa
    have hsa32 : mallocSlotsCost 32 ≤ slotsAvail := Nat.le_trans hslots hsa
    have hab0 := (hab.1 0 448 rfl).2
    have hab0_m16 : (ab 0).toNat % 16 = 0 := by
      have hm := hab.2 0 64 (by decide); omega
    dsimp only [Arm64.USER_VA_LIMIT] at hab0
    have hsp448 : ptsToUninit (ab 0) 448 =
        (ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 64#64) 64 ∗
          ptsToUninit (ab 0 + 128#64) 144 ∗ ptsToUninit (ab 0 + 272#64) 24 ∗
          ptsToUninit (ab 0 + 296#64) 152) := by
      rw [ptsToUninit_add (addr := ab 0) (m := 64) (n := 384) (by omega),
          ptsToUninit_add (addr := ab 0 + 64#64) (m := 64) (n := 320) (by bv_omega),
          ptsToUninit_add (addr := ab 0 + 64#64 + 64#64) (m := 144) (n := 176) (by bv_omega),
          ptsToUninit_add (addr := ab 0 + 64#64 + 64#64 + 144#64) (m := 24) (n := 152) (by bv_omega)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hsp448]
    ir_enter
    ir_call (abiCallSpecSret 2 0 (privateKeyCalculateAgreementSpec m (ab 0 + 272#64) a2 a1 dqPriv dqTrk ourPriv theirRk physAvail slotsAvail))
    · dsimp only [CurveAgreementResultOwn]
      by_cases hdhZ : (dhBytes == List.replicate 32 0#8) = true
      · dsimp only [dhBytes] at hdhZ
        simp only [hdhZ, ↓reduceIte]
        ir_exists pad15; ir_pure_left ⟨_, hp15⟩
        have hpad_split : ptsTo (ab 0 + 272#64 + 8#64) .full (3#8 :: pad15) =
            (ptsToU64 (ab 0 + 280#64) .full (word64OfBytesLE (3#8 :: pad15) 0) ∗
             ptsToU64 (ab 0 + 288#64) .full (word64OfBytesLE (3#8 :: pad15) 8)) := by
          have h16 : (3#8 :: pad15).length = 16 := by simp [hp15]
          have hj : (3#8 :: pad15) = leBytes64 (word64OfBytesLE (3#8 :: pad15) 0) ++ leBytes64 (word64OfBytesLE (3#8 :: pad15) 8) := by
            rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
              List.drop_zero, show ((3#8 :: pad15).drop 8).take 8 = (3#8 :: pad15).drop 8 from List.take_of_length_le (by simp; omega),
              List.take_append_drop]
          rw [show ab 0 + 272#64 + 8#64 = ab 0 + 280#64 by bv_omega]; conv_lhs => rw [hj]
          rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length,
            show ab 0 + 280#64 + 8#64 = ab 0 + 288#64 by bv_omega]; rfl
        have hw0_lo : (word64OfBytesLE (3#8 :: pad15) 0).truncate 32 &&& 0xff#32 = 3#32 := by
          unfold word64OfBytesLE word32OfBytesLE
          generalize word32OfBytesLE (3#8 :: pad15) 4 = hi
          simp only [Nat.zero_add, show (3#8 :: pad15).getD 0 0#8 = 3#8 from rfl]
          generalize (3#8 :: pad15).getD 1 0#8 = b1; generalize (3#8 :: pad15).getD 2 0#8 = b2
          generalize (3#8 :: pad15).getD 3 0#8 = b3
          bv_solve
        rw [hpad_split]
        ir_steps
        ir_branch hne; · exfalso; revert hne; decide
        ir_enter
        rw [hw0_lo]
        ir_branch hgt
        · ir_enter
          ir_branch hne2
          · ir_enter
            have hsr72 : ptsToUninit sret 72 =
                (ptsToUninit sret 4 ∗ ptsToUninit (sret + 4#64) 4 ∗ ptsToUninit (sret + 8#64) 16 ∗
                 ptsToUninit (sret + 24#64) 32 ∗ ptsToUninit (sret + 56#64) 16) := by
              rw [ptsToUninit_add (addr := sret) (m := 4) (n := 68) (by omega),
                ptsToUninit_add (addr := sret + 4#64) (m := 4) (n := 64) (by bv_omega),
                ptsToUninit_add (addr := sret + 4#64 + 4#64) (m := 16) (n := 48) (by bv_omega),
                ptsToUninit_add (addr := sret + 4#64 + 4#64 + 16#64) (m := 32) (n := 16) (by bv_omega)]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
            rw [hsr72]
            refine IRReaches.bupd_post ?_
            ir_enter
            ir_materialize_uninit (sret + 4#64) pad4 hpad4
            ir_materialize_uninit (sret + 24#64) pad32 hpad32
            ir_materialize_uninit (sret + 56#64) tail16 htail16
            ir_steps
            simp only [VDec.Lift.abiCallPostSret]
            dsimp only [baseSpec, rootKeyCreateChainSpec, createChainEval]
            rw [hdhZ]; simp only [↓reduceIte, CreateChainResultOwn, SignalProtocolErrorOwn]
            sep_rw [AtomSep.ptsTo_uninit_of_full (ab 0 + 272#64) (leBytes64 1#64),
              AtomSep.ptsTo_uninit_of_full (ab 0 + 280#64) (leBytes64 (word64OfBytesLE (3#8 :: pad15) 0)),
              AtomSep.ptsTo_uninit_of_full (ab 0 + 288#64) (leBytes64 (word64OfBytesLE (3#8 :: pad15) 8))]
            refine Entails.trans ?_ (AtomSep.bupd_intro _)
            simp only [AtomSep.Pure.leBytes64_length]
            have h24 : (ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 280#64) 8 ∗ ptsToUninit (ab 0 + 288#64) 8) =
                ptsToUninit (ab 0 + 272#64) 24 := by
              rw [ptsToUninit_add (addr := ab 0 + 272#64) (m := 8) (n := 16) (by bv_omega),
                ptsToUninit_add (addr := ab 0 + 272#64 + 8#64) (m := 8) (n := 8) (by bv_omega)]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
            rw [← h24]
            refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepExists_intro _ physAvail))
            refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepExists_intro _ slotsAvail))
            refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl))
            have herr : (ptsToU32 sret .full 1#32 ∗ ptsTo (sret + 4#64) .full pad4 ∗
                ptsToU64 (sret + 8#64) .full 0x800000000000000a#64 ∗ ptsToU64 (sret + 16#64) .full 0#64 ∗
                ptsTo (sret + 24#64) .full pad32 ∗ ptsTo (sret + 56#64) .full tail16) ⊢
                ∃ₛ p4 t16 : List (BitVec 8), ⌜sret.toNat + 0x48 ≤ 2 ^ 64 ∧ p4.length = 4 ∧ t16.length = 16⌝ ∗
                  ptsToU32 sret .full 1#32 ∗ ptsTo (sret + 4#64) .full p4 ∗
                  (∃ₛ rv : SpeRuntimeVal, ⌜SpeMatchesModel rv .invalidKeyAgreement⌝ ∗ SignalProtocolErrorValOwn m.Block (sret + 8#64) .full rv) ∗
                  ptsTo (sret + 0x38#64) .full t16 := by
              refine Entails.trans ?_ (sepExists_intro _ pad4)
              refine Entails.trans ?_ (sepExists_intro _ tail16)
              refine pure_sepConj_intro_left ⟨hsret72, hpad4, htail16⟩ ?_
              have hval : (ptsToU64 (sret + 8#64) .full 0x800000000000000a#64 ∗ ptsToU64 (sret + 16#64) .full 0#64 ∗ ptsTo (sret + 24#64) .full pad32) ⊢
                  ∃ₛ rv : SpeRuntimeVal, ⌜SpeMatchesModel rv .invalidKeyAgreement⌝ ∗ SignalProtocolErrorValOwn m.Block (sret + 8#64) .full rv := by
                refine Entails.trans ?_ (sepExists_intro _ (.copy 10 (leBytes64 0#64 ++ pad32)))
                refine pure_sepConj_intro_left (by unfold SpeMatchesModel; exact fun _ h => by cases h) ?_
                unfold SignalProtocolErrorValOwn
                refine pure_sepConj_intro_left ⟨by bv_omega, by decide, by simp [hpad32]⟩ ?_
                rw [show speTagBaseWord + BitVec.ofNat 64 10 = 0x800000000000000a#64 from rfl,
                  ptsTo_append (by simp [hpad32]), AtomSep.Pure.leBytes64_length,
                  show (sret + 8#64) + 8#64 = sret + 16#64 by bv_omega,
                  show (sret + 16#64) + 8#64 = sret + 24#64 by bv_omega]
                exact Entails.rfl
              sep_rw [hval]; sep_perm
            have hword : (8#64 &&& 281474976710655#64 ||| 9223372036854775808#64 ||| 2#64 : BitVec 64) = 0x800000000000000a#64 := by decide
            have hzero : (0#64 &&& 255#64 : BitVec 64) = 0#64 := by decide
            rw [hword, hzero]
            sep_rw [herr]; sep_cancel
          · exfalso; revert hne2; decide
        · exfalso; revert hgt; decide
      · have hdhF : ((x25519Ref ourPriv.bytes theirRk.bytes).toList == List.replicate 32 0#8) = false :=
          Bool.eq_false_iff.mpr hdhZ
        simp only [hdhF, Bool.false_eq_true, ↓reduceIte, RustBoxSliceOwn]
        ir_pure_left _; ir_exists boxPtr; ir_pure_left ⟨_, _, hboxNe, hbox32⟩
        simp only [show (x25519Ref ourPriv.bytes theirRk.bytes).toList.length = 32 from hdh32,
          OfNat.ofNat_ne_zero, ↓reduceIte,
          show ab 0 + 272#64 + 8#64 = ab 0 + 280#64 by bv_omega,
          show ab 0 + 280#64 + 8#64 = ab 0 + 288#64 by bv_omega]
        ir_steps
        ir_branch hne; swap; · exfalso; revert hne; decide
        ir_enter
        ir_sep_rw [AtomSep.ptsTo_uninit_of_full (ab 0 + 272#64) (leBytes64 0#64)]
        ir_sep_rw [AtomSep.ptsTo_uninit_of_full (ab 0 + 280#64) (leBytes64 boxPtr)]
        ir_sep_rw [AtomSep.ptsTo_uninit_of_full (ab 0 + 288#64) (leBytes64 (BitVec.ofNat 64 32))]
        simp only [AtomSep.Pure.leBytes64_length]
        have h176 : (ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 280#64) 8 ∗ ptsToUninit (ab 0 + 288#64) 8 ∗ ptsToUninit (ab 0 + 296#64) 152) ⊢
            ptsToUninit (ab 0 + 272#64) 176 := by
          rw [ptsToUninit_add (addr := ab 0 + 272#64) (m := 8) (n := 168) (by bv_omega),
            ptsToUninit_add (addr := ab 0 + 272#64 + 8#64) (m := 8) (n := 160) (by bv_omega),
            ptsToUninit_add (addr := ab 0 + 272#64 + 8#64 + 8#64) (m := 8) (n := 152) (by bv_omega)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
        ir_sep_apply h176
        ir_sep_apply (show ptsTo a0 dqRk rk ⊢ HkdfSaltMem a0 dqRk (some rk) from Entails.rfl)
        ir_steps
        ir_call (abiCallSpec 5 1 (hkdfExtractSpec F (m.Heap pa1 sa1) (ab 0 + 272#64) a0 boxPtr dqRk .full (some rk) dhBytes)) with _hret1
        · dsimp only [HmacSha256Own, HmacSha256At, HkdfSaltMem]
          ir_exists bufPad; ir_pure_left ⟨_, _, hpad63⟩
          have hhmac144 : (hmacSha256Bytes F prk [] bufPad).length = 144 :=
            hmacSha256Bytes_length F prk [] bufPad hpad63
          rw [show ab 0 + 272#64 + 32#64 = ab 0 + 304#64 by bv_omega,
            ptsTo_split144_u128 (ab 0 + 304#64) (hmacSha256Bytes F prk [] bufPad) hhmac144]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_steps
          ir_sep_rw [AtomSep.ptsTo_uninit_of_full (ab 0 + 272#64) prk]
          rw [hkdfExtractRawBytes_length]
          ir_steps
          have hsym4 : callees.symAddr 4 = roAddr := by
            simp only [callees, roAddr, calleeEnvOfList, protoRootKeyCreateChainMachCFG,
              VDec.Lift.symAddrOfSigs, List.getElem?_cons_succ, List.getElem?_cons_zero,
              AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]
            rfl
          simp only [BitVec.ofInt_ofNat, BitVec.add_assoc, BitVec.reduceAdd, hsym4,
            show BitVec.zeroExtend 64 14#32 = BitVec.ofNat 64 whisperRatchetInfo.length from rfl]
          have hhmac_dst : (ptsTo (ab 0 + 128#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 0)) ∗
              ptsTo (ab 0 + 144#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 16)) ∗
              ptsTo (ab 0 + 160#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 32)) ∗
              ptsTo (ab 0 + 176#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 48)) ∗
              ptsTo (ab 0 + 192#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 64)) ∗
              ptsTo (ab 0 + 208#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 80)) ∗
              ptsTo (ab 0 + 224#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 96)) ∗
              ptsTo (ab 0 + 240#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 112)) ∗
              ptsTo (ab 0 + 256#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 128))) ⊢
              HmacSha256At F (ab 0 + 128#64) .full prk [] := by
            unfold HmacSha256At
            refine Entails.trans ?_ (sepExists_intro _ bufPad)
            refine pure_sepConj_intro_left ⟨by bv_omega, by bv_omega, hpad63⟩ ?_
            rw [ptsTo_split144_u128 (ab 0 + 128#64) (hmacSha256Bytes F prk [] bufPad) hhmac144]
            simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU128]; exact Entails.rfl
          ir_sep_apply hhmac_dst
          have h0_64 : (ptsTo (ab 0) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 16#64) .full (leBytes128 0#128) ∗
              ptsTo (ab 0 + 32#64) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 48#64) .full (leBytes128 0#128)) ⊢
              |==> ptsToUninit (ab 0) 64 := by
            sep_rw [AtomSep.ptsTo_uninit_of_full (ab 0) (leBytes128 0#128),
              AtomSep.ptsTo_uninit_of_full (ab 0 + 16#64) (leBytes128 0#128),
              AtomSep.ptsTo_uninit_of_full (ab 0 + 32#64) (leBytes128 0#128),
              AtomSep.ptsTo_uninit_of_full (ab 0 + 48#64) (leBytes128 0#128)]
            refine Entails.trans ?_ (AtomSep.bupd_intro _)
            simp only [AtomSep.Pure.leBytes128_length]
            rw [ptsToUninit_add (addr := ab 0) (m := 16) (n := 48) (by omega),
              ptsToUninit_add (addr := ab 0 + 16#64) (m := 16) (n := 32) (by bv_omega),
              ptsToUninit_add (addr := ab 0 + 16#64 + 16#64) (m := 16) (n := 16) (by bv_omega)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
          ir_sep_apply h0_64
          ir_sep_apply (show ptsToU64 (ab 0 + 280#64) .full (BitVec.ofNat 64 whisperRatchetInfo.length) ⊢
            ptsToU64 (ab 0 + 272#64 + 8#64) .full (BitVec.ofNat 64 whisperRatchetInfo.length) from by
            rw [show ab 0 + 272#64 + 8#64 = ab 0 + 280#64 by bv_omega]; exact Entails.rfl)
          ir_call (abiCallSpec 4 1 (hkdfExpandMultiInfoSpec F (m.Heap pa1 sa1) (ab 0 + 128#64) (ab 0 + 272#64) roAddr (ab 0) .full .full .discarded prk whisperRatchetInfo 64)) with _hret2
          · dsimp only [HmacSha256At]
            ir_exists bufPad2; ir_pure_left ⟨_, _, hpad63'⟩
            have hhmac144' : (hmacSha256Bytes F prk [] bufPad2).length = 144 :=
              hmacSha256Bytes_length F prk [] bufPad2 hpad63'
            have hokm64 : okm.length = 64 := hkdfExpand_length_64 F prk whisperRatchetInfo
            have hokm_rk32 : (okm.take 32).length = 32 := by simp [hokm64]
            have hokm_ck32 : ((okm.drop 32).take 32).length = 32 := by simp [hokm64]
            have hokm_split : ptsTo (ab 0) .full okm =
                (ptsTo (ab 0) .full (okm.take 32) ∗ ptsTo (ab 0 + 32#64) .full ((okm.drop 32).take 32)) := by
              conv_lhs => rw [← List.take_append_drop 32 okm,
                show okm.drop 32 = (okm.drop 32).take 32 from (List.take_of_length_le (by simp [hokm64])).symm]
              rw [ptsTo_append (by omega), hokm_rk32]
            have hforget_old : (ptsToU128 (ab 0 + 304#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 0) ∗
                ptsToU128 (ab 0 + 320#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 16) ∗
                ptsToU128 (ab 0 + 336#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 32) ∗
                ptsToU128 (ab 0 + 352#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 48) ∗
                ptsToU128 (ab 0 + 368#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 64) ∗
                ptsToU128 (ab 0 + 384#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 80) ∗
                ptsToU128 (ab 0 + 400#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 96) ∗
                ptsToU128 (ab 0 + 416#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 112) ∗
                ptsToU128 (ab 0 + 432#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 128) ∗
                ptsToU64 (ab 0 + 272#64) .full roAddr ∗ ptsToU64 (ab 0 + 272#64 + 8#64) .full (BitVec.ofNat 64 whisperRatchetInfo.length) ∗
                ptsToUninit (ab 0 + 288#64) 16) ⊢ |==> (ptsToUninit (ab 0 + 272#64) 24 ∗ ptsToUninit (ab 0 + 296#64) 152) := by
              have hsp := ptsTo_split144_u128 (ab 0 + 304#64) (hmacSha256Bytes F prk [] bufPad) hhmac144
              simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp
              sep_rw [hsp.symm,
                AtomSep.ptsTo_uninit_of_full (ab 0 + 304#64) (hmacSha256Bytes F prk [] bufPad),
                AtomSep.ptsTo_uninit_of_full (ab 0 + 272#64) (leBytes64 roAddr),
                AtomSep.ptsTo_uninit_of_full (ab 0 + 272#64 + 8#64) (leBytes64 (BitVec.ofNat 64 whisperRatchetInfo.length))]
              refine Entails.trans ?_ (AtomSep.bupd_intro _)
              rw [hhmac144, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length,
                ptsToUninit_add (addr := ab 0 + 272#64) (m := 8) (n := 16) (by bv_omega),
                ptsToUninit_add (addr := ab 0 + 272#64 + 8#64) (m := 8) (n := 8) (by bv_omega),
                ptsToUninit_add (addr := ab 0 + 288#64) (m := 8) (n := 8) (by bv_omega),
                ptsToUninit_add (addr := ab 0 + 296#64) (m := 8) (n := 144) (by bv_omega)]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
            ir_sep_apply hforget_old
            ir_sep_rw [AtomSep.ptsTo_uninit_of_full (ab 0 + 128#64) (hmacSha256Bytes F prk [] bufPad2)]
            rw [hhmac144', hokm_split]
            ir_steps
            ir_branch hbox0
            · exfalso; revert hbox0; decide
            · ir_enter
              ir_sep_rw [AtomSep.ptsTo_uninit_of_full boxPtr dhBytes]
              rw [hdh32]
              ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block boxPtr 32 pa1 sa1 m.freeStackNeed))
              · ir_steps
                refine IRReaches.bupd_post ?_
                ir_enter
                simp only [VDec.Lift.abiCallPostSret]
                dsimp only [baseSpec, rootKeyCreateChainSpec, createChainEval]
                rw [hdhF]; simp only [Bool.false_eq_true, ↓reduceIte, CreateChainResultOwn, ChainKeyAt,
                  AtomSep.Pure.word128OfBytesLE_leBytes128]
                have hclean_all : (ptsTo (ab 0) .full (okm.take 32) ∗ ptsTo (ab 0 + 32#64) .full ((okm.drop 32).take 32) ∗
                    ptsTo (ab 0 + 64#64) .full ((okm.drop 32).take 32) ∗ ptsTo (ab 0 + 96#64) .full (okm.take 32) ∗
                    ptsTo (ab 0 + 128#64) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 144#64) .full (leBytes128 0#128) ∗
                    ptsTo (ab 0 + 160#64) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 176#64) .full (leBytes128 0#128) ∗
                    ptsToUninit (ab 0 + 192#64) 80 ∗
                    ptsTo (ab 0 + 272#64) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 288#64) .full (leBytes128 0#128) ∗
                    ptsTo (ab 0 + 304#64) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 320#64) .full (leBytes128 0#128) ∗
                    ptsToUninit (ab 0 + 336#64) 112) ⊢ |==>
                    (ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 64#64) 64 ∗
                     ptsToUninit (ab 0 + 128#64) 144 ∗ ptsToUninit (ab 0 + 272#64) 24 ∗ ptsToUninit (ab 0 + 296#64) 152) := by
                  sep_rw [AtomSep.ptsTo_uninit_of_full (ab 0) (okm.take 32),
                    AtomSep.ptsTo_uninit_of_full (ab 0 + 32#64) ((okm.drop 32).take 32),
                    AtomSep.ptsTo_uninit_of_full (ab 0 + 64#64) ((okm.drop 32).take 32),
                    AtomSep.ptsTo_uninit_of_full (ab 0 + 96#64) (okm.take 32),
                    AtomSep.ptsTo_uninit_of_full (ab 0 + 128#64) (leBytes128 0#128),
                    AtomSep.ptsTo_uninit_of_full (ab 0 + 144#64) (leBytes128 0#128),
                    AtomSep.ptsTo_uninit_of_full (ab 0 + 160#64) (leBytes128 0#128),
                    AtomSep.ptsTo_uninit_of_full (ab 0 + 176#64) (leBytes128 0#128),
                    AtomSep.ptsTo_uninit_of_full (ab 0 + 272#64) (leBytes128 0#128),
                    AtomSep.ptsTo_uninit_of_full (ab 0 + 288#64) (leBytes128 0#128),
                    AtomSep.ptsTo_uninit_of_full (ab 0 + 304#64) (leBytes128 0#128),
                    AtomSep.ptsTo_uninit_of_full (ab 0 + 320#64) (leBytes128 0#128)]
                  refine Entails.trans ?_ (AtomSep.bupd_intro _)
                  rw [hokm_rk32, hokm_ck32]; simp only [AtomSep.Pure.leBytes128_length]
                  rw [ptsToUninit_add (addr := ab 0) (m := 32) (n := 32) (by omega),
                    ptsToUninit_add (addr := ab 0 + 64#64) (m := 32) (n := 32) (by bv_omega),
                    ptsToUninit_add (addr := ab 0 + 128#64) (m := 16) (n := 128) (by bv_omega),
                    ptsToUninit_add (addr := ab 0 + 128#64 + 16#64) (m := 16) (n := 112) (by bv_omega),
                    ptsToUninit_add (addr := ab 0 + 128#64 + 16#64 + 16#64) (m := 16) (n := 96) (by bv_omega),
                    ptsToUninit_add (addr := ab 0 + 128#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 80) (by bv_omega),
                    ptsToUninit_add (addr := ab 0 + 272#64) (m := 16) (n := 8) (by bv_omega),
                    ptsToUninit_add (addr := ab 0 + 288#64) (m := 8) (n := 8) (by bv_omega),
                    ptsToUninit_add (addr := ab 0 + 296#64) (m := 8) (n := 144) (by bv_omega),
                    ptsToUninit_add (addr := ab 0 + 296#64 + 8#64) (m := 16) (n := 128) (by bv_omega),
                    ptsToUninit_add (addr := ab 0 + 296#64 + 8#64 + 16#64) (m := 16) (n := 112) (by bv_omega)]
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
                have hmerge32 : ∀ (p : BitVec 64) (bs : List (BitVec 8)), bs.length = 32 →
                    (ptsTo p .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
                     ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE (bs.drop 16) 0))) =
                    ptsTo p .full bs := fun p bs h32 => by
                  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [h32]),
                    AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [h32]),
                    List.drop_zero, List.drop_zero, List.take_take, Nat.min_self,
                    List.take_of_length_le (by simp [h32] : (bs.drop 16).length ≤ 16)]
                  conv_rhs => rw [← List.take_append_drop 16 bs]
                  rw [ptsTo_append (by simp [h32]), show (bs.take 16).length = 16 by simp [h32]]
                sep_rw [hclean_all]
                refine Entails.trans ?_ (AtomSep.bupd_intro _)
                refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepExists_intro _ pa1))
                refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepExists_intro _ sa1))
                refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl))
                rw [keyToBytes32_bytesToKey32_of_len32 hokm_ck32]
                have hm1 := hmerge32 (sret + 4#64) (okm.take 32) hokm_rk32
                have hm2 := hmerge32 (sret + 36#64) ((okm.drop 32).take 32) hokm_ck32
                simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm1 hm2
                sep_rw [hm1, hm2]
                have hpack : (ptsToU32 sret .full 0#32 ∗ ptsTo (sret + 4#64) .full (okm.take 32) ∗
                    ptsTo (sret + 36#64) .full ((okm.drop 32).take 32) ∗ ptsToU32 (sret + 68#64) .full 0#32) ⊢
                    (⌜sret.toNat + 72 ≤ 2 ^ 64 ∧ (okm.take 32).length = 32⌝ ∗ ptsToU32 sret .full 0#32 ∗
                     ptsTo (sret + 4#64) .full (okm.take 32) ∗
                     (⌜(sret + 36#64).toNat + 36 ≤ 2 ^ 64⌝ ∗ ptsTo (sret + 36#64) .full ((okm.drop 32).take 32) ∗
                      ptsToU32 (sret + 36#64 + 32#64) .full 0#32)) := by
                  rw [show sret + 36#64 + 32#64 = sret + 68#64 by bv_omega]
                  refine pure_sepConj_intro_left ⟨hsret72, hokm_rk32⟩ ?_
                  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left (by bv_omega) Entails.rfl)))
                  sep_perm
                sep_rw [hpack]; sep_cancel
              · exact ⟨boxPtr, rfl⟩
          · exact ⟨ab 0 + 128#64, ab 0 + 272#64, ab 0, rfl⟩
          · exact ⟨rfl, rfl, rfl, by decide, by decide, by decide, by bv_omega, by bv_omega, by bv_omega, hroBnd, by decide, by omega⟩
        · exact ⟨ab 0 + 272#64, boxPtr, rfl⟩
        · exact ⟨rfl, ⟨rfl, hrkNe, by simp [hrk32], by omega, by omega⟩, rfl, by simp [hdh32], by bv_omega, by bv_omega, by omega, by omega⟩
    · exact ⟨ab 0 + 272#64, rfl⟩
    · exact ⟨rfl, rfl, rfl, by bv_omega, hpa32, hsa32⟩
  cases hpack : VDec.Lift.packArgsSret 3 args with
  | none =>
    change IRReaches _ _ _ _ _ _ (Option.elim (VDec.Lift.packArgsSret 3 args) ⌜False⌝ _ ∗ _) _
    rw [hpack]; dsimp only [Option.elim]; ir_pure_left h; exact h.elim
  | some _ =>
    rcases args with _ | ⟨v8, r0⟩; · simp [VDec.Lift.packArgsSret] at hpack
    cases v8 <;> try simp [VDec.Lift.packArgsSret] at hpack
    rcases r0 with _ | ⟨v0, r1⟩; · simp [VDec.Lift.packArgsAux] at hpack
    cases v0 <;> try simp [VDec.Lift.packArgsAux] at hpack
    rcases r1 with _ | ⟨v1, r2⟩; · simp [VDec.Lift.packArgsAux] at hpack
    cases v1 <;> try simp [VDec.Lift.packArgsAux] at hpack
    rcases r2 with _ | ⟨v2, r3⟩; · simp [VDec.Lift.packArgsAux] at hpack
    cases v2 <;> try simp [VDec.Lift.packArgsAux] at hpack
    rcases r3 with _ | _ <;> try simp [VDec.Lift.packArgsAux] at hpack
    exact hmain _ _ _ _

theorem root_key_create_chain_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (sretPtr rkPtr theirRkPtr ourPrivPtr : BitVec 64) (dqRk dqTrk dqPriv : Dfrac)
    (rk : List (BitVec 8)) (theirRk : PublicKey) (ourPriv : PrivateKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hrkNe : rkPtr ≠ 0#64)
    (hphys : mallocPhysCost 32 ≤ physNeed)
    (hslots : mallocSlotsCost 32 ≤ slotsNeed)
    (hstack : 576 + max (4256 + m.mallocStackNeed) (max 5120 m.freeStackNeed) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (rt : RuntimeSatisfiesModule pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.atomAddr rootKeyCreateChainAtom.id) ctx
      (rootKeyCreateChainSpec m.Heap m.Block (createChainEval F)
        sretPtr rkPtr theirRkPtr ourPrivPtr dqRk dqTrk dqPriv rk theirRk ourPriv
        physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  root_key_create_chain_atom_of_ctx_ok m F sretPtr rkPtr theirRkPtr ourPrivPtr dqRk dqTrk dqPriv
    rk theirRk ourPriv physAvail slotsAvail physNeed slotsNeed stackNeed
    hrkNe hphys hslots hstack hpl rt (Entails.trans hrat protocolRatchetPqxdhCtx_to_rootKeyCreateChain)
    hcore hcrypto hro hrt hm hextCrypto hmemset hbb

theorem root_key_create_chain_sym_of_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (sretPtr rkPtr theirRkPtr ourPrivPtr : BitVec 64) (dqRk dqTrk dqPriv : Dfrac)
    (rk : List (BitVec 8)) (theirRk : PublicKey) (ourPriv : PrivateKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hrkNe : rkPtr ≠ 0#64)
    (hphys : mallocPhysCost 32 ≤ physNeed)
    (hslots : mallocSlotsCost 32 ≤ slotsNeed)
    (hstack : 576 + max (4256 + m.mallocStackNeed) (max 5120 m.freeStackNeed) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (rt : RuntimeSatisfiesModule pl)
    (hrkCtx : ctx ⊢ ProtocolRootKeyCreateChainCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.symAddr rootKeyCreateChainSym) ctx
      (rootKeyCreateChainSpec m.Heap m.Block (createChainEval F)
        sretPtr rkPtr theirRkPtr ourPrivPtr dqRk dqTrk dqPriv rk theirRk ourPriv
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  unfold rootKeyCreateChainSym
  rw [hpl.sym_19]
  exact root_key_create_chain_atom_of_ctx_ok m F sretPtr rkPtr theirRkPtr ourPrivPtr dqRk dqTrk
    dqPriv rk theirRk ourPriv physAvail slotsAvail physNeed slotsNeed stackNeed
    hrkNe hphys hslots hstack hpl rt hrkCtx hcore hcrypto hro hrt hm hextCrypto hmemset hbb

theorem root_key_create_chain_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (sretPtr rkPtr theirRkPtr ourPrivPtr : BitVec 64) (dqRk dqTrk dqPriv : Dfrac)
    (rk : List (BitVec 8)) (theirRk : PublicKey) (ourPriv : PrivateKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hrkNe : rkPtr ≠ 0#64)
    (hphys : mallocPhysCost 32 ≤ physNeed)
    (hslots : mallocSlotsCost 32 ≤ slotsNeed)
    (hstack : 576 + max (4256 + m.mallocStackNeed) (max 5120 m.freeStackNeed) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (rt : RuntimeSatisfiesModule pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.symAddr rootKeyCreateChainSym) ctx
      (rootKeyCreateChainSpec m.Heap m.Block (createChainEval F)
        sretPtr rkPtr theirRkPtr ourPrivPtr dqRk dqTrk dqPriv rk theirRk ourPriv
        physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  root_key_create_chain_sym_of_ctx_ok m F sretPtr rkPtr theirRkPtr ourPrivPtr dqRk dqTrk dqPriv
    rk theirRk ourPriv physAvail slotsAvail physNeed slotsNeed stackNeed
    hrkNe hphys hslots hstack hpl rt (Entails.trans hrat protocolRatchetPqxdhCtx_to_rootKeyCreateChain)
    hcore hcrypto hro hrt hm hextCrypto hmemset hbb

end LibsignalBinary.Proofs.Protocol.RatchetKeys2
