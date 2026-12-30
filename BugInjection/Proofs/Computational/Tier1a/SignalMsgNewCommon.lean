/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.Arm64.Logic.ABI
public import ProofLib.Arm64.V5
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg1
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg3
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d
public import LibsignalBinary.Proofs.Protocol.CoreCurve
public import LibsignalBinary.Proofs.Protocol.DropGlue
public import BugInjection.Proofs.Computational.Tier1a.OtrEncryptMutant
import ProofLib.Arm64
import LibsignalBinary.Specifications.LibsignalSignalMessage

/-!
# Shared ProofLib V5 Helpers for `SignalMessage::new` Mutants (`SignalMsgNewCommon`)

Factors shared pure arithmetic, budget, protobuf wire-header, memory-split,
`SignalMessageResultOwn` packing, V5 callee specs, tail-call symbol splitting,
and entry-`sp` ABI-lifting lemmas used across `SignalMsgNewMutant`,
`WrongSenderNew`, and `WrongReceiverNew`.
-/

public section

set_option autoImplicit false
set_option linter.unusedTactic false

namespace BugInjection.Proofs.Computational.Tier1a.SignalMsgNewCommon

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiFlavor AbiSpec CodeAtomLoaded Dfrac Entails MachineRegs
  SepPersistent SepProp emp ptsTo ptsToU128 ptsToU16 ptsToU32 ptsToU64 ptsToU8
  ptsToUninit ptsToUninit_add ptsTo_append ptsTo_uninit_of_full
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_mono sepConj_mono_left
  sepConj_mono_right sepExists sepExists_elim sepExists_intro sepImp_elim
  sepImp_intro sepOr_elim sepOr_intro_left sepOr_intro_right
)
open AtomSep.ABI.V2 (AtomVeneersLoaded CallSig FnSpecAt atomVeneersLoaded_of_noVeneers)
open AtomSep.ObjLink (CodeAtom LinkPlacement RelocSite relocSiteAt)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rustDeallocSym rustNoAllocShimSpec
)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  IdentityKey PublicKey SignalMessage serializeContent versionByte
)
open CryptoVerification.LibsignalProtoCodec (
  encodeBytesField encodeUint32Field protoSignalCodec
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open CryptoVerification.LibsignalTripleRatchetRepr (addrBytes kindByte)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  IdentityKeyAt OptBoxSliceOwn PublicKeyAt RustBoxSliceOwn RustVecU8Own
  SignalMessageOwn SignalMessageResultOwn vecNoneNicheWord
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (publicKeySerializeSpec)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  VecU8CapOwn bytesMergeStepPhys prostEncodeVarintCapSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  OptU32WordAt OptWireVecSlotAt ProtoWireSignalMessageAt
  ProtoWireSignalMessageHdr WireVecSlot optBytesFieldLen optU32FieldLen
  protoWireSignalMessageEncodedLen varintLen varintLen_bounds
  wireSignalMessageEncodedLenSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 (
  serializeAddressesSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 (
  computeMacPhysAfter computeMacSlotsAfter
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (
  bytesMergeStepPhys_mono mallocPhysCost_le_stepPhys mallocSlotsCost_le_32
  protoWireSignalMessageEncodedLen_eq signalMessageNewPhysNeed
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c (smNewStackNeed)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d (smNewSlotsNeed)
open BugInjection.Proofs.Computational.Tier1a.OtrEncryptMutant (
  signalMessageNewCallSpecOf
)
open ProofLib.V4 (
  AllocaId AllocaSlot BlockId CallConv CallConvId CallConvTable FnRefinesTerm
  LeakModel MachCFG Op SymId Term V4Block V4CallSpec V4Fn Val VarId W envGetList
  wpBlockStep wpBlockTerm wpBlockTerm_ind wpBlockTerm_unfold wpFnTerm wpOps
  wpOps_mono wpTerm
)
open ProofLib.V4.L1 (LocMap PreservedMap SavedLocState)
open ProofLib.V4.L2 (raiseBlock raiseFn raiseFn_blocks_eq_map raiseFn_meta raiseFn_refines_term)
open ProofLib.Core.V5 (MidProg midAllocaRes progArch wpFnTerm_midArch_to_env wpFnTerm_of_call_imp)
open ProofLib.Arm64.V4 (
  Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp Arm64AtomBlockHint
  Arm64AtomCalleeDesc Arm64AtomHints Arm64CallCfg Arm64EnvCtx Arm64Loc
  Arm64StepState FrameChunk FrameChunksAbLayout FrameChunksAbLayoutAt allocaRes
  arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp arm64V4Arch
  abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAllocaAtSp callConvToCallSig?
  checkArm64Atom checkArm64AtomBlock checkArm64AtomBlockInsns
  checkArm64AtomBlockInsnsFastLoop checkArm64AtomBlocksAux
  checkArm64AtomCall26D64Rem checkArm64AtomCall26OpsRem
  checkArm64AtomHeaderFor checkArm64AtomJumpTableRem checkArm64AtomNonRelocStepFast
  checkArm64AtomSelfCall checkArm64AtomSwitch checkArm64AtomSwitchFast
  checkArm64AtomTailBr checkArm64AtomTailBrFast checkArm64AtomTailJump26AllocRem
  checkArm64AtomTailJump26Rem checkArm64Fallthrough
  checkArm64TailCallTerm checkArm64Term checkTermD64Spills checkTermFreeSlots
  fnUsesTlsBase frameChunkAllocaOff frameChunksCallerSp
  readCallConvArgs word32OfRem
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ExtSoundAtSp machCallWpAtSp machEnvCtxAtSp
  machEnvCtxAtSp_fnSpecAt midAllocaRes_arm64_eq
  wpProgCall_empty_entails_machCallWpAtSp
)

/-! ## 1. Unified Budget, Length, & BitVec Arithmetic Lemmas -/

@[expose] def smNewPaB (pa addrPhys : Nat) : Nat :=
  pa - addrPhys - mallocPhysCost 33

@[expose] def smNewSaB (sa addrSlots : Nat) : Nat :=
  sa - addrSlots - mallocSlotsCost 33

@[expose] def smNewPaC (c pa addrPhys : Nat) : Nat :=
  if c = 0 then smNewPaB pa addrPhys else smNewPaB pa addrPhys - mallocPhysCost c

@[expose] def smNewSaC (c sa addrSlots : Nat) : Nat :=
  if c = 0 then smNewSaB sa addrSlots else smNewSaB sa addrSlots - mallocSlotsCost c

@[expose] def smNewPaD (c p pa addrPhys : Nat) : Nat :=
  if p = 0 then smNewPaC c pa addrPhys else smNewPaC c pa addrPhys - mallocPhysCost p

@[expose] def smNewSaD (c p sa addrSlots : Nat) : Nat :=
  if p = 0 then smNewSaC c sa addrSlots else smNewSaC c sa addrSlots - mallocSlotsCost p

/-- Bundled heap/slot budget inequalities for `SignalMessage::new`.
Kept as a `structure` so `omega` does not ingest 18 `Nat.sub` inequalities on unrelated goals. -/
structure SmNewBudgets (ctLen pqLen cap physAvail slotsAvail addrPhys addrSlots : Nat) : Prop where
  paAddr : addrPhys ≤ physAvail
  saAddr : addrSlots ≤ slotsAvail
  pa33 : mallocPhysCost 33 ≤ physAvail - addrPhys
  sa33 : mallocSlotsCost 33 ≤ slotsAvail - addrSlots
  paCt : mallocPhysCost ctLen ≤ smNewPaB physAvail addrPhys
  saCt : mallocSlotsCost ctLen ≤ smNewSaB slotsAvail addrSlots
  paPq : mallocPhysCost pqLen ≤ smNewPaC ctLen physAvail addrPhys
  saPq : mallocSlotsCost pqLen ≤ smNewSaC ctLen slotsAvail addrSlots
  paCap : mallocPhysCost cap ≤ smNewPaD ctLen pqLen physAvail addrPhys
  saCap : mallocSlotsCost cap ≤ smNewSaD ctLen pqLen slotsAvail addrSlots
  paMac : 2 * mallocPhysCost 33 + mallocPhysCost ctLen + mallocPhysCost pqLen ≤
    smNewPaD ctLen pqLen physAvail addrPhys - mallocPhysCost cap
  saMac : 2 * mallocSlotsCost 33 + mallocSlotsCost ctLen + mallocSlotsCost pqLen ≤
    smNewSaD ctLen pqLen slotsAvail addrSlots - mallocSlotsCost cap
  paOutCt : mallocPhysCost ctLen ≤
    computeMacPhysAfter (smNewPaD ctLen pqLen physAvail addrPhys - mallocPhysCost cap)
  saOutCt : mallocSlotsCost ctLen ≤
    computeMacSlotsAfter (smNewSaD ctLen pqLen slotsAvail addrSlots - mallocSlotsCost cap)
  paOutPq : mallocPhysCost pqLen ≤
    computeMacPhysAfter (smNewPaD ctLen pqLen physAvail addrPhys - mallocPhysCost cap) -
      mallocPhysCost ctLen
  saOutPq : mallocSlotsCost pqLen ≤
    computeMacSlotsAfter (smNewSaD ctLen pqLen slotsAvail addrSlots - mallocSlotsCost cap) -
      mallocSlotsCost ctLen
  paFin : physAvail - signalMessageNewPhysNeed ctLen pqLen ≤
    computeMacPhysAfter (smNewPaD ctLen pqLen physAvail addrPhys - mallocPhysCost cap) -
      mallocPhysCost ctLen - mallocPhysCost pqLen
  saFin : slotsAvail - smNewSlotsNeed ≤
    computeMacSlotsAfter (smNewSaD ctLen pqLen slotsAvail addrSlots - mallocSlotsCost cap) -
      mallocSlotsCost ctLen - mallocSlotsCost pqLen

theorem smNew_budgets_ok (ctLen pqLen cap physAvail slotsAvail addrPhys addrSlots : Nat)
    (hap : addrPhys ≤ 1081344) (has : addrSlots ≤ 32)
    (hcap_le : cap ≤ ctLen + pqLen + 256)
    (hphys : signalMessageNewPhysNeed ctLen pqLen ≤ physAvail)
    (hslots : smNewSlotsNeed ≤ slotsAvail) :
    SmNewBudgets ctLen pqLen cap physAvail slotsAvail addrPhys addrSlots := by
  have hp33 : mallocPhysCost 33 ≤ 1081344 := by decide
  have hs33 : mallocSlotsCost 33 ≤ 32 := mallocSlotsCost_le_32 33
  have hpc := mallocPhysCost_le_stepPhys ctLen
  have hpp := mallocPhysCost_le_stepPhys pqLen
  have hpcap : mallocPhysCost cap ≤ bytesMergeStepPhys (ctLen + pqLen + 256) :=
    Nat.le_trans (mallocPhysCost_le_stepPhys cap) (bytesMergeStepPhys_mono hcap_le)
  have hsc := mallocSlotsCost_le_32 ctLen
  have hsp := mallocSlotsCost_le_32 pqLen
  have hscap := mallocSlotsCost_le_32 cap
  have hall :
      let paEnc := smNewPaD ctLen pqLen physAvail addrPhys - mallocPhysCost cap
      let saEnc := smNewSaD ctLen pqLen slotsAvail addrSlots - mallocSlotsCost cap
      addrPhys ≤ physAvail ∧ addrSlots ≤ slotsAvail ∧
      mallocPhysCost 33 ≤ physAvail - addrPhys ∧ mallocSlotsCost 33 ≤ slotsAvail - addrSlots ∧
      mallocPhysCost ctLen ≤ smNewPaB physAvail addrPhys ∧
        mallocSlotsCost ctLen ≤ smNewSaB slotsAvail addrSlots ∧
      mallocPhysCost pqLen ≤ smNewPaC ctLen physAvail addrPhys ∧
        mallocSlotsCost pqLen ≤ smNewSaC ctLen slotsAvail addrSlots ∧
      mallocPhysCost cap ≤ smNewPaD ctLen pqLen physAvail addrPhys ∧
        mallocSlotsCost cap ≤ smNewSaD ctLen pqLen slotsAvail addrSlots ∧
      2 * mallocPhysCost 33 + mallocPhysCost ctLen + mallocPhysCost pqLen ≤ paEnc ∧
      2 * mallocSlotsCost 33 + mallocSlotsCost ctLen + mallocSlotsCost pqLen ≤ saEnc ∧
      mallocPhysCost ctLen ≤ computeMacPhysAfter paEnc ∧
        mallocSlotsCost ctLen ≤ computeMacSlotsAfter saEnc ∧
      mallocPhysCost pqLen ≤ computeMacPhysAfter paEnc - mallocPhysCost ctLen ∧
        mallocSlotsCost pqLen ≤ computeMacSlotsAfter saEnc - mallocSlotsCost ctLen ∧
      physAvail - signalMessageNewPhysNeed ctLen pqLen ≤
        computeMacPhysAfter paEnc - mallocPhysCost ctLen - mallocPhysCost pqLen ∧
      slotsAvail - smNewSlotsNeed ≤
        computeMacSlotsAfter saEnc - mallocSlotsCost ctLen - mallocSlotsCost pqLen := by
    dsimp only [smNewPaD, smNewSaD, smNewPaC, smNewSaC, smNewPaB, smNewSaB]
    unfold signalMessageNewPhysNeed at hphys ⊢
    unfold smNewSlotsNeed at hslots ⊢
    unfold computeMacPhysAfter computeMacSlotsAfter
    generalize (1081344 : Nat) = K at hphys hap hp33 ⊢
    generalize mallocPhysCost 33 = m33 at hp33 ⊢
    generalize mallocSlotsCost 33 = s33 at hs33 ⊢
    generalize mallocPhysCost ctLen = mc at hpc ⊢
    generalize mallocPhysCost pqLen = mp at hpp ⊢
    generalize mallocPhysCost cap = mcap at hpcap ⊢
    generalize bytesMergeStepPhys ctLen = bc at hphys hpc ⊢
    generalize bytesMergeStepPhys pqLen = bp at hphys hpp ⊢
    generalize bytesMergeStepPhys (ctLen + pqLen + 256) = bcap at hphys hpcap ⊢
    generalize mallocSlotsCost ctLen = sc at hsc ⊢
    generalize mallocSlotsCost pqLen = sp at hsp ⊢
    generalize mallocSlotsCost cap = scap at hscap ⊢
    by_cases hc0 : ctLen = 0 <;> by_cases hp0 : pqLen = 0 <;>
      simp only [hc0, hp0, ↓reduceIte] <;>
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
              by omega, by omega, by omega, by omega, by omega, by omega,
              by omega, by omega, by omega, by omega, by omega, by omega⟩
  exact ⟨hall.1, hall.2.1, hall.2.2.1, hall.2.2.2.1, hall.2.2.2.2.1,
    hall.2.2.2.2.2.1, hall.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.1,
    hall.2.2.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.2.2.1,
    hall.2.2.2.2.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.2.2.2.2.1,
    hall.2.2.2.2.2.2.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem smNew_mallocPhys18_le : mallocPhysCost 18 ≤ 1081344 := by decide
theorem smNew_mallocPhys36_le : mallocPhysCost 36 ≤ 1081344 := by decide
theorem smNew_encVar33_len : (encodeVarint 33#64).length = 1 := by decide
theorem smNew_encVar18_len : (encodeVarint 18#64).length = 1 := by decide
theorem smNew_pkSer_len (pk : PublicKey) : pk.serialize.length = 33 := by
  simp [PublicKey.serialize]

theorem smNew_wireLen_le (hdr : ProtoWireSignalMessageHdr) (ctLen pqLen : Nat)
    (hrk : hdr.ratchetKey.map WireVecSlot.len = some 33)
    (hct : hdr.ciphertext.map WireVecSlot.len = some ctLen)
    (hpq : hdr.pqRatchet.map WireVecSlot.len = (if pqLen = 0 then none else some pqLen))
    (haddr : ∀ s, hdr.addresses = some s → s.len ≤ 36) :
    protoWireSignalMessageEncodedLen hdr ≤ ctLen + pqLen + 135 := by
  unfold protoWireSignalMessageEncodedLen
  have h1 : optBytesFieldLen (hdr.ratchetKey.map WireVecSlot.len) ≤ 44 := by
    rw [hrk]; dsimp only [optBytesFieldLen]; have := (varintLen_bounds 33#64).2; omega
  have h2 : optU32FieldLen hdr.counter ≤ 11 := by
    cases hdr.counter with
    | none => simp [optU32FieldLen]
    | some v => dsimp only [optU32FieldLen]; have := (varintLen_bounds (v.zeroExtend 64)).2; omega
  have h3 : optU32FieldLen hdr.previousCounter ≤ 11 := by
    cases hdr.previousCounter with
    | none => simp [optU32FieldLen]
    | some v => dsimp only [optU32FieldLen]; have := (varintLen_bounds (v.zeroExtend 64)).2; omega
  have h4 : optBytesFieldLen (hdr.ciphertext.map WireVecSlot.len) ≤ 11 + ctLen := by
    rw [hct]; dsimp only [optBytesFieldLen]
    have := (varintLen_bounds (BitVec.ofNat 64 ctLen)).2; omega
  have h5 : optBytesFieldLen (hdr.pqRatchet.map WireVecSlot.len) ≤ 11 + pqLen := by
    rw [hpq]; split
    · simp [optBytesFieldLen]
    · dsimp only [optBytesFieldLen]
      have := (varintLen_bounds (BitVec.ofNat 64 pqLen)).2; omega
  have h6 : optBytesFieldLen (hdr.addresses.map WireVecSlot.len) ≤ 47 := by
    cases ha : hdr.addresses with
    | none => simp [optBytesFieldLen]
    | some s =>
      dsimp only [Option.map, optBytesFieldLen]
      have hs := haddr s ha
      have := (varintLen_bounds (BitVec.ofNat 64 s.len)).2; omega
  omega

theorem smNew_content_len_eq (ver : BitVec 8) (srk : PublicKey)
    (counter prevCounter : BitVec 32) (ct pqMsg : List (BitVec 8))
    (serializedAddrs : Option (List (BitVec 8))) (addrLen : Nat)
    (rkPtr ctTmpPtr pqTmpPtr addrBufPtr : BitVec 64)
    (haddrLen : ∀ bs, serializedAddrs = some bs → bs.length = addrLen) :
    let hdr : ProtoWireSignalMessageHdr :=
      { ratchetKey := some ⟨33, rkPtr, 33⟩
        ciphertext := some ⟨ct.length, ctTmpPtr, ct.length⟩
        pqRatchet := if pqMsg.isEmpty then none else some ⟨pqMsg.length, pqTmpPtr, pqMsg.length⟩
        addresses := serializedAddrs.map fun _ => ⟨addrLen, addrBufPtr, addrLen⟩
        counter := some counter
        previousCounter := some prevCounter }
    (serializeContent protoSignalCodec ver srk counter prevCounter ct pqMsg
      serializedAddrs).length = 1 + protoWireSignalMessageEncodedLen hdr := by
  intro hdr
  have hp := protoWireSignalMessageEncodedLen_eq hdr
    { ratchetKey := some srk.serialize, counter := some counter,
      previousCounter := some prevCounter, ciphertext := some ct,
      pqRatchet := if pqMsg.isEmpty then none else some pqMsg,
      addresses := serializedAddrs }
    (by simp [hdr, PublicKey.serialize]) rfl rfl rfl
    (by dsimp only [hdr]; cases pqMsg <;> rfl)
    (by dsimp only [hdr]; cases h : serializedAddrs with
        | none => rfl | some bs => simp [haddrLen bs h])
  unfold serializeContent; simp [hp]; omega

theorem smNew_cap_le_63 (ctLen pqLen cap : Nat)
    (hct : ctLen ≤ MAX_MALLOC_REQ) (hpq : pqLen ≤ MAX_MALLOC_REQ)
    (hcap : cap ≤ ctLen + pqLen + 144) :
    cap < 2 ^ 63 ∧ cap ≤ MAX_MALLOC_REQ + MAX_MALLOC_REQ + 144 := by
  have hmax : MAX_MALLOC_REQ < 2 ^ 58 := by decide
  omega

theorem smNew_bv64_sub_ofNat (a b : Nat) (ha : a < 2 ^ 63) (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : a % 2 ^ 64 = a := Nat.mod_eq_of_lt (by omega)
  have h2 : b % 2 ^ 64 = b := Nat.mod_eq_of_lt (by omega)
  have h3 : (a - b) % 2 ^ 64 = a - b := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, h1, h2, h3,
    show (2 ^ 64 - b + a) % 2 ^ 64 = (2 ^ 64 + (a - b)) % 2 ^ 64 by congr 1; omega,
    Nat.add_mod_left, h3]

theorem smNew_bv64_add_bound (p : BitVec 64) (a b cap : Nat)
    (h1 : p.toNat + cap ≤ 2 ^ 64) (h2 : a + b ≤ cap) :
    (p + BitVec.ofNat 64 a).toNat + b ≤ 2 ^ 64 := by
  by_cases hb : b = 0
  · subst hb; have := (p + BitVec.ofNat 64 a).isLt; omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : p.toNat + a < 2 ^ 64)]
    omega

theorem smNew_append_bytes_check (cap len n : Nat) (hcap : cap < 2 ^ 63)
    (hle : len + n ≤ cap) :
    ((AtomSep.subPState (BitVec.ofNat 64 n)
      (BitVec.ofNat 64 cap - BitVec.ofNat 64 len)).c &&
      !(BitVec.ofNat 64 n == BitVec.ofNat 64 cap - BitVec.ofNat 64 len)) = false := by
  rw [smNew_bv64_sub_ofNat cap len hcap (by omega)]
  simp only [AtomSep.subPState_c, BitVec.le_def, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : cap - len < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  by_cases heq : n = cap - len
  · simp [heq]
  · simp [show ¬(cap - len ≤ n) by omega]

theorem smNew_sub_ne_zero (cap len : Nat) (hcap : cap < 2 ^ 63) (hlt : len < cap) :
    (BitVec.ofNat 64 cap == BitVec.ofNat 64 len) = false := by
  rw [beq_eq_false_iff_ne]; intro h
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at ht
  omega

theorem smNew_sub_ge_check (cap len k : Nat) (hcap : cap < 2 ^ 63)
    (hk : k < 2 ^ 63) (hle : len + k + 1 ≤ cap) :
    ((AtomSep.subPState (BitVec.ofNat 64 cap - BitVec.ofNat 64 len)
      (BitVec.ofNat 64 k)).c &&
      !(BitVec.ofNat 64 cap - BitVec.ofNat 64 len == BitVec.ofNat 64 k)) = true := by
  rw [smNew_bv64_sub_ofNat cap len hcap (by omega)]
  simp only [AtomSep.subPState_c, BitVec.le_def, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : cap - len < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  have hne : (BitVec.ofNat 64 (cap - len) == BitVec.ofNat 64 k) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at ht
    omega
  simp [hne, show k ≤ cap - len by omega]

theorem smNew_add_one_z_false (n : Nat) (h : n < 2 ^ 63) :
    (AtomSep.addPState (BitVec.ofNat 64 n) 1#64).z = false := by
  simp only [AtomSep.addPState, AtomSep.AddWithCarry, Bool.false_eq_true,
    ↓reduceIte, beq_eq_false_iff_ne]
  intro h0
  have ht := congrArg BitVec.toNat h0
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat] at ht
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 65)] at ht
  omega

theorem smNew_add_one_ne_zero (n : Nat) (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n + 1#64 == 0#64) = false := by
  rw [beq_eq_false_iff_ne]; intro h0
  have ht := congrArg BitVec.toNat h0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
    show (0#64 : BitVec 64).toNat = 0 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
  omega

theorem smNew_ofNat_ne_zero (n : Nat) (h : n < 2 ^ 63) (hnz : n ≠ 0) :
    (BitVec.ofNat 64 n == 0#64) = false := by
  rw [beq_eq_false_iff_ne]; intro h0
  have ht := congrArg BitVec.toNat h0
  rw [BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl,
    Nat.mod_eq_of_lt (by omega)] at ht
  omega

theorem smNew_ofNat64_bit63_false {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n)[63] = false := by
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact Nat.testBit_lt_two_pow h

theorem smNew_ofNat64_getLsbD63_false {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).getLsbD 63 = false := by
  rw [BitVec.getLsbD_eq_getElem (by decide)]
  exact smNew_ofNat64_bit63_false h

theorem smNew_addPState_c_false (n : Nat) (h : n < 2 ^ 63) :
    (AtomSep.addPState (BitVec.ofNat 64 n) 1#64).c = false := by
  rw [AtomSep.addPState_c, BitVec.toNat_ofNat,
    show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact decide_eq_false (by omega)

theorem smNew_subPState_add9_c_true (n : Nat) (h : n + 9 < 2 ^ 63) :
    (AtomSep.subPState (BitVec.ofNat 64 n + 9#64) (BitVec.ofNat 64 n + 1#64)).c = true := by
  simp only [AtomSep.subPState_c, BitVec.le_def]
  have h1 : (BitVec.ofNat 64 n + 1#64).toNat = n + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h9 : (BitVec.ofNat 64 n + 9#64).toNat = n + 9 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (9#64 : BitVec 64).toNat = 9 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h9]; simp

theorem smNew_subPState_hi_false (n : Nat) (h : n + 9 < 2 ^ 63) :
    ((AtomSep.subPState (BitVec.ofNat 64 n) 0x7ffffffffffffffe#64).c &&
      !(BitVec.ofNat 64 n == 0x7ffffffffffffffe#64)) = false := by
  have hc : (AtomSep.subPState (BitVec.ofNat 64 n) 0x7ffffffffffffffe#64).c = false := by
    simp only [AtomSep.subPState_c, BitVec.le_def]
    exact decide_eq_false (by
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
      omega)
  rw [hc]; rfl

theorem smNew_bv64_ugt_append_false (cap len n : Nat) (hcap : cap < 2 ^ 63)
    (hle : len + n ≤ cap) :
    BitVec.ult (BitVec.ofNat 64 cap - BitVec.ofNat 64 len) (BitVec.ofNat 64 n) = false := by
  rw [smNew_bv64_sub_ofNat cap len hcap (by omega)]
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap - len < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  exact decide_eq_false (by omega)

theorem smNew_versionByte_eq (ver : BitVec 8) :
    BitVec.truncate 8 (4#32 ||| ((ver.zeroExtend 32) <<< 4)) = versionByte ver := by
  revert ver; decide

theorem smNew_ver_trunc8_zext32 (ver : BitVec 8) :
    BitVec.truncate 8 (ver.zeroExtend 32) = ver := by revert ver; decide

theorem smNew_ver_trunc32_zext64 (ver : BitVec 8) :
    BitVec.truncate 32 (ver.zeroExtend 64) = ver.zeroExtend 32 := by revert ver; decide

theorem smNew_ver_byte_orr4 (ver : BitVec 8) :
    BitVec.truncate 8 (4#32 ||| BitVec.zeroExtend 32 ver <<< (4 % 32)) = versionByte ver := by
  revert ver; decide

/-! ## 2. Memory Packing, Splitting, & Uninit Helpers -/

theorem smNew_stackArgs6_split (sp v0 v1 v2 v3 v4 v5 : BitVec 64) :
    ptsTo sp .full
      (leBytes64 v0 ++ leBytes64 v1 ++ leBytes64 v2 ++ leBytes64 v3 ++
        leBytes64 v4 ++ leBytes64 v5) =
      (ptsToU64 sp .full v0 ∗ ptsToU64 (sp + 8#64) .full v1 ∗
        ptsToU64 (sp + 16#64) .full v2 ∗ ptsToU64 (sp + 24#64) .full v3 ∗
        ptsToU64 (sp + 32#64) .full v4 ∗ ptsToU64 (sp + 40#64) .full v5) := by
  have hl : ∀ v : BitVec 64, (leBytes64 v).length = 8 := AtomSep.Pure.leBytes64_length
  unfold ptsToU64
  simp only [List.append_assoc]
  rw [ptsTo_append (by simp [hl]), hl, ptsTo_append (by simp [hl]), hl,
    ptsTo_append (by simp [hl]), hl, ptsTo_append (by simp [hl]), hl,
    ptsTo_append (by simp [hl]), hl]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem smNew_u64_pack_u32 (lo hi : BitVec 32) :
    leBytes64 (lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 32)) =
      leBytes32 lo ++ leBytes32 hi := by
  apply List.ext_getElem
  · simp [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length]
  · intro i hi1 _
    have hi8 : i < 8 := by simpa [AtomSep.Pure.leBytes64_length] using hi1
    interval_cases i <;> simp [leBytes64, leBytes32] <;>
      (ext j hj; interval_cases j <;> simp)

theorem smNew_u128_pack_u64 (lo hi : BitVec 64) :
    leBytes128 (lo.zeroExtend 128 ||| (hi.zeroExtend 128 <<< 64)) =
      leBytes64 lo ++ leBytes64 hi := by
  apply List.ext_getElem
  · simp [AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes64_length]
  · intro i hi1 _
    have hi16 : i < 16 := by simpa [AtomSep.Pure.leBytes128_length] using hi1
    interval_cases i <;> simp [leBytes128, leBytes64] <;>
      (ext j hj; interval_cases j <;> simp)

theorem smNew_u32_pair_of_pack (p : BitVec 64) (lo hi : BitVec 32) :
    ptsToU64 p .full (lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 32)) =
      (ptsToU32 p .full lo ∗ ptsToU32 (p + 4#64) .full hi) := by
  unfold ptsToU64 ptsToU32
  rw [smNew_u64_pack_u32, ptsTo_append (by simp [AtomSep.Pure.leBytes32_length]),
    AtomSep.Pure.leBytes32_length]

theorem smNew_u64_pair_eq_u128 (p : BitVec 64) (lo hi : BitVec 64) :
    (ptsToU64 p .full lo ∗ ptsToU64 (p + 8#64) .full hi) =
      ptsToU128 p .full (lo.zeroExtend 128 ||| (hi.zeroExtend 128 <<< 64)) := by
  unfold ptsToU128 ptsToU64
  rw [smNew_u128_pack_u64, ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]),
    AtomSep.Pure.leBytes64_length]

theorem smNew_ptsTo_split32_2Q (p : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (h32 : bs.length = 32) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗
        ptsToU128 (p + 16#64) dq (word128OfBytesLE bs 16)) := by
  unfold ptsToU128
  have h1 : leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]; simp
  have h2 : leBytes128 (word128OfBytesLE bs 16) = bs.drop 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      List.take_of_length_le (by simp [h32])]
  conv_lhs => rw [← List.take_append_drop 16 bs]
  rw [ptsTo_append (by simp [h32]), List.length_take_of_le (by omega), h1, h2]

theorem smNew_ptsTo_split18_Q_H (p : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (h18 : bs.length = 18) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗
        ptsToU16 (p + 16#64) dq (word16OfBytesLE bs 16)) := by
  unfold ptsToU128 ptsToU16
  have h1 : leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]; simp
  have h2 : leBytes16 (word16OfBytesLE bs 16) = bs.drop 16 := by
    rw [AtomSep.Pure.leBytes16_word16OfBytesLE (by omega),
      List.take_of_length_le (by simp [h18])]
  conv_lhs => rw [← List.take_append_drop 16 bs]
  rw [ptsTo_append (by simp [h18]), List.length_take_of_le (by omega), h1, h2]

theorem smNew_ptsTo_split16_2U64 (p : BitVec 64) (bs : List (BitVec 8))
    (h16 : bs.length = 16) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (p + 8#64) .full (word64OfBytesLE bs 8)) := by
  unfold ptsToU64
  have h1 : leBytes64 (word64OfBytesLE bs 0) = bs.take 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]; simp
  have h2 : leBytes64 (word64OfBytesLE bs 8) = bs.drop 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      List.take_of_length_le (by simp [h16])]
  conv_lhs => rw [← List.take_append_drop 8 bs]
  rw [ptsTo_append (by simp [h16]), List.length_take_of_le (by omega), h1, h2]

theorem smNew_ptsToU32_lowByte (p : BitVec 64) (dq : Dfrac) (v : BitVec 32) :
    ptsToU32 p dq v =
      (ptsToU8 p dq (v.truncate 8) ∗ ptsTo (p + 1#64) dq (leBytes32 v).tail) := by
  unfold ptsToU32 ptsToU8
  have hcons : leBytes32 v = [v.truncate 8] ++ (leBytes32 v).tail := by
    unfold leBytes32
    simp only [List.cons_append, List.nil_append, List.tail_cons,
      List.cons.injEq, and_true]
    ext i hi; simp [BitVec.getElem_extractLsb']
  rw [hcons, ptsTo_append (by simp [leBytes32])]; rfl

theorem smNew_ptsTo_sid17 (p : BitVec 64) (dq : Dfrac)
    (sid : Bool × List.Vector (BitVec 8) 16) :
    ptsTo p dq (kindByte sid.1 :: sid.2.toList) =
      (ptsToU8 p dq (kindByte sid.1) ∗
        ptsToU128 (p + 1#64) dq (word128OfBytesLE sid.2.toList 0)) := by
  have h16 : sid.2.toList.length = 16 := sid.2.toList_length
  unfold ptsToU8 ptsToU128
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega),
    show kindByte sid.1 :: sid.2.toList = [kindByte sid.1] ++ sid.2.toList from rfl,
    ptsTo_append (by simp [h16])]; rfl

theorem smNew_ptsTo_addr18 (p : BitVec 64)
    (sid : Bool × List.Vector (BitVec 8) 16) (dev : BitVec 8) :
    (ptsToU8 p .full (kindByte sid.1) ∗
      ptsToU128 (p + 1#64) .full (word128OfBytesLE sid.2.toList 0) ∗
      ptsToU8 (p + 17#64) .full dev) =
    ptsTo p .full (addrBytes sid dev) := by
  have h16 : sid.2.toList.length = 16 := sid.2.toList_length
  unfold addrBytes ptsToU8 ptsToU128
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega),
    show kindByte sid.1 :: (sid.2.toList ++ [dev]) =
      [kindByte sid.1] ++ (sid.2.toList ++ [dev]) from rfl,
    ptsTo_append (by simp [h16]), ptsTo_append (by simp [h16])]
  simp only [List.length_singleton, h16, BitVec.add_assoc, BitVec.reduceAdd]

theorem smNew_ptsToU64_of_len8 (p : BitVec 64) (bs : List (BitVec 8))
    (h8 : bs.length = 8) :
    ptsTo p .full bs = ptsToU64 p .full (word64OfBytesLE bs 0) := by
  unfold ptsToU64
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

lemma smNew_optSlot_uninit (p : BitVec 64) (s : Option WireVecSlot) :
    OptWireVecSlotAt p .full s ⊢ |==> ptsToUninit p 24 := by
  cases s with
  | none =>
    dsimp only [OptWireVecSlotAt]
    refine AtomSep.sepExists_elim fun t => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
    have h1 := ptsTo_uninit_of_full p (leBytes64 vecNoneNicheWord)
    have h2 := ptsTo_uninit_of_full (p + 8#64) t
    rw [AtomSep.Pure.leBytes64_length] at h1; rw [ht] at h2
    have hm : (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 16) ⊢ ptsToUninit p 24 :=
      Entails.of_eq (ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide)).symm
    exact Entails.trans (AtomSep.sepConj_mono h1 h2)
      (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono hm))
  | some v =>
    dsimp only [OptWireVecSlotAt]
    refine pure_sepConj_elim_left fun _ => ?_
    have h1 := ptsTo_uninit_of_full p (leBytes64 (BitVec.ofNat 64 v.cap))
    have h2 := ptsTo_uninit_of_full (p + 8#64) (leBytes64 v.bufPtr)
    have h3 := ptsTo_uninit_of_full (p + 16#64) (leBytes64 (BitVec.ofNat 64 v.len))
    rw [AtomSep.Pure.leBytes64_length] at h1 h2 h3
    have hm1 : (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) ⊢
        ptsToUninit (p + 8#64) 16 := by
      have := (ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by decide)).symm
      rw [BitVec.add_assoc] at this; exact Entails.of_eq this
    have hm2 : (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 16) ⊢ ptsToUninit p 24 :=
      Entails.of_eq (ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide)).symm
    have h23 : (ptsToU64 (p + 8#64) .full v.bufPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 v.len)) ⊢
        |==> ptsToUninit (p + 8#64) 16 :=
      Entails.trans (AtomSep.sepConj_mono h2 h3)
        (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono hm1))
    exact Entails.trans (AtomSep.sepConj_mono h1 h23)
      (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono hm2))

lemma smNew_optU32_uninit (p : BitVec 64) (v : BitVec 32) :
    OptU32WordAt p .full (some v) ⊢ |==> ptsToUninit p 8 := by
  dsimp only [OptU32WordAt]
  refine pure_sepConj_elim_left fun _ => ?_
  have h1 := ptsTo_uninit_of_full p (leBytes32 1#32)
  have h2 := ptsTo_uninit_of_full (p + 4#64) (leBytes32 v)
  rw [AtomSep.Pure.leBytes32_length] at h1 h2
  have hm : (ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 4) ⊢ ptsToUninit p 8 :=
    Entails.of_eq (ptsToUninit_add (addr := p) (m := 4) (n := 4) (by decide)).symm
  exact Entails.trans (AtomSep.sepConj_mono h1 h2)
    (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono hm))

lemma smNew_protoWire_uninit (p : BitVec 64)
    (hdr : ProtoWireSignalMessageHdr) (c pc : BitVec 32)
    (hc : hdr.counter = some c) (hpc : hdr.previousCounter = some pc) :
    ProtoWireSignalMessageAt p .full hdr ⊢ |==> ptsToUninit p 112 := by
  unfold ProtoWireSignalMessageAt; rw [hc, hpc]
  refine pure_sepConj_elim_left fun _ => ?_
  have h1 := smNew_optSlot_uninit p hdr.ratchetKey
  have h2 := smNew_optSlot_uninit (p + 0x18#64) hdr.ciphertext
  have h3 := smNew_optSlot_uninit (p + 0x30#64) hdr.pqRatchet
  have h4 := smNew_optSlot_uninit (p + 0x48#64) hdr.addresses
  have h5 := smNew_optU32_uninit (p + 0x60#64) c
  have h6 := smNew_optU32_uninit (p + 0x68#64) pc
  have hm : (ptsToUninit p 24 ∗ ptsToUninit (p + 0x18#64) 24 ∗
      ptsToUninit (p + 0x30#64) 24 ∗ ptsToUninit (p + 0x48#64) 24 ∗
      ptsToUninit (p + 0x60#64) 8 ∗ ptsToUninit (p + 0x68#64) 8) ⊢
      ptsToUninit p 112 := by
    have ha1 := (ptsToUninit_add (addr := p + 0x60#64) (m := 8) (n := 8) (by decide)).symm
    have ha2 := (ptsToUninit_add (addr := p + 0x48#64) (m := 24) (n := 16) (by decide)).symm
    have ha3 := (ptsToUninit_add (addr := p + 0x30#64) (m := 24) (n := 40) (by decide)).symm
    have ha4 := (ptsToUninit_add (addr := p + 0x18#64) (m := 24) (n := 64) (by decide)).symm
    have ha5 := (ptsToUninit_add (addr := p) (m := 24) (n := 88) (by decide)).symm
    rw [show p + 0x60#64 + BitVec.ofNat 64 8 = p + 0x68#64 by bv_omega] at ha1
    rw [show p + 0x48#64 + BitVec.ofNat 64 24 = p + 0x60#64 by bv_omega] at ha2
    rw [show p + 0x30#64 + BitVec.ofNat 64 24 = p + 0x48#64 by bv_omega] at ha3
    rw [show p + 0x18#64 + BitVec.ofNat 64 24 = p + 0x30#64 by bv_omega] at ha4
    rw [show p + BitVec.ofNat 64 24 = p + 0x18#64 by bv_omega] at ha5
    rw [ha1, ha2, ha3, ha4, ha5]; exact Entails.rfl
  have bp : ∀ {A B C D : SepProp}, (A ⊢ |==> C) → (B ⊢ |==> D) → (A ∗ B ⊢ |==> (C ∗ D)) :=
    fun hA hB => Entails.trans (AtomSep.sepConj_mono hA hB) (AtomSep.bupd_sepConj _ _)
  exact Entails.trans (bp h1 (bp h2 (bp h3 (bp h4 (bp h5 h6))))) (AtomSep.bupd_mono hm)

/-! ## 3. Shared `ProtoWireSignalMessageAt`, `VecU8CapOwn`, & `SignalMessageResultOwn` Packers -/

theorem smNew_pack_optU32 (p : BitVec 64) (v : BitVec 32) (hp : p.toNat + 8 ≤ 2 ^ 64) :
    ptsToU64 p .full (1#64 ||| (v.zeroExtend 64 <<< 32)) ⊢ OptU32WordAt p .full (some v) := by
  unfold OptU32WordAt
  rw [show (1#64 : BitVec 64) = (1#32 : BitVec 32).zeroExtend 64 from rfl,
    smNew_u32_pair_of_pack]
  exact pure_sepConj_intro_left hp Entails.rfl

theorem smNew_pack_optSlot_some (p bufPtr : BitVec 64) (len : Nat)
    (hp : p.toNat + 24 ≤ 2 ^ 64) (hlen : len < 2 ^ 63) :
    (ptsToU64 p .full (BitVec.ofNat 64 len) ∗
      ptsToU64 (p + 8#64) .full bufPtr ∗
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 len)) ⊢
    OptWireVecSlotAt p .full (some ⟨len, bufPtr, len⟩) := by
  dsimp only [OptWireVecSlotAt]
  exact pure_sepConj_intro_left ⟨hp, hlen, hlen⟩ Entails.rfl

theorem smNew_pack_optSlot_none_words (p w1 w2 : BitVec 64) (hp : p.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 p .full vecNoneNicheWord ∗
      ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
    OptWireVecSlotAt p .full none := by
  dsimp only [OptWireVecSlotAt]
  refine Entails.trans ?_ (sepExists_intro _ (leBytes64 w1 ++ leBytes64 w2))
  refine pure_sepConj_intro_left ⟨hp, by simp [AtomSep.Pure.leBytes64_length]⟩ ?_
  unfold ptsToU64
  rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length,
    BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]
  sep_perm

theorem smNew_pack_optSlot_none_bytes (p : BitVec 64) (tail16 : List (BitVec 8))
    (hp : p.toNat + 24 ≤ 2 ^ 64) (ht : tail16.length = 16) :
    (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail16) ⊢
    OptWireVecSlotAt p .full none := by
  dsimp only [OptWireVecSlotAt]
  refine Entails.trans ?_ (sepExists_intro _ tail16)
  exact pure_sepConj_intro_left ⟨hp, ht⟩ Entails.rfl

theorem smNew_init_vec0 (vecPtr serPtr : BitVec 64) (cap : Nat) (ver : BitVec 8)
    (hv : vecPtr.toNat + 24 ≤ 2 ^ 64) (hcap1 : 1 ≤ cap) (hcap63 : cap < 2 ^ 63)
    (hserNe : serPtr ≠ 0#64) (hserBd : serPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full serPtr ∗
      ptsToU64 (vecPtr + 16#64) .full 1#64 ∗
      ptsToU8 serPtr .full (versionByte ver) ∗
      ptsToUninit (serPtr + 1#64) (cap - 1)) ⊢
    VecU8CapOwn vecPtr serPtr cap [versionByte ver] := by
  unfold VecU8CapOwn ptsToU8
  exact pure_sepConj_intro_left ⟨hv, by simp; omega, by omega, hcap63, hserNe, hserBd⟩ Entails.rfl

/-- Optional address buffer ownership parameterized by address byte length `addrLen`. -/
@[expose] def smNewOptAddrBufOwn (block : BitVec 64 → Nat → SepProp) (addrLen : Nat)
    (addrBufPtr : BitVec 64) (addrs : Option (List (BitVec 8))) : SepProp :=
  Option.elim addrs emp (fun ab_ => ptsTo addrBufPtr .full ab_ ∗ block addrBufPtr addrLen)

/-- Unified `SignalMessageResultOwn` packer supporting empty/non-empty `ct`/`pqMsg`
and `none` or `some` (`addrLen`-byte) `addrs`. -/
theorem smNew_pack_resultOwn
    (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (ver : BitVec 8) (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg content mac : List (BitVec 8))
    (addrs : Option (List (BitVec 8))) (addrLen : Nat)
    (pqOutPtr ctOutPtr serPtr addrOutPtr addrOutLen : BitVec 64)
    (pad7 : List (BitVec 8))
    (hsret120 : sretPtr.toNat + 120 ≤ 2 ^ 64) (hpad7 : pad7.length = 7)
    (hct63 : ct.length < 2 ^ 63) (hpq63 : pqMsg.length < 2 ^ 63)
    (hserLen63 : content.length + 8 < 2 ^ 63) (hmac8 : mac.length = 8)
    (hct0 : ct.length = 0 → ctOutPtr = 1#64)
    (hctNz : ct.length ≠ 0 → ctOutPtr ≠ 0#64 ∧ ctOutPtr.toNat + ct.length ≤ 2 ^ 64)
    (hpq0 : pqMsg.length = 0 → pqOutPtr = 1#64)
    (hpqNz : pqMsg.length ≠ 0 → pqOutPtr ≠ 0#64 ∧ pqOutPtr.toNat + pqMsg.length ≤ 2 ^ 64)
    (hserNe : serPtr ≠ 0#64) (hserBd : serPtr.toNat + (content.length + 8) ≤ 2 ^ 64)
    (ha0 : addrs = none → addrOutPtr = 0#64)
    (haSome : ∀ ab_, addrs = some ab_ →
      addrLen ≠ 0 ∧ addrLen < 2 ^ 63 ∧ addrOutPtr ≠ 0#64 ∧
      addrOutPtr.toNat + addrLen ≤ 2 ^ 64 ∧ ab_.length = addrLen ∧
      addrOutLen = BitVec.ofNat 64 addrLen) :
    (ptsToU64 sretPtr .full (BitVec.ofNat 64 pqMsg.length) ∗
      ptsToU64 (sretPtr + 8#64) .full pqOutPtr ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
      (if pqMsg.length = 0 then emp else ptsTo pqOutPtr .full pqMsg ∗ block pqOutPtr pqMsg.length) ∗
      ptsToU64 (sretPtr + 24#64) .full ctOutPtr ∗
      ptsToU64 (sretPtr + 32#64) .full (BitVec.ofNat 64 ct.length) ∗
      (if ct.length = 0 then emp else ptsTo ctOutPtr .full ct ∗ block ctOutPtr ct.length) ∗
      ptsToU64 (sretPtr + 40#64) .full serPtr ∗
      ptsToU64 (sretPtr + 48#64) .full (BitVec.ofNat 64 (content.length + 8)) ∗
      ptsTo serPtr .full (content ++ mac) ∗
      block serPtr (content.length + 8) ∗
      ptsTo (sretPtr + 56#64) .full srk.bytes.toList ∗
      ptsToU64 (sretPtr + 88#64) .full addrOutPtr ∗
      ptsToU64 (sretPtr + 96#64) .full addrOutLen ∗
      smNewOptAddrBufOwn block addrLen addrOutPtr addrs ∗
      ptsToU64 (sretPtr + 104#64) .full
        (counter.zeroExtend 64 ||| (prevCounter.zeroExtend 64 <<< 32)) ∗
      ptsToU8 (sretPtr + 112#64) .full ver ∗
      ptsTo (sretPtr + 113#64) .full pad7) ⊢
    SignalMessageResultOwn block sretPtr .full (.ok
      ({ messageVersion := ver, senderRatchetKey := srk, counter := counter,
         previousCounter := prevCounter, ciphertext := ct, pqRatchet := pqMsg,
         addresses := addrs, serialized := content ++ mac }, addrs)) := by
  dsimp only [SignalMessageResultOwn, SignalMessageOwn]
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine pure_sepConj_intro_left ⟨hsret120, hpad7⟩ ?_
  have hpq_own : (ptsToU64 sretPtr .full (BitVec.ofNat 64 pqMsg.length) ∗
      ptsToU64 (sretPtr + 8#64) .full pqOutPtr ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
      (if pqMsg.length = 0 then emp else ptsTo pqOutPtr .full pqMsg ∗ block pqOutPtr pqMsg.length)) ⊢
      RustVecU8Own block sretPtr .full pqMsg := by
    unfold RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ pqMsg.length)
    refine Entails.trans ?_ (sepExists_intro _ pqOutPtr)
    by_cases hp0 : pqMsg.length = 0
    · have h1 := hpq0 hp0
      refine pure_sepConj_intro_left ⟨by omega, by omega, hpq63, by rw [h1]; decide,
        by rw [h1, hp0]; decide⟩ ?_
      simp only [hp0, ↓reduceIte]; sep_perm
    · obtain ⟨hne, hbd⟩ := hpqNz hp0
      refine pure_sepConj_intro_left ⟨by omega, by omega, hpq63, hne, hbd⟩ ?_
      simp only [hp0, Nat.sub_self, AtomSep.ptsToUninit_zero, ↓reduceIte]; sep_perm
  have hct_own : (ptsToU64 (sretPtr + 24#64) .full ctOutPtr ∗
      ptsToU64 (sretPtr + 32#64) .full (BitVec.ofNat 64 ct.length) ∗
      (if ct.length = 0 then emp else ptsTo ctOutPtr .full ct ∗ block ctOutPtr ct.length)) ⊢
      RustBoxSliceOwn block (sretPtr + 0x18#64) .full ct := by
    unfold RustBoxSliceOwn
    refine Entails.trans ?_ (sepExists_intro _ ctOutPtr)
    rw [show (0x18#64 : BitVec 64) = 24#64 from rfl,
      show (sretPtr + 24#64) + 8#64 = sretPtr + 32#64 by bv_omega]
    by_cases hc0 : ct.length = 0
    · have h1 := hct0 hc0
      refine pure_sepConj_intro_left ⟨by bv_omega, hct63, by rw [h1]; decide,
        by rw [h1, hc0]; decide⟩ ?_
      simp only [hc0, ↓reduceIte]; sep_perm
    · obtain ⟨hne, hbd⟩ := hctNz hc0
      refine pure_sepConj_intro_left ⟨by bv_omega, hct63, hne, hbd⟩ ?_
      simp only [hc0, ↓reduceIte]; sep_perm
  have hser_len : (content ++ mac).length = content.length + 8 := by
    rw [List.length_append, hmac8]
  have hser_own : (ptsToU64 (sretPtr + 40#64) .full serPtr ∗
      ptsToU64 (sretPtr + 48#64) .full (BitVec.ofNat 64 (content.length + 8)) ∗
      ptsTo serPtr .full (content ++ mac) ∗ block serPtr (content.length + 8)) ⊢
      RustBoxSliceOwn block (sretPtr + 0x28#64) .full (content ++ mac) := by
    unfold RustBoxSliceOwn
    refine Entails.trans ?_ (sepExists_intro _ serPtr)
    rw [hser_len, show (0x28#64 : BitVec 64) = 40#64 from rfl,
      show (sretPtr + 40#64) + 8#64 = sretPtr + 48#64 by bv_omega]
    refine pure_sepConj_intro_left ⟨by bv_omega, hserLen63, hserNe, hserBd⟩ ?_
    simp only [show content.length + 8 ≠ 0 by omega, ↓reduceIte]; sep_perm
  have haddr_own : (ptsToU64 (sretPtr + 88#64) .full addrOutPtr ∗
      ptsToU64 (sretPtr + 96#64) .full addrOutLen ∗
      smNewOptAddrBufOwn block addrLen addrOutPtr addrs) ⊢
      OptBoxSliceOwn block (sretPtr + 0x58#64) .full addrs := by
    rw [show (0x58#64 : BitVec 64) = 88#64 from rfl]
    cases ha : addrs with
    | none =>
      dsimp only [OptBoxSliceOwn, smNewOptAddrBufOwn, Option.elim]
      refine Entails.trans ?_ (sepExists_intro _ (leBytes64 addrOutLen))
      rw [ha0 ha, show (sretPtr + 88#64) + 8#64 = sretPtr + 96#64 by bv_omega]
      refine pure_sepConj_intro_left ⟨by bv_omega, AtomSep.Pure.leBytes64_length _⟩ ?_
      unfold ptsToU64; sep_perm
    | some ab_ =>
      dsimp only [OptBoxSliceOwn, RustBoxSliceOwn, smNewOptAddrBufOwn, Option.elim]
      obtain ⟨hnz, hlt, hne, hbd, hlen, hword⟩ := haSome ab_ ha
      refine Entails.trans ?_ (sepExists_intro _ addrOutPtr)
      rw [hlen, hword, show (sretPtr + 88#64) + 8#64 = sretPtr + 96#64 by bv_omega]
      refine pure_sepConj_intro_left ⟨by bv_omega, hlt, hne, hbd⟩ ?_
      simp only [hnz, ↓reduceIte]; sep_perm
  have hcnt_own : ptsToU64 (sretPtr + 104#64) .full
      (counter.zeroExtend 64 ||| (prevCounter.zeroExtend 64 <<< 32)) =
      (ptsToU32 (sretPtr + 0x68#64) .full counter ∗
        ptsToU32 (sretPtr + 0x6c#64) .full prevCounter) := by
    rw [smNew_u32_pair_of_pack,
      show (sretPtr + 104#64) + 4#64 = sretPtr + 0x6c#64 by bv_omega,
      show (0x68#64 : BitVec 64) = 104#64 from rfl]
  have hpk_own : ptsTo (sretPtr + 56#64) .full srk.bytes.toList ⊢
      PublicKeyAt (sretPtr + 0x38#64) .full srk := by
    unfold PublicKeyAt; rw [show (0x38#64 : BitVec 64) = 56#64 from rfl]
    exact pure_sepConj_intro_left (by bv_omega) Entails.rfl
  sep_rw [hpq_own, hct_own, hser_own, hpk_own, haddr_own, Entails.of_eq hcnt_own]
  rw [show (0x70#64 : BitVec 64) = 112#64 from rfl,
    show (0x71#64 : BitVec 64) = 113#64 from rfl]
  sep_perm

/-! ## 4. Unified ProofLib V5 Harness, Stack Bounds, & Tail-Call Dealloc -/

theorem smNew_stackNeed_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (frameSize : Nat) (hfr : frameSize ≤ 416) :
    smNewStackNeed m - frameSize ≤ frameSize + (smNewStackNeed m - frameSize) ∧
    m.mallocStackNeed ≤ smNewStackNeed m - frameSize ∧
    m.freeStackNeed ≤ smNewStackNeed m - frameSize ∧
    1104 ≤ smNewStackNeed m - frameSize ∧
    128 + Nat.max 1104 m.mallocStackNeed ≤ smNewStackNeed m - frameSize ∧
    496 + Nat.max 4640 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed) ≤
      smNewStackNeed m - frameSize ∧
    64 + m.mallocStackNeed ≤ smNewStackNeed m - frameSize ∧
    64 ≤ smNewStackNeed m - frameSize := by
  unfold smNewStackNeed; simp only [Nat.max_def]
  repeat (split <;> try omega)

/-! ### 4a. Dual-Use Tail-Call Symbol Splitter (`__rust_dealloc` as `Op.call` and `Term.tailCall`) -/

/-- Fresh symbol id used for the tail-call copy of `__rust_dealloc` so normal
    `Op.call deallocSym` sites do not demand `allocaRes` reclamation. -/
@[expose] def smNewTailDeallocSym : SymId := 99

@[expose] def splitTailSymTerm (deallocSym tailSym : SymId) : Term → Term
  | .tailCall s c args =>
      if s == deallocSym then .tailCall tailSym c args else .tailCall s c args
  | t => t

@[expose] def splitTailSymBlock (deallocSym tailSym : SymId) (b : V4Block) : V4Block :=
  { b with term := splitTailSymTerm deallocSym tailSym b.term }

@[expose] def splitTailSymFn (deallocSym tailSym : SymId) (fn : V4Fn) : V4Fn :=
  { fn with blocks := fn.blocks.map (splitTailSymBlock deallocSym tailSym) }

@[expose] def splitTailSymHints (deallocSym tailSym : SymId)
    (hints : Arm64AtomHints) : Arm64AtomHints :=
  { hints with
    callees := hints.callees ++
      (hints.callees.filter fun c => c.sym == deallocSym).map fun c =>
        { c with sym := tailSym } }

private theorem list_find?_append_eq_left {α : Type} (l1 l2 : List α) (p : α → Bool)
    (hNone : ∀ x ∈ l2, p x = false) :
    (l1 ++ l2).find? p = l1.find? p := by
  induction l1 with
  | nil =>
      simp only [List.nil_append, List.find?_nil]
      induction l2 with
      | nil => rfl
      | cons y ys ih =>
          simp only [List.find?_cons, hNone y (List.mem_cons_self ..)]
          exact ih fun z hz => hNone z (List.mem_cons_of_mem _ hz)
  | cons x xs ih =>
      simp only [List.cons_append, List.find?_cons]
      cases p x <;> [exact ih; rfl]

private theorem list_find?_splitTailSym_orig (cs : List Arm64AtomCalleeDesc)
    (deallocSym tailSym sym : SymId) (hNe : sym ≠ tailSym)
    (q : Arm64AtomCalleeDesc → Bool) :
    (cs ++ (cs.filter (fun c : Arm64AtomCalleeDesc => c.sym == deallocSym)).map
        (fun c : Arm64AtomCalleeDesc => { c with sym := tailSym })).find?
        (fun c => (c.sym == sym) && q c) =
      cs.find? (fun c => (c.sym == sym) && q c) := by
  apply list_find?_append_eq_left
  intro x hx
  rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
  have hbeq : (tailSym == sym) = false := beq_false_of_ne hNe.symm
  simp only [hbeq, Bool.false_and]

private theorem list_find?_splitTailSym_tail (cs : List Arm64AtomCalleeDesc)
    (deallocSym tailSym : SymId) (hFresh : ∀ c ∈ cs, c.sym ≠ tailSym)
    (q : Arm64AtomCalleeDesc → Bool)
    (hq : ∀ c, q { c with sym := tailSym } = q c) :
    (cs ++ (cs.filter (fun c : Arm64AtomCalleeDesc => c.sym == deallocSym)).map
        (fun c : Arm64AtomCalleeDesc => { c with sym := tailSym })).find?
        (fun c => (c.sym == tailSym) && q c) =
      (cs.find? (fun c => (c.sym == deallocSym) && q c)).map fun c =>
        { c with sym := tailSym } := by
  have hLeftNone : cs.find? (fun c => (c.sym == tailSym) && q c) = none := by
    rw [List.find?_eq_none]
    intro c hc
    have hne : (c.sym == tailSym) = false := beq_false_of_ne (hFresh c hc)
    simp [hne]
  rw [List.find?_append, hLeftNone, Option.none_or]
  clear hLeftNone
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      have hFresh' : ∀ x ∈ cs, x.sym ≠ tailSym := fun x hx => hFresh x (List.mem_cons_of_mem _ hx)
      by_cases hEq : c.sym == deallocSym
      · simp only [List.filter_cons, hEq, ↓reduceIte, List.map_cons, List.find?_cons,
          beq_self_eq_true, Bool.true_and, hq c]
        cases q c
        · dsimp only; exact ih hFresh'
        · rfl
      · simp only [List.filter_cons, hEq, Bool.false_eq_true, ↓reduceIte, List.find?_cons,
          Bool.false_and]
        exact ih hFresh'

theorem fnUsesTlsBase_splitTailSymFn (deallocSym tailSym : SymId) (fn : V4Fn) :
    fnUsesTlsBase (splitTailSymFn deallocSym tailSym fn) = fnUsesTlsBase fn := by
  unfold fnUsesTlsBase splitTailSymFn
  rw [List.any_map]
  rfl

private theorem checkTermFreeSlots_splitTailSym (blocks : List Arm64AtomBlockHint)
    (initFreeSlots freeSlots : List Int) (deallocSym tailSym : SymId) (t : Term) :
    checkTermFreeSlots blocks initFreeSlots freeSlots (splitTailSymTerm deallocSym tailSym t) =
      checkTermFreeSlots blocks initFreeSlots freeSlots t := by
  cases t with
  | tailCall s c args =>
      simp only [splitTailSymTerm]
      split <;> rfl
  | _ => rfl

private theorem checkTermD64Spills_splitTailSym (blocks : List Arm64AtomBlockHint)
    (d64Spills : List (Arm64Loc × Int)) (deallocSym tailSym : SymId) (t : Term) :
    checkTermD64Spills blocks d64Spills (splitTailSymTerm deallocSym tailSym t) =
      checkTermD64Spills blocks d64Spills t := by
  cases t with
  | tailCall s c args =>
      simp only [splitTailSymTerm]
      split <;> rfl
  | _ => rfl

private theorem checkArm64TailCallTerm_splitTailSym (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (insn : Instr) (st : Arm64StepState) (ops : List Op)
    (deallocSym tailSym : SymId) (t : Term) :
    checkArm64TailCallTerm ccTable cc insn st ops (splitTailSymTerm deallocSym tailSym t) =
      checkArm64TailCallTerm ccTable cc insn st ops t := by
  cases t with
  | tailCall s c args =>
      simp only [splitTailSymTerm]
      split <;> cases insn <;> cases ops <;> rfl
  | _ => rfl

private theorem list_find?_append_of_some {α : Type} {l1 l2 : List α} {p : α → Bool} {x : α}
    (h : l1.find? p = some x) :
    (l1 ++ l2).find? p = some x := by
  rw [List.find?_append, h]; rfl

private theorem checkArm64AtomTailJump26Rem_splitTailSym
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (initFreeSlots : List Int) (off : Nat) (r : RelocSite)
    (w0 : BitVec 32) (st : Arm64StepState) (freeSlots : List Int)
    (remOps : List Op) (deallocSym tailSym : SymId) (term : Term)
    (hNoTailAlloc : hints.tailAllocCallees = [])
    (hFresh : ∀ c ∈ hints.callees, c.sym ≠ tailSym)
    (hTermNe : ∀ c args, term ≠ .tailCall tailSym c args) :
    checkArm64AtomTailJump26Rem ccTable cc (splitTailSymHints deallocSym tailSym hints)
        initFreeSlots off r w0 st freeSlots remOps (splitTailSymTerm deallocSym tailSym term) =
      checkArm64AtomTailJump26Rem ccTable cc hints initFreeSlots off r w0 st freeSlots remOps term := by
  have hAlloc1 :
      checkArm64AtomTailJump26AllocRem ccTable cc (splitTailSymHints deallocSym tailSym hints)
        initFreeSlots off r w0 st freeSlots remOps (splitTailSymTerm deallocSym tailSym term) = false := by
    unfold checkArm64AtomTailJump26AllocRem splitTailSymHints
    cases hints.goFpRedZone with
    | true => rfl
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases remOps with
        | cons _ _ => rfl
        | nil =>
            cases term <;> try rfl
            simp only [splitTailSymTerm]; split <;> simp [hNoTailAlloc]
  have hAlloc2 :
      checkArm64AtomTailJump26AllocRem ccTable cc hints initFreeSlots off r w0 st freeSlots remOps term = false := by
    unfold checkArm64AtomTailJump26AllocRem
    cases hints.goFpRedZone with
    | true => rfl
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases remOps <;> cases term <;> simp [hNoTailAlloc]
  unfold checkArm64AtomTailJump26Rem
  rw [hAlloc1, hAlloc2]
  simp only [splitTailSymHints, hNoTailAlloc, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  cases remOps with
  | cons _ _ => rfl
  | nil =>
      cases term with
      | tailCall s c args =>
          have hNeTail : s ≠ tailSym := fun h => hTermNe c args (h ▸ rfl)
          simp only [splitTailSymTerm]
          by_cases hEq : s == deallocSym
          · simp only [hEq, ↓reduceIte]
            have hs : s = deallocSym := eq_of_beq hEq
            rw [hs]
            have hFind := list_find?_splitTailSym_tail hints.callees deallocSym tailSym hFresh
              (fun d => (d.ccId == c) && (d.target == r.target) && (d.addend == r.addend))
              (fun _ => rfl)
            simp only [Bool.and_assoc] at hFind ⊢
            rw [hFind]
            cases hints.callees.find? _ <;> rfl
          · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
            have hFind := list_find?_splitTailSym_orig hints.callees deallocSym tailSym s hNeTail
              (fun d => (d.ccId == c) && (d.target == r.target) && (d.addend == r.addend))
            simp only [Bool.and_assoc] at hFind ⊢
            rw [hFind]
      | _ => rfl

private theorem checkArm64AtomCall26D64Rem_splitTailSym_some
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r : RelocSite) (w0 : BitVec 32)
    (st st' : Arm64StepState) (op : Op) (deallocSym tailSym : SymId)
    (h : checkArm64AtomCall26D64Rem ccTable cc hints off r w0 st op = some st') :
    checkArm64AtomCall26D64Rem ccTable cc (splitTailSymHints deallocSym tailSym hints) off r w0 st op =
      some st' := by
  cases op with
  | call s c args =>
      unfold checkArm64AtomCall26D64Rem at h ⊢
      dsimp only at h ⊢
      cases hFind : hints.callees.find? (fun d => (d.sym == s) && (d.ccId == c) &&
          (d.target == r.target) && (d.addend == r.addend)) with
      | none => rw [hFind] at h; cases h
      | some desc =>
          rw [hFind] at h
          simp only [splitTailSymHints]
          rw [list_find?_append_of_some hFind]
          exact h
  | _ => cases h

private theorem checkArm64AtomCall26OpsRem_splitTailSym_some
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r : RelocSite) (w0 : BitVec 32)
    (st st' : Arm64StepState) (remOps opsRest : List Op) (deallocSym tailSym : SymId)
    (h : checkArm64AtomCall26OpsRem ccTable cc hints off r w0 st remOps = some (st', opsRest)) :
    checkArm64AtomCall26OpsRem ccTable cc (splitTailSymHints deallocSym tailSym hints)
        off r w0 st remOps = some (st', opsRest) := by
  cases remOps with
  | nil => cases h
  | cons op rest =>
      cases op with
      | call s c args =>
          unfold checkArm64AtomCall26OpsRem at h ⊢
          dsimp only at h ⊢
          cases hD64 : checkArm64AtomCall26D64Rem ccTable cc hints off r w0 st (.call s c args) with
          | none => rw [hD64] at h; cases h
          | some stMid =>
              rw [hD64] at h
              rw [checkArm64AtomCall26D64Rem_splitTailSym_some ccTable cc hints off r w0 st stMid
                (.call s c args) deallocSym tailSym hD64]
              cases hFind : hints.callees.find? (fun d => (d.sym == s) && (d.ccId == c) &&
                  (d.target == r.target) && (d.addend == r.addend)) with
              | none => rw [hFind] at h; cases h
              | some desc =>
                  rw [hFind] at h
                  simp only [splitTailSymHints]
                  rw [list_find?_append_of_some hFind]
                  exact h
      | _ => cases h

private theorem checkArm64AtomSelfCall_splitTailSym
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (disp : BitVec 64) (st : Arm64StepState)
    (op : Op) (deallocSym tailSym : SymId)
    (hDeallocNotSelf : ∀ c ∈ hints.callees, c.sym = deallocSym → c.target ≠ .atom atom.id 0) :
    checkArm64AtomSelfCall atom ccTable cc (splitTailSymHints deallocSym tailSym hints)
        off disp st op =
      checkArm64AtomSelfCall atom ccTable cc hints off disp st op := by
  unfold checkArm64AtomSelfCall
  cases op with
  | call s c args =>
      simp only [splitTailSymHints]
      have hFind :
          (hints.callees ++ (hints.callees.filter (fun d : Arm64AtomCalleeDesc => d.sym == deallocSym)).map
              (fun d : Arm64AtomCalleeDesc => { d with sym := tailSym })).find?
            (fun d => (d.sym == s) && (d.ccId == c) &&
              (d.target == AtomSep.ObjLink.TargetRef.atom atom.id 0) && (d.addend == 0)) =
          hints.callees.find?
            (fun d => (d.sym == s) && (d.ccId == c) &&
              (d.target == AtomSep.ObjLink.TargetRef.atom atom.id 0) && (d.addend == 0)) := by
        apply list_find?_append_eq_left
        intro x hx
        rcases List.mem_map.mp hx with ⟨d, hdFilt, rfl⟩
        rcases List.mem_filter.mp hdFilt with ⟨hdMem, hdSym⟩
        have hTgtNe := hDeallocNotSelf d hdMem (eq_of_beq hdSym)
        have hTgtFalse : (d.target == .atom atom.id 0) = false := beq_false_of_ne hTgtNe
        simp [hTgtFalse]
      simp only [Bool.and_assoc] at hFind ⊢
      rw [hFind]
      rfl
  | _ => rfl

private theorem checkArm64AtomNonRelocStepFast_splitTailSym
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (localBaseOff : Option Int) (anyBlkD64 forbidTpidr : Bool)
    (n curOff : Nat) (w : BitVec 32) (remRest : List (BitVec 8))
    (insn : Instr) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op)
    (deallocSym tailSym : SymId)
    (hDeallocNotSelf : ∀ c ∈ hints.callees, c.sym = deallocSym → c.target ≠ .atom atom.id 0) :
    checkArm64AtomNonRelocStepFast atom ccTable cc (splitTailSymHints deallocSym tailSym hints)
        localBaseOff anyBlkD64 forbidTpidr n curOff w remRest insn st freeSlots d64Spills remOps =
      checkArm64AtomNonRelocStepFast atom ccTable cc hints
        localBaseOff anyBlkD64 forbidTpidr n curOff w remRest insn st freeSlots d64Spills remOps := by
  have hSelfCall : ∀ disp op,
      checkArm64AtomSelfCall atom ccTable cc (splitTailSymHints deallocSym tailSym hints)
          curOff disp st op =
        checkArm64AtomSelfCall atom ccTable cc hints curOff disp st op :=
    fun disp op => checkArm64AtomSelfCall_splitTailSym atom ccTable cc hints curOff disp st op
      deallocSym tailSym hDeallocNotSelf
  unfold checkArm64AtomNonRelocStepFast
  split <;> try rfl
  cases remOps with
  | nil => rfl
  | cons op opsRest => simp only [hSelfCall]

private theorem checkArm64AtomTailBr_splitTailSym
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (insn : Instr) (st : Arm64StepState)
    (remOps : List Op) (deallocSym tailSym : SymId) (term : Term) :
    checkArm64AtomTailBr ccTable cc (splitTailSymHints deallocSym tailSym hints)
        off insn st remOps (splitTailSymTerm deallocSym tailSym term) =
      checkArm64AtomTailBr ccTable cc hints off insn st remOps term := by
  unfold checkArm64AtomTailBr splitTailSymHints
  cases term with
  | tailCall s c args =>
      simp only [splitTailSymTerm]
      cases (s == deallocSym) <;> simp only [Bool.false_eq_true, ↓reduceIte]
  | _ => rfl

private theorem checkArm64AtomSwitch_splitTailSym
    (atom : CodeAtom) (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (off : Nat) (insn : Instr) (st : Arm64StepState)
    (remOps : List Op) (deallocSym tailSym : SymId) (term : Term) :
    checkArm64AtomSwitch atom (splitTailSymHints deallocSym tailSym hints)
        mcfg0 entryLocs blkSpOff blkSaved blkRetState off insn st remOps
        (splitTailSymTerm deallocSym tailSym term) =
      checkArm64AtomSwitch atom hints
        mcfg0 entryLocs blkSpOff blkSaved blkRetState off insn st remOps term := by
  unfold checkArm64AtomSwitch splitTailSymHints
  cases term with
  | tailCall s c args =>
      simp only [splitTailSymTerm]
      cases (s == deallocSym) <;> simp only [Bool.false_eq_true, ↓reduceIte]
  | _ => rfl

set_option maxHeartbeats 600000 in
private theorem checkArm64AtomBlockInsnsFastLoop_splitTailSym
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr) (initFreeSlots : List Int)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (localBaseOff : Option Int) (anyBlkD64 forbidTpidr : Bool)
    (deallocSym tailSym : SymId) (term : Term)
    (hNoTailAlloc : hints.tailAllocCallees = [])
    (hFresh : ∀ c ∈ hints.callees, c.sym ≠ tailSym)
    (hDeallocNotSelf : ∀ c ∈ hints.callees, c.sym = deallocSym → c.target ≠ .atom atom.id 0)
    (hTermNe : ∀ c args, term ≠ .tailCall tailSym c args) :
    ∀ (n curOff : Nat) (prevW? : Option (BitVec 32)) (remBytes : List (BitVec 8))
      (st : Arm64StepState) (freeSlots : List Int) (d64Spills : List (Arm64Loc × Int))
      (remOps : List Op),
      checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints
          mcfg0 initFreeSlots entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64
          forbidTpidr term n curOff prevW? remBytes st freeSlots d64Spills remOps = true →
      checkArm64AtomBlockInsnsFastLoop atom ccTable cc (splitTailSymHints deallocSym tailSym hints)
          mcfg0 initFreeSlots entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64
          forbidTpidr (splitTailSymTerm deallocSym tailSym term) n curOff prevW? remBytes st
          freeSlots d64Spills remOps = true := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro curOff prevW? remBytes st freeSlots d64Spills remOps hOk
    cases n with
    | zero =>
        unfold checkArm64AtomBlockInsnsFastLoop at hOk ⊢
        simp only [splitTailSymHints, checkTermFreeSlots_splitTailSym,
          checkTermD64Spills_splitTailSym] at hOk ⊢
        have hFt :
            checkArm64Fallthrough mcfg0 entryLocs blkSpOff blkSaved blkRetState
              (BitVec.ofNat 64 curOff) st remOps (splitTailSymTerm deallocSym tailSym term) =
            checkArm64Fallthrough mcfg0 entryLocs blkSpOff blkSaved blkRetState
              (BitVec.ofNat 64 curOff) st remOps term := by
          cases term <;> try rfl
          simp only [splitTailSymTerm]; split <;> simp [checkArm64Fallthrough]
        rw [hFt]; exact hOk
    | succ n' =>
        unfold checkArm64AtomBlockInsnsFastLoop at hOk ⊢
        cases hRel : relocSiteAt atom.relocs curOff with
        | some r =>
            rw [hRel] at hOk
            dsimp only at hOk ⊢
            split at hOk
            · rename_i hJmp
              simp only [hJmp, ↓reduceIte]
              rw [checkArm64AtomTailJump26Rem_splitTailSym ccTable cc hints initFreeSlots
                curOff r (word32OfRem remBytes) st freeSlots remOps deallocSym tailSym term
                hNoTailAlloc hFresh hTermNe]
              exact hOk
            · rename_i hNotJmp
              simp only [hNotJmp]
              split at hOk
              · rename_i hAdrp
                simp only [hAdrp, ↓reduceIte]
                have hJtEq :
                    checkArm64AtomJumpTableRem atom cc (splitTailSymHints deallocSym tailSym hints)
                        mcfg0 entryLocs blkSpOff blkSaved blkRetState curOff remBytes
                        (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st
                        (splitTailSymTerm deallocSym tailSym term) =
                      checkArm64AtomJumpTableRem atom cc hints
                        mcfg0 entryLocs blkSpOff blkSaved blkRetState curOff remBytes
                        (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st term := by
                  cases term <;> try rfl
                  simp only [splitTailSymTerm]; split <;> rfl
                rw [hJtEq]
                split at hOk
                · rename_i hJt
                  simp only [hJt, ↓reduceIte]
                  simp only [splitTailSymHints, checkTermFreeSlots_splitTailSym,
                    checkTermD64Spills_splitTailSym]
                  exact hOk
                · rename_i hNotJt
                  simp only [hNotJt]
                  rw [show ProofLib.Arm64.V4.checkArm64AtomSingleAdrpRem atom cc
                      (splitTailSymHints deallocSym tailSym hints) curOff r prevW?
                      (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps =
                    ProofLib.Arm64.V4.checkArm64AtomSingleAdrpRem atom cc hints curOff r prevW?
                      (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps by
                    unfold ProofLib.Arm64.V4.checkArm64AtomSingleAdrpRem splitTailSymHints; rfl]
                  cases hS : ProofLib.Arm64.V4.checkArm64AtomSingleAdrpRem atom cc hints curOff r
                      prevW? (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                  | some res =>
                      rw [hS] at hOk; rcases res with ⟨st', opsRest⟩
                      exact ih n' (by omega) _ _ _ _ _ _ _ hOk
                  | none =>
                      rw [hS] at hOk
                      cases n' with
                      | zero => cases hOk
                      | succ n'' =>
                          cases remOps with
                          | nil => cases hOk
                          | cons op opsRest =>
                              dsimp only at hOk ⊢
                              rw [show ProofLib.Arm64.V4.checkArm64AtomAdrpAddRem atom cc
                                  (splitTailSymHints deallocSym tailSym hints) curOff r remBytes
                                  (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st op =
                                ProofLib.Arm64.V4.checkArm64AtomAdrpAddRem atom cc hints curOff r
                                  remBytes (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st op by
                                unfold ProofLib.Arm64.V4.checkArm64AtomAdrpAddRem splitTailSymHints; rfl]
                              cases hAA : ProofLib.Arm64.V4.checkArm64AtomAdrpAddRem atom cc hints
                                  curOff r remBytes (word32OfRem remBytes)
                                  (word32OfRem (remBytes.drop 4)) st op with
                              | none => rw [hAA] at hOk; cases hOk
                              | some st' =>
                                  rw [hAA] at hOk
                                  exact ih n'' (by omega) _ _ _ _ _ _ _ hOk
              · rename_i hNotAdrp
                simp only [hNotAdrp]
                split at hOk
                · rename_i hAddLo
                  simp only [hAddLo, ↓reduceIte]
                  rw [show ProofLib.Arm64.V4.checkArm64AtomSingleAddLo12Rem atom cc
                      (splitTailSymHints deallocSym tailSym hints) curOff r prevW?
                      (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps =
                    ProofLib.Arm64.V4.checkArm64AtomSingleAddLo12Rem atom cc hints curOff r prevW?
                      (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps by
                    unfold ProofLib.Arm64.V4.checkArm64AtomSingleAddLo12Rem splitTailSymHints; rfl]
                  cases h1 : ProofLib.Arm64.V4.checkArm64AtomSingleAddLo12Rem atom cc hints curOff r
                      prevW? (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                  | some res =>
                      rw [h1] at hOk; rcases res with ⟨st', opsRest⟩
                      exact ih n' (by omega) _ _ _ _ _ _ _ hOk
                  | none =>
                      rw [h1] at hOk
                      rw [show ProofLib.Arm64.V4.checkArm64AtomStandaloneRelocRem atom cc
                          (splitTailSymHints deallocSym tailSym hints) curOff r prevW?
                          (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps =
                        ProofLib.Arm64.V4.checkArm64AtomStandaloneRelocRem atom cc hints curOff r
                          prevW? (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps by
                        unfold ProofLib.Arm64.V4.checkArm64AtomStandaloneRelocRem splitTailSymHints; rfl]
                      cases h2 : ProofLib.Arm64.V4.checkArm64AtomStandaloneRelocRem atom cc hints
                          curOff r prevW? (word32OfRem remBytes) (word32OfRem (remBytes.drop 4))
                          st remOps with
                      | some res =>
                          rw [h2] at hOk; rcases res with ⟨st', opsRest⟩
                          exact ih n' (by omega) _ _ _ _ _ _ _ hOk
                      | none => rw [h2] at hOk; cases hOk
                · rename_i hNotAddLo
                  simp only [hNotAddLo]
                  split at hOk
                  · rename_i hLdst
                    simp only [hLdst, ↓reduceIte]
                    rw [show ProofLib.Arm64.V4.checkArm64AtomLdstLo12Rem atom cc
                        (splitTailSymHints deallocSym tailSym hints) curOff r prevW?
                        (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps =
                      ProofLib.Arm64.V4.checkArm64AtomLdstLo12Rem atom cc hints curOff r prevW?
                        (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps by
                      unfold ProofLib.Arm64.V4.checkArm64AtomLdstLo12Rem splitTailSymHints; rfl]
                    cases h1 : ProofLib.Arm64.V4.checkArm64AtomLdstLo12Rem atom cc hints curOff r
                        prevW? (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                    | some res =>
                        rw [h1] at hOk; rcases res with ⟨st', opsRest⟩
                        exact ih n' (by omega) _ _ _ _ _ _ _ hOk
                    | none =>
                        rw [h1] at hOk
                        rw [show ProofLib.Arm64.V4.checkArm64AtomLdstLo12ExtRem atom cc
                            (splitTailSymHints deallocSym tailSym hints) curOff r prevW?
                            (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps =
                          ProofLib.Arm64.V4.checkArm64AtomLdstLo12ExtRem atom cc hints curOff r
                            prevW? (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps by
                          unfold ProofLib.Arm64.V4.checkArm64AtomLdstLo12ExtRem splitTailSymHints; rfl]
                        cases h2 : ProofLib.Arm64.V4.checkArm64AtomLdstLo12ExtRem atom cc hints
                            curOff r prevW? (word32OfRem remBytes) (word32OfRem (remBytes.drop 4))
                            st remOps with
                        | some res =>
                            rw [h2] at hOk; rcases res with ⟨st', opsRest⟩
                            exact ih n' (by omega) _ _ _ _ _ _ _ hOk
                        | none =>
                            rw [h2] at hOk
                            rw [show ProofLib.Arm64.V4.checkArm64AtomStandaloneRelocRem atom cc
                                (splitTailSymHints deallocSym tailSym hints) curOff r prevW?
                                (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps =
                              ProofLib.Arm64.V4.checkArm64AtomStandaloneRelocRem atom cc hints
                                curOff r prevW? (word32OfRem remBytes)
                                (word32OfRem (remBytes.drop 4)) st remOps by
                              unfold ProofLib.Arm64.V4.checkArm64AtomStandaloneRelocRem splitTailSymHints; rfl]
                            cases h3 : ProofLib.Arm64.V4.checkArm64AtomStandaloneRelocRem atom cc
                                hints curOff r prevW? (word32OfRem remBytes)
                                (word32OfRem (remBytes.drop 4)) st remOps with
                            | some res =>
                                rw [h3] at hOk; rcases res with ⟨st', opsRest⟩
                                exact ih n' (by omega) _ _ _ _ _ _ _ hOk
                            | none => rw [h3] at hOk; cases hOk
                  · rename_i hNotLdst
                    simp only [hNotLdst]
                    split at hOk
                    · rename_i hGotPg
                      simp only [hGotPg, ↓reduceIte]
                      rw [show ProofLib.Arm64.V4.checkArm64AtomAdrpGotRem atom cc
                          (splitTailSymHints deallocSym tailSym hints) curOff r prevW?
                          (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps =
                        ProofLib.Arm64.V4.checkArm64AtomAdrpGotRem atom cc hints curOff r prevW?
                          (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps by
                        unfold ProofLib.Arm64.V4.checkArm64AtomAdrpGotRem splitTailSymHints; rfl]
                      cases h1 : ProofLib.Arm64.V4.checkArm64AtomAdrpGotRem atom cc hints curOff r
                          prevW? (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                      | some res =>
                          rw [h1] at hOk; rcases res with ⟨st', opsRest⟩
                          exact ih n' (by omega) _ _ _ _ _ _ _ hOk
                      | none =>
                          rw [h1] at hOk
                          rw [show ProofLib.Arm64.V4.checkArm64AtomSingleAdrpRem atom cc
                              (splitTailSymHints deallocSym tailSym hints) curOff r prevW?
                              (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps =
                            ProofLib.Arm64.V4.checkArm64AtomSingleAdrpRem atom cc hints curOff r
                              prevW? (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps by
                            unfold ProofLib.Arm64.V4.checkArm64AtomSingleAdrpRem splitTailSymHints; rfl]
                          cases h2 : ProofLib.Arm64.V4.checkArm64AtomSingleAdrpRem atom cc hints
                              curOff r prevW? (word32OfRem remBytes) (word32OfRem (remBytes.drop 4))
                              st remOps with
                          | some res =>
                              rw [h2] at hOk; rcases res with ⟨st', opsRest⟩
                              exact ih n' (by omega) _ _ _ _ _ _ _ hOk
                          | none =>
                              rw [h2] at hOk
                              cases n' with
                              | zero => cases hOk
                              | succ n'' =>
                                  rw [show ProofLib.Arm64.V4.checkArm64AtomGotPairRem atom cc
                                      (splitTailSymHints deallocSym tailSym hints) curOff
                                      (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps =
                                    ProofLib.Arm64.V4.checkArm64AtomGotPairRem atom cc hints curOff
                                      (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps by
                                    unfold ProofLib.Arm64.V4.checkArm64AtomGotPairRem splitTailSymHints; rfl]
                                  cases h3 : ProofLib.Arm64.V4.checkArm64AtomGotPairRem atom cc
                                      hints curOff (word32OfRem remBytes)
                                      (word32OfRem (remBytes.drop 4)) st remOps with
                                  | some res =>
                                      rw [h3] at hOk; rcases res with ⟨st', opsRest⟩
                                      exact ih n'' (by omega) _ _ _ _ _ _ _ hOk
                                  | none => rw [h3] at hOk; cases hOk
                    · rename_i hNotGotPg
                      simp only [hNotGotPg]
                      split at hOk
                      · rename_i hGotLdr
                        simp only [hGotLdr, ↓reduceIte]
                        rw [show ProofLib.Arm64.V4.checkArm64AtomGotLdrRem atom cc
                            (splitTailSymHints deallocSym tailSym hints) curOff r prevW?
                            (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps =
                          ProofLib.Arm64.V4.checkArm64AtomGotLdrRem atom cc hints curOff r prevW?
                            (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps by
                          unfold ProofLib.Arm64.V4.checkArm64AtomGotLdrRem splitTailSymHints; rfl]
                        cases h1 : ProofLib.Arm64.V4.checkArm64AtomGotLdrRem atom cc hints curOff r
                            prevW? (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                        | some res =>
                            rw [h1] at hOk; rcases res with ⟨st', opsRest⟩
                            exact ih n' (by omega) _ _ _ _ _ _ _ hOk
                        | none =>
                            rw [h1] at hOk
                            rw [show ProofLib.Arm64.V4.checkArm64AtomLdstLo12ExtRem atom cc
                                (splitTailSymHints deallocSym tailSym hints) curOff r prevW?
                                (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps =
                              ProofLib.Arm64.V4.checkArm64AtomLdstLo12ExtRem atom cc hints curOff r
                                prevW? (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps by
                              unfold ProofLib.Arm64.V4.checkArm64AtomLdstLo12ExtRem splitTailSymHints; rfl]
                            cases h2 : ProofLib.Arm64.V4.checkArm64AtomLdstLo12ExtRem atom cc hints
                                curOff r prevW? (word32OfRem remBytes)
                                (word32OfRem (remBytes.drop 4)) st remOps with
                            | some res =>
                                rw [h2] at hOk; rcases res with ⟨st', opsRest⟩
                                exact ih n' (by omega) _ _ _ _ _ _ _ hOk
                            | none => rw [h2] at hOk; cases hOk
                      · rename_i hNotGotLdr
                        simp only [hNotGotLdr]
                        split at hOk
                        · rename_i hTls
                          simp only [hTls, ↓reduceIte]
                          cases n' with
                          | succ n1 =>
                              cases n1 with
                              | succ n2 =>
                                  cases n2 with
                                  | succ n3 =>
                                      cases remOps with
                                      | nil => cases hOk
                                      | cons op opsRest =>
                                          dsimp only at hOk ⊢
                                          rw [show ProofLib.Arm64.V4.checkArm64AtomTlsDesc atom cc
                                              (splitTailSymHints deallocSym tailSym hints) curOff st op =
                                            ProofLib.Arm64.V4.checkArm64AtomTlsDesc atom cc hints
                                              curOff st op by
                                            unfold ProofLib.Arm64.V4.checkArm64AtomTlsDesc splitTailSymHints; rfl]
                                          cases h1 : ProofLib.Arm64.V4.checkArm64AtomTlsDesc atom cc
                                              hints curOff st op with
                                          | none => rw [h1] at hOk; cases hOk
                                          | some st' =>
                                              rw [h1] at hOk
                                              exact ih n3 (by omega) _ _ _ _ _ _ _ hOk
                                  | zero => cases hOk
                              | zero => cases hOk
                          | zero => cases hOk
                        · rename_i hNotTls
                          simp only [hNotTls]
                          cases hCall : checkArm64AtomCall26OpsRem ccTable cc hints curOff r
                              (word32OfRem remBytes) st remOps with
                          | none => rw [hCall] at hOk; cases hOk
                          | some res =>
                              rw [hCall] at hOk
                              rcases res with ⟨st', opsRest⟩
                              rw [checkArm64AtomCall26OpsRem_splitTailSym_some ccTable cc hints
                                curOff r (word32OfRem remBytes) st st' remOps opsRest deallocSym
                                tailSym hCall]
                              exact ih n' (by omega) _ _ _ _ _ _ _ hOk
        | none =>
            rw [hRel] at hOk
            cases remBytes with
            | nil => cases hOk
            | cons b0 rem1 =>
              cases rem1 with
              | nil => cases hOk
              | cons b1 rem2 =>
                cases rem2 with
                | nil => cases hOk
                | cons b2 rem3 =>
                  cases rem3 with
                  | nil => cases hOk
                  | cons b3 remRest =>
                    dsimp only at hOk ⊢
                    cases hDec : _root_.Arm64.decode (b3 ++ b2 ++ b1 ++ b0) with
                    | none => rw [hDec] at hOk; cases hOk
                    | some insn =>
                      rw [hDec] at hOk
                      dsimp only at hOk ⊢
                      have hStepEq := checkArm64AtomNonRelocStepFast_splitTailSym atom ccTable cc
                        hints localBaseOff anyBlkD64 forbidTpidr n' curOff (b3 ++ b2 ++ b1 ++ b0)
                        remRest insn st freeSlots d64Spills remOps deallocSym tailSym hDeallocNotSelf
                      cases n' with
                      | zero =>
                        dsimp only at hOk ⊢
                        have hBrEq :
                            checkArm64AtomTailBrFast ccTable cc (splitTailSymHints deallocSym tailSym hints)
                                curOff insn st remOps (splitTailSymTerm deallocSym tailSym term) =
                              checkArm64AtomTailBrFast ccTable cc hints curOff insn st remOps term := by
                          unfold checkArm64AtomTailBrFast
                          cases insn <;> try rfl
                          exact checkArm64AtomTailBr_splitTailSym ccTable cc hints curOff _ st remOps
                            deallocSym tailSym term
                        have hSwEq :
                            checkArm64AtomSwitchFast atom (splitTailSymHints deallocSym tailSym hints)
                                mcfg0 entryLocs blkSpOff blkSaved blkRetState curOff insn st remOps
                                (splitTailSymTerm deallocSym tailSym term) =
                              checkArm64AtomSwitchFast atom hints mcfg0 entryLocs blkSpOff blkSaved
                                blkRetState curOff insn st remOps term := by
                          unfold checkArm64AtomSwitchFast
                          cases insn <;> try rfl
                          exact checkArm64AtomSwitch_splitTailSym atom hints mcfg0 entryLocs
                            blkSpOff blkSaved blkRetState curOff _ st remOps deallocSym tailSym term
                        have hTmEq :
                            checkArm64Term cc mcfg0 entryLocs blkSpOff blkSaved blkRetState
                                (BitVec.ofNat 64 curOff) insn st remOps
                                (splitTailSymTerm deallocSym tailSym term) =
                              checkArm64Term cc mcfg0 entryLocs blkSpOff blkSaved blkRetState
                                (BitVec.ofNat 64 curOff) insn st remOps term := by
                          cases term <;> try rfl
                          simp only [splitTailSymTerm]; split <;> simp [checkArm64Term]
                        rw [hBrEq, hSwEq, hTmEq]
                        split at hOk
                        · cases hOk
                        · rename_i hNotBad; simp only [hNotBad, Bool.false_eq_true, ↓reduceIte]
                          split at hOk
                          · rename_i hBr; simp only [hBr, ↓reduceIte]; exact hOk
                          · rename_i hNotBr; simp only [hNotBr, Bool.false_eq_true, ↓reduceIte]
                            split at hOk
                            · rename_i hSw; simp only [hSw, ↓reduceIte]
                              simp only [splitTailSymHints, checkTermFreeSlots_splitTailSym,
                                checkTermD64Spills_splitTailSym]
                              exact hOk
                            · rename_i hNotSw; simp only [hNotSw, Bool.false_eq_true, ↓reduceIte]
                              split at hOk
                              · rename_i hTm; simp only [hTm, ↓reduceIte]
                                simp only [splitTailSymHints, checkTermFreeSlots_splitTailSym,
                                  checkTermD64Spills_splitTailSym]
                                exact hOk
                              · rename_i hNotTm; simp only [hNotTm, Bool.false_eq_true, ↓reduceIte]
                                rw [hStepEq]
                                cases hRes : checkArm64AtomNonRelocStepFast atom ccTable cc hints
                                    localBaseOff anyBlkD64 forbidTpidr 0 curOff (b3 ++ b2 ++ b1 ++ b0)
                                    remRest insn st freeSlots d64Spills remOps with
                                | step1 st' fs' d64' opsRest =>
                                    rw [hRes] at hOk
                                    exact ih 0 (by omega) _ _ _ _ _ _ _ hOk
                                | probe5 _ _ _ => rw [hRes] at hOk; cases hOk
                                | goMulti _ _ _ _ => rw [hRes] at hOk; cases hOk
                                | fail => rw [hRes] at hOk; cases hOk
                      | succ m =>
                        dsimp only at hOk ⊢
                        rw [hStepEq]
                        cases hRes : checkArm64AtomNonRelocStepFast atom ccTable cc hints
                            localBaseOff anyBlkD64 forbidTpidr (m + 1) curOff (b3 ++ b2 ++ b1 ++ b0)
                            remRest insn st freeSlots d64Spills remOps with
                        | step1 st' fs' d64' opsRest =>
                            rw [hRes] at hOk
                            exact ih (m + 1) (by omega) _ _ _ _ _ _ _ hOk
                        | probe5 remRest20 st' opsRest =>
                            rw [hRes] at hOk
                            match m, hOk with
                            | n'' + 3, hOk => exact ih n'' (by omega) _ _ _ _ _ _ _ hOk
                            | 0, hOk | 1, hOk | 2, hOk => cases hOk
                        | goMulti extra remAfter st' fs' =>
                            rw [hRes] at hOk
                            match extra, m, hOk with
                            | 1, n'', hOk => exact ih n'' (by omega) _ _ _ _ _ _ _ hOk
                            | 2, n'' + 1, hOk => exact ih n'' (by omega) _ _ _ _ _ _ _ hOk
                            | 3, n'' + 2, hOk => exact ih n'' (by omega) _ _ _ _ _ _ _ hOk
                            | 4, n'' + 3, hOk => exact ih n'' (by omega) _ _ _ _ _ _ _ hOk
                            | 0, _, hOk | _ + 5, _, hOk | 2, 0, hOk | 3, 0, hOk | 3, 1, hOk
                            | 4, 0, hOk | 4, 1, hOk | 4, 2, hOk => cases hOk
                        | fail => rw [hRes] at hOk; cases hOk

private theorem checkArm64AtomBlock_splitTailSym
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr) (initFreeSlots : List Int)
    (h : Arm64AtomBlockHint) (blk : V4Block) (deallocSym tailSym : SymId)
    (hNoTailAlloc : hints.tailAllocCallees = [])
    (hFresh : ∀ c ∈ hints.callees, c.sym ≠ tailSym)
    (hDeallocNotSelf : ∀ c ∈ hints.callees, c.sym = deallocSym → c.target ≠ .atom atom.id 0)
    (hTermNe : ∀ c args, blk.term ≠ .tailCall tailSym c args)
    (hOk : checkArm64AtomBlock atom ccTable cc hints mcfg0 initFreeSlots h blk = true) :
    checkArm64AtomBlock atom ccTable cc (splitTailSymHints deallocSym tailSym hints)
      mcfg0 initFreeSlots h (splitTailSymBlock deallocSym tailSym blk) = true := by
  unfold checkArm64AtomBlock at hOk ⊢
  by_cases hDead : h.dead = true
  · simp only [hDead, ↓reduceIte, splitTailSymBlock] at hOk ⊢
    cases hTm : blk.term <;> rw [hTm] at hOk <;> simp [splitTailSymTerm] at hOk ⊢
    exact hOk
  · simp only [hDead, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
    by_cases hStop : h.stop = true
    · simp only [hStop, ↓reduceIte] at hOk; cases hOk
    · simp only [hStop, Bool.false_eq_true, ↓reduceIte, splitTailSymBlock, splitTailSymHints] at hOk ⊢
      cases hU : ProofLib.Arm64.V4.checkArm64AtomUndefLocs cc h.undefLocs
          { locMap := h.entryLocs, spOffset := h.spOff, savedMap := h.saved,
            retState := h.retState, spills := hints.spills } blk.ops with
      | none => rw [hU] at hOk; cases hOk
      | some res =>
          rw [hU] at hOk
          rcases res with ⟨st1, ops1⟩
          unfold checkArm64AtomBlockInsns at hOk ⊢
          by_cases hc0 : (h.insnsLen == 0) = true
          · simp only [hc0, ↓reduceIte] at hOk ⊢
            exact checkArm64AtomBlockInsnsFastLoop_splitTailSym atom ccTable cc hints mcfg0
              initFreeSlots _ _ _ _ _ _ _ deallocSym tailSym blk.term hNoTailAlloc hFresh
              hDeallocNotSelf hTermNe _ _ _ _ _ _ _ _ hOk
          · simp only [hc0] at hOk ⊢
            by_cases hMod : (!decide (h.off % 4 = 0)) = true
            · simp only [hMod, ↓reduceIte] at hOk; cases hOk
            · simp only [hMod] at hOk ⊢
              by_cases hGe : 4 ≤ h.off
              · simp only [hGe, ↓reduceIte] at hOk ⊢
                exact checkArm64AtomBlockInsnsFastLoop_splitTailSym atom ccTable cc hints mcfg0
                  initFreeSlots _ _ _ _ _ _ _ deallocSym tailSym blk.term hNoTailAlloc hFresh
                  hDeallocNotSelf hTermNe _ _ _ _ _ _ _ _ hOk
              · simp only [hGe, ↓reduceIte] at hOk ⊢
                exact checkArm64AtomBlockInsnsFastLoop_splitTailSym atom ccTable cc hints mcfg0
                  initFreeSlots _ _ _ _ _ _ _ deallocSym tailSym blk.term hNoTailAlloc hFresh
                  hDeallocNotSelf hTermNe _ _ _ _ _ _ _ _ hOk

private theorem checkArm64AtomBlocksAux_splitTailSym
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr) (initFreeSlots : List Int)
    (deallocSym tailSym : SymId)
    (hNoTailAlloc : hints.tailAllocCallees = [])
    (hFresh : ∀ c ∈ hints.callees, c.sym ≠ tailSym)
    (hDeallocNotSelf : ∀ c ∈ hints.callees, c.sym = deallocSym → c.target ≠ .atom atom.id 0) :
    ∀ (hs : List Arm64AtomBlockHint) (bs : List V4Block),
      (∀ b ∈ bs, ∀ c args, b.term ≠ .tailCall tailSym c args) →
      checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs bs = true →
      checkArm64AtomBlocksAux atom ccTable cc (splitTailSymHints deallocSym tailSym hints)
        mcfg0 initFreeSlots hs (bs.map (splitTailSymBlock deallocSym tailSym)) = true
  | [], [], _, _ => rfl
  | h :: hs, b :: bs, hNoTail, hOk => by
      simp only [List.map_cons, checkArm64AtomBlocksAux, Bool.and_eq_true] at hOk ⊢
      exact ⟨checkArm64AtomBlock_splitTailSym atom ccTable cc hints mcfg0 initFreeSlots h b
          deallocSym tailSym hNoTailAlloc hFresh hDeallocNotSelf
          (hNoTail b (List.mem_cons_self ..)) hOk.1,
        checkArm64AtomBlocksAux_splitTailSym atom ccTable cc hints mcfg0 initFreeSlots
          deallocSym tailSym hNoTailAlloc hFresh hDeallocNotSelf hs bs
          (fun b' hb' => hNoTail b' (List.mem_cons_of_mem _ hb')) hOk.2⟩
  | [], _ :: _, _, hOk => by cases hOk
  | _ :: _, [], _, hOk => by cases hOk

theorem checkArm64Atom_splitTailSym
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (deallocSym tailSym : SymId)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hNoTailAlloc : hints.tailAllocCallees = [])
    (hFresh : ∀ c ∈ hints.callees, c.sym ≠ tailSym)
    (hDeallocNotSelf : ∀ c ∈ hints.callees, c.sym = deallocSym → c.target ≠ .atom atom.id 0)
    (hNoTermTail : ∀ b ∈ fn.blocks, ∀ c args, b.term ≠ .tailCall tailSym c args) :
    checkArm64Atom atom ccTable (splitTailSymHints deallocSym tailSym hints)
      (splitTailSymFn deallocSym tailSym fn) = true := by
  unfold checkArm64Atom at hChk ⊢
  simp only [splitTailSymFn, splitTailSymHints] at hChk ⊢
  cases hCc : ccTable.lookup fn.cc with
  | none => rw [hCc] at hChk; cases hChk
  | some cc =>
      rw [hCc] at hChk
      simp only [Bool.and_eq_true] at hChk ⊢
      refine ⟨?_, ?_⟩
      · have hHdr := hChk.1
        unfold checkArm64AtomHeaderFor at hHdr ⊢
        simp only [List.length_map, List.getElem?_map]
        cases hB : fn.blocks[fn.entry]? with
        | none => rw [hB] at hHdr; simp at hHdr
        | some eb =>
            rw [hB] at hHdr
            cases hE : hints.blocks[fn.entry]? with
            | none => rw [hE] at hHdr; exact hHdr
            | some eh => rw [hE] at hHdr; exact hHdr
      · exact checkArm64AtomBlocksAux_splitTailSym atom ccTable cc hints _ _
          deallocSym tailSym hNoTailAlloc hFresh hDeallocNotSelf hints.blocks fn.blocks
          hNoTermTail hChk.2

/-! ### 4b. Tail-Call Cutting & V5 Lowering Bridge -/

@[expose] def cutTailRetTerm (sym : SymId) (ccId : CallConvId) : Term → Term
  | .tailCall s c args => if s == sym && c == ccId then .ret args else .tailCall s c args
  | t => t

@[expose] def cutTailRetBlock (sym : SymId) (ccId : CallConvId) (b : V4Block) : V4Block :=
  { b with term := cutTailRetTerm sym ccId b.term }

@[expose] def cutTailRetFn (sym : SymId) (ccId : CallConvId) (fn : V4Fn) : V4Fn :=
  { fn with blocks := fn.blocks.map (cutTailRetBlock sym ccId) }

/-- Combined exit postcondition on `cutTailRetFn`: normal `Term.ret []` satisfies
    `normalPost []`, while a cut 3-arg tail-call `Term.ret [v0, v1, v2]` satisfies
    `tailPre [v0, v1, v2]`. -/
@[expose] def smNewTailCutPost (normalPost tailPre : List Val → SepProp)
    (vs : List Val) : SepProp :=
  (⌜vs = []⌝ ∗ normalPost []) ∨ₛ (⌜vs.length = 3⌝ ∗ tailPre vs)

/-- Precondition delivered at the cut tail-call `__rust_dealloc(ptr, size, 1)` exit. -/
@[expose] def smNewDeallocTailPre
    (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail ctLen pqLen : Nat)
    (framePost : SepProp) : List Val → SepProp :=
  fun vs =>
    ∃ₛ (ptr : BitVec 64) (size pa sa : Nat),
      ⌜vs = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 size), .int .w64 1#64] ∧
        ptr ≠ 0#64 ∧
        physAvail - signalMessageNewPhysNeed ctLen pqLen ≤ pa ∧
        slotsAvail - smNewSlotsNeed ≤ sa⌝ ∗
      (|==> midAllocaRes arm64V4Arch.logic allocas ab) ∗
      (|==> ptsToUninit ptr size) ∗ block ptr size ∗ heap pa sa ∗ framePost

/-! Structural preservation of `Term` return/tail-call shapes and absence of a call symbol across
    `raiseBlock .erased {}`, avoiding kernel evaluation of `raiseFn` across whole functions. -/

private def TermShapePres (t t' : Term) : Prop :=
  (∀ rvs, t' = .ret rvs → ∃ rvs0, t = .ret rvs0 ∧ rvs.length = rvs0.length) ∧
  (∀ s c avs, t' = .tailCall s c avs → ∃ avs0, t = .tailCall s c avs0 ∧ avs.length = avs0.length)

private theorem termShapePres_refl (t : Term) : TermShapePres t t :=
  ⟨fun _ h => ⟨_, h, rfl⟩, fun _ _ _ h => ⟨_, h, rfl⟩⟩

private theorem termShapePres_trans {t1 t2 t3 : Term}
    (h12 : TermShapePres t1 t2) (h23 : TermShapePres t2 t3) : TermShapePres t1 t3 :=
  ⟨fun rvs h3 => let ⟨r2, h2, hl2⟩ := h23.1 rvs h3; let ⟨r1, h1, hl1⟩ := h12.1 r2 h2;
    ⟨r1, h1, hl2.trans hl1⟩,
   fun s c avs h3 => let ⟨a2, h2, hl2⟩ := h23.2 s c avs h3; let ⟨a1, h1, hl1⟩ := h12.2 s c a2 h2;
    ⟨a1, h1, hl2.trans hl1⟩⟩

private theorem termMapVars_shape (f : VarId → VarId) (t : Term) :
    TermShapePres t (ProofLib.V4.L2.termMapVars f t) := by
  cases t with
  | ret vals =>
      exact ⟨(fun rvs h => by cases h; exact ⟨vals, rfl, List.length_map ..⟩),
             (fun _ _ _ h => by cases h)⟩
  | tailCall s c args =>
      exact ⟨(fun _ h => by cases h),
             (fun s' c' avs h => by cases h; exact ⟨args, rfl, List.length_map ..⟩)⟩
  | _ => exact ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩

private theorem list_mapM_loop_length {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (acc ys : List β),
      List.mapM.loop f xs acc = some ys → ys.length = xs.length + acc.length
  | [], acc, ys, h => by
      simp only [List.mapM.loop, Option.pure_def, Option.some.injEq] at h
      subst h; simp
  | x :: xs, acc, ys, h => by
      simp only [List.mapM.loop, Bind.bind, Option.bind_eq_some_iff] at h
      rcases h with ⟨y, _, hrest⟩
      have ih := list_mapM_loop_length f xs (y :: acc) ys hrest
      simp only [List.length_cons] at ih ⊢; omega

private theorem list_mapM_length {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  have h1 := list_mapM_loop_length f xs [] ys h
  simpa using h1

private theorem termRemapVarsM_shape (f : VarId → Option VarId) (t t' : Term)
    (h : ProofLib.V4.L2.termRemapVarsM f t = some t') : TermShapePres t t' := by
  cases t with
  | br tgt args =>
      simp only [ProofLib.V4.L2.termRemapVarsM, Option.map_eq_some_iff] at h
      rcases h with ⟨_, _, rfl⟩
      exact ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | condBr cond tb ta eb ea =>
      simp only [ProofLib.V4.L2.termRemapVarsM, Bind.bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      rcases h with ⟨_, _, _, _, _, _, rfl⟩
      exact ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | switch scrut arms defTgt =>
      cases defTgt with
      | none =>
          simp only [ProofLib.V4.L2.termRemapVarsM, Bind.bind, Option.bind_eq_some_iff,
            Option.pure_def, Option.some.injEq] at h
          rcases h with ⟨_, _, _, _, _, _, rfl⟩
          exact ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩
      | some p =>
          rcases p with ⟨tgt, args⟩
          simp only [ProofLib.V4.L2.termRemapVarsM, Bind.bind, Option.bind_eq_some_iff,
            Option.map_eq_some_iff, Option.pure_def, Option.some.injEq] at h
          rcases h with ⟨_, _, _, _, _, ⟨_, _, rfl⟩, rfl⟩
          exact ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | ret vals =>
      simp only [ProofLib.V4.L2.termRemapVarsM, Option.map_eq_some_iff] at h
      rcases h with ⟨ys, hmap, rfl⟩
      exact ⟨(fun rvs hr => by cases hr; exact ⟨vals, rfl, list_mapM_length f vals ys hmap⟩),
             (fun _ _ _ h => by cases h)⟩
  | tailCall sym cc args =>
      simp only [ProofLib.V4.L2.termRemapVarsM, Option.map_eq_some_iff] at h
      rcases h with ⟨ys, hmap, rfl⟩
      exact ⟨(fun _ h => by cases h),
             (fun s c avs ht => by cases ht; exact ⟨args, rfl, list_mapM_length f args ys hmap⟩)⟩
  | tailCallInd tgt cc args =>
      simp only [ProofLib.V4.L2.termRemapVarsM, Bind.bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      rcases h with ⟨_, _, _, _, rfl⟩
      exact ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | unreachable =>
      simp only [ProofLib.V4.L2.termRemapVarsM, Option.some.injEq] at h
      subst h; exact termShapePres_refl _

private theorem stepExplodedFlagsTerm_shape (st : List ProofLib.V4.L2.Fact) (t : Term) :
    TermShapePres t (ProofLib.V4.L2.stepExplodedFlagsTerm .erased st t) := by
  have h1 := termMapVars_shape (ProofLib.V4.L2.Fact.resolveAlias st) t
  unfold ProofLib.V4.L2.stepExplodedFlagsTerm
  dsimp only
  cases hm : ProofLib.V4.L2.termMapVars (ProofLib.V4.L2.Fact.resolveAlias st) t with
  | condBr cond tb ta eb ea =>
      rw [hm] at h1; dsimp only
      split
      · exact ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩
      · cases ProofLib.V4.L2.Fact.resolvePureOp? st cond with
        | none => exact h1
        | some p =>
            rcases p with ⟨pop, args⟩
            cases pop <;> try exact h1
            · rename_i b; cases b <;> cases args <;>
                exact ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩
            · cases args with
              | cons _ rest =>
                  cases rest <;> exact ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩
              | nil => exact h1
  | _ => rw [hm] at h1; exact h1

private def OpsNoCallSym (sym : SymId) (ops : List Op) : Prop :=
  ∀ op ∈ ops, ∀ c avs, op ≠ .call sym c avs

private theorem opMapVars_noCall (f : VarId → VarId) (sym : SymId) (op : Op)
    (h : ∀ c avs, op ≠ .call sym c avs) : ∀ c avs, ProofLib.V4.L2.opMapVars f op ≠ .call sym c avs := by
  cases op with
  | call s c0 avs0 =>
      intro c avs heq
      simp only [ProofLib.V4.L2.opMapVars, Op.call.injEq] at heq
      exact h c0 avs0 (by rw [heq.1])
  | _ => intro c avs heq; simp [ProofLib.V4.L2.opMapVars] at heq

private theorem opRemapVarsM_noCall (f : VarId → Option VarId) (sym : SymId) (op op' : Op)
    (h : ∀ c avs, op ≠ .call sym c avs) (hm : ProofLib.V4.L2.opRemapVarsM f op = some op') :
    ∀ c avs, op' ≠ .call sym c avs := by
  cases op with
  | call s c0 avs0 =>
      simp only [ProofLib.V4.L2.opRemapVarsM, Option.map_eq_some_iff] at hm
      rcases hm with ⟨_, _, rfl⟩
      intro c avs heq; cases heq; exact h c0 avs0 rfl
  | undef _ =>
      simp only [ProofLib.V4.L2.opRemapVarsM, Option.some.injEq] at hm
      subst hm; intro _ _ heq; cases heq
  | pure _ _ | assert _ | load _ _ | loadAtm _ _ _ | loadExcl _ _ _ | isaRaw _ _ =>
      simp only [ProofLib.V4.L2.opRemapVarsM, Option.map_eq_some_iff] at hm
      rcases hm with ⟨_, _, rfl⟩; intro _ _ heq; cases heq
  | store _ _ _ | storeAtm _ _ _ _ | rmwAtm _ _ _ _ _ | storeExcl _ _ _ _ | callInd _ _ _ | syscall _ _ =>
      simp only [ProofLib.V4.L2.opRemapVarsM, Bind.bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hm
      rcases hm with ⟨_, _, _, _, rfl⟩; intro _ _ heq; cases heq
  | casAtm _ _ _ _ _ _ =>
      simp only [ProofLib.V4.L2.opRemapVarsM, Bind.bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hm
      rcases hm with ⟨_, _, _, _, _, _, rfl⟩; intro _ _ heq; cases heq

private theorem rewriteOpsWithFacts_noCall (sym : SymId)
    (step : List ProofLib.V4.L2.Fact → Op → Op × List ProofLib.V4.L2.Fact)
    (hStep : ∀ st op, (∀ c avs, op ≠ .call sym c avs) → ∀ c avs, (step st op).1 ≠ .call sym c avs) :
    ∀ (ops : List Op) (st : List ProofLib.V4.L2.Fact),
      OpsNoCallSym sym ops → OpsNoCallSym sym (ProofLib.V4.L2.rewriteOpsWithFacts step st ops).1
  | [], _, _ => fun _ hm => by cases hm
  | op :: rest, st, hNo => by
      simp only [ProofLib.V4.L2.rewriteOpsWithFacts]
      have h1 := hStep st op (hNo op (List.mem_cons_self ..))
      have ih := rewriteOpsWithFacts_noCall sym step hStep rest (step st op).2
        (fun o ho => hNo o (List.mem_cons_of_mem _ ho))
      intro o ho
      rcases List.mem_cons.mp ho with rfl | ho'
      · exact h1
      · exact ih o ho'

private theorem stepExplodedFlags_noCall (sym : SymId) (st : List ProofLib.V4.L2.Fact) (op : Op)
    (h : ∀ c avs, op ≠ .call sym c avs) :
    ∀ c avs, (ProofLib.V4.L2.stepExplodedFlags st op).1 ≠ .call sym c avs := by
  unfold ProofLib.V4.L2.stepExplodedFlags
  have h1 := opMapVars_noCall (ProofLib.V4.L2.Fact.resolveAlias st) sym op h
  dsimp only
  cases hm : ProofLib.V4.L2.opMapVars (ProofLib.V4.L2.Fact.resolveAlias st) op with
  | pure pop args =>
      dsimp only
      cases ProofLib.V4.L2.rewritePureOp? st pop args with
      | some p => intro _ _ heq; cases heq
      | none =>
          cases ProofLib.V4.L2.matchDoubleNotAlias? st pop args <;> (intro _ _ heq; cases heq)
  | _ => rw [hm] at h1; exact h1

private theorem foldTruncInsertBits_isPure (st : List ProofLib.V4.L2.Fact) (sw dw : W) (x : VarId)
    (op' : Op) (f : ProofLib.V4.L2.Fact) (h : ProofLib.V4.L2.foldTruncInsertBits st sw dw x = some (op', f)) :
    ∀ s c avs, op' ≠ .call s c avs := by
  unfold ProofLib.V4.L2.foldTruncInsertBits at h
  split at h
  · split at h
    · split at h
      · split at h <;> (cases h; intro _ _ _ heq; cases heq)
      · cases h; intro _ _ _ heq; cases heq
    · cases h
  · cases h

private theorem rewriteTruncPure_isPure (st : List ProofLib.V4.L2.Fact) (sw dw : W) (x : VarId)
    (op' : Op) (f : ProofLib.V4.L2.Fact) (h : ProofLib.V4.L2.rewriteTruncPure st sw dw x = some (op', f)) :
    ∀ s c avs, op' ≠ .call s c avs := by
  unfold ProofLib.V4.L2.rewriteTruncPure at h
  cases hF : ProofLib.V4.L2.foldTruncInsertBits st sw dw x with
  | some res =>
      rw [hF] at h; cases h; exact foldTruncInsertBits_isPure st sw dw x op' f hF
  | none =>
      rw [hF] at h; dsimp only at h
      split at h
      · cases h; intro _ _ _ heq; cases heq
      · split at h
        · split at h
          · split at h
            · cases h; intro _ _ _ heq; cases heq
            · split at h
              · cases h; intro _ _ _ heq; cases heq
              · split at h
                · cases h; intro _ _ _ heq; cases heq
                · cases h
          · cases h
        · split at h
          · split at h
            · cases h; intro _ _ _ heq; cases heq
            · split at h
              · cases h; intro _ _ _ heq; cases heq
              · split at h
                · cases h; intro _ _ _ heq; cases heq
                · cases h
          · cases h
        · split at h
          · cases h; intro _ _ _ heq; cases heq
          · cases h
        · cases h

private theorem foldAndMask_isPure (st : List ProofLib.V4.L2.Fact) (w : W) (x m : VarId)
    (op' : Op) (f : ProofLib.V4.L2.Fact) (h : ProofLib.V4.L2.foldAndMask st w x m = some (op', f)) :
    ∀ s c avs, op' ≠ .call s c avs := by
  unfold ProofLib.V4.L2.foldAndMask at h
  split at h
  · split at h
    · split at h
      · split at h <;> (try cases h); intro _ _ _ heq; cases heq
      · split at h <;> (try cases h); intro _ _ _ heq; cases heq
      · cases h
    · cases h
  · cases h

private theorem stepPartialReg_noCall (sym : SymId) (st : List ProofLib.V4.L2.Fact) (op : Op)
    (h : ∀ c avs, op ≠ .call sym c avs) :
    ∀ c avs, (ProofLib.V4.L2.stepPartialReg st op).1 ≠ .call sym c avs := by
  unfold ProofLib.V4.L2.stepPartialReg
  have h1 := opMapVars_noCall (ProofLib.V4.L2.Fact.resolveAlias st) sym op h
  dsimp only
  cases hm : ProofLib.V4.L2.opMapVars (ProofLib.V4.L2.Fact.resolveAlias st) op with
  | pure pop args =>
      dsimp only
      cases hr : ProofLib.V4.L2.rewritePartialRegPure st pop args with
      | none => intro _ _ heq; cases heq
      | some p =>
          rcases p with ⟨op', f'⟩
          dsimp only
          unfold ProofLib.V4.L2.rewritePartialRegPure at hr
          split at hr
          · exact rewriteTruncPure_isPure st _ _ _ op' f' hr sym
          · split at hr
            · cases hr; intro _ _ heq; cases heq
            · split at hr
              · split at hr <;> (try cases hr); intro _ _ heq; cases heq
              · cases hr
          · split at hr
            · cases hr; intro _ _ heq; cases heq
            · split at hr
              · split at hr <;> (try cases hr); intro _ _ heq; cases heq
              · cases hr
          · split at hr
            · cases hr; intro _ _ heq; cases heq
            · split at hr
              · cases hr; intro _ _ heq; cases heq
              · split at hr
                · split at hr
                  · split at hr
                    · cases hr; intro _ _ heq; cases heq
                    · split at hr
                      · split at hr
                        · split at hr
                          · cases hr; intro _ _ heq; cases heq
                          · cases hr
                        · cases hr
                      · cases hr
                  · cases hr
                · cases hr
          · cases hfm : ProofLib.V4.L2.foldAndMask st _ _ _ with
            | some res => rw [hfm] at hr; cases hr; exact foldAndMask_isPure st _ _ _ op' f' hfm sym
            | none => rw [hfm] at hr; exact foldAndMask_isPure st _ _ _ op' f' hr sym
          · cases hr
  | _ => rw [hm] at h1; exact h1

private theorem stepAlgebraic_noCall (sym : SymId) (st : List ProofLib.V4.L2.Fact) (op : Op)
    (h : ∀ c avs, op ≠ .call sym c avs) :
    ∀ c avs, (ProofLib.V4.L2.stepAlgebraic .erased st op).1 ≠ .call sym c avs := by
  unfold ProofLib.V4.L2.stepAlgebraic
  have h1 := opMapVars_noCall (ProofLib.V4.L2.Fact.resolveAlias st) sym op h
  dsimp only
  cases hm : ProofLib.V4.L2.opMapVars (ProofLib.V4.L2.Fact.resolveAlias st) op with
  | pure pop args =>
      dsimp only
      cases ProofLib.V4.L2.simplifyPure .erased st pop args <;> (intro _ _ heq; cases heq)
  | _ => rw [hm] at h1; exact h1

private theorem hoistPurePastStoresAux_noCall (sym : SymId) :
    ∀ (ops : List Op) (pending : List (ProofLib.V4.MemW × VarId × VarId)),
      OpsNoCallSym sym ops → OpsNoCallSym sym (ProofLib.V4.L2.hoistPurePastStoresAux ops pending)
  | [], pending, _ => by
      intro o ho
      simp only [ProofLib.V4.L2.hoistPurePastStoresAux, List.mem_map] at ho
      rcases ho with ⟨⟨w, a, v⟩, _, rfl⟩
      intro _ _ heq; cases heq
  | op :: rest, pending, hNo => by
      have hRest : OpsNoCallSym sym rest := fun o ho => hNo o (List.mem_cons_of_mem _ ho)
      cases op with
      | store w a v =>
          exact hoistPurePastStoresAux_noCall sym rest (pending ++ [(w, a, v)]) hRest
      | pure pop args =>
          intro o ho
          rcases List.mem_cons.mp ho with rfl | ho'
          · intro _ _ heq; cases heq
          · exact hoistPurePastStoresAux_noCall sym rest _ hRest o ho'
      | undef _ | assert _ | load _ _ | loadAtm _ _ _ | storeAtm _ _ _ _ | rmwAtm _ _ _ _ _
      | casAtm _ _ _ _ _ _ | loadExcl _ _ _ | storeExcl _ _ _ _ | call _ _ _ | callInd _ _ _ | syscall _ _ | isaRaw _ _ =>
          intro o ho
          simp only [ProofLib.V4.L2.hoistPurePastStoresAux, List.mem_append, List.mem_map,
            List.mem_cons] at ho
          rcases ho with ⟨⟨w, a, v⟩, _, rfl⟩ | rfl | ho'
          · intro _ _ heq; cases heq
          · exact hNo _ (List.mem_cons_self ..)
          · exact hoistPurePastStoresAux_noCall sym rest [] hRest o ho'

private theorem shiftOps_noCall (sym : SymId) (k : Nat) :
    ∀ (ops : List Op) (d : Nat),
      OpsNoCallSym sym ops → OpsNoCallSym sym (ProofLib.V4.L2.shiftOps d k ops)
  | [], _, _ => fun _ hm => by cases hm
  | op :: rest, d, hNo => by
      intro o ho
      rcases List.mem_cons.mp ho with rfl | ho'
      · exact opMapVars_noCall _ sym op (hNo op (List.mem_cons_self ..))
      · exact shiftOps_noCall sym k rest _ (fun x hx => hNo x (List.mem_cons_of_mem _ hx)) o ho'

private theorem tryCoalescePair_noCall (sym : SymId) (st : List ProofLib.V4.L2.Fact)
    (w : ProofLib.V4.MemW) (a1 v1 a2 v2 : VarId) (pref : List Op) (k : Nat)
    (h : ProofLib.V4.L2.tryCoalescePair st w a1 v1 a2 v2 = some (pref, k)) :
    OpsNoCallSym sym pref := by
  unfold ProofLib.V4.L2.tryCoalescePair at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h; intro o ho _ _ heq; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl <;> cases heq
      · split at h
        · cases h; intro o ho _ _ heq; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl | rfl | rfl <;> cases heq
        · cases h
    · cases h

private theorem storeCoalesceOpsAux_pres (sym : SymId) :
    ∀ (fuel : Nat) (st : List ProofLib.V4.L2.Fact) (ops : List Op) (term : Term),
      (OpsNoCallSym sym ops →
        OpsNoCallSym sym (ProofLib.V4.L2.storeCoalesceOpsAux fuel st ops term).1) ∧
      TermShapePres term (ProofLib.V4.L2.storeCoalesceOpsAux fuel st ops term).2
  | 0, _, _, term => ⟨id, termShapePres_refl term⟩
  | _ + 1, _, [], term => ⟨id, termShapePres_refl term⟩
  | _ + 1, _, [op], term => ⟨id, termShapePres_refl term⟩
  | fuel + 1, st, op1 :: op2 :: rest2, term => by
      cases op1 with
      | store w a1 v1 =>
          cases op2 with
          | store w' a2 v2 =>
              dsimp only [ProofLib.V4.L2.storeCoalesceOpsAux]
              cases hCl : ProofLib.V4.L2.classifyStorePair st w a1 v1 w' a2 v2
                  (rest2.all ProofLib.V4.L2.opHasFixedArity) with
              | none =>
                  have ⟨ihO, ihT⟩ := storeCoalesceOpsAux_pres sym fuel st (.store w' a2 v2 :: rest2) term
                  refine ⟨fun hNo o ho => ?_, ihT⟩
                  rcases List.mem_cons.mp ho with rfl | ho'
                  · intro _ _ heq; cases heq
                  · exact ihO (fun x hx => hNo x (List.mem_cons_of_mem _ hx)) o ho'
              | some act =>
                  cases act with
                  | dropFirst =>
                      have ⟨ihO, ihT⟩ := storeCoalesceOpsAux_pres sym fuel st (.store w' a2 v2 :: rest2) term
                      exact ⟨fun hNo => ihO (fun x hx => hNo x (List.mem_cons_of_mem _ hx)), ihT⟩
                  | coalesce pref k =>
                      have hPref : OpsNoCallSym sym pref := by
                        unfold ProofLib.V4.L2.classifyStorePair at hCl
                        split at hCl
                        · split at hCl
                          · cases hCl
                          · split at hCl
                            · simp only [Option.map_eq_some_iff] at hCl
                              rcases hCl with ⟨⟨p', k'⟩, hTri, hEq⟩; cases hEq
                              exact tryCoalescePair_noCall sym st w a1 v1 a2 v2 p' k' hTri
                            · cases hCl
                        · cases hCl
                      have ⟨ihO, ihT⟩ := storeCoalesceOpsAux_pres sym fuel st rest2 term
                      refine ⟨fun hNo o ho => ?_, termShapePres_trans ihT (termMapVars_shape _ _)⟩
                      rcases List.mem_append.mp ho with h1 | h2
                      · exact hPref o h1
                      · exact shiftOps_noCall sym k _ 0
                          (ihO (fun x hx => hNo x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))) o h2
          | pure _ _ | undef _ | assert _ | load _ _ | loadAtm _ _ _ | storeAtm _ _ _ _
          | rmwAtm _ _ _ _ _ | casAtm _ _ _ _ _ _ | loadExcl _ _ _ | storeExcl _ _ _ _ | call _ _ _
          | callInd _ _ _ | syscall _ _ | isaRaw _ _ =>
              dsimp only [ProofLib.V4.L2.storeCoalesceOpsAux]
              refine ⟨fun hNo o ho => ?_,
                (storeCoalesceOpsAux_pres sym fuel
                  (ProofLib.V4.L2.Fact.stepOp st (.store w a1 v1)) _ term).2⟩
              rcases List.mem_cons.mp ho with rfl | ho'
              · intro _ _ heq; cases heq
              · exact (storeCoalesceOpsAux_pres sym fuel
                  (ProofLib.V4.L2.Fact.stepOp st (.store w a1 v1)) _ term).1
                  (fun x hx => hNo x (List.mem_cons_of_mem _ hx)) o ho'
      | pure _ _ | undef _ | assert _ | load _ _ | loadAtm _ _ _ | storeAtm _ _ _ _
      | rmwAtm _ _ _ _ _ | casAtm _ _ _ _ _ _ | loadExcl _ _ _ | storeExcl _ _ _ _ | call _ _ _
      | callInd _ _ _ | syscall _ _ | isaRaw _ _ =>
          dsimp only [ProofLib.V4.L2.storeCoalesceOpsAux]
          refine ⟨fun hNo o ho => ?_,
            (storeCoalesceOpsAux_pres sym fuel (ProofLib.V4.L2.Fact.stepOp st _) (op2 :: rest2) term).2⟩
          rcases List.mem_cons.mp ho with rfl | ho'
          · exact hNo _ (List.mem_cons_self ..)
          · exact (storeCoalesceOpsAux_pres sym fuel (ProofLib.V4.L2.Fact.stepOp st _) (op2 :: rest2) term).1
              (fun x hx => hNo x (List.mem_cons_of_mem _ hx)) o ho'

private theorem storeCoalesceBlockStep_pres (sym : SymId) (b : V4Block) :
    (OpsNoCallSym sym b.ops → OpsNoCallSym sym (ProofLib.V4.L2.storeCoalesceBlockStep b).ops) ∧
    TermShapePres b.term (ProofLib.V4.L2.storeCoalesceBlockStep b).term := by
  unfold ProofLib.V4.L2.storeCoalesceBlockStep
  have hC := storeCoalesceOpsAux_pres sym (ProofLib.V4.L2.hoistPurePastStoresAux b.ops []).length
    [] (ProofLib.V4.L2.hoistPurePastStoresAux b.ops []) b.term
  dsimp only [ProofLib.V4.L2.storeCoalesceOps] at hC ⊢
  split
  · exact ⟨fun hNo => hC.1 (hoistPurePastStoresAux_noCall sym b.ops [] hNo), hC.2⟩
  · exact ⟨id, termShapePres_refl b.term⟩

private theorem applyDceOps_noCall (sym : SymId) (rt) :
    ∀ (plan : List Bool) (ops : List Op) (mask : List Bool) (ops' : List Op) (maskEnd : List Bool),
      OpsNoCallSym sym ops →
      ProofLib.V4.L2.applyDceOps .erased rt mask plan ops = some (ops', maskEnd) →
      OpsNoCallSym sym ops'
  | [], [], _, ops', _, _, h => by
      simp only [ProofLib.V4.L2.applyDceOps, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩; exact fun _ hm => by cases hm
  | [], _ :: _, _, _, _, _, h => by simp [ProofLib.V4.L2.applyDceOps] at h
  | _ :: _, [], _, _, _, _, h => by simp [ProofLib.V4.L2.applyDceOps] at h
  | true :: ps, op :: rest, mask, ops', maskEnd, hNo, h => by
      simp only [ProofLib.V4.L2.applyDceOps, Bind.bind, Option.bind_eq_some_iff] at h
      rcases h with ⟨op', hOp', hRest⟩
      have hOpNo := opRemapVarsM_noCall _ sym op op' (hNo op (List.mem_cons_self ..)) hOp'
      have hRestNo : OpsNoCallSym sym rest := fun o ho => hNo o (List.mem_cons_of_mem _ ho)
      cases hK : ProofLib.V4.L2.opPushCount rt op with
      | some k =>
          rw [hK] at hRest
          simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hRest
          rcases hRest with ⟨⟨r', m'⟩, hr', rfl, rfl⟩
          intro o ho
          rcases List.mem_cons.mp ho with rfl | ho'
          · exact hOpNo
          · exact applyDceOps_noCall sym rt ps rest _ r' m' hRestNo hr' o ho'
      | none =>
          rw [hK] at hRest; dsimp only at hRest
          split at hRest
          · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hRest
            rcases hRest with ⟨⟨r', m'⟩, hr', rfl, rfl⟩
            intro o ho
            rcases List.mem_cons.mp ho with rfl | ho'
            · exact hOpNo
            · exact applyDceOps_noCall sym rt ps rest _ r' m' hRestNo hr' o ho'
          · cases hRest
  | false :: ps, op :: rest, mask, ops', maskEnd, hNo, h => by
      simp only [ProofLib.V4.L2.applyDceOps] at h
      have hRestNo : OpsNoCallSym sym rest := fun o ho => hNo o (List.mem_cons_of_mem _ ho)
      split at h
      · cases hK : ProofLib.V4.L2.opPushCount rt op with
        | some k =>
            rw [hK] at h
            exact applyDceOps_noCall sym rt ps rest _ ops' maskEnd hRestNo h
        | none => rw [hK] at h; cases h
      · cases h

private theorem dceBlock_pres (sym : SymId) (rt) (b : V4Block) :
    (OpsNoCallSym sym b.ops → OpsNoCallSym sym (ProofLib.V4.L2.dceBlock .erased rt b).ops) ∧
    TermShapePres b.term (ProofLib.V4.L2.dceBlock .erased rt b).term := by
  unfold ProofLib.V4.L2.dceBlock ProofLib.V4.L2.applyDcePlan
  cases hOps : ProofLib.V4.L2.applyDceOps .erased rt []
      (ProofLib.V4.L2.computeDcePlan .erased rt b) b.ops with
  | none =>
      simp only [Bind.bind, Option.bind_none, Option.getD_none]
      exact ⟨id, termShapePres_refl b.term⟩
  | some p =>
      rcases p with ⟨ops', maskEnd⟩
      simp only [Bind.bind, Option.bind_some]
      cases hTm : ProofLib.V4.L2.termRemapVarsM (ProofLib.V4.L2.remapVar maskEnd) b.term with
      | none =>
          simp only [Option.bind_none, Option.getD_none]
          exact ⟨id, termShapePres_refl b.term⟩
      | some term' =>
          simp only [Option.bind_some, Option.pure_def, Option.getD_some]
          exact ⟨fun hNo => applyDceOps_noCall sym rt _ b.ops [] ops' maskEnd hNo hOps,
            termRemapVarsM_shape _ b.term term' hTm⟩

private theorem runL2PassBlock_pres (sym : SymId) (p : ProofLib.V4.L2.L2PassKind) (b : V4Block) :
    (OpsNoCallSym sym b.ops → OpsNoCallSym sym (ProofLib.V4.L2.runL2PassBlock .erased {} p b).ops) ∧
    TermShapePres b.term (ProofLib.V4.L2.runL2PassBlock .erased {} p b).term := by
  cases p with
  | explodedFlagCmpFusion =>
      unfold ProofLib.V4.L2.runL2PassBlock ProofLib.V4.L2.rewriteBlockWithFacts
      exact ⟨fun hNo => rewriteOpsWithFacts_noCall sym _ (stepExplodedFlags_noCall sym) b.ops [] hNo,
        stepExplodedFlagsTerm_shape _ b.term⟩
  | partialRegInsertFold =>
      unfold ProofLib.V4.L2.runL2PassBlock ProofLib.V4.L2.rewriteBlockWithFacts
      exact ⟨fun hNo => rewriteOpsWithFacts_noCall sym _ (stepPartialReg_noCall sym) b.ops [] hNo,
        termMapVars_shape _ b.term⟩
  | rodataConstFold =>
      unfold ProofLib.V4.L2.runL2PassBlock
      exact ⟨id, termShapePres_refl b.term⟩
  | algebraicSimplify =>
      unfold ProofLib.V4.L2.runL2PassBlock ProofLib.V4.L2.rewriteBlockWithFacts
      exact ⟨fun hNo => rewriteOpsWithFacts_noCall sym _ (stepAlgebraic_noCall sym) b.ops [] hNo,
        termMapVars_shape _ b.term⟩
  | storeCoalesce =>
      unfold ProofLib.V4.L2.runL2PassBlock
      dsimp only [↓reduceIte]
      have ⟨h1O, h1T⟩ := storeCoalesceBlockStep_pres sym b
      generalize ProofLib.V4.L2.storeCoalesceBlockStep b = b1 at h1O h1T ⊢
      have ⟨h2O, h2T⟩ := storeCoalesceBlockStep_pres sym b1
      generalize ProofLib.V4.L2.storeCoalesceBlockStep b1 = b2 at h2O h2T ⊢
      have ⟨h3O, h3T⟩ := storeCoalesceBlockStep_pres sym b2
      generalize ProofLib.V4.L2.storeCoalesceBlockStep b2 = b3 at h3O h3T ⊢
      have ⟨h4O, h4T⟩ := storeCoalesceBlockStep_pres sym b3
      exact ⟨fun hNo => h4O (h3O (h2O (h1O hNo))),
        termShapePres_trans h1T (termShapePres_trans h2T (termShapePres_trans h3T h4T))⟩
  | deadCodeElim =>
      unfold ProofLib.V4.L2.runL2PassBlock
      exact dceBlock_pres sym (ProofLib.V4.L2.rawTableLookup []) b

private theorem foldl_runL2PassBlock_pres (sym : SymId) :
    ∀ (ps : List ProofLib.V4.L2.L2PassKind) (b : V4Block),
      (OpsNoCallSym sym b.ops →
        OpsNoCallSym sym (ps.foldl (fun acc p => ProofLib.V4.L2.runL2PassBlock .erased {} p acc) b).ops) ∧
      TermShapePres b.term
        (ps.foldl (fun acc p => ProofLib.V4.L2.runL2PassBlock .erased {} p acc) b).term
  | [], b => ⟨id, termShapePres_refl b.term⟩
  | p :: ps, b => by
      have ⟨h1O, h1T⟩ := runL2PassBlock_pres sym p b
      have ⟨h2O, h2T⟩ := foldl_runL2PassBlock_pres sym ps (ProofLib.V4.L2.runL2PassBlock .erased {} p b)
      exact ⟨fun hNo => h2O (h1O hNo), termShapePres_trans h1T h2T⟩

private theorem raiseBlock_erased_pres (sym : SymId) (b : V4Block) :
    (OpsNoCallSym sym b.ops → OpsNoCallSym sym (raiseBlock .erased {} b).ops) ∧
    TermShapePres b.term (raiseBlock .erased {} b).term :=
  foldl_runL2PassBlock_pres sym ({} : ProofLib.V4.L2.L2Hints).passes b

/-- Exact equality `raiseFn .erased (splitTailSymFn deallocSym tailSym l1) {} =
    splitTailSymFn deallocSym tailSym l2`, needing only a single-block `rfl` on `l1.blocks[tailIdx]?`
    (zero whole-function `raiseFn` evaluation). -/
theorem raiseFn_splitTailSym_eq
    (l1 l2 : V4Fn) (deallocSym tailSym : SymId) (tailIdx : Nat)
    (hL2 : l2 = raiseFn .erased l1 {})
    (hNoTailL1 : ∀ i, i ≠ tailIdx → ∀ b, l1.blocks[i]? = some b →
      ∀ c avs, b.term ≠ .tailCall deallocSym c avs)
    (hTailBlk : ∃ b1, l1.blocks[tailIdx]? = some b1 ∧
      raiseBlock .erased {} (splitTailSymBlock deallocSym tailSym b1) =
      splitTailSymBlock deallocSym tailSym (raiseBlock .erased {} b1)) :
    raiseFn .erased (splitTailSymFn deallocSym tailSym l1) {} =
      splitTailSymFn deallocSym tailSym l2 := by
  have hm1 := raiseFn_meta .erased (splitTailSymFn deallocSym tailSym l1) {}
  have hm2 := raiseFn_meta .erased l1 {}
  have hb1 := raiseFn_blocks_eq_map .erased (splitTailSymFn deallocSym tailSym l1) {} (Or.inl rfl)
  have hb2 := raiseFn_blocks_eq_map .erased l1 {} (Or.inl rfl)
  have hcc : (raiseFn .erased (splitTailSymFn deallocSym tailSym l1) {}).cc =
      (splitTailSymFn deallocSym tailSym l2).cc := by
    rw [hm1.1]; dsimp only [splitTailSymFn]; rw [hL2, hm2.1]
  have hen : (raiseFn .erased (splitTailSymFn deallocSym tailSym l1) {}).entry =
      (splitTailSymFn deallocSym tailSym l2).entry := by
    rw [hm1.2.1]; dsimp only [splitTailSymFn]; rw [hL2, hm2.2.1]
  have hal : (raiseFn .erased (splitTailSymFn deallocSym tailSym l1) {}).allocas =
      (splitTailSymFn deallocSym tailSym l2).allocas := by
    rw [hm1.2.2]; dsimp only [splitTailSymFn]; rw [hL2, hm2.2.2]
  have hbl : (raiseFn .erased (splitTailSymFn deallocSym tailSym l1) {}).blocks =
      (splitTailSymFn deallocSym tailSym l2).blocks := by
    rw [hb1]
    dsimp only [splitTailSymFn]
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_map]
    have hL2Get : l2.blocks[i]? = (l1.blocks[i]?).map (raiseBlock .erased {}) := by
      rw [hL2, hb2, List.getElem?_map]
    rw [hL2Get]
    cases h1 : l1.blocks[i]? with
    | none => simp only [Option.map_none]
    | some b1 =>
        simp only [Option.map_some]
        by_cases hi : i = tailIdx
        · subst hi
          rcases hTailBlk with ⟨b1', hb1', hEq⟩
          rw [h1] at hb1'; cases hb1'
          exact congrArg some hEq
        · have hNo1 := hNoTailL1 i hi b1 h1
          have hSplit1 : splitTailSymBlock deallocSym tailSym b1 = b1 := by
            cases b1 with
            | mk ps ops tm =>
              simp only [splitTailSymBlock]; congr 1
              cases tm with
              | tailCall s c avs =>
                  have hne : s ≠ deallocSym := fun h => hNo1 c avs (h ▸ rfl)
                  simp [splitTailSymTerm, beq_false_of_ne hne]
              | _ => rfl
          rw [hSplit1]
          have hT := (raiseBlock_erased_pres tailSym b1).2
          apply congrArg some
          generalize raiseBlock .erased {} b1 = rb at hT ⊢
          cases rb with
          | mk ps ops tm =>
            simp only [splitTailSymBlock]; congr 1
            cases tm with
            | tailCall s c avs =>
                rcases hT.2 s c avs rfl with ⟨avs0, hb1Tm, _⟩
                have hne : s ≠ deallocSym := fun h => hNo1 c avs0 (h ▸ hb1Tm)
                simp [splitTailSymTerm, beq_false_of_ne hne]
            | _ => rfl
  generalize raiseFn .erased (splitTailSymFn deallocSym tailSym l1) {} = fnA at hcc hen hal hbl ⊢
  generalize splitTailSymFn deallocSym tailSym l2 = fnB at hcc hen hal hbl ⊢
  cases fnA; cases fnB; dsimp only at hcc hen hal hbl; subst hcc; subst hen; subst hal; subst hbl; rfl

private theorem cutTailRetFn_splitTailSym
    (fn : V4Fn) (deallocSym tailSym : SymId) (deallocCcId : CallConvId)
    (hOnlyDeallocCc : ∀ b ∈ fn.blocks, ∀ s c avs,
      b.term = .tailCall s c avs → s = deallocSym ∧ c = deallocCcId) :
    cutTailRetFn tailSym deallocCcId (splitTailSymFn deallocSym tailSym fn) =
      cutTailRetFn deallocSym deallocCcId fn := by
  cases fn with
  | mk cc en al bl =>
    simp only [cutTailRetFn, splitTailSymFn, List.map_map]
    congr 1
    apply List.map_congr_left
    intro b hb
    dsimp only [Function.comp_apply, cutTailRetBlock, splitTailSymBlock]
    congr 1
    cases htm : b.term with
    | tailCall s c avs =>
        have ⟨hs, hc⟩ := hOnlyDeallocCc b hb s c avs htm
        subst hs; subst hc
        simp [splitTailSymTerm, cutTailRetTerm]
    | _ => rfl

/-- Lift `Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp` across `FnRefinesTerm`. -/
theorem abiLowerSoundTermNoTpidrWithTailAllocaAtSp_of_refines
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx} {cc : CallConv Arm64Loc}
    {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : BitVec 64 → (AllocaId → BitVec 64) → Prop} {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas)
    (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit entry ctx envCtx cc
      stackNeed flavor abPred fnLo) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit entry ctx envCtx cc
      stackNeed flavor abPred fnHi :=
  Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp.of_refines hAlloc hCtx hRef hLower

/-- Monotonicity of `wpBlockTerm` when `env2` extends `env1.calls` on all `Op.call` sites
    occurring in a tail-call-free function `fn` (with identical `symAddr` and `callsInd`). -/
private theorem wpOps_calls_mono
    {env1 env2 : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (hSym : env1.symAddr = env2.symAddr)
    (hInd : env1.callsInd = env2.callsInd) :
    ∀ (ops : List Op) (env : List Val) (k1 k2 : List Val → SepProp),
      (∀ op ∈ ops, ∀ sym cc args, op = .call sym cc args →
        ∀ spec, env1.calls sym cc spec → env2.calls sym cc spec) →
      (∀ env', k1 env' ⊢ k2 env') →
      wpOps arm64V4Arch .erased env1 cfg ab onExit ops env k1 ⊢
        wpOps arm64V4Arch .erased env2 cfg ab onExit ops env k2
  | [], env, k1, k2, _, hk => hk env
  | op :: rest, env, k1, k2, hCalls, hk => by
      have ih := @wpOps_calls_mono env1 env2 cfg ab onExit hSym hInd rest
      have hRest : ∀ o ∈ rest, ∀ s c a, o = .call s c a →
          ∀ sp, env1.calls s c sp → env2.calls s c sp :=
        fun o ho => hCalls o (List.mem_cons_of_mem _ ho)
      by_cases hIsCall : ∃ sym cc avs, op = .call sym cc avs
      · rcases hIsCall with ⟨sym, cc, avs, rfl⟩
        simp only [wpOps, ProofLib.V4.wpOp, arm64V4Arch]
        refine sepExists_elim fun spec => pure_sepConj_elim_left fun hC => ?_
        have hC2 := hCalls (.call sym cc avs) (List.mem_cons_self ..) sym cc avs rfl spec hC
        refine Entails.trans ?_ (sepExists_intro _ spec)
        refine pure_sepConj_intro_left hC2 ?_
        refine sepConj_mono_right _ ?_
        refine AtomSep.sepForall_mono fun rets => ?_
        exact sepImp_intro (Entails.trans (sepImp_elim (Entails.refl _)) (ih _ k1 k2 hRest hk))
      · have hEqEnv :
            ProofLib.V4.wpOp arm64V4Arch .erased env1 cfg ab onExit op env
              (fun env' => wpOps arm64V4Arch .erased env1 cfg ab onExit rest env' k1) =
            ProofLib.V4.wpOp arm64V4Arch .erased env2 cfg ab onExit op env
              (fun env' => wpOps arm64V4Arch .erased env1 cfg ab onExit rest env' k1) := by
          cases op with
          | call sym cc avs => exact False.elim (hIsCall ⟨sym, cc, avs, rfl⟩)
          | _ => simp only [ProofLib.V4.wpOp, arm64V4Arch, hSym, hInd]
        exact Entails.trans (Entails.of_eq hEqEnv)
          (ProofLib.V4.wpOp_mono arm64V4Arch .erased env2 cfg ab (fun _ _ h => h) op env
            fun env' => ih env' k1 k2 hRest hk)

private theorem wpBlockTerm_calls_mono
    {env1 env2 : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (hSym : env1.symAddr = env2.symAddr)
    (hInd : env1.callsInd = env2.callsInd)
    (hCalls : ∀ b ∈ fn.blocks, ∀ op ∈ b.ops, ∀ sym cc args, op = .call sym cc args →
      ∀ spec, env1.calls sym cc spec → env2.calls sym cc spec)
    (hNoTail : ∀ b ∈ fn.blocks, ∀ sym cc args, b.term ≠ .tailCall sym cc args)
    (blkId : BlockId) (args : List Val) :
    wpBlockTerm arm64V4Arch .erased env1 cfg fn ab post tailPost onExit blkId args ⊢
      wpBlockTerm arm64V4Arch .erased env2 cfg fn ab post tailPost onExit blkId args := by
  let Φ : BlockId → List Val → SepProp :=
    wpBlockTerm arm64V4Arch .erased env2 cfg fn ab post tailPost onExit
  refine wpBlockTerm_ind arm64V4Arch .erased env1 cfg fn ab post tailPost onExit Φ
    (fun b vs => ?_) blkId args
  unfold wpBlockStep
  cases hBlk : fn.blocks[b]? with
  | none => exact AtomSep.pure_elim False.elim
  | some blk =>
      have hMem : blk ∈ fn.blocks := List.mem_of_getElem? hBlk
      refine Entails.trans ?_ (wpBlockTerm_unfold arm64V4Arch .erased env2 cfg fn ab
        post tailPost onExit b vs)
      unfold wpBlockStep
      rw [hBlk]
      dsimp only
      refine sepConj_mono_right _ ?_
      refine wpOps_calls_mono hSym hInd blk.ops vs.reverse _ _ (hCalls blk hMem) fun env' => ?_
      cases hTm : blk.term with
      | tailCall sym cc avs => exact False.elim (hNoTail blk hMem sym cc avs hTm)
      | tailCallInd fp cc avs =>
          simp only [wpTerm, arm64V4Arch, hInd]
          exact Entails.refl _
      | _ => exact Entails.refl _

/-- Patch a cut `Term.ret` (length 3) back into `Term.tailCall tailSym tailCcId` under
    `wpBlockTerm` on `arm64V4Arch`. -/
theorem wpBlockTerm_patch_tailCall_ret
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn}
    {ab : AllocaId → BitVec 64} {post tailPre tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {tailSym : SymId} {tailCcId : CallConvId}
    (hRetLen : ∀ b ∈ fn.blocks, ∀ rvs, b.term = .ret rvs → rvs.length ≠ 3)
    (hTailLen : ∀ b ∈ fn.blocks, ∀ avs, b.term = .tailCall tailSym tailCcId avs → avs.length = 3)
    (hTailSpec : ∀ vs, vs.length = 3 →
      tailPre vs ⊢ ∃ₛ spec : V4CallSpec SepProp,
        ⌜envCtx.calls tailSym tailCcId spec⌝ ∗
        spec.pre vs ∗ ∀ₛ rets, (spec.post vs rets -∗ tailPost rets))
    (blkId : BlockId) (args : List Val) :
    wpBlockTerm arm64V4Arch .erased envCtx cfg (cutTailRetFn tailSym tailCcId fn) ab
        (smNewTailCutPost post tailPre) tailPost onExit blkId args ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args := by
  let Φ : BlockId → List Val → SepProp :=
    wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit
  refine wpBlockTerm_ind arm64V4Arch .erased envCtx cfg (cutTailRetFn tailSym tailCcId fn) ab
    (smNewTailCutPost post tailPre) tailPost onExit Φ (fun b vs => ?_) blkId args
  unfold wpBlockStep
  simp only [cutTailRetFn, List.getElem?_map]
  cases hBlk : fn.blocks[b]? with
  | none =>
      simp only [Option.map_none]
      exact AtomSep.pure_elim False.elim
  | some blk =>
      simp only [Option.map_some]
      have hMem : blk ∈ fn.blocks := List.mem_of_getElem? hBlk
      refine Entails.trans ?_ (wpBlockTerm_unfold arm64V4Arch .erased envCtx cfg fn ab
        post tailPost onExit b vs)
      unfold wpBlockStep
      rw [hBlk]
      dsimp only [cutTailRetBlock]
      refine sepConj_mono_right _ ?_
      refine wpOps_mono arm64V4Arch .erased envCtx cfg ab (fun _ _ h => h) blk.ops vs.reverse fun env' => ?_
      cases hTerm : blk.term with
      | br tgt avs => exact Entails.refl _
      | condBr c t ta e ea => exact Entails.refl _
      | switch s arms defT => exact Entails.refl _
      | unreachable => exact Entails.refl _
      | tailCallInd fp c avs => exact Entails.refl _
      | ret rvs =>
          dsimp only [cutTailRetTerm, wpTerm, smNewTailCutPost]
          have hNe3 : rvs.length ≠ 3 := hRetLen blk hMem rvs hTerm
          refine sepOr_elim ?_ ?_
          · refine pure_sepConj_elim_left fun hNil => ?_
            rw [hNil]
            exact Entails.refl _
          · refine pure_sepConj_elim_left fun hLen3 => ?_
            have hEq : (envGetList env' rvs).length = rvs.length := by
              simp [envGetList]
            omega
      | tailCall s c avs =>
          dsimp only [cutTailRetTerm]
          by_cases hMatch : (s == tailSym && c == tailCcId) = true
          · simp only [hMatch, ↓reduceIte, wpTerm, smNewTailCutPost]
            have ⟨hs, hc⟩ := Bool.and_eq_true _ _ |>.mp hMatch
            have hs' : s = tailSym := eq_of_beq hs
            have hc' : c = tailCcId := eq_of_beq hc
            subst hs'; subst hc'
            have hLen3 : avs.length = 3 := hTailLen blk hMem avs hTerm
            have hValLen : (envGetList env' avs).length = 3 := by
              simp [envGetList, hLen3]
            refine sepOr_elim ?_ ?_
            · refine pure_sepConj_elim_left fun hNil => ?_
              rw [hNil] at hValLen
              simp at hValLen
            · refine pure_sepConj_elim_left fun _ => ?_
              exact hTailSpec (envGetList env' avs) hValLen
          · have hFalse : (s == tailSym && c == tailCcId) = false :=
              Bool.eq_false_iff.mpr hMatch
            simp only [hFalse, Bool.false_eq_true, ↓reduceIte]
            exact Entails.refl _

/-! ### 4c. Shared V5 Callee Specs & One-Shot `smNew_v5_lift_ok` -/

/-- Shared V5 `V4CallSpec` for `__rust_dealloc` (`freeBlockNoRefundSpec`). -/
@[expose] def smNewFreeBlockV4Spec (ccId : CallConvId)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (size pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 3 0
    (fun xs =>
      ⌜xs = [ptr, BitVec.ofNat 64 size, 1#64] ∧ ptr ≠ 0#64⌝ ∗
      (|==> ptsToUninit ptr size) ∗ block ptr size ∗ heap pa sa)
    (fun _ _ => heap pa sa)

theorem smNewFreeBlockV4Spec_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ccId : CallConvId)
    (cc : CallConv Arm64Loc) (sig : CallSig) (stackNeed : Nat)
    (ptr : BitVec 64) (size pa sa : Nat)
    (hCc : cc.argLocs = [.x 0, .x 1, .x 2] ∧ cc.retLocs = [])
    (hSig : callConvToCallSig? cc stackNeed .sysv = some sig)
    (hStk : m.freeStackNeed ≤ stackNeed)
    (hFree : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr rustDeallocSym)
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig
        (smNewFreeBlockV4Spec ccId m.Heap m.Block ptr size pa sa)) := by
  refine ProofLib.Arm64.V5.abiCallOk_seam_fnSpecAt hSig hStk ?_ ?_
    (ProofLib.Arm64.V5.abiCallOk_bupd_pre hFree)
  · intro rb
    dsimp only [smNewFreeBlockV4Spec, mkV4GprSpec, freeBlockNoRefundSpec, readCallConvArgs]
    rw [hCc.1]
    dsimp only [List.map, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs,
      ProofLib.Arm64.V4.Bridges.matchGprList]
    refine pure_sepConj_elim_left fun ⟨heq, hne⟩ => ?_
    simp only [List.cons.injEq, and_true] at heq
    refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_intro _))
      (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono ?_))
    exact pure_sepConj_intro_left ⟨heq.1, hne⟩ (by sep_perm)
  · intro rb rb'
    dsimp only [smNewFreeBlockV4Spec, mkV4GprSpec, freeBlockNoRefundSpec,
      readCallConvArgs, ProofLib.Arm64.V4.readCallConvRets]
    rw [hCc.1, hCc.2]
    dsimp only [List.map, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs,
      ProofLib.Arm64.V4.Bridges.matchGprList]
    exact Entails.refl _

/-- Entry-`sp0`-parameterized V5 `V4CallSpec` for `SignalMessage::new` (and its mutants),
    taking 9 GPR arguments `[x8, x0..x7]` plus 6 incoming caller stack arguments at
    `[sp0 .. sp0 + 48)`. -/
@[expose] def smNewV5Spec
    (ccId : CallConvId)
    (smPair : SignalMessage × Option (List (BitVec 8)))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
      remoteIkPtr pqMsgPtr sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (ver : BitVec 8) (macKey : BitVec 256) (addrOwn : SepProp)
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail : Nat)
    (sp0 : BitVec 64) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    ∃ₛ w6 w7 : BitVec 64,
      ⌜args = [.int .w64 sretPtr, .int .w64 (ver.zeroExtend 64), .int .w64 macKeyPtr,
               .int .w64 32#64, .int .w64 localAddrOptPtr, .int .w64 remoteAddrPtr,
               .int .w64 srkPtr, .int .w64 w6, .int .w64 w7] ∧
        w6.truncate 32 = counter ∧ w7.truncate 32 = prevCounter ∧
        sp0.toNat + 48 ≤ 2 ^ 64 ∧
        macKeyPtr.toNat + 32 ≤ 2 ^ 64 ∧ ctPtr.toNat + ct.length ≤ 2 ^ 64 ∧
        pqMsgPtr.toNat + pqMsg.length ≤ 2 ^ 64 ∧
        sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
        ct.length + pqMsg.length + 256 ≤ MAX_MALLOC_REQ ∧
        signalMessageNewPhysNeed ct.length pqMsg.length ≤ physAvail ∧
        smNewSlotsNeed ≤ slotsAvail⌝ ∗
      ptsToU64 sp0 .full ctPtr ∗
      ptsToU64 (sp0 + 8#64) .full (BitVec.ofNat 64 ct.length) ∗
      ptsToU64 (sp0 + 16#64) .full localIkPtr ∗
      ptsToU64 (sp0 + 24#64) .full remoteIkPtr ∗
      ptsToU64 (sp0 + 32#64) .full pqMsgPtr ∗
      ptsToU64 (sp0 + 40#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
      ptsToUninit sretPtr 120 ∗
      ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
      addrOwn ∗
      PublicKeyAt srkPtr dqSrk srk ∗
      ptsTo ctPtr dqCt ct ∗
      IdentityKeyAt localIkPtr dqLik localIk ∗
      IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
      ptsTo pqMsgPtr dqPq pqMsg ∗
      heap physAvail slotsAvail
  post := fun _ rv =>
    ⌜rv = []⌝ ∗
    ptsToU64 sp0 .full ctPtr ∗
    ptsToU64 (sp0 + 8#64) .full (BitVec.ofNat 64 ct.length) ∗
    ptsToU64 (sp0 + 16#64) .full localIkPtr ∗
    ptsToU64 (sp0 + 24#64) .full remoteIkPtr ∗
    ptsToU64 (sp0 + 32#64) .full pqMsgPtr ∗
    ptsToU64 (sp0 + 40#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
    ∃ₛ pa' sa' : Nat,
      ⌜physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ pa' ∧
        slotsAvail - smNewSlotsNeed ≤ sa'⌝ ∗
      SignalMessageResultOwn block sretPtr .full (.ok smPair) ∗
      ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
      addrOwn ∗
      PublicKeyAt srkPtr dqSrk srk ∗
      ptsTo ctPtr dqCt ct ∗
      IdentityKeyAt localIkPtr dqLik localIk ∗
      IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
      ptsTo pqMsgPtr dqPq pqMsg ∗
      heap pa' sa'

/-- Minimal `MachineRegs` populated with GPR arguments `x0..x7` from `xs`. -/
abbrev smNewRegsOfGprs (xs : List (BitVec 64)) : MachineRegs :=
  { x0 := xs.getD 0 0#64
    x1 := xs.getD 1 0#64
    x2 := xs.getD 2 0#64
    x3 := xs.getD 3 0#64
    x4 := xs.getD 4 0#64
    x5 := xs.getD 5 0#64
    x6 := xs.getD 6 0#64
    x7 := xs.getD 7 0#64 }

/-- Generic `Arm64EnvCtx` whose `calls` relation holds for every `V4CallSpec` witnessed by a
    sound `FnSpecAt` at `symAddr sym`. Gives a trivial `Arm64ExtSound` proof and lifts arbitrary
    GPR `AbiCallOk` contracts via `smNewAbiEnvCtx_calls_gpr`. -/
@[expose] def smNewAbiEnvCtx {onExit : ProcessOutcome → Prop}
    (ctx : SepProp) (ccTable : CallConvTable Arm64Loc)
    (symAddr : SymId → BitVec 64) (stackOf : SymId → Nat) : Arm64EnvCtx where
  symAddr := symAddr
  callConvs := ccTable
  calls := fun sym ccId sp =>
    ∃ cc sig, ccTable.lookup ccId = some cc ∧
      callConvToCallSig? cc (stackOf sym) .sysv = some sig ∧
      ctx ⊢ FnSpecAt onExit (symAddr sym) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig sp)
  callsInd := fun _ _ _ => False

theorem smNewAbiEnvCtx_sound {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (ccTable : CallConvTable Arm64Loc) (symAddr : SymId → BitVec 64)
    (stackOf : SymId → Nat) :
    Arm64ExtSound onExit ctx (smNewAbiEnvCtx (onExit := onExit) ctx ccTable symAddr stackOf)
      stackOf .sysv := by
  intro sym ccId cc sig sp ⟨cc', sig', hLk', hSig', hFn⟩ hLk hSig
  dsimp only [smNewAbiEnvCtx] at hLk
  rw [hLk'] at hLk; cases hLk
  rw [hSig'] at hSig; cases hSig
  exact hFn

theorem smNewAbiEnvCtx_calls_gpr {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (symAddr : SymId → BitVec 64)
    (stackOf : SymId → Nat)
    (sym : SymId) (ccId nA nR : Nat) {abi : AbiSpec}
    (hCc : ccTable.lookup ccId = some (ProofLib.Arm64.V4.aapcs64CallConv nA nR 0 0 false))
    (hStack : abi.stackNeed ≤ stackOf sym)
    (hOk : AbiCallOk onExit (symAddr sym) ctx abi .sysv)
    (hPreEq : ∀ rb, abi.pre (smNewRegsOfGprs (ProofLib.Arm64.V5.aapcs64GprVals nA rb)) =
      abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (smNewRegsOfGprs (ProofLib.Arm64.V5.aapcs64GprVals nA rb))
        (smNewRegsOfGprs (ProofLib.Arm64.V5.aapcs64GprVals nR rb')) =
      abi.post rb rb')
    (hA : nA ≤ 8 := by decide) (hR : nR ≤ 8 := by decide) :
    MidProg.empty.fns sym = none ∧
      (smNewAbiEnvCtx (onExit := onExit) ctx ccTable symAddr stackOf).calls sym ccId
        (mkV4GprSpec ccId nA nR
          (fun xs => abi.pre (smNewRegsOfGprs xs))
          (fun xs rs => abi.post (smNewRegsOfGprs xs) (smNewRegsOfGprs rs))) := by
  refine ⟨rfl, ProofLib.Arm64.V4.aapcs64CallConv nA nR 0 0 false,
    CallSig.c nA nR (stackOf sym) .sysv, hCc,
    ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C nA nR (stackOf sym) .sysv hA hR, ?_⟩
  exact AtomSep.ABI.V2.FnSpecAt.ofAbiCallOk (ccId := ccId) (nArgs := nA) (nRets := nR)
    (stackNeed := stackOf sym) hStack
    (fun rb => Entails.of_eq (hPreEq rb))
    (fun rb rb' => Entails.of_eq (hPostEq rb rb').symm)
    hOk hA hR

/-- Internal combined `Arm64EnvCtx` extending `machEnvCtxAtSp` with tail-call `__rust_dealloc`
    specs on `(tailSym, deallocCcId)`. -/
private def smNewTailEnvCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) (ext : Arm64EnvCtx) (stackOf : SymId → Nat)
    (callerSp : BitVec 64) (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64)
    (m : MallocngIface onExit pl) (tailSym : SymId) (deallocCcId : CallConvId) :
    Arm64EnvCtx where
  symAddr := ext.symAddr
  callConvs := ext.callConvs
  calls := fun sym ccId spec =>
    if sym == tailSym && ccId == deallocCcId then
      ∃ (ptr : BitVec 64) (size pa sa : Nat),
        spec = ProofLib.Arm64.V4.V4CallSpec.withTailAlloca allocas ab
          (smNewFreeBlockV4Spec deallocCcId m.Heap m.Block ptr size pa sa)
    else
      (machEnvCtxAtSp onExit ctx ext stackOf callerSp .sysv).calls sym ccId spec
  callsInd := ext.callsInd

/-- Convert a plain `Arm64ExtSound` (register-only callees) into `Arm64ExtSoundAtSp` for any
    `callerSp`. -/
theorem arm64ExtSoundAtSp_of_extSound {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {callerSp : BitVec 64} {flavor : AbiFlavor}
    (hExt : Arm64ExtSound onExit ctx ext stackOf flavor) :
    Arm64ExtSoundAtSp onExit ctx ext stackOf callerSp flavor := by
  intro sym ccId cc sig spec hCall hLk hSig
  exact Entails.trans (hExt sym ccId cc sig spec hCall hLk hSig)
    ProofLib.Arm64.V4.FnSpecAt.toCallSpecAtSp_of_toCallSpec

/-- One-shot V5 ABI lift for `SignalMessage::new` and its mutant variants (`SignalMsgNewMutant`,
    `WrongSenderNew`, `WrongReceiverNew`): lifts a Tier-0 `progArch` WP proof on
    `cutTailRetFn deallocSym deallocCcId l2` directly to `AbiCallOk` on
    `signalMessageNewCallSpecOf`. -/
theorem smNew_v5_lift_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [hPers : SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (l1 l2 : V4Fn)
    (deallocSym : SymId) (deallocCcId : CallConvId) (tailIdx : Nat)
    (ext : Arm64EnvCtx) (stackOf : SymId → Nat)
    (smNew : BitVec 8 → BitVec 256 → Option (List (BitVec 8)) → PublicKey →
      BitVec 32 → BitVec 32 → List (BitVec 8) → IdentityKey → IdentityKey →
      List (BitVec 8) → SignalMessage × Option (List (BitVec 8)))
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
      remoteIkPtr pqMsgPtr sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (ver : BitVec 8) (macKey : BitVec 256) (addrOwn : SepProp)
    (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints l1 = true)
    (hNoTls : fnUsesTlsBase l1 = false)
    (hL2 : l2 = raiseFn .erased l1 {})
    (hCcLk : ccTable.lookup l1.cc = some cc)
    (hCcArgs : cc.argLocs = [.x 8, .x 0, .x 1, .x 2, .x 3, .x 4, .x 5, .x 6, .x 7] ∧
      cc.retLocs = [])
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hDeallocCc : ∀ dc, ccTable.lookup deallocCcId = some dc →
      dc.argLocs = [.x 0, .x 1, .x 2] ∧ dc.retLocs = [])
    (hExtCc : ext.callConvs = ccTable)
    (hFrLe : hints.frameSize ≤ smNewStackNeed m)
    (hNoTailAlloc : hints.tailAllocCallees = [])
    (hNoDataRefs : hints.dataRefs = [])
    (hNoIndCalls : hints.indCalls = [])
    (hNoGotRefs : hints.gotRefs = [])
    (hNoSyms : hints.syms = [])
    (hNoIndCallees : hints.indCallees = [])
    (hNoGotPairs : hints.gotPairs = [])
    (hNoTlsDesc : hints.tlsDescRefs = [])
    (hNoIndExt : hints.indCalleesExt = [])
    (hNoTailInd : hints.tailAllocIndCallees = [])
    (hNoJmpTbl : hints.jumpTablesExt = [])
    (hFresh : ∀ c ∈ hints.callees, c.sym ≠ smNewTailDeallocSym)
    (hDeallocNeTail : deallocSym ≠ smNewTailDeallocSym)
    (hDeallocNotSelf : ∀ c ∈ hints.callees, c.sym = deallocSym → c.target ≠ .atom atom.id 0)
    (hNoOpTail : ∀ b ∈ l1.blocks, ∀ op ∈ b.ops, ∀ c args, op ≠ .call smNewTailDeallocSym c args)
    (hNoTailL1 : ∀ i, i ≠ tailIdx → ∀ b, l1.blocks[i]? = some b →
      ∀ c avs, b.term ≠ .tailCall deallocSym c avs)
    (hTailBlk : ∃ b1, l1.blocks[tailIdx]? = some b1 ∧
      raiseBlock .erased {} (splitTailSymBlock deallocSym smNewTailDeallocSym b1) =
      splitTailSymBlock deallocSym smNewTailDeallocSym (raiseBlock .erased {} b1))
    (hRetLenL1 : ∀ b ∈ l1.blocks, ∀ rvs, b.term = .ret rvs → rvs.length ≠ 3)
    (hTailLenL1 : ∀ b ∈ l1.blocks, ∀ s c avs,
      b.term = .tailCall s c avs → s = deallocSym ∧ c = deallocCcId ∧ avs.length = 3)
    (hTailStack : m.freeStackNeed ≤ smNewStackNeed m - hints.frameSize)
    (hStackLe : ∀ d ∈ hints.callees, stackOf d.sym ≤ smNewStackNeed m - hints.frameSize)
    (hTargets : ∀ d ∈ hints.callees,
      d.flavor = .sysv ∧ pl.isUndefWeakTarget d.target = false ∧
      pl.resolveTarget d.target d.addend = ext.symAddr d.sym)
    (hDeallocAddr : ext.symAddr deallocSym = pl.symAddr rustDeallocSym)
    (hExt : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hDeallocOk : ∀ (ptr : BitVec 64) (size pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed))
    (hWp : ∀ (sp0 : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      FrameChunksAbLayoutAt sp0 hints.frameSize hints.chunks ab →
      ((smNewV5Spec l1.cc (smNew ver macKey serializedAddrs srk counter prevCounter ct
            localIk remoteIk pqMsg)
          m.Heap m.Block macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr
          localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
          ver macKey addrOwn srk counter prevCounter ct pqMsg localIk remoteIk
          physAvail slotsAvail sp0).pre args ∗
        midAllocaRes arm64V4Arch.logic l2.allocas ab) ⊢
      wpFnTerm
        (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } (cutTailRetFn deallocSym deallocCcId l2) ab
        (smNewTailCutPost
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic l2.allocas ab ∗
            (smNewV5Spec l1.cc (smNew ver macKey serializedAddrs srk counter prevCounter ct
                localIk remoteIk pqMsg)
              m.Heap m.Block macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr
              localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
              ver macKey addrOwn srk counter prevCounter ct pqMsg localIk remoteIk
              physAvail slotsAvail sp0).post args rets))
          (smNewDeallocTailPre l2.allocas ab m.Heap m.Block physAvail slotsAvail
            ct.length pqMsg.length
            (ptsToU64 sp0 .full ctPtr ∗
             ptsToU64 (sp0 + 8#64) .full (BitVec.ofNat 64 ct.length) ∗
             ptsToU64 (sp0 + 16#64) .full localIkPtr ∗
             ptsToU64 (sp0 + 24#64) .full remoteIkPtr ∗
             ptsToU64 (sp0 + 32#64) .full pqMsgPtr ∗
             ptsToU64 (sp0 + 40#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
             SignalMessageResultOwn m.Block sretPtr .full
               (.ok (smNew ver macKey serializedAddrs srk counter prevCounter ct
                 localIk remoteIk pqMsg)) ∗
             ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
             addrOwn ∗
             PublicKeyAt srkPtr dqSrk srk ∗
             ptsTo ctPtr dqCt ct ∗
             IdentityKeyAt localIkPtr dqLik localIk ∗
             IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
             ptsTo pqMsgPtr dqPq pqMsg)))
        (fun _ => ⌜False⌝)
        (fun o _ => onExit o) args)
    (hNoStxr : ProofLib.V4.fnHasNoStoreExcl (splitTailSymFn deallocSym smNewTailDeallocSym l1) = true := by decide +kernel) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (signalMessageNewCallSpecOf smNew m.Heap m.Block macKeyPtr localAddrOptPtr
        remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
        dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs
        srk counter prevCounter ct pqMsg localIk remoteIk physAvail slotsAvail
        (signalMessageNewPhysNeed ct.length pqMsg.length)
        smNewSlotsNeed (smNewStackNeed m)) := by
  let tailSym := smNewTailDeallocSym
  let hints' := splitTailSymHints deallocSym tailSym hints
  let l1' := splitTailSymFn deallocSym tailSym l1
  let l2' := raiseFn .erased l1' {}
  let mcs := smNewStackNeed m - hints.frameSize
  let calleeStack : Arm64AtomCalleeDesc → Nat :=
    fun d => if d.sym == tailSym then m.freeStackNeed else stackOf d.sym
  let envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx :=
    fun ab => smNewTailEnvCtx ctx ext stackOf
      (frameChunksCallerSp hints.frameSize hints.chunks ab) l1.allocas ab m tailSym deallocCcId
  have hOnlyDeallocTail : ∀ b ∈ l1.blocks, ∀ s c args,
      b.term = .tailCall s c args → s = deallocSym ∧ c = deallocCcId :=
    fun b hb s c args h => let ⟨hs, hc, _⟩ := hTailLenL1 b hb s c args h; ⟨hs, hc⟩
  have hL2Blocks : l2.blocks = l1.blocks.map (raiseBlock .erased {}) := by
    rw [hL2]; exact raiseFn_blocks_eq_map .erased l1 {} (Or.inl rfl)
  have hNoOpTailL2 : ∀ b ∈ l2.blocks, ∀ op ∈ b.ops, ∀ c args, op ≠ .call smNewTailDeallocSym c args := by
    intro b hb
    rw [hL2Blocks] at hb
    rcases List.mem_map.mp hb with ⟨b0, hb0, rfl⟩
    exact (raiseBlock_erased_pres smNewTailDeallocSym b0).1 (hNoOpTail b0 hb0)
  have hRetLenL2 : ∀ b ∈ l2.blocks, ∀ rvs, b.term = .ret rvs → rvs.length ≠ 3 := by
    intro b hb rvs htm
    rw [hL2Blocks] at hb
    rcases List.mem_map.mp hb with ⟨b0, hb0, rfl⟩
    rcases (raiseBlock_erased_pres tailSym b0).2.1 rvs htm with ⟨rvs0, htm0, hlen⟩
    rw [hlen]; exact hRetLenL1 b0 hb0 rvs0 htm0
  have hTailLenL2 : ∀ b ∈ l2.blocks, ∀ s c avs,
      b.term = .tailCall s c avs → s = deallocSym ∧ c = deallocCcId ∧ avs.length = 3 := by
    intro b hb s c avs htm
    rw [hL2Blocks] at hb
    rcases List.mem_map.mp hb with ⟨b0, hb0, rfl⟩
    rcases (raiseBlock_erased_pres tailSym b0).2.2 s c avs htm with ⟨avs0, htm0, hlen⟩
    have ⟨hs, hc, h3⟩ := hTailLenL1 b0 hb0 s c avs0 htm0
    exact ⟨hs, hc, hlen.trans h3⟩
  have hNoTermTailL1 : ∀ b ∈ l1.blocks, ∀ c args, b.term ≠ .tailCall tailSym c args := by
    intro b hb c args htm
    exact hDeallocNeTail (hOnlyDeallocTail b hb tailSym c args htm).1.symm
  have hChk' : checkArm64Atom atom ccTable hints' l1' = true :=
    checkArm64Atom_splitTailSym atom ccTable hints l1 deallocSym tailSym
      hChk hNoTailAlloc hFresh hDeallocNotSelf hNoTermTailL1
  have hLowerL1 : Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit (pl.atomAddr atom.id) ctx
      envCtx cc (hints'.frameSize + mcs) .sysv
      (fun sp0 ab => FrameChunksAbLayoutAt sp0 hints'.frameSize hints'.chunks ab) l1' := by
    refine arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp onExit atom pl ctx ccTable cc
      hints' l1' envCtx mcs calleeStack hCcLk hPres hCode hVen hChk' ?_ ?_ ?_ ?_
      (hDataRefs := by intro _ d _ hd; rw [show hints'.dataRefs = [] from hNoDataRefs] at hd; cases hd)
      (hIndStackLe := by intro d hd; rw [show hints'.indCalls = [] from hNoIndCalls] at hd; cases hd)
      (hIndCalls := by intro _ d _ _ _ _ hd; rw [show hints'.indCalls = [] from hNoIndCalls] at hd; cases hd)
      (hGotRefs := by intro _ d _ hd; rw [show hints'.gotRefs = [] from hNoGotRefs] at hd; cases hd)
      (hSyms := by intro _ d _ hd; rw [show hints'.syms = [] from hNoSyms] at hd; cases hd)
      (hIndCalleesLe := by intro d hd; rw [show hints'.indCallees = [] from hNoIndCallees] at hd; cases hd)
      (hTailIndCalleesLe := by intro d hd; rw [show hints'.indCallees = [] from hNoIndCallees] at hd; cases hd)
      (hCallsInd := by intro _ d _ _ _ _ _ hd; rw [show hints'.indCallees = [] from hNoIndCallees] at hd; cases hd)
      (hGotPairs := by intro _ d _ hd; rw [show hints'.gotPairs = [] from hNoGotPairs] at hd; cases hd)
      (hTlsDescRefs := by intro _ d _ hd; rw [show hints'.tlsDescRefs = [] from hNoTlsDesc] at hd; cases hd)
      (hNoTailAlloc := by intro d hd; rw [show hints'.tailAllocCallees = [] from hNoTailAlloc] at hd; cases hd)
      (hNoIndExt := by intro d hd; rw [show hints'.indCalleesExt = [] from hNoIndExt] at hd; cases hd)
      (hNoTailInd := by intro d hd; rw [show hints'.tailAllocIndCallees = [] from hNoTailInd] at hd; cases hd)
      (hJumpTablesExt := by intro _ d _ hd; rw [show hints'.jumpTablesExt = [] from hNoJmpTbl] at hd; cases hd)
      (hNoStxr := hNoStxr)
    · -- hStackLe
      intro d hd
      simp only [hints', splitTailSymHints, List.mem_append, List.mem_map, List.mem_filter] at hd
      rcases hd with hdOrig | ⟨c, ⟨_, _⟩, rfl⟩
      · have hNe : d.sym ≠ tailSym := hFresh d hdOrig
        simp only [calleeStack, beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]
        exact hStackLe d hdOrig
      · simp only [calleeStack, beq_self_eq_true, ↓reduceIte]
        exact hTailStack
    · -- hCalls (only non-tail calls, so desc.sym ≠ tailSym)
      intro ab desc calleeCc sig spec _ hOpCall hdMem hLk hSig hEnvCall
      rcases hOpCall with ⟨b', hb'Mem, argVars, hOpMem⟩
      rcases List.mem_map.mp hb'Mem with ⟨b, hbMem, rfl⟩
      have hNeTail : desc.sym ≠ tailSym := fun heq =>
        hNoOpTail b hbMem (.call desc.sym desc.ccId argVars) hOpMem desc.ccId argVars (heq ▸ rfl)
      have hdOrig : desc ∈ hints.callees := by
        simp only [hints', splitTailSymHints, List.mem_append, List.mem_map] at hdMem
        rcases hdMem with h1 | ⟨c, _, hEq⟩
        · exact h1
        · exact False.elim (hNeTail (by rw [← hEq]))
      have ⟨hFlav, hWeak, hRes⟩ := hTargets desc hdOrig
      have hMachCall : (machEnvCtxAtSp onExit ctx ext stackOf
          (frameChunksCallerSp hints.frameSize hints.chunks ab) .sysv).calls
          desc.sym desc.ccId spec := by
        simpa [envCtx, smNewTailEnvCtx, hNeTail] using hEnvCall
      have hStkEq : calleeStack desc = stackOf desc.sym := by
        simp [calleeStack, hNeTail]
      rw [hStkEq, hFlav] at hSig
      refine ⟨hWeak, ?_⟩
      rw [hRes]
      exact machEnvCtxAtSp_fnSpecAt (hExtCc ▸ hLk) hSig hMachCall
    · -- hNoTls
      rw [fnUsesTlsBase_splitTailSymFn]; exact hNoTls
    · -- hTailCalls (only (tailSym, deallocCcId))
      intro ab desc calleeCc sig spec _ hTermCall hdMem hLk hSig hEnvCall
      rcases hTermCall with ⟨b', hb'Mem, argVars, hTmEq⟩
      rcases List.mem_map.mp hb'Mem with ⟨b, hbMem, rfl⟩
      have ⟨hSymEq, hCcEq⟩ : desc.sym = tailSym ∧ desc.ccId = deallocCcId := by
        dsimp only [splitTailSymBlock] at hTmEq
        cases hBtm : b.term with
        | tailCall s c avs =>
            have ⟨hs, hc⟩ := hOnlyDeallocTail b hbMem s c avs hBtm
            subst hs; subst hc
            rw [hBtm] at hTmEq
            simp only [splitTailSymTerm, beq_self_eq_true, ↓reduceIte, Term.tailCall.injEq] at hTmEq
            exact ⟨hTmEq.1.symm, hTmEq.2.1.symm⟩
        | _ => rw [hBtm] at hTmEq; cases hTmEq
      have hdFilt : ∃ c ∈ hints.callees, c.sym = deallocSym ∧ desc = { c with sym := tailSym } := by
        simp only [hints', splitTailSymHints, List.mem_append, List.mem_map, List.mem_filter] at hdMem
        rcases hdMem with hOrig | ⟨c, ⟨hcMem, hcSym⟩, rfl⟩
        · exact False.elim (hFresh desc hOrig hSymEq)
        · exact ⟨c, hcMem, eq_of_beq hcSym, rfl⟩
      rcases hdFilt with ⟨cOrig, hcOrigMem, hcOrigSym, rfl⟩
      have ⟨hFlav, hWeak, hRes⟩ := hTargets cOrig hcOrigMem
      have hSpecEq : ∃ (ptr : BitVec 64) (size pa sa : Nat),
          spec = ProofLib.Arm64.V4.V4CallSpec.withTailAlloca l1.allocas ab
            (smNewFreeBlockV4Spec deallocCcId m.Heap m.Block ptr size pa sa) := by
        dsimp only [envCtx, smNewTailEnvCtx] at hEnvCall
        dsimp only at hCcEq
        simpa [hCcEq] using hEnvCall
      rcases hSpecEq with ⟨ptr, size, pa, sa, rfl⟩
      let realSpec := smNewFreeBlockV4Spec deallocCcId m.Heap m.Block ptr size pa sa
      refine ⟨realSpec, ?_, fun _ _ => Entails.refl _, hWeak, ?_⟩
      · intro args
        dsimp only [ProofLib.Arm64.V4.V4CallSpec.withTailAlloca, l1', splitTailSymFn]
        exact AtomSep.bupd_frame_r _ _
      · have hStkEq : calleeStack { cOrig with sym := tailSym } = m.freeStackNeed := by
          simp [calleeStack]
        rw [hStkEq, hFlav] at hSig
        have hAddrEq : pl.resolveTarget cOrig.target cOrig.addend = pl.symAddr rustDeallocSym := by
          rw [hRes, hcOrigSym, hDeallocAddr]
        rw [hAddrEq]
        exact smNewFreeBlockV4Spec_fnSpecAt m deallocCcId calleeCc sig m.freeStackNeed
          ptr size pa sa (hDeallocCc calleeCc (hCcEq ▸ hLk)) hSig (Nat.le_refl _)
          (hDeallocOk ptr size pa sa)
  -- Lift `hLowerL1` from `l1'` to `l2' = raiseFn .erased l1' {}`
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx hPers l2' l1' :=
    ProofLib.V4.L2.raise_sound_pure_term arm64V4Arch .erased ctx hPers l1' l2' {} rfl rfl rfl
  have hLowerL2' : Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit (pl.atomAddr atom.id) ctx
      envCtx cc (hints.frameSize + mcs) .sysv
      (fun sp0 ab => FrameChunksAbLayoutAt sp0 hints.frameSize hints.chunks ab) l2' :=
    abiLowerSoundTermNoTpidrWithTailAllocaAtSp_of_refines (raiseFn_meta .erased l1' {}).2.2
      (Entails.refl _) hRef hLowerL1
  -- Apply `abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAllocaAtSp`
  let smPair := smNew ver macKey serializedAddrs srk counter prevCounter ct localIk remoteIk pqMsg
  let v5Spec := smNewV5Spec l1.cc smPair m.Heap m.Block macKeyPtr localAddrOptPtr
    remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
    dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn srk counter prevCounter ct pqMsg
    localIk remoteIk physAvail slotsAvail
  have hL2'Eq : l2' = splitTailSymFn deallocSym tailSym l2 :=
    raiseFn_splitTailSym_eq l1 l2 deallocSym tailSym tailIdx hL2 hNoTailL1 hTailBlk
  have hCutEq : cutTailRetFn tailSym deallocCcId l2' = cutTailRetFn deallocSym deallocCcId l2 := by
    rw [hL2'Eq]
    exact cutTailRetFn_splitTailSym l2 deallocSym tailSym deallocCcId
      (fun b hb s c avs htm => let ⟨hs, hc, _⟩ := hTailLenL2 b hb s c avs htm; ⟨hs, hc⟩)
  have hAllocEq2' : l2'.allocas = l1.allocas := (raiseFn_meta .erased l1' {}).2.2
  have hAllocEq2 : l2.allocas = l1.allocas := by rw [hL2]; exact (raiseFn_meta .erased l1 {}).2.2
  have hAbiRaw : AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (ProofLib.Arm64.V4.V4CallSpec.toAbiSpecWithSp cc (hints.frameSize + mcs) v5Spec) .sysv := by
    refine abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAllocaAtSp hLowerL2' fun sp0 args ab hAb => ?_
    rw [hAllocEq2', ← hAllocEq2, ← midAllocaRes_arm64_eq]
    have hWp0 := hWp sp0 args ab hAb
    -- Step 1: `progArch` → `machEnvCtxAtSp` on `cutTailRetFn deallocSym deallocCcId l2`
    have hStep1 := Entails.trans hWp0
      (ProofLib.Arm64.V5.wpFnTerm_progEmpty_to_machEnvCtxAtSp
        (callerSp := frameChunksCallerSp hints.frameSize hints.chunks ab)
        (arm64ExtSoundAtSp_of_extSound hExt))
    -- Step 2: `machEnvCtxAtSp` → `envCtx ab` on `cutTailRetFn tailSym deallocCcId l2'`
    rw [← hCutEq] at hStep1
    have hStep2 := wpBlockTerm_calls_mono
      (env1 := machEnvCtxAtSp onExit ctx ext stackOf
        (frameChunksCallerSp hints.frameSize hints.chunks ab) .sysv)
      (env2 := envCtx ab)
      (cfg := { tlsBase := 0#64 })
      (fn := cutTailRetFn tailSym deallocCcId l2')
      (ab := ab)
      (post := smNewTailCutPost
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic l2.allocas ab ∗ (v5Spec sp0).post args rets))
        (smNewDeallocTailPre l2.allocas ab m.Heap m.Block physAvail slotsAvail
          ct.length pqMsg.length
          (ptsToU64 sp0 .full ctPtr ∗
           ptsToU64 (sp0 + 8#64) .full (BitVec.ofNat 64 ct.length) ∗
           ptsToU64 (sp0 + 16#64) .full localIkPtr ∗
           ptsToU64 (sp0 + 24#64) .full remoteIkPtr ∗
           ptsToU64 (sp0 + 32#64) .full pqMsgPtr ∗
           ptsToU64 (sp0 + 40#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
           SignalMessageResultOwn m.Block sretPtr .full (.ok smPair) ∗
           ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
           addrOwn ∗
           PublicKeyAt srkPtr dqSrk srk ∗
           ptsTo ctPtr dqCt ct ∗
           IdentityKeyAt localIkPtr dqLik localIk ∗
           IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
           ptsTo pqMsgPtr dqPq pqMsg)))
      (tailPost := fun _ => ⌜False⌝)
      (onExit := fun o _ => onExit o)
      rfl rfl
      (by
        intro b hb op hop sym c avs hOp spec hC
        have hbL2 : b ∈ (cutTailRetFn deallocSym deallocCcId l2).blocks := by rw [← hCutEq]; exact hb
        rcases List.mem_map.mp hbL2 with ⟨b0, hb0Mem, rfl⟩
        have hNeTail : sym ≠ tailSym := fun heq =>
          hNoOpTailL2 b0 hb0Mem op hop c avs (by subst heq; exact hOp)
        simpa [envCtx, smNewTailEnvCtx, hNeTail] using hC)
      (by
        intro b hb sym c avs hTm
        have hbL2 : b ∈ (cutTailRetFn deallocSym deallocCcId l2).blocks := by rw [← hCutEq]; exact hb
        rcases List.mem_map.mp hbL2 with ⟨b0, hb0Mem, rfl⟩
        dsimp only [cutTailRetBlock] at hTm
        cases hB0 : b0.term with
        | tailCall s0 c0 avs0 =>
            have ⟨hs0, hc0, _⟩ := hTailLenL2 b0 hb0Mem s0 c0 avs0 hB0
            subst hs0; subst hc0
            rw [hB0] at hTm
            simp [cutTailRetTerm] at hTm
        | _ => rw [hB0] at hTm; cases hTm)
      (cutTailRetFn tailSym deallocCcId l2').entry args
    -- Step 3: Patch cut `Term.ret` (length 3) back to `Term.tailCall tailSym deallocCcId`
    have hRetLen2' : ∀ b ∈ l2'.blocks, ∀ rvs, b.term = .ret rvs → rvs.length ≠ 3 := by
      intro b hb rvs htm
      rw [hL2'Eq] at hb
      rcases List.mem_map.mp hb with ⟨b0, hb0Mem, rfl⟩
      cases hB0 : b0.term with
      | ret rvs0 =>
          have hEq : rvs0 = rvs := by simpa [splitTailSymBlock, splitTailSymTerm, hB0] using htm
          subst hEq; exact hRetLenL2 b0 hb0Mem rvs0 hB0
      | tailCall s0 c0 avs0 =>
          dsimp only [splitTailSymBlock] at htm; rw [hB0] at htm
          simp only [splitTailSymTerm] at htm; split at htm <;> cases htm
      | _ => dsimp only [splitTailSymBlock] at htm; rw [hB0] at htm; cases htm
    have hTailLen2' : ∀ b ∈ l2'.blocks, ∀ avs,
        b.term = .tailCall tailSym deallocCcId avs → avs.length = 3 := by
      intro b hb avs htm
      rw [hL2'Eq] at hb
      rcases List.mem_map.mp hb with ⟨b0, hb0Mem, rfl⟩
      cases hB0 : b0.term with
      | tailCall s0 c0 avs0 =>
          have ⟨hs0, hc0, h3⟩ := hTailLenL2 b0 hb0Mem s0 c0 avs0 hB0
          subst hs0; subst hc0
          dsimp only [splitTailSymBlock] at htm; rw [hB0] at htm
          simp only [splitTailSymTerm, beq_self_eq_true, ↓reduceIte, Term.tailCall.injEq] at htm
          rw [← htm.2.2]; exact h3
      | _ => dsimp only [splitTailSymBlock] at htm; rw [hB0] at htm; cases htm
    have hStep3 :
        wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := 0#64 }
            (cutTailRetFn tailSym deallocCcId l2') ab
            (smNewTailCutPost
              (fun rets => |==> (midAllocaRes arm64V4Arch.logic l2.allocas ab ∗ (v5Spec sp0).post args rets))
              (smNewDeallocTailPre l2.allocas ab m.Heap m.Block physAvail slotsAvail
                ct.length pqMsg.length
                (ptsToU64 sp0 .full ctPtr ∗
                 ptsToU64 (sp0 + 8#64) .full (BitVec.ofNat 64 ct.length) ∗
                 ptsToU64 (sp0 + 16#64) .full localIkPtr ∗
                 ptsToU64 (sp0 + 24#64) .full remoteIkPtr ∗
                 ptsToU64 (sp0 + 32#64) .full pqMsgPtr ∗
                 ptsToU64 (sp0 + 40#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
                 SignalMessageResultOwn m.Block sretPtr .full (.ok smPair) ∗
                 ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
                 addrOwn ∗
                 PublicKeyAt srkPtr dqSrk srk ∗
                 ptsTo ctPtr dqCt ct ∗
                 IdentityKeyAt localIkPtr dqLik localIk ∗
                 IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
                 ptsTo pqMsgPtr dqPq pqMsg)))
            (fun _ => ⌜False⌝) (fun o _ => onExit o) args ⊢
          wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := 0#64 }
            l2' ab
            (fun rets => |==> (midAllocaRes arm64V4Arch.logic l2.allocas ab ∗ (v5Spec sp0).post args rets))
            (fun rets => |==> (v5Spec sp0).post args rets)
            (fun o _ => onExit o) args := by
      have hStep3a :
          wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := 0#64 }
              (cutTailRetFn tailSym deallocCcId l2') ab
              (smNewTailCutPost
                (fun rets => |==> (midAllocaRes arm64V4Arch.logic l2.allocas ab ∗ (v5Spec sp0).post args rets))
                (smNewDeallocTailPre l2.allocas ab m.Heap m.Block physAvail slotsAvail
                  ct.length pqMsg.length
                  (ptsToU64 sp0 .full ctPtr ∗
                   ptsToU64 (sp0 + 8#64) .full (BitVec.ofNat 64 ct.length) ∗
                   ptsToU64 (sp0 + 16#64) .full localIkPtr ∗
                   ptsToU64 (sp0 + 24#64) .full remoteIkPtr ∗
                   ptsToU64 (sp0 + 32#64) .full pqMsgPtr ∗
                   ptsToU64 (sp0 + 40#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
                   SignalMessageResultOwn m.Block sretPtr .full (.ok smPair) ∗
                   ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
                   addrOwn ∗
                   PublicKeyAt srkPtr dqSrk srk ∗
                   ptsTo ctPtr dqCt ct ∗
                   IdentityKeyAt localIkPtr dqLik localIk ∗
                   IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
                   ptsTo pqMsgPtr dqPq pqMsg)))
              (fun _ => ⌜False⌝) (fun o _ => onExit o) args ⊢
            wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := 0#64 }
              (cutTailRetFn tailSym deallocCcId l2') ab
              (smNewTailCutPost
                (fun rets => |==> (midAllocaRes arm64V4Arch.logic l2.allocas ab ∗ (v5Spec sp0).post args rets))
                (smNewDeallocTailPre l2.allocas ab m.Heap m.Block physAvail slotsAvail
                  ct.length pqMsg.length
                  (ptsToU64 sp0 .full ctPtr ∗
                   ptsToU64 (sp0 + 8#64) .full (BitVec.ofNat 64 ct.length) ∗
                   ptsToU64 (sp0 + 16#64) .full localIkPtr ∗
                   ptsToU64 (sp0 + 24#64) .full remoteIkPtr ∗
                   ptsToU64 (sp0 + 32#64) .full pqMsgPtr ∗
                   ptsToU64 (sp0 + 40#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
                   SignalMessageResultOwn m.Block sretPtr .full (.ok smPair) ∗
                   ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
                   addrOwn ∗
                   PublicKeyAt srkPtr dqSrk srk ∗
                   ptsTo ctPtr dqCt ct ∗
                   IdentityKeyAt localIkPtr dqLik localIk ∗
                   IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
                   ptsTo pqMsgPtr dqPq pqMsg)))
              (fun rets => |==> (v5Spec sp0).post args rets) (fun o _ => onExit o) args :=
        ProofLib.V4.wpFnTerm_mono arm64V4Arch .erased (envCtx ab) { tlsBase := 0#64 }
          (cutTailRetFn tailSym deallocCcId l2') ab
          (fun _ => Entails.refl _) (fun _ => AtomSep.pure_elim False.elim) (fun _ _ h => h) args
      refine Entails.trans hStep3a (wpBlockTerm_patch_tailCall_ret hRetLen2' hTailLen2' ?_ _ _)
      intro vs _
      dsimp only [smNewDeallocTailPre]
      refine sepExists_elim fun ptr => sepExists_elim fun size =>
        sepExists_elim fun pa => sepExists_elim fun sa =>
        pure_sepConj_elim_left fun ⟨hvs, hptrNe, hpa, hsa⟩ => ?_
      let realSpec := smNewFreeBlockV4Spec deallocCcId m.Heap m.Block ptr size pa sa
      let tailSpec := ProofLib.Arm64.V4.V4CallSpec.withTailAlloca l1.allocas ab realSpec
      refine Entails.trans ?_ (sepExists_intro _ tailSpec)
      have hCallIn : (envCtx ab).calls tailSym deallocCcId tailSpec := by
        dsimp only [envCtx, smNewTailEnvCtx]
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
        exact ⟨ptr, size, pa, sa, rfl⟩
      refine pure_sepConj_intro_left hCallIn ?_
      rw [hvs]
      have hPreEnt :
          ((|==> midAllocaRes arm64V4Arch.logic l2.allocas ab) ∗
            (|==> ptsToUninit ptr size) ∗ m.Block ptr size ∗ m.Heap pa sa) ⊢
          tailSpec.pre [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 size), .int .w64 1#64] := by
        dsimp only [tailSpec, ProofLib.Arm64.V4.V4CallSpec.withTailAlloca, realSpec,
          smNewFreeBlockV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
        rw [hAllocEq2, ← midAllocaRes_arm64_eq]
        refine sepConj_mono (Entails.refl _) ?_
        exact pure_sepConj_intro_left ⟨rfl, hptrNe⟩ (by sep_perm)
      refine Entails.trans (by sep_perm) (sepConj_mono hPreEnt ?_)
      refine AtomSep.sepForall_intro fun rets => sepImp_intro ?_
      dsimp only [tailSpec, ProofLib.Arm64.V4.V4CallSpec.withTailAlloca, realSpec,
        smNewFreeBlockV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
      cases rets with
      | cons _ _ =>
          dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
          exact Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)
      | nil =>
          dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
          refine Entails.trans ?_ (AtomSep.bupd_intro _)
          dsimp only [v5Spec, smNewV5Spec]
          refine pure_sepConj_intro_left rfl ?_
          refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ ?_))))))
          refine Entails.trans ?_ (sepExists_intro _ pa)
          refine Entails.trans ?_ (sepExists_intro _ sa)
          exact pure_sepConj_intro_left ⟨hpa, hsa⟩ (by sep_perm)
    exact Entails.trans hStep1 (Entails.trans hStep2 hStep3)
  -- Convert `V4CallSpec.toAbiSpecWithSp` to `signalMessageNewCallSpecOf` via `AbiCallOk.conseq`
  refine AbiCallOk.conseq (by
    dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpecWithSp, signalMessageNewCallSpecOf, mcs]
    omega) ?_ ?_ hAbiRaw
  · intro rb
    dsimp only [signalMessageNewCallSpecOf, ProofLib.Arm64.V4.V4CallSpec.toAbiSpecWithSp,
      v5Spec, smNewV5Spec, readCallConvArgs]
    rw [hCcArgs.1]
    dsimp only [List.map, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8,
      hsp48, hmacNw, hctNw, hpqNw, hsretAl, hsret120, hlenMax, hphys, hslots⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb.x6)
    refine Entails.trans ?_ (sepExists_intro _ rb.x7)
    refine pure_sepConj_intro_left ⟨?_, hx6, hx7, hsp48, hmacNw, hctNw, hpqNw,
      hsretAl, hsret120, hlenMax, hphys, hslots⟩ ?_
    · change ([Val.int .w64 rb.x8, Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2,
        Val.int .w64 rb.x3, Val.int .w64 rb.x4, Val.int .w64 rb.x5, Val.int .w64 rb.x6,
        Val.int .w64 rb.x7] : List Val) = _
      simp only [hx0, hx1, hx2, hx3, hx4, hx5, hx8]
    · have hSplit := smNew_stackArgs6_split rb.sp ctPtr (BitVec.ofNat 64 ct.length)
        localIkPtr remoteIkPtr pqMsgPtr (BitVec.ofNat 64 pqMsg.length)
      rw [hSplit]; sep_perm
  · intro rb rb'
    dsimp only [signalMessageNewCallSpecOf, ProofLib.Arm64.V4.V4CallSpec.toAbiSpecWithSp,
      v5Spec, smNewV5Spec, ProofLib.Arm64.V4.readCallConvRets]
    rw [hCcArgs.2]
    dsimp only [List.map]
    refine pure_sepConj_elim_left fun _ => ?_
    have hSplit := smNew_stackArgs6_split rb.sp ctPtr (BitVec.ofNat 64 ct.length)
      localIkPtr remoteIkPtr pqMsgPtr (BitVec.ofNat 64 pqMsg.length)
    refine Entails.trans (by rw [AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right,
      AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right,
      AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right]; exact Entails.refl _) ?_
    refine sepExists_elim fun pa' => ?_
    refine Entails.trans (by rw [AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right,
      AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right,
      AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right]; exact Entails.refl _) ?_
    refine sepExists_elim fun sa' => ?_
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    rw [hSplit]
    sep_perm

/-! ### 4d. Shared V5 Block-Entry, GPR Call Framing, & Tail-Cut Helpers -/

/-- Fast single-block entry for `cutTailRetFn deallocSym deallocCcId l2` when
    `l2 = raiseFn .erased l1 {}`: reduces only block `k` rather than the entire function. -/
theorem wpBlockTerm_enter_cut
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {deallocSym : SymId} {deallocCcId : CallConvId}
    {l1 l2 : V4Fn} (hL2 : l2 = raiseFn .erased l1 {})
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {k : BlockId} {args revArgs : List Val} {b1 : V4Block}
    {params : List ProofLib.V4.Ty} {ops : List Op} {term : Term} {P : SepProp}
    (h1 : l1.blocks[k]? = some b1)
    (hOut : cutTailRetBlock deallocSym deallocCcId (raiseBlock .erased {} b1) = ⟨params, ops, term⟩)
    (hRev : args.reverse = revArgs)
    (hBody : P ⊢ wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg onExit)
      .erased ext cfg ab onExit ops revArgs
      (fun env' => wpTerm (progArch arm64V4Arch .erased MidProg.empty ext cfg onExit)
        .erased ext k
        (wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext cfg onExit)
          .erased ext cfg (cutTailRetFn deallocSym deallocCcId l2) ab post tailPost onExit)
        post tailPost term env')) :
    P ⊢ wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext cfg onExit)
      .erased ext cfg (cutTailRetFn deallocSym deallocCcId l2) ab post tailPost onExit k args := by
  let A := progArch arm64V4Arch .erased MidProg.empty ext cfg onExit
  refine Entails.trans ?_ (wpBlockTerm_unfold A .erased ext cfg
    (cutTailRetFn deallocSym deallocCcId l2) ab post tailPost onExit k args)
  unfold wpBlockStep
  have hBlk : (cutTailRetFn deallocSym deallocCcId l2).blocks[k]? = some ⟨params, ops, term⟩ := by
    rw [hL2]; simp only [cutTailRetFn, List.getElem?_map]
    rw [ProofLib.V4.L2.raiseFn_blocks_getElem?_eq_of_raiseBlock .erased l1 {} k (Or.inl rfl) h1 rfl]
    simp only [Option.map_some, hOut]
  rw [hBlk, hRev]
  dsimp only
  rw [A.emitLeak_erased, A.logic.emp_sepConj]
  exact hBody

open Lean Meta Elab Tactic in
/-- Tactic entering block `k` of `cutTailRetFn deallocSym deallocCcId l2` using `l1`,
    reducing only that single block and re-sugaring `BitVec.ofFin` literals. -/
meta def runSmEnterCut (l1 : TSyntax `term) : TacticM Unit := do
  withMainContext do
    let tgt ← whnfR (← getMainTarget)
    let lhsE := tgt.appFn!.appArg!
    let rhs' ← whnfR tgt.appArg!
    let fnArgs := rhs'.getAppArgs
    if fnArgs.size < 12 then throwError "sm_enter_cut: expected wpBlockTerm goal, got {rhs'}"
    let fnExpr ← whnfR fnArgs[5]!
    let cutArgs := fnExpr.getAppArgs
    if !fnExpr.isAppOfArity ``cutTailRetFn 3 then
      throwError "sm_enter_cut: expected cutTailRetFn, got {fnExpr}"
    let dSymE := cutArgs[0]!
    let dCcE := cutArgs[1]!
    let kE := fnArgs[10]!
    let argsE := fnArgs[11]!
    let l1E ← Elab.Term.elabTerm l1 (some (mkConst ``ProofLib.V4.V4Fn))
    let b1Opt ← whnf (← mkAppOptM ``GetElem?.getElem?
      #[none, none, none, none, none, mkProj ``ProofLib.V4.V4Fn 3 l1E, kE])
    let some (_, b1E) := b1Opt.app2? ``Option.some
      | throwError "sm_enter_cut: block {kE} not found in l1"
    let hintsDef ← Elab.Term.elabTerm (← `({})) (some (mkConst ``ProofLib.V4.L2.L2Hints))
    let raised ← mkAppM ``ProofLib.V4.L2.raiseBlock #[mkConst ``ProofLib.V4.LeakModel.erased, hintsDef, b1E]
    let cutBlk ← mkAppM ``cutTailRetBlock #[dSymE, dCcE, raised]
    let cutRed0 ← reduce (skipTypes := true) (skipProofs := true) cutBlk
    let cutRed ← transform cutRed0 (pre := fun e => do
      if e.isAppOfArity ``BitVec.ofFin 2 then
        let wE ← whnf e.appFn!.appArg!
        let finE := e.appArg!
        if finE.isAppOfArity ``Fin.mk 3 then
          let nE := finE.appFn!.appArg!
          return .done (mkApp2 (mkConst ``BitVec.ofNat) wE nE)
      return .continue)
    let paramsE ← whnf (mkProj ``ProofLib.V4.V4Block 0 cutRed)
    let opsE ← whnf (mkProj ``ProofLib.V4.V4Block 1 cutRed)
    let termE ← whnf (mkProj ``ProofLib.V4.V4Block 2 cutRed)
    let valTy := mkConst ``ProofLib.V4.Val
    let mut revArgsE := mkApp (mkConst ``List.nil [Level.zero]) valTy
    let mut cur := argsE
    for _ in [:32] do
      let e' ← whnfR cur
      if e'.isAppOfArity ``List.cons 3 then
        revArgsE := mkApp3 (mkConst ``List.cons [Level.zero]) valTy e'.appFn!.appArg! revArgsE
        cur := e'.appArg!
      else
        break
    let pf ← mkAppOptM ``wpBlockTerm_enter_cut
      #[some fnArgs[3]!, some fnArgs[4]!, some fnArgs[9]!, some dSymE, some dCcE,
        some l1E, some cutArgs[2]!, ← mkEqRefl cutArgs[2]!,
        some fnArgs[6]!, some fnArgs[7]!, some fnArgs[8]!, some kE, some argsE, some revArgsE,
        some b1E, some paramsE, some opsE, some termE, some lhsE,
        ← mkEqRefl b1Opt, ← mkEqRefl cutBlk, ← mkEqRefl revArgsE]
    let gs ← (← getMainGoal).apply pf
    replaceMainGoal gs

elab "sm_enter_cut " l1:term : tactic => runSmEnterCut l1

theorem sep_pull_pure_frame {P Q F : SepProp} {φ : Prop} (hφ : φ) (h : P ⊢ Q ∗ F) :
    P ⊢ (⌜φ⌝ ∗ Q) ∗ F :=
  Entails.trans h (sepConj_mono_left F (pure_sepConj_intro_left hφ (Entails.refl Q)))

theorem sep_pull_pure_bupd_frame {P Q F : SepProp} {φ : Prop} (hφ : φ)
    (h : P ⊢ |==> (Q ∗ F)) :
    P ⊢ |==> ((⌜φ⌝ ∗ Q) ∗ F) :=
  Entails.trans h (AtomSep.bupd_mono (sepConj_mono_left F (pure_sepConj_intro_left hφ (Entails.refl Q))))

theorem wpCall_gpr0_auto
    {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {sym : SymId} {cc nArgs : Nat} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    {xs : List (BitVec 64)} {Pre F : SepProp}
    (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 0 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nArgs)
    (hPre : Pre ⊢ preFn xs ∗ F)
    (hCont : (postFn xs [] ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k :=
  ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl hExt hArgs hLen hPre hCont

theorem wpCall_gpr0_bupd_auto
    {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {sym : SymId} {cc nArgs : Nat} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    {xs : List (BitVec 64)} {Pre F : SepProp}
    (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 0 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nArgs)
    (hPre : Pre ⊢ |==> (preFn xs ∗ F))
    (hCont : (postFn xs [] ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k :=
  ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd rfl hExt hArgs hLen hPre hCont

theorem wpCall_gpr1_auto
    {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {sym : SymId} {cc nArgs : Nat} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    {xs : List (BitVec 64)} {Pre F : SepProp}
    (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 1 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nArgs)
    (hPre : Pre ⊢ preFn xs ∗ F)
    (hCont : ∀ r0 : BitVec 64, (postFn xs [r0] ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k :=
  ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl hExt hArgs hLen hPre hCont

theorem wpCall_gpr1_bupd_auto
    {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {sym : SymId} {cc nArgs : Nat} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    {xs : List (BitVec 64)} {Pre F : SepProp}
    (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 1 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nArgs)
    (hPre : Pre ⊢ |==> (preFn xs ∗ F))
    (hCont : ∀ r0 : BitVec 64, (postFn xs [r0] ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k :=
  ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1_bupd rfl hExt hArgs hLen hPre hCont

theorem wpCall_gpr2_auto
    {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {sym : SymId} {cc nArgs : Nat} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    {xs : List (BitVec 64)} {Pre F : SepProp}
    (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 2 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nArgs)
    (hPre : Pre ⊢ preFn xs ∗ F)
    (hCont : ∀ r0 r1 : BitVec 64, (postFn xs [r0, r1] ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) rest (.int .w64 r1 :: .int .w64 r0 :: env) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k :=
  ProofLib.Arm64.V5.wpProgOps_call_ext_gpr2 rfl hExt hArgs hLen hPre hCont

theorem smNew_insertBits32_pack (a b : BitVec 32) :
    ProofLib.V4.bvInsertBits 32 32 (a.zeroExtend 64) (b.zeroExtend 64) =
      a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32) := by
  unfold ProofLib.V4.bvInsertBits
  bv_solve

theorem smNew_tailCutPost_normal {normalPost tailPre : List Val → SepProp} {P : SepProp}
    (h : P ⊢ normalPost []) :
    P ⊢ smNewTailCutPost normalPost tailPre [] :=
  Entails.trans (pure_sepConj_intro_left rfl h) (AtomSep.sepOr_intro_left _ _)

theorem smNew_tailCutPost_tail {normalPost tailPre : List Val → SepProp}
    {v0 v1 v2 : Val} {P : SepProp}
    (h : P ⊢ tailPre [v0, v1, v2]) :
    P ⊢ smNewTailCutPost normalPost tailPre [v0, v1, v2] :=
  Entails.trans (pure_sepConj_intro_left rfl h) (AtomSep.sepOr_intro_right _ _)

end BugInjection.Proofs.Computational.Tier1a.SignalMsgNewCommon
