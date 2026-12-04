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
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmacInit -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CoreCurve

/-!
# `SignalMessage::new` Prologue & Input Clones (`+0x054..+0x100`, `Protocol.CodecsWireMsg5e`)

Proves `sm_new_alloc_inputs_ok` (`+0x054..+0x100` of `P032` `SignalMessage::new`): optional
`SignalMessage::serialize_addresses`, `PublicKey::serialize` on `srk`, and heap temp clones of
`ciphertext` and `pq_ratchet`, plus stack-argument and protobuf length helpers for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option linter.unusedTactic false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg5e

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs AbiCallOk Reaches
  CodeAtomLoaded StackBelow emp regsOwn ptsTo ptsToU64 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_add sepConj_assoc
  sepExists sepExists_intro pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoGames.LibsignalSession (PublicKey versionByte)
open CryptoVerification.LibsignalTripleRatchetRepr (UuidParser uuidTryParse)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx
  rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCoreCtx
  ProtocolCodecsCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord PublicKeyAt ProtocolAddressOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.CoreCurve (BoxSliceRegsOwn
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30 public_key_serialize_sym_ok)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (reachesAt_done FindRegsOwn bind_reaches_frame'
  Simd8Eq simd_ch)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (varintLen_bounds optU32FieldLen
  optBytesFieldLen WireVecSlot ProtoWireSignalMessageHdr protoWireSignalMessageEncodedLen)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 (serializeProtocolAddresses
  serializeProtocolAddresses_some_length
  OtrAddressesOwn serializeAddressesSpec_frameX16 serializeAddressesSpec_frameX30
  serialize_addresses_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (signalMessageNewAtom
  signalMessageNewPhysNeed)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5b (SmNewAddrSlotOwn)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c (smNewStackNeed reaches_contradict_false)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d (reachesAt_reg2 serializeAddressesPost_to_slot
  smNewPaB smNewSaB smNewPaC smNewSaC smNewPaD smNewSaD smNewSlotsNeed sm_new_budgets_ok)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  serializeAddressesSpec_frameX16 serializeAddressesSpec_frameX30

/-! ## 1. Prologue Arithmetic & Stack Argument Helpers -/

private theorem reaches_mat_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ pad : List (BitVec 8), pad.length = len → Reaches onExit pc (ptsTo addr .full pad ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.materialize_uninit addr len hk)

theorem stackArgs_split (sp ctPtr ctLenW localIkPtr remoteIkPtr pqMsgPtr pqLenW : BitVec 64)
    (_hbnd : sp.toNat + 48 ≤ 2 ^ 64) :
    ptsTo sp .full
      (leBytes64 ctPtr ++ leBytes64 ctLenW ++ leBytes64 localIkPtr ++
        leBytes64 remoteIkPtr ++ leBytes64 pqMsgPtr ++ leBytes64 pqLenW) =
    (ptsTo sp .full (leBytes64 ctPtr ++ leBytes64 ctLenW) ∗
      ptsTo (sp + 16#64) .full (leBytes64 localIkPtr) ∗
      ptsTo (sp + 24#64) .full (leBytes64 remoteIkPtr) ∗
      ptsTo (sp + 32#64) .full (leBytes64 pqMsgPtr ++ leBytes64 pqLenW)) := by
  have hl8 := Carbon.Pure.leBytes64_length
  have hassoc :
      leBytes64 ctPtr ++ leBytes64 ctLenW ++ leBytes64 localIkPtr ++
        leBytes64 remoteIkPtr ++ leBytes64 pqMsgPtr ++ leBytes64 pqLenW =
      (leBytes64 ctPtr ++ leBytes64 ctLenW) ++
        (leBytes64 localIkPtr ++ (leBytes64 remoteIkPtr ++ (leBytes64 pqMsgPtr ++ leBytes64 pqLenW))) := by
    simp [List.append_assoc]
  rw [hassoc, ptsTo_append (bs1 := leBytes64 ctPtr ++ leBytes64 ctLenW) (by simp),
      show (leBytes64 ctPtr ++ leBytes64 ctLenW).length = 16 by simp,
      ptsTo_append (bs1 := leBytes64 localIkPtr) (by simp), hl8,
      ptsTo_append (bs1 := leBytes64 remoteIkPtr) (by simp), hl8]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; try sep_perm

theorem wireEncodedLen_le (hdr : ProtoWireSignalMessageHdr) (ctLen pqLen : Nat)
    (hrk : hdr.ratchetKey = some ⟨33, hdr.ratchetKey.getD ⟨0, 0, 0⟩ |>.bufPtr, 33⟩)
    (hct : hdr.ciphertext.map WireVecSlot.len = some ctLen)
    (hpq : hdr.pqRatchet.map WireVecSlot.len = (if pqLen = 0 then none else some pqLen))
    (haddr : ∀ s, hdr.addresses = some s → s.len = 36) :
    protoWireSignalMessageEncodedLen hdr ≤ ctLen + pqLen + 135 := by
  unfold protoWireSignalMessageEncodedLen
  have h1 : optBytesFieldLen (hdr.ratchetKey.map WireVecSlot.len) ≤ 44 := by
    rw [hrk]; dsimp only [Option.map, optBytesFieldLen]; have := (varintLen_bounds 33#64).2; omega
  have h2 : optU32FieldLen hdr.counter ≤ 11 := by
    cases hdr.counter with
    | none => simp [optU32FieldLen]
    | some v => dsimp only [optU32FieldLen]; have := (varintLen_bounds (v.zeroExtend 64)).2; omega
  have h3 : optU32FieldLen hdr.previousCounter ≤ 11 := by
    cases hdr.previousCounter with
    | none => simp [optU32FieldLen]
    | some v => dsimp only [optU32FieldLen]; have := (varintLen_bounds (v.zeroExtend 64)).2; omega
  have h4 : optBytesFieldLen (hdr.ciphertext.map WireVecSlot.len) ≤ 11 + ctLen := by
    rw [hct]; dsimp only [optBytesFieldLen]; have := (varintLen_bounds (BitVec.ofNat 64 ctLen)).2; omega
  have h5 : optBytesFieldLen (hdr.pqRatchet.map WireVecSlot.len) ≤ 11 + pqLen := by
    rw [hpq]; split
    · simp [optBytesFieldLen]
    · dsimp only [optBytesFieldLen]; have := (varintLen_bounds (BitVec.ofNat 64 pqLen)).2; omega
  have h6 : optBytesFieldLen (hdr.addresses.map WireVecSlot.len) ≤ 47 := by
    cases ha : hdr.addresses with
    | none => simp [optBytesFieldLen]
    | some s =>
      dsimp only [Option.map, optBytesFieldLen]; rw [haddr s ha]
      have := (varintLen_bounds 36#64).2; omega
  omega

theorem mov_w_reg_eq {r : BitVec 64} {v : BitVec 32} (h : r.truncate 32 = v) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 r))) = v.zeroExtend 64 := by
  rw [h]; apply BitVec.eq_of_getLsbD_eq; intro i _; by_cases h32 : i < 32 <;>
    simp [BitVec.truncate_eq_setWidth, h32]

theorem version_strb_eq (ver : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64) |||
        ((BitVec.zeroExtend 64 (word32OfBytesLE (leBytes32 (ver.zeroExtend 32)) 0) <<< 4) &&&
          0xffffffff#64)))) = versionByte ver := by revert ver; decide

theorem version_strb_eq2 (ver : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 (word32OfBytesLE (leBytes32 (ver.zeroExtend 32)) 0)) <<< 4)))) =
      versionByte ver := by revert ver; decide

theorem adds_one_carry_false {n : Nat} (h : n + 1 < 2 ^ 64) :
    (Carbon.addPState (BitVec.ofNat 64 n) 1#64).c = false := by
  change Arm64.ConditionHolds .CS (Carbon.addPState (BitVec.ofNat 64 n) 1#64) = false
  rw [Carbon.conditionHolds_CS_addPState, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), show (1#64 : BitVec 64).toNat = 1 from rfl]
  exact decide_eq_false (by omega)

theorem tbz_bit63_of_lt63 {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).getLsbD 63 = false := by
  rw [BitVec.getLsbD, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans h (by decide : 2 ^ 63 < 2 ^ 64))]
  exact Nat.testBit_lt_two_pow h

/-! ## 2. `+0x054..+0x100` Input Serialization & Temp Clones (`sm_new_alloc_inputs_ok`) -/

private theorem reachesAt_reg3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {r : MachineRegs} [FindRegsOwn P r] {α β : Type}
    {Φ : MachineRegs → α → β → Prop} {Rest : MachineRegs → α → β → SepProp}
    (x : α) (y : β) (hφ : Φ r x y) (hrest : P ⊢ Rest r x y) :
    Reaches onExit pc P (fun pc' => ⌜pc' = pc⌝ ∗ ∃ₛ r' x' y', ⌜Φ r' x' y'⌝ ∗ Rest r' x' y') :=
  reachesAt_done (Entails.trans (Entails.trans (Entails.trans (pure_sepConj_intro_left hφ hrest)
    (sepExists_intro (fun y' => ⌜Φ r x y'⌝ ∗ Rest r x y') y))
    (sepExists_intro (fun x' => ∃ₛ y', ⌜Φ r x' y'⌝ ∗ Rest r x' y') x))
    (sepExists_intro (fun r' => ∃ₛ x' y', ⌜Φ r' x' y'⌝ ∗ Rest r' x' y') r))

private theorem reachesAt_reg5 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {r : MachineRegs} [FindRegsOwn P r]
    {Φ : MachineRegs → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop}
    {Rest : MachineRegs → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp}
    (a b c d : BitVec 64) (hφ : Φ r a b c d) (hrest : P ⊢ Rest r a b c d) :
    Reaches onExit pc P
      (fun pc' => ⌜pc' = pc⌝ ∗ ∃ₛ r' a' b' c' d', ⌜Φ r' a' b' c' d'⌝ ∗ Rest r' a' b' c' d') :=
  reachesAt_done (Entails.trans (Entails.trans (Entails.trans (Entails.trans
    (Entails.trans (pure_sepConj_intro_left hφ hrest)
      (sepExists_intro (fun d' => ⌜Φ r a b c d'⌝ ∗ Rest r a b c d') d))
    (sepExists_intro (fun c' => ∃ₛ d', ⌜Φ r a b c' d'⌝ ∗ Rest r a b c' d') c))
    (sepExists_intro (fun b' => ∃ₛ c' d', ⌜Φ r a b' c' d'⌝ ∗ Rest r a b' c' d') b))
    (sepExists_intro (fun a' => ∃ₛ b' c' d', ⌜Φ r a' b' c' d'⌝ ∗ Rest r a' b' c' d') a))
    (sepExists_intro (fun r' => ∃ₛ a' b' c' d', ⌜Φ r' a' b' c' d'⌝ ∗ Rest r' a' b' c' d') r))

attribute [local irreducible] signalMessageNewPhysNeed

/-- Valid caller-owned address resource `addrOwn` for `SignalMessage::new`:
1. `localAddrOptPtr = 0#64`, `serializedAddrs = none`, `addrOwn = emp`,
2. `localAddrOptPtr ≠ 0#64` with non-existentially-forgotten `ProtocolAddressOwn` pair, or
3. existential `OtrAddressesOwn`. -/
@[expose] def ValidOtrAddrOwn (block : BitVec 64 → Nat → SepProp) (uuidParse : UuidParser)
    (localAddrOptPtr remoteAddrPtr : BitVec 64)
    (serializedAddrs : Option (List (BitVec 8))) (addrOwn : SepProp) : Prop :=
  (localAddrOptPtr = 0#64 ∧ serializedAddrs = none ∧ addrOwn = emp) ∨
  (localAddrOptPtr ≠ 0#64 ∧
    ∃ (dqL dqR : Dfrac) (lName rName : List (BitVec 8)) (lDev rDev : BitVec 32),
      serializedAddrs = serializeProtocolAddresses uuidParse lName lDev rName rDev ∧
      addrOwn = (ProtocolAddressOwn block localAddrOptPtr dqL lName lDev ∗
        ProtocolAddressOwn block remoteAddrPtr dqR rName rDev)) ∨
  addrOwn = OtrAddressesOwn block uuidParse localAddrOptPtr remoteAddrPtr serializedAddrs

set_option maxHeartbeats 400000 in
theorem sm_new_alloc_inputs_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wire : ProtocolExtWire onExit pl ctx m)
    (localAddrOptPtr remoteAddrPtr srkPtr ctPtr pqMsgPtr : BitVec 64)
    (dqSrk dqCt dqPq : Dfrac) (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32) (ct pqMsg : List (BitVec 8))
    (physAvail slotsAvail : Nat) (rb r0 : MachineRegs)
    (haddr : ValidOtrAddrOwn m.Block uuidTryParse localAddrOptPtr remoteAddrPtr serializedAddrs addrOwn)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (h416 : 416 ≤ rb.sp.toNat) (hsp16 : (rb.sp - 416#64).toNat % 16 = 0)
    (hctNw : ctPtr.toNat + ct.length ≤ 2 ^ 64) (hpqNw : pqMsgPtr.toNat + pqMsg.length ≤ 2 ^ 64)
    (hmaxReq : ct.length + pqMsg.length + 256 ≤ MAX_MALLOC_REQ)
    (hphys : signalMessageNewPhysNeed ct.length pqMsg.length ≤ physAvail)
    (hslots : smNewSlotsNeed ≤ slotsAvail)
    (hr_sp : r0.sp = rb.sp - 416#64) (hr_fp : r0.x29 = (rb.sp - 416#64) + 320#64)
    (hr_3 : r0.x3 = localAddrOptPtr) (hr_4 : r0.x4 = remoteAddrPtr)
    (hr_19 : r0.x19 = BitVec.ofNat 64 ct.length) (hr_20 : r0.x20 = srkPtr)
    (hr_22 : r0.x22 = prevCounter.zeroExtend 64) (hr_23 : r0.x23 = counter.zeroExtend 64)
    (hr_24 : r0.x24 = rb.x8) (hr_25 : r0.x25 = ctPtr)
    (hr_27 : r0.x27 = BitVec.ofNat 64 pqMsg.length) (hsimd0 : Simd8Eq r0 rb) :
    let sp := rb.sp - 416#64
    let stackRem := smNewStackNeed m - 416
    Carbon.ReachesAt onExit (pl.atomAddr signalMessageNewAtom.id + 0x054#64)
      (pl.atomAddr signalMessageNewAtom.id + 0x100#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow sp stackRem ∗
        ptsToUninit (sp + 16#64) 8 ∗ ptsToU64 (sp + 88#64) .full pqMsgPtr ∗
        ptsToUninit (sp + 104#64) 24 ∗
        addrOwn ∗
        PublicKeyAt srkPtr dqSrk srk ∗ ptsTo ctPtr dqCt ct ∗ ptsTo pqMsgPtr dqPq pqMsg ∗
        m.Heap physAvail slotsAvail)
      (∃ₛ r3 : MachineRegs, ∃ₛ rkPtr ctTmpPtr pqTmpPtr addrBufPtr : BitVec 64,
        ⌜r3.sp = sp ∧ r3.x29 = sp + 320#64 ∧
          r3.x9 = (if pqMsg.isEmpty then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length) ∧
          r3.x19 = BitVec.ofNat 64 ct.length ∧ r3.x20 = srkPtr ∧ r3.x21 = 33#64 ∧
          r3.x22 = prevCounter.zeroExtend 64 ∧ r3.x23 = counter.zeroExtend 64 ∧
          r3.x24 = rb.x8 ∧ r3.x25 = pqTmpPtr ∧ r3.x26 = ctTmpPtr ∧
          r3.x27 = BitVec.ofNat 64 pqMsg.length ∧ r3.x28 = rkPtr ∧ Simd8Eq r3 rb ∧
          rkPtr ≠ 0#64 ∧ rkPtr.toNat + 33 ≤ 2 ^ 64 ∧
          ctTmpPtr ≠ 0#64 ∧ ctTmpPtr.toNat + ct.length ≤ 2 ^ 64 ∧
          (pqMsg.length ≠ 0 → pqTmpPtr ≠ 0#64) ∧ pqTmpPtr.toNat + pqMsg.length ≤ 2 ^ 64 ∧
          (∀ bs, serializedAddrs = some bs → bs.length = 36)⌝ ∗
        ctx ∗ regsOwn r3 ∗ StackBelow sp stackRem ∗
        ptsToU64 (sp + 16#64) .full ctPtr ∗ ptsToU64 (sp + 88#64) .full pqMsgPtr ∗
        SmNewAddrSlotOwn (sp + 104#64) addrBufPtr serializedAddrs ∗
        (if serializedAddrs.isSome then m.Block addrBufPtr 36 else emp) ∗
        ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
        ptsTo ctTmpPtr .full ct ∗ (if ct.length = 0 then emp else m.Block ctTmpPtr ct.length) ∗
        ptsTo pqTmpPtr .full pqMsg ∗ (if pqMsg.length = 0 then emp else m.Block pqTmpPtr pqMsg.length) ∗
        addrOwn ∗
        PublicKeyAt srkPtr dqSrk srk ∗ ptsTo ctPtr dqCt ct ∗ ptsTo pqMsgPtr dqPq pqMsg ∗
        m.Heap (smNewPaD ct.length pqMsg.length physAvail serializedAddrs.isSome)
               (smNewSaD ct.length pqMsg.length slotsAvail serializedAddrs.isSome)) := by
  dsimp only []; unfold Carbon.ReachesAt
  have hcode : ctx ⊢ CodeAtomLoaded signalMessageNewAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have v064 := hpl.no_veneers signalMessageNewAtom.id 0x064
  have v06c := hpl.no_veneers signalMessageNewAtom.id 0x06c
  have v07c := hpl.no_veneers signalMessageNewAtom.id 0x07c
  have v088 := hpl.no_veneers signalMessageNewAtom.id 0x088
  have v09c := hpl.no_veneers signalMessageNewAtom.id 0x09c
  have v0a8 := hpl.no_veneers signalMessageNewAtom.id 0x0a8
  have v0b4 := hpl.no_veneers signalMessageNewAtom.id 0x0b4
  have v0c8 := hpl.no_veneers signalMessageNewAtom.id 0x0c8
  have v0e0 := hpl.no_veneers signalMessageNewAtom.id 0x0e0
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hsp_lt := rb.sp.isLt; have hmax58 : MAX_MALLOC_REQ < 2 ^ 58 := by decide
  have hser_stack : 128 + Nat.max 1104 m.mallocStackNeed ≤ smNewStackNeed m - 416 := by
    unfold smNewStackNeed; simp only [Nat.max_def]; repeat (split <;> try omega)
  have hpk_stack : 32 + m.mallocStackNeed ≤ smNewStackNeed m - 416 := by
    unfold smNewStackNeed; simp only [Nat.max_def]; repeat (split <;> try omega)
  have halloc_stack : m.mallocStackNeed ≤ smNewStackNeed m - 416 := by omega
  have hrkLen : srk.serialize.length = 33 := by simp [PublicKey.serialize]
  rcases sm_new_budgets_ok ct.length pqMsg.length (ct.length + pqMsg.length + 256)
      physAvail slotsAvail serializedAddrs.isSome (Nat.le_refl _) hphys hslots with
    ⟨hp36, hs36, hp33, hs33, hpct, hsct, hppq, hspq, _, _, _, _, _, _⟩
  set sp := rb.sp - 416#64
  set stackRem := smNewStackNeed m - 416
  have hr0 : r0 = { r0 with
      sp := sp, x29 := sp + 320#64, x3 := localAddrOptPtr, x4 := remoteAddrPtr,
      x19 := BitVec.ofNat 64 ct.length, x20 := srkPtr,
      x22 := prevCounter.zeroExtend 64, x23 := counter.zeroExtend 64,
      x24 := rb.x8, x25 := ctPtr, x27 := BitVec.ofNat 64 pqMsg.length } := by
    cases r0; subst hr_sp hr_fp hr_3 hr_4 hr_19 hr_20 hr_22 hr_23 hr_24 hr_25 hr_27; rfl
  conv in (regsOwn r0) => rw [hr0]
  let tgtCt := pl.atomAddr signalMessageNewAtom.id + if ct.length = 0 then 0x0f0#64 else 0x07c#64
  let R1 : SepProp :=
    ptsToUninit (sp + 16#64) 8 ∗ ptsToU64 (sp + 88#64) .full pqMsgPtr ∗
    ptsTo ctPtr dqCt ct ∗ ptsTo pqMsgPtr dqPq pqMsg
  let mid1 : SepProp := ∃ₛ r1 : MachineRegs, ∃ₛ rkPtr addrBufPtr : BitVec 64,
    ⌜r1.sp = sp ∧ r1.x29 = sp + 320#64 ∧
      r1.x19 = BitVec.ofNat 64 ct.length ∧ r1.x20 = srkPtr ∧ r1.x21 = 33#64 ∧
      r1.x22 = prevCounter.zeroExtend 64 ∧ r1.x23 = counter.zeroExtend 64 ∧
      r1.x24 = rb.x8 ∧ r1.x25 = ctPtr ∧ r1.x27 = BitVec.ofNat 64 pqMsg.length ∧
      r1.x28 = rkPtr ∧ Simd8Eq r1 rb ∧
      rkPtr ≠ 0#64 ∧ rkPtr.toNat + 33 ≤ 2 ^ 64 ∧
      (∀ bs, serializedAddrs = some bs → bs.length = 36)⌝ ∗
    ctx ∗ regsOwn r1 ∗ StackBelow sp stackRem ∗
    SmNewAddrSlotOwn (sp + 104#64) addrBufPtr serializedAddrs ∗
    (if serializedAddrs.isSome then m.Block addrBufPtr 36 else emp) ∗
    ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
    addrOwn ∗
    PublicKeyAt srkPtr dqSrk srk ∗
    m.Heap (smNewPaB physAvail serializedAddrs.isSome) (smNewSaB slotsAvail serializedAddrs.isSome)
  refine bind_reaches_frame' tgtCt R1 mid1 (by dsimp only [R1]; sep_perm) ?_ ?_
  · dsimp only [tgtCt, mid1]
    rcases haddr with ⟨hloc, hserNone, haddrEq⟩ | ⟨hloc, dqL, dqR, lName, rName, lDev, rDev, hserEq, haddrEq⟩ | haddrEq
    · subst hloc; rw [haddrEq]
      have hp33_0 : mallocPhysCost 33 ≤ physAvail := by simp [hserNone] at hp33; exact hp33
      have hs33_0 : mallocSlotsCost 33 ≤ slotsAvail := by simp [hserNone] at hs33; exact hs33
      rw [ptsToUninit_add (addr := sp + 104#64) (m := 8) (n := 16) (by decide),
          show (sp + 104#64) + 8#64 = sp + 112#64 by bv_omega]
      refine reaches_mat_uninit (sp + 112#64) 16 (by sep_cancel; exact Entails.rfl) fun tail16 htl16 => ?_
      sym_branch; sym_block to 0x0e0
      sym_call (public_key_serialize_sym_ok m srkPtr dqSrk srk physAvail slotsAvail
        hpl rt hcore hrt hm)
      have hsimd := simd_ch hcs hsimd0
      dsimp only [BoxSliceRegsOwn]; simp only [hrkLen, show ¬(33 = 0) by decide, ↓reduceIte]
      sym_open_inv as ⟨_, hrkNe, hrkBnd, hx1_33⟩; rw [hx1_33]
      have hslot : (ptsTo (sp + 104#64) .full (leBytes64 vecNoneNicheWord) ∗
            ptsTo (sp + 112#64) .full tail16) ⊢
          SmNewAddrSlotOwn (sp + 104#64) 1#64 serializedAddrs := by
        rw [hserNone, show sp + 112#64 = (sp + 104#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
        dsimp only [SmNewAddrSlotOwn, ptsToU64]
        refine Entails.trans ?_ (sepExists_intro _ tail16)
        exact pure_sepConj_intro_left ⟨by dsimp only [sp]; bv_omega, htl16⟩ Entails.rfl
      sep_rw [hslot]
      by_cases hct0 : ct.length = 0
      · simp only [hct0, hserNone, Option.isSome, Bool.false_eq_true, ↓reduceIte, smNewPaB, smNewSaB]
        sym_block to 0x0ec; sym_branch; apply reachesAt_reg3 _ 1#64
        · exact ⟨rfl, rfl, by (try rw [hct0]); rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            hsimd, hrkNe, hrkBnd, fun _ h => by cases h⟩
        · sep_frame
      · have hctBvNe : BitVec.ofNat 64 ct.length ≠ 0#64 := by
          intro heq; have ht := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
          exact hct0 ht
        simp only [hct0, hserNone, Option.isSome, Bool.false_eq_true, ↓reduceIte, smNewPaB, smNewSaB]
        sym_block to 0x0ec; sym_branch hcbnz
        · apply reachesAt_reg3 _ 1#64
          · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              hsimd, hrkNe, hrkBnd, fun _ h => by cases h⟩
          · sep_frame
        · exfalso; simp only [bne_eq_false_iff_eq] at hcbnz; exact hctBvNe hcbnz
    · rw [haddrEq]
      sym_branch hcbz
      · exfalso; simp only [beq_iff_eq] at hcbz; exact hloc hcbz
      · sym_block to 0x064
        have hp_sret : (sp + 104#64).toNat + 24 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
        sym_call (serialize_addresses_atom_ok m (sp + 104#64) localAddrOptPtr remoteAddrPtr
          dqL dqR lName rName lDev rDev physAvail slotsAvail hpl rt wire hcore hcodecs hrt hm)
        have hsimd := simd_ch hcs hsimd0
        rw [← hserEq]
        sep_rw [serializeAddressesPost_to_slot m (sp + 104#64) serializedAddrs physAvail slotsAvail]
        sym_open_inv as ⟨addrBufPtr⟩
        have h36len : ∀ bs, serializedAddrs = some bs → bs.length = 36 := fun bs hbs =>
          serializeProtocolAddresses_some_length (hserEq ▸ hbs)
        sym_block to 0x06c
        sym_call (public_key_serialize_sym_ok m srkPtr dqSrk srk
          (if serializedAddrs.isSome then physAvail - mallocPhysCost 36 else physAvail)
          (if serializedAddrs.isSome then slotsAvail - mallocSlotsCost 36 else slotsAvail)
          hpl rt hcore hrt hm)
        have hsimd := simd_ch hcs hsimd
        dsimp only [BoxSliceRegsOwn]; simp only [hrkLen, show ¬(33 = 0) by decide, ↓reduceIte]
        sym_open_inv as ⟨_, hrkNe, hrkBnd, hx1_33⟩; rw [hx1_33]
        by_cases hct0 : ct.length = 0
        · simp only [hct0, ↓reduceIte]; sym_block to 0x078; sym_branch; apply reachesAt_reg3 _ addrBufPtr
          · exact ⟨rfl, rfl, by (try rw [hct0]); rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              hsimd, hrkNe, hrkBnd, h36len⟩
          · dsimp only [smNewPaB, smNewSaB]; sep_frame
        · have hctBvNe : BitVec.ofNat 64 ct.length ≠ 0#64 := by
            intro heq; have ht := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
            exact hct0 ht
          simp only [hct0, ↓reduceIte]; sym_block to 0x078; sym_branch hcbzCt
          · exfalso; simp only [beq_iff_eq] at hcbzCt; exact hctBvNe hcbzCt
          · apply reachesAt_reg3 _ addrBufPtr
            · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                hsimd, hrkNe, hrkBnd, h36len⟩
            · dsimp only [smNewPaB, smNewSaB]; sep_frame
    · rw [haddrEq]
      by_cases hloc : localAddrOptPtr = 0#64
      · subst hloc
        sep_rw [Entails.of_eq (show OtrAddressesOwn m.Block uuidTryParse 0#64 remoteAddrPtr serializedAddrs =
          ⌜serializedAddrs = none⌝ by dsimp only [OtrAddressesOwn]; simp)]
        sym_open_inv as ⟨hserNone⟩
        have hp33_0 : mallocPhysCost 33 ≤ physAvail := by simp [hserNone] at hp33; exact hp33
        have hs33_0 : mallocSlotsCost 33 ≤ slotsAvail := by simp [hserNone] at hs33; exact hs33
        rw [ptsToUninit_add (addr := sp + 104#64) (m := 8) (n := 16) (by decide),
            show (sp + 104#64) + 8#64 = sp + 112#64 by bv_omega]
        refine reaches_mat_uninit (sp + 112#64) 16 (by sep_cancel; exact Entails.rfl) fun tail16 htl16 => ?_
        sym_branch; sym_block to 0x0e0
        sym_call (public_key_serialize_sym_ok m srkPtr dqSrk srk physAvail slotsAvail
          hpl rt hcore hrt hm)
        have hsimd := simd_ch hcs hsimd0
        dsimp only [BoxSliceRegsOwn]; simp only [hrkLen, show ¬(33 = 0) by decide, ↓reduceIte]
        sym_open_inv as ⟨_, hrkNe, hrkBnd, hx1_33⟩; rw [hx1_33]
        have hslot : (ptsTo (sp + 104#64) .full (leBytes64 vecNoneNicheWord) ∗
              ptsTo (sp + 112#64) .full tail16) ⊢
            SmNewAddrSlotOwn (sp + 104#64) 1#64 serializedAddrs := by
          rw [hserNone, show sp + 112#64 = (sp + 104#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
          dsimp only [SmNewAddrSlotOwn, ptsToU64]
          refine Entails.trans ?_ (sepExists_intro _ tail16)
          exact pure_sepConj_intro_left ⟨by dsimp only [sp]; bv_omega, htl16⟩ Entails.rfl
        sep_rw [hslot]
        by_cases hct0 : ct.length = 0
        · simp only [hct0, hserNone, Option.isSome, Bool.false_eq_true, ↓reduceIte, smNewPaB, smNewSaB]
          sym_block to 0x0ec; sym_branch; apply reachesAt_reg3 _ 1#64
          · exact ⟨rfl, rfl, by (try rw [hct0]); rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              hsimd, hrkNe, hrkBnd, fun _ h => by cases h⟩
          · dsimp only [OtrAddressesOwn]; simp only [↓reduceIte]; sep_frame
        · have hctBvNe : BitVec.ofNat 64 ct.length ≠ 0#64 := by
            intro heq; have ht := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
            exact hct0 ht
          simp only [hct0, hserNone, Option.isSome, Bool.false_eq_true, ↓reduceIte, smNewPaB, smNewSaB]
          sym_block to 0x0ec; sym_branch hcbnz
          · apply reachesAt_reg3 _ 1#64
            · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                hsimd, hrkNe, hrkBnd, fun _ h => by cases h⟩
            · dsimp only [OtrAddressesOwn]; simp only [↓reduceIte]; sep_frame
          · exfalso; simp only [bne_eq_false_iff_eq] at hcbnz; exact hctBvNe hcbnz
      · sep_rw [show OtrAddressesOwn m.Block uuidTryParse localAddrOptPtr remoteAddrPtr serializedAddrs ⊢ _ by
          dsimp only [OtrAddressesOwn]; simp only [hloc, ↓reduceIte]; exact Entails.rfl]
        sym_open_inv as ⟨dqL, dqR, lName, rName, lDev, rDev, hserEq⟩
        sym_branch hcbz
        · exfalso; simp only [beq_iff_eq] at hcbz; exact hloc hcbz
        · sym_block to 0x064
          have hp_sret : (sp + 104#64).toNat + 24 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
          sym_call (serialize_addresses_atom_ok m (sp + 104#64) localAddrOptPtr remoteAddrPtr
            dqL dqR lName rName lDev rDev physAvail slotsAvail hpl rt wire hcore hcodecs hrt hm)
          have hsimd := simd_ch hcs hsimd0
          have hotr : (ProtocolAddressOwn m.Block localAddrOptPtr dqL lName lDev ∗
                ProtocolAddressOwn m.Block remoteAddrPtr dqR rName rDev) ⊢
              OtrAddressesOwn m.Block uuidTryParse localAddrOptPtr remoteAddrPtr serializedAddrs := by
            dsimp only [OtrAddressesOwn]; simp only [hloc, ↓reduceIte]
            refine Entails.trans ?_ (sepExists_intro _ dqL)
            refine Entails.trans ?_ (sepExists_intro _ dqR)
            refine Entails.trans ?_ (sepExists_intro _ lName)
            refine Entails.trans ?_ (sepExists_intro _ rName)
            refine Entails.trans ?_ (sepExists_intro _ lDev)
            refine Entails.trans ?_ (sepExists_intro _ rDev)
            exact pure_sepConj_intro_left hserEq Entails.rfl
          rw [← hserEq]
          sep_rw [hotr, serializeAddressesPost_to_slot m (sp + 104#64) serializedAddrs
            physAvail slotsAvail]
          sym_open_inv as ⟨addrBufPtr⟩
          have h36len : ∀ bs, serializedAddrs = some bs → bs.length = 36 := fun bs hbs =>
            serializeProtocolAddresses_some_length (hserEq ▸ hbs)
          sym_block to 0x06c
          sym_call (public_key_serialize_sym_ok m srkPtr dqSrk srk
            (if serializedAddrs.isSome then physAvail - mallocPhysCost 36 else physAvail)
            (if serializedAddrs.isSome then slotsAvail - mallocSlotsCost 36 else slotsAvail)
            hpl rt hcore hrt hm)
          have hsimd := simd_ch hcs hsimd
          dsimp only [BoxSliceRegsOwn]; simp only [hrkLen, show ¬(33 = 0) by decide, ↓reduceIte]
          sym_open_inv as ⟨_, hrkNe, hrkBnd, hx1_33⟩; rw [hx1_33]
          by_cases hct0 : ct.length = 0
          · simp only [hct0, ↓reduceIte]; sym_block to 0x078; sym_branch; apply reachesAt_reg3 _ addrBufPtr
            · exact ⟨rfl, rfl, by (try rw [hct0]); rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                hsimd, hrkNe, hrkBnd, h36len⟩
            · dsimp only [smNewPaB, smNewSaB]; sep_frame
          · have hctBvNe : BitVec.ofNat 64 ct.length ≠ 0#64 := by
              intro heq; have ht := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
              exact hct0 ht
            simp only [hct0, ↓reduceIte]; sym_block to 0x078; sym_branch hcbzCt
            · exfalso; simp only [beq_iff_eq] at hcbzCt; exact hctBvNe hcbzCt
            · apply reachesAt_reg3 _ addrBufPtr
              · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  hsimd, hrkNe, hrkBnd, h36len⟩
              · dsimp only [smNewPaB, smNewSaB]; sep_frame
  · dsimp only [tgtCt, mid1, R1]
    iterate 3 (refine Reaches.conseq (Entails.of_eq (Carbon.sepExists_sepConj_left _ _)) (fun _ => Entails.rfl) ?_
               refine Reaches.exists_left fun _ => ?_)
    rename_i r1 rkPtr addrBufPtr
    rw [sepConj_assoc]
    refine Reaches.pure_left fun ⟨h1_sp, h1_fp, h1_19, h1_20, h1_21, h1_22, h1_23,
      h1_24, h1_25, h1_27, h1_28, hsimd1, hrkNe, hrkBnd, haddr36⟩ => ?_
    have hr1 : r1 = { r1 with
        sp := sp, x29 := sp + 320#64, x19 := BitVec.ofNat 64 ct.length, x20 := srkPtr, x21 := 33#64,
        x22 := prevCounter.zeroExtend 64, x23 := counter.zeroExtend 64,
        x24 := rb.x8, x25 := ctPtr, x27 := BitVec.ofNat 64 pqMsg.length, x28 := rkPtr } := by
      cases r1; subst h1_sp h1_fp h1_19 h1_20 h1_21 h1_22 h1_23 h1_24 h1_25 h1_27 h1_28; rfl
    conv in (regsOwn r1) => rw [hr1]
    let tgtPq := pl.atomAddr signalMessageNewAtom.id + if pqMsg.length = 0 then 0x0fc#64 else 0x0a8#64
    let R2 : SepProp :=
      ptsToU64 (sp + 88#64) .full pqMsgPtr ∗
      SmNewAddrSlotOwn (sp + 104#64) addrBufPtr serializedAddrs ∗
      (if serializedAddrs.isSome then m.Block addrBufPtr 36 else emp) ∗
      ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
      addrOwn ∗
      PublicKeyAt srkPtr dqSrk srk ∗ ptsTo pqMsgPtr dqPq pqMsg
    let mid2 : SepProp := ∃ₛ r2 : MachineRegs, ∃ₛ ctTmpPtr : BitVec 64,
      ⌜r2.sp = sp ∧ r2.x29 = sp + 320#64 ∧
        r2.x19 = BitVec.ofNat 64 ct.length ∧ r2.x20 = srkPtr ∧ r2.x21 = 33#64 ∧
        r2.x22 = prevCounter.zeroExtend 64 ∧ r2.x23 = counter.zeroExtend 64 ∧
        r2.x24 = rb.x8 ∧ r2.x25 = ctPtr ∧ r2.x26 = ctTmpPtr ∧
        r2.x27 = BitVec.ofNat 64 pqMsg.length ∧ r2.x28 = rkPtr ∧ Simd8Eq r2 rb ∧
        ctTmpPtr ≠ 0#64 ∧ ctTmpPtr.toNat + ct.length ≤ 2 ^ 64⌝ ∗
      ctx ∗ regsOwn r2 ∗ StackBelow sp stackRem ∗ ptsToU64 (sp + 16#64) .full ctPtr ∗
      ptsTo ctTmpPtr .full ct ∗ (if ct.length = 0 then emp else m.Block ctTmpPtr ct.length) ∗
      ptsTo ctPtr dqCt ct ∗
      m.Heap (smNewPaC ct.length physAvail serializedAddrs.isSome)
             (smNewSaC ct.length slotsAvail serializedAddrs.isSome)
    refine bind_reaches_frame' tgtPq R2 mid2 (by dsimp only [R2]; sep_perm) ?_ ?_
    · dsimp only [tgtPq, mid2]
      by_cases hct0 : ct.length = 0
      · have hctNil : ct = [] := List.eq_nil_of_length_eq_zero hct0
        simp only [hct0, ↓reduceIte, smNewPaC, smNewSaC]
        by_cases hpq0 : pqMsg.length = 0
        · simp only [hpq0, ↓reduceIte]; sym_block to 0x0f8; sym_branch; apply reachesAt_reg2 1#64
          · exact ⟨rfl, rfl, by (try rw [hct0]); rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              by (try rw [hpq0]); rfl, rfl, hsimd1, by decide, by decide⟩
          · rw [hctNil]; simp only [ptsTo_nil, ptsToU64]; sep_frame
        · have hpqBvNe : BitVec.ofNat 64 pqMsg.length ≠ 0#64 := by
            intro heq; have ht := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
            exact hpq0 ht
          simp only [hpq0, ↓reduceIte]; sym_block to 0x0f8; sym_branch hcbnzPq
          · apply reachesAt_reg2 1#64
            · exact ⟨rfl, rfl, by (try rw [hct0]); rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                rfl, rfl, hsimd1, by decide, by decide⟩
            · rw [hctNil]; simp only [ptsTo_nil, ptsToU64]; sep_frame
          · exfalso; simp only [bne_eq_false_iff_eq] at hcbnzPq; exact hpqBvNe hcbnzPq
      · have hctPos : 1 ≤ ct.length := Nat.pos_of_ne_zero hct0
        have hct_tn : (BitVec.ofNat 64 ct.length).toNat = ct.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp only [hct0, ↓reduceIte, smNewPaC, smNewSaC]
        sym_call hshim; have hsimd := simd_ch hcs hsimd1; sym_block to 0x088
        have hpure_alloc : 1 ≤ (BitVec.ofNat 64 ct.length).toNat ∧
            (BitVec.ofNat 64 ct.length).toNat ≤ MAX_MALLOC_REQ ∧
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 ct.length).toNat ∧
            mallocPhysCost (BitVec.ofNat 64 ct.length).toNat ≤ smNewPaB physAvail serializedAddrs.isSome ∧
            mallocSlotsCost (BitVec.ofNat 64 ct.length).toNat ≤ smNewSaB slotsAvail serializedAddrs.isSome := by
          rw [hct_tn]; exact ⟨hctPos, by omega, by decide, hctPos, hpct, hsct⟩
        sym_call (rust_alloc_in_runtime_ctx m (smNewPaB physAvail serializedAddrs.isSome)
          (smNewSaB slotsAvail serializedAddrs.isSome) hpl.runtime hrt hm)
        have hsimd := simd_ch hcs hsimd; sym_branch hoom
        · simp only [beq_iff_eq] at hoom; simp only [hoom, ne_eq, not_true_eq_false, false_and]
          exact reaches_contradict_false (by sep_cancel)
        · rw [hct_tn]; sym_open_inv as ⟨hctTmpNe, _, _, hctTmpBnd⟩; sym_block to 0x09c
          sym_call (hmemcpy dqCt ct); sym_open_inv as ⟨_⟩; have hsimd := simd_ch hcs hsimd
          by_cases hpq0 : pqMsg.length = 0
          · simp only [hpq0, ↓reduceIte]; sym_block to 0x0a4; sym_branch; apply reachesAt_reg2 _
            · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                by (try rw [hpq0]); rfl, rfl, hsimd, hctTmpNe, hctTmpBnd⟩
            · dsimp only [ptsToU64]; sep_frame
          · have hpqBvNe : BitVec.ofNat 64 pqMsg.length ≠ 0#64 := by
              intro heq; have ht := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
              exact hpq0 ht
            simp only [hpq0, ↓reduceIte]; sym_block to 0x0a4; sym_branch hcbzPq
            · exfalso; simp only [beq_iff_eq] at hcbzPq; exact hpqBvNe hcbzPq
            · apply reachesAt_reg2 _
              · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  rfl, rfl, hsimd, hctTmpNe, hctTmpBnd⟩
              · dsimp only [ptsToU64]; sep_frame
    · dsimp only [tgtPq, mid2, R2]
      iterate 2 (refine Reaches.conseq (Entails.of_eq (Carbon.sepExists_sepConj_left _ _)) (fun _ => Entails.rfl) ?_
                 refine Reaches.exists_left fun _ => ?_)
      rename_i r2 ctTmpPtr
      rw [sepConj_assoc]
      refine Reaches.pure_left fun ⟨h2_sp, h2_fp, h2_19, h2_20, h2_21, h2_22, h2_23,
        h2_24, h2_25, h2_26, h2_27, h2_28, hsimd2, hctTmpNe, hctTmpBnd⟩ => ?_
      have hr2 : r2 = { r2 with
          sp := sp, x29 := sp + 320#64, x19 := BitVec.ofNat 64 ct.length, x20 := srkPtr, x21 := 33#64,
          x22 := prevCounter.zeroExtend 64, x23 := counter.zeroExtend 64,
          x24 := rb.x8, x25 := ctPtr, x26 := ctTmpPtr,
          x27 := BitVec.ofNat 64 pqMsg.length, x28 := rkPtr } := by
        cases r2; subst h2_sp h2_fp h2_19 h2_20 h2_21 h2_22 h2_23 h2_24 h2_25 h2_26 h2_27 h2_28; rfl
      conv in (regsOwn r2) => rw [hr2]
      cases hpqE : pqMsg.isEmpty
      · have hpqPos : 1 ≤ pqMsg.length := by cases pqMsg with | nil => simp at hpqE | cons _ _ => simp
        have hpqNe0 : pqMsg.length ≠ 0 := by omega
        have hpq_tn : (BitVec.ofNat 64 pqMsg.length).toNat = pqMsg.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp only [hpqNe0, Bool.false_eq_true, ↓reduceIte, smNewPaD, smNewSaD]
        sym_call hshim; have hsimd := simd_ch hcs hsimd2; sym_block to 0x0b4
        have hpure_alloc : 1 ≤ (BitVec.ofNat 64 pqMsg.length).toNat ∧
            (BitVec.ofNat 64 pqMsg.length).toNat ≤ MAX_MALLOC_REQ ∧
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 pqMsg.length).toNat ∧
            mallocPhysCost (BitVec.ofNat 64 pqMsg.length).toNat ≤
              smNewPaC ct.length physAvail serializedAddrs.isSome ∧
            mallocSlotsCost (BitVec.ofNat 64 pqMsg.length).toNat ≤
              smNewSaC ct.length slotsAvail serializedAddrs.isSome := by
          rw [hpq_tn]; exact ⟨hpqPos, by omega, by decide, hpqPos, hppq, hspq⟩
        sym_call (rust_alloc_in_runtime_ctx m (smNewPaC ct.length physAvail serializedAddrs.isSome)
          (smNewSaC ct.length slotsAvail serializedAddrs.isSome) hpl.runtime hrt hm)
        have hsimd := simd_ch hcs hsimd; sym_branch hoom
        · simp only [beq_iff_eq] at hoom; simp only [hoom, ne_eq, not_true_eq_false, false_and]
          exact reaches_contradict_false (by sep_cancel)
        · rw [hpq_tn]; sym_open_inv as ⟨hpqTmpNe, _, _, hpqTmpBnd⟩
          dsimp only [ptsToU64]; sym_block to 0x0c8
          sym_call (hmemcpy dqPq pqMsg); sym_open_inv as ⟨_⟩; have hsimd := simd_ch hcs hsimd
          sym_block to 0x100; apply reachesAt_reg5 rkPtr ctTmpPtr _ addrBufPtr
          · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd,
              hrkNe, hrkBnd, hctTmpNe, hctTmpBnd, fun _ => hpqTmpNe, hpqTmpBnd, haddr36⟩
          · dsimp only [ptsToU64]; sep_frame
      · have hpqNil : pqMsg = [] := by cases pqMsg with | nil => rfl | cons _ _ => simp at hpqE
        have hpq0 : pqMsg.length = 0 := by rw [hpqNil]; rfl
        simp only [hpq0, ↓reduceIte, smNewPaD, smNewSaD]
        sym_block to 0x100; apply reachesAt_reg5 rkPtr ctTmpPtr ctPtr addrBufPtr
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by (try rw [hpq0]); rfl, rfl, hsimd2,
            hrkNe, hrkBnd, hctTmpNe, hctTmpBnd, fun h => absurd rfl h,
            Nat.le_of_lt ctPtr.isLt, haddr36⟩
        · rw [hpqNil]; simp only [ptsTo_nil]; sep_frame

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg5e
