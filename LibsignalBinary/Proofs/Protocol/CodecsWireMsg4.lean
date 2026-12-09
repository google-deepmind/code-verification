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
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
import VerifiedLibraries.RustStd
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.SignalMsgVerifyMacDecomp
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit

/-!
# `SignalMessage::verify_mac_with_addresses` (`Protocol.CodecsWireMsg4`)

Proves `0-sorry` layout-generic `AbiCallOk` contracts `signal_message_verify_mac_atom_ok`,
`signal_message_verify_mac_sym_ok`, and `signal_message_verify_mac_valid_sym_ok` for `P040`
(`SignalMessage::verify_mac_with_addresses`) via `ProofLib.VDec`
(`GeneratedLean.VDec.SignalMsgVerifyMacDecomp`) in [LibsignalBinary](../../../README.md).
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
open VDec.IR (CalleeEnv IRReaches wpOps)
open VDec.Lift (abiCallSpec abiCallSpecSret abiCallPostSret abiCallPreSret
  calleeEnvOfList calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_data
  abiCallOk_conseq_ctx liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds)
open GeneratedLean.VDec.SignalMsgVerifyMacDecomp (
  signalMsgVerifyMacMachCFG signalMsgVerifyMacHints signalMsgVerifyMacIR
  signalMsgVerifyMac_decompiled signalMsgVerifyMac_all64
  signalMsgVerifyMac_ir_0 signalMsgVerifyMac_ir_1 signalMsgVerifyMac_ir_2 signalMsgVerifyMac_ir_3
  signalMsgVerifyMac_ir_4 signalMsgVerifyMac_ir_5 signalMsgVerifyMac_ir_6 signalMsgVerifyMac_ir_7
  signalMsgVerifyMac_ir_8 signalMsgVerifyMac_ir_9 signalMsgVerifyMac_ir_10 signalMsgVerifyMac_ir_11
  signalMsgVerifyMac_ir_13 signalMsgVerifyMac_ir_14 signalMsgVerifyMac_ir_15
  signalMsgVerifyMac_ir_17 signalMsgVerifyMac_ir_18 signalMsgVerifyMac_ir_19
  signalMsgVerifyMac_ir_21 signalMsgVerifyMac_ir_22 signalMsgVerifyMac_ir_23)

private def freeNoRefundSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req pa sa sn : Nat) : AbiSpec where
  stackNeed := sn
  pre := fun rb => ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap pa sa
  post := fun _ _ => heap pa sa

private theorem dealloc_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (req pa sa : Nat)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq (spec := freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)
  dsimp only [freeBlockBudgetSpec, freeNoRefundSpec]
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

private def verifyMacCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) : CalleeEnv :=
  calleeEnvOfList pl signalMsgVerifyMacMachCFG.symSigs [
    fun s => s = abiCallSpec 1 1 subtleBlackBoxU8Spec,
    fun s => ∃ ptr req pa sa, s = abiCallSpec 3 0 (freeNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed),
    fun _ => False,
    fun _ => False,
    fun s => ∃ sretPtr sIkPtr rIkPtr mPtr msgPtr dqS dqR dqK dqM sIk rIk mk msg pa sa,
      s = abiCallSpec 7 1 (computeMacSpec F m sretPtr sIkPtr rIkPtr mPtr msgPtr dqS dqR dqK dqM sIk rIk mk msg pa sa),
    fun s => ∃ sretPtr sPtr rPtr dqS dqR sN rN sD rD pa sa,
      s = abiCallSpec 3 0 (serializeAddressesSpec m sretPtr sPtr rPtr dqS dqR sN rN sD rD pa sa),
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False
  ]

private def verifyMacMcs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  496 + Nat.max 4640 (Nat.max 1104 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed))

private theorem verify_mac_callees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (wire : ProtocolExtWire onExit pl ctx m) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hcompute : ctx ⊢ CodeAtomLoaded computeMacAtom pl)
    (hser : ctx ⊢ CodeAtomLoaded serializeAddressesAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
      (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    VDec.Lift.CalleeAbiEnv onExit verifyMacAtom pl ctx (verifyMacMcs m)
      signalMsgVerifyMacMachCFG.symSigs (verifyMacCallees F m) := by
  have hmcs_ge : ∀ x, x ≤ verifyMacMcs m → x ≤ verifyMacMcs m := fun _ h => h
  refine calleeAbiEnv_ofList fun i _ h => ?_
  match i with
  | 0 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers verifyMacAtom.id r.offset)
      fun _ hs => ⟨subtleBlackBoxU8Spec, hs, {}, by dsimp [subtleBlackBoxU8Spec, verifyMacMcs]; omega, hbb⟩
  | 1 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers verifyMacAtom.id r.offset)
      fun _ ⟨ptr, req, pa, sa, hs⟩ =>
        ⟨freeNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed, hs, {},
          by
            dsimp [freeNoRefundSpec, verifyMacMcs]
            exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ _))),
          dealloc_no_refund_ok m ptr req pa sa hpl hrt hm⟩
  | 2 | 3 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => cases h; exact calleeEntryOk_data
  | 4 =>
    cases h
    exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers verifyMacAtom.id r.offset)
      fun _ ⟨sretPtr, sIkPtr, rIkPtr, mPtr, msgPtr, dqS, dqR, dqK, dqM, sIk, rIk, mk, msg, pa, sa, hs⟩ =>
        ⟨computeMacSpec F m sretPtr sIkPtr rIkPtr mPtr msgPtr dqS dqR dqK dqM sIk rIk mk msg pa sa, hs,
          ⟨fun _ => rfl, fun _ _ => rfl⟩,
          by
            dsimp [computeMacSpec, verifyMacMcs]
            exact Nat.add_le_add_left (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
              Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩) _,
          compute_mac_atom_of_code_ok F m sretPtr sIkPtr rIkPtr mPtr msgPtr dqS dqR dqK dqM sIk rIk mk msg pa sa
            hpl rt hcore hcrypto hcompute hrt hm hsha256 hmemcpy hmemset⟩
  | 5 =>
    cases h
    exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers verifyMacAtom.id r.offset)
      fun _ ⟨sretPtr, sPtr, rPtr, dqS, dqR, sN, rN, sD, rD, pa, sa, hs⟩ =>
        ⟨serializeAddressesSpec m sretPtr sPtr rPtr dqS dqR sN rN sD rD pa sa, hs,
          ⟨fun _ => rfl, fun _ _ => rfl⟩,
          by
            dsimp [serializeAddressesSpec, verifyMacMcs]
            exact Nat.add_le_add (by decide) (Nat.max_le.mpr
              ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
               Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_max_left _ _))
                 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩),
          serialize_addresses_atom_of_code_ok m sretPtr sPtr rPtr dqS dqR sN rN sD rD pa sa
            hpl rt wire hcore hser hrt hm⟩
  | _ + 16 => cases h

private theorem list_len8_expand {bs : List (BitVec 8)} (h : bs.length = 8) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7, bs = [b0, b1, b2, b3, b4, b5, b6, b7] :=
  match bs, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ => ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h => by simp at h

private theorem ptsTo_eq_u64_of_len8 (p : BitVec 64) (dq : Dfrac) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ptsTo p dq [b0, b1, b2, b3, b4, b5, b6, b7] =
      ptsToU64 p dq (word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0) := by
  unfold ptsToU64
  have h : leBytes64 (word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
    simp only [leBytes64, word64OfBytesLE, word32OfBytesLE, List.getD_cons_zero, List.getD_cons_succ]
    refine List.cons.injEq _ _ _ _ |>.mpr ⟨by bv_solve,
      List.cons.injEq _ _ _ _ |>.mpr ⟨by bv_solve,
      List.cons.injEq _ _ _ _ |>.mpr ⟨by bv_solve,
      List.cons.injEq _ _ _ _ |>.mpr ⟨by bv_solve,
      List.cons.injEq _ _ _ _ |>.mpr ⟨by bv_solve,
      List.cons.injEq _ _ _ _ |>.mpr ⟨by bv_solve,
      List.cons.injEq _ _ _ _ |>.mpr ⟨by bv_solve,
      List.cons.injEq _ _ _ _ |>.mpr ⟨by bv_solve, rfl⟩⟩⟩⟩⟩⟩⟩⟩
  rw [h]

private theorem ptsTo_split8_u8 (p : BitVec 64) (dq : Dfrac) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ptsTo p dq [b0, b1, b2, b3, b4, b5, b6, b7] =
      (ptsToU8 p dq b0 ∗ ptsToU8 (p + 1#64) dq b1 ∗ ptsToU8 (p + 2#64) dq b2 ∗
       ptsToU8 (p + 3#64) dq b3 ∗ ptsToU8 (p + 4#64) dq b4 ∗ ptsToU8 (p + 5#64) dq b5 ∗
       ptsToU8 (p + 6#64) dq b6 ∗ ptsToU8 (p + 7#64) dq b7) := by
  unfold ptsToU8
  have step : ∀ (q : BitVec 64) (x : BitVec 8) (xs : List (BitVec 8)), xs.length < 8 →
      ptsTo q dq (x :: xs) = (ptsTo q dq [x] ∗ ptsTo (q + 1#64) dq xs) := fun q x xs hlt => by
    change ptsTo q dq ([x] ++ xs) = _
    rw [ptsTo_append (by simp; omega), List.length_singleton]
  rw [step _ b0 _ (by simp), step _ b1 _ (by simp), step _ b2 _ (by simp),
      step _ b3 _ (by simp), step _ b4 _ (by simp), step _ b5 _ (by simp),
      step _ b6 _ (by simp)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem word64_bytes8_shifts (m0 m1 m2 m3 m4 m5 m6 m7 : BitVec 8) :
    let w := word64OfBytesLE [m0, m1, m2, m3, m4, m5, m6, m7] 0
    BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.truncate 32 w)) = m0.zeroExtend 32 ∧
    BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.truncate 32 w >>> 8)) = m1.zeroExtend 32 ∧
    BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.truncate 32 w >>> 16)) = m2.zeroExtend 32 ∧
    (BitVec.truncate 32 w >>> 24) = m3.zeroExtend 32 ∧
    BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.truncate 32 (w >>> 32))) = m4.zeroExtend 32 ∧
    BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.truncate 32 (w >>> 40))) = m5.zeroExtend 32 ∧
    BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.truncate 32 (w >>> 48))) = m6.zeroExtend 32 ∧
    BitVec.truncate 32 (w >>> 56) = m7.zeroExtend 32 := by
  simp only [word64OfBytesLE, word32OfBytesLE, List.getD_cons_zero, List.getD_cons_succ]
  exact ⟨by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve⟩

private theorem ct_bb_eq (a b : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64
      (if ConditionHolds CondCode.NE (AtomSep.subPState (BitVec.zeroExtend 32 a) (BitVec.zeroExtend 32 b)) = true
       then 0#32 else 0#32 + 1#32))) = if a == b then 1#64 else 0#64 := by
  rw [AtomSep.conditionHolds_NE_subPState]
  by_cases h : a = b
  · subst h; simp
  · have hz : BitVec.zeroExtend 32 a ≠ BitVec.zeroExtend 32 b := fun he =>
      h (by simpa using congrArg (BitVec.truncate 8) he)
    simp [h, hz]

private theorem ct_mac8_fin (c0 c1 c2 c3 c4 c5 c6 c7 : Bool) :
    decide (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64
      ((((BitVec.truncate 32 (if c0 then 1#64 else 0#64) &&& BitVec.truncate 32 (if c1 then 1#64 else 0#64)) &&&
         (BitVec.truncate 32 (if c2 then 1#64 else 0#64) &&& BitVec.truncate 32 (if c3 then 1#64 else 0#64))) &&&
        ((BitVec.truncate 32 (if c4 then 1#64 else 0#64) &&& BitVec.truncate 32 (if c5 then 1#64 else 0#64)) &&&
         BitVec.truncate 32 (if c6 then 1#64 else 0#64))) &&&
       BitVec.truncate 32 (if c7 then 1#64 else 0#64) &&& 1#32)))) &&& 255#32 = 0#32) =
      !(c0 && c1 && c2 && c3 && c4 && c5 && c6 && c7) := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;>
  cases c4 <;> cases c5 <;> cases c6 <;> cases c7 <;> rfl

private theorem pack_boxSlice (block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8))
    (h1 : hdrPtr.toNat + 16 ≤ 2 ^ 64) (h2 : bs.length < 2 ^ 63)
    (h3 : bufPtr ≠ 0#64) (h4 : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr dq bufPtr ∗
      ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
      if bs.length = 0 then emp else ptsTo bufPtr dq bs ∗
        if dq = .full then block bufPtr bs.length else emp) ⊢
    RustBoxSliceOwn block hdrPtr dq bs := by
  dsimp only [RustBoxSliceOwn]
  refine Entails.trans ?_ (sepExists_intro _ bufPtr); exact pure_sepConj_intro_left ⟨h1, h2, h3, h4⟩ Entails.rfl

private theorem pack_optBoxSlice_none (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    (dq : Dfrac) (tail : List (BitVec 8))
    (h1 : hdrPtr.toNat + 16 ≤ 2 ^ 64) (h2 : tail.length = 8) :
    (ptsToU64 hdrPtr dq 0#64 ∗ ptsTo (hdrPtr + 8#64) dq tail) ⊢
    OptBoxSliceOwn block hdrPtr dq none := by
  dsimp only [OptBoxSliceOwn]
  refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left ⟨h1, h2⟩ Entails.rfl

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

private theorem ct_eq_loop_b8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (ab : VDec.IR.AllocaId → BitVec 64)
    (post tailPost : List VDec.IR.Val → SepProp) (dqB : Dfrac) (v4 v5 v6 : BitVec 64) :
    ∀ (xs ys : List (BitVec 8)) (pA pB : BitVec 64) (acc : Bool) (R : SepProp),
      xs ≠ [] → ys.length = xs.length → xs.length < 2 ^ 64 →
      IRReaches signalMsgVerifyMacIR (verifyMacCallees F m) ab post 9
        [.i64 (if acc && (xs == ys) then 1#64 else 0#64), .i64 v4, .i64 v5, .i64 v6]
        (ptsTo pA .full xs ∗ ptsTo pB dqB ys ∗ R) (tailPost := tailPost) →
      IRReaches signalMsgVerifyMacIR (verifyMacCallees F m) ab post 8
        [.i64 pA, .i64 pB, .i64 (BitVec.ofNat 64 xs.length), .i64 (if acc then 1#64 else 0#64),
          .i64 v4, .i64 v5, .i64 v6]
        (ptsTo pA .full xs ∗ ptsTo pB dqB ys ∗ R) (tailPost := tailPost)
  | [], _, _, _, _, _, hne => absurd rfl hne
  | a :: xs', ys, pA, pB, acc, R, _ => by
    intro hlen hlt64 hk
    rcases ys with _ | ⟨b, ys'⟩; · simp at hlen
    have hlen' : ys'.length = xs'.length := by simp at hlen; omega
    have hsplitA : ptsTo pA .full (a :: xs') = (ptsToU8 pA .full a ∗ ptsTo (pA + 1#64) .full xs') := by
      unfold ptsToU8; change ptsTo pA .full ([a] ++ xs') = _
      rw [ptsTo_append (by simp at hlt64 ⊢; omega), List.length_singleton]
    have hsplitB : ptsTo pB dqB (b :: ys') = (ptsToU8 pB dqB b ∗ ptsTo (pB + 1#64) dqB ys') := by
      unfold ptsToU8; change ptsTo pB dqB ([b] ++ ys') = _
      rw [ptsTo_append (by simp at hlt64 hlen ⊢; omega), List.length_singleton]
    refine IRReaches.conseq (by rw [hsplitA, hsplitB]; exact Entails.rfl) ?_
    ir_blk signalMsgVerifyMac_ir_8
    ir_call subtleBlackBoxU8Spec with bb
    ir_pure_left hbb; subst hbb
    ir_steps
    have hacc' : BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64
          (if ConditionHolds CondCode.NE (AtomSep.subPState (BitVec.zeroExtend 32 a) (BitVec.zeroExtend 32 b)) = true
           then 0#32 else 0#32 + 1#32)))) &&&
         BitVec.truncate 32 (if acc then 1#64 else 0#64)) =
        if acc && (a == b) then 1#64 else 0#64 := by
      rw [AtomSep.conditionHolds_NE_subPState]
      cases acc <;> by_cases hab : a = b <;> (simp [hab]; try bv_solve)
    have hsub1 : BitVec.ofNat 64 (a :: xs').length - 1#64 = BitVec.ofNat 64 xs'.length := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat] at hlt64 ⊢; omega
    ir_branch_bv hnz
    · cases xs' with
      | nil => exfalso; simp at hnz
      | cons a' rest =>
        rw [hsub1, hacc']
        refine IRReaches.conseq (by sep_perm)
          (ct_eq_loop_b8 F m ab post tailPost dqB v4 v5 v6 (a' :: rest) ys' (pA + 1#64) (pB + 1#64)
            (acc && (a == b)) (ptsToU8 pA .full a ∗ ptsToU8 pB dqB b ∗ R)
            (List.cons_ne_nil _ _) hlen' (by simp at hlt64 ⊢; omega) ?_)
        have hbool : ((acc && (a == b)) && ((a' :: rest) == ys')) = (acc && ((a :: a' :: rest) == (b :: ys'))) := by
          cases acc <;> simp [BEq.beq, List.beq]
        rw [hbool]
        exact IRReaches.conseq (by rw [hsplitA, hsplitB]; sep_perm) hk
    · cases xs' with
      | nil =>
        cases ys' with
        | nil =>
          have hbool : (acc && (a == b)) = (acc && ([a] == [b])) := by
            cases acc <;> simp
          rw [hacc', hbool]
          exact IRReaches.conseq (by rw [hsplitA, hsplitB]; sep_perm) hk
        | cons _ _ => simp at hlen'
      | cons a' rest =>
        exfalso
        have h1 : BitVec.ofNat 64 (a :: a' :: rest).length = 1#64 := by simpa using hnz
        have := congrArg BitVec.toNat h1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simp at this

set_option maxHeartbeats 800000 in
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
  refine abiCallOk_conseq_ctx
    (spec := { stackNeed := baseSpec.stackNeed, pre := fun rb => ctx ∗ baseSpec.pre rb, post := baseSpec.post })
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds
    verifyMacAtom signalMsgVerifyMacMachCFG signalMsgVerifyMacHints signalMsgVerifyMacIR
    (verifyMacCallees F m)
    { stackNeed := baseSpec.stackNeed, pre := fun rb => ctx ∗ baseSpec.pre rb, post := baseSpec.post }
    7 0 (verifyMacMcs m) hverify signalMsgVerifyMac_decompiled signalMsgVerifyMac_all64
    rfl rfl rfl (hstack := rfl)
    ⟨fun _ => rfl, fun _ _ => rfl⟩
    (verify_mac_callees_ok F m hpl rt wire hcore hcrypto hcompute hser hrt hm hbb hsha256 hmemcpy hmemset)
    ?_ (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp [verifyMacMcs]; omega))
  refine (fun ab args hab => ?_)
  let specCtx : AbiSpec :=
    { stackNeed := baseSpec.stackNeed, pre := fun rb => ctx ∗ baseSpec.pre rb, post := baseSpec.post }
  have hpack_body :
      (∀ sretV smV saV raV sikV rikV mkV mklV : BitVec 64,
        let vargs : List VDec.IR.Val := [.i64 sretV, .i64 smV, .i64 saV, .i64 raV, .i64 sikV, .i64 rikV, .i64 mkV, .i64 mklV]
        IRReaches signalMsgVerifyMacIR (verifyMacCallees F m) ab
          (fun rv => abiCallPostSret specCtx vargs 0 rv ∗ VDec.IR.allocasUninit ab signalMsgVerifyMacIR.allocas 0) 0 vargs
          (abiCallPreSret specCtx 7 vargs ∗ VDec.IR.allocasUninit ab signalMsgVerifyMacIR.allocas 0)
          (tailPost := abiCallPostSret specCtx vargs 0)) →
      IRReaches signalMsgVerifyMacIR (verifyMacCallees F m) ab
        (fun rv => abiCallPostSret specCtx args 0 rv ∗ VDec.IR.allocasUninit ab signalMsgVerifyMacIR.allocas 0) 0 args
        (abiCallPreSret specCtx 7 args ∗ VDec.IR.allocasUninit ab signalMsgVerifyMacIR.allocas 0)
        (tailPost := abiCallPostSret specCtx args 0) := by
    intro hmain
    cases hpack : VDec.Lift.packArgsSret 7 args with
    | none =>
      change IRReaches signalMsgVerifyMacIR (verifyMacCallees F m) ab _ 0 args
        (Option.elim (VDec.Lift.packArgsSret 7 args) ⌜False⌝ specCtx.pre ∗ _) _
      rw [hpack]; exact IRReaches.pure_left fun h => False.elim h
    | some rb =>
      rcases args with _ | ⟨v8, r0⟩; · simp [VDec.Lift.packArgsSret] at hpack
      cases v8 <;> try simp [VDec.Lift.packArgsSret] at hpack
      rcases r0 with _ | ⟨v0, r1⟩; · simp [VDec.Lift.packArgsAux] at hpack
      cases v0 <;> try simp [VDec.Lift.packArgsAux] at hpack
      rcases r1 with _ | ⟨v1, r2⟩; · simp [VDec.Lift.packArgsAux] at hpack
      cases v1 <;> try simp [VDec.Lift.packArgsAux] at hpack
      rcases r2 with _ | ⟨v2, r3⟩; · simp [VDec.Lift.packArgsAux] at hpack
      cases v2 <;> try simp [VDec.Lift.packArgsAux] at hpack
      rcases r3 with _ | ⟨v3, r4⟩; · simp [VDec.Lift.packArgsAux] at hpack
      cases v3 <;> try simp [VDec.Lift.packArgsAux] at hpack
      rcases r4 with _ | ⟨v4, r5⟩; · simp [VDec.Lift.packArgsAux] at hpack
      cases v4 <;> try simp [VDec.Lift.packArgsAux] at hpack
      rcases r5 with _ | ⟨v5, r6⟩; · simp [VDec.Lift.packArgsAux] at hpack
      cases v5 <;> try simp [VDec.Lift.packArgsAux] at hpack
      rcases r6 with _ | ⟨v6, r7⟩; · simp [VDec.Lift.packArgsAux] at hpack
      cases v6 <;> try simp [VDec.Lift.packArgsAux] at hpack
      rcases r7 with _ | ⟨_, _⟩; · exact hmain _ _ _ _ _ _ _ _
      simp [VDec.Lift.packArgsAux] at hpack
  refine hpack_body (fun sretV smV saV raV sikV rikV mkV mklV => ?_)
  ir_abi_simp
  dsimp only [VDec.IR.allocasUninit, signalMsgVerifyMacIR, specCtx, baseSpec, signalMessageVerifyMacSpec]
  ir_pure_left ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6,
    hsretAl, hsret48, hkeyNw, hserGe8, hserMax, hphys, hslots⟩
  subst sretV smV saV raV sikV rikV mkV mklV
  have hab0_bnd : (ab 0).toNat + 160 ≤ 2 ^ 64 := by
    have h := (hab 0 160 (by simp [signalMsgVerifyMacIR])).2
    dsimp [Arm64.USER_VA_LIMIT] at h; omega
  have hab48_bnd : (ab 0 + 48#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have hab48_24 : (ab 0 + 48#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  ir_sep_rw [show SignalMessageOwn m.Block smPtr dqSm sm sm.addresses ⊢ _ by unfold SignalMessageOwn; exact Entails.rfl]
  ir_exists smPad; ir_pure_left ⟨hsm120, hsmPad7⟩
  ir_sep_rw [show RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext ⊢ _ by unfold RustBoxSliceOwn; exact Entails.rfl,
    show RustBoxSliceOwn m.Block (smPtr + 0x28#64) dqSm sm.serialized ⊢ _ by unfold RustBoxSliceOwn; exact Entails.rfl]
  ir_exists serBufPtr; ir_pure_left ⟨hserHdr, hser63, hserNe, hserBnd⟩
  ir_exists ctBufPtr; ir_pure_left ⟨hctHdr, hct63, hctNe, hctBnd⟩
  have hserNeZero : sm.serialized.length ≠ 0 := by omega
  simp only [hserNeZero, ↓reduceIte]
  set contentLen := sm.serialized.length - 8
  set content := sm.serialized.take contentLen
  set theirMac := sm.serialized.drop contentLen
  set macPtr := serBufPtr + BitVec.ofNat 64 contentLen
  have hcLen : content.length = contentLen := List.length_take_of_le (by omega)
  have htLen : theirMac.length = 8 := by simp [theirMac, contentLen]; omega
  have hserSplit : ptsTo serBufPtr dqSm sm.serialized = (ptsTo serBufPtr dqSm content ∗ ptsTo macPtr dqSm theirMac) := by
    conv_lhs => rw [← List.take_append_drop contentLen sm.serialized]
    rw [ptsTo_append (by change content.length + theirMac.length ≤ 2 ^ 64; omega), hcLen]
  ir_sep_rw [hserSplit]
  -- Split alloca 0 (160 bytes) into [16, 32, 48, 64]
  ir_alloca_split (ab 0), [16, 32, 48, 64]
  ir_blk signalMsgVerifyMac_ir_0
  ir_branch_bv hlo8
  · exfalso; simp [BitVec.toNat_ofNat] at hlo8; omega
  ir_blk signalMsgVerifyMac_ir_1
  have hsub8 : BitVec.ofNat 64 sm.serialized.length - 8#64 = BitVec.ofNat 64 content.length := by
    apply BitVec.eq_of_toNat_eq; simp [hcLen, contentLen, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [hsub8]
  ir_call (computeMacSpec F m (ab 0 + 48#64) senderIkPtr receiverIkPtr macKeyPtr serBufPtr
    dqSik dqRik dqMac dqSm senderIk receiverIk macKey content physAvail slotsAvail) with _rvCm
  swap
  · unfold verifyMacPhysNeed at hphys; unfold verifyMacSlotsNeed at hslots
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hab48_bnd, hkeyNw, by rw [hcLen]; omega, by rw [hcLen]; omega,
      by omega, by omega⟩
  ir_steps; ir_branch_bv hcmErr
  · exfalso; simp [resultOkNeg2Word] at hcmErr
  -- b2: 8-byte constant-time MAC compare
  let myMac := computeMac F senderIk receiverIk macKey content
  have hmyLen : myMac.length = 8 := by
    simp only [myMac, computeMac, CryptoGames.HMAC.hmacSha256Trunc8, List.length_take,
      LibsignalBinary.Proofs.Protocol.CryptoHmacInit.hmacWith_length]; decide
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, hmyEq⟩ := list_len8_expand hmyLen
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, hthEq⟩ := list_len8_expand htLen
  have hsub8' : BitVec.ofNat 64 sm.serialized.length - 8#64 = BitVec.ofNat 64 contentLen := by
    rw [hsub8, hcLen]
  let pa1 := computeMacPhysAfter physAvail; let sa1 := computeMacSlotsAfter slotsAvail
  have hpa1_36 : mallocPhysCost 36 ≤ pa1 := by unfold pa1 computeMacPhysAfter; unfold verifyMacPhysNeed at hphys; omega
  have hsa1_36 : mallocSlotsCost 36 ≤ sa1 := by unfold sa1 computeMacSlotsAfter; unfold verifyMacSlotsNeed at hslots; omega
  have hpa1_post : physAvail - verifyMacPhysNeed ≤ pa1 := by unfold pa1 computeMacPhysAfter verifyMacPhysNeed; omega
  have hsa1_post : slotsAvail - verifyMacSlotsNeed ≤ sa1 := by unfold sa1 computeMacSlotsAfter verifyMacSlotsNeed; omega
  -- Materialize sretPtr tail39 and split sretPtr [8, 1, 39]
  ir_alloca_split sretPtr, [8, 1, 39]
  refine IRReaches.materialize_uninit_pre (addr := sretPtr + 9#64) (len := 39) (by sep_perm) fun tail39 htail39 => ?_
  let vargs : List VDec.IR.Val := [.i64 sretPtr, .i64 smPtr, .i64 senderAddrPtr, .i64 recipientAddrPtr,
    .i64 senderIkPtr, .i64 receiverIkPtr, .i64 macKeyPtr, .i64 32#64]
  -- Helper to pack SignalMessageOwn + return at b23
  have finish_b23 : ∀ (ok : Bool) (pa sa : Nat),
      physAvail - verifyMacPhysNeed ≤ pa → slotsAvail - verifyMacSlotsNeed ≤ sa →
      ok = sm.verifyMacWithAddresses F serializedAddrs senderIk receiverIk macKey →
      IRReaches signalMsgVerifyMacIR (verifyMacCallees F m) ab
        (fun rv => abiCallPostSret specCtx vargs 0 rv ∗ (ptsToUninit (ab 0) 160 ∗ emp)) 23 []
        (ptsToU64 sretPtr .full resultOkNeg2Word ∗
         ptsToU8 (sretPtr + 8#64) .full (if ok then 1#8 else 0#8) ∗
         ptsTo (sretPtr + 9#64) .full tail39 ∗
         ptsToUninit (ab 0) 160 ∗
         OptBoxSliceOwn m.Block (smPtr + 88#64) dqSm sm.addresses ∗
         RustVecU8Own m.Block smPtr dqSm sm.pqRatchet ∗
         ptsToU64 (smPtr + 24#64) dqSm ctBufPtr ∗
         ptsToU64 (smPtr + 32#64) dqSm (BitVec.ofNat 64 sm.ciphertext.length) ∗
         (if sm.ciphertext.length = 0 then emp else ptsTo ctBufPtr dqSm sm.ciphertext ∗
           if dqSm = .full then m.Block ctBufPtr sm.ciphertext.length else emp) ∗
         ptsToU64 (smPtr + 40#64) dqSm serBufPtr ∗
         ptsToU64 (smPtr + 48#64) dqSm (BitVec.ofNat 64 sm.serialized.length) ∗
         ptsTo serBufPtr dqSm content ∗ ptsTo macPtr dqSm theirMac ∗
         (if dqSm = .full then m.Block serBufPtr sm.serialized.length else emp) ∗
         PublicKeyAt (smPtr + 56#64) dqSm sm.senderRatchetKey ∗
         ptsToU32 (smPtr + 104#64) dqSm sm.counter ∗ ptsToU32 (smPtr + 108#64) dqSm sm.previousCounter ∗
         ptsToU8 (smPtr + 112#64) dqSm sm.messageVersion ∗ ptsTo (smPtr + 113#64) dqSm smPad ∗
         addrOwn ∗ IdentityKeyAt senderIkPtr dqSik senderIk ∗ IdentityKeyAt receiverIkPtr dqRik receiverIk ∗
         ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ m.Heap pa sa ∗ ctx)
        (tailPost := abiCallPostSret specCtx vargs 0) := fun ok pa sa hpa hsa hokEq => by
    ir_blk signalMsgVerifyMac_ir_23
    dsimp only [abiCallPostSret, specCtx, baseSpec, signalMessageVerifyMacSpec]
    rw [← hokEq]
    refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepExists_intro _ pa))
    refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepExists_intro _ sa))
    have hres := pack_result_bool m.Block sretPtr ok tail39 hsret48 htail39
    have hctPack := pack_boxSlice m.Block (smPtr + 24#64) ctBufPtr dqSm sm.ciphertext hctHdr hct63 hctNe hctBnd
    have hserPack : (ptsToU64 (smPtr + 40#64) dqSm serBufPtr ∗
        ptsToU64 (smPtr + 48#64) dqSm (BitVec.ofNat 64 sm.serialized.length) ∗
        ptsTo serBufPtr dqSm content ∗ ptsTo macPtr dqSm theirMac ∗
        if dqSm = .full then m.Block serBufPtr sm.serialized.length else emp) ⊢
        RustBoxSliceOwn m.Block (smPtr + 40#64) dqSm sm.serialized := by
      have h1 := pack_boxSlice m.Block (smPtr + 40#64) serBufPtr dqSm sm.serialized hserHdr hser63 hserNe hserBnd
      simp only [hserNeZero, ↓reduceIte, hserSplit] at h1
      simpa only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc] using h1
    have hsmPack : (RustVecU8Own m.Block smPtr dqSm sm.pqRatchet ∗
        RustBoxSliceOwn m.Block (smPtr + 24#64) dqSm sm.ciphertext ∗
        RustBoxSliceOwn m.Block (smPtr + 40#64) dqSm sm.serialized ∗
        PublicKeyAt (smPtr + 56#64) dqSm sm.senderRatchetKey ∗
        OptBoxSliceOwn m.Block (smPtr + 88#64) dqSm sm.addresses ∗
        ptsToU32 (smPtr + 104#64) dqSm sm.counter ∗ ptsToU32 (smPtr + 108#64) dqSm sm.previousCounter ∗
        ptsToU8 (smPtr + 112#64) dqSm sm.messageVersion ∗ ptsTo (smPtr + 113#64) dqSm smPad) ⊢
        SignalMessageOwn m.Block smPtr dqSm sm sm.addresses := by
      unfold SignalMessageOwn
      refine Entails.trans ?_ (sepExists_intro _ smPad)
      exact pure_sepConj_intro_left ⟨hsm120, hsmPad7⟩ (by sep_perm)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hctPack hserPack hsmPack ⊢
    sep_rw [hres, hctPack, hserPack]
    sep_rw [hsmPack]
    refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl))
    sep_cancel
  dsimp only [specCtx, baseSpec, signalMessageVerifyMacSpec] at finish_b23
  -- Step b2 with 8-byte MAC unpacked
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := word64_bytes8_shifts m0 m1 m2 m3 m4 m5 m6 m7
  ir_sep_rw [show ptsTo (ab 0 + 56#64) .full myMac = ptsToU64 (ab 0 + 56#64) .full (word64OfBytesLE [m0, m1, m2, m3, m4, m5, m6, m7] 0) by
      rw [hmyEq, ptsTo_eq_u64_of_len8],
    show ptsTo macPtr dqSm theirMac = _ by rw [hthEq, ptsTo_split8_u8]]
  rw [hcLen]
  ir_blk signalMsgVerifyMac_ir_2
  ir_call subtleBlackBoxU8Spec with bb0; ir_pure_left hbb0; rw [s0, ct_bb_eq] at hbb0; subst hbb0; ir_steps
  ir_call subtleBlackBoxU8Spec with bb1; ir_pure_left hbb1; rw [s1, ct_bb_eq] at hbb1; subst hbb1; ir_steps
  ir_call subtleBlackBoxU8Spec with bb2; ir_pure_left hbb2; rw [s2, ct_bb_eq] at hbb2; subst hbb2; ir_steps
  ir_call subtleBlackBoxU8Spec with bb3; ir_pure_left hbb3; rw [s3, ct_bb_eq] at hbb3; subst hbb3; ir_steps
  ir_call subtleBlackBoxU8Spec with bb4; ir_pure_left hbb4; rw [s4, ct_bb_eq] at hbb4; subst hbb4; ir_steps
  ir_call subtleBlackBoxU8Spec with bb5; ir_pure_left hbb5; rw [s5, ct_bb_eq] at hbb5; subst hbb5; ir_steps
  ir_call subtleBlackBoxU8Spec with bb6; ir_pure_left hbb6; rw [s6, ct_bb_eq] at hbb6; subst hbb6; ir_steps
  ir_call subtleBlackBoxU8Spec with bb7; ir_pure_left hbb7; rw [s7, ct_bb_eq] at hbb7; subst hbb7; ir_steps
  ir_call subtleBlackBoxU8Spec with bb8; ir_pure_left hbb8; subst hbb8; ir_steps
  have htheirRefold : (ptsToU8 macPtr dqSm t0 ∗ ptsToU8 (macPtr + 1#64) dqSm t1 ∗ ptsToU8 (macPtr + 2#64) dqSm t2 ∗
      ptsToU8 (macPtr + 3#64) dqSm t3 ∗ ptsToU8 (macPtr + 4#64) dqSm t4 ∗ ptsToU8 (macPtr + 5#64) dqSm t5 ∗
      ptsToU8 (macPtr + 6#64) dqSm t6 ∗ ptsToU8 (macPtr + 7#64) dqSm t7) = ptsTo macPtr dqSm theirMac := by
    rw [hthEq, ptsTo_split8_u8]
  have hlistEq : (myMac == theirMac) =
      ((t0 == m0) && (t1 == m1) && (t2 == m2) && (t3 == m3) &&
       (t4 == m4) && (t5 == m5) && (t6 == m6) && (t7 == m7)) := by
    rw [hmyEq, hthEq]; simp only [BEq.beq, List.beq, Bool.and_true, Bool.and_assoc, eq_comm]
  have hvMac_eq : sm.verifyMac F senderIk receiverIk macKey = (myMac == theirMac) := by
    rfl
  ir_branch_bv hmacZero
  · -- MAC mismatch -> b13 -> b23
    ir_sep_rw [htheirRefold]
    have hmacFalse : (myMac == theirMac) = false := by
      rw [hlistEq]
      have hfin := ct_mac8_fin (t0 == m0) (t1 == m1) (t2 == m2) (t3 == m3)
        (t4 == m4) (t5 == m5) (t6 == m6) (t7 == m7)
      simp only [hfin, Bool.not_eq_true'] at hmacZero
      exact hmacZero
    ir_blk signalMsgVerifyMac_ir_13
    ir_alloca_reclaim (ab 0), 160, [8, 8, 32, 8, 8, 32, 64]
    exact IRReaches.conseq (by sep_perm) (finish_b23 false pa1 sa1 hpa1_post hsa1_post (by
      simp [SignalMessage.verifyMacWithAddresses, hvMac_eq, hmacFalse]))
  · -- MAC matched -> b3
    ir_sep_rw [htheirRefold]
    have hmacTrue : (myMac == theirMac) = true := by
      rw [hlistEq]
      have hfin := ct_mac8_fin (t0 == m0) (t1 == m1) (t2 == m2) (t3 == m3)
        (t4 == m4) (t5 == m5) (t6 == m6) (t7 == m7)
      simp only [hfin, Bool.not_eq_false'] at hmacZero
      exact hmacZero
    cases hsmAddr : sm.addresses with
    | none =>
      rw [hsmAddr] at finish_b23
      dsimp only [OptBoxSliceOwn]
      ir_exists addrTail; ir_pure_left ⟨haddrHdr, haddrTail⟩
      ir_blk signalMsgVerifyMac_ir_3
      ir_branch_bv haddrZ
      · ir_blk signalMsgVerifyMac_ir_14
        ir_alloca_reclaim (ab 0), 160, [8, 8, 32, 8, 8, 32, 64]
        have hpNone : (ptsToU64 (smPtr + 88#64) dqSm 0#64 ∗ ptsTo (smPtr + 96#64) dqSm addrTail) ⊢
            OptBoxSliceOwn m.Block (smPtr + 88#64) dqSm none := by
          simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
            pack_optBoxSlice_none m.Block (smPtr + 88#64) dqSm addrTail haddrHdr haddrTail
        exact IRReaches.conseq (by sep_rw [hpNone]; sep_perm)
          (finish_b23 true pa1 sa1 hpa1_post hsa1_post (by
            simp [SignalMessage.verifyMacWithAddresses, hvMac_eq, hmacTrue, hsmAddr, addressCheckPasses]))
      · exfalso; simp at haddrZ
    | some msgAddrs =>
      rw [hsmAddr] at finish_b23
      dsimp only [OptBoxSliceOwn, RustBoxSliceOwn]
      ir_exists msgAddrPtr; ir_pure_left ⟨hmaHdr, hma63, hmaNe, hmaBnd⟩
      ir_blk signalMsgVerifyMac_ir_3
      ir_branch_bv haddrZ
      · exfalso; exact hmaNe (by simpa [beq_iff_eq] using haddrZ)
      -- Open addrOwn via haddr
      ir_open_inv (haddr (by simp [hsmAddr])) as ⟨dqS, dqR, sName, rName, sDev, rDev, hserEq⟩
      -- Reclaim ab 0 + 48..71 into 24 uninit bytes for serialize_addresses
      ir_alloca_split (ab 0 + 64#64), [8, 24]
      ir_alloca_reclaim (ab 0 + 48#64), 24, [8, 8, 8]
      ir_blk signalMsgVerifyMac_ir_4
      ir_call (serializeAddressesSpec m (ab 0 + 48#64) senderAddrPtr recipientAddrPtr
        dqS dqR sName rName sDev rDev pa1 sa1)
      swap
      · exact ⟨rfl, rfl, rfl, hab48_24, hpa1_36, hsa1_36⟩
      have hctxLog : ctx ⊢ ctx ∗ ptsToU64 ((verifyMacCallees F m).symAddr 6) .discarded 0#64 :=
        Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (AtomSep.sepConj_mono_right ctx hlog)
      have hwand : (ProtocolAddressOwn m.Block senderAddrPtr dqS sName sDev ∗
          ProtocolAddressOwn m.Block recipientAddrPtr dqR rName rDev ∗
          ((ProtocolAddressOwn m.Block senderAddrPtr dqS sName sDev ∗
            ProtocolAddressOwn m.Block recipientAddrPtr dqR rName rDev) -∗ addrOwn)) ⊢ addrOwn :=
        Entails.trans (by sep_perm)
          (sepImp_mp (ProtocolAddressOwn m.Block senderAddrPtr dqS sName sDev ∗
            ProtocolAddressOwn m.Block recipientAddrPtr dqR rName rDev) addrOwn)
      rw [hserEq] at finish_b23 ⊢
      cases hserVal : serializeProtocolAddresses uuidTryParse sName sDev rName rDev with
      | none =>
        rw [hserVal] at finish_b23
        dsimp only [SerializeAddressesPost]
        ir_exists serTail16; ir_pure_left ⟨_, hserTail16⟩
        ir_steps; ir_branch_bv hserNone
        · -- b15 -> b17 -> b23 (MAX_LOG_LEVEL_FILTER = 0)
          ir_sep_apply hctxLog
          ir_blk signalMsgVerifyMac_ir_15
          ir_branch_bv hlogLs
          · ir_blk signalMsgVerifyMac_ir_17
            ir_sep_rw [show ptsTo (ab 0 + 56#64) .full serTail16 ⊢ |==> ptsToUninit (ab 0 + 56#64) 16 by
              exact ptsTo_demote_eq _ _ hserTail16]
            ir_alloca_reclaim (ab 0), 160, [8, 8, 32, 8, 16, 24, 64]
            have hpBox : (ptsToU64 (smPtr + 88#64) dqSm msgAddrPtr ∗
                ptsToU64 (smPtr + 96#64) dqSm (BitVec.ofNat 64 msgAddrs.length) ∗
                if msgAddrs.length = 0 then emp else ptsTo msgAddrPtr dqSm msgAddrs ∗
                  if dqSm = .full then m.Block msgAddrPtr msgAddrs.length else emp) ⊢
                OptBoxSliceOwn m.Block (smPtr + 88#64) dqSm (some msgAddrs) := by
              unfold OptBoxSliceOwn
              simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                pack_boxSlice m.Block (smPtr + 88#64) msgAddrPtr dqSm msgAddrs hmaHdr hma63 hmaNe hmaBnd
            exact IRReaches.conseq (by sep_rw [hpBox, hwand]; sep_cancel)
              (finish_b23 false pa1 sa1 hpa1_post hsa1_post (by
                simp [SignalMessage.verifyMacWithAddresses, hvMac_eq, hmacTrue,
                  hsmAddr, addressCheckPasses]))
          · exfalso; simp at hlogLs
        · exfalso; simp [vecNoneNicheWord] at hserNone
      | some expAddrs =>
        rw [hserVal] at finish_b23
        dsimp only [SerializeAddressesPost]
        ir_exists expBufPtr; ir_pure_left ⟨_, hexp36, hexpNe, hexpBnd⟩
        let pa2 := pa1 - mallocPhysCost 36; let sa2 := sa1 - mallocSlotsCost 36
        have hpa2_post : physAvail - verifyMacPhysNeed ≤ pa2 := by
          unfold pa2 pa1 computeMacPhysAfter verifyMacPhysNeed; omega
        have hsa2_post : slotsAvail - verifyMacSlotsNeed ≤ sa2 := by
          unfold sa2 sa1 computeMacSlotsAfter verifyMacSlotsNeed; omega
        have finish_exp : ∀ (ok : Bool),
            ok = (msgAddrs == expAddrs) →
            IRReaches signalMsgVerifyMacIR (verifyMacCallees F m) ab
              (fun rv => abiCallPostSret specCtx vargs 0 rv ∗ (ptsToUninit (ab 0) 160 ∗ emp)) 22
              [.i64 expBufPtr, .i64 36#64]
              (ptsToU64 sretPtr .full resultOkNeg2Word ∗
               ptsToU8 (sretPtr + 8#64) .full (if ok then 1#8 else 0#8) ∗
               ptsTo (sretPtr + 9#64) .full tail39 ∗
               ptsToUninit (ab 0) 160 ∗
               ptsTo expBufPtr .full expAddrs ∗ m.Block expBufPtr 36 ∗
               OptBoxSliceOwn m.Block (smPtr + 88#64) dqSm (some msgAddrs) ∗
               RustVecU8Own m.Block smPtr dqSm sm.pqRatchet ∗
               ptsToU64 (smPtr + 24#64) dqSm ctBufPtr ∗
               ptsToU64 (smPtr + 32#64) dqSm (BitVec.ofNat 64 sm.ciphertext.length) ∗
               (if sm.ciphertext.length = 0 then emp else ptsTo ctBufPtr dqSm sm.ciphertext ∗
                 if dqSm = .full then m.Block ctBufPtr sm.ciphertext.length else emp) ∗
               ptsToU64 (smPtr + 40#64) dqSm serBufPtr ∗
               ptsToU64 (smPtr + 48#64) dqSm (BitVec.ofNat 64 sm.serialized.length) ∗
               ptsTo serBufPtr dqSm content ∗ ptsTo macPtr dqSm theirMac ∗
               (if dqSm = .full then m.Block serBufPtr sm.serialized.length else emp) ∗
               PublicKeyAt (smPtr + 56#64) dqSm sm.senderRatchetKey ∗
               ptsToU32 (smPtr + 104#64) dqSm sm.counter ∗ ptsToU32 (smPtr + 108#64) dqSm sm.previousCounter ∗
               ptsToU8 (smPtr + 112#64) dqSm sm.messageVersion ∗ ptsTo (smPtr + 113#64) dqSm smPad ∗
               ProtocolAddressOwn m.Block senderAddrPtr dqS sName sDev ∗
               ProtocolAddressOwn m.Block recipientAddrPtr dqR rName rDev ∗
               ((ProtocolAddressOwn m.Block senderAddrPtr dqS sName sDev ∗
                 ProtocolAddressOwn m.Block recipientAddrPtr dqR rName rDev) -∗ addrOwn) ∗
               IdentityKeyAt senderIkPtr dqSik senderIk ∗ IdentityKeyAt receiverIkPtr dqRik receiverIk ∗
               ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ m.Heap pa2 sa2 ∗ ctx)
              (tailPost := abiCallPostSret specCtx vargs 0) := fun ok hok => by
          ir_sep_rw [ptsTo_demote_eq expBufPtr expAddrs hexp36]
          ir_blk signalMsgVerifyMac_ir_22
          ir_call (freeNoRefundSpec m.Heap m.Block expBufPtr 36 pa2 sa2 m.freeStackNeed)
          ir_steps
          dsimp only [specCtx, baseSpec, signalMessageVerifyMacSpec]
          rw [hsmAddr, hserEq, hserVal]
          exact IRReaches.conseq (by sep_rw [hwand]; sep_perm)
            (finish_b23 ok pa2 sa2 hpa2_post hsa2_post (by
              simp [SignalMessage.verifyMacWithAddresses, hvMac_eq, hmacTrue,
                hsmAddr, addressCheckPasses, hok]))
        dsimp only [specCtx, baseSpec, signalMessageVerifyMacSpec] at finish_exp
        rw [hsmAddr, hserEq, hserVal] at finish_exp
        -- After b4: check vecNoneNicheWord (36 != -1)
        ir_steps; ir_branch_bv hserNone
        · exfalso; simp at hserNone
        ir_blk signalMsgVerifyMac_ir_5
        ir_branch_bv hlenNe
        · -- msgAddrs.length ≠ 36 -> b18 -> b19 -> b21 -> b22
          have hne_len : msgAddrs.length ≠ expAddrs.length := by
            intro heq; simp [heq, hexp36] at hlenNe
          have hbeq_false : (msgAddrs == expAddrs) = false :=
            beq_eq_false_iff_ne.mpr fun h => hne_len (congrArg List.length h)
          ir_blk signalMsgVerifyMac_ir_18
          ir_call subtleBlackBoxU8Spec with bb18; ir_pure_left hbb18; subst hbb18
          ir_steps; ir_branch_bv h18nz
          · exfalso; simp at h18nz
          ir_sep_apply hctxLog
          ir_blk signalMsgVerifyMac_ir_19
          ir_branch_bv h19cc
          · ir_blk signalMsgVerifyMac_ir_21
            ir_branch_bv h21z
            · exfalso; simp at h21z
            ir_alloca_reclaim (ab 0), 160, [8, 8, 32, 8, 8, 8, 24, 64]
            have hpBox : (ptsToU64 (smPtr + 88#64) dqSm msgAddrPtr ∗
                ptsToU64 (smPtr + 96#64) dqSm (BitVec.ofNat 64 msgAddrs.length) ∗
                if msgAddrs.length = 0 then emp else ptsTo msgAddrPtr dqSm msgAddrs ∗
                  if dqSm = .full then m.Block msgAddrPtr msgAddrs.length else emp) ⊢
                OptBoxSliceOwn m.Block (smPtr + 88#64) dqSm (some msgAddrs) := by
              unfold OptBoxSliceOwn
              simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                pack_boxSlice m.Block (smPtr + 88#64) msgAddrPtr dqSm msgAddrs hmaHdr hma63 hmaNe hmaBnd
            exact IRReaches.conseq (by sep_rw [hpBox]; sep_cancel) (finish_exp false hbeq_false.symm)
          · exfalso; simp at h19cc
        · -- msgAddrs.length = 36 -> b6 -> b7 -> b8 loop -> b9 -> b10/b19 -> b22
          have hmsgLen36 : msgAddrs.length = 36 := by
            rw [bne_eq_false_iff_eq] at hlenNe
            have := congrArg BitVec.toNat hlenNe.symm
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : msgAddrs.length < 2 ^ 64)] at this
            simpa using this
          have hmsgNe0 : msgAddrs.length ≠ 0 := by omega
          simp only [hmsgNe0, ↓reduceIte]
          ir_blk signalMsgVerifyMac_ir_6
          ir_branch_bv hlenZ
          · exfalso; simp at hlenZ
          ir_blk signalMsgVerifyMac_ir_7
          rw [show (36#64 : BitVec 64) = BitVec.ofNat 64 expAddrs.length by rw [hexp36],
              show BitVec.zeroExtend 64 1#32 = (if true then 1#64 else 0#64) from rfl]
          refine IRReaches.conseq (by sep_perm)
            (ct_eq_loop_b8 F m ab _ _ dqSm
              sretPtr (BitVec.ofNat 64 expAddrs.length) expBufPtr expAddrs msgAddrs expBufPtr msgAddrPtr true _
              (by intro h; simp [h] at hexp36) (by omega) (by omega) ?_)
          ir_blk signalMsgVerifyMac_ir_9
          ir_call subtleBlackBoxU8Spec with bb9; ir_pure_left hbb9; subst hbb9
          ir_steps
          have hsym : (expAddrs == msgAddrs) = (msgAddrs == expAddrs) := list_beq_symm expAddrs msgAddrs
          rw [Bool.true_and, hsym]
          ir_branch_bv h9z
          · -- equal = false -> b19 -> b21 -> b22
            have heqF : (msgAddrs == expAddrs) = false := by
              cases h : (msgAddrs == expAddrs) <;> simp [h] at h9z ⊢
            ir_sep_apply hctxLog
            ir_blk signalMsgVerifyMac_ir_19
            ir_branch_bv h19cc
            · ir_blk signalMsgVerifyMac_ir_21
              ir_branch_bv h21z
              · exfalso; simp [hexp36] at h21z
              ir_alloca_reclaim (ab 0), 160, [8, 8, 32, 8, 8, 8, 24, 64]
              have hpBox : (ptsToU64 (smPtr + 88#64) dqSm msgAddrPtr ∗
                  ptsToU64 (smPtr + 96#64) dqSm (BitVec.ofNat 64 msgAddrs.length) ∗
                  ptsTo msgAddrPtr dqSm msgAddrs ∗
                  if dqSm = .full then m.Block msgAddrPtr msgAddrs.length else emp) ⊢
                  OptBoxSliceOwn m.Block (smPtr + 88#64) dqSm (some msgAddrs) := by
                unfold OptBoxSliceOwn
                have h1 := pack_boxSlice m.Block (smPtr + 88#64) msgAddrPtr dqSm msgAddrs hmaHdr hma63 hmaNe hmaBnd
                simp only [hmsgNe0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at h1
                exact h1
              rw [show BitVec.ofNat 64 expAddrs.length = 36#64 by rw [hexp36]]
              exact IRReaches.conseq (by sep_rw [hpBox]; sep_cancel) (finish_exp false heqF.symm)
            · exfalso; simp at h19cc
          · -- equal = true -> b10 -> b22
            have heqT : (msgAddrs == expAddrs) = true := by
              cases h : (msgAddrs == expAddrs) <;> simp [h] at h9z ⊢
            ir_blk signalMsgVerifyMac_ir_10
            ir_branch_bv h10nz
            · ir_alloca_reclaim (ab 0), 160, [8, 8, 32, 8, 8, 8, 24, 64]
              have hpBox : (ptsToU64 (smPtr + 88#64) dqSm msgAddrPtr ∗
                  ptsToU64 (smPtr + 96#64) dqSm (BitVec.ofNat 64 msgAddrs.length) ∗
                  ptsTo msgAddrPtr dqSm msgAddrs ∗
                  if dqSm = .full then m.Block msgAddrPtr msgAddrs.length else emp) ⊢
                  OptBoxSliceOwn m.Block (smPtr + 88#64) dqSm (some msgAddrs) := by
                unfold OptBoxSliceOwn
                have h1 := pack_boxSlice m.Block (smPtr + 88#64) msgAddrPtr dqSm msgAddrs hmaHdr hma63 hmaNe hmaBnd
                simp only [hmsgNe0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at h1
                exact h1
              rw [show BitVec.ofNat 64 expAddrs.length = 36#64 by rw [hexp36]]
              exact IRReaches.conseq (by sep_rw [hpBox]; sep_perm) (finish_exp true heqT.symm)
            · exfalso; simp [hexp36] at h10nz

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
