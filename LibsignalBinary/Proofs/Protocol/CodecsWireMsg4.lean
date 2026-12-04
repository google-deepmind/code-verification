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
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg4Aux
public import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit

/-!
# `SignalMessage::verify_mac_with_addresses` (`Protocol.CodecsWireMsg4`)

Proves `0-sorry` layout-generic `AbiCallOk` contracts `signal_message_verify_mac_atom_ok`,
`signal_message_verify_mac_sym_ok`, and `signal_message_verify_mac_valid_sym_ok` for `P040`
(`SignalMessage::verify_mac_with_addresses`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option linter.unusedTactic false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg4

export LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a (
  verifyMacAtom signalMessageVerifyMacSym verifyMacPhysNeed verifyMacSlotsNeed verifyMacStackNeed)
export LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a (
  signalMessageVerifyMacSpec signalMessageVerifyMacSpec_frameX16 signalMessageVerifyMacSpec_frameX30)

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches
  CalleeSavedPreserved CodeAtomLoaded StackBelow emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64
  ptsToUninit ptsTo_append ptsToUninit_add sepConj_mono_right
  sepExists sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  sepImp_intro sepImp_mp)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memsetUninitSpec)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalAead (addressCheckPasses)
open CryptoGames.LibsignalSession (ShaCompress IdentityKey SignalMessage computeMac)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCoreCtx
  ProtocolCryptoCtx ProtocolCodecsCtx maxLogLevelFilterSym subtleBlackBoxHpkeSym sha256CompressSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word
  RustBoxSliceOwn OptBoxSliceOwn RustVecU8Own PublicKeyAt IdentityKeyAt ProtocolAddressOwn
  ResultNeg2AnyErrOwn SignalMessageOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (sha256CompressBlocksCallSpec)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (subtleBlackBoxU8Spec
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (reaches_bupd_frame Simd8Eq simd8_init simd_ch)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 (serializeProtocolAddresses
  SerializeAddressesPost serializeAddressesSpec_frameX16 serializeAddressesSpec_frameX30
  serialize_addresses_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 (computeMacPhysAfter computeMacSlotsAfter
  computeMacSpec_frameX16 computeMacSpec_frameX30 compute_mac_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a (reaches_mat_uninit verify_mac_8bytes_from_070_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg4Aux (
  with_regs demote_u64_tail pack_boxSlice pack_optBoxSlice_none
  verify_mac_epilogue_from_34c_ok savedRegs288 verify_mac_some_expAddrs_from_174_ok)

attribute [local simp]
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
  serializeAddressesSpec_frameX16 serializeAddressesSpec_frameX30
  computeMacSpec_frameX16 computeMacSpec_frameX30

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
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
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
      (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) :
    AbiCallOk onExit (pl.atomAddr verifyMacAtom.id) ctx
      (signalMessageVerifyMacSpec F m sretPtr smPtr senderAddrPtr recipientAddrPtr
        senderIkPtr receiverIkPtr macKeyPtr dqSm dqSik dqRik dqMac
        sm addrOwn serializedAddrs senderIk receiverIk macKey physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded verifyMacAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have v60 := hpl.no_veneers verifyMacAtom.id 0x60
  have v170 := hpl.no_veneers verifyMacAtom.id 0x170
  have hlog_align' : (pl.symAddr "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER").toNat % 8 = 0 := hlog_align
  have hlog_bnd' : (pl.symAddr "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER").toNat + 8 ≤ 2 ^ 64 := hlog_bnd
  have hlog_pts : ctx ⊢ ptsTo (pl.symAddr "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER") .discarded (leBytes64 0#64) := hlog
  apply AbiCallOk.of_exact_stack; intro rb hsp
  have hsp_lt := rb.sp.isLt; have hsimd := simd8_init rb
  dsimp only [signalMessageVerifyMacSpec]
  sym_open_inv as ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6,
    hsretAl, hsret48, hkeyNw, hserGe8, hserMax, hphys, hslots⟩
  subst hx8 hx0 hx1 hx2 hx3 hx4 hx5
  sep_rw [show SignalMessageOwn m.Block rb.x0 dqSm sm sm.addresses ⊢ _ by unfold SignalMessageOwn; exact Entails.rfl]
  sym_open_inv as ⟨smPad, hsm120, hsmPad7⟩
  sep_rw [show RustBoxSliceOwn m.Block (rb.x0 + 0x18#64) dqSm sm.ciphertext ⊢ _ by unfold RustBoxSliceOwn; exact Entails.rfl,
    show RustBoxSliceOwn m.Block (rb.x0 + 0x28#64) dqSm sm.serialized ⊢ _ by unfold RustBoxSliceOwn; exact Entails.rfl]
  sym_open_inv as ⟨serBufPtr, ctBufPtr, hserHdr, hser63, hserNe, hserBnd, hctHdr, hct63, hctNe, hctBnd⟩
  have hserNeZero : sm.serialized.length ≠ 0 := by omega
  simp only [hserNeZero, ↓reduceIte]
  set contentLen := sm.serialized.length - 8
  set content := sm.serialized.take contentLen; set theirMac := sm.serialized.drop contentLen
  set macPtr := serBufPtr + BitVec.ofNat 64 contentLen
  have hcLen : content.length = contentLen := List.length_take_of_le (by omega)
  have htLen : theirMac.length = 8 := by simp [theirMac, contentLen]; omega
  have hmacBnd : macPtr.toNat + 8 ≤ 2 ^ 64 := by
    dsimp only [macPtr]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : contentLen < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : serBufPtr.toNat + contentLen < 2 ^ 64)]; omega
  have hserSplit : ptsTo serBufPtr dqSm sm.serialized = (ptsTo serBufPtr dqSm content ∗ ptsTo macPtr dqSm theirMac) := by
    conv_lhs => rw [← List.take_append_drop contentLen sm.serialized]
    rw [ptsTo_append (by change content.length + theirMac.length ≤ 2 ^ 64; omega), hcLen]
  sep_rw [hserSplit]; have h288_need : 288 ≤ verifyMacStackNeed m := Nat.le_add_right 288 _
  sym_stack_alloc 288; have h288 : 288 ≤ rb.sp.toNat := by omega
  have hsp16 : (rb.sp - 288#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h288)]; change (rb.sp.toNat - 288) % 16 = 0; omega
  let sp := rb.sp - 288#64; let cap := verifyMacStackNeed m - 288
  have hcap16 : 16 ≤ cap := by unfold cap verifyMacStackNeed; simp only [Nat.max_def]; repeat (split <;> try omega)
  stack_frame split (rb.sp - 288#64) [8, 16, 8, 16, 32, 48, 64, 16, 16, 16, 16, 16, 16]
  sym_block to 0x030; sym_branch hlo8
  · exfalso; rw [decide_eq_true_iff, BitVec.lt_def] at hlo8; simp [BitVec.toNat_ofNat] at hlo8; omega
  · sym_block to 0x060
    have hsub8 : BitVec.ofNat 64 sm.serialized.length - 8#64 = BitVec.ofNat 64 content.length := by
      apply BitVec.eq_of_toNat_eq; simp [hcLen, contentLen, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [hx6, hsub8]
    have hcmac := compute_mac_atom_ok F m ((rb.sp - 288#64) + 80#64) rb.x3 rb.x4 rb.x5 serBufPtr
      dqSik dqRik dqMac dqSm senderIk receiverIk macKey content physAvail slotsAvail
      hpl rt hcore hcrypto hcodecs hrt hm hsha256 hmemcpy hmemset
    have hpure_cm : ((rb.sp - 288#64) + 80#64).toNat + 48 ≤ 2 ^ 64 ∧
        serBufPtr.toNat + content.length ≤ 2 ^ 64 ∧ content.length < 2 ^ 58 ∧
        2 * mallocPhysCost 33 ≤ physAvail ∧ 2 * mallocSlotsCost 33 ≤ slotsAvail := by
      unfold verifyMacPhysNeed at hphys; unfold verifyMacSlotsNeed at hslots
      refine ⟨by bv_omega, by rw [hcLen]; omega, by rw [hcLen]; omega, by omega, by omega⟩
    have hcm_cap : 496 + Nat.max 4640 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed) ≤ cap := by
      unfold cap verifyMacStackNeed; simp only [Nat.max_def]; repeat (split <;> try omega)
    sym_call hcmac; have hsimd := simd_ch hcs hsimd; sym_block to 0x06c; sym_branch
    · let myMac := computeMac F senderIk receiverIk macKey content
      have hmyLen : myMac.length = 8 := by
        simp only [myMac, computeMac, CryptoGames.HMAC.hmacSha256Trunc8, List.length_take,
          LibsignalBinary.Proofs.Protocol.CryptoHmacInit.hmacWith_length]; decide
      let pa1 := computeMacPhysAfter physAvail; let sa1 := computeMacSlotsAfter slotsAvail
      have hpa1_36 : mallocPhysCost 36 ≤ pa1 := by unfold pa1 computeMacPhysAfter; unfold verifyMacPhysNeed at hphys; omega
      have hsa1_36 : mallocSlotsCost 36 ≤ sa1 := by unfold sa1 computeMacSlotsAfter; unfold verifyMacSlotsNeed at hslots; omega
      have hpa1_post : physAvail - verifyMacPhysNeed ≤ pa1 := by unfold pa1 computeMacPhysAfter verifyMacPhysNeed; omega
      have hsa1_post : slotsAvail - verifyMacSlotsNeed ≤ sa1 := by unfold sa1 computeMacSlotsAfter verifyMacSlotsNeed; omega
      rw [ptsToUninit_add (addr := rb.x8) (m := 8) (n := 40) (by decide),
          ptsToUninit_add (addr := rb.x8 + 8#64) (m := 1) (n := 39) (by decide)]
      refine reaches_mat_uninit (rb.x8 + 9#64) 39 (by sep_cancel; exact Entails.rfl) fun tail39 htail39 => ?_
      stack_frame split ((rb.sp - 288#64) + 96#64) [8, 24]
      let smBase : SepProp :=
        RustVecU8Own m.Block rb.x0 dqSm sm.pqRatchet ∗ ptsToU64 (rb.x0 + 24#64) dqSm ctBufPtr ∗
        ptsToU64 ((rb.x0 + 24#64) + 8#64) dqSm (BitVec.ofNat 64 sm.ciphertext.length) ∗
        (if sm.ciphertext.length = 0 then emp else ptsTo ctBufPtr dqSm sm.ciphertext ∗
          if dqSm = .full then m.Block ctBufPtr sm.ciphertext.length else emp) ∗
        ptsToU64 (rb.x0 + 40#64) dqSm serBufPtr ∗
        ptsToU64 ((rb.x0 + 40#64) + 8#64) dqSm (BitVec.ofNat 64 sm.serialized.length) ∗
        ptsTo serBufPtr dqSm content ∗
        (if dqSm = .full then m.Block serBufPtr sm.serialized.length else emp) ∗
        PublicKeyAt (rb.x0 + 56#64) dqSm sm.senderRatchetKey ∗
        ptsToU32 (rb.x0 + 104#64) dqSm sm.counter ∗ ptsToU32 (rb.x0 + 108#64) dqSm sm.previousCounter ∗
        ptsToU8 (rb.x0 + 112#64) dqSm sm.messageVersion ∗ ptsTo (rb.x0 + 113#64) dqSm smPad
      have hsmPack : ∀ (a : Option (List (BitVec 8))),
          (smBase ∗ OptBoxSliceOwn m.Block (rb.x0 + 88#64) dqSm a ∗ ptsTo macPtr dqSm theirMac) ⊢
          SignalMessageOwn m.Block rb.x0 dqSm sm a := fun a => by
        have hpCt := pack_boxSlice m.Block (rb.x0 + 24#64) ctBufPtr dqSm sm.ciphertext hctHdr hct63 hctNe hctBnd
        have hpSer := pack_boxSlice m.Block (rb.x0 + 40#64) serBufPtr dqSm sm.serialized hserHdr hser63 hserNe hserBnd
        simp only [hserNeZero, ↓reduceIte] at hpSer
        dsimp only [smBase, SignalMessageOwn, ptsToU64]; sep_rw [← hserSplit, hpCt, hpSer]; sep_cancel
        refine Entails.trans ?_ (sepExists_intro _ smPad)
        refine pure_sepConj_intro_left ⟨hsm120, hsmPad7⟩ ?_; sep_cancel
      let R70 : SepProp :=
        ptsToUninit (rb.sp - 288#64) 8 ∗ ptsTo ((rb.sp - 288#64) + 32#64) .full (leBytes64 rb.x1 ++ leBytes64 rb.x2) ∗
        ptsToUninit ((rb.sp - 288#64) + 48#64) 32 ∗ ptsToU64 ((rb.sp - 288#64) + 80#64) .full resultOkNeg2Word ∗
        ptsToUninit ((rb.sp - 288#64) + 96#64) 8 ∗ ptsToUninit ((rb.sp - 288#64) + 104#64) 24 ∗
        ptsToUninit ((rb.sp - 288#64) + 128#64) 64 ∗ savedRegs288 (rb.sp - 288#64) rb ∗
        ptsToUninit rb.x8 8 ∗ ptsToUninit (rb.x8 + 8#64) 1 ∗ ptsTo (rb.x8 + 9#64) .full tail39 ∗
        smBase ∗ OptBoxSliceOwn m.Block (rb.x0 + 88#64) dqSm sm.addresses ∗
        addrOwn ∗ IdentityKeyAt rb.x3 dqSik senderIk ∗ IdentityKeyAt rb.x4 dqRik receiverIk ∗
        ptsTo rb.x5 dqMac (keyToBytes32 macKey) ∗ m.Heap pa1 sa1
      refine CryptoHmacInit.bind_reaches_frame' (pl.atomAddr verifyMacAtom.id + 0x150#64) emp
        (∃ₛ r150 : MachineRegs,
          ⌜r150.sp = sp ∧ r150.x29 = sp + 192#64 ∧
            r150.x20 = rb.x0 ∧ r150.x21 = rb.x2 ∧ r150.x22 = rb.x1 ∧
            r150.x0 = (if myMac == theirMac then 1#64 else 0#64) ∧ Simd8Eq r150 rb⌝ ∗
          ctx ∗ regsOwn r150 ∗ StackBelow sp cap ∗
          ptsToUninit (sp + 8#64) 16 ∗ ptsToU64 (sp + 24#64) .full rb.x8 ∗
          ptsTo (sp + 88#64) .full myMac ∗ ptsTo macPtr dqSm theirMac ∗ R70)
        (Carbon.emp_sepConj _).symm
        (by refine with_regs ?_; intro r70
            refine Reaches.mono_pre (by dsimp only [R70, savedRegs288, smBase, sp, cap, verifyMacStackNeed]; sep_perm)
              (Reaches.mono_post (fun _ => sepConj_mono_right _ (Carbon.sepExists_mono fun _ => by
                dsimp only [sp]; sep_perm))
                (verify_mac_8bytes_from_070_ok dqSm serBufPtr macPtr contentLen cap myMac theirMac R70 rb r70
                  hpl hcodecs hbb hsp h288 hcap16 hmyLen htLen rfl hmacBnd
                  rfl rfl rfl rfl rfl rfl (by dsimp only [r70]; rw [hcLen]) rfl hsimd))) ?_
      dsimp only [R70, savedRegs288, sp]
      refine Reaches.conseq (Entails.of_eq (Carbon.sepConj_emp _)) (fun _ => Entails.rfl) ?_
      refine Reaches.exists_left fun r150 => ?_
      refine Reaches.pure_left fun ⟨h150_sp, h150_fp, h150_20, h150_21, h150_22, h150_0, hsimd150⟩ => ?_
      have hr150 : r150 = { r150 with
          sp := rb.sp - 288#64, x29 := (rb.sp - 288#64) + 192#64, x20 := rb.x0, x21 := rb.x2,
          x22 := rb.x1, x0 := (if myMac == theirMac then 1#64 else 0#64) } := by
        cases r150; dsimp only at h150_sp h150_fp h150_20 h150_21 h150_22 h150_0; rw [h150_sp, h150_fp, h150_20, h150_21, h150_22, h150_0]
      conv in (regsOwn r150) => rw [hr150]
      let restPost (a : Option (List (BitVec 8))) : SepProp :=
        SignalMessageOwn m.Block rb.x0 dqSm sm a ∗ addrOwn ∗
        IdentityKeyAt rb.x3 dqSik senderIk ∗ IdentityKeyAt rb.x4 dqRik receiverIk ∗
        ptsTo rb.x5 dqMac (keyToBytes32 macKey)
      have monoPost {pc : BitVec 64} {P : SepProp} {okB : Bool} {a : Option (List (BitVec 8))}
          (hr : Reaches onExit pc P (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
            ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (verifyMacStackNeed m) ∗
            (∃ₛ pa' sa' : Nat,
              ⌜physAvail - verifyMacPhysNeed ≤ pa' ∧ slotsAvail - verifyMacSlotsNeed ≤ sa'⌝ ∗
              ResultNeg2AnyErrOwn m.Block 1 (fun p d (b : Bool) => ptsToU8 p d (if b then 1#8 else 0#8))
                rb.x8 .full (if okB then some true else some false) ∗ restPost a ∗ m.Heap pa' sa'))) :
          Reaches onExit pc P (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
            ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (verifyMacStackNeed m) ∗
            (∃ₛ pa' sa' : Nat,
              ⌜physAvail - verifyMacPhysNeed ≤ pa' ∧ slotsAvail - verifyMacSlotsNeed ≤ sa'⌝ ∗
              ResultNeg2AnyErrOwn m.Block 1 (fun p d (b : Bool) => ptsToU8 p d (if b then 1#8 else 0#8))
                rb.x8 .full (if okB then some true else some false) ∗
              SignalMessageOwn m.Block rb.x0 dqSm sm a ∗ addrOwn ∗
              IdentityKeyAt rb.x3 dqSik senderIk ∗ IdentityKeyAt rb.x4 dqRik receiverIk ∗
              ptsTo rb.x5 dqMac (keyToBytes32 macKey) ∗ m.Heap pa' sa')) :=
        Reaches.mono_post (fun _ => sepConj_mono_right _ (Carbon.sepExists_mono fun _ =>
          sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (Carbon.sepExists_mono fun _ => Carbon.sepExists_mono fun _ =>
              sepConj_mono_right _ (sepConj_mono_right _ (by dsimp only [restPost]; sep_perm))))))) hr
      have hvMac_eq : sm.verifyMac F senderIk receiverIk macKey = (myMac == theirMac) := rfl
      cases hmacEq : (myMac == theirMac)
      · have hok_false : sm.verifyMacWithAddresses F serializedAddrs senderIk receiverIk macKey = false := by
          simp [SignalMessage.verifyMacWithAddresses, hvMac_eq, hmacEq]
        rw [hok_false]
        refine reaches_bupd_frame (demote_u64_tail ((rb.sp - 288#64) + 80#64) resultOkNeg2Word myMac 16
          (by rw [hmyLen])) (by sep_perm) ?_
        sep_rw [Entails.of_eq (show (ptsToUninit ((rb.sp - 288#64) + 80#64) 16 ∗ ptsToUninit ((rb.sp - 288#64) + 96#64) 8) =
              ptsToUninit ((rb.sp - 288#64) + 80#64) 24 by
            rw [ptsToUninit_add (m := 16) (n := 8) (by decide), Carbon.atomAddr_add_off_add (rb.sp - 288#64) 80 16])]
        dsimp only [ptsToU64]; sym_block to 0x154; sym_branch; sym_block to 0x34c
        rw [show (18446744073709551614#64 : BitVec 64) = resultOkNeg2Word from rfl,
            show BitVec.truncate 8 0#64 = 0#8 from rfl]
        refine with_regs ?_; intro r34c
        refine Reaches.mono_pre ?_ (monoPost
          (verify_mac_epilogue_from_34c_ok m false pa1 sa1 physAvail slotsAvail tail39
            (restPost sm.addresses) rb r34c hcode hsp h288 hsret48 htail39 hpa1_post hsa1_post rfl hsimd150))
        dsimp only [restPost, ptsToU64, cap]; sep_rw [hsmPack sm.addresses]; sep_perm
      · sym_block to 0x154; sym_branch
        cases hsmAddr : sm.addresses with
        | none =>
          have hok_true : sm.verifyMacWithAddresses F serializedAddrs senderIk receiverIk macKey = true := by
            simp [SignalMessage.verifyMacWithAddresses, hvMac_eq, hmacEq, hsmAddr, addressCheckPasses]
          rw [hok_true]; dsimp only [OptBoxSliceOwn]
          sym_open_inv as ⟨addrTail, haddrHdr16, haddrTail8⟩
          refine reaches_bupd_frame (demote_u64_tail ((rb.sp - 288#64) + 80#64) resultOkNeg2Word myMac 16
            (by rw [hmyLen])) (by sep_perm) ?_
          sep_rw [Entails.of_eq (show (ptsToUninit ((rb.sp - 288#64) + 80#64) 16 ∗ ptsToUninit ((rb.sp - 288#64) + 96#64) 8) =
                ptsToUninit ((rb.sp - 288#64) + 80#64) 24 by
              rw [ptsToUninit_add (m := 16) (n := 8) (by decide), Carbon.atomAddr_add_off_add (rb.sp - 288#64) 80 16])]
          dsimp only [ptsToU64]; sym_block to 0x160; sym_branch; sym_block to 0x34c
          rw [show (18446744073709551614#64 : BitVec 64) = resultOkNeg2Word from rfl,
              show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 from rfl]
          refine with_regs ?_; intro r34c
          refine Reaches.mono_pre ?_ (monoPost
            (verify_mac_epilogue_from_34c_ok m true pa1 sa1 physAvail slotsAvail tail39
              (restPost none) rb r34c hcode hsp h288 hsret48 htail39 hpa1_post hsa1_post rfl hsimd150))
          dsimp only [restPost, ptsToU64, cap]
          sep_rw [pack_optBoxSlice_none m.Block (rb.x0 + 88#64) dqSm addrTail haddrHdr16 haddrTail8, hsmPack none]
          sep_perm
        | some msgAddrs =>
          have hsmSome : sm.addresses ≠ none := by simp [hsmAddr]
          dsimp only [OptBoxSliceOwn, RustBoxSliceOwn]
          sym_open_inv as ⟨msgAddrPtr, hmaHdr, hma63, hmaNe, hmaBnd⟩
          sep_rw [haddr hsmSome]
          sym_open_inv as ⟨dqS, dqR, sName, rName, sDev, rDev, hserAddrsEq⟩
          refine reaches_bupd_frame (demote_u64_tail ((rb.sp - 288#64) + 80#64) resultOkNeg2Word myMac 16
            (by rw [hmyLen])) (by sep_perm) ?_
          sep_rw [Entails.of_eq (show (ptsToUninit ((rb.sp - 288#64) + 80#64) 16 ∗ ptsToUninit ((rb.sp - 288#64) + 96#64) 8) =
                ptsToUninit ((rb.sp - 288#64) + 80#64) 24 by
              rw [ptsToUninit_add (m := 16) (n := 8) (by decide), Carbon.atomAddr_add_off_add (rb.sp - 288#64) 80 16])]
          let addrWand : SepProp :=
            (ProtocolAddressOwn m.Block rb.x1 dqS sName sDev ∗
              ProtocolAddressOwn m.Block rb.x2 dqR rName rDev) -∗ addrOwn
          have haddrPack : (ProtocolAddressOwn m.Block rb.x1 dqS sName sDev ∗
              ProtocolAddressOwn m.Block rb.x2 dqR rName rDev ∗ addrWand) ⊢ addrOwn :=
            Entails.trans (by dsimp only [addrWand]; sep_perm)
              (sepImp_mp
                (ProtocolAddressOwn m.Block rb.x1 dqS sName sDev ∗
                  ProtocolAddressOwn m.Block rb.x2 dqR rName rDev)
                addrOwn)
          let frameRest : SepProp :=
            smBase ∗ ptsTo macPtr dqSm theirMac ∗
            ProtocolAddressOwn m.Block rb.x1 dqS sName sDev ∗
            ProtocolAddressOwn m.Block rb.x2 dqR rName rDev ∗ addrWand ∗
            IdentityKeyAt rb.x3 dqSik senderIk ∗ IdentityKeyAt rb.x4 dqRik receiverIk ∗
            ptsTo rb.x5 dqMac (keyToBytes32 macKey)
          have hpackFrame : (OptBoxSliceOwn m.Block (rb.x0 + 88#64) dqSm (some msgAddrs) ∗ frameRest) ⊢
              restPost (some msgAddrs) := by
            dsimp only [frameRest, restPost]; sep_rw [hsmPack (some msgAddrs), haddrPack]; sep_perm
          sym_block to 0x160; sym_branch hcbzMa
          · exfalso; simp [hmaNe] at hcbzMa
          · sym_block to 0x170
            have hserCall := serialize_addresses_atom_ok m ((rb.sp - 288#64) + 80#64)
              rb.x1 rb.x2 dqS dqR sName rName sDev rDev pa1 sa1 hpl rt wire hcore hcodecs hrt hm
            have hser_cap : 128 + Nat.max 1104 m.mallocStackNeed ≤ cap := by
              unfold cap verifyMacStackNeed; simp only [Nat.max_def]; repeat (split <;> try omega)
            have hser_pure : ((rb.sp - 288#64) + 80#64).toNat + 24 ≤ 2 ^ 64 ∧
                mallocPhysCost 36 ≤ pa1 ∧ mallocSlotsCost 36 ≤ sa1 := ⟨by bv_omega, hpa1_36, hsa1_36⟩
            sym_call hserCall; have hsimd := simd_ch hcs hsimd150
            rw [← hserAddrsEq]
            cases hserVal : serializedAddrs with
            | none =>
              have hok_false : sm.verifyMacWithAddresses F none senderIk receiverIk macKey = false := by
                simp [SignalMessage.verifyMacWithAddresses, hvMac_eq, hmacEq, hsmAddr, addressCheckPasses]
              rw [hok_false]; dsimp only [SerializeAddressesPost]
              sym_open_inv as ⟨serTail16, _, hserTail16⟩
              sym_block to 0x17c; sym_branch
              refine reaches_bupd_frame (demote_u64_tail ((rb.sp - 288#64) + 80#64)
                vecNoneNicheWord serTail16 24 (by rw [hserTail16])) (by sep_perm) ?_
              sym_step; apply Carbon.Reaches.with_ctx_ptsTo_discarded hlog_pts
              sym_step; apply Carbon.Reaches.drop_discarded_after_regs
              sym_block to 0x22c; sym_branch; sym_block to 0x34c
              rw [show (18446744073709551614#64 : BitVec 64) = resultOkNeg2Word from rfl,
                  show BitVec.truncate 8 0#64 = 0#8 from rfl]
              refine with_regs ?_; intro r34c
              refine Reaches.mono_pre ?_ (monoPost
                (verify_mac_epilogue_from_34c_ok m false pa1 sa1 physAvail slotsAvail tail39
                  (restPost (some msgAddrs)) rb r34c hcode hsp h288 hsret48 htail39 hpa1_post hsa1_post rfl hsimd))
              have hpBox : (ptsTo (rb.x0 + 88#64) dqSm (leBytes64 msgAddrPtr) ∗
                  ptsTo ((rb.x0 + 88#64) + 8#64) dqSm (leBytes64 (BitVec.ofNat 64 msgAddrs.length)) ∗
                  if msgAddrs.length = 0 then emp else ptsTo msgAddrPtr dqSm msgAddrs ∗
                    if dqSm = .full then m.Block msgAddrPtr msgAddrs.length else emp) ⊢
                  OptBoxSliceOwn m.Block (rb.x0 + 88#64) dqSm (some msgAddrs) :=
                pack_boxSlice m.Block (rb.x0 + 88#64) msgAddrPtr dqSm msgAddrs hmaHdr hma63 hmaNe hmaBnd
              have hpf : (OptBoxSliceOwn m.Block (rb.x0 + 88#64) dqSm (some msgAddrs) ∗
                  smBase ∗ ptsTo macPtr dqSm theirMac ∗
                  ProtocolAddressOwn m.Block rb.x1 dqS sName sDev ∗
                  ProtocolAddressOwn m.Block rb.x2 dqR rName rDev ∗ addrWand ∗
                  IdentityKeyAt rb.x3 dqSik senderIk ∗ IdentityKeyAt rb.x4 dqRik receiverIk ∗
                  ptsTo rb.x5 dqMac (keyToBytes32 macKey)) ⊢ restPost (some msgAddrs) := hpackFrame
              dsimp only [ptsToU64, cap]; sep_rw [hpBox, hpf]; sep_perm
            | some expAddrs =>
              have hvAddr_eq : sm.verifyMacWithAddresses F (some expAddrs) senderIk receiverIk macKey =
                  (msgAddrs == expAddrs) := by
                simp [SignalMessage.verifyMacWithAddresses, hvMac_eq, hmacEq, hsmAddr, addressCheckPasses]
              rw [hvAddr_eq]; dsimp only [SerializeAddressesPost]
              sym_open_inv as ⟨bufPtr, _, hexp36, hbufNe, hbufBnd⟩
              let pa2 := pa1 - mallocPhysCost 36; let sa2 := sa1 - mallocSlotsCost 36
              have hpa2_post : physAvail - verifyMacPhysNeed ≤ pa2 := by
                unfold pa2 pa1 computeMacPhysAfter verifyMacPhysNeed; omega
              have hsa2_post : slotsAvail - verifyMacSlotsNeed ≤ sa2 := by
                unfold sa2 sa1 computeMacSlotsAfter verifyMacSlotsNeed; omega
              refine with_regs ?_; intro r174
              refine Reaches.mono_pre (by dsimp only [frameRest, savedRegs288, ptsToU64, cap]; sep_perm) (monoPost
                (verify_mac_some_expAddrs_from_174_ok m dqSm msgAddrPtr bufPtr msgAddrs expAddrs
                  tail39 pa2 sa2 physAvail slotsAvail frameRest (restPost (some msgAddrs)) rb r174
                  hpl hcode hrt hm hbb hlog_align' hlog_bnd' hlog_pts hsp h288 hsret48 htail39
                  hmaHdr hma63 hmaNe hmaBnd hexp36 hbufNe hbufBnd hpa2_post hsa2_post hpackFrame
                  rfl rfl rfl rfl rfl hsimd))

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
    hcodecs hlog hrt hm hbb hsha256 hmemcpy hmemset hlog_align hlog_bnd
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
    rw [Carbon.emp_sepConj, heq]
    refine Entails.trans ?_ (sepExists_intro _ dqS); refine Entails.trans ?_ (sepExists_intro _ dqR)
    refine Entails.trans ?_ (sepExists_intro _ sName); refine Entails.trans ?_ (sepExists_intro _ rName)
    refine Entails.trans ?_ (sepExists_intro _ sDev); refine Entails.trans ?_ (sepExists_intro _ rDev)
    exact pure_sepConj_intro_left hser (by sep_cancel)
  exact Entails.trans (Entails.of_eq (Carbon.sepConj_emp _).symm)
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
        sm addrOwn serializedAddrs senderIk receiverIk macKey physAvail slotsAvail) := by
  dsimp only [signalMessageVerifyMacSym]; rw [hpl.sym_41]
  refine signal_message_verify_mac_core_ok F m sretPtr smPtr senderAddrPtr recipientAddrPtr
    senderIkPtr receiverIkPtr macKeyPtr dqSm dqSik dqRik dqMac sm addrOwn serializedAddrs
    senderIk receiverIk macKey physAvail slotsAvail (fun hsm => ?_) hpl rt wire hcore hcrypto
    hcodecs hlog hrt hm hbb hsha256 hmemcpy hmemset hlog_align hlog_bnd
  rcases haddr hsm with ⟨dqS, dqR, sName, rName, sDev, rDev, hser, heq⟩
  conv_lhs => rw [heq]
  refine Entails.trans ?_ (sepExists_intro _ dqS); refine Entails.trans ?_ (sepExists_intro _ dqR)
  refine Entails.trans ?_ (sepExists_intro _ sName); refine Entails.trans ?_ (sepExists_intro _ rName)
  refine Entails.trans ?_ (sepExists_intro _ sDev); refine Entails.trans ?_ (sepExists_intro _ rDev)
  refine pure_sepConj_intro_left hser ?_
  have hw : emp ⊢ ((ProtocolAddressOwn m.Block senderAddrPtr dqS sName sDev ∗
      ProtocolAddressOwn m.Block recipientAddrPtr dqR rName rDev) -∗ addrOwn) := by
    refine sepImp_intro ?_
    rw [Carbon.emp_sepConj, heq]; sep_cancel
  exact Entails.trans (Entails.of_eq (Carbon.sepConj_emp _).symm)
    (Entails.trans (sepConj_mono_right _ hw) (by sep_cancel))

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg4
