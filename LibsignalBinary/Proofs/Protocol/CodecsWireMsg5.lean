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
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5b
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5e
import LibsignalBinary.Specifications.LibsignalSignalMessage

/-!
# `SignalMessage::new` Top-Level Contract (`P032`, `Protocol.CodecsWireMsg5`)

Proves the `0-sorry` layout-generic `AbiCallOk` contracts `signal_message_new_atom_ok` and
`signal_message_new_sym_ok` for `P032` (`SignalMessage::new`), composing
`CodecsWireMsg5e.sm_new_alloc_inputs_ok` (`+0x054..+0x100`), dual
`proto::wire::SignalMessage::encoded_len` sizing (`+0x100..+0x1bc`),
`CodecsWireMsg5b.encode_wire_signal_message_ok` (`+0x1bc..+0x3dc`), and
`CodecsWireMsg5d.sm_new_tail_from_3dc_ok` (`+0x3dc..+0x628`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option linter.unusedTactic false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg5

export LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c (smNewStackNeed)
export LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d (smNewSlotsNeed)

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs AbiCallOk Reaches
  CodeAtomLoaded StackBelow regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_add sepConj_assoc
  sepExists_intro pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memsetUninitSpec
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ShaCompress PublicKey IdentityKey SignalMessage
  versionByte serializeContent)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalTripleRatchetRepr (UuidParser uuidTryParse)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx
  rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCoreCtx
  ProtocolCryptoCtx ProtocolCodecsCtx sha256CompressSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord PublicKeyAt IdentityKeyAt
  ProtocolAddressOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (sha256CompressBlocksCallSpec)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (reaches_bupd_frame ptsTo_demote_eq
  bind_reaches_frame' simd8_init simd_ch)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (VecU8CapOwn ProtocolProstPrimitives)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (OptWireVecSlotAt OptU32WordAt
  ProtoWireSignalMessageHdr ProtoWireSignalMessageAt protoWireSignalMessageEncodedLen
  wireSignalMessageEncodedLenSpec_frameX16 wireSignalMessageEncodedLenSpec_frameX30
  wire_signal_message_encoded_len_ctx_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 (serializeProtocolAddresses OtrAddressesOwn)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (signalMessageNewAtom signalMessageNewSym
  protoWireSignalMessageEncodedLen_eq signalMessageNewPhysNeed signalMessageNewCallSpec)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5b (wire_to_smNewAddrSlotOwn
  encode_wire_signal_message_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c (reaches_contradict_false
  u64_pair_eq u32_pair_eq)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d (smNewAddrSlotOwn_to_16_8
  addrRaw24_to_optWire demote_optWireVecSlot demote_optU32Word smNewPaD smNewSaD
  sm_new_budgets_ok sm_new_tail_from_3dc_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5e (ValidOtrAddrOwn stackArgs_split
  wireEncodedLen_le mov_w_reg_eq version_strb_eq version_strb_eq2 adds_one_carry_false
  tbz_bit63_of_lt63 sm_new_alloc_inputs_ok)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  wireSignalMessageEncodedLenSpec_frameX16 wireSignalMessageEncodedLenSpec_frameX30

private class HasRegsOwn (S : SepProp) (r : outParam MachineRegs) : Prop where
private instance (r : MachineRegs) : HasRegsOwn (regsOwn r) r := ⟨⟩
private instance (priority := 100) {A B : SepProp} {r : MachineRegs} [HasRegsOwn A r] :
    HasRegsOwn (A ∗ B) r := ⟨⟩
private instance (priority := 50) {A B : SepProp} {r : MachineRegs} [HasRegsOwn B r] :
    HasRegsOwn (A ∗ B) r := ⟨⟩

private theorem with_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Q : SepProp} {r : MachineRegs} [HasRegsOwn Q r] {post : BitVec 64 → SepProp}
    (hk : let _ := r; Reaches onExit pc Q post) :
    Reaches onExit pc Q post := hk

private theorem serializeContent_len_eq (ver : BitVec 8) (srk : PublicKey)
    (counter prevCounter : BitVec 32) (ct pqMsg : List (BitVec 8))
    (serializedAddrs : Option (List (BitVec 8))) (hdr : ProtoWireSignalMessageHdr)
    (rkPtr ctTmpPtr pqTmpPtr addrBufPtr : BitVec 64)
    (hhdr : hdr =
      { ratchetKey := some ⟨33, rkPtr, 33⟩
        ciphertext := some ⟨ct.length, ctTmpPtr, ct.length⟩
        pqRatchet := if pqMsg.isEmpty then none else some ⟨pqMsg.length, pqTmpPtr, pqMsg.length⟩
        addresses := serializedAddrs.map fun _ => ⟨36, addrBufPtr, 36⟩
        counter := some counter
        previousCounter := some prevCounter })
    (haddr36 : ∀ bs, serializedAddrs = some bs → bs.length = 36) :
    (serializeContent protoSignalCodec ver srk counter prevCounter ct pqMsg serializedAddrs).length =
      1 + protoWireSignalMessageEncodedLen hdr := by
  have hp := protoWireSignalMessageEncodedLen_eq hdr
    { ratchetKey := some srk.serialize, counter := some counter, previousCounter := some prevCounter,
      ciphertext := some ct, pqRatchet := if pqMsg.isEmpty then none else some pqMsg,
      addresses := serializedAddrs }
    (by subst hhdr; simp [PublicKey.serialize]) (by subst hhdr; rfl) (by subst hhdr; rfl)
    (by subst hhdr; rfl) (by subst hhdr; dsimp only; cases pqMsg <;> rfl)
    (by subst hhdr; dsimp only; cases h : serializedAddrs with
        | none => rfl | some bs => simp [haddr36 bs h])
  unfold serializeContent; simp [hp]; omega

private theorem sp_bnd {sp off : BitVec 64} {sz : Nat}
    (h : sp.toNat + 416 ≤ 2 ^ 64) (ho : off.toNat + sz ≤ 416) :
    (sp + off).toNat + sz ≤ 2 ^ 64 := by bv_omega

private theorem version_strb_eq3 (ver : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64) |||
        BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ver <<< 4)))) = versionByte ver := by
  revert ver; decide

private theorem not_7ff_lt {n : Nat} (h : n ≤ 9223372036854775806) :
    ¬ (0x7ffffffffffffffe#64 < BitVec.ofNat 64 n) := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt (by omega)]; omega

attribute [local irreducible]
  SignalMessage.new serializeContent protoSignalCodec signalMessageNewPhysNeed

/-! ## 1. Top-Level `P032` `SignalMessage::new` Contracts (`0-sorry`) -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem signal_message_new_core_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (wire : ProtocolExtWire onExit pl ctx m)
    (prost : ProtocolProstPrimitives onExit pl ctx m)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
      sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (ver : BitVec 8) (macKey : BitVec 256)
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail : Nat)
    (haddr : ValidOtrAddrOwn m.Block uuidTryParse localAddrOptPtr remoteAddrPtr serializedAddrs addrOwn)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr signalMessageNewAtom.id) ctx
      (signalMessageNewCallSpec F m.Heap m.Block macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr
        ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
        ver macKey addrOwn
        serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk
        physAvail slotsAvail (signalMessageNewPhysNeed ct.length pqMsg.length)
        smNewSlotsNeed (smNewStackNeed m)) := by
  have hcode : ctx ⊢ CodeAtomLoaded signalMessageNewAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have v13c := hpl.no_veneers signalMessageNewAtom.id 0x13c
  have v16c := hpl.no_veneers signalMessageNewAtom.id 0x16c
  have v17c := hpl.no_veneers signalMessageNewAtom.id 0x17c
  have v1a8 := hpl.no_veneers signalMessageNewAtom.id 0x1a8
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  apply AbiCallOk.of_exact_stack; intro rb hsp
  have hsp_lt := rb.sp.isLt; have hmax58 : MAX_MALLOC_REQ < 2 ^ 58 := by decide
  dsimp only [signalMessageNewCallSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8,
    hsp48, hmacNw, hctNw, hpqNw, hsretAlign, hsret120, hmaxReq, hphys, hslots⟩
  subst hx8
  have hrb : rb = { rb with
      x0 := ver.zeroExtend 64, x1 := macKeyPtr, x2 := 32#64,
      x3 := localAddrOptPtr, x4 := remoteAddrPtr, x5 := srkPtr } := by
    cases rb; subst hx0 hx1 hx2 hx3 hx4 hx5; rfl
  conv in (regsOwn rb) => rw [hrb]
  have h416_need : 416 ≤ smNewStackNeed m := by unfold smNewStackNeed; omega
  sym_stack_alloc 416
  have h416 : 416 ≤ rb.sp.toNat := by omega
  have hsp_end : (rb.sp - 416#64).toNat + 416 ≤ 2 ^ 64 := by bv_omega
  have hsp16 : (rb.sp - 416#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h416)]
    change (rb.sp.toNat - 416) % 16 = 0; omega
  have hrem64 : 64 ≤ smNewStackNeed m - 416 := by unfold smNewStackNeed; omega
  have halloc_stack : m.mallocStackNeed ≤ smNewStackNeed m - 416 := by
    unfold smNewStackNeed; simp only [Nat.max_def]; repeat (split <;> try omega)
  stack_frame split (rb.sp - 416#64)
    [8, 8, 8, 8, 8, 8, 8, 8, 16, 4, 4, 8, 8, 24, 16, 16, 16, 16, 8, 16, 8, 8, 8, 16, 8, 48, 8,
     16, 16, 16, 16, 16, 16]
  set stackArgsBytes :=
    leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 ct.length) ++
    leBytes64 localIkPtr ++ leBytes64 remoteIkPtr ++
    leBytes64 pqMsgPtr ++ leBytes64 (BitVec.ofNat 64 pqMsg.length)
  sep_rw [Entails.of_eq (stackArgs_split rb.sp ctPtr (BitVec.ofNat 64 ct.length)
    localIkPtr remoteIkPtr pqMsgPtr (BitVec.ofNat 64 pqMsg.length) hsp48)]
  sym_block to 0x054
  set sp := rb.sp - 416#64
  set stackRem := smNewStackNeed m - 416
  sep_rw [Entails.of_eq (stackArgs_split rb.sp ctPtr (BitVec.ofNat 64 ct.length)
            localIkPtr remoteIkPtr pqMsgPtr (BitVec.ofNat 64 pqMsg.length) hsp48).symm,
          Entails.of_eq (u64_pair_eq (sp + 48#64) localIkPtr remoteIkPtr (by dsimp only [sp]; bv_omega)),
          Entails.of_eq (u64_pair_eq (sp + 64#64) macKeyPtr 32#64 (by dsimp only [sp]; bv_omega)).symm]
  rw [show (sp + 64#64) + 8#64 = sp + 72#64 by rw [BitVec.add_assoc]; rfl]
  set content := serializeContent protoSignalCodec ver srk counter prevCounter ct pqMsg serializedAddrs
  set cap := content.length + 8
  have hcap_def : cap = content.length + 8 := rfl
  let savedRegs : SepProp :=
    ptsTo (sp + 320#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
    ptsTo (sp + 336#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
    ptsTo (sp + 352#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
    ptsTo (sp + 368#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
    ptsTo (sp + 384#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
    ptsTo (sp + 400#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)
  let F0 : SepProp :=
    ptsToUninit rb.x8 120 ∗ ptsTo rb.sp .full stackArgsBytes ∗
    ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
    IdentityKeyAt localIkPtr dqLik localIk ∗ IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
    ptsToUninit sp 8 ∗ ptsToUninit (sp + 8#64) 8 ∗ ptsToUninit (sp + 24#64) 8 ∗
    ptsToUninit (sp + 32#64) 8 ∗ ptsToUninit (sp + 40#64) 8 ∗
    ptsTo (sp + 48#64) .full (leBytes64 localIkPtr ++ leBytes64 remoteIkPtr) ∗
    ptsToU64 (sp + 64#64) .full macKeyPtr ∗ ptsToU64 (sp + 72#64) .full 32#64 ∗
    ptsToUninit (sp + 80#64) 4 ∗ ptsToU32 (sp + 84#64) .full (ver.zeroExtend 32) ∗
    ptsToUninit (sp + 96#64) 8 ∗
    ptsToUninit (sp + 128#64) 16 ∗ ptsToUninit (sp + 144#64) 16 ∗ ptsToUninit (sp + 160#64) 16 ∗
    ptsToUninit (sp + 176#64) 16 ∗ ptsToUninit (sp + 192#64) 8 ∗ ptsToUninit (sp + 200#64) 16 ∗
    ptsToUninit (sp + 216#64) 8 ∗ ptsToUninit (sp + 224#64) 8 ∗ ptsToUninit (sp + 232#64) 8 ∗
    ptsToUninit (sp + 240#64) 16 ∗ ptsToUninit (sp + 256#64) 8 ∗ ptsToUninit (sp + 264#64) 48 ∗
    ptsToUninit (sp + 312#64) 8 ∗ savedRegs
  apply with_regs; intro r54
  refine bind_reaches_frame' (pl.atomAddr signalMessageNewAtom.id + 0x100#64) F0 _
    (by dsimp only [F0, savedRegs, ptsToU32, ptsToU64, r54, sp, stackRem]; sep_perm)
    (sm_new_alloc_inputs_ok m wire localAddrOptPtr remoteAddrPtr srkPtr ctPtr pqMsgPtr
      dqSrk dqCt dqPq addrOwn serializedAddrs srk counter prevCounter ct pqMsg
      physAvail slotsAvail rb r54 haddr
      hpl rt hcore hcodecs hrt hm hmemcpy h416 hsp16 hctNw hpqNw hmaxReq hphys hslots
      rfl rfl rfl rfl rfl rfl (mov_w_reg_eq hx7) (mov_w_reg_eq hx6) rfl rfl rfl (simd8_init rb))
    ?_
  iterate 5 (refine Reaches.conseq (Entails.of_eq (Carbon.sepExists_sepConj_left _ _)) (fun _ => Entails.rfl) ?_
             refine Reaches.exists_left fun _ => ?_)
  rename_i r100 rkPtr ctTmpPtr pqTmpPtr addrBufPtr
  rw [sepConj_assoc]
  refine Reaches.pure_left fun ⟨h3_sp, h3_fp, h3_9, h3_19, h3_20, h3_21, h3_22, h3_23,
    h3_24, h3_25, h3_26, h3_27, h3_28, hsimd3,
    hrkNe, hrkBnd, hctTmpNe, hctTmpBnd, hpqTmpNe, hpqTmpBnd, haddr36⟩ => ?_
  dsimp only [F0]
  rw [show rb.sp - 416#64 = sp from rfl, show smNewStackNeed m - 416 = stackRem from rfl]
  have hrem64' : 64 ≤ stackRem := hrem64
  have halloc_stack' : m.mallocStackNeed ≤ stackRem := halloc_stack
  have hr100 : r100 = { r100 with
      sp := sp, x29 := sp + 320#64,
      x9 := if pqMsg.isEmpty then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length,
      x19 := BitVec.ofNat 64 ct.length, x20 := srkPtr, x21 := 33#64,
      x22 := prevCounter.zeroExtend 64, x23 := counter.zeroExtend 64,
      x24 := rb.x8, x25 := pqTmpPtr, x26 := ctTmpPtr,
      x27 := BitVec.ofNat 64 pqMsg.length, x28 := rkPtr } := by
    cases r100
    subst h3_sp h3_fp h3_9 h3_19 h3_20 h3_21 h3_22 h3_23 h3_24 h3_25 h3_26 h3_27 h3_28; rfl
  conv in (regsOwn r100) => rw [hr100]
  sep_rw [smNewAddrSlotOwn_to_16_8 (sp + 104#64) addrBufPtr serializedAddrs]
  sym_open_inv as ⟨b16, b8, hb16, hb8, hraw24⟩
  rw [show (sp + 104#64) + 16#64 = sp + 120#64 by rw [BitVec.add_assoc]; rfl]
  sym_block to 0x13c
  try rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  try rw [Carbon.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  try rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#32 from rfl]
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 104#64) b16 hb16) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 120#64) b8 hb8) (by sep_perm) ?_
  sep_rw [Entails.of_eq (show (ptsToUninit (sp + 104#64) 16 ∗ ptsToUninit (sp + 120#64) 8) =
      ptsToUninit (sp + 104#64) 24 by
    rw [ptsToUninit_add (addr := sp + 104#64) (m := 16) (n := 8) (by decide),
        show (sp + 104#64) + 16#64 = sp + 120#64 by bv_omega])]
  let hdr : ProtoWireSignalMessageHdr :=
    { ratchetKey := some ⟨33, rkPtr, 33⟩
      ciphertext := some ⟨ct.length, ctTmpPtr, ct.length⟩
      pqRatchet := if pqMsg.isEmpty then none else some ⟨pqMsg.length, pqTmpPtr, pqMsg.length⟩
      addresses := serializedAddrs.map fun _ => ⟨36, addrBufPtr, 36⟩
      counter := some counter
      previousCounter := some prevCounter }
  have hlt33 : 33 < 2 ^ 63 :=
    Nat.lt_trans (by decide : 33 < 2 ^ 6) (Nat.pow_lt_pow_right (by decide) (by decide))
  have hpackHdr :
      (ptsTo (sp + 128#64) .full (leBytes64 33#64 ++ leBytes64 rkPtr) ∗
        ptsTo (sp + 144#64) .full (leBytes64 33#64 ++ leBytes64 (BitVec.ofNat 64 ct.length)) ∗
        ptsTo (sp + 160#64) .full (leBytes64 ctTmpPtr ++ leBytes64 (BitVec.ofNat 64 ct.length)) ∗
        ptsTo (sp + 176#64) .full
          (leBytes64 (if pqMsg.isEmpty then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length) ++
            leBytes64 pqTmpPtr) ∗
        ptsTo (sp + 192#64) .full (leBytes64 (BitVec.ofNat 64 pqMsg.length)) ∗
        ptsTo (sp + 200#64) .full b16 ∗ ptsTo (sp + 216#64) .full b8 ∗
        ptsTo (sp + 224#64) .full (leBytes32 1#32 ++ leBytes32 counter) ∗
        ptsTo (sp + 232#64) .full (leBytes32 1#32 ++ leBytes32 prevCounter)) ⊢
      ProtoWireSignalMessageAt (sp + 128#64) .full hdr := by
    sep_rw [Entails.of_eq (u64_pair_eq (sp + 128#64) 33#64 rkPtr (sp_bnd hsp_end (by decide))).symm,
            Entails.of_eq (u64_pair_eq (sp + 144#64) 33#64 (BitVec.ofNat 64 ct.length)
              (sp_bnd hsp_end (by decide))).symm,
            Entails.of_eq (u64_pair_eq (sp + 160#64) ctTmpPtr (BitVec.ofNat 64 ct.length)
              (sp_bnd hsp_end (by decide))).symm,
            Entails.of_eq (u32_pair_eq (sp + 224#64) 1#32 counter (sp_bnd hsp_end (by decide))).symm,
            Entails.of_eq (u32_pair_eq (sp + 232#64) 1#32 prevCounter (sp_bnd hsp_end (by decide))).symm,
            show (ptsTo (sp + 200#64) .full b16 ∗ ptsTo (sp + 216#64) .full b8) ⊢ _ from
              (show (sp + 200#64) + 16#64 = sp + 216#64 by rw [BitVec.add_assoc]; rfl) ▸
                addrRaw24_to_optWire (sp + 200#64) addrBufPtr b16 b8 serializedAddrs
                  (sp_bnd hsp_end (by decide)) hb16 hb8 hraw24]
    have hpqSlot :
        (ptsTo (sp + 176#64) .full
            (leBytes64 (if pqMsg.isEmpty then vecNoneNicheWord else BitVec.ofNat 64 pqMsg.length) ++
              leBytes64 pqTmpPtr) ∗
          ptsTo (sp + 192#64) .full (leBytes64 (BitVec.ofNat 64 pqMsg.length))) ⊢
        OptWireVecSlotAt (sp + 176#64) .full hdr.pqRatchet := by
      dsimp only [hdr]
      cases hpqE : pqMsg.isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte, OptWireVecSlotAt]
        rw [← u64_pair_eq (sp + 176#64) (BitVec.ofNat 64 pqMsg.length) pqTmpPtr (sp_bnd hsp_end (by decide)),
            show sp + 192#64 = (sp + 176#64) + 16#64 by rw [BitVec.add_assoc]; rfl]
        exact pure_sepConj_intro_left ⟨sp_bnd hsp_end (by decide), by omega, by omega⟩
          (by dsimp only [ptsToU64]; sep_perm)
      · simp only [↓reduceIte, OptWireVecSlotAt]
        rw [ptsTo_append (by simp)]
        try rw [Carbon.Pure.leBytes64_length]
        rw [show (sp + 176#64) + 8#64 = sp + 184#64 by rw [BitVec.add_assoc]; rfl,
            show sp + 192#64 = (sp + 184#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
        sep_rw [Entails.of_eq (u64_pair_eq (sp + 184#64) pqTmpPtr (BitVec.ofNat 64 pqMsg.length)
          (sp_bnd hsp_end (by decide)))]
        refine Entails.trans ?_ (sepExists_intro _ (leBytes64 pqTmpPtr ++ leBytes64 (BitVec.ofNat 64 pqMsg.length)))
        refine pure_sepConj_intro_left ⟨sp_bnd hsp_end (by decide), by simp⟩ ?_
        dsimp only [ptsToU64]; sep_perm
    sep_rw [hpqSlot]
    dsimp only [ProtoWireSignalMessageAt, hdr, OptWireVecSlotAt, OptU32WordAt]
    rw [show (sp + 128#64) + 0x18#64 = sp + 152#64 by rw [BitVec.add_assoc]; rfl,
        show (sp + 128#64) + 0x30#64 = sp + 176#64 by rw [BitVec.add_assoc]; rfl,
        show (sp + 128#64) + 0x48#64 = sp + 200#64 by rw [BitVec.add_assoc]; rfl,
        show (sp + 128#64) + 0x60#64 = sp + 224#64 by rw [BitVec.add_assoc]; rfl,
        show (sp + 128#64) + 0x68#64 = sp + 232#64 by rw [BitVec.add_assoc]; rfl,
        show (sp + 144#64) + 8#64 = sp + 152#64 by rw [BitVec.add_assoc]; rfl,
        show (sp + 152#64) + 8#64 = sp + 160#64 by rw [BitVec.add_assoc]; rfl,
        show (sp + 152#64) + 16#64 = sp + 168#64 by rw [BitVec.add_assoc]; rfl]
    refine pure_sepConj_intro_left (sp_bnd hsp_end (by decide)) ?_
    have hrkSlot : (ptsToU64 (sp + 128#64) .full 33#64 ∗ ptsToU64 ((sp + 128#64) + 8#64) .full rkPtr ∗
          ptsToU64 (sp + 144#64) .full 33#64) ⊢
        ⌜(sp + 128#64).toNat + 24 ≤ 2 ^ 64 ∧ 33 < 2 ^ 63 ∧ 33 < 2 ^ 63⌝ ∗
        ptsToU64 (sp + 128#64) .full 33#64 ∗ ptsToU64 ((sp + 128#64) + 8#64) .full rkPtr ∗
        ptsToU64 ((sp + 128#64) + 16#64) .full 33#64 := by
      rw [show (sp + 128#64) + 16#64 = sp + 144#64 by rw [BitVec.add_assoc]; rfl]
      exact pure_sepConj_intro_left ⟨sp_bnd hsp_end (by decide), hlt33, hlt33⟩ Entails.rfl
    have hctSlot : (ptsToU64 (sp + 152#64) .full (BitVec.ofNat 64 ct.length) ∗
          ptsToU64 (sp + 160#64) .full ctTmpPtr ∗
          ptsToU64 ((sp + 160#64) + 8#64) .full (BitVec.ofNat 64 ct.length)) ⊢
        ⌜(sp + 152#64).toNat + 24 ≤ 2 ^ 64 ∧ ct.length < 2 ^ 63 ∧ ct.length < 2 ^ 63⌝ ∗
        ptsToU64 (sp + 152#64) .full (BitVec.ofNat 64 ct.length) ∗
        ptsToU64 (sp + 160#64) .full ctTmpPtr ∗
        ptsToU64 (sp + 168#64) .full (BitVec.ofNat 64 ct.length) := by
      rw [show (sp + 160#64) + 8#64 = sp + 168#64 by rw [BitVec.add_assoc]; rfl]
      exact pure_sepConj_intro_left ⟨sp_bnd hsp_end (by decide), by omega, by omega⟩ Entails.rfl
    have hcntSlot : (ptsToU32 (sp + 224#64) .full 1#32 ∗ ptsToU32 ((sp + 224#64) + 4#64) .full counter) ⊢
        ⌜(sp + 224#64).toNat + 8 ≤ 2 ^ 64⌝ ∗
        ptsToU32 (sp + 224#64) .full 1#32 ∗ ptsToU32 ((sp + 224#64) + 4#64) .full counter :=
      pure_sepConj_intro_left (sp_bnd hsp_end (by decide)) Entails.rfl
    have hprevSlot : (ptsToU32 (sp + 232#64) .full 1#32 ∗ ptsToU32 ((sp + 232#64) + 4#64) .full prevCounter) ⊢
        ⌜(sp + 232#64).toNat + 8 ≤ 2 ^ 64⌝ ∗
        ptsToU32 (sp + 232#64) .full 1#32 ∗ ptsToU32 ((sp + 232#64) + 4#64) .full prevCounter :=
      pure_sepConj_intro_left (sp_bnd hsp_end (by decide)) Entails.rfl
    sep_rw [hrkSlot, hctSlot, hcntSlot, hprevSlot]; sep_perm
  sep_rw [hpackHdr]
  let encLen := protoWireSignalMessageEncodedLen hdr
  have henc_eq : content.length = 1 + encLen :=
    serializeContent_len_eq ver srk counter prevCounter ct pqMsg serializedAddrs hdr
      rkPtr ctTmpPtr pqTmpPtr addrBufPtr rfl haddr36
  have henc_le : encLen ≤ ct.length + pqMsg.length + 135 :=
    wireEncodedLen_le hdr ct.length pqMsg.length rfl rfl
      (by dsimp only [hdr]; cases pqMsg <;> simp)
      (by dsimp only [hdr]; intro s hs; cases serializedAddrs <;> simp at hs; subst hs; rfl)
  have hcLenBound : content.length + 8 ≤ ct.length + pqMsg.length + 256 := by omega
  have hcap_eq_enc : cap = encLen + 9 := by omega
  rcases sm_new_budgets_ok ct.length pqMsg.length cap physAvail slotsAvail
      serializedAddrs.isSome (by omega) hphys hslots with
    ⟨_, _, _, _, _, _, _, _, hpcap, hscap, hpa_need, hsa_need, hpa_post, hsa_post⟩
  -- 1st call to `proto::wire::SignalMessage::encoded_len` (`+0x13c`)
  have hpure_enc1 : protoWireSignalMessageEncodedLen hdr < 2 ^ 64 := by change encLen < 2 ^ 64; omega
  sym_call (wire_signal_message_encoded_len_ctx_ok (sp + 128#64) .full hdr hcodecs)
  sym_open_inv as ⟨hx0_enc1⟩; change _ = BitVec.ofNat 64 encLen at hx0_enc1; rw [hx0_enc1]
  have hsimd := simd_ch hcs hsimd3
  sym_block to 0x144
  sym_branch hhs
  · exfalso; revert hhs; simp; omega
  sym_block to 0x150
  have hnot_lo : ¬ (BitVec.ofNat 64 encLen + 9#64 < BitVec.ofNat 64 encLen + 1#64) := by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.lt_def,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  sym_branch hlo
  · exfalso; exact hnot_lo (decide_eq_true_eq.mp hlo)
  · sym_block to 0x154
    rw [show BitVec.ofNat 64 encLen + 9#64 = BitVec.ofNat 64 cap by rw [← BitVec.ofNat_add, hcap_eq_enc]]
    sym_branch htbz
    · sym_block to 0x16c
      sep_rw [Entails.of_eq (u32_pair_eq (sp + 32#64) counter prevCounter (sp_bnd hsp_end (by decide))).symm]
      rw [show (sp + 32#64) + 4#64 = sp + 36#64 by rw [BitVec.add_assoc]; rfl]
      sym_call hshim; have hsimd := simd_ch hcs hsimd; sym_block to 0x17c
      let paD := smNewPaD ct.length pqMsg.length physAvail serializedAddrs.isSome
      let saD := smNewSaD ct.length pqMsg.length slotsAvail serializedAddrs.isSome
      have hcap_tn : (BitVec.ofNat 64 cap).toNat = cap := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hpure_alloc : 1 ≤ (BitVec.ofNat 64 cap).toNat ∧
          (BitVec.ofNat 64 cap).toNat ≤ MAX_MALLOC_REQ ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 cap).toNat ∧
          mallocPhysCost (BitVec.ofNat 64 cap).toNat ≤ paD ∧
          mallocSlotsCost (BitVec.ofNat 64 cap).toNat ≤ saD := by
        rw [hcap_tn]; exact ⟨by omega, by omega, by decide, by change 1 ≤ cap; omega, hpcap, hscap⟩
      sym_call (rust_alloc_in_runtime_ctx m paD saD hpl.runtime hrt hm)
      have hsimd := simd_ch hcs hsimd; sym_branch hoom
      · simp only [beq_iff_eq] at hoom; simp only [hoom, ne_eq, not_true_eq_false, false_and]
        exact reaches_contradict_false (by sep_cancel)
      · rw [hcap_tn]; sym_open_inv as ⟨houtNe, _, _, houtBnd⟩
        set outPtr := rb_ret.x0
        sep_rw [Entails.of_eq (show ptsToUninit outPtr cap =
            ptsToUninit outPtr 1 ∗ ptsToUninit (outPtr + 1#64) (cap - 1) by
          conv_lhs => rw [show cap = 1 + (cap - 1) by omega]
          exact ptsToUninit_add (addr := outPtr) (m := 1) (n := cap - 1) (by omega))]
        rw [show cap - 1 = cap - [versionByte ver].length by simp]
        dsimp only [ptsToU32]; sym_block to 0x1a8
        rw [version_strb_eq3 ver]
        have hvecPack :
            (ptsTo (sp + 240#64) .full (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 outPtr) ∗
              ptsTo (sp + 256#64) .full (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) ∗
              ptsTo outPtr .full [versionByte ver] ∗
              ptsToUninit (outPtr + 1#64) (cap - [versionByte ver].length)) ⊢
            VecU8CapOwn (sp + 240#64) outPtr cap [versionByte ver] := by
          rw [← u64_pair_eq (sp + 240#64) (BitVec.ofNat 64 cap) outPtr (sp_bnd hsp_end (by decide)),
              show sp + 256#64 = (sp + 240#64) + 16#64 by rw [BitVec.add_assoc]; rfl]
          unfold VecU8CapOwn; simp only [List.length_singleton, ptsToU64]
          exact pure_sepConj_intro_left ⟨sp_bnd hsp_end (by decide), by omega, by omega,
            by omega, houtNe, houtBnd⟩ (by sep_perm)
        sep_rw [hvecPack]
        -- 2nd call to `proto::wire::SignalMessage::encoded_len` (`+0x1a8`)
        sym_call (wire_signal_message_encoded_len_ctx_ok (sp + 128#64) .full hdr hcodecs)
        sym_open_inv as ⟨hx0_enc2⟩; change _ = BitVec.ofNat 64 encLen at hx0_enc2; rw [hx0_enc2]
        have hsimd := simd_ch hcs hsimd; sym_block to 0x1b4
        have hnot_hi := not_7ff_lt (n := encLen) (by omega)
        sym_branch hhi
        · exfalso; exact hnot_hi (decide_eq_true_eq.mp hhi)
        · sym_block to 0x1bc; try rw [Carbon.Pure.word32OfBytesLE_leBytes32]
          sep_rw [show ProtoWireSignalMessageAt (sp + 128#64) .full hdr ⊢ _ by
            dsimp only [ProtoWireSignalMessageAt, hdr]; exact Entails.rfl]
          sym_open_inv as ⟨_⟩
          rw [show (sp + 128#64) + 0x18#64 = sp + 152#64 by rw [BitVec.add_assoc]; rfl,
              show (sp + 128#64) + 0x30#64 = sp + 176#64 by rw [BitVec.add_assoc]; rfl,
              show (sp + 128#64) + 0x48#64 = sp + 200#64 by rw [BitVec.add_assoc]; rfl,
              show (sp + 128#64) + 0x60#64 = sp + 224#64 by rw [BitVec.add_assoc]; rfl,
              show (sp + 128#64) + 0x68#64 = sp + 232#64 by rw [BitVec.add_assoc]; rfl]
          refine reaches_bupd_frame (demote_optWireVecSlot (sp + 128#64) (some ⟨33, rkPtr, 33⟩)) (by sep_perm) ?_
          refine reaches_bupd_frame (demote_optWireVecSlot (sp + 152#64) (some ⟨ct.length, ctTmpPtr, ct.length⟩)) (by sep_perm) ?_
          refine reaches_bupd_frame (demote_optWireVecSlot (sp + 176#64)
            (if pqMsg.isEmpty then none else some ⟨pqMsg.length, pqTmpPtr, pqMsg.length⟩)) (by sep_perm) ?_
          refine reaches_bupd_frame (demote_optU32Word (sp + 224#64) counter) (by sep_perm) ?_
          refine reaches_bupd_frame (demote_optU32Word (sp + 232#64) prevCounter) (by sep_perm) ?_
          sep_rw [Entails.of_eq (show
              (ptsToUninit (sp + 104#64) 24 ∗ ptsToUninit (sp + 128#64) 24 ∗
                ptsToUninit (sp + 152#64) 24 ∗ ptsToUninit (sp + 176#64) 24) =
              ptsToUninit (sp + 104#64) 96 by
            rw [ptsToUninit_add (addr := sp + 104#64) (m := 24) (n := 72) (by decide),
                ptsToUninit_add (addr := (sp + 104#64) + 24#64) (m := 24) (n := 48) (by decide),
                ptsToUninit_add (addr := ((sp + 104#64) + 24#64) + 24#64) (m := 24) (n := 24) (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]; try sep_perm)]
          sep_rw [Entails.of_eq (show (ptsToUninit (sp + 224#64) 8 ∗ ptsToUninit (sp + 232#64) 8) =
              ptsToUninit (sp + 224#64) 16 by
            rw [ptsToUninit_add (addr := sp + 224#64) (m := 8) (n := 8) (by decide),
                show (sp + 224#64) + 8#64 = sp + 232#64 by rw [BitVec.add_assoc]; rfl])]
          let paEnc := paD - mallocPhysCost cap
          let saEnc := saD - mallocSlotsCost cap
          let Renc : SepProp :=
            ptsToUninit rb.x8 120 ∗ ptsTo rb.sp .full stackArgsBytes ∗
            ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
            PublicKeyAt srkPtr dqSrk srk ∗ ptsTo ctPtr dqCt ct ∗
            IdentityKeyAt localIkPtr dqLik localIk ∗ IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
            ptsTo pqMsgPtr dqPq pqMsg ∗
            addrOwn ∗
            m.Block outPtr cap ∗ m.Block rkPtr 33 ∗
            (if ct.length = 0 then emp else m.Block ctTmpPtr ct.length) ∗
            (if pqMsg.length = 0 then emp else m.Block pqTmpPtr pqMsg.length) ∗
            (if serializedAddrs.isSome then m.Block addrBufPtr 36 else emp) ∗
            ptsToUninit sp 8 ∗ ptsToU64 (sp + 16#64) .full ctPtr ∗
            ptsToU32 (sp + 36#64) .full prevCounter ∗ ptsToU64 (sp + 40#64) .full srkPtr ∗
            ptsTo (sp + 48#64) .full (leBytes64 localIkPtr ++ leBytes64 remoteIkPtr) ∗
            ptsToU64 (sp + 64#64) .full macKeyPtr ∗
            ptsToUninit (sp + 80#64) 4 ∗ ptsToU32 (sp + 84#64) .full (ver.zeroExtend 32) ∗
            ptsToU64 (sp + 88#64) .full pqMsgPtr ∗
            ptsToUninit (sp + 104#64) 96 ∗ ptsToUninit (sp + 224#64) 16 ∗
            ptsToUninit (sp + 264#64) 48 ∗ ptsToUninit (sp + 312#64) 8 ∗ savedRegs ∗
            m.Heap paEnc saEnc
          apply with_regs; intro r1bc
          refine Reaches.mono_pre ?_
            (bind_reaches_frame' (pl.atomAddr signalMessageNewAtom.id + 0x3dc#64) emp _ rfl
              (encode_wire_signal_message_ok m prost ver srk counter prevCounter ct pqMsg
                serializedAddrs outPtr rkPtr ctTmpPtr pqTmpPtr addrBufPtr cap stackRem Renc rb r1bc
                hpl hcodecs hmemcpy hsp16 hrem64 (by omega) (by change content.length ≤ cap; omega)
                hrkBnd hctTmpBnd hpqTmpBnd
                rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd)
              ?_)
          · dsimp only [Renc, savedRegs, ptsToU32, ptsToU64, r1bc, sp, stackRem, cap]
            cases serializedAddrs with
            | none =>
              have hw := wire_to_smNewAddrSlotOwn (rb.sp - 416#64 + 200#64) addrBufPtr none
              dsimp only [Option.map] at hw ⊢
              rw [Carbon.sepConj_emp] at hw
              (try simp only [Carbon.emp_sepConj]); (try simp only [Carbon.sepConj_emp])
              sep_rw [hw]; sep_perm
            | some bs =>
              have hw := wire_to_smNewAddrSlotOwn (rb.sp - 416#64 + 200#64) addrBufPtr (some bs)
              dsimp only [Option.map] at hw ⊢
              (try simp only [Carbon.emp_sepConj]); (try simp only [Carbon.sepConj_emp])
              sep_rw [hw]; sep_perm
          refine Reaches.conseq (Entails.of_eq (Carbon.sepConj_emp _)) (fun _ => Entails.rfl) ?_
          refine Reaches.exists_left fun r6 => ?_
          refine Reaches.pure_left fun ⟨h6_sp, h6_fp, h6_19, h6_20, h6_21, h6_22,
            h6_24, h6_25, h6_27, hsimd6⟩ => ?_
          have hctComb : (ptsTo ctTmpPtr .full ct ∗
                (if ct.length = 0 then emp else m.Block ctTmpPtr ct.length)) ⊢
              if ct.length = 0 then emp else ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length := by
            by_cases hc : ct.length = 0
            · rw [List.eq_nil_of_length_eq_zero hc]
              simp only [ptsTo_nil, List.length_nil, ↓reduceIte, Carbon.emp_sepConj]; exact Entails.rfl
            · simp only [hc, ↓reduceIte]; exact Entails.rfl
          have hpqComb : (ptsTo pqTmpPtr .full pqMsg ∗
                (if pqMsg.length = 0 then emp else m.Block pqTmpPtr pqMsg.length)) ⊢
              if pqMsg.length = 0 then emp else ptsTo pqTmpPtr .full pqMsg ∗ m.Block pqTmpPtr pqMsg.length := by
            by_cases hp : pqMsg.length = 0
            · rw [List.eq_nil_of_length_eq_zero hp]
              simp only [ptsTo_nil, List.length_nil, ↓reduceIte, Carbon.emp_sepConj]; exact Entails.rfl
            · simp only [hp, ↓reduceIte]; exact Entails.rfl
          dsimp only [Renc, savedRegs]
          sep_rw [hctComb, hpqComb]
          refine Reaches.mono_pre (by dsimp only [sp, stackRem, content, cap, ptsToU32, ptsToU64]; sep_frame)
            (sm_new_tail_from_3dc_ok F m ver macKey serializedAddrs srk counter prevCounter
              ct pqMsg localIk remoteIk srkPtr ctPtr localIkPtr remoteIkPtr macKeyPtr pqMsgPtr
              outPtr rkPtr ctTmpPtr pqTmpPtr addrBufPtr dqMac dqSrk dqCt dqLik dqRik dqPq
              paEnc saEnc physAvail slotsAvail
              addrOwn
              (ptsTo rb.sp .full stackArgsBytes) rb r6
              hpl rt hcore hcrypto hcodecs hrt hm hsha256 hmemcpy hmemset
              hsp h416 hsret120 hmacNw hctNw hpqNw hmaxReq hcLenBound
              hrkNe hctTmpNe hpqTmpNe hpa_need hsa_need hpa_post hsa_post
              h6_sp h6_fp h6_19 h6_20 h6_21 h6_22 h6_24 h6_25 h6_27 hsimd6)
    · exfalso
      have htb := Nat.testBit_lt_two_pow (x := cap) (i := 63) (by omega)
      try rw [tbz_bit63_of_lt63 (n := cap) (by omega)] at htbz
      try rw [htb] at htbz
      revert htbz; simp

/-- `P032`: `SignalMessage::new` satisfies `signalMessageNewCallSpec` (`0-sorry`). -/
theorem signal_message_new_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (wire : ProtocolExtWire onExit pl ctx m)
    (prost : ProtocolProstPrimitives onExit pl ctx m)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
      sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (ver : BitVec 8) (macKey : BitVec 256)
    (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr signalMessageNewAtom.id) ctx
      (signalMessageNewCallSpec F m.Heap m.Block macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr
        ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
        ver macKey (OtrAddressesOwn m.Block uuidTryParse localAddrOptPtr remoteAddrPtr serializedAddrs)
        serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk
        physAvail slotsAvail (signalMessageNewPhysNeed ct.length pqMsg.length)
        smNewSlotsNeed (smNewStackNeed m)) :=
  signal_message_new_core_atom_ok F m wire prost macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr
    ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
    ver macKey _ serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk
    physAvail slotsAvail (Or.inr (Or.inr rfl)) hpl rt hcore hcrypto hcodecs hrt hm
    hsha256 hmemcpy hmemset

/-- Symbol-addressed `P032` `SignalMessage::new` contract at `pl.symAddr signalMessageNewSym` (`0-sorry`). -/
theorem signal_message_new_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (wire : ProtocolExtWire onExit pl ctx m)
    (prost : ProtocolProstPrimitives onExit pl ctx m)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
      sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (ver : BitVec 8) (macKey : BitVec 256)
    (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr signalMessageNewSym) ctx
      (signalMessageNewCallSpec F m.Heap m.Block macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr
        ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
        ver macKey (OtrAddressesOwn m.Block uuidTryParse localAddrOptPtr remoteAddrPtr serializedAddrs)
        serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk
        physAvail slotsAvail (signalMessageNewPhysNeed ct.length pqMsg.length)
        smNewSlotsNeed (smNewStackNeed m)) := by
  rw [show pl.symAddr signalMessageNewSym = pl.atomAddr signalMessageNewAtom.id from hpl.sym_42]
  exact signal_message_new_atom_ok F m wire prost macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr
    ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
    ver macKey serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk
    physAvail slotsAvail hpl rt hcore hcrypto hcodecs hrt hm hsha256 hmemcpy hmemset

/-- Symbol-addressed `P032` `SignalMessage::new` contract preserving concrete `addrOwn` without
existential forgetting. -/
theorem signal_message_new_valid_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (wire : ProtocolExtWire onExit pl ctx m)
    (prost : ProtocolProstPrimitives onExit pl ctx m)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
      sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (ver : BitVec 8) (macKey : BitVec 256)
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail : Nat)
    (haddr : (localAddrOptPtr = 0#64 ∧ serializedAddrs = none ∧ addrOwn = emp) ∨
      (localAddrOptPtr ≠ 0#64 ∧
        ∃ (dqL dqR : Dfrac) (lName rName : List (BitVec 8)) (lDev rDev : BitVec 32),
          serializedAddrs = serializeProtocolAddresses uuidTryParse lName lDev rName rDev ∧
          addrOwn = (ProtocolAddressOwn m.Block localAddrOptPtr dqL lName lDev ∗
            ProtocolAddressOwn m.Block remoteAddrPtr dqR rName rDev)))
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr signalMessageNewSym) ctx
      (signalMessageNewCallSpec F m.Heap m.Block macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr
        ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
        ver macKey addrOwn
        serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk
        physAvail slotsAvail (signalMessageNewPhysNeed ct.length pqMsg.length)
        smNewSlotsNeed (smNewStackNeed m)) := by
  rw [show pl.symAddr signalMessageNewSym = pl.atomAddr signalMessageNewAtom.id from hpl.sym_42]
  exact signal_message_new_core_atom_ok F m wire prost macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr
    ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
    ver macKey addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk
    physAvail slotsAvail (Or.imp id Or.inl haddr) hpl rt hcore hcrypto hcodecs hrt hm
    hsha256 hmemcpy hmemset

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg5
