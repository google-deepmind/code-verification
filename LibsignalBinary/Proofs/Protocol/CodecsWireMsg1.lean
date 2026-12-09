/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.CoreKeysAddr
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit

/-!
# `SignalMessage::serialize_addresses` (`Protocol.CodecsWireMsg1`)

Proves the `0-sorry` layout-generic `AbiCallOk` contract `serialize_addresses_atom_ok` for `P053`
(`SignalMessage::serialize_addresses`) and defines `serializeProtocolAddresses` and `OtrAddressesOwn`
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option linter.unusedTactic false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches
  CodeAtomLoaded emp ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_nil ptsTo_append
  ptsToUninit_add sepConj_assoc sepExists sepExists_intro
  pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoVerification.LibsignalTripleRatchetRepr (UuidParser uuidTryParse serviceIdParse
  kindByte addrBytes)
open LibsignalBinary.Generated.Protocol (
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage19serialize_addressesAtom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCoreCtx ProtocolCodecsCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own
  ServiceIdAt ProtocolAddressOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.CoreKeysAddr (ServiceIdOptOwn
  serviceIdParseSpec_frameX16 serviceIdParseSpec_frameX30 service_id_parse_sym_ok)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (reaches_bupd_frame ptsTo_demote_eq ptsTo_merge_at)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  serviceIdParseSpec_frameX16 serviceIdParseSpec_frameX30

abbrev serializeAddressesAtom :=
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage19serialize_addressesAtom

/-! ## 1. Pure Address Serialization & `OtrAddressesOwn` -/

/-- Pure `SignalMessage::serialize_addresses(sender, recipient)` (`rfl`-identical to
`Cli.SpqrSendExtDeps.serializeProtocolAddresses`). -/
@[expose] def serializeProtocolAddresses (uuidParse : UuidParser)
    (senderName : List (BitVec 8)) (senderDev : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev : BitVec 32) : Option (List (BitVec 8)) := do
  let s ← serviceIdParse uuidParse senderName
  let r ← serviceIdParse uuidParse recipientName
  return addrBytes s (senderDev.truncate 8) ++ addrBytes r (recipientDev.truncate 8)

theorem serializeProtocolAddresses_some_length {uuidParse : UuidParser}
    {sName rName : List (BitVec 8)} {sDev rDev : BitVec 32} {bs : List (BitVec 8)}
    (h : serializeProtocolAddresses uuidParse sName sDev rName rDev = some bs) :
    bs.length = 36 := by
  unfold serializeProtocolAddresses at h
  cases hs : serviceIdParse uuidParse sName <;> simp [hs] at h
  cases hr : serviceIdParse uuidParse rName <;> simp [hr] at h
  subst h; simp [addrBytes]

/-- Canonical `Option<(&ProtocolAddress, &ProtocolAddress)>` ownership (`rfl`-identical to
`Cli.SpqrSendExtDeps.OtrAddressesOwn`). -/
@[expose] def OtrAddressesOwn (block : BitVec 64 → Nat → SepProp) (uuidParse : UuidParser)
    (localAddrOptPtr remoteAddrPtr : BitVec 64)
    (serializedAddrs : Option (List (BitVec 8))) : SepProp :=
  if localAddrOptPtr = 0#64 then
    ⌜serializedAddrs = none⌝
  else
    ∃ₛ dqL dqR : Dfrac, ∃ₛ lName rName : List (BitVec 8), ∃ₛ lDev rDev : BitVec 32,
      ⌜serializedAddrs = serializeProtocolAddresses uuidParse lName lDev rName rDev⌝ ∗
      ProtocolAddressOwn block localAddrOptPtr dqL lName lDev ∗
      ProtocolAddressOwn block remoteAddrPtr dqR rName rDev

/-- Exact postcondition of `SignalMessage::serialize_addresses`: either `none` (`0` heap cost,
`vecNoneNicheWord` at `sretPtr`) or `some bs` (`cap = len = 36` heap allocation). -/
@[expose] def SerializeAddressesPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64)
    (opt : Option (List (BitVec 8))) (physAvail slotsAvail : Nat) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ tail.length = 16⌝ ∗
      ptsToU64 sretPtr .full vecNoneNicheWord ∗
      ptsTo (sretPtr + 8#64) .full tail ∗
      m.Heap physAvail slotsAvail
  | some bs =>
    ∃ₛ bufPtr : BitVec 64,
      ⌜sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length = 36 ∧
        bufPtr ≠ 0#64 ∧ bufPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗
      ptsToU64 sretPtr .full 36#64 ∗
      ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
      ptsToU64 (sretPtr + 16#64) .full 36#64 ∗
      ptsTo bufPtr .full bs ∗
      m.Block bufPtr 36 ∗
      m.Heap (physAvail - mallocPhysCost 36) (slotsAvail - mallocSlotsCost 36)

/-- `AbiSpec` for `P053` `SignalMessage::serialize_addresses(sret @ x0, sender @ x1, recipient @ x2)`. -/
@[expose] def serializeAddressesSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr senderPtr recipientPtr : BitVec 64)
    (dqS dqR : Dfrac) (sName rName : List (BitVec 8)) (sDev rDev : BitVec 32)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 128 + Nat.max 1104 m.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = senderPtr ∧ rb.x2 = recipientPtr ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      mallocPhysCost 36 ≤ physAvail ∧ mallocSlotsCost 36 ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗
    ProtocolAddressOwn m.Block senderPtr dqS sName sDev ∗
    ProtocolAddressOwn m.Block recipientPtr dqR rName rDev ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ProtocolAddressOwn m.Block senderPtr dqS sName sDev ∗
    ProtocolAddressOwn m.Block recipientPtr dqR rName rDev ∗
    SerializeAddressesPost m sretPtr
      (serializeProtocolAddresses uuidTryParse sName sDev rName rDev) physAvail slotsAvail

#derive_abi_frames serializeAddressesSpec

/-! ## 2. `P053` `SignalMessage::serialize_addresses` (`0-sorry`) -/

private theorem reaches_mat_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ pad : List (BitVec 8), pad.length = len → Reaches onExit pc (ptsTo addr .full pad ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.materialize_uninit addr len hk)

private theorem kindByte_zext32_ne_two (b : Bool) : BitVec.zeroExtend 32 (kindByte b) ≠ 2#32 := by
  cases b <;> decide

private theorem zext64_trunc8 (b : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by
  revert b; decide

private theorem vec_buf_borrow {block : BitVec 64 → Nat → SepProp}
    (cap : Nat) (bufPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (hle : bs.length ≤ cap) :
    (if cap = 0 then emp
     else ptsTo bufPtr dq bs ∗
       (if dq = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
        else emp)) =
    (ptsTo bufPtr dq bs ∗
      if cap = 0 then emp
      else if dq = .full then
        ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
      else emp) := by
  by_cases hc : cap = 0
  · subst hc; have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hbs; simp [ptsTo_nil]
  · simp [hc]

private theorem serialize_addr_bytes_join (p : BitVec 64)
    (sid1 sid2 : Bool × List.Vector (BitVec 8) 16) (d1 d2 : BitVec 8)
    (_hp : p.toNat + 36 ≤ 2 ^ 64) :
    (ptsTo p .full [kindByte sid1.1] ∗ ptsTo (p + 1#64) .full sid1.2.toList ∗
      ptsTo (p + 17#64) .full [d1] ∗ ptsTo (p + 18#64) .full [kindByte sid2.1] ∗
      ptsTo (p + 19#64) .full sid2.2.toList ∗ ptsTo (p + 35#64) .full [d2]) =
    ptsTo p .full (addrBytes sid1 d1 ++ addrBytes sid2 d2) := by
  have l1 : sid1.2.toList.length = 16 := sid1.2.toList_length
  have l2 : sid2.2.toList.length = 16 := sid2.2.toList_length
  unfold addrBytes
  rw [← sepConj_assoc, ptsTo_merge_at p .full [kindByte sid1.1] sid1.2.toList 1 rfl (by simp [l1]),
      ← sepConj_assoc, ptsTo_merge_at p .full _ [d1] 17 (by simp [l1]) (by simp),
      ← sepConj_assoc, ptsTo_merge_at p .full _ [kindByte sid2.1] 18 (by simp [l1]) (by simp),
      ← sepConj_assoc, ptsTo_merge_at p .full _ sid2.2.toList 19 (by simp [l1]) (by simp [l2]),
      ptsTo_merge_at p .full _ [d2] 35 (by simp [l1, l2]) (by simp)]
  congr 1; simp [List.append_assoc]

private theorem pack_addr_own (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (name : List (BitVec 8)) (dev : BitVec 32)
    (pad : List (BitVec 8)) (cap : Nat) (buf : BitVec 64)
    (h32 : p.toNat + 32 ≤ 2 ^ 64) (hpad : pad.length = 4) (h24 : p.toNat + 24 ≤ 2 ^ 64)
    (hle : name.length ≤ cap) (hcap : cap < 2 ^ 63) (hne : buf ≠ 0#64) (hbnd : buf.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) dq buf ∗
      ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 name.length) ∗
      (if cap = 0 then emp else ptsTo buf dq name ∗
        if dq = .full then
          ptsToUninit (buf + BitVec.ofNat 64 name.length) (cap - name.length) ∗ block buf cap
        else emp) ∗
      ptsToU32 (p + 24#64) dq dev ∗ ptsTo (p + 28#64) dq pad) ⊢
    ProtocolAddressOwn block p dq name dev := by
  dsimp only [ProtocolAddressOwn, RustVecU8Own]
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left ⟨h32, hpad⟩ ?_
  sep_cancel
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ buf)
  refine pure_sepConj_intro_left ⟨h24, hle, hcap, hne, hbnd⟩ ?_
  sep_cancel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 400000 in
/-- `P053`: `SignalMessage::serialize_addresses` satisfies `serializeAddressesSpec` (`0-sorry`),
taking `CodeAtomLoaded serializeAddressesAtom pl` directly without requiring the other
`SignalMessage` atoms. -/
theorem serialize_addresses_atom_of_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr senderPtr recipientPtr : BitVec 64)
    (dqS dqR : Dfrac) (sName rName : List (BitVec 8)) (sDev rDev : BitVec 32)
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (wire : ProtocolExtWire onExit pl ctx m)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcode : ctx ⊢ CodeAtomLoaded serializeAddressesAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr serializeAddressesAtom.id) ctx
      (serializeAddressesSpec m sretPtr senderPtr recipientPtr
        dqS dqR sName rName sDev rDev physAvail slotsAvail) := by
  have v30 := hpl.no_veneers serializeAddressesAtom.id 0x30
  have v50 := hpl.no_veneers serializeAddressesAtom.id 0x50
  have v88 := hpl.no_veneers serializeAddressesAtom.id 0x88
  have v94 := hpl.no_veneers serializeAddressesAtom.id 0x94
  have hshim := rt.rust_no_alloc_shim_ok (onExit := onExit) hrt
  have halloc := rt.rust_alloc_ok m physAvail slotsAvail hrt hm
  apply AbiCallOk.of_exact_stack; intro rb hsp
  have hsp_lt := rb.sp.isLt
  dsimp only [serializeAddressesSpec]
  refine Reaches.mono_pre (by dsimp only [ProtocolAddressOwn, RustVecU8Own]; exact Entails.rfl) ?_
  sym_open_inv as ⟨sPad, sCap, sBuf, rPad, rCap, rBuf,
    hx0, hx1, hx2, hsret24, hphys, hslots,
    hs32, hsPad4, hsHdr24, hsLe, hsCap63, hsBufNe, hsBufBnd,
    hr32, hrPad4, hrHdr24, hrLe, hrCap63, hrBufNe, hrBufBnd⟩
  subst hx0 hx1 hx2
  rw [vec_buf_borrow sCap sBuf dqS sName hsLe, vec_buf_borrow rCap rBuf dqR rName hrLe]
  sym_stack_alloc 128; have h128 : 128 ≤ rb.sp.toNat := by omega
  have hsp_sub : (rb.sp - 128#64).toNat = rb.sp.toNat - 128 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h128)]; rfl
  stack_frame split (rb.sp - 128#64) [16, 16, 12, 17, 3, 16, 8, 8, 16, 16]
  sym_steps
  have hx8_parse : (rb.sp - 128#64) + 64#64 - 20#64 = (rb.sp - 128#64) + 44#64 := by bv_omega
  rw [hx8_parse]
  have hp1_bnd : ((rb.sp - 128#64) + 44#64).toNat + 17 ≤ 2 ^ 64 := by bv_omega
  have hs_bnd : sBuf.toNat + sName.length ≤ 2 ^ 64 := by omega
  have hs_lt63 : sName.length < 2 ^ 63 := by omega
  have hcall1 := service_id_parse_sym_ok ((rb.sp - 128#64) + 44#64) sBuf dqS sName hpl wire hcore
  sym_call hcall1
  cases hsParse : serviceIdParse uuidTryParse sName with
  | none =>
    have hserNone : serializeProtocolAddresses uuidTryParse sName sDev rName rDev = none := by
      simp [serializeProtocolAddresses, hsParse]
    rw [hserNone]; dsimp only [ServiceIdOptOwn, SerializeAddressesPost]
    sym_open_inv as ⟨tail16, _, htail16⟩
    have h17split : ptsTo ((rb.sp - 128#64) + 44#64) .full (2#8 :: tail16) =
        (ptsTo ((rb.sp - 128#64) + 44#64) .full [2#8] ∗
          ptsTo ((rb.sp - 128#64) + 45#64) .full tail16) := by
      change ptsTo _ .full ([2#8] ++ tail16) = _
      rw [ptsTo_append (by simp [htail16]; try omega), List.length_singleton,
          AtomSep.atomAddr_add_off_add (rb.sp - 128#64) 44 1]
    rw [h17split, ptsToUninit_add (addr := rb.x0) (m := 8) (n := 16) (by decide)]
    refine reaches_mat_uninit (rb.x0 + 8#64) 16 (by sep_cancel; exact Entails.rfl) fun stail hstail => ?_
    sym_block to 0x7c
    refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 128#64) + 44#64) [2#8] rfl) (by sep_perm) ?_
    refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 128#64) + 45#64) tail16 htail16) (by sep_perm) ?_
    have hm17 : (ptsToUninit ((rb.sp - 128#64) + 44#64) 1 ∗
          ptsToUninit ((rb.sp - 128#64) + 45#64) 16) =
        ptsToUninit ((rb.sp - 128#64) + 44#64) 17 := by
      rw [show (rb.sp - 128#64) + 45#64 = ((rb.sp - 128#64) + 44#64) + 1#64 by bv_omega,
          ← ptsToUninit_add (addr := (rb.sp - 128#64) + 44#64) (m := 1) (n := 16) (by decide)]
    sep_rw [hm17, ← vec_buf_borrow sCap sBuf dqS sName hsLe, ← vec_buf_borrow rCap rBuf dqR rName hrLe,
      pack_addr_own m.Block rb.x1 dqS sName sDev sPad sCap sBuf hs32 hsPad4 hsHdr24 hsLe hsCap63 hsBufNe hsBufBnd,
      pack_addr_own m.Block rb.x2 dqR rName rDev rPad rCap rBuf hr32 hrPad4 hrHdr24 hrLe hrCap63 hrBufNe hrBufBnd]
    stack_frame join (rb.sp - 128#64); sym_stack_free; sym_ret
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    sep_cancel
    refine Entails.trans ?_ (sepExists_intro _ stail)
    refine pure_sepConj_intro_left ⟨by omega, hstail⟩ ?_; sep_cancel
  | some sid1 =>
    dsimp only [ServiceIdOptOwn, ServiceIdAt]; sym_open_inv as ⟨_⟩
    have hl1 : sid1.2.toList.length = 16 := sid1.2.toList_length
    have h17split1 : ptsTo ((rb.sp - 128#64) + 44#64) .full (kindByte sid1.1 :: sid1.2.toList) =
        (ptsTo ((rb.sp - 128#64) + 44#64) .full [kindByte sid1.1] ∗
          ptsTo ((rb.sp - 128#64) + 45#64) .full sid1.2.toList) := by
      change ptsTo _ .full ([kindByte sid1.1] ++ sid1.2.toList) = _
      rw [ptsTo_append (by simp [hl1]; try omega), List.length_singleton,
          AtomSep.atomAddr_add_off_add (rb.sp - 128#64) 44 1]
    rw [h17split1]; sym_steps; sym_branch hbr1
    · exfalso; rw [beq_iff_eq] at hbr1; exact kindByte_zext32_ne_two sid1.1 hbr1
    · sym_steps
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hl1]), List.drop_zero,
          List.take_of_length_le (Nat.le_of_eq hl1), hx8_parse]
      refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 128#64) + 44#64) [kindByte sid1.1] rfl) (by sep_perm) ?_
      refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 128#64) + 45#64) sid1.2.toList hl1) (by sep_perm) ?_
      have hm17 : (ptsToUninit ((rb.sp - 128#64) + 44#64) 1 ∗
            ptsToUninit ((rb.sp - 128#64) + 45#64) 16) =
          ptsToUninit ((rb.sp - 128#64) + 44#64) 17 := by
        rw [show (rb.sp - 128#64) + 45#64 = ((rb.sp - 128#64) + 44#64) + 1#64 by bv_omega,
            ← ptsToUninit_add (addr := (rb.sp - 128#64) + 44#64) (m := 1) (n := 16) (by decide)]
      sep_rw [hm17]
      have hr_bnd : rBuf.toNat + rName.length ≤ 2 ^ 64 := by omega
      have hr_lt63 : rName.length < 2 ^ 63 := by omega
      have hcall2 := service_id_parse_sym_ok ((rb.sp - 128#64) + 44#64) rBuf dqR rName hpl wire hcore
      sym_call hcall2
      cases hrParse : serviceIdParse uuidTryParse rName with
      | none =>
        have hserNone : serializeProtocolAddresses uuidTryParse sName sDev rName rDev = none := by
          simp [serializeProtocolAddresses, hsParse, hrParse]
        rw [hserNone]; dsimp only [ServiceIdOptOwn, SerializeAddressesPost]
        sym_open_inv as ⟨tail16, _, htail16⟩
        have h17split : ptsTo ((rb.sp - 128#64) + 44#64) .full (2#8 :: tail16) =
            (ptsTo ((rb.sp - 128#64) + 44#64) .full [2#8] ∗
              ptsTo ((rb.sp - 128#64) + 45#64) .full tail16) := by
          change ptsTo _ .full ([2#8] ++ tail16) = _
          rw [ptsTo_append (by simp [htail16]; try omega), List.length_singleton,
              AtomSep.atomAddr_add_off_add (rb.sp - 128#64) 44 1]
        rw [h17split, ptsToUninit_add (addr := rb.x0) (m := 8) (n := 16) (by decide)]
        refine reaches_mat_uninit (rb.x0 + 8#64) 16 (by sep_cancel; exact Entails.rfl) fun stail hstail => ?_
        sym_block to 0x7c
        refine reaches_bupd_frame (ptsTo_demote_eq (rb.sp - 128#64) sid1.2.toList hl1) (by sep_perm) ?_
        refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 128#64) + 44#64) [2#8] rfl) (by sep_perm) ?_
        refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 128#64) + 45#64) tail16 htail16) (by sep_perm) ?_
        sep_rw [hm17, ← vec_buf_borrow sCap sBuf dqS sName hsLe, ← vec_buf_borrow rCap rBuf dqR rName hrLe,
          pack_addr_own m.Block rb.x1 dqS sName sDev sPad sCap sBuf hs32 hsPad4 hsHdr24 hsLe hsCap63 hsBufNe hsBufBnd,
          pack_addr_own m.Block rb.x2 dqR rName rDev rPad rCap rBuf hr32 hrPad4 hrHdr24 hrLe hrCap63 hrBufNe hrBufBnd]
        stack_frame join (rb.sp - 128#64); sym_stack_free; sym_ret
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        sep_cancel
        refine Entails.trans ?_ (sepExists_intro _ stail)
        refine pure_sepConj_intro_left ⟨by omega, hstail⟩ ?_; sep_cancel
      | some sid2 =>
        have hserSome : serializeProtocolAddresses uuidTryParse sName sDev rName rDev =
            some (addrBytes sid1 (sDev.truncate 8) ++ addrBytes sid2 (rDev.truncate 8)) := by
          simp [serializeProtocolAddresses, hsParse, hrParse]
        rw [hserSome]; dsimp only [ServiceIdOptOwn, ServiceIdAt, SerializeAddressesPost]
        sym_open_inv as ⟨_⟩
        have hl2 : sid2.2.toList.length = 16 := sid2.2.toList_length
        have h17split2 : ptsTo ((rb.sp - 128#64) + 44#64) .full (kindByte sid2.1 :: sid2.2.toList) =
            (ptsTo ((rb.sp - 128#64) + 44#64) .full [kindByte sid2.1] ∗
              ptsTo ((rb.sp - 128#64) + 45#64) .full sid2.2.toList) := by
          change ptsTo _ .full ([kindByte sid2.1] ++ sid2.2.toList) = _
          rw [ptsTo_append (by simp [hl2]; try omega), List.length_singleton,
              AtomSep.atomAddr_add_off_add (rb.sp - 128#64) 44 1]
        rw [h17split2]; sym_steps; sym_branch hbr2
        · sym_steps
          rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hl2]), List.drop_zero,
              List.take_of_length_le (Nat.le_of_eq hl2)]
          sym_call hshim; sym_steps
          have hpure_alloc : 1 ≤ (36#64 : BitVec 64).toNat ∧
              (36#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
              (1#64 : BitVec 64).toNat ≤ 16 ∧
              (1#64 : BitVec 64).toNat ≤ (36#64 : BitVec 64).toNat ∧
              mallocPhysCost (36#64 : BitVec 64).toNat ≤ physAvail ∧
              mallocSlotsCost (36#64 : BitVec 64).toNat ≤ slotsAvail :=
            ⟨by decide, by decide, by decide, by decide, hphys, hslots⟩
          sym_call halloc; sym_open_inv as ⟨hbuf_ne, _, _, hbuf_bnd⟩; sym_branch hoom
          · exfalso; simp [hbuf_ne] at hoom
          · have h36n : (BitVec.zeroExtend 64 (BitVec.truncate 32 36#64)).toNat = 36 := rfl
            rw [h36n] at hbuf_bnd ⊢
            have huninit36 : ∀ p : BitVec 64, ptsToUninit p 36 =
                (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 16 ∗ ptsToUninit (p + 17#64) 1 ∗
                  ptsToUninit (p + 18#64) 1 ∗ ptsToUninit (p + 19#64) 16 ∗ ptsToUninit (p + 35#64) 1) := fun p => by
              rw [ptsToUninit_add (addr := p) (m := 1) (n := 35) (by decide),
                  ptsToUninit_add (addr := p + 1#64) (m := 16) (n := 19) (by decide),
                  ptsToUninit_add (addr := p + 1#64 + 16#64) (m := 1) (n := 18) (by decide),
                  ptsToUninit_add (addr := p + 1#64 + 16#64 + 1#64) (m := 1) (n := 17) (by decide),
                  ptsToUninit_add (addr := p + 1#64 + 16#64 + 1#64 + 1#64) (m := 16) (n := 1) (by decide)]
              simp only [BitVec.add_assoc]; rfl
            rw [huninit36, ptsToUninit_add (addr := rb.x0) (m := 16) (n := 8) (by decide)]
            have hdevS : ptsToU32 (rb.x1 + 24#64) dqS sDev =
                (ptsTo (rb.x1 + 24#64) dqS [sDev.truncate 8] ∗
                  ptsTo (rb.x1 + 25#64) dqS ((leBytes32 sDev).drop 1)) := by
              dsimp only [ptsToU32]
              conv_lhs => rw [← List.take_append_drop 1 (leBytes32 sDev)]
              have ht1 : (leBytes32 sDev).take 1 = [sDev.truncate 8] := by
                unfold leBytes32; simp; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
              rw [ht1, ptsTo_append (by simp [AtomSep.Pure.leBytes32_length] at hs32 ⊢; try omega),
                  List.length_singleton, AtomSep.atomAddr_add_off_add rb.x1 24 1]
            have hdevR : ptsToU32 (rb.x2 + 24#64) dqR rDev =
                (ptsTo (rb.x2 + 24#64) dqR [rDev.truncate 8] ∗
                  ptsTo (rb.x2 + 25#64) dqR ((leBytes32 rDev).drop 1)) := by
              dsimp only [ptsToU32]
              conv_lhs => rw [← List.take_append_drop 1 (leBytes32 rDev)]
              have ht1 : (leBytes32 rDev).take 1 = [rDev.truncate 8] := by
                unfold leBytes32; simp; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
              rw [ht1, ptsTo_append (by simp [AtomSep.Pure.leBytes32_length] at hr32 ⊢; try omega),
                  List.length_singleton, AtomSep.atomAddr_add_off_add rb.x2 24 1]
            sep_rw [hdevS, hdevR]; sym_block to 0xe0
            have hlo16 : leBytes128 (word128OfBytesLE (sid1.2.toList ++ sid2.2.toList) 0) =
                sid1.2.toList := by
              rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hl1, hl2]), List.drop_zero,
                  List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
            have hhi16 : leBytes128 (word128OfBytesLE (sid1.2.toList ++ sid2.2.toList) 16) =
                sid2.2.toList := by
              rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hl1, hl2]),
                  List.drop_append, List.drop_of_length_le (l := sid1.2.toList) (by omega),
                  List.nil_append, hl1, Nat.sub_self, List.drop_zero,
                  List.take_of_length_le (by omega)]
            simp only [zext64_trunc8, hlo16, hhi16,
              show BitVec.zeroExtend 64 (BitVec.truncate 32 36#64) = 36#64 from rfl]
            sep_rw [serialize_addr_bytes_join _ sid1 sid2 (sDev.truncate 8) (rDev.truncate 8) hbuf_bnd,
              ← hdevS, ← hdevR]
            have hsret_split : ∀ b : BitVec 64,
                ptsTo rb.x0 .full (leBytes64 36#64 ++ leBytes64 b) =
                  (ptsToU64 rb.x0 .full 36#64 ∗ ptsToU64 (rb.x0 + 8#64) .full b) := fun b => by
              rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]; try omega),
                  AtomSep.Pure.leBytes64_length]; rfl
            rw [hsret_split]
            refine reaches_bupd_frame (ptsTo_demote_eq (rb.sp - 128#64) sid1.2.toList hl1) (by sep_perm) ?_
            refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 128#64) + 16#64) sid2.2.toList hl2) (by sep_perm) ?_
            refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 128#64) + 44#64) [kindByte sid2.1] rfl) (by sep_perm) ?_
            refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 128#64) + 45#64) sid2.2.toList hl2) (by sep_perm) ?_
            sep_rw [hm17, ← vec_buf_borrow sCap sBuf dqS sName hsLe, ← vec_buf_borrow rCap rBuf dqR rName hrLe,
              pack_addr_own m.Block rb.x1 dqS sName sDev sPad sCap sBuf hs32 hsPad4 hsHdr24 hsLe hsCap63 hsBufNe hsBufBnd,
              pack_addr_own m.Block rb.x2 dqR rName rDev rPad rCap rBuf hr32 hrPad4 hrHdr24 hrLe hrCap63 hrBufNe hrBufBnd]
            stack_frame join (rb.sp - 128#64); sym_stack_free; sym_ret
            refine Entails.trans ?_ (AtomSep.bupd_intro _)
            sep_cancel
            refine Entails.trans ?_ (sepExists_intro _ rb_ret.x0)
            refine pure_sepConj_intro_left ⟨by omega, by simp [addrBytes], hbuf_ne, by omega⟩ ?_
            sep_cancel
        · exfalso; rw [bne_eq_false_iff_eq] at hbr2; exact kindByte_zext32_ne_two sid2.1 hbr2

/-- `P053`: `SignalMessage::serialize_addresses` satisfies `serializeAddressesSpec` (`0-sorry`). -/
theorem serialize_addresses_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr senderPtr recipientPtr : BitVec 64)
    (dqS dqR : Dfrac) (sName rName : List (BitVec 8)) (sDev rDev : BitVec 32)
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (wire : ProtocolExtWire onExit pl ctx m)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr serializeAddressesAtom.id) ctx
      (serializeAddressesSpec m sretPtr senderPtr recipientPtr
        dqS dqR sName rName sDev rDev physAvail slotsAvail) :=
  serialize_addresses_atom_of_code_ok m sretPtr senderPtr recipientPtr
    dqS dqR sName rName sDev rDev physAvail slotsAvail
    hpl rt wire hcore (Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)) hrt hm

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg1
