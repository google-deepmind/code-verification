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
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg1
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps
public import LibsignalBinary.Proofs.Cli.LinkBudgets
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
public import BugInjection.Proofs.Computational.Tier1a.Bug25ComputeMac
public import BugInjection.Proofs.Computational.Tier1a.SignalMsgNewMutant
public import BugInjection.Proofs.Computational.Tier1a.SingleCallExec
public import BugInjection.Proofs.Computational.Tier1a.Witnesses
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CoreKeysAddr
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.CryptoHmacKeyInit
import LibsignalBinary.Proofs.Protocol.CodecsProst1
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
import LibsignalBinary.Proofs.Cli.MainBridge5
import BugInjection.Proofs.Computational.Tier1a.FastPEParams
import GeneratedLean.ProtocolAtoms

/-!
# `SignalMessage::new` Mutant Wiring & Certified Wire-Divergence Helpers

Image-free (zero `GeneratedLean.BugInjectionMutant*`, zero `Symbolic.*`) glue
connecting `SignalMsgNewMutant` and `Bug25ComputeMac` to `SingleCallExec`:

1. `serialize_addresses_atom_ok_of_code`: `P053` taking `CodeAtomLoaded`
   directly (zero `ProtocolCodecsCtx` dependency).
2. `smNewOfMac_len_le` & `bug25SmBuild_len_le`: wire-length upper bounds.
3. `bug25_signal_message_new_sym_ok`: turns `CliNonProtocolLoaded`,
   `ProtocolCoreSubCtxs`, and the 3 individual `Bug25` atoms (`new`,
   `serialize_addresses`, `bug25ComputeMacAtom`) into `signalMessageNewCallSpec`.
4. `aliceSt0_send_smBuild_ne_clean` & `bug25_aliceSt0_send_ne_clean`: fast
   certified `decide +kernel` wire-divergence proof via `FastPEParams`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedTactic false

namespace BugInjection.Proofs.Computational.Tier1a.SignalMsgNewWiring

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec CodeAtomLoaded Dfrac Entails GName MachineRegs Reaches
  SepPersistent SepProp emp ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_append
  ptsTo_nil ptsToUninit_add pure_sepConj_intro_left sepConj_assoc sepExists
  sepExists_intro
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
)
open VerifiedLibraries.RustStd (
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30 rustNoAllocShimSpec_frameX16
  rustNoAllocShimSpec_frameX30
)
open CryptoGames.HMAC (hmacSha256Trunc8)
open CryptoGames.LibsignalSession (
  IdentityKey Mut OutgoingTripleRatchet PublicKey ShaCompress SignalMessage
  computeMac serializeContent
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalTripleRatchetRepr (
  addrBytes kindByte serviceIdParse uuidTryParse
)
open CryptoVerification.E2E (firstMessageBody wirePrekey)
open CryptoVerification.SignalSession (
  Inputs Outcome OutcomeMatchesProcess partyAddress realCrypto realPEParams
  realPqxdhPrims
)
open LibsignalBinary.Generated.Protocol (
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId
)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement)
open LibsignalBinary.Proofs.Runtime.Spec (
  RuntimeLoadedCtx RuntimeSatisfiesModule
)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolCoreCtx ProtocolCryptoCtx ProtocolPlacementCore
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtocolAddressOwn RustVecU8Own ServiceIdAt vecNoneNicheWord
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.CoreKeysAddr (
  ServiceIdOptOwn serviceIdParseSpec_frameX16 serviceIdParseSpec_frameX30
  service_id_parse_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (public_key_serialize_sym_ok)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  hmacWith_length ptsTo_demote_eq ptsTo_merge_at reaches_bupd_frame
)
open LibsignalBinary.Proofs.Protocol.CryptoHmacKeyInit (
  hmac_new_from_slice_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsProst1 (
  prost_encode_varint_cap_code_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  wire_signal_message_encoded_len_ctx_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 (
  SerializeAddressesPost serializeAddressesAtom serializeAddressesSpec
  serializeProtocolAddresses
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (signalMessageNewAtom)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c (smNewStackNeed)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (
  dealloc_no_refund_in_runtime_ctx
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (signalMessageNewSym)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  OtrValidAddrs SignalMessageBuilder otrEncryptPureWith
  signalMessageNewCallSpec
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (protocolExtWire_of_loaded)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliStartupPlacement_of_full
  cli_memcpy_uninit_of_nonProtocol cli_memset_uninit_of_nonProtocol
  nonProtocol_to_runtime nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cli_sha256_compress_of_nonProtocol
)
open BugInjection.Proofs.Computational.Tier1a.Bug25ComputeMacDecomp (
  bug25ComputeMacAtom
)
open BugInjection.Proofs.Computational.Tier1a.Bug25ComputeMac (
  bug25ComputeMacFn bug25_compute_mac_ok
)
open BugInjection.Proofs.Computational.Tier1a.SignalMsgNewMutant (
  signal_message_new_mutant_core_ok smNewOfMac
)
open BugInjection.Proofs.Computational.Tier1a.SingleCallExec (
  aliceOtr0 aliceOtr0_spec aliceSendAddrs0
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  aliceInit0Pair cleanAliceSend0Pair helloBobBytes sendCoins0
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkem (
  mlkem768Hybrid mlkem768Hybrid_eq
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  serviceIdParseSpec_frameX16 serviceIdParseSpec_frameX30

/-! ## 1. `SignalMessage::serialize_addresses` Directly from `CodeAtomLoaded` -/

private theorem reaches_mat_uninit {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {P R : SepProp} (addr : BitVec 64) (len : Nat)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ pad : List (BitVec 8), pad.length = len →
      Reaches onExit pc (ptsTo addr .full pad ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.materialize_uninit addr len hk)

private theorem kindByte_zext32_ne_two (b : Bool) :
    BitVec.zeroExtend 32 (kindByte b) ≠ 2#32 := by
  cases b <;> decide

private theorem zext64_trunc8 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by
  revert b; decide

private theorem vec_buf_borrow {block : BitVec 64 → Nat → SepProp}
    (cap : Nat) (bufPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hle : bs.length ≤ cap) :
    (if cap = 0 then emp
     else ptsTo bufPtr dq bs ∗
       (if dq = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
            block bufPtr cap
        else emp)) =
    (ptsTo bufPtr dq bs ∗
      if cap = 0 then emp
      else if dq = .full then
        ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
          block bufPtr cap
      else emp) := by
  by_cases hc : cap = 0
  · subst hc
    have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hbs; simp [ptsTo_nil]
  · simp [hc]

private theorem serialize_addr_bytes_join (p : BitVec 64)
    (sid1 sid2 : Bool × List.Vector (BitVec 8) 16) (d1 d2 : BitVec 8)
    (_hp : p.toNat + 36 ≤ 2 ^ 64) :
    (ptsTo p .full [kindByte sid1.1] ∗ ptsTo (p + 1#64) .full sid1.2.toList ∗
      ptsTo (p + 17#64) .full [d1] ∗ ptsTo (p + 18#64) .full [kindByte sid2.1] ∗
      ptsTo (p + 19#64) .full sid2.2.toList ∗
      ptsTo (p + 35#64) .full [d2]) =
    ptsTo p .full (addrBytes sid1 d1 ++ addrBytes sid2 d2) := by
  have l1 : sid1.2.toList.length = 16 := sid1.2.toList_length
  have l2 : sid2.2.toList.length = 16 := sid2.2.toList_length
  unfold addrBytes
  rw [← sepConj_assoc,
      ptsTo_merge_at p .full [kindByte sid1.1] sid1.2.toList 1 rfl (by simp [l1]),
      ← sepConj_assoc,
      ptsTo_merge_at p .full _ [d1] 17 (by simp [l1]) (by simp),
      ← sepConj_assoc,
      ptsTo_merge_at p .full _ [kindByte sid2.1] 18 (by simp [l1]) (by simp),
      ← sepConj_assoc,
      ptsTo_merge_at p .full _ sid2.2.toList 19 (by simp [l1]) (by simp [l2]),
      ptsTo_merge_at p .full _ [d2] 35 (by simp [l1, l2]) (by simp)]
  congr 1; simp [List.append_assoc]

private theorem pack_addr_own (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (name : List (BitVec 8)) (dev : BitVec 32)
    (pad : List (BitVec 8)) (cap : Nat) (buf : BitVec 64)
    (h32 : p.toNat + 32 ≤ 2 ^ 64) (hpad : pad.length = 4)
    (h24 : p.toNat + 24 ≤ 2 ^ 64) (hle : name.length ≤ cap)
    (hcap : cap < 2 ^ 63) (hne : buf ≠ 0#64) (hbnd : buf.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) dq buf ∗
      ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 name.length) ∗
      (if cap = 0 then emp else ptsTo buf dq name ∗
        if dq = .full then
          ptsToUninit (buf + BitVec.ofNat 64 name.length) (cap - name.length) ∗
            block buf cap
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
/-- `P053` `SignalMessage::serialize_addresses` taking `CodeAtomLoaded` directly
(zero `ProtocolCodecsCtx` dependency). -/
theorem serialize_addresses_atom_ok_of_code {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (sretPtr senderPtr recipientPtr : BitVec 64)
    (dqS dqR : Dfrac) (sName rName : List (BitVec 8)) (sDev rDev : BitVec 32)
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (wire : ProtocolExtWire onExit pl ctx m)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded serializeAddressesAtom pl)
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
  refine Reaches.mono_pre
    (by dsimp only [ProtocolAddressOwn, RustVecU8Own]; exact Entails.rfl) ?_
  sym_open_inv as ⟨sPad, sCap, sBuf, rPad, rCap, rBuf,
    hx0, hx1, hx2, hsret24, hphys, hslots,
    hs32, hsPad4, hsHdr24, hsLe, hsCap63, hsBufNe, hsBufBnd,
    hr32, hrPad4, hrHdr24, hrLe, hrCap63, hrBufNe, hrBufBnd⟩
  subst hx0 hx1 hx2
  rw [vec_buf_borrow sCap sBuf dqS sName hsLe,
      vec_buf_borrow rCap rBuf dqR rName hrLe]
  sym_stack_alloc 128; have h128 : 128 ≤ rb.sp.toNat := by omega
  have hsp_sub : (rb.sp - 128#64).toNat = rb.sp.toNat - 128 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h128)]; rfl
  stack_frame split (rb.sp - 128#64) [16, 16, 12, 17, 3, 16, 8, 8, 16, 16]
  sym_steps
  have hx8_parse : (rb.sp - 128#64) + 64#64 - 20#64 =
      (rb.sp - 128#64) + 44#64 := by bv_omega
  rw [hx8_parse]
  have hp1_bnd : ((rb.sp - 128#64) + 44#64).toNat + 17 ≤ 2 ^ 64 := by bv_omega
  have hs_bnd : sBuf.toNat + sName.length ≤ 2 ^ 64 := by omega
  have hs_lt63 : sName.length < 2 ^ 63 := by omega
  have hcall1 := service_id_parse_sym_ok ((rb.sp - 128#64) + 44#64) sBuf dqS
    sName hpl wire hcore
  sym_call hcall1
  cases hsParse : serviceIdParse uuidTryParse sName with
  | none =>
    have hserNone :
        serializeProtocolAddresses uuidTryParse sName sDev rName rDev = none := by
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
    refine reaches_mat_uninit (rb.x0 + 8#64) 16 (by sep_cancel; exact Entails.rfl)
      fun stail hstail => ?_
    sym_block to 0x7c
    refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 128#64) + 44#64) [2#8]
      rfl) (by sep_perm) ?_
    refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 128#64) + 45#64) tail16
      htail16) (by sep_perm) ?_
    have hm17 : (ptsToUninit ((rb.sp - 128#64) + 44#64) 1 ∗
          ptsToUninit ((rb.sp - 128#64) + 45#64) 16) =
        ptsToUninit ((rb.sp - 128#64) + 44#64) 17 := by
      rw [show (rb.sp - 128#64) + 45#64 = ((rb.sp - 128#64) + 44#64) + 1#64 by
            bv_omega,
          ← ptsToUninit_add (addr := (rb.sp - 128#64) + 44#64) (m := 1) (n := 16)
            (by decide)]
    sep_rw [hm17, ← vec_buf_borrow sCap sBuf dqS sName hsLe,
      ← vec_buf_borrow rCap rBuf dqR rName hrLe,
      pack_addr_own m.Block rb.x1 dqS sName sDev sPad sCap sBuf hs32 hsPad4
        hsHdr24 hsLe hsCap63 hsBufNe hsBufBnd,
      pack_addr_own m.Block rb.x2 dqR rName rDev rPad rCap rBuf hr32 hrPad4
        hrHdr24 hrLe hrCap63 hrBufNe hrBufBnd]
    stack_frame join (rb.sp - 128#64); sym_stack_free; sym_ret
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    sep_cancel
    refine Entails.trans ?_ (sepExists_intro _ stail)
    refine pure_sepConj_intro_left ⟨by omega, hstail⟩ ?_; sep_cancel
  | some sid1 =>
    dsimp only [ServiceIdOptOwn, ServiceIdAt]; sym_open_inv as ⟨_⟩
    have hl1 : sid1.2.toList.length = 16 := sid1.2.toList_length
    have h17split1 :
        ptsTo ((rb.sp - 128#64) + 44#64) .full (kindByte sid1.1 :: sid1.2.toList) =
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
      refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 128#64) + 44#64)
        [kindByte sid1.1] rfl) (by sep_perm) ?_
      refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 128#64) + 45#64)
        sid1.2.toList hl1) (by sep_perm) ?_
      have hm17 : (ptsToUninit ((rb.sp - 128#64) + 44#64) 1 ∗
            ptsToUninit ((rb.sp - 128#64) + 45#64) 16) =
          ptsToUninit ((rb.sp - 128#64) + 44#64) 17 := by
        rw [show (rb.sp - 128#64) + 45#64 = ((rb.sp - 128#64) + 44#64) + 1#64 by
              bv_omega,
            ← ptsToUninit_add (addr := (rb.sp - 128#64) + 44#64) (m := 1)
              (n := 16) (by decide)]
      sep_rw [hm17]
      have hr_bnd : rBuf.toNat + rName.length ≤ 2 ^ 64 := by omega
      have hr_lt63 : rName.length < 2 ^ 63 := by omega
      have hcall2 := service_id_parse_sym_ok ((rb.sp - 128#64) + 44#64) rBuf dqR
        rName hpl wire hcore
      sym_call hcall2
      cases hrParse : serviceIdParse uuidTryParse rName with
      | none =>
        have hserNone :
            serializeProtocolAddresses uuidTryParse sName sDev rName rDev =
              none := by
          simp [serializeProtocolAddresses, hsParse, hrParse]
        rw [hserNone]; dsimp only [ServiceIdOptOwn, SerializeAddressesPost]
        sym_open_inv as ⟨tail16, _, htail16⟩
        have h17split :
            ptsTo ((rb.sp - 128#64) + 44#64) .full (2#8 :: tail16) =
            (ptsTo ((rb.sp - 128#64) + 44#64) .full [2#8] ∗
              ptsTo ((rb.sp - 128#64) + 45#64) .full tail16) := by
          change ptsTo _ .full ([2#8] ++ tail16) = _
          rw [ptsTo_append (by simp [htail16]; try omega), List.length_singleton,
              AtomSep.atomAddr_add_off_add (rb.sp - 128#64) 44 1]
        rw [h17split, ptsToUninit_add (addr := rb.x0) (m := 8) (n := 16)
          (by decide)]
        refine reaches_mat_uninit (rb.x0 + 8#64) 16
          (by sep_cancel; exact Entails.rfl) fun stail hstail => ?_
        sym_block to 0x7c
        refine reaches_bupd_frame (ptsTo_demote_eq (rb.sp - 128#64)
          sid1.2.toList hl1) (by sep_perm) ?_
        refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 128#64) + 44#64)
          [2#8] rfl) (by sep_perm) ?_
        refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 128#64) + 45#64)
          tail16 htail16) (by sep_perm) ?_
        sep_rw [hm17, ← vec_buf_borrow sCap sBuf dqS sName hsLe,
          ← vec_buf_borrow rCap rBuf dqR rName hrLe,
          pack_addr_own m.Block rb.x1 dqS sName sDev sPad sCap sBuf hs32 hsPad4
            hsHdr24 hsLe hsCap63 hsBufNe hsBufBnd,
          pack_addr_own m.Block rb.x2 dqR rName rDev rPad rCap rBuf hr32 hrPad4
            hrHdr24 hrLe hrCap63 hrBufNe hrBufBnd]
        stack_frame join (rb.sp - 128#64); sym_stack_free; sym_ret
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        sep_cancel
        refine Entails.trans ?_ (sepExists_intro _ stail)
        refine pure_sepConj_intro_left ⟨by omega, hstail⟩ ?_; sep_cancel
      | some sid2 =>
        have hserSome :
            serializeProtocolAddresses uuidTryParse sName sDev rName rDev =
              some (addrBytes sid1 (sDev.truncate 8) ++
                addrBytes sid2 (rDev.truncate 8)) := by
          simp [serializeProtocolAddresses, hsParse, hrParse]
        rw [hserSome]; dsimp only [ServiceIdOptOwn, ServiceIdAt,
          SerializeAddressesPost]
        sym_open_inv as ⟨_⟩
        have hl2 : sid2.2.toList.length = 16 := sid2.2.toList_length
        have h17split2 :
            ptsTo ((rb.sp - 128#64) + 44#64) .full
              (kindByte sid2.1 :: sid2.2.toList) =
            (ptsTo ((rb.sp - 128#64) + 44#64) .full [kindByte sid2.1] ∗
              ptsTo ((rb.sp - 128#64) + 45#64) .full sid2.2.toList) := by
          change ptsTo _ .full ([kindByte sid2.1] ++ sid2.2.toList) = _
          rw [ptsTo_append (by simp [hl2]; try omega), List.length_singleton,
              AtomSep.atomAddr_add_off_add (rb.sp - 128#64) 44 1]
        rw [h17split2]; sym_steps; sym_branch hbr2
        · sym_steps
          rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hl2]),
              List.drop_zero, List.take_of_length_le (Nat.le_of_eq hl2)]
          sym_call hshim; sym_steps
          have hpure_alloc : 1 ≤ (36#64 : BitVec 64).toNat ∧
              (36#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
              (1#64 : BitVec 64).toNat ≤ 16 ∧
              (1#64 : BitVec 64).toNat ≤ (36#64 : BitVec 64).toNat ∧
              mallocPhysCost (36#64 : BitVec 64).toNat ≤ physAvail ∧
              mallocSlotsCost (36#64 : BitVec 64).toNat ≤ slotsAvail :=
            ⟨by decide, by decide, by decide, by decide, hphys, hslots⟩
          sym_call halloc; sym_open_inv as ⟨hbuf_ne, _, _, hbuf_bnd⟩
          sym_branch hoom
          · exfalso; simp [hbuf_ne] at hoom
          · have h36n :
                (BitVec.zeroExtend 64 (BitVec.truncate 32 36#64)).toNat = 36 :=
              rfl
            rw [h36n] at hbuf_bnd ⊢
            have huninit36 : ∀ p : BitVec 64, ptsToUninit p 36 =
                (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 16 ∗
                  ptsToUninit (p + 17#64) 1 ∗ ptsToUninit (p + 18#64) 1 ∗
                  ptsToUninit (p + 19#64) 16 ∗ ptsToUninit (p + 35#64) 1) :=
              fun p => by
                rw [ptsToUninit_add (addr := p) (m := 1) (n := 35) (by decide),
                    ptsToUninit_add (addr := p + 1#64) (m := 16) (n := 19)
                      (by decide),
                    ptsToUninit_add (addr := p + 1#64 + 16#64) (m := 1)
                      (n := 18) (by decide),
                    ptsToUninit_add (addr := p + 1#64 + 16#64 + 1#64) (m := 1)
                      (n := 17) (by decide),
                    ptsToUninit_add (addr := p + 1#64 + 16#64 + 1#64 + 1#64)
                      (m := 16) (n := 1) (by decide)]
                simp only [BitVec.add_assoc]; rfl
            rw [huninit36, ptsToUninit_add (addr := rb.x0) (m := 16) (n := 8)
              (by decide)]
            have hdevS : ptsToU32 (rb.x1 + 24#64) dqS sDev =
                (ptsTo (rb.x1 + 24#64) dqS [sDev.truncate 8] ∗
                  ptsTo (rb.x1 + 25#64) dqS ((leBytes32 sDev).drop 1)) := by
              dsimp only [ptsToU32]
              conv_lhs => rw [← List.take_append_drop 1 (leBytes32 sDev)]
              have ht1 : (leBytes32 sDev).take 1 = [sDev.truncate 8] := by
                unfold leBytes32; simp
                apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
              rw [ht1, ptsTo_append
                    (by simp [AtomSep.Pure.leBytes32_length] at hs32 ⊢; try omega),
                  List.length_singleton, AtomSep.atomAddr_add_off_add rb.x1 24 1]
            have hdevR : ptsToU32 (rb.x2 + 24#64) dqR rDev =
                (ptsTo (rb.x2 + 24#64) dqR [rDev.truncate 8] ∗
                  ptsTo (rb.x2 + 25#64) dqR ((leBytes32 rDev).drop 1)) := by
              dsimp only [ptsToU32]
              conv_lhs => rw [← List.take_append_drop 1 (leBytes32 rDev)]
              have ht1 : (leBytes32 rDev).take 1 = [rDev.truncate 8] := by
                unfold leBytes32; simp
                apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
              rw [ht1, ptsTo_append
                    (by simp [AtomSep.Pure.leBytes32_length] at hr32 ⊢; try omega),
                  List.length_singleton, AtomSep.atomAddr_add_off_add rb.x2 24 1]
            sep_rw [hdevS, hdevR]; sym_block to 0xe0
            have hlo16 :
                leBytes128 (word128OfBytesLE (sid1.2.toList ++ sid2.2.toList) 0) =
                  sid1.2.toList := by
              rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hl1, hl2]),
                  List.drop_zero, List.take_append_of_le_length (by omega),
                  List.take_of_length_le (by omega)]
            have hhi16 :
                leBytes128 (word128OfBytesLE (sid1.2.toList ++ sid2.2.toList) 16) =
                  sid2.2.toList := by
              rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hl1, hl2]),
                  List.drop_append,
                  List.drop_of_length_le (l := sid1.2.toList) (by omega),
                  List.nil_append, hl1, Nat.sub_self, List.drop_zero,
                  List.take_of_length_le (by omega)]
            simp only [zext64_trunc8, hlo16, hhi16,
              show BitVec.zeroExtend 64 (BitVec.truncate 32 36#64) = 36#64 from
                rfl]
            sep_rw [serialize_addr_bytes_join _ sid1 sid2 (sDev.truncate 8)
              (rDev.truncate 8) hbuf_bnd, ← hdevS, ← hdevR]
            have hsret_split : ∀ b : BitVec 64,
                ptsTo rb.x0 .full (leBytes64 36#64 ++ leBytes64 b) =
                  (ptsToU64 rb.x0 .full 36#64 ∗ ptsToU64 (rb.x0 + 8#64) .full b) :=
              fun b => by
                rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]; try omega),
                    AtomSep.Pure.leBytes64_length]; rfl
            rw [hsret_split]
            refine reaches_bupd_frame (ptsTo_demote_eq (rb.sp - 128#64)
              sid1.2.toList hl1) (by sep_perm) ?_
            refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 128#64) + 16#64)
              sid2.2.toList hl2) (by sep_perm) ?_
            refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 128#64) + 44#64)
              [kindByte sid2.1] rfl) (by sep_perm) ?_
            refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 128#64) + 45#64)
              sid2.2.toList hl2) (by sep_perm) ?_
            sep_rw [hm17, ← vec_buf_borrow sCap sBuf dqS sName hsLe,
              ← vec_buf_borrow rCap rBuf dqR rName hrLe,
              pack_addr_own m.Block rb.x1 dqS sName sDev sPad sCap sBuf hs32
                hsPad4 hsHdr24 hsLe hsCap63 hsBufNe hsBufBnd,
              pack_addr_own m.Block rb.x2 dqR rName rDev rPad rCap rBuf hr32
                hrPad4 hrHdr24 hrLe hrCap63 hrBufNe hrBufBnd]
            stack_frame join (rb.sp - 128#64); sym_stack_free; sym_ret
            refine Entails.trans ?_ (AtomSep.bupd_intro _)
            sep_cancel
            refine Entails.trans ?_ (sepExists_intro _ rb_ret.x0)
            refine pure_sepConj_intro_left
              ⟨by omega, by simp [addrBytes], hbuf_ne, by omega⟩ ?_
            sep_cancel
        · exfalso; rw [bne_eq_false_iff_eq] at hbr2
          exact kindByte_zext32_ne_two sid2.1 hbr2

/-! ## 2. Length Bounds & `Bug25` `SignalMessage::new` Adapter -/

/-- Pure `SignalMessageBuilder` for `Natural/Bug25`. -/
def bug25SmBuild (F : ShaCompress) : SignalMessageBuilder :=
  fun ver mk addrs srk ctr pctr ct sIk rIk pq =>
    (smNewOfMac (bug25ComputeMacFn F) ver mk addrs srk ctr pctr ct sIk rIk pq).1

theorem bug25ComputeMacFn_length (F : ShaCompress) (sIk rIk : IdentityKey)
    (mk : BitVec 256) (msg : List (BitVec 8)) :
    (bug25ComputeMacFn F sIk rIk mk msg).length = 8 := by
  unfold bug25ComputeMacFn computeMac hmacSha256Trunc8
  rw [List.length_take, hmacWith_length]
  decide

theorem smNewOfMac_len_le
    (macFn : IdentityKey → IdentityKey → BitVec 256 → List (BitVec 8) →
      List (BitVec 8))
    (hmac8 : ∀ sIk rIk mk msg, (macFn sIk rIk mk msg).length = 8)
    (ver : BitVec 8) (mk : BitVec 256) (addrs : Option (List (BitVec 8)))
    (srk : PublicKey) (ctr pctr : BitVec 32) (ct : List (BitVec 8))
    (sIk rIk : IdentityKey) (pq : List (BitVec 8))
    (hpq : pq.length ≤ 100) (haddr : ∀ a, addrs = some a → a.length ≤ 64) :
    (smNewOfMac macFn ver mk addrs srk ctr pctr ct sIk rIk pq).1.serialized.length ≤
      ct.length + 496 := by
  have hbf (t : Nat) (o : Option (List (BitVec 8))) (m : Nat)
      (hkt : (CryptoVerification.LibsignalProtoCodec.encodeKey t
        .lengthDelimited).length = 1)
      (ho : ∀ v, o = some v → v.length ≤ m) :
      (CryptoVerification.LibsignalProtoCodec.encodeBytesField t o).length ≤
        m + 11 := by
    cases o with
    | none => simp [CryptoVerification.LibsignalProtoCodec.encodeBytesField]
    | some v =>
      unfold CryptoVerification.LibsignalProtoCodec.encodeBytesField
        CryptoVerification.LibsignalProtoCodec.encodeVarint
      rw [List.length_append, List.length_append, hkt]
      have := LibsignalBinary.Proofs.Cli.MainBridge5.varintAux_len_le 10
        (BitVec.ofNat 64 v.length)
      have := ho v rfl
      omega
  have huf (t : Nat) (o : Option (BitVec 32))
      (hkt : (CryptoVerification.LibsignalProtoCodec.encodeKey t .varint).length =
        1) :
      (CryptoVerification.LibsignalProtoCodec.encodeUint32Field t o).length ≤
        11 := by
    cases o with
    | none => simp [CryptoVerification.LibsignalProtoCodec.encodeUint32Field]
    | some v =>
      unfold CryptoVerification.LibsignalProtoCodec.encodeUint32Field
        CryptoVerification.LibsignalProtoCodec.encodeVarint
      rw [List.length_append, hkt]
      have := LibsignalBinary.Proofs.Cli.MainBridge5.varintAux_len_le 10
        (v.zeroExtend 64)
      omega
  unfold smNewOfMac
  dsimp only
  rw [List.length_append, hmac8]
  unfold serializeContent protoSignalCodec
  dsimp only
  rw [List.length_cons]
  simp only [CryptoVerification.LibsignalProtoCodec.encode,
    List.length_append]
  have := hbf 1 (some srk.serialize) 33 (by decide)
    (by rintro _ ⟨rfl⟩; simp [PublicKey.serialize])
  have := huf 2 (some ctr) (by decide)
  have := huf 3 (some pctr) (by decide)
  have := hbf 4 (some ct) ct.length (by decide) (by rintro _ ⟨rfl⟩; omega)
  have := hbf 5 (if pq.isEmpty then none else some pq) 100 (by decide)
    (by intro v hv; cases pq.isEmpty <;> simp_all)
  have := hbf 6 addrs 64 (by decide) haddr
  omega

theorem bug25SmBuild_len_le (ver : BitVec 8) (mk : BitVec 256)
    (addrs : Option (List (BitVec 8))) (srk : PublicKey)
    (ctr pctr : BitVec 32) (ct : List (BitVec 8)) (sIk rIk : IdentityKey)
    (pq : List (BitVec 8))
    (hpq : pq.length ≤ 100) (haddr : ∀ a, addrs = some a → a.length ≤ 64) :
    (bug25SmBuild realCrypto.F ver mk addrs srk ctr pctr ct sIk rIk pq).serialized.length ≤
      ct.length + 496 :=
  smNewOfMac_len_le (bug25ComputeMacFn realCrypto.F)
    (bug25ComputeMacFn_length realCrypto.F) ver mk addrs srk ctr pctr ct sIk rIk
    pq hpq haddr

/-- Turnkey `SignalMessage::new` contract for `Natural/Bug25` under
`CliNonProtocolLoaded` + `ProtocolCoreSubCtxs` + the 3 Bug25 atoms (`new`,
`serialize_addresses`, `bug25ComputeMacAtom`). -/
theorem bug25_signal_message_new_sym_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hnp : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl ctx)
    (hcode_new : ctx ⊢ CodeAtomLoaded signalMessageNewAtom pl)
    (hcode_ser : ctx ⊢ CodeAtomLoaded serializeAddressesAtom pl)
    (hcode_mac : ctx ⊢ CodeAtomLoaded bug25ComputeMacAtom pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q
      phdrAddr phnum γ).Ctx)
    (hsym_new : pl.symAddr signalMessageNewSym =
      pl.atomAddr signalMessageNewAtom.id := by decide)
    (hmac_addr : pl.atomAddr
        rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId =
      pl.atomAddr bug25ComputeMacAtom.id := by decide)
    (hnoVen_new : ∀ off, pl.veneerAt signalMessageNewAtom.id off = none)
    (hnoVen_mac : ∀ off, pl.veneerAt bug25ComputeMacAtom.id off = none) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q
      phdrAddr phnum γ
    ∀ (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
        remoteIkPtr pqMsgPtr sretPtr : BitVec 64)
      (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac) (ver : BitVec 8)
      (macKey : BitVec 256) (addrOwn : SepProp)
      (serializedAddrs : Option (List (BitVec 8))) (srk : PublicKey)
      (counter prevCounter : BitVec 32) (ct pqMsg : List (BitVec 8))
      (localIk remoteIk : IdentityKey) (pa sa : Nat),
      OtrValidAddrs m.Block localAddrOptPtr remoteAddrPtr serializedAddrs
        addrOwn →
      AbiCallOk onExit (pl.symAddr signalMessageNewSym) ctx
        (signalMessageNewCallSpec realCrypto.F m.Heap m.Block macKeyPtr
          localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr
          pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey
          addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk
          remoteIk pa sa
          (cliSpqrSendBudgets.signalMsgNewPhys ct.length pqMsg.length)
          (cliSpqrSendBudgets.signalMsgNewSlots ct.length pqMsg.length)
          cliSpqrSendBudgets.signalMsgNewStack (bug25SmBuild realCrypto.F)) := by
  intro onExit m macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
    remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey
    addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk pa
    sa haddr
  have hrt_ctx := nonProtocol_to_runtime hnp
  have hw_ctx := nonProtocol_to_wire hnp
  have hms : m.mallocStackNeed = 4880 := rfl
  have hrs : m.reallocStackNeed = 4960 := rfl
  have hfs : m.freeStackNeed = 1680 := rfl
  have hwire_ext := protocolExtWire_of_loaded hrt hrt_ctx hwire hw_ctx m hm
    (by rw [hrs]; decide)
  have hsha := cli_sha256_compress_of_nonProtocol hfull i Q sp0 γ hnp hm
  have hmc := cli_memcpy_uninit_of_nonProtocol (onExit := onExit) hfull hnp
  have hms_ := cli_memset_uninit_of_nonProtocol (onExit := onExit) hfull hnp
  have hcore_ok := signal_message_new_mutant_core_ok
    (bug25ComputeMacFn realCrypto.F)
    (bug25ComputeMacFn_length realCrypto.F)
    m macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
    remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey
    addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk pa
    sa (haddr.imp id Or.inl) hcode_new hnoVen_new
    (fun pa' sa' => hrt.rust_alloc_ok m pa' sa' hrt_ctx hm)
    (fun ptr sz pa' sa' =>
      dealloc_no_refund_in_runtime_ctx m ptr sz pa' sa' hfull.protocolFull.core
        hrt_ctx hm)
    (hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx)
    (fun pkPtr dq pk pa' sa' =>
      public_key_serialize_sym_ok m pkPtr dq pk pa' sa' hfull.protocolFull.core
        hrt hprot.core hrt_ctx hm)
    hmc
    (fun val vecPtr bufPtr cap bs =>
      prost_encode_varint_cap_code_ok val vecPtr bufPtr cap bs
        (Entails.trans hprot.codecsCore
          (by unfold LibsignalBinary.Proofs.Protocol.CodecsCoreCtx.ProtocolCodecsCoreNoTryFromCtx; sep_cancel)))
    (fun sr sIk rIk mkPtr msgPtr dqS dqR dqK dqM sIkV rIkV mkV msgV pa' sa' => by
      rw [hmac_addr]
      exact bug25_compute_mac_ok realCrypto.F m sr sIk rIk mkPtr msgPtr dqS dqR
        dqK dqM sIkV rIkV mkV msgV pa' sa' hcode_mac hnoVen_mac
        (fun ptr pa1 sa1 => hrt.rust_dealloc_block_ok m ptr 33 pa1 sa1 hrt_ctx hm)
        (fun pkPtr dq pk pa1 sa1 =>
          public_key_serialize_sym_ok m pkPtr dq pk pa1 sa1
            hfull.protocolFull.core hrt hprot.core hrt_ctx hm)
        hsha hmc hms_
        (fun pa1 sa1 outPtr keyPtr dqKey key =>
          hmac_new_from_slice_atom_ok realCrypto.F (m.Heap pa1 sa1) outPtr keyPtr
            dqKey key hprot.crypto hfull.protocolFull.core.no_veneers
            (hsha pa1 sa1) hmc hms_))
    (fun sr sP rP dqS dqR sN rN sD rD pa' sa' =>
      serialize_addresses_atom_ok_of_code m sr sP rP dqS dqR sN rN sD rD pa' sa'
        hfull.protocolFull.core hrt hwire_ext hprot.core hcode_ser hrt_ctx hm)
    (fun ptr dq hdr =>
      wire_signal_message_encoded_len_ctx_ok ptr dq hdr hprot.codecsCore)
  rw [hsym_new]
  refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_) hcore_ok
  · dsimp only [OtrEncryptMutant.signalMessageNewCallSpecOf,
      signalMessageNewCallSpec, smNewStackNeed, cliSpqrSendBudgets]
    rw [hms, hfs]; decide
  · exact Entails.rfl
  · dsimp only [OtrEncryptMutant.signalMessageNewCallSpecOf,
      signalMessageNewCallSpec, bug25SmBuild, smNewOfMac]
    exact Entails.rfl

/-! ## 3. Certified Fast Wire-Divergence Check (`FastPEParams` + `decide +kernel`) -/

/-- Evaluable `OutgoingTripleRatchet` extracted from `aliceInit0Pair`. -/
noncomputable def aliceOtr0Fast :
    Option (OutgoingTripleRatchet (List (BitVec 8))) :=
  match (Mut.exec OutgoingTripleRatchet.fromSessionState
      aliceInit0Pair.2.session).1 with
  | .ok otr => some otr
  | .error _ => none

theorem aliceOtr0Fast_eq : aliceOtr0Fast = some aliceOtr0 := by
  unfold aliceOtr0Fast
  rw [aliceOtr0_spec.1]

/-- Evaluable `send` wire output under any computable `smBuild`. -/
noncomputable def aliceSt0SendWireFast
    (smBuild : ShaCompress → SignalMessageBuilder) : Option (List (BitVec 8)) :=
  match aliceOtr0Fast with
  | none => none
  | some otr =>
    match otrEncryptPureWith FastPEParams.sha256CompressFast
        mlkem768Hybrid (smBuild FastPEParams.sha256CompressFast)
        otr helloBobBytes FastPEParams.partyAddrsAB
        (coinsTapePad sendCoins0.toList) with
    | .error _ => none
    | .ok (sm, _) =>
      some (wirePrekey :: firstMessageBody aliceInit0Pair.1
        aliceInit0Pair.2.session sm)

theorem aliceSendAddrs0_eq_partyAddrsAB :
    aliceSendAddrs0 = FastPEParams.partyAddrsAB := by
  have h1 := LibsignalBinary.Proofs.Cli.MainBridge5.serializeAddrs_send_for
    realPEParams (partyAddress .A) (partyAddress .B)
    LibsignalBinary.Proofs.Cli.AddressParamDefs.validAddressPair_partyAddress .A
  have h2 := FastPEParams.fastSendAddrs_eq realPEParams .A
  dsimp only [FastPEParams.fastSendAddrs] at h2
  change _ = (CryptoVerification.E2E.pqxdhSessionParams realPEParams).sendAddrs
    CryptoGames.Party.A at h1
  rw [← h2] at h1
  exact h1

/-- Any `smBuild` whose fast-evaluated `aliceSt0` `send` wire differs from
`cleanAliceSend0Pair.2` produces a distinct live wire from clean `v0.105.4`. -/
theorem aliceSt0_send_smBuild_ne_clean
    (smBuild : ShaCompress → SignalMessageBuilder)
    {smMut : SignalMessage} {otrMut : OutgoingTripleRatchet (List (BitVec 8))}
    (heval : otrEncryptPureWith realCrypto.F realPqxdhPrims.K
      (smBuild realCrypto.F) aliceOtr0 helloBobBytes aliceSendAddrs0
      (coinsTapePad sendCoins0.toList) = .ok (smMut, otrMut))
    (hne : (aliceSt0SendWireFast smBuild == some cleanAliceSend0Pair.2) =
      false) :
    wirePrekey :: firstMessageBody aliceInit0Pair.1 aliceInit0Pair.2.session
      smMut ≠ cleanAliceSend0Pair.2 := by
  have heq_fast :
      aliceSt0SendWireFast smBuild =
        some (wirePrekey :: firstMessageBody aliceInit0Pair.1
          aliceInit0Pair.2.session smMut) := by
    unfold aliceSt0SendWireFast
    rw [aliceOtr0Fast_eq, ← aliceSendAddrs0_eq_partyAddrsAB,
      FastPEParams.sha256CompressFast_eq, mlkem768Hybrid_eq]
    dsimp only
    change (match otrEncryptPureWith realCrypto.F realPqxdhPrims.K
        (smBuild realCrypto.F) aliceOtr0 helloBobBytes aliceSendAddrs0
        (coinsTapePad sendCoins0.toList) with
      | .error _ => none
      | .ok (sm, _) =>
        some (wirePrekey :: firstMessageBody aliceInit0Pair.1
          aliceInit0Pair.2.session sm)) = _
    rw [heval]
  intro hEq
  rw [heq_fast, hEq, beq_self_eq_true] at hne
  exact Bool.noConfusion hne

/-- `Natural/Bug25` produces a strictly different `aliceSt0` `send` wire
(different trailing 8-byte MAC tag) from clean `v0.105.4`. -/
theorem bug25_aliceSt0_send_fast_ne :
    (aliceSt0SendWireFast bug25SmBuild == some cleanAliceSend0Pair.2) = false := by
  decide +kernel

theorem bug25_aliceSt0_send_ne_clean
    {smMut : SignalMessage} {otrMut : OutgoingTripleRatchet (List (BitVec 8))}
    (heval : otrEncryptPureWith realCrypto.F realPqxdhPrims.K
      (bug25SmBuild realCrypto.F) aliceOtr0 helloBobBytes aliceSendAddrs0
      (coinsTapePad sendCoins0.toList) = .ok (smMut, otrMut)) :
    wirePrekey :: firstMessageBody aliceInit0Pair.1 aliceInit0Pair.2.session
      smMut ≠ cleanAliceSend0Pair.2 :=
  aliceSt0_send_smBuild_ne_clean bug25SmBuild heval bug25_aliceSt0_send_fast_ne

end BugInjection.Proofs.Computational.Tier1a.SignalMsgNewWiring
