/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5WireMsg1Decomp
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.CoreKeysAddr

/-!
# `SignalMessage::serialize_addresses` (`Protocol.CodecsWireMsg1`)

Proves the `0-sorry` layout-generic `AbiCallOk` contract `serialize_addresses_atom_ok` for `P053`
(`SignalMessage::serialize_addresses`) and defines `serializeProtocolAddresses` and `OtrAddressesOwn`
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk Reaches
  CodeAtomLoaded emp ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_nil ptsTo_append
  ptsToUninit_add sepConj_assoc sepExists sepExists_intro
  pure_sepConj_intro_left)
open AtomSep.ABI.V2 (CallSpec CallSig FnSpecAt fnSpecAt_of_abiCallOk
  atomVeneersLoaded_of_noVeneers)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (V4CallSpec Val SymId)
open ProofLib.Arm64.V4 (Arm64EnvCtx aapcs64CallConv aapcs64Sret
  aapcs64SretCallSig FrameChunksAbLayout)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked aapcs64GprVals mkV4SretSpec
  arm64ExtSound_empty arm64ExtSound_withCall arm64ExtSound_withCall_abiCallOk_gpr
  arm64ProgLinked_empty arm64ProgLinked_add abiCallOk_of_wpProgCall_gpr
  wpProgOps_call_ext_sret_bupd)
open ProofLib.Arm64.V5.Arm64EnvCtx (withCall_self withCall_prev)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec)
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
  serviceIdParseSym serviceIdParseSpec service_id_parse_sym_ok)
open GeneratedLean.VDec.ProtoV5WireMsg1Decomp (protoWireMsg1_cc protoWireMsg1_ccTable
  protoWireMsg1_hints protoWireMsg1_l2 protoWireMsg1_lowerSoundWith)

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

private def wireMsg1RustNoAllocSym : String :=
  "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"

private def wireMsg1RustAllocSym : String :=
  "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"

private def serviceIdParseV4Spec (dqStr : Dfrac) (str : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4SretSpec 1 2
    (fun sretPtr xs =>
      match xs with
      | [strPtr, len] =>
        ⌜len = BitVec.ofNat 64 str.length ∧ str.length < 2 ^ 63 ∧
          sretPtr.toNat + 17 ≤ 2 ^ 64 ∧ strPtr.toNat + str.length ≤ 2 ^ 64⌝ ∗
        ptsToUninit sretPtr 17 ∗ ptsTo strPtr dqStr str
      | _ => ⌜False⌝)
    (fun sretPtr xs =>
      match xs with
      | [strPtr, _] =>
        ServiceIdOptOwn sretPtr .full (serviceIdParse uuidTryParse str) ∗
        ptsTo strPtr dqStr str
      | _ => ⌜False⌝)

private theorem serviceIdParseV4_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (dqStr : Dfrac) (str : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl) (wire : ProtocolExtWire onExit pl ctx m)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr serviceIdParseSym)
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (aapcs64SretCallSig 2 1104 .sysv)
        (serviceIdParseV4Spec dqStr str)) := by
  apply fnSpecAt_of_abiCallOk
  apply AbiCallOk.of_exact_stack; intro rb hsp
  have hok := service_id_parse_sym_ok rb.x8 rb.x0 dqStr str hpl wire hcore rb 1104 hsp (Nat.le_refl _)
  have hgprs : AtomSep.ABI.V2.RegLoc.gprs 2 = [.x 0, .x 1] := rfl
  refine Reaches.mono_pre ?_ (Reaches.mono_post (fun _ => ?_) hok) <;>
  · dsimp only [CallSpec.toAbiSpec, ProofLib.Arm64.V4.V4CallSpec.toCallSpec, aapcs64SretCallSig,
      serviceIdParseV4Spec, mkV4SretSpec, mkV4GprSpec, CallSig.readArgs, CallSig.readRets,
      serviceIdParseSpec]
    rw [hgprs]
    dsimp only [List.cons_append, List.nil_append, List.map, AtomSep.ABI.V2.RegLoc.read,
      AtomSep.ABI.V2.readGpr8, ProofLib.Arm64.V4.abiValToValExact,
      ProofLib.Arm64.V4.Bridges.matchGprList, List.reverse, List.reverseAux]
    sep_cancel

private def rustNoAllocShimV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp)

private abbrev rustAllocPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [reqBv, alignBv] =>
    ⌜1 ≤ reqBv.toNat ∧ reqBv.toNat ≤ MAX_MALLOC_REQ ∧
      alignBv.toNat ≤ 16 ∧ alignBv.toNat ≤ reqBv.toNat ∧
      mallocPhysCost reqBv.toNat ≤ physAvail ∧ mallocSlotsCost reqBv.toNat ≤ slotsAvail⌝ ∗
    m.Heap physAvail slotsAvail
  | _ => ⌜False⌝

private abbrev rustAllocPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat)
    (xs rs : List (BitVec 64)) : SepProp :=
  match xs, rs with
  | [reqBv, _], [ptr] =>
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + reqBv.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + reqBv.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr reqBv.toNat ∗ m.Block ptr reqBv.toNat ∗
    m.Heap (physAvail - mallocPhysCost reqBv.toNat) (slotsAvail - mallocSlotsCost reqBv.toNat)
  | _, _ => ⌜False⌝

private def rustAllocV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 3 2 1 (rustAllocPre m physAvail slotsAvail) (rustAllocPost m physAvail slotsAvail)

private def wireMsg1SymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr serviceIdParseSym
  | 1 => pl.symAddr wireMsg1RustNoAllocSym
  | 2 => pl.symAddr wireMsg1RustAllocSym
  | _ => pl.atomAddr serializeAddressesAtom.id

private def wireMsg1StackOf (mallocStackNeed : Nat) : SymId → Nat
  | 0 => 1104
  | 1 => 0
  | 2 => mallocStackNeed
  | _ => 128 + Nat.max 1104 mallocStackNeed

private def wireMsg1Ext {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dqS dqR : Dfrac) (sName rName : List (BitVec 8))
    (physAvail slotsAvail : Nat) : Arm64EnvCtx :=
  ProofLib.Arm64.V5.Arm64EnvCtx.withCall
    (ProofLib.Arm64.V5.Arm64EnvCtx.withCall
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall
        (ProofLib.Arm64.V5.Arm64EnvCtx.withCall
          (Arm64EnvCtx.empty (wireMsg1SymAddr pl) protoWireMsg1_ccTable)
          0 1 (serviceIdParseV4Spec dqS sName))
        0 1 (serviceIdParseV4Spec dqR rName))
      1 2 rustNoAllocShimV4Spec)
    2 3 (rustAllocV4Spec m physAvail slotsAvail)

private def wireMsg1Prog : MidProg :=
  MidProg.add MidProg.empty 3
    { fn := protoWireMsg1_l2
      cc := 0
      abPred := FrameChunksAbLayout protoWireMsg1_hints.frameSize protoWireMsg1_hints.chunks }

private theorem wireMsg1_ext_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (dqS dqR : Dfrac) (sName rName : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (wire : ProtocolExtWire onExit pl ctx m)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    Arm64ExtSound onExit ctx (wireMsg1Ext m dqS dqR sName rName physAvail slotsAvail)
      (wireMsg1StackOf m.mallocStackNeed) .sysv := by
  have hcc1 : protoWireMsg1_ccTable.lookup 1 = some (aapcs64Sret 2) := by decide
  have hcc2 : protoWireMsg1_ccTable.lookup 2 = some (aapcs64CallConv 0 0 0 0 false) := by decide
  have hcc3 : protoWireMsg1_ccTable.lookup 3 = some (aapcs64CallConv 2 1 0 0 false) := by decide
  have h0 : Arm64ExtSound onExit ctx
      (Arm64EnvCtx.empty (wireMsg1SymAddr pl) protoWireMsg1_ccTable)
      (wireMsg1StackOf m.mallocStackNeed) .sysv :=
    arm64ExtSound_empty _ _ _
  have h1 := arm64ExtSound_withCall (sym := 0) (ccId := 1) (cc := aapcs64Sret 2)
    (sig := aapcs64SretCallSig 2 1104 .sysv)
    h0 hcc1 (by simp [wireMsg1StackOf]) (serviceIdParseV4_fnSpecAt dqS sName hpl wire hcore)
  have h2 := arm64ExtSound_withCall (sym := 0) (ccId := 1) (cc := aapcs64Sret 2)
    (sig := aapcs64SretCallSig 2 1104 .sysv)
    h1 hcc1 (by simp [wireMsg1StackOf]) (serviceIdParseV4_fnSpecAt dqR rName hpl wire hcore)
  have h3 := arm64ExtSound_withCall_abiCallOk_gpr (sym := 1) (ccId := 2) (nArgs := 0) (nRets := 0)
    (preFn := fun _ => emp) (postFn := fun _ _ => emp)
    h2 hcc2 (by simp [rustNoAllocShimSpec, wireMsg1StackOf])
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (rt.rust_no_alloc_shim_ok (onExit := onExit) hrt) (by decide) (by decide)
  exact arm64ExtSound_withCall_abiCallOk_gpr (sym := 2) (ccId := 3) (nArgs := 2) (nRets := 1)
    (preFn := rustAllocPre m physAvail slotsAvail) (postFn := rustAllocPost m physAvail slotsAvail)
    h3 hcc3 (by simp [rdlAllocSpec, wireMsg1StackOf])
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (rt.rust_alloc_ok m physAvail slotsAvail hrt hm) (by decide) (by decide)

private theorem wireMsg1_prog_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (dqS dqR : Dfrac) (sName rName : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (wire : ProtocolExtWire onExit pl ctx m)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcode : ctx ⊢ CodeAtomLoaded serializeAddressesAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    Arm64ProgLinked onExit ctx wireMsg1Prog
      (wireMsg1Ext m dqS dqR sName rName physAvail slotsAvail)
      (wireMsg1StackOf m.mallocStackNeed) .sysv := by
  refine arm64ProgLinked_add (cc := protoWireMsg1_cc)
    (arm64ProgLinked_empty (wireMsg1_ext_sound m dqS dqR sName rName physAvail slotsAvail
      hpl rt wire hcore hrt hm))
    (by rfl) ?_
  intro envCtx hSym hInd hCc hCalls
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded serializeAddressesAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  have hLo := protoWireMsg1_lowerSoundWith onExit pl ctx envCtx
    (Nat.max 1104 m.mallocStackNeed) (fun d => wireMsg1StackOf m.mallocStackNeed d.sym)
    hcode hVen
    (by
      intro d hd
      simp only [protoWireMsg1_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> simp [wireMsg1StackOf])
    (by
      intro desc calleeCc sig spec hmem hlookup hsig hcall
      simp only [protoWireMsg1_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl <;>
        exact ⟨rfl, by
          simpa [wireMsg1Ext, ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty,
            wireMsg1SymAddr, serviceIdParseSym, wireMsg1RustNoAllocSym, wireMsg1RustAllocSym,
            AtomSep.ObjLink.LinkPlacement.resolveTarget] using
            hCalls _ _ calleeCc sig spec hlookup hsig hcall⟩)
  exact hLo

private abbrev addrBufRest (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (buf : BitVec 64) (dq : Dfrac) (name : List (BitVec 8)) : SepProp :=
  if cap = 0 then emp
  else if dq = .full then
    ptsToUninit (buf + BitVec.ofNat 64 name.length) (cap - name.length) ∗ block buf cap
  else emp

private def addrUnused (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (name : List (BitVec 8))
    (pad : List (BitVec 8)) (cap : Nat) (buf : BitVec 64) : SepProp :=
  ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ addrBufRest block cap buf dq name ∗
  ptsTo (p + 28#64) dq pad

private theorem vec_buf_borrow {block : BitVec 64 → Nat → SepProp}
    (cap : Nat) (bufPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (hle : bs.length ≤ cap) :
    (if cap = 0 then emp
     else ptsTo bufPtr dq bs ∗
       (if dq = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
        else emp)) =
    (ptsTo bufPtr dq bs ∗ addrBufRest block cap bufPtr dq bs) := by
  by_cases hc : cap = 0
  · subst hc; have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hbs
    simp [addrBufRest, ptsTo_nil]
  · simp [addrBufRest, hc]

private theorem unpack_addr_own {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {dq : Dfrac} {name : List (BitVec 8)} {dev : BitVec 32} {R Q : SepProp}
    (h : ∀ (pad : List (BitVec 8)) (cap : Nat) (buf : BitVec 64),
      p.toNat + 32 ≤ 2 ^ 64 → pad.length = 4 → p.toNat + 24 ≤ 2 ^ 64 →
      name.length ≤ cap → cap < 2 ^ 63 → buf ≠ 0#64 → buf.toNat + cap ≤ 2 ^ 64 →
      (ptsToU64 (p + 8#64) dq buf ∗ ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 name.length) ∗
        ptsTo buf dq name ∗ ptsToU32 (p + 24#64) dq dev ∗
        addrUnused block p dq name pad cap buf ∗ R) ⊢ Q) :
    (ProtocolAddressOwn block p dq name dev ∗ R) ⊢ Q := by
  dsimp only [ProtocolAddressOwn, RustVecU8Own]
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun pad => ?_
  rw [sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨h32, hpad⟩ => ?_
  rw [sepConj_assoc, AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun cap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun buf => ?_
  rw [sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨h24, hle, hcap, hne, hbnd⟩ => ?_
  rw [vec_buf_borrow cap buf dq name hle]
  exact Entails.trans (by unfold addrUnused; sep_perm) (h pad cap buf h32 hpad h24 hle hcap hne hbnd)

private theorem unpack_two_addrs {block : BitVec 64 → Nat → SepProp}
    {p1 p2 : BitVec 64} {dq1 dq2 : Dfrac} {n1 n2 : List (BitVec 8)} {d1 d2 : BitVec 32} {R Q : SepProp}
    (h : ∀ (pad1 : List (BitVec 8)) (cap1 : Nat) (buf1 : BitVec 64)
        (pad2 : List (BitVec 8)) (cap2 : Nat) (buf2 : BitVec 64),
      p1.toNat + 32 ≤ 2 ^ 64 → pad1.length = 4 → p1.toNat + 24 ≤ 2 ^ 64 →
      n1.length ≤ cap1 → cap1 < 2 ^ 63 → buf1 ≠ 0#64 → buf1.toNat + cap1 ≤ 2 ^ 64 →
      p2.toNat + 32 ≤ 2 ^ 64 → pad2.length = 4 → p2.toNat + 24 ≤ 2 ^ 64 →
      n2.length ≤ cap2 → cap2 < 2 ^ 63 → buf2 ≠ 0#64 → buf2.toNat + cap2 ≤ 2 ^ 64 →
      (ptsToU64 (p1 + 8#64) dq1 buf1 ∗ ptsToU64 (p1 + 16#64) dq1 (BitVec.ofNat 64 n1.length) ∗
        ptsTo buf1 dq1 n1 ∗ ptsToU32 (p1 + 24#64) dq1 d1 ∗ addrUnused block p1 dq1 n1 pad1 cap1 buf1 ∗
        ptsToU64 (p2 + 8#64) dq2 buf2 ∗ ptsToU64 (p2 + 16#64) dq2 (BitVec.ofNat 64 n2.length) ∗
        ptsTo buf2 dq2 n2 ∗ ptsToU32 (p2 + 24#64) dq2 d2 ∗ addrUnused block p2 dq2 n2 pad2 cap2 buf2 ∗
        R) ⊢ Q) :
    (ProtocolAddressOwn block p1 dq1 n1 d1 ∗ ProtocolAddressOwn block p2 dq2 n2 d2 ∗ R) ⊢ Q := by
  refine unpack_addr_own fun pad1 cap1 buf1 h1_32 h1_p h1_24 h1_le h1_c h1_ne h1_b => ?_
  refine Entails.trans (by sep_perm) (unpack_addr_own (block := block) (p := p2) (dq := dq2)
    (name := n2) (dev := d2)
    (R := ptsToU64 (p1 + 8#64) dq1 buf1 ∗ ptsToU64 (p1 + 16#64) dq1 (BitVec.ofNat 64 n1.length) ∗
      ptsTo buf1 dq1 n1 ∗ ptsToU32 (p1 + 24#64) dq1 d1 ∗ addrUnused block p1 dq1 n1 pad1 cap1 buf1 ∗ R)
    fun pad2 cap2 buf2 h2_32 h2_p h2_24 h2_le h2_c h2_ne h2_b =>
      Entails.trans (by sep_perm)
        (h pad1 cap1 buf1 pad2 cap2 buf2 h1_32 h1_p h1_24 h1_le h1_c h1_ne h1_b
          h2_32 h2_p h2_24 h2_le h2_c h2_ne h2_b))

private theorem pack_addr_own (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (name : List (BitVec 8)) (dev : BitVec 32)
    (pad : List (BitVec 8)) (cap : Nat) (buf : BitVec 64)
    (h32 : p.toNat + 32 ≤ 2 ^ 64) (hpad : pad.length = 4) (h24 : p.toNat + 24 ≤ 2 ^ 64)
    (hle : name.length ≤ cap) (hcap : cap < 2 ^ 63) (hne : buf ≠ 0#64) (hbnd : buf.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 (p + 8#64) dq buf ∗ ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 name.length) ∗
      ptsTo buf dq name ∗ ptsToU32 (p + 24#64) dq dev ∗
      addrUnused block p dq name pad cap buf) ⊢
    ProtocolAddressOwn block p dq name dev := by
  dsimp only [ProtocolAddressOwn, RustVecU8Own, addrUnused]
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left ⟨h32, hpad⟩ ?_
  sep_cancel
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ buf)
  refine pure_sepConj_intro_left ⟨h24, hle, hcap, hne, hbnd⟩ ?_
  rw [vec_buf_borrow cap buf dq name hle]
  sep_cancel

private theorem kindByte_zext32_ne_two (b : Bool) : BitVec.zeroExtend 32 (kindByte b) ≠ 2#32 := by
  cases b <;> decide

private theorem serialize_addr_bytes_join (p : BitVec 64)
    (sid1 sid2 : Bool × List.Vector (BitVec 8) 16) (d1 d2 : BitVec 8) :
    (ptsTo p .full [kindByte sid1.1] ∗ ptsTo (p + 1#64) .full sid1.2.toList ∗
      ptsTo (p + 17#64) .full [d1] ∗ ptsTo (p + 18#64) .full [kindByte sid2.1] ∗
      ptsTo (p + 19#64) .full sid2.2.toList ∗ ptsTo (p + 35#64) .full [d2]) =
    ptsTo p .full (addrBytes sid1 d1 ++ addrBytes sid2 d2) := by
  have l1 : sid1.2.toList.length = 16 := sid1.2.toList_length
  have l2 : sid2.2.toList.length = 16 := sid2.2.toList_length
  have merge (bs1 bs2 : List (BitVec 8)) (n : Nat) (h1 : bs1.length = n) (h2 : n + bs2.length ≤ 2 ^ 64) :
      (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 n) .full bs2) = ptsTo p .full (bs1 ++ bs2) := by
    rw [ptsTo_append (by omega), h1]
  unfold addrBytes
  rw [← sepConj_assoc, merge [kindByte sid1.1] sid1.2.toList 1 rfl (by omega),
      ← sepConj_assoc, merge _ [d1] 17 (by simp [l1]) (by simp),
      ← sepConj_assoc, merge _ [kindByte sid2.1] 18 (by simp [l1]) (by simp),
      ← sepConj_assoc, merge _ sid2.2.toList 19 (by simp [l1]) (by omega),
      merge _ [d2] 35 (by simp [l1, l2]) (by simp)]
  congr 1; simp [List.append_assoc]

private theorem ptsTo_cons_split (p : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8))
    (h : bs.length = 16) :
    ptsTo p .full (b :: bs) = (ptsTo p .full [b] ∗ ptsTo (p + 1#64) .full bs) := by
  change ptsTo p .full ([b] ++ bs) = _
  rw [ptsTo_append (by simp [h]), List.length_singleton]

private theorem encodeLE_decodeLE_128 (bs : List (BitVec 8)) (h : bs.length = 16) :
    Val.encodeLE .w128 (Val.decodeLE .w128 bs) = bs := by
  dsimp only [Val.encodeLE, Val.decodeLE]
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (Nat.le_of_eq h)]

private theorem ptsToUninit_36_split (p : BitVec 64) :
    ptsToUninit p 36 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 16 ∗ ptsToUninit (p + 17#64) 1 ∗
       ptsToUninit (p + 18#64) 1 ∗ ptsToUninit (p + 19#64) 16 ∗ ptsToUninit (p + 35#64) 1) := by
  rw [ptsToUninit_add (addr := p) (m := 1) (n := 35) (by decide),
      ptsToUninit_add (addr := p + 1#64) (m := 16) (n := 19) (by decide),
      ptsToUninit_add (addr := p + 1#64 + 16#64) (m := 1) (n := 18) (by decide),
      ptsToUninit_add (addr := p + 1#64 + 16#64 + 1#64) (m := 1) (n := 17) (by decide),
      ptsToUninit_add (addr := p + 1#64 + 16#64 + 1#64 + 1#64) (m := 16) (n := 1) (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem ptsTo_split_16_8_8 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 16) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 8) ∗ ptsTo (p + 8#64) .full (bs.drop 8)) := by
  conv_lhs => rw [← List.take_append_drop 8 bs]
  rw [ptsTo_append (by simp [h]), List.length_take_of_le (by omega)]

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
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 3) (ccId := 0) (nArgs := 3) (nRets := 0)
    (wireMsg1_prog_linked m dqS dqR sName rName physAvail slotsAvail hpl rt wire hcore hcode hrt hm)
    rfl (Nat.le_refl _)
    (fun xs =>
      ⌜xs = [sretPtr, senderPtr, recipientPtr] ∧
        sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
        mallocPhysCost 36 ≤ physAvail ∧ mallocSlotsCost 36 ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 24 ∗
      ProtocolAddressOwn m.Block senderPtr dqS sName sDev ∗
      ProtocolAddressOwn m.Block recipientPtr dqR rName rDev ∗
      m.Heap physAvail slotsAvail)
    (fun _ _ =>
      ProtocolAddressOwn m.Block senderPtr dqS sName sDev ∗
      ProtocolAddressOwn m.Block recipientPtr dqR rName rDev ∗
      SerializeAddressesPost m sretPtr
        (serializeProtocolAddresses uuidTryParse sName sDev rName rDev) physAvail slotsAvail)
    (fun rb => by
      dsimp only [serializeAddressesSpec, aapcs64GprVals]
      refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hsret, hp, hs⟩ => ?_
      exact pure_sepConj_intro_left ⟨by subst hx0 hx1 hx2; rfl, hsret, hp, hs⟩ Entails.rfl)
    (fun _ _ => Entails.rfl)
    ?_ (by decide) (by decide)
  intro xs hlen
  rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 16) (by decide)]
  prog_materialize (sretPtr + 8#64); intro stail hstail
  prog_inline; intro ab hab
  dsimp only [List.map]
  rw [sepConj_assoc, AtomSep.sepConj_comm ctx, sepConj_assoc, sepConj_assoc,
      AtomSep.sepConj_comm (ptsTo (sretPtr + 8#64) .full stail), sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hxs, hsret24, hphys, hslots⟩ => ?_
  subst hxs
  have halloc : ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep
      protoWireMsg1_l2.allocas ab = (⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 64 ∗ emp) := rfl
  refine Entails.trans (Q := ⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗
      (ProtocolAddressOwn m.Block senderPtr dqS sName sDev ∗
       ProtocolAddressOwn m.Block recipientPtr dqR rName rDev ∗
       ptsToUninit (ab 0) 64 ∗ m.Heap physAvail slotsAvail ∗
       ptsToUninit sretPtr 8 ∗ ptsTo (sretPtr + 8#64) .full stail))
    (by rw [halloc]; sep_cancel) ?_
  refine AtomSep.pure_sepConj_elim_left fun hab64 => ?_
  refine unpack_two_addrs fun sPad sCap sBuf rPad rCap rBuf
      hs32 hsPad4 hsHdr24 hsLe hsCap63 hsBufNe hsBufBnd
      hr32 hrPad4 hrHdr24 hrLe hrCap63 hrBufNe hrBufBnd => ?_
  have hp1_bnd : (ab 0 + 44#64).toNat + 17 ≤ 2 ^ 64 := by bv_omega
  have hcallS : (wireMsg1Ext m dqS dqR sName rName physAvail slotsAvail).calls 0 1
      (serviceIdParseV4Spec dqS sName) :=
    withCall_prev (withCall_prev (withCall_prev (withCall_self _ _ _ _)))
  have hcallR : (wireMsg1Ext m dqS dqR sName rName physAvail slotsAvail).calls 0 1
      (serviceIdParseV4Spec dqR rName) :=
    withCall_prev (withCall_prev (withCall_self _ _ _ _))
  have hcallShim : (wireMsg1Ext m dqS dqR sName rName physAvail slotsAvail).calls 1 2
      rustNoAllocShimV4Spec :=
    withCall_prev (withCall_self _ _ _ _)
  have hcallAlloc : (wireMsg1Ext m dqS dqR sName rName physAvail slotsAvail).calls 2 3
      (rustAllocV4Spec m physAvail slotsAvail) :=
    withCall_self _ _ _ _
  have hpackS := pack_addr_own m.Block senderPtr dqS sName sDev sPad sCap sBuf
    hs32 hsPad4 hsHdr24 hsLe hsCap63 hsBufNe hsBufBnd
  have hpackR := pack_addr_own m.Block recipientPtr dqR rName rDev rPad rCap rBuf
    hr32 hrPad4 hrHdr24 hrLe hrCap63 hrBufNe hrBufBnd
  prog_alloca_split (ab 0) into [16, 16, 12, 17, 3]
  wp_erased_enter_l2
  prog_steps_block
  prog_ext_call! hcallS => _
  · exact ⟨rfl, by omega, hp1_bnd, by omega⟩
  cases hsParse : serviceIdParse uuidTryParse sName with
  | none =>
    have hserNone : serializeProtocolAddresses uuidTryParse sName sDev rName rDev = none := by
      simp [serializeProtocolAddresses, hsParse]
    rw [hserNone]; dsimp only [ServiceIdOptOwn, SerializeAddressesPost]
    rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun tail16 => ?_
    rw [sepConj_assoc, sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun ⟨_, htail16⟩ => ?_
    rw [ptsTo_cons_split _ 2#8 tail16 htail16]
    prog_steps_block
    prog_branch_true by decide
    wp_erased_enter_l2
    prog_steps_block
    rw [← ptsTo_cons_split _ 2#8 tail16 htail16]
    prog_reclaim
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, Val.encodeLE, Val.as64]
    refine Entails.trans ?_ (AtomSep.sepConj_mono hpackS
      (AtomSep.sepConj_mono hpackR (sepExists_intro _ stail)))
    sep_cancel
  | some sid1 =>
    dsimp only [ServiceIdOptOwn, ServiceIdAt]
    rw [sepConj_assoc, sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun _ => ?_
    have hl1 : sid1.2.toList.length = 16 := sid1.2.toList_length
    rw [ptsTo_cons_split _ (kindByte sid1.1) sid1.2.toList hl1]
    prog_steps_block
    prog_branch_false by simp [kindByte_zext32_ne_two]
    wp_erased_enter_l2
    prog_steps_block
    rw [encodeLE_decodeLE_128 sid1.2.toList hl1,
        ← ptsTo_cons_split _ (kindByte sid1.1) sid1.2.toList hl1]
    refine wpProgOps_call_ext_sret_bupd (hNone := rfl) (hExt := hcallR)
      (sretPtr := ab 0 + 44#64) (xs := [rBuf, BitVec.ofNat 64 rName.length])
      (hArgs := rfl) (hLen := rfl)
      (F := ptsTo (ab 0) .full sid1.2.toList ∗ ptsTo sBuf dqS sName ∗
        ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 12 ∗
        ptsToUninit (ab 0 + 61#64) 3 ∗
        ptsToU64 (recipientPtr + 8#64) dqR rBuf ∗
        ptsToU64 (recipientPtr + 16#64) dqR (BitVec.ofNat 64 rName.length) ∗
        ptsToU32 (recipientPtr + 24#64) dqR rDev ∗
        addrUnused m.Block recipientPtr dqR rName rPad rCap rBuf ∗
        ptsToU64 (senderPtr + 8#64) dqS sBuf ∗
        ptsToU64 (senderPtr + 16#64) dqS (BitVec.ofNat 64 sName.length) ∗
        ptsToU32 (senderPtr + 24#64) dqS sDev ∗
        addrUnused m.Block senderPtr dqS sName sPad sCap sBuf ∗
        m.Heap physAvail slotsAvail ∗ ptsToUninit sretPtr 8 ∗ ptsTo (sretPtr + 8#64) .full stail)
      (by
        have hdem : ptsTo (ab 0 + 44#64) .full (kindByte sid1.1 :: sid1.2.toList) ⊢
            |==> ptsToUninit (ab 0 + 44#64) 17 :=
          AtomSep.stackFrame_ptsTo_to_uninit_len (by simp [hl1])
        refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono hdem Entails.rfl)) ?_
        refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.bupd_frame_r _ _)) ?_
        refine Entails.trans (AtomSep.bupd_frame_l _ _) ?_
        refine AtomSep.bupd_mono ?_
        dsimp only
        sep_cancel
        exact ⟨rfl, by omega, hp1_bnd, by omega⟩)
      ?_
    cases hrParse : serviceIdParse uuidTryParse rName with
    | none =>
      have hserNone : serializeProtocolAddresses uuidTryParse sName sDev rName rDev = none := by
        simp [serializeProtocolAddresses, hsParse, hrParse]
      rw [hserNone]; dsimp only [ServiceIdOptOwn, SerializeAddressesPost]
      rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_left]
      refine AtomSep.sepExists_elim fun tail16 => ?_
      rw [sepConj_assoc, sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun ⟨_, htail16⟩ => ?_
      rw [ptsTo_cons_split _ 2#8 tail16 htail16]
      prog_steps_block
      prog_branch_false by decide
      wp_erased_enter_l2
      prog_steps_block
      rw [← ptsTo_cons_split _ 2#8 tail16 htail16]
      prog_reclaim
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, Val.encodeLE, Val.as64]
      refine Entails.trans ?_ (AtomSep.sepConj_mono hpackS
        (AtomSep.sepConj_mono hpackR (sepExists_intro _ stail)))
      sep_cancel
    | some sid2 =>
      have hserSome : serializeProtocolAddresses uuidTryParse sName sDev rName rDev =
          some (addrBytes sid1 (sDev.truncate 8) ++ addrBytes sid2 (rDev.truncate 8)) := by
        simp [serializeProtocolAddresses, hsParse, hrParse]
      rw [hserSome]; dsimp only [ServiceIdOptOwn, ServiceIdAt, SerializeAddressesPost]
      rw [sepConj_assoc, sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun _ => ?_
      have hl2 : sid2.2.toList.length = 16 := sid2.2.toList_length
      rw [ptsTo_cons_split _ (kindByte sid2.1) sid2.2.toList hl2]
      prog_steps_block
      prog_branch_true by simp [kindByte_zext32_ne_two]
      wp_erased_enter_l2
      prog_steps_block
      rw [encodeLE_decodeLE_128 sid2.2.toList hl2,
          ← ptsTo_cons_split _ (kindByte sid2.1) sid2.2.toList hl2]
      prog_ext_call! hcallShim => _
      prog_steps_block
      prog_ext_call! hcallAlloc => bufPtr
      rw [sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun ⟨hbuf_ne, _, _, hbuf_bnd⟩ => ?_
      prog_steps_block
      prog_branch_false by simp [hbuf_ne]
      wp_erased_enter_l2
      have h36n : (36#64 : BitVec 64).toNat = 36 := rfl
      rw [h36n] at hbuf_bnd ⊢
      rw [ptsToUninit_36_split bufPtr, ptsTo_split_16_8_8 (sretPtr + 8#64) stail hstail]
      have hsret16 : sretPtr + 8#64 + 8#64 = sretPtr + 16#64 := by bv_omega
      have hstail_take : (stail.take 8).length = 8 := by simp [hstail]
      have hstail_drop : (stail.drop 8).length = 8 := by simp [hstail]
      rw [hsret16]
      prog_steps_block
      prog_reclaim
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, ProofLib.V4.MemW.bytes]
      simp only [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hl1),
        List.take_of_length_le (Nat.le_of_eq hl2),
        encodeLE_decodeLE_128 _ hl1, encodeLE_decodeLE_128 _ hl2]
      dsimp only [Val.encodeLE, Val.as64, Val.asInt]
      simp only [dite_true]
      refine Entails.trans ?_ (AtomSep.sepConj_mono hpackS
        (AtomSep.sepConj_mono hpackR (sepExists_intro _ bufPtr)))
      sep_cancel
      · exact ⟨hsret24, by simp [addrBytes], hbuf_ne, hbuf_bnd⟩
      · rw [← serialize_addr_bytes_join bufPtr sid1 sid2 (sDev.truncate 8) (rDev.truncate 8)]
        sep_cancel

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
