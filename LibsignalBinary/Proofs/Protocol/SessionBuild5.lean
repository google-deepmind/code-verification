/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild5a -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5WithSenderChainDecomp
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild1

/-!
# `SessionState::with_sender_chain` (`Protocol.SessionBuild5`, `P064`)

ProofLib V5 verification of `P064` `SessionState::with_sender_chain` (`0x2657c4`, `133` insns)
using `GeneratedLean.VDec.ProtoV5WithSenderChainDecomp`, proving `session_state_with_sender_chain_atom_ok`
and `session_state_with_sender_chain_sym_ok`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionBuild5

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk
  CodeAtomLoaded RODataAtomLoaded
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
  sepExists sepExists_intro sepExists_elim emp_sepConj sepConj_emp
  sepConj_mono_left sepConj_mono_right sepImp_mp_symm pure_sepConj_elim_left
  bupd_mono bupd_frame_l bupd_frame_r bupd_intro
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (CallSig FnSpecAt)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rustDeallocSym rdlAllocSpec
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (PublicKey PrivateKey KeyPair ChainKey)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore
  ProtocolAllocDropCtx ProtocolCoreCtx ProtocolSessionCoreCtx
  ro_alias_cst16_off1c0
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord
  RustVecU8Own PublicKeyAt PrivateKeyAt KeyPairAt ChainKeyAt
  ProtoChainKeyData ProtoChainData ProtoMessageKeyData ProtoSessionData
  OptProtoChainKeyOwn ProtoChainOwn OptProtoChainOwn
  VecProtoMessageKeyOwn VecProtoChainOwn
  OptPendingPreKeyOwn OptPendingKyberOwn SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  sessionWithSenderChainAtom sessionStateWithSenderChainSpec
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  publicKeySerializeSym privateKeySerializeSym
  publicKeySerializeSpec privateKeySerializeSpec
  BoxSliceRegsOwn public_key_serialize_sym_ok private_key_serialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueVecMkAtom dropGlueVecMkSpec freeBlockNoRefundSpec
  drop_glue_vec_message_key_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp ofNat64_eq_zero_iff
  reloc_sessionStructure memcpy_in_rt
)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (leBytes128_pair32)
open LibsignalBinary.Proofs.Protocol.SessionBuild5a (
  sessionStateWithSenderChainSym
  sessionStateWithSenderChainPhysNeed sessionStateWithSenderChainSlotsNeed
  sessionStateWithSenderChainStackNeed
  SessionSenderFrame
  dealloc_no_refund_in_rt slt_one_eq_true_iff exact_vecU8_own
)
open LibsignalBinary.Generated.Protocol (
  cst16_off170Atom cst16_off1c0Atom cst16_off1c0AtomId
)
open ProofLib.V4 (Val SymId CallConvId CallConv V4CallSpec wpBlockTerm)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx Arm64CallCfg arm64V4Arch
  readCallConvArgs readCallConvRets
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (
  MidProg wpProgCall progArch midAllocaRes
  wpProgTerm_tailCall_materialize_uninit
)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked
  abiCallOk_of_wpProgCall_ctx abiCallOk_seam_fnSpecAt mkV4SretSpec
  wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr1 wpProgOps_call_ext_gpr2
  wpProgOps_call_ext_gpr0_bupd wpProgOps_call_ext_sret
)
open GeneratedLean.VDec.ProtoV5WithSenderChainDecomp (
  protoWithSenderChain_cc protoWithSenderChain_ccTable protoWithSenderChain_hints
)

/-! ## 1. Pure & Separation-Logic Helpers -/

private theorem add_off_bnd {p : BitVec 64} {off k : Nat}
    (hp : p.toNat + 344 ≤ 2 ^ 64) (ho : off < 2 ^ 64 := by decide)
    (hk : off + k ≤ 344 := by decide) :
    (p + BitVec.ofNat 64 off).toNat + k ≤ 2 ^ 64 := by
  by_cases hk0 : k = 0
  · subst hk0; have := (p + BitVec.ofNat 64 off).isLt; omega
  · have hoff : (BitVec.ofNat 64 off).toNat = off := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho]
    have hlt : p.toNat + (BitVec.ofNat 64 off).toNat < 2 ^ 64 := by rw [hoff]; omega
    rw [BitVec.toNat_add_of_lt hlt, hoff]; omega

/-! ## 2. V5 External Environment, `MidProg`, & `Arm64ProgLinked` -/

private def senderSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rustNoAllocShimSym
  | 1 => pl.symAddr rustAllocSym
  | 2 => pl.symAddr publicKeySerializeSym
  | 3 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 4 => pl.symAddr "memcpy"
  | 5 => pl.symAddr privateKeySerializeSym
  | 6 => pl.symAddr rustDeallocSym
  | 7 => pl.atomAddr dropGlueVecMkAtom.id
  | 8 => pl.atomAddr cst16_off1c0AtomId
  | 9 => pl.atomAddr sessionWithSenderChainAtom.id
  | _ => 0#64

private def senderStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : SymId → Nat
  | 0 => 0
  | 1 => m.mallocStackNeed
  | 2 => 32 + m.mallocStackNeed
  | 3 => 0
  | 4 => 0
  | 5 => 32 + m.mallocStackNeed
  | 6 => m.freeStackNeed
  | 7 => 48 + m.freeStackNeed
  | 9 => 176 + Nat.max m.mallocStackNeed m.freeStackNeed
  | _ => 0

private def shimV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 1 0 0 (fun _ => emp) (fun _ _ => emp)

private def allocV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 2 1
    (fun xs => match xs with
      | [sz, al] =>
          ⌜1 ≤ sz.toNat ∧ sz.toNat ≤ MAX_MALLOC_REQ ∧ al.toNat ≤ 16 ∧ al.toNat ≤ sz.toNat ∧
            mallocPhysCost sz.toNat ≤ pa ∧ mallocSlotsCost sz.toNat ≤ sa⌝ ∗
          m.Heap pa sa
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [sz, _], [p] =>
          ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + sz.toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit p sz.toNat ∗ m.Block p sz.toNat ∗
          m.Heap (pa - mallocPhysCost sz.toNat) (sa - mallocSlotsCost sz.toNat)
      | _, _ => ⌜False⌝)

private def pubSerV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey) (pa sa : Nat) :
    V4CallSpec SepProp :=
  mkV4GprSpec 3 1 2
    (fun xs => match xs with
      | [a0] =>
          ⌜a0 = pkPtr ∧ mallocPhysCost 33 ≤ pa ∧ mallocSlotsCost 33 ≤ sa⌝ ∗
          PublicKeyAt pkPtr dqPk pk ∗ m.Heap pa sa
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0, r1] =>
          PublicKeyAt pkPtr dqPk pk ∗
          BoxSliceRegsOwn m.Block r0 r1 pk.serialize ∗
          m.Heap (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33)
      | _ => ⌜False⌝)

private def falseV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 4 2 1 (fun _ => ⌜False⌝) (fun _ _ => emp)

private def memcpyV4Spec (dq : Dfrac) (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 5 3 0
    (fun xs => match xs with
      | [dst, src, n] =>
          ⌜bs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit dst n.toNat ∗ ptsTo src dq bs
      | _ => ⌜False⌝)
    (fun xs _ => match xs with
      | [dst, src, _] => ptsTo dst .full bs ∗ ptsTo src dq bs
      | _ => ⌜False⌝)

private def privSerV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr skPtr : BitVec 64) (dqSk : Dfrac) (sk : PrivateKey)
    (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4SretSpec 6 1
    (fun sret xs => match xs with
      | [a0] =>
          ⌜sret = sretPtr ∧ a0 = skPtr ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
            mallocPhysCost 32 ≤ pa ∧ mallocSlotsCost 32 ≤ sa⌝ ∗
          ptsToUninit sretPtr 24 ∗ PrivateKeyAt skPtr dqSk sk ∗ m.Heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ =>
      PrivateKeyAt skPtr dqSk sk ∗
      RustVecU8Own m.Block sretPtr .full sk.bytes.toList ∗
      m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))

private def deallocV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 5 3 0
    (fun xs => match xs with
      | [a0, _, _] =>
          ⌜a0 = ptr ∧ ptr ≠ 0#64⌝ ∗
          ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ => m.Heap pa sa)

private def dropVecMkV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (mks : List ProtoMessageKeyData)
    (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 7 1 0
    (fun xs => match xs with
      | [a0] => ⌜a0 = hdrPtr⌝ ∗ VecProtoMessageKeyOwn m.Block hdrPtr .full mks ∗ m.Heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ => ptsToUninit hdrPtr 24 ∗ m.Heap pa sa)

private def senderExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dqKp : Dfrac) (ourKp : KeyPair) : Arm64EnvCtx where
  symAddr := senderSymAddr pl
  calls := fun sym cc sp =>
    match sym with
    | 0 => cc = 1 ∧ sp = shimV4Spec
    | 1 => cc = 2 ∧ ∃ pa sa, sp = allocV4Spec m pa sa
    | 2 => cc = 3 ∧ ∃ pkPtr pa sa, sp = pubSerV4Spec m pkPtr dqKp ourKp.publicKey pa sa
    | 3 => cc = 4 ∧ sp = falseV4Spec
    | 4 => cc = 5 ∧ ∃ dq bs, sp = memcpyV4Spec dq bs
    | 5 => cc = 6 ∧ ∃ sretPtr skPtr pa sa, sp = privSerV4Spec m sretPtr skPtr dqKp ourKp.privateKey pa sa
    | 6 => cc = 5 ∧ ∃ ptr req pa sa, sp = deallocV4Spec m ptr req pa sa
    | 7 => cc = 7 ∧ ∃ hdrPtr mks pa sa, sp = dropVecMkV4Spec m hdrPtr mks pa sa
    | _ => False
  callsInd := fun _ _ _ => False
  callConvs := protoWithSenderChain_ccTable

private def senderProg : MidProg :=
  MidProg.add MidProg.empty 9
    { fn := GeneratedLean.VDec.ProtoV5WithSenderChainDecomp.protoWithSenderChain_l1
      cc := 0, abPred := fun _ => True }

private theorem senderExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (dqKp : Dfrac) (ourKp : KeyPair)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    Arm64ExtSound onExit ctx (senderExt m dqKp ourKp) (senderStackOf m) .sysv := by
  intro sym ccId cc sig sp hCall hCc hSig
  match sym with
  | 0 =>
    rcases hCall with ⟨rfl, rfl⟩
    dsimp only [senderExt, protoWithSenderChain_ccTable,
      GeneratedLean.VDec.ProtoV5WithSenderChainDecomp.protoWithSenderChain_ccEntries,
      ProofLib.V4.CallConvTable.lookup, List.find?] at hCc
    cases hCc
    refine abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_)
      (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt)
    · dsimp only [shimV4Spec, mkV4GprSpec, rustNoAllocShimSpec, readCallConvArgs]; exact Entails.rfl
    · dsimp only [shimV4Spec, mkV4GprSpec, rustNoAllocShimSpec, readCallConvArgs, readCallConvRets]
      exact Entails.rfl
  | 1 =>
    rcases hCall with ⟨rfl, pa, sa, rfl⟩
    dsimp only [senderExt, protoWithSenderChain_ccTable,
      GeneratedLean.VDec.ProtoV5WithSenderChainDecomp.protoWithSenderChain_ccEntries,
      ProofLib.V4.CallConvTable.lookup, List.find?] at hCc
    cases hCc
    refine abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_)
      (rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm)
    · dsimp only [allocV4Spec, mkV4GprSpec, rdlAllocSpec, readCallConvArgs]; exact Entails.rfl
    · dsimp only [allocV4Spec, mkV4GprSpec, rdlAllocSpec, readCallConvArgs, readCallConvRets,
        ProofLib.Arm64.V4.Bridges.matchGprList, List.map, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs]
      refine pure_sepConj_elim_left fun ⟨h1, h2, _, h4⟩ => ?_
      rw [pure_eq_emp ⟨h1, h2, h4⟩, emp_sepConj]; exact Entails.rfl
  | 2 =>
    rcases hCall with ⟨rfl, pkPtr, pa, sa, rfl⟩
    dsimp only [senderExt, protoWithSenderChain_ccTable,
      GeneratedLean.VDec.ProtoV5WithSenderChainDecomp.protoWithSenderChain_ccEntries,
      ProofLib.V4.CallConvTable.lookup, List.find?] at hCc
    cases hCc
    refine abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_)
      (public_key_serialize_sym_ok m pkPtr dqKp ourKp.publicKey pa sa hpl rt hcore hrt hm)
    · dsimp only [pubSerV4Spec, mkV4GprSpec, publicKeySerializeSpec, readCallConvArgs]
      exact Entails.rfl
    · dsimp only [pubSerV4Spec, mkV4GprSpec, publicKeySerializeSpec, readCallConvArgs, readCallConvRets]
      exact Entails.rfl
  | 3 =>
    rcases hCall with ⟨rfl, rfl⟩
    dsimp only [senderExt, protoWithSenderChain_ccTable,
      GeneratedLean.VDec.ProtoV5WithSenderChainDecomp.protoWithSenderChain_ccEntries,
      ProofLib.V4.CallConvTable.lookup, List.find?] at hCc
    cases hCc
    refine abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_)
      (show AbiCallOk onExit (senderSymAddr pl 3) ctx
        { stackNeed := 0, pre := fun _ => ⌜False⌝, post := fun _ _ => emp } .sysv from by
          intro rb reqStack _ _
          exact AtomSep.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜False⌝ ∗ _)
            (AtomSep.Reaches.pure_left False.elim))
    · dsimp only [falseV4Spec, mkV4GprSpec, readCallConvArgs]; exact Entails.rfl
    · dsimp only [falseV4Spec, mkV4GprSpec, readCallConvArgs, readCallConvRets]; exact Entails.rfl
  | 4 =>
    rcases hCall with ⟨rfl, dq, bs, rfl⟩
    dsimp only [senderExt, protoWithSenderChain_ccTable,
      GeneratedLean.VDec.ProtoV5WithSenderChainDecomp.protoWithSenderChain_ccEntries,
      ProofLib.V4.CallConvTable.lookup, List.find?] at hCc
    cases hCc
    refine abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_)
      (memcpy_in_rt (onExit := onExit) dq bs hpl hrt)
    · dsimp only [memcpyV4Spec, mkV4GprSpec, memcpyUninitSpec, readCallConvArgs]; exact Entails.rfl
    · dsimp only [memcpyV4Spec, mkV4GprSpec, memcpyUninitSpec, readCallConvArgs, readCallConvRets,
        ProofLib.Arm64.V4.Bridges.matchGprList, List.map, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs,
        MachineRegs.readGpr]
      sep_cancel
  | 5 =>
    rcases hCall with ⟨rfl, sretPtr, skPtr, pa, sa, rfl⟩
    dsimp only [senderExt, protoWithSenderChain_ccTable,
      GeneratedLean.VDec.ProtoV5WithSenderChainDecomp.protoWithSenderChain_ccEntries,
      ProofLib.V4.CallConvTable.lookup, List.find?] at hCc
    cases hCc
    refine abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_)
      (private_key_serialize_sym_ok m sretPtr skPtr dqKp ourKp.privateKey pa sa hpl rt hcore hrt hm)
    · dsimp only [privSerV4Spec, mkV4SretSpec, privateKeySerializeSpec, readCallConvArgs]
      exact Entails.rfl
    · dsimp only [privSerV4Spec, mkV4SretSpec, privateKeySerializeSpec, readCallConvArgs, readCallConvRets]
      exact Entails.rfl
  | 6 =>
    rcases hCall with ⟨rfl, ptr, req, pa, sa, rfl⟩
    dsimp only [senderExt, protoWithSenderChain_ccTable,
      GeneratedLean.VDec.ProtoV5WithSenderChainDecomp.protoWithSenderChain_ccEntries,
      ProofLib.V4.CallConvTable.lookup, List.find?] at hCc
    cases hCc
    refine abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_)
      (dealloc_no_refund_in_rt m ptr req pa sa hpl hrt hm)
    · dsimp only [deallocV4Spec, mkV4GprSpec, freeBlockNoRefundSpec, readCallConvArgs]
      exact Entails.rfl
    · dsimp only [deallocV4Spec, mkV4GprSpec, freeBlockNoRefundSpec, readCallConvArgs, readCallConvRets]
      exact Entails.rfl
  | 7 =>
    rcases hCall with ⟨rfl, hdrPtr, mks, pa, sa, rfl⟩
    dsimp only [senderExt, protoWithSenderChain_ccTable,
      GeneratedLean.VDec.ProtoV5WithSenderChainDecomp.protoWithSenderChain_ccEntries,
      ProofLib.V4.CallConvTable.lookup, List.find?] at hCc
    cases hCc
    refine abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_)
      (drop_glue_vec_message_key_atom_ok m hdrPtr mks pa sa hpl hdrop hrt hm)
    · dsimp only [dropVecMkV4Spec, mkV4GprSpec, dropGlueVecMkSpec, readCallConvArgs]
      exact Entails.rfl
    · dsimp only [dropVecMkV4Spec, mkV4GprSpec, dropGlueVecMkSpec, readCallConvArgs, readCallConvRets]
      exact Entails.rfl

private def senderHints (M F : Nat) : ProofLib.Arm64.V4.Arm64AtomHints :=
  { protoWithSenderChain_hints with
    maxCalleeStack := 48 + Nat.max M F
    callees := protoWithSenderChain_hints.callees.map fun d =>
      { d with stackNeed := match d.sym with
          | 0 => 0 | 1 => M | 2 => 32 + M | 3 => 0 | 4 => 0
          | 5 => 32 + M | 6 => F | 7 => 48 + F | _ => 0 } }

private theorem senderHints_check (M F : Nat) :
    ProofLib.Arm64.V4.checkArm64Atom sessionWithSenderChainAtom
      protoWithSenderChain_ccTable (senderHints M F)
      GeneratedLean.VDec.ProtoV5WithSenderChainDecomp.protoWithSenderChain_l1 = true :=
  ProofLib.Arm64.V4.checkArm64Atom_mapCalleeStacks
    sessionWithSenderChainAtom protoWithSenderChain_ccTable protoWithSenderChain_hints
    GeneratedLean.VDec.ProtoV5WithSenderChainDecomp.protoWithSenderChain_l1
    (48 + Nat.max M F)
    (fun d => match d.sym with
      | 0 => 0 | 1 => M | 2 => 32 + M | 3 => 0 | 4 => 0
      | 5 => 32 + M | 6 => F | 7 => 48 + F | _ => 0)
    GeneratedLean.VDec.ProtoV5WithSenderChainDecomp.protoWithSenderChain_atom_ok
    (by
      intro d hd
      simp only [protoWithSenderChain_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only <;> simp only [Nat.max_def] <;> split <;> omega)
    (Or.inr (Or.inr (by
      intro d hd hJmp _
      have hSym4 : d.sym = 4 := by
        revert d hd hJmp
        decide
      rw [hSym4]
      exact Nat.zero_le _)))

private theorem senderProg_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (dqKp : Dfrac) (ourKp : KeyPair)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    Arm64ProgLinked onExit ctx senderProg (senderExt m dqKp ourKp) (senderStackOf m) .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded sessionWithSenderChainAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hven : ctx ⊢ ProofLib.Arm64.V4.AtomLiveVeneersLoaded sessionWithSenderChainAtom
      (senderHints m.mallocStackNeed m.freeStackNeed) pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (ProofLib.Arm64.V4.atomLiveVeneersLoaded_of_noVeneers (hpl.no_veneers sessionWithSenderChainAtom.id))
  refine ProofLib.Arm64.V5.arm64ProgLinked_single
    (fun s cId c sig sp hCall hCc hSig =>
      senderExt_sound m dqKp ourKp hpl rt hcore hdrop hrt hm s cId c sig sp hCall hCc hSig)
    rfl ?_
  intro envCtx hSym hInd hCC hCalls
  have hL1 := ProofLib.Arm64.V4.arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers
    onExit sessionWithSenderChainAtom pl ctx
    protoWithSenderChain_ccTable protoWithSenderChain_cc
    (senderHints m.mallocStackNeed m.freeStackNeed)
    GeneratedLean.VDec.ProtoV5WithSenderChainDecomp.protoWithSenderChain_l1
    envCtx
    rfl (by intro l hl; exact hl) (by decide) hcode hven
    (senderHints_check m.mallocStackNeed m.freeStackNeed)
    (by
      intro d calleeCc sig sp hd hLookup hSig hCall
      have hAddr : envCtx.symAddr d.sym = pl.resolveTarget d.target d.addend := by
        rw [hSym]
        simp only [senderHints, protoWithSenderChain_hints, List.map, List.mem_cons,
          List.not_mem_nil, or_false] at hd
        have hDropId : dropGlueVecMkAtom.id =
            LibsignalBinary.Generated.Protocol.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtCshlmZ2E5RoO1_5alloc3vec3VecNtNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chain10MessageKeyEEB1hAtomId := rfl
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [senderExt, senderSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
            hDropId, rustNoAllocShimSym, rustAllocSym, rustDeallocSym,
            publicKeySerializeSym, privateKeySerializeSym]
      have hSt : d.stackNeed = senderStackOf m d.sym ∧ d.flavor = .sysv := by
        simp only [senderHints, protoWithSenderChain_hints, List.map, List.mem_cons,
          List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
      have hWeak : pl.isUndefWeakTarget d.target = false := by
        simp only [senderHints, protoWithSenderChain_hints, List.map, List.mem_cons,
          List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [← hAddr, hSym]; rw [hSt.1, hSt.2] at hSig
      exact ⟨hWeak, hCalls d.sym d.ccId calleeCc sig sp hLookup hSig hCall⟩)
    (by
      intro d hd
      rw [hSym]
      dsimp only [senderHints, protoWithSenderChain_hints] at hd
      rcases List.mem_singleton.mp hd with rfl
      simp [senderExt, senderSymAddr, LinkPlacement.resolveTarget, cst16_off1c0AtomId])
    (fun _ _ _ _ _ hd => by cases hd)
  have hsn : (senderHints m.mallocStackNeed m.freeStackNeed).frameSize +
      (senderHints m.mallocStackNeed m.freeStackNeed).maxCalleeStack = senderStackOf m 9 := by
    change 128 + (48 + Nat.max m.mallocStackNeed m.freeStackNeed) =
      176 + Nat.max m.mallocStackNeed m.freeStackNeed
    omega
  simpa only [senderExt, senderSymAddr, hsn] using hL1

/-! ## 3. V5 `wpBlockTerm` Proofs (B0 → B16 → B24 → Tail `memcpy`) -/

private abbrev newSenderSd (sd : ProtoSessionData) (ourKp : KeyPair) (ck : ChainKey) :
    ProtoSessionData :=
  { sd with
    senderChain := some
      (ProtoChainData.mk ourKp.publicKey.serialize ourKp.privateKey.bytes.toList
        [] (some (.ofChainKey ck))) }

private theorem uninit_of_vecHdr24 (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
    |==> ptsToUninit p 24 := by
  have h0 : ptsToU64 p .full w0 ⊢ |==> ptsToUninit p 8 := by
    simpa only [ptsToU64, AtomSep.Pure.leBytes64_length] using ptsTo_uninit_of_full p (leBytes64 w0)
  have h1 : ptsToU64 (p + 8#64) .full w1 ⊢ |==> ptsToUninit (p + 8#64) 8 := by
    simpa only [ptsToU64, AtomSep.Pure.leBytes64_length] using ptsTo_uninit_of_full (p + 8#64) (leBytes64 w1)
  have h2 : ptsToU64 (p + 16#64) .full w2 ⊢ |==> ptsToUninit (p + 16#64) 8 := by
    simpa only [ptsToU64, AtomSep.Pure.leBytes64_length] using ptsTo_uninit_of_full (p + 16#64) (leBytes64 w2)
  have h01 : (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1) ⊢ |==> ptsToUninit p 16 := by
    refine AtomSep.goal_bupd_trans _ _ _ (Entails.trans (sepConj_mono_left _ h0) (bupd_frame_r _ _)) ?_
    refine Entails.trans (sepConj_mono_right _ h1) (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
    rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide)]
    exact Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1) ∗
    ptsToU64 (p + 16#64) .full w2) ?_
  refine AtomSep.goal_bupd_trans _ _ _ (Entails.trans (sepConj_mono_left _ h01) (bupd_frame_r _ _)) ?_
  refine Entails.trans (sepConj_mono_right _ h2) (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
  rw [show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide)]
  exact Entails.rfl

private theorem uninit_of_vec_data (bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hle : bs.length ≤ cap) (hbnd : cap ≤ 2 ^ 64) :
    (ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
    |==> ptsToUninit bufPtr cap := by
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full bufPtr bs))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  have hadd := ptsToUninit_add (addr := bufPtr) (m := bs.length) (n := cap - bs.length) (by omega)
  rw [Nat.add_sub_of_le hle] at hadd
  rw [hadd]
  exact Entails.rfl

private theorem uninit_of_niche_tail (p w0 : BitVec 64) (tail : List (BitVec 8)) (n : Nat)
    (htail : tail.length + 8 = n) (hn : n ≤ 2 ^ 64 := by decide) :
    (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full tail) ⊢ |==> ptsToUninit p n := by
  have h0 : ptsToU64 p .full w0 ⊢ |==> ptsToUninit p 8 := by
    simpa only [ptsToU64, AtomSep.Pure.leBytes64_length] using ptsTo_uninit_of_full p (leBytes64 w0)
  have h1 : ptsTo (p + 8#64) .full tail ⊢ |==> ptsToUninit (p + 8#64) tail.length :=
    ptsTo_uninit_of_full (p + 8#64) tail
  refine AtomSep.goal_bupd_trans _ _ _ (Entails.trans (sepConj_mono_left _ h0) (bupd_frame_r _ _)) ?_
  refine Entails.trans (sepConj_mono_right _ h1) (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
  have hadd := ptsToUninit_add (addr := p) (m := 8) (n := tail.length) (by omega)
  rw [show 8 + tail.length = n by omega] at hadd
  rw [hadd]
  exact Entails.rfl

private theorem uninit_of_u32_pad4 (p : BitVec 64) (idx : BitVec 32) (pad : List (BitVec 8))
    (hpad : pad.length = 4) :
    (ptsToU32 p .full idx ∗ ptsTo (p + 4#64) .full pad) ⊢ |==> ptsToUninit p 8 := by
  have h0 : ptsToU32 p .full idx ⊢ |==> ptsToUninit p 4 := by
    simpa only [ptsToU32, AtomSep.Pure.leBytes32_length] using ptsTo_uninit_of_full p (leBytes32 idx)
  have h1 : ptsTo (p + 4#64) .full pad ⊢ |==> ptsToUninit (p + 4#64) 4 :=
    hpad ▸ ptsTo_uninit_of_full (p + 4#64) pad
  refine AtomSep.goal_bupd_trans _ _ _ (Entails.trans (sepConj_mono_left _ h0) (bupd_frame_r _ _)) ?_
  refine Entails.trans (sepConj_mono_right _ h1) (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
  rw [show (8 : Nat) = 4 + 4 from rfl, ptsToUninit_add (by decide)]
  exact Entails.rfl

private theorem sep_pure_pull_mid {φ : Prop} (A B : SepProp) :
    (A ∗ ⌜φ⌝ ∗ B) = (⌜φ⌝ ∗ A ∗ B) := by sep_perm

private theorem elim_bupd_pull {P R Q : SepProp} (hElim : (|==> Q) ⊢ Q)
    (h : (P ∗ R) ⊢ Q) : ((|==> P) ∗ R) ⊢ Q :=
  Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono h) hElim)

private theorem pack_sender_chain_newSd
    (block : BitVec 64 → Nat → SepProp)
    (selfPtr pubBuf privBuf ckBuf : BitVec 64)
    (sd : ProtoSessionData) (ourKp : KeyPair) (ck : ChainKey) (padCk : List (BitVec 8))
    (hself344 : selfPtr.toNat + 344 ≤ 2 ^ 64)
    (hpub33 : ourKp.publicKey.serialize.length = 33)
    (hpubNe : pubBuf ≠ 0#64) (hpubBnd : pubBuf.toNat + 33 ≤ 2 ^ 64)
    (hpriv32 : ourKp.privateKey.bytes.toList.length = 32)
    (hprivNe : privBuf ≠ 0#64) (hprivBnd : privBuf.toNat + 32 ≤ 2 ^ 64)
    (hck32 : (keyToBytes32 ck.key).length = 32)
    (hckNe : ckBuf ≠ 0#64) (hckBnd : ckBuf.toNat + 32 ≤ 2 ^ 64)
    (hpadCk : padCk.length = 4) :
    (SessionSenderFrame block selfPtr sd ∗
     ptsToU64 (selfPtr + 0x90#64) .full 33#64 ∗
     ptsToU64 (selfPtr + 0x98#64) .full pubBuf ∗
     ptsToU64 (selfPtr + 0xa0#64) .full 33#64 ∗
     ptsToU64 (selfPtr + 0xa8#64) .full 32#64 ∗
     ptsToU64 (selfPtr + 0xb0#64) .full privBuf ∗
     ptsToU64 (selfPtr + 0xb8#64) .full 32#64 ∗
     ptsToU64 (selfPtr + 0xc0#64) .full 0#64 ∗
     ptsToU64 (selfPtr + 0xc8#64) .full 8#64 ∗
     ptsTo (selfPtr + 0xd0#64) .full (leBytes128 (word128OfBytesLE cst16_off1c0Atom.bytes 0)) ∗
     ptsToU64 (selfPtr + 0xe0#64) .full ckBuf ∗
     ptsToU64 (selfPtr + 0xe8#64) .full 32#64 ∗
     ptsToU32 (selfPtr + 0xf0#64) .full ck.index ∗
     ptsTo (selfPtr + 0xf4#64) .full padCk ∗
     ptsTo pubBuf .full ourKp.publicKey.serialize ∗ block pubBuf 33 ∗
     ptsTo privBuf .full ourKp.privateKey.bytes.toList ∗ block privBuf 32 ∗
     ptsTo ckBuf .full (keyToBytes32 ck.key) ∗ block ckBuf 32) ⊢
    SessionStructureOwn block selfPtr .full
      ({ sd with
         senderChain := some
           (ProtoChainData.mk ourKp.publicKey.serialize ourKp.privateKey.bytes.toList
             [] (some (.ofChainKey ck))) }) := by
  have hcst_d0 : leBytes128 (word128OfBytesLE cst16_off1c0Atom.bytes 0) =
      leBytes64 0#64 ++ leBytes64 32#64 := by decide
  have hsplit_pair64 : ∀ (p : BitVec 64) (a b : BitVec 64),
      ptsTo p .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) :=
    fun p a b =>
      ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)
  rw [hcst_d0, hsplit_pair64 (selfPtr + 0xd0#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hv_pub := exact_vecU8_own (block := block)
    (hdrPtr := selfPtr + 0x90#64) (bufPtr := pubBuf) (bs := ourKp.publicKey.serialize)
    (n := 33) (add_off_bnd hself344) hpub33 (by decide) (by decide) hpubNe hpubBnd
  have hv_priv := exact_vecU8_own (block := block)
    (hdrPtr := selfPtr + 0xa8#64) (bufPtr := privBuf) (bs := ourKp.privateKey.bytes.toList)
    (n := 32) (add_off_bnd hself344) hpriv32 (by decide) (by decide) hprivNe hprivBnd
  have hv_ck := exact_vecU8_own (block := block)
    (hdrPtr := selfPtr + 0xd8#64) (bufPtr := ckBuf) (bs := keyToBytes32 ck.key)
    (n := 32) (add_off_bnd hself344) hck32 (by decide) (by decide) hckNe hckBnd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv_pub hv_priv hv_ck
  have hv_mk : (ptsToU64 (selfPtr + 0xc0#64) .full 0#64 ∗
      ptsToU64 (selfPtr + 0xc8#64) .full 8#64 ∗
      ptsToU64 (selfPtr + 0xd0#64) .full 0#64) ⊢
      VecProtoMessageKeyOwn block (selfPtr + 0xc0#64) .full [] := by
    dsimp only [VecProtoMessageKeyOwn]
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ 8#64)
    simp only [List.length_nil, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨add_off_bnd hself344, Nat.le_refl 0, by decide, by decide,
      by decide, by decide, by decide⟩, emp_sepConj]
    sep_perm
  have hv_optCk : (RustVecU8Own block (selfPtr + 0xd8#64) .full (keyToBytes32 ck.key) ∗
      ptsToU32 (selfPtr + 0xf0#64) .full ck.index ∗
      ptsTo (selfPtr + 0xf4#64) .full padCk) ⊢
      OptProtoChainKeyOwn block (selfPtr + 0xd8#64) .full (some (.ofChainKey ck)) := by
    dsimp only [OptProtoChainKeyOwn, ProtoChainKeyData.ofChainKey]
    refine Entails.trans ?_ (sepExists_intro _ padCk)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨add_off_bnd hself344, hpadCk⟩, emp_sepConj]
    sep_perm
  dsimp only [SessionStructureOwn, SessionSenderFrame, OptProtoChainOwn, ProtoChainOwn]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [pure_eq_emp hself344, pure_eq_emp (add_off_bnd hself344 (off := 0x90) (k := 104)),
      emp_sepConj, emp_sepConj]
  sep_rw [hv_pub]; sep_rw [hv_priv]; sep_rw [hv_ck]; sep_rw [hv_mk]; sep_rw [hv_optCk]
  sep_perm

private theorem wp_write_and_tail_memcpy
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dqKp : Dfrac) (ourKp : KeyPair)
    (cfg : Arm64CallCfg) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (sretPtr selfPtr pubBuf privBuf ckBuf : BitVec 64)
    (sd : ProtoSessionData) (ck : ChainKey)
    (post : List Val → SepProp) (Frame : SepProp)
    (hsret344 : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hself344 : selfPtr.toNat + 344 ≤ 2 ^ 64)
    (hpub33 : ourKp.publicKey.serialize.length = 33)
    (hpubNe : pubBuf ≠ 0#64) (hpubBnd : pubBuf.toNat + 33 ≤ 2 ^ 64)
    (hpriv32 : ourKp.privateKey.bytes.toList.length = 32)
    (hprivNe : privBuf ≠ 0#64) (hprivBnd : privBuf.toNat + 32 ≤ 2 ^ 64)
    (hck32 : (keyToBytes32 ck.key).length = 32)
    (hckNe : ckBuf ≠ 0#64) (hckBnd : ckBuf.toNat + 32 ≤ 2 ^ 64)
    (habBnd : (ab 0).toNat + 32 ≤ 2 ^ 64) :
    (ptsTo (pl.atomAddr cst16_off1c0AtomId) .discarded cst16_off1c0Atom.bytes ∗
     ptsToUninit sretPtr 344 ∗
     SessionSenderFrame m.Block selfPtr sd ∗
     (|==> ptsToUninit (selfPtr + 0x90#64) 104) ∗
     ptsToU64 (ab 0) .full privBuf ∗ ptsToUninit (ab 0 + 8#64) 24 ∗
     ptsTo pubBuf .full ourKp.publicKey.serialize ∗ m.Block pubBuf 33 ∗
     ptsTo privBuf .full ourKp.privateKey.bytes.toList ∗ m.Block privBuf 32 ∗
     ptsTo ckBuf .full (keyToBytes32 ck.key) ∗ m.Block ckBuf 32 ∗
     Frame) ⊢
    wpBlockTerm
      (progArch arm64V4Arch .erased senderProg (senderExt m dqKp ourKp) cfg (fun o _ => onExit o))
      .erased (senderExt m dqKp ourKp) cfg
      GeneratedLean.VDec.ProtoV5WithSenderChainDecomp.protoWithSenderChain_l1 ab
      post
      (fun rets =>
        |==> (⌜rets = []⌝ ∗
        midAllocaRes arm64V4Arch.logic
          GeneratedLean.VDec.ProtoV5WithSenderChainDecomp.protoWithSenderChain_l1.allocas ab ∗
        SessionStructureOwn m.Block sretPtr .full (newSenderSd sd ourKp ck) ∗
        ptsToUninit selfPtr 344 ∗
        Frame))
      (fun o _ => onExit o)
      24
      [.int .w64 selfPtr, .int .w64 sretPtr, .int .w64 33#64, .int .w64 32#64,
       .int .w64 (BitVec.zeroExtend 64 ck.index), .int .w64 ckBuf, .int .w64 pubBuf] := by
  prog_enter
  prog_steps_block
  -- Now at first `Op.store .w64 (selfPtr + 0x90#64) 33#64`; strip `|==>` via `ElimBupd`.
  refine Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit (selfPtr + 0x90#64) 104) ∗
    (ptsTo (pl.atomAddr cst16_off1c0AtomId) .discarded cst16_off1c0Atom.bytes ∗
     ptsToUninit sretPtr 344 ∗ SessionSenderFrame m.Block selfPtr sd ∗
     ptsToU64 (ab 0) .full privBuf ∗ ptsToUninit (ab 0 + 8#64) 24 ∗
     ptsTo pubBuf .full ourKp.publicKey.serialize ∗ m.Block pubBuf 33 ∗
     ptsTo privBuf .full ourKp.privateKey.bytes.toList ∗ m.Block privBuf 32 ∗
     ptsTo ckBuf .full (keyToBytes32 ck.key) ∗ m.Block ckBuf 32 ∗ Frame)) ?_
  refine elim_bupd_pull (@AtomSep.IPM.ElimBupd.elim_bupd _ _ _
    (ProofLib.Core.V5.instElimBupdWpOpsStore
      (progArch arm64V4Arch .erased senderProg (senderExt m dqKp ourKp) cfg (fun o _ => onExit o))
      _ _ _ _ _ _ _ _ _ _)) ?_
  prog_alloca_split (selfPtr + 0x90#64) into [8, 8, 8, 8, 8, 8, 8, 8, 16, 8, 8, 4, 4]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  rw [show (progArch arm64V4Arch .erased senderProg (senderExt m dqKp ourKp) cfg
      (fun o _ => onExit o)).symAddr (senderExt m dqKp ourKp) 8 =
      pl.atomAddr cst16_off1c0AtomId from rfl]
  prog_steps_block
  -- At `Term.tailCall 4 5 [sretPtr, selfPtr, 344#64]`: materialize `padCk` (4 bytes at `+0xf4`).
  have hcst_dec :
      Val.encodeLE .w128
        (Val.decodeLE .w128 (List.take ProofLib.V4.MemW.w128.bytes (List.drop 0 cst16_off1c0Atom.bytes))) =
      leBytes128 (word128OfBytesLE cst16_off1c0Atom.bytes 0) := by decide
  rw [hcst_dec]
  dsimp only [ProofLib.V4.Val.encodeLE]
  change (ptsToU32 (selfPtr + 0xf0#64) .full ck.index ∗
      ptsTo (selfPtr + 0xd0#64) .full (leBytes128 (word128OfBytesLE cst16_off1c0Atom.bytes 0)) ∗
      ptsToU64 (selfPtr + 0xe8#64) .full 32#64 ∗
      ptsToU64 (selfPtr + 0xe0#64) .full ckBuf ∗
      ptsToU64 (selfPtr + 0xc8#64) .full 8#64 ∗
      ptsToU64 (selfPtr + 0xc0#64) .full 0#64 ∗
      ptsToU64 (selfPtr + 0xb8#64) .full 32#64 ∗
      ptsToU64 (selfPtr + 0xb0#64) .full privBuf ∗
      ptsToU64 (selfPtr + 0xa8#64) .full 32#64 ∗
      ptsToU64 (selfPtr + 0xa0#64) .full 33#64 ∗
      ptsToU64 (selfPtr + 0x98#64) .full pubBuf ∗
      ptsToU64 (selfPtr + 0x90#64) .full 33#64 ∗
      ptsToUninit (selfPtr + 0xf4#64) 4 ∗ _) ⊢ _
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (selfPtr + 0xf4#64) 4 ∗
    (ptsTo (pl.atomAddr cst16_off1c0AtomId) .discarded cst16_off1c0Atom.bytes ∗
     ptsToUninit sretPtr 344 ∗ SessionSenderFrame m.Block selfPtr sd ∗
     ptsToU64 (selfPtr + 0x90#64) .full 33#64 ∗ ptsToU64 (selfPtr + 0x98#64) .full pubBuf ∗
     ptsToU64 (selfPtr + 0xa0#64) .full 33#64 ∗ ptsToU64 (selfPtr + 0xa8#64) .full 32#64 ∗
     ptsToU64 (selfPtr + 0xb0#64) .full privBuf ∗ ptsToU64 (selfPtr + 0xb8#64) .full 32#64 ∗
     ptsToU64 (selfPtr + 0xc0#64) .full 0#64 ∗ ptsToU64 (selfPtr + 0xc8#64) .full 8#64 ∗
     ptsTo (selfPtr + 0xd0#64) .full (leBytes128 (word128OfBytesLE cst16_off1c0Atom.bytes 0)) ∗
     ptsToU64 (selfPtr + 0xe0#64) .full ckBuf ∗ ptsToU64 (selfPtr + 0xe8#64) .full 32#64 ∗
     ptsToU32 (selfPtr + 0xf0#64) .full ck.index ∗
     ptsToU64 (ab 0) .full privBuf ∗ ptsToUninit (ab 0 + 8#64) 24 ∗
     ptsTo pubBuf .full ourKp.publicKey.serialize ∗ m.Block pubBuf 33 ∗
     ptsTo privBuf .full ourKp.privateKey.bytes.toList ∗ m.Block privBuf 32 ∗
     ptsTo ckBuf .full (keyToBytes32 ck.key) ∗ m.Block ckBuf 32 ∗ Frame)) ?_
  refine wpProgTerm_tailCall_materialize_uninit (A := arm64V4Arch) (selfPtr + 0xf4#64) 4 fun padCk hpadCk => ?_
  change (ptsTo (selfPtr + 0xf4#64) .full padCk ∗ _) ⊢ _
  have hpack := pack_sender_chain_newSd m.Block selfPtr pubBuf privBuf ckBuf
    sd ourKp ck padCk hself344 hpub33 hpubNe hpubBnd
    hpriv32 hprivNe hprivBnd hck32 hckNe hckBnd hpadCk
  have hreloc := reloc_sessionStructure m.Block .full (newSenderSd sd ourKp ck)
    selfPtr sretPtr hsret344
  sep_rw [hpack]
  sep_rw [hreloc]
  simp only [AtomSep.sepConj_assoc, AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun raw => ?_
  refine pure_sepConj_elim_left fun hraw344 => ?_
  have habReclaim : (ptsToU64 (ab 0) .full privBuf ∗ ptsToUninit (ab 0 + 8#64) 24) ⊢
      |==> midAllocaRes arm64V4Arch.logic
        GeneratedLean.VDec.ProtoV5WithSenderChainDecomp.protoWithSenderChain_l1.allocas ab := by
    rw [ProofLib.Arm64.V5.midAllocaRes_arm64_eq]
    dsimp only [GeneratedLean.VDec.ProtoV5WithSenderChainDecomp.protoWithSenderChain_l1,
      ProofLib.Arm64.V4.allocaRes, ProofLib.Arm64.V4.allocaResAux]
    have h0 : ptsToU64 (ab 0) .full privBuf ⊢ |==> ptsToUninit (ab 0) 8 := by
      simpa only [ptsToU64, AtomSep.Pure.leBytes64_length] using ptsTo_uninit_of_full (ab 0) (leBytes64 privBuf)
    refine Entails.trans (sepConj_mono_left _ h0) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    rw [show (32 : Nat) = 8 + 24 from rfl, ptsToUninit_add (by decide)]
    rw [pure_eq_emp habBnd, emp_sepConj, sepConj_emp]
    exact Entails.rfl
  refine Entails.trans ?_ (ProofLib.Core.V5.wpProgCall_bupd_elim (A := arm64V4Arch) _ _ _ _ _ _ _ _ _)
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 (ab 0) .full privBuf ∗ ptsToUninit (ab 0 + 8#64) 24) ∗
    (ptsTo (pl.atomAddr cst16_off1c0AtomId) .discarded cst16_off1c0Atom.bytes ∗
     ptsToUninit sretPtr 344 ∗ ptsTo selfPtr .full raw ∗
     (ptsTo sretPtr .full raw -∗ SessionStructureOwn m.Block sretPtr .full (newSenderSd sd ourKp ck)) ∗
     Frame)) ?_
  refine Entails.trans (sepConj_mono_left _ habReclaim) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  change _ ⊢ wpProgCall arm64V4Arch .erased senderProg (senderExt m dqKp ourKp) cfg (fun o _ => onExit o)
    4 5 [.int .w64 sretPtr, .int .w64 selfPtr, .int .w64 344#64] _
  refine ProofLib.Core.V5.wpProgCall_ext (A := arm64V4Arch) (spec := memcpyV4Spec .full raw)
    (F := midAllocaRes arm64V4Arch.logic
        GeneratedLean.VDec.ProtoV5WithSenderChainDecomp.protoWithSenderChain_l1.allocas ab ∗
      (ptsTo sretPtr .full raw -∗ SessionStructureOwn m.Block sretPtr .full (newSenderSd sd ourKp ck)) ∗
      Frame)
    (by rfl) (⟨rfl, .full, raw, rfl⟩ : (senderExt m dqKp ourKp).calls 4 5 (memcpyV4Spec .full raw)) ?_ ?_
  · change _ ⊢ (memcpyV4Spec .full raw).pre [.int .w64 sretPtr, .int .w64 selfPtr, .int .w64 344#64] ∗ _
    dsimp only [memcpyV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
    rw [pure_eq_emp ⟨hraw344, hsret344, hself344⟩, emp_sepConj]
    sep_cancel
  · intro rets
    change ((memcpyV4Spec .full raw).post [.int .w64 sretPtr, .int .w64 selfPtr, .int .w64 344#64] rets ∗ _) ⊢ _
    cases rets with
    | cons _ _ =>
      dsimp only [memcpyV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
      exact pure_sepConj_elim_left False.elim
    | nil =>
      dsimp only [memcpyV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
      have hwand : (ptsTo sretPtr .full raw ∗
          (ptsTo sretPtr .full raw -∗ SessionStructureOwn m.Block sretPtr .full (newSenderSd sd ourKp ck))) ⊢
          SessionStructureOwn m.Block sretPtr .full (newSenderSd sd ourKp ck) :=
        sepImp_mp_symm _ _
      have huninit : ptsTo selfPtr .full raw ⊢ |==> ptsToUninit selfPtr 344 :=
        hraw344 ▸ ptsTo_uninit_of_full selfPtr raw
      sep_rw [hwand]
      refine Entails.trans (by sep_perm : _ ⊢ ptsTo selfPtr .full raw ∗
        (midAllocaRes arm64V4Arch.logic
          GeneratedLean.VDec.ProtoV5WithSenderChainDecomp.protoWithSenderChain_l1.allocas ab ∗
         SessionStructureOwn m.Block sretPtr .full (newSenderSd sd ourKp ck) ∗ Frame)) ?_
      refine Entails.trans (sepConj_mono_left _ huninit) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
      rw [pure_eq_emp rfl, emp_sepConj]
      sep_perm

private theorem wp_drop_old_senderChain
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dqKp : Dfrac) (ourKp : KeyPair)
    (cfg : Arm64CallCfg) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (selfPtr sretPtr w2 w3 w4 w5 w6 : BitVec 64)
    (opt : Option ProtoChainData) (pa sa : Nat)
    (post tailPost : List Val → SepProp) (Frame : SepProp)
    (hB24 :
      ((|==> ptsToUninit (selfPtr + 0x90#64) 104) ∗ m.Heap pa sa ∗ Frame) ⊢
      wpBlockTerm
        (progArch arm64V4Arch .erased senderProg (senderExt m dqKp ourKp) cfg (fun o _ => onExit o))
        .erased (senderExt m dqKp ourKp) cfg
        GeneratedLean.VDec.ProtoV5WithSenderChainDecomp.protoWithSenderChain_l1 ab
        post tailPost (fun o _ => onExit o) 24
        [.int .w64 selfPtr, .int .w64 sretPtr, .int .w64 w2, .int .w64 w3,
         .int .w64 w4, .int .w64 w5, .int .w64 w6]) :
    (OptProtoChainOwn m.Block (selfPtr + 0x90#64) .full opt ∗ m.Heap pa sa ∗ Frame) ⊢
    wpBlockTerm
      (progArch arm64V4Arch .erased senderProg (senderExt m dqKp ourKp) cfg (fun o _ => onExit o))
      .erased (senderExt m dqKp ourKp) cfg
      GeneratedLean.VDec.ProtoV5WithSenderChainDecomp.protoWithSenderChain_l1 ab
      post tailPost (fun o _ => onExit o) 16
      [.int .w64 selfPtr, .int .w64 sretPtr, .int .w64 w2, .int .w64 w3,
       .int .w64 w4, .int .w64 w5, .int .w64 w6] := by
  cases opt with
  | none =>
    dsimp only [OptProtoChainOwn]
    simp only [AtomSep.sepConj_assoc, AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun tail96 => ?_
    refine pure_sepConj_elim_left fun ⟨_, htail96⟩ => ?_
    prog_enter
    prog_steps_block
    have hcond : (vecNoneNicheWord + 1#64 == 0#64) = true := by decide
    prog_branch_true by simp only [hcond]
    refine Entails.trans ?_ hB24
    have hu := uninit_of_niche_tail (selfPtr + 0x90#64) vecNoneNicheWord tail96 104 (by omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hu
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 (selfPtr + 0x90#64) .full vecNoneNicheWord ∗ ptsTo (selfPtr + 0x98#64) .full tail96) ∗
      (m.Heap pa sa ∗ Frame)) ?_
    exact sepConj_mono_left _ hu
  | some ch =>
    dsimp only [OptProtoChainOwn, ProtoChainOwn]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun _ => ?_
    -- Unpack `senderRatchetKey` (at `+0x90`), keeping `senderRatchetKeyPrivate` folded until B19
    conv_lhs => arg 1; dsimp only [RustVecU8Own]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc, ↓reduceIte,
      AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun cap1 => ?_
    refine sepExists_elim fun bp1 => ?_
    refine pure_sepConj_elim_left fun ⟨_, hle1, h63_1, hbp1ne, hbp1bnd⟩ => ?_
    -- Step B16: `cap1 + 1 ≠ 0` → B17
    prog_enter
    prog_steps_block
    have hne_niche : (BitVec.ofNat 64 cap1 + 1#64 == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      have htn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at htn
      omega
    prog_branch_false by simp only [hne_niche]
    -- Step B17: `cap1 == 0`?
    prog_enter
    prog_steps_block
    -- Continue from B19 with `|==> ptsToUninit (selfPtr + 0x90#64) 24`
    have hB19 :
        ((|==> ptsToUninit (selfPtr + 0x90#64) 24) ∗
         RustVecU8Own m.Block (selfPtr + 0xa8#64) .full ch.senderRatchetKeyPrivate ∗
         VecProtoMessageKeyOwn m.Block (selfPtr + 0xc0#64) .full ch.messageKeys ∗
         OptProtoChainKeyOwn m.Block (selfPtr + 0xd8#64) .full ch.chainKey ∗
         m.Heap pa sa ∗ Frame) ⊢
        wpBlockTerm
          (progArch arm64V4Arch .erased senderProg (senderExt m dqKp ourKp) cfg (fun o _ => onExit o))
          .erased (senderExt m dqKp ourKp) cfg
          GeneratedLean.VDec.ProtoV5WithSenderChainDecomp.protoWithSenderChain_l1 ab
          post tailPost (fun o _ => onExit o) 19
          [.int .w64 selfPtr, .int .w64 sretPtr, .int .w64 w2, .int .w64 w3,
           .int .w64 w4, .int .w64 w5, .int .w64 w6] := by
      dsimp only [RustVecU8Own]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc, ↓reduceIte,
        AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
      refine sepExists_elim fun cap2 => ?_
      refine sepExists_elim fun bp2 => ?_
      rw [sep_pure_pull_mid]
      refine pure_sepConj_elim_left fun ⟨_, hle2, h63_2, hbp2ne, hbp2bnd⟩ => ?_
      prog_enter
      prog_steps_block
      -- Continue from B21 with `|==> ptsToUninit (selfPtr + 0x90#64) 48`
      have hB21 :
          ((|==> ptsToUninit (selfPtr + 0x90#64) 24) ∗
           (|==> ptsToUninit (selfPtr + 0xa8#64) 24) ∗
           VecProtoMessageKeyOwn m.Block (selfPtr + 0xc0#64) .full ch.messageKeys ∗
           OptProtoChainKeyOwn m.Block (selfPtr + 0xd8#64) .full ch.chainKey ∗
           m.Heap pa sa ∗ Frame) ⊢
          wpBlockTerm
            (progArch arm64V4Arch .erased senderProg (senderExt m dqKp ourKp) cfg (fun o _ => onExit o))
            .erased (senderExt m dqKp ourKp) cfg
            GeneratedLean.VDec.ProtoV5WithSenderChainDecomp.protoWithSenderChain_l1 ab
            post tailPost (fun o _ => onExit o) 21
            [.int .w64 selfPtr, .int .w64 sretPtr, .int .w64 w2, .int .w64 w3,
             .int .w64 w4, .int .w64 w5, .int .w64 w6] := by
        have hB23 :
            ((|==> ptsToUninit (selfPtr + 0x90#64) 24) ∗
             (|==> ptsToUninit (selfPtr + 0xa8#64) 24) ∗
             (|==> ptsToUninit (selfPtr + 0xd8#64) 32) ∗
             VecProtoMessageKeyOwn m.Block (selfPtr + 0xc0#64) .full ch.messageKeys ∗
             m.Heap pa sa ∗ Frame) ⊢
            wpBlockTerm
              (progArch arm64V4Arch .erased senderProg (senderExt m dqKp ourKp) cfg (fun o _ => onExit o))
              .erased (senderExt m dqKp ourKp) cfg
              GeneratedLean.VDec.ProtoV5WithSenderChainDecomp.protoWithSenderChain_l1 ab
              post tailPost (fun o _ => onExit o) 23
              [.int .w64 selfPtr, .int .w64 sretPtr, .int .w64 w2, .int .w64 w3,
               .int .w64 w4, .int .w64 w5, .int .w64 w6] := by
          prog_enter
          prog_steps_block
          refine wpProgOps_call_ext_gpr0_bupd (sym := 7) (cc := 7)
            (xs := [selfPtr + 0xc0#64])
            (F := ptsToUninit (selfPtr + 0x90#64) 24 ∗
                  ptsToUninit (selfPtr + 0xa8#64) 24 ∗
                  ptsToUninit (selfPtr + 0xd8#64) 32 ∗ Frame)
            rfl (⟨rfl, selfPtr + 0xc0#64, ch.messageKeys, pa, sa, rfl⟩ :
              (senderExt m dqKp ourKp).calls 7 7 (dropVecMkV4Spec m (selfPtr + 0xc0#64) ch.messageKeys pa sa))
            (by rfl) rfl ?_ ?_
          · refine AtomSep.goal_bupd_trans _ _ _
              (Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit (selfPtr + 0x90#64) 24) ∗
                ((|==> ptsToUninit (selfPtr + 0xa8#64) 24) ∗
                 (|==> ptsToUninit (selfPtr + 0xd8#64) 32) ∗
                 VecProtoMessageKeyOwn m.Block (selfPtr + 0xc0#64) .full ch.messageKeys ∗
                 m.Heap pa sa ∗ Frame))
                (bupd_frame_r _ _)) ?_
            refine AtomSep.goal_bupd_trans _ _ _
              (Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit (selfPtr + 0xa8#64) 24) ∗
                (ptsToUninit (selfPtr + 0x90#64) 24 ∗
                 (|==> ptsToUninit (selfPtr + 0xd8#64) 32) ∗
                 VecProtoMessageKeyOwn m.Block (selfPtr + 0xc0#64) .full ch.messageKeys ∗
                 m.Heap pa sa ∗ Frame))
                (bupd_frame_r _ _)) ?_
            refine Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit (selfPtr + 0xd8#64) 32) ∗
              (ptsToUninit (selfPtr + 0x90#64) 24 ∗ ptsToUninit (selfPtr + 0xa8#64) 24 ∗
               VecProtoMessageKeyOwn m.Block (selfPtr + 0xc0#64) .full ch.messageKeys ∗
               m.Heap pa sa ∗ Frame)) ?_
            refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
            dsimp only
            rw [pure_eq_emp rfl, emp_sepConj]
            sep_perm
          · dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
            refine Entails.trans ?_ hB24
            have hmerge :
                (ptsToUninit (selfPtr + 0x90#64) 24 ∗
                 ptsToUninit (selfPtr + 0xa8#64) 24 ∗
                 ptsToUninit (selfPtr + 0xc0#64) 24 ∗
                 ptsToUninit (selfPtr + 0xd8#64) 32) ⊢
                ptsToUninit (selfPtr + 0x90#64) 104 := by
              have h1 := ptsToUninit_add (addr := selfPtr + 0x90#64) (m := 24) (n := 24) (by decide)
              have h2 := ptsToUninit_add (addr := selfPtr + 0x90#64) (m := 48) (n := 24) (by decide)
              have h3 := ptsToUninit_add (addr := selfPtr + 0x90#64) (m := 72) (n := 32) (by decide)
              simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3
              rw [show (104 : Nat) = 72 + 32 from rfl, h3,
                  show (72 : Nat) = 48 + 24 from rfl, h2,
                  show (48 : Nat) = 24 + 24 from rfl, h1]
              sep_perm
            sep_rw [hmerge]
            refine Entails.trans (sepConj_mono_left _ (bupd_intro _)) (by sep_perm)
        cases hckOpt : ch.chainKey with
        | none =>
          dsimp only [OptProtoChainKeyOwn]
          simp only [AtomSep.sepConj_assoc, AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
          refine sepExists_elim fun pad24 => ?_
          simp only [sep_pure_pull_mid]
          refine pure_sepConj_elim_left fun ⟨_, hpad24⟩ => ?_
          prog_enter
          prog_steps_block
          prog_branch_true by decide
          refine Entails.trans ?_ hB23
          have hu := uninit_of_niche_tail (selfPtr + 0xd8#64) vecNoneNicheWord pad24 32 (by omega)
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at hu
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsToU64 (selfPtr + 0xd8#64) .full vecNoneNicheWord ∗ ptsTo (selfPtr + 0xe0#64) .full pad24) ∗
            ((|==> ptsToUninit (selfPtr + 0x90#64) 24) ∗
             (|==> ptsToUninit (selfPtr + 0xa8#64) 24) ∗
             VecProtoMessageKeyOwn m.Block (selfPtr + 0xc0#64) .full ch.messageKeys ∗
             m.Heap pa sa ∗ Frame)) ?_
          exact Entails.trans (sepConj_mono_left _ hu) (by sep_perm)
        | some ck0 =>
          dsimp only [OptProtoChainKeyOwn, RustVecU8Own]
          simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc, ↓reduceIte,
            AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
          refine sepExists_elim fun pad4 => sepExists_elim fun cap3 => sepExists_elim fun bp3 => ?_
          rw [sep_pure_pull_mid]; rw [sep_pure_pull_mid]; rw [sep_pure_pull_mid]
          refine pure_sepConj_elim_left fun ⟨_, hpad4⟩ => ?_
          rw [sep_pure_pull_mid]; rw [sep_pure_pull_mid]; rw [sep_pure_pull_mid]
          refine pure_sepConj_elim_left fun ⟨_, hle3, h63_3, hbp3ne, hbp3bnd⟩ => ?_
          have hu32 : (ptsToU64 (selfPtr + 0xd8#64) .full (BitVec.ofNat 64 cap3) ∗
              ptsToU64 (selfPtr + 0xe0#64) .full bp3 ∗
              ptsToU64 (selfPtr + 0xe8#64) .full (BitVec.ofNat 64 ck0.key.length) ∗
              ptsToU32 (selfPtr + 0xf0#64) .full ck0.index ∗
              ptsTo (selfPtr + 0xf4#64) .full pad4) ⊢
              |==> ptsToUninit (selfPtr + 0xd8#64) 32 := by
            have h24 := uninit_of_vecHdr24 (selfPtr + 0xd8#64) (BitVec.ofNat 64 cap3) bp3
              (BitVec.ofNat 64 ck0.key.length)
            have h8 := uninit_of_u32_pad4 (selfPtr + 0xf0#64) ck0.index pad4 hpad4
            simp only [BitVec.add_assoc, BitVec.reduceAdd] at h24 h8
            refine Entails.trans (by sep_perm : _ ⊢
              (ptsToU64 (selfPtr + 0xd8#64) .full (BitVec.ofNat 64 cap3) ∗
               ptsToU64 (selfPtr + 0xe0#64) .full bp3 ∗
               ptsToU64 (selfPtr + 0xe8#64) .full (BitVec.ofNat 64 ck0.key.length)) ∗
              (ptsToU32 (selfPtr + 0xf0#64) .full ck0.index ∗
               ptsTo (selfPtr + 0xf4#64) .full pad4)) ?_
            refine AtomSep.goal_bupd_trans _ _ _ (Entails.trans (sepConj_mono_left _ h24) (bupd_frame_r _ _)) ?_
            refine Entails.trans (sepConj_mono_right _ h8) (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
            have hadd := ptsToUninit_add (addr := selfPtr + 0xd8#64) (m := 24) (n := 8) (by decide)
            simp only [BitVec.add_assoc, BitVec.reduceAdd] at hadd
            rw [show (32 : Nat) = 24 + 8 from rfl, hadd]
            exact Entails.rfl
          prog_enter
          prog_steps_block
          by_cases hc3 : cap3 = 0
          · prog_branch_true by rw [hc3]; decide
            simp only [hc3, ↓reduceIte, emp_sepConj]
            refine Entails.trans ?_ hB23
            refine Entails.trans (by sep_perm : _ ⊢
              (ptsToU64 (selfPtr + 0xd8#64) .full (BitVec.ofNat 64 0) ∗
               ptsToU64 (selfPtr + 0xe0#64) .full bp3 ∗
               ptsToU64 (selfPtr + 0xe8#64) .full (BitVec.ofNat 64 ck0.key.length) ∗
               ptsToU32 (selfPtr + 0xf0#64) .full ck0.index ∗
               ptsTo (selfPtr + 0xf4#64) .full pad4) ∗
              ((|==> ptsToUninit (selfPtr + 0x90#64) 24) ∗
               (|==> ptsToUninit (selfPtr + 0xa8#64) 24) ∗
               VecProtoMessageKeyOwn m.Block (selfPtr + 0xc0#64) .full ch.messageKeys ∗
               m.Heap pa sa ∗ Frame)) ?_
            exact Entails.trans (sepConj_mono_left _ (hc3 ▸ hu32)) (by sep_perm)
          · have hslt : ((BitVec.ofNat 64 cap3 - 1#64).slt 0#64 !=
                ProofLib.V4.evalOvfPred .subS .w64 (BitVec.ofNat 64 cap3) 1#64) = false := by
              rw [Bool.eq_false_iff]; intro h
              have hlt := (ProofLib.Core.V5.cmp_lt_signed_iff .w64 (BitVec.ofNat 64 cap3) 1#64).mp h
              exact hc3 ((slt_one_eq_true_iff h63_3).mp (BitVec.slt_iff_toInt_lt.mpr hlt))
            prog_branch_false by exact hslt
            simp only [hc3, ↓reduceIte]
            prog_enter
            prog_steps_block
            have hcap3_toNat : (BitVec.ofNat 64 cap3).toNat = cap3 := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            refine wpProgOps_call_ext_gpr0_bupd (sym := 6) (cc := 5)
              (xs := [bp3, BitVec.ofNat 64 cap3, 1#64])
              (F := (|==> ptsToUninit (selfPtr + 0x90#64) 24) ∗
                    (|==> ptsToUninit (selfPtr + 0xa8#64) 24) ∗
                    (|==> ptsToUninit (selfPtr + 0xd8#64) 32) ∗
                    VecProtoMessageKeyOwn m.Block (selfPtr + 0xc0#64) .full ch.messageKeys ∗
                    Frame)
              rfl (⟨rfl, bp3, cap3, pa, sa, rfl⟩ :
                (senderExt m dqKp ourKp).calls 6 5 (deallocV4Spec m bp3 cap3 pa sa))
              (by rfl) rfl ?_ ?_
            · have hud := uninit_of_vec_data bp3 cap3 ck0.key hle3 (by omega)
              sep_rw [hud]
              dsimp only
              rw [pure_eq_emp ⟨rfl, hbp3ne⟩, emp_sepConj]
              refine Entails.trans ?_ (bupd_intro _)
              refine Entails.trans (by sep_perm : _ ⊢
                (ptsToU64 (selfPtr + 0xd8#64) .full (BitVec.ofNat 64 cap3) ∗
                 ptsToU64 (selfPtr + 0xe0#64) .full bp3 ∗
                 ptsToU64 (selfPtr + 0xe8#64) .full (BitVec.ofNat 64 ck0.key.length) ∗
                 ptsToU32 (selfPtr + 0xf0#64) .full ck0.index ∗
                 ptsTo (selfPtr + 0xf4#64) .full pad4) ∗
                (ptsToUninit bp3 cap3 ∗ m.Block bp3 cap3 ∗ m.Heap pa sa ∗
                 (|==> ptsToUninit (selfPtr + 0x90#64) 24) ∗
                 (|==> ptsToUninit (selfPtr + 0xa8#64) 24) ∗
                 VecProtoMessageKeyOwn m.Block (selfPtr + 0xc0#64) .full ch.messageKeys ∗ Frame)) ?_
              exact Entails.trans (sepConj_mono_left _ hu32) (by sep_perm)
            · dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
              refine Entails.trans ?_ hB23
              sep_perm
      have hu2 := uninit_of_vecHdr24 (selfPtr + 0xa8#64) (BitVec.ofNat 64 cap2) bp2
        (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hu2
      by_cases hc2 : cap2 = 0
      · have hbeq2 : (BitVec.ofNat 64 cap2 == 0#64) = true := by
          rw [beq_iff_eq, hc2]
        prog_branch_true by simp only [hbeq2]
        simp only [hc2, ↓reduceIte, emp_sepConj]
        refine Entails.trans ?_ hB21
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 (selfPtr + 0xa8#64) .full (BitVec.ofNat 64 0) ∗
           ptsToU64 (selfPtr + 0xb0#64) .full bp2 ∗
           ptsToU64 (selfPtr + 0xb8#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length)) ∗
          ((|==> ptsToUninit (selfPtr + 0x90#64) 24) ∗
           VecProtoMessageKeyOwn m.Block (selfPtr + 0xc0#64) .full ch.messageKeys ∗
           OptProtoChainKeyOwn m.Block (selfPtr + 0xd8#64) .full ch.chainKey ∗
           m.Heap pa sa ∗ Frame)) ?_
        exact Entails.trans (sepConj_mono_left _ (hc2 ▸ hu2)) (by sep_perm)
      · have hbeq2 : (BitVec.ofNat 64 cap2 == 0#64) = false := by
          rw [beq_eq_false_iff_ne]
          intro h; have htn := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at htn; omega
        prog_branch_false by simp only [hbeq2]
        simp only [hc2, ↓reduceIte]
        prog_enter
        prog_steps_block
        refine wpProgOps_call_ext_gpr0_bupd (sym := 6) (cc := 5)
          (xs := [bp2, BitVec.ofNat 64 cap2, 1#64])
          (F := (|==> ptsToUninit (selfPtr + 0x90#64) 24) ∗
                (|==> ptsToUninit (selfPtr + 0xa8#64) 24) ∗
                VecProtoMessageKeyOwn m.Block (selfPtr + 0xc0#64) .full ch.messageKeys ∗
                OptProtoChainKeyOwn m.Block (selfPtr + 0xd8#64) .full ch.chainKey ∗
                Frame)
          rfl (⟨rfl, bp2, cap2, pa, sa, rfl⟩ :
            (senderExt m dqKp ourKp).calls 6 5 (deallocV4Spec m bp2 cap2 pa sa))
          (by rfl) rfl ?_ ?_
        · have hud := uninit_of_vec_data bp2 cap2 ch.senderRatchetKeyPrivate hle2 (by omega)
          sep_rw [hud]
          dsimp only
          rw [pure_eq_emp ⟨rfl, hbp2ne⟩, emp_sepConj]
          refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsToU64 (selfPtr + 0xa8#64) .full (BitVec.ofNat 64 cap2) ∗
             ptsToU64 (selfPtr + 0xb0#64) .full bp2 ∗
             ptsToU64 (selfPtr + 0xb8#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length)) ∗
            (ptsToUninit bp2 cap2 ∗ m.Block bp2 cap2 ∗ m.Heap pa sa ∗
             (|==> ptsToUninit (selfPtr + 0x90#64) 24) ∗
             VecProtoMessageKeyOwn m.Block (selfPtr + 0xc0#64) .full ch.messageKeys ∗
             OptProtoChainKeyOwn m.Block (selfPtr + 0xd8#64) .full ch.chainKey ∗ Frame)) ?_
          exact Entails.trans (sepConj_mono_left _ hu2) (by sep_perm)
        · dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
          refine Entails.trans ?_ hB21
          sep_perm
    have hu1 := uninit_of_vecHdr24 (selfPtr + 0x90#64) (BitVec.ofNat 64 cap1) bp1
      (BitVec.ofNat 64 ch.senderRatchetKey.length)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hu1
    by_cases hc1 : cap1 = 0
    · have hbeq1 : (BitVec.ofNat 64 cap1 == 0#64) = true := by
        rw [beq_iff_eq, hc1]
      prog_branch_true by simp only [hbeq1]
      simp only [hc1, ↓reduceIte, emp_sepConj]
      refine Entails.trans ?_ hB19
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 (selfPtr + 0x90#64) .full (BitVec.ofNat 64 0) ∗
         ptsToU64 (selfPtr + 0x98#64) .full bp1 ∗
         ptsToU64 (selfPtr + 0xa0#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length)) ∗
        (RustVecU8Own m.Block (selfPtr + 0xa8#64) .full ch.senderRatchetKeyPrivate ∗
         VecProtoMessageKeyOwn m.Block (selfPtr + 0xc0#64) .full ch.messageKeys ∗
         OptProtoChainKeyOwn m.Block (selfPtr + 0xd8#64) .full ch.chainKey ∗
         m.Heap pa sa ∗ Frame)) ?_
      exact Entails.trans (sepConj_mono_left _ (hc1 ▸ hu1)) (by sep_perm)
    · have hbeq1 : (BitVec.ofNat 64 cap1 == 0#64) = false := by
        rw [beq_eq_false_iff_ne]
        intro h; have htn := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at htn; omega
      prog_branch_false by simp only [hbeq1]
      simp only [hc1, ↓reduceIte]
      prog_enter
      prog_steps_block
      refine wpProgOps_call_ext_gpr0_bupd (sym := 6) (cc := 5)
        (xs := [bp1, BitVec.ofNat 64 cap1, 1#64])
        (F := (|==> ptsToUninit (selfPtr + 0x90#64) 24) ∗
              RustVecU8Own m.Block (selfPtr + 0xa8#64) .full ch.senderRatchetKeyPrivate ∗
              VecProtoMessageKeyOwn m.Block (selfPtr + 0xc0#64) .full ch.messageKeys ∗
              OptProtoChainKeyOwn m.Block (selfPtr + 0xd8#64) .full ch.chainKey ∗
              Frame)
        rfl (⟨rfl, bp1, cap1, pa, sa, rfl⟩ :
          (senderExt m dqKp ourKp).calls 6 5 (deallocV4Spec m bp1 cap1 pa sa))
        (by rfl) rfl ?_ ?_
      · have hud := uninit_of_vec_data bp1 cap1 ch.senderRatchetKey hle1 (by omega)
        sep_rw [hud]
        dsimp only
        rw [pure_eq_emp ⟨rfl, hbp1ne⟩, emp_sepConj]
        refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 (selfPtr + 0x90#64) .full (BitVec.ofNat 64 cap1) ∗
           ptsToU64 (selfPtr + 0x98#64) .full bp1 ∗
           ptsToU64 (selfPtr + 0xa0#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length)) ∗
          (ptsToUninit bp1 cap1 ∗ m.Block bp1 cap1 ∗ m.Heap pa sa ∗
           RustVecU8Own m.Block (selfPtr + 0xa8#64) .full ch.senderRatchetKeyPrivate ∗
           VecProtoMessageKeyOwn m.Block (selfPtr + 0xc0#64) .full ch.messageKeys ∗
           OptProtoChainKeyOwn m.Block (selfPtr + 0xd8#64) .full ch.chainKey ∗ Frame)) ?_
        exact Entails.trans (sepConj_mono_left _ hu1) (by sep_perm)
      · dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
        refine Entails.trans ?_ hB19
        sep_perm

private theorem wp_with_sender_chain
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sretPtr selfPtr ourKpPtr ckPtr : BitVec 64) (dqKp dqCk : Dfrac)
    (sd : ProtoSessionData) (ourKp : KeyPair) (ck : ChainKey)
    (physAvail slotsAvail physNeed slotsNeed : Nat)
    (cfg : Arm64CallCfg)
    (hpn : sessionStateWithSenderChainPhysNeed ≤ physNeed)
    (hsln : sessionStateWithSenderChainSlotsNeed ≤ slotsNeed) :
    (ptsTo (pl.atomAddr cst16_off1c0AtomId) .discarded cst16_off1c0Atom.bytes ∗
     ⌜sretPtr.toNat + 344 ≤ 2 ^ 64 ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
     ptsToUninit sretPtr 344 ∗
     SessionStructureOwn m.Block selfPtr .full sd ∗
     KeyPairAt ourKpPtr dqKp ourKp ∗
     ChainKeyAt ckPtr dqCk ck ∗
     m.Heap physAvail slotsAvail) ⊢
    wpProgCall arm64V4Arch .erased senderProg (senderExt m dqKp ourKp) cfg (fun o _ => onExit o)
      9 0 [.int .w64 sretPtr, .int .w64 selfPtr, .int .w64 ourKpPtr, .int .w64 ckPtr]
      (fun rets =>
        ⌜rets = []⌝ ∗
        SessionStructureOwn m.Block sretPtr .full (newSenderSd sd ourKp ck) ∗
        ptsToUninit selfPtr 344 ∗
        KeyPairAt ourKpPtr dqKp ourKp ∗
        ChainKeyAt ckPtr dqCk ck ∗
        (∃ₛ pa' sa', ⌜physAvail - physNeed ≤ pa' ∧ slotsAvail - slotsNeed ≤ sa'⌝ ∗ m.Heap pa' sa')) := by
  rw [sep_pure_pull_mid]
  refine pure_sepConj_elim_left fun ⟨hsret344, hpa_ok, hsa_ok⟩ => ?_
  conv_lhs => dsimp only [SessionStructureOwn, KeyPairAt, ChainKeyAt]
  simp only [AtomSep.sepConj_assoc]
  rw [sep_pure_pull_mid]; rw [sep_pure_pull_mid]
  refine pure_sepConj_elim_left fun hself344 => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜ourKpPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗ ⌜ckPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗
    (ptsTo (pl.atomAddr cst16_off1c0AtomId) .discarded cst16_off1c0Atom.bytes ∗
     ptsToUninit sretPtr 344 ∗
     RustVecU8Own m.Block selfPtr .full sd.localIdentityPublic ∗
     RustVecU8Own m.Block (selfPtr + 0x18#64) .full sd.remoteIdentityPublic ∗
     RustVecU8Own m.Block (selfPtr + 0x30#64) .full sd.rootKey ∗
     VecProtoChainOwn m.Block (selfPtr + 0x48#64) .full sd.receiverChains ∗
     RustVecU8Own m.Block (selfPtr + 0x60#64) .full sd.aliceBaseKey ∗
     RustVecU8Own m.Block (selfPtr + 0x78#64) .full sd.pqRatchetState ∗
     OptProtoChainOwn m.Block (selfPtr + 0x90#64) .full sd.senderChain ∗
     OptPendingPreKeyOwn m.Block (selfPtr + 0xf8#64) .full sd.pendingPreKey ∗
     OptPendingKyberOwn m.Block (selfPtr + 0x128#64) .full sd.pendingKyberPreKey ∗
     ptsToU32 (selfPtr + 0x148#64) .full sd.sessionVersion ∗
     ptsToU32 (selfPtr + 0x14c#64) .full sd.previousCounter ∗
     ptsToU32 (selfPtr + 0x150#64) .full sd.remoteRegistrationId ∗
     ptsToU32 (selfPtr + 0x154#64) .full sd.localRegistrationId ∗
     PublicKeyAt ourKpPtr dqKp ourKp.publicKey ∗
     PrivateKeyAt (ourKpPtr + 32#64) dqKp ourKp.privateKey ∗
     ptsTo ckPtr dqCk (keyToBytes32 ck.key) ∗
     ptsToU32 (ckPtr + 0x20#64) dqCk ck.index ∗
     m.Heap physAvail slotsAvail)) ?_
  refine pure_sepConj_elim_left fun hkp64 => ?_
  refine pure_sepConj_elim_left fun hck36 => ?_
  have hpub33 : ourKp.publicKey.serialize.length = 33 := by
    simp [CryptoGames.LibsignalSession.PublicKey.serialize]
  have hpriv32 : ourKp.privateKey.bytes.toList.length = 32 := by simp
  have hck32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  let pa1 := physAvail - mallocPhysCost 32
  let sa1 := slotsAvail - mallocSlotsCost 32
  let pa2 := pa1 - mallocPhysCost 33
  let sa2 := sa1 - mallocSlotsCost 33
  let pa3 := pa2 - mallocPhysCost 33
  let sa3 := sa2 - mallocSlotsCost 33
  let pa4 := pa3 - mallocPhysCost 32
  let sa4 := sa3 - mallocSlotsCost 32
  let pa5 := pa4 - mallocPhysCost 32
  let sa5 := sa4 - mallocSlotsCost 32
  have hbudget : 3 * mallocPhysCost 32 + 2 * mallocPhysCost 33 ≤ physAvail ∧
      3 * mallocSlotsCost 32 + 2 * mallocSlotsCost 33 ≤ slotsAvail := by
    dsimp only [sessionStateWithSenderChainPhysNeed, sessionStateWithSenderChainSlotsNeed] at hpn hsln
    omega
  prog_inline
  intro ab _
  -- Extract alloca bounds and split `ab 0` (32B) into `[8, 24]`.
  conv_lhs =>
    rw [show midAllocaRes AtomSep.IPM.instIpmLogicAtomSep
        GeneratedLean.VDec.ProtoV5WithSenderChainDecomp.protoWithSenderChain_l1.allocas ab =
        (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ emp) from rfl]
  rw [sep_pure_pull_mid]
  refine pure_sepConj_elim_left fun habBnd => ?_
  simp only [sepConj_emp]
  prog_alloca_split (ab 0) into [8, 24]
  -- Pack `SessionSenderFrame` so it stays compact across B0..B24.
  have hframe_pack :
      (RustVecU8Own m.Block selfPtr .full sd.localIdentityPublic ∗
       RustVecU8Own m.Block (selfPtr + 0x18#64) .full sd.remoteIdentityPublic ∗
       RustVecU8Own m.Block (selfPtr + 0x30#64) .full sd.rootKey ∗
       VecProtoChainOwn m.Block (selfPtr + 0x48#64) .full sd.receiverChains ∗
       RustVecU8Own m.Block (selfPtr + 0x60#64) .full sd.aliceBaseKey ∗
       RustVecU8Own m.Block (selfPtr + 0x78#64) .full sd.pqRatchetState ∗
       OptPendingPreKeyOwn m.Block (selfPtr + 0xf8#64) .full sd.pendingPreKey ∗
       OptPendingKyberOwn m.Block (selfPtr + 0x128#64) .full sd.pendingKyberPreKey ∗
       ptsToU32 (selfPtr + 0x148#64) .full sd.sessionVersion ∗
       ptsToU32 (selfPtr + 0x14c#64) .full sd.previousCounter ∗
       ptsToU32 (selfPtr + 0x150#64) .full sd.remoteRegistrationId ∗
       ptsToU32 (selfPtr + 0x154#64) .full sd.localRegistrationId) ⊢
      SessionSenderFrame m.Block selfPtr sd := by
    unfold SessionSenderFrame; exact Entails.rfl
  sep_rw [hframe_pack]
  -- B0: load `ck.index`, call shim (0), call `__rust_alloc(32, 1)` (1) → `ckBuf`.
  prog_enter
  prog_steps_block
  refine wpProgOps_call_ext_gpr0 (sym := 0) (cc := 1) (xs := [])
    (F := _) rfl (⟨rfl, rfl⟩ : (senderExt m dqKp ourKp).calls 0 1 shimV4Spec) (by rfl) rfl (by sep_perm) ?_
  rw [emp_sepConj]
  prog_steps_block
  refine wpProgOps_call_ext_gpr1 (sym := 1) (cc := 2) (xs := [32#64, 1#64])
    (F := _) rfl (⟨rfl, physAvail, slotsAvail, rfl⟩ :
      (senderExt m dqKp ourKp).calls 1 2 (allocV4Spec m physAvail slotsAvail)) (by rfl) rfl
    (by
      dsimp only
      rw [pure_eq_emp ⟨by decide, by decide, by decide, by decide, by simp; omega, by simp; omega⟩, emp_sepConj]
      sep_perm) ?_
  intro ckBuf
  dsimp only
  simp only [AtomSep.sepConj_assoc, sep_pure_pull_mid]
  refine pure_sepConj_elim_left fun ⟨hckNe, _, hckBnd⟩ => ?_
  change ckBuf.toNat + 32 ≤ 2 ^ 64 at hckBnd
  prog_steps_block
  have hckNe_b : (ckBuf == 0#64) = false := beq_eq_false_iff_ne.mpr hckNe
  prog_branch_false by simp only [hckNe_b]
  -- B1: copy 32B `ck.key` (2× w128), call `PublicKey::serialize(ourKpPtr)` (2) → `(tmpPubBuf, tmpPubLen)`.
  have hck_split : ptsTo ckPtr dqCk (keyToBytes32 ck.key) =
      (ptsTo ckPtr dqCk (leBytes128 (word128OfBytesLE (keyToBytes32 ck.key) 0)) ∗
       ptsTo (ckPtr + 16#64) dqCk (leBytes128 (word128OfBytesLE (keyToBytes32 ck.key) 16))) := by
    rw [← leBytes128_pair32 hck32, ptsTo_append (by simp)]
    simp
  rw [hck_split]
  prog_alloca_split ckBuf into [16, 16]
  prog_enter
  prog_steps_block
  have hck_join :
      (ptsTo ckBuf .full (leBytes128 (word128OfBytesLE (keyToBytes32 ck.key) 0)) ∗
       ptsTo (ckBuf + 16#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 ck.key) 16))) =
      ptsTo ckBuf .full (keyToBytes32 ck.key) :=
    (by rw [← leBytes128_pair32 hck32, ptsTo_append (by simp)]; simp :
      ptsTo ckBuf .full (keyToBytes32 ck.key) = _).symm
  have hck_src_join :
      (ptsTo ckPtr dqCk (leBytes128 (word128OfBytesLE (keyToBytes32 ck.key) 0)) ∗
       ptsTo (ckPtr + 16#64) dqCk (leBytes128 (word128OfBytesLE (keyToBytes32 ck.key) 16))) =
      ptsTo ckPtr dqCk (keyToBytes32 ck.key) := hck_split.symm
  sep_rw [hck_join]
  sep_rw [hck_src_join]
  refine wpProgOps_call_ext_gpr2 (sym := 2) (cc := 3) (xs := [ourKpPtr])
    (F := _) rfl (⟨rfl, ourKpPtr, pa1, sa1, rfl⟩ :
      (senderExt m dqKp ourKp).calls 2 3 (pubSerV4Spec m ourKpPtr dqKp ourKp.publicKey pa1 sa1))
    (by rfl) rfl
    (by
      dsimp only
      rw [pure_eq_emp ⟨rfl, by dsimp only [pa1]; omega, by dsimp only [sa1]; omega⟩, emp_sepConj]
      sep_perm) ?_
  intro tmpPubBuf tmpPubLen
  dsimp only [BoxSliceRegsOwn]
  simp only [AtomSep.sepConj_assoc, sep_pure_pull_mid]
  refine pure_sepConj_elim_left fun ⟨_, htmpPubNe, htmpPubBnd, htmpPubLen⟩ => ?_
  rw [hpub33] at htmpPubLen htmpPubBnd ⊢
  subst htmpPubLen
  simp only [show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
  prog_steps_block
  -- B4 → B5: call shim (0), call `__rust_alloc(33, 1)` (1) → `pubBuf`
  prog_enter
  prog_steps_block
  prog_enter
  refine wpProgOps_call_ext_gpr0 (sym := 0) (cc := 1) (xs := [])
    (F := _) rfl (⟨rfl, rfl⟩ : (senderExt m dqKp ourKp).calls 0 1 shimV4Spec) (by rfl) rfl (by sep_perm) ?_
  rw [emp_sepConj]
  prog_steps_block
  refine wpProgOps_call_ext_gpr1 (sym := 1) (cc := 2) (xs := [33#64, 1#64])
    (F := _) rfl (⟨rfl, pa2, sa2, rfl⟩ :
      (senderExt m dqKp ourKp).calls 1 2 (allocV4Spec m pa2 sa2)) (by rfl) rfl
    (by
      dsimp only
      rw [pure_eq_emp ⟨by decide, by decide, by decide, by decide,
        by dsimp only [pa2, pa1]; simp; omega, by dsimp only [sa2, sa1]; simp; omega⟩, emp_sepConj]
      sep_perm) ?_
  intro pubBuf
  dsimp only
  simp only [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hpubNe, _, hpubBnd⟩ => ?_
  change pubBuf.toNat + 33 ≤ 2 ^ 64 at hpubBnd
  prog_steps_block
  have hpubNe_b : (pubBuf == 0#64) = false := beq_eq_false_iff_ne.mpr hpubNe
  prog_branch_false by simp only [hpubNe_b]
  -- B6: `memcpy(pubBuf, tmpPubBuf, 33)` (4), `PrivateKey::serialize(ourKpPtr + 32, ab 0 + 8)` (5)
  prog_enter
  prog_steps_block
  refine wpProgOps_call_ext_gpr0 (sym := 4) (cc := 5) (xs := [pubBuf, tmpPubBuf, 33#64])
    (F := _) rfl (⟨rfl, .full, ourKp.publicKey.serialize, rfl⟩ :
      (senderExt m dqKp ourKp).calls 4 5 (memcpyV4Spec .full ourKp.publicKey.serialize))
    (by rfl) rfl
    (by
      dsimp only
      rw [pure_eq_emp ⟨hpub33, hpubBnd, htmpPubBnd⟩, emp_sepConj]
      sep_perm) ?_
  dsimp only
  prog_steps_block
  have hab8_bnd : (ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
    have : (ab 0 + 8#64).toNat = (ab 0).toNat + 8 := by
      rw [BitVec.toNat_add_of_lt (by simp; omega)]; simp
    omega
  refine wpProgOps_call_ext_sret (sym := 5) (cc := 6) (sretPtr := ab 0 + 8#64)
    (xs := [ourKpPtr + 32#64])
    (F := _) rfl (⟨rfl, ab 0 + 8#64, ourKpPtr + 32#64, pa3, sa3, rfl⟩ :
      (senderExt m dqKp ourKp).calls 5 6 (privSerV4Spec m (ab 0 + 8#64) (ourKpPtr + 32#64) dqKp ourKp.privateKey pa3 sa3))
    (by rfl) rfl
    (by
      dsimp only
      rw [pure_eq_emp ⟨rfl, rfl, hab8_bnd, by dsimp only [pa3, pa2, pa1]; omega,
        by dsimp only [sa3, sa2, sa1]; omega⟩, emp_sepConj]
      sep_perm) ?_
  dsimp only [RustVecU8Own]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc, ↓reduceIte,
    AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun tmpPrivCap => ?_
  refine sepExists_elim fun tmpPrivBuf => ?_
  rw [sep_pure_pull_mid]
  refine pure_sepConj_elim_left fun ⟨_, hleP, h63P, hneP, hbndP⟩ => ?_
  rw [hpriv32] at hleP ⊢
  have hcapP_ne0 : tmpPrivCap ≠ 0 := by omega
  simp only [hcapP_ne0, ↓reduceIte]
  prog_steps_block
  -- B10 → B11: call shim (0), call `__rust_alloc(32, 1)` (1) → `privBuf`
  prog_enter
  prog_steps_block
  prog_enter
  prog_steps_block
  refine wpProgOps_call_ext_gpr0 (sym := 0) (cc := 1) (xs := [])
    (F := _) rfl (⟨rfl, rfl⟩ : (senderExt m dqKp ourKp).calls 0 1 shimV4Spec) (by rfl) rfl (by sep_perm) ?_
  rw [emp_sepConj]
  prog_steps_block
  refine wpProgOps_call_ext_gpr1 (sym := 1) (cc := 2) (xs := [32#64, 1#64])
    (F := _) rfl (⟨rfl, pa4, sa4, rfl⟩ :
      (senderExt m dqKp ourKp).calls 1 2 (allocV4Spec m pa4 sa4)) (by rfl) rfl
    (by
      dsimp only
      rw [pure_eq_emp ⟨by decide, by decide, by decide, by decide,
        by dsimp only [pa4, pa3, pa2, pa1]; simp; omega, by dsimp only [sa4, sa3, sa2, sa1]; simp; omega⟩, emp_sepConj]
      sep_perm) ?_
  intro privBuf
  dsimp only
  simp only [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hprivNe, _, hprivBnd⟩ => ?_
  change privBuf.toNat + 32 ≤ 2 ^ 64 at hprivBnd
  prog_steps_block
  have hprivNe_b : (privBuf == 0#64) = false := beq_eq_false_iff_ne.mpr hprivNe
  prog_branch_false by simp only [hprivNe_b]
  -- B12: store `privBuf` at `ab 0`, `memcpy(privBuf, tmpPrivBuf, 32)` (4), load `tmpPrivCap` → B13
  prog_enter
  prog_steps_block
  refine wpProgOps_call_ext_gpr0 (sym := 4) (cc := 5) (xs := [privBuf, tmpPrivBuf, 32#64])
    (F := _) rfl (⟨rfl, .full, ourKp.privateKey.bytes.toList, rfl⟩ :
      (senderExt m dqKp ourKp).calls 4 5 (memcpyV4Spec .full ourKp.privateKey.bytes.toList))
    (by rfl) rfl
    (by
      dsimp only
      have htmpBnd32 : tmpPrivBuf.toNat + 32 ≤ 2 ^ 64 := by omega
      rw [pure_eq_emp ⟨hpriv32, hprivBnd, htmpBnd32⟩, emp_sepConj]
      sep_perm) ?_
  dsimp only
  prog_steps_block
  have hcapP_beq : (BitVec.ofNat 64 tmpPrivCap == 0#64) = false := by
    rw [Bool.eq_false_iff]
    intro h; exact hcapP_ne0 ((ofNat64_eq_zero_iff (by omega)).mp h)
  prog_branch_false by simp only [hcapP_beq]
  -- B13: `__rust_dealloc(tmpPrivBuf, tmpPrivCap, 1)` (6) + reclaim `ab 0 + 8` (24B) → B14
  prog_enter
  prog_steps_block
  refine wpProgOps_call_ext_gpr0_bupd (sym := 6) (cc := 5)
    (xs := [tmpPrivBuf, BitVec.ofNat 64 tmpPrivCap, 1#64])
    (F := ptsToUninit (ab 0 + 8#64) 24 ∗
      ptsToU64 (ab 0) .full privBuf ∗
      ptsTo privBuf .full ourKp.privateKey.bytes.toList ∗ m.Block privBuf 32 ∗
      ptsTo pubBuf .full ourKp.publicKey.serialize ∗ m.Block pubBuf 33 ∗
      ptsTo tmpPubBuf .full ourKp.publicKey.serialize ∗ m.Block tmpPubBuf 33 ∗
      ptsTo ckBuf .full (keyToBytes32 ck.key) ∗ m.Block ckBuf 32 ∗
      ptsTo (pl.atomAddr cst16_off1c0AtomId) .discarded cst16_off1c0Atom.bytes ∗
      ptsToUninit sretPtr 344 ∗ SessionSenderFrame m.Block selfPtr sd ∗
      OptProtoChainOwn m.Block (selfPtr + 0x90#64) .full sd.senderChain ∗
      PublicKeyAt ourKpPtr dqKp ourKp.publicKey ∗
      PrivateKeyAt (ourKpPtr + 32#64) dqKp ourKp.privateKey ∗
      ptsTo ckPtr dqCk (keyToBytes32 ck.key) ∗
      ptsToU32 (ckPtr + 0x20#64) dqCk ck.index)
    rfl (⟨rfl, tmpPrivBuf, tmpPrivCap, pa5, sa5, rfl⟩ :
      (senderExt m dqKp ourKp).calls 6 5 (deallocV4Spec m tmpPrivBuf tmpPrivCap pa5 sa5))
    (by rfl) rfl ?_ ?_
  · have hud := uninit_of_vec_data tmpPrivBuf tmpPrivCap ourKp.privateKey.bytes.toList
      (by rw [hpriv32]; exact hleP) (by omega)
    rw [hpriv32] at hud
    have huh := uninit_of_vecHdr24 (ab 0 + 8#64) (BitVec.ofNat 64 tmpPrivCap) tmpPrivBuf 32#64
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at huh
    sep_rw [hud]
    sep_rw [huh]
    dsimp only
    rw [pure_eq_emp ⟨rfl, hneP⟩, emp_sepConj]
    refine Entails.trans ?_ (bupd_intro _)
    sep_perm
  · prog_steps_block
    -- B15 (`prog_steps_block` folded B13→B14→B15): `__rust_dealloc(tmpPubBuf, 33, 1)` (6) → B16
    prog_enter
    prog_steps_block
    refine wpProgOps_call_ext_gpr0_bupd (sym := 6) (cc := 5)
      (xs := [tmpPubBuf, 33#64, 1#64])
      (F := ptsToUninit (ab 0 + 8#64) 24 ∗
        ptsToU64 (ab 0) .full privBuf ∗
        ptsTo privBuf .full ourKp.privateKey.bytes.toList ∗ m.Block privBuf 32 ∗
        ptsTo pubBuf .full ourKp.publicKey.serialize ∗ m.Block pubBuf 33 ∗
        ptsTo ckBuf .full (keyToBytes32 ck.key) ∗ m.Block ckBuf 32 ∗
        ptsTo (pl.atomAddr cst16_off1c0AtomId) .discarded cst16_off1c0Atom.bytes ∗
        ptsToUninit sretPtr 344 ∗ SessionSenderFrame m.Block selfPtr sd ∗
        OptProtoChainOwn m.Block (selfPtr + 0x90#64) .full sd.senderChain ∗
        PublicKeyAt ourKpPtr dqKp ourKp.publicKey ∗
        PrivateKeyAt (ourKpPtr + 32#64) dqKp ourKp.privateKey ∗
        ptsTo ckPtr dqCk (keyToBytes32 ck.key) ∗
        ptsToU32 (ckPtr + 0x20#64) dqCk ck.index)
      rfl (⟨rfl, tmpPubBuf, 33, pa5, sa5, rfl⟩ :
        (senderExt m dqKp ourKp).calls 6 5 (deallocV4Spec m tmpPubBuf 33 pa5 sa5))
      (by rfl) rfl ?_ ?_
    · have hpu : ptsTo tmpPubBuf .full ourKp.publicKey.serialize ⊢ |==> ptsToUninit tmpPubBuf 33 :=
        hpub33 ▸ ptsTo_uninit_of_full tmpPubBuf ourKp.publicKey.serialize
      sep_rw [hpu]
      dsimp only
      rw [pure_eq_emp ⟨rfl, htmpPubNe⟩, emp_sepConj]
      refine Entails.trans ?_ (bupd_intro _)
      sep_perm
    · prog_term
      prog_term
      -- Pack `KeyPairAt`, `ChainKeyAt`, and heap post-witness into `TailFrame`.
      have hTailFrame :
          (PublicKeyAt ourKpPtr dqKp ourKp.publicKey ∗
           PrivateKeyAt (ourKpPtr + 32#64) dqKp ourKp.privateKey ∗
           ptsTo ckPtr dqCk (keyToBytes32 ck.key) ∗
           ptsToU32 (ckPtr + 0x20#64) dqCk ck.index ∗
           m.Heap pa5 sa5) ⊢
          (KeyPairAt ourKpPtr dqKp ourKp ∗ ChainKeyAt ckPtr dqCk ck ∗
           (∃ₛ pa' sa', ⌜physAvail - physNeed ≤ pa' ∧ slotsAvail - slotsNeed ≤ sa'⌝ ∗ m.Heap pa' sa')) := by
        dsimp only [KeyPairAt, ChainKeyAt]
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ pa5)))
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ sa5)))
        dsimp only [sessionStateWithSenderChainPhysNeed, sessionStateWithSenderChainSlotsNeed] at hpn hsln
        rw [pure_eq_emp hkp64, pure_eq_emp hck36,
            pure_eq_emp ⟨by dsimp only [pa5, pa4, pa3, pa2, pa1]; omega,
                         by dsimp only [sa5, sa4, sa3, sa2, sa1]; omega⟩,
            emp_sepConj, emp_sepConj, emp_sepConj]
        sep_perm
      have hpost_eq :
          (fun (rets : List Val) => |==>
            (∃ₛ x x_1, ⌜rets = []⌝ ∗
              midAllocaRes AtomSep.IPM.instIpmLogicAtomSep
                GeneratedLean.VDec.ProtoV5WithSenderChainDecomp.protoWithSenderChain_l1.allocas ab ∗
              SessionStructureOwn m.Block sretPtr .full (newSenderSd sd ourKp ck) ∗
              ptsToUninit selfPtr 344 ∗
              KeyPairAt ourKpPtr dqKp ourKp ∗ ChainKeyAt ckPtr dqCk ck ∗
              ⌜physAvail - physNeed ≤ x ∧ slotsAvail - slotsNeed ≤ x_1⌝ ∗ m.Heap x x_1)) =
          (fun (rets : List Val) => |==>
            (⌜rets = []⌝ ∗
              midAllocaRes arm64V4Arch.logic
                GeneratedLean.VDec.ProtoV5WithSenderChainDecomp.protoWithSenderChain_l1.allocas ab ∗
              SessionStructureOwn m.Block sretPtr .full (newSenderSd sd ourKp ck) ∗
              ptsToUninit selfPtr 344 ∗
              (KeyPairAt ourKpPtr dqKp ourKp ∗ ChainKeyAt ckPtr dqCk ck ∗
               (∃ₛ pa' sa', ⌜physAvail - physNeed ≤ pa' ∧ slotsAvail - slotsNeed ≤ sa'⌝ ∗ m.Heap pa' sa')))) := by
        funext rets
        congr 1
        simp only [AtomSep.sepExists_sepConj_right]
        rfl
      rw [hpost_eq]
      -- Enter B16 (`wp_drop_old_senderChain`) → B24 (`wp_write_and_tail_memcpy`).
      let dropFrame : SepProp :=
        ptsToUninit (ab 0 + 8#64) 24 ∗
        ptsToU64 (ab 0) .full privBuf ∗
        ptsTo privBuf .full ourKp.privateKey.bytes.toList ∗ m.Block privBuf 32 ∗
        ptsTo pubBuf .full ourKp.publicKey.serialize ∗ m.Block pubBuf 33 ∗
        ptsTo ckBuf .full (keyToBytes32 ck.key) ∗ m.Block ckBuf 32 ∗
        ptsTo (pl.atomAddr cst16_off1c0AtomId) .discarded cst16_off1c0Atom.bytes ∗
        ptsToUninit sretPtr 344 ∗ SessionSenderFrame m.Block selfPtr sd ∗
        PublicKeyAt ourKpPtr dqKp ourKp.publicKey ∗
        PrivateKeyAt (ourKpPtr + 32#64) dqKp ourKp.privateKey ∗
        ptsTo ckPtr dqCk (keyToBytes32 ck.key) ∗
        ptsToU32 (ckPtr + 0x20#64) dqCk ck.index
      refine Entails.trans ?_ (wp_drop_old_senderChain m dqKp ourKp cfg ab
        selfPtr sretPtr 33#64 32#64 (BitVec.zeroExtend 64 ck.index) ckBuf pubBuf
        sd.senderChain pa5 sa5 _ _ dropFrame ?_)
      · dsimp only [dropFrame]; sep_perm
      · dsimp only [dropFrame]
        refine Entails.trans ?_ (wp_write_and_tail_memcpy m dqKp ourKp cfg ab
          sretPtr selfPtr pubBuf privBuf ckBuf sd ck _
          (KeyPairAt ourKpPtr dqKp ourKp ∗ ChainKeyAt ckPtr dqCk ck ∗
           (∃ₛ pa' sa', ⌜physAvail - physNeed ≤ pa' ∧ slotsAvail - slotsNeed ≤ sa'⌝ ∗ m.Heap pa' sa'))
          hsret344 hself344 hpub33 hpubNe hpubBnd hpriv32 hprivNe hprivBnd hck32 hckNe hckBnd
          habBnd)
        sep_rw [hTailFrame]
        sep_perm

/-! ## 4. Public `AbiCallOk` Exports -/

theorem session_state_with_sender_chain_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (sretPtr selfPtr ourKpPtr ckPtr : BitVec 64) (dqKp dqCk : Dfrac)
    (sd : ProtoSessionData) (ourKp : KeyPair) (ck : ChainKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hpn : sessionStateWithSenderChainPhysNeed ≤ physNeed := by omega)
    (hsln : sessionStateWithSenderChainSlotsNeed ≤ slotsNeed := by omega)
    (hsn : sessionStateWithSenderChainStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr sessionWithSenderChainAtom.id) ctx
      (sessionStateWithSenderChainSpec m.Heap m.Block sretPtr selfPtr ourKpPtr ckPtr
        dqKp dqCk sd ourKp ck physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hro170 : ctx ⊢ RODataAtomLoaded cst16_off170Atom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hro1c0 : ctx ⊢ RODataAtomLoaded cst16_off1c0Atom pl :=
    Entails.trans hro170 (ro_alias_cst16_off1c0 hpl)
  have hcst1c0 : ctx ⊢ ptsTo (pl.atomAddr cst16_off1c0AtomId) .discarded cst16_off1c0Atom.bytes :=
    Entails.trans hro1c0 (AtomSep.ObjLink.roDataAtomLoaded_noRelocs (by decide) (by decide))
  have hLinked := senderProg_linked m dqKp ourKp hpl rt hcore hsess hdrop hrt hm
  let sig : CallSig :=
    { argLocs := [.sret, .x 0, .x 1, .x 2]
      retLocs := []
      stackNeed := senderStackOf m 9
      flavor := .sysv }
  let v4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args =>
        ⌜args = [.int .w64 sretPtr, .int .w64 selfPtr, .int .w64 ourKpPtr, .int .w64 ckPtr] ∧
          sretPtr.toNat + 344 ≤ 2 ^ 64 ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
        ptsToUninit sretPtr 344 ∗
        SessionStructureOwn m.Block selfPtr .full sd ∗
        KeyPairAt ourKpPtr dqKp ourKp ∗
        ChainKeyAt ckPtr dqCk ck ∗
        m.Heap physAvail slotsAvail
      post := fun _ rets =>
        ⌜rets = []⌝ ∗
        SessionStructureOwn m.Block sretPtr .full (newSenderSd sd ourKp ck) ∗
        ptsToUninit selfPtr 344 ∗
        KeyPairAt ourKpPtr dqKp ourKp ∗
        ChainKeyAt ckPtr dqCk ck ∗
        (∃ₛ pa' sa', ⌜physAvail - physNeed ≤ pa' ∧ slotsAvail - slotsNeed ≤ sa'⌝ ∗ m.Heap pa' sa') }
  have hAbiRaw := abiCallOk_of_wpProgCall_ctx (tp := 0#64) (sym := 9) (ccId := 0)
    (cc := protoWithSenderChain_cc) (sig := sig) (spec := v4Spec)
    hLinked rfl rfl (by
      intro args
      dsimp only [v4Spec]
      rw [sep_pure_pull_mid]
      refine pure_sepConj_elim_left fun ⟨hargs, hsret344, hpa_ok, hsa_ok⟩ => ?_
      subst hargs
      sep_rw [hcst1c0]
      refine Entails.trans ?_ (wp_with_sender_chain m sretPtr selfPtr ourKpPtr ckPtr dqKp dqCk
        sd ourKp ck physAvail slotsAvail physNeed slotsNeed { tlsBase := 0#64 } hpn hsln)
      rw [pure_eq_emp ⟨hsret344, hpa_ok, hsa_ok⟩, emp_sepConj]
      sep_perm)
  refine AbiCallOk.conseq
    (by exact hsn)
    (fun rb => by
      dsimp only [sessionStateWithSenderChainSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec,
        readCallConvArgs, protoWithSenderChain_cc, List.map,
        ProofLib.Arm64.V4.Arm64Loc.readMachineRegs, v4Spec]
      refine pure_sepConj_elim_left fun ⟨hx8, hx0, hx1, hx2, _, hsret, hpa, hsa⟩ => ?_
      dsimp only [MachineRegs.readGpr]
      rw [hx8, hx0, hx1, hx2, pure_eq_emp ⟨rfl, hsret, hpa, hsa⟩, emp_sepConj]
      sep_perm)
    (fun rb rb' => by
      dsimp only [sessionStateWithSenderChainSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec,
        readCallConvRets, protoWithSenderChain_cc, v4Spec]
      refine pure_sepConj_elim_left fun _ => ?_
      simp only [AtomSep.sepExists_sepConj_right]
      refine sepExists_elim fun pa' => sepExists_elim fun sa' => ?_
      refine Entails.trans ?_ (sepExists_intro _ pa')
      refine Entails.trans ?_ (sepExists_intro _ sa')
      dsimp only [newSenderSd]
      sep_perm)
    hAbiRaw

theorem session_state_with_sender_chain_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (sretPtr selfPtr ourKpPtr ckPtr : BitVec 64) (dqKp dqCk : Dfrac)
    (sd : ProtoSessionData) (ourKp : KeyPair) (ck : ChainKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hpn : sessionStateWithSenderChainPhysNeed ≤ physNeed := by omega)
    (hsln : sessionStateWithSenderChainSlotsNeed ≤ slotsNeed := by omega)
    (hsn : sessionStateWithSenderChainStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr sessionStateWithSenderChainSym) ctx
      (sessionStateWithSenderChainSpec m.Heap m.Block sretPtr selfPtr ourKpPtr ckPtr
        dqKp dqCk sd ourKp ck physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr sessionStateWithSenderChainSym = _ from hpl.sym_07]
  exact session_state_with_sender_chain_atom_ok m sretPtr selfPtr ourKpPtr ckPtr
    dqKp dqCk sd ourKp ck physAvail slotsAvail physNeed slotsNeed stackNeed
    hpl rt hcore hsess hdrop hrt hm hpn hsln hsn

end LibsignalBinary.Proofs.Protocol.SessionBuild5
