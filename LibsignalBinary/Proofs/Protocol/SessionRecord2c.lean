/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord2 -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import ProofLib.Core.IPM.Memory
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoV5RecArchiveInnerDecomp
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.SessionRecord2b

/-!
# `SessionRecord::archive_current_state_inner` ProofLib V5 Contract (`P065`, `Protocol.SessionRecord2c`)

Proves `SessionTail320Own` relocation and the top-level `0-sorry` ProofLib V5 (`MidProg` /
`wpProgCall`) contract `archive_current_state_inner_atom_ok` (`P065`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.SessionRecord2c

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk AbiSpec MachineRegs Dfrac SepProp SepPersistent Entails emp ptsTo ptsToU32
  ptsToU64 ptsToUninit CodeAtomLoaded affine_elim ptsTo_append ptsToUninit_add sepConj_assoc)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (CallSig FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open AtomSep.IPM (ptsTo_reclaim_len)
open ProofLib.V4 (Val SymId CallConvId BlockId AllocaId V4CallSpec CallConv)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx Arm64CallCfg arm64V4Arch aapcs64CallConv
  callConvToCallSig? FrameChunksAbLayout)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec callConvToCallSig?_aapcs64C matchGprList)
open ProofLib.Core.V5 (MidProg MidBlockCtx midAllocaRes leBytes128_append64)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr fnSpecAt_of_abiCallOk_gpr aapcs64GprVals
  wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr0_bupd wpProgOps_call_ext_gpr1)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memmoveInBufSpec)
open VerifiedLibraries.RustStd (rdlAllocSpec rustNoAllocShimSpec)
open LibsignalBinary.Generated.Protocol (
  rNvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB5_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId
  rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message10encode_rawINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBaAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureEBGAtomId)
open GeneratedLean.VDec.ProtoV5RecArchiveInnerDecomp (protoRecArchiveInner_cc
  protoRecArchiveInner_ccTable protoRecArchiveInner_hints protoRecArchiveInner_l1
  protoRecArchiveInner_l2 protoRecArchiveInner_lowerSoundWith)
open LibsignalBinary.Proofs.Runtime.Defs (rawVecGrowOne24Cap rawVecGrowOne24FreshSpec rawVecGrowOne24ReallocSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
  grow_one_vec_u8_fresh_in_runtime_ctx grow_one_vec_u8_realloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx ProtocolSessionCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own RustVecU8SliceOwn
  RustVecVecU8Own VecProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoPendingPreKeyData ProtoPendingKyberData ProtoSessionData SessionStructureOwn
  OptSessionStructureOwn SessionRecordRawOwn)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec dropGlueSessionStructureSpec
  drop_glue_session_structure_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (VecU8CapOwn)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen (sessionStructureEncodedLen
  sessionStructureEncodedLenSpec session_structure_encoded_len_ctx_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (ptsToU64_pair_eq ofNat64_toNat ofNat64_eq_zero_iff
  ofNat64_add_one_ne_zero max_malloc_req_lt_pow63 memcpy_in_rt RelocAt reloc_ptsTo reloc_pair reloc_congr
  reloc_vecU8 reloc_vecChain reloc_optChain reloc_optPendingPreKey reloc_optPendingKyber pack_rustVecU8Src)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (dealloc_no_refund_in_runtime_ctx
  slt_one_eq_true_iff ofNat64_sub_one)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (encodeSessionStructure)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (archiveCurrentStateInnerAtom clearPending promotePrev
  ProtocolSessionRecordCodecs sessionStructureEncodeRawSpec sessionStructureEncodeRawZeroSpec
  encodeSessionStructure_length encode_raw_zero_atom_ok rustVecU8SliceOwn_split_at writeSlice_prepend_24)
open LibsignalBinary.Proofs.Protocol.SessionRecord2 (ArchiveCurrBounded archiveCurrPhys archiveCurrSlots
  archiveStackNeed archiveCurrentStateInnerSpec grow24_le39_bounds mul24_shl_eq)
open LibsignalBinary.Proofs.Protocol.SessionRecord2b (vecU8Slice_to_raw vecU8Slice_of_raw rawVecGrowOne24Cap_gt)

/-! ## 1. `320`-Byte `SessionStructure` Tail Relocation -/

@[expose] public def SessionTail320Own (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block p dq sd.remoteIdentityPublic ∗
  RustVecU8Own block (p + 0x18#64) dq sd.rootKey ∗
  VecProtoChainOwn block (p + 0x30#64) dq sd.receiverChains ∗
  RustVecU8Own block (p + 0x48#64) dq sd.aliceBaseKey ∗
  RustVecU8Own block (p + 0x60#64) dq sd.pqRatchetState ∗
  OptProtoChainOwn block (p + 0x78#64) dq sd.senderChain ∗
  OptPendingPreKeyOwn block (p + 0xe0#64) dq sd.pendingPreKey ∗
  OptPendingKyberOwn block (p + 0x110#64) dq sd.pendingKyberPreKey ∗
  ptsToU32 (p + 0x130#64) dq sd.sessionVersion ∗
  ptsToU32 (p + 0x134#64) dq sd.previousCounter ∗
  ptsToU32 (p + 0x138#64) dq sd.remoteRegistrationId ∗
  ptsToU32 (p + 0x13c#64) dq sd.localRegistrationId

public theorem reloc_sessionTail320 (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (sd : ProtoSessionData) :
    RelocAt (fun p => SessionTail320Own block p dq sd) dq 320 := by
  dsimp only [SessionTail320Own]
  have hl32 : ∀ w, (leBytes32 w).length = 4 := fun _ => by simp
  have h1 := reloc_pair (reloc_vecU8 block dq sd.remoteIdentityPublic) (reloc_vecU8 block dq sd.rootKey)
  have h2 := reloc_pair (reloc_pair h1 (reloc_vecChain block dq sd.receiverChains))
    (reloc_vecU8 block dq sd.aliceBaseKey)
  have h3 := reloc_pair (reloc_pair (reloc_pair (reloc_pair h2 (reloc_vecU8 block dq sd.pqRatchetState))
    (reloc_optChain block dq sd.senderChain)) (reloc_optPendingPreKey block dq sd.pendingPreKey))
    (reloc_optPendingKyber block dq sd.pendingKyberPreKey)
  have h4 := reloc_pair (reloc_pair (reloc_pair (reloc_pair h3
    (reloc_ptsTo dq (leBytes32 sd.sessionVersion)))
    (reloc_ptsTo dq (leBytes32 sd.previousCounter)))
    (reloc_ptsTo dq (leBytes32 sd.remoteRegistrationId)))
    (reloc_ptsTo dq (leBytes32 sd.localRegistrationId))
  refine reloc_congr (fun p => ?_) h4
  simp only [hl32, Nat.reduceAdd, sepConj_assoc]; rfl

public theorem sessionStructure_eq_head_tail320 (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    SessionStructureOwn block p dq sd =
      (⌜p.toNat + 344 ≤ 2 ^ 64⌝ ∗
        RustVecU8Own block p dq sd.localIdentityPublic ∗
        SessionTail320Own block (p + 0x18#64) dq sd) := by
  dsimp only [SessionStructureOwn, SessionTail320Own]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

/-! ## 2. ProofLib V5 `MidProg` / `Arm64EnvCtx` Setup & Linking -/

private def p065SubStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) : Nat :=
  Nat.max 320 (Nat.max (128 + m.freeStackNeed) (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed)))

private def p065StackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (sym : SymId) : Nat :=
  if sym == 10 then 464 + p065SubStack m else p065SubStack m

private def p065SymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "memcpy"
  | 1 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
  | 2 => pl.atomAddr rNvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB5_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId
  | 3 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 4 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"
  | 5 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"
  | 6 => pl.atomAddr rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message10encode_rawINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBaAtomId
  | 7 => pl.symAddr "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3std"
  | 8 => pl.symAddr "memmove"
  | 9 => pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureEBGAtomId
  | _ => pl.atomAddr archiveCurrentStateInnerAtom.id

private def p065Ext (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp)
    (m : MallocngIface onExit pl) : Arm64EnvCtx where
  symAddr := p065SymAddr pl
  callConvs := protoRecArchiveInner_ccTable
  calls := fun sym cc spec => ∃ (c : CallConv Arm64Loc) (sig : CallSig),
    protoRecArchiveInner_ccTable.lookup cc = some c ∧ callConvToCallSig? c (p065StackOf m sym) .sysv = some sig ∧
    ctx ⊢ FnSpecAt onExit (p065SymAddr pl sym) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig spec)
  callsInd := fun _ _ _ => False

private def p065Prog : MidProg :=
  MidProg.add MidProg.empty 10
    { fn := protoRecArchiveInner_l2, cc := 0,
      abPred := FrameChunksAbLayout protoRecArchiveInner_hints.frameSize protoRecArchiveInner_hints.chunks }

private theorem p065ExtSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (m : MallocngIface onExit pl) : Arm64ExtSound onExit ctx (p065Ext onExit pl ctx m) (p065StackOf m) .sysv := by
  rintro s cId c sig sp ⟨c', sig', hCc', hSig', hFn⟩ hCc hSig
  dsimp only [p065Ext] at hCc ⊢; rw [hCc] at hCc'; cases hCc'; rw [hSig] at hSig'; cases hSig'; exact hFn

private theorem p065ProgLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (m : MallocngIface onExit pl) (hpl : ProtocolPlacementCore pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl) :
    Arm64ProgLinked onExit ctx p065Prog (p065Ext onExit pl ctx m) (p065StackOf m) .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded archiveCurrentStateInnerAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded archiveCurrentStateInnerAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  refine arm64ProgLinked_add (arm64ProgLinked_empty (p065ExtSound m)) (cc := protoRecArchiveInner_cc) rfl ?_
  intro envCtx _ _ _ hEnvFn
  refine protoRecArchiveInner_lowerSoundWith onExit pl ctx envCtx (p065SubStack m)
    (fun d => p065StackOf m d.sym) hcode hven ?_ ?_
  · intro d hd; simp only [protoRecArchiveInner_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_refl _
  · intro desc calleeCc sig spec hd hCc hSig hCall
    simp only [protoRecArchiveInner_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by
        simpa [p065Ext, p065SymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
          hEnvFn _ _ calleeCc sig spec hCc hSig hCall⟩

private abbrev gprRegs : List (BitVec 64) → MachineRegs
  | [a0] => { (default : MachineRegs) with x0 := a0 }
  | [a0, a1] => { (default : MachineRegs) with x0 := a0, x1 := a1 }
  | [a0, a1, a2] => { (default : MachineRegs) with x0 := a0, x1 := a1, x2 := a2 }
  | _ => default

private abbrev v4GprAbi (ccId nArgs nRets : Nat) (s : AbiSpec) : V4CallSpec SepProp :=
  mkV4GprSpec ccId nArgs nRets (fun xs => s.pre (gprRegs xs)) (fun xs rs => s.post (gprRegs xs) (gprRegs rs))

local macro "p065WpOps" onExit:term:max pl:term:max ctx:term:max m:term:max ab:term:max ops:term:max env:term:max k:term:max : term =>
  `(ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased p065Prog (p065Ext $onExit $pl $ctx $m)
    { tlsBase := 0#64 } (fun o _ => $onExit o))
    .erased (p065Ext $onExit $pl $ctx $m) { tlsBase := 0#64 } $ab (fun o _ => $onExit o) $ops $env $k)

section V5CallHelpers
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
  {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64} {sym : SymId} {cc : CallConvId}
  {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
  {k : List Val → SepProp} {Pre : SepProp}

private theorem wpOps_store_elim_bupd {w : ProofLib.V4.MemW} {a v : ProofLib.V4.VarId}
    (h : Pre ⊢ |==> p065WpOps onExit pl ctx m ab (.store w a v :: rest) env k) :
    Pre ⊢ p065WpOps onExit pl ctx m ab (.store w a v :: rest) env k :=
  Entails.trans h (ProofLib.Core.V5.instElimBupdWpOpsStore
    (ProofLib.Core.V5.progArch arm64V4Arch .erased p065Prog (p065Ext onExit pl ctx m) { tlsBase := 0#64 } (fun o _ => onExit o))
    (p065Ext onExit pl ctx m) { tlsBase := 0#64 } ab (fun o _ => onExit o) w a v rest env k).elim_bupd

variable [SepPersistent ctx]

private theorem p065Ext_call_gpr {nArgs nRets : Nat} {abiSpec : AbiSpec}
    (hCc : protoRecArchiveInner_ccTable.lookup cc = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hStack : abiSpec.stackNeed ≤ p065SubStack m) (hOk : AbiCallOk onExit (p065SymAddr pl sym) ctx abiSpec)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre (gprRegs (aapcs64GprVals nArgs rb)) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs,
      abiSpec.post rb rb' ⊢ abiSpec.post (gprRegs (aapcs64GprVals nArgs rb)) (gprRegs (aapcs64GprVals nRets rb')))
    (hA : nArgs ≤ 8) (hR : nRets ≤ 8) (hSym : sym ≠ 10) :
    (p065Ext onExit pl ctx m).calls sym cc (v4GprAbi cc nArgs nRets abiSpec) :=
  ⟨aapcs64CallConv nArgs nRets 0 0 false, CallSig.c nArgs nRets (p065StackOf m sym) .sysv,
    hCc, callConvToCallSig?_aapcs64C nArgs nRets (p065StackOf m sym) .sysv hA hR,
    fnSpecAt_of_abiCallOk_gpr (by simp [p065StackOf, hSym]; exact hStack) hPre hPost hOk hA hR⟩

private theorem p065_call0 {abiSpec : AbiSpec} (xs : List (BitVec 64))
    (hOk : AbiCallOk onExit (p065SymAddr pl sym) ctx abiSpec) (hStack : abiSpec.stackNeed ≤ p065SubStack m)
    (hBody : Pre ⊢ abiSpec.pre (gprRegs xs) ∗ (abiSpec.post (gprRegs xs) (gprRegs []) -∗ p065WpOps onExit pl ctx m ab rest env k))
    (hCc : protoRecArchiveInner_ccTable.lookup cc = some (aapcs64CallConv xs.length 0 0 0 false) := by rfl)
    (hNone : p065Prog.fns sym = none := by rfl) (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64) := by rfl)
    (hPre : ∀ rb, abiSpec.pre (gprRegs (aapcs64GprVals xs.length rb)) ⊢ abiSpec.pre rb := by intro _; exact Entails.rfl)
    (hPost : ∀ rb rb', abiSpec.post rb rb' ⊢ abiSpec.post (gprRegs (aapcs64GprVals xs.length rb)) (gprRegs (aapcs64GprVals 0 rb')) := by intro _ _; exact Entails.rfl)
    (hA : xs.length ≤ 8 := by simp) (hSym : sym ≠ 10 := by decide) :
    Pre ⊢ p065WpOps onExit pl ctx m ab (.call sym cc argVars :: rest) env k := by
  refine wpProgOps_call_ext_gpr0 (xs := xs) (F := abiSpec.post (gprRegs xs) (gprRegs []) -∗ _)
    hNone (p065Ext_call_gpr hCc hStack hOk hPre hPost hA (by decide) hSym) hArgs rfl hBody ?_
  ipm enter as [hp, hw]; ipm have hgoal from hyp hw with [hyp hp]; ipm goal exact hgoal

private theorem p065_call1 {abiSpec : AbiSpec} (xs : List (BitVec 64))
    (hOk : AbiCallOk onExit (p065SymAddr pl sym) ctx abiSpec) (hStack : abiSpec.stackNeed ≤ p065SubStack m)
    (hBody : Pre ⊢ abiSpec.pre (gprRegs xs) ∗ (∀ₛ r0 : BitVec 64,
      abiSpec.post (gprRegs xs) (gprRegs [r0]) -∗ p065WpOps onExit pl ctx m ab rest (.int .w64 r0 :: env) k))
    (hCc : protoRecArchiveInner_ccTable.lookup cc = some (aapcs64CallConv xs.length 1 0 0 false) := by rfl)
    (hNone : p065Prog.fns sym = none := by rfl) (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64) := by rfl)
    (hPre : ∀ rb, abiSpec.pre (gprRegs (aapcs64GprVals xs.length rb)) ⊢ abiSpec.pre rb := by intro _; exact Entails.rfl)
    (hPost : ∀ rb rb', abiSpec.post rb rb' ⊢ abiSpec.post (gprRegs (aapcs64GprVals xs.length rb)) (gprRegs (aapcs64GprVals 1 rb')) := by intro _ _; exact Entails.rfl)
    (hA : xs.length ≤ 8 := by simp) (hSym : sym ≠ 10 := by decide) :
    Pre ⊢ p065WpOps onExit pl ctx m ab (.call sym cc argVars :: rest) env k := by
  refine wpProgOps_call_ext_gpr1 (xs := xs) (F := ∀ₛ r0 : BitVec 64, abiSpec.post (gprRegs xs) (gprRegs [r0]) -∗ _)
    hNone (p065Ext_call_gpr hCc hStack hOk hPre hPost hA (by decide) hSym) hArgs rfl hBody (fun r0 => ?_)
  ipm enter as [hp, hw]; ipm have hgoal from hyp hw with [val r0, hyp hp]; ipm goal exact hgoal

end V5CallHelpers

/-! ## 3. Pure & Separation-Logic Helpers -/

section P065StkBounds
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl)
private theorem p065_stk_drop : 128 + m.freeStackNeed ≤ p065SubStack m := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
private theorem p065_stk_free : m.freeStackNeed ≤ p065SubStack m := by have := p065_stk_drop m; omega
private theorem p065_stk_growF : 112 + m.mallocStackNeed ≤ p065SubStack m :=
  Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) 112) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
private theorem p065_stk_growR : 112 + Nat.max 64 m.reallocStackNeed ≤ p065SubStack m :=
  Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) 112) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
private theorem p065_stk_alloc : m.mallocStackNeed ≤ p065SubStack m := by have := p065_stk_growF m; omega
private theorem p065_stk_320 : 320 ≤ p065SubStack m := Nat.le_max_left _ _
end P065StkBounds

private theorem ptsTo_join_at (a b : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (hab : a + BitVec.ofNat 64 bs1.length = b) (hlen : bs1.length + bs2.length ≤ 2 ^ 64) :
    (ptsTo a .full bs1 ∗ ptsTo b .full bs2) ⊢ ptsTo a .full (bs1 ++ bs2) := by
  rw [← hab, ← ptsTo_append hlen]; exact Entails.rfl

private theorem u_split (p : BitVec 64) (n m : Nat) (h : n + m ≤ 2 ^ 64 := by decide) :
    ptsToUninit p (n + m) ⊢ (ptsToUninit p n ∗ ptsToUninit (p + BitVec.ofNat 64 n) m) := by
  rw [ptsToUninit_add h]; exact Entails.rfl

private theorem unpack_vec_u8 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Own block p .full bs ⊢ ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
      ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ ptsTo (p + 8#64) .full (leBytes64 bufPtr) ∗
      ptsTo (p + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      (if cap = 0 then emp else ptsTo bufPtr .full bs ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap) := by
  dsimp only [RustVecU8Own, ptsToU64]; simp only [↓reduceIte]; exact Entails.rfl

private theorem ptsTo_reclaim_at (p : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p bs.length := ptsTo_reclaim_len bs.length rfl

private theorem ptsToUninit_split_len (p : BitVec 64) (n cap : Nat) (hle : n ≤ cap) (hbnd : cap ≤ 2 ^ 64) :
    ptsToUninit p cap = (ptsToUninit p n ∗ ptsToUninit (p + BitVec.ofNat 64 n) (cap - n)) := by
  conv_lhs => rw [show cap = n + (cap - n) by omega]; exact ptsToUninit_add (by omega)

private theorem ptsToUninit_24_eq (p : BitVec 64) :
    ptsToUninit p 24 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  rw [show (24 : Nat) = 8 + (8 + 8) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      show (p + 8#64) + 8#64 = p + 16#64 by bv_omega]

private theorem ofNat64_add_one {n : Nat} : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) :=
  (BitVec.ofNat_add n 1).symm

private theorem ofNat64_bit63_false {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n &&& 9223372036854775808#64) = 0#64 := by
  have hlt : BitVec.ofNat 64 n < 9223372036854775808#64 := by rw [BitVec.lt_def, ofNat64_toNat (by omega)]; exact h
  generalize BitVec.ofNat 64 n = x at hlt ⊢; bv_solve

private theorem bv64_ne_zero {n : Nat} (hlt : n < 2 ^ 64) (hne : n ≠ 0) :
    (BitVec.ofNat 64 n == 0#64) = false := Bool.eq_false_iff.mpr (mt (ofNat64_eq_zero_iff hlt).mp hne)

/-- Modal-free opening of optional pending fields; buffer reclamation happens at `dealloc`. -/
private abbrev PendingClearOut (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (k : Nat) : SepProp :=
  ∃ₛ capWord : BitVec 64, ∃ₛ optBuf : Option (BitVec 64 × Nat × List (BitVec 8)), ptsTo p .full (leBytes64 capWord) ∗
    match optBuf with
    | none => ∃ₛ tFull : List (BitVec 8), ⌜capWord.slt 1#64 = true ∧ tFull.length = 16 + k⌝ ∗ ptsTo (p + 8#64) .full tFull
    | some (bBuf, bCap, bs) => ∃ₛ tTail : List (BitVec 8),
        ⌜capWord = BitVec.ofNat 64 bCap ∧ bCap ≠ 0 ∧ bCap < 2 ^ 63 ∧ bBuf ≠ 0#64 ∧
          bs.length ≤ bCap ∧ bBuf.toNat + bCap ≤ 2 ^ 64 ∧ capWord.slt 1#64 = false ∧ tTail.length = 8 + k⌝ ∗
        ptsTo (p + 8#64) .full (leBytes64 bBuf) ∗ ptsTo (p + 16#64) .full tTail ∗ ptsTo bBuf .full bs ∗
        ptsToUninit (bBuf + BitVec.ofNat 64 bs.length) (bCap - bs.length) ∗ block bBuf bCap

private theorem open_vec_tail_for_clear (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (bs tail : List (BitVec 8)) (k : Nat) (hk : tail.length = k) (hk64 : 16 + k ≤ 2 ^ 64 := by decide) :
    (RustVecU8Own block p .full bs ∗ ptsTo (p + 24#64) .full tail) ⊢ PendingClearOut block p k := by
  ipm enter as [hvec, htail]
  ipm have exists bCap, exists bBuf, [pure hbPure, [hcap, [hbuf, [hlen, hbRest]]]] consuming hvec by unpack_vec_u8 block p bs
  obtain ⟨_, hbLe, hb63, hbNe, hbBnd⟩ := hbPure
  dsimp only [PendingClearOut]
  by_cases h0 : bCap = 0
  · subst h0; simp only [↓reduceIte]
    ipm goal exists (BitVec.ofNat 64 0), none; dsimp only; ipm frame
    ipm goal exists (leBytes64 bBuf ++ (leBytes64 (BitVec.ofNat 64 bs.length) ++ tail))
    ipm goal split; · exact ⟨by decide, by simp [hk]; omega⟩
    rw [ptsTo_append (by simp [hk]; omega), ptsTo_append (by simp [hk]; omega)]
    simp only [AtomSep.length_leBytes64, BitVec.add_assoc, BitVec.reduceAdd]; ipm frame!
  · simp only [h0, ↓reduceIte]
    ipm goal exists (BitVec.ofNat 64 bCap), (some (bBuf, bCap, bs)); dsimp only; ipm frame
    ipm goal exists (leBytes64 (BitVec.ofNat 64 bs.length) ++ tail)
    have hslt_f : (BitVec.ofNat 64 bCap).slt 1#64 = false := by
      cases h : (BitVec.ofNat 64 bCap).slt 1#64 with
      | false => rfl | true => exfalso; exact h0 ((slt_one_eq_true_iff hb63).mp h)
    ipm goal split; · exact ⟨rfl, h0, hb63, hbNe, hbLe, hbBnd, hslt_f, by simp [hk]⟩
    rw [ptsTo_append (by simp [hk]; omega)]
    simp only [AtomSep.length_leBytes64, BitVec.add_assoc, BitVec.reduceAdd]; ipm frame!

private theorem open_none_for_clear (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (k : Nat) :
    (∃ₛ t : List (BitVec 8), ⌜p.toNat + (24 + k) ≤ 2 ^ 64 ∧ t.length = 16 + k⌝ ∗
      ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full t) ⊢ PendingClearOut block p k := by
  dsimp only [PendingClearOut, ptsToU64]; ipm enter as exists t, [pure hp, [htag, ht]]
  ipm goal exists vecNoneNicheWord, none; dsimp only; ipm frame
  ipm goal exists t; ipm goal split; · exact ⟨by decide, hp.2⟩
  ipm goal exact ht

private theorem open_ppk_for_clear (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (opt : Option ProtoPendingPreKeyData) :
    OptPendingPreKeyOwn block p .full opt ⊢ PendingClearOut block p 24 := by
  cases opt with
  | none => exact open_none_for_clear block p 24
  | some ppk =>
    dsimp only [OptPendingPreKeyOwn, ptsToU64, ptsToU32]
    ipm enter as exists padEnd, [pure hpEnd, [hvec, [hoptId, [hts, [hspk, hpadMem]]]]]
    cases ppk.preKeyId with
    | none =>
      dsimp only; ipm have exists padId, [pure hpadId, [h0, h1]] from hyp hoptId
      ipm goal apply by open_vec_tail_for_clear block p ppk.baseKey
        (leBytes32 0#32 ++ (padId ++ (leBytes64 ppk.timestamp ++ (leBytes32 ppk.signedPreKeyId ++ padEnd)))) 24 (by simp [hpadId, hpEnd.2])
      rw [ptsTo_append (by simp [hpadId, hpEnd.2]), ptsTo_append (by simp [hpadId, hpEnd.2]),
          ptsTo_append (by simp [hpEnd.2]), ptsTo_append (by simp [hpEnd.2])]
      simp only [AtomSep.length_leBytes32, AtomSep.length_leBytes64, hpadId, BitVec.add_assoc, BitVec.reduceAdd]; ipm frame!
    | some id =>
      dsimp only
      ipm goal apply by open_vec_tail_for_clear block p ppk.baseKey
        (leBytes32 1#32 ++ (leBytes32 id ++ (leBytes64 ppk.timestamp ++ (leBytes32 ppk.signedPreKeyId ++ padEnd)))) 24 (by simp [hpEnd.2])
      rw [ptsTo_append (by simp [hpEnd.2]), ptsTo_append (by simp [hpEnd.2]),
          ptsTo_append (by simp [hpEnd.2]), ptsTo_append (by simp [hpEnd.2])]
      simp only [AtomSep.length_leBytes32, AtomSep.length_leBytes64, BitVec.add_assoc, BitVec.reduceAdd]; ipm frame!

private theorem open_pkb_for_clear (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (opt : Option ProtoPendingKyberData) :
    OptPendingKyberOwn block p .full opt ⊢ PendingClearOut block p 8 := by
  cases opt with
  | none => exact open_none_for_clear block p 8
  | some pkb =>
    dsimp only [OptPendingKyberOwn, ptsToU64, ptsToU32]
    ipm enter as exists pad4, [pure hp4, [hvec, [hkid, hpadMem]]]
    ipm goal apply by open_vec_tail_for_clear block p pkb.ciphertext (leBytes32 pkb.preKeyId ++ pad4) 8 (by simp [hp4.2])
    rw [ptsTo_append (by simp [hp4.2])]; simp only [AtomSep.length_leBytes32, BitVec.add_assoc, BitVec.reduceAdd]; ipm frame!

/-! ## 4. Factored V5 Stage Proofs (`B20` ← `B19` ← `B17` ← `B16` ← `B15` ← `B8` ← `B6` ← `B4` ← `B2`) -/

private abbrev p065PostFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (recPtr : BitVec 64) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (pa sa : Nat)
    (xs rs : List (BitVec 64)) : SepProp :=
  (archiveCurrentStateInnerSpec m recPtr prev curr pa sa).post (gprRegs xs) (gprRegs rs)

private theorem p065_midAllocaRes_eq (ab : AllocaId → BitVec 64) :
    midAllocaRes AtomSep.IPM.instIpmLogicAtomSep protoRecArchiveInner_l2.allocas ab =
      (⌜(ab 0).toNat + 400 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 400 ∗ emp) := by
  change midAllocaRes arm64V4Arch.logic protoRecArchiveInner_l2.allocas ab = _
  rw [ProofLib.Arm64.V5.midAllocaRes_arm64_eq]; rfl

private abbrev p065RetPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (ab : AllocaId → BitVec 64) (recPtr : BitVec 64) (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (pa sa : Nat) (rets : List Val) : SepProp :=
  |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep protoRecArchiveInner_l2.allocas ab ∗
    matchGprList 1 rets (p065PostFn m recPtr prev curr pa sa [recPtr]))

private def P065EncState (block : BitVec 64 → Nat → SepProp) (ab0 recPtr : BitVec 64)
    (tail336 : List (BitVec 8)) (sd : ProtoSessionData) (encCap : Nat) (encBuf : BitVec 64) : SepProp :=
  let encBs := encodeSessionStructure (clearPending sd)
  ptsToUninit ab0 8 ∗ ptsTo (recPtr + 24#64) .full (leBytes64 vecNoneNicheWord) ∗
  ptsTo (recPtr + 32#64) .full tail336 ∗ SessionStructureOwn block (ab0 + 8#64) .full (clearPending sd) ∗
  ptsTo (ab0 + 352#64) .full (leBytes128 (encBuf ++ BitVec.ofNat 64 encCap)) ∗
  ptsTo (ab0 + 368#64) .full (leBytes64 (BitVec.ofNat 64 encBs.length)) ∗
  ptsTo (ab0 + 376#64) .full (leBytes128 (encBuf ++ BitVec.ofNat 64 encCap)) ∗
  ptsTo (ab0 + 392#64) .full (leBytes64 (BitVec.ofNat 64 encBs.length)) ∗
  (if encCap = 0 then emp else ptsTo encBuf .full encBs ∗
    ptsToUninit (encBuf + BitVec.ofNat 64 encBs.length) (encCap - encBs.length) ∗ block encBuf encCap)

private def P065NoPending (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block p .full sd.localIdentityPublic ∗ RustVecU8Own block (p + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (p + 0x30#64) .full sd.rootKey ∗ VecProtoChainOwn block (p + 0x48#64) .full sd.receiverChains ∗
  RustVecU8Own block (p + 0x60#64) .full sd.aliceBaseKey ∗ RustVecU8Own block (p + 0x78#64) .full sd.pqRatchetState ∗
  OptProtoChainOwn block (p + 0x90#64) .full sd.senderChain ∗ ptsToU32 (p + 328#64) .full sd.sessionVersion ∗
  ptsToU32 (p + 332#64) .full sd.previousCounter ∗ ptsToU32 (p + 336#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (p + 340#64) .full sd.localRegistrationId

private structure P065Ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) where
  codecs : ProtocolSessionRecordCodecs onExit pl ctx m
  hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff)
  hpl : ProtocolPlacementCore pl
  halloc : ctx ⊢ ProtocolAllocDropCtx pl
  hsess : ctx ⊢ ProtocolSessionCoreCtx pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl
  hm : ctx ⊢ m.Ctx
  ab : AllocaId → BitVec 64
  recPtr : BitVec 64
  pBuf : BitVec 64
  prev : List (List (BitVec 8))
  sd : ProtoSessionData
  tail336 : List (BitVec 8)
  physAvail : Nat
  slotsAvail : Nat
  cap : Nat
  pCap : Nat
  hrec_nz : recPtr ≠ 0#64
  hrec_al : recPtr.toNat % 8 = 0
  hrec368 : recPtr.toNat + 368 ≤ 2 ^ 64
  hrec24 : recPtr.toNat + 24 ≤ 2 ^ 64
  hab0_bnd : (ab 0).toNat + 400 ≤ 2 ^ 64
  htail336 : tail336.length = 336
  hli63 : cap < 2 ^ 63
  hpLe : prev.length ≤ pCap
  hp63 : pCap < 2 ^ 63
  hp24_63 : 24 * pCap < 2 ^ 63
  hpNe : pBuf ≠ 0#64
  hpAl : pBuf.toNat % 8 = 0
  hpBnd : pBuf.toNat + 24 * pCap ≤ 2 ^ 64
  hbnd_curr : ArchiveCurrBounded (some sd)
  hpa_in : archiveCurrPhys (some sd) ≤ physAvail
  hsa_in : archiveCurrSlots (some sd) ≤ slotsAvail

section P065Proofs
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (c : P065Ctx (ctx := ctx) m)

private abbrev P065Ctx.prev1 : List (List (BitVec 8)) := if 40 ≤ c.prev.length then c.prev.dropLast else c.prev
private theorem P065Ctx.hp1Le : c.prev1.length ≤ c.pCap := by have := c.hpLe; dsimp only [P065Ctx.prev1]; split <;> simp <;> omega
private theorem P065Ctx.hp1Lt (h40 : 40 ≤ c.prev.length) : c.prev1.length < c.pCap := by have := c.hpLe; dsimp only [P065Ctx.prev1]; simp [h40]; omega
private theorem P065Ctx.hp1Eq (h39 : c.prev.length ≤ 39) : c.prev1.length = c.prev.length := by dsimp only [P065Ctx.prev1]; simp [show ¬(40 ≤ c.prev.length) by omega]

private abbrev P065Ctx.bctx : MidBlockCtx arm64V4Arch .erased :=
  { prog := p065Prog, ext := p065Ext onExit pl ctx m, cfg := { tlsBase := 0#64 },
    onExit := fun o _ => onExit o, fn := protoRecArchiveInner_l2, ab := c.ab,
    post := p065RetPost m c.ab c.recPtr c.prev (some c.sd) c.physAvail c.slotsAvail,
    tailPost := p065RetPost m c.ab c.recPtr c.prev (some c.sd) c.physAvail c.slotsAvail }

private abbrev P065Ctx.wp (blk : BlockId) (args : List Val) : SepProp := c.bctx.wpBlk blk args

private abbrev P065Ctx.baseArgs : List Val :=
  [.int .w64 (BitVec.ofNat 64 c.cap), .int .w64 (c.ab 0 + 400#64),
   .int .w64 c.recPtr, .int .w64 (BitVec.ofNat 64 c.prev1.length)]

private abbrev P065EncOk (encBuf : BitVec 64) (pa1 sa1 encCap : Nat) : Prop :=
  c.physAvail - mallocPhysCost (Nat.max 1 (sessionStructureEncodedLen (clearPending c.sd))) ≤ pa1 ∧
  c.slotsAvail - mallocSlotsCost (Nat.max 1 (sessionStructureEncodedLen (clearPending c.sd))) ≤ sa1 ∧
  encCap = (encodeSessionStructure (clearPending c.sd)).length ∧
  (encodeSessionStructure (clearPending c.sd)).length < 2 ^ 63 ∧ encBuf ≠ 0#64 ∧ encBuf.toNat + encCap ≤ 2 ^ 64

private abbrev P065StageOk (newBuf encBuf : BitVec 64) (newCap pa2 sa2 encCap : Nat) : Prop :=
  c.prev1.length < newCap ∧ newCap < 2 ^ 63 ∧ 24 * newCap < 2 ^ 63 ∧ newBuf ≠ 0#64 ∧ newBuf.toNat % 8 = 0 ∧
  newBuf.toNat + 24 * newCap ≤ 2 ^ 64 ∧ c.physAvail - archiveCurrPhys (some c.sd) ≤ pa2 ∧
  c.slotsAvail - archiveCurrSlots (some c.sd) ≤ sa2 ∧ (encodeSessionStructure (clearPending c.sd)).length ≤ encCap ∧
  encCap < 2 ^ 63 ∧ encBuf ≠ 0#64 ∧ encBuf.toNat + encCap ≤ 2 ^ 64

private abbrev P065PrevVec : SepProp :=
  ptsTo c.recPtr .full (leBytes64 (BitVec.ofNat 64 c.pCap)) ∗ ptsTo (c.recPtr + 8#64) .full (leBytes64 c.pBuf) ∗
  ptsTo (c.recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 c.prev1.length)) ∗
  (if c.pCap = 0 then emp else RustVecU8SliceOwn m.Block c.pBuf .full c.prev1 ∗
    ptsToUninit (c.pBuf + BitVec.ofNat 64 (24 * c.prev1.length)) (24 * (c.pCap - c.prev1.length)) ∗
    m.Block c.pBuf (24 * c.pCap))

private def P065HeadPre : SepProp :=
  (|==> P065PrevVec c) ∗ ptsToUninit (c.ab 0) 8 ∗ ptsTo (c.recPtr + 24#64) .full (leBytes64 vecNoneNicheWord) ∗
  ptsTo (c.recPtr + 32#64) .full c.tail336 ∗ P065NoPending m.Block (c.ab 0 + 8#64) c.sd ∗
  ptsToUninit (c.ab 0 + 352#64) 24 ∗ ptsToUninit (c.ab 0 + 376#64) 24

private def P065LocalCopy : SepProp :=
  ptsToUninit (c.ab 0) 8 ∗ ptsTo (c.recPtr + 24#64) .full (leBytes64 vecNoneNicheWord) ∗
  ptsTo (c.recPtr + 32#64) .full c.tail336 ∗ RustVecU8Own m.Block (c.ab 0 + 8#64) .full c.sd.localIdentityPublic ∗
  SessionTail320Own m.Block (c.ab 0 + 32#64) .full c.sd ∗
  ptsToUninit (c.ab 0 + 352#64) 24 ∗ ptsToUninit (c.ab 0 + 376#64) 24

private theorem p065_dealloc_step {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {Pre : SepProp}
    (pBuf : BitVec 64) (pCap : Nat) (bs : List (BitVec 8))
    (hpNe : pBuf ≠ 0#64) (hpLe : bs.length ≤ pCap) (hpBnd : pBuf.toNat + pCap ≤ 2 ^ 64)
    (hBody : Pre ⊢ ptsTo pBuf .full bs ∗ ptsToUninit (pBuf + BitVec.ofNat 64 bs.length) (pCap - bs.length) ∗
      m.Block pBuf pCap ∗ m.Heap c.physAvail c.slotsAvail ∗
      (m.Heap c.physAvail c.slotsAvail -∗ p065WpOps onExit pl ctx m c.ab rest env k))
    (hArgs : ProofLib.V4.envGetList env argVars =
      [Val.int .w64 pBuf, .int .w64 (BitVec.ofNat 64 pCap), .int .w64 1#64] := by rfl) :
    Pre ⊢ p065WpOps onExit pl ctx m c.ab (.call 1 2 argVars :: rest) env k := by
  have hExt := p065Ext_call_gpr (sym := 1) (cc := 2) (nArgs := 3) (nRets := 0) rfl (p065_stk_free m)
    (dealloc_no_refund_in_runtime_ctx m pBuf pCap c.physAvail c.slotsAvail c.hpl c.hrt c.hm)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (by decide) (by decide) (by decide)
  refine wpProgOps_call_ext_gpr0_bupd (xs := [pBuf, BitVec.ofNat 64 pCap, 1#64])
    (F := m.Heap c.physAvail c.slotsAvail -∗ p065WpOps onExit pl ctx m c.ab rest env k)
    rfl hExt hArgs rfl (Entails.trans hBody ?_) ?_
  · dsimp only [freeBlockNoRefundSpec]
    ipm enter as [hbs, [hu, [hblk, [hheap, hw]]]]
    ipm update hbsU consuming hbs by ptsTo_reclaim_at pBuf bs
    ipm update intro; rw [ptsToUninit_split_len pBuf bs.length pCap hpLe (by omega)]; ipm frame
  · ipm enter as [hp, hw]; ipm have hgoal from hyp hw with [hyp hp]; ipm goal exact hgoal

/-- Block 20: shared return block (`ret [(cap + 1 == 0) ? 0 : 1]`). -/
private theorem p065_blk20 {Q : SepProp}
    (hQ : Q ⊢ p065RetPost m c.ab c.recPtr c.prev (some c.sd) c.physAvail c.slotsAvail [.int .w64 1#64]) :
    Q ⊢ c.wp 20 [.int .w64 (BitVec.ofNat 64 c.cap)] := by
  prog_steps_block; simp only [ofNat64_add_one_ne_zero c.hli63, Bool.false_eq_true, ↓reduceIte]; exact hQ

/-- Block 19: write encoded `Vec<u8>` to `newBuf[0]`, bump `prev.len`, drop local `SessionStructure`, return `1`. -/
private theorem p065_blk19 (newBuf encBuf : BitVec 64) (newCap pa2 sa2 encCap : Nat)
    (hok : P065StageOk c newBuf encBuf newCap pa2 sa2 encCap) :
    (ptsTo c.recPtr .full (leBytes64 (BitVec.ofNat 64 newCap)) ∗ ptsTo (c.recPtr + 8#64) .full (leBytes64 newBuf) ∗
      ptsTo (c.recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 c.prev1.length)) ∗ (|==> ptsToUninit newBuf 24) ∗
      RustVecU8SliceOwn m.Block (newBuf + 24#64) .full c.prev1 ∗
      ptsToUninit (newBuf + BitVec.ofNat 64 (24 * (c.prev1.length + 1))) (24 * (newCap - (c.prev1.length + 1))) ∗
      m.Block newBuf (24 * newCap) ∗ P065EncState m.Block (c.ab 0) c.recPtr c.tail336 c.sd encCap encBuf ∗
      m.Heap pa2 sa2) ⊢
    c.wp 19 (c.baseArgs ++ [.int .w64 newBuf, .int .w64 (c.ab 0 + 352#64)]) := by
  obtain ⟨hprev1_lt, hnew63, hnew24_63, hnewNe, hnewAl, hnewBnd, hpa2, hsa2, hencLe, hencCap63, hencNe, hencBnd⟩ := hok
  set encBs := encodeSessionStructure (clearPending c.sd)
  dsimp only [P065EncState]; prog_steps_block
  refine wpOps_store_elim_bupd ?_
  ipm enter as [hcap, [hbuf, [hlen, [hnb24_b, [hslice, [huninit, [hblk, [[hab0, [hrecTag, [hrecTail, [hsd, [hab352, [hab368, [hab376, [hab392, hencRest]]]]]]]], hheap]]]]]]]]
  ipm update hnb24 from hyp hnb24_b; ipm have [hnb16, hnb8] consuming hnb24 by u_split newBuf 16 8
  ipm update intro; ipm exit
  prog_steps_block
  refine p065_call0 [c.ab 0 + 8#64]
    (drop_glue_session_structure_atom_ok m (c.ab 0 + 8#64) (clearPending c.sd) pa2 sa2 c.hpl c.halloc c.hrt c.hm)
    (p065_stk_drop m) ?_
  dsimp only [dropGlueSessionStructureSpec]
  ipm enter; ipm frame; ipm goal split; · rfl
  ipm intro [hab8_344, hheap]; ipm exit
  dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
  refine p065_blk20 c ?_
  dsimp only [p065RetPost, p065PostFn, archiveCurrentStateInnerSpec, matchGprList, ProofLib.V4.Val.encodeLE]
  rw [ofNat64_add_one]; ipm enter
  have hnbPair : ptsTo newBuf .full (leBytes128 (encBuf ++ BitVec.ofNat 64 encCap)) ⊢
      ptsTo newBuf .full (leBytes64 (BitVec.ofNat 64 encCap)) ∗ ptsTo (newBuf + 8#64) .full (leBytes64 encBuf) := by
    rw [leBytes128_append64]; exact Entails.of_eq (ptsToU64_pair_eq newBuf (BitVec.ofNat 64 encCap) encBuf).symm
  ipm have [hnbCap, hnbBuf] by hnbPair
  ipm update hu352 by ptsTo_reclaim_at (c.ab 0 + 352#64) (leBytes128 (encBuf ++ BitVec.ofNat 64 encCap))
  ipm update hu368 by ptsTo_reclaim_at (c.ab 0 + 368#64) (leBytes64 (BitVec.ofNat 64 encBs.length))
  ipm update hu376 by ptsTo_reclaim_at (c.ab 0 + 376#64) (leBytes128 (encBuf ++ BitVec.ofNat 64 encCap))
  ipm update hu392 by ptsTo_reclaim_at (c.ab 0 + 392#64) (leBytes64 (BitVec.ofNat 64 encBs.length))
  simp only [AtomSep.length_leBytes64, leBytes128_append64, List.length_append, Nat.reduceAdd]; ipm update intro
  have hnz_nc : newCap ≠ 0 := by omega
  have hall400 : ptsToUninit (c.ab 0) 400 = (ptsToUninit (c.ab 0) 8 ∗ ptsToUninit (c.ab 0 + 8#64) 344 ∗
      ptsToUninit (c.ab 0 + 352#64) 16 ∗ ptsToUninit (c.ab 0 + 368#64) 8 ∗
      ptsToUninit (c.ab 0 + 376#64) 16 ∗ ptsToUninit (c.ab 0 + 392#64) 8) := by
    rw [show (400 : Nat) = 8 + (344 + (16 + (8 + (16 + 8)))) from rfl, ptsToUninit_add (by decide),
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [p065_midAllocaRes_eq, hall400]; ipm frame
  ipm goal split left []; · ipm goal pure; exact c.hab0_bnd
  ipm goal exists pa2, sa2; ipm goal split; · exact ⟨rfl, hpa2, hsa2⟩
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, promotePrev, RustVecVecU8Own, ptsToU64]
  ipm frame; ipm goal split; · exact c.hrec368
  ipm goal exists newCap, newBuf; simp only [hnz_nc, ↓reduceIte, List.length_cons, RustVecU8SliceOwn]
  ipm frame; ipm goal split
  · exact ⟨c.hrec24, by dsimp only [P065Ctx.prev1] at hprev1_lt; omega, hnew63, hnew24_63, hnewNe, hnewAl, hnewBnd⟩
  dsimp only [RustVecU8Own, ptsToU64]; ipm goal exists encCap, encBuf; simp only [↓reduceIte]
  ipm frame; ipm goal split; · exact ⟨by omega, hencLe, hencCap63, hencNe, hencBnd⟩
  ipm goal exists c.tail336; ipm goal split; · exact ⟨by have := c.hrec368; bv_omega, c.htail336⟩
  rw [show (c.recPtr + 0x18#64) + 8#64 = c.recPtr + 32#64 by bv_omega]; ipm frame!

/-- Block 17..18: load `newBuf`, shift `prev1` right by 24 bytes via `memmove` if non-empty, jump to Block 19. -/
private theorem p065_blk17 (newBuf encBuf : BitVec 64) (newCap pa2 sa2 encCap : Nat)
    (hok : P065StageOk c newBuf encBuf newCap pa2 sa2 encCap) :
    (ptsTo c.recPtr .full (leBytes64 (BitVec.ofNat 64 newCap)) ∗ ptsTo (c.recPtr + 8#64) .full (leBytes64 newBuf) ∗
      ptsTo (c.recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 c.prev1.length)) ∗
      RustVecU8SliceOwn m.Block newBuf .full c.prev1 ∗
      ptsToUninit (newBuf + BitVec.ofNat 64 (24 * c.prev1.length)) (24 * (newCap - c.prev1.length)) ∗
      m.Block newBuf (24 * newCap) ∗ P065EncState m.Block (c.ab 0) c.recPtr c.tail336 c.sd encCap encBuf ∗
      m.Heap pa2 sa2) ⊢
    c.wp 17 (c.baseArgs ++ [.int .w64 (c.ab 0 + 352#64)]) := by
  have ⟨hprev1_lt, _, hnew24_63, _, _, hnewBnd, _, _, _, _, _, _⟩ := hok
  rw [show ptsToUninit (newBuf + BitVec.ofNat 64 (24 * c.prev1.length)) (24 * (newCap - c.prev1.length)) =
      (ptsToUninit (newBuf + BitVec.ofNat 64 (24 * c.prev1.length)) 24 ∗
        ptsToUninit (newBuf + BitVec.ofNat 64 (24 * (c.prev1.length + 1))) (24 * (newCap - (c.prev1.length + 1)))) by
      rw [show 24 * (newCap - c.prev1.length) = 24 + 24 * (newCap - (c.prev1.length + 1)) by omega,
          ptsToUninit_add (by omega), show (newBuf + BitVec.ofNat 64 (24 * c.prev1.length)) + 24#64 =
            newBuf + BitVec.ofNat 64 (24 * (c.prev1.length + 1)) by bv_omega]]
  prog_steps_block
  by_cases hp1_0 : c.prev1.length = 0
  · prog_branch_true by simp [hp1_0]
    refine Entails.trans ?_ (p065_blk19 c newBuf encBuf newCap pa2 sa2 encCap hok)
    rw [show newBuf + BitVec.ofNat 64 (24 * c.prev1.length) = newBuf by simp [hp1_0],
        show RustVecU8SliceOwn m.Block newBuf .full c.prev1 = RustVecU8SliceOwn m.Block (newBuf + 24#64) .full c.prev1 by
          simp [List.eq_nil_of_length_eq_zero hp1_0, RustVecU8SliceOwn]]
    ipm enter; ipm frame
  · prog_branch_false by exact bv64_ne_zero (by omega) hp1_0
    have hlen_shl : ((BitVec.ofNat 64 c.prev1.length + (BitVec.ofNat 64 c.prev1.length <<< 1)) <<< 3).toNat =
        24 * c.prev1.length := mul24_shl_eq (by omega)
    prog_steps_block
    ipm enter as [h1, [h2, [h3, [hslice, [[hu24_uninit, hu2], [h5, [h6, h7]]]]]]]
    ipm have exists raw, [pure hrawLen, [hraw, hpayloads]] consuming hslice by vecU8Slice_to_raw m.Block .full c.prev1 newBuf (by omega)
    ipm update exists u24, [pure hu24, hu24Mem] from hyp hu24_uninit
    ipm have hbufAll consuming [hraw, hu24Mem] by
      ptsTo_join_at newBuf (newBuf + BitVec.ofNat 64 (24 * c.prev1.length)) raw u24 (by rw [hrawLen]) (by rw [hrawLen, hu24]; omega)
    ipm exit
    refine p065_call1
      [newBuf + 24#64, newBuf, (BitVec.ofNat 64 c.prev1.length + (BitVec.ofNat 64 c.prev1.length <<< 1)) <<< 3]
      (c.hmemmove newBuf (raw ++ u24) 24 0) (Nat.zero_le _) ?_
    dsimp only [memmoveInBufSpec]; ipm enter; ipm frame; ipm goal split
    · rw [hlen_shl, List.length_append, hrawLen, hu24]
      exact ⟨rfl, (BitVec.add_zero _).symm, by omega, by omega, by omega, by omega⟩
    ipm intro pure _mmRet, [hbufMoved, pure _]; ipm exit
    dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
    refine Entails.trans ?_ (p065_blk19 c newBuf encBuf newCap pa2 sa2 encCap hok)
    rw [hlen_shl, ← hrawLen]
    obtain ⟨hws, htake24⟩ := writeSlice_prepend_24 (raw := raw) (u24 := u24) (by omega) hu24; rw [hws]
    have hsp24 := ptsTo_append (addr := newBuf) (dq := .full) (bs1 := raw.take 24) (bs2 := raw) (by rw [htake24, hrawLen]; omega)
    rw [htake24] at hsp24
    ipm enter; ipm have [hpre24, hrawShifted] by Entails.of_eq hsp24; ipm frame
    ipm goal split left [hpre24]
    · ipm goal apply by ptsTo_reclaim_len 24 htake24; ipm goal exact hpre24
    ipm goal apply by vecU8Slice_of_raw m.Block .full c.prev1 (newBuf + 24#64) raw (by bv_omega); ipm frame!

/-- Block 16: grow `previous_sessions` `RawVec` (fresh alloc when `pCap = 0`, realloc when `0 < pCap`). -/
private theorem p065_blk16 (encBuf : BitVec 64) (pa1 sa1 encCap : Nat)
    (henc : P065EncOk c encBuf pa1 sa1 encCap) (hcap_eq : c.pCap = c.prev1.length) :
    (P065PrevVec c ∗ P065EncState m.Block (c.ab 0) c.recPtr c.tail336 c.sd encCap encBuf ∗ m.Heap pa1 sa1) ⊢
    c.wp 16 (c.baseArgs ++ [.int .w64 (c.ab 0 + 352#64)]) := by
  obtain ⟨hpa1, hsa1, hencCap_eq, henc63, hencNe, hencBnd⟩ := henc
  have hpNe := c.hpNe; have hp1Lt := c.hp1Lt; have hp1Eq := c.hp1Eq
  have hp_le39 : c.prev.length ≤ 39 := by by_contra hgt; exact Nat.ne_of_gt (hp1Lt (by omega)) hcap_eq
  have hpCap_le39 : c.pCap ≤ 39 := by rw [hcap_eq, hp1Eq hp_le39]; exact hp_le39
  have hpa1_ge : Nat.max (mallocPhysCost 96) (reallocPhysCost 1872) ≤ pa1 := by have := c.hpa_in; dsimp only [archiveCurrPhys] at this; omega
  have hsa1_ge : Nat.max (mallocSlotsCost 96) (reallocSlotsCost 1872) ≤ sa1 := by have := c.hsa_in; dsimp only [archiveCurrSlots] at this; omega
  have hsub_pa : ∀ cost, cost ≤ Nat.max (mallocPhysCost 96) (reallocPhysCost 1872) → c.physAvail - archiveCurrPhys (some c.sd) ≤ pa1 - cost :=
    fun _ hc => by dsimp only [archiveCurrPhys]; rw [← Nat.sub_sub]; exact Nat.le_trans (Nat.sub_le_sub_left hc _) (Nat.sub_le_sub_right hpa1 _)
  have hsub_sa : ∀ cost, cost ≤ Nat.max (mallocSlotsCost 96) (reallocSlotsCost 1872) → c.slotsAvail - archiveCurrSlots (some c.sd) ≤ sa1 - cost :=
    fun _ hc => by dsimp only [archiveCurrSlots]; rw [← Nat.sub_sub]; exact Nat.le_trans (Nat.sub_le_sub_left hc _) (Nat.sub_le_sub_right hsa1 _)
  dsimp only [P065PrevVec]
  by_cases hpc0 : c.pCap = 0
  · simp only [hpc0, ↓reduceIte]; have hp1_0 : c.prev1.length = 0 := by omega
    prog_steps_block
    refine p065_call0 [c.recPtr] (grow_one_vec_u8_fresh_in_runtime_ctx m c.recPtr c.pBuf pa1 sa1 c.hpl.runtime c.hrt c.hm) (p065_stk_growF m) ?_
    dsimp only [rawVecGrowOne24FreshSpec, ptsToU64]; ipm enter; ipm frame; ipm goal split
    · exact ⟨rfl, c.hrec_nz, c.hrec_al, by have := c.hrec24; omega,
        Nat.le_trans (Nat.le_max_left _ _) hpa1_ge, Nat.le_trans (Nat.le_max_left _ _) hsa1_ge⟩
    ipm intro exists newBuf, [pure hnewPure, [hcap', [hbuf', [hnewU96, [hnewBlk, hheap']]]]]
    obtain ⟨hnewNe, hnewAl, _, hnewBnd⟩ := hnewPure; ipm exit
    dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
    refine Entails.trans ?_ (p065_blk17 c newBuf encBuf 4 (pa1 - mallocPhysCost 96) (sa1 - mallocSlotsCost 96) encCap
      ⟨by omega, by decide, by decide, hnewNe, by omega, hnewBnd,
       hsub_pa _ (Nat.le_max_left _ _), hsub_sa _ (Nat.le_max_left _ _),
       by rw [hencCap_eq], by rw [hencCap_eq]; exact henc63, hencNe, hencBnd⟩)
    rw [show ptsToUninit (newBuf + BitVec.ofNat 64 (24 * c.prev1.length)) (24 * (4 - c.prev1.length)) = ptsToUninit newBuf 96 by simp [hp1_0],
        show RustVecU8SliceOwn m.Block newBuf .full c.prev1 = emp by simp [List.eq_nil_of_length_eq_zero hp1_0, RustVecU8SliceOwn]]
    ipm enter; ipm frame!
  · simp only [hpc0, ↓reduceIte]; have hpBnd := c.hpBnd; have hp1Le := c.hp1Le
    obtain ⟨hmaxR, hprR, hsrR⟩ := grow24_le39_bounds hpCap_le39
    obtain ⟨hgtR, hnc63, hnc24_63⟩ := rawVecGrowOne24Cap_gt hpCap_le39
    ipm enter as [[hcap, [hbuf, [hlen, [hslice, [huninit, hblk]]]]], [henc, hheap]]
    ipm have exists raw, [pure hrawLen, [hraw, hpayloads]] consuming hslice by vecU8Slice_to_raw m.Block .full c.prev1 c.pBuf (by omega)
    rw [show ptsToUninit (c.pBuf + BitVec.ofNat 64 (24 * c.prev1.length)) (24 * (c.pCap - c.prev1.length)) =
        ptsToUninit (c.pBuf + BitVec.ofNat 64 raw.length) (24 * c.pCap - raw.length) by rw [hrawLen, hcap_eq, Nat.sub_self, Nat.mul_zero, Nat.sub_self]]
    ipm exit; prog_steps_block
    refine p065_call0 [c.recPtr] (grow_one_vec_u8_realloc_in_runtime_ctx m c.recPtr c.pBuf c.pCap raw pa1 sa1 c.hpl.runtime c.hrt c.hm) (p065_stk_growR m) ?_
    dsimp only [rawVecGrowOne24ReallocSpec, ptsToU64]; ipm enter; ipm frame; ipm goal split
    · exact ⟨rfl, c.hrec_nz, c.hrec_al, by have := c.hrec24; omega, by omega, hpNe, by rw [hrawLen, hcap_eq], hmaxR,
        Nat.le_trans hprR (Nat.le_trans (Nat.le_max_right _ _) hpa1_ge), Nat.le_trans hsrR (Nat.le_trans (Nat.le_max_right _ _) hsa1_ge)⟩
    ipm intro exists newBuf, [pure hnewPure, [hcap', [hbuf', [hraw', [hnewUninit, [hnewBlk, hheap']]]]]]
    obtain ⟨hnewNe, hnewAl, _, hnewBnd⟩ := hnewPure
    rw [hrawLen, show 24 * rawVecGrowOne24Cap c.pCap - 24 * c.prev1.length = 24 * (rawVecGrowOne24Cap c.pCap - c.prev1.length) by omega]
    ipm have hheap'' consuming hheap' by m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _); ipm exit
    dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
    refine Entails.trans ?_ (p065_blk17 c newBuf encBuf (rawVecGrowOne24Cap c.pCap)
      (pa1 - reallocPhysCost (24 * rawVecGrowOne24Cap c.pCap)) (sa1 - reallocSlotsCost (24 * rawVecGrowOne24Cap c.pCap)) encCap
      ⟨by omega, hnc63, hnc24_63, hnewNe, by omega, hnewBnd, hsub_pa _ (Nat.le_trans hprR (Nat.le_max_right _ _)),
       hsub_sa _ (Nat.le_trans hsrR (Nat.le_max_right _ _)), by rw [hencCap_eq], by rw [hencCap_eq]; exact henc63, hencNe, hencBnd⟩)
    ipm enter; ipm frame; ipm goal apply by vecU8Slice_of_raw m.Block .full c.prev1 newBuf raw (by omega); ipm frame!

/-- Shared post-`encode_raw` tail of Block 15 (branch to Block 16 or Block 17). -/
private theorem p065_blk15_after_encode (encBuf : BitVec 64) (pa1 sa1 encCap : Nat)
    (henc : P065EncOk c encBuf pa1 sa1 encCap) :
    (P065PrevVec c ∗ P065EncState m.Block (c.ab 0) c.recPtr c.tail336 c.sd encCap encBuf ∗ m.Heap pa1 sa1) ⊢
    (if (BitVec.ofNat 64 c.prev1.length != BitVec.ofNat 64 c.pCap) = true then
      c.wp 17 (c.baseArgs ++ [.int .w64 (c.ab 0 + 352#64)]) else c.wp 16 (c.baseArgs ++ [.int .w64 (c.ab 0 + 352#64)])) := by
  have ⟨hpa1, hsa1, hencCap_eq, henc63, hencNe, hencBnd⟩ := henc
  have hp63 := c.hp63; have hp24_63 := c.hp24_63; have hpNe := c.hpNe; have hpAl := c.hpAl; have hpBnd := c.hpBnd; have hp1Le := c.hp1Le
  by_cases hcap_eq : c.pCap = c.prev1.length
  · simp only [hcap_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact p065_blk16 c encBuf pa1 sa1 encCap henc hcap_eq
  · have hne_bv : (BitVec.ofNat 64 c.prev1.length != BitVec.ofNat 64 c.pCap) = true := by
      rw [bne_iff_ne]; intro h; have h2 := congrArg BitVec.toNat h
      rw [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at h2; exact hcap_eq h2.symm
    simp only [hne_bv, ↓reduceIte]
    have hpCap_nz : c.pCap ≠ 0 := by omega
    dsimp only [P065PrevVec]; simp only [hpCap_nz, ↓reduceIte]
    refine Entails.trans ?_ (p065_blk17 c c.pBuf encBuf c.pCap pa1 sa1 encCap
      ⟨by omega, hp63, hp24_63, hpNe, hpAl, hpBnd, by dsimp only [archiveCurrPhys]; omega,
       by dsimp only [archiveCurrSlots]; omega, by rw [hencCap_eq], by rw [hencCap_eq]; exact henc63, hencNe, hencBnd⟩)
    ipm enter as [[h1, [h2, [h3, [h4, [h5, h6]]]]], [h7, h8]]; ipm frame!

/-- Frame carried untouched across the post-`encode_raw` 12-op tail of Block 15. -/
private def P065Blk15Frame (encBuf : BitVec 64) (pa1 sa1 encCap : Nat) : SepProp :=
  ptsTo (c.recPtr + 8#64) .full (leBytes64 c.pBuf) ∗
  ptsTo (c.recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 c.prev1.length)) ∗
  (if c.pCap = 0 then emp else RustVecU8SliceOwn m.Block c.pBuf .full c.prev1 ∗
    ptsToUninit (c.pBuf + BitVec.ofNat 64 (24 * c.prev1.length)) (24 * (c.pCap - c.prev1.length)) ∗
    m.Block c.pBuf (24 * c.pCap)) ∗
  ptsToUninit (c.ab 0) 8 ∗ ptsTo (c.recPtr + 24#64) .full (leBytes64 vecNoneNicheWord) ∗
  ptsTo (c.recPtr + 32#64) .full c.tail336 ∗ SessionStructureOwn m.Block (c.ab 0 + 8#64) .full (clearPending c.sd) ∗
  (if encCap = 0 then emp else ptsTo encBuf .full (encodeSessionStructure (clearPending c.sd)) ∗
    ptsToUninit (encBuf + BitVec.ofNat 64 (encodeSessionStructure (clearPending c.sd)).length)
      (encCap - (encodeSessionStructure (clearPending c.sd)).length) ∗ m.Block encBuf encCap) ∗
  m.Heap pa1 sa1

/-- Shared post-`encode_raw` 12-op `wpOps` target of Block 15. -/
private abbrev p065Blk15TailWp (v0 v1 v2 v3 v5 v6 v7 v8 v9 v10 v11 v12 v13 v18 : Val) : SepProp :=
  p065WpOps onExit pl ctx m c.ab
    [.load .w64 15,
     .pure (.const .w64 (-24#64)) [], .pure (.bin .add .w64) [18, 0], .load .w128 0,
     .pure (.const .w64 (-8#64)) [], .pure (.bin .add .w64) [21, 0], .load .w64 0,
     .store .w128 11 3,
     .pure (.const .w64 (-32#64)) [], .pure (.bin .add .w64) [24, 0], .store .w64 0 2,
     .pure (.cmp .ne .w64) [23, 8]]
    [v0, v1, v2, v3, .int .w64 (c.ab 0 + 352#64), v5, v6, v7, v8, v9, v10, v11, v12, v13,
     .int .w64 (BitVec.ofNat 64 c.prev1.length), .int .w64 c.recPtr,
     .int .w64 (c.ab 0 + 400#64), .int .w64 (BitVec.ofNat 64 c.cap), v18]
    (fun env' =>
      ProofLib.V4.wpTerm
        (ProofLib.Core.V5.progArch arm64V4Arch .erased p065Prog (p065Ext onExit pl ctx m)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (p065Ext onExit pl ctx m) 15
        (ProofLib.V4.wpBlockTerm
          (ProofLib.Core.V5.progArch arm64V4Arch .erased p065Prog (p065Ext onExit pl ctx m)
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (p065Ext onExit pl ctx m) { tlsBase := 0#64 } protoRecArchiveInner_l2 c.ab
          (p065RetPost m c.ab c.recPtr c.prev (some c.sd) c.physAvail c.slotsAvail)
          (p065RetPost m c.ab c.recPtr c.prev (some c.sd) c.physAvail c.slotsAvail)
          (fun o _ => onExit o))
        (p065RetPost m c.ab c.recPtr c.prev (some c.sd) c.physAvail c.slotsAvail)
        (p065RetPost m c.ab c.recPtr c.prev (some c.sd) c.physAvail c.slotsAvail)
        (.condBr 0 17 [27, 26, 25, 24, 14] 16 [27, 26, 25, 24, 14]) env')

/-- Shared 12-op tail of Block 15 after `encode_raw`: copies the 24-byte `encVec` header from
    `ab 0 + 376` to `ab 0 + 352`, compares `prev1.length != pCap`, and branches to Block 17/16.
    Keeping `encPair`, `encLen`, and `Frame` abstract avoids `whnf` unfolding `encodeSessionStructure`. -/
private theorem p065_blk15_tail (encPair : BitVec 128) (encLen : BitVec 64)
    {v0 v1 v2 v3 v5 v6 v7 v8 v9 v10 v11 v12 v13 v18 : Val} (Frame : SepProp)
    (hCont :
      (ptsTo (c.ab 0 + 368#64) .full (leBytes64 encLen) ∗
       ptsTo (c.ab 0 + 352#64) .full (leBytes128 encPair) ∗
       ptsTo (c.ab 0 + 376#64) .full (leBytes128 encPair) ∗
       ptsTo (c.ab 0 + 392#64) .full (leBytes64 encLen) ∗
       ptsTo c.recPtr .full (leBytes64 (BitVec.ofNat 64 c.pCap)) ∗ Frame) ⊢
      (if (BitVec.ofNat 64 c.prev1.length != BitVec.ofNat 64 c.pCap) = true then
        c.wp 17 (c.baseArgs ++ [.int .w64 (c.ab 0 + 352#64)]) else c.wp 16 (c.baseArgs ++ [.int .w64 (c.ab 0 + 352#64)]))) :
    (ptsTo c.recPtr .full (leBytes64 (BitVec.ofNat 64 c.pCap)) ∗
     ptsTo (c.ab 0 + 376#64) .full (leBytes128 encPair) ∗
     ptsTo (c.ab 0 + 392#64) .full (leBytes64 encLen) ∗
     ptsToUninit (c.ab 0 + 352#64) 16 ∗ ptsToUninit (c.ab 0 + 368#64) 8 ∗ Frame) ⊢
    p065Blk15TailWp c v0 v1 v2 v3 v5 v6 v7 v8 v9 v10 v11 v12 v13 v18 := by
  dsimp only [p065Blk15TailWp]
  prog_steps_block
  exact Entails.trans (by ipm enter; ipm frame!) hCont

private theorem p065_blk15_tail_after (encBuf : BitVec 64) (pa1 sa1 encCap : Nat)
    (henc : P065EncOk c encBuf pa1 sa1 encCap)
    {v0 v1 v2 v3 v5 v6 v7 v8 v9 v10 v11 v12 v13 v18 : Val} :
    (ptsTo c.recPtr .full (leBytes64 (BitVec.ofNat 64 c.pCap)) ∗
     ptsTo (c.ab 0 + 376#64) .full (leBytes128 (encBuf ++ BitVec.ofNat 64 encCap)) ∗
     ptsTo (c.ab 0 + 392#64) .full (leBytes64 (BitVec.ofNat 64 (encodeSessionStructure (clearPending c.sd)).length)) ∗
     ptsToUninit (c.ab 0 + 352#64) 16 ∗ ptsToUninit (c.ab 0 + 368#64) 8 ∗
     P065Blk15Frame c encBuf pa1 sa1 encCap) ⊢
    p065Blk15TailWp c v0 v1 v2 v3 v5 v6 v7 v8 v9 v10 v11 v12 v13 v18 := by
  refine p065_blk15_tail c (encBuf ++ BitVec.ofNat 64 encCap)
    (BitVec.ofNat 64 (encodeSessionStructure (clearPending c.sd)).length)
    (P065Blk15Frame c encBuf pa1 sa1 encCap) ?_
  refine Entails.trans ?_ (p065_blk15_after_encode c encBuf pa1 sa1 encCap henc)
  dsimp only [P065PrevVec, P065EncState, P065Blk15Frame]; ipm enter; ipm frame!

/-- Block 15: initialize `encVec` at `ab 0 + 376`, call `encode_raw`, copy to `ab 0 + 352`, branch on grow. -/
private theorem p065_blk15 (encBuf : BitVec 64) (pa1 sa1 encCap : Nat) (henc : P065EncOk c encBuf pa1 sa1 encCap) :
    (P065PrevVec c ∗ ptsToUninit (c.ab 0) 8 ∗ ptsTo (c.recPtr + 24#64) .full (leBytes64 vecNoneNicheWord) ∗
      ptsTo (c.recPtr + 32#64) .full c.tail336 ∗ SessionStructureOwn m.Block (c.ab 0 + 8#64) .full (clearPending c.sd) ∗
      ptsToUninit (c.ab 0 + 352#64) 24 ∗ ptsToUninit (c.ab 0 + 376#64) 24 ∗
      (if encCap = 0 then emp else ptsToUninit encBuf encCap ∗ m.Block encBuf encCap) ∗ m.Heap pa1 sa1) ⊢
    c.wp 15 (.int .w64 encBuf :: c.baseArgs ++ [.int .w64 (BitVec.ofNat 64 encCap)]) := by
  have ⟨_, _, hencCap_eq, henc63, hencNe, hencBnd⟩ := henc
  set encBs := encodeSessionStructure (clearPending c.sd)
  have hencLen_eq : encBs.length = sessionStructureEncodedLen (clearPending c.sd) := encodeSessionStructure_length (clearPending c.sd)
  ipm enter as [[hcap, [hbuf, [hlen, hpRest]]], [hab0, [hrecTag, [hrecTail, [hsd, [hab352, [hab376, [hencRest, hheap]]]]]]]]
  ipm have [h352_16, h368_8] consuming hab352 by u_split (c.ab 0 + 352#64) 16 8
  ipm have [h376_8, h384_16] consuming hab376 by u_split (c.ab 0 + 376#64) 8 16
  ipm have [h384_8, h392_8] consuming h384_16 by u_split ((c.ab 0 + 376#64) + 8#64) 8 8
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; ipm exit; prog_steps_block
  by_cases henc0 : encCap = 0
  · simp only [henc0, ↓reduceIte]; have hencBs0 : encBs.length = 0 := by omega
    ipm enter as [h392, [h384, [h376, hrest]]]
    ipm have h376_16 consuming [h376, h384] by
      ptsTo_join_at (c.ab 0 + 376#64) (c.ab 0 + 384#64) (leBytes64 0#64) (leBytes64 encBuf) (by simp) (by simp)
    rw [← leBytes128_append64 encBuf 0#64]; ipm exit
    refine p065_call1 [c.ab 0 + 8#64, c.ab 0 + 376#64]
      (encode_raw_zero_atom_ok m.Block (c.ab 0 + 8#64) (c.ab 0 + 376#64) .full (clearPending c.sd) c.hsess)
      (by dsimp only [sessionStructureEncodeRawZeroSpec]; exact Nat.le_trans (by decide : 80 ≤ 320) (p065_stk_320 m)) ?_
    dsimp only [sessionStructureEncodeRawZeroSpec]; ipm enter; ipm frame; ipm goal split; · exact ⟨rfl, rfl, by omega⟩
    ipm intro pure _encRet, hsd; ipm exit
    refine Entails.trans ?_ (p065_blk15_tail_after c encBuf pa1 sa1 encCap henc)
    dsimp only [P065Blk15Frame, ProofLib.V4.Val.encodeLE]
    rw [henc0, show (encodeSessionStructure (clearPending c.sd)).length = 0 from hencBs0]
    simp only [↓reduceIte]; ipm enter; ipm frame!
  · simp only [henc0, ↓reduceIte]
    refine p065_call1 [c.ab 0 + 8#64, c.ab 0 + 376#64]
      (c.codecs.encode_raw_ok (c.ab 0 + 8#64) (c.ab 0 + 376#64) encBuf .full encCap (clearPending c.sd) [])
      (by dsimp only [sessionStructureEncodeRawSpec]; exact p065_stk_320 m) ?_
    dsimp only [sessionStructureEncodeRawSpec, VecU8CapOwn, List.length_nil, List.nil_append, ptsToU64, ProofLib.V4.Val.encodeLE]
    simp only [Nat.sub_zero, BitVec.add_zero, AtomSep.ptsTo_nil, AtomSep.emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd]
    ipm enter; ipm frame; ipm goal split left []
    · ipm goal pure; exact ⟨trivial, trivial, by rw [hencCap_eq, hencLen_eq]; simp, fun p hp => by simp [clearPending] at hp⟩
    ipm goal split; · exact ⟨by have := c.hab0_bnd; bv_omega, by omega, by omega, by rw [hencCap_eq]; exact henc63, hencNe, hencBnd⟩
    ipm intro pure _encRet, [hsd, [pure _, [h376, [h384, [h392, [hencMem, hencU']]]]]]
    ipm have h376_16 consuming [h376, h384] by
      ptsTo_join_at (c.ab 0 + 376#64) (c.ab 0 + 384#64) (leBytes64 (BitVec.ofNat 64 encCap)) (leBytes64 encBuf) (by simp) (by simp)
    rw [← leBytes128_append64 encBuf (BitVec.ofNat 64 encCap)]; ipm exit
    refine Entails.trans ?_ (p065_blk15_tail_after c encBuf pa1 sa1 encCap henc)
    dsimp only [P065Blk15Frame]; simp only [henc0, ↓reduceIte]; ipm enter; ipm frame!

/-- Block 8..14: write `-1` to `pendingKyberPreKey`, compute `encoded_len`, alloc buffer if non-zero, jump to Block 15. -/
private theorem p065_blk8 (t40 t24 : List (BitVec 8)) (pkbW : BitVec 64) (ht40 : t40.length = 40) (ht24 : t24.length = 24) :
    (P065HeadPre c ∗ m.Heap c.physAvail c.slotsAvail ∗ ptsTo (c.ab 0 + 256#64) .full (leBytes64 vecNoneNicheWord) ∗
      ptsTo (c.ab 0 + 264#64) .full t40 ∗ ptsTo (c.ab 0 + 304#64) .full (leBytes64 pkbW) ∗ ptsTo (c.ab 0 + 312#64) .full t24) ⊢
    c.wp 8 (c.baseArgs ++ [.int .w64 vecNoneNicheWord]) := by
  have hsd_ab : (c.ab 0 + 8#64).toNat + 344 ≤ 2 ^ 64 := by have := c.hab0_bnd; bv_omega
  have hencLen_eq : (encodeSessionStructure (clearPending c.sd)).length = sessionStructureEncodedLen (clearPending c.sd) := encodeSessionStructure_length (clearPending c.sd)
  have henc63 : (encodeSessionStructure (clearPending c.sd)).length < 2 ^ 63 := by
    have := c.hbnd_curr; dsimp only [ArchiveCurrBounded] at this; have := max_malloc_req_lt_pow63; omega
  have hpackSd : (P065NoPending m.Block (c.ab 0 + 8#64) c.sd ∗
      ptsTo (c.ab 0 + 256#64) .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (c.ab 0 + 264#64) .full t40 ∗
      ptsTo (c.ab 0 + 304#64) .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (c.ab 0 + 312#64) .full t24) ⊢
      SessionStructureOwn m.Block (c.ab 0 + 8#64) .full (clearPending c.sd) := by
    dsimp only [P065NoPending, SessionStructureOwn, clearPending, OptPendingPreKeyOwn, OptPendingKyberOwn, ptsToU64]
    ipm enter as [[x1, [x2, [x3, [x4, [x5, [x6, [x7, [x12, [x13, [x14, x15]]]]]]]]]], [hppkW, [hppkT40, [hpkbW, hpkbT24]]]]
    ipm goal split; · exact hsd_ab
    ipm frame; ipm goal split left [hppkW, hppkT40]
    · ipm goal exists t40; ipm goal split; · exact ⟨by bv_omega, ht40⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; ipm frame!
    · ipm goal exists t24; ipm goal split; · exact ⟨by bv_omega, ht24⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; ipm frame!
  prog_steps_block; dsimp only [ProofLib.V4.Val.encodeLE, P065HeadPre]
  ipm enter as [hpkbW, [[hpVecB, [hab0, [hrecTag, [hrecTail, [hnop, [hab352, hab376]]]]]], [hheap, [hppkW, [hppkT40, hpkbT24]]]]]
  ipm update hpVec from hyp hpVecB; ipm have hsd consuming [hnop, hppkW, hppkT40, hpkbW, hpkbT24] by hpackSd; ipm exit
  refine p065_call1 [c.ab 0 + 8#64] (session_structure_encoded_len_ctx_ok m.Block (c.ab 0 + 8#64) .full (clearPending c.sd) c.hpl c.hsess)
    (by dsimp only [sessionStructureEncodedLenSpec]; exact Nat.le_trans (by decide : 144 ≤ 320) (p065_stk_320 m)) ?_
  dsimp only [sessionStructureEncodedLenSpec]; ipm enter; ipm frame; ipm goal split; · exact ⟨rfl, by omega⟩
  ipm intro pure encLenRet, [pure hencRet, hsd]; subst encLenRet; ipm exit
  prog_steps_block
  prog_branch_true by rw [ofNat64_bit63_false (n := sessionStructureEncodedLen (clearPending c.sd)) (by omega)]; rfl
  prog_steps_block
  by_cases hz : sessionStructureEncodedLen (clearPending c.sd) = 0
  · prog_branch_true by simp [hz]
    prog_enter; prog_pure; dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]; rw [hz]
    refine Entails.trans ?_ (p065_blk15 c 1#64 c.physAvail c.slotsAvail 0 ⟨by omega, by omega, by omega, henc63, by decide, by decide⟩)
    simp only [↓reduceIte]; ipm enter; ipm frame!
  · prog_branch_false by exact bv64_ne_zero (by omega) hz
    have hlen_tn : (BitVec.ofNat 64 (sessionStructureEncodedLen (clearPending c.sd))).toNat = sessionStructureEncodedLen (clearPending c.sd) := ofNat64_toNat (by omega)
    have hmax_eq : Nat.max 1 (sessionStructureEncodedLen (clearPending c.sd)) = sessionStructureEncodedLen (clearPending c.sd) := Nat.max_eq_right (Nat.pos_of_ne_zero hz)
    prog_steps_block
    refine p065_call0 [] (rust_no_alloc_shim_in_runtime_ctx c.hpl.runtime c.hrt) (Nat.zero_le _) ?_
    dsimp only [rustNoAllocShimSpec]; ipm enter; ipm frame; ipm intro _; ipm exit; prog_steps_block
    refine p065_call1 [BitVec.ofNat 64 (sessionStructureEncodedLen (clearPending c.sd)), 1#64]
      (rust_alloc_in_runtime_ctx m c.physAvail c.slotsAvail c.hpl.runtime c.hrt c.hm) (p065_stk_alloc m) ?_
    dsimp only [rdlAllocSpec]; ipm enter; ipm frame; ipm goal split
    · have hb := c.hbnd_curr; have hpi := c.hpa_in; have hsi := c.hsa_in
      dsimp only [ArchiveCurrBounded, archiveCurrPhys, archiveCurrSlots] at hb hpi hsi
      exact ⟨by rw [hlen_tn]; omega, by rw [hlen_tn]; omega, by decide, by rw [hlen_tn]; change 1 ≤ _; omega,
        by rw [hlen_tn, ← hmax_eq]; omega, by rw [hlen_tn, ← hmax_eq]; omega⟩
    ipm intro pure encBuf, [pure hencOut, [hencU, [hencBlk, hheap']]]
    obtain ⟨hencNe, _, _, hencBnd⟩ := hencOut; rw [hlen_tn] at hencBnd ⊢; ipm exit
    prog_steps_block; prog_branch_true by simp [bne_iff_ne, hencNe]
    refine Entails.trans ?_ (p065_blk15 c encBuf (c.physAvail - mallocPhysCost (sessionStructureEncodedLen (clearPending c.sd)))
      (c.slotsAvail - mallocSlotsCost (sessionStructureEncodedLen (clearPending c.sd))) (sessionStructureEncodedLen (clearPending c.sd))
      ⟨by rw [hmax_eq], by rw [hmax_eq], by omega, henc63, hencNe, hencBnd⟩)
    simp only [hz, ↓reduceIte]; ipm enter; ipm frame!

/-- Block 6..7: write `-1` to `pendingPreKey`, clear `pendingKyberPreKey`, jump to Block 8. -/
private theorem p065_blk6 (t40 : List (BitVec 8)) (ppkW : BitVec 64) (ht40 : t40.length = 40) :
    (P065HeadPre c ∗ m.Heap c.physAvail c.slotsAvail ∗ ptsTo (c.ab 0 + 256#64) .full (leBytes64 ppkW) ∗
      ptsTo (c.ab 0 + 264#64) .full t40 ∗ OptPendingKyberOwn m.Block (c.ab 0 + 304#64) .full c.sd.pendingKyberPreKey) ⊢
    c.wp 6 c.baseArgs := by
  have hopen := open_pkb_for_clear m.Block (c.ab 0 + 304#64) c.sd.pendingKyberPreKey; dsimp only [PendingClearOut] at hopen
  ipm enter as [hhead, [hheap, [hppkW, [hppkT40, hpkb]]]]
  ipm have exists pW, exists pOpt, [hpW, hpRest] consuming hpkb by hopen
  cases pOpt with
  | none =>
    dsimp only; ipm have exists tFull, [pure hp, hpFull] from hyp hpRest; ipm exit
    prog_steps_block; prog_branch_true by exact hp.1
    refine Entails.trans ?_ (p065_blk8 c t40 tFull pW ht40 hp.2)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, vecNoneNicheWord]; ipm enter; ipm frame!
  | some bp =>
    rcases bp with ⟨pBuf, pCap, bs⟩
    dsimp only; ipm have exists tTail, [pure hp, [hpBuf, [hpTail, [hpBs, [hpU, hpBlk]]]]] from hyp hpRest
    obtain ⟨rfl, _, _, hpNe, hpLe, hpBnd, hslt, htTail⟩ := hp; ipm exit
    prog_steps_block; prog_branch_false by exact hslt
    prog_steps_block; refine p065_dealloc_step c pBuf pCap bs hpNe hpLe hpBnd ?_
    ipm enter; ipm frame; ipm intro hheap; ipm exit
    dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
    refine Entails.trans ?_ (p065_blk8 c t40 (leBytes64 pBuf ++ tTail) (BitVec.ofNat 64 pCap) ht40 (by simp [htTail]))
    rw [ptsTo_append (by simp [htTail])]; simp only [AtomSep.length_leBytes64, BitVec.add_assoc, BitVec.reduceAdd, vecNoneNicheWord]; ipm enter; ipm frame!

/-- Block 4..5: clear `pendingPreKey` at `ab 0 + 256`, jump to Block 6. -/
private theorem p065_blk4 :
    ((|==> P065PrevVec c) ∗ P065LocalCopy c ∗ m.Heap c.physAvail c.slotsAvail) ⊢ c.wp 4 c.baseArgs := by
  have hprep : ((|==> P065PrevVec c) ∗ P065LocalCopy c ∗ m.Heap c.physAvail c.slotsAvail) ⊢
      (P065HeadPre c ∗ m.Heap c.physAvail c.slotsAvail ∗ OptPendingKyberOwn m.Block (c.ab 0 + 304#64) .full c.sd.pendingKyberPreKey ∗
        OptPendingPreKeyOwn m.Block (c.ab 0 + 256#64) .full c.sd.pendingPreKey) := by
    dsimp only [P065LocalCopy, SessionTail320Own, P065HeadPre, P065NoPending]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; ipm enter; ipm frame!
  refine Entails.trans hprep ?_
  have hopen := open_ppk_for_clear m.Block (c.ab 0 + 256#64) c.sd.pendingPreKey; dsimp only [PendingClearOut] at hopen
  ipm enter as [hhead, [hheap, [hpkb, hppk]]]
  ipm have exists pW, exists pOpt, [hpW, hpRest] consuming hppk by hopen
  cases pOpt with
  | none =>
    dsimp only; ipm have exists tFull, [pure hp, hpFull] from hyp hpRest; ipm exit
    prog_steps_block; prog_branch_true by exact hp.1
    refine Entails.trans ?_ (p065_blk6 c tFull pW hp.2)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; ipm enter; ipm frame!
  | some bp =>
    rcases bp with ⟨pBuf, pCap, bs⟩
    dsimp only; ipm have exists tTail, [pure hp, [hpBuf, [hpTail, [hpBs, [hpU, hpBlk]]]]] from hyp hpRest
    obtain ⟨rfl, _, _, hpNe, hpLe, hpBnd, hslt, htTail⟩ := hp; ipm exit
    prog_steps_block; prog_branch_false by exact hslt
    prog_steps_block; refine p065_dealloc_step c pBuf pCap bs hpNe hpLe hpBnd ?_
    ipm enter; ipm frame; ipm intro hheap; ipm exit
    dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
    refine Entails.trans ?_ (p065_blk6 c (leBytes64 pBuf ++ tTail) (BitVec.ofNat 64 pCap) (by simp [htTail]))
    rw [ptsTo_append (by simp [htTail])]; simp only [AtomSep.length_leBytes64, BitVec.add_assoc, BitVec.reduceAdd]; ipm enter; ipm frame!

/-- Block 2..3: pop oldest entry of `prev` when `40 ≤ prev.length`, deallocating if non-empty, jump to Block 4. -/
private theorem p065_blk2_drop (h40 : 40 ≤ c.prev.length) :
    (ptsTo c.recPtr .full (leBytes64 (BitVec.ofNat 64 c.pCap)) ∗ ptsTo (c.recPtr + 8#64) .full (leBytes64 c.pBuf) ∗
      ptsTo (c.recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 c.prev.length)) ∗ RustVecU8SliceOwn m.Block c.pBuf .full c.prev ∗
      ptsToUninit (c.pBuf + BitVec.ofNat 64 (24 * c.prev.length)) (24 * (c.pCap - c.prev.length)) ∗
      m.Block c.pBuf (24 * c.pCap) ∗ P065LocalCopy c ∗ m.Heap c.physAvail c.slotsAvail) ⊢
    c.wp 2 [.int .w64 (BitVec.ofNat 64 c.cap), .int .w64 (c.ab 0 + 400#64), .int .w64 c.recPtr, .int .w64 (BitVec.ofNat 64 c.prev.length)] := by
  have hpLe := c.hpLe; have hp63 := c.hp63; have hp24_63 := c.hp24_63; have hpBnd := c.hpBnd
  have hp1 : c.prev1 = c.prev.dropLast := by simp [P065Ctx.prev1, h40]
  have hp1_len : c.prev1.length = c.prev.length - 1 := by simp [hp1]
  have hpCap_nz : c.pCap ≠ 0 := by omega
  -- Step load of `c.pBuf` and store of `prev.length - 1` BEFORE introducing any `* 24#64` local hyp.
  prog_enter; prog_pure_n 5; prog_load; prog_pure_n 4; prog_store
  generalize hlastEq : c.pBuf + (BitVec.ofNat 64 c.prev.length - 1#64) * 24#64 = lastPtr
  have hlast_eq : lastPtr = c.pBuf + BitVec.ofNat 64 (24 * (c.prev.length - 1)) := by
    rw [← hlastEq, ofNat64_sub_one (by omega) (by omega), show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]
  clear hlastEq
  have hsplit_last := rustVecU8SliceOwn_split_at m.Block .full c.prev (by omega : c.prev.length - 1 < c.prev.length) c.pBuf (by omega)
  rw [List.drop_eq_nil_of_le (by omega), show c.prev.take (c.prev.length - 1) = c.prev1 by rw [hp1, List.dropLast_eq_take]] at hsplit_last
  dsimp only [RustVecU8SliceOwn] at hsplit_last; rw [AtomSep.sepConj_emp, ← hlast_eq] at hsplit_last
  have hmerge_eq : ptsToUninit (c.pBuf + BitVec.ofNat 64 (24 * c.prev1.length)) (24 * (c.pCap - c.prev1.length)) =
      (ptsToUninit lastPtr 24 ∗ ptsToUninit (c.pBuf + BitVec.ofNat 64 (24 * c.prev.length)) (24 * (c.pCap - c.prev.length))) := by
    rw [hlast_eq, hp1_len, show 24 * (c.pCap - (c.prev.length - 1)) = 24 + 24 * (c.pCap - c.prev.length) by omega,
        ptsToUninit_add (by omega), BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
        ← BitVec.ofNat_add, show 24 * (c.prev.length - 1) + 24 = 24 * c.prev.length by omega]
  clear hlast_eq
  ipm enter; ipm have [hslice1, hlastVec] by Entails.of_eq hsplit_last
  ipm have exists lCap, exists lBuf, [pure hlPure, [hlCap, [hlBuf, [hlLen, hlRest]]]] consuming hlastVec by unpack_vec_u8 m.Block lastPtr c.prev[c.prev.length - 1]
  obtain ⟨_, hlLe, hl63, hlNe, hlBnd⟩ := hlPure; ipm exit
  have hsub_len : BitVec.ofNat 64 c.prev.length - 1#64 = BitVec.ofNat 64 c.prev1.length := by rw [ofNat64_sub_one (by omega) (by omega), hp1_len]
  prog_steps_block
  by_cases hl0 : lCap = 0
  · subst hl0; prog_branch_true by decide
    rw [hsub_len]; refine Entails.trans ?_ (p065_blk4 c)
    dsimp only [P065PrevVec, ProofLib.V4.Val.encodeLE]; simp only [hpCap_nz, ↓reduceIte]; rw [hmerge_eq, ptsToUninit_24_eq]; ipm enter; ipm frame
  · prog_branch_false by simp [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits]; omega
    simp only [hl0, ↓reduceIte]; prog_steps_block
    refine p065_dealloc_step c lBuf lCap c.prev[c.prev.length - 1] hlNe hlLe hlBnd ?_
    ipm enter; ipm frame; ipm intro hheap; ipm exit
    dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD]
    rw [hsub_len]; refine Entails.trans ?_ (p065_blk4 c)
    dsimp only [P065PrevVec, ProofLib.V4.Val.encodeLE]; simp only [hpCap_nz, ↓reduceIte]; rw [hmerge_eq, ptsToUninit_24_eq]; ipm enter; ipm frame

end P065Proofs

/-! ## 5. Top-Level `P065` ProofLib V5 Contract -/

public section

/-- Top-level `0-sorry` ProofLib V5 contract for `P065` `SessionRecord::archive_current_state_inner`. -/
theorem archive_current_state_inner_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (recPtr : BitVec 64) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat)
    (hrec_nz : recPtr ≠ 0#64) (hrec_al : recPtr.toNat % 8 = 0)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr archiveCurrentStateInnerAtom.id) ctx
      (archiveCurrentStateInnerSpec m recPtr prev curr physAvail slotsAvail) := by
  refine abiCallOk_of_wpProgCall_gpr (P := p065Prog) (ext := p065Ext onExit pl ctx m)
    (tp := 0#64) (stackOf := p065StackOf m) (sym := 10) (ccId := 0) (nArgs := 1) (nRets := 1)
    (p065ProgLinked m hpl hsess) rfl
    (by simp only [p065StackOf, archiveCurrentStateInnerSpec, archiveStackNeed, p065SubStack, beq_self_eq_true, ↓reduceIte]; omega)
    (fun xs => (archiveCurrentStateInnerSpec m recPtr prev curr physAvail slotsAvail).pre (gprRegs xs))
    (p065PostFn m recPtr prev curr physAvail slotsAvail) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hxs; rcases xs with _ | ⟨a0, _ | _⟩
  · simp at hxs
  · dsimp only [List.map, archiveCurrentStateInnerSpec, SessionRecordRawOwn]
    refine Entails.trans (AtomSep.sepConj_mono_left _ (affine_elim ctx)) ?_
    rw [AtomSep.emp_sepConj]; prog_inline; intro ab _habPred; rw [p065_midAllocaRes_eq]
    ipm enter as [[pure hpure, [[pure hrec368, [hprevVec, hcurr]], hheap]], [pure hab0_bnd, [hab0, _]]]
    obtain ⟨hx0, hbnd_curr, hpa_in, hsa_in⟩ := hpure; subst a0
    cases curr with
    | none =>
      dsimp only [OptSessionStructureOwn, ptsToU64, vecNoneNicheWord]
      ipm have exists tail336, [pure htPure, [htag, htail336Mem]] from hyp hcurr; ipm exit
      prog_steps_block; prog_branch_true by decide
      prog_steps_block
      change _ ⊢ |==> ((⌜(ab 0).toNat + 400 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 400 ∗ emp) ∗
        matchGprList 1 [.int .w64 0#64] (p065PostFn m recPtr prev none physAvail slotsAvail [recPtr]))
      dsimp only [p065PostFn, archiveCurrentStateInnerSpec, matchGprList, promotePrev, archiveCurrPhys,
        archiveCurrSlots, Option.isSome, SessionRecordRawOwn, OptSessionStructureOwn, ptsToU64, vecNoneNicheWord]
      ipm enter; ipm update intro; ipm frame
      ipm goal split left []; · ipm goal pure; exact hab0_bnd
      ipm goal exists physAvail, slotsAvail; ipm goal split; · exact ⟨by decide, by omega, by omega⟩
      ipm frame; ipm goal split; · exact hrec368
      ipm goal exists tail336; ipm goal split; · exact htPure
      rw [show (recPtr + 0x18#64) + 8#64 = recPtr + 32#64 by bv_omega]; ipm frame!
    | some sd =>
      ipm have [pure _h344, [hli, htail320]] consuming hcurr by Entails.of_eq (sessionStructure_eq_head_tail320 m.Block (recPtr + 0x18#64) .full sd)
      ipm have exists cap, exists bufPtr, [pure hliPure, [hliCap, [hliBuf, [hliLen, hliRest]]]] consuming hli by unpack_vec_u8 m.Block (recPtr + 0x18#64) sd.localIdentityPublic
      obtain ⟨_, hliLe, hli63, hliNe, hliBnd⟩ := hliPure
      have hrel336 := reloc_pair (reloc_ptsTo .full (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)))
        (reloc_sessionTail320 m.Block .full sd) ((recPtr + 0x18#64) + 8#64) (ab 0 + 16#64)
        (by rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]; simp only [List.length_append, AtomSep.length_leBytes64, Nat.reduceAdd]; omega)
      dsimp only at hrel336; simp only [List.length_append, AtomSep.length_leBytes64, Nat.reduceAdd] at hrel336
      rw [show BitVec.ofNat 64 16 = (16#64 : BitVec 64) from rfl, show ((recPtr + 0x18#64) + 8#64) + 16#64 = (recPtr + 0x18#64) + 0x18#64 by bv_omega,
          show (ab 0 + 16#64) + 16#64 = ab 0 + 32#64 by bv_omega] at hrel336
      ipm have hpairSrc consuming [hliBuf, hliLen] by ptsTo_join_at ((recPtr + 0x18#64) + 8#64) ((recPtr + 0x18#64) + 16#64) (leBytes64 bufPtr) (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) (by simp) (by simp)
      ipm have exists tail336, [pure htail336_len, [hsrc336, hrelocBack]] consuming [hpairSrc, htail320] by hrel336
      have hall400_split : ptsToUninit (ab 0) 400 = (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
          ptsToUninit (ab 0 + 16#64) 336 ∗ ptsToUninit (ab 0 + 352#64) 24 ∗ ptsToUninit (ab 0 + 376#64) 24) := by
        rw [show (400 : Nat) = 8 + (8 + (336 + (24 + 24))) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide),
            ptsToUninit_add (by decide), ptsToUninit_add (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ipm have [hab0_pad, [hab8_8, [hab16_336, [hab352, hab376]]]] consuming hab0 by Entails.of_eq hall400_split
      rw [show (recPtr + 0x18#64) + 8#64 = recPtr + 32#64 by bv_omega]; ipm exit
      prog_steps_block; prog_branch_false by simp [ofNat64_add_one_ne_zero hli63]
      prog_steps_block
      refine p065_call1 [ab 0 + 16#64, recPtr + 32#64, 336#64] (memcpy_in_rt .full tail336 hpl hrt) (Nat.zero_le _) ?_
      dsimp only [memcpyUninitSpec, ProofLib.V4.Val.encodeLE]; rw [show (336#64 : BitVec 64).toNat = 336 from rfl]
      ipm enter as [hab8_8, [hliCap, [pers hEmp, [[[[[[[[hprevVec, hheap], hliRest], hsrc336], hrelocBack], hab0_pad], hab16_336], hab352], hab376]]]]
      ipm frame; ipm goal split; · exact ⟨htail336_len, by bv_omega, by bv_omega⟩
      ipm intro pure _mcRet, [hab336Mem, [hsrc336, pure _]]
      ipm have [habPair, htail320'] from hyp hrelocBack with [hyp hab336Mem]
      ipm have [hab16, hab24] consuming habPair by Entails.of_eq (by
        have h := (ptsToU64_pair_eq (ab 0 + 16#64) bufPtr (BitVec.ofNat 64 sd.localIdentityPublic.length)).symm
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h)
      have hpack_li := pack_rustVecU8Src (block := m.Block) (ptr := ab 0 + 8#64) (bufPtr := bufPtr) (dq := .full) (cap := cap) (bs := sd.localIdentityPublic) ⟨by bv_omega, hliLe, hli63, hliNe, hliBnd⟩
      simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at hpack_li
      ipm have hli_ab8 consuming [hab8_8, hab16, hab24, hliRest] by hpack_li
      dsimp only [RustVecVecU8Own, ptsToU64]; simp only [↓reduceIte]
      ipm have exists pCap, exists pBuf, [pure hpPure, [hpCap, [hpBuf, [hpLen, hpRest]]]] from hyp hprevVec
      obtain ⟨hrec24, hpLe, hp63, hp24_63, hpNe, hpAl, hpBnd⟩ := hpPure; ipm exit; prog_steps_block
      let c : P065Ctx (ctx := ctx) m :=
        { codecs, hmemmove, hpl, halloc, hsess, hrt, hm, ab, recPtr, pBuf, prev, sd, tail336, physAvail, slotsAvail,
          cap, pCap, hrec_nz, hrec_al, hrec368, hrec24, hab0_bnd, htail336 := htail336_len, hli63, hpLe, hp63,
          hp24_63, hpNe, hpAl, hpBnd, hbnd_curr, hpa_in, hsa_in }
      have hp_lt63 : prev.length < 2 ^ 63 := by omega
      by_cases h39 : prev.length ≤ 39
      · prog_branch_true by simp [BitVec.ule, ofNat64_toNat (by omega : prev.length < 2 ^ 64), h39]
        have hp1 : c.prev1 = prev := by simp [c, P065Ctx.prev1, show ¬(40 ≤ prev.length) by omega]
        have h4 := p065_blk4 c; dsimp only [P065PrevVec, P065LocalCopy, P065Ctx.baseArgs] at h4; rw [hp1] at h4
        refine Entails.trans ?_ h4; simp only [vecNoneNicheWord]; ipm enter; ipm frame
      · have h40 : 40 ≤ prev.length := by omega
        prog_branch_false by simp [BitVec.ule, ofNat64_toNat (by omega : prev.length < 2 ^ 64)]; omega
        have hpCap_nz : pCap ≠ 0 := by omega
        refine Entails.trans ?_ (p065_blk2_drop c h40)
        dsimp only [P065LocalCopy]; simp only [hpCap_nz, ↓reduceIte, vecNoneNicheWord]; ipm enter; ipm frame!
  · simp at hxs

end

end LibsignalBinary.Proofs.Protocol.SessionRecord2c
