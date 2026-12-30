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
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord4a -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import ProofLib.Arm64.IPM.Arm64
import VerifiedLibraries.MuslRust
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoV5RecPrevIterNextDecomp
import LibsignalBinary.Specifications.LibsignalSignalMessage
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMerge1a
import LibsignalBinary.Proofs.Protocol.SessionMerge1
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.SessionMerge3a
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import LibsignalBinary.Proofs.Protocol.SessionRecord2c
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `PreviousSessionStates::next` ProofLib V5 Contract (`P063`, `Protocol.SessionRecord4`)

Proves `previous_session_states_next_atom_ok` (`P063`) via ProofLib V5 Tier-0 `MidProg`
(`GeneratedLean.VDec.ProtoV5RecPrevIterNextDecomp`) over
`SessionMerge1a.decodeSessionStructureAt 100` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.SessionRecord4

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk AbiSpec Dfrac MachineRegs SepProp SepPersistent Entails emp
  ptsTo ptsToU8 ptsToU64 ptsToUninit CodeAtomLoaded RODataAtomLoaded
  ptsTo_nil ptsTo_append ptsToUninit_add)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (CallSig FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (AllocaId CallConv CallConvId SymId Val wpBlockTerm wpOps)
open ProofLib.Arm64.V4 (Arm64EnvCtx Arm64Loc FrameChunksAbLayout aapcs64CallConv callConvToCallSig?)
open ProofLib.Arm64.V4.Bridges (callConvToCallSig?_aapcs64C mkV4GprSpec)
open ProofLib.Core.V5 (MidFn MidProg midAllocaRes progArch wpProgCall)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked aapcs64GprVals arm64ProgLinked_empty
  abiCallOk_of_wpProgCall_gpr fnSpecAt_of_abiCallOk_gpr
  wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr1 wpProgOps_call_ext_gpr2)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalProtoCodec (decodeVarint decodeKey)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx
  ProtocolSessionCoreCtx ProtocolMergedRoCtx ro_alias_cst16_off4e0
  decodeVarintSlowSym decodeErrorFromKindSym)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolFmtAndErrRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord speTagBaseWord
  RustVecU8Own RustVecU8SliceOwn ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (SliceRefOwn prostDecodeErrorFromCallSpec
  decodeVarintSlowCallSpec)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (decodeVarintSliceAtom ProstBufCursorOwn
  ProstDecodeErr0Own decodeVarintSliceSpec)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureAtom dropGlueDecodeErrorAtom
  dropGlueSessionStructureSpec dropGlueDecodeErrorBoxSpec
  drop_glue_session_structure_atom_ok drop_glue_decode_error_box_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (ofNat64_add_one_ne_zero memcpy_in_rt)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP emptySessionData
  decodeSubmessageLoop mergeSessionStructureField decodeSessionStructureAt
  varintErrPhys varintErrSlots ssMergeFieldPhys ssMergeFieldSlots
  submessageLoopPhys submessageLoopSlots)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (ProstDecodeErrLeOwn ssMaxVecLen
  mergeSessionStructureField_some_drop drop_chain decodeVarint_fast1 prostDecodeErrLe_of_err0
  prostDecodeErrLe_to_box4 prostDecodeErrLe_peek_nz prostKindNonOwning_of_word)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ofNat64_eq_zero_iff prostDecodeErrLe_of_inner0
  decodeKey_none_of_hi32 decodeKey_none_of_wt_ge6 decodeKey_none_of_tag0 decodeKey_some_of_valid)
open LibsignalBinary.Proofs.Protocol.SessionMerge3a (decodeVarint_len_drop)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (proto_cap_lt64 subDecodeVarintSliceSpec
  subDecodeVarintSlowSpec sub_decode_varint_slice_ok sub_decode_varint_slow_ok)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (ptsTo_sub_cons_u8 ptsTo_sub_last_u8
  ptsTo_split_at_drop fast1_cursor_advance_u64 slice_varint_cursor_advance_u64
  ptsTo_pair64_split decodeKey_none_of_varint_none)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (prevSessionStatesNextAtom
  sessionStructureMergeFieldAtom prevSessionDecodePhys prevSessionDecodeSlots
  ProtocolSessionRecordCodecs sessionStructureMergeFieldSpec)
open LibsignalBinary.Proofs.Protocol.SessionRecord2c (reloc_sessionTail320
  sessionStructure_eq_head_tail320)
open LibsignalBinary.Proofs.Protocol.SessionRecord4a (prevIterNoneWord PrevIterNextOutOwn
  prevNextPhys prevNextSlots PrevNextBounded prevNextSubStack prevNextStackNeed
  prevNextSubStack_bounds previousSessionStatesNextSpec cst16_off4e0_extract cst16_off4e0_le128
  lanon_169_extract lanon_169_len lanon_169_bound pack_empty_session_structure)
open LibsignalBinary.Generated.Protocol (cst16_off4e0Atom cst16_off4e0AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_169AtomId)
open GeneratedLean.VDec.ProtoV5RecPrevIterNextDecomp (protoRecPrevIterNext_ccTable
  protoRecPrevIterNext_hints protoRecPrevIterNext_l2 protoRecPrevIterNext_lowerSoundWith)

/-! ## 1. ProofLib V5 Program Linking, Call Adapters, & Memory Helpers -/

private def p063EntrySym : SymId := 10

private def p063SymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr cst16_off4e0AtomId
  | 1 => pl.atomAddr decodeVarintSliceAtom.id
  | 2 => pl.atomAddr sessionStructureMergeFieldAtom.id
  | 3 => pl.symAddr decodeVarintSlowSym
  | 4 => pl.symAddr "memcpy"
  | 5 => pl.symAddr decodeErrorFromKindSym
  | 6 => pl.atomAddr dropGlueSessionStructureAtom.id
  | 7 => pl.atomAddr dropGlueDecodeErrorAtom.id
  | 8 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169AtomId
  | 9 => pl.symAddr "_RNvCs4UbzI4zCyis_5bytes13panic_advance"
  | 10 => pl.atomAddr prevSessionStatesNextAtom.id
  | _ => 0#64

private def p063StackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : SymId → Nat
  | 10 => prevNextStackNeed m
  | _ => prevNextSubStack m

private def p063MidFn : MidFn :=
  { fn := protoRecPrevIterNext_l2, cc := 0,
    abPred := FrameChunksAbLayout protoRecPrevIterNext_hints.frameSize protoRecPrevIterNext_hints.chunks }

private theorem p063_l2_allocas : protoRecPrevIterNext_l2.allocas = [{ size := 688, align := 16 }] :=
  (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2

private def p063Prog : MidProg := MidProg.add MidProg.empty p063EntrySym p063MidFn

private def p063Ext (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl) : Arm64EnvCtx where
  symAddr := p063SymAddr pl
  calls s cId sp := ∀ (c : CallConv Arm64Loc) (sig : CallSig),
    protoRecPrevIterNext_ccTable.lookup cId = some c →
    callConvToCallSig? c (p063StackOf m s) .sysv = some sig →
    ctx ⊢ FnSpecAt onExit (p063SymAddr pl s) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig sp)
  callsInd _ _ _ := False
  callConvs := protoRecPrevIterNext_ccTable

private def gprRegs : List (BitVec 64) → MachineRegs
  | [a0] => { (default : MachineRegs) with x0 := a0 }
  | [a0, a1] => { (default : MachineRegs) with x0 := a0, x1 := a1 }
  | [a0, a1, a2] => { (default : MachineRegs) with x0 := a0, x1 := a1, x2 := a2 }
  | [a0, a1, a2, a3] => { (default : MachineRegs) with x0 := a0, x1 := a1, x2 := a2, x3 := a3 }
  | [a0, a1, a2, a3, a4] => { (default : MachineRegs) with x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 }
  | _ => default

private theorem p063Linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hCode : ctx ⊢ CodeAtomLoaded prevSessionStatesNextAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded prevSessionStatesNextAtom pl) :
    Arm64ProgLinked onExit ctx p063Prog (p063Ext onExit pl ctx m) (p063StackOf m) .sysv := by
  have hExt : Arm64ExtSound onExit ctx (p063Ext onExit pl ctx m) (p063StackOf m) .sysv :=
    fun _ _ c sig _ hCall hLk hSig => hCall c sig hLk hSig
  exact (arm64ProgLinked_empty hExt).add rfl fun envCtx hSym _ _ hEnv =>
    protoRecPrevIterNext_lowerSoundWith onExit pl ctx envCtx
      (prevNextSubStack m) (fun _ => prevNextSubStack m) hCode hVen (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig spec hMem hLk hSig hCall => by
        have hgo : ∀ (s : SymId) (cId : CallConvId), p063StackOf m s = prevNextSubStack m →
            protoRecPrevIterNext_ccTable.lookup cId = some calleeCc →
            callConvToCallSig? calleeCc (prevNextSubStack m) .sysv = some sig → envCtx.calls s cId spec →
            ctx ⊢ FnSpecAt onExit (p063SymAddr pl s) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig spec) :=
          fun s cId hs hL hS hC => hEnv s cId calleeCc sig spec hL (hs ▸ hS) hC
        simp only [protoRecPrevIterNext_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨rfl, by simp only [LinkPlacement.resolveTarget_atom_zero, LinkPlacement.resolveTarget_sym_zero]; exact hgo _ _ rfl hLk hSig hCall⟩)
      (fun desc hMem => by simp only [protoRecPrevIterNext_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem; rcases hMem with rfl; rw [hSym]; simp [p063Ext, p063SymAddr])
      (fun desc hMem => by simp only [protoRecPrevIterNext_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem; rcases hMem with rfl; rw [hSym]; simp [p063Ext, p063SymAddr])

private abbrev p063OnExit (onExit : ProcessOutcome → Prop) :
    AsmCore.Process.ProcessOutcome → List (AsmCore.Effect ProofLib.Arm64.V4.arm64V4Arch.DivW) → Prop :=
  fun o _ => onExit o

section P063Calls
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}

private theorem p063Ext_call_abi {s : SymId} {ccId : CallConvId} {nArgs nRets : Nat}
    (abiSpec : AbiSpec) (hCc : protoRecPrevIterNext_ccTable.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hStack : abiSpec.stackNeed ≤ p063StackOf m s) (hOk : AbiCallOk onExit (p063SymAddr pl s) ctx abiSpec .sysv)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre (gprRegs (aapcs64GprVals nArgs rb)) ⊢ abiSpec.pre rb := by intro _; exact Entails.refl _)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢
      abiSpec.post (gprRegs (aapcs64GprVals nArgs rb)) (gprRegs (aapcs64GprVals nRets rb')) := by intro _ _; exact Entails.refl _)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    (p063Ext onExit pl ctx m).calls s ccId
      (mkV4GprSpec ccId nArgs nRets (fun xs => abiSpec.pre (gprRegs xs)) (fun xs rs => abiSpec.post (gprRegs xs) (gprRegs rs))) := by
  intro c sig hLk hSig; rw [hCc] at hLk; cases hLk
  rw [callConvToCallSig?_aapcs64C nArgs nRets (p063StackOf m s) .sysv hA hR] at hSig; cases hSig
  exact fnSpecAt_of_abiCallOk_gpr hStack hPre hPost hOk hA hR

variable {ab : AllocaId → BitVec 64} {rest : List ProofLib.V4.Op} {env : List Val}
  {k : List Val → SepProp} {argVars : List ProofLib.V4.VarId}

private theorem p063_call_gpr0 (sym : SymId) (ccId : CallConvId) (nArgs : Nat) (abiSpec : AbiSpec)
    (xs : List (BitVec 64)) (hStack : abiSpec.stackNeed ≤ p063StackOf m sym)
    (hOk : AbiCallOk onExit (p063SymAddr pl sym) ctx abiSpec .sysv)
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64))
    (hNone : p063Prog.fns sym = none := by rfl) (hLen : xs.length = nArgs := by rfl) (hA : nArgs ≤ 8 := by omega)
    (hCc : protoRecPrevIterNext_ccTable.lookup ccId = some (aapcs64CallConv nArgs 0 0 0 false) := by rfl)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre (gprRegs (aapcs64GprVals nArgs rb)) ⊢ abiSpec.pre rb := by intro _; exact Entails.refl _)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢
      abiSpec.post (gprRegs (aapcs64GprVals nArgs rb)) (gprRegs (aapcs64GprVals 0 rb')) := by intro _ _; exact Entails.refl _) :
    (abiSpec.pre (gprRegs xs) ∗ (abiSpec.post (gprRegs xs) (gprRegs []) -∗
        wpOps (progArch ProofLib.Arm64.V4.arm64V4Arch .erased p063Prog (p063Ext onExit pl ctx m) { tlsBase := 0#64 } (p063OnExit onExit))
          .erased (p063Ext onExit pl ctx m) { tlsBase := 0#64 } ab (p063OnExit onExit) rest env k)) ⊢
      wpOps (progArch ProofLib.Arm64.V4.arm64V4Arch .erased p063Prog (p063Ext onExit pl ctx m) { tlsBase := 0#64 } (p063OnExit onExit))
        .erased (p063Ext onExit pl ctx m) { tlsBase := 0#64 } ab (p063OnExit onExit) (.call sym ccId argVars :: rest) env k := by
  refine wpProgOps_call_ext_gpr0 hNone (p063Ext_call_abi abiSpec hCc hStack hOk hPre hPost hA (by omega)) hArgs hLen (Entails.refl _) ?_
  ipm enter as [hpost, hwand]; ipm have hwp from hyp hwand with [hyp hpost]; ipm goal exact hwp

private theorem p063_call_gpr1 (sym : SymId) (ccId : CallConvId) (nArgs : Nat) (abiSpec : AbiSpec)
    (xs : List (BitVec 64)) (hStack : abiSpec.stackNeed ≤ p063StackOf m sym)
    (hOk : AbiCallOk onExit (p063SymAddr pl sym) ctx abiSpec .sysv)
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64))
    (hNone : p063Prog.fns sym = none := by rfl) (hLen : xs.length = nArgs := by rfl) (hA : nArgs ≤ 8 := by omega)
    (hCc : protoRecPrevIterNext_ccTable.lookup ccId = some (aapcs64CallConv nArgs 1 0 0 false) := by rfl)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre (gprRegs (aapcs64GprVals nArgs rb)) ⊢ abiSpec.pre rb := by intro _; exact Entails.refl _)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢
      abiSpec.post (gprRegs (aapcs64GprVals nArgs rb)) (gprRegs (aapcs64GprVals 1 rb')) := by intro _ _; exact Entails.refl _) :
    (abiSpec.pre (gprRegs xs) ∗ (∀ₛ r0 : BitVec 64, abiSpec.post (gprRegs xs) (gprRegs [r0]) -∗
        wpOps (progArch ProofLib.Arm64.V4.arm64V4Arch .erased p063Prog (p063Ext onExit pl ctx m) { tlsBase := 0#64 } (p063OnExit onExit))
          .erased (p063Ext onExit pl ctx m) { tlsBase := 0#64 } ab (p063OnExit onExit) rest (.int .w64 r0 :: env) k)) ⊢
      wpOps (progArch ProofLib.Arm64.V4.arm64V4Arch .erased p063Prog (p063Ext onExit pl ctx m) { tlsBase := 0#64 } (p063OnExit onExit))
        .erased (p063Ext onExit pl ctx m) { tlsBase := 0#64 } ab (p063OnExit onExit) (.call sym ccId argVars :: rest) env k := by
  refine wpProgOps_call_ext_gpr1 hNone (p063Ext_call_abi abiSpec hCc hStack hOk hPre hPost hA (by omega)) hArgs hLen (Entails.refl _) fun r0 => ?_
  ipm enter as [hpost, hwand]; ipm have hwp from hyp hwand with [val r0, hyp hpost]; ipm goal exact hwp

private theorem p063_call_gpr2 (sym : SymId) (ccId : CallConvId) (nArgs : Nat) (abiSpec : AbiSpec)
    (xs : List (BitVec 64)) (hStack : abiSpec.stackNeed ≤ p063StackOf m sym)
    (hOk : AbiCallOk onExit (p063SymAddr pl sym) ctx abiSpec .sysv)
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64))
    (hNone : p063Prog.fns sym = none := by rfl) (hLen : xs.length = nArgs := by rfl) (hA : nArgs ≤ 8 := by omega)
    (hCc : protoRecPrevIterNext_ccTable.lookup ccId = some (aapcs64CallConv nArgs 2 0 0 false) := by rfl)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre (gprRegs (aapcs64GprVals nArgs rb)) ⊢ abiSpec.pre rb := by intro _; exact Entails.refl _)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢
      abiSpec.post (gprRegs (aapcs64GprVals nArgs rb)) (gprRegs (aapcs64GprVals 2 rb')) := by intro _ _; exact Entails.refl _) :
    (abiSpec.pre (gprRegs xs) ∗ (∀ₛ r0 : BitVec 64, ∀ₛ r1 : BitVec 64, abiSpec.post (gprRegs xs) (gprRegs [r0, r1]) -∗
        wpOps (progArch ProofLib.Arm64.V4.arm64V4Arch .erased p063Prog (p063Ext onExit pl ctx m) { tlsBase := 0#64 } (p063OnExit onExit))
          .erased (p063Ext onExit pl ctx m) { tlsBase := 0#64 } ab (p063OnExit onExit) rest (.int .w64 r1 :: .int .w64 r0 :: env) k)) ⊢
      wpOps (progArch ProofLib.Arm64.V4.arm64V4Arch .erased p063Prog (p063Ext onExit pl ctx m) { tlsBase := 0#64 } (p063OnExit onExit))
        .erased (p063Ext onExit pl ctx m) { tlsBase := 0#64 } ab (p063OnExit onExit) (.call sym ccId argVars :: rest) env k := by
  refine wpProgOps_call_ext_gpr2 hNone (p063Ext_call_abi abiSpec hCc hStack hOk hPre hPost hA (by omega)) hArgs hLen (Entails.refl _) fun r0 r1 => ?_
  ipm enter as [hpost, hwand]; ipm have hwp from hyp hwand with [val r0, val r1, hyp hpost]; ipm goal exact hwp

end P063Calls

private abbrev uSegs (a : BitVec 64) : List (Nat × Nat) → SepProp
  | [] => emp
  | [(0, n)] => ptsToUninit a n
  | [(o, n)] => ptsToUninit (a + BitVec.ofNat 64 o) n
  | [(0, n1), (o2, n2)] => ptsToUninit a n1 ∗ ptsToUninit (a + BitVec.ofNat 64 o2) n2
  | [(o1, n1), (o2, n2)] => ptsToUninit (a + BitVec.ofNat 64 o1) n1 ∗ ptsToUninit (a + BitVec.ofNat 64 o2) n2
  | (0, n) :: rs => ptsToUninit a n ∗ uSegs a rs
  | (o, n) :: rs => ptsToUninit (a + BitVec.ofNat 64 o) n ∗ uSegs a rs

private def uSegsOk : Nat → Nat → List (Nat × Nat) → Bool
  | o, t, [(o', n)] => o == o' && n == t
  | o, t, (o', n) :: rs => o == o' && 0 < n && n ≤ t && uSegsOk (o + n) (t - n) rs
  | _, _, [] => false

private theorem uSegs_eq (a : BitVec 64) : ∀ (o t : Nat) (segs : List (Nat × Nat)),
    uSegsOk o t segs = true → t ≤ 2 ^ 64 →
    ptsToUninit (if o = 0 then a else a + BitVec.ofNat 64 o) t = uSegs a segs
  | _, _, [], h, _ => by simp [uSegsOk] at h
  | o, t, [(o', n)], h, _ => by
    simp only [uSegsOk, Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl⟩
    cases o <;> simp only [↓reduceIte, Nat.add_one_ne_zero] <;> rfl
  | o, t, (o', n) :: r :: rs, h, ht => by
    simp only [uSegsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨rfl, hpos⟩, hle⟩, hrec⟩
    have ih := uSegs_eq a (o + n) (t - n) (r :: rs) hrec (by omega)
    have hsplit := ptsToUninit_add (addr := if o = 0 then a else a + BitVec.ofNat 64 o) (m := n) (n := t - n) (by omega)
    rw [Nat.add_sub_of_le hle] at hsplit
    have haddr : (if o = 0 then a else a + BitVec.ofNat 64 o) + BitVec.ofNat 64 n =
        if o + n = 0 then a else a + BitVec.ofNat 64 (o + n) := by split <;> split <;> bv_omega
    rw [hsplit, haddr, ih]
    cases rs with
    | nil =>
      rcases r with ⟨o2, n2⟩; simp only [uSegsOk, Bool.and_eq_true, beq_iff_eq] at hrec; rcases hrec with ⟨ho2, _⟩
      cases o <;> cases o2 <;> first | omega | rfl
    | cons _ _ => cases o <;> rfl

private theorem uSplit0 (a : BitVec 64) (t : Nat) (segs : List (Nat × Nat))
    (hok : uSegsOk 0 t segs = true := by decide +kernel) (ht : t ≤ 2 ^ 64 := by decide +kernel) :
    ptsToUninit a t ⊢ uSegs a segs :=
  Entails.of_eq (by simpa only [↓reduceIte] using uSegs_eq a 0 t segs hok ht)

private theorem uJoin0 (a : BitVec 64) (t : Nat) (segs : List (Nat × Nat))
    (hok : uSegsOk 0 t segs = true := by decide +kernel) (ht : t ≤ 2 ^ 64 := by decide +kernel) :
    uSegs a segs ⊢ ptsToUninit a t :=
  Entails.of_eq (by simpa only [↓reduceIte] using (uSegs_eq a 0 t segs hok ht).symm)

private theorem uSplitAt (a : BitVec 64) (o t : Nat) (segs : List (Nat × Nat))
    (ho : o ≠ 0 := by decide +kernel) (hok : uSegsOk o t segs = true := by decide +kernel)
    (ht : t ≤ 2 ^ 64 := by decide +kernel) :
    ptsToUninit (a + BitVec.ofNat 64 o) t ⊢ uSegs a segs := by
  have h := uSegs_eq a o t segs hok ht; simp only [ho, ↓reduceIte] at h; exact Entails.of_eq h

private theorem p063_u336_rejoin (a : BitVec 64) :
    (ptsToUninit (a + 336#64) 24 ∗ ptsToUninit (a + 360#64) 320) ⊢
      (ptsToUninit (a + 336#64) 320 ∗ ptsToUninit (a + 656#64) 24) :=
  Entails.of_eq ((uSegs_eq a 336 344 [(336, 24), (360, 320)] (by decide +kernel) (by decide +kernel)).symm.trans
    (uSegs_eq a 336 344 [(336, 320), (656, 24)] (by decide +kernel) (by decide +kernel)))

private theorem p063_forget_ptsTo {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n) : ptsTo a .full bs ⊢ |==> ptsToUninit a n := by
  subst hlen; exact AtomSep.IPM.ptsTo_to_uninit a bs

private theorem p063_forget_u64 (a w : BitVec 64) :
    ptsTo a .full (leBytes64 w) ⊢ |==> ptsToUninit a 8 :=
  p063_forget_ptsTo (AtomSep.Pure.leBytes64_length w)

private theorem p063_forget_u64_pair (a w0 w1 : BitVec 64) :
    (ptsTo a .full (leBytes64 w0) ∗ ptsTo (a + 8#64) .full (leBytes64 w1)) ⊢ |==> ptsToUninit a 16 := by
  ipm enter as [h0, h1]
  ipm update u0 consuming h0 by p063_forget_u64 a w0
  ipm update u1 consuming h1 by p063_forget_u64 (a + 8#64) w1
  ipm update intro; ipm have u := combine [u0, u1]; ipm goal exact u

private theorem p063_forget_vec_hdr (a w0 w1 w2 : BitVec 64) :
    (ptsTo a .full (leBytes64 w0) ∗ ptsTo (a + 8#64) .full (leBytes64 w1) ∗
      ptsTo (a + 16#64) .full (leBytes64 w2)) ⊢ |==> ptsToUninit a 24 := by
  ipm enter as [h0, h1, h2]
  ipm update u0 consuming h0 by p063_forget_u64 a w0
  ipm update u1 consuming h1 by p063_forget_u64 (a + 8#64) w1
  ipm update u2 consuming h2 by p063_forget_u64 (a + 16#64) w2
  ipm update intro; ipm have u consuming [u0, u1, u2] by uJoin0 a 24 [(0, 8), (8, 8), (16, 8)]; ipm goal exact u

private theorem p063_forget_cursor_all (bp sp dPtr : BitVec 64) (bs : List (BitVec 8)) :
    ProstBufCursorOwn bp sp dPtr bs ⊢ |==> (ptsToUninit bp 8 ∗ ptsToUninit sp 16) := by
  dsimp only [ProstBufCursorOwn, ptsToU64]; ipm enter as [pure _, hbp, hs0, hs1]
  ipm update ubp consuming hbp by p063_forget_u64 bp sp
  ipm update usp consuming [hs0, hs1] by p063_forget_u64_pair sp dPtr (BitVec.ofNat 64 bs.length)
  ipm update intro; ipm frame

private theorem p063_forget_res24 (a w0 w1 : BitVec 64) (bs2 : List (BitVec 8)) (hbs2 : bs2.length = 8) :
    (ptsTo a .full (leBytes64 w0) ∗ ptsTo (a + 8#64) .full (leBytes64 w1) ∗
      ptsTo (a + 16#64) .full bs2 ∗ ptsToUninit (a + 24#64) 296) ⊢ |==> ptsToUninit a 320 := by
  ipm enter as [h0, h1, h2, hrest]
  ipm update u0 consuming h0 by p063_forget_u64 a w0
  ipm update u1 consuming h1 by p063_forget_u64 (a + 8#64) w1
  ipm update u2 consuming h2 by p063_forget_ptsTo hbs2
  ipm update intro; ipm have u consuming [u0, u1, u2, hrest] by uJoin0 a 320 [(0, 8), (8, 8), (16, 8), (24, 296)]; ipm goal exact u

private theorem p063_ptsTo_join_u64 (a w : BitVec 64) (tail : List (BitVec 8))
    (hlen : 8 + tail.length ≤ 2 ^ 64) :
    (ptsTo a .full (leBytes64 w) ∗ ptsTo (a + 8#64) .full tail) =
      ptsTo a .full (leBytes64 w ++ tail) := by
  rw [ptsTo_append (by rw [AtomSep.Pure.leBytes64_length]; exact hlen),
      AtomSep.Pure.leBytes64_length]

private theorem extract_vec_slice_ptsTo {block : BitVec 64 → Nat → SepProp}
    (rawBuf : BitVec 64) (dq : Dfrac) (eCap : Nat) (raw : List (BitVec 8))
    (hle : raw.length ≤ eCap) :
    (if eCap = 0 then emp
     else ptsTo rawBuf dq raw ∗
       (if dq = .full then ptsToUninit (rawBuf + BitVec.ofNat 64 raw.length) (eCap - raw.length) ∗
          block rawBuf eCap else emp)) =
    (ptsTo rawBuf dq raw ∗
      if eCap = 0 then emp
      else if dq = .full then ptsToUninit (rawBuf + BitVec.ofNat 64 raw.length) (eCap - raw.length) ∗
        block rawBuf eCap else emp) := by
  by_cases h0 : eCap = 0
  · subst h0; have hr : raw = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hr; simp only [↓reduceIte, ptsTo_nil, AtomSep.emp_sepConj]
  · simp only [h0, ↓reduceIte]

private structure P063Ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) where
  codecs : ProtocolSessionRecordCodecs onExit pl ctx m
  hpl : ProtocolPlacementCore pl
  halloc : ctx ⊢ ProtocolAllocDropCtx pl
  hro169 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl
  hm : ctx ⊢ m.Ctx
  ab : AllocaId → BitVec 64
  kPost : List Val → SepProp
  outPtr : BitVec 64
  hout344 : outPtr.toNat + 344 ≤ 2 ^ 64
  hab0 : (ab 0).toNat + 688 ≤ 2 ^ 64
  h169_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169AtomId ≠ 0#64

private structure P063LoopCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (c : P063Ctx (ctx := ctx) m) where
  rawBuf : BitVec 64
  dqSlice : Dfrac
  raw : List (BitVec 8)
  physOut : Nat
  slotsOut : Nat
  R : SepProp
  hraw_bd : rawBuf.toNat + raw.length ≤ 2 ^ 64
  hraw_cap : raw.length ≤ PROTO_LEN_CAP
  hret : ∀ (retV : BitVec 64) (pa sa : Nat), physOut ≤ pa → slotsOut ≤ sa →
    PrevIterNextOutOwn m.Block c.outPtr (some (decodeSessionStructureAt 100 raw)) ∗
      ptsTo rawBuf dqSlice raw ∗ m.Heap pa sa ∗ ptsToUninit (c.ab 0) 688 ∗ R ⊢
      |==> (midAllocaRes ProofLib.Arm64.V4.arm64V4Arch.logic protoRecPrevIterNext_l2.allocas c.ab ∗
        c.kPost [.int .w64 retV])

section P063Proofs
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (c : P063Ctx (ctx := ctx) m)

private abbrev P063Ctx.post (rets : List Val) : SepProp :=
  |==> (midAllocaRes ProofLib.Arm64.V4.arm64V4Arch.logic protoRecPrevIterNext_l2.allocas c.ab ∗ c.kPost rets)

private abbrev P063Ctx.wp (blk : Nat) (args : List Val) : SepProp :=
  wpBlockTerm (progArch ProofLib.Arm64.V4.arm64V4Arch .erased p063Prog (p063Ext onExit pl ctx m) { tlsBase := 0#64 } (p063OnExit onExit))
    .erased (p063Ext onExit pl ctx m) { tlsBase := 0#64 } protoRecPrevIterNext_l2 c.ab c.post c.post (p063OnExit onExit) blk args

private abbrev P063Ctx.cur (rawBuf : BitVec 64) (raw cur : List (BitVec 8)) : SepProp :=
  ProstBufCursorOwn (c.ab 0 + 680#64) (c.ab 0 + 320#64) (rawBuf + BitVec.ofNat 64 (raw.length - cur.length)) cur

private abbrev P063Ctx.loopState (l : P063LoopCtx c) (sd : ProtoSessionData) (cur : List (BitVec 8)) (pa sa : Nat) : SepProp :=
  □ ctx ∗ (ptsToUninit c.outPtr 344 ∗ ptsToUninit (c.ab 0) 320 ∗ SessionStructureOwn m.Block (c.ab 0 + 336#64) .full sd ∗
    c.cur l.rawBuf l.raw cur ∗ ptsTo l.rawBuf l.dqSlice l.raw ∗ m.Heap pa sa ∗ l.R)

private abbrev P063LoopInv (l : P063LoopCtx c) (fuel : Nat) (sd : ProtoSessionData) (cur : List (BitVec 8)) (pa sa : Nat) : Prop :=
  cur.length < fuel ∧ cur.length ≤ l.raw.length ∧ cur = l.raw.drop (l.raw.length - cur.length) ∧
  ssMaxVecLen sd + cur.length ≤ PROTO_LEN_CAP ∧
  submessageLoopPhys (mergeSessionStructureField 100) (ssMergeFieldPhys 100) 0 fuel sd cur ≤ pa ∧
  submessageLoopSlots (mergeSessionStructureField 100) (ssMergeFieldSlots 100) 0 fuel sd cur ≤ sa ∧
  l.physOut ≤ pa - submessageLoopPhys (mergeSessionStructureField 100) (ssMergeFieldPhys 100) 0 fuel sd cur ∧
  l.slotsOut ≤ sa - submessageLoopSlots (mergeSessionStructureField 100) (ssMergeFieldSlots 100) 0 fuel sd cur ∧
  (decodeSubmessageLoop (mergeSessionStructureField 100) 0 fuel sd cur).map Prod.fst = decodeSessionStructureAt 100 l.raw

private theorem p063_pack_cur {rawBuf : BitVec 64} {raw cur : List (BitVec 8)}
    (hcur_le : cur.length ≤ raw.length) (hraw_bd : rawBuf.toNat + raw.length ≤ 2 ^ 64) :
    (ptsTo (c.ab 0 + 680#64) .full (leBytes64 (c.ab 0 + 320#64)) ∗
     ptsTo (c.ab 0 + 320#64) .full (leBytes64 (rawBuf + BitVec.ofNat 64 (raw.length - cur.length))) ∗
     ptsTo (c.ab 0 + 328#64) .full (leBytes64 (BitVec.ofNat 64 cur.length))) ⊢ c.cur rawBuf raw cur := by
  dsimp only [P063Ctx.cur, ProstBufCursorOwn, ptsToU64]
  rw [show (c.ab 0 + 320#64) + 8#64 = c.ab 0 + 328#64 by bv_omega]; ipm enter as [a, b, d]
  ipm goal split; · exact ⟨by have := c.hab0; bv_omega, by have := c.hab0; bv_omega, by bv_omega⟩
  ipm frame

set_option hygiene false in
local macro "p063_memcpy" bs:ident hlen:term:max dst:term:max src:term:max
    hdst:tactic hsrc:tactic hd:ident hs:ident hdo:ident : tactic => `(tactic| (
  (ipm goal apply by p063_call_gpr1 4 4 3 (memcpyUninitSpec .full $bs) [$dst, $src, 320#64]
    (Nat.zero_le _) (memcpy_in_rt .full $bs c.hpl c.hrt)) <;> try rfl
  dsimp only [memcpyUninitSpec, gprRegs]; ipm goal split left [$hd, $hs]
  · ipm goal split
    · exact ⟨by change ($bs).length = _; exact $hlen, by $hdst:tactic, by $hsrc:tactic⟩
    change AtomSep.IPM.EnvsEntails _ _ (ptsToUninit $dst _ ∗ ptsTo $src .full $bs); ipm frame
  ipm intro pure mcRet, [$hdo:ident, $hs:ident, pure _hmc]))

set_option hygiene false in
local macro "p063_reloc_tail" src:term:max dst:term:max hdst:tactic hsrc:tactic
    htailIn:ident hd:ident htailOut:ipmPat huSrc:ipmPat hterm:tactic : tactic => `(tactic| (
  ipm have exists rawT, [pure hrawT, hrawSrc, hrawBack] consuming $htailIn
    by reloc_sessionTail320 m.Block .full sd $src $dst (by $hdst:tactic)
  p063_memcpy rawT hrawT $dst $src $hdst $hsrc $hd hrawSrc hdstMem
  ipm have $htailOut from hyp hrawBack with [hyp hdstMem]; $hterm
  ipm update $huSrc consuming hrawSrc by p063_forget_ptsTo hrawT))

set_option hygiene false in
local macro "p063_key_err" tag:num : tactic => `(tactic| (
  simp only [decodeSubmessageLoop, submessageLoopPhys, submessageLoopSlots, hnle, ↓reduceIte,
    hdk_n, Option.map_none] at hpa_in hsa_in hpa_out hsa_out hres_eq
  ipm update [hab680, hab320] consuming hcur by
    p063_forget_cursor_all (c.ab 0 + 680#64) (c.ab 0 + 320#64) (l.rawBuf + BitVec.ofNat 64 (l.raw.length - bs1.length)) bs1
  ipm goal apply by p063_err_kind_b24 c _ $tag sd paCur saCur (ptsTo l.rawBuf l.dqSlice l.raw ∗ l.R)
    (by decide +kernel) (by decide +kernel) (by unfold varintErrPhys at hpa_in; omega) (by unfold varintErrSlots at hsa_in; omega) fun rv => by
      rw [hres_eq]; ipm enter as [ho, hh, ha, hr, hR]
      ipm goal apply by l.hret rv (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72)
        (by unfold varintErrPhys at hpa_out; omega) (by unfold varintErrSlots at hsa_out; omega); ipm frame))

/-! ## 2. Error Cleanup (`B25..B27`, `B24`) & EOF Return (`B19..B20, B27`) -/

private theorem p063_err_drop_b25 (errPtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat) (R : SepProp)
    (hret : ∀ retV, PrevIterNextOutOwn m.Block c.outPtr (some none) ∗ m.Heap pa sa ∗ ptsToUninit (c.ab 0) 688 ∗ R ⊢ c.post [.int .w64 retV]) :
    (□ ctx ∗ (ptsToUninit c.outPtr 344 ∗ ptsToUninit (c.ab 0) 320 ∗ ptsToUninit (c.ab 0 + 320#64) 16 ∗
      SessionStructureOwn m.Block (c.ab 0 + 336#64) .full sd ∗ ptsToUninit (c.ab 0 + 680#64) 8 ∗
      ProstDecodeErrLeOwn m.Block 3 errPtr ∗ m.Heap pa sa ∗ R)) ⊢
    c.wp 25 [.int .w64 errPtr, .int .w64 c.outPtr] := by
  dsimp only [P063Ctx.wp]; have hbds := prevNextSubStack_bounds m
  ipm enter as [pers hctx, hout, hab0, hab320, hsd, hab680, herr, hheap, hR]
  v5_ipm_do prog_steps_block
  ipm goal apply by p063_call_gpr0 6 6 1
    (dropGlueSessionStructureSpec m.Heap m.Block (c.ab 0 + 336#64) sd pa sa m.freeStackNeed) [c.ab 0 + 336#64]
    (by dsimp only [dropGlueSessionStructureSpec, p063StackOf]; exact hbds.2.2.2.1)
    (drop_glue_session_structure_atom_ok m (c.ab 0 + 336#64) sd pa sa c.hpl c.halloc c.hrt c.hm)
  dsimp only [dropGlueSessionStructureSpec, gprRegs]; ipm goal split left [hsd, hheap]
  · ipm goal split; · rfl
    ipm frame
  ipm intro [hab336, hheap]; v5_ipm_do prog_steps_block
  ipm have herr4 consuming herr by prostDecodeErrLe_to_box4 m.Block 3 errPtr
  ipm goal apply by p063_call_gpr0 7 6 1
    (dropGlueDecodeErrorBoxSpec m.Heap m.Block errPtr 4 pa sa m.freeStackNeed) [errPtr]
    (by dsimp only [dropGlueDecodeErrorBoxSpec, p063StackOf]; exact hbds.2.2.2.2)
    (drop_glue_decode_error_box_atom_ok m errPtr 4 pa sa c.hpl c.halloc c.hrt c.hm)
  dsimp only [dropGlueDecodeErrorBoxSpec, gprRegs]; ipm goal split left [herr4, hheap]
  · ipm goal split; · rfl
    ipm frame
  ipm intro hheap; v5_ipm_do prog_steps_block
  ipm have [hout0, hout8, hout16, hout24] consuming hout by uSplit0 c.outPtr 344 [(0, 8), (8, 8), (16, 8), (24, 320)]
  ipm have [hab336_320, hab656_24] consuming hab336 by uSplitAt (c.ab 0) 336 344 [(336, 320), (656, 24)]
  v5_ipm_do prog_steps_block
  ipm update exists tail320, [pure ht320, hsrc320] from hyp hab336_320
  p063_memcpy tail320 ht320 (c.outPtr + 24#64) (c.ab 0 + 336#64) (have := c.hout344; bv_omega) (have := c.hab0; bv_omega) hout24 hsrc320 hout24
  v5_ipm_do prog_term
  ipm update hab336_320 consuming hsrc320 by p063_forget_ptsTo ht320
  ipm have pers hro169 borrowing hctx by c.hro169
  ipm have pers hstr169 borrowing hro169 by lanon_169_extract pl
  ipm have pure h169_bnd borrowing hro169 by lanon_169_bound pl
  ipm goal apply by hret mcRet
  ipm have habAll consuming [hab0, hab320, hab336_320, hab656_24, hab680] by uJoin0 (c.ab 0) 688 [(0, 320), (320, 16), (336, 320), (656, 24), (680, 8)]
  dsimp only [PrevIterNextOutOwn, ptsToU64, p063SymAddr]
  ipm goal split right [habAll, hheap, hR]; swap; · ipm frame
  ipm goal exists (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169AtomId), lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.bytes, tail320
  ipm goal split; · exact ⟨c.h169_nz, by rw [lanon_169_len]; decide +kernel, by rw [lanon_169_len]; exact h169_bnd, ht320⟩
  rw [lanon_169_len]; ipm frame

private theorem p063_err_kind_b24 (w : BitVec 64) (tag : Nat) (sd : ProtoSessionData) (pa sa : Nat) (R : SepProp)
    (htag_lt : tag < 11) (hw : w = speTagBaseWord + BitVec.ofNat 64 tag)
    (hpa72 : mallocPhysCost 72 ≤ pa) (hsa72 : mallocSlotsCost 72 ≤ sa)
    (hret : ∀ retV, PrevIterNextOutOwn m.Block c.outPtr (some none) ∗
      m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72) ∗ ptsToUninit (c.ab 0) 688 ∗ R ⊢ c.post [.int .w64 retV]) :
    (□ ctx ∗ (ptsToUninit c.outPtr 344 ∗ ptsToUninit (c.ab 0) 320 ∗ ptsToUninit (c.ab 0 + 320#64) 16 ∗
      SessionStructureOwn m.Block (c.ab 0 + 336#64) .full sd ∗ ptsToUninit (c.ab 0 + 680#64) 8 ∗ m.Heap pa sa ∗ R)) ⊢
    c.wp 24 [.int .w64 c.outPtr, .int .w64 w] := by
  dsimp only [P063Ctx.wp]; have hbds := prevNextSubStack_bounds m
  ipm enter as [pers hctx, hout, hab0, hab320, hsd, hab680, hheap, hR]
  ipm have [hab0_8, hab8_40, hab48_272] consuming hab0 by uSplit0 (c.ab 0) 320 [(0, 8), (8, 40), (48, 272)]
  v5_ipm_do prog_steps_block
  ipm update exists ktail, [pure hktail, hktailMem] from hyp hab8_40
  dsimp only [ProofLib.V4.Val.encodeLE]
  ipm have hkind consuming [H, hktailMem] by Entails.of_eq (p063_ptsTo_join_u64 (c.ab 0) w ktail (by omega))
  ipm goal apply by p063_call_gpr1 5 5 1
    (prostDecodeErrorFromCallSpec m.Heap m.Block (c.ab 0) .full (leBytes64 w ++ ktail) pa sa (32 + m.mallocStackNeed)) [c.ab 0]
    (by dsimp only [prostDecodeErrorFromCallSpec, p063StackOf]; exact hbds.2.2.1)
    (c.codecs.mergeExt.prost_err_from_ok (c.ab 0) .full (leBytes64 w ++ ktail) pa sa)
  dsimp only [prostDecodeErrorFromCallSpec, gprRegs]; ipm goal split left [hkind, hheap]
  · ipm goal split; · exact ⟨rfl, by have := c.hab0; omega, by simp [hktail], hpa72, hsa72⟩
    ipm frame
  ipm intro pure boxPtr, [hkind, hinner, hheap]; v5_ipm_do (prog_term; prog_term)
  ipm update hab0_48 consuming hkind by p063_forget_ptsTo (show (leBytes64 w ++ ktail).length = 48 by simp [hktail])
  ipm have herr consuming hinner by
    prostDecodeErrLe_of_inner0 m.Block 3 boxPtr (leBytes64 w ++ ktail) (prostKindNonOwning_of_word ktail hktail htag_lt hw)
  ipm goal apply by p063_err_drop_b25 c boxPtr sd (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72) R hret
  rw [ptsToUninit_add (addr := c.ab 0) (m := 48) (n := 272) (by decide +kernel)]; ipm frame

private theorem p063_eof_b19 (sd : ProtoSessionData) (R : SepProp)
    (hret : ∀ retV, PrevIterNextOutOwn m.Block c.outPtr (some (some sd)) ∗ ptsToUninit (c.ab 0) 688 ∗ R ⊢ c.post [.int .w64 retV]) :
    (□ ctx ∗ (ptsToUninit c.outPtr 344 ∗ ptsToUninit (c.ab 0) 320 ∗ (|==> ptsToUninit (c.ab 0 + 320#64) 16) ∗
      SessionStructureOwn m.Block (c.ab 0 + 336#64) .full sd ∗ (|==> ptsToUninit (c.ab 0 + 680#64) 8) ∗ R)) ⊢
    c.wp 19 [.int .w64 c.outPtr] := by
  dsimp only [P063Ctx.wp]
  ipm enter as [pers hctx, hout, hab0, hab320, hsd, hab680, hR]
  ipm have [pure _hsd, hli, htail] consuming hsd by Entails.of_eq (sessionStructure_eq_head_tail320 m.Block (c.ab 0 + 336#64) .full sd)
  dsimp only [RustVecU8Own, ptsToU64]; simp only [↓reduceIte]
  ipm have exists liCap, exists liBuf, [pure hliPure, hliCap, hliBuf, hliLen, hliRest] from hyp hli
  obtain ⟨_, hliLe, hli63, hliNe, hliBnd⟩ := hliPure
  rw [show (c.ab 0 + 336#64) + 8#64 = c.ab 0 + 344#64 by bv_omega,
      show (c.ab 0 + 336#64) + 16#64 = c.ab 0 + 352#64 by bv_omega,
      show (c.ab 0 + 336#64) + 0x18#64 = c.ab 0 + 360#64 by bv_omega]
  ipm have exists raw1, [pure hraw1, hraw1Src, hraw1Back] consuming htail by
    reloc_sessionTail320 m.Block .full sd (c.ab 0 + 360#64) (c.ab 0) (by have := c.hab0; omega)
  v5_ipm_do prog_steps_block
  p063_memcpy raw1 hraw1 (c.ab 0) (c.ab 0 + 360#64) (have := c.hab0; bv_omega) (have := c.hab0; bv_omega) hab0 hraw1Src hab0Mem
  v5_ipm_do prog_steps_block
  v5_ipm_do (prog_branch_false by exact ofNat64_add_one_ne_zero hli63)
  ipm have htail0 from hyp hraw1Back with [hyp hab0Mem]
  rw [show c.ab 0 + 344#64 = (c.ab 0 + 336#64) + 8#64 by bv_omega, show c.ab 0 + 352#64 = (c.ab 0 + 336#64) + 16#64 by bv_omega]
  v5_ipm_do prog_steps_block
  ipm update hu336 consuming [hliCap, hliBuf, hliLen] by p063_forget_vec_hdr (c.ab 0 + 336#64) _ _ _
  ipm update hu360 consuming hraw1Src by p063_forget_ptsTo hraw1
  ipm have [hab336_320, hab656_24] consuming [hu336, hu360] by p063_u336_rejoin (c.ab 0)
  p063_reloc_tail (c.ab 0) (c.ab 0 + 336#64) (have := c.hab0; bv_omega) (have := c.hab0; bv_omega)
    htail0 hab336_320 htail336 hab0 (v5_ipm_do (prog_term; prog_term))
  ipm have [hout0, hout8, hout16, hout24] consuming hout by uSplit0 c.outPtr 344 [(0, 8), (8, 8), (16, 8), (24, 320)]
  v5_ipm_do prog_steps_block
  p063_reloc_tail (c.ab 0 + 336#64) (c.outPtr + 24#64) (have := c.hout344; bv_omega) (have := c.hab0; bv_omega)
    htail336 hout24 htailOut hab336_320 (v5_ipm_do prog_term)
  ipm update hab320 from hyp hab320; ipm update hab680 from hyp hab680
  ipm goal apply by hret mcRet
  ipm have habAll consuming [hab0, hab320, hab336_320, hab656_24, hab680] by uJoin0 (c.ab 0) 688 [(0, 320), (320, 16), (336, 320), (656, 24), (680, 8)]
  ipm goal split right [habAll, hR]; swap; · ipm frame
  dsimp only [PrevIterNextOutOwn]; rw [sessionStructure_eq_head_tail320]
  ipm goal split; · exact c.hout344
  ipm goal split right [htailOut]; swap; · ipm goal exact htailOut
  dsimp only [RustVecU8Own, ptsToU64]; simp only [↓reduceIte]; ipm goal exists liCap, liBuf
  ipm goal split; · exact ⟨by have := c.hout344; omega, hliLe, hli63, hliNe, hliBnd⟩
  ipm frame

/-! ## 3. Key Validation (`B11..B14`) & Decode Loop (`B2..B10, B15..B17, B28`) -/

private theorem p063_key_b11 (l : P063LoopCtx c) (fuel : Nat) (sd : ProtoSessionData)
    (b0 : BitVec 8) (tail : List (BitVec 8)) (paCur saCur : Nat) (key : BitVec 64) (bs1 : List (BitVec 8))
    (hinv : P063LoopInv c l (fuel + 1) sd (b0 :: tail) paCur saCur)
    (hbs1_le : bs1.length ≤ l.raw.length) (hbs1_drop : bs1 = l.raw.drop (l.raw.length - bs1.length))
    (hdv : decodeVarint (b0 :: tail) = some (key, bs1))
    (ih : ∀ sd' cur' pa' sa', P063LoopInv c l fuel sd' cur' pa' sa' →
      c.loopState l sd' cur' pa' sa' ⊢ c.wp 2 [.int .w64 c.outPtr, .int .w64 (c.ab 0 + 688#64)]) :
    c.loopState l sd bs1 paCur saCur ⊢ c.wp 11 [.int .w64 key, .int .w64 c.outPtr, .int .w64 (c.ab 0 + 688#64)] := by
  obtain ⟨hlt, _, _, hmax_sd, hpa_in, hsa_in, hpa_out, hsa_out, hres_eq⟩ := hinv
  dsimp only [P063Ctx.wp, P063Ctx.loopState]
  have hnle : ¬ (b0 :: tail).length ≤ 0 := by simp
  have hdrop_len := decodeVarint_len_drop hdv; have hbs1_lt_cur : bs1.length < (b0 :: tail).length := by omega
  ipm enter as [pers hctx, hout, hab0, hsd, hcur, hraw, hheap, hR]
  v5_ipm_do prog_steps_block
  by_cases hhi32 : (key >>> 32 != 0#64) = true
  · v5_ipm_do (prog_branch_true by exact hhi32); have hdk_n := decodeKey_none_of_hi32 hdv hhi32
    ipm have [hab0_8, hab8_8, hab16_304] consuming hab0 by uSplit0 (c.ab 0) 320 [(0, 8), (8, 8), (16, 304)]
    v5_ipm_do prog_steps_block; dsimp only [ProofLib.V4.Val.encodeLE]
    ipm update hab8_8 consuming H by p063_forget_u64 _ key
    p063_key_err 4
    ipm have hab0 consuming [hab0_8, hab8_8, hab16_304] by uJoin0 (c.ab 0) 320 [(0, 8), (8, 8), (16, 304)]; ipm frame
  · have hhi32_f : (key >>> 32 != 0#64) = false := Bool.eq_false_iff.mpr hhi32
    v5_ipm_do (prog_branch_false by exact hhi32_f); v5_ipm_do prog_steps_block
    by_cases hge6 : decide (6#64 ≤ key &&& 7#64) = true
    · v5_ipm_do (prog_branch_true by exact hge6)
      have hdk_n := decodeKey_none_of_wt_ge6 hdv hhi32_f (of_decide_eq_true hge6)
      ipm have [hab0_8, hab8_8, hab16_304] consuming hab0 by uSplit0 (c.ab 0) 320 [(0, 8), (8, 8), (16, 304)]
      v5_ipm_do prog_steps_block; dsimp only [ProofLib.V4.Val.encodeLE]
      ipm update hab8_8 consuming H by p063_forget_u64 _ (key &&& 7#64)
      p063_key_err 3
      ipm have hab0 consuming [hab0_8, hab8_8, hab16_304] by uJoin0 (c.ab 0) 320 [(0, 8), (8, 8), (16, 304)]; ipm frame
    · have hge6_f : decide (6#64 ≤ key &&& 7#64) = false := Bool.eq_false_iff.mpr hge6
      have hlt6 : key &&& 0x7#64 < 6#64 := by have := of_decide_eq_false hge6_f; bv_omega
      v5_ipm_do (prog_branch_false by exact hge6_f); v5_ipm_do prog_steps_block
      by_cases htag0 : (key.truncate 32 >>> 3 == 0#32) = true
      · v5_ipm_do (prog_branch_true by simp [htag0])
        have hdk_n := decodeKey_none_of_tag0 hdv hhi32_f hlt6 htag0
        v5_ipm_do prog_steps_block
        p063_key_err 5; ipm frame
      · have htag0_f : (key.truncate 32 >>> 3 == 0#32) = false := Bool.eq_false_iff.mpr htag0
        v5_ipm_do (prog_branch_false by simp [htag0_f])
        obtain ⟨wt, hwt_eq, htag_eq, htag1, htag29, hdk_s⟩ := decodeKey_some_of_valid hdv hhi32_f hlt6 htag0_f
        simp only [decodeSubmessageLoop, submessageLoopPhys, submessageLoopSlots, hnle, ↓reduceIte, hdk_s] at hpa_in hsa_in hpa_out hsa_out hres_eq
        have hsplit := ptsTo_split_at_drop (dq := l.dqSlice) l.hraw_bd hbs1_le hbs1_drop
        ipm have [hrawPre, hrawSuf] consuming hraw by Entails.of_eq hsplit
        have hpa_mf : ssMergeFieldPhys 100 sd (key.toNat / 8) wt bs1 ≤ paCur := by
          cases hmf0 : mergeSessionStructureField 100 sd (key.toNat / 8) wt bs1 <;> simp only [hmf0] at hpa_in <;> omega
        have hsa_mf : ssMergeFieldSlots 100 sd (key.toNat / 8) wt bs1 ≤ saCur := by
          cases hmf0 : mergeSessionStructureField 100 sd (key.toNat / 8) wt bs1 <;> simp only [hmf0] at hsa_in <;> omega
        v5_ipm_do prog_steps_block
        (ipm goal apply by p063_call_gpr1 2 2 5
          (sessionStructureMergeFieldSpec m 100 (key.toNat / 8) wt (c.ab 0 + 336#64) (c.ab 0 + 680#64) (c.ab 0 + 320#64)
            (l.rawBuf + BitVec.ofNat 64 (l.raw.length - bs1.length)) l.dqSlice sd bs1 paCur saCur)
          [c.ab 0 + 336#64, (key.truncate 32 >>> 3).zeroExtend 64, key &&& 7#64, c.ab 0 + 680#64, 100#64]
          (by dsimp only [sessionStructureMergeFieldSpec, p063StackOf]; exact Nat.le_refl _)
          (c.codecs.merge_field_ok 100 (key.toNat / 8) wt (c.ab 0 + 336#64) (c.ab 0 + 680#64) (c.ab 0 + 320#64)
            (l.rawBuf + BitVec.ofNat 64 (l.raw.length - bs1.length)) l.dqSlice sd bs1 paCur saCur)) <;> try rfl
        dsimp only [sessionStructureMergeFieldSpec, gprRegs]; ipm goal split left [hsd, hcur, hrawSuf, hheap]
        · ipm goal split
          · exact ⟨rfl, by rw [← htag_eq]; apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]; omega,
              by rw [hwt_eq]; simp, by bv_omega, rfl, htag1, htag29, by omega, by omega, by omega, by omega, hpa_mf, hsa_mf⟩
          ipm frame
        ipm intro pure mfRet, hmfPost
        cases hmf : mergeSessionStructureField 100 sd (key.toNat / 8) wt bs1 with
        | some p =>
          rcases p with ⟨sd', bs2⟩; dsimp only
          ipm have exists paNext, exists saNext, [pure hmfPure, hsd', hcur', hrawSuf', hheap'] from hyp hmfPost
          obtain ⟨hmf_ret, hpaN, hsaN⟩ := hmfPure; subst hmf_ret
          v5_ipm_do prog_steps_block
          obtain ⟨⟨kDrop, hkDrop_le, hbs2_drop1⟩, hmax_sd'⟩ := mergeSessionStructureField_some_drop hmf
          have hbs2_le1 : bs2.length ≤ bs1.length := by rw [hbs2_drop1]; simp
          obtain ⟨hbs2_le, hbs2_drop⟩ := drop_chain hbs1_le hbs1_drop hbs2_le1 (by rw [hbs2_drop1]; simp [Nat.sub_sub_self hkDrop_le])
          simp only [hmf] at hpa_in hsa_in hpa_out hsa_out hres_eq
          rw [show l.rawBuf + BitVec.ofNat 64 (l.raw.length - bs1.length) + BitVec.ofNat 64 (bs1.length - bs2.length) =
              l.rawBuf + BitVec.ofNat 64 (l.raw.length - bs2.length) by have := proto_cap_lt64 l.hraw_cap; bv_omega]
          ipm have hraw consuming [hrawPre, hrawSuf'] by Entails.of_eq hsplit.symm
          ipm goal apply by ih sd' bs2 paNext saNext ⟨by omega, hbs2_le, hbs2_drop, by omega, by omega, by omega, by omega, by omega, hres_eq⟩
          dsimp only [P063Ctx.loopState]; ipm frame
        | none =>
          dsimp only; simp only [hmf, Option.map_none] at hres_eq hpa_out hsa_out
          ipm have exists sdErr, exists paErr, exists saErr, [pure hmfPure, hsdErr, hbp, hab320, hrawSuf', herr, hheap'] from hyp hmfPost
          obtain ⟨hpaE, hsaE⟩ := hmfPure
          ipm have [pure herr_nz, herr] consuming herr by prostDecodeErrLe_peek_nz m.Block 3 mfRet
          v5_ipm_do prog_steps_block; v5_ipm_do (prog_branch_false by exact beq_false_of_ne herr_nz); v5_ipm_do prog_steps_block
          ipm update hab680 consuming hbp by p063_forget_u64 _ _
          ipm have hraw consuming [hrawPre, hrawSuf'] by Entails.of_eq hsplit.symm
          ipm goal apply by p063_err_drop_b25 c mfRet sdErr paErr saErr (ptsTo l.rawBuf l.dqSlice l.raw ∗ l.R) fun rv => by
            rw [hres_eq]; ipm enter as [ho, hh, ha, hr, hR]
            ipm goal apply by l.hret rv paErr saErr (by omega) (by omega); ipm frame
          ipm frame

private theorem p063_loop_b2 (l : P063LoopCtx c) :
    ∀ fuel sd cur paCur saCur, P063LoopInv c l fuel sd cur paCur saCur →
      c.loopState l sd cur paCur saCur ⊢ c.wp 2 [.int .w64 c.outPtr, .int .w64 (c.ab 0 + 688#64)] := by
  dsimp only [P063Ctx.wp]; have hbds := prevNextSubStack_bounds m
  have hbp8 : (c.ab 0 + 680#64).toNat + 8 ≤ 2 ^ 64 := by have := c.hab0; bv_omega
  have hsl16 : (c.ab 0 + 320#64).toNat + 16 ≤ 2 ^ 64 := by have := c.hab0; bv_omega
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ hinv; exact absurd hinv.1 (Nat.not_lt_zero _)
  | succ fuel ih =>
    intro sd cur paCur saCur hinv
    have ⟨hlt, hcur_le, hdrop, hmax_sd, hpa_in, hsa_in, hpa_out, hsa_out, hres_eq⟩ := hinv
    have hcur_lt64 : cur.length < 2 ^ 64 := by have := proto_cap_lt64 l.hraw_cap; omega
    dsimp only [P063Ctx.loopState]
    cases cur with
    | nil =>
      simp only [List.length_nil, decodeSubmessageLoop, Nat.le_refl, ↓reduceIte, Option.map_some,
        submessageLoopPhys, submessageLoopSlots, Nat.sub_zero] at hres_eq hpa_out hsa_out ⊢
      ipm enter as [pers hctx, hout, hab0, hsd, hcur, hraw, hheap, hR]
      dsimp only [P063Ctx.cur, ProstBufCursorOwn, ptsToU64]; ipm have [pure _hc, hbp, hs0, hs1] from hyp hcur
      v5_ipm_do prog_steps_block
      ipm have hab680 consuming hbp by p063_forget_u64 _ _
      ipm have hab320 consuming [hs0, hs1] by p063_forget_u64_pair (c.ab 0 + 320#64) _ _
      ipm goal apply by p063_eof_b19 c sd (ptsTo l.rawBuf l.dqSlice l.raw ∗ m.Heap paCur saCur ∗ l.R) fun rv => by
        rw [hres_eq]; ipm enter as [ho, ha, hr, hh, hR]; ipm goal apply by l.hret rv paCur saCur hpa_out hsa_out; ipm frame
      ipm frame
    | cons b0 tail =>
      have hnle : ¬ (b0 :: tail).length ≤ 0 := by simp
      have hpa_ve : varintErrPhys ≤ paCur := by
        simp only [submessageLoopPhys, hnle, ↓reduceIte] at hpa_in; cases hd : decodeKey (b0 :: tail) <;> simp only [hd] at hpa_in <;> omega
      have hsa_ve : varintErrSlots ≤ saCur := by
        simp only [submessageLoopSlots, hnle, ↓reduceIte] at hsa_in; cases hd : decodeKey (b0 :: tail) <;> simp only [hd] at hsa_in <;> omega
      have hkey_b11 := fun key bs1 hbs1_le hbs1_drop hdv => p063_key_b11 c l fuel sd b0 tail paCur saCur key bs1 hinv hbs1_le hbs1_drop hdv ih
      have herr_b25 : ∀ (errPtr : BitVec 64), decodeVarint (b0 :: tail) = none →
          (□ ctx ∗ (ptsToUninit c.outPtr 344 ∗ ptsToUninit (c.ab 0) 320 ∗ ptsToUninit (c.ab 0 + 320#64) 16 ∗
            SessionStructureOwn m.Block (c.ab 0 + 336#64) .full sd ∗ ptsToUninit (c.ab 0 + 680#64) 8 ∗
            ProstDecodeErr0Own m.Block errPtr ∗ ptsTo l.rawBuf l.dqSlice l.raw ∗
            m.Heap (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72) ∗ l.R)) ⊢ c.wp 25 [.int .w64 errPtr, .int .w64 c.outPtr] := fun errPtr hdv => by
        have hdk_n := decodeKey_none_of_varint_none hdv
        simp only [decodeSubmessageLoop, submessageLoopPhys, submessageLoopSlots, hnle, ↓reduceIte, hdk_n, Option.map_none] at hpa_in hsa_in hpa_out hsa_out hres_eq
        unfold varintErrPhys at hpa_in hpa_out; unfold varintErrSlots at hsa_in hsa_out
        ipm enter as [pers hctx, hout, hab0, hab320, hsd, hab680, herr, hraw, hheap, hR]
        ipm have herr3 consuming herr by prostDecodeErrLe_of_err0 m.Block 3 errPtr
        ipm goal apply by p063_err_drop_b25 c errPtr sd (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72)
          (ptsTo l.rawBuf l.dqSlice l.raw ∗ l.R) fun rv => by
            rw [hres_eq]; ipm enter as [ho, hh, ha, hr, hR]
            ipm goal apply by l.hret rv (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72) (by omega) (by omega); ipm frame
        ipm frame
      ipm enter as [pers hctx, hout, hab0, hsd, hcur, hraw, hheap, hR]
      dsimp only [P063Ctx.cur, ProstBufCursorOwn, ptsToU64]; ipm have [pure _hc, hbp, hs0, hs1] from hyp hcur
      have hcons_bs := ptsTo_sub_cons_u8 (dq := l.dqSlice) l.hraw_cap l.hraw_bd hcur_le hdrop
      dsimp only [ptsToU8] at hcons_bs
      rw [show l.rawBuf + BitVec.ofNat 64 (l.raw.length - (b0 :: tail).length) + 1#64 =
          l.rawBuf + BitVec.ofNat 64 (l.raw.length - (b0 :: tail).length + 1) by bv_omega] at hcons_bs
      ipm have [hpre, hb0, hsuf] consuming hraw by Entails.of_eq hcons_bs
      v5_ipm_do prog_steps_block
      v5_ipm_do (prog_branch_false by exact Bool.eq_false_iff.mpr fun h => absurd ((ofNat64_eq_zero_iff hcur_lt64).mp h) (by simp))
      v5_ipm_do prog_steps_block
      by_cases hmsb : ((b0.signExtend 64 &&& 9223372036854775808#64) != 0#64) = true
      · v5_ipm_do (prog_branch_true by exact hmsb)
        ipm have hraw consuming [hpre, hb0, hsuf] by Entails.of_eq hcons_bs.symm
        have hne_cur : b0 :: tail ≠ [] := List.cons_ne_nil _ _
        have hslice_b7 : (11 ≤ (b0 :: tail).length ∨ ((b0 :: tail).getLast hne_cur).getLsbD 7 = false) →
            (□ ctx ∗ (ptsToUninit c.outPtr 344 ∗ ptsToUninit (c.ab 0) 320 ∗ SessionStructureOwn m.Block (c.ab 0 + 336#64) .full sd ∗
              ptsTo (c.ab 0 + 680#64) .full (leBytes64 (c.ab 0 + 320#64)) ∗
              ptsTo (c.ab 0 + 320#64) .full (leBytes64 (l.rawBuf + BitVec.ofNat 64 (l.raw.length - (b0 :: tail).length))) ∗
              ptsTo ((c.ab 0 + 320#64) + 8#64) .full (leBytes64 (BitVec.ofNat 64 (b0 :: tail).length)) ∗
              ptsTo l.rawBuf l.dqSlice l.raw ∗ m.Heap paCur saCur ∗ l.R)) ⊢
            c.wp 7 [.int .w64 (l.rawBuf + BitVec.ofNat 64 (l.raw.length - (b0 :: tail).length)),
                 .int .w64 c.outPtr, .int .w64 (c.ab 0 + 688#64), .int .w64 (BitVec.ofNat 64 (b0 :: tail).length), .int .w64 (c.ab 0 + 320#64)] := by
          dsimp only [P063Ctx.wp]; intro hcond
          ipm enter as [pers hctx, hout, hab0, hsd, hbp, hs0, hs1, hraw, hheap, hR]
          ipm have [hab24, hab296] consuming hab0 by uSplit0 (c.ab 0) 320 [(0, 24), (24, 296)]
          v5_ipm_do prog_steps_block
          (ipm goal apply by p063_call_gpr0 1 1 3
            (subDecodeVarintSliceSpec m (c.ab 0) l.rawBuf l.dqSlice l.raw (b0 :: tail) paCur saCur)
            [c.ab 0, l.rawBuf + BitVec.ofNat 64 (l.raw.length - (b0 :: tail).length), BitVec.ofNat 64 (b0 :: tail).length]
            (by dsimp only [subDecodeVarintSliceSpec, decodeVarintSliceSpec, p063StackOf]; exact hbds.1)
            (sub_decode_varint_slice_ok c.codecs.mergeExt.prost (c.ab 0) l.rawBuf l.dqSlice l.raw (b0 :: tail) paCur saCur)) <;> try rfl
          dsimp only [subDecodeVarintSliceSpec, gprRegs]; ipm goal split left [hab24, hraw, hheap]
          · ipm goal split; · exact ⟨rfl, rfl, rfl, ⟨hne_cur, hcond⟩, hcur_le, hdrop, l.hraw_cap, by have := c.hab0; omega, l.hraw_bd, hpa_ve, hsa_ve⟩
            ipm frame
          ipm intro hdvPost
          cases hdv : decodeVarint (b0 :: tail) with
          | some p =>
            rcases p with ⟨key, bs1⟩; dsimp only
            ipm have [htag, hkey, hadv, hraw, hheap] from hyp hdvPost; dsimp only [ptsToU64]
            v5_ipm_do prog_steps_block; v5_ipm_do (prog_branch_false by decide +kernel)
            obtain ⟨hnlt, hbs1_le, hbs1_drop, hcur_adv⟩ := slice_varint_cursor_advance_u64 l.hraw_cap hbp8 hsl16 l.hraw_bd hcur_le hdrop hdv
            v5_ipm_do prog_steps_block
            v5_ipm_do (prog_branch_false by simp only [BitVec.ult, List.length_cons, decide_eq_false_iff_not]; have := proto_cap_lt64 l.hraw_cap; have := decodeVarint_len_drop hdv; bv_omega)
            v5_ipm_do (prog_steps_block; prog_steps_block)
            ipm update hab0 consuming [htag, hkey, hadv, hab296] by p063_forget_res24 (c.ab 0) 0#64 key _ (AtomSep.Pure.leBytes64_length _)
            simp only [List.length_cons, ptsToU64] at hcur_adv ⊢
            rw [show l.rawBuf + BitVec.ofNat 64 (l.raw.length - (tail.length + 1)) + BitVec.ofNat 64 (tail.length + 1 - bs1.length) =
                l.rawBuf + BitVec.ofNat 64 (l.raw.length - (tail.length + 1) + (tail.length + 1 - bs1.length)) by bv_omega]
            ipm have hcur consuming [hbp, H1, H] by hcur_adv
            ipm goal apply by hkey_b11 key bs1 hbs1_le hbs1_drop hdv; dsimp only [P063Ctx.loopState]; ipm frame
          | none =>
            dsimp only; ipm have exists boxPtr, exists pad8, [pure hp, htag, hbox, hpad, herr, hraw, hheap] from hyp hdvPost; dsimp only [ptsToU64]
            v5_ipm_do prog_steps_block; v5_ipm_do (prog_branch_true by decide +kernel); v5_ipm_do prog_steps_block
            ipm update hab0 consuming [htag, hbox, hpad, hab296] by p063_forget_res24 (c.ab 0) 1#64 boxPtr pad8 hp.1
            ipm update hab680 consuming hbp by p063_forget_u64 _ _
            ipm update hab320 consuming [hs0, hs1] by p063_forget_u64_pair (c.ab 0 + 320#64) _ _
            ipm goal apply by herr_b25 boxPtr hdv; ipm frame
        v5_ipm_do prog_steps_block
        by_cases hhi10 : 11 ≤ (b0 :: tail).length
        · v5_ipm_do (prog_branch_true by simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; have : (b0 :: tail).length < 2 ^ 64 := hcur_lt64; omega)
          ipm goal apply by hslice_b7 (Or.inl hhi10); ipm frame
        · v5_ipm_do (prog_branch_false by simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega)
          have hlast := ptsTo_sub_last_u8 (dq := l.dqSlice) hne_cur l.hraw_cap l.hraw_bd hcur_le hdrop
          dsimp only [ptsToU8] at hlast
          rw [show l.rawBuf + BitVec.ofNat 64 (l.raw.length - (b0 :: tail).length + (b0 :: tail).length + 0xffffffffffffffff) =
              l.rawBuf + BitVec.ofNat 64 (l.raw.length - (b0 :: tail).length) + BitVec.ofNat 64 (b0 :: tail).length + 0xffffffffffffffff#64 by bv_omega] at hlast
          ipm have [hpreL, hmidL, hlastB] consuming hraw by Entails.of_eq hlast
          v5_ipm_do prog_steps_block
          by_cases hlast_msb : ((((b0 :: tail).getLast hne_cur).signExtend 32).zeroExtend 64 &&& 2147483648#64 != 0#64) = true
          · v5_ipm_do (prog_branch_true by exact hlast_msb)
            ipm have hraw consuming [hpreL, hmidL, hlastB] by Entails.of_eq hlast.symm
            rw [show (c.ab 0 + 320#64) + 8#64 = c.ab 0 + 328#64 by bv_omega]
            ipm have hcur consuming [hbp, hs0, hs1] by p063_pack_cur c hcur_le l.hraw_bd
            v5_ipm_do prog_steps_block
            ipm goal apply by p063_call_gpr2 3 3 1
              (subDecodeVarintSlowSpec m (c.ab 0 + 680#64) (c.ab 0 + 320#64) l.rawBuf l.dqSlice l.raw (b0 :: tail) paCur saCur) [c.ab 0 + 680#64]
              (by dsimp only [subDecodeVarintSlowSpec, decodeVarintSlowCallSpec, p063StackOf]; exact hbds.2.1)
              (sub_decode_varint_slow_ok c.codecs.mergeExt (c.ab 0 + 680#64) (c.ab 0 + 320#64) l.rawBuf l.dqSlice l.raw (b0 :: tail) paCur saCur)
            dsimp only [subDecodeVarintSlowSpec, gprRegs]; ipm goal split left [hcur, hraw, hheap]
            · ipm goal split; · exact ⟨by bv_omega, hcur_le, hdrop, l.hraw_cap, l.hraw_bd, hpa_ve, hsa_ve⟩
              ipm frame
            ipm intro pure r0, pure r1, hdvPost
            cases hdv : decodeVarint (b0 :: tail) with
            | some p =>
              rcases p with ⟨key, bs1⟩; dsimp only; ipm have [pure hp, hcur, hraw, hheap] from hyp hdvPost
              obtain ⟨hr0, hr1, hbs1_le, hbs1_drop⟩ := hp; subst r0 r1; v5_ipm_do prog_steps_block
              ipm goal apply by hkey_b11 key bs1 hbs1_le hbs1_drop hdv; dsimp only [P063Ctx.loopState]; ipm frame
            | none =>
              dsimp only; ipm have [pure hp, hbp, hsl, hraw, herr, hheap] from hyp hdvPost
              obtain ⟨hr0, _⟩ := hp; subst r0; v5_ipm_do (prog_steps_block; prog_steps_block)
              dsimp only [SliceRefOwn, ptsToU64]
              ipm update hab680 consuming hbp by p063_forget_u64 _ _
              ipm update hab320 consuming hsl by p063_forget_u64_pair (c.ab 0 + 320#64) _ _
              ipm goal apply by herr_b25 r1 hdv; ipm frame
          · have hlast_f : ((((b0 :: tail).getLast hne_cur).signExtend 32).zeroExtend 64 &&& 2147483648#64 != 0#64) = false := Bool.eq_false_iff.mpr hlast_msb
            v5_ipm_do (prog_branch_false by exact hlast_f)
            ipm have hraw consuming [hpreL, hmidL, hlastB] by Entails.of_eq hlast.symm
            ipm goal apply by hslice_b7 (Or.inr (by bv_solve)); ipm frame
      · have hmsb_f : ((b0.signExtend 64 &&& 9223372036854775808#64) != 0#64) = false := Bool.eq_false_iff.mpr hmsb
        v5_ipm_do (prog_branch_false by exact hmsb_f)
        have hdv := decodeVarint_fast1 (rest := tail) (show (b0.signExtend 64).getLsbD 63 = false by bv_solve)
        ipm have hraw consuming [hpre, hb0, hsuf] by Entails.of_eq hcons_bs.symm
        v5_ipm_do (prog_steps_block; prog_steps_block)
        obtain ⟨htail_le, htail_drop, hcur_adv⟩ := fast1_cursor_advance_u64 l.hraw_cap hbp8 hsl16 l.hraw_bd hcur_le hdrop
        simp only [List.length_cons, ptsToU64] at hcur_adv ⊢
        rw [show l.rawBuf + BitVec.ofNat 64 (l.raw.length - (tail.length + 1)) + 1#64 =
            l.rawBuf + BitVec.ofNat 64 (l.raw.length - (tail.length + 1) + 1) by bv_omega]
        ipm have hcur consuming [hbp, H1, H] by hcur_adv
        ipm goal apply by hkey_b11 (b0.signExtend 64) tail htail_le htail_drop hdv; dsimp only [P063Ctx.loopState]; ipm frame

/-! ## 4. Entry Init (`B1`) & Top-Level `AbiCallOk` Contract (`P063`) -/

end P063Proofs

private theorem p063_pack_b1_ss (block : BitVec 64 → Nat → SepProp) (a : BitVec 64)
    (ha : a.toNat + 688 ≤ 2 ^ 64) (tail96 tail40 tail24 : List (BitVec 8))
    (ht96 : tail96.length = 96) (ht40 : tail40.length = 40) (ht24 : tail24.length = 24) :
    (ptsTo (a + 336#64) .full (leBytes128 18446744073709551616#128) ∗
      ptsTo (a + 352#64) .full (leBytes128 0#128) ∗ ptsTo (a + 368#64) .full (leBytes64 1#64) ∗
      ptsTo (a + 376#64) .full (leBytes128 0#128) ∗ ptsTo (a + 392#64) .full (leBytes64 1#64) ∗
      ptsTo (a + 400#64) .full (leBytes128 0#128) ∗ ptsTo (a + 416#64) .full (leBytes64 8#64) ∗
      ptsTo (a + 424#64) .full (leBytes128 0#128) ∗ ptsTo (a + 440#64) .full (leBytes64 1#64) ∗
      ptsTo (a + 448#64) .full (leBytes128 0#128) ∗ ptsTo (a + 464#64) .full (leBytes64 1#64) ∗
      ptsTo (a + 472#64) .full (leBytes128 (word128OfBytesLE cst16_off4e0Atom.bytes 0)) ∗
      ptsTo (a + 488#64) .full tail96 ∗ ptsTo (a + 584#64) .full (leBytes64 0xffffffffffffffff#64) ∗
      ptsTo (a + 592#64) .full tail40 ∗ ptsTo (a + 632#64) .full (leBytes64 0xffffffffffffffff#64) ∗
      ptsTo (a + 640#64) .full tail24 ∗ ptsTo (a + 664#64) .full (leBytes64 0#64) ∗
      ptsTo (a + 672#64) .full (leBytes64 0#64)) ⊢
      SessionStructureOwn block (a + 336#64) .full emptySessionData := by
  have h01 : leBytes128 18446744073709551616#128 = leBytes64 0#64 ++ leBytes64 1#64 := by decide +kernel
  have h00 : leBytes128 0#128 = leBytes64 0#64 ++ leBytes64 0#64 := by decide +kernel
  have hsp := fun (k : Nat) (hk : k ≤ 672) (w1 w2 : BitVec 64) => by
    have h := ptsTo_pair64_split (a + BitVec.ofNat 64 k) w1 w2 (by bv_omega)
    rw [show (a + BitVec.ofNat 64 k) + 8#64 = a + BitVec.ofNat 64 (k + 8) by bv_omega] at h; exact Entails.of_eq h
  ipm enter as [h336, h352, h368, h376, h392, h400, h416, h424, h440, h448, h464, h472, h488, h584, h592, h632, h640, h664, h672]
  rw [h01, h00, cst16_off4e0_le128]
  ipm have [p336, p344] consuming h336 by hsp 336 (by decide +kernel) 0#64 1#64
  ipm have [p352, p360] consuming h352 by hsp 352 (by decide +kernel) 0#64 0#64
  ipm have [p376, p384] consuming h376 by hsp 376 (by decide +kernel) 0#64 0#64
  ipm have [p400, p408] consuming h400 by hsp 400 (by decide +kernel) 0#64 0#64
  ipm have [p424, p432] consuming h424 by hsp 424 (by decide +kernel) 0#64 0#64
  ipm have [p448, p456] consuming h448 by hsp 448 (by decide +kernel) 0#64 0#64
  ipm have [p472, p480] consuming h472 by hsp 472 (by decide +kernel) 0#64 vecNoneNicheWord
  have hpack_ss := pack_empty_session_structure block (a + 336#64) tail96 tail40 tail24 (by bv_omega) ht96 ht40 ht24
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64] at hpack_ss
  ipm goal apply by hpack_ss; ipm frame

private theorem p063_b1_init_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (c : P063Ctx (ctx := ctx) m) (hro4e0 : ctx ⊢ RODataAtomLoaded cst16_off4e0Atom pl)
    (iterPtr curPtr rawBuf : BitVec 64) (dqSlice : Dfrac) (raw : List (BitVec 8))
    (hraw_bd : rawBuf.toNat + raw.length ≤ 2 ^ 64) (Frame : SepProp)
    (hk2 : (□ ctx ∗ (ptsTo iterPtr .full (leBytes64 (curPtr + 24#64)) ∗
        ptsTo (curPtr + 8#64) dqSlice (leBytes64 rawBuf) ∗
        ptsTo ((curPtr + 8#64) + 8#64) dqSlice (leBytes64 (BitVec.ofNat 64 raw.length)) ∗
        ptsToUninit (c.ab 0) 320 ∗ SessionStructureOwn m.Block (c.ab 0 + 336#64) .full emptySessionData ∗
        c.cur rawBuf raw raw ∗ Frame)) ⊢ c.wp 2 [.int .w64 c.outPtr, .int .w64 (c.ab 0 + 688#64)]) :
    (□ ctx ∗ (ptsTo iterPtr .full (leBytes64 curPtr) ∗ ptsTo (curPtr + 8#64) dqSlice (leBytes64 rawBuf) ∗
      ptsTo ((curPtr + 8#64) + 8#64) dqSlice (leBytes64 (BitVec.ofNat 64 raw.length)) ∗
      ptsToUninit (c.ab 0) 688 ∗ Frame)) ⊢
    c.wp 1 [.int .w64 iterPtr, .int .w64 c.outPtr, .int .w64 curPtr, .int .w64 (c.ab 0 + 688#64)] := by
  dsimp only [P063Ctx.wp]
  have hro4e0_pts : ctx ⊢ ptsTo (pl.atomAddr cst16_off4e0AtomId) .discarded (leBytes128 (word128OfBytesLE cst16_off4e0Atom.bytes 0)) := by
    have hcst16 : cst16_off4e0Atom.bytes = leBytes128 (word128OfBytesLE cst16_off4e0Atom.bytes 0) := by decide +kernel
    rw [← hcst16]; exact Entails.trans hro4e0 (cst16_off4e0_extract pl)
  ipm enter as [pers hctx, hit0, heBuf, heLen, hab0Mem, hfr]
  ipm have [hab0_320, hab320, hab328, hab336, hab352, hab368, hab376, hab392, hab400, hab416, hab424,
    hab440, hab448, hab464, hab472, hab488, hab584, hab592, hab632, hab640, hab664, hab672, hab680]
    consuming hab0Mem by uSplit0 (c.ab 0) 688 [(0, 320), (320, 8), (328, 8), (336, 16), (352, 16),
      (368, 8), (376, 16), (392, 8), (400, 16), (416, 8), (424, 16), (440, 8), (448, 16), (464, 8),
      (472, 16), (488, 96), (584, 8), (592, 40), (632, 8), (640, 24), (664, 8), (672, 8), (680, 8)]
  v5_ipm_do (prog_enter; prog_pure_n 6)
  ipm update exists tail96, [pure ht96, htail96] from hyp hab488
  ipm update exists tail40, [pure ht40, htail40] from hyp hab592
  ipm update exists tail24, [pure ht24, htail24] from hyp hab640
  ipm have pers h4e0Bytes borrowing hctx by hro4e0_pts
  ipm have h4e0S from hyp h4e0Bytes; ipm ctx clear [h4e0Bytes]
  v5_ipm_do prog_steps_block; dsimp only [ProofLib.V4.Val.encodeLE]
  ipm goal apply by hk2; ipm frame
  ipm goal apply by AtomSep.sepConj_mono (p063_pack_b1_ss m.Block (c.ab 0) c.hab0 tail96 tail40 tail24 ht96 ht40 ht24) (p063_pack_cur c (Nat.le_refl raw.length) hraw_bd)
  simp only [Nat.sub_self, BitVec.add_zero]; ipm frame

public section

theorem previous_session_states_next_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (outPtr iterPtr curPtr : BitVec 64) (dqSlice : Dfrac)
    (slice : List (List (BitVec 8))) (physAvail slotsAvail : Nat)
    (h169_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.id ≠ 0#64 := by decide)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (_hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr prevSessionStatesNextAtom.id) ctx
      (previousSessionStatesNextSpec m outPtr iterPtr curPtr dqSlice slice physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded prevSessionStatesNextAtom pl := Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hro4e0 : ctx ⊢ RODataAtomLoaded cst16_off4e0Atom pl :=
    Entails.trans hro (Entails.trans (by unfold ProtocolMergedRoCtx; sep_cancel) (ro_alias_cst16_off4e0 hpl))
  have hro169 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom pl :=
    Entails.trans _hfmt (by unfold ProtocolFmtAndErrRoCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded prevSessionStatesNextAtom pl :=
    Entails.trans (AtomSep.affine_elim ctx) (atomVeneersLoaded_of_noVeneers (fun off => hpl.no_veneers prevSessionStatesNextAtom.id off))
  let abi := previousSessionStatesNextSpec m outPtr iterPtr curPtr dqSlice slice physAvail slotsAvail
  refine abiCallOk_of_wpProgCall_gpr (P := p063Prog) (ext := p063Ext onExit pl ctx m) (tp := 0#64)
    (stackOf := p063StackOf m) (sym := p063EntrySym) (ccId := 0) (nArgs := 2) (nRets := 1)
    (p063Linked m hcode hven) rfl (Nat.le_refl _) (fun xs => abi.pre (gprRegs xs)) (fun xs rs => abi.post (gprRegs xs) (gprRegs rs))
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) fun xs hLen => ?_
  match xs, hLen with
  | [a0, a1], _ =>
  prog_inline; intro ab _
  dsimp only [abi, previousSessionStatesNextSpec, gprRegs, p063MidFn]
  rw [p063_l2_allocas, ProofLib.Core.V5.midAllocaRes_singleton]
  ipm enter as [[pers hctx, pure hpre, hout, hit0, hit1, hslice, hheap], [pure hab0, hab0Mem, _]]
  obtain ⟨hx0, hx1, hout344, hiter16, hsl63, hslBnd, hbnd_sl, hpa_in, hsa_in⟩ := hpre; subst a0 a1
  cases slice with
  | nil =>
    dsimp only [List.length_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero, prevNextPhys, prevNextSlots, Nat.sub_zero, PrevIterNextOutOwn, ptsToU64]
    ipm have [hout8, hout336] consuming hout by uSplit0 outPtr 344 [(0, 8), (8, 336)]
    v5_ipm_do prog_steps_block; v5_ipm_do (prog_branch_true by simp); v5_ipm_do prog_steps_block
    dsimp only [ProofLib.V4.Val.encodeLE]; ipm update intro
    ipm goal split left [hab0Mem]
    · ipm goal split; · exact hab0
      ipm goal split left [hab0Mem]; · ipm goal exact hab0Mem
      ipm goal pure
    dsimp only [ProofLib.Arm64.V5.matchGprList, abi, previousSessionStatesNextSpec, gprRegs, prevNextPhys, prevNextSlots, Nat.sub_zero, PrevIterNextOutOwn, ptsToU64, prevIterNoneWord]
    ipm goal exists physAvail, slotsAvail; ipm goal split; · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    ipm frame
  | cons raw rest =>
    dsimp only [PrevNextBounded, prevNextPhys, prevNextSlots] at hbnd_sl hpa_in hsa_in ⊢
    dsimp only [RustVecU8SliceOwn, RustVecU8Own, ptsToU64]
    ipm have [hhead, hrest] from hyp hslice
    ipm have exists eCap, exists rawBuf, [pure hePure, heCap, heBuf, heLen, hrest0] from hyp hhead
    obtain ⟨hhdr, hle, hc63, hne, hbnd⟩ := hePure
    ipm have [hraw, hbufRest] consuming hrest0 by Entails.of_eq (extract_vec_slice_ptsTo rawBuf dqSlice eCap raw hle)
    have hneq_end : BitVec.ofNat 64 (24 * (rest.length + 1)) ≠ 0#64 := by
      have hsl63' : 24 * (rest.length + 1) < 2 ^ 63 := by simpa [List.length_cons] using hsl63
      intro h0; have hto := congrArg BitVec.toNat h0; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto; simp at hto
    v5_ipm_do prog_steps_block; v5_ipm_do (prog_branch_false by simpa [List.length_cons] using hneq_end)
    let c : P063Ctx (ctx := ctx) m :=
      { codecs, hpl, halloc, hro169, hrt, hm, ab, outPtr, hout344, hab0, h169_nz,
        kPost := fun rets => ProofLib.Arm64.V5.matchGprList 1 rets (fun rs => abi.post (gprRegs [outPtr, iterPtr]) (gprRegs rs)) }
    let tailF : SepProp :=
      ptsTo (iterPtr + 8#64) .full (leBytes64 (curPtr + BitVec.ofNat 64 (24 * (raw :: rest).length))) ∗
      ptsTo curPtr dqSlice (leBytes64 (BitVec.ofNat 64 eCap)) ∗
      (if eCap = 0 then emp else if dqSlice = .full then ptsToUninit (rawBuf + BitVec.ofNat 64 raw.length) (eCap - raw.length) ∗ m.Block rawBuf eCap else emp) ∗
      RustVecU8SliceOwn m.Block (curPtr + 24#64) dqSlice rest
    let l : P063LoopCtx c :=
      { rawBuf, dqSlice, raw, physOut := physAvail - prevSessionDecodePhys raw, slotsOut := slotsAvail - prevSessionDecodeSlots raw,
        R := ptsTo iterPtr .full (leBytes64 (curPtr + 24#64)) ∗ ptsTo (curPtr + 8#64) dqSlice (leBytes64 rawBuf) ∗
             ptsTo ((curPtr + 8#64) + 8#64) dqSlice (leBytes64 (BitVec.ofNat 64 raw.length)) ∗ tailF,
        hraw_bd := by omega, hraw_cap := hbnd_sl,
        hret := fun _ pa sa hpa hsa => by
          dsimp only [c, abi, previousSessionStatesNextSpec, prevNextPhys, prevNextSlots, tailF, gprRegs, ProofLib.Arm64.V5.matchGprList]
          ipm enter as [ho, hr, hh, hab, hi0, hc1, hc2, hi1, hc0, hbr, hrest']
          ipm update intro; ipm goal split left [hab]
          · rw [p063_l2_allocas, ProofLib.Core.V5.midAllocaRes_singleton]
            ipm goal split; · exact hab0
            ipm goal split left [hab]; · ipm goal exact hab
            ipm goal pure
          ipm goal exists pa, sa; ipm goal split; · exact ⟨hpa, hsa⟩
          dsimp only [ptsToU64, RustVecU8SliceOwn]
          ipm frame
          dsimp only [RustVecU8Own, ptsToU64]; ipm goal exists eCap, rawBuf; ipm goal split; · exact ⟨hhdr, hle, hc63, hne, hbnd⟩
          rw [extract_vec_slice_ptsTo rawBuf dqSlice eCap raw hle, show (curPtr + 8#64) + 8#64 = curPtr + 16#64 by bv_omega]; ipm frame }
    ipm goal apply by p063_b1_init_ok c hro4e0 iterPtr curPtr rawBuf dqSlice raw (by omega)
      (ptsToUninit c.outPtr 344 ∗ ptsTo rawBuf dqSlice raw ∗ m.Heap physAvail slotsAvail ∗ tailF) (by
        ipm enter as [pers hctx, hit0, heBuf, heLen, hab0_320, hss, hcur, hout, hraw, hheap, htailF]
        ipm goal apply by p063_loop_b2 c l (raw.length + 1) emptySessionData raw physAvail slotsAvail
          ⟨Nat.lt_succ_self _, Nat.le_refl _, by simp [l], by change 0 + raw.length ≤ PROTO_LEN_CAP; omega,
            hpa_in, hsa_in, Nat.le_refl _, Nat.le_refl _, rfl⟩
        dsimp only [P063Ctx.loopState, l]; ipm frame)
    dsimp only [tailF]; rw [show (curPtr + 8#64) + 8#64 = curPtr + 16#64 by bv_omega]; ipm frame

end

end LibsignalBinary.Proofs.Protocol.SessionRecord4
