/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
import ProofLib.Arm64.IPM
import ProofLib.Arm64.V5
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMerge1a
import LibsignalBinary.Proofs.Protocol.SessionMerge1
import LibsignalBinary.Proofs.Protocol.SessionMerge3a
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import GeneratedLean.VDec.ProtoV5ChainMergeDecomp
import LibsignalBinary.Proofs.Common.IpmBalance
import LibsignalBinary.Proofs.Common.FastSep
meta import Lean

/-!
# Unified `P031` (`Chain::merge`) ProofLib V5 Proof & `AbiCallOk` (`Protocol.SessionMerge3`)

Completes `prost::encoding::message::merge::<Chain, &mut &[u8]>` (`P031`, `634` insns) via
`ProofLib.Arm64.V5` (`GeneratedLean.VDec.ProtoV5ChainMergeDecomp`), proving unified
`chain_merge_unified_ok` over `ProtoMergeEnv` and `ChainCapMode`, and instantiating
`chain_merge_plus128_ok` and `chain_merge_atom_ok` via `ProtoMergeEnv.ofMallocng`,
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.SessionMerge3

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
local macro "cm_bv_orig" : tactic => `(tactic| bv_omega)
open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk StackBelow MachineRegs SepProp SepPersistent Dfrac Entails Reaches
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit regsOwn
  ptsToUninit_add pure_sepConj_intro_left pure_sepConj_elim_left sepExists_intro sepExists_mono
  sepExists_sepConj_left sepConj_mono_right sepForall_elim sepImp_elim
)
open AtomSep.ABI.V2 (
  CallSig CallSpec FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_noVeneers
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey mergeBytes)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx
  decodeVarintSlowSym decodeErrorFromKindSym decodeErrorPushSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord ProstKindNonOwning ProstStackEntry ProstDecodeErrorInnerOwn
  RustVecU8Own ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn
  VecProtoMessageKeyOwn ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  SliceRefOwn prostDecodeErrorFromCallSpec prostDecodeErrorPushCallSpec
  prostPushCapAfter prostPushPhysAfter prostPushSlotsAfter
  ProstPushBudgetOk ProstGrowBudgetOk prostRawVecGrowOneCap
  prostGrowPhysAfter prostGrowSlotsAfter
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProstBufCursorOwn ProstDecodeErr0Own prostDecodeErr0Own_peek_nz
)
open LibsignalBinary.Proofs.Protocol.AllocGrow (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp ofNat64_toNat)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (
  PROTO_LEN_CAP emptyChainKey emptyMessageKey decodeSubmessageLoop mergeLengthDelimited
  mergeInt32 mergeMessageKeyField mergeChainKeyField mergeChainField mergeChain skipUnknownAt
  chainMergePhys chainMergeSlots mergeBytes_some_drop
  mergeLengthDelimited_some_drop skipField_some_drop
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (
  ProstDecodeErrLeOwn mergeChainField_some_drop decodeVarint_fast1
  prostDecodeErrLe_of_err0 prostKindNonOwning_of_word
  reloc_protoMessageKey protoMessageKeySliceOwn_append drop_chain
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  ProtocolMergeExtDeps chainMergeAtom chainMergeSubStack chainMergeSpec
  ofNat64_eq_zero_iff freeBlockNoRefundSpec dealloc_no_refund_ok
  prostDecodeErrLe_of_inner0 prostDecodeErrLe_after_push
  decodeKey_none_of_hi32 decodeKey_none_of_wt_ge6 decodeKey_none_of_tag0 decodeKey_some_of_valid
)
open LibsignalBinary.Proofs.Protocol.SessionMerge3a (
  decodeVarint_len_drop relocAny_mkSlice
  leBytes128_of_len16 leBytes64_of_len8 split_bytes_104 ptsTo_chunks_104 uninit_chunks_104
  madd_104_eq
)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (proto_cap_lt64)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (
  ptsTo_sub_cons_u8 fast1_cursor_advance_u64 slice_varint_cursor_advance_u64
  pack_cursor_u64 pack_empty_vec_u8 decodeKey_none_of_varint_none
)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  genLoopCost genDelimitedCost ChainCapMode exactVecCap exactVecCap_ge_four_of_pos uAllocStack
  VecProtoMessageKeyExactCapOwn ProtoChainModeOwn protoChainModeOwn_to_own
  protoChainModeOwn_eq pack_chain_mode_fields pack_chain_mode_with_ck
  pack_chain_mode_after_push unpack_chain_mode_for_push
  uSubDecodeVarintSliceSpec uSubDecodeVarintSlowSpec uSubInt32MergeSpec
  uSubBytesMergeSpec uSubSkipFieldSpec uGrow104FreshSpec uGrow104GrowSpec
  ProtoMergeEnv ofMallocng_chainMergeP_eq ofMallocng_chainMergeS_eq uChainMergeSpec
)
open ProofLib.V4 (AllocaId BlockId CallConv CallConvId SymId Val V4CallSpec wpBlockTerm wpOps)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx Arm64CallCfg arm64V4Arch aapcs64CallConv callConvToCallSig?
  FrameChunksAbLayout
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg MidFn MidBlockCtx progArch wpProgCall midAllocaRes)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr aapcs64GprVals
  wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr1 wpProgOps_call_ext_gpr2
  wpBlockTerm_mono_sep wpBlockTerm_frame_r
)
open LibsignalBinary.Generated.Protocol (
  rNvNtNtCslxaXlBbp2xk_5prost8encoding6varint19decode_varint_sliceAtomId
  rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECsaH01afIOROt_18libsignal_protocolAtomId
  rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECsaH01afIOROt_18libsignal_protocolAtomId
  rINvNtNtCslxaXlBbp2xk_5prost8encoding5int325mergeQRShECsaH01afIOROt_18libsignal_protocolAtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_47AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_48AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_49AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_50AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_51AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_83AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_93AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_110AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_111AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_112AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_113AtomId
  cst8_offf8AtomId cst4_off0AtomId
)
open GeneratedLean.VDec.ProtoV5ChainMergeDecomp (
  chainMerge_cc chainMerge_ccTable chainMerge_hints chainMerge_l2 chainMerge_lowerSoundWith
)

attribute [local irreducible] chainMergeSubStack

public theorem stackBelow_peek (sp : BitVec 64) (n : Nat) :
    StackBelow sp n ⊢ ⌜n ≤ sp.toNat⌝ ∗ StackBelow sp n := by
  have h := AtomSep.stackBelow_split_bottom (sp := sp) (cap := n) (need := n) (Nat.le_refl n)
  rw [Nat.sub_self, AtomSep.ptsToUninit_zero] at h
  conv_lhs => rw [h]
  sep_frame

/-! ## 1. V5 `MidProg` Linking, External Call Combinators, & Local Helpers -/

private def cmEntrySym : SymId := 100

private def cmSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr rNvNtNtCslxaXlBbp2xk_5prost8encoding6varint19decode_varint_sliceAtomId
  | 1 => pl.symAddr decodeErrorFromKindSym
  | 2 => pl.atomAddr rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECsaH01afIOROt_18libsignal_protocolAtomId
  | 3 => pl.atomAddr rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECsaH01afIOROt_18libsignal_protocolAtomId
  | 4 => pl.atomAddr rINvNtNtCslxaXlBbp2xk_5prost8encoding5int325mergeQRShECsaH01afIOROt_18libsignal_protocolAtomId
  | 5 => pl.symAddr decodeVarintSlowSym
  | 6 => pl.symAddr "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBU_"
  | 7 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_47AtomId
  | 8 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_50AtomId
  | 9 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
  | 10 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_51AtomId
  | 11 => pl.symAddr decodeErrorPushSym
  | 12 => pl.atomAddr cst8_offf8AtomId
  | 13 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_83AtomId
  | 14 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_93AtomId
  | 15 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_49AtomId
  | 16 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_48AtomId
  | 17 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_110AtomId
  | 18 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_112AtomId
  | 19 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_111AtomId
  | 20 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_113AtomId
  | 21 => pl.atomAddr cst4_off0AtomId
  | 100 => pl.atomAddr chainMergeAtom.id
  | _ => 0#64

private def cmStackOf (mcs : Nat) (s : SymId) : Nat :=
  if s = cmEntrySym then 256 + mcs else mcs

private def cmExt (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (mcs : Nat) : Arm64EnvCtx where
  symAddr := cmSymAddr pl
  callConvs := chainMerge_ccTable
  calls := fun sym ccId sp =>
    ∀ (cc : CallConv Arm64Loc) (sig : CallSig),
      chainMerge_ccTable.lookup ccId = some cc →
      callConvToCallSig? cc (cmStackOf mcs sym) .sysv = some sig →
      ctx ⊢ FnSpecAt onExit (cmSymAddr pl sym) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig sp)
  callsInd := fun _ _ _ => False

private theorem cm_allocas : chainMerge_l2.allocas = [{ size := 160, align := 16 }] :=
  (ProofLib.V4.L2.raiseFn_meta .erased _ _).2.2

private theorem cm_entry_id : chainMerge_l2.entry = 0 :=
  (ProofLib.V4.L2.raiseFn_meta .erased _ _).2.1

private def cmProg : MidProg :=
  MidProg.add MidProg.empty cmEntrySym
    { fn := chainMerge_l2
      cc := 0
      abPred := FrameChunksAbLayout chainMerge_hints.frameSize chainMerge_hints.chunks }

private theorem cmProg_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (mcs : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded chainMergeAtom pl) :
    Arm64ProgLinked onExit ctx cmProg (cmExt onExit pl ctx mcs) (cmStackOf mcs) .sysv := by
  have hExt : Arm64ExtSound onExit ctx (cmExt onExit pl ctx mcs) (cmStackOf mcs) .sysv :=
    fun _ _ _ _ _ hCall hLk hSig => hCall _ _ hLk hSig
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl ?_
  intro envCtx hSymEq _ hCcEq hEnvCalls
  refine chainMerge_lowerSoundWith onExit pl ctx envCtx mcs (fun _ => mcs) hcode hven
    (fun _ _ => Nat.le_refl _) ?_ ?_
  · intro desc calleeCc sig spec hMem hLk hSig hCall
    have hTarget : pl.isUndefWeakTarget desc.target = false ∧
        pl.resolveTarget desc.target desc.addend = cmSymAddr pl desc.sym ∧
        cmStackOf mcs desc.sym = mcs ∧ desc.flavor = .sysv := by
      simp only [chainMerge_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, by simp [cmSymAddr, decodeErrorFromKindSym, decodeVarintSlowSym, decodeErrorPushSym], rfl, rfl⟩
    refine ⟨hTarget.1, ?_⟩
    rw [hTarget.2.1]
    exact hEnvCalls desc.sym desc.ccId calleeCc sig spec hLk (by rw [hTarget.2.2.1, ← hTarget.2.2.2]; exact hSig) hCall
  · intro desc hMem
    rw [hSymEq]
    simp only [chainMerge_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [cmExt, cmSymAddr]

private def mkGprRegs (xs : List (BitVec 64)) : MachineRegs :=
  { (default : MachineRegs) with
    x0 := xs.getD 0 0#64
    x1 := xs.getD 1 0#64
    x2 := xs.getD 2 0#64
    x3 := xs.getD 3 0#64
    x4 := xs.getD 4 0#64 }

private theorem callConvToCallSig?_aapcs64 (nArgs nRets sn : Nat) (hA : nArgs ≤ 8) (hR : nRets ≤ 8) :
    callConvToCallSig? (aapcs64CallConv nArgs nRets 0 0 false) sn .sysv =
      some (CallSig.c nArgs nRets sn .sysv) := by
  have h : nArgs ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8] := by simp; omega
  have hr : nRets ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8] := by simp; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem cmExt_of_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat}
    {sym : SymId} {ccId : CallConvId} {nArgs nRets : Nat}
    {abiSpec : AbiSpec} {preFn : List (BitVec 64) → SepProp}
    {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    (hSymNe : sym ≠ cmEntrySym)
    (hCc : chainMerge_ccTable.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hStack : abiSpec.stackNeed ≤ mcs)
    (hPre : ∀ rb : MachineRegs, preFn (aapcs64GprVals nArgs rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢ postFn (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb'))
    (hOk : AbiCallOk onExit (cmSymAddr pl sym) ctx abiSpec .sysv)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    (cmExt onExit pl ctx mcs).calls sym ccId (mkV4GprSpec ccId nArgs nRets preFn postFn) := by
  intro cc sig hLk hSig
  rw [hCc] at hLk; cases hLk
  have hcm : cmStackOf mcs sym = mcs := by unfold cmStackOf; simp [hSymNe]
  rw [hcm, callConvToCallSig?_aapcs64 nArgs nRets mcs hA hR] at hSig
  cases hSig
  exact FnSpecAt.ofAbiCallOk hStack hPre hPost hOk hA hR

private theorem wand_elim_r {P Q : SepProp} : (P ∗ (P -∗ Q)) ⊢ Q := by
  ipm enter as [hp, hw]; ipm goal apply hyp hw; ipm goal exact hp

private theorem ipm_ext_call_gpr0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat} {ab : AllocaId → BitVec 64}
    {sym : SymId} {ccId : CallConvId} {nArgs : Nat} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    {abiSpec : AbiSpec} {xs : List (BitVec 64)}
    (hNone : cmProg.fns sym = none) (hSymNe : sym ≠ cmEntrySym)
    (hCc : chainMerge_ccTable.lookup ccId = some (aapcs64CallConv nArgs 0 0 0 false))
    (hStack : abiSpec.stackNeed ≤ mcs)
    (hPreEq : ∀ rb, abiSpec.pre (mkGprRegs (aapcs64GprVals nArgs rb)) ⊢ abiSpec.pre rb)
    (hPostEq : ∀ rb rb', abiSpec.post rb rb' ⊢ abiSpec.post (mkGprRegs (aapcs64GprVals nArgs rb)) (mkGprRegs []))
    (hOk : AbiCallOk onExit (cmSymAddr pl sym) ctx abiSpec .sysv)
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nArgs) (hA : nArgs ≤ 8 := by omega) :
    (abiSpec.pre (mkGprRegs xs) ∗
      (abiSpec.post (mkGprRegs xs) (mkGprRegs []) -∗
        wpOps (progArch arm64V4Arch .erased cmProg (cmExt onExit pl ctx mcs) { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (cmExt onExit pl ctx mcs) { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k)) ⊢
      wpOps (progArch arm64V4Arch .erased cmProg (cmExt onExit pl ctx mcs) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (cmExt onExit pl ctx mcs) { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.call sym ccId argVars :: rest) env k :=
  wpProgOps_call_ext_gpr0 hNone
    (cmExt_of_abiCallOk (preFn := fun xs => abiSpec.pre (mkGprRegs xs))
      (postFn := fun xs rs => abiSpec.post (mkGprRegs xs) (mkGprRegs rs))
      hSymNe hCc hStack hPreEq (fun rb rb' => hPostEq rb rb') hOk hA (by omega))
    hArgs hLen Entails.rfl wand_elim_r

private theorem ipm_ext_call_gpr1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat} {ab : AllocaId → BitVec 64}
    {sym : SymId} {ccId : CallConvId} {nArgs : Nat} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    {abiSpec : AbiSpec} {xs : List (BitVec 64)}
    (hNone : cmProg.fns sym = none) (hSymNe : sym ≠ cmEntrySym)
    (hCc : chainMerge_ccTable.lookup ccId = some (aapcs64CallConv nArgs 1 0 0 false))
    (hStack : abiSpec.stackNeed ≤ mcs)
    (hPreEq : ∀ rb, abiSpec.pre (mkGprRegs (aapcs64GprVals nArgs rb)) ⊢ abiSpec.pre rb)
    (hPostEq : ∀ rb rb', abiSpec.post rb rb' ⊢ abiSpec.post (mkGprRegs (aapcs64GprVals nArgs rb)) (mkGprRegs [rb'.x0]))
    (hOk : AbiCallOk onExit (cmSymAddr pl sym) ctx abiSpec .sysv)
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nArgs) (hA : nArgs ≤ 8 := by omega) :
    (abiSpec.pre (mkGprRegs xs) ∗
      (∀ₛ r0 : BitVec 64, abiSpec.post (mkGprRegs xs) (mkGprRegs [r0]) -∗
        wpOps (progArch arm64V4Arch .erased cmProg (cmExt onExit pl ctx mcs) { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (cmExt onExit pl ctx mcs) { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k)) ⊢
      wpOps (progArch arm64V4Arch .erased cmProg (cmExt onExit pl ctx mcs) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (cmExt onExit pl ctx mcs) { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.call sym ccId argVars :: rest) env k :=
  wpProgOps_call_ext_gpr1 hNone
    (cmExt_of_abiCallOk (preFn := fun xs => abiSpec.pre (mkGprRegs xs))
      (postFn := fun xs rs => abiSpec.post (mkGprRegs xs) (mkGprRegs rs))
      hSymNe hCc hStack hPreEq (fun rb rb' => hPostEq rb rb') hOk hA (by omega))
    hArgs hLen Entails.rfl (fun r0 => by
      ipm enter as [hp, hw]; ipm have hw from hyp hw with [val r0]; ipm goal apply hyp hw; ipm goal exact hp)

private theorem ipm_ext_call_gpr2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat} {ab : AllocaId → BitVec 64}
    {sym : SymId} {ccId : CallConvId} {nArgs : Nat} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    {abiSpec : AbiSpec} {xs : List (BitVec 64)}
    (hNone : cmProg.fns sym = none) (hSymNe : sym ≠ cmEntrySym)
    (hCc : chainMerge_ccTable.lookup ccId = some (aapcs64CallConv nArgs 2 0 0 false))
    (hStack : abiSpec.stackNeed ≤ mcs)
    (hPreEq : ∀ rb, abiSpec.pre (mkGprRegs (aapcs64GprVals nArgs rb)) ⊢ abiSpec.pre rb)
    (hPostEq : ∀ rb rb', abiSpec.post rb rb' ⊢ abiSpec.post (mkGprRegs (aapcs64GprVals nArgs rb)) (mkGprRegs [rb'.x0, rb'.x1]))
    (hOk : AbiCallOk onExit (cmSymAddr pl sym) ctx abiSpec .sysv)
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nArgs) (hA : nArgs ≤ 8 := by omega) :
    (abiSpec.pre (mkGprRegs xs) ∗
      (∀ₛ r0 : BitVec 64, ∀ₛ r1 : BitVec 64, abiSpec.post (mkGprRegs xs) (mkGprRegs [r0, r1]) -∗
        wpOps (progArch arm64V4Arch .erased cmProg (cmExt onExit pl ctx mcs) { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (cmExt onExit pl ctx mcs) { tlsBase := 0#64 } ab (fun o _ => onExit o)
          rest (.int .w64 r1 :: .int .w64 r0 :: env) k)) ⊢
      wpOps (progArch arm64V4Arch .erased cmProg (cmExt onExit pl ctx mcs) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (cmExt onExit pl ctx mcs) { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.call sym ccId argVars :: rest) env k :=
  wpProgOps_call_ext_gpr2 hNone
    (cmExt_of_abiCallOk (preFn := fun xs => abiSpec.pre (mkGprRegs xs))
      (postFn := fun xs rs => abiSpec.post (mkGprRegs xs) (mkGprRegs rs))
      hSymNe hCc hStack hPreEq (fun rb rb' => hPostEq rb rb') hOk hA (by omega))
    hArgs hLen Entails.rfl (fun r0 r1 => by
      ipm enter as [hp, hw]; ipm have hw from hyp hw with [val r0, val r1]; ipm goal apply hyp hw; ipm goal exact hp)

/-! ### Local SL & Pure Helpers (Replacing Legacy `ProtoVDecCommon`) -/

private theorem u_split (p : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64 := by omega) :
    ptsToUninit p (m + n) ⊢ ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n :=
  Entails.of_eq (ptsToUninit_add h)

private theorem u_join (p : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64 := by omega) :
    (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) ⊢ ptsToUninit p (m + n) :=
  Entails.of_eq (ptsToUninit_add h).symm

private theorem uninit_join_eq {p q : BitVec 64} {m n : Nat}
    (hq : q = p + BitVec.ofNat 64 m) (h : m + n ≤ 2 ^ 64) :
    (ptsToUninit p m ∗ ptsToUninit q n) = ptsToUninit p (m + n) := by
  subst hq; exact (ptsToUninit_add h).symm

local macro "close_uninit_split" : tactic => `(tactic| (
  repeat (first
    | rw [uninit_join_eq (by bv_omega) (by omega)]
    | rw [← AtomSep.sepConj_assoc])))

private theorem vec_uninit_join {p : BitVec 64} {len cap : Nat}
    (hle : len ≤ cap) (hbd : p.toNat + cap ≤ 2 ^ 64) :
    (ptsToUninit p len ∗ ptsToUninit (p + BitVec.ofNat 64 len) (cap - len)) ⊢ ptsToUninit p cap :=
  Entails.trans (u_join p len (cap - len) (by omega))
    (Entails.of_eq (congrArg (ptsToUninit p) (Nat.add_sub_cancel' hle)))

private theorem forget_ptsTo {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n :=
  AtomSep.stackFrame_ptsTo_to_uninit_len h

private theorem forget_u64 (p v : BitVec 64) : ptsTo p .full (leBytes64 v) ⊢ |==> ptsToUninit p 8 :=
  forget_ptsTo (AtomSep.Pure.leBytes64_length v)

private theorem forget_u32 (p : BitVec 64) (v : BitVec 32) : ptsTo p .full (leBytes32 v) ⊢ |==> ptsToUninit p 4 :=
  forget_ptsTo (AtomSep.Pure.leBytes32_length v)

private theorem forget_u64_pair (p v0 v1 : BitVec 64) :
    (ptsTo p .full (leBytes64 v0) ∗ ptsTo (p + 8#64) .full (leBytes64 v1)) ⊢ |==> ptsToUninit p 16 :=
  Entails.trans (ProofLib.Arm64.V5.bupd_pair (forget_u64 p v0) (forget_u64 (p + 8#64) v1))
    (AtomSep.bupd_mono (u_join p 8 8))

private theorem forget_sliceRef (p d : BitVec 64) (len : Nat) :
    SliceRefOwn p d len ⊢ |==> ptsToUninit p 16 :=
  forget_u64_pair p d (BitVec.ofNat 64 len)

private theorem forget_cursor (bp sl d : BitVec 64) (cur : List (BitVec 8)) :
    ProstBufCursorOwn bp sl d cur ⊢ |==> (ptsTo bp .full (leBytes64 sl) ∗ ptsToUninit sl 16) := by
  dsimp only [ProstBufCursorOwn, ptsToU64]
  ipm enter as [pure _, [hbp, [hs0, hs1]]]
  ipm update hsl consuming [hs0, hs1] by forget_u64_pair sl d (BitVec.ofNat 64 cur.length)
  ipm update intro
  ipm frame

private theorem forget_vec_hdr (p capVal ptr lenVal : BitVec 64) :
    (ptsTo p .full (leBytes64 capVal) ∗ ptsTo (p + 8#64) .full (leBytes64 ptr) ∗
      ptsTo (p + 16#64) .full (leBytes64 lenVal)) ⊢ |==> ptsToUninit p 24 := by
  ipm enter as [h0, [h1, h2]]
  ipm update u0 consuming h0 by forget_u64 p capVal
  ipm update u1 consuming h1 by forget_u64 (p + 8#64) ptr
  ipm update u2 consuming h2 by forget_u64 (p + 16#64) lenVal
  ipm update intro
  ipm have u consuming [u0, u1, u2] by (Entails.of_eq (by close_uninit_split :
    (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) = ptsToUninit p 24))
  ipm goal exact u

private theorem forget_res24 (p : BitVec 64) (tag0 : BitVec 32) (v1 : BitVec 64)
    (bs16 : List (BitVec 8)) (rem : Nat) (h16 : bs16.length = 8) (hrem : 24 + rem ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes32 tag0) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32) ∗
      ptsTo (p + 8#64) .full (leBytes64 v1) ∗ ptsTo (p + 16#64) .full bs16 ∗
      ptsToUninit (p + 24#64) rem) ⊢ |==> ptsToUninit p (24 + rem) := by
  ipm enter as [h0, [h4, [h8, [h16m, hr]]]]
  ipm update u0 consuming h0 by forget_u32 p tag0
  ipm update u4 consuming h4 by forget_u32 (p + 4#64) 0#32
  ipm update u8 consuming h8 by forget_u64 (p + 8#64) v1
  ipm update u16 consuming h16m by forget_ptsTo h16
  ipm update intro
  have hj : (ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 4 ∗ ptsToUninit (p + 8#64) 8 ∗
      ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) rem) = ptsToUninit p (24 + rem) := by
    rw [← AtomSep.sepConj_assoc, uninit_join_eq (by bv_omega) (by omega),
      ← AtomSep.sepConj_assoc, uninit_join_eq (by bv_omega) (by omega),
      ← AtomSep.sepConj_assoc, uninit_join_eq (by bv_omega) (by omega),
      uninit_join_eq (by bv_omega) (by omega)]
  ipm have u consuming [u0, u4, u8, u16, hr] by (Entails.of_eq hj)
  ipm goal exact u

private theorem ptsTo_join_u64 (p w : BitVec 64) (bs : List (BitVec 8)) (h : bs.length + 8 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 w) ∗ ptsTo (p + 8#64) .full bs) = ptsTo p .full (leBytes64 w ++ bs) := by
  have hlen : (leBytes64 w).length = 8 := AtomSep.Pure.leBytes64_length w
  have hsp := AtomSep.ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w) (bs2 := bs) (by omega)
  simpa [hlen] using hsp.symm

private theorem pack_kind_word (p : BitVec 64) {k : Nat} {w : BitVec 64} {pad : List (BitVec 8)}
    (hpad : pad.length = 40) (hk : k < 11) (hw : w = speTagBaseWord + BitVec.ofNat 64 k) :
    (ptsTo p .full (leBytes64 w) ∗ ptsTo (p + 8#64) .full pad) ⊢
      ∃ₛ kb : List (BitVec 8), ⌜kb.length = 48 ∧ ProstKindNonOwning kb⌝ ∗ ptsTo p .full kb := by
  ipm enter as [hwM, hpM]
  ipm goal exists (leBytes64 w ++ pad)
  ipm goal split
  · exact ⟨by simp [AtomSep.Pure.leBytes64_length, hpad], prostKindNonOwning_of_word pad hpad hk hw⟩
  · ipm have hkb consuming [hwM, hpM] by (Entails.of_eq (ptsTo_join_u64 p w pad (by omega)))
    ipm goal exact hkb

private theorem pack_kind_pair (p : BitVec 64) {k : Nat} {w0 w1 : BitVec 64} {pad32 : List (BitVec 8)}
    (hpad32 : pad32.length = 32) (hk : k < 11) (hw : w0 = speTagBaseWord + BitVec.ofNat 64 k) :
    (ptsTo p .full (leBytes64 w0) ∗ ptsTo (p + 8#64) .full (leBytes64 w1) ∗
      ptsTo (p + 16#64) .full pad32) ⊢
      ∃ₛ kb : List (BitVec 8), ⌜kb.length = 48 ∧ ProstKindNonOwning kb⌝ ∗ ptsTo p .full kb := by
  have hj1 := ptsTo_join_u64 (p + 8#64) w1 pad32 (by omega)
  rw [show (p + 8#64) + 8#64 = p + 16#64 by bv_omega] at hj1
  ipm enter as [h0, [h1, h2]]
  ipm have hpad40 consuming [h1, h2] by (Entails.of_eq hj1)
  ipm goal apply by (pack_kind_word p (pad := leBytes64 w1 ++ pad32)
    (by simp only [List.length_append, AtomSep.Pure.leBytes64_length, hpad32]) hk hw)
  ipm frame

private theorem pack_kind_wt (p : BitVec 64) {k : Nat} {w : BitVec 64} (b0 b1 : BitVec 8)
    {pad38 : List (BitVec 8)} (hpad38 : pad38.length = 38)
    (hk : k < 11) (hw : w = speTagBaseWord + BitVec.ofNat 64 k) :
    (ptsTo p .full (leBytes64 w) ∗ ptsTo (p + 8#64) .full [b0] ∗ ptsTo (p + 9#64) .full [b1] ∗
      ptsTo (p + 10#64) .full pad38) ⊢
      ∃ₛ kb : List (BitVec 8), ⌜kb.length = 48 ∧ ProstKindNonOwning kb⌝ ∗ ptsTo p .full kb := by
  have h1 : (ptsTo (p + 9#64) .full [b1] ∗ ptsTo (p + 10#64) .full pad38) =
      ptsTo (p + 9#64) .full (b1 :: pad38) := by
    have hsp := AtomSep.ptsTo_append (addr := p + 9#64) (dq := .full) (bs1 := [b1]) (bs2 := pad38) (by simp [hpad38])
    simp only [List.length_singleton, List.singleton_append] at hsp
    rw [show (p + 9#64) + 1#64 = p + 10#64 by bv_omega] at hsp
    exact hsp.symm
  have h2 : (ptsTo (p + 8#64) .full [b0] ∗ ptsTo (p + 9#64) .full (b1 :: pad38)) =
      ptsTo (p + 8#64) .full (b0 :: b1 :: pad38) := by
    have hsp := AtomSep.ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := [b0]) (bs2 := b1 :: pad38) (by simp [hpad38])
    simp only [List.length_singleton, List.singleton_append] at hsp
    rw [show (p + 8#64) + 1#64 = p + 9#64 by bv_omega] at hsp
    exact hsp.symm
  ipm enter as [h0, [hb0, [hb1, hpad]]]
  ipm have h39 consuming [hb1, hpad] by (Entails.of_eq h1)
  ipm have h40 consuming [hb0, h39] by (Entails.of_eq h2)
  ipm goal apply by (pack_kind_word p (k := k) (pad := b0 :: b1 :: pad38) (by simp [hpad38]) hk hw)
  ipm frame

private theorem ptsToU64_lo_split (p : BitVec 64) (v : BitVec 32) (hv : v = 0#32 ∨ v = 1#32) :
    ptsTo p .full (leBytes64 (v.zeroExtend 64)) =
      (ptsTo p .full (leBytes32 v) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32)) := by
  have hle : leBytes64 (v.zeroExtend 64) = leBytes32 v ++ leBytes32 0#32 := by
    rcases hv with rfl | rfl <;> decide +kernel
  rw [hle]
  have hsp := AtomSep.ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 v) (bs2 := leBytes32 0#32)
    (by simp [AtomSep.Pure.leBytes32_length])
  simpa [AtomSep.Pure.leBytes32_length] using hsp

private theorem unpack_vec_u8 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Own block p .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ ptr : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptr ≠ 0#64 ∧ ptr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
        ptsTo (p + 8#64) .full (leBytes64 ptr) ∗
        ptsTo (p + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        (if cap = 0 then emp else ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap) := by
  unfold RustVecU8Own ptsToU64
  ipm enter as [exists cap, [exists ptr, [pure hP, [h0, [h1, [h2, hrest]]]]]]
  ipm goal exists cap, ptr
  ipm goal split; · exact hP
  by_cases hc : cap = 0
  · subst hc; simp only [↓reduceIte]; ipm ctx clear [hrest]; ipm frame
  · simp only [hc, ↓reduceIte]; ipm frame

private theorem ptsTo_focus_cur_last (dataPtr : BitVec 64) (dq : Dfrac) (bs cur : List (BitVec 8))
    (hne : cur ≠ []) (hcur_le : cur.length ≤ bs.length)
    (hdrop : cur = bs.drop (bs.length - cur.length)) (hbs_lt64 : bs.length < 2 ^ 64) :
    ptsTo dataPtr dq bs =
      (ptsTo dataPtr dq (bs.take (bs.length - 1)) ∗
        ptsTo (dataPtr + BitVec.ofNat 64 (bs.length - 1)) dq [cur.getLast hne]) := by
  have hpos : 1 ≤ bs.length := by cases cur with | nil => exact absurd rfl hne | cons _ _ => simp at hcur_le; omega
  have hlast : bs.drop (bs.length - 1) = [cur.getLast hne] := by
    have hbs_ne : bs ≠ [] := List.ne_nil_of_length_pos (by omega)
    have h1 : cur.getLast hne = bs.getLast hbs_ne := by
      have hcur_pos : 0 < cur.length := List.length_pos_of_ne_nil hne
      have := congrArg (fun l => l[cur.length - 1]?) hdrop
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_drop,
        List.getElem?_eq_getElem (by omega)] at this
      rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
      have hidx : bs.length - cur.length + (cur.length - 1) = bs.length - 1 := by omega
      simp only [hidx, Option.some.injEq] at this
      exact this
    rw [h1, List.getLast_eq_getElem]
    rw [List.drop_eq_getElem_cons (by omega), show bs.length - 1 + 1 = bs.length by omega, List.drop_length]
  have hsp := AtomSep.ptsTo_split_prefix (addr := dataPtr) (dq := dq) (bs := bs) (n := bs.length - 1)
    (by omega) (by omega)
  rwa [hlast] at hsp

private theorem cur_last_eq_sub (dataPtr : BitVec 64) {n m : Nat} (h1 : 1 ≤ m) (hm : m ≤ n) :
    dataPtr + BitVec.ofNat 64 (n - m) + BitVec.ofNat 64 m + 18446744073709551615#64 =
      dataPtr + BitVec.ofNat 64 (n - 1) := by
  have hsub : BitVec.ofNat 64 n + 18446744073709551615#64 = BitVec.ofNat 64 (n - 1) := by
    have h1' : BitVec.ofNat 64 n + 18446744073709551615#64 = BitVec.ofNat 64 n - 1#64 := by bv_omega
    rw [h1', ← ProofLib.Core.V5.bv64_sub_ofNat (by omega : 1 ≤ n)]
  rw [BitVec.add_assoc dataPtr, ← BitVec.ofNat_add, Nat.sub_add_cancel hm, BitVec.add_assoc dataPtr, hsub]

/-! ## 2. Chain-Specific Pure/SL Helpers & Error-Path `AbiSpec`s -/

private theorem grow_mk_cap_bounds {len capMax : Nat} (hlen : len < capMax)
    (hcapMax : capMax ≤ PROTO_LEN_CAP) (h1 : 1 ≤ len) :
    let newCap := rawVecGrowOneCap len
    len < newCap ∧ newCap < 2 ^ 63 ∧ 104 * newCap < 2 ^ 63 := by
  have hcap_val : PROTO_LEN_CAP = 67108864 := rfl
  dsimp only [rawVecGrowOneCap]
  have hnc_gt : len < (2 * len).max 4 := by rw [Nat.max_eq_max]; omega
  have hnc_le : (2 * len).max 4 ≤ 2 * 67108864 := by rw [Nat.max_eq_max, Nat.max_le]; omega
  have h63 : (2 : Nat) ^ 63 = 9223372036854775808 := rfl
  exact ⟨hnc_gt, by omega, by omega⟩

private theorem pack_mk_own (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (mk : ProtoMessageKeyData) (pad4 : List (BitVec 8))
    (h104 : p.toNat + 104 ≤ 2 ^ 64) (hpad4 : pad4.length = 4) :
    (RustVecU8Own block p .full mk.cipherKey ∗ RustVecU8Own block (p + 24#64) .full mk.macKey ∗
     RustVecU8Own block (p + 48#64) .full mk.iv ∗ RustVecU8Own block (p + 72#64) .full mk.seed ∗
     ptsTo (p + 96#64) .full (leBytes32 mk.index) ∗ ptsTo (p + 100#64) .full pad4) ⊢
      ProtoMessageKeyOwn block p .full mk := by
  unfold ProtoMessageKeyOwn ptsToU32
  ipm enter as [h0, [h1, [h2, [h3, [h4, h5]]]]]
  ipm goal exists pad4; ipm goal split; · exact ⟨h104, hpad4⟩
  ipm frame

private theorem pack_empty_mk (block : BitVec 64 → Nat → SepProp) (ab0 : BitVec 64)
    (hab : ab0.toNat + 160 ≤ 2 ^ 64) (pad4 : List (BitVec 8)) (hpad4 : pad4.length = 4) :
    (ptsTo (ab0 + 8#64) .full (leBytes64 0#64) ∗ ptsTo (ab0 + 16#64) .full (leBytes64 1#64) ∗
     ptsTo (ab0 + 24#64) .full (leBytes128 0#128) ∗
     ptsTo (ab0 + 40#64) .full (leBytes64 1#64) ∗
     ptsTo (ab0 + 48#64) .full (leBytes128 0#128) ∗
     ptsTo (ab0 + 64#64) .full (leBytes64 1#64) ∗
     ptsTo (ab0 + 72#64) .full (leBytes128 0#128) ∗
     ptsTo (ab0 + 88#64) .full (leBytes64 1#64) ∗ ptsTo (ab0 + 96#64) .full (leBytes64 0#64) ∗
     ptsTo (ab0 + 104#64) .full (leBytes32 0#32) ∗ ptsTo (ab0 + 108#64) .full pad4) ⊢
      ProtoMessageKeyOwn block (ab0 + 8#64) .full emptyMessageKey := by
  have hz16 : leBytes128 0#128 = leBytes64 0#64 ++ leBytes64 0#64 := by decide +kernel
  have hsp16 : ∀ (p : BitVec 64),
      ptsTo p .full (leBytes128 0#128) = (ptsTo p .full (leBytes64 0#64) ∗ ptsTo (p + 8#64) .full (leBytes64 0#64)) := fun p => by
    rw [hz16]
    have h := AtomSep.ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64) (by decide +kernel)
    simpa [AtomSep.Pure.leBytes64_length] using h
  have mkV : ∀ (off : Nat), off + 24 ≤ 160 →
      (ptsTo (ab0 + BitVec.ofNat 64 off) .full (leBytes64 0#64) ∗
       ptsTo (ab0 + BitVec.ofNat 64 (off + 8)) .full (leBytes64 1#64) ∗
       ptsTo (ab0 + BitVec.ofNat 64 (off + 16)) .full (leBytes64 0#64)) ⊢
        RustVecU8Own block (ab0 + BitVec.ofNat 64 off) .full [] := fun off h => by
    have hbd : (ab0 + BitVec.ofNat 64 off).toNat + 24 ≤ 2 ^ 64 := by bv_omega
    have h1 := pack_empty_vec_u8 block (ab0 + BitVec.ofNat 64 off) hbd
    simpa only [ptsToU64, BitVec.add_assoc, ← BitVec.ofNat_add] using h1
  ipm enter as [a0, [a1, [z24, [a4, [z48, [a7, [z72, [a10, [a11, [a12, a13]]]]]]]]]]
  ipm have [a2, a3] consuming z24 by (Entails.of_eq (hsp16 (ab0 + 24#64)))
  ipm have [a5, a6] consuming z48 by (Entails.of_eq (hsp16 (ab0 + 48#64)))
  ipm have [a8, a9] consuming z72 by (Entails.of_eq (hsp16 (ab0 + 72#64)))
  rw [show (ab0 + 24#64) + 8#64 = ab0 + 32#64 by bv_omega,
    show (ab0 + 48#64) + 8#64 = ab0 + 56#64 by bv_omega,
    show (ab0 + 72#64) + 8#64 = ab0 + 80#64 by bv_omega]
  ipm have v0 consuming [a0, a1, a2] by (mkV 8 (by omega))
  ipm have v1 consuming [a3, a4, a5] by (mkV 32 (by omega))
  ipm have v2 consuming [a6, a7, a8] by (mkV 56 (by omega))
  ipm have v3 consuming [a9, a10, a11] by (mkV 80 (by omega))
  have h104 : (ab0 + 8#64).toNat + 104 ≤ 2 ^ 64 := by bv_omega
  rw [show ab0 + 32#64 = (ab0 + 8#64) + 24#64 by bv_omega,
    show ab0 + 56#64 = (ab0 + 8#64) + 48#64 by bv_omega,
    show ab0 + 80#64 = (ab0 + 8#64) + 72#64 by bv_omega,
    show ab0 + 104#64 = (ab0 + 8#64) + 96#64 by bv_omega,
    show ab0 + 108#64 = (ab0 + 8#64) + 100#64 by bv_omega]
  ipm goal apply by (pack_mk_own block (ab0 + 8#64) emptyMessageKey pad4 h104 hpad4)
  ipm frame

private theorem cursor_peek_bnd (bp sl d : BitVec 64) (bs : List (BitVec 8)) :
    ProstBufCursorOwn bp sl d bs ⊢ ⌜d.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ProstBufCursorOwn bp sl d bs := by
  dsimp only [ProstBufCursorOwn]
  ipm enter as [pure hP, rest]
  ipm goal split; · exact hP.2.2
  ipm goal split; · exact hP
  ipm goal exact rest

private theorem mergeInt32_some_drop {wt : WireType} {cur cur' : List (BitVec 8)} {v : BitVec 32}
    (h : mergeInt32 wt cur = some (v, cur')) : ∃ k ≤ cur.length, cur' = cur.drop k := by
  unfold mergeInt32 at h
  cases wt <;> simp [CodecsProstSpecs.mergeVarintField] at h
  rcases h with ⟨_, hdv, _⟩
  cases hd : decodeVarint cur with
  | none => simp [hd] at hdv
  | some q =>
    rcases q with ⟨_, r2⟩; simp [hd] at hdv; rcases hdv with ⟨_, rfl⟩
    have ⟨_, _, h3⟩ := decodeVarint_len_drop hd
    exact ⟨cur.length - r2.length, by omega, h3⟩

private theorem mergeBytes_drop {wt : WireType} {cur cur' : List (BitVec 8)} {v : List (BitVec 8)}
    (h : mergeBytes wt cur = some (v, cur')) : ∃ k ≤ cur.length, cur' = cur.drop k := by
  have ⟨k, _, hk, hd⟩ := mergeBytes_some_drop h
  exact ⟨k, hk, hd⟩

set_option hygiene false in
local macro "close_field_drop" : tactic => `(tactic| (
  split at h
  all_goals first
    | (cases hm : mergeInt32 wt cur with
       | none => simp [hm] at h
       | some _ => simp [hm] at h; rcases h with ⟨_, rfl⟩; exact mergeInt32_some_drop hm)
    | (cases hm : mergeBytes wt cur with
       | none => simp [hm] at h
       | some _ => simp [hm] at h; rcases h with ⟨_, rfl⟩; exact mergeBytes_drop hm)
    | (cases hm : skipUnknownAt d tag wt cur with
       | none => simp [hm] at h
       | some r => simp [hm] at h; rcases h with ⟨_, rfl⟩
                   exact skipField_some_drop (2 * cur.length + 2) d tag wt cur r hm)))

private theorem mergeMessageKeyField_some_drop (d : Nat) (mk : ProtoMessageKeyData) (tag : Nat)
    (wt : WireType) (cur : List (BitVec 8)) (mk' : ProtoMessageKeyData) (cur' : List (BitVec 8))
    (h : mergeMessageKeyField d mk tag wt cur = some (mk', cur')) :
    ∃ k ≤ cur.length, cur' = cur.drop k := by
  unfold mergeMessageKeyField at h; close_field_drop

private theorem mergeChainKeyField_some_drop (d : Nat) (ck : ProtoChainKeyData) (tag : Nat)
    (wt : WireType) (cur : List (BitVec 8)) (ck' : ProtoChainKeyData) (cur' : List (BitVec 8))
    (h : mergeChainKeyField d ck tag wt cur = some (ck', cur')) :
    ∃ k ≤ cur.length, cur' = cur.drop k := by
  unfold mergeChainKeyField at h; close_field_drop

private theorem cm_delim_drop_chain {α : Type}
    {f : α → Nat → WireType → List (BitVec 8) → Option (α × List (BitVec 8))}
    (hdrop_f : ∀ s t w r s' r', f s t w r = some (s', r') → ∃ k ≤ r.length, r' = r.drop k)
    {bs cur cur' : List (BitVec 8)} {s s' : α}
    (hcur_le : cur.length ≤ bs.length) (hdrop : cur = bs.drop (bs.length - cur.length))
    (hml : mergeLengthDelimited f .lengthDelimited s cur = some (s', cur')) :
    cur'.length ≤ bs.length ∧ cur' = bs.drop (bs.length - cur'.length) := by
  have ⟨k, _, hk, hdrop'⟩ := mergeLengthDelimited_some_drop hdrop_f hml
  have hdrop'' : cur' = cur.drop (cur.length - cur'.length) := by
    rw [hdrop', List.length_drop, show cur.length - (cur.length - k) = k by omega]
  exact drop_chain hcur_le hdrop (by rw [hdrop', List.length_drop]; omega) hdrop''

private theorem ofNat64_add_one {n : Nat} (_h : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  bv_omega

private theorem bv64_sub_ofNat {n : Nat} {v : BitVec 64} (hn : n < 2 ^ 64) (hle : v.toNat ≤ n) :
    BitVec.ofNat 64 n - v = BitVec.ofNat 64 (n - v.toNat) := by
  bv_omega

private theorem sub_depth_tr32 {v : BitVec 64} {d k : Nat}
    (hv : v.truncate 32 = BitVec.ofNat 32 d) (hd : d < 2 ^ 32) (hk : k ≤ d) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 v - BitVec.ofNat 32 k)).truncate 32 =
      BitVec.ofNat 32 (d - k) := by
  rw [hv]; bv_omega

private theorem key_lt6_of_uge_false_v5 {key : BitVec 64}
    (h : (6#64).ule (key &&& 7#64) = false) :
    key &&& 7#64 < 6#64 := by
  simp only [BitVec.ule, decide_eq_false_iff_not] at h; bv_omega

private theorem key_ge6_of_uge_true_v5 {key : BitVec 64}
    (h : (6#64).ule (key &&& 7#64) = true) :
    6#64 ≤ key &&& 7#64 := by
  simp only [BitVec.ule, decide_eq_true_eq] at h; bv_omega

private theorem decodeSubmessageLoop_len_eq {α : Type}
    (mergeField : α → Nat → WireType → List (BitVec 8) → Option (α × List (BitVec 8)))
    (targetRem : Nat) : ∀ (fuel : Nat) (st st' : α) (cur cur' : List (BitVec 8)),
    decodeSubmessageLoop mergeField targetRem fuel st cur = some (st', cur') →
    cur'.length = targetRem
  | 0, _, _, _, _, h => by simp [decodeSubmessageLoop] at h
  | fuel + 1, st, st', cur, cur', h => by
    simp only [decodeSubmessageLoop] at h
    split at h
    · split at h
      · simp at h; rcases h with ⟨_, rfl⟩; assumption
      · simp at h
    · cases hdk : decodeKey cur with
      | none => simp [hdk] at h
      | some p =>
        rcases p with ⟨⟨tag, wt⟩, cur1⟩; simp only [hdk] at h
        cases hm : mergeField st tag wt cur1 with
        | none => simp [hm] at h
        | some q =>
          rcases q with ⟨st1, cur2⟩; simp only [hm] at h
          exact decodeSubmessageLoop_len_eq mergeField targetRem fuel st1 st' cur2 cur' h

private theorem decodeSubmessageLoop_none_of_dk {α : Type}
    (step : α → Nat → WireType → List (BitVec 8) → Option (α × List (BitVec 8)))
    (rem fuel : Nat) {s : α} {cur : List (BitVec 8)}
    (hnle : ¬ cur.length ≤ rem) (hdk : decodeKey cur = none) :
    decodeSubmessageLoop step rem (fuel + 1) s cur = none := by
  simp [decodeSubmessageLoop, hnle, hdk]

private theorem genLoopCost_none_of_dk {α : Type}
    (step : α → Nat → WireType → List (BitVec 8) → Option (α × List (BitVec 8)))
    (cost : α → Nat → WireType → List (BitVec 8) → Nat)
    (errC rem fuel : Nat) {s : α} {cur : List (BitVec 8)}
    (hnle : ¬ cur.length ≤ rem) (hdk : decodeKey cur = none) :
    genLoopCost step cost errC rem (fuel + 1) s cur = errC := by
  simp [genLoopCost, hnle, hdk]

private theorem decodeSubmessageLoop_step_eq {α : Type}
    (step : α → Nat → WireType → List (BitVec 8) → Option (α × List (BitVec 8)))
    (rem fuel : Nat) {s : α} {cur cur1 : List (BitVec 8)} {tag : Nat} {wt : WireType}
    (hnle : ¬ cur.length ≤ rem) (hdk : decodeKey cur = some ((tag, wt), cur1)) :
    decodeSubmessageLoop step rem (fuel + 1) s cur =
      match step s tag wt cur1 with
      | none => none
      | some (s', cur2) => decodeSubmessageLoop step rem fuel s' cur2 := by
  simp [decodeSubmessageLoop, hnle, hdk]; rfl

private theorem genLoopCost_step_eq {α : Type}
    (step : α → Nat → WireType → List (BitVec 8) → Option (α × List (BitVec 8)))
    (cost : α → Nat → WireType → List (BitVec 8) → Nat)
    (errC rem fuel : Nat) {s : α} {cur cur1 : List (BitVec 8)} {tag : Nat} {wt : WireType}
    (hnle : ¬ cur.length ≤ rem) (hdk : decodeKey cur = some ((tag, wt), cur1)) :
    genLoopCost step cost errC rem (fuel + 1) s cur =
      errC + cost s tag wt cur1 +
      match step s tag wt cur1 with
      | none => 0
      | some (s', cur2) => genLoopCost step cost errC rem fuel s' cur2 := by
  simp [genLoopCost, hnle, hdk]; rfl

private theorem genLoopCost_err_le {α : Type}
    (step : α → Nat → WireType → List (BitVec 8) → Option (α × List (BitVec 8)))
    (cost : α → Nat → WireType → List (BitVec 8) → Nat)
    (errC rem fuel : Nat) (s : α) (cur : List (BitVec 8)) (hnle : ¬ cur.length ≤ rem) :
    errC ≤ genLoopCost step cost errC rem (fuel + 1) s cur := by
  simp only [genLoopCost, hnle, ↓reduceIte]
  cases decodeKey cur with
  | none => exact Nat.le_refl _
  | some p => rcases p with ⟨⟨_, _⟩, _⟩; dsimp only; omega

private theorem genLoopCost_field_le {α : Type}
    (step : α → Nat → WireType → List (BitVec 8) → Option (α × List (BitVec 8)))
    (cost : α → Nat → WireType → List (BitVec 8) → Nat)
    (errC rem fuel : Nat) {s : α} {cur cur1 : List (BitVec 8)} {tag : Nat} {wt : WireType}
    (hnle : ¬ cur.length ≤ rem) (hdk : decodeKey cur = some ((tag, wt), cur1)) :
    errC + cost s tag wt cur1 ≤ genLoopCost step cost errC rem (fuel + 1) s cur := by
  rw [genLoopCost_step_eq step cost errC rem fuel hnle hdk]; omega

private theorem u_dealloc_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (t : Nat) (ht2 : t ≤ 2)
    (ptr : BitVec 64) (req errP errS : Nat) (hpl : ProtocolPlacementCore pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") ctx
      (freeBlockNoRefundSpec (E.ErrHeap t) E.Block ptr req errP errS E.freeStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine E.enter_err_no_alloc (srcTier := t) (targetTier := t) (errPIn := errP) (errSIn := errS)
    (errPOut := errP) (errSOut := errS) (Nat.le_refl _) ht2 (Nat.le_refl _) (Nat.le_refl _)
    (by dsimp only [freeBlockNoRefundSpec]; sep_perm)
    fun mErr paE saE _ _ hBlk _ _ hf _ hmErr hpaE hsaE hHeap => ?_
  have hcall := dealloc_no_refund_ok mErr ptr req paE saE hpl hrt hmErr
  refine Reaches.mono_pre (by dsimp only [freeBlockNoRefundSpec]; rw [hBlk, hf]; sep_perm)
    (Reaches.mono_post (fun _ => by
      dsimp only [freeBlockNoRefundSpec]; rw [hf]
      exact sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (hHeap paE saE hpaE hsaE)))))
      (hcall rb mErr.freeStackNeed hsp (Nat.le_refl _)))

private def uErrFromSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (t : Nat)
    (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa sa : Nat) : AbiSpec where
  stackNeed := 32 + E.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = kindPtr ∧ t ≤ 2 ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ kindBytes.length = 48 ∧
      E.err72P ≤ pa ∧ E.err72S ≤ sa⌝ ∗ ptsTo kindPtr .full kindBytes ∗ E.Heap pa sa
  post := fun _ rb' =>
    ptsTo kindPtr .full kindBytes ∗ ProstDecodeErrorInnerOwn E.Block rb'.x0 kindBytes 0 [] ∗
    E.ErrHeap t (pa - E.err72P) (sa - E.err72S)

private theorem u_err_from_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (t : Nat)
    (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr decodeErrorFromKindSym) ctx
      (uErrFromSpec E t kindPtr kindBytes pa sa) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.mono_pre (by dsimp only [uErrFromSpec]; sep_perm :
      _ ⊢ ⌜rb.x0 = kindPtr ∧ t ≤ 2 ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ kindBytes.length = 48 ∧
        E.err72P ≤ pa ∧ E.err72S ≤ sa⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + E.mallocStackNeed) ∗
          ptsTo kindPtr .full kindBytes ∗ E.Heap pa sa))
    (Reaches.pure_left fun ⟨hx0, ht2, h48, hkb, hpa, hsa⟩ => ?_)
  refine E.enter_err72_from_heap (paCur := pa) (saCur := sa)
    (errPOut := pa - E.err72P) (errSOut := sa - E.err72S)
    (targetTier := t) ht2 (by omega) (by omega) (by sep_perm)
    fun mErr paE saE _ _ hBlk hm _ _ hext _ hpaE hsaE hHeap => ?_
  have hcall := hext.prost_err_from_ok kindPtr .full kindBytes paE saE
  refine Reaches.mono_pre (by
      dsimp only [prostDecodeErrorFromCallSpec]; rw [hm]
      rw [pure_eq_emp ⟨hx0, h48, hkb, by omega, by omega⟩, AtomSep.emp_sepConj]; sep_perm)
    (Reaches.mono_post (fun _ => by
      dsimp only [uErrFromSpec, prostDecodeErrorFromCallSpec]; rw [hBlk, hm]
      exact sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hHeap _ _ (by omega) (by omega))))))))
      (hcall rb (32 + mErr.mallocStackNeed) hsp (Nat.le_refl _)))

private def uErrPushSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (t : Nat)
    (selfPtr boxPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (cap : Nat) (es : List ProstStackEntry) (entry : ProstStackEntry) (errPIn errSIn : Nat) : AbiSpec where
  stackNeed := 176 + Nat.max E.mallocStackNeed E.reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = entry.msgPtr ∧ rb.x2 = entry.msgLen ∧
      rb.x3 = entry.fieldPtr ∧ rb.x4 = entry.fieldLen ∧
      ((cap = 0 ∧ es = [] ∧ t = 0 ∧ E.errPushP ≤ errPIn ∧ E.errPushS ≤ errSIn) ∨
       (cap = 4 ∧ es.length < 4 ∧ t ≤ 1))⌝ ∗
    ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrorInnerOwn E.Block boxPtr kindBytes cap es ∗
    E.ErrHeap t errPIn errSIn
  post := fun _ _ =>
    ptsToU64 selfPtr .full boxPtr ∗
    ProstDecodeErrorInnerOwn E.Block boxPtr kindBytes 4 (es ++ [entry]) ∗
    E.ErrHeap 1 (if cap = 0 then errPIn - E.errPushP else errPIn)
      (if cap = 0 then errSIn - E.errPushS else errSIn)

private theorem u_err_push_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (t : Nat)
    (selfPtr boxPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (cap : Nat) (es : List ProstStackEntry) (entry : ProstStackEntry) (errPIn errSIn : Nat) :
    AbiCallOk onExit (pl.symAddr decodeErrorPushSym) ctx
      (uErrPushSpec E t selfPtr boxPtr kindBytes cap es entry errPIn errSIn) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.mono_pre (by dsimp only [uErrPushSpec]; sep_perm :
      _ ⊢ ⌜rb.x0 = selfPtr ∧ rb.x1 = entry.msgPtr ∧ rb.x2 = entry.msgLen ∧
        rb.x3 = entry.fieldPtr ∧ rb.x4 = entry.fieldLen ∧
        ((cap = 0 ∧ es = [] ∧ t = 0 ∧ E.errPushP ≤ errPIn ∧ E.errPushS ≤ errSIn) ∨
         (cap = 4 ∧ es.length < 4 ∧ t ≤ 1))⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (176 + Nat.max E.mallocStackNeed E.reallocStackNeed) ∗
          ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrorInnerOwn E.Block boxPtr kindBytes cap es ∗
          E.ErrHeap t errPIn errSIn))
    (Reaches.pure_left fun ⟨hx0, hx1, hx2, hx3, hx4, hcase⟩ => ?_)
  have hcall_wrap : ∀ (mErr : MallocngIface onExit pl) (paE saE cap' : Nat) (es' : List ProstStackEntry)
      (hBlk : mErr.Block = E.Block) (hm : mErr.mallocStackNeed = E.mallocStackNeed)
      (hr : mErr.reallocStackNeed = E.reallocStackNeed) (hext : ProtocolMergeExtDeps onExit pl ctx mErr)
      (hbud : ProstPushBudgetOk cap' es'.length paE saE) (hcap4 : prostPushCapAfter cap' es'.length = 4)
      (hpost : mErr.Heap (prostPushPhysAfter cap' es'.length paE) (prostPushSlotsAfter cap' es'.length saE) ⊢
        E.ErrHeap 1 (if cap' = 0 then errPIn - E.errPushP else errPIn)
          (if cap' = 0 then errSIn - E.errPushS else errSIn)),
      Reaches onExit (pl.symAddr decodeErrorPushSym)
        ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp (176 + Nat.max E.mallocStackNeed E.reallocStackNeed) ∗
          ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrorInnerOwn E.Block boxPtr kindBytes cap' es') ∗
          mErr.Heap paE saE)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜AtomSep.CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb.sp (uErrPushSpec E t selfPtr boxPtr kindBytes cap' es' entry errPIn errSIn).stackNeed ∗
          (uErrPushSpec E t selfPtr boxPtr kindBytes cap' es' entry errPIn errSIn).post rb rb') := by
    intro mErr paE saE cap' es' hBlk hm hr hext hbud hcap4 hpost
    refine Reaches.mono_pre (by
        dsimp only [prostDecodeErrorPushCallSpec]; rw [hBlk, hm, hr]
        rw [pure_eq_emp ⟨hx0, hx1, hx2, hx3, hx4, hbud⟩, AtomSep.emp_sepConj]; sep_perm)
      (Reaches.mono_post (fun _ => by
        dsimp only [uErrPushSpec, prostDecodeErrorPushCallSpec]; rw [hBlk, hm, hr, hcap4]
        exact sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hpost))))))
        (hext.prost_err_push_ok selfPtr .full boxPtr kindBytes cap' es' entry paE saE rb _ hsp (Nat.le_refl _)))
  rcases hcase with ⟨rfl, rfl, rfl, hpa, hsa⟩ | ⟨rfl, hlt, ht1⟩
  · refine E.enter_err_from_tier (srcTier := 0) (targetTier := 1) (errPIn := errPIn) (errSIn := errSIn)
      (errPOut := errPIn - E.errPushP) (errSOut := errSIn - E.errPushS)
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by sep_perm)
      fun mErr paE saE _ _ hBlk hm hr _ hext _ hpaE hsaE hHeap => ?_
    have h128 : 32 * Nat.max 4 (2 * 0) = 128 := by decide +kernel
    refine hcall_wrap mErr paE saE 0 [] hBlk hm hr hext ?_ (by decide +kernel) ?_
    · dsimp only [ProstPushBudgetOk, ProstGrowBudgetOk, prostRawVecGrowOneCap]; rw [h128]; exact ⟨by decide +kernel, by omega, by omega⟩
    · dsimp only [prostPushPhysAfter, prostPushSlotsAfter, prostGrowPhysAfter, prostGrowSlotsAfter, prostRawVecGrowOneCap]
      simp only [↓reduceIte, List.length_nil, h128, Nat.lt_irrefl]; exact hHeap _ _ (by omega) (by omega)
  · refine E.enter_err_no_alloc (srcTier := t) (targetTier := 1) (errPIn := errPIn) (errSIn := errSIn)
      (errPOut := errPIn) (errSOut := errSIn) ht1 (by decide +kernel) (Nat.le_refl _) (Nat.le_refl _)
      (by sep_perm) fun mErr paE saE _ _ hBlk hm hr _ hext _ hpaE hsaE hHeap => ?_
    refine hcall_wrap mErr paE saE 4 es hBlk hm hr hext (by dsimp only [ProstPushBudgetOk]; simp [hlt])
      (by simp [prostPushCapAfter, hlt]) ?_
    dsimp only [prostPushPhysAfter, prostPushSlotsAfter]
    simp only [hlt, ↓reduceIte, show ¬((4 : Nat) = 0) by decide +kernel]; exact hHeap paE saE hpaE hsaE

private structure CMCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) where
  mode : ChainCapMode
  depth : Nat
  ab : AllocaId → BitVec 64
  hab : (ab 0).toNat + 160 ≤ 2 ^ 64
  chainPtr : BitVec 64
  bufPtrPtr : BitVec 64
  slicePtr : BitVec 64
  dataPtr : BitVec 64
  dq : Dfrac
  bs : List (BitVec 8)
  hbs_cap : bs.length ≤ PROTO_LEN_CAP
  hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64
  res : Option (ProtoChainData × List (BitVec 8))
  physOut : Nat
  slotsOut : Nat
  hd2 : 2 ≤ depth
  hd32 : depth < 2 ^ 32
  hpl : ProtocolPlacementCore pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl

section CMProofs
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {E : ProtoMergeEnv onExit pl ctx} (c : CMCtx E)

private abbrev CMCtx.mcs : Nat := E.chainSubStack c.depth
private abbrev CMCtx.fp : BitVec 64 := c.ab 0 + 160#64
private abbrev CMCtx.base : BitVec 64 := c.ab 0 + 8#64

private abbrev CMCtx.postBody (rv : List Val) : SepProp :=
  ProofLib.Arm64.V4.Bridges.matchGprList 1 rv fun rs =>
    match c.res with
    | some (ch', bs') =>
      ⌜rs.getD 0 0#64 = 0#64⌝ ∗ ProtoChainModeOwn c.mode E.Block c.chainPtr .full ch' ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - bs'.length)) bs' ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap c.physOut c.slotsOut
    | none =>
      ∃ₛ chErr : ProtoChainData, ProtoChainOwn E.Block c.chainPtr .full chErr ∗
        ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
        ProstDecodeErrLeOwn E.Block 2 (rs.getD 0 0#64) ∗
        E.ErrHeap 1 c.physOut c.slotsOut

private abbrev CMCtx.retPost (rv : List Val) : SepProp :=
  |==> (ptsToUninit (c.ab 0 + 8#64) 152 ∗ c.postBody rv)

private abbrev CMCtx.midCtx : MidBlockCtx arm64V4Arch .erased where
  prog := cmProg
  ext := cmExt onExit pl ctx c.mcs
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := chainMerge_l2
  ab := c.ab
  post := c.retPost
  tailPost := c.retPost

private abbrev CMCtx.wp (bid : BlockId) (args : List Val) : SepProp :=
  c.midCtx.wpBlk bid args

private abbrev CMCtx.loopArgs (targetRem : Nat) (d1 d2 : BitVec 64) : List Val :=
  [.int .w64 c.fp, .int .w64 c.bufPtrPtr, .int .w64 d1, .int .w64 c.chainPtr,
   .int .w64 d2, .int .w64 (BitVec.ofNat 64 targetRem), .int .w64 (c.ab 0 + 8#64), .int .w64 1#64]

private abbrev CMCtx.wtArgs (wtVal : BitVec 64) (targetRem : Nat) (d1 d2 : BitVec 64) : List Val :=
  [.int .w64 c.fp, .int .w64 wtVal, .int .w64 c.bufPtrPtr, .int .w64 d1, .int .w64 c.chainPtr,
   .int .w64 d2, .int .w64 (BitVec.ofNat 64 targetRem), .int .w64 (c.ab 0 + 8#64), .int .w64 1#64]

private abbrev CMCtx.wp19 (targetRem : Nat) (d1 d2 : BitVec 64) : SepProp :=
  c.wp 19 (c.loopArgs targetRem d1 d2)
private abbrev CMCtx.wp45 (targetRem : Nat) (d1 d2 : BitVec 64) : SepProp :=
  c.wp 45 (.int .w64 0#64 :: c.loopArgs targetRem d1 d2)
private abbrev CMCtx.wp60 (targetRem mkRem : Nat) (d1 d2 : BitVec 64) : SepProp :=
  c.wp 60 (c.loopArgs targetRem d1 d2 ++ [.int .w64 (BitVec.ofNat 64 mkRem)])
private abbrev CMCtx.wp102 (outerRem ckRem : Nat) (d1 d2 : BitVec 64) : SepProp :=
  c.wp 102 (c.loopArgs outerRem d1 d2 ++ [.int .w64 (BitVec.ofNat 64 ckRem)])

private abbrev CMCtx.ab0 : SepProp := ptsToUninit (c.ab 0 + 8#64) 152
private abbrev CMCtx.cur (cur : List (BitVec 8)) : SepProp :=
  ProstBufCursorOwn c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur.length)) cur
private abbrev CMCtx.chain (ch : ProtoChainData) : SepProp :=
  ProtoChainModeOwn c.mode E.Block c.chainPtr .full ch
private abbrev CMCtx.mkSlot (mk : ProtoMessageKeyData) : SepProp :=
  ProtoMessageKeyOwn E.Block (c.ab 0 + 8#64) .full mk ∗ ptsToUninit (c.ab 0 + 112#64) 48
private abbrev CMCtx.errBuf : SepProp :=
  ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs
private abbrev CMCtx.state (slot : SepProp) (ch : ProtoChainData) (cur : List (BitVec 8)) (pa sa : Nat) : SepProp :=
  slot ∗ c.chain ch ∗ c.cur cur ∗ ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa
private abbrev CMCtx.errState (slot : SepProp) (ch : ProtoChainData) (extra : SepProp) : SepProp :=
  slot ∗ c.chain ch ∗ c.errBuf ∗ extra
private abbrev CMCtx.sliceBuf (cur : List (BitVec 8)) : SepProp :=
  ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗
  ptsTo c.slicePtr .full (leBytes64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur.length))) ∗
  ptsTo (c.slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 cur.length))
private abbrev CMCtx.errBud (pa sa cP cS : Nat) : Prop :=
  c.res = none ∧ c.physOut ≤ pa - cP ∧ c.slotsOut ≤ sa - cS

private abbrev CMCtx.mkLoop := decodeSubmessageLoop (mergeMessageKeyField (c.depth - 2))
private abbrev CMCtx.mkCostP := genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldP E.errP
private abbrev CMCtx.mkCostS := genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldS E.errS
private abbrev CMCtx.ckLoop := decodeSubmessageLoop (mergeChainKeyField (c.depth - 2))
private abbrev CMCtx.ckCostP := genLoopCost (mergeChainKeyField (c.depth - 2)) E.ckFieldP E.errP
private abbrev CMCtx.ckCostS := genLoopCost (mergeChainKeyField (c.depth - 2)) E.ckFieldS E.errS
private abbrev CMCtx.chLoop := decodeSubmessageLoop (mergeChainField c.depth)
private abbrev CMCtx.chCostP := genLoopCost (mergeChainField c.depth) (E.chainFieldP c.mode c.depth) E.errP
private abbrev CMCtx.chCostS := genLoopCost (mergeChainField c.depth) (E.chainFieldS c.mode c.depth) E.errS
private abbrev CMCtx.cfP := E.chainFieldP c.mode c.depth
private abbrev CMCtx.cfS := E.chainFieldS c.mode c.depth
private abbrev CMCtx.cmP := E.chainMergeP c.mode c.depth
private abbrev CMCtx.cmS := E.chainMergeS c.mode c.depth
private abbrev CMCtx.growP (ch : ProtoChainData) := E.grow104P c.mode ch.messageKeys.length
private abbrev CMCtx.growS (ch : ProtoChainData) := E.grow104S c.mode ch.messageKeys.length
private abbrev CMCtx.tagOk (tag : Nat) (wt : WireType) (ch : ProtoChainData) (cur : List (BitVec 8))
    (paCur saCur : Nat) (doneWp : SepProp) : Prop :=
  ∀ ch' cur', mergeChainField c.depth ch tag wt cur = some (ch', cur') →
    cur'.length ≤ c.bs.length → cur' = c.bs.drop (c.bs.length - cur'.length) →
    ∀ pa' sa', paCur - c.cfP ch tag wt cur ≤ pa' → saCur - c.cfS ch tag wt cur ≤ sa' →
      c.state c.ab0 ch' cur' pa' sa' ⊢ doneWp

private theorem CMCtx.hbs_lt64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 c.hbs_cap
private theorem CMCtx.ab0_off {off sz : Nat} (h : off + sz ≤ 160) :
    (c.ab 0 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have := c.hab; bv_omega

private theorem CMCtx.stk_slice : 80 + 32 + E.mallocStackNeed ≤ c.mcs :=
  (E.chainSubStack_bounds c.depth c.hd2).1
private theorem CMCtx.stk_slow : 96 + E.mallocStackNeed ≤ c.mcs :=
  (E.chainSubStack_bounds c.depth c.hd2).2.1
private theorem CMCtx.stk_int32 : 192 + E.mallocStackNeed ≤ c.mcs :=
  (E.chainSubStack_bounds c.depth c.hd2).2.2.1
private theorem CMCtx.stk_bytes :
    224 + (176 + uAllocStack E.mallocStackNeed E.reallocStackNeed E.freeStackNeed) ≤ c.mcs :=
  (E.chainSubStack_bounds c.depth c.hd2).2.2.2.1
private theorem CMCtx.stk_skip {sd : Nat} (hsd : sd ≤ c.depth - 1) :
    96 * (sd + 1) + 192 + E.mallocStackNeed ≤ c.mcs := by
  dsimp only [CMCtx.mcs]
  have h1 := (E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.1
  have h2 : 96 * (sd + 1) ≤ 96 * ((c.depth - 1) + 1) := Nat.mul_le_mul_left 96 (by omega)
  omega
private theorem CMCtx.stk_growF : 112 + E.mallocStackNeed ≤ c.mcs :=
  (E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.1
private theorem CMCtx.stk_growG : 112 + Nat.max 64 E.reallocStackNeed ≤ c.mcs :=
  (E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.1
private theorem CMCtx.stk_from : 32 + E.mallocStackNeed ≤ c.mcs :=
  (E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.2.1
private theorem CMCtx.stk_push : 176 + Nat.max E.mallocStackNeed E.reallocStackNeed ≤ c.mcs :=
  (E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.2.2.1
private theorem CMCtx.stk_free : E.freeStackNeed ≤ c.mcs :=
  (E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.2.2.2

local macro "cm_unfold" : tactic => `(tactic|
  try dsimp only [CMCtx.state, CMCtx.errState, CMCtx.mkSlot, CMCtx.errBuf, CMCtx.ab0,
    CMCtx.base, CMCtx.fp, CMCtx.sliceBuf, CMCtx.wp19, CMCtx.wp45, CMCtx.wp60, CMCtx.wp102, CMCtx.loopArgs, CMCtx.wtArgs])

local macro "cm_apply" e:term : tactic => `(tactic| (ipm goal apply by ($e); all_goals (cm_unfold; ipm frame)))

private meta def cmNatLit? (e : Lean.Expr) : Option Nat :=
  match e.cleanupAnnotations with
  | .lit (.natVal n) => some n
  | .const ``Nat.zero _ => some 0
  | e' =>
    if e'.isAppOfArity ``OfNat.ofNat 3 then
      match (e'.getArg! 1).cleanupAnnotations with
      | .lit (.natVal n) => some n
      | _ => none
    else none

private meta def cmBlkEqName (ns : Lean.Name) (k : Nat) : Lean.CoreM Lean.Name := do
  return Lean.mkPrivateName (← Lean.getEnv) (ns ++ Lean.Name.mkSimple s!"cmBlkEq_{k}")

local elab "declare_cm_blk_cache " "[" ids:num,* "]" : command => do
  let ns ← Lean.getCurrNamespace
  let fnE := Lean.mkConst ``GeneratedLean.VDec.ProtoV5ChainMergeDecomp.chainMerge_l2
  for idStx in ids.getElems do
    let k := idStx.getNat
    let thmName ← Lean.Elab.Command.liftCoreM (cmBlkEqName ns k)
    Lean.Elab.Command.liftTermElabM do
      let some (_, hBlk) ← Lean.withOptions (fun o => Lean.maxRecDepth.set o (Nat.max (Lean.maxRecDepth.get o) 65536))
        (ProofLib.V4.Tactics.reduceL2RaiseFnBlockProof? fnE (Lean.mkNatLit k) false)
        | throwError "declare_cm_blk_cache: failed for block {k}"
      let ty ← Lean.Meta.inferType hBlk
      Lean.addDecl (.thmDecl { name := thmName, levelParams := [], type := ty, value := hBlk })

declare_cm_blk_cache [9, 13, 15, 16, 17, 19, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 42, 44, 45, 47, 48, 58, 59, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 84, 86, 88, 98, 100, 111, 112, 113, 114, 115, 116, 118, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 153, 155, 157, 159, 162, 163, 170]

private meta def cmLookupBlkEq? (bid : Nat) : Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let thmName ← cmBlkEqName (← Lean.getCurrNamespace) bid
  if let some ci := (← Lean.getEnv).find? thmName then
    if ci.type.isAppOfArity ``Eq 3 then
      let rhs := ci.type.getArg! 2
      if rhs.isAppOfArity ``Option.some 2 then
        return some (rhs.appArg!, Lean.mkConst thmName)
  return none

private meta partial def patchCML2Gets (ns : Lean.Name)
    (seen : Std.HashMap Lean.Expr Lean.Expr) (e : Lean.Expr) :
    Lean.MetaM (Std.HashMap Lean.Expr Lean.Expr × Lean.Expr) := do
  if let some cached := seen[e]? then
    return (seen, cached)
  if e.isAppOfArity ``ProofLib.V4.L2.raiseFn_blocks_getElem?_eq_of_raiseBlock 9 then
    let args := e.getAppArgs
    if let some k := cmNatLit? args[3]! then
      let thmName ← cmBlkEqName ns k
      if (← Lean.getEnv).contains thmName then
        let e' := Lean.mkConst thmName
        return (seen.insert e e', e')
  match e with
  | .app f a =>
    let (s1, f') ← patchCML2Gets ns seen f
    let (s2, a') ← patchCML2Gets ns s1 a
    let e' := if f' == f && a' == a then e else .app f' a'
    return (s2.insert e e', e')
  | .lam n t b bi =>
    let (s1, b') ← patchCML2Gets ns seen b
    let e' := if b' == b then e else .lam n t b' bi
    return (s1.insert e e', e')
  | .letE n t v b nd =>
    let (s1, v') ← patchCML2Gets ns seen v
    let (s2, b') ← patchCML2Gets ns s1 b
    let e' := if v' == v && b' == b then e else .letE n t v' b' nd
    return (s2.insert e e', e')
  | .mdata d b =>
    let (s1, b') ← patchCML2Gets ns seen b
    let e' := if b' == b then e else .mdata d b'
    return (s1.insert e e', e')
  | _ => return (seen, e)

local macro "orig_v5_ipm_do " t:tacticSeq : tactic => `(tactic| v5_ipm_do $t)
local elab (priority := high) "v5_ipm_do " t:tacticSeq : tactic => do
    let g0 :: gs ← Lean.Elab.Tactic.getGoals | throwError "v5_ipm_do: no goals"
    let gTmp ← g0.withContext do Lean.Meta.mkFreshExprMVar (← g0.getType)
    Lean.Elab.Tactic.setGoals [gTmp.mvarId!]
    Lean.Elab.Tactic.evalTactic (← `(tactic| orig_v5_ipm_do $t))
    let remGs ← Lean.Elab.Tactic.getGoals
    let prf ← Lean.instantiateMVars gTmp
    let ns ← Lean.getCurrNamespace
    let (_, prf') ← g0.withContext do patchCML2Gets ns {} prf
    g0.assign prf'
    Lean.Elab.Tactic.setGoals (remGs ++ gs)

local macro "cm_steps" : tactic => `(tactic| v5_ipm_do (prog_steps_block))
local macro "cm_enter_steps" : tactic => `(tactic| v5_ipm_do (prog_enter; try prog_steps_block))
local macro "cm_br" : tactic => `(tactic| v5_ipm_do (prog_term; try prog_term))
local macro "cm_enter_br" : tactic => `(tactic| v5_ipm_do prog_steps_block)

local macro "cm_bv" h:term : tactic => `(tactic| (
  have h_cm_bv_ := $h
  try simp only [ProofLib.V4.evalCmpPred, ProofLib.V4.evalOvfPred,
    beq_iff_eq, bne_iff_ne, beq_eq_false_iff_ne, bne_eq_false_iff_eq,
    BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle, BitVec.toInt_eq_toNat_cond,
    List.length_cons,
    decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.not_eq_true', Bool.not_eq_false',
    Bool.and_eq_true, Bool.and_eq_false_iff,
    Bool.or_eq_true, Bool.or_eq_false_iff] at h_cm_bv_
  cm_bv_orig))

private theorem ipm_ite_branch {Δp Δs : AtomSep.IPM.Env SepProp} {b : Bool} {T F : SepProp}
    (ht : b = true → AtomSep.IPM.EnvsEntails Δp Δs T)
    (hf : b = false → AtomSep.IPM.EnvsEntails Δp Δs F) :
    AtomSep.IPM.EnvsEntails Δp Δs (if b = true then T else F) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hf rfl
  · simp only [↓reduceIte]; exact ht rfl

private theorem ipm_ite_true {Δp Δs : AtomSep.IPM.Env SepProp} {b : Bool} {T F : SepProp}
    (hb : b = true) (ht : AtomSep.IPM.EnvsEntails Δp Δs T) :
    AtomSep.IPM.EnvsEntails Δp Δs (if b = true then T else F) := by
  subst hb; simp only [↓reduceIte]; exact ht

private theorem ipm_ite_false {Δp Δs : AtomSep.IPM.Env SepProp} {b : Bool} {T F : SepProp}
    (hb : b = false) (hf : AtomSep.IPM.EnvsEntails Δp Δs F) :
    AtomSep.IPM.EnvsEntails Δp Δs (if b = true then T else F) := by
  subst hb; simp only [Bool.false_eq_true, ↓reduceIte]; exact hf

local macro "cm_branch" h:ident : tactic => `(tactic| refine ipm_ite_branch (fun $h => ?_) (fun $h => ?_))
local macro "cm_branch_true" p:term : tactic => `(tactic| refine ipm_ite_true ($p) ?_)
local macro "cm_branch_false" p:term : tactic => `(tactic| refine ipm_ite_false ($p) ?_)

private theorem ite_eq_true_of {P Q : SepProp} {p : Prop} [Decidable p] (h : p) :
    (if p then P else Q) ⊢ P := by
  simp only [h, ↓reduceIte]; exact Entails.rfl

private theorem ite_eq_false_of {P Q : SepProp} {p : Prop} [Decidable p] (h : ¬ p) :
    (if p then P else Q) ⊢ Q := by
  simp only [h, ↓reduceIte]; exact Entails.rfl

private theorem cm_bv32_trunc_zext64 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hx := x.isLt
  omega

private theorem cm_bv64_and_bit_eq (x : BitVec 64) (k : Nat) (hk : k < 64) :
    ((x &&& BitVec.ofNat 64 (2 ^ k)) != 0#64) = x.getLsbD k := by
  have hmask : ∀ i : Nat, i < 64 → (BitVec.ofNat 64 (2 ^ k)).getLsbD i = decide (i = k) := by
    intro i hi
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
    simp only [hi, decide_true, Bool.true_and, eq_comm]
  cases hx : x.getLsbD k
  · simp only [bne_eq_false_iff_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, hmask i hi]
    by_cases hki : i = k
    · subst hki; rw [hx]; rfl
    · simp only [hki, decide_false, Bool.and_false]
  · simp only [bne_iff_ne, ne_eq]
    intro h0
    have hAt := congrArg (fun v : BitVec 64 => v.getLsbD k) h0
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, hmask k hk, hx] at hAt
    simp at hAt

private theorem cm_sext8_zext32_bit31_false {b : BitVec 8}
    (h : (((b.signExtend 32).zeroExtend 64 &&& 2147483648#64) != 0#64) = false) :
    b.getLsbD 7 = false := by
  have h1 := cm_bv64_and_bit_eq ((b.signExtend 32).zeroExtend 64) 31 (by omega)
  have hpow : (2147483648#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 31) := rfl
  rw [← hpow] at h1
  rw [h1] at h
  have hbit : ((b.signExtend 32).zeroExtend 64).getLsbD 31 = b.getLsbD 7 := by
    simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
      BitVec.msb_eq_getLsbD_last]
    rfl
  rwa [hbit] at h

private theorem cm_sext8_64_bit63_false {b : BitVec 8}
    (h : ((b.signExtend 64 &&& 9223372036854775808#64) != 0#64) = false) :
    (b.signExtend 64).getLsbD 63 = false := by
  have h1 := cm_bv64_and_bit_eq (b.signExtend 64) 63 (by omega)
  have hpow : (9223372036854775808#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 63) := rfl
  rw [← hpow] at h1
  rwa [h1] at h

private def cmOpsAbsorb (termOk : Bool) : List ProofLib.V4.Op → Bool
  | [] => termOk
  | .pure _ _ :: rest => cmOpsAbsorb termOk rest
  | .load _ _ :: _ => true
  | .store _ _ _ :: _ => true
  | .call _ _ _ :: _ => true
  | _ => false

private class CMBupdBlk (bid : BlockId) : Prop where
  elim : ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
      {E : ProtoMergeEnv onExit pl ctx} (c : CMCtx E) (args : List Val),
    (|==> c.wp bid args) ⊢ c.wp bid args

private theorem cm_wpOps_elim_bupd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {E : ProtoMergeEnv onExit pl ctx} (c : CMCtx E)
    {k : List Val → SepProp} {tOk : Bool} (hk : tOk = true → ∀ env, (|==> k env) ⊢ k env) :
    ∀ (ops : List ProofLib.V4.Op) (env : List Val),
      cmOpsAbsorb tOk ops = true →
      (|==> wpOps (progArch arm64V4Arch .erased cmProg (cmExt onExit pl ctx c.mcs) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (cmExt onExit pl ctx c.mcs) { tlsBase := 0#64 } c.ab (fun o _ => onExit o) ops env k) ⊢
      wpOps (progArch arm64V4Arch .erased cmProg (cmExt onExit pl ctx c.mcs) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (cmExt onExit pl ctx c.mcs) { tlsBase := 0#64 } c.ab (fun o _ => onExit o) ops env k := by
  let A := progArch arm64V4Arch .erased cmProg (cmExt onExit pl ctx c.mcs) { tlsBase := 0#64 } (fun o _ => onExit o)
  intro ops; induction ops with
  | nil => intro env ho; simp only [cmOpsAbsorb] at ho; dsimp only [wpOps]; exact hk ho env
  | cons op rest ih =>
    intro env ho
    cases op with
    | pure pop aVars =>
      simp only [cmOpsAbsorb] at ho
      have hN := ih (ProofLib.V4.evalCorePureOp (A.symAddr (cmExt onExit pl ctx c.mcs)) c.ab
        (A.tlsBase { tlsBase := 0#64 }) pop (ProofLib.V4.envGetList env aVars) :: env) ho
      exact (@ProofLib.Core.V5.instElimBupdWpOpsPure SepProp A (cmExt onExit pl ctx c.mcs)
        { tlsBase := 0#64 } c.ab (fun o _ => onExit o) pop aVars rest env _ ⟨hN⟩).elim_bupd
    | load w aVar =>
      exact (ProofLib.Core.V5.instElimBupdWpOpsLoad A (cmExt onExit pl ctx c.mcs)
        { tlsBase := 0#64 } c.ab (fun o _ => onExit o) w aVar rest env _).elim_bupd
    | store w aVar vVar =>
      exact (ProofLib.Core.V5.instElimBupdWpOpsStore A (cmExt onExit pl ctx c.mcs)
        { tlsBase := 0#64 } c.ab (fun o _ => onExit o) w aVar vVar rest env _).elim_bupd
    | call sym cc aVars =>
      exact (ProofLib.Core.V5.instElimBupdWpOpsProgCall arm64V4Arch cmProg (cmExt onExit pl ctx c.mcs)
        { tlsBase := 0#64 } c.ab (fun o _ => onExit o) sym cc aVars rest env _).elim_bupd
    | _ => simp [cmOpsAbsorb] at ho

private theorem cm_bupd_of_blk_direct (bid : BlockId) (blk : ProofLib.V4.V4Block)
    (hBlk : chainMerge_l2.blocks[bid]? = some blk)
    (hOps : cmOpsAbsorb false blk.ops = true) :
    CMBupdBlk bid := by
  refine ⟨fun {_onExit _pl _ctx _ _E} c args => ?_⟩
  dsimp only [CMCtx.wp, ProofLib.Core.V5.MidBlockCtx.wpBlk, CMCtx.midCtx]
  let A := progArch arm64V4Arch .erased cmProg (cmExt _onExit _pl _ctx c.mcs) { tlsBase := 0#64 } (fun o _ => _onExit o)
  have hStep := ProofLib.V4.wpBlockTerm_eq_step A .erased (cmExt _onExit _pl _ctx c.mcs)
    { tlsBase := 0#64 } chainMerge_l2 c.ab c.retPost c.retPost (fun o _ => _onExit o) bid args
  refine Entails.trans (AtomSep.bupd_mono (Entails.of_eq hStep))
    (Entails.trans ?_ (Entails.of_eq hStep.symm))
  unfold ProofLib.V4.wpBlockStep; rw [hBlk]; dsimp only
  rw [A.emitLeak_erased, A.logic.emp_sepConj]
  exact cm_wpOps_elim_bupd c (fun h => by cases h) blk.ops args.reverse hOps

private theorem cm_bupd_of_blk_term (bid : BlockId) (blk : ProofLib.V4.V4Block)
    (hBlk : chainMerge_l2.blocks[bid]? = some blk)
    (hOps : cmOpsAbsorb true blk.ops = true)
    (hTerm : match blk.term with
      | .ret _ => True
      | .br tgt _ => CMBupdBlk tgt
      | .condBr _ tb _ eb _ => CMBupdBlk tb ∧ CMBupdBlk eb
      | _ => False) :
    CMBupdBlk bid := by
  refine ⟨fun {_onExit _pl _ctx _ _E} c args => ?_⟩
  dsimp only [CMCtx.wp, ProofLib.Core.V5.MidBlockCtx.wpBlk, CMCtx.midCtx]
  let A := progArch arm64V4Arch .erased cmProg (cmExt _onExit _pl _ctx c.mcs) { tlsBase := 0#64 } (fun o _ => _onExit o)
  have hStep := ProofLib.V4.wpBlockTerm_eq_step A .erased (cmExt _onExit _pl _ctx c.mcs)
    { tlsBase := 0#64 } chainMerge_l2 c.ab c.retPost c.retPost (fun o _ => _onExit o) bid args
  refine Entails.trans (AtomSep.bupd_mono (Entails.of_eq hStep))
    (Entails.trans ?_ (Entails.of_eq hStep.symm))
  unfold ProofLib.V4.wpBlockStep; rw [hBlk]; dsimp only
  rw [A.emitLeak_erased, A.logic.emp_sepConj]
  refine cm_wpOps_elim_bupd c (fun _ env => ?_) blk.ops args.reverse hOps
  cases hT : blk.term with
  | ret vs =>
    dsimp only [ProofLib.V4.wpTerm, CMCtx.retPost]
    exact Entails.of_eq (AtomSep.bupd_trans _)
  | br tgt aVars =>
    rw [hT] at hTerm; dsimp only [ProofLib.V4.wpTerm]; exact hTerm.elim c _
  | condBr cv tb tA eb eA =>
    rw [hT] at hTerm; dsimp only [ProofLib.V4.wpTerm]
    rw [A.emitLeak_erased, A.logic.emp_sepConj]
    split
    · exact hTerm.1.elim c _
    · exact hTerm.2.elim c _
  | _ => rw [hT] at hTerm; exact False.elim hTerm

private meta partial def mkCMBupdBlk (fuel : Nat) (bid : Nat) : Lean.MetaM Lean.Expr := do
  if fuel == 0 then throwError "cm_bupd_blk%: fuel exhausted at block {bid}"
  let fnE := Lean.mkConst ``GeneratedLean.VDec.ProtoV5ChainMergeDecomp.chainMerge_l2
  let bidE := Lean.mkNatLit bid
  let (blk, hBlk) ← match ← cmLookupBlkEq? bid with
    | some p => pure p
    | none =>
      let some p ← Lean.withOptions (fun o => Lean.maxRecDepth.set o (Nat.max (Lean.maxRecDepth.get o) 65536))
        (ProofLib.V4.Tactics.reduceL2RaiseFnBlockProof? fnE bidE false)
        | throwError "cm_bupd_blk%: reduceL2RaiseFnBlockProof? failed for block {bid}"
      pure p
  let blkW ← Lean.Meta.whnfR blk
  let (``ProofLib.V4.V4Block.mk, #[_, opsE, termE]) := blkW.getAppFnArgs
    | throwError "cm_bupd_blk%: expected V4Block.mk at block {bid}"
  let checkDirect ← Lean.Meta.whnf (Lean.mkApp2 (Lean.mkConst ``cmOpsAbsorb) (Lean.mkConst ``Bool.false) opsE)
  if checkDirect.isConstOf ``Bool.true then
    let hOps ← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true)
    return Lean.mkAppN (Lean.mkConst ``cm_bupd_of_blk_direct) #[bidE, blk, hBlk, hOps]
  let hOps ← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true)
  let termW ← Lean.Meta.whnfR termE
  let hTerm ← match termW.getAppFnArgs with
    | (``ProofLib.V4.Term.ret, _) => pure (Lean.mkConst ``True.intro)
    | (``ProofLib.V4.Term.br, #[tgt, _]) =>
      let some tgtN := (← Lean.Meta.whnf tgt).rawNatLit?
        | throwError "cm_bupd_blk%: non-literal br target at block {bid}"
      mkCMBupdBlk (fuel - 1) tgtN
    | (``ProofLib.V4.Term.condBr, #[_, tb, _, eb, _]) =>
      let some tbN := (← Lean.Meta.whnf tb).rawNatLit?
        | throwError "cm_bupd_blk%: non-literal condBr tb at block {bid}"
      let some ebN := (← Lean.Meta.whnf eb).rawNatLit?
        | throwError "cm_bupd_blk%: non-literal condBr eb at block {bid}"
      let hT ← mkCMBupdBlk (fuel - 1) tbN
      let hE ← mkCMBupdBlk (fuel - 1) ebN
      Lean.Meta.mkAppM ``And.intro #[hT, hE]
    | _ => throwError "cm_bupd_blk%: unsupported term at block {bid}: {termW}"
  return Lean.mkAppN (Lean.mkConst ``cm_bupd_of_blk_term) #[bidE, blk, hBlk, hOps, hTerm]

local elab "cm_bupd_blk%" bid:num : term => mkCMBupdBlk 16 bid.getNat

private local instance : CMBupdBlk 13 := cm_bupd_blk% 13
private local instance : CMBupdBlk 15 := cm_bupd_blk% 15
private local instance : CMBupdBlk 16 := cm_bupd_blk% 16
private local instance : CMBupdBlk 17 := cm_bupd_blk% 17
private local instance : CMBupdBlk 28 := cm_bupd_blk% 28
private local instance : CMBupdBlk 45 := cm_bupd_blk% 45
private local instance : CMBupdBlk 48 := cm_bupd_blk% 48
private local instance : CMBupdBlk 59 := cm_bupd_blk% 59
private local instance : CMBupdBlk 69 := cm_bupd_blk% 69
private local instance : CMBupdBlk 98 := cm_bupd_blk% 98
private local instance : CMBupdBlk 111 := cm_bupd_blk% 111
private local instance : CMBupdBlk 146 := cm_bupd_blk% 146
private local instance : CMBupdBlk 147 := cm_bupd_blk% 147
private local instance : CMBupdBlk 148 := cm_bupd_blk% 148
private local instance : CMBupdBlk 150 := cm_bupd_blk% 150
private local instance : CMBupdBlk 151 := cm_bupd_blk% 151
private local instance : CMBupdBlk 153 := cm_bupd_blk% 153
private local instance : CMBupdBlk 155 := cm_bupd_blk% 155
private local instance : CMBupdBlk 157 := cm_bupd_blk% 157
private local instance : CMBupdBlk 159 := cm_bupd_blk% 159
private local instance : CMBupdBlk 170 := cm_bupd_blk% 170

private theorem cm_wp_bupd (bid : BlockId) {args : List Val} [h : CMBupdBlk bid] :
    (|==> c.wp bid args) ⊢ c.wp bid args :=
  h.elim c args

/-! ## 3. Shared Exit & Error Cascade (`b17, b15..b16, b146..b180`) -/

private theorem cm_exit_ok (ch' : ProtoChainData) (bs' : List (BitVec 8)) (paCur saCur : Nat)
    (hres : c.res = some (ch', bs')) (hpa : c.physOut ≤ paCur) (hsa : c.slotsOut ≤ saCur) :
    c.state c.ab0 ch' bs' paCur saCur ⊢ c.wp 17 [.int .w64 0#64] := by
  cm_unfold; ipm enter as [hab0, [hch, [hcur, [hdata, hheap]]]]
  cm_enter_steps
  dsimp only [CMCtx.retPost, CMCtx.postBody, ProofLib.Arm64.V4.Bridges.matchGprList]; rw [hres]; dsimp only
  ipm have hheap consuming hheap by (E.Heap_mono hpa hsa)
  ipm update intro
  ipm goal split left [hab0]; · ipm goal exact hab0
  ipm goal split; · rfl
  ipm frame

private theorem cm_exit_err_17 (t : Nat) (errPtr : BitVec 64) (ch : ProtoChainData) (errP errS : Nat)
    (hres : c.res = none) (ht1 : t ≤ 1) (hpa : c.physOut ≤ errP) (hsa : c.slotsOut ≤ errS) :
    c.errState c.ab0 ch (ProstDecodeErrLeOwn E.Block 2 errPtr ∗ E.ErrHeap t errP errS) ⊢
      c.wp 17 [.int .w64 errPtr] := by
  cm_unfold; ipm enter as [hab0, [hch, [[hbp, [hsl, hdata]], [herr, hheap]]]]
  cm_enter_steps
  dsimp only [CMCtx.retPost, CMCtx.postBody, ProofLib.Arm64.V4.Bridges.matchGprList, ptsToU64]; rw [hres]; dsimp only
  ipm have hch consuming hch by (protoChainModeOwn_to_own c.mode E.Block c.chainPtr .full ch)
  ipm have hheap consuming hheap by (E.ErrHeap_mono ht1 hpa hsa)
  ipm update intro
  ipm goal split left [hab0]; · ipm goal exact hab0
  ipm goal exists ch; ipm frame

private abbrev cmPushCase (c : CMCtx E) (t cap : Nat) (es : List ProstStackEntry) (errP errS : Nat) : Prop :=
  (cap = 0 ∧ es = [] ∧ t = 0 ∧ c.physOut + E.errPushP ≤ errP ∧ c.slotsOut + E.errPushS ≤ errS) ∨
  (cap = 4 ∧ es.length ≤ 1 ∧ t ≤ 1 ∧ c.physOut ≤ errP ∧ c.slotsOut ≤ errS)

set_option hygiene false in
local macro "cm_call_err_push" tier:term:max addr:term:max cap:term:max es:term:max
    hpre:term:max : tactic => `(tactic| (
  ipm goal apply by (ipm_ext_call_gpr0 (sym := 11) (ccId := 7) (nArgs := 5)
    (xs := [$addr, mPtr, mLen, fPtr, fLen])
    (abiSpec := uErrPushSpec E $tier $addr errPtr kb $cap $es ent errP errS)
    rfl (by decide +kernel) rfl (by dsimp only [uErrPushSpec]; exact c.stk_push)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (u_err_push_ok E $tier $addr errPtr kb $cap $es ent errP errS) rfl rfl)
  dsimp only [uErrPushSpec, mkGprRegs, List.getD, ent, ptsToU64]
  ipm goal split left [hErrSlot, herr, hheap]
  · ipm goal split; · exact ⟨rfl, rfl, rfl, rfl, rfl, $hpre⟩
    ipm frame
  ipm intro [hErrSlot, [herr, hheap]]))

set_option hygiene false in
local macro "cm_call_err_from" tier:num addr:term:max kb:term:max h48:term:max hkb:term:max : tactic => `(tactic| (
  ipm goal apply by (ipm_ext_call_gpr1 (sym := 1) (ccId := 2) (nArgs := 1)
    (xs := [$addr])
    (abiSpec := uErrFromSpec E $tier $addr $kb paCur saCur)
    rfl (by decide +kernel) rfl (by dsimp only [uErrFromSpec]; exact c.stk_from)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (u_err_from_ok E $tier $addr $kb paCur saCur) rfl rfl)
  dsimp only [uErrFromSpec, mkGprRegs, List.getD]
  ipm goal split left [hkbMem, hheap]
  · ipm goal split; · exact ⟨rfl, by decide +kernel, $h48, $hkb, by omega, by omega⟩
    ipm frame
  ipm intro pure errPtr, [hkbMem, [herr, hheap]]))

private theorem cm_err_160 (t cap : Nat) (errPtr mPtr mLen fPtr fLen : BitVec 64)
    (ch : ProtoChainData) (kb : List (BitVec 8)) (es : List ProstStackEntry) (errP errS : Nat)
    (hres : c.res = none) (hk : ProstKindNonOwning kb) (hcase : cmPushCase c t cap es errP errS) :
    c.errState (ptsTo (c.ab 0 + 8#64) .full (leBytes64 errPtr) ∗ ptsToUninit (c.ab 0 + 16#64) 144) ch
      (ProstDecodeErrorInnerOwn E.Block errPtr kb cap es ∗ E.ErrHeap t errP errS) ⊢
      c.wp 160 [.int .w64 (c.ab 0 + 8#64), .int .w64 mPtr, .int .w64 mLen, .int .w64 fPtr, .int .w64 fLen] := by
  let ent : ProstStackEntry := ⟨mPtr, mLen, fPtr, fLen⟩
  have ⟨hpre, hle, hcap4, hpa', hsa'⟩ :
      ((cap = 0 ∧ es = [] ∧ t = 0 ∧ E.errPushP ≤ errP ∧ E.errPushS ≤ errS) ∨ (cap = 4 ∧ es.length < 4 ∧ t ≤ 1)) ∧
      es.length + 1 ≤ 2 ∧ prostPushCapAfter cap es.length = 4 ∧
      c.physOut ≤ (if cap = 0 then errP - E.errPushP else errP) ∧
      c.slotsOut ≤ (if cap = 0 then errS - E.errPushS else errS) := by
    rcases hcase with ⟨rfl, rfl, rfl, h4, h5⟩ | ⟨rfl, h2, ht1, h4, h5⟩
    · exact ⟨Or.inl ⟨rfl, rfl, rfl, by omega, by omega⟩, by decide +kernel, by decide +kernel, by simp; omega, by simp; omega⟩
    · exact ⟨Or.inr ⟨rfl, by omega, ht1⟩, by omega, by simp [prostPushCapAfter]; omega, by simp; omega, by simp; omega⟩
  cm_unfold; ipm enter as [[hErrSlot, ha8], [hch, [hebuf, [herr, hheap]]]]
  cm_enter_steps
  cm_call_err_push t (c.ab 0 + 8#64) cap es hpre
  cm_steps
  ipm update ua0 consuming hErrSlot by (forget_u64 _ _)
  have hj : (ptsToUninit (c.ab 0 + 8#64) 8 ∗ ptsToUninit (c.ab 0 + 16#64) 144) = ptsToUninit (c.ab 0 + 8#64) 152 := by
    close_uninit_split
  ipm have hab0 consuming [ua0, ha8] by (Entails.of_eq hj)
  ipm have herr consuming herr by (show ProstDecodeErrorInnerOwn E.Block errPtr kb 4 (es ++ [ent]) ⊢
      ProstDecodeErrLeOwn E.Block 2 errPtr by
    rw [← hcap4]; exact prostDecodeErrLe_after_push E.Block 2 errPtr kb cap es ent hk hle hcap4)
  cm_apply (cm_exit_err_17 c 1 errPtr ch _ _ hres (Nat.le_refl _) hpa' hsa')

private theorem cm_err_160_of_err0 (errPtr mPtr mLen fPtr fLen : BitVec 64)
    (ch : ProtoChainData) (errP errS : Nat) (hres : c.res = none)
    (hpa : c.physOut + E.errPushP ≤ errP) (hsa : c.slotsOut + E.errPushS ≤ errS) :
    c.errState (ptsTo (c.ab 0 + 8#64) .full (leBytes64 errPtr) ∗ ptsToUninit (c.ab 0 + 16#64) 144) ch
      (ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 errP errS) ⊢
      c.wp 160 [.int .w64 (c.ab 0 + 8#64), .int .w64 mPtr, .int .w64 mLen, .int .w64 fPtr, .int .w64 fLen] := by
  cm_unfold; ipm enter as [hs, [hch, [hebuf, [herr, hheap]]]]
  dsimp only [ProstDecodeErr0Own]
  ipm have [exists kb, [pure hk, herr]] from hyp herr
  cm_apply (cm_err_160 c 0 0 errPtr mPtr mLen fPtr fLen ch kb [] errP errS hres hk (Or.inl ⟨rfl, rfl, rfl, hpa, hsa⟩))

set_option hygiene false in
local macro "cm_err_ab0_from_body" tier:num cont:tactic : tactic => `(tactic| (
  have hab8 := c.ab0_off (off := 8) (sz := 48) (by omega)
  have hsum := E.err_sum_eq
  cm_unfold; ipm enter as [[hkbMem, ha48], [hch, [hebuf, hheap]]]
  cm_enter_steps
  cm_call_err_from $tier (c.ab 0 + 8#64) kb hab8 hkb
  cm_br
  ipm update u48 consuming hkbMem by (forget_ptsTo hkb)
  have hj : (ptsToUninit (c.ab 0 + 8#64) 48 ∗ ptsToUninit (c.ab 0 + 56#64) 104) =
      ptsToUninit (c.ab 0 + 8#64) 152 := by close_uninit_split
  ipm have hab0 consuming [u48, ha48] by (Entails.of_eq hj)
  $cont))

private theorem cm_err_16 (ch : ProtoChainData) (kb : List (BitVec 8)) (paCur saCur : Nat)
    (hres : c.res = none) (hkb : kb.length = 48) (hk : ProstKindNonOwning kb)
    (hpa : c.physOut + E.err72P ≤ paCur) (hsa : c.slotsOut + E.err72S ≤ saCur) :
    c.errState (ptsTo (c.ab 0 + 8#64) .full kb ∗ ptsToUninit (c.ab 0 + 56#64) 104) ch (E.Heap paCur saCur) ⊢
      c.wp 16 [] := by
  cm_err_ab0_from_body 1 (
    ipm have herr consuming herr by (prostDecodeErrLe_of_inner0 E.Block 2 errPtr kb hk)
    cm_apply (cm_exit_err_17 c 1 errPtr ch (paCur - E.err72P) (saCur - E.err72S) hres (Nat.le_refl _) (by omega) (by omega)))

private theorem cm_err_16_pad (ch : ProtoChainData) (pref : List (BitVec 8)) (paCur saCur : Nat)
    (hres : c.res = none) (hpref_le : pref.length ≤ 48)
    (hk_all : ∀ pad : List (BitVec 8), pad.length = 48 - pref.length → ProstKindNonOwning (pref ++ pad))
    (hpa : c.physOut + E.err72P ≤ paCur) (hsa : c.slotsOut + E.err72S ≤ saCur) :
    c.errState (ptsTo (c.ab 0 + 8#64) .full pref ∗
        ptsToUninit (c.ab 0 + 8#64 + BitVec.ofNat 64 pref.length) (48 - pref.length) ∗
        ptsToUninit (c.ab 0 + 56#64) 104) ch (E.Heap paCur saCur) ⊢
      c.wp 16 [] := by
  have hab8 := c.ab0_off (off := 8) (sz := 48) (by omega)
  cm_unfold; ipm enter as [[hpref, [upad, ha48]], [hch, [hebuf, hheap]]]
  cm_enter_steps
  ipm update exists pad, [pure hpad, hpadM] from hyp upad
  have hlen48 : (pref ++ pad).length = 48 := by simp [hpad]; omega
  have hjoin := (AtomSep.ptsTo_append (addr := c.ab 0 + 8#64) (dq := .full) (bs1 := pref) (bs2 := pad) (by omega)).symm
  ipm have hkbMem consuming [hpref, hpadM] by (Entails.of_eq hjoin)
  cm_call_err_from 1 (c.ab 0 + 8#64) (pref ++ pad) hab8 hlen48
  cm_br
  ipm update u48 consuming hkbMem by (forget_ptsTo hlen48)
  have hj : (ptsToUninit (c.ab 0 + 8#64) 48 ∗ ptsToUninit (c.ab 0 + 56#64) 104) =
      ptsToUninit (c.ab 0 + 8#64) 152 := by close_uninit_split
  ipm have hab0 consuming [u48, ha48] by (Entails.of_eq hj)
  ipm have herr consuming herr by (prostDecodeErrLe_of_inner0 E.Block 2 errPtr (pref ++ pad) (hk_all pad hpad))
  cm_apply (cm_exit_err_17 c 1 errPtr ch (paCur - E.err72P) (saCur - E.err72S) hres (Nat.le_refl _) (by omega) (by omega))

private theorem cm_err_15 (k : Nat) (w : BitVec 64) (ch : ProtoChainData) (paCur saCur : Nat)
    (hres : c.res = none) (hk : k < 11) (hw : w = speTagBaseWord + BitVec.ofNat 64 k)
    (hpa : c.physOut + E.err72P ≤ paCur) (hsa : c.slotsOut + E.err72S ≤ saCur) :
    c.errState c.ab0 ch (E.Heap paCur saCur) ⊢ c.wp 15 [.int .w64 w] := by
  cm_unfold; ipm enter as [hab0, [hch, [hebuf, hheap]]]
  have hsp : ptsToUninit (c.ab 0 + 8#64) 152 =
      (ptsToUninit (c.ab 0 + 8#64) 8 ∗ ptsToUninit (c.ab 0 + 16#64) 40 ∗
        ptsToUninit (c.ab 0 + 56#64) 104) := by symm; close_uninit_split
  ipm have [u0, [u8, ha48]] consuming hab0 by (Entails.of_eq hsp)
  cm_enter_steps
  have heq16 : c.ab 0 + 16#64 = c.ab 0 + 8#64 + BitVec.ofNat 64 (leBytes64 w).length := by
    rw [AtomSep.Pure.leBytes64_length]; bv_omega
  rw [heq16]
  cm_apply (cm_err_16_pad c ch (leBytes64 w) paCur saCur hres (by simp [AtomSep.Pure.leBytes64_length])
    (fun pad hpad => prostKindNonOwning_of_word pad (by simp [AtomSep.Pure.leBytes64_length] at hpad; exact hpad) hk hw) hpa hsa)

private theorem cm_err_to_160 (bid : Nat) (hbid : bid = 148 ∨ bid = 159)
    (t cap : Nat) (errPtr : BitVec 64) (ch : ProtoChainData)
    (kb : List (BitVec 8)) (es : List ProstStackEntry) (errP errS : Nat)
    (hres : c.res = none) (hk : ProstKindNonOwning kb) (hcase : cmPushCase c t cap es errP errS) :
    c.errState c.ab0 ch (ProstDecodeErrorInnerOwn E.Block errPtr kb cap es ∗ E.ErrHeap t errP errS) ⊢
      c.wp bid [.int .w64 errPtr] := by
  rcases hbid with rfl | rfl <;> (
    cm_unfold; ipm enter as [hab0, [hch, [hebuf, [herr, hheap]]]]
    have hsp : ptsToUninit (c.ab 0 + 8#64) 152 =
        (ptsToUninit (c.ab 0 + 8#64) 8 ∗ ptsToUninit (c.ab 0 + 16#64) 144) := by symm; close_uninit_split
    ipm have [u0, ha8] consuming hab0 by (Entails.of_eq hsp)
    cm_enter_steps
    cm_apply (cm_err_160 c t cap errPtr _ _ _ _ ch kb es errP errS hres hk hcase))

private theorem cm_err_148_of_err0 (errPtr : BitVec 64) (ch : ProtoChainData) (errP errS : Nat)
    (hres : c.res = none) (hpa : c.physOut + E.errPushP ≤ errP) (hsa : c.slotsOut + E.errPushS ≤ errS) :
    c.errState c.ab0 ch (ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 errP errS) ⊢
      c.wp 148 [.int .w64 errPtr] := by
  cm_unfold; ipm enter as [hab0, [hch, [hebuf, [herr, hheap]]]]
  dsimp only [ProstDecodeErr0Own]
  ipm have [exists kb, [pure hk, herr]] from hyp herr
  cm_apply (cm_err_to_160 c 148 (Or.inl rfl) 0 0 errPtr ch kb [] errP errS hres hk (Or.inl ⟨rfl, rfl, rfl, hpa, hsa⟩))

private theorem cm_err_147_pad (ch : ProtoChainData) (pref : List (BitVec 8)) (paCur saCur : Nat)
    (hres : c.res = none) (hpref_le : pref.length ≤ 48)
    (hk_all : ∀ pad : List (BitVec 8), pad.length = 48 - pref.length → ProstKindNonOwning (pref ++ pad))
    (hpa : c.physOut + E.errP ≤ paCur) (hsa : c.slotsOut + E.errS ≤ saCur) :
    c.errState (ptsTo (c.ab 0 + 8#64) .full pref ∗
        ptsToUninit (c.ab 0 + 8#64 + BitVec.ofNat 64 pref.length) (48 - pref.length) ∗
        ptsToUninit (c.ab 0 + 56#64) 104) ch (E.Heap paCur saCur) ⊢
      c.wp 147 [] := by
  have hab8 := c.ab0_off (off := 8) (sz := 48) (by omega)
  have hsum := E.err_sum_eq
  cm_unfold; ipm enter as [[hpref, [upad, ha48]], [hch, [hebuf, hheap]]]
  cm_enter_steps
  ipm update exists pad, [pure hpad, hpadM] from hyp upad
  have hlen48 : (pref ++ pad).length = 48 := by simp [hpad]; omega
  have hjoin := (AtomSep.ptsTo_append (addr := c.ab 0 + 8#64) (dq := .full) (bs1 := pref) (bs2 := pad) (by omega)).symm
  ipm have hkbMem consuming [hpref, hpadM] by (Entails.of_eq hjoin)
  cm_call_err_from 0 (c.ab 0 + 8#64) (pref ++ pad) hab8 hlen48
  cm_br
  ipm update u48 consuming hkbMem by (forget_ptsTo hlen48)
  have hj : (ptsToUninit (c.ab 0 + 8#64) 48 ∗ ptsToUninit (c.ab 0 + 56#64) 104) =
      ptsToUninit (c.ab 0 + 8#64) 152 := by close_uninit_split
  ipm have hab0 consuming [u48, ha48] by (Entails.of_eq hj)
  cm_apply (cm_err_to_160 c 148 (Or.inl rfl) 0 0 errPtr ch (pref ++ pad) []
    (paCur - E.err72P) (saCur - E.err72S) hres (hk_all pad hpad)
    (Or.inl ⟨rfl, rfl, rfl, by omega, by omega⟩))

private theorem cm_err_146 (k : Nat) (w : BitVec 64) (ch : ProtoChainData) (paCur saCur : Nat)
    (hres : c.res = none) (hk : k < 11) (hw : w = speTagBaseWord + BitVec.ofNat 64 k)
    (hpa : c.physOut + E.errP ≤ paCur) (hsa : c.slotsOut + E.errS ≤ saCur) :
    c.errState c.ab0 ch (E.Heap paCur saCur) ⊢ c.wp 146 [.int .w64 w] := by
  cm_unfold; ipm enter as [hab0, [hch, [hebuf, hheap]]]
  have hsp : ptsToUninit (c.ab 0 + 8#64) 152 =
      (ptsToUninit (c.ab 0 + 8#64) 8 ∗ ptsToUninit (c.ab 0 + 16#64) 40 ∗
        ptsToUninit (c.ab 0 + 56#64) 104) := by symm; close_uninit_split
  ipm have [u0, [u8, ha48]] consuming hab0 by (Entails.of_eq hsp)
  cm_enter_steps
  have heq16 : c.ab 0 + 16#64 = c.ab 0 + 8#64 + BitVec.ofNat 64 (leBytes64 w).length := by
    rw [AtomSep.Pure.leBytes64_length]; bv_omega
  rw [heq16]
  cm_apply (cm_err_147_pad c ch (leBytes64 w) paCur saCur hres (by simp [AtomSep.Pure.leBytes64_length])
    (fun pad hpad => prostKindNonOwning_of_word pad (by simp [AtomSep.Pure.leBytes64_length] at hpad; exact hpad) hk hw) hpa hsa)

private theorem cm_err_166 (errPtr mPtr mLen fPtr fLen : BitVec 64)
    (ch : ProtoChainData) (errP errS : Nat) (hres : c.res = none)
    (hpa : c.physOut + E.errPushP ≤ errP) (hsa : c.slotsOut + E.errPushS ≤ errS) :
    c.errState (ptsTo (c.ab 0 + 8#64) .full (leBytes64 errPtr) ∗ ptsToUninit (c.ab 0 + 16#64) 144) ch
      (ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 errP errS) ⊢
      c.wp 166 [.int .w64 (c.ab 0 + 8#64), .int .w64 mPtr, .int .w64 mLen, .int .w64 fPtr, .int .w64 fLen] := by
  let ent : ProstStackEntry := ⟨mPtr, mLen, fPtr, fLen⟩
  cm_unfold; ipm enter as [[hErrSlot, ha8], [hch, [hebuf, [herr, hheap]]]]
  dsimp only [ProstDecodeErr0Own]
  ipm have [exists kb, [pure hk, herr]] from hyp herr
  cm_enter_steps
  cm_call_err_push 0 (c.ab 0 + 8#64) 0 [] (Or.inl ⟨rfl, rfl, rfl, by omega, by omega⟩)
  simp only [↓reduceIte, List.nil_append]
  cm_steps
  ipm update hSlotF consuming hErrSlot by (forget_u64 _ _)
  have hj : (ptsToUninit (c.ab 0 + 8#64) 8 ∗ ptsToUninit (c.ab 0 + 16#64) 144) =
      ptsToUninit (c.ab 0 + 8#64) 152 := by close_uninit_split
  ipm have hab0 consuming [hSlotF, ha8] by (Entails.of_eq hj)
  cm_apply (cm_err_to_160 c 148 (Or.inl rfl) 1 4 errPtr ch kb [ent] (errP - E.errPushP) (errS - E.errPushS) hres hk
    (Or.inr ⟨rfl, by simp, Nat.le_refl _, by omega, by omega⟩))

set_option hygiene false in
local macro "cm_drop_mk_vec" addr:term:max off:num tgt:num ht2:ident k:ident : tactic => `(tactic| (
  ipm have [exists vCap, [exists vPtr, [pure hvP, [hdrop0, [hdrop1, [hdrop2, hdropR]]]]]]
    consuming hv by (unpack_vec_u8 E.Block $addr _)
  obtain ⟨_, hvLe, hv63, hvNz, hvBd⟩ := hvP
  have hvOff1 : ($addr) + 8#64 = c.ab 0 + BitVec.ofNat 64 ($off + 8) := by bv_omega
  have hvOff2 : ($addr) + 16#64 = c.ab 0 + BitVec.ofNat 64 ($off + 16) := by bv_omega
  rw [hvOff1, hvOff2]
  cm_enter_steps
  cm_branch hbr
  · have h0 : vCap = 0 := by
      simp only [ProofLib.V4.evalCmpPred, beq_iff_eq] at hbr
      have h1 := congrArg BitVec.toNat hbr
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hv63 h64)] at h1
      exact h1
    subst h0
    ipm have hdropR consuming hdropR by (ite_eq_true_of (p := (0 : Nat) = 0) rfl)
    ipm ctx clear [hdropR]
    rw [← hvOff1, ← hvOff2]
    ipm goal apply by (cm_wp_bupd c $tgt)
    ipm update hdropOut consuming [hdrop0, hdrop1, hdrop2] by (forget_vec_hdr _ _ _ _)
    ipm update intro
    ipm goal apply by ($k); dsimp only [tail]; cm_unfold; ipm frame
  · have hnz : vCap ≠ 0 := by
      intro h0; subst h0; simp [ProofLib.V4.evalCmpPred] at hbr
    ipm have hdropR consuming hdropR by (ite_eq_false_of hnz)
    ipm have [hvBs, [hvU, hvBlk]] from hyp hdropR
    cm_enter_steps
    ipm update hvU0 consuming hvBs by (forget_ptsTo rfl)
    ipm have hvFull consuming [hvU0, hvU] by (vec_uninit_join hvLe hvBd)
    ipm goal apply by (ipm_ext_call_gpr0 (sym := 9) (ccId := 1) (nArgs := 3)
      (xs := [vPtr, BitVec.ofNat 64 vCap, 1#64])
      (abiSpec := freeBlockNoRefundSpec (E.ErrHeap t) E.Block vPtr vCap errP errS E.freeStackNeed)
      rfl (by decide +kernel) rfl (by dsimp only [freeBlockNoRefundSpec]; exact c.stk_free)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (u_dealloc_err_ok E t $ht2 vPtr vCap errP errS c.hpl c.hrt) rfl rfl)
    dsimp only [freeBlockNoRefundSpec, mkGprRegs, List.getD]
    ipm goal split left [hvFull, hvBlk, hheap]
    · ipm goal split; · exact ⟨rfl, hvNz⟩
      ipm frame
    ipm intro hheap
    cm_br
    rw [← hvOff1, ← hvOff2]
    ipm goal apply by (cm_wp_bupd c $tgt)
    ipm update hdropOut consuming [hdrop0, hdrop1, hdrop2] by (forget_vec_hdr _ _ _ _)
    ipm update intro
    ipm goal apply by ($k); dsimp only [tail]; cm_unfold; ipm frame))

private theorem cm_err_151 (t cap : Nat) (errPtr : BitVec 64) (ch : ProtoChainData)
    (mk : ProtoMessageKeyData) (kb : List (BitVec 8)) (es : List ProstStackEntry) (errP errS : Nat)
    (hres : c.res = none) (hk : ProstKindNonOwning kb) (hcase : cmPushCase c t cap es errP errS) :
    c.errState (c.mkSlot mk) ch (ProstDecodeErrorInnerOwn E.Block errPtr kb cap es ∗ E.ErrHeap t errP errS) ⊢
      c.wp 151 [.int .w64 errPtr] := by
  have ht2 : t ≤ 2 := by rcases hcase with ⟨_, _, rfl, _, _⟩ | ⟨_, _, ht1, _, _⟩ <;> omega
  have h64 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide +kernel
  cm_unfold; ipm enter as [[hmk, ha104], [hch, [hebuf, [herr, hheap]]]]
  dsimp only [ProtoMessageKeyOwn, ptsToU32]
  ipm have [exists pad4, [pure hmkP, [hv, [hv1, [hv2, [hv3, [hidx, hpad]]]]]]] from hyp hmk
  obtain ⟨_, hpad4⟩ := hmkP
  have h104_8 : (c.ab 0 + 8#64) + 96#64 = c.ab 0 + 104#64 := by bv_omega
  have h108_8 : (c.ab 0 + 8#64) + 100#64 = c.ab 0 + 108#64 := by bv_omega
  have h32_8 : (c.ab 0 + 8#64) + 24#64 = c.ab 0 + 32#64 := by bv_omega
  have h56_8 : (c.ab 0 + 8#64) + 48#64 = c.ab 0 + 56#64 := by bv_omega
  have h80_8 : (c.ab 0 + 8#64) + 72#64 = c.ab 0 + 80#64 := by bv_omega
  rw [h104_8, h108_8, h32_8, h56_8, h80_8]
  let tail (vecs : SepProp) : SepProp :=
    c.errState (vecs ∗ ptsTo (c.ab 0 + 104#64) .full (leBytes32 mk.index) ∗
      ptsTo (c.ab 0 + 108#64) .full pad4 ∗ ptsToUninit (c.ab 0 + 112#64) 48)
      ch (ProstDecodeErrorInnerOwn E.Block errPtr kb cap es ∗ E.ErrHeap t errP errS)
  let u (p : BitVec 64) := ptsToUninit p 24
  let v (p : BitVec 64) (bs : List (BitVec 8)) := RustVecU8Own E.Block p .full bs
  have hstep159 : tail (u (c.ab 0 + 8#64) ∗ u (c.ab 0 + 32#64) ∗ u (c.ab 0 + 56#64) ∗ u (c.ab 0 + 80#64)) ⊢
      c.wp 159 [.int .w64 errPtr] := by
    dsimp only [tail, u]; cm_unfold
    ipm enter as [[[u0, [u24, [u48, u72]]], [hidx, [hpad, ha104]]], [hch, [hebuf, [herr, hheap]]]]
    ipm update u96 consuming hidx by (forget_u32 _ _)
    ipm update u100 consuming hpad by (forget_ptsTo hpad4)
    have hj : (ptsToUninit (c.ab 0 + 8#64) 24 ∗ ptsToUninit (c.ab 0 + 32#64) 24 ∗
        ptsToUninit (c.ab 0 + 56#64) 24 ∗ ptsToUninit (c.ab 0 + 80#64) 24 ∗
        ptsToUninit (c.ab 0 + 104#64) 4 ∗ ptsToUninit (c.ab 0 + 108#64) 4 ∗
        ptsToUninit (c.ab 0 + 112#64) 48) = ptsToUninit (c.ab 0 + 8#64) 152 := by close_uninit_split
    ipm have hab0 consuming [u0, u24, u48, u72, u96, u100, ha104] by (Entails.of_eq hj)
    cm_apply (cm_err_to_160 c 159 (Or.inr rfl) t cap errPtr ch kb es errP errS hres hk hcase)
  have hstep157 : tail (u (c.ab 0 + 8#64) ∗ u (c.ab 0 + 32#64) ∗ u (c.ab 0 + 56#64) ∗ v (c.ab 0 + 80#64) mk.seed) ⊢
      c.wp 157 [.int .w64 errPtr] := by
    dsimp only [tail, u, v]; cm_unfold
    ipm enter as [[[u0, [u24, [u48, hv]]], rest], [hch, [hebuf, [herr, hheap]]]]
    cm_drop_mk_vec (c.ab 0 + 80#64) 80 159 ht2 hstep159
  have hstep155 : tail (u (c.ab 0 + 8#64) ∗ u (c.ab 0 + 32#64) ∗ v (c.ab 0 + 56#64) mk.iv ∗ v (c.ab 0 + 80#64) mk.seed) ⊢
      c.wp 155 [.int .w64 errPtr] := by
    dsimp only [tail, u, v]; cm_unfold
    ipm enter as [[[u0, [u24, [hv, hv3]]], rest], [hch, [hebuf, [herr, hheap]]]]
    cm_drop_mk_vec (c.ab 0 + 56#64) 56 157 ht2 hstep157
  have hstep153 : tail (u (c.ab 0 + 8#64) ∗ v (c.ab 0 + 32#64) mk.macKey ∗ v (c.ab 0 + 56#64) mk.iv ∗ v (c.ab 0 + 80#64) mk.seed) ⊢
      c.wp 153 [.int .w64 errPtr] := by
    dsimp only [tail, u, v]; cm_unfold
    ipm enter as [[[u0, [hv, [hv2, hv3]]], rest], [hch, [hebuf, [herr, hheap]]]]
    cm_drop_mk_vec (c.ab 0 + 32#64) 32 155 ht2 hstep155
  cm_drop_mk_vec (c.ab 0 + 8#64) 8 153 ht2 hstep153

private theorem cm_err_151_of_err0 (errPtr : BitVec 64) (ch : ProtoChainData)
    (mk : ProtoMessageKeyData) (errP errS : Nat) (hres : c.res = none)
    (hpa : c.physOut + E.errPushP ≤ errP) (hsa : c.slotsOut + E.errPushS ≤ errS) :
    c.errState (c.mkSlot mk) ch (ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 errP errS) ⊢
      c.wp 151 [.int .w64 errPtr] := by
  cm_unfold; ipm enter as [hmk, [hch, [hebuf, [herr, hheap]]]]
  dsimp only [ProstDecodeErr0Own]
  ipm have [exists kb, [pure hk, herr]] from hyp herr
  cm_apply (cm_err_151 c 0 0 errPtr ch mk kb [] errP errS hres hk (Or.inl ⟨rfl, rfl, rfl, hpa, hsa⟩))

private theorem cm_err_150_pad (k : Nat) (w : BitVec 64) (ch : ProtoChainData)
    (mk : ProtoMessageKeyData) (pref : List (BitVec 8)) (paCur saCur : Nat)
    (hres : c.res = none) (hpref_le : pref.length ≤ 40) (hk : k < 11)
    (hw : w = speTagBaseWord + BitVec.ofNat 64 k)
    (hpa : c.physOut + E.errP ≤ paCur) (hsa : c.slotsOut + E.errS ≤ saCur) :
    c.errState (ProtoMessageKeyOwn E.Block (c.ab 0 + 8#64) .full mk ∗
      ptsToUninit (c.ab 0 + 112#64) 8 ∗ ptsTo (c.ab 0 + 120#64) .full pref ∗
      ptsToUninit (c.ab 0 + 120#64 + BitVec.ofNat 64 pref.length) (40 - pref.length)) ch (E.Heap paCur saCur) ⊢
      c.wp 150 [.int .w64 c.fp, .int .w64 w] := by
  have hb112 := c.ab0_off (off := 112) (sz := 48) (by omega)
  have hsum := E.err_sum_eq
  cm_unfold; ipm enter as [[hmk, [u112, [hpref, upad]]], [hch, [hebuf, hheap]]]
  cm_enter_steps
  ipm update exists pad, [pure hpad, hpadM] from hyp upad
  have hpad40 : (pref ++ pad).length = 40 := by simp [hpad]; omega
  have hj1 := (AtomSep.ptsTo_append (addr := c.ab 0 + 120#64) (dq := .full) (bs1 := pref) (bs2 := pad) (by omega)).symm
  ipm have hpad40M consuming [hpref, hpadM] by (Entails.of_eq hj1)
  have hj2 := ptsTo_join_u64 (c.ab 0 + 112#64) w (pref ++ pad) (by omega)
  rw [show (c.ab 0 + 112#64) + 8#64 = c.ab 0 + 120#64 by bv_omega] at hj2
  dsimp only [ProofLib.V4.Val.encodeLE]
  ipm have hkbMem consuming [H, hpad40M] by (Entails.of_eq hj2)
  have hlen48 : (leBytes64 w ++ (pref ++ pad)).length = 48 := by simp [AtomSep.Pure.leBytes64_length, hpad40]
  cm_call_err_from 0 (c.ab 0 + 112#64) (leBytes64 w ++ (pref ++ pad)) hb112 hlen48
  cm_steps
  ipm goal apply by (cm_wp_bupd c 151)
  ipm update ha112 consuming hkbMem by (forget_ptsTo hlen48)
  ipm update intro
  cm_apply (cm_err_151 c 0 0 errPtr ch mk (leBytes64 w ++ (pref ++ pad)) []
    (paCur - E.err72P) (saCur - E.err72S) hres
    (prostKindNonOwning_of_word (pref ++ pad) hpad40 hk hw)
    (Or.inl ⟨rfl, rfl, rfl, by omega, by omega⟩))

private theorem cm_err_150 (k : Nat) (w : BitVec 64) (ch : ProtoChainData)
    (mk : ProtoMessageKeyData) (paCur saCur : Nat) (hres : c.res = none) (hk : k < 11)
    (hw : w = speTagBaseWord + BitVec.ofNat 64 k)
    (hpa : c.physOut + E.errP ≤ paCur) (hsa : c.slotsOut + E.errS ≤ saCur) :
    c.errState (c.mkSlot mk) ch (E.Heap paCur saCur) ⊢ c.wp 150 [.int .w64 c.fp, .int .w64 w] := by
  cm_unfold; ipm enter as [[hmk, ha112], [hch, [hebuf, hheap]]]
  have hsp : ptsToUninit (c.ab 0 + 112#64) 48 =
      (ptsToUninit (c.ab 0 + 112#64) 8 ∗ ptsToUninit (c.ab 0 + 120#64) 40) := by symm; close_uninit_split
  ipm have [u112, u120] consuming ha112 by (Entails.of_eq hsp)
  have hemp : ptsTo (c.ab 0 + 120#64) .full [] = emp := AtomSep.ptsTo_nil _ _
  ipm have hnil by (Entails.of_eq hemp.symm)
  have h0eq : ptsToUninit (c.ab 0 + 120#64) 40 =
      ptsToUninit (c.ab 0 + 120#64 + BitVec.ofNat 64 ([] : List (BitVec 8)).length)
        (40 - ([] : List (BitVec 8)).length) := by simp
  ipm have u120 consuming u120 by (Entails.of_eq h0eq)
  cm_apply (cm_err_150_pad c k w ch mk [] paCur saCur hres (by simp) hk hw hpa hsa)

private theorem cm_err_180 (errPtr mPtr mLen fPtr fLen : BitVec 64) (ch : ProtoChainData)
    (mk : ProtoMessageKeyData) (errP errS : Nat) (hres : c.res = none)
    (hpa : c.physOut + E.errPushP ≤ errP) (hsa : c.slotsOut + E.errPushS ≤ errS) :
    c.errState (ProtoMessageKeyOwn E.Block (c.ab 0 + 8#64) .full mk ∗
      ptsTo (c.ab 0 + 112#64) .full (leBytes64 errPtr) ∗ ptsToUninit (c.ab 0 + 120#64) 40) ch
      (ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 errP errS) ⊢
      c.wp 180 [.int .w64 (c.ab 0 + 112#64), .int .w64 mPtr, .int .w64 mLen, .int .w64 fPtr, .int .w64 c.fp, .int .w64 fLen] := by
  let ent : ProstStackEntry := ⟨mPtr, mLen, fPtr, fLen⟩
  cm_unfold; ipm enter as [[hmk, [hErrSlot, u120]], [hch, [hebuf, [herr, hheap]]]]
  dsimp only [ProstDecodeErr0Own]
  ipm have [exists kb, [pure hk, herr]] from hyp herr
  cm_enter_steps
  cm_call_err_push 0 (c.ab 0 + 112#64) 0 [] (Or.inl ⟨rfl, rfl, rfl, by omega, by omega⟩)
  have herrEq : ProstDecodeErrorInnerOwn E.Block errPtr kb (prostPushCapAfter 0 ([] : List ProstStackEntry).length) ([] ++ [ent]) =
      ProstDecodeErrorInnerOwn E.Block errPtr kb 4 [ent] := by simp [prostPushCapAfter, prostRawVecGrowOneCap]
  have hheapEq : E.ErrHeap 1 (if (0 : Nat) = 0 then errP - E.errPushP else errP)
        (if (0 : Nat) = 0 then errS - E.errPushS else errS) =
      E.ErrHeap 1 (errP - E.errPushP) (errS - E.errPushS) := by simp
  ipm have herr consuming herr by (Entails.of_eq herrEq)
  ipm have hheap consuming hheap by (Entails.of_eq hheapEq)
  cm_steps
  ipm goal apply by (cm_wp_bupd c 151)
  ipm update hSlotF consuming hErrSlot by (forget_u64 _ _)
  ipm update intro
  have hj : (ptsToUninit (c.ab 0 + 112#64) 8 ∗ ptsToUninit (c.ab 0 + 120#64) 40) =
      ptsToUninit (c.ab 0 + 112#64) 48 := by close_uninit_split
  ipm have ha112 consuming [hSlotF, u120] by (Entails.of_eq hj)
  cm_apply (cm_err_151 c 1 4 errPtr ch mk kb [ent] (errP - E.errPushP) (errS - E.errPushS) hres hk
    (Or.inr ⟨rfl, by simp, Nat.le_refl _, by omega, by omega⟩))

private theorem cm_err_170 (wtVal : BitVec 64) (ch : ProtoChainData) (paCur saCur : Nat)
    (hres : c.res = none) (hpa : c.physOut + E.errP ≤ paCur) (hsa : c.slotsOut + E.errS ≤ saCur) :
    c.errState c.ab0 ch (E.Heap paCur saCur) ⊢ c.wp 170 [.int .w64 c.fp, .int .w64 wtVal] := by
  have hb112 := c.ab0_off (off := 112) (sz := 48) (by omega)
  have hsum := E.err_sum_eq
  cm_unfold; ipm enter as [hab0, [hch, [hebuf, hheap]]]
  have hsp : ptsToUninit (c.ab 0 + 8#64) 152 =
      (ptsToUninit (c.ab 0 + 8#64) 104 ∗ ptsToUninit (c.ab 0 + 112#64) 8 ∗
        ptsToUninit (c.ab 0 + 120#64) 1 ∗ ptsToUninit (c.ab 0 + 121#64) 1 ∗
        ptsToUninit (c.ab 0 + 122#64) 38) := by symm; close_uninit_split
  ipm have [u0, [u112, [u120, [u121, u122]]]] consuming hab0 by (Entails.of_eq hsp)
  cm_enter_steps
  ipm update exists pad38, [pure hpad38, hpad38M] from hyp u122
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64, ProofLib.V4.Val.asInt]
  have h120 : ptsTo (c.ab 0 + 120#64) .full [BitVec.truncate 8 wtVal] =
      ptsTo (c.ab 0 + 112#64 + 8#64) .full [BitVec.truncate 8 wtVal] := by congr 1; bv_omega
  have h121 : ptsTo (c.ab 0 + 121#64) .full [2#8] =
      ptsTo (c.ab 0 + 112#64 + 9#64) .full [BitVec.truncate 8 2#32] := by
    congr 1; bv_omega
  have h122 : ptsTo (c.ab 0 + 122#64) .full pad38 = ptsTo (c.ab 0 + 112#64 + 10#64) .full pad38 := by
    congr 1; bv_omega
  ipm have H11 consuming H11 by (Entails.of_eq h120)
  ipm have H1 consuming H1 by (Entails.of_eq h121)
  ipm have hpad38M consuming hpad38M by (Entails.of_eq h122)
  ipm have [exists kb, [pure hkbP, hkbMem]] consuming [H, H11, H1, hpad38M] by
    (pack_kind_wt (c.ab 0 + 112#64) (k := 6) (w := 9223372036854775814#64)
      (BitVec.truncate 8 wtVal) (BitVec.truncate 8 2#32) hpad38 (by decide +kernel)
      (by dsimp only [speTagBaseWord]; decide +kernel))
  cm_call_err_from 0 (c.ab 0 + 112#64) kb hb112 hkbP.1
  cm_steps
  ipm update u112_48 consuming hkbMem by (forget_ptsTo hkbP.1)
  have hj : (ptsToUninit (c.ab 0 + 8#64) 104 ∗ ptsToUninit (c.ab 0 + 112#64) 48) =
      ptsToUninit (c.ab 0 + 8#64) 152 := by close_uninit_split
  ipm have hab0 consuming [u0, u112_48] by (Entails.of_eq hj)
  cm_apply (cm_err_to_160 c 159 (Or.inr rfl) 0 0 errPtr ch kb [] (paCur - E.err72P) (saCur - E.err72S) hres hkbP.2
    (Or.inl ⟨rfl, rfl, rfl, by omega, by omega⟩))

/-! ## 4. Shared Varint, Sub-Call, & Key-Decode Tactics -/

set_option hygiene false in
local macro "cm_z_branch" : tactic => `(tactic| (
  cm_steps
  try (cm_branch hb_z <;> first
    | (exfalso; revert hb_z; decide +kernel)
    | (exfalso; cm_bv hb_z)
    | skip)))

set_option hygiene false in
local macro "cm_nz_err_branch" : tactic => `(tactic| (
  cm_steps
  cm_branch hb_nz <;> first
    | (have hr0_0 : r0 = 0#64 := by cm_bv hb_nz
       ipm have [pure hr0_nz, herr] consuming herr by (prostDecodeErr0Own_peek_nz E.Block r0)
       exact False.elim (hr0_nz hr0_0))
    | skip))

set_option hygiene false in
local macro "cm_vs_lo" addr:term:max off:num v32:term:max hv:term:max : tactic => `(tactic| (
  dsimp only [ptsToU64]
  ipm have [h0lo, h0hi] consuming h0 by (Entails.of_eq (ptsToU64_lo_split $addr $v32 $hv))
  try rw [show ($addr) + 8#64 = c.ab 0 + BitVec.ofNat 64 ($off + 8) by bv_omega,
          show ($addr) + 16#64 = c.ab 0 + BitVec.ofNat 64 ($off + 16) by bv_omega]
  cm_steps
  cm_branch hbit <;> first
    | (exfalso; revert hbit; decide +kernel)
    | (exfalso; cm_bv hbit)
    | skip))

set_option hygiene false in
local macro "cm_vs_forget" addr:term:max off:num rem:num v32:term:max b16:term:max h16:term:max : tactic => `(tactic| (
  try rw [show c.ab 0 + BitVec.ofNat 64 ($off + 8) = ($addr) + 8#64 by bv_omega,
          show c.ab 0 + BitVec.ofNat 64 ($off + 16) = ($addr) + 16#64 by bv_omega]
  try rw [show c.ab 0 + BitVec.ofNat 64 ($off + 4) = ($addr) + 4#64 by bv_omega]
  try rw [show c.ab 0 + BitVec.ofNat 64 ($off + 24) = ($addr) + 24#64 by bv_omega]
  ipm update hSlotU consuming [h0lo, h0hi, h8, h16, uRest] by (forget_res24 $addr $v32 _ $b16 $rem $h16 (by omega))))

set_option hygiene false in
local macro "cm_varint_slice" addr:term:max off:num rem:num okBid:num errBid:num hafter:ident herr_tac:tactic : tactic => `(tactic| (
  ipm have [uSret, uRest] consuming hSlotU by (u_split $addr 24 $rem)
  cm_enter_steps
  ipm goal apply by (ipm_ext_call_gpr0 (sym := 0) (ccId := 1) (nArgs := 3)
    (xs := [$addr, c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1)), BitVec.ofNat 64 (rest.length + 1)])
    (abiSpec := uSubDecodeVarintSliceSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.errP E.errS E.err72P E.err72S
      $addr c.dataPtr c.dq c.bs (b0 :: rest) paCur saCur)
    rfl (by decide +kernel) rfl (by dsimp only [uSubDecodeVarintSliceSpec]; exact c.stk_slice)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (E.sub_decode_varint_slice_ok $addr c.dataPtr c.dq c.bs (b0 :: rest) paCur saCur) rfl rfl)
  dsimp only [uSubDecodeVarintSliceSpec, mkGprRegs, List.getD]
  ipm goal split left [uSret, hdata, hheap]
  · ipm goal split
    · exact ⟨rfl, rfl, by simp, ⟨List.cons_ne_nil _ _, hsafe⟩, hcur_le, hdrop, c.hbs_cap,
        (by simpa using c.ab0_off (off := $off) (sz := 24) (by omega)), c.hbnd, hpa_ve, hsa_ve⟩
    ipm frame
  ipm intro hdvPost
  cases hdv : decodeVarint (b0 :: rest) with
  | some p =>
    rcases p with ⟨vOut, cur1⟩; dsimp only
    ipm have [h0, [h8, [h16, [hdata, hheap]]]] from hyp hdvPost
    obtain ⟨hnlt, hcur1_le, hcur1_drop, hcur_adv⟩ :=
      slice_varint_cursor_advance_u64 c.hbs_cap hbp8 hsl16 c.hbnd hcur_le hdrop hdv
    cm_vs_lo $addr $off 0#32 (Or.inl rfl)
    cm_enter_steps
    cm_branch hcc
    · exfalso; exact hnlt (by have := c.hbs_lt64; simp at hcur_le; cm_bv hcc)
    · cm_enter_steps; cm_enter_steps
      ipm goal apply by (cm_wp_bupd c $okBid)
      cm_vs_forget $addr $off $rem 0#32 (leBytes64 _) (AtomSep.Pure.leBytes64_length _)
      ipm update intro
      ipm goal apply by ($hafter vOut cur1 hdv hcur1_le hcur1_drop)
      cm_unfold; ipm frame
      dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
      ipm goal apply by hcur_adv; ipm frame
  | none =>
    dsimp only
    ipm have [exists boxPtr, [exists pad8, [pure hbP, [h0, [h8, [h16, [herr, [hdata, hheap]]]]]]]] from hyp hdvPost
    obtain ⟨hpad8, _⟩ := hbP
    cm_vs_lo $addr $off 1#32 (Or.inr rfl)
    cm_enter_steps
    ipm goal apply by (cm_wp_bupd c $errBid)
    cm_vs_forget $addr $off $rem 1#32 pad8 hpad8
    ipm update hsl consuming [hs0, hs1] by (forget_u64_pair c.slicePtr _ _)
    ipm update intro
    $herr_tac))

set_option hygiene false in
local macro "cm_varint_3path" hafter_slow:ident hafter_fast:ident herr_slow:tactic : tactic => `(tactic| (
  try ipm have hs0 consuming hs0 by (Entails.of_eq (by simp only [List.length_cons]))
  try ipm have hs1 consuming hs1 by (Entails.of_eq (by simp only [List.length_cons]))
  try rw [show (b0 :: rest).length = rest.length + 1 from rfl]
  have hcons_bs := ptsTo_sub_cons_u8 (dq := c.dq) c.hbs_cap c.hbnd hcur_le hdrop
  dsimp only [ptsToU8] at hcons_bs
  try simp only [List.length_cons] at hcons_bs
  ipm have [hpre, [hb0, hpost]] consuming hdata by (Entails.of_eq hcons_bs)
  cm_enter_steps
  ipm have hdata consuming [hpre, hb0, hpost] by (Entails.of_eq hcons_bs.symm)
  cm_branch hmsb
  · cm_enter_steps
    cm_branch hhi10
    · have h11 : 11 ≤ (b0 :: rest).length := by
        have : 11 ≤ rest.length + 1 := by cm_bv hhi10
        simpa using this
      cm_apply (hslice_sub (Or.inl h11))
    · have hlast_bs := ptsTo_focus_cur_last c.dataPtr c.dq c.bs (b0 :: rest) hne hcur_le hdrop c.hbs_lt64
      try simp only [List.length_cons] at hlast_bs
      have hlast_addr : c.dataPtr + BitVec.ofNat 64 (c.bs.length - 1) =
          c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1)) +
            BitVec.ofNat 64 (rest.length + 1) + 18446744073709551615#64 :=
        (cur_last_eq_sub c.dataPtr (by omega : 1 ≤ rest.length + 1) (by simpa using hcur_le)).symm
      rw [hlast_addr] at hlast_bs
      ipm have [hpreL, hlastB] consuming hdata by (Entails.of_eq hlast_bs)
      cm_enter_steps
      ipm have hdata consuming [hpreL, hlastB] by (Entails.of_eq hlast_bs.symm)
      cm_branch hlast31
      · have hcur_pack := pack_cursor_u64 hbp8 hsl16 (cur := b0 :: rest) hcur_bnd
        try simp only [List.length_cons] at hcur_pack
        ipm have hcur consuming [hbp, hs0, hs1] by hcur_pack
        cm_enter_steps
        ipm goal apply by (ipm_ext_call_gpr2 (sym := 5) (ccId := 5) (nArgs := 1)
          (xs := [c.bufPtrPtr])
          (abiSpec := uSubDecodeVarintSlowSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.errP E.errS E.err72P E.err72S
            c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs (b0 :: rest) paCur saCur)
          rfl (by decide +kernel) rfl (by dsimp only [uSubDecodeVarintSlowSpec]; exact c.stk_slow)
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (E.sub_decode_varint_slow_ok c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs (b0 :: rest) paCur saCur) rfl rfl)
        dsimp only [uSubDecodeVarintSlowSpec, mkGprRegs, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        ipm goal split left [hcur, hdata, hheap]
        · ipm goal split; · exact ⟨rfl, hcur_le, hdrop, c.hbs_cap, c.hbnd, hpa_ve, hsa_ve⟩
          ipm frame
        ipm intro pure r0, pure r1, hslowPost
        cases hdv : decodeVarint (b0 :: rest) with
        | some p =>
          rcases p with ⟨vOut, cur1⟩; dsimp only
          ipm have [pure hsP, [hcur1, [hdata, hheap]]] from hyp hslowPost
          obtain ⟨hr0, hr1, hcur1_le, hcur1_drop⟩ := hsP; subst hr0; rw [hr1]
          cm_steps
          try (cm_branch hbit <;> first | (exfalso; revert hbit; decide +kernel) | (exfalso; cm_bv hbit) | skip)
          cm_apply ($hafter_slow vOut cur1 hdv hcur1_le hcur1_drop)
        | none =>
          dsimp only
          ipm have [pure hsP, [hbp, [hslRef, [hdata, [herr, hheap]]]]] from hyp hslowPost
          obtain ⟨hr0, hr1_nz⟩ := hsP; subst hr0
          cm_steps
          try (cm_branch hbit <;> first | (exfalso; revert hbit; decide +kernel) | (exfalso; cm_bv hbit) | skip)
          $herr_slow
      · have hb7 : ((b0 :: rest).getLast hne).getLsbD 7 = false :=
          cm_sext8_zext32_bit31_false hlast31
        cm_apply (hslice_sub (Or.inr hb7))
  · have hdv := decodeVarint_fast1 (rest := rest) (cm_sext8_64_bit63_false hmsb)
    obtain ⟨hr_le, hr_drop, hcur_adv⟩ := fast1_cursor_advance_u64 c.hbs_cap hbp8 hsl16 c.hbnd hcur_le hdrop
    cm_enter_steps; cm_enter_steps
    have hcur_adv' : (ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗
        ptsTo c.slicePtr .full (leBytes64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1)) + 1#64)) ∗
        ptsTo (c.slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (rest.length + 1) - 1#64))) ⊢
        c.cur rest := by
      have hadd : c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1) + 1) =
          c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1)) + 1#64 := by
        simp only [BitVec.ofNat_add, BitVec.add_assoc]
      rwa [← hadd]
    ipm goal apply by ($hafter_fast (b0.signExtend 64) rest hdv hr_le hr_drop)
    cm_unfold; ipm frame
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
    ipm goal apply by hcur_adv'; ipm frame))

set_option hygiene false in
local macro "cm_ab0_key_pair_err" errPad:ident errBid:num kNum:num wVal:term:max vVal:term:max
    extraSteps:tactic hwProof:term:max : tactic => `(tactic| (
  obtain ⟨hres, hpo, hso⟩ := herr_out (hloop_dk hdk)
  rw [hcostP_dk hdk] at hpa_in hpo; rw [hcostS_dk hdk] at hsa_in hso
  have hsp : ptsToUninit (c.ab 0 + 8#64) 152 =
      (ptsToUninit (c.ab 0 + 8#64) 8 ∗ ptsToUninit (c.ab 0 + 16#64) 8 ∗
        ptsToUninit (c.ab 0 + 24#64) 32 ∗ ptsToUninit (c.ab 0 + 56#64) 104) := by symm; close_uninit_split
  ipm have [u8, [u16, [u24, ha56]]] consuming hab0 by (Entails.of_eq hsp)
  cm_enter_steps; $extraSteps
  ipm goal apply by (cm_wp_bupd c $errBid)
  ipm update [hbp, hsl] consuming hcur by (forget_cursor _ _ _ _)
  ipm update intro
  have hj16 := ptsTo_join_u64 (c.ab 0 + 8#64) ($wVal) (leBytes64 ($vVal)) (by simp [AtomSep.Pure.leBytes64_length])
  rw [show (c.ab 0 + 8#64) + 8#64 = c.ab 0 + 16#64 by bv_omega] at hj16
  ipm goal apply by (wand_elim_r (P := ptsTo (c.ab 0 + 8#64) .full (leBytes64 ($wVal) ++ leBytes64 ($vVal))))
  ipm goal split right [u24, ha56, hch, hbp, hsl, hdata, hheap]
  · dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
    ipm goal apply by (Entails.of_eq hj16); ipm frame
  ipm intro hpref
  have hlen16 : (leBytes64 ($wVal) ++ leBytes64 ($vVal)).length = 16 := by simp [AtomSep.Pure.leBytes64_length]
  have hu24 : ptsToUninit (c.ab 0 + 24#64) 32 =
      ptsToUninit (c.ab 0 + 8#64 + BitVec.ofNat 64 (leBytes64 ($wVal) ++ leBytes64 ($vVal)).length)
        (48 - (leBytes64 ($wVal) ++ leBytes64 ($vVal)).length) := by
    rw [hlen16]; congr 1; bv_omega
  ipm have u24 consuming u24 by (Entails.of_eq hu24)
  cm_apply ($errPad c ch (leBytes64 ($wVal) ++ leBytes64 ($vVal)) paCur saCur hres (by omega)
    (fun pad hpad => by
      rw [List.append_assoc]
      exact prostKindNonOwning_of_word (leBytes64 ($vVal) ++ pad)
        (by simp [AtomSep.Pure.leBytes64_length, hpad, hlen16]) (k := $kNum) (by decide +kernel) $hwProof)
    (by omega) (by omega))))

set_option hygiene false in
local macro "cm_decode_key_ab0" errPad:ident errPadBid:num err15:ident err15Bid:num : tactic => `(tactic| (
  cm_enter_steps
  cm_branch hhi32
  on_goal 1 => (
    have hdk := decodeKey_none_of_hi32 hdv hhi32
    cm_ab0_key_pair_err $errPad $errPadBid 4 9223372036854775812#64 key cm_enter_steps
      (by dsimp only [speTagBaseWord]; decide +kernel))
  have hhi_f : (key >>> 32 != 0#64) = false := hhi32
  cm_enter_steps
  cm_branch hwt_cs
  on_goal 1 => (
    have hdk := decodeKey_none_of_wt_ge6 hdv hhi_f (key_ge6_of_uge_true_v5 hwt_cs)
    cm_ab0_key_pair_err $errPad $errPadBid 3 9223372036854775811#64 (key &&& 7#64) skip
      (by dsimp only [speTagBaseWord]; decide +kernel))
  have hlt6 : key &&& 7#64 < 6#64 := key_lt6_of_uge_false_v5 hwt_cs
  cm_enter_steps
  cm_branch htag0
  on_goal 1 => (
    have hdk := decodeKey_none_of_tag0 hdv hhi_f hlt6 htag0
    obtain ⟨hres, hpo, hso⟩ := herr_out (hloop_dk hdk)
    rw [hcostP_dk hdk] at hpa_in hpo; rw [hcostS_dk hdk] at hsa_in hso
    cm_enter_br
    ipm goal apply by (cm_wp_bupd c $err15Bid)
    ipm update [hbp, hsl] consuming hcur by (forget_cursor _ _ _ _)
    ipm update intro
    cm_apply ($err15 c 5 _ ch paCur saCur hres (by decide +kernel)
      (by dsimp only [speTagBaseWord]; decide +kernel) (by omega) (by omega)))))

set_option hygiene false in
local macro "cm_valid_key" : tactic => `(tactic| (
  obtain ⟨wt, hwt_bv64, htag_bv32, htag_pos, htag29, hdk⟩ := decodeKey_some_of_valid hdv hhi_f hlt6 htag0
  generalize htag_def : key.toNat / 8 = tag at htag_bv32 htag_pos htag29 hdk
  have hwt_tr8_raw : (key &&& 7#64).truncate 8 = BitVec.ofNat 8 wt.toNat := by
    rw [hwt_bv64]; cases wt <;> decide +kernel
  have hwt_tr8 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (key &&& 7#64))) =
      BitVec.ofNat 8 wt.toNat := by rw [hwt_bv64]; cases wt <;> decide +kernel
  have htag_tr32 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 key >>> 3)) =
      BitVec.ofNat 32 tag := by rw [htag_bv32]; exact cm_bv32_trunc_zext64 _))

private theorem pack_wt_err_prefix (addr1 addr2 : BitVec 64) (w : BitVec 64) (v16 : BitVec 16)
    (h : addr1 + 8#64 = addr2) :
    (ptsTo addr1 .full (leBytes64 w) ∗ ptsTo addr2 .full (leBytes16 v16)) ⊢
      ∃ₛ v : BitVec 16, ptsTo addr1 .full (leBytes64 w ++ leBytes16 v) := by
  subst h
  exact Entails.trans (Entails.of_eq (ptsTo_join_u64 addr1 w (leBytes16 v16)
    (by simp [AtomSep.Pure.leBytes16_length])))
    (AtomSep.sepExists_intro (fun v => ptsTo addr1 .full (leBytes64 w ++ leBytes16 v)) v16)

set_option hygiene false in
local macro "cm_ab0_wt_err" errPad:ident errBid:num chArg:term:max hres:ident : tactic => `(tactic| (
  have hsp : ptsToUninit (c.ab 0 + 8#64) 152 =
      (ptsToUninit (c.ab 0 + 8#64) 8 ∗ ptsToUninit (c.ab 0 + 16#64) 2 ∗
        ptsToUninit (c.ab 0 + 18#64) 38 ∗ ptsToUninit (c.ab 0 + 56#64) 104) := by symm; close_uninit_split
  ipm have [u8, [u16, [u18, ha56]]] consuming hab0 by (Entails.of_eq hsp)
  cm_enter_steps; cm_enter_steps
  ipm goal apply by (cm_wp_bupd c $errBid)
  ipm update [hbp, hsl] consuming hcur by (forget_cursor _ _ _ _)
  ipm update intro
  let w : BitVec 64 := 9223372036854775814#64
  ipm goal apply by (wand_elim_r (P := ∃ₛ v16 : BitVec 16, ptsTo (c.ab 0 + 8#64) .full (leBytes64 w ++ leBytes16 v16)))
  ipm goal split right [u18, ha56, hch, hbp, hsl, hdata, hheap]
  · ipm goal apply by (pack_wt_err_prefix (c.ab 0 + 8#64) (c.ab 0 + 16#64) w _ (by bv_omega))
    dsimp only [w]; ipm frame
  ipm intro exists v16, hpref
  have hlen10 : (leBytes64 w ++ leBytes16 v16).length = 10 := by
    simp [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes16_length]
  have hu18 : ptsToUninit (c.ab 0 + 18#64) 38 =
      ptsToUninit (c.ab 0 + 8#64 + BitVec.ofNat 64 (leBytes64 w ++ leBytes16 v16).length)
        (48 - (leBytes64 w ++ leBytes16 v16).length) := by rw [hlen10]; congr 1; bv_omega
  ipm have u18 consuming u18 by (Entails.of_eq hu18)
  cm_apply ($errPad c $chArg (leBytes64 w ++ leBytes16 v16) paCur saCur $hres (by omega)
    (fun pad hpad => by
      rw [List.append_assoc]
      exact prostKindNonOwning_of_word (leBytes16 v16 ++ pad)
        (by simp [AtomSep.Pure.leBytes16_length, hpad, hlen10]) (k := 6) (by decide +kernel)
        (by dsimp only [w, speTagBaseWord]; decide +kernel))
    (by omega) (by omega))))

set_option hygiene false in
local macro "cm_mk_key_err" k:num val:term:max hdk:ident : tactic => `(tactic| (
  obtain ⟨hres, hpa_out, hsa_out⟩ := herr_out (decodeSubmessageLoop_none_of_dk _ mkRem fuel hnle $hdk)
  dsimp only [CMCtx.mkCostP, CMCtx.mkCostS] at hpa_in hpa_out hsa_in hsa_out
  rw [genLoopCost_none_of_dk _ _ _ mkRem fuel hnle $hdk] at hpa_in hpa_out
  rw [genLoopCost_none_of_dk _ _ _ mkRem fuel hnle $hdk] at hsa_in hsa_out
  have hsp : ptsToUninit (c.ab 0 + 112#64) 48 =
      (ptsToUninit (c.ab 0 + 112#64) 8 ∗ ptsToUninit (c.ab 0 + 120#64) 8 ∗
        ptsToUninit (c.ab 0 + 128#64) 32) := by symm; close_uninit_split
  ipm have [u112, [u120, u128]] consuming ha112 by (Entails.of_eq hsp)
  cm_enter_steps
  ipm goal apply by (cm_wp_bupd c 150)
  ipm update [hbp, hsl] consuming hcur by (forget_cursor _ _ _ _)
  ipm update intro
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
  have hu128 : ptsToUninit (c.ab 0 + 128#64) 32 =
      ptsToUninit (c.ab 0 + 120#64 + BitVec.ofNat 64 (leBytes64 ($val)).length)
        (40 - (leBytes64 ($val)).length) := by
    rw [AtomSep.Pure.leBytes64_length]; congr 1; bv_omega
  ipm have u128 consuming u128 by (Entails.of_eq hu128)
  cm_apply (cm_err_150_pad c $k _ ch mk (leBytes64 ($val)) paCur saCur hres
    (by simp [AtomSep.Pure.leBytes64_length]) (by decide +kernel)
    (by dsimp only [speTagBaseWord]; decide +kernel) (by omega) (by omega))))

set_option hygiene false in
local macro "cm_bytes_call" addr:term:max hvec:ident curBs:term:max wtVal:term:max hwt_tr:ident
    ok_tac:tactic err_tac:tactic : tactic => `(tactic| (
  cm_enter_steps
  ipm goal apply by (ipm_ext_call_gpr1 (sym := 2) (ccId := 3) (nArgs := 3)
    (xs := [$wtVal, $addr, c.bufPtrPtr])
    (abiSpec := uSubBytesMergeSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.reallocStackNeed E.freeStackNeed
      E.errPushP E.errPushS E.bytesP E.bytesS wt $addr
      c.bufPtrPtr c.slicePtr c.dataPtr c.dq $curBs c.bs cur1 paCur saCur)
    rfl (by decide +kernel) rfl (by dsimp only [uSubBytesMergeSpec]; exact c.stk_bytes)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (E.sub_bytes_merge_ok wt $addr c.bufPtrPtr c.slicePtr c.dataPtr c.dq $curBs c.bs cur1 paCur saCur) rfl rfl)
  dsimp only [uSubBytesMergeSpec, mkGprRegs, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  ipm goal split left [$hvec, hcur, hdata, hheap]
  · ipm goal split; · exact ⟨$hwt_tr, rfl, rfl, hcur1_le, hcur1_drop, c.hbs_cap, c.hbnd, hpa_b, hsa_b⟩
    ipm frame
  ipm intro pure r0, hbmPost
  cases hmb : mergeBytes wt cur1 with
  | some p =>
    rcases p with ⟨val, cur2⟩; dsimp only
    ipm have [pure hbmP, [hvec', [hcur2, [hdata, hheap]]]] from hyp hbmPost
    obtain ⟨hr0, hcur2_le, hcur2_drop⟩ := hbmP; subst hr0
    have ⟨_, _, _, hdrop2⟩ := mergeBytes_some_drop hmb
    $ok_tac
  | none =>
    dsimp only
    ipm have [hvec', [hbp, [hsl, [hdata, [herr, hheap]]]]] from hyp hbmPost
    $err_tac))

set_option hygiene false in
local macro "cm_int32_call" addr:term:max hidx:ident curVal:term:max wtVal:term:max hwt_tr:ident hbd4:term:max
    ok_tac:tactic err_tac:tactic : tactic => `(tactic| (
  cm_enter_steps
  ipm goal apply by (ipm_ext_call_gpr1 (sym := 4) (ccId := 3) (nArgs := 3)
    (xs := [$wtVal, $addr, c.bufPtrPtr])
    (abiSpec := uSubInt32MergeSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.errP E.errS E.err72P E.err72S
      wt $addr c.bufPtrPtr c.slicePtr c.dataPtr c.dq $curVal c.bs cur1 paCur saCur)
    rfl (by decide +kernel) rfl (by dsimp only [uSubInt32MergeSpec]; exact c.stk_int32)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (E.sub_int32_merge_ok wt $addr c.bufPtrPtr c.slicePtr c.dataPtr c.dq $curVal c.bs cur1 paCur saCur) rfl rfl)
  dsimp only [uSubInt32MergeSpec, mkGprRegs, List.getD, ptsToU32,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  ipm goal split left [$hidx, hcur, hdata, hheap]
  · ipm goal split; · exact ⟨$hwt_tr, rfl, rfl, $hbd4, hcur1_le, hcur1_drop, c.hbs_cap, c.hbnd, hpa_i, hsa_i⟩
    ipm frame
  ipm intro pure r0, hmiPost
  cases hmi : mergeInt32 wt cur1 with
  | some p =>
    rcases p with ⟨val, cur2⟩; dsimp only
    ipm have [pure hmiP, [hidx', [hcur2, [hdata, hheap]]]] from hyp hmiPost
    obtain ⟨hr0, hcur2_le, hcur2_drop⟩ := hmiP; subst hr0
    have ⟨_, _, hdrop2⟩ := mergeInt32_some_drop hmi
    $ok_tac
  | none =>
    dsimp only
    ipm have [hidx', [hbp, [hsl, [hdata, [herr, hheap]]]]] from hyp hmiPost
    $err_tac))

set_option hygiene false in
local macro "cm_skip_call" subD:term:max wtVal:term:max tagVal:term:max dVal:term:max hwt_tr:ident hd_tr:term:max
    ok_tac:tactic err_tac:tactic : tactic => `(tactic| (
  cm_enter_steps
  ipm goal apply by (ipm_ext_call_gpr1 (sym := 3) (ccId := 4) (nArgs := 4)
    (xs := [$wtVal, $tagVal, c.bufPtrPtr, $dVal])
    (abiSpec := uSubSkipFieldSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.errP E.errS E.err72P E.err72S
      wt tag $subD c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs cur1 paCur saCur)
    rfl (by decide +kernel) rfl (by dsimp only [uSubSkipFieldSpec]; exact c.stk_skip (by omega))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (E.sub_skip_field_ok wt tag $subD c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs cur1 paCur saCur) rfl rfl)
  dsimp only [uSubSkipFieldSpec, mkGprRegs, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  ipm goal split left [hcur, hdata, hheap]
  · ipm goal split
    · exact ⟨$hwt_tr, htag_tr32, rfl, $hd_tr, htag29, by have := c.hd32; omega,
        hcur1_le, hcur1_drop, c.hbs_cap, c.hbnd, by omega, by omega⟩
    ipm frame
  ipm intro pure r0, hskPost
  cases hsk : skipUnknownAt $subD tag wt cur1 with
  | some cur2 =>
    dsimp only
    ipm have [pure hskP, [hcur2, [hdata, hheap]]] from hyp hskPost
    obtain ⟨hr0, hcur2_le, hcur2_drop⟩ := hskP; subst hr0
    have ⟨_, _, hdrop2⟩ := skipField_some_drop (2 * cur1.length + 2) $subD tag wt cur1 cur2 hsk
    $ok_tac
  | none =>
    dsimp only
    ipm have [pure hr0_nz, [hbp, [hsl, [hdata, [herr, hheap]]]]] from hyp hskPost
    $err_tac))

set_option hygiene false in
local macro "cm_loop_step_body" rem:ident step:term:max fP:term:max fS:term:max
    introExtra:tactic slotPat:tactic err8_tac:tactic done_tac:tactic
    err_dv_def:tactic after_key_def:tactic slice_sub_def:tactic slow_err_tac:tactic : tactic => `(tactic| (
  have hbs_lt64 := c.hbs_lt64; have hsum := E.err_sum_eq; have hrem_lt64 : $rem < 2 ^ 64 := by omega
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ hfuel; omega
  | succ f ih =>
    intro st cur paCur saCur hfuel hcur_le hdrop
    $introExtra
    have hcur_lt64 : cur.length < 2 ^ 64 := by omega
    cm_unfold; $slotPat
    dsimp only [CMCtx.cur, ProstBufCursorOwn, ptsToU64]
    ipm have [pure hcurP, [hbp, [hs0, hs1]]] from hyp hcur
    obtain ⟨hbp8, hsl16, hcur_bnd⟩ := hcurP
    cm_enter_steps
    cm_branch hls
    · have hle : cur.length ≤ $rem := by cm_bv hls
      cm_enter_br
      cm_branch heq_rem
      · have heq : cur.length = $rem := by cm_bv heq_rem
        $done_tac
      · have hneq : cur.length ≠ $rem := by cm_bv heq_rem
        $err8_tac
    · have hnle : ¬(cur.length ≤ $rem) := by cm_bv hls
      rcases cur with _ | ⟨b0, rest⟩; · simp at hnle
      have hne : b0 :: rest ≠ [] := List.cons_ne_nil _ _
      have hpa_ve : E.errP ≤ paCur := (by
        have := genLoopCost_err_le $step $fP E.errP $rem f st (b0 :: rest) hnle
        dsimp only [CMCtx.mkCostP, CMCtx.ckCostP, CMCtx.chCostP] at hpa_in; omega)
      have hsa_ve : E.errS ≤ saCur := (by
        have := genLoopCost_err_le $step $fS E.errS $rem f st (b0 :: rest) hnle
        dsimp only [CMCtx.mkCostS, CMCtx.ckCostS, CMCtx.chCostS] at hsa_in; omega)
      $err_dv_def
      $after_key_def
      simp only [List.length_cons] at hcur_lt64 hcur_bnd
      $slice_sub_def
      cm_varint_3path hafter_key hafter_key $slow_err_tac))

set_option hygiene false in
local macro "cm_sublen_cc" ok_tac:tactic err_tac:tactic : tactic => `(tactic| (
  cm_unfold; ipm enter as [hslot, [hch, [hcur, [hdata, hheap]]]]
  dsimp only [CMCtx.cur, ProstBufCursorOwn, ptsToU64]
  ipm have [pure hcurP', [hbp, [hs0, hs1]]] from hyp hcur
  obtain ⟨hbp8', hsl16', hcur1_bnd⟩ := hcurP'
  cm_enter_steps
  cm_branch hcc
  · have hlt : cur1.length < subLen.toNat := by cm_bv hcc
    $err_tac
  · have hge : subLen.toNat ≤ cur1.length := by cm_bv hcc
    $ok_tac))

set_option hygiene false in
local macro "cm_sublen_cs" ok_tac:tactic err_tac:tactic : tactic => `(tactic| (
  cm_unfold; ipm enter as [hslot, [hch, [hcur, [hdata, hheap]]]]
  dsimp only [CMCtx.cur, ProstBufCursorOwn, ptsToU64]
  ipm have [pure hcurP', [hbp, [hs0, hs1]]] from hyp hcur
  obtain ⟨hbp8', hsl16', hcur1_bnd⟩ := hcurP'
  cm_enter_steps
  cm_branch hcs
  · have hge : subLen.toNat ≤ cur1.length := by cm_bv hcs
    $ok_tac
  · have hlt : cur1.length < subLen.toNat := by cm_bv hcs
    $err_tac))

set_option hygiene false in
local macro "cm_loop_dv_err_prep" rem:ident : tactic => `(tactic| (
  have hdk := decodeKey_none_of_varint_none hdv
  dsimp only [CMCtx.mkCostP, CMCtx.mkCostS, CMCtx.ckCostP, CMCtx.ckCostS, CMCtx.chCostP, CMCtx.chCostS] at hpa_in hsa_in
  rw [genLoopCost_none_of_dk _ _ _ $rem f hnle hdk] at hpa_in
  rw [genLoopCost_none_of_dk _ _ _ $rem f hnle hdk] at hsa_in))

set_option hygiene false in
local macro "cm_loop_ih_eqs" step:term:max fP:term:max fS:term:max rem:ident hm:term:max : tactic => `(tactic| (
  have hcp := genLoopCost_step_eq $step $fP E.errP $rem f (s := st) hnle hdk
  have hcs := genLoopCost_step_eq $step $fS E.errS $rem f (s := st) hnle hdk
  have hlp := decodeSubmessageLoop_step_eq $step $rem f (s := st) hnle hdk
  rw [$hm:term] at hcp hcs hlp; dsimp only at hcp hcs hlp))

set_option hygiene false in
local macro "cm_mk_err180_tail" hres:ident errP:term:max errS:term:max : tactic => `(tactic| (
  cm_nz_err_branch
  have hsp : ptsToUninit (c.ab 0 + 112#64) 48 =
      (ptsToUninit (c.ab 0 + 112#64) 8 ∗ ptsToUninit (c.ab 0 + 120#64) 40) := by symm; close_uninit_split
  ipm have [u112, u120] consuming ha112 by (Entails.of_eq hsp)
  cm_enter_steps
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64, ptsToU64]
  cm_apply (cm_err_180 c r0 _ _ _ _ ch mk ($errP) ($errS) $hres (by omega) (by omega))))

set_option hygiene false in
local macro "cm_ck_err166_tail" hres:ident errP:term:max errS:term:max : tactic => `(tactic| (
  cm_nz_err_branch
  ipm have [u8, ha16] consuming hab0 by (u_split (c.ab 0 + 8#64) 8 144)
  cm_enter_steps
  rw [hch_same]
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64, ptsToU64]
  cm_apply (cm_err_166 c r0 _ _ _ _ ch ($errP) ($errS) $hres (by omega) (by omega))))

/-! ## 5. `MessageKey` Push (`b125..b127`), Field Dispatch (`b69`), Loop (`b60`), & Tag 4 (`b38`) -/

private theorem cm_copy_mk_126 (cap' targetRem : Nat) (bufPtr' d1 d2 : BitVec 64)
    (mk : ProtoMessageKeyData) (ch : ProtoChainData) (pa' sa' : Nat) (Frame : SepProp)
    (hch104 : c.chainPtr.toNat + 104 ≤ 2 ^ 64) (hlt_cap : ch.messageKeys.length < cap')
    (hc63 : cap' < 2 ^ 63) (h104c63 : 104 * cap' < 2 ^ 63)
    (hbp_ne : bufPtr' ≠ 0#64) (hbp_al : bufPtr'.toNat % 8 = 0)
    (hbp_bd : bufPtr'.toNat + 104 * cap' ≤ 2 ^ 64)
    (hcap_after : c.mode = .fresh → cap' = exactVecCap (ch.messageKeys.length + 1))
    (hk : (c.ab0 ∗ c.chain { ch with messageKeys := ch.messageKeys ++ [mk] } ∗
        E.Heap pa' sa' ∗ Frame) ⊢ c.wp45 targetRem d1 d2) :
    (c.mkSlot mk ∗
      RustVecU8Own E.Block c.chainPtr .full ch.senderRatchetKey ∗
      RustVecU8Own E.Block (c.chainPtr + 24#64) .full ch.senderRatchetKeyPrivate ∗
      ptsTo (c.chainPtr + 48#64) .full (leBytes64 (BitVec.ofNat 64 cap')) ∗
      ptsTo (c.chainPtr + 56#64) .full (leBytes64 bufPtr') ∗
      ptsTo (c.chainPtr + 64#64) .full (leBytes64 (BitVec.ofNat 64 ch.messageKeys.length)) ∗
      ProtoMessageKeySliceOwn E.Block bufPtr' .full ch.messageKeys ∗
      ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * ch.messageKeys.length))
        (104 * (cap' - ch.messageKeys.length)) ∗
      E.Block bufPtr' (104 * cap') ∗
      OptProtoChainKeyOwn E.Block (c.chainPtr + 72#64) .full ch.chainKey ∗
      E.Heap pa' sa' ∗ Frame) ⊢
    c.wp 126 (c.loopArgs targetRem d1 d2 ++ [.int .w64 (BitVec.ofNat 64 ch.messageKeys.length)]) := by
  let len := ch.messageKeys.length
  let dst := bufPtr' + BitVec.ofNat 64 (104 * len)
  have h64 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide +kernel
  have h104_lt64 : 104 * len < 2 ^ 64 := by dsimp only [len]; omega
  have hdst104 : dst.toNat + 104 ≤ 2 ^ 64 := by dsimp only [dst, len]; bv_omega
  have hu_tail : ptsToUninit dst (104 * (cap' - len)) =
      (ptsToUninit dst 104 ∗ ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (len + 1)))
        (104 * (cap' - (len + 1)))) := by
    rw [show 104 * (cap' - len) = 104 + 104 * (cap' - (len + 1)) by dsimp only [len]; omega,
      ptsToUninit_add (by dsimp only [len]; omega),
      show dst + 104#64 = bufPtr' + BitVec.ofNat 64 (104 * (len + 1)) by dsimp only [dst, len]; bv_omega]
  cm_unfold
  ipm enter as [[hmk, ha112], [hsrk, [hsrkp, [hcap, [hptr, [hlen, [hslice, [huTail, [hblk, [hck, [hheap, hfr]]]]]]]]]]]
  ipm have [exists mkRaw, [pure hraw104, [hsrcRaw, hwand]]] consuming hmk by
    (reloc_protoMessageKey E.Block .full mk (c.ab 0 + 8#64) dst hdst104)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hcat⟩ := split_bytes_104 hraw104
  have hsrc_sp := hcat ▸ ptsTo_chunks_104 (c.ab 0 + 8#64) .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6
  rw [show (c.ab 0 + 8#64) + 16#64 = c.ab 0 + 24#64 by bv_omega,
    show (c.ab 0 + 8#64) + 32#64 = c.ab 0 + 40#64 by bv_omega,
    show (c.ab 0 + 8#64) + 48#64 = c.ab 0 + 56#64 by bv_omega,
    show (c.ab 0 + 8#64) + 64#64 = c.ab 0 + 72#64 by bv_omega,
    show (c.ab 0 + 8#64) + 80#64 = c.ab 0 + 88#64 by bv_omega,
    show (c.ab 0 + 8#64) + 96#64 = c.ab 0 + 104#64 by bv_omega] at hsrc_sp
  have hdst_comb := (hcat ▸ ptsTo_chunks_104 dst .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6).symm
  have hmadd : bufPtr' + BitVec.ofNat 64 ch.messageKeys.length * 104#64 = dst :=
    madd_104_eq bufPtr' len h104_lt64
  have hu_chunks := uninit_chunks_104 dst hdst104
  conv at hu_chunks => rhs; rw [← hmadd]
  ipm have [s0, [s1, [s2, [s3, [s4, [s5, s6]]]]]] consuming hsrcRaw by (Entails.of_eq hsrc_sp)
  ipm have [hdstU, huRest] consuming huTail by (Entails.of_eq hu_tail)
  ipm have [d0, [d1u, [d2u, [d3u, [d4u, [d5u, d6u]]]]]] consuming hdstU by (Entails.of_eq hu_chunks)
  cm_enter_steps
  dsimp only [ProofLib.V4.MemW.bytes]
  have htake : ∀ {bs : List (BitVec 8)} {n : Nat}, bs.length = n → List.take n (List.drop 0 bs) = bs :=
    fun h => by rw [List.drop_zero, List.take_of_length_le (Nat.le_of_eq h)]
  have hrt128 : ∀ {bs : List (BitVec 8)}, bs.length = 16 →
      Val.encodeLE .w128 (Val.decodeLE .w128 (List.take 16 (List.drop 0 bs))) = bs := fun h => by
    rw [htake h]; exact ProofLib.V4.Val.encodeLE_decodeLE .w128 h
  have hrt64 : ∀ {bs : List (BitVec 8)}, bs.length = 8 →
      Val.encodeLE .w64 (Val.decodeLE .w64 (List.take 8 (List.drop 0 bs))) = bs := fun h => by
    rw [htake h]; exact ProofLib.V4.Val.encodeLE_decodeLE .w64 h
  rw [hmadd, ofNat64_add_one (by omega : len + 1 < 2 ^ 64),
    hrt128 hc0, hrt128 hc1, hrt128 hc2, hrt128 hc3, hrt128 hc4, hrt128 hc5, hrt64 hc6]
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
  ipm have hsrcRaw consuming [s0, s1, s2, s3, s4, s5, s6] by (Entails.of_eq hsrc_sp.symm)
  ipm goal apply by (cm_wp_bupd c 45)
  ipm update ha8_104 consuming hsrcRaw by (forget_ptsTo hraw104)
  ipm update intro
  have hj152 : (ptsToUninit (c.ab 0 + 8#64) 104 ∗ ptsToUninit (c.ab 0 + 112#64) 48) =
      ptsToUninit (c.ab 0 + 8#64) 152 := by close_uninit_split
  ipm have hab0 consuming [ha8_104, ha112] by (Entails.of_eq hj152)
  have hc_ne0 : cap' ≠ 0 := by omega
  ipm goal apply by hk
  cm_unfold; ipm frame
  ipm goal apply by (pack_chain_mode_after_push c.mode E.Block c.chainPtr ch mk cap' hch104 hcap_after)
  ipm frame
  unfold VecProtoMessageKeyExactCapOwn ptsToU64; ipm goal exists bufPtr'
  simp only [hc_ne0, ↓reduceIte, List.length_append, List.length_singleton]
  ipm goal split; · exact ⟨by have := hch104; bv_omega, by omega, hc63, h104c63, hbp_ne, hbp_al, hbp_bd⟩
  rw [show (c.chainPtr + 48#64) + 8#64 = c.chainPtr + 56#64 by bv_omega,
    show (c.chainPtr + 48#64) + 16#64 = c.chainPtr + 64#64 by bv_omega]
  ipm frame
  ipm goal apply by (Entails.of_eq (protoMessageKeySliceOwn_append E.Block .full ch.messageKeys mk bufPtr' h104_lt64).symm)
  ipm frame
  ipm goal apply hyp hwand
  ipm goal apply by (Entails.of_eq hdst_comb)
  ipm frame

private theorem cm_mk_push_125 (targetRem : Nat) (d1 d2 : BitVec 64) (mk : ProtoMessageKeyData)
    (ch : ProtoChainData) (paCur saCur : Nat) (Frame : SepProp)
    (hlen_cap : ch.messageKeys.length < E.lenCap)
    (hpa_in : E.grow104P c.mode ch.messageKeys.length ≤ paCur)
    (hsa_in : E.grow104S c.mode ch.messageKeys.length ≤ saCur)
    (hk : ∀ paNext saNext : Nat,
      paCur - E.grow104P c.mode ch.messageKeys.length ≤ paNext →
      saCur - E.grow104S c.mode ch.messageKeys.length ≤ saNext →
      (c.ab0 ∗ c.chain { ch with messageKeys := ch.messageKeys ++ [mk] } ∗ E.Heap paNext saNext ∗ Frame) ⊢
      c.wp45 targetRem d1 d2) :
    (c.mkSlot mk ∗ c.chain ch ∗ E.Heap paCur saCur ∗ Frame) ⊢
    c.wp 125 (c.loopArgs targetRem d1 d2) := by
  have h64 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide +kernel
  ipm enter as [hmk, [hch, [hheap, hfr]]]
  ipm have [exists cap, [pure hchP, [hsrk, [hsrkp, [hvec, hck]]]]] consuming hch by
    (unpack_chain_mode_for_push c.mode E.Block c.chainPtr ch)
  obtain ⟨hch104, hcap_mode⟩ := hchP
  dsimp only [VecProtoMessageKeyExactCapOwn, ptsToU64]
  ipm have [exists bufPtr, [pure hvecP, [hcap, [hptr, [hlen, hvecRest]]]]] from hyp hvec
  obtain ⟨hhdr24, hle_cap, hc63, h104c63, hbp_ne, hbp_al, hbp_bd⟩ := hvecP
  have hvrClean : (if cap = 0 then emp else ProtoMessageKeySliceOwn E.Block bufPtr .full ch.messageKeys ∗
        (if Dfrac.full = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * ch.messageKeys.length))
          (104 * (cap - ch.messageKeys.length)) ∗ E.Block bufPtr (104 * cap) else emp)) =
      (if cap = 0 then emp else ProtoMessageKeySliceOwn E.Block bufPtr .full ch.messageKeys ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * ch.messageKeys.length))
          (104 * (cap - ch.messageKeys.length)) ∗ E.Block bufPtr (104 * cap)) := by simp
  ipm have hvecRest consuming hvecRest by (Entails.of_eq hvrClean)
  rw [show (c.chainPtr + 48#64) + 8#64 = c.chainPtr + 56#64 by bv_omega,
    show (c.chainPtr + 48#64) + 16#64 = c.chainPtr + 64#64 by bv_omega]
  cm_enter_steps
  cm_branch heq
  · have hcap_eq : ch.messageKeys.length = cap := by cm_bv heq
    by_cases hc0 : cap = 0
    · have hnil : ch.messageKeys = [] := List.eq_nil_of_length_eq_zero (hcap_eq.trans hc0)
      subst hc0
      rcases ch with ⟨srk, srkp, mks, ck⟩; dsimp only at hnil; subst hnil
      ipm have hvecRest consuming hvecRest by (ite_eq_true_of (p := (0 : Nat) = 0) rfl)
      ipm ctx clear [hvecRest]
      cm_enter_steps
      ipm goal apply by (ipm_ext_call_gpr0 (sym := 6) (ccId := 6) (nArgs := 1)
        (xs := [c.chainPtr + 48#64])
        (abiSpec := uGrow104FreshSpec E.Heap E.Block E.mallocStackNeed (E.grow104P c.mode 0) (E.grow104S c.mode 0)
          (c.chainPtr + 48#64) bufPtr paCur saCur)
        rfl (by decide +kernel) rfl (by dsimp only [uGrow104FreshSpec]; exact c.stk_growF)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (E.grow_104_fresh_ok c.mode (c.chainPtr + 48#64) bufPtr paCur saCur) rfl rfl)
      dsimp only [uGrow104FreshSpec, mkGprRegs, List.getD, ptsToU64]
      rw [show (c.chainPtr + 48#64) + 8#64 = c.chainPtr + 56#64 by bv_omega]
      ipm goal split left [hcap, hptr, hheap]
      · ipm goal split; · exact ⟨rfl, by omega, hpa_in, hsa_in⟩
        ipm frame
      ipm intro [exists newPtr, [pure hnpP, [hcap, [hptr, [huNew, [hblkNew, hheap]]]]]]
      obtain ⟨hnp_ne, hnp_al16, _, hnp_bd⟩ := hnpP
      cm_br
      ipm goal apply by (cm_copy_mk_126 c 4 targetRem newPtr d1 d2 mk ⟨srk, srkp, [], ck⟩
        (paCur - E.grow104P c.mode 0) (saCur - E.grow104S c.mode 0) Frame
        hch104 (by simp) (by decide +kernel) (by decide +kernel) hnp_ne (by omega) hnp_bd (fun _ => rfl)
        (hk _ _ (Nat.le_refl _) (Nat.le_refl _)))
      dsimp only [ProtoMessageKeySliceOwn]
      have h0eq : ptsToUninit newPtr 416 =
          ptsToUninit (newPtr + BitVec.ofNat 64 (104 * ([] : List ProtoMessageKeyData).length))
            (104 * (4 - ([] : List ProtoMessageKeyData).length)) := by simp
      ipm have huNew consuming huNew by (Entails.of_eq h0eq)
      ipm frame
    · have h1 : 1 ≤ ch.messageKeys.length := by omega
      obtain ⟨hnc_gt, hnc63, h104nc63⟩ := grow_mk_cap_bounds hlen_cap E.lenCap_le h1
      ipm have hvecRest consuming hvecRest by (ite_eq_false_of hc0)
      ipm have [hslice, [huTail, hblk]] from hyp hvecRest
      ipm have [exists sliceRaw, [exists Hslice, [pure hslP, [hrawMem, hHslice]]]] consuming hslice by
        (relocAny_mkSlice E.Block .full ch.messageKeys (by omega) bufPtr)
      obtain ⟨hsl_len, hsl_restore⟩ := hslP; subst hcap_eq
      let newCap := rawVecGrowOneCap ch.messageKeys.length
      have huEq : ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * ch.messageKeys.length))
            (104 * (ch.messageKeys.length - ch.messageKeys.length)) =
          ptsToUninit (bufPtr + BitVec.ofNat 64 sliceRaw.length)
            (104 * ch.messageKeys.length - sliceRaw.length) := by
        rw [hsl_len, Nat.sub_self, Nat.sub_self]
      ipm have huTail consuming huTail by (Entails.of_eq huEq)
      cm_enter_steps
      ipm goal apply by (ipm_ext_call_gpr0 (sym := 6) (ccId := 6) (nArgs := 1)
        (xs := [c.chainPtr + 48#64])
        (abiSpec := uGrow104GrowSpec E.Heap E.Block E.reallocStackNeed E.lenCap c.mode
          (E.grow104P c.mode ch.messageKeys.length) (E.grow104S c.mode ch.messageKeys.length)
          (c.chainPtr + 48#64) bufPtr sliceRaw ch.messageKeys.length paCur saCur)
        rfl (by decide +kernel) rfl (by dsimp only [uGrow104GrowSpec]; exact c.stk_growG)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (E.grow_104_grow_ok c.mode (c.chainPtr + 48#64) bufPtr sliceRaw ch.messageKeys.length paCur saCur) rfl rfl)
      dsimp only [uGrow104GrowSpec, mkGprRegs, List.getD, ptsToU64]
      rw [show (c.chainPtr + 48#64) + 8#64 = c.chainPtr + 56#64 by bv_omega]
      ipm goal split left [hcap, hptr, hrawMem, huTail, hblk, hheap]
      · ipm goal split; · exact ⟨rfl, by omega, h1, hlen_cap, hcap_mode, hbp_ne, by omega, hpa_in, hsa_in⟩
        ipm frame
      ipm intro [exists newPtr, [pure hnpP, [hcap, [hptr, [hrawNew, [huNew, [hblkNew, hheap]]]]]]]
      obtain ⟨hnp_ne, hnp_al16, _, hnp_bd⟩ := hnpP
      cm_br
      have huNewEq : ptsToUninit (newPtr + BitVec.ofNat 64 sliceRaw.length)
            (104 * newCap - sliceRaw.length) =
          ptsToUninit (newPtr + BitVec.ofNat 64 (104 * ch.messageKeys.length))
            (104 * (newCap - ch.messageKeys.length)) := by
        rw [hsl_len, show 104 * newCap - 104 * ch.messageKeys.length =
          104 * (newCap - ch.messageKeys.length) by dsimp [newCap]; omega]
      ipm have huNew consuming huNew by (Entails.of_eq huNewEq)
      ipm have hsliceNew consuming [hrawNew, hHslice] by (hsl_restore newPtr (by dsimp [newCap] at *; omega))
      ipm goal apply by (cm_copy_mk_126 c newCap targetRem newPtr d1 d2 mk ch
        (paCur - E.grow104P c.mode ch.messageKeys.length) (saCur - E.grow104S c.mode ch.messageKeys.length) Frame
        hch104 hnc_gt hnc63 h104nc63 hnp_ne (by omega) (by dsimp [newCap] at *; omega)
        (fun hm_f => by
          have hf := hcap_mode hm_f
          have h4 : 4 ≤ exactVecCap ch.messageKeys.length := exactVecCap_ge_four_of_pos h1
          rw [exactVecCap]; simp only [← hf, ↓reduceIte, hc0]
          dsimp only [newCap, rawVecGrowOneCap]; rw [Nat.max_eq_max, Nat.max_eq_left (by omega)])
        (hk _ _ (Nat.le_refl _) (Nat.le_refl _)))
      ipm frame
  · have hlt_cap : ch.messageKeys.length < cap := by
      have hne : ch.messageKeys.length ≠ cap := by cm_bv heq
      omega
    have hc_ne0 : cap ≠ 0 := by omega
    ipm have hvecRest consuming hvecRest by (ite_eq_false_of hc_ne0)
    ipm have [hslice, [huTail, hblk]] from hyp hvecRest
    ipm goal apply by (cm_copy_mk_126 c cap targetRem bufPtr d1 d2 mk ch paCur saCur Frame
      hch104 hlt_cap hc63 h104c63 hbp_ne hbp_al hbp_bd
      (fun hm_f => by
        have hf := hcap_mode hm_f
        rw [exactVecCap]; simp only [← hf, show ¬(ch.messageKeys.length = cap) by omega, ↓reduceIte])
      (hk paCur saCur (Nat.sub_le _ _) (Nat.sub_le _ _)))
    ipm frame

set_option hygiene false in
local macro "cm_mk_bytes_arm" tagN:num origAddr:term:max callAddr:term:max hvec:ident curBs:term:max upd:term:max : tactic => `(tactic| (
  have hpa_b : E.bytesP wt cur1 ≤ paCur := by
    rw [show E.mkFieldP mk $tagN wt cur1 = E.bytesP wt cur1 from rfl] at hpa_f; omega
  have hsa_b : E.bytesS wt cur1 ≤ saCur := by
    rw [show E.mkFieldS mk $tagN wt cur1 = E.bytesS wt cur1 from rfl] at hsa_f; omega
  dsimp only [ProtoMessageKeyOwn, ptsToU32]
  ipm have [exists pad4, [pure hmkP, [hv0, [hv1, [hv2, [hv3, [hidx, hpad]]]]]]] from hyp hmk
  obtain ⟨hmk104, hpad4⟩ := hmkP
  have hvec_eq : ($origAddr) = ($callAddr) := by bv_omega
  ipm have hvec_call consuming $hvec by (Entails.of_eq (congrArg (fun a => RustVecU8Own E.Block a .full ($curBs)) hvec_eq))
  cm_bytes_call $callAddr hvec_call $curBs (key &&& 7#64) hwt_tr8
    (cm_z_branch; cm_enter_br
     ipm have hvec' consuming hvec' by (Entails.of_eq (congrArg (fun a => RustVecU8Own E.Block a .full val) hvec_eq.symm))
     ipm goal apply by (wand_elim_r (P := ProtoMessageKeyOwn E.Block (c.ab 0 + 8#64) .full ($upd val)))
     ipm goal split right [ha112, hch, hcur2, hdata, hheap]
     · ipm goal apply by (pack_mk_own E.Block (c.ab 0 + 8#64) ($upd val) pad4 hmk104 hpad4); ipm frame
     ipm intro hmk'
     cm_apply (hrec ($upd val) cur2 (paCur - E.bytesP wt cur1) (saCur - E.bytesS wt cur1)
       (E.bytesP wt cur1) (E.bytesS wt cur1) (by simp only [mergeMessageKeyField, hmb, Option.map_some]) rfl rfl
       (by rw [hdrop2, List.length_drop]; omega) hcur2_le hcur2_drop (Nat.le_refl _) (Nat.le_refl _)))
    (obtain ⟨hres, hpo, hso⟩ := hmk_none_cost (E.bytesP wt cur1) (E.bytesS wt cur1)
       (by simp only [mergeMessageKeyField, hmb, Option.map_none]) rfl rfl
     ipm have hvec' consuming hvec' by (Entails.of_eq (congrArg (fun a => RustVecU8Own E.Block a .full ($curBs)) hvec_eq.symm))
     ipm goal apply by (wand_elim_r (P := ProtoMessageKeyOwn E.Block (c.ab 0 + 8#64) .full mk))
     ipm goal split right [ha112, hch, hbp, hsl, hdata, herr, hheap]
     · ipm goal apply by (pack_mk_own E.Block (c.ab 0 + 8#64) mk pad4 hmk104 hpad4); ipm frame
     ipm intro hmk'
     cm_mk_err180_tail hres (paCur - E.bytesP wt cur1 + E.errPushP) (saCur - E.bytesS wt cur1 + E.errPushS))))

private theorem cm_mk_field_73 (targetRem mkRem : Nat) (d1 d2 key : BitVec 64)
    (tag : Nat) (wt : WireType) (ch : ProtoChainData) (mk : ProtoMessageKeyData)
    (cur1 : List (BitVec 8)) (paCur saCur : Nat)
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (htag_gt2 : 2 < tag) (htag29 : tag < 2 ^ 29)
    (hwt_tr8 : (key &&& 7#64).truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hpa_f : E.errP + E.mkFieldP mk tag wt cur1 ≤ paCur)
    (hsa_f : E.errS + E.mkFieldS mk tag wt cur1 ≤ saCur)
    (hrec : ∀ (mk2 : ProtoMessageKeyData) (cur2 : List (BitVec 8)) (pa2 sa2 fp fs : Nat),
      mergeMessageKeyField (c.depth - 2) mk tag wt cur1 = some (mk2, cur2) →
      E.mkFieldP mk tag wt cur1 = fp → E.mkFieldS mk tag wt cur1 = fs →
      cur2.length ≤ cur1.length → cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
      paCur - fp ≤ pa2 → saCur - fs ≤ sa2 →
      c.state (c.mkSlot mk2) ch cur2 pa2 sa2 ⊢ c.wp60 targetRem mkRem d1 d2)
    (hmk_none_cost : ∀ (fp fs : Nat), mergeMessageKeyField (c.depth - 2) mk tag wt cur1 = none →
      E.mkFieldP mk tag wt cur1 = fp → E.mkFieldS mk tag wt cur1 = fs →
      c.errBud paCur saCur (E.errP + fp + c.growP ch) (E.errS + fs + c.growS ch)) :
    c.state (c.mkSlot mk) ch cur1 paCur saCur ⊢
      c.wp 73 ([.int .w64 (key &&& 7#64), .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 tag))] ++
        c.loopArgs targetRem d1 d2 ++ [.int .w64 (BitVec.ofNat 64 mkRem)]) := by
  have hsum := E.err_sum_eq
  have htag_tr32 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 tag)) = BitVec.ofNat 32 tag :=
    cm_bv32_trunc_zext64 _
  cm_unfold; ipm enter as [[hmk, ha112], [hch, [hcur, [hdata, hheap]]]]
  cm_enter_steps
  cm_branch heq3
  · have ht3 : tag = 3 := by cm_bv heq3
    subst ht3
    cm_mk_bytes_arm 3 ((c.ab 0 + 8#64) + 24#64) (c.ab 0 + 32#64) hv1 (mk.macKey) (fun v => { mk with macKey := v })
  · have hne3 : tag ≠ 3 := by cm_bv heq3
    cm_enter_steps
    cm_branch heq4
    · have ht4 : tag = 4 := by cm_bv heq4
      subst ht4
      cm_mk_bytes_arm 4 ((c.ab 0 + 8#64) + 48#64) (c.ab 0 + 56#64) hv2 (mk.iv) (fun v => { mk with iv := v })
    · have hne4 : tag ≠ 4 := by cm_bv heq4
      cm_enter_steps
      cm_branch hne5
      · have hne5' : tag ≠ 5 := by cm_bv hne5
        have ⟨hmf_eq, hfp, hfs⟩ :
            mergeMessageKeyField (c.depth - 2) mk tag wt cur1 =
              (skipUnknownAt (c.depth - 2) tag wt cur1).map (fun r => (mk, r)) ∧
            E.mkFieldP mk tag wt cur1 = E.errP ∧ E.mkFieldS mk tag wt cur1 = E.errS := by
          match tag, (by omega : tag ≠ 1), (by omega : tag ≠ 2), hne3, hne4, hne5' with
          | 0, _, _, _, _, _ | _ + 6, _, _, _, _, _ => exact ⟨rfl, rfl, rfl⟩
        have hpa_s : E.errP ≤ paCur := by rw [hfp] at hpa_f; omega
        have hsa_s : E.errS ≤ saCur := by rw [hfs] at hsa_f; omega
        cm_skip_call (c.depth - 2) (key &&& 7#64) (BitVec.zeroExtend 64 (BitVec.ofNat 32 tag))
          (BitVec.zeroExtend 64 (BitVec.truncate 32 d2)) hwt_tr8 (by rw [← hd2_eq]; exact cm_bv32_trunc_zext64 _)
          (cm_z_branch
           cm_apply (hrec mk cur2 paCur saCur E.errP E.errS (by rw [hmf_eq, hsk]; rfl) hfp hfs
             (by rw [hdrop2, List.length_drop]; omega) hcur2_le hcur2_drop (by omega) (by omega)))
          (cm_steps; cm_branch hz
           · exfalso; exact hr0_nz (by cm_bv hz)
           · cm_enter_br
             obtain ⟨hres, hpo, hso⟩ := hmk_none_cost E.errP E.errS (by rw [hmf_eq, hsk]; rfl) hfp hfs
             dsimp only [ptsToU64]
             cm_apply (cm_err_151_of_err0 c r0 ch mk (paCur - E.err72P) (saCur - E.err72S) hres (by omega) (by omega)))
      · have ht5 : tag = 5 := by cm_bv hne5
        subst ht5
        cm_mk_bytes_arm 5 ((c.ab 0 + 8#64) + 72#64) (c.ab 0 + 80#64) hv3 (mk.seed) (fun v => { mk with seed := v })

private theorem cm_mk_field_69 (targetRem mkRem fuel : Nat) (d1 d2 key : BitVec 64)
    (ch : ProtoChainData) (mk : ProtoMessageKeyData) (b0 : BitVec 8) (rest cur1 : List (BitVec 8))
    (paCur saCur : Nat) (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hnle : ¬((b0 :: rest).length ≤ mkRem)) (hdv : decodeVarint (b0 :: rest) = some (key, cur1))
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hpa_in : c.mkCostP mkRem (fuel + 1) mk (b0 :: rest) + c.growP ch ≤ paCur)
    (hsa_in : c.mkCostS mkRem (fuel + 1) mk (b0 :: rest) + c.growS ch ≤ saCur)
    (herr_out : c.mkLoop mkRem (fuel + 1) mk (b0 :: rest) = none →
      c.errBud paCur saCur (c.mkCostP mkRem (fuel + 1) mk (b0 :: rest) + c.growP ch)
        (c.mkCostS mkRem (fuel + 1) mk (b0 :: rest) + c.growS ch))
    (hnext : ∀ (tag : Nat) (wt : WireType) (mk2 : ProtoMessageKeyData) (cur2 : List (BitVec 8)) (pa2 sa2 : Nat),
      decodeKey (b0 :: rest) = some ((tag, wt), cur1) →
      mergeMessageKeyField (c.depth - 2) mk tag wt cur1 = some (mk2, cur2) →
      cur2.length ≤ cur1.length → cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
      paCur - E.mkFieldP mk tag wt cur1 ≤ pa2 → saCur - E.mkFieldS mk tag wt cur1 ≤ sa2 →
      c.state (c.mkSlot mk2) ch cur2 pa2 sa2 ⊢ c.wp60 targetRem mkRem d1 d2) :
    c.state (c.mkSlot mk) ch cur1 paCur saCur ⊢
      c.wp 69 (c.loopArgs targetRem d1 d2 ++ [.int .w64 key, .int .w64 (BitVec.ofNat 64 mkRem)]) := by
  have hsum := E.err_sum_eq
  cm_unfold; ipm enter as [[hmk, ha112], [hch, [hcur, [hdata, hheap]]]]
  cm_enter_steps
  cm_branch hhi32
  · have hdk := decodeKey_none_of_hi32 hdv (by simpa [ProofLib.V4.evalCmpPred, bne_iff_ne] using hhi32)
    cm_mk_key_err 4 key hdk
  · have hhi_f : (key >>> 32 != 0#64) = false := by simpa [ProofLib.V4.evalCmpPred] using hhi32
    cm_enter_steps
    cm_branch hwt6
    · have hdk := decodeKey_none_of_wt_ge6 hdv hhi_f (key_ge6_of_uge_true_v5 hwt6)
      cm_mk_key_err 3 (key &&& 7#64) hdk
    · have hlt6 : key &&& 7#64 < 6#64 := key_lt6_of_uge_false_v5 hwt6
      cm_enter_steps
      cm_branch htag0
      · have hdk := decodeKey_none_of_tag0 hdv hhi_f hlt6 (by simpa [ProofLib.V4.evalCmpPred] using htag0)
        obtain ⟨hres, hpa_out, hsa_out⟩ := herr_out (decodeSubmessageLoop_none_of_dk _ mkRem fuel hnle hdk)
        dsimp only [CMCtx.mkCostP, CMCtx.mkCostS] at hpa_in hpa_out hsa_in hsa_out
        rw [genLoopCost_none_of_dk _ _ _ mkRem fuel hnle hdk] at hpa_in hpa_out
        rw [genLoopCost_none_of_dk _ _ _ mkRem fuel hnle hdk] at hsa_in hsa_out
        cm_enter_br
        ipm goal apply by (cm_wp_bupd c 150)
        ipm update [hbp, hsl] consuming hcur by (forget_cursor _ _ _ _)
        ipm update intro
        cm_apply (cm_err_150 c 5 _ ch mk paCur saCur hres (by decide +kernel)
          (by dsimp only [speTagBaseWord]; decide +kernel) (by omega) (by omega))
      · cm_valid_key; have hwt_tr8 := hwt_tr8_raw
        have hcostP_eq := genLoopCost_step_eq (mergeMessageKeyField (c.depth - 2)) E.mkFieldP E.errP mkRem fuel (s := mk) hnle hdk
        have hcostS_eq := genLoopCost_step_eq (mergeMessageKeyField (c.depth - 2)) E.mkFieldS E.errS mkRem fuel (s := mk) hnle hdk
        have hloop_eq := decodeSubmessageLoop_step_eq (mergeMessageKeyField (c.depth - 2)) mkRem fuel (s := mk) hnle hdk
        have hrec : ∀ (mk2 : ProtoMessageKeyData) (cur2 : List (BitVec 8)) (pa2 sa2 fp fs : Nat),
            mergeMessageKeyField (c.depth - 2) mk tag wt cur1 = some (mk2, cur2) →
            E.mkFieldP mk tag wt cur1 = fp → E.mkFieldS mk tag wt cur1 = fs →
            cur2.length ≤ cur1.length → cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
            paCur - fp ≤ pa2 → saCur - fs ≤ sa2 →
            c.state (c.mkSlot mk2) ch cur2 pa2 sa2 ⊢ c.wp60 targetRem mkRem d1 d2 :=
          fun mk2 cur2 pa2 sa2 fp fs hm hfp hfs h1 h2 h3 h4 h5 =>
            hnext tag wt mk2 cur2 pa2 sa2 hdk hm h1 h2 h3 (by rw [hfp]; exact h4) (by rw [hfs]; exact h5)
        have hmk_none_cost : ∀ (fp fs : Nat), mergeMessageKeyField (c.depth - 2) mk tag wt cur1 = none →
            E.mkFieldP mk tag wt cur1 = fp → E.mkFieldS mk tag wt cur1 = fs →
            c.errBud paCur saCur (E.errP + fp + c.growP ch) (E.errS + fs + c.growS ch) := fun fp fs hm hfp hfs => by
          obtain ⟨hres, hpo, hso⟩ := herr_out (by rw [CMCtx.mkLoop, hloop_eq, hm])
          dsimp only [CMCtx.mkCostP, CMCtx.mkCostS] at hpo hso
          rw [hcostP_eq, hfp, hm] at hpo; rw [hcostS_eq, hfs, hm] at hso; exact ⟨hres, by omega, by omega⟩
        have hpa_f : E.errP + E.mkFieldP mk tag wt cur1 ≤ paCur := by dsimp only [CMCtx.mkCostP] at hpa_in; rw [hcostP_eq] at hpa_in; omega
        have hsa_f : E.errS + E.mkFieldS mk tag wt cur1 ≤ saCur := by dsimp only [CMCtx.mkCostS] at hsa_in; rw [hcostS_eq] at hsa_in; omega
        cm_enter_steps; rw [htag_bv32]
        cm_branch hle2
        · have htag_le2 : tag ≤ 2 := by cm_bv hle2
          cm_enter_steps
          cm_branch heq1
          · have ht1 : tag = 1 := by cm_bv heq1
            subst ht1
            have hpa_i : E.errP ≤ paCur := by omega
            have hsa_i : E.errS ≤ saCur := by omega
            dsimp only [ProtoMessageKeyOwn, ptsToU32]
            ipm have [exists pad4, [pure hmkP, [hv0, [hv1, [hv2, [hv3, [hidx, hpad]]]]]]] from hyp hmk
            obtain ⟨hmk104, hpad4⟩ := hmkP
            have hidx_addr : (c.ab 0 + 8#64) + 96#64 = c.ab 0 + 104#64 := by bv_omega
            rw [hidx_addr]
            cm_int32_call (c.ab 0 + 104#64) hidx (mk.index) (key &&& 7#64) hwt_tr8
              (c.ab0_off (off := 104) (sz := 4) (by omega))
              (cm_z_branch; cm_enter_br
               rw [← hidx_addr]
               ipm have hmk' consuming [hv0, hv1, hv2, hv3, hidx', hpad] by
                 (pack_mk_own E.Block (c.ab 0 + 8#64) { mk with index := val } pad4 hmk104 hpad4)
               cm_apply (hrec { mk with index := val } cur2 paCur saCur E.errP E.errS
                 (by unfold mergeMessageKeyField; simp [hmi]) rfl rfl
                 (by rw [hdrop2, List.length_drop]; omega) hcur2_le hcur2_drop (by omega) (by omega)))
              (obtain ⟨hres, hpo, hso⟩ := hmk_none_cost E.errP E.errS (by unfold mergeMessageKeyField; simp [hmi]) rfl rfl
               rw [← hidx_addr]
               ipm have hmk' consuming [hv0, hv1, hv2, hv3, hidx', hpad] by
                 (pack_mk_own E.Block (c.ab 0 + 8#64) mk pad4 hmk104 hpad4)
               cm_mk_err180_tail hres (paCur - E.err72P) (saCur - E.err72S))
          · have hne1 : tag ≠ 1 := by cm_bv heq1
            have ht2 : tag = 2 := by omega
            subst ht2; cm_enter_br
            cm_mk_bytes_arm 2 (c.ab 0 + 8#64) (c.ab 0 + 8#64) hv0 (mk.cipherKey) (fun v => { mk with cipherKey := v })
        · have htag_gt2 : 2 < tag := by cm_bv hle2
          cm_apply (cm_mk_field_73 c targetRem mkRem d1 d2 key tag wt ch mk cur1 paCur saCur
            hd2_eq hcur1_le hcur1_drop htag_gt2 htag29 hwt_tr8 hpa_f hsa_f hrec hmk_none_cost)

private theorem cm_mk_loop_60 (targetRem mkRem : Nat) (d1 d2 : BitVec 64) (ch : ProtoChainData)
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hmkRem_le : mkRem ≤ c.bs.length) (hlen_cap : ch.messageKeys.length < E.lenCap) :
    ∀ (fuel : Nat) (mk : ProtoMessageKeyData) (cur : List (BitVec 8)) (paCur saCur : Nat),
      cur.length - mkRem < fuel → cur.length ≤ c.bs.length → cur = c.bs.drop (c.bs.length - cur.length) →
      c.mkCostP mkRem fuel mk cur + c.growP ch ≤ paCur →
      c.mkCostS mkRem fuel mk cur + c.growS ch ≤ saCur →
      (c.mkLoop mkRem fuel mk cur = none →
        c.errBud paCur saCur (c.mkCostP mkRem fuel mk cur + c.growP ch) (c.mkCostS mkRem fuel mk cur + c.growS ch)) →
      (∀ mk' cur', c.mkLoop mkRem fuel mk cur = some (mk', cur') →
        cur'.length = mkRem ∧
        ∀ pa' sa', paCur - (c.mkCostP mkRem fuel mk cur + c.growP ch) ≤ pa' →
          saCur - (c.mkCostS mkRem fuel mk cur + c.growS ch) ≤ sa' →
          c.state c.ab0 { ch with messageKeys := ch.messageKeys ++ [mk'] } cur' pa' sa' ⊢
            c.wp45 targetRem d1 d2) →
      c.state (c.mkSlot mk) ch cur paCur saCur ⊢ c.wp60 targetRem mkRem d1 d2 := by
  cm_loop_step_body mkRem (mergeMessageKeyField (c.depth - 2)) E.mkFieldP E.mkFieldS
    (intro hpa_in hsa_in herr_out hok_out)
    (ipm enter as [[hmk, ha112], [hch, [hcur, [hdata, hheap]]]])
    (obtain ⟨hres, hpa_out, hsa_out⟩ := herr_out (by simp [CMCtx.mkLoop, decodeSubmessageLoop, hle, hneq])
     simp only [CMCtx.mkCostP, CMCtx.mkCostS, genLoopCost, hle, hneq, ↓reduceIte] at hpa_in hpa_out hsa_in hsa_out
     cm_enter_br
     ipm goal apply by (cm_wp_bupd c 150)
     ipm update hsl consuming [hs0, hs1] by (forget_u64_pair c.slicePtr _ _)
     ipm update intro
     cm_apply (cm_err_150 c 8 _ ch st paCur saCur hres (by decide +kernel) (by dsimp only [speTagBaseWord]; decide +kernel) (by omega) (by omega)))
    (have ⟨_, hcont⟩ := hok_out st cur (by simp [CMCtx.mkLoop, decodeSubmessageLoop, heq])
     simp only [CMCtx.mkCostP, CMCtx.mkCostS, genLoopCost, heq, Nat.le_refl, ↓reduceIte, Nat.zero_add] at hpa_in hsa_in hcont
     ipm have hcur consuming [hbp, hs0, hs1] by (pack_cursor_u64 hbp8 hsl16 hcur_bnd)
     cm_apply (cm_mk_push_125 c targetRem d1 d2 st ch paCur saCur
       (c.cur cur ∗ ptsTo c.dataPtr c.dq c.bs) hlen_cap hpa_in hsa_in fun paNext saNext hpaN hsaN => by
         ipm enter as [hab0, [hch', [hheap, [hcur, hdata]]]]
         cm_apply (hcont paNext saNext hpaN hsaN)))
    (have herr_dv : ∀ errPtr, decodeVarint (b0 :: rest) = none →
         c.errState (c.mkSlot st) ch (ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 (paCur - E.err72P) (saCur - E.err72S)) ⊢
         c.wp 151 [.int .w64 errPtr] := fun errPtr hdv => by
       cm_loop_dv_err_prep mkRem
       obtain ⟨hres, hpo, hso⟩ := herr_out (decodeSubmessageLoop_none_of_dk _ mkRem f hnle hdk)
       dsimp only [CMCtx.mkCostP, CMCtx.mkCostS] at hpo hso
       rw [genLoopCost_none_of_dk _ _ _ mkRem f hnle hdk] at hpo; rw [genLoopCost_none_of_dk _ _ _ mkRem f hnle hdk] at hso
       exact cm_err_151_of_err0 c errPtr ch st (paCur - E.err72P) (saCur - E.err72S) hres (by omega) (by omega))
    (have hafter_key := fun key cur1 hdv hcur1_le hcur1_drop => by
       obtain ⟨_, hcur1_lt, _⟩ := decodeVarint_len_drop hdv
       exact cm_mk_field_69 c targetRem mkRem f d1 d2 key ch st b0 rest cur1 paCur saCur
         hd2_eq hnle hdv hcur1_le hcur1_drop hpa_in hsa_in herr_out
         fun tag wt mk2 cur2 pa2 sa2 hdk hm hlen2 hle2 hdrop2 hpa2 hsa2 => by
           cm_loop_ih_eqs (mergeMessageKeyField (c.depth - 2)) E.mkFieldP E.mkFieldS mkRem hm
           exact ih mk2 cur2 pa2 sa2 (by omega) hle2 hdrop2
             (by dsimp only [CMCtx.mkCostP] at hpa_in ⊢; rw [hcp] at hpa_in; omega)
             (by dsimp only [CMCtx.mkCostS] at hsa_in ⊢; rw [hcs] at hsa_in; omega)
             (fun hn => by
               obtain ⟨hres, hpo, hso⟩ := herr_out (by dsimp only [CMCtx.mkLoop] at hn ⊢; rw [hlp]; exact hn)
               dsimp only [CMCtx.mkCostP, CMCtx.mkCostS] at hpo hso ⊢; rw [hcp] at hpo; rw [hcs] at hso
               exact ⟨hres, by omega, by omega⟩)
             (fun mk' cur' hs => by
               obtain ⟨hl, hc⟩ := hok_out mk' cur' (by dsimp only [CMCtx.mkLoop] at hs ⊢; rw [hlp]; exact hs)
               dsimp only [CMCtx.mkCostP, CMCtx.mkCostS] at hc ⊢; rw [hcp, hcs] at hc
               exact ⟨hl, fun pa' sa' hp hs' => hc pa' sa' (by omega) (by omega)⟩))
    (have hslice_sub : (11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast hne).getLsbD 7 = false) →
         (c.mkSlot st ∗ c.chain ch ∗ c.sliceBuf (b0 :: rest) ∗ ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur) ⊢
         c.wp 65 ([.int .w64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))),
           .int .w64 (BitVec.ofNat 64 (rest.length + 1))] ++
           c.loopArgs targetRem d1 d2 ++ [.int .w64 (BitVec.ofNat 64 mkRem), .int .w64 c.slicePtr]) := fun hsafe => by
       cm_unfold; ipm enter as [[hmk, hSlotU], [hch, [[hbp, [hs0, hs1]], [hdata, hheap]]]]
       cm_varint_slice (c.ab 0 + 112#64) 112 24 69 151 hafter_key (cm_apply (herr_dv boxPtr hdv)))
    (cm_enter_br
     ipm goal apply by (cm_wp_bupd c 151)
     ipm update hsl consuming hslRef by (forget_sliceRef _ _ _)
     ipm update intro
     dsimp only [ptsToU64]; cm_apply (herr_dv r1 hdv))

private theorem cm_tag4_after_59 (targetRem : Nat) (d1 d2 subLen : BitVec 64)
    (ch : ProtoChainData) (cur cur1 : List (BitVec 8)) (paCur saCur : Nat)
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hcur_le : cur.length ≤ c.bs.length) (hdrop : cur = c.bs.drop (c.bs.length - cur.length))
    (hlen_cap : ch.messageKeys.length < E.lenCap)
    (hdv : decodeVarint cur = some (subLen, cur1))
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hpa_in : c.cfP ch 4 .lengthDelimited cur ≤ paCur) (hsa_in : c.cfS ch 4 .lengthDelimited cur ≤ saCur)
    (herr_out : mergeChainField c.depth ch 4 .lengthDelimited cur = none →
      c.errBud paCur saCur (c.cfP ch 4 .lengthDelimited cur) (c.cfS ch 4 .lengthDelimited cur))
    (hok_out : c.tagOk 4 .lengthDelimited ch cur paCur saCur (c.wp45 targetRem d1 d2)) :
    c.state (c.mkSlot emptyMessageKey) ch cur1 paCur saCur ⊢
      c.wp 59 (c.loopArgs targetRem d1 d2 ++ [.int .w64 subLen]) := by
  have hbs_lt64 := c.hbs_lt64; have hsum := E.err_sum_eq; have hcur1_lt64 : cur1.length < 2 ^ 64 := by omega
  cm_sublen_cc (
    rw [bv64_sub_ofNat hcur1_lt64 hge]
    have hfp : c.cfP ch 4 .lengthDelimited cur =
        E.errP + c.mkCostP (cur1.length - subLen.toNat) (cur1.length + 1) emptyMessageKey cur1 + c.growP ch := by
      unfold CMCtx.cfP ProtoMergeEnv.chainFieldP genDelimitedCost; simp [hdv, Nat.not_lt.mpr hge]
    have hfs : c.cfS ch 4 .lengthDelimited cur =
        E.errS + c.mkCostS (cur1.length - subLen.toNat) (cur1.length + 1) emptyMessageKey cur1 + c.growS ch := by
      unfold CMCtx.cfS ProtoMergeEnv.chainFieldS genDelimitedCost; simp [hdv, Nat.not_lt.mpr hge]
    ipm have hcur1 consuming [hbp, hs0, hs1] by (pack_cursor_u64 hbp8' hsl16' hcur1_bnd)
    cm_apply (cm_mk_loop_60 c targetRem (cur1.length - subLen.toNat) d1 d2 ch hd2_eq (by omega) hlen_cap
      (cur1.length + 1) emptyMessageKey cur1 paCur saCur (by omega) hcur1_le hcur1_drop
      (by rw [hfp] at hpa_in; omega) (by rw [hfs] at hsa_in; omega)
      (fun hn => by
        obtain ⟨hres, hpo, hso⟩ := herr_out (by unfold mergeChainField mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hn])
        rw [hfp] at hpo; rw [hfs] at hso; exact ⟨hres, by omega, by omega⟩)
      (fun mk' cur' hs => by
        have hmf_s : mergeChainField c.depth ch 4 .lengthDelimited cur =
            some ({ ch with messageKeys := ch.messageKeys ++ [mk'] }, cur') := by
          unfold mergeChainField mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hs]
        have hmd_s : mergeLengthDelimited (mergeMessageKeyField (c.depth - 2)) .lengthDelimited emptyMessageKey cur =
            some (mk', cur') := by unfold mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hs]
        obtain ⟨hcur'_le, hcur'_drop⟩ := cm_delim_drop_chain (mergeMessageKeyField_some_drop (c.depth - 2)) hcur_le hdrop hmd_s
        refine ⟨decodeSubmessageLoop_len_eq _ _ _ _ _ _ _ hs, fun pa' sa' hpa' hsa' => ?_⟩
        dsimp only [CMCtx.tagOk] at hok_out; rw [hfp, hfs] at hok_out
        exact hok_out { ch with messageKeys := ch.messageKeys ++ [mk'] } cur' hmf_s hcur'_le hcur'_drop pa' sa' (by omega) (by omega)))
  ) (
    obtain ⟨hres, hpo, hso⟩ := herr_out (by unfold mergeChainField mergeLengthDelimited; simp [hdv, hlt])
    simp only [CMCtx.cfP, CMCtx.cfS, ProtoMergeEnv.chainFieldP, ProtoMergeEnv.chainFieldS, genDelimitedCost,
      beq_self_eq_true, ↓reduceIte, hdv, hlt] at hpa_in hpo hsa_in hso
    cm_enter_br
    ipm goal apply by (cm_wp_bupd c 150)
    ipm update hsl consuming [hs0, hs1] by (forget_u64_pair c.slicePtr _ _)
    ipm update intro
    cm_apply (cm_err_150 c 7 _ ch emptyMessageKey paCur saCur hres (by decide +kernel)
      (by dsimp only [speTagBaseWord]; decide +kernel) (by omega) (by omega)))

private theorem cm_tag4_slice_55 (targetRem : Nat) (d1 d2 : BitVec 64)
    (ch : ProtoChainData) (b0 : BitVec 8) (rest : List (BitVec 8)) (paCur saCur : Nat)
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hcur_le : (b0 :: rest).length ≤ c.bs.length)
    (hdrop : b0 :: rest = c.bs.drop (c.bs.length - (b0 :: rest).length))
    (hlen_cap : ch.messageKeys.length < E.lenCap)
    (hpa_in : c.cfP ch 4 .lengthDelimited (b0 :: rest) ≤ paCur)
    (hsa_in : c.cfS ch 4 .lengthDelimited (b0 :: rest) ≤ saCur)
    (herr_out : mergeChainField c.depth ch 4 .lengthDelimited (b0 :: rest) = none →
      c.errBud paCur saCur (c.cfP ch 4 .lengthDelimited (b0 :: rest)) (c.cfS ch 4 .lengthDelimited (b0 :: rest)))
    (hok_out : c.tagOk 4 .lengthDelimited ch (b0 :: rest) paCur saCur (c.wp45 targetRem d1 d2))
    (hbp8 : c.bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl16 : c.slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hsafe : 11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast (List.cons_ne_nil _ _)).getLsbD 7 = false) :
    (c.mkSlot emptyMessageKey ∗ c.chain ch ∗ c.sliceBuf (b0 :: rest) ∗ ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur) ⊢
    c.wp 55 ([.int .w64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))),
      .int .w64 (BitVec.ofNat 64 (rest.length + 1))] ++ c.loopArgs targetRem d1 d2 ++ [.int .w64 c.slicePtr]) := by
  have hsum := E.err_sum_eq
  have hpa_ve : E.errP ≤ paCur := by simp only [CMCtx.cfP, ProtoMergeEnv.chainFieldP, genDelimitedCost] at hpa_in; omega
  have hsa_ve : E.errS ≤ saCur := by simp only [CMCtx.cfS, ProtoMergeEnv.chainFieldS, genDelimitedCost] at hsa_in; omega
  have hafter_sublen := fun subLen cur1 hdv hcur1_le hcur1_drop =>
    cm_tag4_after_59 c targetRem d1 d2 subLen ch (b0 :: rest) cur1 paCur saCur
      hd2_eq hcur_le hdrop hlen_cap hdv hcur1_le hcur1_drop hpa_in hsa_in herr_out hok_out
  cm_unfold; ipm enter as [[hmk, hSlotU], [hch, [[hbp, [hs0, hs1]], [hdata, hheap]]]]
  cm_varint_slice (c.ab 0 + 112#64) 112 24 59 151 hafter_sublen (
    obtain ⟨hres, hpo, hso⟩ := herr_out (by unfold mergeChainField mergeLengthDelimited; simp [hdv])
    simp only [CMCtx.cfP, CMCtx.cfS, ProtoMergeEnv.chainFieldP, ProtoMergeEnv.chainFieldS, genDelimitedCost,
      beq_self_eq_true, ↓reduceIte, hdv, Nat.add_zero] at hpa_in hsa_in hpo hso
    cm_apply (cm_err_151_of_err0 c boxPtr ch emptyMessageKey (paCur - E.err72P) (saCur - E.err72S) hres (by omega) (by omega)))

private theorem cm_tag4_38 (targetRem : Nat) (wt : WireType) (d1 d2 : BitVec 64)
    (ch : ProtoChainData) (cur : List (BitVec 8)) (paCur saCur : Nat)
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hcur_le : cur.length ≤ c.bs.length) (hdrop : cur = c.bs.drop (c.bs.length - cur.length))
    (hlen_cap : ch.messageKeys.length < E.lenCap)
    (hpa_in : c.cfP ch 4 wt cur ≤ paCur) (hsa_in : c.cfS ch 4 wt cur ≤ saCur)
    (herr_out : mergeChainField c.depth ch 4 wt cur = none → c.errBud paCur saCur (c.cfP ch 4 wt cur) (c.cfS ch 4 wt cur))
    (hok_out : c.tagOk 4 wt ch cur paCur saCur (c.wp45 targetRem d1 d2)) :
    c.state c.ab0 ch cur paCur saCur ⊢ c.wp 38 (c.wtArgs (BitVec.ofNat 64 wt.toNat) targetRem d1 d2) := by
  have hbs_lt64 := c.hbs_lt64; have hsum := E.err_sum_eq; have hcur_lt64 : cur.length < 2 ^ 64 := by omega
  have hpa_ve : E.errP ≤ paCur := by simp only [CMCtx.cfP, ProtoMergeEnv.chainFieldP, genDelimitedCost] at hpa_in; omega
  have hsa_ve : E.errS ≤ saCur := by simp only [CMCtx.cfS, ProtoMergeEnv.chainFieldS, genDelimitedCost] at hsa_in; omega
  cm_unfold; ipm enter as [hab0, [hch, [hcur, [hdata, hheap]]]]
  cm_enter_steps
  cm_branch hne2
  · have hwt_ne : wt ≠ .lengthDelimited := fun h => by
      subst h; simp [WireType.toNat] at hne2
    obtain ⟨hres, hpo, hso⟩ := herr_out (by unfold mergeChainField mergeLengthDelimited; cases wt <;> simp at hwt_ne ⊢)
    simp only [CMCtx.cfP, CMCtx.cfS, ProtoMergeEnv.chainFieldP, ProtoMergeEnv.chainFieldS, genDelimitedCost,
      beq_iff_eq, hwt_ne, ↓reduceIte, Nat.add_zero] at hpa_in hpo hsa_in hso
    ipm goal apply by (cm_wp_bupd c 170)
    ipm update [hbp, hsl] consuming hcur by (forget_cursor _ _ _ _)
    ipm update intro
    cm_apply (cm_err_170 c (BitVec.ofNat 64 wt.toNat) ch paCur saCur hres (by omega) (by omega))
  · have hwt : wt = .lengthDelimited := by
      cases wt <;> first | rfl | (exfalso; simp [WireType.toNat] at hne2)
    subst hwt
    have hsp : ptsToUninit (c.ab 0 + 8#64) 152 =
        (ptsToUninit (c.ab 0 + 8#64) 8 ∗ ptsToUninit (c.ab 0 + 16#64) 8 ∗
         ptsToUninit (c.ab 0 + 24#64) 16 ∗ ptsToUninit (c.ab 0 + 40#64) 8 ∗
         ptsToUninit (c.ab 0 + 48#64) 16 ∗ ptsToUninit (c.ab 0 + 64#64) 8 ∗
         ptsToUninit (c.ab 0 + 72#64) 16 ∗ ptsToUninit (c.ab 0 + 88#64) 8 ∗
         ptsToUninit (c.ab 0 + 96#64) 8 ∗ ptsToUninit (c.ab 0 + 104#64) 4 ∗
         ptsToUninit (c.ab 0 + 108#64) 4 ∗ ptsToUninit (c.ab 0 + 112#64) 48) := by symm; close_uninit_split
    ipm have [u8, [u16, [u24, [u40, [u48, [u64, [u72, [u88, [u96, [u104, [u108, ha112]]]]]]]]]]]
      consuming hab0 by (Entails.of_eq hsp)
    v5_ipm_do prog_enter
    ipm update exists pad4, [pure hpad4, hpad4Mem] from hyp u108
    dsimp only [CMCtx.cur, ProstBufCursorOwn, ptsToU64]
    ipm have [pure hcurP, [hbp, [hs0, hs1]]] from hyp hcur
    obtain ⟨hbp8, hsl16, hcur_bnd⟩ := hcurP
    cm_steps
    ipm goal apply by (wand_elim_r (P := ProtoMessageKeyOwn E.Block (c.ab 0 + 8#64) .full emptyMessageKey))
    ipm goal split right [hch, hdata, hheap, ha112, hbp, hs0, hs1]
    · ipm goal apply by (pack_empty_mk E.Block (c.ab 0) (by have := c.hab; omega) pad4 hpad4)
      ipm frame
    ipm intro hmk0
    cm_branch hlen0
    · have hcur0 : cur = [] := by
        have h0 : cur.length = 0 := by cm_bv hlen0
        exact List.eq_nil_of_length_eq_zero h0
      subst hcur0; obtain ⟨hres, hpo, hso⟩ := herr_out rfl
      simp only [CMCtx.cfP, CMCtx.cfS, ProtoMergeEnv.chainFieldP, ProtoMergeEnv.chainFieldS, genDelimitedCost,
        beq_self_eq_true, ↓reduceIte, decodeVarint] at hpa_in hsa_in hpo hso
      cm_enter_br
      ipm goal apply by (cm_wp_bupd c 150)
      ipm update hsl consuming [hs0, hs1] by (forget_u64_pair c.slicePtr _ _)
      ipm update intro
      cm_apply (cm_err_150 c 1 _ ch emptyMessageKey paCur saCur hres (by decide +kernel)
        (by dsimp only [speTagBaseWord]; decide +kernel) (by omega) (by omega))
    · rcases cur with _ | ⟨b0, rest⟩; · exfalso; simp at hlen0
      simp only [List.length_cons] at hcur_lt64 hcur_bnd
      have hne : b0 :: rest ≠ [] := List.cons_ne_nil _ _
      have herr_dv : ∀ errPtr, decodeVarint (b0 :: rest) = none →
          c.errState (c.mkSlot emptyMessageKey) ch
            (ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 (paCur - E.err72P) (saCur - E.err72S)) ⊢
          c.wp 151 [.int .w64 errPtr] := fun errPtr hdv => by
        obtain ⟨hres, hpo, hso⟩ := herr_out (by unfold mergeChainField mergeLengthDelimited; simp [hdv])
        simp only [CMCtx.cfP, CMCtx.cfS, ProtoMergeEnv.chainFieldP, ProtoMergeEnv.chainFieldS, genDelimitedCost,
          beq_self_eq_true, ↓reduceIte, hdv, Nat.add_zero] at hpa_in hsa_in hpo hso
        exact cm_err_151_of_err0 c errPtr ch emptyMessageKey (paCur - E.err72P) (saCur - E.err72S)
          hres (by omega) (by omega)
      have hafter_sublen := fun subLen cur1 hdv hcur1_le hcur1_drop =>
        cm_tag4_after_59 c targetRem d1 d2 subLen ch (b0 :: rest) cur1 paCur saCur
          hd2_eq hcur_le hdrop hlen_cap hdv hcur1_le hcur1_drop hpa_in hsa_in herr_out hok_out
      have hslice_sub := fun hsafe =>
        cm_tag4_slice_55 c targetRem d1 d2 ch b0 rest paCur saCur hd2_eq hcur_le hdrop hlen_cap
          hpa_in hsa_in herr_out hok_out hbp8 hsl16 hsafe
      cm_varint_3path hafter_sublen hafter_sublen (
        cm_enter_steps; cm_branch hz
        · exfalso; exact hr1_nz (by cm_bv hz)
        · cm_enter_br
          ipm goal apply by (cm_wp_bupd c 151)
          ipm update hsl consuming hslRef by (forget_sliceRef _ _ _)
          ipm update intro
          dsimp only [ptsToU64]; cm_apply (herr_dv r1 hdv))

/-! ## 6. `ChainKey` Field Dispatch (`b111`), Loop (`b102`), & Tag 3 (`b47`, `b49`) -/

private theorem cm_ck_field_111 (outerRem ckRem fuel : Nat) (key d1 d2 : BitVec 64)
    (ch : ProtoChainData) (ck : ProtoChainKeyData) (cur cur1 : List (BitVec 8)) (paCur saCur : Nat)
    (hch_ck : ch.chainKey = some ck) (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hdv : decodeVarint cur = some (key, cur1))
    (hpa_in : c.ckCostP ckRem (fuel + 1) ck cur ≤ paCur) (hsa_in : c.ckCostS ckRem (fuel + 1) ck cur ≤ saCur)
    (hnle : ¬ cur.length ≤ ckRem)
    (herr_out : c.ckLoop ckRem (fuel + 1) ck cur = none →
      c.errBud paCur saCur (c.ckCostP ckRem (fuel + 1) ck cur) (c.ckCostS ckRem (fuel + 1) ck cur))
    (hrec : ∀ (ck' : ProtoChainKeyData) (cur2 : List (BitVec 8)) (pa' sa' fP fS tag : Nat) (wt : WireType),
      decodeKey cur = some ((tag, wt), cur1) → mergeChainKeyField (c.depth - 2) ck tag wt cur1 = some (ck', cur2) →
      fP = E.ckFieldP ck tag wt cur1 → fS = E.ckFieldS ck tag wt cur1 →
      cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
      paCur - fP ≤ pa' → saCur - fS ≤ sa' →
      c.state c.ab0 { ch with chainKey := some ck' } cur2 pa' sa' ⊢ c.wp102 outerRem ckRem d1 d2) :
    c.state c.ab0 ch cur1 paCur saCur ⊢
      c.wp 111 ([.int .w64 key] ++ c.loopArgs outerRem d1 d2 ++ [.int .w64 (BitVec.ofNat 64 ckRem)]) := by
  have hsum := E.err_sum_eq
  have hloop_dk := fun h => decodeSubmessageLoop_none_of_dk (mergeChainKeyField (c.depth - 2)) ckRem fuel (s := ck) hnle h
  have hcostP_dk := fun h => genLoopCost_none_of_dk (mergeChainKeyField (c.depth - 2)) E.ckFieldP E.errP ckRem fuel (s := ck) hnle h
  have hcostS_dk := fun h => genLoopCost_none_of_dk (mergeChainKeyField (c.depth - 2)) E.ckFieldS E.errS ckRem fuel (s := ck) hnle h
  dsimp only [CMCtx.ckLoop, CMCtx.ckCostP, CMCtx.ckCostS] at hpa_in hsa_in herr_out
  cm_unfold; ipm enter as [hab0, [hch, [hcur, [hdata, hheap]]]]
  cm_decode_key_ab0 cm_err_147_pad 147 cm_err_146 146
  cm_valid_key
  have hck_none : ∀ (fP fS : Nat), mergeChainKeyField (c.depth - 2) ck tag wt cur1 = none →
      fP = E.ckFieldP ck tag wt cur1 → fS = E.ckFieldS ck tag wt cur1 →
      c.errBud paCur saCur (E.errP + fP) (E.errS + fS) := fun fP fS hmn hfP hfS => by
    obtain ⟨hr, hp, hs⟩ := herr_out (by rw [decodeSubmessageLoop_step_eq _ ckRem fuel hnle hdk, hmn])
    rw [genLoopCost_step_eq _ _ _ ckRem fuel hnle hdk, hmn, ← hfP, Nat.add_zero] at hp
    rw [genLoopCost_step_eq _ _ _ ckRem fuel hnle hdk, hmn, ← hfS, Nat.add_zero] at hs
    exact ⟨hr, hp, hs⟩
  have hcostP_ge : E.errP + E.ckFieldP ck tag wt cur1 ≤ paCur :=
    Nat.le_trans (genLoopCost_field_le (mergeChainKeyField (c.depth - 2)) E.ckFieldP E.errP ckRem fuel (s := ck) hnle hdk) hpa_in
  have hcostS_ge : E.errS + E.ckFieldS ck tag wt cur1 ≤ saCur :=
    Nat.le_trans (genLoopCost_field_le (mergeChainKeyField (c.depth - 2)) E.ckFieldS E.errS ckRem fuel (s := ck) hnle hdk) hsa_in
  dsimp only [CMCtx.chain]; rw [protoChainModeOwn_eq]
  ipm have [pure hch104, [hsrk, [hsrkp, [hmks, hckOpt]]]] from hyp hch
  rw [hch_ck]; dsimp only [OptProtoChainKeyOwn]
  ipm have [exists pad4, [pure hckP, [hckKey, [hckIdx, hckPad]]]] from hyp hckOpt
  obtain ⟨h72_32, hpad4⟩ := hckP
  have hch_pack_ck := fun ck' => pack_chain_mode_with_ck c.mode E.Block c.chainPtr ch ck' pad4 hch104 h72_32 hpad4
  have hch_same : { ch with chainKey := some ck } = ch := by cases ch; simp at hch_ck; subst hch_ck; rfl
  have h96_eq : (c.chainPtr + 72#64) + 24#64 = c.chainPtr + 96#64 := by bv_omega
  have h100_eq : (c.chainPtr + 72#64) + 28#64 = c.chainPtr + 100#64 := by bv_omega
  ipm have hckIdx consuming hckIdx by (Entails.of_eq (congrArg (fun a => ptsToU32 a .full ck.index) h96_eq))
  ipm have hckPad consuming hckPad by (Entails.of_eq (congrArg (fun a => ptsTo a .full pad4) h100_eq))
  rw [htag_bv32] at htag_tr32 ⊢
  cm_enter_steps
  cm_branch heq1
  · have ht1 : tag = 1 := by cm_bv heq1
    subst ht1
    have hpa_i : E.errP ≤ paCur := by omega
    have hsa_i : E.errS ≤ saCur := by omega
    cm_int32_call (c.chainPtr + 96#64) hckIdx (ck.index)
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (key &&& 7#64))) hwt_tr8 (by have := hch104; bv_omega)
      (cm_z_branch; cm_enter_br
       ipm have hch' consuming [hsrk, hsrkp, hmks, hckKey, hidx', hckPad] by (hch_pack_ck { ck with index := val })
       cm_apply (hrec { ck with index := val } cur2 paCur saCur E.errP E.errS 1 wt hdk
         (by unfold mergeChainKeyField; simp [hmi]) rfl rfl hcur2_le hcur2_drop (by omega) (by omega)))
      (obtain ⟨hres, hpo, hso⟩ := hck_none E.errP E.errS (by unfold mergeChainKeyField; simp [hmi]) rfl rfl
       ipm have hch' consuming [hsrk, hsrkp, hmks, hckKey, hidx', hckPad] by (hch_pack_ck ck)
       cm_ck_err166_tail hres (paCur - E.err72P) (saCur - E.err72S))
  · have hne1 : tag ≠ 1 := by cm_bv heq1
    cm_enter_steps
    cm_branch hne2
    · have hne2' : tag ≠ 2 := by cm_bv hne2
      have ⟨hfp, hfs⟩ : E.ckFieldP ck tag wt cur1 = E.errP ∧ E.ckFieldS ck tag wt cur1 = E.errS := by
        unfold ProtoMergeEnv.ckFieldP ProtoMergeEnv.ckFieldS
        match tag, hne2' with | 0, _ | 1, _ | _ + 3, _ => exact ⟨rfl, rfl⟩
      cm_skip_call (c.depth - 2)
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (key &&& 7#64)))
        (BitVec.zeroExtend 64 (BitVec.ofNat 32 tag))
        (BitVec.zeroExtend 64 (BitVec.truncate 32 d2))
        hwt_tr8 (by rw [← hd2_eq]; exact cm_bv32_trunc_zext64 _)
        (ipm have hch' consuming [hsrk, hsrkp, hmks, hckKey, hckIdx, hckPad] by (hch_pack_ck ck)
         cm_br; cm_enter_br
         cm_apply (hrec ck cur2 paCur saCur E.errP E.errS tag wt hdk
           (by unfold mergeChainKeyField; simp [hsk]) hfp.symm hfs.symm hcur2_le hcur2_drop (by omega) (by omega)))
        (ipm have hch' consuming [hsrk, hsrkp, hmks, hckKey, hckIdx, hckPad] by (hch_pack_ck ck)
         obtain ⟨hres, hpo, hso⟩ := hck_none E.errP E.errS (by unfold mergeChainKeyField; simp [hsk]) hfp.symm hfs.symm
         rw [hch_same]; cm_br; cm_enter_steps
         cm_branch hnz
         · dsimp only [ptsToU64]
           cm_apply (cm_err_148_of_err0 c r0 ch (paCur - E.err72P) (saCur - E.err72S) hres (by omega) (by omega))
         · exfalso; exact hr0_nz (by cm_bv hnz))
    · have ht2 : tag = 2 := by cm_bv hne2
      subst ht2
      have hpa_b : E.bytesP wt cur1 ≤ paCur := by have h1 := hcostP_ge; simp only [ProtoMergeEnv.ckFieldP] at h1; omega
      have hsa_b : E.bytesS wt cur1 ≤ saCur := by have h1 := hcostS_ge; simp only [ProtoMergeEnv.ckFieldS] at h1; omega
      cm_bytes_call (c.chainPtr + 72#64) hckKey (ck.key)
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (key &&& 7#64))) hwt_tr8
        (cm_z_branch; cm_enter_br
         ipm have hch' consuming [hsrk, hsrkp, hmks, hvec', hckIdx, hckPad] by (hch_pack_ck { ck with key := val })
         cm_apply (hrec { ck with key := val } cur2 _ _ (E.bytesP wt cur1) (E.bytesS wt cur1) 2 wt hdk
           (by unfold mergeChainKeyField; simp [hmb]) rfl rfl hcur2_le hcur2_drop (Nat.le_refl _) (Nat.le_refl _)))
        (obtain ⟨hres, hpo, hso⟩ := hck_none (E.bytesP wt cur1) (E.bytesS wt cur1)
           (by unfold mergeChainKeyField; simp [hmb]) rfl rfl
         ipm have hch' consuming [hsrk, hsrkp, hmks, hvec', hckIdx, hckPad] by (hch_pack_ck ck)
         cm_ck_err166_tail hres (paCur - E.bytesP wt cur1 + E.errPushP) (saCur - E.bytesS wt cur1 + E.errPushS))

private theorem cm_ck_loop_102 (outerRem ckRem : Nat) (d1 d2 : BitVec 64) (ch : ProtoChainData)
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2)) (hckRem_le : ckRem ≤ c.bs.length) :
    ∀ (fuel : Nat) (ck : ProtoChainKeyData) (cur : List (BitVec 8)) (paCur saCur : Nat),
      cur.length < fuel → cur.length ≤ c.bs.length → cur = c.bs.drop (c.bs.length - cur.length) →
      c.ckCostP ckRem fuel ck cur ≤ paCur → c.ckCostS ckRem fuel ck cur ≤ saCur →
      (c.ckLoop ckRem fuel ck cur = none → c.errBud paCur saCur (c.ckCostP ckRem fuel ck cur) (c.ckCostS ckRem fuel ck cur)) →
      (∀ ck' cur', c.ckLoop ckRem fuel ck cur = some (ck', cur') →
        cur'.length = ckRem ∧
        ∀ pa' sa', paCur - c.ckCostP ckRem fuel ck cur ≤ pa' → saCur - c.ckCostS ckRem fuel ck cur ≤ sa' →
          c.state c.ab0 { ch with chainKey := some ck' } cur' pa' sa' ⊢ c.wp19 outerRem d1 d2) →
      c.state c.ab0 { ch with chainKey := some ck } cur paCur saCur ⊢ c.wp102 outerRem ckRem d1 d2 := by
  cm_loop_step_body ckRem (mergeChainKeyField (c.depth - 2)) E.ckFieldP E.ckFieldS
    (intro hpa_in hsa_in herr_out hok_out)
    (ipm enter as [hab0, [hch, [hcur, [hdata, hheap]]]])
    (obtain ⟨hres, hpo, hso⟩ := herr_out (by simp [CMCtx.ckLoop, decodeSubmessageLoop, hle, hneq])
     simp only [CMCtx.ckCostP, CMCtx.ckCostS, genLoopCost, hle, hneq, ↓reduceIte] at hpa_in hpo hsa_in hso
     cm_enter_br
     ipm goal apply by (cm_wp_bupd c 146)
     ipm update hsl consuming [hs0, hs1] by (forget_u64_pair c.slicePtr _ _)
     ipm update intro
     cm_apply (cm_err_146 c 8 _ { ch with chainKey := some st } paCur saCur hres (by decide +kernel)
       (by dsimp only [speTagBaseWord]; decide +kernel) (by omega) (by omega)))
    (obtain ⟨_, hcont⟩ := hok_out st cur (by simp [CMCtx.ckLoop, decodeSubmessageLoop, heq])
     simp only [CMCtx.ckCostP, CMCtx.ckCostS, genLoopCost, heq, Nat.le_refl, ↓reduceIte] at hcont
     cm_enter_br
     ipm have hcur consuming [hbp, hs0, hs1] by (pack_cursor_u64 hbp8 hsl16 hcur_bnd)
     cm_apply (hcont paCur saCur (by omega) (by omega)))
    (have herr_dv : ∀ errPtr, decodeVarint (b0 :: rest) = none →
         c.errState c.ab0 { ch with chainKey := some st }
           (ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 (paCur - E.err72P) (saCur - E.err72S)) ⊢
         c.wp 148 [.int .w64 errPtr] := fun errPtr hdv => by
       cm_loop_dv_err_prep ckRem
       obtain ⟨hres, hpo, hso⟩ := herr_out (decodeSubmessageLoop_none_of_dk _ ckRem f hnle hdk)
       dsimp only [CMCtx.ckCostP, CMCtx.ckCostS] at hpo hso
       rw [genLoopCost_none_of_dk _ _ _ ckRem f hnle hdk] at hpo; rw [genLoopCost_none_of_dk _ _ _ ckRem f hnle hdk] at hso
       exact cm_err_148_of_err0 c errPtr { ch with chainKey := some st } (paCur - E.err72P) (saCur - E.err72S)
         hres (by omega) (by omega))
    (have hafter_key := fun key cur1 hdv hcur1_le hcur1_drop => by
       obtain ⟨_, hcur1_lt, _⟩ := decodeVarint_len_drop hdv
       exact cm_ck_field_111 c outerRem ckRem f key d1 d2 { ch with chainKey := some st } st (b0 :: rest) cur1 paCur saCur
         rfl hd2_eq hcur1_le hcur1_drop hdv hpa_in hsa_in hnle herr_out
         fun ck' cur2 pa' sa' fP fS tag wt hdk hmf hfP hfS hcur2_le hcur2_drop hpa' hsa' => by
           have ⟨_, _, hdrop2⟩ := mergeChainKeyField_some_drop (c.depth - 2) _ _ _ _ _ _ hmf
           cm_loop_ih_eqs (mergeChainKeyField (c.depth - 2)) E.ckFieldP E.ckFieldS ckRem hmf
           rw [← hfP] at hcp; rw [← hfS] at hcs
           exact ih ck' cur2 pa' sa' (by rw [hdrop2, List.length_drop]; omega) hcur2_le hcur2_drop
             (by dsimp only [CMCtx.ckCostP] at hpa_in ⊢; rw [hcp] at hpa_in; omega)
             (by dsimp only [CMCtx.ckCostS] at hsa_in ⊢; rw [hcs] at hsa_in; omega)
             (fun hn2 => by
               obtain ⟨hr, hp, hs⟩ := herr_out (by dsimp only [CMCtx.ckLoop] at hn2 ⊢; rw [hlp]; exact hn2)
               dsimp only [CMCtx.ckCostP, CMCtx.ckCostS] at hp hs ⊢; rw [hcp] at hp; rw [hcs] at hs
               exact ⟨hr, by omega, by omega⟩)
             (fun ck2 cur3 hs2 => by
               obtain ⟨hl3, hcont⟩ := hok_out ck2 cur3 (by dsimp only [CMCtx.ckLoop] at hs2 ⊢; rw [hlp]; exact hs2)
               dsimp only [CMCtx.ckCostP, CMCtx.ckCostS] at hcont ⊢; rw [hcp, hcs] at hcont
               exact ⟨hl3, fun pa3 sa3 hpa3 hsa3 => hcont pa3 sa3 (by omega) (by omega)⟩))
    (have hslice_sub : (11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast hne).getLsbD 7 = false) →
         (c.ab0 ∗ c.chain { ch with chainKey := some st } ∗ c.sliceBuf (b0 :: rest) ∗ ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur) ⊢
         c.wp 107 ([.int .w64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))),
           .int .w64 (BitVec.ofNat 64 (rest.length + 1))] ++
           c.loopArgs outerRem d1 d2 ++ [.int .w64 (BitVec.ofNat 64 ckRem), .int .w64 c.slicePtr]) := fun hsafe => by
       cm_unfold; ipm enter as [hSlotU, [hch, [[hbp, [hs0, hs1]], [hdata, hheap]]]]
       cm_varint_slice (c.ab 0 + 8#64) 8 128 111 148 hafter_key (cm_apply (herr_dv boxPtr hdv)))
    (cm_enter_br
     ipm goal apply by (cm_wp_bupd c 148)
     ipm update hsl consuming hslRef by (forget_sliceRef _ _ _)
     ipm update intro
     dsimp only [ptsToU64]; cm_apply (herr_dv r1 hdv))

private theorem cm_tag3_49 (targetRem : Nat) (wt : WireType) (d1 d2 : BitVec 64)
    (ch : ProtoChainData) (cur : List (BitVec 8)) (paCur saCur : Nat)
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hcur_le : cur.length ≤ c.bs.length) (hdrop : cur = c.bs.drop (c.bs.length - cur.length))
    (hpa_in : c.cfP ch 3 wt cur ≤ paCur) (hsa_in : c.cfS ch 3 wt cur ≤ saCur)
    (herr_out : mergeChainField c.depth ch 3 wt cur = none → c.errBud paCur saCur (c.cfP ch 3 wt cur) (c.cfS ch 3 wt cur))
    (hok_out : c.tagOk 3 wt ch cur paCur saCur (c.wp19 targetRem d1 d2)) :
    c.state c.ab0 { ch with chainKey := some (ch.chainKey.getD emptyChainKey) } cur paCur saCur ⊢
      c.wp 49 (c.wtArgs (BitVec.ofNat 64 wt.toNat) targetRem d1 d2) := by
  have hbs_lt64 := c.hbs_lt64; have hsum := E.err_sum_eq; have hcur_lt64 : cur.length < 2 ^ 64 := by omega
  let ck0 : ProtoChainKeyData := ch.chainKey.getD emptyChainKey
  have hpa_ve : E.errP ≤ paCur := by simp only [CMCtx.cfP, ProtoMergeEnv.chainFieldP, genDelimitedCost] at hpa_in; omega
  have hsa_ve : E.errS ≤ saCur := by simp only [CMCtx.cfS, ProtoMergeEnv.chainFieldS, genDelimitedCost] at hsa_in; omega
  change c.state c.ab0 { ch with chainKey := some ck0 } cur paCur saCur ⊢ _
  cm_unfold; ipm enter as [hab0, [hch, [hcur, [hdata, hheap]]]]
  cm_enter_steps
  cm_branch hne2
  · have hwt_ne : wt ≠ .lengthDelimited := fun h => by
      subst h; simp [WireType.toNat] at hne2
    obtain ⟨hres, hpo, hso⟩ := herr_out (by unfold mergeChainField mergeLengthDelimited; cases wt <;> simp at hwt_ne ⊢)
    simp only [CMCtx.cfP, CMCtx.cfS, ProtoMergeEnv.chainFieldP, ProtoMergeEnv.chainFieldS, genDelimitedCost,
      beq_iff_eq, hwt_ne, ↓reduceIte, Nat.add_zero] at hpa_in hpo hsa_in hso
    cm_ab0_wt_err cm_err_147_pad 147 { ch with chainKey := some ck0 } hres
  · have hwt2 : wt = .lengthDelimited := by
      cases wt <;> first | rfl | (exfalso; simp [WireType.toNat] at hne2)
    subst hwt2
    dsimp only [CMCtx.cur, ProstBufCursorOwn, ptsToU64]
    ipm have [pure hcurP, [hbp, [hs0, hs1]]] from hyp hcur
    obtain ⟨hbp8, hsl16, hcur_bnd⟩ := hcurP
    cm_enter_steps
    cm_branch hlen0
    · have hcur0 : cur = [] := List.eq_nil_of_length_eq_zero (by cm_bv hlen0)
      subst hcur0; obtain ⟨hres, hpo, hso⟩ := herr_out rfl
      simp only [CMCtx.cfP, CMCtx.cfS, ProtoMergeEnv.chainFieldP, ProtoMergeEnv.chainFieldS, genDelimitedCost,
        beq_self_eq_true, ↓reduceIte, decodeVarint] at hpa_in hsa_in hpo hso
      cm_enter_br
      ipm goal apply by (cm_wp_bupd c 146)
      ipm update hsl consuming [hs0, hs1] by (forget_u64_pair c.slicePtr _ _)
      ipm update intro
      cm_apply (cm_err_146 c 1 _ { ch with chainKey := some ck0 } paCur saCur hres (by decide +kernel)
        (by dsimp only [speTagBaseWord]; decide +kernel) (by omega) (by omega))
    · rcases cur with _ | ⟨b0, rest⟩; · exfalso; simp at hlen0
      simp only [List.length_cons] at hcur_lt64 hcur_bnd
      have hne : b0 :: rest ≠ [] := List.cons_ne_nil _ _
      have herr_dv : ∀ errPtr, decodeVarint (b0 :: rest) = none →
          c.errState c.ab0 { ch with chainKey := some ck0 }
            (ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 (paCur - E.err72P) (saCur - E.err72S)) ⊢
          c.wp 148 [.int .w64 errPtr] := fun errPtr hdv => by
        obtain ⟨hres, hpo, hso⟩ := herr_out (by unfold mergeChainField mergeLengthDelimited; simp [hdv])
        simp only [CMCtx.cfP, CMCtx.cfS, ProtoMergeEnv.chainFieldP, ProtoMergeEnv.chainFieldS, genDelimitedCost,
          beq_self_eq_true, ↓reduceIte, hdv, Nat.add_zero] at hpa_in hsa_in hpo hso
        exact cm_err_148_of_err0 c errPtr { ch with chainKey := some ck0 } (paCur - E.err72P) (saCur - E.err72S)
          hres (by omega) (by omega)
      have hafter_sublen : ∀ (subLen : BitVec 64) (cur1 : List (BitVec 8)),
          decodeVarint (b0 :: rest) = some (subLen, cur1) → cur1.length ≤ c.bs.length →
          cur1 = c.bs.drop (c.bs.length - cur1.length) →
          c.state c.ab0 { ch with chainKey := some ck0 } cur1 paCur saCur ⊢
            c.wp 98 ([.int .w64 subLen] ++ c.loopArgs targetRem d1 d2) := fun subLen cur1 hdv hcur1_le hcur1_drop => by
        have hcur1_lt64 : cur1.length < 2 ^ 64 := by omega
        cm_sublen_cs (
          rw [bv64_sub_ofNat hcur1_lt64 hge]
          have hfp : c.cfP ch 3 .lengthDelimited (b0 :: rest) =
              E.errP + c.ckCostP (cur1.length - subLen.toNat) (cur1.length + 1) ck0 cur1 := by
            unfold CMCtx.cfP ProtoMergeEnv.chainFieldP genDelimitedCost; simp [hdv, Nat.not_lt.mpr hge, ck0]
          have hfs : c.cfS ch 3 .lengthDelimited (b0 :: rest) =
              E.errS + c.ckCostS (cur1.length - subLen.toNat) (cur1.length + 1) ck0 cur1 := by
            unfold CMCtx.cfS ProtoMergeEnv.chainFieldS genDelimitedCost; simp [hdv, Nat.not_lt.mpr hge, ck0]
          ipm have hcur1 consuming [hbp, hs0, hs1] by (pack_cursor_u64 hbp8' hsl16' hcur1_bnd)
          cm_apply (cm_ck_loop_102 c targetRem (cur1.length - subLen.toNat) d1 d2 ch hd2_eq (by omega)
            (cur1.length + 1) ck0 cur1 paCur saCur (by omega) hcur1_le hcur1_drop
            (by rw [hfp] at hpa_in; omega) (by rw [hfs] at hsa_in; omega)
            (fun hn => by
              obtain ⟨hres, hpo, hso⟩ := herr_out (by unfold mergeChainField mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hn, ck0])
              rw [hfp] at hpo; rw [hfs] at hso; exact ⟨hres, by omega, by omega⟩)
            (fun ck' cur' hs => by
              have hmf_s : mergeChainField c.depth ch 3 .lengthDelimited (b0 :: rest) =
                  some ({ ch with chainKey := some ck' }, cur') := by
                unfold mergeChainField mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hs, ck0]
              have hmd_s : mergeLengthDelimited (mergeChainKeyField (c.depth - 2)) .lengthDelimited ck0 (b0 :: rest) =
                  some (ck', cur') := by unfold mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hs]
              obtain ⟨hcur'_le, hcur'_drop⟩ := cm_delim_drop_chain (mergeChainKeyField_some_drop (c.depth - 2)) hcur_le hdrop hmd_s
              refine ⟨decodeSubmessageLoop_len_eq _ _ _ _ _ _ _ hs, fun pa' sa' hpa' hsa' => ?_⟩
              dsimp only [CMCtx.tagOk] at hok_out; rw [hfp, hfs] at hok_out
              exact hok_out { ch with chainKey := some ck' } cur' hmf_s hcur'_le hcur'_drop pa' sa' (by omega) (by omega)))
        ) (
          obtain ⟨hres, hpo, hso⟩ := herr_out (by unfold mergeChainField mergeLengthDelimited; simp [hdv, hlt])
          simp only [CMCtx.cfP, CMCtx.cfS, ProtoMergeEnv.chainFieldP, ProtoMergeEnv.chainFieldS, genDelimitedCost,
            beq_self_eq_true, ↓reduceIte, hdv, hlt, Nat.add_zero] at hpa_in hpo hsa_in hso
          cm_enter_br; cm_enter_br
          ipm goal apply by (cm_wp_bupd c 146)
          ipm update hsl consuming [hs0, hs1] by (forget_u64_pair c.slicePtr _ _)
          ipm update intro
          cm_apply (cm_err_146 c 7 _ { ch with chainKey := some ck0 } paCur saCur hres (by decide +kernel)
            (by dsimp only [speTagBaseWord]; decide +kernel) (by omega) (by omega)))
      have hslice_sub : (11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast hne).getLsbD 7 = false) →
          (c.ab0 ∗ c.chain { ch with chainKey := some ck0 } ∗ c.sliceBuf (b0 :: rest) ∗ ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur) ⊢
          c.wp 94 ([.int .w64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))),
            .int .w64 (BitVec.ofNat 64 (rest.length + 1))] ++
            c.loopArgs targetRem d1 d2 ++ [.int .w64 c.slicePtr]) := fun hsafe => by
        cm_unfold; ipm enter as [hSlotU, [hch, [[hbp, [hs0, hs1]], [hdata, hheap]]]]
        cm_varint_slice (c.ab 0 + 8#64) 8 128 98 148 hafter_sublen (cm_apply (herr_dv boxPtr hdv))
      cm_varint_3path hafter_sublen hafter_sublen (
        cm_enter_steps; cm_branch hz
        · exfalso; exact hr1_nz (by cm_bv hz)
        · cm_enter_br
          ipm goal apply by (cm_wp_bupd c 148)
          ipm update hsl consuming hslRef by (forget_sliceRef _ _ _)
          ipm update intro
          dsimp only [ptsToU64]; cm_apply (herr_dv r1 hdv))

private theorem cm_tag3_47 (targetRem : Nat) (wt : WireType) (d1 d2 : BitVec 64)
    (ch : ProtoChainData) (cur : List (BitVec 8)) (paCur saCur : Nat)
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hcur_le : cur.length ≤ c.bs.length) (hdrop : cur = c.bs.drop (c.bs.length - cur.length))
    (hpa_in : c.cfP ch 3 wt cur ≤ paCur) (hsa_in : c.cfS ch 3 wt cur ≤ saCur)
    (herr_out : mergeChainField c.depth ch 3 wt cur = none → c.errBud paCur saCur (c.cfP ch 3 wt cur) (c.cfS ch 3 wt cur))
    (hok_out : c.tagOk 3 wt ch cur paCur saCur (c.wp19 targetRem d1 d2)) :
    c.state c.ab0 ch cur paCur saCur ⊢
      c.wp 47 (c.wtArgs (BitVec.ofNat 64 wt.toNat) targetRem d1 d2) := by
  have hb49 := cm_tag3_49 c targetRem wt d1 d2 ch cur paCur saCur hd2_eq hcur_le hdrop hpa_in hsa_in herr_out hok_out
  cm_unfold; ipm enter as [hab0, [hch, [hcur, [hdata, hheap]]]]
  dsimp only [CMCtx.chain]; rw [protoChainModeOwn_eq]
  ipm have [pure hch104, [hsrk, [hsrkp, [hmks, hckOpt]]]] from hyp hch
  cases hck_case : ch.chainKey with
  | some ck =>
    dsimp only [OptProtoChainKeyOwn]
    ipm have [exists pad4, [pure hckP, [hckKey, [hidx, hpad]]]] from hyp hckOpt
    obtain ⟨h72_32, hpad4⟩ := hckP
    ipm have [exists vCap, [exists vPtr, [pure hvP, [hv0, [hv1, [hv2, hvRest]]]]]] consuming hckKey by
      (unpack_vec_u8 E.Block (c.chainPtr + 72#64) ck.key)
    obtain ⟨hv24, hvLe, hv63, hvNz, hvBd⟩ := hvP
    cm_enter_steps
    cm_branch hne_m1
    · have hpack := SessionClone0.pack_rustVecU8Src (block := E.Block)
        (ptr := c.chainPtr + 72#64) (bufPtr := vPtr) (dq := .full) (cap := vCap) (bs := ck.key) ⟨hv24, hvLe, hv63, hvNz, hvBd⟩
      simp only [ptsToU64] at hpack
      ipm have hckKey consuming [hv0, hv1, hv2, hvRest] by hpack
      ipm have hidx consuming hidx by (Entails.of_eq (congrArg (fun a => ptsToU32 a .full ck.index) (show (c.chainPtr + 72#64) + 24#64 = c.chainPtr + 96#64 by bv_omega)))
      ipm have hpad consuming hpad by (Entails.of_eq (congrArg (fun a => ptsTo a .full pad4) (show (c.chainPtr + 72#64) + 28#64 = c.chainPtr + 100#64 by bv_omega)))
      ipm have hch' consuming [hsrk, hsrkp, hmks, hckKey, hidx, hpad] by
        (pack_chain_mode_with_ck c.mode E.Block c.chainPtr ch ck pad4 hch104 h72_32 hpad4)
      simp only [hck_case, Option.getD_some] at hb49; cm_apply hb49
    · exfalso
      have h0 : BitVec.ofNat 64 vCap + 1#64 = 0#64 := by cm_bv hne_m1
      cm_bv_orig
  | none =>
    dsimp only [OptProtoChainKeyOwn, ptsToU64]
    ipm have [exists tail24, [pure htP, [htag, htail]]] from hyp hckOpt
    obtain ⟨h72_32, htail24⟩ := htP
    cm_enter_steps
    cm_branch hne_m1
    · exfalso; unfold vecNoneNicheWord at hne_m1; revert hne_m1; decide +kernel
    · have h80_eq : (c.chainPtr + 72#64) + 8#64 = c.chainPtr + 80#64 := by bv_omega
      ipm have htail consuming htail by (Entails.of_eq (congrArg (fun a => ptsTo a .full tail24) h80_eq))
      have hsplit24 : ptsTo (c.chainPtr + 80#64) .full tail24 =
          (ptsTo (c.chainPtr + 80#64) .full (tail24.take 20) ∗
           ptsTo (c.chainPtr + 100#64) .full (tail24.drop 20)) := by
        have h := ProofLib.Core.V5.ptsTo_split_at (addr := c.chainPtr + 80#64) (dq := .full) (bs := tail24) (n := 20)
          (by omega) (by have := hch104; bv_omega)
        rw [show (c.chainPtr + 80#64) + 20#64 = c.chainPtr + 100#64 by bv_omega] at h
        exact h
      ipm have [htail20, hpadMem] consuming htail by (Entails.of_eq hsplit24)
      have hlen20 : (tail24.take 20).length = 20 := by simp [htail24]
      have hpad4 : (tail24.drop 20).length = 4 := by simp [htail24]
      ipm goal apply by (cm_wp_bupd c 48)
      ipm update u72 consuming htag by (forget_u64 (c.chainPtr + 72#64) vecNoneNicheWord)
      ipm update u80 consuming htail20 by (forget_ptsTo hlen20)
      ipm update intro
      have hsp : (ptsToUninit (c.chainPtr + 72#64) 8 ∗ ptsToUninit (c.chainPtr + 80#64) 20) =
          (ptsToUninit (c.chainPtr + 72#64) 8 ∗ ptsToUninit (c.chainPtr + 80#64) 8 ∗
            ptsToUninit (c.chainPtr + 88#64) 8 ∗ ptsToUninit (c.chainPtr + 96#64) 4) := by
        rw [show (ptsToUninit (c.chainPtr + 72#64) 8 ∗ ptsToUninit (c.chainPtr + 80#64) 20) =
              ptsToUninit (c.chainPtr + 72#64) 28 by close_uninit_split]
        symm; close_uninit_split
      ipm have [u72, [u80, [u88, u96]]] consuming [u72, u80] by (Entails.of_eq hsp)
      cm_enter_br
      have hhv0 := pack_empty_vec_u8 E.Block (c.chainPtr + 72#64) (by omega)
      simp only [ptsToU64, BitVec.add_assoc, BitVec.reduceAdd] at hhv0
      have hpack_empty_ck :
          (RustVecU8Own E.Block c.chainPtr .full ch.senderRatchetKey ∗
           RustVecU8Own E.Block (c.chainPtr + 24#64) .full ch.senderRatchetKeyPrivate ∗
           AutoArm64W1S7Defs.ProtoChainModeMksOwn c.mode E.Block (c.chainPtr + 48#64) .full ch.messageKeys ∗
           ptsTo (c.chainPtr + 72#64) .full (leBytes64 0#64) ∗
           ptsTo (c.chainPtr + 80#64) .full (leBytes64 1#64) ∗
           ptsTo (c.chainPtr + 88#64) .full (leBytes64 0#64) ∗
           ptsTo (c.chainPtr + 96#64) .full (leBytes32 0#32) ∗
           ptsTo (c.chainPtr + 100#64) .full (tail24.drop 20)) ⊢
          c.chain { ch with chainKey := some emptyChainKey } := by
        ipm enter as [a, [b, [m, [v0, [v1, [v2, [idx, pad]]]]]]]
        ipm have hckKey consuming [v0, v1, v2] by hhv0
        ipm goal apply by (pack_chain_mode_with_ck c.mode E.Block c.chainPtr ch emptyChainKey
          (tail24.drop 20) hch104 h72_32 hpad4)
        dsimp only [emptyChainKey, ptsToU32]; ipm frame
      ipm goal apply by (wand_elim_r (P := c.chain { ch with chainKey := some emptyChainKey }))
      ipm goal split right [hab0, hcur, hdata, hheap]
      · ipm goal apply by hpack_empty_ck; ipm frame
      ipm intro hch'
      simp only [hck_case, Option.getD_none] at hb49; cm_apply hb49

/-! ## 7. Outer `Chain` Field Dispatch (`b28`), Loop (`b19`), Entry (`b0`), & Public Exports -/

set_option hygiene false in
local macro "cm_outer_bytes_arm" tagN:num addr:term:max hvec:ident curBs:term:max upd:term:max
    err_step:tactic : tactic => `(tactic| (
  have hpa_b : E.bytesP wt cur1 ≤ paCur := by have h1 := hcostP_ge; simp only [ProtoMergeEnv.chainFieldP] at h1; omega
  have hsa_b : E.bytesS wt cur1 ≤ saCur := by have h1 := hcostS_ge; simp only [ProtoMergeEnv.chainFieldS] at h1; omega
  dsimp only [CMCtx.chain]; rw [protoChainModeOwn_eq]
  ipm have [pure hch104, [hsrk, [hsrkp, [hmks, hckOpt]]]] from hyp hch
  cm_bytes_call $addr $hvec $curBs (BitVec.zeroExtend 64 (BitVec.truncate 32 (key &&& 7#64))) hwt_tr8
    (cm_z_branch; cm_enter_br
     ipm goal apply by (wand_elim_r (P := c.chain ($upd val)))
     ipm goal split right [hab0, hcur2, hdata, hheap]
     · ipm goal apply by (pack_chain_mode_fields c.mode E.Block c.chainPtr ($upd val) hch104); ipm frame
     ipm intro hch'
     cm_apply (hrec ($upd val) cur2 _ _ (E.bytesP wt cur1) (E.bytesS wt cur1) $tagN wt hdk
       (by unfold mergeChainField; simp [hmb]) rfl rfl hcur2_le hcur2_drop
       (by simp [hdrop2, List.length_drop]; omega) (Nat.le_refl _) (Nat.le_refl _)))
    (obtain ⟨hres, hpo, hso⟩ := hcf_none (E.bytesP wt cur1) (E.bytesS wt cur1)
       (by unfold mergeChainField; simp [hmb]) rfl rfl
     cm_nz_err_branch
     ipm goal apply by (wand_elim_r (P := c.chain ch))
     ipm goal split right [hab0, hbp, hsl, hdata, herr, hheap]
     · ipm goal apply by (pack_chain_mode_fields c.mode E.Block c.chainPtr ch hch104); ipm frame
     ipm intro hch'
     ipm have [u8, ha16] consuming hab0 by (u_split (c.ab 0 + 8#64) 8 144)
     $err_step
     dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64, ptsToU64]
     cm_apply (cm_err_160_of_err0 c r0 _ _ _ _ ch (paCur - E.bytesP wt cur1 + E.errPushP)
       (saCur - E.bytesS wt cur1 + E.errPushS) hres (by omega) (by omega)))))

private theorem cm_outer_field_28 (targetRem fuel : Nat) (key d1 d2 : BitVec 64)
    (ch : ProtoChainData) (cur cur1 : List (BitVec 8)) (paCur saCur : Nat)
    (hd1_eq : d1.truncate 32 = BitVec.ofNat 32 (c.depth - 1))
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hmks_cap : ch.messageKeys.length + cur.length ≤ E.lenCap)
    (hdv : decodeVarint cur = some (key, cur1))
    (hpa_in : c.chCostP targetRem (fuel + 1) ch cur ≤ paCur) (hsa_in : c.chCostS targetRem (fuel + 1) ch cur ≤ saCur)
    (hnle : ¬ cur.length ≤ targetRem)
    (herr_out : c.chLoop targetRem (fuel + 1) ch cur = none →
      c.errBud paCur saCur (c.chCostP targetRem (fuel + 1) ch cur) (c.chCostS targetRem (fuel + 1) ch cur))
    (hrec : ∀ (ch' : ProtoChainData) (cur2 : List (BitVec 8)) (pa' sa' fP fS tag : Nat) (wt : WireType),
      decodeKey cur = some ((tag, wt), cur1) → mergeChainField c.depth ch tag wt cur1 = some (ch', cur2) →
      fP = c.cfP ch tag wt cur1 → fS = c.cfS ch tag wt cur1 →
      cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
      ch'.messageKeys.length + cur2.length ≤ E.lenCap → paCur - fP ≤ pa' → saCur - fS ≤ sa' →
      c.state c.ab0 ch' cur2 pa' sa' ⊢ c.wp19 targetRem d1 d2) :
    c.state c.ab0 ch cur1 paCur saCur ⊢
      c.wp 28 ([.int .w64 key] ++ c.loopArgs targetRem d1 d2) := by
  have hsum := E.err_sum_eq
  have hloop_dk := fun h => decodeSubmessageLoop_none_of_dk (mergeChainField c.depth) targetRem fuel (s := ch) hnle h
  have hcostP_dk := fun h => genLoopCost_none_of_dk (mergeChainField c.depth) (E.chainFieldP c.mode c.depth) E.errP targetRem fuel (s := ch) hnle h
  have hcostS_dk := fun h => genLoopCost_none_of_dk (mergeChainField c.depth) (E.chainFieldS c.mode c.depth) E.errS targetRem fuel (s := ch) hnle h
  dsimp only [CMCtx.chLoop, CMCtx.chCostP, CMCtx.chCostS] at hpa_in hsa_in herr_out
  cm_unfold; ipm enter as [hab0, [hch, [hcur, [hdata, hheap]]]]
  cm_decode_key_ab0 cm_err_16_pad 16 cm_err_15 15
  cm_valid_key
  have ⟨_, hcur1_lt, _⟩ := decodeVarint_len_drop hdv
  have hcf_none : ∀ (fP fS : Nat), mergeChainField c.depth ch tag wt cur1 = none →
      fP = c.cfP ch tag wt cur1 → fS = c.cfS ch tag wt cur1 →
      c.errBud paCur saCur (E.errP + fP) (E.errS + fS) := fun fP fS hmn hfP hfS => by
    obtain ⟨hr, hp, hs⟩ := herr_out (by rw [decodeSubmessageLoop_step_eq _ targetRem fuel hnle hdk, hmn])
    dsimp only [CMCtx.cfP, CMCtx.cfS] at hfP hfS
    rw [genLoopCost_step_eq _ _ _ targetRem fuel hnle hdk, hmn, ← hfP, Nat.add_zero] at hp
    rw [genLoopCost_step_eq _ _ _ targetRem fuel hnle hdk, hmn, ← hfS, Nat.add_zero] at hs
    exact ⟨hr, hp, hs⟩
  have hcostP_ge : E.errP + c.cfP ch tag wt cur1 ≤ paCur :=
    Nat.le_trans (genLoopCost_field_le (mergeChainField c.depth) (E.chainFieldP c.mode c.depth) E.errP targetRem fuel (s := ch) hnle hdk) hpa_in
  have hcostS_ge : E.errS + c.cfS ch tag wt cur1 ≤ saCur :=
    Nat.le_trans (genLoopCost_field_le (mergeChainField c.depth) (E.chainFieldS c.mode c.depth) E.errS targetRem fuel (s := ch) hnle hdk) hsa_in
  rw [htag_bv32] at htag_tr32 ⊢
  cm_enter_steps
  cm_branch hgt2
  · have hgt2' : 2 < tag := by cm_bv hgt2
    cm_enter_steps
    cm_branch heq3
    · have ht3 : tag = 3 := by cm_bv heq3
      subst ht3; rw [hwt_bv64]
      cm_apply (cm_tag3_47 c targetRem wt d1 d2 ch cur1 paCur saCur hd2_eq hcur1_le hcur1_drop (by omega) (by omega)
        (fun hn => by obtain ⟨hr, hp, hs⟩ := hcf_none _ _ hn rfl rfl; exact ⟨hr, by omega, by omega⟩)
        (fun ch' cur2 hmf hcur2_le hcur2_drop pa' sa' hpa' hsa' => by
          have ⟨⟨_, _, hdrop2⟩, _⟩ := mergeChainField_some_drop hmf
          have hmk_eq : ch'.messageKeys = ch.messageKeys := by
            unfold mergeChainField at hmf
            cases hml : mergeLengthDelimited (mergeChainKeyField (c.depth - 2)) wt (ch.chainKey.getD emptyChainKey) cur1 <;>
              rw [hml] at hmf
            · simp at hmf
            · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmf; rw [← hmf.1]
          exact hrec ch' cur2 pa' sa' _ _ 3 wt hdk hmf rfl rfl hcur2_le hcur2_drop
            (by rw [hmk_eq, hdrop2, List.length_drop]; omega) hpa' hsa'))
    · have hne3 : tag ≠ 3 := by cm_bv heq3
      cm_enter_steps
      cm_branch hne4
      · have hne4' : tag ≠ 4 := by cm_bv hne4
        have ⟨hfp, hfs, hmf_sk⟩ : c.cfP ch tag wt cur1 = E.errP ∧ c.cfS ch tag wt cur1 = E.errS ∧
            mergeChainField c.depth ch tag wt cur1 = (skipUnknownAt (c.depth - 1) tag wt cur1).map (fun r => (ch, r)) := by
          unfold CMCtx.cfP CMCtx.cfS ProtoMergeEnv.chainFieldP ProtoMergeEnv.chainFieldS mergeChainField
          match tag, (by omega : tag ≠ 1), (by omega : tag ≠ 2), hne3, hne4' with
          | 0, _, _, _, _ | _ + 5, _, _, _, _ => exact ⟨rfl, rfl, rfl⟩
        cm_skip_call (c.depth - 1)
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (key &&& 7#64)))
          (BitVec.zeroExtend 64 (BitVec.ofNat 32 tag))
          (BitVec.zeroExtend 64 (BitVec.truncate 32 d1))
          hwt_tr8 (by rw [← hd1_eq]; exact cm_bv32_trunc_zext64 _)
          (cm_z_branch
           cm_apply (hrec ch cur2 paCur saCur E.errP E.errS tag wt hdk
             (by rw [hmf_sk, hsk]; rfl) hfp.symm hfs.symm hcur2_le hcur2_drop
             (by rw [hdrop2, List.length_drop]; omega) (by omega) (by omega)))
          (obtain ⟨hres, hpo, hso⟩ := hcf_none E.errP E.errS (by rw [hmf_sk, hsk]; rfl) hfp.symm hfs.symm
           cm_steps; cm_branch hz
           · exfalso; exact hr0_nz (by cm_bv hz)
           · cm_enter_br
             ipm have herr consuming herr by (prostDecodeErrLe_of_err0 E.Block 2 r0)
             dsimp only [ptsToU64]
             cm_apply (cm_exit_err_17 c 0 r0 ch (paCur - E.err72P) (saCur - E.err72S) hres (by omega) (by omega) (by omega)))
      · have ht4 : tag = 4 := by cm_bv hne4
        subst ht4; rw [hwt_bv64]
        cm_apply (cm_tag4_38 c targetRem wt d1 d2 ch cur1 paCur saCur hd2_eq hcur1_le hcur1_drop
          (by omega) (by omega) (by omega)
          (fun hn => by obtain ⟨hr, hp, hs⟩ := hcf_none _ _ hn rfl rfl; exact ⟨hr, by omega, by omega⟩)
          (fun ch' cur2 hmf hcur2_le hcur2_drop pa' sa' hpa' hsa' => by
            have ⟨⟨_, _, hdrop2⟩, _⟩ := mergeChainField_some_drop hmf
            have hmk_len : ch'.messageKeys.length = ch.messageKeys.length + 1 := by
              unfold mergeChainField at hmf
              cases hml : mergeLengthDelimited (mergeMessageKeyField (c.depth - 2)) wt emptyMessageKey cur1 <;>
                rw [hml] at hmf
              · simp at hmf
              · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmf; rw [← hmf.1]; simp
            cm_unfold; ipm enter as [hab0, [hch', [hcur2, [hdata, hheap]]]]
            cm_enter_br
            cm_apply (hrec ch' cur2 pa' sa' _ _ 4 wt hdk hmf rfl rfl hcur2_le hcur2_drop
              (by rw [hmk_len, hdrop2, List.length_drop]; omega) hpa' hsa')))
  · have hle2 : tag ≤ 2 := by cm_bv hgt2
    cm_enter_steps
    cm_branch heq1
    · have ht1 : tag = 1 := by cm_bv heq1
      subst ht1
      cm_outer_bytes_arm 1 c.chainPtr hsrk (ch.senderRatchetKey) (fun v => { ch with senderRatchetKey := v }) cm_enter_br
    · have hne1 : tag ≠ 1 := by cm_bv heq1
      have ht2 : tag = 2 := by omega
      subst ht2; cm_enter_br
      cm_outer_bytes_arm 2 (c.chainPtr + 24#64) hsrkp (ch.senderRatchetKeyPrivate)
        (fun v => { ch with senderRatchetKeyPrivate := v }) cm_enter_steps

private theorem cm_outer_loop_19 (targetRem : Nat) (d1 d2 : BitVec 64)
    (hd1_eq : d1.truncate 32 = BitVec.ofNat 32 (c.depth - 1))
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (htRem_le : targetRem ≤ c.bs.length) :
    ∀ (fuel : Nat) (ch : ProtoChainData) (cur : List (BitVec 8)) (paCur saCur : Nat),
      cur.length < fuel → cur.length ≤ c.bs.length → cur = c.bs.drop (c.bs.length - cur.length) →
      ch.messageKeys.length + cur.length ≤ E.lenCap →
      c.chCostP targetRem fuel ch cur ≤ paCur → c.chCostS targetRem fuel ch cur ≤ saCur →
      c.res = c.chLoop targetRem fuel ch cur →
      c.physOut ≤ paCur - c.chCostP targetRem fuel ch cur → c.slotsOut ≤ saCur - c.chCostS targetRem fuel ch cur →
      c.state c.ab0 ch cur paCur saCur ⊢ c.wp19 targetRem d1 d2 := by
  cm_loop_step_body targetRem (mergeChainField c.depth) (E.chainFieldP c.mode c.depth) (E.chainFieldS c.mode c.depth)
    (intro hmks_cap hpa_in hsa_in hres_eq hpo hso)
    (ipm enter as [hab0, [hch, [hcur, [hdata, hheap]]]])
    (have hres_n : c.res = none := by rw [hres_eq]; simp [CMCtx.chLoop, decodeSubmessageLoop, hle, hneq]
     simp only [CMCtx.chCostP, CMCtx.chCostS, genLoopCost, hle, hneq, ↓reduceIte] at hpa_in hpo hsa_in hso
     cm_enter_br
     ipm goal apply by (cm_wp_bupd c 15)
     ipm update hsl consuming [hs0, hs1] by (forget_u64_pair c.slicePtr _ _)
     ipm update intro
     cm_apply (cm_err_15 c 8 _ st paCur saCur hres_n (by decide +kernel) (by dsimp only [speTagBaseWord]; decide +kernel) (by omega) (by omega)))
    (have hres_s : c.res = some (st, cur) := by rw [hres_eq]; simp [CMCtx.chLoop, decodeSubmessageLoop, heq]
     simp only [CMCtx.chCostP, CMCtx.chCostS, genLoopCost, heq, Nat.le_refl, ↓reduceIte] at hpo hso
     cm_enter_br
     ipm have hcur consuming [hbp, hs0, hs1] by (pack_cursor_u64 hbp8 hsl16 hcur_bnd)
     cm_apply (cm_exit_ok c st cur paCur saCur hres_s (by omega) (by omega)))
    (have herr_dv : ∀ errPtr, decodeVarint (b0 :: rest) = none →
         c.errState c.ab0 st (ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 (paCur - E.err72P) (saCur - E.err72S)) ⊢
         c.wp 17 [.int .w64 errPtr] := fun errPtr hdv => by
       cm_loop_dv_err_prep targetRem
       have hrn : c.res = none := hres_eq.trans (decodeSubmessageLoop_none_of_dk _ targetRem f hnle hdk)
       dsimp only [CMCtx.chCostP, CMCtx.chCostS] at hpo hso
       rw [genLoopCost_none_of_dk _ _ _ targetRem f hnle hdk] at hpo; rw [genLoopCost_none_of_dk _ _ _ targetRem f hnle hdk] at hso
       cm_unfold; ipm enter as [ha, [hch', [heb, [herr, hh]]]]
       ipm have herr consuming herr by (prostDecodeErrLe_of_err0 E.Block 2 errPtr)
       cm_apply (cm_exit_err_17 c 0 errPtr st (paCur - E.err72P) (saCur - E.err72S) hrn (by omega) (by omega) (by omega)))
    (have hafter_key := fun key cur1 hdv hcur1_le hcur1_drop => by
       obtain ⟨_, hcur1_lt, _⟩ := decodeVarint_len_drop hdv
       exact cm_outer_field_28 c targetRem f key d1 d2 st (b0 :: rest) cur1 paCur saCur
         hd1_eq hd2_eq hcur1_le hcur1_drop hmks_cap hdv hpa_in hsa_in hnle (fun hn => ⟨hres_eq.trans hn, hpo, hso⟩)
         fun ch' cur2 pa' sa' fP fS tag wt hdk hmf hfP hfS hcur2_le hcur2_drop hmks2 hpa' hsa' => by
           have ⟨⟨_, _, hdrop2⟩, _⟩ := mergeChainField_some_drop hmf
           cm_loop_ih_eqs (mergeChainField c.depth) (E.chainFieldP c.mode c.depth) (E.chainFieldS c.mode c.depth) targetRem hmf
           dsimp only [CMCtx.cfP, CMCtx.cfS] at hfP hfS; rw [← hfP] at hcp; rw [← hfS] at hcs
           exact ih ch' cur2 pa' sa' (by rw [hdrop2, List.length_drop]; omega) hcur2_le hcur2_drop hmks2
             (by dsimp only [CMCtx.chCostP] at hpa_in ⊢; rw [hcp] at hpa_in; omega)
             (by dsimp only [CMCtx.chCostS] at hsa_in ⊢; rw [hcs] at hsa_in; omega)
             (by dsimp only [CMCtx.chLoop] at hres_eq ⊢; rwa [hlp] at hres_eq)
             (by dsimp only [CMCtx.chCostP] at hpo ⊢; rw [hcp] at hpo; omega)
             (by dsimp only [CMCtx.chCostS] at hso ⊢; rw [hcs] at hso; omega))
    (have hslice_sub : (11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast hne).getLsbD 7 = false) →
         (c.ab0 ∗ c.chain st ∗ c.sliceBuf (b0 :: rest) ∗ ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur) ⊢
         c.wp 24 ([.int .w64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))),
           .int .w64 (BitVec.ofNat 64 (rest.length + 1))] ++
           c.loopArgs targetRem d1 d2 ++ [.int .w64 c.slicePtr]) := fun hsafe => by
       cm_unfold; ipm enter as [hSlotU, [hch, [[hbp, [hs0, hs1]], [hdata, hheap]]]]
       cm_varint_slice (c.ab 0 + 8#64) 8 128 28 17 hafter_key (cm_apply (herr_dv boxPtr hdv)))
    (cm_enter_br
     ipm goal apply by (cm_wp_bupd c 17)
     ipm update hsl consuming hslRef by (forget_sliceRef _ _ _)
     ipm update intro
     dsimp only [ptsToU64]; cm_apply (herr_dv r1 hdv))

private theorem cm_entry_after_13 (ch : ProtoChainData) (pa0 sa0 : Nat) (subLen v3' : BitVec 64)
    (cur1 : List (BitVec 8))
    (hmks_cap : ch.messageKeys.length + c.bs.length ≤ E.lenCap)
    (hpa_in : c.cmP .lengthDelimited ch c.bs ≤ pa0) (hsa_in : c.cmS .lengthDelimited ch c.bs ≤ sa0)
    (hres_eq : c.res = mergeChain c.depth .lengthDelimited ch c.bs)
    (hpo : c.physOut ≤ pa0 - c.cmP .lengthDelimited ch c.bs + E.errPushP)
    (hso : c.slotsOut ≤ sa0 - c.cmS .lengthDelimited ch c.bs + E.errPushS)
    (hv3' : v3'.truncate 32 = BitVec.ofNat 32 c.depth)
    (hdv : decodeVarint c.bs = some (subLen, cur1)) (hcur1_le : cur1.length ≤ c.bs.length)
    (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length)) :
    c.state c.ab0 ch cur1 pa0 sa0 ⊢
      c.wp 13 [.int .w64 subLen, .int .w64 v3', .int .w64 c.fp, .int .w64 c.bufPtrPtr, .int .w64 c.chainPtr] := by
  have hbs_lt64 := c.hbs_lt64; have hsum := E.err_sum_eq; have hcur1_lt64 : cur1.length < 2 ^ 64 := by omega
  cm_sublen_cs (
    simp only [CMCtx.cmP, CMCtx.cmS, ProtoMergeEnv.chainMergeP, ProtoMergeEnv.chainMergeS, genDelimitedCost,
      beq_self_eq_true, ↓reduceIte, hdv, Nat.not_lt.mpr hge] at hpa_in hsa_in hpo hso
    have hres' : c.res = c.chLoop (cur1.length - subLen.toNat) (cur1.length + 1) ch cur1 := by
      rw [hres_eq]; unfold mergeChain mergeLengthDelimited CMCtx.chLoop; simp [hdv, Nat.not_lt.mpr hge]
    have hd2 := c.hd2
    cm_enter_br
    rw [bv64_sub_ofNat hcur1_lt64 hge]
    ipm have hcur1 consuming [hbp, hs0, hs1] by (pack_cursor_u64 hbp8' hsl16' hcur1_bnd)
    cm_apply (cm_outer_loop_19 c (cur1.length - subLen.toNat)
      (BitVec.zeroExtend 64 (BitVec.truncate 32 v3' - 1#32))
      (BitVec.zeroExtend 64 (BitVec.truncate 32 v3' - 2#32))
      (sub_depth_tr32 hv3' c.hd32 (by omega)) (sub_depth_tr32 hv3' c.hd32 hd2)
      (by omega) (cur1.length + 1) ch cur1 pa0 sa0 (by omega) hcur1_le hcur1_drop (by omega)
      (by dsimp only [CMCtx.chCostP]; omega) (by dsimp only [CMCtx.chCostS]; omega) hres'
      (by dsimp only [CMCtx.chCostP]; omega) (by dsimp only [CMCtx.chCostS]; omega))
  ) (
    have hres_n : c.res = none := by rw [hres_eq]; unfold mergeChain mergeLengthDelimited; simp [hdv, hlt]
    simp only [CMCtx.cmP, CMCtx.cmS, ProtoMergeEnv.chainMergeP, ProtoMergeEnv.chainMergeS, genDelimitedCost,
      beq_self_eq_true, ↓reduceIte, hdv, hlt, Nat.add_zero] at hpa_in hsa_in hpo hso
    cm_enter_br
    ipm goal apply by (cm_wp_bupd c 15)
    ipm update hsl consuming [hs0, hs1] by (forget_u64_pair c.slicePtr _ _)
    ipm update intro
    cm_apply (cm_err_15 c 7 _ ch pa0 sa0 hres_n (by decide +kernel)
      (by dsimp only [speTagBaseWord]; decide +kernel) (by omega) (by omega)))

private theorem cm_entry_0 (wt : WireType) (v0 v3 : BitVec 64) (ch : ProtoChainData) (paCur saCur : Nat)
    (hwt : v0.truncate 8 = BitVec.ofNat 8 wt.toNat) (hv3 : v3.truncate 32 = BitVec.ofNat 32 c.depth)
    (hmks_cap : ch.messageKeys.length + c.bs.length ≤ E.lenCap)
    (hpa_in : E.chainMergeP c.mode c.depth wt ch c.bs ≤ paCur)
    (hsa_in : E.chainMergeS c.mode c.depth wt ch c.bs ≤ saCur)
    (hres_eq : c.res = mergeChain c.depth wt ch c.bs)
    (hpo : c.physOut ≤ paCur - E.chainMergeP c.mode c.depth wt ch c.bs + E.errPushP)
    (hso : c.slotsOut ≤ saCur - E.chainMergeS c.mode c.depth wt ch c.bs + E.errPushS) :
    (c.ab0 ∗ c.chain ch ∗ ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur) ⊢
      c.wp 0 [.int .w64 v0, .int .w64 c.chainPtr, .int .w64 c.bufPtrPtr, .int .w64 v3] := by
  have hbs_lt64 := c.hbs_lt64; have hsum := E.err_sum_eq
  have hwt_and : BitVec.truncate 32 v0 &&& 0xff#32 = BitVec.ofNat 32 wt.toNat := by
    have : wt.toNat < 256 := by cases wt <;> decide +kernel
    have h8 : (BitVec.truncate 32 v0 &&& 0xff#32).toNat = (v0.truncate 8).toNat := by
      simp [BitVec.toNat_and, BitVec.toNat_setWidth]
      rw [Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.mod_mod_of_dvd _ (by decide +kernel)]
    apply BitVec.eq_of_toNat_eq; rw [h8, hwt, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hpa_in' : c.cmP wt ch c.bs ≤ paCur := hpa_in
  have hsa_in' : c.cmS wt ch c.bs ≤ saCur := hsa_in
  have hpo' : c.physOut ≤ paCur - c.cmP wt ch c.bs + E.errPushP := hpo
  have hso' : c.slotsOut ≤ saCur - c.cmS wt ch c.bs + E.errPushS := hso
  clear hpa_in hsa_in hpo hso
  cm_unfold; ipm enter as [hab0, [hch, [hcur, [hdata, hheap]]]]
  cm_enter_steps; rw [hwt_and]
  cm_branch hne2
  · have hwt_ne : wt ≠ .lengthDelimited := fun h => by
      subst h; simp [WireType.toNat] at hne2
    have hres_n : c.res = none := by rw [hres_eq]; unfold mergeChain mergeLengthDelimited; cases wt <;> simp at hwt_ne ⊢
    simp only [CMCtx.cmP, CMCtx.cmS, ProtoMergeEnv.chainMergeP, ProtoMergeEnv.chainMergeS, genDelimitedCost,
      beq_iff_eq, hwt_ne, ↓reduceIte, Nat.add_zero] at hpa_in' hsa_in' hpo' hso'
    have hpa_in := hpa_in'; have hsa_in := hsa_in'; have hpo := hpo'; have hso := hso'
    cm_ab0_wt_err cm_err_16_pad 16 ch hres_n
  · have hwt2 : wt = .lengthDelimited := by
      cases wt <;> first | rfl | (exfalso; simp [WireType.toNat] at hne2)
    subst hwt2
    have hpa_ve : E.errP ≤ paCur := by simp only [CMCtx.cmP, ProtoMergeEnv.chainMergeP, genDelimitedCost] at hpa_in'; omega
    have hsa_ve : E.errS ≤ saCur := by simp only [CMCtx.cmS, ProtoMergeEnv.chainMergeS, genDelimitedCost] at hsa_in'; omega
    dsimp only [ProstBufCursorOwn, ptsToU64]
    ipm have [pure hcurP, [hbp, [hs0, hs1]]] from hyp hcur
    obtain ⟨hbp8, hsl16, hbnd⟩ := hcurP
    cm_enter_steps
    cm_branch hlen0
    · have hbs0 : c.bs = [] := List.eq_nil_of_length_eq_zero (by cm_bv hlen0)
      have hres_n : c.res = none := by rw [hres_eq, hbs0]; rfl
      simp only [CMCtx.cmP, CMCtx.cmS, ProtoMergeEnv.chainMergeP, ProtoMergeEnv.chainMergeS, genDelimitedCost,
        hbs0, beq_self_eq_true, ↓reduceIte, decodeVarint] at hpa_in' hsa_in' hpo' hso'
      cm_enter_br
      ipm goal apply by (cm_wp_bupd c 15)
      ipm update hsl consuming [hs0, hs1] by (forget_u64_pair c.slicePtr _ _)
      ipm update intro
      cm_apply (cm_err_15 c 1 _ ch paCur saCur hres_n (by decide +kernel)
        (by dsimp only [speTagBaseWord]; decide +kernel) (by omega) (by omega))
    · obtain ⟨b0, rest, hbs_eq⟩ : ∃ b0 rest, c.bs = b0 :: rest := by
        cases h : c.bs with | nil => simp [h] at hlen0 | cons b r => exact ⟨b, r, rfl⟩
      have hne : b0 :: rest ≠ [] := List.cons_ne_nil _ _
      have hcur_le : (b0 :: rest).length ≤ c.bs.length := by rw [hbs_eq]
      have hdrop : b0 :: rest = c.bs.drop (c.bs.length - (b0 :: rest).length) := by simp [hbs_eq]
      have hcur_lt64 : (b0 :: rest).length < 2 ^ 64 := by rw [← hbs_eq]; exact hbs_lt64
      have hptr0 : c.dataPtr = c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1)) := by
        rw [show c.bs.length - (rest.length + 1) = 0 by rw [hbs_eq]; simp]; simp
      have hcur_bnd : (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest).length)).toNat + (b0 :: rest).length ≤ 2 ^ 64 := by
        simp only [List.length_cons, ← hptr0]; rw [← List.length_cons, ← hbs_eq]; exact hbnd
      have hv3_slice : (BitVec.zeroExtend 64 (BitVec.truncate 32 v3)).truncate 32 =
          BitVec.ofNat 32 c.depth := by rw [← hv3]; apply BitVec.eq_of_toNat_eq; simp
      have hafter_slice := fun subLen cur1 hdv h1 h2 =>
        cm_entry_after_13 c ch paCur saCur subLen _ cur1 hmks_cap hpa_in' hsa_in' hres_eq hpo' hso'
          hv3_slice (by rw [hbs_eq]; exact hdv) h1 h2
      have hafter_fast := fun subLen cur1 hdv h1 h2 =>
        cm_entry_after_13 c ch paCur saCur subLen v3 cur1 hmks_cap hpa_in' hsa_in' hres_eq hpo' hso'
          hv3 (by rw [hbs_eq]; exact hdv) h1 h2
      have herr_dv : ∀ errPtr, decodeVarint (b0 :: rest) = none →
          c.errState c.ab0 ch (ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 (paCur - E.err72P) (saCur - E.err72S)) ⊢
          c.wp 17 [.int .w64 errPtr] := fun errPtr hdv => by
        have hdv' : decodeVarint c.bs = none := by rw [hbs_eq]; exact hdv
        have hres_n : c.res = none := by rw [hres_eq]; unfold mergeChain mergeLengthDelimited; simp [hdv']
        simp only [CMCtx.cmP, CMCtx.cmS, ProtoMergeEnv.chainMergeP, ProtoMergeEnv.chainMergeS, genDelimitedCost,
          beq_self_eq_true, ↓reduceIte, hdv', Nat.add_zero] at hpa_in' hsa_in' hpo' hso'
        cm_unfold; ipm enter as [ha, [hch', [heb, [herr, hh]]]]
        ipm have herr consuming herr by (prostDecodeErrLe_of_err0 E.Block 2 errPtr)
        cm_apply (cm_exit_err_17 c 0 errPtr ch (paCur - E.err72P) (saCur - E.err72S) hres_n (by omega) (by omega) (by omega))
      have hslice_sub : (11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast hne).getLsbD 7 = false) →
          (c.ab0 ∗ c.chain ch ∗ c.sliceBuf (b0 :: rest) ∗ ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur) ⊢
          c.wp 8 [.int .w64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))),
            .int .w64 (BitVec.ofNat 64 (rest.length + 1)), .int .w64 c.fp,
            .int .w64 c.bufPtrPtr, .int .w64 c.slicePtr, .int .w64 c.chainPtr,
            .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 v3))] := fun hsafe => by
        cm_unfold; ipm enter as [hSlotU, [hch, [[hbp, [hs0, hs1]], [hdata, hheap]]]]
        cm_varint_slice (c.ab 0 + 8#64) 8 128 13 17 hafter_slice (cm_apply (herr_dv boxPtr hdv))
      ipm have hs0 consuming hs0 by (Entails.of_eq (congrArg (fun p => ptsTo c.slicePtr .full (leBytes64 p)) hptr0))
      have hbs_len_eq : BitVec.ofNat 64 c.bs.length = BitVec.ofNat 64 (rest.length + 1) := by rw [hbs_eq]; simp
      ipm have hs1 consuming hs1 by (Entails.of_eq (congrArg (fun n => ptsTo (c.slicePtr + 8#64) .full (leBytes64 n)) hbs_len_eq))
      rw [hbs_len_eq]
      simp only [List.length_cons] at hcur_lt64 hcur_bnd
      cm_varint_3path hafter_slice hafter_fast (
        cm_enter_br
        ipm goal apply by (cm_wp_bupd c 17)
        ipm update hsl consuming hslRef by (forget_sliceRef _ _ _)
        ipm update intro
        dsimp only [ptsToU64]; cm_apply (herr_dv r1 hdv))

end CMProofs

public section

/-- Strengthened `Chain::merge` `AbiSpec` retaining the unused outer `mallocPhysCost 128` /
`mallocSlotsCost 128` slack so `P029` `tag = 6` (`sender_chain`) can push `"SessionStructure"`
within `ssMergeFieldPhys = chainMergePhys`. -/
@[expose] def chainMergePlus128Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 256 + chainMergeSubStack depth m
  pre := (chainMergeSpec m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail).pre
  post := fun _ rb' =>
    match mergeChain depth wt ch bs with
    | some (ch', bs') =>
      ∃ₛ pa sa : Nat,
        ⌜rb'.x0 = 0#64 ∧
          (physAvail - chainMergePhys depth wt ch bs) + mallocPhysCost 128 ≤ pa ∧
          (slotsAvail - chainMergeSlots depth wt ch bs) + mallocSlotsCost 128 ≤ sa⌝ ∗
        ProtoChainOwn m.Block chainPtr .full ch' ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
        ptsTo dataPtr dq bs ∗
        m.Heap pa sa
    | none =>
      ∃ₛ chErr : ProtoChainData, ∃ₛ pa sa : Nat,
        ⌜(physAvail - chainMergePhys depth wt ch bs) + mallocPhysCost 128 ≤ pa ∧
          (slotsAvail - chainMergeSlots depth wt ch bs) + mallocSlotsCost 128 ≤ sa⌝ ∗
        ProtoChainOwn m.Block chainPtr .full chErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗
        ProstDecodeErrLeOwn m.Block 2 rb'.x0 ∗
        m.Heap pa sa

#derive_abi_frames chainMergePlus128Spec

/-- Unified `AbiCallOk` for `prost::encoding::message::merge::<Chain, &mut &[u8]>` (`P031`, `634i`)
parameterized by `ProtoMergeEnv` and `ChainCapMode`. -/
theorem chain_merge_unified_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode)
    (wt : WireType) (depth : Nat) (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr chainMergeAtom.id) ctx
      (uChainMergeSpec E mode wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail) := by
  by_cases hd2 : 2 ≤ depth
  · have hven : ctx ⊢ AtomVeneersLoaded chainMergeAtom pl :=
      Entails.trans (AtomSep.affine_elim ctx)
        (atomVeneersLoaded_of_noVeneers (fun off => hpl.no_veneers chainMergeAtom.id off))
    let mcs := E.chainSubStack depth
    let physOut := (physAvail - E.chainMergeP mode depth wt ch bs) + E.errPushP
    let slotsOut := (slotsAvail - E.chainMergeS mode depth wt ch bs) + E.errPushS
    let preFn : List (BitVec 64) → SepProp := fun xs =>
      ⌜(xs.getD 0 0#64).truncate 8 = BitVec.ofNat 8 wt.toNat ∧
        xs.getD 1 0#64 = chainPtr ∧ xs.getD 2 0#64 = bufPtrPtr ∧
        (xs.getD 3 0#64).truncate 32 = BitVec.ofNat 32 depth ∧
        2 ≤ depth ∧ depth < 2 ^ 32 ∧
        bs.length ≤ E.lenCap ∧ ch.messageKeys.length + bs.length ≤ E.lenCap ∧
        E.chainMergeP mode depth wt ch bs ≤ physAvail ∧ E.chainMergeS mode depth wt ch bs ≤ slotsAvail⌝ ∗
      ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
      ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
      ptsTo dataPtr dq bs ∗
      E.Heap physAvail slotsAvail
    let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs =>
      match mergeChain depth wt ch bs with
      | some (ch', bs') =>
        ⌜rs.getD 0 0#64 = 0#64⌝ ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch' ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
        ptsTo dataPtr dq bs ∗ E.Heap physOut slotsOut
      | none =>
        ∃ₛ chErr : ProtoChainData, ProtoChainOwn E.Block chainPtr .full chErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
          ProstDecodeErrLeOwn E.Block 2 (rs.getD 0 0#64) ∗ E.ErrHeap 1 physOut slotsOut
    refine abiCallOk_of_wpProgCall_gpr (sym := cmEntrySym) (ccId := 0) (nArgs := 4) (nRets := 1)
      (tp := 0#64) (cmProg_linked mcs hcode hven) rfl
      (by dsimp only [cmStackOf, uChainMergeSpec, mcs]; exact Nat.le_refl _)
      preFn postFn
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    intro xs hLen
    match xs, hLen with
    | [a0, a1, a2, a3], _ =>
      refine Entails.trans (AtomSep.sepConj_elim_right ctx _) ?_
      prog_inline; intro ab _
      dsimp only [ProofLib.V4.wpFnTerm]
      rw [cm_allocas, cm_entry_id]
      ipm enter as [hpre, habM]
      dsimp only [midAllocaRes, ProofLib.Core.V5.midAllocaResAux]
      ipm have [pure hab160, [hu160, _]] from hyp habM
      ipm have [hu8, hu152] consuming hu160 by (u_split (ab 0) 8 152 (by omega))
      dsimp only [preFn]
      ipm have [pure hpre, [hch, [hcur, [hdata, hheap]]]] from hyp hpre
      ipm have [pure hbnd, hcur] consuming hcur by (cursor_peek_bnd bufPtrPtr slicePtr dataPtr bs)
      simp only [List.getD_cons_zero, List.getD_cons_succ] at hpre
      obtain ⟨hwt, ha1, ha2, ha3, _, hd32, hbs_ecap, hmks_cap, hpa_in, hsa_in⟩ := hpre
      subst a1 a2
      have hbs_cap : bs.length ≤ PROTO_LEN_CAP := Nat.le_trans hbs_ecap E.lenCap_le
      let c : CMCtx E :=
        { ab, hab := hab160, mode, depth, hd2, hd32, chainPtr, bufPtrPtr, slicePtr, dataPtr,
          dq, bs, hbs_cap, hbnd, res := mergeChain depth wt ch bs, physOut, slotsOut, hpl, hrt }
      have hEntry : (c.ab0 ∗ c.chain ch ∗ ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
          ptsTo c.dataPtr c.dq c.bs ∗ E.Heap physAvail slotsAvail) ⊢
          c.wp 0 [.int .w64 a0, .int .w64 c.chainPtr, .int .w64 c.bufPtrPtr, .int .w64 a3] :=
        cm_entry_0 c wt a0 a3 ch physAvail slotsAvail hwt ha3 hmks_cap
          hpa_in hsa_in rfl (Nat.le_refl _) (Nat.le_refl _)
      have hLift : (c.wp 0 [.int .w64 a0, .int .w64 c.chainPtr, .int .w64 c.bufPtrPtr, .int .w64 a3] ∗
          ptsToUninit (ab 0) 8) ⊢
          wpBlockTerm (progArch arm64V4Arch .erased cmProg (cmExt onExit pl ctx mcs) { tlsBase := 0#64 } (fun o _ => onExit o))
            .erased (cmExt onExit pl ctx mcs) { tlsBase := 0#64 } chainMerge_l2 ab
            (fun rv => |==> (midAllocaRes arm64V4Arch.logic [{ size := 160, align := 16 }] ab ∗
              ProofLib.Arm64.V4.Bridges.matchGprList 1 rv (postFn [a0, c.chainPtr, c.bufPtrPtr, a3])))
            (fun rv => |==> (midAllocaRes arm64V4Arch.logic [{ size := 160, align := 16 }] ab ∗
              ProofLib.Arm64.V4.Bridges.matchGprList 1 rv (postFn [a0, c.chainPtr, c.bufPtrPtr, a3])))
            (fun o _ => onExit o) 0 [.int .w64 a0, .int .w64 c.chainPtr, .int .w64 c.bufPtrPtr, .int .w64 a3] := by
        dsimp only [CMCtx.wp, MidBlockCtx.wpBlk, CMCtx.midCtx]
        refine Entails.trans (wpBlockTerm_frame_r (ptsToUninit (ab 0) 8)
            (hSys := (ProofLib.Arm64.V5.instHasSyscallFrameArm64ProgArch .erased .erased cmProg
              (cmExt onExit pl ctx mcs) { tlsBase := 0#64 } (fun o _ => onExit o)).1 _ _))
          (wpBlockTerm_mono_sep (fun rv => ?_) (fun rv => ?_))
        all_goals
          dsimp only [CMCtx.retPost, CMCtx.postBody, midAllocaRes, ProofLib.Core.V5.midAllocaResAux, postFn]
          ipm enter as [hb, hu8]
          ipm update [hu152, hpost] from hyp hb
          ipm update intro
          ipm goal split left [hu8, hu152]
          · ipm goal split; · exact hab160
            ipm goal split left [hu8, hu152]; · ipm goal apply by (u_join (ab 0) 8 152 (by omega)); ipm frame
            ipm goal pure
          · ipm goal exact hpost
      ipm goal apply by hLift
      ipm goal split right [hu8]
      · ipm goal apply by hEntry; ipm frame
      · ipm goal exact hu8
  · apply AbiCallOk.of_exact_stack; intro rb _; dsimp only [uChainMergeSpec]
    refine Reaches.mono_pre (by sep_perm :
      _ ⊢ ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = chainPtr ∧ rb.x2 = bufPtrPtr ∧
        rb.x3.truncate 32 = BitVec.ofNat 32 depth ∧ 2 ≤ depth ∧ depth < 2 ^ 32 ∧
        bs.length ≤ E.lenCap ∧ ch.messageKeys.length + bs.length ≤ E.lenCap ∧
        E.chainMergeP mode depth wt ch bs ≤ physAvail ∧ E.chainMergeS mode depth wt ch bs ≤ slotsAvail⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (256 + E.chainSubStack depth) ∗
        ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
        ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ E.Heap physAvail slotsAvail)) ?_
    exact Reaches.pure_left fun h => absurd h.2.2.2.2.1 hd2

section ChainMergeExports
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
  (wt : WireType) (depth : Nat) (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
  (dq : Dfrac) (ch : ProtoChainData) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
  (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
  (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
  (hext : ProtocolMergeExtDeps onExit pl ctx m)
include hpl hcode halloc hrt hm hext

theorem chain_merge_plus128_ok :
    AbiCallOk onExit (pl.atomAddr chainMergeAtom.id) ctx
      (chainMergePlus128Spec m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail) := by
  let E := ProtoMergeEnv.ofMallocng m hext hpl halloc hrt hm
  have hP := ofMallocng_chainMergeP_eq m hext hpl halloc hrt hm .any depth wt ch bs
  have hS := ofMallocng_chainMergeS_eq m hext hpl halloc hrt hm .any depth wt ch bs
  have hStk := E.chainSubStack_eq_of_stacks m depth rfl rfl rfl
  refine AbiCallOk.conseq
    (spec := uChainMergeSpec E .any wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail)
    (by dsimp only [uChainMergeSpec, chainMergePlus128Spec]; omega) (fun rb => ?_) (fun _ rb' => ?_)
    (chain_merge_unified_ok E .any wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail hpl hcode hrt)
  · dsimp only [chainMergePlus128Spec, chainMergeSpec, uChainMergeSpec, E]; rw [hP, hS]; exact Entails.rfl
  · dsimp only [uChainMergeSpec, chainMergePlus128Spec, E]; rw [hP, hS]
    cases mergeChain depth wt ch bs with
    | some p =>
      rcases p with ⟨ch', bs'⟩; dsimp only [ProtoMergeEnv.ofMallocng, ProtoChainModeOwn]
      ipm enter as [pure hr0, rest]
      ipm goal exists ((physAvail - chainMergePhys depth wt ch bs) + mallocPhysCost 128),
        ((slotsAvail - chainMergeSlots depth wt ch bs) + mallocSlotsCost 128)
      ipm goal split; · exact ⟨hr0, Nat.le_refl _, Nat.le_refl _⟩
      ipm goal exact rest
    | none =>
      dsimp only [ProtoMergeEnv.ofMallocng]
      ipm enter as [exists chErr, [hch, [hbp, [hsl, [hdata, [herr, [exists pa, [exists sa, [pure hp, hheap]]]]]]]]]
      ipm goal exists chErr, pa, sa; ipm goal split; · exact hp
      ipm frame

/-- Top-level `AbiCallOk` for `prost::encoding::message::merge::<Chain, &mut &[u8]>` (`P031`, `634i`). -/
theorem chain_merge_atom_ok :
    AbiCallOk onExit (pl.atomAddr chainMergeAtom.id) ctx
      (chainMergeSpec m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail) := by
  refine AbiCallOk.conseq
    (spec := chainMergePlus128Spec m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (chain_merge_plus128_ok m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail hpl hcode halloc hrt hm hext)
  dsimp only [chainMergePlus128Spec, chainMergeSpec]
  cases mergeChain depth wt ch bs with
  | some _ =>
    exact sepExists_mono fun _ => sepExists_mono fun _ =>
      pure_sepConj_elim_left fun ⟨hr0, hp, hs⟩ => pure_sepConj_intro_left ⟨hr0, by omega, by omega⟩ Entails.rfl
  | none =>
    exact sepExists_mono fun _ => sepExists_mono fun _ => sepExists_mono fun _ =>
      pure_sepConj_elim_left fun ⟨hp, hs⟩ => pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

end ChainMergeExports

end

end LibsignalBinary.Proofs.Protocol.SessionMerge3
