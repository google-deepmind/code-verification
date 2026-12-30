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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode2 -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import VerifiedLibraries.MuslRust
import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
import GeneratedLean.VDec.ProtoV5SessionEncodeRawDecomp
import LibsignalBinary.Proofs.Protocol.SessionEncode3
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `SessionStructure::encode_raw` (`Protocol.SessionEncode4`, `P030`)

Proves `0-sorry` `AbiCallOk` contracts for `P030`:
`<SessionStructure as prost::Message>::encode_raw::<Vec<u8>>` (`697` instructions) via
ProofLib V5 (`MidProg` / `wpProgCall`) over `GeneratedLean.VDec.ProtoV5SessionEncodeRawDecomp`
on both `SessionStructureU32Own` and `SessionStructureOwn` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.SessionEncode4
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk CodeAtomLoaded
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit sepExists sepExists_intro sepExists_elim
  sepExists_sepConj_left pure_sepConj_intro_left pure_sepConj_elim_left)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (CallSig atomVeneersLoaded_of_noVeneers)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolSessionCoreCtx)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own OptProtoChainKeyOwn
  VecProtoMessageKeyOwn ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn
  OptProtoChainOwn ProtoPendingPreKeyData OptPendingPreKeyOwn ProtoPendingKyberData
  OptPendingKyberOwn ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (VecU8CapOwn prostEncodeVarintCapSpec ProtocolProstPrimitives)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (varintLen u32Proto3FieldLen optU32FieldLen
  bytesProto3FieldLen i32Proto3FieldLen u64Proto3FieldLen optU32Tag bv_ofNat_add
  ofNat64_eq_zero_iff ofNat64_ne_zero_iff encLenMessageKeyAtom)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen (protoPendingPreKeyEncodedLen encLenChainAtom)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (encodeProto3U32 encodeOptU32 encodeProto3Bytes
  encodeProto3I32 encodeProto3U64 encodeDelimited encodeChainField encodeChainField_6
  encodeChainField_7 encodeOptChain encodeChainList encodePendingPreKey encodeOptPendingPreKey
  encodePendingKyber encodeOptPendingKyber encodeSessionStructure OptPendingPreKeyU32Own
  SessionStructureU32Own vecU8CapOwn_pure)
open LibsignalBinary.Proofs.Protocol.SessionEncode2 (prostEncodeChainAtom encodePendingPreKey_length
  VecCapFacts vecU8CapOwn_drop_pure vecU8CapOwn_close_byte_u8 vecU8CapOwn_drop_copy
  vecU8CapOwn_close_slice memcpy_cap_pure VecDataRest vecDataRest_of_pos rustVecU8Own_eq_dataRest
  rustVec_repack hw_varint_plus_one_vdec hw_bytes_field_len_vdec signExtend_truncate_32
  sub_104_mul_succ mul_104_eq)
open LibsignalBinary.Proofs.Protocol.SessionEncode3 (prostEncodeChainSpec prost_encode_chain_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (memcpy_in_rt)
open LibsignalBinary.Generated.Protocol (
  rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message10encode_rawINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBaAtom)
open ProofLib.V4 (SymId VarId Op Val V4CallSpec wpOps envGetList)
open ProofLib.Arm64.V4 (Arm64EnvCtx arm64V4Arch FrameChunksAbLayout aapcs64CallConv)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg MidBlockCtx progArch wpProgCall wpProgCall_enter_noAllocas)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr fnSpecAt_of_abiCallOk_gpr wpProgOps_call_ext_gpr1 aapcs64GprVals)
open GeneratedLean.VDec.ProtoV5SessionEncodeRawDecomp (sessionEncodeRaw_ccTable
  sessionEncodeRaw_hints sessionEncodeRaw_l2 sessionEncodeRaw_lowerSoundWith)

public abbrev sessionStructureEncodeRawAtom :=
  rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message10encode_rawINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBaAtom

/-! ## 1. `AbiSpec` Definitions & V5 `MidProg` Linking -/

@[expose] public def sessionStructureEncodeRawU32Spec (block : BitVec 64 → Nat → SepProp)
    (selfPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (cap : Nat) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 256
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = vecPtr ∧ bs.length + (encodeSessionStructure sd).length ≤ cap⌝ ∗
    SessionStructureU32Own block selfPtr dq sd ∗ VecU8CapOwn vecPtr bufPtr cap bs
  post := fun _ _ =>
    SessionStructureU32Own block selfPtr dq sd ∗ VecU8CapOwn vecPtr bufPtr cap (bs ++ encodeSessionStructure sd)

public abbrev sessionStructureEncodeRawSpec := sessionStructureEncodeRawU32Spec

private def sessionEncodeRawProg : MidProg :=
  MidProg.add MidProg.empty 4 {
    fn := sessionEncodeRaw_l2
    cc := 0
    abPred := FrameChunksAbLayout sessionEncodeRaw_hints.frameSize sessionEncodeRaw_hints.chunks
  }

private def sessionEncodeRawSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => match sessionEncodeRaw_hints.callees with | c0 :: _ => pl.resolveTarget c0.target c0.addend | _ => 0#64
  | 1 => match sessionEncodeRaw_hints.callees with | _ :: c1 :: _ => pl.resolveTarget c1.target c1.addend | _ => 0#64
  | 2 => match sessionEncodeRaw_hints.callees with | _ :: _ :: c2 :: _ => pl.resolveTarget c2.target c2.addend | _ => 0#64
  | 3 => match sessionEncodeRaw_hints.callees with | _ :: _ :: _ :: c3 :: _ => pl.resolveTarget c3.target c3.addend | _ => 0#64
  | 4 => pl.atomAddr sessionStructureEncodeRawAtom.id
  | _ => 0#64

private def sessionEncodeRawStackOf : SymId → Nat | 4 => 256 | 2 => 176 | _ => 80

private abbrev encodeVarintV4Spec (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 1 2 1 (fun xs => ⌜xs = [val, vecPtr] ∧ bs.length + (encodeVarint val).length ≤ cap⌝ ∗ VecU8CapOwn vecPtr bufPtr cap bs)
    (fun _ _ => VecU8CapOwn vecPtr bufPtr cap (bs ++ encodeVarint val))

private abbrev memcpyUninitV4Spec (dq : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 2 3 1
    (fun | [dst, src, len] => ⌜srcBs.length = len.toNat ∧ dst.toNat + len.toNat ≤ 2 ^ 64 ∧ src.toNat + len.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst len.toNat ∗ ptsTo src dq srcBs | _ => ⌜False⌝)
    (fun | [dst, src, _], [rv] => ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜rv = dst⌝ | _, _ => ⌜False⌝)

private abbrev prostEncodeChainV4Spec (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32)
    (chainPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (cap : Nat) (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 2 3 1
    (fun | [a0, a1, a2] => ⌜a0.truncate 32 = tag ∧ a1 = chainPtr ∧ a2 = vecPtr ∧ bs.length + (encodeChainField tag ch).length ≤ cap⌝ ∗ ProtoChainOwn block chainPtr dq ch ∗ VecU8CapOwn vecPtr bufPtr cap bs | _ => ⌜False⌝)
    (fun _ _ => ProtoChainOwn block chainPtr dq ch ∗ VecU8CapOwn vecPtr bufPtr cap (bs ++ encodeChainField tag ch))

private def sessionEncodeRawExt (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := sessionEncodeRawSymAddr pl
  calls := fun sym cc spec => match sym, cc with
    | 0, 1 => ∃ val vecPtr bufPtr cap bs, spec = encodeVarintV4Spec val vecPtr bufPtr cap bs
    | 1, 2 => ∃ dq bs, spec = memcpyUninitV4Spec dq bs
    | 2, 2 => ∃ block tag chainPtr vecPtr bufPtr dq ch cap bs, spec = prostEncodeChainV4Spec block tag chainPtr vecPtr bufPtr dq ch cap bs
    | _, _ => False
  callsInd := fun _ _ _ => False
  callConvs := sessionEncodeRaw_ccTable

private theorem session_encode_raw_ext_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl) (hchEnc : ctx ⊢ CodeAtomLoaded prostEncodeChainAtom pl)
    (hchLen : ctx ⊢ CodeAtomLoaded encLenChainAtom pl) (hmkLen : ctx ⊢ CodeAtomLoaded encLenMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hext : ProtocolProstPrimitives onExit pl ctx m) :
    Arm64ExtSound onExit ctx (sessionEncodeRawExt pl) sessionEncodeRawStackOf .sysv := by
  intro s cId c sig sp hCall hCc hSig
  match s, cId with
  | 0, 1 =>
    rcases hCall with ⟨val, vecPtr, bufPtr, cap, bs, rfl⟩
    change some (aapcs64CallConv 2 1 0 0 false) = some c at hCc; cases hCc
    change some (CallSig.c 2 1 80 .sysv) = some sig at hSig; cases hSig
    refine fnSpecAt_of_abiCallOk_gpr (nArgs := 2) (nRets := 1) (stackNeed := 80)
      (abiSpec := prostEncodeVarintCapSpec val vecPtr bufPtr cap bs) (by dsimp [prostEncodeVarintCapSpec]; decide)
      (fun _ => by dsimp only [aapcs64GprVals, prostEncodeVarintCapSpec]; refine pure_sepConj_elim_left fun ⟨hxs, hfit⟩ => ?_; injection hxs with h0 h12; injection h12 with h1 _; exact pure_sepConj_intro_left ⟨h0, h1, hfit⟩ Entails.rfl)
      (fun _ _ => Entails.rfl)
      (by simp only [sessionEncodeRawExt, sessionEncodeRawSymAddr, sessionEncodeRaw_hints, AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hext.encode_varint_cap_ok val vecPtr bufPtr cap bs)
  | 1, 2 =>
    rcases hCall with ⟨dq, bs, rfl⟩
    change some (aapcs64CallConv 3 1 0 0 false) = some c at hCc; cases hCc
    change some (CallSig.c 3 1 80 .sysv) = some sig at hSig; cases hSig
    refine fnSpecAt_of_abiCallOk_gpr (nArgs := 3) (nRets := 1) (stackNeed := 80)
      (abiSpec := memcpyUninitSpec dq bs) (by dsimp [memcpyUninitSpec]; decide)
      (fun _ => by dsimp only [aapcs64GprVals, memcpyUninitSpec]; exact Entails.rfl)
      (fun _ _ => by dsimp only [aapcs64GprVals, memcpyUninitSpec]; exact Entails.rfl)
      (by simp only [sessionEncodeRawExt, sessionEncodeRawSymAddr, sessionEncodeRaw_hints, AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; exact memcpy_in_rt dq bs hpl hrt)
  | 2, 2 =>
    rcases hCall with ⟨block, tag, chainPtr, vecPtr, bufPtr, dq, ch, cap, bs, rfl⟩
    change some (aapcs64CallConv 3 1 0 0 false) = some c at hCc; cases hCc
    change some (CallSig.c 3 1 176 .sysv) = some sig at hSig; cases hSig
    refine fnSpecAt_of_abiCallOk_gpr (nArgs := 3) (nRets := 1) (stackNeed := 176)
      (abiSpec := prostEncodeChainSpec block tag chainPtr vecPtr bufPtr dq ch cap bs) (by dsimp [prostEncodeChainSpec]; decide)
      (fun _ => by dsimp only [aapcs64GprVals, prostEncodeChainSpec]; exact Entails.rfl)
      (fun _ _ => by dsimp only [aapcs64GprVals, prostEncodeChainSpec]; exact Entails.rfl)
      (by simp only [sessionEncodeRawExt, sessionEncodeRawSymAddr, sessionEncodeRaw_hints, AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; exact prost_encode_chain_atom_ok m block tag chainPtr vecPtr bufPtr dq ch cap bs hpl hchEnc hchLen hmkLen hrt hext)
  | 0, 0 | 0, _ + 2 | 1, 0 | 1, 1 | 1, _ + 3 | 2, 0 | 2, 1 | 2, _ + 3 | _ + 3, _ => cases hCall

private theorem session_encode_raw_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionStructureEncodeRawAtom pl) (hchEnc : ctx ⊢ CodeAtomLoaded prostEncodeChainAtom pl)
    (hchLen : ctx ⊢ CodeAtomLoaded encLenChainAtom pl) (hmkLen : ctx ⊢ CodeAtomLoaded encLenMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hext : ProtocolProstPrimitives onExit pl ctx m) :
    Arm64ProgLinked onExit ctx sessionEncodeRawProg (sessionEncodeRawExt pl) sessionEncodeRawStackOf .sysv := by
  refine arm64ProgLinked_add (arm64ProgLinked_empty (session_encode_raw_ext_sound m hpl hchEnc hchLen hmkLen hrt hext)) rfl ?_
  intro envCtx _ _ _ hCalls
  refine sessionEncodeRaw_lowerSoundWith onExit pl ctx envCtx 176 (fun d => sessionEncodeRawStackOf d.sym) hcode ?_ ?_ ?_
  · exact Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (fun off => hpl.no_veneers sessionStructureEncodeRawAtom.id off))
  · intro d hd; simp only [sessionEncodeRaw_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> decide
  · intro desc calleeCc sig spec hmem hLk hSig hCall; simp only [sessionEncodeRaw_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl; all_goals exact ⟨rfl, hCalls _ _ _ _ _ hLk hSig hCall⟩

/-! ## 2. V5 Call Lemmas, Helper Lemmas & Field Macros -/

private theorem wp_call_varint {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {val vecPtr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)} {F : SepProp}
    (hArgs : envGetList env argVars = [.int .w64 val, .int .w64 vecPtr])
    (hFit : bs.length + (encodeVarint val).length ≤ cap)
    (hCont : ∀ r0 : BitVec 64, (VecU8CapOwn vecPtr bufPtr cap (bs ++ encodeVarint val) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased sessionEncodeRawProg (sessionEncodeRawExt pl) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (sessionEncodeRawExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    (VecU8CapOwn vecPtr bufPtr cap bs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased sessionEncodeRawProg (sessionEncodeRawExt pl) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (sessionEncodeRawExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call 0 1 argVars :: rest) env k :=
  wpProgOps_call_ext_gpr1 (nArgs := 2) (xs := [val, vecPtr]) rfl ⟨val, vecPtr, bufPtr, cap, bs, rfl⟩ hArgs rfl
    (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hFit⟩ Entails.rfl)) hCont

private theorem wp_call_memcpy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {dst src len : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)} {F : SepProp}
    (hArgs : envGetList env argVars = [.int .w64 dst, .int .w64 src, .int .w64 len])
    (hPure : srcBs.length = len.toNat ∧ dst.toNat + len.toNat ≤ 2 ^ 64 ∧ src.toNat + len.toNat ≤ 2 ^ 64)
    (hCont : (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased sessionEncodeRawProg (sessionEncodeRawExt pl) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (sessionEncodeRawExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (.int .w64 dst :: env) k) :
    (ptsToUninit dst srcBs.length ∗ ptsTo src dq srcBs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased sessionEncodeRawProg (sessionEncodeRawExt pl) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (sessionEncodeRawExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call 1 2 argVars :: rest) env k := by
  rw [hPure.1]
  exact wpProgOps_call_ext_gpr1 (nArgs := 3) (xs := [dst, src, len]) rfl ⟨dq, srcBs, rfl⟩ hArgs rfl
    (Entails.trans (by sep_perm : (ptsToUninit dst len.toNat ∗ ptsTo src dq srcBs ∗ F) ⊢ (ptsToUninit dst len.toNat ∗ ptsTo src dq srcBs) ∗ F)
      (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left hPure Entails.rfl)))
    (fun r0 => Entails.trans (by sep_perm : ((ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜r0 = dst⌝) ∗ F) ⊢ ⌜r0 = dst⌝ ∗ (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ F))
      (pure_sepConj_elim_left fun hrv => by subst hrv; exact hCont))

private theorem wp_call_chain {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {block : BitVec 64 → Nat → SepProp} {tag : BitVec 32}
    {chainPtr vecPtr bufPtr : BitVec 64} {dq : Dfrac} {ch : ProtoChainData} {cap : Nat} {bs : List (BitVec 8)} {F : SepProp}
    (hArgs : envGetList env argVars = [.int .w64 (tag.zeroExtend 64), .int .w64 chainPtr, .int .w64 vecPtr])
    (hFit : bs.length + (encodeChainField tag ch).length ≤ cap)
    (hCont : ∀ r0 : BitVec 64, (ProtoChainOwn block chainPtr dq ch ∗ VecU8CapOwn vecPtr bufPtr cap (bs ++ encodeChainField tag ch) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased sessionEncodeRawProg (sessionEncodeRawExt pl) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (sessionEncodeRawExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    (ProtoChainOwn block chainPtr dq ch ∗ VecU8CapOwn vecPtr bufPtr cap bs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased sessionEncodeRawProg (sessionEncodeRawExt pl) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (sessionEncodeRawExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call 2 2 argVars :: rest) env k :=
  wpProgOps_call_ext_gpr1 (nArgs := 3) (xs := [tag.zeroExtend 64, chainPtr, vecPtr]) rfl
    ⟨block, tag, chainPtr, vecPtr, bufPtr, dq, ch, cap, bs, rfl⟩ hArgs rfl
    (Entails.trans (by sep_perm : (ProtoChainOwn block chainPtr dq ch ∗ VecU8CapOwn vecPtr bufPtr cap bs ∗ F) ⊢ (ProtoChainOwn block chainPtr dq ch ∗ VecU8CapOwn vecPtr bufPtr cap bs) ∗ F)
      (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left ⟨by bv_solve, rfl, rfl, hFit⟩ Entails.rfl)))
    (fun r0 => Entails.trans (by sep_perm) (hCont r0))

private theorem entails_open_vec {block : BitVec 64 → Nat → SepProp} {ptr : BitVec 64} {dq : Dfrac}
    {xs : List (BitVec 8)} {P R Q : SepProp}
    (hperm : P ⊢ RustVecU8Own block ptr dq xs ∗ R)
    (hk : ∀ (fCap : Nat) (fBuf : BitVec 64),
      (ptr.toNat + 24 ≤ 2 ^ 64 ∧ xs.length ≤ fCap ∧ fCap < 2 ^ 63 ∧ fBuf ≠ 0#64 ∧ fBuf.toNat + fCap ≤ 2 ^ 64) →
      (ptsToU64 ptr dq (BitVec.ofNat 64 fCap) ∗ ptsToU64 (ptr + 8#64) dq fBuf ∗
        ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 xs.length) ∗ VecDataRest block fBuf dq fCap xs ∗ R) ⊢ Q) :
    P ⊢ Q := by
  refine Entails.trans hperm ?_
  rw [rustVecU8Own_eq_dataRest block ptr dq xs, sepExists_sepConj_left]
  refine sepExists_elim fun fCap => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun fBuf => ?_
  rw [AtomSep.sepConj_assoc]
  exact pure_sepConj_elim_left fun hf => Entails.trans (by sep_perm) (hk fCap fBuf hf)

private theorem bvClz_eq_countLeadingZeros {n : Nat} (v : BitVec n) :
    ProofLib.V4.bvClz v = AsmCore.countLeadingZeros v := by
  suffices ∀ k, ProofLib.V4.bvClz.go v k = AsmCore.countLeadingZeros.loop v k from this n
  intro k; induction k with
  | zero => rfl
  | succ k ih => unfold ProofLib.V4.bvClz.go AsmCore.countLeadingZeros.loop; split <;> [rfl; exact ih]

private theorem hw_varint_plus_one_v5 (v : BitVec 64) :
    (((BitVec.ofNat 64 (ProofLib.V4.bvClz (v ||| 1#64)) ^^^ 63#64) +
        (BitVec.ofNat 64 (ProofLib.V4.bvClz (v ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 + 1#64) =
      BitVec.ofNat 64 (1 + varintLen v) := by
  rw [bvClz_eq_countLeadingZeros]; exact hw_varint_plus_one_vdec v

private theorem hw_bytes_field_len_v5 {n : Nat} (hlt : 1 + varintLen (BitVec.ofNat 64 n) + n < 2 ^ 64) :
    (BitVec.ofNat 64 n +
      ((BitVec.ofNat 64 (ProofLib.V4.bvClz (BitVec.ofNat 64 n ||| 1#64)) ^^^ 63#64) +
        (BitVec.ofNat 64 (ProofLib.V4.bvClz (BitVec.ofNat 64 n ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 + 1#64) =
      BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 n) + n) := by
  rw [bvClz_eq_countLeadingZeros]; exact hw_bytes_field_len_vdec hlt

local macro "v5_push_tag_varint" vecPtr:term "," bufPtr:term "," cap:term ","
    tagB:term "," val:term "," bsCur:term "," hv:term : tactic =>
  `(tactic| (
    have _hc63_v5 : $cap < 2 ^ 63 := ($hv).2.2.1; have _hc64_v5 : $cap < 2 ^ 64 := by omega
    prog_enter
    refine Entails.trans (by sep_rw [vecU8CapOwn_drop_pure (cap := $cap) $bsCur (by omega)]; exact Entails.rfl) ?_
    prog_steps_block; prog_branch; prog_enter; prog_steps_block
    refine Entails.trans (by dsimp only [ProofLib.V4.Val.encodeLE]; sep_rw [vecU8CapOwn_close_byte_u8 $bsCur $tagB $hv (by omega)]; exact Entails.rfl) ?_
    refine Entails.trans (by sep_perm) <|
      wp_call_varint (vecPtr := $vecPtr) (bufPtr := $bufPtr) (cap := $cap) (val := $val) (bs := $bsCur ++ [$tagB])
        rfl (by simp only [List.length_append, List.length_singleton]; omega) fun _ => ?_
    prog_term))

local macro "v5_u32_field" vecPtr:term "," bufPtr:term "," cap:term ","
    tagB:term "," val32:term "," bsCur:term "," hfitU:term "," hv:term "," hk:term : tactic =>
  `(tactic| (
    prog_enter; prog_steps_block; prog_branch
    · rename_i hz0_u; have hz_u : $val32 = 0#32 := by simpa [beq_iff_eq] using hz0_u
      refine Entails.trans ?_ $hk; rw [show $bsCur ++ encodeProto3U32 $tagB $val32 = $bsCur by simp [encodeProto3U32, hz_u]]; sep_perm
    · rename_i hnz0_u; have hnz_u : $val32 ≠ 0#32 := by simpa [beq_iff_eq] using hnz0_u
      have hfit_u_v5 : ($bsCur).length + 1 + (encodeVarint (($val32).zeroExtend 64)).length ≤ $cap := by
        have h0 : ($bsCur).length + (encodeProto3U32 $tagB $val32).length ≤ $cap := $hfitU
        simp only [encodeProto3U32, hnz_u, ↓reduceIte, List.length_append, List.length_singleton] at h0; omega
      v5_push_tag_varint $vecPtr, $bufPtr, $cap, $tagB, (($val32).zeroExtend 64), $bsCur, $hv
      refine Entails.trans ?_ $hk
      rw [show ($bsCur ++ [$tagB]) ++ encodeVarint (($val32).zeroExtend 64) = $bsCur ++ encodeProto3U32 $tagB $val32 by simp [encodeProto3U32, hnz_u, List.append_assoc]]; sep_perm))

local macro "v5_bytes_body" block:term "," dq:term "," vecPtr:term "," bufPtr:term "," cap:term ","
    tagB:term "," xs:term "," bsCur:term "," hnz:term "," hfitB:term "," hv:term ","
    fCap:term "," fBuf:term "," hfLe:term "," hf63:term "," hfBnd:term : tactic =>
  `(tactic| (
    have _hc63_v5 : $cap < 2 ^ 63 := ($hv).2.2.1; have _hc64_v5 : $cap < 2 ^ 64 := by omega
    have hbl_v5 : ($bsCur).length + (1 + varintLen (BitVec.ofNat 64 ($xs).length) + ($xs).length) ≤ $cap := by
      have hfit0 : ($bsCur).length + (encodeProto3Bytes $tagB $xs).length ≤ $cap := $hfitB; have hnz0 : ($xs).length ≠ 0 := $hnz
      rw [SessionEncode1.encodeProto3Bytes_length] at hfit0; simp only [bytesProto3FieldLen, hnz0, ↓reduceIte] at hfit0; omega
    have hfit_v_v5 : ($bsCur).length + 1 + (encodeVarint (BitVec.ofNat 64 ($xs).length)).length ≤ $cap := by rw [SessionEncode1.encodeVarint_length]; omega
    prog_enter; refine Entails.trans (by sep_rw [vecU8CapOwn_drop_pure (cap := $cap) $bsCur (by omega)]; exact Entails.rfl) ?_
    prog_steps_block; prog_branch; prog_enter; prog_steps_block
    refine Entails.trans (by dsimp only [ProofLib.V4.Val.encodeLE]; sep_rw [vecU8CapOwn_close_byte_u8 $bsCur $tagB $hv (by omega)]; exact Entails.rfl) ?_
    refine Entails.trans (by sep_perm) <|
      wp_call_varint (vecPtr := $vecPtr) (bufPtr := $bufPtr) (cap := $cap) (val := BitVec.ofNat 64 ($xs).length)
        (bs := $bsCur ++ [$tagB]) rfl (by simp only [List.length_append, List.length_singleton]; omega) fun _ => ?_
    have hlen_pre_v5 : (($bsCur ++ [$tagB]) ++ encodeVarint (BitVec.ofNat 64 ($xs).length)).length + ($xs).length ≤ $cap := by
      simp only [List.length_append, List.length_singleton, SessionEncode1.encodeVarint_length]; omega
    refine Entails.trans (by sep_rw [vecU8CapOwn_drop_copy (cap := $cap) (n := ($xs).length) (($bsCur ++ [$tagB]) ++ encodeVarint (BitVec.ofNat 64 ($xs).length)) hlen_pre_v5]; exact Entails.rfl) ?_
    prog_steps_block; prog_branch; prog_enter; prog_steps_block
    have hpos_v5 : 1 ≤ ($xs).length := by have hnz0 : ($xs).length ≠ 0 := $hnz; omega
    rw [vecDataRest_of_pos $block $fBuf $dq $fCap $xs hpos_v5 $hfLe]
    have hmc_v5 := memcpy_cap_pure hpos_v5 hlen_pre_v5 $hfLe $hf63 $hfBnd $hv
    refine Entails.trans (by sep_perm) <|
      wp_call_memcpy (dst := $bufPtr + BitVec.ofNat 64 (($bsCur ++ [$tagB]) ++ encodeVarint (BitVec.ofNat 64 ($xs).length)).length)
        (src := $fBuf) (len := BitVec.ofNat 64 ($xs).length) (dq := $dq) (srcBs := $xs) rfl hmc_v5 ?_
    prog_pure_n 3; prog_store; prog_term
    refine Entails.trans (by dsimp only [ProofLib.V4.Val.encodeLE]; sep_rw [← vecDataRest_of_pos $block $fBuf $dq $fCap $xs hpos_v5 $hfLe]; sep_rw [vecU8CapOwn_close_slice (($bsCur ++ [$tagB]) ++ encodeVarint (BitVec.ofNat 64 ($xs).length)) $xs $hv hlen_pre_v5]; exact Entails.rfl) ?_))

local macro "v5_bytes_field" block:term "," dq:term "," vecPtr:term "," bufPtr:term "," cap:term ","
    fieldPtr:term "," tagB:term "," xs:term "," bsCur:term "," hfitB:term "," hv:term "," hk:term : tactic =>
  `(tactic| (
    refine entails_open_vec (block := $block) (ptr := $fieldPtr) (dq := $dq) (xs := $xs) (by sep_perm)
      fun fCap_v fBuf_v ⟨hf24_v, hfLe_v, hf63_v, hfNe_v, hfBnd_v⟩ => ?_
    have hrep_v := rustVec_repack $block $fieldPtr fBuf_v $dq fCap_v $xs ⟨hf24_v, hfLe_v, hf63_v, hfNe_v, hfBnd_v⟩
    try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrep_v ⊢
    prog_enter; prog_steps_block; prog_branch
    · rename_i hz0_v; have hz_v : ($xs).length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hz0_v
      refine Entails.trans ?_ $hk; rw [show $bsCur ++ encodeProto3Bytes $tagB $xs = $bsCur by simp [encodeProto3Bytes, hz_v]]; sep_rw [hrep_v]; sep_perm
    · rename_i hnz0_v; have hnz_v : ($xs).length ≠ 0 := fun hz => by simp [hz] at hnz0_v
      v5_bytes_body $block, $dq, $vecPtr, $bufPtr, $cap, $tagB, $xs, $bsCur, hnz_v, $hfitB, $hv, fCap_v, fBuf_v, hfLe_v, hf63_v, hfBnd_v
      refine Entails.trans ?_ $hk
      rw [show (($bsCur ++ [$tagB]) ++ encodeVarint (BitVec.ofNat 64 ($xs).length)) ++ $xs = $bsCur ++ encodeProto3Bytes $tagB $xs by simp [encodeProto3Bytes, hnz_v, List.append_assoc]]
      sep_rw [hrep_v]; sep_perm))

private theorem optPendingPreKey_some_open (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (dq : Dfrac) (p : ProtoPendingPreKeyData) :
    OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq (some p) ⊢
      ∃ₛ padEnd : List (BitVec 8), ∃ₛ pkW1 : BitVec 32,
        ⌜(selfPtr + 248#64).toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4 ∧ (∀ v, p.preKeyId = some v → pkW1 = v)⌝ ∗
        RustVecU8Own block (selfPtr + 248#64) dq p.baseKey ∗
        ptsToU32 (selfPtr + 272#64) dq (optU32Tag p.preKeyId) ∗ ptsToU32 (selfPtr + 276#64) dq pkW1 ∗
        ptsToU64 (selfPtr + 280#64) dq p.timestamp ∗ ptsToU32 (selfPtr + 288#64) dq p.signedPreKeyId ∗
        ptsTo (selfPtr + 292#64) dq padEnd := by
  dsimp only [OptPendingPreKeyU32Own, OptPendingPreKeyOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine sepExists_elim fun padEnd => pure_sepConj_elim_left fun ⟨hb48, hpe4⟩ => ?_
  cases hpk : p.preKeyId with
  | none =>
    dsimp only [optU32Tag]
    refine Entails.trans (by sep_perm : _ ⊢
      (∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗ ptsToU32 (selfPtr + 272#64) dq 0#32 ∗ ptsTo (selfPtr + 276#64) dq padId) ∗ _) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun padId => ?_
    rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun hpi4 => ?_
    have hw1 : leBytes32 (word32OfBytesLE padId 0) = padId := by
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega)]; exact List.take_of_length_le (by simp [hpi4])
    refine Entails.trans ?_ (sepExists_intro (fun pe => ∃ₛ w, _) padEnd)
    refine Entails.trans ?_ (sepExists_intro _ (word32OfBytesLE padId 0))
    refine pure_sepConj_intro_left ⟨hb48, hpe4, fun _ h => by cases h⟩ ?_; dsimp only [ptsToU32]; rw [hw1]; sep_perm
  | some idVal =>
    dsimp only [optU32Tag]
    refine Entails.trans ?_ (sepExists_intro (fun pe => ∃ₛ w, _) padEnd)
    refine Entails.trans ?_ (sepExists_intro _ idVal)
    exact pure_sepConj_intro_left ⟨hb48, hpe4, fun _ h => Option.some.inj h⟩ (by sep_perm)

private theorem optPendingPreKey_some_close (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (dq : Dfrac) (p : ProtoPendingPreKeyData) (padEnd : List (BitVec 8)) (pkW1 : BitVec 32)
    (hb48 : (selfPtr + 248#64).toNat + 48 ≤ 2 ^ 64) (hpe4 : padEnd.length = 4)
    (hpkInv : ∀ v, p.preKeyId = some v → pkW1 = v) :
    (RustVecU8Own block (selfPtr + 248#64) dq p.baseKey ∗ ptsToU32 (selfPtr + 272#64) dq (optU32Tag p.preKeyId) ∗
     ptsToU32 (selfPtr + 276#64) dq pkW1 ∗ ptsToU64 (selfPtr + 280#64) dq p.timestamp ∗
     ptsToU32 (selfPtr + 288#64) dq p.signedPreKeyId ∗ ptsTo (selfPtr + 292#64) dq padEnd) ⊢
    OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq (some p) := by
  dsimp only [OptPendingPreKeyU32Own, OptPendingPreKeyOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans ?_ (sepExists_intro _ padEnd); refine pure_sepConj_intro_left ⟨hb48, hpe4⟩ ?_
  cases hpk : p.preKeyId with
  | none =>
    dsimp only [optU32Tag]
    have hpackId : (ptsToU32 (selfPtr + 272#64) dq 0#32 ∗ ptsToU32 (selfPtr + 276#64) dq pkW1) ⊢
        (∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗ ptsToU32 (selfPtr + 272#64) dq 0#32 ∗ ptsTo (selfPtr + 276#64) dq padId) := by
      refine Entails.trans ?_ (sepExists_intro _ (leBytes32 pkW1))
      exact pure_sepConj_intro_left rfl Entails.rfl
    sep_rw [hpackId]; sep_perm
  | some idVal => dsimp only [optU32Tag]; obtain rfl := hpkInv idVal hpk; sep_perm

/-! ## 3. Sub-Stage Proofs (`receiverChains`, `pendingPreKey`, `pendingKyberPreKey`, Linear Stages) -/

private abbrev SE4Ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp) :
    MidBlockCtx arm64V4Arch .erased where
  prog := sessionEncodeRawProg
  ext := sessionEncodeRawExt pl
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := sessionEncodeRaw_l2
  ab := ab
  post := post

section Se4
variable {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
  (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
  (selfPtr vecPtr bufPtr : BitVec 64) (cap : Nat)
  (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp)

local notation "SE4" => MidBlockCtx.wpBlk (SE4Ctx onExit pl ab post)

private theorem ss_receiver_chains_loop :
    ∀ (chs : List ProtoChainData) (ch0 : ProtoChainData) (curPtr : BitVec 64) (curBs : List (BitVec 8)) (Frame : SepProp),
      104 * (ch0 :: chs).length < 2 ^ 64 →
      curBs.length + (encodeChainList (ch0 :: chs)).length ≤ cap →
      ((ProtoChainSliceOwn block curPtr dq (ch0 :: chs) ∗
        VecU8CapOwn vecPtr bufPtr cap (curBs ++ encodeChainList (ch0 :: chs)) ∗ Frame) ⊢
        SE4 23 [.int .w64 vecPtr, .int .w64 selfPtr]) →
      (ProtoChainSliceOwn block curPtr dq (ch0 :: chs) ∗ VecU8CapOwn vecPtr bufPtr cap curBs ∗ Frame) ⊢
        SE4 22 [.int .w64 curPtr, .int .w64 vecPtr, .int .w64 selfPtr,
          .int .w64 (BitVec.ofNat 64 (104 * (ch0 :: chs).length))] := by
  intro chs; induction chs with
  | nil =>
    intro ch0 curPtr curBs Frame _ hfit hk
    have hfit0 : curBs.length + (encodeChainField 7#32 ch0).length ≤ cap := by
      simpa [encodeChainList, encodeChainField_7] using hfit
    refine Entails.trans (by dsimp only [ProtoChainSliceOwn]; sep_perm) ?_
    prog_enter; prog_steps_block
    refine wp_call_chain (block := block) (tag := 7#32) (chainPtr := curPtr) (vecPtr := vecPtr)
      (bufPtr := bufPtr) (dq := dq) (ch := ch0) (cap := cap) (bs := curBs) rfl hfit0 fun _ => ?_
    prog_pure_n 5; prog_term
    apply ProofLib.V4.Tactics.wpTerm_condBr_false_erased
      (A := progArch arm64V4Arch .erased sessionEncodeRawProg (sessionEncodeRawExt pl) { tlsBase := 0#64 } (fun o _ => onExit o))
    · rfl
    exact Entails.trans (by dsimp only [ProtoChainSliceOwn, encodeChainList]; rw [List.append_nil, ← encodeChainField_7]; sep_perm) hk
  | cons ch1 rest ih =>
    intro ch0 curPtr curBs Frame hr hfit hk
    have hfit0 : curBs.length + (encodeChainField 7#32 ch0).length ≤ cap := by
      simp only [encodeChainList, List.length_append] at hfit; rw [encodeChainField_7]; omega
    refine Entails.trans (by dsimp only [ProtoChainSliceOwn]; sep_perm) ?_
    prog_enter; prog_steps_block
    refine Entails.trans (by sep_perm) <|
      wp_call_chain (block := block) (tag := 7#32) (chainPtr := curPtr) (vecPtr := vecPtr)
        (bufPtr := bufPtr) (dq := dq) (ch := ch0) (cap := cap) (bs := curBs) rfl hfit0 fun _ => ?_
    prog_steps_block; prog_branch
    rw [List.length_cons, sub_104_mul_succ (k := (ch1 :: rest).length) (by simpa using hr)]
    let nextBs := curBs ++ encodeChainField 7#32 ch0
    have hcat : nextBs ++ encodeChainList (ch1 :: rest) = curBs ++ encodeChainList (ch0 :: ch1 :: rest) := by
      simp [nextBs, encodeChainList, encodeChainField_7, List.append_assoc]
    refine Entails.trans (by dsimp only [ProtoChainSliceOwn, nextBs]; sep_perm) <|
      ih ch1 (curPtr + 104#64) nextBs (ProtoChainOwn block curPtr dq ch0 ∗ Frame)
        (by simp at hr ⊢; omega)
        (by simp only [nextBs, encodeChainList, encodeChainField_7, List.length_append] at hfit ⊢; omega)
        (Entails.trans (by rw [hcat]; dsimp only [ProtoChainSliceOwn]; sep_perm) hk)

private abbrev PpkFlatOwn (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (p : ProtoPendingPreKeyData) (fCap : Nat) (fBuf : BitVec 64) (pkW1 : BitVec 32) (padEnd : List (BitVec 8)) : SepProp :=
  ptsToU64 (selfPtr + 248#64) dq (BitVec.ofNat 64 fCap) ∗ ptsToU64 (selfPtr + 256#64) dq fBuf ∗
  ptsToU64 (selfPtr + 264#64) dq (BitVec.ofNat 64 p.baseKey.length) ∗ VecDataRest block fBuf dq fCap p.baseKey ∗
  ptsToU32 (selfPtr + 272#64) dq (optU32Tag p.preKeyId) ∗ ptsToU32 (selfPtr + 276#64) dq pkW1 ∗
  ptsToU64 (selfPtr + 280#64) dq p.timestamp ∗ ptsToU32 (selfPtr + 288#64) dq p.signedPreKeyId ∗
  ptsTo (selfPtr + 292#64) dq padEnd

private theorem ss_ppk_body_v5 (hv : VecCapFacts vecPtr bufPtr cap) (p : ProtoPendingPreKeyData)
    (fCap : Nat) (fBuf : BitVec 64) (pkW1 : BitVec 32) (padEnd : List (BitVec 8))
    (hfLe : p.baseKey.length ≤ fCap) (hf63 : fCap < 2 ^ 63) (hfBnd : fBuf.toNat + fCap ≤ 2 ^ 64)
    (bs1 outBs : List (BitVec 8))
    (hfit1 : bs1.length + ((encodeProto3Bytes 0x12#8 p.baseKey).length +
      (encodeProto3I32 0x18#8 p.signedPreKeyId).length + (encodeProto3U64 0x20#8 p.timestamp).length) ≤ cap)
    (hout : bs1 ++ encodeProto3Bytes 0x12#8 p.baseKey ++ encodeProto3I32 0x18#8 p.signedPreKeyId ++
      encodeProto3U64 0x20#8 p.timestamp = outBs)
    (Frame : SepProp)
    (hk47 : (PpkFlatOwn block selfPtr dq p fCap fBuf pkW1 padEnd ∗ VecU8CapOwn vecPtr bufPtr cap outBs ∗ Frame) ⊢
      SE4 47 [.int .w64 vecPtr, .int .w64 selfPtr]) :
    (PpkFlatOwn block selfPtr dq p fCap fBuf pkW1 padEnd ∗ VecU8CapOwn vecPtr bufPtr cap bs1 ∗ Frame) ⊢
      SE4 37 [.int .w64 vecPtr, .int .w64 selfPtr, .int .w64 p.timestamp,
        .int .w64 (p.signedPreKeyId.signExtend 64), .int .w64 (BitVec.ofNat 64 p.baseKey.length)] := by
  let bs2 := bs1 ++ encodeProto3Bytes 0x12#8 p.baseKey
  let bs3 := bs2 ++ encodeProto3I32 0x18#8 p.signedPreKeyId
  suffices hk41 : (PpkFlatOwn block selfPtr dq p fCap fBuf pkW1 padEnd ∗ VecU8CapOwn vecPtr bufPtr cap bs2 ∗ Frame) ⊢
      SE4 41 [.int .w64 vecPtr, .int .w64 selfPtr, .int .w64 p.timestamp, .int .w64 (p.signedPreKeyId.signExtend 64)] by
    prog_enter; prog_steps_block; prog_branch
    · rename_i hbk0
      have hz : p.baseKey.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hbk0
      exact Entails.trans (by rw [show bs2 = bs1 by simp [bs2, encodeProto3Bytes, hz]]; sep_perm) hk41
    · rename_i hbk0
      have hnz : p.baseKey.length ≠ 0 := fun hz => by simp [hz] at hbk0
      dsimp only [PpkFlatOwn]
      v5_bytes_body block, dq, vecPtr, bufPtr, cap, 0x12#8, p.baseKey, bs1, hnz, (by omega),
        hv, fCap, fBuf, hfLe, hf63, hfBnd
      exact Entails.trans (by
        rw [show ((bs1 ++ [0x12#8]) ++ encodeVarint (BitVec.ofNat 64 p.baseKey.length)) ++ p.baseKey = bs2 by
          simp [bs2, encodeProto3Bytes, hnz, List.append_assoc]]
        dsimp only [PpkFlatOwn]; sep_perm) hk41
  suffices hk44 : (PpkFlatOwn block selfPtr dq p fCap fBuf pkW1 padEnd ∗ VecU8CapOwn vecPtr bufPtr cap bs3 ∗ Frame) ⊢
      SE4 44 [.int .w64 vecPtr, .int .w64 selfPtr, .int .w64 p.timestamp] by
    prog_enter; prog_steps_block; rw [signExtend_truncate_32]; prog_branch
    · rename_i hspk0
      have hz : p.signedPreKeyId = 0#32 := by simpa [beq_iff_eq] using hspk0
      exact Entails.trans (by rw [show bs3 = bs2 by simp [bs3, encodeProto3I32, hz]]; sep_perm) hk44
    · rename_i hspk0
      have hnz : p.signedPreKeyId ≠ 0#32 := by simpa [beq_iff_eq] using hspk0
      have hbs2_fit : bs2.length + (1 + (encodeVarint (p.signedPreKeyId.signExtend 64)).length) ≤ cap := by
        have hfl : (encodeProto3I32 0x18#8 p.signedPreKeyId).length = 1 + (encodeVarint (p.signedPreKeyId.signExtend 64)).length := by
          simp [encodeProto3I32, hnz]; omega
        simp only [bs2, List.length_append]; omega
      v5_push_tag_varint vecPtr, bufPtr, cap, 0x18#8, (p.signedPreKeyId.signExtend 64), bs2, hv
      exact Entails.trans (by
        rw [show (bs2 ++ [0x18#8]) ++ encodeVarint (p.signedPreKeyId.signExtend 64) = bs3 by
          simp [bs3, encodeProto3I32, hnz, List.append_assoc]]; sep_perm) hk44
  prog_enter; prog_steps_block; prog_branch
  · rename_i hts0
    have hz : p.timestamp = 0#64 := by simpa [beq_iff_eq] using hts0
    refine Entails.trans ?_ hk47
    rw [show bs3 = outBs by rw [← hout]; simp [bs3, bs2, encodeProto3U64, hz]]; sep_perm
  · rename_i hts0
    have hnz : p.timestamp ≠ 0#64 := by simpa [beq_iff_eq] using hts0
    have hbs3_fit : bs3.length + (1 + (encodeVarint p.timestamp).length) ≤ cap := by
      have hfl : (encodeProto3U64 0x20#8 p.timestamp).length = 1 + (encodeVarint p.timestamp).length := by
        simp [encodeProto3U64, hnz]; omega
      simp only [bs3, bs2, List.length_append]; omega
    v5_push_tag_varint vecPtr, bufPtr, cap, 0x20#8, p.timestamp, bs3, hv
    refine Entails.trans ?_ hk47
    rw [show (bs3 ++ [0x20#8]) ++ encodeVarint p.timestamp = outBs by
      rw [← hout]; simp [bs3, bs2, encodeProto3U64, hnz, List.append_assoc]]; sep_perm

private theorem ss_ppk_ts_and_prekey_v5 (hv : VecCapFacts vecPtr bufPtr cap) (p : ProtoPendingPreKeyData)
    (fCap : Nat) (fBuf : BitVec 64) (pkW1 : BitVec 32) (padEnd : List (BitVec 8))
    (hpkInv : ∀ v, p.preKeyId = some v → pkW1 = v)
    (curBs : List (BitVec 8))
    (hppk_fit : curBs.length + (1 + varintLen (BitVec.ofNat 64 (protoPendingPreKeyEncodedLen p)) +
      protoPendingPreKeyEncodedLen p) ≤ cap)
    (Frame : SepProp)
    (hk37 : (PpkFlatOwn block selfPtr dq p fCap fBuf pkW1 padEnd ∗
      VecU8CapOwn vecPtr bufPtr cap ((curBs ++ [0x4a#8] ++ encodeVarint (BitVec.ofNat 64 (encodePendingPreKey p).length)) ++
        encodeOptU32 0x08#8 p.preKeyId) ∗ Frame) ⊢
      SE4 37 [.int .w64 vecPtr, .int .w64 selfPtr, .int .w64 p.timestamp,
        .int .w64 (p.signedPreKeyId.signExtend 64), .int .w64 (BitVec.ofNat 64 p.baseKey.length)]) :
    let bkN := BitVec.ofNat 64 p.baseKey.length
    let bkL := BitVec.ofNat 64 (bytesProto3FieldLen p.baseKey.length)
    let pkL := BitVec.ofNat 64 (optU32FieldLen p.preKeyId)
    let spkL := BitVec.ofNat 64 (i32Proto3FieldLen p.signedPreKeyId)
    let spk64 := p.signedPreKeyId.signExtend 64
    let tag64 := (optU32Tag p.preKeyId).zeroExtend 64
    let P_hdr := PpkFlatOwn block selfPtr dq p fCap fBuf pkW1 padEnd ∗ VecU8CapOwn vecPtr bufPtr cap (curBs ++ [0x4a#8]) ∗ Frame
    (p.timestamp ≠ 0#64 → P_hdr ⊢ SE4 29 [.int .w64 vecPtr, .int .w64 selfPtr, .int .w64 p.timestamp,
      .int .w64 spk64, .int .w64 bkN, .int .w64 pkL, .int .w64 tag64, .int .w64 bkL, .int .w64 spkL]) ∧
    (p.timestamp = 0#64 → P_hdr ⊢ SE4 34 [.int .w64 vecPtr, .int .w64 selfPtr, .int .w64 p.timestamp,
      .int .w64 spk64, .int .w64 bkN, .int .w64 pkL, .int .w64 tag64, .int .w64 bkL, .int .w64 spkL]) := by
  have hc63 := hv.2.2.1; have hc64 : cap < 2 ^ 64 := by omega
  have hppk_len := encodePendingPreKey_length p
  have hppl : protoPendingPreKeyEncodedLen p = optU32FieldLen p.preKeyId + bytesProto3FieldLen p.baseKey.length +
      i32Proto3FieldLen p.signedPreKeyId + u64Proto3FieldLen p.timestamp := rfl
  let bsHdr := curBs ++ [0x4a#8] ++ encodeVarint (BitVec.ofNat 64 (encodePendingPreKey p).length)
  let bs1 := bsHdr ++ encodeOptU32 0x08#8 p.preKeyId
  have hbsHdr_fit : bsHdr.length + protoPendingPreKeyEncodedLen p ≤ cap := by
    simp only [bsHdr, List.length_append, List.length_singleton, SessionEncode1.encodeVarint_length, hppk_len]; omega
  have hfit_vl : (curBs ++ [0x4a#8]).length + (encodeVarint (BitVec.ofNat 64 (encodePendingPreKey p).length)).length ≤ cap := by
    simp only [List.length_append, List.length_singleton, SessionEncode1.encodeVarint_length, hppk_len]; omega
  have hk_after_varint :
      (optU32Tag p.preKeyId ≠ 0#32 →
        (PpkFlatOwn block selfPtr dq p fCap fBuf pkW1 padEnd ∗ VecU8CapOwn vecPtr bufPtr cap bsHdr ∗ Frame) ⊢
        SE4 35 [.int .w64 vecPtr, .int .w64 selfPtr, .int .w64 p.timestamp,
          .int .w64 (p.signedPreKeyId.signExtend 64), .int .w64 (BitVec.ofNat 64 p.baseKey.length)]) ∧
      (optU32Tag p.preKeyId = 0#32 →
        (PpkFlatOwn block selfPtr dq p fCap fBuf pkW1 padEnd ∗ VecU8CapOwn vecPtr bufPtr cap bsHdr ∗ Frame) ⊢
        SE4 37 [.int .w64 vecPtr, .int .w64 selfPtr, .int .w64 p.timestamp,
          .int .w64 (p.signedPreKeyId.signExtend 64), .int .w64 (BitVec.ofNat 64 p.baseKey.length)]) := by
    constructor
    · intro htagNz; cases hpk : p.preKeyId with
      | none => simp [hpk, optU32Tag] at htagNz
      | some id =>
        have hpkEq : pkW1 = id := hpkInv id hpk
        have hfit_id : bsHdr.length + 1 + (encodeVarint (id.zeroExtend 64)).length ≤ cap := by
          have : optU32FieldLen (some id) = 1 + varintLen (id.zeroExtend 64) := rfl
          rw [hpk] at hppl; rw [SessionEncode1.encodeVarint_length]; omega
        dsimp only [PpkFlatOwn]; rw [hpkEq]
        v5_push_tag_varint vecPtr, bufPtr, cap, 0x08#8, (id.zeroExtend 64), bsHdr, hv
        exact Entails.trans (by
          rw [show (bsHdr ++ [0x08#8]) ++ encodeVarint (id.zeroExtend 64) = bs1 by
            simp [bs1, hpk, encodeOptU32, List.append_assoc], ← hpkEq]
          dsimp only [PpkFlatOwn]; sep_perm) hk37
    · intro htagZ; cases hpk : p.preKeyId with
      | some _ => simp [hpk, optU32Tag] at htagZ
      | none =>
        rw [show (curBs ++ [0x4a#8] ++ encodeVarint (BitVec.ofNat 64 (encodePendingPreKey p).length)) ++
            encodeOptU32 0x08#8 p.preKeyId = bsHdr by simp [bsHdr, hpk, encodeOptU32]] at hk37
        exact Entails.trans (by sep_perm) hk37
  constructor
  · intro htsNz
    have htsLen : u64Proto3FieldLen p.timestamp = 1 + varintLen p.timestamp := by simp [u64Proto3FieldLen, htsNz]
    prog_enter; prog_steps_block
    rw [hw_varint_plus_one_v5, bv_ofNat_add (by omega), bv_ofNat_add (by omega), bv_ofNat_add (by omega),
      show BitVec.ofNat 64 ((bytesProto3FieldLen p.baseKey.length + optU32FieldLen p.preKeyId) +
          (i32Proto3FieldLen p.signedPreKeyId + (1 + varintLen p.timestamp))) =
          BitVec.ofNat 64 (encodePendingPreKey p).length by rw [hppk_len]; congr 1; omega]
    refine Entails.trans (by sep_perm) <|
      wp_call_varint (vecPtr := vecPtr) (bufPtr := bufPtr) (cap := cap)
        (val := BitVec.ofNat 64 (encodePendingPreKey p).length) (bs := curBs ++ [0x4a#8]) rfl hfit_vl fun _ => ?_
    prog_steps_block; prog_branch
    · rename_i htagBr
      exact Entails.trans (by dsimp only [bsHdr]; sep_perm) (hk_after_varint.1 (by simpa [bne_iff_ne] using htagBr))
    · rename_i htagBr
      prog_enter; prog_term
      exact Entails.trans (by dsimp only [bsHdr]; sep_perm) (hk_after_varint.2 (by simpa [bne_iff_ne] using htagBr))
  · intro htsZ
    have htsLen : u64Proto3FieldLen p.timestamp = 0 := by simp [u64Proto3FieldLen, htsZ]
    prog_enter; prog_steps_block
    rw [bv_ofNat_add (by omega), bv_ofNat_add (by omega),
      show BitVec.ofNat 64 ((bytesProto3FieldLen p.baseKey.length + optU32FieldLen p.preKeyId) +
          i32Proto3FieldLen p.signedPreKeyId) = BitVec.ofNat 64 (encodePendingPreKey p).length by rw [hppk_len]; congr 1; omega]
    refine Entails.trans (by sep_perm) <|
      wp_call_varint (vecPtr := vecPtr) (bufPtr := bufPtr) (cap := cap)
        (val := BitVec.ofNat 64 (encodePendingPreKey p).length) (bs := curBs ++ [0x4a#8]) rfl hfit_vl fun _ => ?_
    prog_steps_block; prog_branch
    · rename_i htagBr
      exact Entails.trans (by dsimp only [bsHdr]; sep_perm) (hk_after_varint.2 (by simpa [beq_iff_eq] using htagBr))
    · rename_i htagBr
      exact Entails.trans (by dsimp only [bsHdr]; sep_perm) (hk_after_varint.1 (by simpa [beq_iff_eq] using htagBr))

set_option maxHeartbeats 300000 in
private theorem ss_pending_prekey_v5 (hv : VecCapFacts vecPtr bufPtr cap)
    (optPpk : Option ProtoPendingPreKeyData) (curBs : List (BitVec 8)) (remBytes : Nat)
    (hfit : curBs.length + ((encodeOptPendingPreKey optPpk).length + remBytes) ≤ cap) (Frame : SepProp)
    (hk : (OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq optPpk ∗
      VecU8CapOwn vecPtr bufPtr cap (curBs ++ encodeOptPendingPreKey optPpk) ∗ Frame) ⊢
      SE4 47 [.int .w64 vecPtr, .int .w64 selfPtr]) :
    (OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq optPpk ∗ VecU8CapOwn vecPtr bufPtr cap curBs ∗ Frame) ⊢
      SE4 23 [.int .w64 vecPtr, .int .w64 selfPtr] := by
  have hc63 := hv.2.2.1; have hc64 : cap < 2 ^ 64 := by omega
  cases optPpk with
  | none =>
    dsimp only [OptPendingPreKeyU32Own, OptPendingPreKeyOwn]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun tail => ?_
    rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hb48, ht40⟩ => ?_
    dsimp only [vecNoneNicheWord]
    prog_enter; prog_steps_block; prog_branch
    refine Entails.trans ?_ hk
    dsimp only [encodeOptPendingPreKey, OptPendingPreKeyU32Own, OptPendingPreKeyOwn, vecNoneNicheWord]; rw [List.append_nil]
    refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepExists_intro _ tail))
    refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left ⟨hb48, ht40⟩ Entails.rfl))
    sep_perm
  | some p =>
    refine Entails.trans (AtomSep.sepConj_mono_left _ (optPendingPreKey_some_open block selfPtr dq p)) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun padEnd => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun pkW1 => ?_
    rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hb48, hpe4, hpkInv⟩ => ?_
    refine entails_open_vec (block := block) (ptr := selfPtr + 248#64) (dq := dq) (xs := p.baseKey)
      (by sep_perm) fun fCap fBuf ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hpackPpk : PpkFlatOwn block selfPtr dq p fCap fBuf pkW1 padEnd ⊢
        OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq (some p) := by
      dsimp only [PpkFlatOwn]
      have hvec := rustVec_repack block (selfPtr + 248#64) fBuf dq fCap p.baseKey ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hvec; sep_rw [hvec]
      exact Entails.trans (by sep_perm) (optPendingPreKey_some_close block selfPtr dq p padEnd pkW1 hb48 hpe4 hpkInv)
    have hppk_len := encodePendingPreKey_length p
    have hppl : protoPendingPreKeyEncodedLen p = optU32FieldLen p.preKeyId + bytesProto3FieldLen p.baseKey.length +
        i32Proto3FieldLen p.signedPreKeyId + u64Proto3FieldLen p.timestamp := rfl
    have hppk_fit : curBs.length + (1 + varintLen (BitVec.ofNat 64 (protoPendingPreKeyEncodedLen p)) +
        protoPendingPreKeyEncodedLen p) ≤ cap := by
      rw [encodeOptPendingPreKey, encodeDelimited, List.length_append, List.length_append,
        List.length_singleton, SessionEncode1.encodeVarint_length, hppk_len] at hfit; omega
    let bsHdr := curBs ++ [0x4a#8] ++ encodeVarint (BitVec.ofNat 64 (encodePendingPreKey p).length)
    let bs1 := bsHdr ++ encodeOptU32 0x08#8 p.preKeyId
    have hk37 : (PpkFlatOwn block selfPtr dq p fCap fBuf pkW1 padEnd ∗ VecU8CapOwn vecPtr bufPtr cap bs1 ∗ Frame) ⊢
        SE4 37 [.int .w64 vecPtr, .int .w64 selfPtr, .int .w64 p.timestamp,
          .int .w64 (p.signedPreKeyId.signExtend 64), .int .w64 (BitVec.ofNat 64 p.baseKey.length)] := by
      refine ss_ppk_body_v5 pl block dq selfPtr vecPtr bufPtr cap ab post hv p fCap fBuf pkW1 padEnd
        hfLe hf63 hfBnd bs1 (curBs ++ encodeOptPendingPreKey (some p)) ?_ ?_ Frame ?_
      · simp only [bs1, bsHdr, List.length_append, List.length_singleton, SessionEncode1.encodeVarint_length,
          SessionEncode1.encodeOptU32_length, SessionEncode1.encodeProto3Bytes_length,
          SessionEncode1.encodeProto3I32_length, SessionEncode1.encodeProto3U64_length, hppk_len]; omega
      · simp [bs1, bsHdr, encodeOptPendingPreKey, encodeDelimited, encodePendingPreKey, List.append_assoc]
      · refine Entails.trans ?_ hk; sep_rw [hpackPpk]; sep_perm
    have hk_ts := ss_ppk_ts_and_prekey_v5 pl block dq selfPtr vecPtr bufPtr cap ab post hv p fCap fBuf pkW1 padEnd
      hpkInv curBs hppk_fit Frame hk37
    let bkN := BitVec.ofNat 64 p.baseKey.length
    let bkL := BitVec.ofNat 64 (bytesProto3FieldLen p.baseKey.length)
    let pkL := BitVec.ofNat 64 (optU32FieldLen p.preKeyId)
    let spkL := BitVec.ofNat 64 (i32Proto3FieldLen p.signedPreKeyId)
    let spk64 := p.signedPreKeyId.signExtend 64
    let tag64 := (optU32Tag p.preKeyId).zeroExtend 64
    let P_hdr := PpkFlatOwn block selfPtr dq p fCap fBuf pkW1 padEnd ∗ VecU8CapOwn vecPtr bufPtr cap (curBs ++ [0x4a#8]) ∗ Frame
    have hk_spk :
        (p.signedPreKeyId ≠ 0#32 → P_hdr ⊢ SE4 28 [.int .w64 vecPtr, .int .w64 selfPtr, .int .w64 spk64, .int .w64 bkN, .int .w64 pkL, .int .w64 tag64, .int .w64 bkL]) ∧
        (p.signedPreKeyId = 0#32 → P_hdr ⊢ SE4 33 [.int .w64 vecPtr, .int .w64 selfPtr, .int .w64 spk64, .int .w64 bkN, .int .w64 pkL, .int .w64 tag64, .int .w64 bkL]) := by
      constructor
      · intro hspkNz; dsimp only [P_hdr, PpkFlatOwn]; prog_enter; prog_steps_block
        rw [hw_varint_plus_one_v5, ← show i32Proto3FieldLen p.signedPreKeyId = 1 + varintLen spk64 by simp [i32Proto3FieldLen, hspkNz, spk64]]; prog_branch
        · rename_i htsBr; exact Entails.trans (by dsimp only [P_hdr, PpkFlatOwn]; sep_perm) (hk_ts.2 (by simpa [beq_iff_eq] using htsBr))
        · rename_i htsBr; exact Entails.trans (by dsimp only [P_hdr, PpkFlatOwn]; sep_perm) (hk_ts.1 (by simpa [beq_iff_eq] using htsBr))
      · intro hspkZ; dsimp only [P_hdr, PpkFlatOwn]; prog_enter; prog_steps_block; prog_branch
        · rename_i htsBr; have h1 := hk_ts.1 (by simpa [bne_iff_ne] using htsBr)
          rw [show BitVec.ofNat 64 (i32Proto3FieldLen p.signedPreKeyId) = 0#64 by simp [i32Proto3FieldLen, hspkZ]] at h1
          exact Entails.trans (by dsimp only [P_hdr, PpkFlatOwn]; sep_perm) h1
        · rename_i htsBr; have h2 := hk_ts.2 (by simpa [bne_iff_ne] using htsBr)
          rw [show BitVec.ofNat 64 (i32Proto3FieldLen p.signedPreKeyId) = 0#64 by simp [i32Proto3FieldLen, hspkZ]] at h2
          exact Entails.trans (by dsimp only [P_hdr, PpkFlatOwn]; sep_perm) h2
    have hk_bk :
        (p.baseKey.length ≠ 0 → P_hdr ⊢ SE4 27 [.int .w64 vecPtr, .int .w64 selfPtr, .int .w64 bkN, .int .w64 pkL, .int .w64 tag64]) ∧
        (p.baseKey.length = 0 → P_hdr ⊢ SE4 32 [.int .w64 vecPtr, .int .w64 selfPtr, .int .w64 bkN, .int .w64 pkL, .int .w64 tag64]) := by
      constructor
      · intro hbkNz
        have hbkLt : 1 + varintLen bkN + p.baseKey.length < 2 ^ 64 := by simpa [bytesProto3FieldLen, hbkNz, bkN] using (by omega : bytesProto3FieldLen p.baseKey.length < 2 ^ 64)
        dsimp only [P_hdr, PpkFlatOwn]; prog_enter; prog_steps_block
        rw [hw_bytes_field_len_v5 hbkLt, show BitVec.ofNat 64 (1 + varintLen bkN + p.baseKey.length) = bkL by simp [bkL, bkN, bytesProto3FieldLen, hbkNz]]; prog_branch
        · rename_i hspkBr; exact Entails.trans (by dsimp only [P_hdr, PpkFlatOwn]; sep_perm) (hk_spk.2 (by simpa [beq_iff_eq] using hspkBr))
        · rename_i hspkBr; exact Entails.trans (by dsimp only [P_hdr, PpkFlatOwn]; sep_perm) (hk_spk.1 (by simpa [beq_iff_eq] using hspkBr))
      · intro hbkZ; dsimp only [P_hdr, PpkFlatOwn]; prog_enter; prog_steps_block; prog_branch
        · rename_i hspkBr; have h1 := hk_spk.1 (by simpa [bne_iff_ne] using hspkBr)
          rw [show bkL = 0#64 by simp [bkL, bytesProto3FieldLen, hbkZ]] at h1; exact Entails.trans (by dsimp only [P_hdr, PpkFlatOwn]; sep_perm) h1
        · rename_i hspkBr; have h2 := hk_spk.2 (by simpa [bne_iff_ne] using hspkBr)
          rw [show bkL = 0#64 by simp [bkL, bytesProto3FieldLen, hbkZ]] at h2; exact Entails.trans (by dsimp only [P_hdr, PpkFlatOwn]; sep_perm) h2
    prog_enter; prog_steps_block; prog_branch; prog_enter
    refine Entails.trans (by sep_rw [vecU8CapOwn_drop_pure (cap := cap) curBs (by omega)]; exact Entails.rfl) ?_
    prog_steps_block; prog_branch; prog_enter; prog_steps_block
    refine Entails.trans (by dsimp only [ProofLib.V4.Val.encodeLE]; sep_rw [vecU8CapOwn_close_byte_u8 curBs 0x4a#8 hv (by omega)]; exact Entails.rfl) ?_
    prog_branch
    · rename_i htag1; cases hpk : p.preKeyId with
      | some _ => exfalso; simp [hpk, optU32Tag] at htag1
      | none =>
        dsimp only [pkL, tag64] at hk_bk; rw [hpk] at hk_bk; prog_enter; prog_steps_block; prog_branch
        · rename_i hbkBr; have h1 := hk_bk.1 ((ofNat64_ne_zero_iff (by omega)).mp hbkBr)
          rw [show BitVec.ofNat 64 (optU32FieldLen none) = 0#64 by rfl] at h1; exact Entails.trans (by dsimp only [P_hdr, PpkFlatOwn]; rw [hpk]; sep_perm) h1
        · rename_i hbkBr; have h2 := hk_bk.2 (by by_contra hne; exact hbkBr ((ofNat64_ne_zero_iff (by omega)).mpr hne))
          rw [show BitVec.ofNat 64 (optU32FieldLen none) = 0#64 by rfl] at h2; exact Entails.trans (by dsimp only [P_hdr, PpkFlatOwn]; rw [hpk]; sep_perm) h2
    · rename_i htag1; cases hpk : p.preKeyId with
      | none => exfalso; simp [hpk, optU32Tag] at htag1
      | some id =>
        have hpkEq : pkW1 = id := hpkInv id hpk; dsimp only [pkL, tag64] at hk_bk; rw [hpk] at hk_bk; prog_enter; prog_steps_block
        rw [hpkEq, hw_varint_plus_one_v5, show BitVec.ofNat 64 (1 + varintLen (id.zeroExtend 64)) = BitVec.ofNat 64 (optU32FieldLen (some id)) by rfl]; prog_branch
        · rename_i hbkBr; exact Entails.trans (by dsimp only [P_hdr, PpkFlatOwn]; rw [hpk, ← hpkEq]; sep_perm) (hk_bk.2 ((ofNat64_eq_zero_iff (by omega)).mp hbkBr))
        · rename_i hbkBr; exact Entails.trans (by dsimp only [P_hdr, PpkFlatOwn]; rw [hpk, ← hpkEq]; sep_perm) (hk_bk.1 (fun hz => by simp [hz] at hbkBr))

private theorem ss_pending_kyber_v5 (hv : VecCapFacts vecPtr bufPtr cap)
    (optPkb : Option ProtoPendingKyberData) (curBs : List (BitVec 8)) (remBytes : Nat)
    (hfit : curBs.length + ((encodeOptPendingKyber optPkb).length + remBytes) ≤ cap) (Frame : SepProp) (r0 : BitVec 64)
    (hk : ∀ r0' : BitVec 64,
      (OptPendingKyberOwn block (selfPtr + 0x128#64) dq optPkb ∗
       VecU8CapOwn vecPtr bufPtr cap (curBs ++ encodeOptPendingKyber optPkb) ∗ Frame) ⊢
      SE4 71 [.int .w64 r0', .int .w64 vecPtr, .int .w64 selfPtr]) :
    (OptPendingKyberOwn block (selfPtr + 0x128#64) dq optPkb ∗ VecU8CapOwn vecPtr bufPtr cap curBs ∗ Frame) ⊢
      SE4 57 [.int .w64 r0, .int .w64 vecPtr, .int .w64 selfPtr] := by
  have hc63 := hv.2.2.1; have hc64 : cap < 2 ^ 64 := by omega
  cases optPkb with
  | none =>
    dsimp only [OptPendingKyberOwn]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun tail => ?_
    rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hb32, ht24⟩ => ?_
    dsimp only [vecNoneNicheWord]
    prog_enter; prog_steps_block; prog_branch
    refine Entails.trans ?_ (hk _)
    dsimp only [encodeOptPendingKyber, OptPendingKyberOwn, vecNoneNicheWord]; rw [List.append_nil]
    refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepExists_intro _ tail))
    refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left ⟨hb32, ht24⟩ Entails.rfl))
    sep_perm
  | some p =>
    dsimp only [OptPendingKyberOwn]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun pkbPad => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hb32, hpad4⟩ => ?_
    refine entails_open_vec (block := block) (ptr := selfPtr + 296#64) (dq := dq) (xs := p.ciphertext)
      (by sep_perm) fun fCap fBuf ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    let PkbFlat : SepProp :=
      ptsToU64 (selfPtr + 296#64) dq (BitVec.ofNat 64 fCap) ∗ ptsToU64 (selfPtr + 304#64) dq fBuf ∗
      ptsToU64 (selfPtr + 312#64) dq (BitVec.ofNat 64 p.ciphertext.length) ∗ VecDataRest block fBuf dq fCap p.ciphertext ∗
      ptsToU32 (selfPtr + 320#64) dq p.preKeyId ∗ ptsTo (selfPtr + 324#64) dq pkbPad
    have hpackPkb : PkbFlat ⊢ OptPendingKyberOwn block (selfPtr + 0x128#64) dq (some p) := by
      dsimp only [PkbFlat, OptPendingKyberOwn]; refine Entails.trans ?_ (sepExists_intro _ pkbPad)
      refine pure_sepConj_intro_left ⟨hb32, hpad4⟩ ?_
      have hvec := rustVec_repack block (selfPtr + 296#64) fBuf dq fCap p.ciphertext ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hvec ⊢; sep_rw [hvec]; sep_perm
    have hpkb_fit : curBs.length + (1 + varintLen (BitVec.ofNat 64 (encodePendingKyber p).length) +
        (encodePendingKyber p).length) ≤ cap := by
      simp only [encodeOptPendingKyber, encodeDelimited, List.length_append, List.length_singleton,
        SessionEncode1.encodeVarint_length] at hfit; omega
    have hpkb_len : (encodePendingKyber p).length = u32Proto3FieldLen p.preKeyId + bytesProto3FieldLen p.ciphertext.length := by
      simp [encodePendingKyber, SessionEncode1.encodeProto3U32_length, SessionEncode1.encodeProto3Bytes_length]
    let bsHdr := curBs ++ [0x72#8] ++ encodeVarint (BitVec.ofNat 64 (encodePendingKyber p).length)
    let bs1 := bsHdr ++ encodeProto3U32 0x08#8 p.preKeyId
    have hbsHdr_fit : bsHdr.length + (encodePendingKyber p).length ≤ cap := by
      simp only [bsHdr, List.length_append, List.length_singleton, SessionEncode1.encodeVarint_length]; omega
    have hfit_vl : (curBs ++ [0x72#8]).length + (encodeVarint (BitVec.ofNat 64 (encodePendingKyber p).length)).length ≤ cap := by
      simp only [List.length_append, List.length_singleton, SessionEncode1.encodeVarint_length]; omega
    suffices hk67 : ∀ r0' : BitVec 64,
        (PkbFlat ∗ VecU8CapOwn vecPtr bufPtr cap bs1 ∗ Frame) ⊢
        SE4 67 [.int .w64 r0', .int .w64 vecPtr, .int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 p.ciphertext.length)] by
      have hk65 : p.preKeyId ≠ 0#32 →
          (PkbFlat ∗ VecU8CapOwn vecPtr bufPtr cap bsHdr ∗ Frame) ⊢
          SE4 65 [.int .w64 vecPtr, .int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 p.ciphertext.length),
            .int .w64 (p.preKeyId.zeroExtend 64)] := by
        intro hnz_i
        have hfit_i : bsHdr.length + 1 + (encodeVarint (p.preKeyId.zeroExtend 64)).length ≤ cap := by
          have : u32Proto3FieldLen p.preKeyId = 1 + varintLen (p.preKeyId.zeroExtend 64) := by simp [u32Proto3FieldLen, hnz_i]
          rw [SessionEncode1.encodeVarint_length]; omega
        v5_push_tag_varint vecPtr, bufPtr, cap, 0x08#8, (p.preKeyId.zeroExtend 64), bsHdr, hv
        refine Entails.trans ?_ (hk67 _)
        rw [show (bsHdr ++ [0x08#8]) ++ encodeVarint (p.preKeyId.zeroExtend 64) = bs1 by
          simp [bs1, encodeProto3U32, hnz_i, List.append_assoc]]; sep_perm
      have hk_after_len :
          (p.ciphertext.length ≠ 0 →
            (PkbFlat ∗ VecU8CapOwn vecPtr bufPtr cap (curBs ++ [0x72#8]) ∗ Frame) ⊢
            SE4 61 [.int .w64 vecPtr, .int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 p.ciphertext.length),
              .int .w64 (p.preKeyId.zeroExtend 64), .int .w64 (BitVec.ofNat 64 (u32Proto3FieldLen p.preKeyId))]) ∧
          (p.ciphertext.length = 0 →
            (PkbFlat ∗ VecU8CapOwn vecPtr bufPtr cap (curBs ++ [0x72#8]) ∗ Frame) ⊢
            SE4 64 [.int .w64 vecPtr, .int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 p.ciphertext.length),
              .int .w64 (p.preKeyId.zeroExtend 64), .int .w64 (BitVec.ofNat 64 (u32Proto3FieldLen p.preKeyId))]) := by
        constructor
        · intro hnz_k
          have hbl_eq : bytesProto3FieldLen p.ciphertext.length =
              1 + varintLen (BitVec.ofNat 64 p.ciphertext.length) + p.ciphertext.length := by
            simp [bytesProto3FieldLen, hnz_k]
          have hbl : 1 + varintLen (BitVec.ofNat 64 p.ciphertext.length) + p.ciphertext.length < 2 ^ 64 := by omega
          prog_enter; prog_steps_block
          rw [hw_bytes_field_len_v5 hbl, bv_ofNat_add (by omega),
            show BitVec.ofNat 64 ((1 + varintLen (BitVec.ofNat 64 p.ciphertext.length) + p.ciphertext.length) + u32Proto3FieldLen p.preKeyId) =
                BitVec.ofNat 64 (encodePendingKyber p).length by
              rw [hpkb_len, hbl_eq]; congr 1; omega]
          refine Entails.trans (by sep_perm) <|
            wp_call_varint (vecPtr := vecPtr) (bufPtr := bufPtr) (cap := cap)
              (val := BitVec.ofNat 64 (encodePendingKyber p).length) (bs := curBs ++ [0x72#8]) rfl hfit_vl fun _ => ?_
          prog_steps_block; prog_branch
          · rename_i hne_i
            exact Entails.trans (by dsimp only [bsHdr]; sep_perm) (hk65 (by simpa [bne_iff_ne] using hne_i))
          · rename_i heq_i
            have hz_i : p.preKeyId = 0#32 := by simpa [bne_iff_ne] using heq_i
            prog_enter; prog_term
            refine Entails.trans ?_ (hk67 _)
            rw [show bs1 = bsHdr by simp [bs1, encodeProto3U32, hz_i]]; dsimp only [bsHdr]; sep_perm
        · intro hz_k
          prog_enter; prog_steps_block
          rw [show BitVec.ofNat 64 (u32Proto3FieldLen p.preKeyId) = BitVec.ofNat 64 (encodePendingKyber p).length by
            rw [hpkb_len, hz_k]; simp [bytesProto3FieldLen]]
          refine Entails.trans (by sep_perm) <|
            wp_call_varint (vecPtr := vecPtr) (bufPtr := bufPtr) (cap := cap)
              (val := BitVec.ofNat 64 (encodePendingKyber p).length) (bs := curBs ++ [0x72#8]) rfl hfit_vl fun _ => ?_
          prog_steps_block; prog_branch
          · rename_i heq_i
            have hz_i : p.preKeyId = 0#32 := by simpa [beq_iff_eq] using heq_i
            refine Entails.trans ?_ (hk67 _)
            rw [show bs1 = bsHdr by simp [bs1, encodeProto3U32, hz_i]]; dsimp only [bsHdr]; sep_perm
          · rename_i hne_i
            exact Entails.trans (by dsimp only [bsHdr]; sep_perm) (hk65 (by simpa [beq_iff_eq] using hne_i))
      prog_enter; prog_steps_block; prog_branch
      prog_enter
      refine Entails.trans (by sep_rw [vecU8CapOwn_drop_pure (cap := cap) curBs (by omega)]; exact Entails.rfl) ?_
      prog_steps_block; prog_branch
      prog_enter; prog_steps_block
      refine Entails.trans (by dsimp only [ProofLib.V4.Val.encodeLE]; sep_rw [vecU8CapOwn_close_byte_u8 curBs 0x72#8 hv (by omega)]; exact Entails.rfl) ?_
      prog_branch
      · rename_i hz_i
        have hiz : p.preKeyId = 0#32 := by simpa [beq_iff_eq] using hz_i
        have hu0 : BitVec.ofNat 64 (u32Proto3FieldLen p.preKeyId) = 0#64 := by simp [u32Proto3FieldLen, hiz]
        rw [hu0] at hk_after_len
        prog_enter; prog_steps_block; prog_branch
        · rename_i hnz_k
          exact Entails.trans (by dsimp only [PkbFlat]; sep_perm) (hk_after_len.1 ((ofNat64_ne_zero_iff (by omega)).mp hnz_k))
        · rename_i hz_k
          exact Entails.trans (by dsimp only [PkbFlat]; sep_perm)
            (hk_after_len.2 (by by_contra hne; exact hz_k ((ofNat64_ne_zero_iff (by omega)).mpr hne)))
      · rename_i hnz_i
        have hinz : p.preKeyId ≠ 0#32 := by simpa [beq_iff_eq] using hnz_i
        prog_enter; prog_steps_block
        rw [hw_varint_plus_one_v5, show BitVec.ofNat 64 (1 + varintLen (p.preKeyId.zeroExtend 64)) =
          BitVec.ofNat 64 (u32Proto3FieldLen p.preKeyId) by simp [u32Proto3FieldLen, hinz]]
        prog_branch
        · rename_i hz_k
          exact Entails.trans (by dsimp only [PkbFlat]; sep_perm) (hk_after_len.2 ((ofNat64_eq_zero_iff (by omega)).mp hz_k))
        · rename_i hnz_k
          exact Entails.trans (by dsimp only [PkbFlat]; sep_perm) (hk_after_len.1 (fun hz => by simp [hz] at hnz_k))
    intro _
    have hbs1_fit : bs1.length + (encodeProto3Bytes 0x12#8 p.ciphertext).length ≤ cap := by
      simp only [bs1, bsHdr, List.length_append, List.length_singleton, SessionEncode1.encodeVarint_length,
        SessionEncode1.encodeProto3U32_length, SessionEncode1.encodeProto3Bytes_length]; omega
    have hout : bs1 ++ encodeProto3Bytes 0x12#8 p.ciphertext = curBs ++ encodeOptPendingKyber (some p) := by
      simp [bs1, bsHdr, encodeDelimited, encodePendingKyber, encodeOptPendingKyber, List.append_assoc]
    prog_enter; prog_steps_block; prog_branch
    · rename_i hz_k
      have hz : p.ciphertext.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hz_k
      refine Entails.trans ?_ (hk _)
      rw [show bs1 = curBs ++ encodeOptPendingKyber (some p) by rw [← hout]; simp [encodeProto3Bytes, hz]]
      sep_rw [hpackPkb]; sep_perm
    · rename_i hnz_k
      have hnz : p.ciphertext.length ≠ 0 := fun hz => by simp [hz] at hnz_k
      dsimp only [PkbFlat]
      v5_bytes_body block, dq, vecPtr, bufPtr, cap, 0x12#8, p.ciphertext, bs1, hnz, hbs1_fit, hv,
        fCap, fBuf, hfLe, hf63, hfBnd
      refine Entails.trans ?_ (hk _)
      rw [show ((bs1 ++ [0x12#8]) ++ encodeVarint (BitVec.ofNat 64 p.ciphertext.length)) ++ p.ciphertext =
        curBs ++ encodeOptPendingKyber (some p) by rw [← hout]; simp [encodeProto3Bytes, hnz, List.append_assoc]]
      dsimp only [PkbFlat] at hpackPkb; sep_rw [hpackPkb]; sep_perm

private abbrev SSCoreOwn (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block selfPtr dq sd.localIdentityPublic ∗
  RustVecU8Own block (selfPtr + 0x18#64) dq sd.remoteIdentityPublic ∗
  RustVecU8Own block (selfPtr + 0x30#64) dq sd.rootKey ∗
  VecProtoChainOwn block (selfPtr + 0x48#64) dq sd.receiverChains ∗
  RustVecU8Own block (selfPtr + 0x60#64) dq sd.aliceBaseKey ∗
  RustVecU8Own block (selfPtr + 0x78#64) dq sd.pqRatchetState ∗
  OptProtoChainOwn block (selfPtr + 0x90#64) dq sd.senderChain ∗
  ptsToU32 (selfPtr + 0x148#64) dq sd.sessionVersion ∗ ptsToU32 (selfPtr + 0x14c#64) dq sd.previousCounter ∗
  ptsToU32 (selfPtr + 0x150#64) dq sd.remoteRegistrationId ∗ ptsToU32 (selfPtr + 0x154#64) dq sd.localRegistrationId

private abbrev SSFieldsOwn (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) : SepProp :=
  SSCoreOwn block selfPtr dq sd ∗
  OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq sd.pendingPreKey ∗
  OptPendingKyberOwn block (selfPtr + 0x128#64) dq sd.pendingKyberPreKey

private theorem ss_stage1_v5 (hv : VecCapFacts vecPtr bufPtr cap) (sd : ProtoSessionData) (bs : List (BitVec 8))
    (hfit : bs.length + ((encodeProto3U32 0x08#8 sd.sessionVersion).length + (encodeProto3Bytes 0x12#8 sd.localIdentityPublic).length) ≤ cap)
    (hk7 : (SSFieldsOwn block selfPtr dq sd ∗ VecU8CapOwn vecPtr bufPtr cap ((bs ++ encodeProto3U32 0x08#8 sd.sessionVersion) ++ encodeProto3Bytes 0x12#8 sd.localIdentityPublic)) ⊢
      SE4 7 [.int .w64 vecPtr, .int .w64 selfPtr]) :
    (SSFieldsOwn block selfPtr dq sd ∗ VecU8CapOwn vecPtr bufPtr cap bs) ⊢ SE4 0 [.int .w64 selfPtr, .int .w64 vecPtr] := by
  let b1 := bs ++ encodeProto3U32 0x08#8 sd.sessionVersion
  suffices hk3 : (SSFieldsOwn block selfPtr dq sd ∗ VecU8CapOwn vecPtr bufPtr cap b1) ⊢ SE4 3 [.int .w64 vecPtr, .int .w64 selfPtr] by
    dsimp only [SSFieldsOwn, SSCoreOwn, b1] at hk3 ⊢; v5_u32_field vecPtr, bufPtr, cap, 0x08#8, sd.sessionVersion, bs, (by omega), hv, hk3
  dsimp only [SSFieldsOwn, SSCoreOwn] at hk7 ⊢
  v5_bytes_field block, dq, vecPtr, bufPtr, cap, selfPtr, 0x12#8, sd.localIdentityPublic, b1, (by simp only [b1, List.length_append]; omega), hv, hk7

private theorem ss_stage2_v5 (hv : VecCapFacts vecPtr bufPtr cap) (sd : ProtoSessionData) (b2 : List (BitVec 8))
    (hfit : b2.length + ((encodeProto3Bytes 0x1a#8 sd.remoteIdentityPublic).length + (encodeProto3Bytes 0x22#8 sd.rootKey).length) ≤ cap)
    (hk15 : (SSFieldsOwn block selfPtr dq sd ∗ VecU8CapOwn vecPtr bufPtr cap ((b2 ++ encodeProto3Bytes 0x1a#8 sd.remoteIdentityPublic) ++ encodeProto3Bytes 0x22#8 sd.rootKey)) ⊢
      SE4 15 [.int .w64 vecPtr, .int .w64 selfPtr]) :
    (SSFieldsOwn block selfPtr dq sd ∗ VecU8CapOwn vecPtr bufPtr cap b2) ⊢ SE4 7 [.int .w64 vecPtr, .int .w64 selfPtr] := by
  let b3 := b2 ++ encodeProto3Bytes 0x1a#8 sd.remoteIdentityPublic
  suffices hk11 : (SSFieldsOwn block selfPtr dq sd ∗ VecU8CapOwn vecPtr bufPtr cap b3) ⊢ SE4 11 [.int .w64 vecPtr, .int .w64 selfPtr] by
    dsimp only [SSFieldsOwn, SSCoreOwn, b3] at hk11 ⊢
    v5_bytes_field block, dq, vecPtr, bufPtr, cap, (selfPtr + 0x18#64), 0x1a#8, sd.remoteIdentityPublic, b2, (by omega), hv, hk11
  dsimp only [SSFieldsOwn, SSCoreOwn] at hk15 ⊢
  v5_bytes_field block, dq, vecPtr, bufPtr, cap, (selfPtr + 0x30#64), 0x22#8, sd.rootKey, b3, (by simp only [b3, List.length_append]; omega), hv, hk15

private theorem ss_stage3_v5 (hv : VecCapFacts vecPtr bufPtr cap) (sd : ProtoSessionData) (b4 : List (BitVec 8))
    (hfit : b4.length + ((encodeProto3U32 0x28#8 sd.previousCounter).length + (encodeOptChain sd.senderChain).length + (encodeChainList sd.receiverChains).length) ≤ cap)
    (hk23 : (SSFieldsOwn block selfPtr dq sd ∗ VecU8CapOwn vecPtr bufPtr cap (((b4 ++ encodeProto3U32 0x28#8 sd.previousCounter) ++ encodeOptChain sd.senderChain) ++ encodeChainList sd.receiverChains)) ⊢
      SE4 23 [.int .w64 vecPtr, .int .w64 selfPtr]) :
    (SSFieldsOwn block selfPtr dq sd ∗ VecU8CapOwn vecPtr bufPtr cap b4) ⊢ SE4 15 [.int .w64 vecPtr, .int .w64 selfPtr] := by
  let b5 := b4 ++ encodeProto3U32 0x28#8 sd.previousCounter
  let b6 := b5 ++ encodeOptChain sd.senderChain
  let b7 := b6 ++ encodeChainList sd.receiverChains
  suffices hk18 : (SSFieldsOwn block selfPtr dq sd ∗ VecU8CapOwn vecPtr bufPtr cap b5) ⊢ SE4 18 [.int .w64 vecPtr, .int .w64 selfPtr] by
    dsimp only [SSFieldsOwn, SSCoreOwn, b5] at hk18 ⊢; v5_u32_field vecPtr, bufPtr, cap, 0x28#8, sd.previousCounter, b4, (by omega), hv, hk18
  suffices hk20 : (SSFieldsOwn block selfPtr dq sd ∗ VecU8CapOwn vecPtr bufPtr cap b6) ⊢ SE4 20 [.int .w64 vecPtr, .int .w64 selfPtr] by
    cases hsc : sd.senderChain with
    | none =>
      refine Entails.trans (by dsimp only [SSFieldsOwn, SSCoreOwn]; rw [hsc]; sep_perm : (SSFieldsOwn block selfPtr dq sd ∗ VecU8CapOwn vecPtr bufPtr cap b5) ⊢ OptProtoChainOwn block (selfPtr + 0x90#64) dq none ∗ _) ?_
      dsimp only [OptProtoChainOwn]; rw [sepExists_sepConj_left]; refine sepExists_elim fun tail => ?_
      rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hb104, ht96⟩ => ?_; dsimp only [vecNoneNicheWord]
      prog_enter; prog_steps_block; prog_branch; refine Entails.trans ?_ hk20; rw [show b6 = b5 by simp [b6, hsc, encodeOptChain]]
      have hpack : (ptsToU64 (selfPtr + 144#64) dq 0xffffffffffffffff#64 ∗ ptsTo ((selfPtr + 144#64) + 8#64) dq tail) ⊢ OptProtoChainOwn block (selfPtr + 0x90#64) dq sd.senderChain := by
        rw [hsc]; dsimp only [OptProtoChainOwn, vecNoneNicheWord]
        refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left ⟨hb104, ht96⟩ (by sep_perm)
      sep_rw [hpack]; dsimp only [SSFieldsOwn, SSCoreOwn]; sep_perm
    | some ch =>
      refine Entails.trans (by dsimp only [SSFieldsOwn, SSCoreOwn]; rw [hsc]; sep_perm : (SSFieldsOwn block selfPtr dq sd ∗ VecU8CapOwn vecPtr bufPtr cap b5) ⊢ OptProtoChainOwn block (selfPtr + 0x90#64) dq (some ch) ∗ _) ?_
      dsimp only [OptProtoChainOwn, ProtoChainOwn]; rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun hch104 => ?_
      refine entails_open_vec (block := block) (ptr := selfPtr + 144#64) (dq := dq) (xs := ch.senderRatchetKey) (by sep_perm) fun fCap fBuf ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩ => ?_
      prog_enter; prog_steps_block; prog_branch
      have hrepackCh : (ptsToU64 (selfPtr + 144#64) dq (BitVec.ofNat 64 fCap) ∗ ptsToU64 (selfPtr + 144#64 + 8#64) dq fBuf ∗
          ptsToU64 (selfPtr + 144#64 + 16#64) dq (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗ VecDataRest block fBuf dq fCap ch.senderRatchetKey ∗
          RustVecU8Own block (selfPtr + 144#64 + 24#64) dq ch.senderRatchetKeyPrivate ∗ VecProtoMessageKeyOwn block (selfPtr + 144#64 + 48#64) dq ch.messageKeys ∗
          OptProtoChainKeyOwn block (selfPtr + 144#64 + 72#64) dq ch.chainKey) ⊢ ProtoChainOwn block (selfPtr + 144#64) dq ch := by
        dsimp only [ProtoChainOwn]; refine pure_sepConj_intro_left hch104 ?_
        sep_rw [rustVec_repack block (selfPtr + 144#64) fBuf dq fCap ch.senderRatchetKey ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩]; sep_perm
      refine Entails.trans (by sep_rw [hrepackCh]; sep_perm) ?_
      have hfit_sc : b5.length + (encodeChainField 6#32 ch).length ≤ cap := by rw [encodeChainField_6]; rw [hsc] at hfit; simp only [b5, encodeOptChain, List.length_append] at hfit ⊢; omega
      prog_enter; prog_steps_block
      refine Entails.trans (by sep_perm) <| wp_call_chain (block := block) (tag := 6#32) (chainPtr := selfPtr + 0x90#64) (vecPtr := vecPtr) (bufPtr := bufPtr) (dq := dq) (ch := ch) (cap := cap) (bs := b5) rfl hfit_sc fun _ => ?_
      prog_term; refine Entails.trans ?_ hk20
      rw [show b5 ++ encodeChainField 6#32 ch = b6 by simp [b6, hsc, encodeOptChain, encodeChainField_6]]
      dsimp only [SSFieldsOwn, SSCoreOwn, OptProtoChainOwn]; rw [hsc]; dsimp only; sep_perm
  refine Entails.trans (by dsimp only [SSFieldsOwn, SSCoreOwn]; sep_perm : (SSFieldsOwn block selfPtr dq sd ∗ VecU8CapOwn vecPtr bufPtr cap b6) ⊢ VecProtoChainOwn block (selfPtr + 0x48#64) dq sd.receiverChains ∗ _) ?_
  dsimp only [VecProtoChainOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun rcCap => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun rcBuf => ?_
  rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun hrcBnd => ?_
  have hpackRc : (ptsToU64 (selfPtr + 72#64) dq (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (selfPtr + 80#64) dq rcBuf ∗
      ptsToU64 (selfPtr + 88#64) dq (BitVec.ofNat 64 sd.receiverChains.length) ∗
      (if rcCap = 0 then emp else ProtoChainSliceOwn block rcBuf dq sd.receiverChains ∗
        (if dq = .full then ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (rcCap - sd.receiverChains.length)) ∗ block rcBuf (104 * rcCap) else emp))) ⊢
      VecProtoChainOwn block (selfPtr + 0x48#64) dq sd.receiverChains := by
    dsimp only [VecProtoChainOwn]; refine Entails.trans ?_ (sepExists_intro _ rcCap); refine Entails.trans ?_ (sepExists_intro _ rcBuf)
    exact pure_sepConj_intro_left hrcBnd (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
  cases hrc : sd.receiverChains with
  | nil =>
    simp only [hrc, List.length_nil] at hrcBnd hpackRc ⊢
    generalize htail : (if rcCap = 0 then emp else ProtoChainSliceOwn block rcBuf dq [] ∗
      (if dq = .full then ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * 0)) (104 * (rcCap - 0)) ∗ block rcBuf (104 * rcCap) else emp)) = RcTail at hpackRc ⊢
    prog_enter; prog_pure_n 2; prog_load; prog_pure_n 2; prog_term
    apply ProofLib.V4.Tactics.wpTerm_condBr_true_erased (A := progArch arm64V4Arch .erased sessionEncodeRawProg (sessionEncodeRawExt pl) { tlsBase := 0#64 } (fun o _ => onExit o))
    · rfl
    refine Entails.trans ?_ hk23; dsimp only [SSFieldsOwn, SSCoreOwn, b6, b5]; rw [hrc, encodeChainList, List.append_nil]; sep_rw [hpackRc]; sep_perm
  | cons ch0 chsRest =>
    have hrcCap_ne : rcCap ≠ 0 := by simp [hrc] at hrcBnd; omega
    simp only [hrc, hrcCap_ne, ↓reduceIte] at hrcBnd hpackRc ⊢
    prog_enter; prog_steps_block; prog_branch; prog_enter; prog_pure_n 3; prog_load; prog_pure_n 1; prog_term
    rw [show BitVec.ofNat 64 (ch0 :: chsRest).length * 104#64 = BitVec.ofNat 64 (104 * (ch0 :: chsRest).length) from mul_104_eq (n := (ch0 :: chsRest).length) (by simp [List.length_cons] at hrcBnd ⊢; omega)]
    refine Entails.trans (by sep_perm) <| ss_receiver_chains_loop pl block dq selfPtr vecPtr bufPtr cap ab post chsRest ch0 rcBuf b6 _
      (by simp [List.length_cons] at hrcBnd ⊢; omega) (by rw [← hrc]; simp only [b6, b5, List.length_append]; omega) ?_
    refine Entails.trans ?_ hk23; rw [show b6 ++ encodeChainList (ch0 :: chsRest) = b7 by simp [b7, hrc]]
    dsimp only [SSFieldsOwn, SSCoreOwn, b7, b6, b5]; rw [hrc]; sep_rw [hpackRc]; sep_perm

private theorem ss_stage4_v5 (hv : VecCapFacts vecPtr bufPtr cap) (sd : ProtoSessionData) (b8 : List (BitVec 8))
    (hfit : b8.length + ((encodeProto3U32 0x50#8 sd.remoteRegistrationId).length + (encodeProto3U32 0x58#8 sd.localRegistrationId).length + (encodeProto3Bytes 0x6a#8 sd.aliceBaseKey).length) ≤ cap)
    (hk57 : ∀ r0' : BitVec 64, (SSFieldsOwn block selfPtr dq sd ∗ VecU8CapOwn vecPtr bufPtr cap (((b8 ++ encodeProto3U32 0x50#8 sd.remoteRegistrationId) ++ encodeProto3U32 0x58#8 sd.localRegistrationId) ++ encodeProto3Bytes 0x6a#8 sd.aliceBaseKey)) ⊢
      SE4 57 [.int .w64 r0', .int .w64 vecPtr, .int .w64 selfPtr]) :
    (SSFieldsOwn block selfPtr dq sd ∗ VecU8CapOwn vecPtr bufPtr cap b8) ⊢ SE4 47 [.int .w64 vecPtr, .int .w64 selfPtr] := by
  let b9 := b8 ++ encodeProto3U32 0x50#8 sd.remoteRegistrationId; let b10 := b9 ++ encodeProto3U32 0x58#8 sd.localRegistrationId
  suffices hk50 : (SSFieldsOwn block selfPtr dq sd ∗ VecU8CapOwn vecPtr bufPtr cap b9) ⊢ SE4 50 [.int .w64 vecPtr, .int .w64 selfPtr] by
    dsimp only [SSFieldsOwn, SSCoreOwn, b9] at hk50 ⊢; v5_u32_field vecPtr, bufPtr, cap, 0x50#8, sd.remoteRegistrationId, b8, (by omega), hv, hk50
  suffices hk53 : ∀ r0' : BitVec 64, (SSFieldsOwn block selfPtr dq sd ∗ VecU8CapOwn vecPtr bufPtr cap b10) ⊢ SE4 53 [.int .w64 r0', .int .w64 vecPtr, .int .w64 selfPtr] by
    dsimp only [SSFieldsOwn, SSCoreOwn, b10] at hk53 ⊢; v5_u32_field vecPtr, bufPtr, cap, 0x58#8, sd.localRegistrationId, b9, (by simp only [b9, List.length_append]; omega), hv, (hk53 _)
  intro _; dsimp only [SSFieldsOwn, SSCoreOwn] at hk57 ⊢
  v5_bytes_field block, dq, vecPtr, bufPtr, cap, (selfPtr + 0x60#64), 0x6a#8, sd.aliceBaseKey, b10, (by simp only [b10, b9, List.length_append]; omega), hv, (hk57 _)

private theorem ss_stage5_v5 (hv : VecCapFacts vecPtr bufPtr cap) (sd : ProtoSessionData) (b12 outBs : List (BitVec 8))
    (hfit : b12.length + (encodeProto3Bytes 0x7a#8 sd.pqRatchetState).length ≤ cap)
    (hout : b12 ++ encodeProto3Bytes 0x7a#8 sd.pqRatchetState = outBs) (r0 : BitVec 64)
    (hpost : ∀ r0' : BitVec 64, (SSFieldsOwn block selfPtr dq sd ∗ VecU8CapOwn vecPtr bufPtr cap outBs) ⊢ post [.int .w64 r0']) :
    (SSFieldsOwn block selfPtr dq sd ∗ VecU8CapOwn vecPtr bufPtr cap b12) ⊢ SE4 71 [.int .w64 r0, .int .w64 vecPtr, .int .w64 selfPtr] := by
  suffices hk75 : ∀ r0' : BitVec 64, (SSFieldsOwn block selfPtr dq sd ∗ VecU8CapOwn vecPtr bufPtr cap (b12 ++ encodeProto3Bytes 0x7a#8 sd.pqRatchetState)) ⊢ SE4 75 [.int .w64 r0'] by
    dsimp only [SSFieldsOwn, SSCoreOwn] at hk75 ⊢; v5_bytes_field block, dq, vecPtr, bufPtr, cap, (selfPtr + 0x78#64), 0x7a#8, sd.pqRatchetState, b12, hfit, hv, (hk75 _)
  intro _; prog_enter; prog_steps_block; rw [hout]; exact hpost _

end Se4

/-! ## 4. Main V5 Proof & Top-Level `P030` Contracts -/

private theorem session_encode_raw_wp {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp) (selfPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (cap : Nat) (bs : List (BitVec 8)) (a0 a1 : BitVec 64) :
    (⌜a0 = selfPtr ∧ a1 = vecPtr ∧ bs.length + (encodeSessionStructure sd).length ≤ cap⌝ ∗
      SessionStructureU32Own block selfPtr dq sd ∗ VecU8CapOwn vecPtr bufPtr cap bs) ⊢
      wpProgCall arm64V4Arch .erased sessionEncodeRawProg (sessionEncodeRawExt pl)
        { tlsBase := 0#64 } (fun o _ => onExit o) 4 0 [.int .w64 a0, .int .w64 a1]
        (fun rets => matchGprList 1 rets (fun _ =>
          SessionStructureU32Own block selfPtr dq sd ∗
          VecU8CapOwn vecPtr bufPtr cap (bs ++ encodeSessionStructure sd))) := by
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hfit⟩ => ?_
  subst a0 a1
  refine Entails.trans (AtomSep.sepConj_mono_right _ (vecU8CapOwn_pure vecPtr bufPtr cap bs)) ?_
  rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hv24, _, hpos, hc63, hbne, hbbd⟩ => ?_
  have hv : VecCapFacts vecPtr bufPtr cap := ⟨hv24, hpos, hc63, hbne, hbbd⟩
  rw [AtomSep.sepConj_comm]
  dsimp only [SessionStructureU32Own, SessionStructureOwn, OptPendingPreKeyU32Own]
  rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun hss344 => ?_
  have hpackSS : SSFieldsOwn block selfPtr dq sd ⊢ SessionStructureU32Own block selfPtr dq sd := by
    dsimp only [SSFieldsOwn, SSCoreOwn, SessionStructureU32Own, SessionStructureOwn, OptPendingPreKeyU32Own]
    exact pure_sepConj_intro_left hss344 (by sep_perm)
  have hfit_exp : bs.length + ((encodeProto3U32 0x08#8 sd.sessionVersion).length +
      (encodeProto3Bytes 0x12#8 sd.localIdentityPublic).length + (encodeProto3Bytes 0x1a#8 sd.remoteIdentityPublic).length +
      (encodeProto3Bytes 0x22#8 sd.rootKey).length + (encodeProto3U32 0x28#8 sd.previousCounter).length +
      (encodeOptChain sd.senderChain).length + (encodeChainList sd.receiverChains).length +
      (encodeOptPendingPreKey sd.pendingPreKey).length + (encodeProto3U32 0x50#8 sd.remoteRegistrationId).length +
      (encodeProto3U32 0x58#8 sd.localRegistrationId).length + (encodeProto3Bytes 0x6a#8 sd.aliceBaseKey).length +
      (encodeOptPendingKyber sd.pendingKyberPreKey).length + (encodeProto3Bytes 0x7a#8 sd.pqRatchetState).length) ≤ cap := by
    simpa [encodeSessionStructure, List.length_append, Nat.add_assoc] using hfit
  let postSS : List Val → SepProp := fun rets => matchGprList 1 rets (fun _ =>
    SessionStructureU32Own block selfPtr dq sd ∗ VecU8CapOwn vecPtr bufPtr cap (bs ++ encodeSessionStructure sd))
  let FramePpk : SepProp := SSCoreOwn block selfPtr dq sd ∗ OptPendingKyberOwn block (selfPtr + 0x128#64) dq sd.pendingKyberPreKey
  let FramePkb : SepProp := SSCoreOwn block selfPtr dq sd ∗ OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq sd.pendingPreKey
  let b7 := (((((bs ++ encodeProto3U32 0x08#8 sd.sessionVersion) ++ encodeProto3Bytes 0x12#8 sd.localIdentityPublic) ++
    encodeProto3Bytes 0x1a#8 sd.remoteIdentityPublic) ++ encodeProto3Bytes 0x22#8 sd.rootKey) ++
    encodeProto3U32 0x28#8 sd.previousCounter) ++ encodeOptChain sd.senderChain ++ encodeChainList sd.receiverChains
  let b11 := ((b7 ++ encodeOptPendingPreKey sd.pendingPreKey) ++
    encodeProto3U32 0x50#8 sd.remoteRegistrationId) ++
    encodeProto3U32 0x58#8 sd.localRegistrationId ++ encodeProto3Bytes 0x6a#8 sd.aliceBaseKey
  refine wpProgCall_enter_noAllocas (A := arm64V4Arch) rfl rfl rfl fun ab _ => ?_
  refine Entails.trans (by dsimp only [SSFieldsOwn, SSCoreOwn, OptPendingPreKeyU32Own]; sep_perm) <|
    ss_stage1_v5 pl block dq selfPtr vecPtr bufPtr cap ab postSS hv sd bs (by omega) ?_
  refine ss_stage2_v5 pl block dq selfPtr vecPtr bufPtr cap ab postSS hv sd _ (by simp only [List.length_append]; omega) ?_
  refine ss_stage3_v5 pl block dq selfPtr vecPtr bufPtr cap ab postSS hv sd _ (by simp only [List.length_append]; omega) ?_
  refine Entails.trans (by dsimp only [SSFieldsOwn, FramePpk, b7]; sep_perm) <|
    ss_pending_prekey_v5 pl block dq selfPtr vecPtr bufPtr cap ab postSS hv sd.pendingPreKey b7
      ((encodeProto3U32 0x50#8 sd.remoteRegistrationId).length + (encodeProto3U32 0x58#8 sd.localRegistrationId).length +
       (encodeProto3Bytes 0x6a#8 sd.aliceBaseKey).length + (encodeOptPendingKyber sd.pendingKyberPreKey).length +
       (encodeProto3Bytes 0x7a#8 sd.pqRatchetState).length) (by simp only [b7, List.length_append]; omega) FramePpk ?_
  refine Entails.trans (by dsimp only [SSFieldsOwn, FramePpk]; sep_perm) <|
    ss_stage4_v5 pl block dq selfPtr vecPtr bufPtr cap ab postSS hv sd (b7 ++ encodeOptPendingPreKey sd.pendingPreKey)
      (by simp only [b7, List.length_append]; omega) fun r0' => ?_
  refine Entails.trans (by dsimp only [SSFieldsOwn, FramePkb, b11]; sep_perm) <|
    ss_pending_kyber_v5 pl block dq selfPtr vecPtr bufPtr cap ab postSS hv sd.pendingKyberPreKey b11
      (encodeProto3Bytes 0x7a#8 sd.pqRatchetState).length (by simp only [b11, b7, List.length_append]; omega) FramePkb r0' fun r0'' => ?_
  refine Entails.trans (by dsimp only [SSFieldsOwn, FramePkb]; sep_perm) <|
    ss_stage5_v5 pl block dq selfPtr vecPtr bufPtr cap ab postSS hv sd (b11 ++ encodeOptPendingKyber sd.pendingKyberPreKey)
      (bs ++ encodeSessionStructure sd) (by simp only [b11, b7, List.length_append]; omega)
      (by simp [b11, b7, encodeSessionStructure, List.append_assoc]) r0'' fun _ => by
        dsimp only [postSS, matchGprList]; sep_rw [hpackSS]; sep_perm

public theorem session_structure_encode_raw_u32_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (block : BitVec 64 → Nat → SepProp) (selfPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureEncodeRawAtom pl)
    (hchEnc : ctx ⊢ CodeAtomLoaded prostEncodeChainAtom pl) (hchLen : ctx ⊢ CodeAtomLoaded encLenChainAtom pl)
    (hmkLen : ctx ⊢ CodeAtomLoaded encLenMessageKeyAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr sessionStructureEncodeRawAtom.id) ctx
      (sessionStructureEncodeRawU32Spec block selfPtr vecPtr bufPtr dq sd cap bs) := by
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 4) (ccId := 0) (nArgs := 2) (nRets := 1)
    (abiSpec := sessionStructureEncodeRawU32Spec block selfPtr vecPtr bufPtr dq sd cap bs)
    (session_encode_raw_linked m hpl hcode hchEnc hchLen hmkLen hrt hext)
    rfl (by dsimp [sessionEncodeRawStackOf, sessionStructureEncodeRawU32Spec]; decide)
    (fun xs => match xs with
      | [a0, a1] =>
        ⌜a0 = selfPtr ∧ a1 = vecPtr ∧ bs.length + (encodeSessionStructure sd).length ≤ cap⌝ ∗
        SessionStructureU32Own block selfPtr dq sd ∗ VecU8CapOwn vecPtr bufPtr cap bs
      | _ => ⌜False⌝)
    (fun _ _ =>
      SessionStructureU32Own block selfPtr dq sd ∗
      VecU8CapOwn vecPtr bufPtr cap (bs ++ encodeSessionStructure sd))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hxs
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hxs
  exact Entails.trans (AtomSep.sepConj_elim_right _ _)
    (session_encode_raw_wp pl block selfPtr vecPtr bufPtr dq sd cap bs a0 a1)

public theorem session_structure_encode_raw_u32_ctx_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (block : BitVec 64 → Nat → SepProp) (selfPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr sessionStructureEncodeRawAtom.id) ctx
      (sessionStructureEncodeRawU32Spec block selfPtr vecPtr bufPtr dq sd cap bs) :=
  session_structure_encode_raw_u32_atom_ok m block selfPtr vecPtr bufPtr dq sd cap bs hpl
    (Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel))
    (Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel))
    (Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel))
    (Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)) hrt hext

public theorem session_structure_encode_raw_u32_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr sessionStructureEncodeRawAtom.id)
    (m : MallocngIface onExit pl) (block : BitVec 64 → Nat → SepProp) (selfPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (sd : ProtoSessionData) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (sessionStructureEncodeRawU32Spec block selfPtr vecPtr bufPtr dq sd cap bs) :=
  hsym ▸ session_structure_encode_raw_u32_ctx_ok m block selfPtr vecPtr bufPtr dq sd cap bs hpl hcodecs hsess hrt hext

public abbrev session_structure_encode_raw_atom_ok := @session_structure_encode_raw_u32_atom_ok
public abbrev session_structure_encode_raw_ctx_ok := @session_structure_encode_raw_u32_ctx_ok
public abbrev session_structure_encode_raw_sym_ok := @session_structure_encode_raw_u32_sym_ok

end LibsignalBinary.Proofs.Protocol.SessionEncode4
