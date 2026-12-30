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
import GeneratedLean.VDec.ProtoV5ProstEncodeChainDecomp
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `prost::encoding::message::encode::<Chain, Vec<u8>>` (`Protocol.SessionEncode3`, `P034`)

Proves the `0-sorry` top-level `AbiCallOk` contracts (`prost_encode_chain_atom_ok`,
`prost_encode_chain_ctx_ok`, `prost_encode_chain_sym_ok`) for `P034` (`511i`) via
ProofLib V5 (`MidProg` / `wpProgCall`) over `GeneratedLean.VDec.ProtoV5ProstEncodeChainDecomp`
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.SessionEncode3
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
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own ProtoMessageKeyData
  ProtoMessageKeyOwn ProtoMessageKeySliceOwn VecProtoMessageKeyOwn ProtoChainKeyData
  OptProtoChainKeyOwn ProtoChainData ProtoChainOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (VecU8CapOwn prostEncodeVarintCapSpec ProtocolProstPrimitives)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (varintLen u32Proto3FieldLen
  bytesProto3FieldLen protoMessageKeyEncodedLen messageKeyEncodedLenSpec bv_ofNat_add
  ofNat64_eq_zero_iff ofNat64_ne_zero_iff encLenMessageKeyAtom message_key_encoded_len_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen (protoChainEncodedLen chainEncodedLenSpec
  encLenChainAtom chain_encoded_len_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (encodeProto3U32 encodeProto3Bytes
  encodeDelimited encodeChainKey encodeOptChainKey encodeMessageKey encodeMessageKey_length
  encodeMessageKeyList encodeChainRaw encodeChainField vecU8CapOwn_pure)
open LibsignalBinary.Proofs.Protocol.SessionEncode2 (prostEncodeChainAtom encodeChainRaw_length
  VecCapFacts vecU8CapOwn_drop_pure vecU8CapOwn_close_byte_u8 vecU8CapOwn_drop_copy
  vecU8CapOwn_close_slice memcpy_cap_pure VecDataRest vecDataRest_of_pos rustVecU8Own_eq_dataRest
  rustVec_repack hw_varint_plus_one_vdec hw_bytes_field_len_vdec
  madd_104_eq step_ptr_104_end_eq step_ptr_104_bnd)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (memcpy_in_rt)
open ProofLib.V4 (SymId VarId Op Val V4CallSpec wpOps envGetList)
open ProofLib.Arm64.V4 (Arm64EnvCtx arm64V4Arch FrameChunksAbLayout aapcs64CallConv)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg MidBlockCtx progArch wpProgCall wpProgCall_enter_noAllocas)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr fnSpecAt_of_abiCallOk_gpr wpProgOps_call_ext_gpr1 aapcs64GprVals)
open GeneratedLean.VDec.ProtoV5ProstEncodeChainDecomp (prostEncodeChain_ccTable
  prostEncodeChain_hints prostEncodeChain_l2 prostEncodeChain_lowerSoundWith)

/-! ## 1. `AbiSpec` Contract -/

public section

@[expose] def prostEncodeChainSpec (block : BitVec 64 → Nat → SepProp)
    (tag : BitVec 32) (chainPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (cap : Nat) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 176
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = tag ∧ rb.x1 = chainPtr ∧ rb.x2 = vecPtr ∧
      bs.length + (encodeChainField tag ch).length ≤ cap⌝ ∗
    ProtoChainOwn block chainPtr dq ch ∗
    VecU8CapOwn vecPtr bufPtr cap bs
  post := fun _ _ =>
    ProtoChainOwn block chainPtr dq ch ∗
    VecU8CapOwn vecPtr bufPtr cap (bs ++ encodeChainField tag ch)

#derive_abi_frames prostEncodeChainSpec

theorem orr_tag_wire2_hw {x0 : BitVec 64} {tag : BitVec 32} (htag : x0.truncate 32 = tag) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) |||
         BitVec.zeroExtend 64 (BitVec.truncate 32 x0 <<< 3))) =
      BitVec.zeroExtend 64 ((tag <<< 3) ||| 2#32) := by
  rw [htag]; ext i _hi; simp [Bool.or_comm]

end

/-! ## 2. V5 `MidProg` Environment & Linking -/

private def prostEncodeChainProg : MidProg :=
  MidProg.add MidProg.empty 5 {
    fn := prostEncodeChain_l2
    cc := 0
    abPred := FrameChunksAbLayout prostEncodeChain_hints.frameSize prostEncodeChain_hints.chunks
  }

private def prostEncodeChainSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => match prostEncodeChain_hints.callees with | c0 :: _ => pl.resolveTarget c0.target c0.addend | _ => 0#64
  | 1 => match prostEncodeChain_hints.callees with | _ :: c1 :: _ => pl.resolveTarget c1.target c1.addend | _ => 0#64
  | 2 => match prostEncodeChain_hints.callees with | _ :: _ :: c2 :: _ => pl.resolveTarget c2.target c2.addend | _ => 0#64
  | 3 => match prostEncodeChain_hints.callees with | _ :: _ :: _ :: c3 :: _ => pl.resolveTarget c3.target c3.addend | _ => 0#64
  | 4 => match prostEncodeChain_hints.callees with | _ :: _ :: _ :: _ :: c4 :: _ => pl.resolveTarget c4.target c4.addend | _ => 0#64
  | 5 => pl.atomAddr prostEncodeChainAtom.id
  | _ => 0#64

private def prostEncodeChainStackOf : SymId → Nat
  | 5 => 176
  | _ => 80

private abbrev encodeVarintV4Spec (val vecPtr bufPtr : BitVec 64) (cap : Nat)
    (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 1 2 1
    (fun xs => ⌜xs = [val, vecPtr] ∧ bs.length + (encodeVarint val).length ≤ cap⌝ ∗
      VecU8CapOwn vecPtr bufPtr cap bs)
    (fun _ _ => VecU8CapOwn vecPtr bufPtr cap (bs ++ encodeVarint val))

private abbrev chainEncodedLenV4Spec (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) : V4CallSpec SepProp :=
  mkV4GprSpec 2 1 1
    (fun xs => ⌜xs = [ptr] ∧ protoChainEncodedLen ch < 2 ^ 64⌝ ∗ ProtoChainOwn block ptr dq ch)
    (fun _ rs => ⌜rs = [BitVec.ofNat 64 (protoChainEncodedLen ch)]⌝ ∗ ProtoChainOwn block ptr dq ch)

private abbrev memcpyUninitV4Spec (dq : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 3 3 1
    (fun xs => match xs with
      | [dst, src, len] =>
        ⌜srcBs.length = len.toNat ∧ dst.toNat + len.toNat ≤ 2 ^ 64 ∧ src.toNat + len.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst len.toNat ∗ ptsTo src dq srcBs
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst, src, _], [rv] => ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜rv = dst⌝
      | _, _ => ⌜False⌝)

private abbrev mkEncodedLenV4Spec (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData) : V4CallSpec SepProp :=
  mkV4GprSpec 2 1 1
    (fun xs => ⌜xs = [ptr] ∧ protoMessageKeyEncodedLen mk < 2 ^ 64⌝ ∗ ProtoMessageKeyOwn block ptr dq mk)
    (fun _ rs => ⌜rs = [BitVec.ofNat 64 (protoMessageKeyEncodedLen mk)]⌝ ∗ ProtoMessageKeyOwn block ptr dq mk)

private def prostEncodeChainExt (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := prostEncodeChainSymAddr pl
  calls := fun sym cc spec =>
    match sym, cc with
    | 0, 1 => ∃ val vecPtr bufPtr cap bs, spec = encodeVarintV4Spec val vecPtr bufPtr cap bs
    | 1, 2 => ∃ block ptr dq ch, spec = chainEncodedLenV4Spec block ptr dq ch
    | 2, 3 => ∃ dq bs, spec = memcpyUninitV4Spec dq bs
    | 3, 2 => ∃ block ptr dq mk, spec = mkEncodedLenV4Spec block ptr dq mk
    | _, _ => False
  callsInd := fun _ _ _ => False
  callConvs := prostEncodeChain_ccTable

private theorem prost_encode_chain_ext_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl) (hchLen : ctx ⊢ CodeAtomLoaded encLenChainAtom pl)
    (hmkLen : ctx ⊢ CodeAtomLoaded encLenMessageKeyAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    Arm64ExtSound onExit ctx (prostEncodeChainExt pl) prostEncodeChainStackOf .sysv := by
  intro s cId c sig sp hCall hCc hSig
  match s, cId with
  | 0, 1 =>
    rcases hCall with ⟨val, vecPtr, bufPtr, cap, bs, rfl⟩
    change some (aapcs64CallConv 2 1 0 0 false) = some c at hCc; cases hCc
    change some (CallSig.c 2 1 80 .sysv) = some sig at hSig; cases hSig
    refine fnSpecAt_of_abiCallOk_gpr (nArgs := 2) (nRets := 1) (stackNeed := 80)
      (abiSpec := prostEncodeVarintCapSpec val vecPtr bufPtr cap bs)
      (by dsimp [prostEncodeVarintCapSpec]; decide)
      (fun rb => by
        dsimp only [aapcs64GprVals, prostEncodeVarintCapSpec]
        refine pure_sepConj_elim_left fun ⟨hxs, hfit⟩ => ?_
        injection hxs with h0 h12; injection h12 with h1 _
        exact pure_sepConj_intro_left ⟨h0, h1, hfit⟩ Entails.rfl)
      (fun _ _ => Entails.rfl)
      (by simp only [prostEncodeChainExt, prostEncodeChainSymAddr, prostEncodeChain_hints,
            AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase,
            show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          exact hext.encode_varint_cap_ok val vecPtr bufPtr cap bs)
  | 1, 2 =>
    rcases hCall with ⟨block, ptr, dq, ch, rfl⟩
    change some (aapcs64CallConv 1 1 0 0 false) = some c at hCc; cases hCc
    change some (CallSig.c 1 1 80 .sysv) = some sig at hSig; cases hSig
    refine fnSpecAt_of_abiCallOk_gpr (nArgs := 1) (nRets := 1) (stackNeed := 80)
      (abiSpec := chainEncodedLenSpec block ptr dq ch)
      (by dsimp [chainEncodedLenSpec]; decide)
      (fun rb => by
        dsimp only [aapcs64GprVals, chainEncodedLenSpec]
        refine pure_sepConj_elim_left fun ⟨hxs, hlt⟩ => ?_
        injection hxs with h0 _
        exact pure_sepConj_intro_left ⟨h0, hlt⟩ Entails.rfl)
      (fun rb rb' => by
        dsimp only [aapcs64GprVals, chainEncodedLenSpec]
        refine pure_sepConj_elim_left fun hrv => ?_
        exact pure_sepConj_intro_left (by simp [hrv]) Entails.rfl)
      (by simp only [prostEncodeChainExt, prostEncodeChainSymAddr, prostEncodeChain_hints,
            AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase,
            show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          exact chain_encoded_len_atom_ok block ptr dq ch hpl hchLen hmkLen)
  | 2, 3 =>
    rcases hCall with ⟨dq, bs, rfl⟩
    change some (aapcs64CallConv 3 1 0 0 false) = some c at hCc; cases hCc
    change some (CallSig.c 3 1 80 .sysv) = some sig at hSig; cases hSig
    refine fnSpecAt_of_abiCallOk_gpr (nArgs := 3) (nRets := 1) (stackNeed := 80)
      (abiSpec := memcpyUninitSpec dq bs)
      (by dsimp [memcpyUninitSpec]; decide)
      (fun rb => by dsimp only [aapcs64GprVals, memcpyUninitSpec]; exact Entails.rfl)
      (fun rb rb' => by dsimp only [aapcs64GprVals, memcpyUninitSpec]; exact Entails.rfl)
      (by simp only [prostEncodeChainExt, prostEncodeChainSymAddr, prostEncodeChain_hints,
            AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase,
            show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          exact memcpy_in_rt dq bs hpl hrt)
  | 3, 2 =>
    rcases hCall with ⟨block, ptr, dq, mk, rfl⟩
    change some (aapcs64CallConv 1 1 0 0 false) = some c at hCc; cases hCc
    change some (CallSig.c 1 1 80 .sysv) = some sig at hSig; cases hSig
    refine fnSpecAt_of_abiCallOk_gpr (nArgs := 1) (nRets := 1) (stackNeed := 80)
      (abiSpec := messageKeyEncodedLenSpec block ptr dq mk)
      (by dsimp [messageKeyEncodedLenSpec]; decide)
      (fun rb => by
        dsimp only [aapcs64GprVals, messageKeyEncodedLenSpec]
        refine pure_sepConj_elim_left fun ⟨hxs, hlt⟩ => ?_
        injection hxs with h0 _
        exact pure_sepConj_intro_left ⟨h0, hlt⟩ Entails.rfl)
      (fun rb rb' => by
        dsimp only [aapcs64GprVals, messageKeyEncodedLenSpec]
        refine pure_sepConj_elim_left fun hrv => ?_
        exact pure_sepConj_intro_left (by simp [hrv]) Entails.rfl)
      (by simp only [prostEncodeChainExt, prostEncodeChainSymAddr, prostEncodeChain_hints,
            AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase,
            show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          exact message_key_encoded_len_atom_ok block ptr dq mk hmkLen)
  | 0, 0 | 0, _ + 2 | 1, 0 | 1, 1 | 1, _ + 3 | 2, 0 | 2, 1 | 2, 2 | 2, _ + 4
  | 3, 0 | 3, 1 | 3, _ + 3 | _ + 4, _ => cases hCall

private theorem prost_encode_chain_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded prostEncodeChainAtom pl)
    (hchLen : ctx ⊢ CodeAtomLoaded encLenChainAtom pl)
    (hmkLen : ctx ⊢ CodeAtomLoaded encLenMessageKeyAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    Arm64ProgLinked onExit ctx prostEncodeChainProg (prostEncodeChainExt pl)
      prostEncodeChainStackOf .sysv := by
  refine arm64ProgLinked_add (arm64ProgLinked_empty
    (prost_encode_chain_ext_sound m hpl hchLen hmkLen hrt hext)) rfl ?_
  intro envCtx _ _ _ hCalls
  refine prostEncodeChain_lowerSoundWith onExit pl ctx envCtx 80
    (fun d => prostEncodeChainStackOf d.sym) hcode ?_ ?_ ?_
  · exact Entails.trans (by sep_cancel)
      (atomVeneersLoaded_of_noVeneers (fun off => hpl.no_veneers prostEncodeChainAtom.id off))
  · intro d hd
    simp only [prostEncodeChain_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro desc calleeCc sig spec hmem hLk hSig hCall
    simp only [prostEncodeChain_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨rfl, hCalls _ _ _ _ _ hLk hSig hCall⟩

/-! ## 3. V5 Call Lemmas & Reusable Field-Encoding Macros -/

private theorem wp_call_varint {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {val vecPtr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)} {F : SepProp}
    (hArgs : envGetList env argVars = [.int .w64 val, .int .w64 vecPtr])
    (hFit : bs.length + (encodeVarint val).length ≤ cap)
    (hCont : ∀ r0 : BitVec 64, (VecU8CapOwn vecPtr bufPtr cap (bs ++ encodeVarint val) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased prostEncodeChainProg (prostEncodeChainExt pl) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (prostEncodeChainExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    (VecU8CapOwn vecPtr bufPtr cap bs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased prostEncodeChainProg (prostEncodeChainExt pl) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (prostEncodeChainExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call 0 1 argVars :: rest) env k :=
  wpProgOps_call_ext_gpr1 (nArgs := 2) (xs := [val, vecPtr]) rfl ⟨val, vecPtr, bufPtr, cap, bs, rfl⟩ hArgs rfl
    (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hFit⟩ Entails.rfl)) hCont

private theorem wp_call_chain_len {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {block : BitVec 64 → Nat → SepProp} {ptr : BitVec 64} {dq : Dfrac}
    {ch : ProtoChainData} {F : SepProp}
    (hArgs : envGetList env argVars = [.int .w64 ptr]) (hLt : protoChainEncodedLen ch < 2 ^ 64)
    (hCont : (ProtoChainOwn block ptr dq ch ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased prostEncodeChainProg (prostEncodeChainExt pl) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (prostEncodeChainExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (.int .w64 (BitVec.ofNat 64 (protoChainEncodedLen ch)) :: env) k) :
    (ProtoChainOwn block ptr dq ch ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased prostEncodeChainProg (prostEncodeChainExt pl) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (prostEncodeChainExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call 1 2 argVars :: rest) env k :=
  wpProgOps_call_ext_gpr1 (nArgs := 1) (xs := [ptr]) rfl ⟨block, ptr, dq, ch, rfl⟩ hArgs rfl
    (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hLt⟩ Entails.rfl))
    (fun _ => by rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun hrv => ?_; injection hrv with hrv; subst hrv; exact hCont)

private theorem wp_call_memcpy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {dst src len : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)} {F : SepProp}
    (hArgs : envGetList env argVars = [.int .w64 dst, .int .w64 src, .int .w64 len])
    (hPure : srcBs.length = len.toNat ∧ dst.toNat + len.toNat ≤ 2 ^ 64 ∧ src.toNat + len.toNat ≤ 2 ^ 64)
    (hCont : (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased prostEncodeChainProg (prostEncodeChainExt pl) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (prostEncodeChainExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (.int .w64 dst :: env) k) :
    (ptsToUninit dst srcBs.length ∗ ptsTo src dq srcBs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased prostEncodeChainProg (prostEncodeChainExt pl) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (prostEncodeChainExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call 2 3 argVars :: rest) env k := by
  rw [hPure.1]
  exact wpProgOps_call_ext_gpr1 (nArgs := 3) (xs := [dst, src, len]) rfl ⟨dq, srcBs, rfl⟩ hArgs rfl
    (Entails.trans (by sep_perm : (ptsToUninit dst len.toNat ∗ ptsTo src dq srcBs ∗ F) ⊢
      (ptsToUninit dst len.toNat ∗ ptsTo src dq srcBs) ∗ F)
      (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left hPure Entails.rfl)))
    (fun r0 => Entails.trans (by sep_perm : ((ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜r0 = dst⌝) ∗ F) ⊢
      ⌜r0 = dst⌝ ∗ (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ F))
      (pure_sepConj_elim_left fun hrv => by subst hrv; exact hCont))

private theorem wp_call_mk_len {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {block : BitVec 64 → Nat → SepProp} {ptr : BitVec 64} {dq : Dfrac}
    {mk : ProtoMessageKeyData} {F : SepProp}
    (hArgs : envGetList env argVars = [.int .w64 ptr]) (hLt : protoMessageKeyEncodedLen mk < 2 ^ 64)
    (hCont : (ProtoMessageKeyOwn block ptr dq mk ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased prostEncodeChainProg (prostEncodeChainExt pl) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (prostEncodeChainExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (.int .w64 (BitVec.ofNat 64 (protoMessageKeyEncodedLen mk)) :: env) k) :
    (ProtoMessageKeyOwn block ptr dq mk ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased prostEncodeChainProg (prostEncodeChainExt pl) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (prostEncodeChainExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call 3 2 argVars :: rest) env k :=
  wpProgOps_call_ext_gpr1 (nArgs := 1) (xs := [ptr]) rfl ⟨block, ptr, dq, mk, rfl⟩ hArgs rfl
    (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hLt⟩ Entails.rfl))
    (fun _ => by rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun hrv => ?_; injection hrv with hrv; subst hrv; exact hCont)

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

local macro "v5_push_tag_varint" vecPtr:term "," bufPtr:term "," cap:term ","
    tagB:term "," val:term "," bsCur:term "," hv:term : tactic =>
  `(tactic| (
    have _hc63_v5 : $cap < 2 ^ 63 := ($hv).2.2.1
    have _hc64_v5 : $cap < 2 ^ 64 := by omega
    prog_enter
    refine Entails.trans (by sep_rw [vecU8CapOwn_drop_pure (cap := $cap) $bsCur (by omega)]; exact Entails.rfl) ?_
    prog_steps_block
    prog_branch
    prog_enter
    prog_steps_block
    refine Entails.trans (by dsimp only [ProofLib.V4.Val.encodeLE]; sep_rw [vecU8CapOwn_close_byte_u8 $bsCur $tagB $hv (by omega)]; exact Entails.rfl) ?_
    refine Entails.trans (by sep_perm) <|
      wp_call_varint (vecPtr := $vecPtr) (bufPtr := $bufPtr) (cap := $cap) (val := $val) (bs := $bsCur ++ [$tagB])
        rfl (by simp only [List.length_append, List.length_singleton]; omega) fun _ => ?_
    prog_term))

local macro "v5_bytes_body" block:term "," dq:term "," vecPtr:term "," bufPtr:term "," cap:term ","
    tagB:term "," xs:term "," bsCur:term "," hnz:term "," hfitB:term "," hv:term ","
    fCap:term "," fBuf:term "," hfLe:term "," hf63:term "," hfBnd:term : tactic =>
  `(tactic| (
    have _hc63_v5 : $cap < 2 ^ 63 := ($hv).2.2.1
    have _hc64_v5 : $cap < 2 ^ 64 := by omega
    have hbl_v5 : ($bsCur).length + (1 + varintLen (BitVec.ofNat 64 ($xs).length) + ($xs).length) ≤ $cap := by
      have hfit0 : ($bsCur).length + (encodeProto3Bytes $tagB $xs).length ≤ $cap := $hfitB
      have hnz0 : ($xs).length ≠ 0 := $hnz
      rw [SessionEncode1.encodeProto3Bytes_length] at hfit0
      simp only [bytesProto3FieldLen, hnz0, ↓reduceIte] at hfit0; omega
    have hfit_v_v5 : ($bsCur).length + 1 + (encodeVarint (BitVec.ofNat 64 ($xs).length)).length ≤ $cap := by
      rw [SessionEncode1.encodeVarint_length]; omega
    prog_enter
    refine Entails.trans (by sep_rw [vecU8CapOwn_drop_pure (cap := $cap) $bsCur (by omega)]; exact Entails.rfl) ?_
    prog_steps_block
    prog_branch
    prog_enter
    prog_steps_block
    refine Entails.trans (by dsimp only [ProofLib.V4.Val.encodeLE]; sep_rw [vecU8CapOwn_close_byte_u8 $bsCur $tagB $hv (by omega)]; exact Entails.rfl) ?_
    refine Entails.trans (by sep_perm) <|
      wp_call_varint (vecPtr := $vecPtr) (bufPtr := $bufPtr) (cap := $cap)
        (val := BitVec.ofNat 64 ($xs).length) (bs := $bsCur ++ [$tagB]) rfl
        (by simp only [List.length_append, List.length_singleton]; omega) fun _ => ?_
    have hlen_pre_v5 : (($bsCur ++ [$tagB]) ++ encodeVarint (BitVec.ofNat 64 ($xs).length)).length + ($xs).length ≤ $cap := by
      simp only [List.length_append, List.length_singleton, SessionEncode1.encodeVarint_length]; omega
    refine Entails.trans (by sep_rw [vecU8CapOwn_drop_copy (cap := $cap) (n := ($xs).length) (($bsCur ++ [$tagB]) ++ encodeVarint (BitVec.ofNat 64 ($xs).length)) hlen_pre_v5]; exact Entails.rfl) ?_
    prog_steps_block
    prog_branch
    prog_enter
    prog_steps_block
    have hpos_v5 : 1 ≤ ($xs).length := by have hnz0 : ($xs).length ≠ 0 := $hnz; omega
    rw [vecDataRest_of_pos $block $fBuf $dq $fCap $xs hpos_v5 $hfLe]
    have hmc_v5 := memcpy_cap_pure hpos_v5 hlen_pre_v5 $hfLe $hf63 $hfBnd $hv
    refine Entails.trans (by sep_perm) <|
      wp_call_memcpy (dst := $bufPtr + BitVec.ofNat 64 (($bsCur ++ [$tagB]) ++ encodeVarint (BitVec.ofNat 64 ($xs).length)).length)
        (src := $fBuf) (len := BitVec.ofNat 64 ($xs).length) (dq := $dq) (srcBs := $xs) rfl hmc_v5 ?_
    prog_pure_n 3; prog_store; prog_term
    refine Entails.trans (by
      dsimp only [ProofLib.V4.Val.encodeLE]
      sep_rw [← vecDataRest_of_pos $block $fBuf $dq $fCap $xs hpos_v5 $hfLe]
      sep_rw [vecU8CapOwn_close_slice (($bsCur ++ [$tagB]) ++ encodeVarint (BitVec.ofNat 64 ($xs).length)) $xs $hv hlen_pre_v5]
      exact Entails.rfl) ?_))

local macro "v5_bytes_field" block:term "," dq:term "," vecPtr:term "," bufPtr:term "," cap:term ","
    fieldPtr:term "," tagB:term "," xs:term "," bsCur:term "," hfitB:term "," hv:term ","
    hk:term : tactic =>
  `(tactic| (
    refine entails_open_vec (block := $block) (ptr := $fieldPtr) (dq := $dq) (xs := $xs) (by sep_perm)
      fun fCap_v fBuf_v ⟨hf24_v, hfLe_v, hf63_v, hfNe_v, hfBnd_v⟩ => ?_
    have hrep_v := rustVec_repack $block $fieldPtr fBuf_v $dq fCap_v $xs ⟨hf24_v, hfLe_v, hf63_v, hfNe_v, hfBnd_v⟩
    try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrep_v ⊢
    prog_enter
    prog_steps_block
    prog_branch
    · rename_i hz0_v
      have hz_v : ($xs).length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hz0_v
      refine Entails.trans ?_ $hk
      rw [show $bsCur ++ encodeProto3Bytes $tagB $xs = $bsCur by simp [encodeProto3Bytes, hz_v]]
      sep_rw [hrep_v]; sep_perm
    · rename_i hnz0_v
      have hnz_v : ($xs).length ≠ 0 := fun hz => by simp [hz] at hnz0_v
      v5_bytes_body $block, $dq, $vecPtr, $bufPtr, $cap, $tagB, $xs, $bsCur, hnz_v, $hfitB, $hv,
        fCap_v, fBuf_v, hfLe_v, hf63_v, hfBnd_v
      refine Entails.trans ?_ $hk
      rw [show (($bsCur ++ [$tagB]) ++ encodeVarint (BitVec.ofNat 64 ($xs).length)) ++ $xs =
        $bsCur ++ encodeProto3Bytes $tagB $xs by simp [encodeProto3Bytes, hnz_v, List.append_assoc]]
      sep_rw [hrep_v]; sep_perm))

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
  rw [bvClz_eq_countLeadingZeros]
  exact hw_varint_plus_one_vdec v

private theorem hw_bytes_field_len_v5 {n : Nat} (hlt : 1 + varintLen (BitVec.ofNat 64 n) + n < 2 ^ 64) :
    (BitVec.ofNat 64 n +
      ((BitVec.ofNat 64 (ProofLib.V4.bvClz (BitVec.ofNat 64 n ||| 1#64)) ^^^ 63#64) +
        (BitVec.ofNat 64 (ProofLib.V4.bvClz (BitVec.ofNat 64 n ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 + 1#64) =
      BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 n) + n) := by
  rw [bvClz_eq_countLeadingZeros]
  exact hw_bytes_field_len_vdec hlt

/-! ## 4. `chain_key` Submessage (`b8..b21`) & `MessageKey` Loop (`b26..b44, b24, b25`) -/

private abbrev SE3Ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp) :
    MidBlockCtx arm64V4Arch .erased where
  prog := prostEncodeChainProg
  ext := prostEncodeChainExt pl
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := prostEncodeChain_l2
  ab := ab
  post := post

section Se3
variable {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
  (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
  (vecPtr bufPtr : BitVec 64) (cap : Nat)
  (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp)

local notation "SE3" => MidBlockCtx.wpBlk (SE3Ctx onExit pl ab post)

private theorem prost_encode_chain_opt_ck (chainPtr : BitVec 64) (hv : VecCapFacts vecPtr bufPtr cap)
    (optCk : Option ProtoChainKeyData) (curBs : List (BitVec 8)) (remBytes : Nat)
    (hfit : curBs.length + ((encodeOptChainKey optCk).length + remBytes) ≤ cap)
    (Frame : SepProp) (r0 : BitVec 64)
    (hk : ∀ r0' : BitVec 64,
      (OptProtoChainKeyOwn block (chainPtr + 72#64) dq optCk ∗
       VecU8CapOwn vecPtr bufPtr cap (curBs ++ encodeOptChainKey optCk) ∗ Frame) ⊢
      SE3 22 [.int .w64 r0', .int .w64 vecPtr, .int .w64 chainPtr]) :
    (OptProtoChainKeyOwn block (chainPtr + 72#64) dq optCk ∗ VecU8CapOwn vecPtr bufPtr cap curBs ∗ Frame) ⊢
      SE3 8 [.int .w64 r0, .int .w64 vecPtr, .int .w64 chainPtr] := by
  have hc63 := hv.2.2.1; have hc64 : cap < 2 ^ 64 := by omega
  cases optCk with
  | none =>
    dsimp only [OptProtoChainKeyOwn]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun tail => ?_
    rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hb32, ht24⟩ => ?_
    prog_enter; prog_steps_block
    prog_branch
    refine Entails.trans ?_ (hk _)
    dsimp only [encodeOptChainKey, OptProtoChainKeyOwn]; rw [List.append_nil]
    refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepExists_intro _ tail))
    refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left ⟨hb32, ht24⟩ Entails.rfl))
    sep_perm
  | some ck =>
    dsimp only [OptProtoChainKeyOwn]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun ckPad => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hb32, hpad4⟩ => ?_
    refine entails_open_vec (block := block) (ptr := chainPtr + 72#64) (dq := dq) (xs := ck.key)
      (by sep_perm) fun fCap fBuf ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    let CkFlat : SepProp :=
      ptsToU64 (chainPtr + 72#64) dq (BitVec.ofNat 64 fCap) ∗ ptsToU64 (chainPtr + 80#64) dq fBuf ∗
      ptsToU64 (chainPtr + 88#64) dq (BitVec.ofNat 64 ck.key.length) ∗ VecDataRest block fBuf dq fCap ck.key ∗
      ptsToU32 (chainPtr + 96#64) dq ck.index ∗ ptsTo (chainPtr + 100#64) dq ckPad
    have hpackCk : CkFlat ⊢ OptProtoChainKeyOwn block (chainPtr + 72#64) dq (some ck) := by
      dsimp only [CkFlat, OptProtoChainKeyOwn]
      refine Entails.trans ?_ (sepExists_intro _ ckPad)
      refine pure_sepConj_intro_left ⟨hb32, hpad4⟩ ?_
      have hvec := rustVec_repack block (chainPtr + 72#64) fBuf dq fCap ck.key ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hvec ⊢; sep_rw [hvec]; sep_perm
    have hck_fit : curBs.length + (1 + varintLen (BitVec.ofNat 64 (encodeChainKey ck).length) +
        (encodeChainKey ck).length) ≤ cap := by
      simp only [encodeOptChainKey, encodeDelimited, List.length_append, List.length_singleton,
        SessionEncode1.encodeVarint_length] at hfit; omega
    have hck_len : (encodeChainKey ck).length =
        u32Proto3FieldLen ck.index + bytesProto3FieldLen ck.key.length := by
      simp [encodeChainKey, SessionEncode1.encodeProto3U32_length, SessionEncode1.encodeProto3Bytes_length]
    let bsHdr := curBs ++ [0x1a#8] ++ encodeVarint (BitVec.ofNat 64 (encodeChainKey ck).length)
    let bs1 := bsHdr ++ encodeProto3U32 0x08#8 ck.index
    have hbsHdr_fit : bsHdr.length + (encodeChainKey ck).length ≤ cap := by
      simp only [bsHdr, List.length_append, List.length_singleton, SessionEncode1.encodeVarint_length]; omega
    have hfit_vl : curBs.length + 1 + (encodeVarint (BitVec.ofNat 64 (encodeChainKey ck).length)).length ≤ cap := by
      rw [SessionEncode1.encodeVarint_length]; omega
    suffices hk18 : ∀ r0' : BitVec 64,
        (CkFlat ∗ VecU8CapOwn vecPtr bufPtr cap bs1 ∗ Frame) ⊢
        SE3 18 [.int .w64 r0', .int .w64 vecPtr, .int .w64 chainPtr, .int .w64 (BitVec.ofNat 64 ck.key.length)] by
      have hk16 : ck.index ≠ 0#32 →
          (CkFlat ∗ VecU8CapOwn vecPtr bufPtr cap bsHdr ∗ Frame) ⊢
          SE3 16 [.int .w64 vecPtr, .int .w64 chainPtr, .int .w64 (BitVec.ofNat 64 ck.key.length),
            .int .w64 (ck.index.zeroExtend 64)] := by
        intro hnz_i
        have hfit_i : bsHdr.length + 1 + (encodeVarint (ck.index.zeroExtend 64)).length ≤ cap := by
          have : u32Proto3FieldLen ck.index = 1 + varintLen (ck.index.zeroExtend 64) := by
            simp [u32Proto3FieldLen, hnz_i]
          rw [SessionEncode1.encodeVarint_length]; omega
        v5_push_tag_varint vecPtr, bufPtr, cap, 0x08#8, (ck.index.zeroExtend 64), bsHdr, hv
        refine Entails.trans ?_ (hk18 _)
        rw [show (bsHdr ++ [0x08#8]) ++ encodeVarint (ck.index.zeroExtend 64) = bs1 by
          simp [bs1, encodeProto3U32, hnz_i, List.append_assoc]]; sep_perm
      have hk_after_len :
          (ck.key.length ≠ 0 →
            (CkFlat ∗ VecU8CapOwn vecPtr bufPtr cap (curBs ++ [0x1a#8]) ∗ Frame) ⊢
            SE3 12 [.int .w64 vecPtr, .int .w64 chainPtr, .int .w64 (BitVec.ofNat 64 ck.key.length),
              .int .w64 (ck.index.zeroExtend 64), .int .w64 (BitVec.ofNat 64 (u32Proto3FieldLen ck.index))]) ∧
          (ck.key.length = 0 →
            (CkFlat ∗ VecU8CapOwn vecPtr bufPtr cap (curBs ++ [0x1a#8]) ∗ Frame) ⊢
            SE3 15 [.int .w64 vecPtr, .int .w64 chainPtr, .int .w64 (BitVec.ofNat 64 ck.key.length),
              .int .w64 (ck.index.zeroExtend 64), .int .w64 (BitVec.ofNat 64 (u32Proto3FieldLen ck.index))]) := by
        constructor
        · intro hnz_k
          have hbkLt : 1 + varintLen (BitVec.ofNat 64 ck.key.length) + ck.key.length < 2 ^ 64 := by
            have : bytesProto3FieldLen ck.key.length = 1 + varintLen (BitVec.ofNat 64 ck.key.length) + ck.key.length := by
              simp [bytesProto3FieldLen, hnz_k]
            omega
          prog_enter; prog_steps_block
          rw [hw_bytes_field_len_v5 hbkLt,
            show BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 ck.key.length) + ck.key.length) =
              BitVec.ofNat 64 (bytesProto3FieldLen ck.key.length) by simp [bytesProto3FieldLen, hnz_k],
            bv_ofNat_add (by omega),
            show BitVec.ofNat 64 (bytesProto3FieldLen ck.key.length + u32Proto3FieldLen ck.index) =
              BitVec.ofNat 64 (encodeChainKey ck).length by rw [hck_len]; congr 1; omega]
          refine Entails.trans (by sep_perm) <|
            wp_call_varint (vecPtr := vecPtr) (bufPtr := bufPtr) (cap := cap)
              (val := BitVec.ofNat 64 (encodeChainKey ck).length) (bs := curBs ++ [0x1a#8]) rfl
              (by simp only [List.length_append, List.length_singleton]; omega) fun _ => ?_
          prog_steps_block; prog_branch
          · rename_i hne_i
            have hnz_i : ck.index ≠ 0#32 := by simpa [bne_iff_ne] using hne_i
            exact Entails.trans (by dsimp only [bsHdr]; sep_perm) (hk16 hnz_i)
          · rename_i heq_i
            have hz_i : ck.index = 0#32 := by simpa [bne_iff_ne] using heq_i
            prog_enter; prog_term
            exact Entails.trans (by rw [show bs1 = bsHdr by simp [bs1, encodeProto3U32, hz_i]]; dsimp only [bsHdr]; sep_perm) (hk18 _)
        · intro hz_k
          prog_enter; prog_steps_block
          rw [show BitVec.ofNat 64 (u32Proto3FieldLen ck.index) = BitVec.ofNat 64 (encodeChainKey ck).length by
            rw [hck_len]; simp [bytesProto3FieldLen, hz_k]]
          refine Entails.trans (by sep_perm) <|
            wp_call_varint (vecPtr := vecPtr) (bufPtr := bufPtr) (cap := cap)
              (val := BitVec.ofNat 64 (encodeChainKey ck).length) (bs := curBs ++ [0x1a#8]) rfl
              (by simp only [List.length_append, List.length_singleton]; omega) fun _ => ?_
          prog_steps_block; prog_branch
          · rename_i heq_i
            have hz_i : ck.index = 0#32 := by simpa [beq_iff_eq] using heq_i
            exact Entails.trans (by rw [show bs1 = bsHdr by simp [bs1, encodeProto3U32, hz_i]]; dsimp only [bsHdr]; sep_perm) (hk18 _)
          · rename_i hne_i
            have hnz_i : ck.index ≠ 0#32 := by simpa [beq_iff_eq] using hne_i
            exact Entails.trans (by dsimp only [bsHdr]; sep_perm) (hk16 hnz_i)
      prog_enter; prog_steps_block
      prog_branch
      prog_enter
      refine Entails.trans (by sep_rw [vecU8CapOwn_drop_pure (cap := cap) curBs (by omega)]; exact Entails.rfl) ?_
      prog_steps_block; prog_branch
      prog_enter; prog_steps_block
      refine Entails.trans (by dsimp only [ProofLib.V4.Val.encodeLE]; sep_rw [vecU8CapOwn_close_byte_u8 curBs 0x1a#8 hv (by omega)]; exact Entails.rfl) ?_
      prog_branch
      · rename_i hz_i
        have hz : ck.index = 0#32 := by simpa [beq_iff_eq] using hz_i
        have h0 : BitVec.ofNat 64 (u32Proto3FieldLen ck.index) = 0#64 := by simp [u32Proto3FieldLen, hz]
        dsimp only [CkFlat] at hk_after_len; rw [h0] at hk_after_len
        prog_enter; prog_steps_block; prog_branch
        · rename_i hne_k
          exact Entails.trans (by sep_perm)
            (hk_after_len.1 ((ofNat64_ne_zero_iff (by omega)).mp hne_k))
        · rename_i heq_k
          have hz_k : ck.key.length = 0 := by
            by_contra hne; exact heq_k ((ofNat64_ne_zero_iff (by omega)).mpr hne)
          exact Entails.trans (by sep_perm) (hk_after_len.2 hz_k)
      · rename_i hnz_i
        have hnz : ck.index ≠ 0#32 := by simpa [beq_iff_eq] using hnz_i
        dsimp only [CkFlat] at hk_after_len
        prog_enter; prog_steps_block
        rw [hw_varint_plus_one_v5,
          show BitVec.ofNat 64 (1 + varintLen (ck.index.zeroExtend 64)) =
            BitVec.ofNat 64 (u32Proto3FieldLen ck.index) by simp [u32Proto3FieldLen, hnz]]
        prog_branch
        · rename_i hz_k
          exact Entails.trans (by sep_perm)
            (hk_after_len.2 ((ofNat64_eq_zero_iff (by omega)).mp hz_k))
        · rename_i hnz_k
          exact Entails.trans (by sep_perm)
            (hk_after_len.1 (fun hz => by simp [hz] at hnz_k))
    intro _
    have hbs1_fit : bs1.length + (encodeProto3Bytes 0x12#8 ck.key).length ≤ cap := by
      simp only [bs1, List.length_append, SessionEncode1.encodeProto3U32_length,
        SessionEncode1.encodeProto3Bytes_length]; omega
    have hout : bs1 ++ encodeProto3Bytes 0x12#8 ck.key = curBs ++ encodeOptChainKey (some ck) := by
      simp [bs1, bsHdr, encodeDelimited, encodeChainKey, encodeOptChainKey, List.append_assoc]
    prog_enter; prog_steps_block; prog_branch
    · rename_i hz_k
      have hz : ck.key.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hz_k
      refine Entails.trans ?_ (hk _)
      rw [show bs1 = curBs ++ encodeOptChainKey (some ck) by rw [← hout]; simp [encodeProto3Bytes, hz]]
      sep_rw [hpackCk]; sep_perm
    · rename_i hnz_k
      have hnz : ck.key.length ≠ 0 := fun hz => by simp [hz] at hnz_k
      dsimp only [CkFlat]
      v5_bytes_body block, dq, vecPtr, bufPtr, cap, 0x12#8, ck.key, bs1, hnz, hbs1_fit, hv,
        fCap, fBuf, hfLe, hf63, hfBnd
      refine Entails.trans ?_ (hk _)
      rw [show ((bs1 ++ [0x12#8]) ++ encodeVarint (BitVec.ofNat 64 ck.key.length)) ++ ck.key =
        curBs ++ encodeOptChainKey (some ck) by
        rw [← hout]; simp [encodeProto3Bytes, hnz, List.append_assoc]]
      dsimp only [CkFlat] at hpackCk; sep_rw [hpackCk]; sep_perm

private theorem prost_encode_chain_mk_tail (curPtr endPtr : BitVec 64) (hv : VecCapFacts vecPtr bufPtr cap)
    (mk0 : ProtoMessageKeyData) (mkPad : List (BitVec 8)) (bs3 : List (BitVec 8))
    (hfit3 : bs3.length + ((encodeProto3Bytes 0x22#8 mk0.iv).length + (encodeProto3Bytes 0x2a#8 mk0.seed).length) ≤ cap)
    (Frame : SepProp) (r0 : BitVec 64)
    (hk25 : ∀ r0' : BitVec 64,
      (RustVecU8Own block curPtr dq mk0.cipherKey ∗ RustVecU8Own block (curPtr + 24#64) dq mk0.macKey ∗
       RustVecU8Own block (curPtr + 48#64) dq mk0.iv ∗ RustVecU8Own block (curPtr + 72#64) dq mk0.seed ∗
       ptsToU32 (curPtr + 96#64) dq mk0.index ∗ ptsTo (curPtr + 100#64) dq mkPad ∗
       VecU8CapOwn vecPtr bufPtr cap (bs3 ++ encodeProto3Bytes 0x22#8 mk0.iv ++ encodeProto3Bytes 0x2a#8 mk0.seed) ∗ Frame) ⊢
      SE3 25 [.int .w64 r0', .int .w64 vecPtr, .int .w64 curPtr, .int .w64 endPtr,
        .int .w64 0x22#64, .int .w64 0x08#64, .int .w64 0x1a#64, .int .w64 0x12#64]) :
    (RustVecU8Own block curPtr dq mk0.cipherKey ∗ RustVecU8Own block (curPtr + 24#64) dq mk0.macKey ∗
     RustVecU8Own block (curPtr + 48#64) dq mk0.iv ∗ RustVecU8Own block (curPtr + 72#64) dq mk0.seed ∗
     ptsToU32 (curPtr + 96#64) dq mk0.index ∗ ptsTo (curPtr + 100#64) dq mkPad ∗
     VecU8CapOwn vecPtr bufPtr cap bs3 ∗ Frame) ⊢
      SE3 38 [.int .w64 r0, .int .w64 vecPtr, .int .w64 curPtr, .int .w64 endPtr,
        .int .w64 0x22#64, .int .w64 0x08#64, .int .w64 0x1a#64, .int .w64 0x12#64] := by
  let bs4 := bs3 ++ encodeProto3Bytes 0x22#8 mk0.iv
  suffices hk42 : ∀ r0' : BitVec 64,
      (RustVecU8Own block curPtr dq mk0.cipherKey ∗ RustVecU8Own block (curPtr + 24#64) dq mk0.macKey ∗
       RustVecU8Own block (curPtr + 48#64) dq mk0.iv ∗ RustVecU8Own block (curPtr + 72#64) dq mk0.seed ∗
       ptsToU32 (curPtr + 96#64) dq mk0.index ∗ ptsTo (curPtr + 100#64) dq mkPad ∗
       VecU8CapOwn vecPtr bufPtr cap bs4 ∗ Frame) ⊢
      SE3 42 [.int .w64 r0', .int .w64 vecPtr, .int .w64 curPtr, .int .w64 endPtr,
        .int .w64 0x22#64, .int .w64 0x08#64, .int .w64 0x1a#64, .int .w64 0x12#64] by
    dsimp only [bs4] at hk42 ⊢
    v5_bytes_field block, dq, vecPtr, bufPtr, cap, (curPtr + 48#64), 0x22#8, mk0.iv, bs3,
      (by omega), hv, (hk42 _)
  intro _
  v5_bytes_field block, dq, vecPtr, bufPtr, cap, (curPtr + 72#64), 0x2a#8, mk0.seed, bs4,
    (by simp only [bs4, List.length_append]; omega), hv, (hk25 _)

private theorem prost_encode_chain_mk_step (curPtr endPtr : BitVec 64) (hv : VecCapFacts vecPtr bufPtr cap)
    (mk0 : ProtoMessageKeyData) (curBs : List (BitVec 8))
    (hfit : curBs.length + (encodeDelimited 0x22#8 (encodeMessageKey mk0)).length ≤ cap)
    (Frame : SepProp)
    (hk25 : ∀ r0' : BitVec 64,
      (ProtoMessageKeyOwn block curPtr dq mk0 ∗
       VecU8CapOwn vecPtr bufPtr cap (curBs ++ encodeDelimited 0x22#8 (encodeMessageKey mk0)) ∗ Frame) ⊢
      SE3 25 [.int .w64 r0', .int .w64 vecPtr, .int .w64 curPtr, .int .w64 endPtr,
        .int .w64 0x22#64, .int .w64 0x08#64, .int .w64 0x1a#64, .int .w64 0x12#64]) :
    (ProtoMessageKeyOwn block curPtr dq mk0 ∗ VecU8CapOwn vecPtr bufPtr cap curBs ∗ Frame) ⊢
      SE3 26 [.int .w64 vecPtr, .int .w64 curPtr, .int .w64 endPtr,
        .int .w64 0x22#64, .int .w64 0x08#64, .int .w64 0x1a#64, .int .w64 0x12#64] := by
  have hc63 := hv.2.2.1; have hc64 : cap < 2 ^ 64 := by omega
  have hmk_len : (encodeMessageKey mk0).length = protoMessageKeyEncodedLen mk0 := encodeMessageKey_length mk0
  have hmk_fit : curBs.length + (1 + varintLen (BitVec.ofNat 64 (protoMessageKeyEncodedLen mk0)) +
      protoMessageKeyEncodedLen mk0) ≤ cap := by
    simp only [encodeDelimited, List.length_append, List.length_singleton,
      SessionEncode1.encodeVarint_length, hmk_len] at hfit; omega
  have hmk_lt64 : protoMessageKeyEncodedLen mk0 < 2 ^ 64 := by omega
  prog_enter
  refine Entails.trans (by sep_rw [vecU8CapOwn_drop_pure (cap := cap) curBs (by omega)]; exact Entails.rfl) ?_
  prog_steps_block; prog_branch
  prog_enter; prog_steps_block
  refine Entails.trans (by dsimp only [ProofLib.V4.Val.encodeLE]; sep_rw [vecU8CapOwn_close_byte_u8 curBs 0x22#8 hv (by omega)]; exact Entails.rfl) ?_
  refine Entails.trans (by sep_perm) <|
    wp_call_mk_len (block := block) (ptr := curPtr) (dq := dq) (mk := mk0) rfl hmk_lt64 ?_
  prog_steps_block
  refine Entails.trans (by sep_perm) <|
    wp_call_varint (vecPtr := vecPtr) (bufPtr := bufPtr) (cap := cap)
      (val := BitVec.ofNat 64 (protoMessageKeyEncodedLen mk0)) (bs := curBs ++ [0x22#8]) rfl
      (by simp only [List.length_append, List.length_singleton, SessionEncode1.encodeVarint_length]; omega) fun _ => ?_
  let bsHdr := (curBs ++ [0x22#8]) ++ encodeVarint (BitVec.ofNat 64 (protoMessageKeyEncodedLen mk0))
  refine Entails.trans (by sep_perm : (VecU8CapOwn vecPtr bufPtr cap bsHdr ∗ ProtoMessageKeyOwn block curPtr dq mk0 ∗ Frame) ⊢
    ProtoMessageKeyOwn block curPtr dq mk0 ∗ VecU8CapOwn vecPtr bufPtr cap bsHdr ∗ Frame) ?_
  dsimp only [ProtoMessageKeyOwn]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun mkPad => ?_
  rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hcur104, hpad4⟩ => ?_
  let MkFields : SepProp :=
    RustVecU8Own block curPtr dq mk0.cipherKey ∗ RustVecU8Own block (curPtr + 24#64) dq mk0.macKey ∗
    RustVecU8Own block (curPtr + 48#64) dq mk0.iv ∗ RustVecU8Own block (curPtr + 72#64) dq mk0.seed ∗
    ptsToU32 (curPtr + 96#64) dq mk0.index ∗ ptsTo (curPtr + 100#64) dq mkPad
  have hpackMk : MkFields ⊢ ProtoMessageKeyOwn block curPtr dq mk0 := by
    dsimp only [MkFields, ProtoMessageKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ mkPad)
    exact pure_sepConj_intro_left ⟨hcur104, hpad4⟩ (by sep_perm)
  let bs1 := bsHdr ++ encodeProto3U32 0x08#8 mk0.index
  let bs2 := bs1 ++ encodeProto3Bytes 0x12#8 mk0.cipherKey
  let bs3 := bs2 ++ encodeProto3Bytes 0x1a#8 mk0.macKey
  have hbs1_len : bs1.length + ((encodeProto3Bytes 0x12#8 mk0.cipherKey).length +
      (encodeProto3Bytes 0x1a#8 mk0.macKey).length + (encodeProto3Bytes 0x22#8 mk0.iv).length +
      (encodeProto3Bytes 0x2a#8 mk0.seed).length) ≤ cap := by
    simp only [bs1, bsHdr, protoMessageKeyEncodedLen, List.length_append, List.length_singleton,
      SessionEncode1.encodeVarint_length, SessionEncode1.encodeProto3U32_length,
      SessionEncode1.encodeProto3Bytes_length] at hmk_fit ⊢; omega
  suffices hk30 : ∀ r0' : BitVec 64,
      (MkFields ∗ VecU8CapOwn vecPtr bufPtr cap bs1 ∗ Frame) ⊢
      SE3 30 [.int .w64 r0', .int .w64 vecPtr, .int .w64 curPtr, .int .w64 endPtr,
        .int .w64 0x22#64, .int .w64 0x08#64, .int .w64 0x1a#64, .int .w64 0x12#64] by
    prog_steps_block; prog_branch
    · rename_i hidx0
      have hz_i : mk0.index = 0#32 := by simpa [beq_iff_eq] using hidx0
      exact Entails.trans (by rw [show bs1 = bsHdr by simp [bs1, encodeProto3U32, hz_i]]; dsimp only [MkFields, bsHdr]; sep_perm) (hk30 _)
    · rename_i hidx0
      have hnz_i : mk0.index ≠ 0#32 := by simpa [beq_iff_eq] using hidx0
      have hfit_i : bsHdr.length + 1 + (encodeVarint (mk0.index.zeroExtend 64)).length ≤ cap := by
        have : (encodeProto3U32 0x08#8 mk0.index).length = 1 + (encodeVarint (mk0.index.zeroExtend 64)).length := by
          simp [encodeProto3U32, hnz_i]; omega
        simp only [bs1, List.length_append] at hbs1_len; omega
      v5_push_tag_varint vecPtr, bufPtr, cap, 0x08#8, (mk0.index.zeroExtend 64), bsHdr, hv
      exact Entails.trans (by
        rw [show (bsHdr ++ [0x08#8]) ++ encodeVarint (mk0.index.zeroExtend 64) = bs1 by
          simp [bs1, encodeProto3U32, hnz_i, List.append_assoc]]
        dsimp only [MkFields]; sep_perm) (hk30 _)
  intro _
  suffices hk34 : ∀ r0' : BitVec 64,
      (MkFields ∗ VecU8CapOwn vecPtr bufPtr cap bs2 ∗ Frame) ⊢
      SE3 34 [.int .w64 r0', .int .w64 vecPtr, .int .w64 curPtr, .int .w64 endPtr,
        .int .w64 0x22#64, .int .w64 0x08#64, .int .w64 0x1a#64, .int .w64 0x12#64] by
    dsimp only [MkFields, bs2] at hk34 ⊢
    v5_bytes_field block, dq, vecPtr, bufPtr, cap, curPtr, 0x12#8, mk0.cipherKey, bs1, (by omega), hv, (hk34 _)
  intro _
  suffices hk38 : ∀ r0' : BitVec 64,
      (MkFields ∗ VecU8CapOwn vecPtr bufPtr cap bs3 ∗ Frame) ⊢
      SE3 38 [.int .w64 r0', .int .w64 vecPtr, .int .w64 curPtr, .int .w64 endPtr,
        .int .w64 0x22#64, .int .w64 0x08#64, .int .w64 0x1a#64, .int .w64 0x12#64] by
    dsimp only [MkFields, bs3] at hk38 ⊢
    v5_bytes_field block, dq, vecPtr, bufPtr, cap, (curPtr + 24#64), 0x1a#8, mk0.macKey, bs2,
      (by simp only [bs2, List.length_append]; omega), hv, (hk38 _)
  intro r0'
  have hout : bs3 ++ encodeProto3Bytes 0x22#8 mk0.iv ++ encodeProto3Bytes 0x2a#8 mk0.seed =
      curBs ++ encodeDelimited 0x22#8 (encodeMessageKey mk0) := by
    simp [bs3, bs2, bs1, bsHdr, encodeDelimited, encodeMessageKey, ← hmk_len, List.append_assoc]
  refine Entails.trans (by dsimp only [MkFields]; sep_perm) <|
    prost_encode_chain_mk_tail pl block dq vecPtr bufPtr cap ab post curPtr endPtr hv mk0 mkPad bs3
      (by simp only [bs3, bs2, List.length_append]; omega) Frame r0' fun r0'' => ?_
  refine Entails.trans ?_ (hk25 r0'')
  rw [hout]; dsimp only [MkFields] at hpackMk; sep_rw [hpackMk]; sep_perm

private theorem prost_encode_chain_mk_loop (hv : VecCapFacts vecPtr bufPtr cap) :
    ∀ (mks : List ProtoMessageKeyData) (mk0 : ProtoMessageKeyData)
      (curPtr : BitVec 64) (curBs : List (BitVec 8)) (Frame : SepProp),
      104 * (mk0 :: mks).length < 2 ^ 64 →
      curPtr.toNat + 104 * (mk0 :: mks).length ≤ 2 ^ 64 →
      curBs.length + (encodeMessageKeyList (mk0 :: mks)).length ≤ cap →
      (∀ r0' : BitVec 64,
        (ProtoMessageKeySliceOwn block curPtr dq (mk0 :: mks) ∗
         VecU8CapOwn vecPtr bufPtr cap (curBs ++ encodeMessageKeyList (mk0 :: mks)) ∗ Frame) ⊢
        SE3 59 [.int .w64 r0']) →
      (ProtoMessageKeySliceOwn block curPtr dq (mk0 :: mks) ∗ VecU8CapOwn vecPtr bufPtr cap curBs ∗ Frame) ⊢
        SE3 26 [.int .w64 vecPtr, .int .w64 curPtr,
          .int .w64 (curPtr + BitVec.ofNat 64 (104 * (mk0 :: mks).length)),
          .int .w64 0x22#64, .int .w64 0x08#64, .int .w64 0x1a#64, .int .w64 0x12#64] := by
  intro mks; induction mks with
  | nil =>
    intro mk0 curPtr curBs Frame _ _ hfit hk
    refine Entails.trans (by dsimp only [ProtoMessageKeySliceOwn]; sep_perm) <|
      prost_encode_chain_mk_step pl block dq vecPtr bufPtr cap ab post curPtr
        (curPtr + BitVec.ofNat 64 (104 * [mk0].length)) hv mk0 curBs
        (by simpa [encodeMessageKeyList] using hfit) (emp ∗ Frame) fun _ => ?_
    prog_enter; prog_steps_block
    prog_branch
    exact Entails.trans (by dsimp only [ProtoMessageKeySliceOwn, encodeMessageKeyList]; rw [List.append_nil]; sep_perm) (hk _)
  | cons mk1 rest ih =>
    intro mk0 curPtr curBs Frame hr hbnd hfit hk
    have hfit0 : curBs.length + (encodeDelimited 0x22#8 (encodeMessageKey mk0)).length ≤ cap := by
      simp only [encodeMessageKeyList, List.length_append] at hfit; omega
    refine Entails.trans (by dsimp only [ProtoMessageKeySliceOwn]; sep_perm) <|
      prost_encode_chain_mk_step pl block dq vecPtr bufPtr cap ab post curPtr
        (curPtr + BitVec.ofNat 64 (104 * (mk0 :: mk1 :: rest).length)) hv mk0 curBs hfit0
        (ProtoMessageKeySliceOwn block (curPtr + 104#64) dq (mk1 :: rest) ∗ Frame) fun _ => ?_
    prog_enter; prog_steps_block
    prog_branch
    rw [List.length_cons, step_ptr_104_end_eq curPtr (restLen := (mk1 :: rest).length)]
    let nextBs := curBs ++ encodeDelimited 0x22#8 (encodeMessageKey mk0)
    have hcat : nextBs ++ encodeMessageKeyList (mk1 :: rest) = curBs ++ encodeMessageKeyList (mk0 :: mk1 :: rest) := by
      simp [nextBs, encodeMessageKeyList, List.append_assoc]
    refine Entails.trans (by sep_perm) <|
      ih mk1 (curPtr + 104#64) nextBs (ProtoMessageKeyOwn block curPtr dq mk0 ∗ Frame)
        (by simp at hr ⊢; omega)
        (step_ptr_104_bnd (curPtr := curPtr) (restLen := (mk1 :: rest).length) (by simp) (by simp at hbnd ⊢; omega))
        (by simp only [nextBs, encodeMessageKeyList, List.length_append] at hfit ⊢; omega)
        (fun r0' => Entails.trans (by rw [hcat]; dsimp only [ProtoMessageKeySliceOwn]; sep_perm) (hk r0'))

private theorem prost_encode_chain_mks_tail (chainPtr : BitVec 64) (hv : VecCapFacts vecPtr bufPtr cap)
    (ch : ProtoChainData) (hch104 : chainPtr.toNat + 104 ≤ 2 ^ 64)
    (bs3 outBs : List (BitVec 8)) (hout_all : bs3 ++ encodeMessageKeyList ch.messageKeys = outBs)
    (hfit : bs3.length + (encodeMessageKeyList ch.messageKeys).length ≤ cap) (r0 : BitVec 64)
    (hpost : ∀ r0' : BitVec 64,
      (ProtoChainOwn block chainPtr dq ch ∗ VecU8CapOwn vecPtr bufPtr cap outBs) ⊢
        post [.int .w64 r0']) :
    (OptProtoChainKeyOwn block (chainPtr + 72#64) dq ch.chainKey ∗ VecU8CapOwn vecPtr bufPtr cap bs3 ∗
      RustVecU8Own block chainPtr dq ch.senderRatchetKey ∗
      RustVecU8Own block (chainPtr + 24#64) dq ch.senderRatchetKeyPrivate ∗
      VecProtoMessageKeyOwn block (chainPtr + 48#64) dq ch.messageKeys) ⊢
      SE3 22 [.int .w64 r0, .int .w64 vecPtr, .int .w64 chainPtr] := by
  have hc63 := hv.2.2.1; have hc64 : cap < 2 ^ 64 := by omega
  refine Entails.trans (by sep_perm :
    (OptProtoChainKeyOwn block (chainPtr + 72#64) dq ch.chainKey ∗ VecU8CapOwn vecPtr bufPtr cap bs3 ∗
      RustVecU8Own block chainPtr dq ch.senderRatchetKey ∗
      RustVecU8Own block (chainPtr + 24#64) dq ch.senderRatchetKeyPrivate ∗
      VecProtoMessageKeyOwn block (chainPtr + 48#64) dq ch.messageKeys) ⊢
    VecProtoMessageKeyOwn block (chainPtr + 48#64) dq ch.messageKeys ∗
      OptProtoChainKeyOwn block (chainPtr + 72#64) dq ch.chainKey ∗ VecU8CapOwn vecPtr bufPtr cap bs3 ∗
      RustVecU8Own block chainPtr dq ch.senderRatchetKey ∗
      RustVecU8Own block (chainPtr + 24#64) dq ch.senderRatchetKeyPrivate) ?_
  dsimp only [VecProtoMessageKeyOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun mkCap => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun mkBuf => ?_
  rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun hmkBnd => ?_
  have hpackCh :
      (ptsToU64 (chainPtr + 48#64) dq (BitVec.ofNat 64 mkCap) ∗ ptsToU64 (chainPtr + 56#64) dq mkBuf ∗
       ptsToU64 (chainPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
       (if mkCap = 0 then emp else ProtoMessageKeySliceOwn block mkBuf dq ch.messageKeys ∗
         (if dq = .full then ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * ch.messageKeys.length))
            (104 * (mkCap - ch.messageKeys.length)) ∗ block mkBuf (104 * mkCap) else emp)) ∗
       RustVecU8Own block chainPtr dq ch.senderRatchetKey ∗
       RustVecU8Own block (chainPtr + 24#64) dq ch.senderRatchetKeyPrivate ∗
       OptProtoChainKeyOwn block (chainPtr + 72#64) dq ch.chainKey) ⊢ ProtoChainOwn block chainPtr dq ch := by
    dsimp only [ProtoChainOwn, VecProtoMessageKeyOwn]; refine pure_sepConj_intro_left hch104 ?_
    refine Entails.trans ?_ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_mono_left _ (sepExists_intro _ mkCap))))
    refine Entails.trans ?_ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_mono_left _ (sepExists_intro _ mkBuf))))
    refine Entails.trans ?_ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left hmkBnd Entails.rfl))))
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  cases hmks : ch.messageKeys with
  | nil =>
    simp only [hmks, List.length_nil] at hmkBnd hout_all hpackCh ⊢
    rw [encodeMessageKeyList, List.append_nil] at hout_all
    generalize htail : (if mkCap = 0 then emp else ProtoMessageKeySliceOwn block mkBuf dq [] ∗
      (if dq = .full then ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * 0))
        (104 * (mkCap - 0)) ∗ block mkBuf (104 * mkCap) else emp)) = MkTail at hpackCh ⊢
    prog_enter; prog_steps_block; prog_enter; prog_steps_block
    refine Entails.trans ?_ (hpost _); rw [hout_all]; sep_rw [hpackCh]; sep_perm
  | cons mk0 mksRest =>
    have hmkCap_ne : mkCap ≠ 0 := by simp [hmks] at hmkBnd; omega
    simp only [hmks, hmkCap_ne, ↓reduceIte] at hmkBnd hout_all hpackCh ⊢
    prog_enter; prog_steps_block; prog_branch
    prog_enter; prog_pure_n 3; prog_load; prog_pure_n 6; prog_term
    rw [show mkBuf + BitVec.ofNat 64 (mk0 :: mksRest).length * 104#64 =
        mkBuf + BitVec.ofNat 64 (104 * (mk0 :: mksRest).length) by
      rw [BitVec.add_comm]; exact madd_104_eq mkBuf (by simp [List.length_cons] at hmkBnd ⊢; omega)]
    refine Entails.trans (by sep_perm) <|
      prost_encode_chain_mk_loop pl block dq vecPtr bufPtr cap ab post hv
        mksRest mk0 mkBuf bs3 _ (by simp at hmkBnd ⊢; omega) (by simp at hmkBnd ⊢; omega)
        (by rw [← hmks]; exact hfit) fun _ => ?_
    prog_enter; prog_steps_block
    refine Entails.trans ?_ (hpost _); rw [hout_all]; sep_rw [hpackCh]; sep_perm

private theorem prost_encode_chain_srk_priv (chainPtr : BitVec 64) (hv : VecCapFacts vecPtr bufPtr cap)
    (xs bs1 : List (BitVec 8)) (hfit : bs1.length + (encodeProto3Bytes 0x12#8 xs).length ≤ cap)
    (Frame : SepProp) (r0 : BitVec 64)
    (hk8 : ∀ r0' : BitVec 64,
      (RustVecU8Own block (chainPtr + 24#64) dq xs ∗
       VecU8CapOwn vecPtr bufPtr cap (bs1 ++ encodeProto3Bytes 0x12#8 xs) ∗ Frame) ⊢
      SE3 8 [.int .w64 r0', .int .w64 vecPtr, .int .w64 chainPtr]) :
    (RustVecU8Own block (chainPtr + 24#64) dq xs ∗ VecU8CapOwn vecPtr bufPtr cap bs1 ∗ Frame) ⊢
      SE3 4 [.int .w64 r0, .int .w64 vecPtr, .int .w64 chainPtr] := by
  v5_bytes_field block, dq, vecPtr, bufPtr, cap, (chainPtr + 24#64), 0x12#8, xs, bs1, hfit, hv, (hk8 _)

end Se3

/-! ## 5. Main V5 Proof & Top-Level `P034` Contracts -/

private theorem prost_encode_chain_wp {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32)
    (chainPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (cap : Nat) (bs : List (BitVec 8)) (a0 a1 a2 : BitVec 64) :
    (⌜a0.truncate 32 = tag ∧ a1 = chainPtr ∧ a2 = vecPtr ∧
        bs.length + (encodeChainField tag ch).length ≤ cap⌝ ∗
      ProtoChainOwn block chainPtr dq ch ∗
      VecU8CapOwn vecPtr bufPtr cap bs) ⊢
      wpProgCall arm64V4Arch .erased prostEncodeChainProg (prostEncodeChainExt pl)
        { tlsBase := 0#64 } (fun o _ => onExit o) 5 0
        [.int .w64 a0, .int .w64 a1, .int .w64 a2]
        (fun rets => matchGprList 1 rets (fun _ =>
          ProtoChainOwn block chainPtr dq ch ∗
          VecU8CapOwn vecPtr bufPtr cap (bs ++ encodeChainField tag ch))) := by
  refine pure_sepConj_elim_left fun ⟨htag, hx1, hx2, hfit⟩ => ?_
  subst a1 a2
  refine Entails.trans (AtomSep.sepConj_mono_right _ (vecU8CapOwn_pure vecPtr bufPtr cap bs)) ?_
  rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hv24, _, hpos, hc63, hbne, hbbd⟩ => ?_
  have hv : VecCapFacts vecPtr bufPtr cap := ⟨hv24, hpos, hc63, hbne, hbbd⟩
  have hc64 : cap < 2 ^ 64 := by omega
  let keyVal := ((tag <<< 3) ||| 2#32).zeroExtend 64
  have hch_len_eq : (encodeChainRaw ch).length = protoChainEncodedLen ch := encodeChainRaw_length ch
  have hfit_exp : bs.length + ((encodeVarint keyVal).length +
      (encodeVarint (BitVec.ofNat 64 (encodeChainRaw ch).length)).length +
      (encodeChainRaw ch).length) ≤ cap := by
    simpa [encodeChainField, keyVal, Nat.add_assoc] using hfit
  have hch_lt64 : protoChainEncodedLen ch < 2 ^ 64 := by omega
  let postCh : List Val → SepProp := fun rets => matchGprList 1 rets (fun _ =>
    ProtoChainOwn block chainPtr dq ch ∗
    VecU8CapOwn vecPtr bufPtr cap (bs ++ encodeChainField tag ch))
  refine wpProgCall_enter_noAllocas (A := arm64V4Arch) rfl rfl rfl fun ab _ => ?_
  prog_enter; prog_steps_block
  rw [htag, BitVec.or_comm 2#32 (tag <<< 3)]
  refine wp_call_varint rfl (by dsimp only [keyVal] at hfit_exp; omega) fun _ => ?_
  prog_steps_block; rw [AtomSep.sepConj_comm]
  refine wp_call_chain_len rfl hch_lt64 ?_
  prog_steps_block; rw [← hch_len_eq, AtomSep.sepConj_comm]
  refine wp_call_varint rfl (by dsimp only [keyVal] at hfit_exp; simp only [List.length_append]; omega) fun _ => ?_
  let bs0 := bs ++ encodeVarint keyVal ++ encodeVarint (BitVec.ofNat 64 (encodeChainRaw ch).length)
  let bs1 := bs0 ++ encodeProto3Bytes 0x0a#8 ch.senderRatchetKey
  let bs2 := bs1 ++ encodeProto3Bytes 0x12#8 ch.senderRatchetKeyPrivate
  let bs3 := bs2 ++ encodeOptChainKey ch.chainKey
  have hfit_srk : bs0.length +
      ((encodeProto3Bytes 0x0a#8 ch.senderRatchetKey).length +
       (encodeProto3Bytes 0x12#8 ch.senderRatchetKeyPrivate).length +
       ((encodeOptChainKey ch.chainKey).length + (encodeMessageKeyList ch.messageKeys).length)) ≤ cap := by
    simpa [bs0, encodeChainRaw, List.length_append, Nat.add_assoc] using hfit_exp
  dsimp only [ProtoChainOwn]
  rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun hch104 => ?_
  refine entails_open_vec (block := block) (ptr := chainPtr) (dq := dq) (xs := ch.senderRatchetKey)
    (by sep_perm) fun srkCap srkBuf ⟨hsrk24, hsrkLe, hsrk63, hsrkNe, hsrkBnd⟩ => ?_
  have hrepSrk := rustVec_repack block chainPtr srkBuf dq srkCap ch.senderRatchetKey
    ⟨hsrk24, hsrkLe, hsrk63, hsrkNe, hsrkBnd⟩
  suffices hk4 : ∀ r0' : BitVec 64,
      (RustVecU8Own block chainPtr dq ch.senderRatchetKey ∗
       RustVecU8Own block (chainPtr + 24#64) dq ch.senderRatchetKeyPrivate ∗
       VecProtoMessageKeyOwn block (chainPtr + 48#64) dq ch.messageKeys ∗
       OptProtoChainKeyOwn block (chainPtr + 72#64) dq ch.chainKey ∗ VecU8CapOwn vecPtr bufPtr cap bs1) ⊢
      (SE3Ctx onExit pl ab postCh).wpBlk 4 [.int .w64 r0', .int .w64 vecPtr, .int .w64 chainPtr] by
    prog_steps_block; prog_branch
    · rename_i hz0
      have hz : ch.senderRatchetKey.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hz0
      exact Entails.trans (by rw [show bs1 = bs0 by simp [bs1, encodeProto3Bytes, hz]]; dsimp only [bs0]; sep_rw [hrepSrk]; sep_perm) (hk4 _)
    · rename_i hnz0
      have hnz : ch.senderRatchetKey.length ≠ 0 := fun hz => by simp [hz] at hnz0
      v5_bytes_body block, dq, vecPtr, bufPtr, cap, 0x0a#8, ch.senderRatchetKey, bs0, hnz, (by omega),
        hv, srkCap, srkBuf, hsrkLe, hsrk63, hsrkBnd
      exact Entails.trans (by
        rw [show ((bs0 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 ch.senderRatchetKey.length)) ++ ch.senderRatchetKey = bs1 by
          simp [bs1, encodeProto3Bytes, hnz, List.append_assoc]]
        sep_rw [hrepSrk]; sep_perm) (hk4 _)
  intro r0_4
  refine Entails.trans (by sep_perm) <|
    prost_encode_chain_srk_priv pl block dq vecPtr bufPtr cap ab postCh chainPtr hv
      ch.senderRatchetKeyPrivate bs1 (by simp only [bs1, List.length_append]; omega) _ r0_4 fun r0_8 => ?_
  refine Entails.trans (by dsimp only [bs2]; sep_perm) <|
    prost_encode_chain_opt_ck pl block dq vecPtr bufPtr cap ab postCh chainPtr hv ch.chainKey bs2
      (encodeMessageKeyList ch.messageKeys).length (by simp only [bs2, bs1, List.length_append]; omega) _ r0_8 fun r0'' => ?_
  have hout_all : bs3 ++ encodeMessageKeyList ch.messageKeys = bs ++ encodeChainField tag ch := by
    simp [bs3, bs2, bs1, bs0, keyVal, encodeChainField, encodeChainRaw, List.append_assoc]
  exact Entails.trans (by sep_perm) <|
    prost_encode_chain_mks_tail pl block dq vecPtr bufPtr cap ab postCh chainPtr hv ch hch104 bs3
      (bs ++ encodeChainField tag ch) hout_all
      (by simp only [bs3, bs2, bs1, List.length_append]; omega) r0'' fun _ => by
        dsimp only [postCh, matchGprList]; exact Entails.rfl

public theorem prost_encode_chain_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32)
    (chainPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded prostEncodeChainAtom pl)
    (hchLen : ctx ⊢ CodeAtomLoaded encLenChainAtom pl) (hmkLen : ctx ⊢ CodeAtomLoaded encLenMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr prostEncodeChainAtom.id) ctx
      (prostEncodeChainSpec block tag chainPtr vecPtr bufPtr dq ch cap bs) := by
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 5) (ccId := 0) (nArgs := 3) (nRets := 1)
    (abiSpec := prostEncodeChainSpec block tag chainPtr vecPtr bufPtr dq ch cap bs)
    (prost_encode_chain_linked m hpl hcode hchLen hmkLen hrt hext)
    rfl (by dsimp [prostEncodeChainStackOf, prostEncodeChainSpec]; decide)
    (fun xs => match xs with
      | [a0, a1, a2] =>
        ⌜a0.truncate 32 = tag ∧ a1 = chainPtr ∧ a2 = vecPtr ∧
          bs.length + (encodeChainField tag ch).length ≤ cap⌝ ∗
        ProtoChainOwn block chainPtr dq ch ∗ VecU8CapOwn vecPtr bufPtr cap bs
      | _ => ⌜False⌝)
    (fun _ _ =>
      ProtoChainOwn block chainPtr dq ch ∗
      VecU8CapOwn vecPtr bufPtr cap (bs ++ encodeChainField tag ch))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hxs
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at hxs
  exact Entails.trans (AtomSep.sepConj_elim_right _ _)
    (prost_encode_chain_wp pl block tag chainPtr vecPtr bufPtr dq ch cap bs a0 a1 a2)

public theorem prost_encode_chain_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32)
    (chainPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr prostEncodeChainAtom.id) ctx
      (prostEncodeChainSpec block tag chainPtr vecPtr bufPtr dq ch cap bs) :=
  prost_encode_chain_atom_ok m block tag chainPtr vecPtr bufPtr dq ch cap bs hpl
    (Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel))
    (Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel))
    (Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)) hrt hext

public theorem prost_encode_chain_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr prostEncodeChainAtom.id)
    (m : MallocngIface onExit pl) (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32)
    (chainPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (prostEncodeChainSpec block tag chainPtr vecPtr bufPtr dq ch cap bs) :=
  hsym ▸ prost_encode_chain_ctx_ok m block tag chainPtr vecPtr bufPtr dq ch cap bs hpl hcodecs hsess hrt hext

end LibsignalBinary.Proofs.Protocol.SessionEncode3
