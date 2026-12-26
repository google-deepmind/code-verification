/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Spqr.ProtoVarint
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgCBase
import GeneratedLean.VDec.SpqrV5EncCt1SentDecomp

/-!
# SPQR v1.6.0 `unchunked::Ct1Sent::encode` (`ProtoEncodeMsgC`)

Proves the pre-reserved `AbiCallOk` contract for `prost::encoding::message::encode` on
`pqrpb::v1_state::unchunked::Ct1Sent` (`msgEncUcCt1SentAtom`, hardcoded tag `1#32`) via
`ProofLib.Arm64.V5`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgC

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac emp ptsTo ptsToU64 ptsToUninit)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (SymId V4Fn Val AllocaId wpBlockTerm)
open ProofLib.V4.L2 (checkRaise checkRaise_sound_term)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64AtomHints Arm64EnvCtx AtomLiveVeneersLoaded
  Arm64AbiLowerSoundTermNoTpidrWith arm64V4Arch
  aapcs64CallConv checkArm64Atom
  atomLiveVeneersLoaded_of_relocs
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg progArch wpProgCall_enter_noAllocas)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked aapcs64GprVals
  arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr arm64ExtSound_withCallFam_abiCallOk_gpr
  arm64ProgLinked_empty abiCallOk_of_wpProgCall_gpr
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (
  encodeVarint encodeKey encodeUint64Field encodeBytesField encodeMessage encodeOptMessage
)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn ProtoAuthenticatorOwn vecNoneNicheWord)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn UnchunkedCt1SentPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (prostEncodedLenSpec)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  SpqrByteVecCapOwn uninit_split_at
  encLenUcCt1SentAtom msgEncAuthenticatorAtom msgEncUcCt1SentAtom encodeVarintAtom
  msgEncUcCt1SentOffs ProtoEncodePlacement ProtoEncodeCodeCtx veneer_none_of_all
  prostEncodeVarintCapSpec prostMsgEncodeFixedTagCapSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (prost_encode_varint_cap_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  VecCapFacts VecHdrFacts VecBody spqrByteVecCapOwn_close_byte
  spqrByteVecCapOwn_close_slice bv64_rem_lt_false bv64_dst_bound bv64_len_toNat
  list_nil_of_bv64_len_eq_zero list_ne_nil_of_bv64_len_ne_zero bytesField_split
  vecBody_of_pos spqrByteVecOwn_pack
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase (
  ctx_code_encode_varint encodeMessage_len_eq bv64_cap_ne_len
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgCBase (
  ctx_code_msg_uc_ct1 encodeUint64Field_zero encodeUint64Field_nonzero
  encodeBytesField_nil cmn_one_ofNat_eq_zero_false
)
open GeneratedLean.VDec.SpqrV5EncCt1SentDecomp (
  spqrEncCt1Sent_ccTable spqrEncCt1Sent_hints spqrEncCt1Sent_l1 spqrEncCt1Sent_l2
)

private def ct1SelfSym : SymId := 10

private def ct1Hints : Arm64AtomHints :=
  { spqrEncCt1Sent_hints with
    blocks := spqrEncCt1Sent_hints.blocks.take 19 ++
      (spqrEncCt1Sent_hints.blocks.drop 19).map fun b => { b with dead := true }
    callees := spqrEncCt1Sent_hints.callees.filter fun c => ([0, 1, 2, 3] : List SymId).contains c.sym }

private def ct1L1 : V4Fn :=
  { spqrEncCt1Sent_l1 with
    blocks := spqrEncCt1Sent_l1.blocks.take 19 ++
      (spqrEncCt1Sent_l1.blocks.drop 19).map fun b => { b with ops := [], term := .unreachable } }

private def ct1L2 : V4Fn :=
  { spqrEncCt1Sent_l2 with
    blocks := spqrEncCt1Sent_l2.blocks.take 19 ++
      (spqrEncCt1Sent_l2.blocks.drop 19).map fun b => { b with ops := [], term := .unreachable } }

private theorem ct1Atom_ok :
    checkArm64Atom msgEncUcCt1SentAtom spqrEncCt1Sent_ccTable ct1Hints ct1L1 = true := by
  decide +kernel

private theorem ct1Raise_ok :
    checkRaise .erased ct1L1 {} ct1L2 = true := by
  decide +kernel

private theorem ct1LiveOffs_ok :
    msgEncUcCt1SentAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if ct1Hints.blocks.any (fun b =>
            !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) then
          msgEncUcCt1SentOffs.contains r.offset
        else true
      else true) = true := by
  decide +kernel

private theorem ct1LiveVeneers_ok {pl : LinkPlacement} {ctx : SepProp}
    (hpl : ProtoEncodePlacement pl) :
    ctx ⊢ AtomLiveVeneersLoaded msgEncUcCt1SentAtom ct1Hints pl := by
  refine AtomSep.Entails.trans (by ipm enter as _; ipm frame!) (atomLiveVeneersLoaded_of_relocs ?_)
  intro r hr hkind hlive
  have hall := List.all_eq_true.mp ct1LiveOffs_ok r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  rcases hlive with ⟨b, hbmem, hbdead, hlo, hhi⟩
  have hany : ct1Hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hbmem, by simp [hbdead, hlo, hhi]⟩
  simp only [hk, hany, ite_true] at hall
  exact veneer_none_of_all hpl.ven_msg_enc_uc_ct1 (List.contains_iff_mem.mp hall)

private theorem ccLookup0 : spqrEncCt1Sent_ccTable.lookup 0 = some (aapcs64CallConv 2 1 0 0) := by
  decide +kernel

private theorem ccLookup1 : spqrEncCt1Sent_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0) := by
  decide +kernel

private theorem ccLookup2 : spqrEncCt1Sent_ccTable.lookup 2 = some (aapcs64CallConv 2 1 0 0) := by
  decide +kernel

private theorem ccLookup3 : spqrEncCt1Sent_ccTable.lookup 3 = some (aapcs64CallConv 3 1 0 0) := by
  decide +kernel

private def ct1SymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr encLenUcCt1SentAtom.id
  | 1 => pl.atomAddr encodeVarintAtom.id
  | 2 => pl.atomAddr msgEncAuthenticatorAtom.id
  | 3 => pl.symAddr "memcpy"
  | 10 => pl.atomAddr msgEncUcCt1SentAtom.id
  | _ => 0#64

private def ct1StackOf : SymId → Nat
  | 0 => 16
  | 1 => 48
  | 2 => 112
  | 3 => 0
  | 10 => 176
  | _ => 0

private def encLenPre (block : BitVec 64 → Nat → SepProp) (msgPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.Ct1Sent) : List (BitVec 64) → SepProp
  | [x0] => ⌜x0 = msgPtr ∧ V1State.Unchunked.Ct1Sent.encodedLen u < 2 ^ 63⌝ ∗
      UnchunkedCt1SentPBOwn block msgPtr dq u
  | _ => ⌜False⌝

private def encLenPost (block : BitVec 64 → Nat → SepProp) (msgPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.Ct1Sent) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [_], [r0] => ⌜r0 = BitVec.ofNat 64 (V1State.Unchunked.Ct1Sent.encodedLen u)⌝ ∗
      UnchunkedCt1SentPBOwn block msgPtr dq u
  | _, _ => ⌜False⌝

private def varintPre (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (p : BitVec 64 × List (BitVec 8)) : List (BitVec 64) → SepProp
  | [x0, x1] => ⌜x0 = p.1 ∧ x1 = vecPtr ∧ p.2.length + (encodeVarint p.1).length ≤ cap⌝ ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap p.2
  | _ => ⌜False⌝

private def varintPost (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (p : BitVec 64 × List (BitVec 8)) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [_, _], [_] => SpqrByteVecCapOwn vecPtr bufPtr cap (p.2 ++ encodeVarint p.1)
  | _, _ => ⌜False⌝

private def authPre (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (cap : Nat) (p : ProtoAuthenticator × List (BitVec 8)) :
    List (BitVec 64) → SepProp
  | [x0, x1] =>
      ⌜x0 = msgPtr + 0x48#64 ∧ x1 = vecPtr ∧
        p.2.length + (encodeMessage ProtoAuthenticator.encodeRaw 2#32 p.1).length ≤ cap⌝ ∗
      ProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq p.1 ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap p.2
  | _ => ⌜False⌝

private def authPost (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (cap : Nat) (p : ProtoAuthenticator × List (BitVec 8)) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [_, _], [_] =>
      ProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq p.1 ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap (p.2 ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 p.1)
  | _, _ => ⌜False⌝

private def memcpyPre (dq : Dfrac) (srcBs : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [x0, x1, x2] =>
      ⌜srcBs.length = x2.toNat ∧ x0.toNat + x2.toNat ≤ 2 ^ 64 ∧ x1.toNat + x2.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit x0 x2.toNat ∗ ptsTo x1 dq srcBs
  | _ => ⌜False⌝

private def memcpyPost (dq : Dfrac) (srcBs : List (BitVec 8)) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [x0, x1, _], [r0] => ptsTo x0 .full srcBs ∗ ptsTo x1 dq srcBs ∗ ⌜r0 = x0⌝
  | _, _ => ⌜False⌝

private def ct1Ext (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac) (u : V1State.Unchunked.Ct1Sent)
    (cap : Nat) : Arm64EnvCtx :=
  ((((Arm64EnvCtx.empty (ct1SymAddr pl) spqrEncCt1Sent_ccTable).withCall 0 1
      (mkV4GprSpec 1 1 1 (encLenPre block msgPtr dq u) (encLenPost block msgPtr dq u)))
    |>.withCallFam 1 2 fun p =>
      mkV4GprSpec 2 2 1 (varintPre vecPtr bufPtr cap p) (varintPost vecPtr bufPtr cap p))
    |>.withCallFam 2 2 fun p =>
      mkV4GprSpec 2 2 1 (authPre block msgPtr vecPtr bufPtr dq cap p)
        (authPost block msgPtr vecPtr bufPtr dq cap p))
    |>.withCallFam 3 3 fun srcBs =>
      mkV4GprSpec 3 3 1 (memcpyPre dq srcBs) (memcpyPost dq srcBs)

private def ct1Prog : MidProg :=
  MidProg.add MidProg.empty ct1SelfSym
    { fn := ct1L2, cc := 0, abPred := ProofLib.Arm64.V4.FrameChunksAbLayout ct1Hints.frameSize ct1Hints.chunks }

private theorem ct1Ext_sound
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.Ct1Sent) (cap : Nat)
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenUcCt1SentAtom.id) ctx
      (prostEncodedLenSpec msgPtr (UnchunkedCt1SentPBOwn block msgPtr dq u)
        (V1State.Unchunked.Ct1Sent.encodedLen u) 16))
    (hauth : ∀ (a : ProtoAuthenticator) (curBs : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr msgEncAuthenticatorAtom.id) ctx
        (prostMsgEncodeFixedTagCapSpec (msgPtr + 0x48#64) vecPtr bufPtr
          (ProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq a)
          (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) cap curBs 112))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
    Arm64ExtSound onExit ctx (ct1Ext pl block msgPtr vecPtr bufPtr dq u cap) ct1StackOf .sysv := by
  have hvarint := ctx_code_encode_varint hctx
  have h0 : Arm64ExtSound onExit ctx
      (Arm64EnvCtx.empty (ct1SymAddr pl) spqrEncCt1Sent_ccTable) ct1StackOf .sysv :=
    arm64ExtSound_empty (ct1SymAddr pl) spqrEncCt1Sent_ccTable ct1StackOf
  have h1 := arm64ExtSound_withCall_abiCallOk_gpr (sym := 0) (ccId := 1) (nArgs := 1) (nRets := 1)
    (preFn := encLenPre block msgPtr dq u) (postFn := encLenPost block msgPtr dq u)
    h0 ccLookup1 (Nat.le_refl _)
    (fun rb => by dsimp only [aapcs64GprVals, encLenPre, prostEncodedLenSpec]; exact AtomSep.Entails.refl _)
    (fun rb rb' => by dsimp only [aapcs64GprVals, encLenPost, prostEncodedLenSpec]; exact AtomSep.Entails.refl _)
    henc_len
  have h2 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 1) (ccId := 2) (nArgs := 2) (nRets := 1)
    (preFn := varintPre vecPtr bufPtr cap) (postFn := varintPost vecPtr bufPtr cap)
    h1 (by simp only [Arm64EnvCtx.withCall_callConvs, Arm64EnvCtx.empty]; exact ccLookup2)
    (fun _ => Nat.le_refl _)
    (fun p rb => by dsimp only [aapcs64GprVals, varintPre, prostEncodeVarintCapSpec]; exact AtomSep.Entails.refl _)
    (fun p rb rb' => by dsimp only [aapcs64GprVals, varintPost, prostEncodeVarintCapSpec]; exact AtomSep.Entails.refl _)
    (fun p => prost_encode_varint_cap_atom_ok p.1 vecPtr bufPtr cap p.2 hvarint)
  have h3 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 2) (ccId := 2) (nArgs := 2) (nRets := 1)
    (preFn := authPre block msgPtr vecPtr bufPtr dq cap) (postFn := authPost block msgPtr vecPtr bufPtr dq cap)
    h2 (by simp only [Arm64EnvCtx.withCall_callConvs, Arm64EnvCtx.withCallFam_callConvs, Arm64EnvCtx.empty]; exact ccLookup2)
    (fun _ => Nat.le_refl _)
    (fun p rb => by dsimp only [aapcs64GprVals, authPre, prostMsgEncodeFixedTagCapSpec]; exact AtomSep.Entails.refl _)
    (fun p rb rb' => by dsimp only [aapcs64GprVals, authPost, prostMsgEncodeFixedTagCapSpec]; exact AtomSep.Entails.refl _)
    (fun p => hauth p.1 p.2)
  exact arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 3) (ccId := 3) (nArgs := 3) (nRets := 1)
    (preFn := memcpyPre dq) (postFn := memcpyPost dq)
    h3 (by simp only [Arm64EnvCtx.withCall_callConvs, Arm64EnvCtx.withCallFam_callConvs, Arm64EnvCtx.empty]; exact ccLookup3)
    (fun _ => Nat.le_refl _)
    (fun srcBs rb => by dsimp only [aapcs64GprVals, memcpyPre, memcpyUninitSpec]; exact AtomSep.Entails.refl _)
    (fun srcBs rb rb' => by dsimp only [aapcs64GprVals, memcpyPost, memcpyUninitSpec]; exact AtomSep.Entails.refl _)
    hmemcpy

private theorem ct1Prog_linked
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.Ct1Sent) (cap : Nat)
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodeCodeCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenUcCt1SentAtom.id) ctx
      (prostEncodedLenSpec msgPtr (UnchunkedCt1SentPBOwn block msgPtr dq u)
        (V1State.Unchunked.Ct1Sent.encodedLen u) 16))
    (hauth : ∀ (a : ProtoAuthenticator) (curBs : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr msgEncAuthenticatorAtom.id) ctx
        (prostMsgEncodeFixedTagCapSpec (msgPtr + 0x48#64) vecPtr bufPtr
          (ProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq a)
          (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) cap curBs 112))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
    Arm64ProgLinked onExit ctx ct1Prog (ct1Ext pl block msgPtr vecPtr bufPtr dq u cap) ct1StackOf .sysv := by
  have hcode := ctx_code_msg_uc_ct1 hctx
  have hven : ctx ⊢ AtomLiveVeneersLoaded msgEncUcCt1SentAtom ct1Hints pl := ct1LiveVeneers_ok hpl
  have hCc0 : (ct1Ext pl block msgPtr vecPtr bufPtr dq u cap).callConvs.lookup 0 =
      some (aapcs64CallConv 2 1 0 0) := by
    simp only [ct1Ext, Arm64EnvCtx.withCall_callConvs, Arm64EnvCtx.withCallFam_callConvs]
    exact ccLookup0
  refine (arm64ProgLinked_empty (ct1Ext_sound block msgPtr vecPtr bufPtr dq u cap hctx henc_len hauth hmemcpy)).add
    hCc0 ?_
  intro envCtx hSym hInd hCC hCalls
  have hL1 : Arm64AbiLowerSoundTermNoTpidrWith onExit (ct1SymAddr pl ct1SelfSym) ctx envCtx
      (aapcs64CallConv 2 1 0 0) (ct1Hints.frameSize + 112) .sysv
      (ProofLib.Arm64.V4.FrameChunksAbLayout ct1Hints.frameSize ct1Hints.chunks) ct1L1 :=
    arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit msgEncUcCt1SentAtom pl ctx
      spqrEncCt1Sent_ccTable (aapcs64CallConv 2 1 0 0) ct1Hints ct1L1 envCtx 112
      (fun d => ct1StackOf d.sym)
      ccLookup0 (fun l hl => hl) (by decide +kernel)
      hcode hven ct1Atom_ok
      (by intro d hd; simp only [ct1Hints, spqrEncCt1Sent_hints, List.mem_filter, List.mem_cons,
            List.not_mem_nil, or_false] at hd
          rcases hd with ⟨rfl | rfl | rfl | rfl | rfl, _⟩ <;> decide +kernel)
      (by intro desc calleeCc sig spec hmem hcc' hsig hcall
          simp only [ct1Hints, spqrEncCt1Sent_hints, List.mem_filter, List.mem_cons,
            List.not_mem_nil, or_false] at hmem
          have h0i : BitVec.ofInt 64 0 = 0#64 := rfl
          rcases hmem with ⟨rfl | rfl | rfl | rfl | rfl, hkeep⟩
          · have hfn := hCalls 0 1 calleeCc sig spec
              (by simp only [ct1Ext, Arm64EnvCtx.withCall_callConvs, Arm64EnvCtx.withCallFam_callConvs]; exact hcc')
              hsig hcall
            simp only [ct1Ext, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.withCallFam_symAddr,
              Arm64EnvCtx.empty, ct1SymAddr] at hfn
            exact ⟨rfl, by simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
              AtomSep.ObjLink.LinkPlacement.targetBase, h0i, BitVec.add_zero]; exact hfn⟩
          · have hfn := hCalls 1 2 calleeCc sig spec
              (by simp only [ct1Ext, Arm64EnvCtx.withCall_callConvs, Arm64EnvCtx.withCallFam_callConvs]; exact hcc')
              hsig hcall
            simp only [ct1Ext, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.withCallFam_symAddr,
              Arm64EnvCtx.empty, ct1SymAddr] at hfn
            exact ⟨rfl, by simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
              AtomSep.ObjLink.LinkPlacement.targetBase, h0i, BitVec.add_zero]; exact hfn⟩
          · have hfn := hCalls 2 2 calleeCc sig spec
              (by simp only [ct1Ext, Arm64EnvCtx.withCall_callConvs, Arm64EnvCtx.withCallFam_callConvs]; exact hcc')
              hsig hcall
            simp only [ct1Ext, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.withCallFam_symAddr,
              Arm64EnvCtx.empty, ct1SymAddr] at hfn
            exact ⟨rfl, by simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
              AtomSep.ObjLink.LinkPlacement.targetBase, h0i, BitVec.add_zero]; exact hfn⟩
          · have hfn := hCalls 3 3 calleeCc sig spec
              (by simp only [ct1Ext, Arm64EnvCtx.withCall_callConvs, Arm64EnvCtx.withCallFam_callConvs]; exact hcc')
              hsig hcall
            simp only [ct1Ext, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.withCallFam_symAddr,
              Arm64EnvCtx.empty, ct1SymAddr] at hfn
            exact ⟨rfl, by simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
              AtomSep.ObjLink.LinkPlacement.targetBase, h0i, BitVec.add_zero]; exact hfn⟩
          · simp at hkeep)
      (by intro desc hd; simp [ct1Hints, spqrEncCt1Sent_hints] at hd)
  have hRef := checkRaise_sound_term arm64V4Arch .erased emp
    (ProofLib.V4.pers_emp_persistent arm64V4Arch.logic)
    ct1L1 ct1L2 {} (by intro _ e h; cases h)
    (by intro _ _ h; simp [ProofLib.V4.L2.rawTableLookup] at h) ct1Raise_ok
  have hL2 := Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := ct1L2) (fnLo := ct1L1)
    rfl (by ipm enter as _; ipm frame!) hRef hL1
  simpa only [ct1Ext, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.withCallFam_symAddr,
    Arm64EnvCtx.empty, ct1StackOf, ct1SelfSym, ct1Hints, spqrEncCt1Sent_hints] using hL2

private theorem vecCap_open {vecPtr bufPtr : BitVec 64} {cap : Nat} {curBs : List (BitVec 8)}
    (hpos : 0 < cap) :
    SpqrByteVecCapOwn vecPtr bufPtr cap curBs ⊢
      ⌜VecCapFacts vecPtr bufPtr cap ∧ curBs.length ≤ cap⌝ ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 curBs.length) ∗
      ptsTo bufPtr .full curBs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 curBs.length) (cap - curBs.length) := by
  unfold SpqrByteVecCapOwn
  ipm enter as [pure hf, hc, hb, hl, hbody]
  have hne0 : cap ≠ 0 := by omega
  simp only [hne0, ite_false]
  ipm have [hbs, hu] from hyp hbody
  rcases hf with ⟨h1, h2, h3, h4, h5⟩
  ipm goal split
  · exact ⟨⟨h1, h3, h4, h5⟩, h2⟩
  · ipm frame!

private theorem vecCap_open_split {vecPtr bufPtr : BitVec 64} {cap k : Nat} {curBs : List (BitVec 8)}
    (hpos : 0 < cap) (hvf : VecCapFacts vecPtr bufPtr cap) (hle : curBs.length + k ≤ cap) :
    SpqrByteVecCapOwn vecPtr bufPtr cap curBs ⊢
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 curBs.length) ∗
      ptsTo bufPtr .full curBs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 curBs.length) k ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + k)) (cap - (curBs.length + k)) := by
  ipm enter as hvec
  ipm have [pure _, hc, hb, hl, hbs, hu] consuming hvec by (vecCap_open hpos)
  ipm have [hu1, hu2] consuming hu by
    (AtomSep.Entails.of_eq (uninit_split_at bufPtr curBs.length k cap hle hvf.2.2.2))
  ipm frame!

private theorem vecCap_close_byte_v5 {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (curBs : List (BitVec 8)) (b : BitVec 8) (v32 : BitVec 32) (hb : v32.truncate 8 = b)
    (hvf : VecCapFacts vecPtr bufPtr cap) (hle : curBs.length + 1 ≤ cap) :
    (ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full (Val.encodeLE .w8 (.int .w8 (v32.truncate 8))) ∗
     ptsTo (vecPtr + 16#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 curBs.length + 1#64))) ∗
     ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
     ptsTo bufPtr .full curBs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + 1)) (cap - (curBs.length + 1))) ⊢
      SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ [b]) := by
  have hb8 : Val.encodeLE .w8 (.int .w8 b) = [b] := rfl
  have h64 : ∀ a v, ptsTo a .full (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 a .full v := fun _ _ => rfl
  rw [hb, hb8, h64]
  ipm enter as [hbyte, hlen, hcap, hbuf, hbs, hu]
  ipm goal apply by (spqrByteVecCapOwn_close_byte curBs b hvf hle)
  ipm frame!

private theorem vecCap_close_slice_v5 {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (curBs fbs : List (BitVec 8)) (hpos : 0 < cap) (hvf : VecCapFacts vecPtr bufPtr cap)
    (hle : curBs.length + fbs.length ≤ cap) :
    (ptsTo (vecPtr + 16#64) .full
       (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 curBs.length + BitVec.ofNat 64 fbs.length))) ∗
     ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full fbs ∗
     ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
     ptsTo bufPtr .full curBs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + fbs.length)) (cap - (curBs.length + fbs.length))) ⊢
      SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ fbs) := by
  have h64 : ∀ a v, ptsTo a .full (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 a .full v := fun _ _ => rfl
  rw [h64]
  ipm enter as [hlen, hfbs, hcap, hbuf, hbs, hu]
  ipm goal apply by (spqrByteVecCapOwn_close_slice curBs fbs hpos hvf hle)
  ipm frame!

private theorem vecOwn_open_at {block : BitVec 64 → Nat → SepProp}
    (base off : BitVec 64) (dq : Dfrac) (fbs : List (BitVec 8)) :
    SpqrByteVecOwn block (base + off) dq fbs ⊢
      ∃ₛ c : Nat, ∃ₛ fBuf : BitVec 64,
        ⌜VecHdrFacts (base + off) fBuf c fbs⌝ ∗
        ptsToU64 (base + off) dq (BitVec.ofNat 64 c) ∗
        ptsToU64 (base + (off + 8#64)) dq fBuf ∗
        ptsToU64 (base + (off + 16#64)) dq (BitVec.ofNat 64 fbs.length) ∗
        VecBody block fBuf dq c fbs := by
  unfold SpqrByteVecOwn
  ipm enter as [⟨c, fBuf, pure hf, hc, hb, hl, hbody⟩]
  rw [BitVec.add_assoc, BitVec.add_assoc]
  ipm goal exists c, fBuf
  ipm goal split
  · exact hf
  · ipm frame!

private theorem vecOwn_close_at {block : BitVec 64 → Nat → SepProp}
    (base off fBuf : BitVec 64) (dq : Dfrac) (c : Nat) (fbs : List (BitVec 8))
    (hf : VecHdrFacts (base + off) fBuf c fbs) :
    (ptsToU64 (base + off) dq (BitVec.ofNat 64 c) ∗
     ptsToU64 (base + (off + 8#64)) dq fBuf ∗
     ptsToU64 (base + (off + 16#64)) dq (BitVec.ofNat 64 fbs.length) ∗
     VecBody block fBuf dq c fbs) ⊢
      SpqrByteVecOwn block (base + off) dq fbs := by
  rw [← BitVec.add_assoc, ← BitVec.add_assoc]
  exact spqrByteVecOwn_pack block (base + off) fBuf dq c fbs hf

private theorem ct1Msg_open {block : BitVec 64 → Nat → SepProp} {msgPtr : BitVec 64}
    {dq : Dfrac} {u : V1State.Unchunked.Ct1Sent} :
    UnchunkedCt1SentPBOwn block msgPtr dq u ⊢
      ⌜msgPtr.toNat + 128 ≤ 2 ^ 64⌝ ∗
      SpqrByteVecOwn block msgPtr dq u.hdr ∗
      SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗
      SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
      OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗
      ptsToU64 (msgPtr + 0x78#64) dq u.epoch :=
  AtomSep.Entails.refl _

private def ct1Post (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (u : V1State.Unchunked.Ct1Sent) (cap : Nat) (bs : List (BitVec 8)) :
    List Val → SepProp :=
  fun rets => matchGprList 1 rets fun
    | [_] => UnchunkedCt1SentPBOwn block msgPtr dq u ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap
          (bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u)
    | _ => ⌜False⌝

private theorem ct1_blk18_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {msgPtr vecPtr bufPtr : BitVec 64}
    {dq : Dfrac} {u : V1State.Unchunked.Ct1Sent} {cap : Nat} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} (rv : BitVec 64) :
    (UnchunkedCt1SentPBOwn block msgPtr dq u ∗
     SpqrByteVecCapOwn vecPtr bufPtr cap
       (bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u)) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased ct1Prog (ct1Ext pl block msgPtr vecPtr bufPtr dq u cap) {} (fun o _ => onExit o))
        .erased (ct1Ext pl block msgPtr vecPtr bufPtr dq u cap) {} ct1L2 ab
        (ct1Post block msgPtr vecPtr bufPtr dq u cap bs)
        (ct1Post block msgPtr vecPtr bufPtr dq u cap bs)
        (fun o _ => onExit o) 18 [.int .w64 rv] := by
  prog_enter
  prog_steps_block
  exact AtomSep.Entails.refl _

private theorem ct1_blk14_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {msgPtr vecPtr bufPtr : BitVec 64}
    {dq : Dfrac} {u : V1State.Unchunked.Ct1Sent} {cap : Nat} {bs curBs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} (rv : BitVec 64)
    (hcap_pos : 0 < cap) (hvf : VecCapFacts vecPtr bufPtr cap)
    (hfit : curBs.length + (encodeBytesField 5#32 u.ct1).length ≤ cap)
    (hout : curBs ++ encodeBytesField 5#32 u.ct1 =
      bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u) :
    (⌜msgPtr.toNat + 128 ≤ 2 ^ 64⌝ ∗
     SpqrByteVecOwn block msgPtr dq u.hdr ∗
     SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗
     SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
     OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗
     ptsToU64 (msgPtr + 0x78#64) dq u.epoch ∗
     SpqrByteVecCapOwn vecPtr bufPtr cap curBs) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased ct1Prog (ct1Ext pl block msgPtr vecPtr bufPtr dq u cap) {} (fun o _ => onExit o))
        .erased (ct1Ext pl block msgPtr vecPtr bufPtr dq u cap) {} ct1L2 ab
        (ct1Post block msgPtr vecPtr bufPtr dq u cap bs)
        (ct1Post block msgPtr vecPtr bufPtr dq u cap bs)
        (fun o _ => onExit o) 14 [.int .w64 rv, .int .w64 vecPtr, .int .w64 msgPtr] := by
  have hcall_vi : ∀ val cur, (ct1Ext pl block msgPtr vecPtr bufPtr dq u cap).calls 1 2
      (mkV4GprSpec 2 2 1 (varintPre vecPtr bufPtr cap (val, cur)) (varintPost vecPtr bufPtr cap (val, cur))) :=
    fun val cur => Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (Arm64EnvCtx.withCallFam_self _ _ _ _ (val, cur)))
  have hcall_mc : ∀ srcBs, (ct1Ext pl block msgPtr vecPtr bufPtr dq u cap).calls 3 3
      (mkV4GprSpec 3 3 1 (memcpyPre dq srcBs) (memcpyPost dq srcBs)) :=
    fun srcBs => Arm64EnvCtx.withCallFam_self _ _ _ _ srcBs
  have hkey5 : encodeKey 5#32 .lengthDelimited = [0x2a#8] := by decide
  ipm enter as [pure h128, hhdr, hes, hct1, hauth, hepoch, hvec]
  ipm have [⟨c5, fBuf5, pure hf5, hc5, hb5, hl5, hbody5⟩] consuming hct1 by
    (vecOwn_open_at msgPtr 0x30#64 dq u.ct1)
  have hlen5_lt : u.ct1.length < 2 ^ 64 := by rcases hf5 with ⟨_, h1, h2, _, _⟩; omega
  ipm exit
  prog_enter
  prog_steps_block
  by_cases hct1_eq : (BitVec.ofNat 64 u.ct1.length == 0#64) = true
  · prog_branch_true by simpa using hct1_eq
    have hnil : u.ct1 = [] := list_nil_of_bv64_len_eq_zero hlen5_lt hct1_eq
    have hout' : curBs = bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u := by
      rw [← hout, hnil, encodeBytesField_nil, List.append_nil]
    rw [hout']
    ipm enter
    ipm ctx norm
    ipm goal apply by (ct1_blk18_wp rv)
    ipm frame!
    unfold UnchunkedCt1SentPBOwn
    ipm goal split
    · exact h128
    · ipm frame!
      ipm goal apply by (vecOwn_close_at msgPtr 0x30#64 fBuf5 dq c5 u.ct1 hf5)
      ipm frame!
  · have hct1_ne_bool : (BitVec.ofNat 64 u.ct1.length == 0#64) = false := by
      cases h : (BitVec.ofNat 64 u.ct1.length == 0#64) <;> simp_all
    prog_branch_false by simpa using hct1_ne_bool
    have hne : u.ct1 ≠ [] := list_ne_nil_of_bv64_len_ne_zero hlen5_lt hct1_ne_bool
    have ⟨hpos5, henc5, hfit5⟩ := bytesField_split (curBs := curBs) (cap := cap) (rem := 0) hkey5 hne (by omega)
    have hcap63 : cap < 2 ^ 63 := hvf.2.1
    ipm enter as [_, [[[[[[[[hhdr, hes], hauth], hepoch], hvec], hc5], hb5], hl5], hbody5]]
    ipm have [hvc, hvb, hvl, hvbs, hvu1, hvu_rest] consuming hvec by
      (vecCap_open_split hcap_pos hvf (by omega : curBs.length + 1 ≤ cap))
    ipm exit
    prog_enter
    prog_steps_block
    prog_branch_false by
      have hne_c := bv64_cap_ne_len (by omega : curBs.length < cap) (by omega)
      simp [hne_c]
    prog_enter
    prog_steps_block
    refine AtomSep.Entails.trans (Q :=
        SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ [0x2a#8]) ∗
        SpqrByteVecOwn block msgPtr dq u.hdr ∗
        SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗
        OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗
        ptsToU64 (msgPtr + 0x78#64) dq u.epoch ∗
        ptsToU64 (msgPtr + 0x30#64) dq (BitVec.ofNat 64 c5) ∗
        ptsToU64 (msgPtr + (0x30#64 + 8#64)) dq fBuf5 ∗
        ptsToU64 (msgPtr + (0x30#64 + 16#64)) dq (BitVec.ofNat 64 u.ct1.length) ∗
        VecBody block fBuf5 dq c5 u.ct1) (by
      ipm enter; ipm ctx norm
      ipm frame!
      ipm goal apply by (vecCap_close_byte_v5 curBs 0x2a#8 0x2a#32 rfl hvf (by omega))
      ipm frame!) ?_
    prog_ext_call! (hcall_vi (BitVec.ofNat 64 u.ct1.length) (curBs ++ [0x2a#8])) => _rvVi
    · exact ⟨rfl, rfl, by dsimp only; simp only [List.length_append, List.length_singleton]; omega⟩
    let curBs1 := (curBs ++ [0x2a#8]) ++ encodeVarint (BitVec.ofNat 64 u.ct1.length)
    have hcur1_len : curBs1.length + u.ct1.length ≤ cap := by
      dsimp only [curBs1]; simp only [List.length_append, List.length_singleton]; omega
    have hbody_eq := vecBody_of_pos block fBuf5 dq c5 u.ct1 hpos5 hf5.2.1
    have hlen_toNat := bv64_len_toNat hf5.2.1 hf5.2.2.1
    have hdst_bd := bv64_dst_bound hpos5 hcur1_len hcap63 hvf.2.2.2
    have hsrc_bd : fBuf5.toNat + (BitVec.ofNat 64 u.ct1.length).toNat ≤ 2 ^ 64 := by
      rw [hlen_toNat]; rcases hf5 with ⟨_, h1, _, _, hbd⟩; omega
    have hvu_n_eq : ptsToUninit (bufPtr + BitVec.ofNat 64 curBs1.length) u.ct1.length =
        ptsToUninit (bufPtr + BitVec.ofNat 64 curBs1.length) (BitVec.ofNat 64 u.ct1.length).toNat := by
      rw [hlen_toNat]
    ipm enter as [hvec2, hhdr, hes, hauth, hepoch, hc5, hb5, hl5, hbody5]
    ipm have [hvc, hvb, hvl, hvbs, hvu_n, hvu_rest] consuming hvec2 by
      (vecCap_open_split hcap_pos hvf hcur1_len)
    ipm have hvu_n' consuming hvu_n by (AtomSep.Entails.of_eq hvu_n_eq)
    ipm have [hsrc, htail5] consuming hbody5 by (AtomSep.Entails.of_eq hbody_eq)
    ipm exit
    prog_steps_block
    prog_branch_false by
      by_contra hlt
      exact bv64_rem_lt_false hcur1_len hcap63 (BitVec.ult_iff_lt.mp (by simpa using hlt))
    prog_enter
    prog_steps_block
    prog_ext_call! (hcall_mc u.ct1) => rvMc
    prog_steps_block
    have hout_eq : curBs1 ++ u.ct1 = bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u := by
      dsimp only [curBs1]; rw [← hout, henc5]; simp only [List.append_assoc]
    ipm enter; ipm ctx norm
    ipm goal apply by (ct1_blk18_wp rvMc)
    rw [← hout_eq]
    unfold UnchunkedCt1SentPBOwn
    ipm frame!
    ipm goal apply by (AtomSep.sepConj_mono
      (vecOwn_close_at msgPtr 0x30#64 fBuf5 dq c5 u.ct1 hf5)
      (vecCap_close_slice_v5 curBs1 u.ct1 hcap_pos hvf hcur1_len))
    rw [hbody_eq]
    ipm frame!

private theorem ct1_blk10_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {msgPtr vecPtr bufPtr : BitVec 64}
    {dq : Dfrac} {u : V1State.Unchunked.Ct1Sent} {cap : Nat} {bs curBs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} (rv : BitVec 64)
    (hcap_pos : 0 < cap) (hvf : VecCapFacts vecPtr bufPtr cap)
    (hfit : curBs.length + (encodeBytesField 4#32 u.es).length + (encodeBytesField 5#32 u.ct1).length ≤ cap)
    (hout : curBs ++ encodeBytesField 4#32 u.es ++ encodeBytesField 5#32 u.ct1 =
      bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u) :
    (⌜msgPtr.toNat + 128 ≤ 2 ^ 64⌝ ∗
     SpqrByteVecOwn block msgPtr dq u.hdr ∗
     SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗
     SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
     OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗
     ptsToU64 (msgPtr + 0x78#64) dq u.epoch ∗
     SpqrByteVecCapOwn vecPtr bufPtr cap curBs) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased ct1Prog (ct1Ext pl block msgPtr vecPtr bufPtr dq u cap) {} (fun o _ => onExit o))
        .erased (ct1Ext pl block msgPtr vecPtr bufPtr dq u cap) {} ct1L2 ab
        (ct1Post block msgPtr vecPtr bufPtr dq u cap bs)
        (ct1Post block msgPtr vecPtr bufPtr dq u cap bs)
        (fun o _ => onExit o) 10 [.int .w64 rv, .int .w64 vecPtr, .int .w64 msgPtr] := by
  have hcall_vi : ∀ val cur, (ct1Ext pl block msgPtr vecPtr bufPtr dq u cap).calls 1 2
      (mkV4GprSpec 2 2 1 (varintPre vecPtr bufPtr cap (val, cur)) (varintPost vecPtr bufPtr cap (val, cur))) :=
    fun val cur => Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (Arm64EnvCtx.withCallFam_self _ _ _ _ (val, cur)))
  have hcall_mc : ∀ srcBs, (ct1Ext pl block msgPtr vecPtr bufPtr dq u cap).calls 3 3
      (mkV4GprSpec 3 3 1 (memcpyPre dq srcBs) (memcpyPost dq srcBs)) :=
    fun srcBs => Arm64EnvCtx.withCallFam_self _ _ _ _ srcBs
  have hkey4 : encodeKey 4#32 .lengthDelimited = [0x22#8] := by decide
  ipm enter as [pure h128, hhdr, hes, hct1, hauth, hepoch, hvec]
  ipm have [⟨c4, fBuf4, pure hf4, hc4, hb4, hl4, hbody4⟩] consuming hes by
    (vecOwn_open_at msgPtr 0x18#64 dq u.es)
  have hlen4_lt : u.es.length < 2 ^ 64 := by rcases hf4 with ⟨_, h1, h2, _, _⟩; omega
  ipm exit
  prog_enter
  prog_steps_block
  by_cases hes_eq : (BitVec.ofNat 64 u.es.length == 0#64) = true
  · prog_branch_true by simpa using hes_eq
    have hnil : u.es = [] := list_nil_of_bv64_len_eq_zero hlen4_lt hes_eq
    have hfit' : curBs.length + (encodeBytesField 5#32 u.ct1).length ≤ cap := by
      rw [hnil, encodeBytesField_nil, List.length_nil] at hfit; omega
    have hout' : curBs ++ encodeBytesField 5#32 u.ct1 =
        bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u := by
      rw [← hout, hnil, encodeBytesField_nil, List.append_nil]
    ipm enter; ipm ctx norm
    ipm goal apply by (ct1_blk14_wp rv hcap_pos hvf hfit' hout')
    ipm goal split
    · exact h128
    · ipm frame!
      ipm goal apply by (vecOwn_close_at msgPtr 0x18#64 fBuf4 dq c4 u.es hf4)
      ipm frame!
  · have hes_ne_bool : (BitVec.ofNat 64 u.es.length == 0#64) = false := by
      cases h : (BitVec.ofNat 64 u.es.length == 0#64) <;> simp_all
    prog_branch_false by simpa using hes_ne_bool
    have hne : u.es ≠ [] := list_ne_nil_of_bv64_len_ne_zero hlen4_lt hes_ne_bool
    have ⟨hpos4, henc4, hfit4⟩ := bytesField_split (rem := (encodeBytesField 5#32 u.ct1).length) hkey4 hne hfit
    have hcap63 : cap < 2 ^ 63 := hvf.2.1
    ipm enter as [_, [[[[[[[[hhdr, hct1], hauth], hepoch], hvec], hc4], hb4], hl4], hbody4]]
    ipm have [hvc, hvb, hvl, hvbs, hvu1, hvu_rest] consuming hvec by
      (vecCap_open_split hcap_pos hvf (by omega : curBs.length + 1 ≤ cap))
    ipm exit
    prog_enter
    prog_steps_block
    prog_branch_false by
      have hne_c := bv64_cap_ne_len (by omega : curBs.length < cap) (by omega)
      simp [hne_c]
    prog_enter
    prog_steps_block
    refine AtomSep.Entails.trans (Q :=
        SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ [0x22#8]) ∗
        SpqrByteVecOwn block msgPtr dq u.hdr ∗
        SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
        OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗
        ptsToU64 (msgPtr + 0x78#64) dq u.epoch ∗
        ptsToU64 (msgPtr + 0x18#64) dq (BitVec.ofNat 64 c4) ∗
        ptsToU64 (msgPtr + (0x18#64 + 8#64)) dq fBuf4 ∗
        ptsToU64 (msgPtr + (0x18#64 + 16#64)) dq (BitVec.ofNat 64 u.es.length) ∗
        VecBody block fBuf4 dq c4 u.es) (by
      ipm enter; ipm ctx norm
      ipm frame!
      ipm goal apply by (vecCap_close_byte_v5 curBs 0x22#8 0x22#32 rfl hvf (by omega))
      ipm frame!) ?_
    prog_ext_call! (hcall_vi (BitVec.ofNat 64 u.es.length) (curBs ++ [0x22#8])) => _rvVi
    · exact ⟨rfl, rfl, by dsimp only; simp only [List.length_append, List.length_singleton]; omega⟩
    let curBs1 := (curBs ++ [0x22#8]) ++ encodeVarint (BitVec.ofNat 64 u.es.length)
    have hcur1_len : curBs1.length + u.es.length ≤ cap := by
      dsimp only [curBs1]; simp only [List.length_append, List.length_singleton]; omega
    have hbody_eq := vecBody_of_pos block fBuf4 dq c4 u.es hpos4 hf4.2.1
    have hlen_toNat := bv64_len_toNat hf4.2.1 hf4.2.2.1
    have hdst_bd := bv64_dst_bound hpos4 hcur1_len hcap63 hvf.2.2.2
    have hsrc_bd : fBuf4.toNat + (BitVec.ofNat 64 u.es.length).toNat ≤ 2 ^ 64 := by
      rw [hlen_toNat]; rcases hf4 with ⟨_, h1, _, _, hbd⟩; omega
    have hvu_n_eq : ptsToUninit (bufPtr + BitVec.ofNat 64 curBs1.length) u.es.length =
        ptsToUninit (bufPtr + BitVec.ofNat 64 curBs1.length) (BitVec.ofNat 64 u.es.length).toNat := by
      rw [hlen_toNat]
    ipm enter as [hvec2, hhdr, hct1, hauth, hepoch, hc4, hb4, hl4, hbody4]
    ipm have [hvc, hvb, hvl, hvbs, hvu_n, hvu_rest] consuming hvec2 by
      (vecCap_open_split hcap_pos hvf hcur1_len)
    ipm have hvu_n' consuming hvu_n by (AtomSep.Entails.of_eq hvu_n_eq)
    ipm have [hsrc, htail4] consuming hbody4 by (AtomSep.Entails.of_eq hbody_eq)
    ipm exit
    prog_steps_block
    prog_branch_false by
      by_contra hlt
      exact bv64_rem_lt_false hcur1_len hcap63 (BitVec.ult_iff_lt.mp (by simpa using hlt))
    prog_enter
    prog_steps_block
    prog_ext_call! (hcall_mc u.es) => rvMc
    prog_steps_block
    have hfit_next : (curBs1 ++ u.es).length + (encodeBytesField 5#32 u.ct1).length ≤ cap := by
      dsimp only [curBs1]; simp only [List.length_append, List.length_singleton]; omega
    have hout_next : (curBs1 ++ u.es) ++ encodeBytesField 5#32 u.ct1 =
        bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u := by
      dsimp only [curBs1]; rw [← hout, henc4]; simp only [List.append_assoc]
    ipm enter; ipm ctx norm
    ipm goal apply by (ct1_blk14_wp rvMc hcap_pos hvf hfit_next hout_next)
    ipm goal split
    · exact h128
    · ipm frame!
      ipm goal apply by (AtomSep.sepConj_mono
        (vecOwn_close_at msgPtr 0x18#64 fBuf4 dq c4 u.es hf4)
        (vecCap_close_slice_v5 curBs1 u.es hcap_pos hvf hcur1_len))
      rw [hbody_eq]
      ipm frame!

private theorem ct1_blk6_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {msgPtr vecPtr bufPtr : BitVec 64}
    {dq : Dfrac} {u : V1State.Unchunked.Ct1Sent} {cap : Nat} {bs curBs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} (rv : BitVec 64)
    (hcap_pos : 0 < cap) (hvf : VecCapFacts vecPtr bufPtr cap)
    (hfit : curBs.length + (encodeBytesField 3#32 u.hdr).length +
      (encodeBytesField 4#32 u.es).length + (encodeBytesField 5#32 u.ct1).length ≤ cap)
    (hout : curBs ++ encodeBytesField 3#32 u.hdr ++ encodeBytesField 4#32 u.es ++ encodeBytesField 5#32 u.ct1 =
      bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u) :
    (⌜msgPtr.toNat + 128 ≤ 2 ^ 64⌝ ∗
     SpqrByteVecOwn block msgPtr dq u.hdr ∗
     SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗
     SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
     OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗
     ptsToU64 (msgPtr + 0x78#64) dq u.epoch ∗
     SpqrByteVecCapOwn vecPtr bufPtr cap curBs) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased ct1Prog (ct1Ext pl block msgPtr vecPtr bufPtr dq u cap) {} (fun o _ => onExit o))
        .erased (ct1Ext pl block msgPtr vecPtr bufPtr dq u cap) {} ct1L2 ab
        (ct1Post block msgPtr vecPtr bufPtr dq u cap bs)
        (ct1Post block msgPtr vecPtr bufPtr dq u cap bs)
        (fun o _ => onExit o) 6 [.int .w64 rv, .int .w64 vecPtr, .int .w64 msgPtr] := by
  have hcall_vi : ∀ val cur, (ct1Ext pl block msgPtr vecPtr bufPtr dq u cap).calls 1 2
      (mkV4GprSpec 2 2 1 (varintPre vecPtr bufPtr cap (val, cur)) (varintPost vecPtr bufPtr cap (val, cur))) :=
    fun val cur => Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (Arm64EnvCtx.withCallFam_self _ _ _ _ (val, cur)))
  have hcall_mc : ∀ srcBs, (ct1Ext pl block msgPtr vecPtr bufPtr dq u cap).calls 3 3
      (mkV4GprSpec 3 3 1 (memcpyPre dq srcBs) (memcpyPost dq srcBs)) :=
    fun srcBs => Arm64EnvCtx.withCallFam_self _ _ _ _ srcBs
  have hkey3 : encodeKey 3#32 .lengthDelimited = [0x1a#8] := by decide
  ipm enter as [pure h128, hhdr, hes, hct1, hauth, hepoch, hvec]
  ipm have [⟨c3, fBuf3, pure hf3, hc3, hb3, hl3, hbody3⟩] consuming hhdr by
    (show SpqrByteVecOwn block msgPtr dq u.hdr ⊢ _ by
      rw [← BitVec.add_zero msgPtr]; simpa [BitVec.add_zero] using vecOwn_open_at msgPtr 0#64 dq u.hdr)
  have hlen3_lt : u.hdr.length < 2 ^ 64 := by rcases hf3 with ⟨_, h1, h2, _, _⟩; omega
  ipm exit
  prog_enter
  prog_steps_block
  by_cases hhdr_eq : (BitVec.ofNat 64 u.hdr.length == 0#64) = true
  · prog_branch_true by simpa using hhdr_eq
    have hnil : u.hdr = [] := list_nil_of_bv64_len_eq_zero hlen3_lt hhdr_eq
    have hfit' : curBs.length + (encodeBytesField 4#32 u.es).length + (encodeBytesField 5#32 u.ct1).length ≤ cap := by
      rw [hnil, encodeBytesField_nil, List.length_nil] at hfit; omega
    have hout' : curBs ++ encodeBytesField 4#32 u.es ++ encodeBytesField 5#32 u.ct1 =
        bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u := by
      rw [← hout, hnil, encodeBytesField_nil, List.append_nil]
    ipm enter; ipm ctx norm
    ipm goal apply by (ct1_blk10_wp rv hcap_pos hvf hfit' hout')
    ipm goal split
    · exact h128
    · ipm frame!
      ipm goal apply by (spqrByteVecOwn_pack block msgPtr fBuf3 dq c3 u.hdr (by simpa [BitVec.add_zero] using hf3))
      ipm frame!
  · have hhdr_ne_bool : (BitVec.ofNat 64 u.hdr.length == 0#64) = false := by
      cases h : (BitVec.ofNat 64 u.hdr.length == 0#64) <;> simp_all
    prog_branch_false by simpa using hhdr_ne_bool
    have hne : u.hdr ≠ [] := list_ne_nil_of_bv64_len_ne_zero hlen3_lt hhdr_ne_bool
    have ⟨hpos3, henc3, hfit3⟩ := bytesField_split (curBs := curBs) (cap := cap)
      (rem := (encodeBytesField 4#32 u.es).length + (encodeBytesField 5#32 u.ct1).length)
      hkey3 hne (by omega)
    have hcap63 : cap < 2 ^ 63 := hvf.2.1
    ipm enter as [_, [[[[[[[[hes, hct1], hauth], hepoch], hvec], hc3], hb3], hl3], hbody3]]
    ipm have [hvc, hvb, hvl, hvbs, hvu1, hvu_rest] consuming hvec by
      (vecCap_open_split hcap_pos hvf (by omega : curBs.length + 1 ≤ cap))
    ipm exit
    prog_enter
    prog_steps_block
    prog_branch_false by
      have hne_c := bv64_cap_ne_len (by omega : curBs.length < cap) (by omega)
      simp [hne_c]
    prog_enter
    prog_steps_block
    refine AtomSep.Entails.trans (Q :=
        SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ [0x1a#8]) ∗
        SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗
        SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
        OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗
        ptsToU64 (msgPtr + 0x78#64) dq u.epoch ∗
        ptsToU64 msgPtr dq (BitVec.ofNat 64 c3) ∗
        ptsToU64 (msgPtr + 8#64) dq fBuf3 ∗
        ptsToU64 (msgPtr + 16#64) dq (BitVec.ofNat 64 u.hdr.length) ∗
        VecBody block fBuf3 dq c3 u.hdr) (by
      ipm enter; ipm ctx norm
      ipm frame!
      ipm goal apply by (vecCap_close_byte_v5 curBs 0x1a#8 0x1a#32 rfl hvf (by omega))
      ipm frame!) ?_
    prog_ext_call! (hcall_vi (BitVec.ofNat 64 u.hdr.length) (curBs ++ [0x1a#8])) => _rvVi
    · exact ⟨rfl, rfl, by dsimp only; simp only [List.length_append, List.length_singleton]; omega⟩
    let curBs1 := (curBs ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 u.hdr.length)
    have hcur1_len : curBs1.length + u.hdr.length ≤ cap := by
      dsimp only [curBs1]; simp only [List.length_append, List.length_singleton]; omega
    have hbody_eq := vecBody_of_pos block fBuf3 dq c3 u.hdr hpos3 (by simpa [BitVec.add_zero] using hf3.2.1)
    have hf3' : VecHdrFacts msgPtr fBuf3 c3 u.hdr := by simpa [BitVec.add_zero] using hf3
    have hlen_toNat := bv64_len_toNat hf3'.2.1 hf3'.2.2.1
    have hdst_bd := bv64_dst_bound hpos3 hcur1_len hcap63 hvf.2.2.2
    have hsrc_bd : fBuf3.toNat + (BitVec.ofNat 64 u.hdr.length).toNat ≤ 2 ^ 64 := by
      rw [hlen_toNat]; rcases hf3' with ⟨_, h1, _, _, hbd⟩; omega
    have hvu_n_eq : ptsToUninit (bufPtr + BitVec.ofNat 64 curBs1.length) u.hdr.length =
        ptsToUninit (bufPtr + BitVec.ofNat 64 curBs1.length) (BitVec.ofNat 64 u.hdr.length).toNat := by
      rw [hlen_toNat]
    ipm enter as [hvec2, hes, hct1, hauth, hepoch, hc3, hb3, hl3, hbody3]
    ipm have [hvc, hvb, hvl, hvbs, hvu_n, hvu_rest] consuming hvec2 by
      (vecCap_open_split hcap_pos hvf hcur1_len)
    ipm have hvu_n' consuming hvu_n by (AtomSep.Entails.of_eq hvu_n_eq)
    ipm have [hsrc, htail3] consuming hbody3 by (AtomSep.Entails.of_eq hbody_eq)
    ipm exit
    prog_steps_block
    prog_branch_false by
      by_contra hlt
      exact bv64_rem_lt_false hcur1_len hcap63 (BitVec.ult_iff_lt.mp (by simpa using hlt))
    prog_enter
    prog_steps_block
    prog_ext_call! (hcall_mc u.hdr) => rvMc
    prog_steps_block
    have hfit_next : (curBs1 ++ u.hdr).length + (encodeBytesField 4#32 u.es).length +
        (encodeBytesField 5#32 u.ct1).length ≤ cap := by
      dsimp only [curBs1]; simp only [List.length_append, List.length_singleton]; omega
    have hout_next : (curBs1 ++ u.hdr) ++ encodeBytesField 4#32 u.es ++ encodeBytesField 5#32 u.ct1 =
        bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u := by
      dsimp only [curBs1]; rw [← hout, henc3]; simp only [List.append_assoc]
    ipm enter; ipm ctx norm
    ipm goal apply by (ct1_blk10_wp rvMc hcap_pos hvf hfit_next hout_next)
    ipm goal split
    · exact h128
    · ipm frame!
      ipm goal apply by (AtomSep.sepConj_mono
        (spqrByteVecOwn_pack block msgPtr fBuf3 dq c3 u.hdr hf3')
        (vecCap_close_slice_v5 curBs1 u.hdr hcap_pos hvf hcur1_len))
      rw [hbody_eq]
      ipm frame!

private theorem ct1_blk4_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {msgPtr vecPtr bufPtr : BitVec 64}
    {dq : Dfrac} {u : V1State.Unchunked.Ct1Sent} {cap : Nat} {bs curBs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64}
    (hcap_pos : 0 < cap) (hvf : VecCapFacts vecPtr bufPtr cap)
    (hfit : curBs.length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
      (encodeBytesField 3#32 u.hdr).length + (encodeBytesField 4#32 u.es).length +
      (encodeBytesField 5#32 u.ct1).length ≤ cap)
    (hout : curBs ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
      encodeBytesField 3#32 u.hdr ++ encodeBytesField 4#32 u.es ++ encodeBytesField 5#32 u.ct1 =
      bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u) :
    (⌜msgPtr.toNat + 128 ≤ 2 ^ 64⌝ ∗
     SpqrByteVecOwn block msgPtr dq u.hdr ∗
     SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗
     SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
     OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗
     ptsToU64 (msgPtr + 0x78#64) dq u.epoch ∗
     SpqrByteVecCapOwn vecPtr bufPtr cap curBs) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased ct1Prog (ct1Ext pl block msgPtr vecPtr bufPtr dq u cap) {} (fun o _ => onExit o))
        .erased (ct1Ext pl block msgPtr vecPtr bufPtr dq u cap) {} ct1L2 ab
        (ct1Post block msgPtr vecPtr bufPtr dq u cap bs)
        (ct1Post block msgPtr vecPtr bufPtr dq u cap bs)
        (fun o _ => onExit o) 4 [.int .w64 vecPtr, .int .w64 msgPtr] := by
  have hcall_auth : ∀ a cur, (ct1Ext pl block msgPtr vecPtr bufPtr dq u cap).calls 2 2
      (mkV4GprSpec 2 2 1 (authPre block msgPtr vecPtr bufPtr dq cap (a, cur))
        (authPost block msgPtr vecPtr bufPtr dq cap (a, cur))) :=
    fun a cur => Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ (a, cur))
  rcases hauth_eq : u.auth with _ | a
  · rw [hauth_eq] at hfit hout
    have hopt_eq : OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth =
        OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq none := by rw [hauth_eq]
    ipm enter as [pure h128, hhdr, hes, hct1, hauth, hepoch, hvec]
    unfold OptProtoAuthenticatorOwn
    ipm have [⟨tail, pure htail, hniche, htail_pts⟩] from hyp hauth
    ipm exit
    prog_enter
    prog_steps_block
    prog_branch_true by decide
    have hfit' : curBs.length + (encodeBytesField 3#32 u.hdr).length +
        (encodeBytesField 4#32 u.es).length + (encodeBytesField 5#32 u.ct1).length ≤ cap := by
      simp only [encodeOptMessage, List.length_nil, Nat.add_zero] at hfit; exact hfit
    have hout' : curBs ++ encodeBytesField 3#32 u.hdr ++ encodeBytesField 4#32 u.es ++ encodeBytesField 5#32 u.ct1 =
        bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u := by
      simpa only [encodeOptMessage, List.append_nil] using hout
    ipm enter; ipm ctx norm
    ipm goal apply by (ct1_blk6_wp (msgPtr + 0x48#64) hcap_pos hvf hfit' hout')
    ipm goal split
    · exact h128
    · ipm frame!
      rw [hopt_eq]
      unfold OptProtoAuthenticatorOwn
      dsimp only
      ipm goal exists tail
      ipm goal split
      · exact htail
      · ipm frame!
  · rw [hauth_eq] at hfit hout
    have hopt_eq : OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth =
        ProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq a := by rw [hauth_eq]; rfl
    ipm enter as [pure h128, hhdr, hes, hct1, hauth, hepoch, hvec]
    unfold OptProtoAuthenticatorOwn ProtoAuthenticatorOwn
    ipm have [pure ha48, hroot, hmac] from hyp hauth
    ipm have [⟨cr, fBufR, pure hfr, hcr, hbr, hlr, hbodyR⟩] consuming hroot by
      (show SpqrByteVecOwn block (msgPtr + 0x48#64) dq a.rootKey ⊢ _ by
        rw [← BitVec.add_zero (msgPtr + 0x48#64)]
        simpa [BitVec.add_zero] using vecOwn_open_at (msgPtr + 0x48#64) 0#64 dq a.rootKey)
    have hcr63 : cr < 2 ^ 63 := hfr.2.2.1
    ipm exit
    prog_enter
    prog_steps_block
    prog_branch_false by simpa using cmn_one_ofNat_eq_zero_false hcr63
    prog_enter
    prog_steps_block
    refine AtomSep.Entails.trans (Q :=
        ProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq a ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap curBs ∗
        SpqrByteVecOwn block msgPtr dq u.hdr ∗
        SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗
        SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
        ptsToU64 (msgPtr + 0x78#64) dq u.epoch) (by
      ipm enter; ipm ctx norm
      ipm frame!
      unfold ProtoAuthenticatorOwn
      ipm goal split
      · exact ha48
      · ipm frame!
        ipm goal apply by (spqrByteVecOwn_pack block (msgPtr + 0x48#64) fBufR dq cr a.rootKey (by simpa [BitVec.add_zero] using hfr))
        ipm frame!) ?_
    prog_ext_call! (hcall_auth a curBs) => rvAuth
    · exact ⟨rfl, rfl, by dsimp only; simp only [encodeOptMessage] at hfit; omega⟩
    prog_term
    have hfit' : (curBs ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a).length +
        (encodeBytesField 3#32 u.hdr).length + (encodeBytesField 4#32 u.es).length +
        (encodeBytesField 5#32 u.ct1).length ≤ cap := by
      simp only [encodeOptMessage] at hfit; simp only [List.length_append]; omega
    have hout' : (curBs ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) ++
        encodeBytesField 3#32 u.hdr ++ encodeBytesField 4#32 u.es ++ encodeBytesField 5#32 u.ct1 =
        bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u := by
      simpa only [encodeOptMessage] using hout
    ipm enter
    ipm goal apply by (ct1_blk6_wp rvAuth hcap_pos hvf hfit' hout')
    ipm goal split
    · exact h128
    · rw [hopt_eq]
      ipm frame!

public theorem prost_msg_encode_uc_ct1_sent_cap_with_deps_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.Ct1Sent) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodeCodeCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenUcCt1SentAtom.id) ctx
      (prostEncodedLenSpec msgPtr (UnchunkedCt1SentPBOwn block msgPtr dq u)
        (V1State.Unchunked.Ct1Sent.encodedLen u) 16))
    (hauth : ∀ (a : ProtoAuthenticator) (curBs : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr msgEncAuthenticatorAtom.id) ctx
        (prostMsgEncodeFixedTagCapSpec (msgPtr + 0x48#64) vecPtr bufPtr
          (ProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq a)
          (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) cap curBs 112))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
    AbiCallOk onExit (pl.atomAddr msgEncUcCt1SentAtom.id) ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (UnchunkedCt1SentPBOwn block msgPtr dq u)
        (encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u) cap bs 176) := by
  let preFn : List (BitVec 64) → SepProp
    | [x0, x1] =>
        ⌜x0 = msgPtr ∧ x1 = vecPtr ∧
          bs.length + (encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u).length ≤ cap⌝ ∗
        UnchunkedCt1SentPBOwn block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp :=
    fun _ rets => match rets with
    | [_] =>
        UnchunkedCt1SentPBOwn block msgPtr dq u ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap
          (bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u)
    | _ => ⌜False⌝
  have hCc0 : (ct1Ext pl block msgPtr vecPtr bufPtr dq u cap).callConvs.lookup 0 =
      some (aapcs64CallConv 2 1 0 0) := by
    simp only [ct1Ext, Arm64EnvCtx.withCall_callConvs, Arm64EnvCtx.withCallFam_callConvs]
    exact ccLookup0
  refine abiCallOk_of_wpProgCall_gpr (sym := ct1SelfSym) (ccId := 0) (nArgs := 2) (nRets := 1)
    (tp := 0#64)
    (ct1Prog_linked block msgPtr vecPtr bufPtr dq u cap hpl hctx henc_len hauth hmemcpy)
    hCc0 (Nat.le_refl _) preFn postFn
    (fun rb => by dsimp only [aapcs64GprVals, preFn, prostMsgEncodeFixedTagCapSpec]; exact AtomSep.Entails.refl _)
    (fun rb rb' => by dsimp only [aapcs64GprVals, postFn, prostMsgEncodeFixedTagCapSpec]; exact AtomSep.Entails.refl _) ?_
  intro xs hxs
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hxs
  dsimp only [preFn, postFn, List.map]
  refine wpProgCall_enter_noAllocas
    (A := arm64V4Arch)
    (mf := { fn := ct1L2, cc := 0, abPred := ProofLib.Arm64.V4.FrameChunksAbLayout ct1Hints.frameSize ct1Hints.chunks })
    (by simp [ct1Prog, MidProg.add]) rfl rfl ?_
  intro ab _
  dsimp only
  ipm enter as [_, pure hpre, hmsg, hvec]
  rcases hpre with ⟨hx0, hx1, hfit⟩
  subst x0 x1
  ipm exit
  change _ ⊢ ProofLib.V4.wpFnTerm _ _ _ _ _ _
    (ct1Post block msgPtr vecPtr bufPtr dq u cap bs)
    (ct1Post block msgPtr vecPtr bufPtr dq u cap bs) _ _
  ipm enter as [_, [hmsg, hvec]]
  have hmsg_len := encodeMessage_len_eq V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u
  have hkey1 : encodeKey 1#32 .lengthDelimited = [0x0a#8] := by decide
  have hkey_ep : encodeKey 1#32 .varint = [0x08#8] := by decide
  have hmsg_eq : encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u =
      [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.Ct1Sent.encodedLen u)) ++
        V1State.Unchunked.Ct1Sent.encodeRaw u := by
    unfold encodeMessage; rw [hkey1]; rfl
  have hraw_def : V1State.Unchunked.Ct1Sent.encodeRaw u =
      encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
        encodeBytesField 3#32 u.hdr ++ encodeBytesField 4#32 u.es ++ encodeBytesField 5#32 u.ct1 := rfl
  have hlen_parts : bs.length + 1 +
      (encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.Ct1Sent.encodedLen u))).length +
      (encodeUint64Field 1#32 u.epoch).length +
      (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
      (encodeBytesField 3#32 u.hdr).length +
      (encodeBytesField 4#32 u.es).length +
      (encodeBytesField 5#32 u.ct1).length ≤ cap := by
    rw [hkey1, List.length_singleton] at hmsg_len
    dsimp only [V1State.Unchunked.Ct1Sent.encodedLen]
    have hrl : (V1State.Unchunked.Ct1Sent.encodeRaw u).length =
        (encodeUint64Field 1#32 u.epoch).length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
          (encodeBytesField 3#32 u.hdr).length + (encodeBytesField 4#32 u.es).length +
          (encodeBytesField 5#32 u.ct1).length := by
      rw [hraw_def]; simp only [List.length_append]
    omega
  have hcap_pos : 0 < cap := by omega
  have hcall_len : (ct1Ext pl block msgPtr vecPtr bufPtr dq u cap).calls 0 1
      (mkV4GprSpec 1 1 1 (encLenPre block msgPtr dq u) (encLenPost block msgPtr dq u)) :=
    Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (Arm64EnvCtx.withCallFam_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)))
  have hcall_vi : ∀ val cur, (ct1Ext pl block msgPtr vecPtr bufPtr dq u cap).calls 1 2
      (mkV4GprSpec 2 2 1 (varintPre vecPtr bufPtr cap (val, cur)) (varintPost vecPtr bufPtr cap (val, cur))) :=
    fun val cur => Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (Arm64EnvCtx.withCallFam_self _ _ _ _ (val, cur)))
  ipm have [pure hvf_pair, hvc, hvb, hvl, hvbs, hvu] consuming hvec by (vecCap_open hcap_pos)
  rcases hvf_pair with ⟨hvf, _⟩
  have hcap63 : cap < 2 ^ 63 := hvf.2.1
  have hbuf_bd : bufPtr.toNat + cap ≤ 2 ^ 64 := hvf.2.2.2
  have henc_lt63 : V1State.Unchunked.Ct1Sent.encodedLen u < 2 ^ 63 := by
    rw [hkey1, List.length_singleton] at hmsg_len
    dsimp only [V1State.Unchunked.Ct1Sent.encodedLen]; omega
  ipm have [hvu1, hvu_rest] consuming hvu by
    (AtomSep.Entails.of_eq (uninit_split_at bufPtr bs.length 1 cap (by omega) hbuf_bd))
  ipm exit
  prog_enter
  prog_steps_block
  prog_branch_false by
    have hne := bv64_cap_ne_len (by omega : bs.length < cap) (by omega)
    simp [hne]
  prog_enter
  prog_steps_block
  refine AtomSep.Entails.trans (Q :=
      UnchunkedCt1SentPBOwn block msgPtr dq u ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ [0x0a#8])) (by
    ipm enter; ipm ctx norm
    ipm frame!
    ipm goal apply by (vecCap_close_byte_v5 bs 0x0a#8 0x0a#32 rfl hvf (by omega))
    ipm frame!) ?_
  prog_ext_call! hcall_len => rvLen
  ipm enter as [[pure hrvLen, hmsg], hvec1]
  subst rvLen
  ipm exit
  prog_steps_block
  prog_ext_call! (hcall_vi (BitVec.ofNat 64 (V1State.Unchunked.Ct1Sent.encodedLen u)) (bs ++ [0x0a#8])) => _rvVi
  · exact ⟨rfl, rfl, by dsimp only; simp only [List.length_append, List.length_singleton]; omega⟩
  let bs2 := (bs ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.Ct1Sent.encodedLen u))
  ipm enter as [hvec2, _, hmsg]
  ipm have [pure h128, hhdr, hes, hct1, hauth, hepoch] consuming hmsg by ct1Msg_open
  ipm exit
  prog_steps_block
  by_cases hep : u.epoch = 0#64
  · prog_branch_true by simp [hep]
    have hfit4 : bs2.length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
        (encodeBytesField 3#32 u.hdr).length + (encodeBytesField 4#32 u.es).length +
        (encodeBytesField 5#32 u.ct1).length ≤ cap := by
      dsimp only [bs2]; simp only [List.length_append, List.length_singleton]; omega
    have hout4 : bs2 ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
        encodeBytesField 3#32 u.hdr ++ encodeBytesField 4#32 u.es ++ encodeBytesField 5#32 u.ct1 =
        bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u := by
      dsimp only [bs2]
      rw [hmsg_eq, hraw_def, hep, encodeUint64Field_zero, List.nil_append]
      simp only [List.append_assoc]
    ipm enter; ipm ctx norm
    ipm goal apply by (ct1_blk4_wp hcap_pos hvf hfit4 hout4)
    ipm goal split
    · exact h128
    · ipm frame!
      unfold SpqrByteVecCapOwn
      dsimp only [bs2]
      ipm frame!
  · prog_branch_false by simp [hep]
    have henc_ep : encodeUint64Field 1#32 u.epoch = [0x08#8] ++ encodeVarint u.epoch := by
      rw [encodeUint64Field_nonzero hep, hkey_ep]
    have hbs2_fit : bs2.length + 1 + (encodeVarint u.epoch).length +
        (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
        (encodeBytesField 3#32 u.hdr).length + (encodeBytesField 4#32 u.es).length +
        (encodeBytesField 5#32 u.ct1).length ≤ cap := by
      dsimp only [bs2]
      rw [henc_ep, List.length_append, List.length_singleton] at hlen_parts
      simp only [List.length_append, List.length_singleton]; omega
    ipm enter as [_, [[[[[hvec2, hhdr], hes], hct1], hauth], hepoch]]
    ipm have [hvc, hvb, hvl, hvbs, hvu1, hvu_rest] consuming hvec2 by
      (vecCap_open_split hcap_pos hvf (by omega : bs2.length + 1 ≤ cap))
    ipm exit
    prog_enter
    prog_steps_block
    prog_branch_false by
      have hne_c := bv64_cap_ne_len (by omega : bs2.length < cap) (by omega)
      simp [hne_c]
    prog_enter
    prog_steps_block
    refine AtomSep.Entails.trans (Q :=
        SpqrByteVecCapOwn vecPtr bufPtr cap (bs2 ++ [0x08#8]) ∗
        SpqrByteVecOwn block msgPtr dq u.hdr ∗
        SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗
        SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
        OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗
        ptsToU64 (msgPtr + 0x78#64) dq u.epoch) (by
      ipm enter; ipm ctx norm
      ipm frame!
      ipm goal apply by (vecCap_close_byte_v5 bs2 0x08#8 0x08#32 rfl hvf (by omega))
      ipm frame!) ?_
    prog_ext_call! (hcall_vi u.epoch (bs2 ++ [0x08#8])) => _rvVi
    · exact ⟨rfl, rfl, by dsimp only; simp only [List.length_append, List.length_singleton]; omega⟩
    prog_term
    let bs3 := (bs2 ++ [0x08#8]) ++ encodeVarint u.epoch
    have hfit4 : bs3.length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
        (encodeBytesField 3#32 u.hdr).length + (encodeBytesField 4#32 u.es).length +
        (encodeBytesField 5#32 u.ct1).length ≤ cap := by
      dsimp only [bs3]; simp only [List.length_append, List.length_singleton]; omega
    have hout4 : bs3 ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
        encodeBytesField 3#32 u.hdr ++ encodeBytesField 4#32 u.es ++ encodeBytesField 5#32 u.ct1 =
        bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u := by
      dsimp only [bs3, bs2]
      rw [hmsg_eq, hraw_def, henc_ep]
      simp only [List.append_assoc]
    ipm enter
    ipm goal apply by (ct1_blk4_wp hcap_pos hvf hfit4 hout4)
    ipm goal split
    · exact h128
    · ipm frame!
      unfold SpqrByteVecCapOwn
      dsimp only [bs3]
      ipm frame!

end LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgC
