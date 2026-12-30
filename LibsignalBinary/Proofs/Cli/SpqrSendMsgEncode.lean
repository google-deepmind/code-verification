/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVarint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeAuthDir -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePolyDec -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Cli.SpqrSendDefs
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgCBase
import GeneratedLean.VDec.CliV5MsgEncEkSentCt1RecvDecomp
import GeneratedLean.VDec.CliV5MsgEncCt1SentDecomp

/-!
# SPQR `unchunked::{EkSentCt1Received, Ct1Sent}::encode` & Umbrella Exports (`Cli.SpqrSendMsgEncode`)

Provides `0-sorry` ProofLib V5 pre-reserved `AbiCallOk` contracts for `msgEncEkSentCt1ReceivedAtom`
(`150i`) and `msgEncCt1SentAtom` (`197i`), plus umbrella re-exports in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendMsgEncode

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk MachineRegs SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 ptsToUninit StackBelow
  sepExists_intro pure_sepConj_intro_left pure_sepConj_elim_left)
open AtomSep.ABI.V2 (atomVeneersLoaded_of_noVeneers)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded AtomId)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint encodeKey encodeUint64Field
  encodeBytesField encodeMessage encodeOptMessage)
open ProofLib.V4 (SymId CallConvTable V4CallSpec)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg MidBlockCtx)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ExtSound_empty
  arm64ExtSound_withCall_abiCallOk_gpr arm64ExtSound_withCallFam_abiCallOk_gpr
  arm64ProgLinked_empty abiCallOk_of_wpProgCall_gpr aapcs64GprVals)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendPlacement CliSpqrSendLoadedCtx
  encLenEkSentCt1ReceivedAtom msgEncEkSentCt1ReceivedAtom encLenCt1SentAtom msgEncCt1SentAtom
  ratchetEncodeVarintAtom msgEncAuthenticatorAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn ProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (OptProtoAuthenticatorOwn UnchunkedEkSentCt1ReceivedPBOwn
  UnchunkedCt1SentPBOwn SpqrByteVecCapOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (bv64_cap_ne_len uninit_split_at
  ratchet_encode_varint_cap_code_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes (ctx_memcpy_uninit_ok bv64_sub_lt_iff
  VecElemTail VecElemExtra unpack_vec_elem vecElemTail_pos pack_vec_elem)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase (prostEncodedLenSpec
  prostMsgEncodeFixedTagCapSpec encodeBytesField_nil ctx_encode_varint
  VecCapFacts spqrByteVecCapOwn_drop_pure spqrByteVecCapOwn_close_byte
  spqrByteVecCapOwn_close_slice)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeAuthDir (msg_enc_authenticator_cap_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase (encodeMessage_len_eq)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgCBase (encodeUint64Field_zero
  encodeUint64Field_nonzero encodeBytesField_pos cmn_one_ofNat_eq_zero_false)
open GeneratedLean.VDec.CliV5MsgEncEkSentCt1RecvDecomp (cliMsgEncEkSentCt1Recv_cc
  cliMsgEncEkSentCt1Recv_ccTable cliMsgEncEkSentCt1Recv_hints cliMsgEncEkSentCt1Recv_l2
  cliMsgEncEkSentCt1Recv_lowerSoundWith)
open GeneratedLean.VDec.CliV5MsgEncCt1SentDecomp (cliMsgEncCt1Sent_cc
  cliMsgEncCt1Sent_ccTable cliMsgEncCt1Sent_hints cliMsgEncCt1Sent_l2
  cliMsgEncCt1Sent_lowerSoundWith)

export LibsignalBinary.Proofs.Cli.SpqrSendVarint (prostEncodeVarintCapSpec
  ratchet_encode_varint_cap_code_ok ratchet_encode_varint_cap_atom_ok)
export LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes (prostBytesEncodeRepeatedCapSpec
  ratchet_bytes_encode_repeated_cap_atom_ok)
export LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase (prostEncodedLenSpec
  prostMsgEncodeChainParamsCapSpec prostMsgEncodeFixedTagCapSpec prostMsgEncodeDynTagCapSpec
  msg_enc_chain_params_cap_atom_ok)
export LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeAuthDir (msg_enc_authenticator_cap_atom_ok
  msg_enc_epoch_direction_cap_atom_ok)
export LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePolyDec (msg_enc_poly_decoder_cap_atom_ok
  msg_enc_proto_poly_decoder_cap_atom_ok msg_enc_poly_encoder_cap_atom_ok
  msg_enc_proto_poly_encoder_cap_atom_ok)

/-! ## 1. Legacy Stack Frame Definition & Shared V5 Specs / Linking -/

@[expose] def MsgCStackFrame (rb : MachineRegs) (subStack : Nat) : SepProp :=
  StackBelow (rb.sp - 64#64) subStack ∗
  ptsTo (rb.sp - 64#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsToU64 (rb.sp - 64#64 + 16#64) .full rb.x23 ∗
  ptsToUninit (rb.sp - 64#64 + 24#64) 8 ∗
  ptsTo (rb.sp - 64#64 + 32#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 64#64 + 48#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

private theorem ctx_code_msg_uc_ek_ct1 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) : ctx ⊢ CodeAtomLoaded msgEncEkSentCt1ReceivedAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

private theorem ctx_code_msg_uc_ct1 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) : ctx ⊢ CodeAtomLoaded msgEncCt1SentAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

private def ucStackOf : SymId → Nat
  | 0 => 112 | 1 => 48 | 2 => 112 | 3 => 0 | 4 => 0 | _ => 176

private def encLenPre (msgPtr : BitVec 64) (msgOwn : SepProp) (encLen : Nat)
    (args : List (BitVec 64)) : SepProp :=
  ⌜args = [msgPtr] ∧ encLen < 2 ^ 63⌝ ∗ msgOwn

private def encLenPost (msgOwn : SepProp) (encLen : Nat)
    (_ : List (BitVec 64)) (rets : List (BitVec 64)) : SepProp :=
  ⌜rets = [BitVec.ofNat 64 encLen]⌝ ∗ msgOwn

private def varintPre (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (p : BitVec 64 × List (BitVec 8)) (args : List (BitVec 64)) : SepProp :=
  ⌜args = [p.1, vecPtr] ∧ p.2.length + (encodeVarint p.1).length ≤ cap⌝ ∗
  SpqrByteVecCapOwn vecPtr bufPtr cap p.2

private def varintPost (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (p : BitVec 64 × List (BitVec 8)) (_ _ : List (BitVec 64)) : SepProp :=
  SpqrByteVecCapOwn vecPtr bufPtr cap (p.2 ++ encodeVarint p.1)

private def authPre (block : BitVec 64 → Nat → SepProp) (authPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (cap : Nat) (p : ProtoAuthenticator × List (BitVec 8))
    (args : List (BitVec 64)) : SepProp :=
  ⌜args = [authPtr, vecPtr] ∧
    p.2.length + (encodeMessage ProtoAuthenticator.encodeRaw 2#32 p.1).length ≤ cap⌝ ∗
  ProtoAuthenticatorOwn block authPtr dq p.1 ∗ SpqrByteVecCapOwn vecPtr bufPtr cap p.2

private def authPost (block : BitVec 64 → Nat → SepProp) (authPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (cap : Nat) (p : ProtoAuthenticator × List (BitVec 8))
    (_ _ : List (BitVec 64)) : SepProp :=
  ProtoAuthenticatorOwn block authPtr dq p.1 ∗
  SpqrByteVecCapOwn vecPtr bufPtr cap (p.2 ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 p.1)

private def memcpyPre (dq : Dfrac) (srcBs : List (BitVec 8)) (args : List (BitVec 64)) : SepProp :=
  match args with
  | [dst, src, len] =>
    ⌜srcBs.length = len.toNat ∧ dst.toNat + len.toNat ≤ 2 ^ 64 ∧ src.toNat + len.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit dst srcBs.length ∗ ptsTo src dq srcBs
  | _ => ⌜False⌝

private def memcpyPost (dq : Dfrac) (srcBs : List (BitVec 8))
    (args _ : List (BitVec 64)) : SepProp :=
  match args with
  | [dst, src, _] => ptsTo dst .full srcBs ∗ ptsTo src dq srcBs
  | _ => ⌜False⌝

private def ucSymAddr (pl : LinkPlacement) (entryAtom encLenAtom : CodeAtom) : SymId → BitVec 64
  | 0 => pl.atomAddr encLenAtom.id
  | 1 => pl.atomAddr ratchetEncodeVarintAtom.id
  | 2 => pl.atomAddr msgEncAuthenticatorAtom.id
  | 3 => pl.symAddr "memcpy"
  | 4 => pl.atomAddr (AtomId.mk "libsignal_cli_ratchet" 38)
  | _ => pl.atomAddr entryAtom.id

private def ucExt (pl : LinkPlacement) (ccTable : CallConvTable Arm64Loc)
    (entryAtom encLenAtom : CodeAtom)
    (block : BitVec 64 → Nat → SepProp) (msgPtr authOff vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (msgOwn : SepProp) (encLen cap : Nat) : Arm64EnvCtx :=
  ((((Arm64EnvCtx.empty (ucSymAddr pl entryAtom encLenAtom) ccTable).withCall 0 1
      (mkV4GprSpec 1 1 1 (encLenPre msgPtr msgOwn encLen) (encLenPost msgOwn encLen))).withCallFam 1 2
      (fun p => mkV4GprSpec 2 2 1 (varintPre vecPtr bufPtr cap p) (varintPost vecPtr bufPtr cap p))).withCallFam 2 2
      (fun p => mkV4GprSpec 2 2 1 (authPre block (msgPtr + authOff) vecPtr bufPtr dq cap p)
        (authPost block (msgPtr + authOff) vecPtr bufPtr dq cap p))).withCallFam 3 3
      (fun srcBs => mkV4GprSpec 3 3 1 (memcpyPre dq srcBs) (memcpyPost dq srcBs))

private theorem ucExt_call0 (pl : LinkPlacement) (ccTable : CallConvTable Arm64Loc)
    (entryAtom encLenAtom : CodeAtom) (block : BitVec 64 → Nat → SepProp)
    (msgPtr authOff vecPtr bufPtr : BitVec 64) (dq : Dfrac) (msgOwn : SepProp) (encLen cap : Nat) :
    (ucExt pl ccTable entryAtom encLenAtom block msgPtr authOff vecPtr bufPtr dq msgOwn encLen cap).calls
      0 1 (mkV4GprSpec 1 1 1 (encLenPre msgPtr msgOwn encLen) (encLenPost msgOwn encLen)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)))

private theorem ucExt_call1 (pl : LinkPlacement) (ccTable : CallConvTable Arm64Loc)
    (entryAtom encLenAtom : CodeAtom) (block : BitVec 64 → Nat → SepProp)
    (msgPtr authOff vecPtr bufPtr : BitVec 64) (dq : Dfrac) (msgOwn : SepProp) (encLen cap : Nat)
    (val : BitVec 64) (curBs : List (BitVec 8)) :
    (ucExt pl ccTable entryAtom encLenAtom block msgPtr authOff vecPtr bufPtr dq msgOwn encLen cap).calls
      1 2 (mkV4GprSpec 2 2 1 (varintPre vecPtr bufPtr cap (val, curBs))
        (varintPost vecPtr bufPtr cap (val, curBs))) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ _ _ _ (val, curBs)))

private theorem ucExt_call2 (pl : LinkPlacement) (ccTable : CallConvTable Arm64Loc)
    (entryAtom encLenAtom : CodeAtom) (block : BitVec 64 → Nat → SepProp)
    (msgPtr authOff vecPtr bufPtr : BitVec 64) (dq : Dfrac) (msgOwn : SepProp) (encLen cap : Nat)
    (a : ProtoAuthenticator) (curBs : List (BitVec 8)) :
    (ucExt pl ccTable entryAtom encLenAtom block msgPtr authOff vecPtr bufPtr dq msgOwn encLen cap).calls
      2 2 (mkV4GprSpec 2 2 1 (authPre block (msgPtr + authOff) vecPtr bufPtr dq cap (a, curBs))
        (authPost block (msgPtr + authOff) vecPtr bufPtr dq cap (a, curBs))) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ (a, curBs))

private theorem ucExt_call3 (pl : LinkPlacement) (ccTable : CallConvTable Arm64Loc)
    (entryAtom encLenAtom : CodeAtom) (block : BitVec 64 → Nat → SepProp)
    (msgPtr authOff vecPtr bufPtr : BitVec 64) (dq : Dfrac) (msgOwn : SepProp) (encLen cap : Nat)
    (srcBs : List (BitVec 8)) :
    (ucExt pl ccTable entryAtom encLenAtom block msgPtr authOff vecPtr bufPtr dq msgOwn encLen cap).calls
      3 3 (mkV4GprSpec 3 3 1 (memcpyPre dq srcBs) (memcpyPost dq srcBs)) :=
  Arm64EnvCtx.withCallFam_self _ _ _ _ srcBs

private theorem ucExtSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc}
    {entryAtom encLenAtom : CodeAtom}
    (block : BitVec 64 → Nat → SepProp) (msgPtr authOff vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (msgOwn : SepProp) (encLen cap : Nat)
    (hcc1 : ccTable.lookup 1 = some (ProofLib.Arm64.V4.aapcs64CallConv 1 1 0 0 false))
    (hcc2 : ccTable.lookup 2 = some (ProofLib.Arm64.V4.aapcs64CallConv 2 1 0 0 false))
    (hcc3 : ccTable.lookup 3 = some (ProofLib.Arm64.V4.aapcs64CallConv 3 1 0 0 false))
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenAtom.id) ctx
      (prostEncodedLenSpec msgPtr msgOwn encLen 112)) :
    Arm64ExtSound onExit ctx
      (ucExt pl ccTable entryAtom encLenAtom block msgPtr authOff vecPtr bufPtr dq msgOwn encLen cap)
      ucStackOf .sysv := by
  have h0 := arm64ExtSound_empty (onExit := onExit) (ctx := ctx) (flavor := .sysv)
    (ucSymAddr pl entryAtom encLenAtom) ccTable ucStackOf
  have h1 := arm64ExtSound_withCall_abiCallOk_gpr (sym := 0) (ccId := 1)
    (abiSpec := prostEncodedLenSpec msgPtr msgOwn encLen 112) h0 hcc1 (le_refl 112)
    (preFn := encLenPre msgPtr msgOwn encLen) (postFn := encLenPost msgOwn encLen)
    (fun _ => by
      simp only [encLenPre, aapcs64GprVals, prostEncodedLenSpec, List.cons.injEq, and_true]
      exact Entails.refl _)
    (fun _ _ => by
      simp only [encLenPost, aapcs64GprVals, prostEncodedLenSpec, List.cons.injEq, and_true]
      exact Entails.refl _)
    henc_len
  have h2 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 1) (ccId := 2)
    (abiSpec := fun (p : BitVec 64 × List (BitVec 8)) =>
      prostEncodeVarintCapSpec p.1 vecPtr bufPtr cap p.2)
    h1 hcc2 (fun _ => le_refl 48)
    (preFn := varintPre vecPtr bufPtr cap) (postFn := varintPost vecPtr bufPtr cap)
    (fun _ _ => by
      simp only [varintPre, aapcs64GprVals, prostEncodeVarintCapSpec, List.cons.injEq, and_true, and_assoc]
      exact Entails.refl _)
    (fun _ _ _ => Entails.refl _)
    (fun p => ratchet_encode_varint_cap_code_ok p.1 vecPtr bufPtr cap p.2 (ctx_encode_varint hctx))
  have h3 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 2) (ccId := 2)
    (abiSpec := fun (p : ProtoAuthenticator × List (BitVec 8)) =>
      prostMsgEncodeFixedTagCapSpec (msgPtr + authOff) vecPtr bufPtr
        (ProtoAuthenticatorOwn block (msgPtr + authOff) dq p.1)
        (encodeMessage ProtoAuthenticator.encodeRaw 2#32 p.1) cap p.2 112)
    h2 hcc2 (fun _ => le_refl 112)
    (preFn := authPre block (msgPtr + authOff) vecPtr bufPtr dq cap)
    (postFn := authPost block (msgPtr + authOff) vecPtr bufPtr dq cap)
    (fun _ _ => by
      simp only [authPre, aapcs64GprVals, prostMsgEncodeFixedTagCapSpec, List.cons.injEq, and_true, and_assoc]
      exact Entails.refl _)
    (fun _ _ _ => Entails.refl _)
    (fun p => msg_enc_authenticator_cap_atom_ok block (msgPtr + authOff) vecPtr bufPtr dq p.1
      cap p.2 hpl hctx)
  exact arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 3) (ccId := 3)
    (abiSpec := fun srcBs => VerifiedLibraries.MuslRust.memcpyUninitSpec dq srcBs)
    h3 hcc3 (fun _ => le_refl 0)
    (preFn := memcpyPre dq) (postFn := memcpyPost dq)
    (fun _ _ => by
      simp only [memcpyPre, aapcs64GprVals, VerifiedLibraries.MuslRust.memcpyUninitSpec]
      apply pure_sepConj_elim_left; rintro ⟨hlen, h1, h2⟩
      exact pure_sepConj_intro_left ⟨hlen, h1, h2⟩ (by rw [← hlen]; exact Entails.refl _))
    (fun _ _ _ => by
      simp only [memcpyPost, aapcs64GprVals, VerifiedLibraries.MuslRust.memcpyUninitSpec]
      sep_cancel)
    (fun srcBs => ctx_memcpy_uninit_ok dq srcBs hpl hctx)

private def ekProg : MidProg :=
  MidProg.add MidProg.empty 5 {
    fn := cliMsgEncEkSentCt1Recv_l2, cc := 0
    abPred := ProofLib.Arm64.V4.FrameChunksAbLayout
      cliMsgEncEkSentCt1Recv_hints.frameSize cliMsgEncEkSentCt1Recv_hints.chunks
  }

private def ct1Prog : MidProg :=
  MidProg.add MidProg.empty 5 {
    fn := cliMsgEncCt1Sent_l2, cc := 0
    abPred := ProofLib.Arm64.V4.FrameChunksAbLayout
      cliMsgEncCt1Sent_hints.frameSize cliMsgEncCt1Sent_hints.chunks
  }

private theorem ekLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.EkSentCt1Received) (cap : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenEkSentCt1ReceivedAtom.id) ctx
      (prostEncodedLenSpec msgPtr (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u)
        (V1State.Unchunked.EkSentCt1Received.encodedLen u) 112)) :
    Arm64ProgLinked onExit ctx ekProg
      (ucExt pl cliMsgEncEkSentCt1Recv_ccTable msgEncEkSentCt1ReceivedAtom
        encLenEkSentCt1ReceivedAtom block msgPtr 0x30#64 vecPtr bufPtr dq
        (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u)
        (V1State.Unchunked.EkSentCt1Received.encodedLen u) cap)
      ucStackOf .sysv := by
  have hExt := ucExtSound (ccTable := cliMsgEncEkSentCt1Recv_ccTable)
    (entryAtom := msgEncEkSentCt1ReceivedAtom) (encLenAtom := encLenEkSentCt1ReceivedAtom)
    block msgPtr 0x30#64 vecPtr bufPtr dq
    (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u)
    (V1State.Unchunked.EkSentCt1Received.encodedLen u) cap
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpl hctx henc_len
  refine (arm64ProgLinked_empty hExt).add (cc := cliMsgEncEkSentCt1Recv_cc)
    (by simp only [ucExt, Arm64EnvCtx.withCallFam_callConvs, Arm64EnvCtx.withCall_callConvs,
      Arm64EnvCtx.empty]; decide +kernel)
    fun envCtx _ _ _ hCalls => ?_
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded msgEncEkSentCt1ReceivedAtom pl :=
    Entails.trans (by sep_cancel)
      (atomVeneersLoaded_of_noVeneers (hpl.no_veneers msgEncEkSentCt1ReceivedAtom.id))
  exact cliMsgEncEkSentCt1Recv_lowerSoundWith onExit pl ctx envCtx 112
    (fun d => ucStackOf d.sym) (ctx_code_msg_uc_ek_ct1 hctx) hVen (by decide +kernel)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [cliMsgEncEkSentCt1Recv_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hSpec := hCalls desc.sym desc.ccId calleeCc sig spec hcc
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, by rw [LinkPlacement.resolveTarget_atom_zero]; convert hSpec hsig hcall using 2; exact congrArg pl.atomAddr (by decide +kernel)⟩
      · exact ⟨rfl, by rw [LinkPlacement.resolveTarget_atom_zero]; convert hSpec hsig hcall using 2; exact congrArg pl.atomAddr (by decide +kernel)⟩
      · exact ⟨rfl, by rw [LinkPlacement.resolveTarget_atom_zero]; convert hSpec hsig hcall using 2; exact congrArg pl.atomAddr (by decide +kernel)⟩
      · exact ⟨rfl, by simpa only [LinkPlacement.resolveTarget_sym_zero, ucExt, ucSymAddr,
          Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty] using hSpec hsig hcall⟩
      · exact ⟨rfl, by rw [LinkPlacement.resolveTarget_atom_zero]; convert hSpec hsig hcall using 2; exact congrArg pl.atomAddr (by decide +kernel)⟩)

private theorem ct1Linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.Ct1Sent) (cap : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenCt1SentAtom.id) ctx
      (prostEncodedLenSpec msgPtr (UnchunkedCt1SentPBOwn block msgPtr dq u)
        (V1State.Unchunked.Ct1Sent.encodedLen u) 112)) :
    Arm64ProgLinked onExit ctx ct1Prog
      (ucExt pl cliMsgEncCt1Sent_ccTable msgEncCt1SentAtom
        encLenCt1SentAtom block msgPtr 0x48#64 vecPtr bufPtr dq
        (UnchunkedCt1SentPBOwn block msgPtr dq u)
        (V1State.Unchunked.Ct1Sent.encodedLen u) cap)
      ucStackOf .sysv := by
  have hExt := ucExtSound (ccTable := cliMsgEncCt1Sent_ccTable)
    (entryAtom := msgEncCt1SentAtom) (encLenAtom := encLenCt1SentAtom)
    block msgPtr 0x48#64 vecPtr bufPtr dq
    (UnchunkedCt1SentPBOwn block msgPtr dq u)
    (V1State.Unchunked.Ct1Sent.encodedLen u) cap
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hpl hctx henc_len
  refine (arm64ProgLinked_empty hExt).add (cc := cliMsgEncCt1Sent_cc)
    (by simp only [ucExt, Arm64EnvCtx.withCallFam_callConvs, Arm64EnvCtx.withCall_callConvs,
      Arm64EnvCtx.empty]; decide +kernel)
    fun envCtx _ _ _ hCalls => ?_
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded msgEncCt1SentAtom pl :=
    Entails.trans (by sep_cancel)
      (atomVeneersLoaded_of_noVeneers (hpl.no_veneers msgEncCt1SentAtom.id))
  exact cliMsgEncCt1Sent_lowerSoundWith onExit pl ctx envCtx 112
    (fun d => ucStackOf d.sym) (ctx_code_msg_uc_ct1 hctx) hVen (by decide +kernel)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [cliMsgEncCt1Sent_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hSpec := hCalls desc.sym desc.ccId calleeCc sig spec hcc
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, by rw [LinkPlacement.resolveTarget_atom_zero]; convert hSpec hsig hcall using 2; exact congrArg pl.atomAddr (by decide +kernel)⟩
      · exact ⟨rfl, by rw [LinkPlacement.resolveTarget_atom_zero]; convert hSpec hsig hcall using 2; exact congrArg pl.atomAddr (by decide +kernel)⟩
      · exact ⟨rfl, by rw [LinkPlacement.resolveTarget_atom_zero]; convert hSpec hsig hcall using 2; exact congrArg pl.atomAddr (by decide +kernel)⟩
      · exact ⟨rfl, by simpa only [LinkPlacement.resolveTarget_sym_zero, ucExt, ucSymAddr,
          Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty] using hSpec hsig hcall⟩
      · exact ⟨rfl, by rw [LinkPlacement.resolveTarget_atom_zero]; convert hSpec hsig hcall using 2; exact congrArg pl.atomAddr (by decide +kernel)⟩)

/-! ## 2. Ownership Combinators & Shared Step Macros -/

private theorem drop_pers_left {C P : SepProp} [SepPersistent C] : C ∗ P ⊢ P := by sep_cancel

private theorem entails_extract_vecCapFacts {A Q : SepProp} {vecPtr bufPtr : BitVec 64}
    {cap : Nat} {bs : List (BitVec 8)} (hpos : 0 < cap)
    (hk : VecCapFacts vecPtr bufPtr cap →
      (A ∗ ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢ Q) :
    (A ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs) ⊢ Q := by
  unfold SpqrByteVecCapOwn
  have hc0 : cap ≠ 0 := by omega
  simp only [hc0, ↓reduceIte]
  rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hvec24, _, hcap63, hbufNe, hbufBd⟩
  exact Entails.trans (by sep_perm) (hk ⟨hvec24, hcap63, hbufNe, hbufBd⟩)

private theorem open_vec_cap_ent {A Q : SepProp} {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (curBs : List (BitVec 8)) (hpos : 0 < cap)
    (hk : (A ∗ ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 curBs.length) ∗
      ptsTo bufPtr .full curBs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 curBs.length) (cap - curBs.length)) ⊢ Q) :
    (A ∗ SpqrByteVecCapOwn vecPtr bufPtr cap curBs) ⊢ Q :=
  Entails.trans (AtomSep.sepConj_mono_right A (spqrByteVecCapOwn_drop_pure cap curBs hpos)) hk

private theorem close_vec_byte_ent {A Q : SepProp} {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (curBs : List (BitVec 8)) (b : BitVec 8) (hvf : VecCapFacts vecPtr bufPtr cap)
    (hle : curBs.length + 1 ≤ cap)
    (hk : (A ∗ SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ [b])) ⊢ Q) :
    (ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full (ProofLib.V4.Val.encodeLE .w8 (.int .w8 b)) ∗
      ptsTo (vecPtr + 16#64) .full (ProofLib.V4.Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 curBs.length + 1#64))) ∗
      A ∗ ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsTo bufPtr .full curBs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + 1)) (cap - (curBs.length + 1))) ⊢ Q := by
  have h1 : (ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full (ProofLib.V4.Val.encodeLE .w8 (.int .w8 b)) ∗
      ptsTo (vecPtr + 16#64) .full (ProofLib.V4.Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 curBs.length + 1#64))) ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsTo bufPtr .full curBs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + 1)) (cap - (curBs.length + 1))) ⊢
      SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ [b]) := by
    change (ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full [b] ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 curBs.length + 1#64) ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsTo bufPtr .full curBs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + 1)) (cap - (curBs.length + 1))) ⊢ _
    exact Entails.trans (by sep_perm) (spqrByteVecCapOwn_close_byte curBs b hvf hle)
  exact Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_right A h1) hk)

private theorem close_vec_slice_ent {A Q : SepProp} {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (curBs fbs : List (BitVec 8)) (hpos : 0 < cap) (hvf : VecCapFacts vecPtr bufPtr cap)
    (hle : curBs.length + fbs.length ≤ cap)
    (hk : (A ∗ SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ fbs)) ⊢ Q) :
    (ptsTo (vecPtr + 16#64) .full (ProofLib.V4.Val.encodeLE .w64
        (.int .w64 (BitVec.ofNat 64 curBs.length + BitVec.ofNat 64 fbs.length))) ∗
      ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full fbs ∗
      A ∗ ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsTo bufPtr .full curBs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + fbs.length)) (cap - (curBs.length + fbs.length))) ⊢ Q := by
  have h1 : (ptsTo (vecPtr + 16#64) .full (ProofLib.V4.Val.encodeLE .w64
        (.int .w64 (BitVec.ofNat 64 curBs.length + BitVec.ofNat 64 fbs.length))) ∗
      ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full fbs ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsTo bufPtr .full curBs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + fbs.length)) (cap - (curBs.length + fbs.length))) ⊢
      SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ fbs) := by
    change (ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 curBs.length + BitVec.ofNat 64 fbs.length) ∗
      ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full fbs ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsTo bufPtr .full curBs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + fbs.length)) (cap - (curBs.length + fbs.length))) ⊢ _
    exact Entails.trans (by sep_perm) (spqrByteVecCapOwn_close_slice curBs fbs hpos hvf hle)
  exact Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_right A h1) hk)

private theorem unpack_ek_pb_ent {R Q : SepProp} {block : BitVec 64 → Nat → SepProp}
    {msgPtr : BitVec 64} {dq : Dfrac} {u : V1State.Unchunked.EkSentCt1Received}
    (hk : msgPtr.toNat + 0x68 ≤ 2 ^ 64 →
      (SpqrByteVecOwn block msgPtr dq u.dk ∗ SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
       OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗
       ptsToU64 (msgPtr + 0x60#64) dq u.epoch ∗ R) ⊢ Q) :
    (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u ∗ R) ⊢ Q := by
  unfold UnchunkedEkSentCt1ReceivedPBOwn; rw [AtomSep.sepConj_assoc]
  apply pure_sepConj_elim_left; intro h; exact Entails.trans (by sep_perm) (hk h)

private theorem unpack_ct1_pb_ent {R Q : SepProp} {block : BitVec 64 → Nat → SepProp}
    {msgPtr : BitVec 64} {dq : Dfrac} {u : V1State.Unchunked.Ct1Sent}
    (hk : msgPtr.toNat + 0x80 ≤ 2 ^ 64 →
      (SpqrByteVecOwn block msgPtr dq u.hdr ∗ SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗
       SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
       OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗
       ptsToU64 (msgPtr + 0x78#64) dq u.epoch ∗ R) ⊢ Q) :
    (UnchunkedCt1SentPBOwn block msgPtr dq u ∗ R) ⊢ Q := by
  unfold UnchunkedCt1SentPBOwn; rw [AtomSep.sepConj_assoc]
  apply pure_sepConj_elim_left; intro h; exact Entails.trans (by sep_perm) (hk h)

private theorem unpack_vec_elem_ent {R Q : SepProp} {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {dq : Dfrac} {v : List (BitVec 8)}
    (hk : ∀ (vCap : Nat) (vPtr : BitVec 64),
      p.toNat + 24 ≤ 2 ^ 64 → v.length ≤ vCap → vCap < 2 ^ 63 →
      vPtr ≠ 0#64 → vPtr.toNat + vCap ≤ 2 ^ 64 →
      (ptsToU64 p dq (BitVec.ofNat 64 vCap) ∗ ptsToU64 (p + 8#64) dq vPtr ∗
       ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 v.length) ∗
       VecElemTail block vPtr dq vCap v ∗ R) ⊢ Q) :
    (SpqrByteVecOwn block p dq v ∗ R) ⊢ Q := by
  rw [unpack_vec_elem, AtomSep.sepExists_sepConj_left]; apply AtomSep.sepExists_elim; intro vCap
  rw [AtomSep.sepExists_sepConj_left]; apply AtomSep.sepExists_elim; intro vPtr
  rw [AtomSep.sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨h1, h2, h3, h4, h5⟩
  exact Entails.trans (by sep_perm) (hk vCap vPtr h1 h2 h3 h4 h5)

private theorem unpack_opt_auth_none_ent {R Q : SepProp} {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {dq : Dfrac}
    (hk : ∀ (tail : List (BitVec 8)), p.toNat + 0x30 ≤ 2 ^ 64 → tail.length = 40 →
      (ptsToU64 p dq vecNoneNicheWord ∗ ptsTo (p + 8#64) dq tail ∗ R) ⊢ Q) :
    (OptProtoAuthenticatorOwn block p dq none ∗ R) ⊢ Q := by
  unfold OptProtoAuthenticatorOwn; rw [AtomSep.sepExists_sepConj_left]
  apply AtomSep.sepExists_elim; intro tail; rw [AtomSep.sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨h1, h2⟩; exact Entails.trans (by sep_perm) (hk tail h1 h2)

private theorem unpack_opt_auth_some_ent {R Q : SepProp} {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {dq : Dfrac} {a : ProtoAuthenticator}
    (hk : p.toNat + 48 ≤ 2 ^ 64 → ∀ (rCap : Nat) (rPtr : BitVec 64),
      p.toNat + 24 ≤ 2 ^ 64 → a.rootKey.length ≤ rCap → rCap < 2 ^ 63 →
      rPtr ≠ 0#64 → rPtr.toNat + rCap ≤ 2 ^ 64 →
      (ptsToU64 p dq (BitVec.ofNat 64 rCap) ∗ ptsToU64 (p + 8#64) dq rPtr ∗
       ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 a.rootKey.length) ∗
       VecElemTail block rPtr dq rCap a.rootKey ∗
       SpqrByteVecOwn block (p + 24#64) dq a.macKey ∗ R) ⊢ Q) :
    (OptProtoAuthenticatorOwn block p dq (some a) ∗ R) ⊢ Q := by
  unfold OptProtoAuthenticatorOwn ProtoAuthenticatorOwn
  rw [AtomSep.sepConj_assoc]; apply pure_sepConj_elim_left; intro ha48; rw [AtomSep.sepConj_assoc]
  exact unpack_vec_elem_ent fun rCap rPtr h1 h2 h3 h4 h5 =>
    Entails.trans (by sep_perm) (hk ha48 rCap rPtr h1 h2 h3 h4 h5)

private theorem pack_opt_auth_none_ent {R Q : SepProp} {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {dq : Dfrac} {tail : List (BitVec 8)}
    (ha48 : p.toNat + 0x30 ≤ 2 ^ 64) (htail40 : tail.length = 40)
    (hk : (OptProtoAuthenticatorOwn block p dq none ∗ R) ⊢ Q) :
    (ptsToU64 p dq vecNoneNicheWord ∗ ptsTo (p + 8#64) dq tail ∗ R) ⊢ Q := by
  have h1 : (ptsToU64 p dq vecNoneNicheWord ∗ ptsTo (p + 8#64) dq tail) ⊢
      OptProtoAuthenticatorOwn block p dq none := by
    unfold OptProtoAuthenticatorOwn; dsimp only
    exact Entails.trans (pure_sepConj_intro_left (And.intro ha48 htail40) (Entails.refl _))
      (sepExists_intro (fun t => ⌜p.toNat + 0x30 ≤ 2 ^ 64 ∧ t.length = 40⌝ ∗
        ptsToU64 p dq vecNoneNicheWord ∗ ptsTo (p + 8#64) dq t) tail)
  exact Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left R h1) hk)

private theorem pack_opt_auth_some_ent {R Q : SepProp} {block : BitVec 64 → Nat → SepProp}
    {p rPtr : BitVec 64} {dq : Dfrac} {rCap : Nat} {a : ProtoAuthenticator}
    (ha48 : p.toNat + 48 ≤ 2 ^ 64) (hr24 : p.toNat + 24 ≤ 2 ^ 64)
    (hrLe : a.rootKey.length ≤ rCap) (hr63 : rCap < 2 ^ 63)
    (hrNe : rPtr ≠ 0#64) (hrBd : rPtr.toNat + rCap ≤ 2 ^ 64)
    (hk : (ProtoAuthenticatorOwn block p dq a ∗ R) ⊢ Q) :
    (ptsToU64 p dq (BitVec.ofNat 64 rCap) ∗ ptsToU64 (p + 8#64) dq rPtr ∗
     ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 a.rootKey.length) ∗
     VecElemTail block rPtr dq rCap a.rootKey ∗
     SpqrByteVecOwn block (p + 24#64) dq a.macKey ∗ R) ⊢ Q := by
  have h1 : (ptsToU64 p dq (BitVec.ofNat 64 rCap) ∗ ptsToU64 (p + 8#64) dq rPtr ∗
      ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 a.rootKey.length) ∗
      VecElemTail block rPtr dq rCap a.rootKey ∗
      SpqrByteVecOwn block (p + 24#64) dq a.macKey) ⊢ ProtoAuthenticatorOwn block p dq a := by
    unfold ProtoAuthenticatorOwn
    refine pure_sepConj_intro_left ha48 (Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 p dq (BitVec.ofNat 64 rCap) ∗ ptsToU64 (p + 8#64) dq rPtr ∗
       ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 a.rootKey.length) ∗
       VecElemTail block rPtr dq rCap a.rootKey) ∗
      SpqrByteVecOwn block (p + 24#64) dq a.macKey) ?_)
    exact AtomSep.sepConj_mono_left (SpqrByteVecOwn block (p + 24#64) dq a.macKey)
      (pack_vec_elem block p rPtr dq rCap a.rootKey hr24 hrLe hr63 hrNe hrBd)
  exact Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left R h1) hk)

private theorem bv64_ofNat_beq_zero_false {n : Nat} (hpos : 1 ≤ n) (hlt : n < 2 ^ 63) :
    (BitVec.ofNat 64 n == 0#64) = false := by
  apply beq_false_of_ne; intro h; have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at this; omega

private theorem memcpy_cap_bounds {midLen vLen cap : Nat} {bufPtr srcPtr : BitVec 64}
    (hvPos : 1 ≤ vLen) (hfit : midLen + vLen ≤ cap) (hcap63 : cap < 2 ^ 63)
    (hbufBd : bufPtr.toNat + cap ≤ 2 ^ 64) (hsrcBd : srcPtr.toNat + vLen ≤ 2 ^ 64) :
    vLen = (BitVec.ofNat 64 vLen).toNat ∧
    (bufPtr + BitVec.ofNat 64 midLen).toNat + (BitVec.ofNat 64 vLen).toNat ≤ 2 ^ 64 ∧
    srcPtr.toNat + (BitVec.ofNat 64 vLen).toNat ≤ 2 ^ 64 := by
  have hv64 : vLen < 2 ^ 64 := by omega
  have hm64 : midLen < 2 ^ 64 := by omega
  have hadd : (bufPtr + BitVec.ofNat 64 midLen).toNat = bufPtr.toNat + midLen := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm64,
      Nat.mod_eq_of_lt (by omega : bufPtr.toNat + midLen < 2 ^ 64)]
  refine ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64], ?_, ?_⟩
  · rw [hadd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]; omega
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]; omega

set_option hygiene false in
/-- Step `B0..B1` (tag `0x0a`, `enc_len`, `varint(enc_len)`), leaving `bs0` and `SpqrByteVecCapOwn ∗ msgOwn`. -/
local macro "step_v5_uc_b01" encodeRaw:ident "," encodedLen:ident "," msgOwn:term : tactic => `(tactic| (
  refine Entails.trans drop_pers_left ?_
  apply pure_sepConj_elim_left; rintro ⟨hEq, hfit⟩
  simp only [List.cons.injEq, and_true] at hEq
  rcases hEq with ⟨hx0, hx1⟩; rw [hx0, hx1]
  have hkey1 : encodeKey 1#32 .lengthDelimited = [0x0a#8] := by decide +kernel
  have hkey1_len : (encodeKey 1#32 .lengthDelimited).length = 1 := by rw [hkey1]; rfl
  have hmsg_pos : 1 ≤ (encodeMessage $encodeRaw 1#32 u).length := by
    rw [encodeMessage_len_eq, hkey1_len]; omega
  have hpos_cap : 0 < cap := by omega
  refine entails_extract_vecCapFacts hpos_cap fun hvf => ?_
  obtain ⟨hvec24, hcap63, hbufNe, hbufBd⟩ := hvf
  have hraw_len : ($encodeRaw u).length = $encodedLen u := by
    simp [$encodeRaw:ident, $encodedLen:ident]
  have hencLen_lt : $encodedLen u < 2 ^ 63 := by
    have h1 := hfit; rw [encodeMessage_len_eq, hraw_len] at h1; omega
  prog_inline; intro ab _
  prog_steps_block
  rw [ite_eq_right (fun h => absurd h (bv64_cap_ne_len (by omega) hcap63))]
  rw [uninit_split_at bufPtr bs.length 1 cap (by omega) hbufBd]
  prog_steps_block
  prog_ext_call! (ucExt_call0 _ _ _ _ _ _ _ _ _ _ _ _ _) => r0
  rw [AtomSep.sepConj_assoc]; apply pure_sepConj_elim_left; intro hr0
  simp only [List.cons.injEq, and_true] at hr0; subst hr0
  refine Entails.trans (by sep_perm)
    (close_vec_byte_ent (A := $msgOwn) bs 0x0a#8 ⟨hvec24, hcap63, hbufNe, hbufBd⟩ (by omega) ?_)
  let bs0 := (bs ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 ($encodedLen u))
  have hbs0_fit : (bs ++ [0x0a#8]).length +
      (encodeVarint (BitVec.ofNat 64 ($encodedLen u))).length ≤ cap := by
    have h1 := hfit; rw [encodeMessage_len_eq, hkey1_len, hraw_len] at h1
    simp only [List.length_append, List.length_singleton]; omega
  prog_steps_block
  prog_ext_call! (ucExt_call1 _ _ _ _ _ _ _ _ _ _ _ _ _
    (BitVec.ofNat 64 ($encodedLen u)) (bs ++ [0x0a#8])) => _r1))

set_option hygiene false in
/-- Step `B2/B3` (epoch `u64` field 1) and join at `B4`. -/
local macro "step_v5_uc_epoch" fieldsId:ident "," hB4:ident : tactic => `(tactic| (
  by_cases hepoch : u.epoch = 0#64
  · have hcond : (u.epoch == 0#64) = true := by simp [hepoch]
    simp only [hcond, ↓reduceIte]
    have hbs1_eq : bs1 = bs0 := by simp [bs1, hepoch, encodeUint64Field_zero]
    rw [hbs1_eq] at $hB4:ident; dsimp only [$fieldsId:ident] at $hB4:ident
    exact Entails.trans (by sep_perm) $hB4
  · have hcond : (u.epoch == 0#64) = false := beq_false_of_ne hepoch
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by dsimp only [$fieldsId:ident]; sep_perm :
      _ ⊢ $fieldsId ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs0)
      (open_vec_cap_ent bs0 hpos_cap ?_)
    have hkey_ep : encodeKey 1#32 .varint = [0x08#8] := by decide +kernel
    have hepoch_enc : encodeUint64Field 1#32 u.epoch = [0x08#8] ++ encodeVarint u.epoch := by
      rw [encodeUint64Field_nonzero hepoch, hkey_ep]
    have hepoch_pos : 1 ≤ (encodeUint64Field 1#32 u.epoch).length := by rw [hepoch_enc]; simp
    prog_steps_block
    rw [ite_eq_right (fun h => absurd h (bv64_cap_ne_len (by omega) hcap63))]
    rw [uninit_split_at bufPtr bs0.length 1 cap (by omega) hbufBd]
    prog_steps_block
    refine Entails.trans (by sep_perm)
      (close_vec_byte_ent (A := $fieldsId)
        bs0 0x08#8 ⟨hvec24, hcap63, hbufNe, hbufBd⟩ (by omega) ?_)
    have hbs0_ep_fit : (bs0 ++ [0x08#8]).length + (encodeVarint u.epoch).length ≤ cap := by
      rw [hepoch_enc] at hbs0_le
      simp only [List.length_append, List.length_singleton] at hbs0_le ⊢; omega
    prog_ext_call! (ucExt_call1 _ _ _ _ _ _ _ _ _ _ _ _ _ u.epoch (bs0 ++ [0x08#8])) => _rEp
    dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList,
      ProofLib.V4.envGet, List.getD, List.map]
    change SpqrByteVecCapOwn vecPtr bufPtr cap ((bs0 ++ [0x08#8]) ++ encodeVarint u.epoch) ∗
        $fieldsId ⊢ _
    have hbs1_eq : (bs0 ++ [0x08#8]) ++ encodeVarint u.epoch = bs1 := by
      simp [bs1, hepoch_enc, List.append_assoc]
    rw [hbs1_eq, AtomSep.sepConj_comm]; exact $hB4))

set_option hygiene false in
/-- Step `B4/B5` (`Option<ProtoAuthenticator>` field 2 at `msgPtr + authOff`) and join at `B6`. -/
local macro "step_v5_uc_auth" authOff:term "," otherAuthFields:term "," fieldsId:ident ","
    hB6:ident : tactic => `(tactic| (
  cases hauth : u.auth with
  | none =>
    have hbs2_eq : bs2 = bs1 := by simp [bs2, hauth, encodeOptMessage]
    dsimp only [$fieldsId:ident]; rw [hauth]
    refine Entails.trans (by sep_perm :
      _ ⊢ OptProtoAuthenticatorOwn block (msgPtr + $authOff) dq none ∗
        ($otherAuthFields ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs1))
      (unpack_opt_auth_none_ent fun tail ha48 htail40 => ?_)
    prog_steps_block
    have hcond : (vecNoneNicheWord + 1#64 == 0#64) = true := by decide +kernel
    simp only [hcond, ↓reduceIte]
    refine pack_opt_auth_none_ent (block := block) ha48 htail40 ?_
    have hJoin := $hB6 (msgPtr + $authOff)
    dsimp only [$fieldsId:ident] at hJoin; rw [hauth, hbs2_eq] at hJoin
    exact Entails.trans (by sep_perm) hJoin
  | some a =>
    have hbs2_eq : bs2 = bs1 ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a := by
      simp [bs2, hauth, encodeOptMessage]
    dsimp only [$fieldsId:ident]; rw [hauth]
    refine Entails.trans (by sep_perm :
      _ ⊢ OptProtoAuthenticatorOwn block (msgPtr + $authOff) dq (some a) ∗
        ($otherAuthFields ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs1))
      (unpack_opt_auth_some_ent fun ha48 rCap rPtr hr24 hrLe hr63 hrNe hrBd => ?_)
    prog_steps_block
    have hcond := cmn_one_ofNat_eq_zero_false hr63
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    refine pack_opt_auth_some_ent ha48 hr24 hrLe hr63 hrNe hrBd ?_
    prog_steps_block
    have hauth_fit : bs1.length +
        (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a).length ≤ cap := by
      simpa [hauth, encodeOptMessage] using hbs1_le
    prog_ext_call! (ucExt_call2 _ _ _ _ _ _ _ _ _ _ _ _ _ a bs1) => rAuth
    dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList,
      ProofLib.V4.envGet, List.getD, List.map]
    have hJoin := $hB6 rAuth
    dsimp only [$fieldsId:ident] at hJoin; rw [hauth, hbs2_eq] at hJoin
    have hopt_eq : ProtoAuthenticatorOwn block (msgPtr + $authOff) dq a =
        OptProtoAuthenticatorOwn block (msgPtr + $authOff) dq (some a) := rfl
    rw [hopt_eq]; exact Entails.trans (by sep_perm) hJoin))

set_option hygiene false in
/-- Step a 4-block `bytes` field (`B_k..B_{k+3}`) and join at `hNext`. -/
local macro "step_v5_uc_bytes" fieldPtr:term "," vField:term "," otherFields:term ","
    tag:term "," tagByte:term "," curBs:ident "," nextBs:ident "," hcurLe:ident ","
    rvCur:ident "," fieldsId:ident "," hNext:ident : tactic => `(tactic| (
  dsimp only [$fieldsId:ident]
  refine Entails.trans (by sep_perm :
    _ ⊢ SpqrByteVecOwn block $fieldPtr dq $vField ∗
      ($otherFields ∗ SpqrByteVecCapOwn vecPtr bufPtr cap $curBs))
    (unpack_vec_elem_ent fun vCap vPtr hp24 hvLe hv63 hvNe hvBd => ?_)
  prog_steps_block
  by_cases hv0 : ($vField).length = 0
  · have hcond : (BitVec.ofNat 64 ($vField).length == 0#64) = true := by simp [hv0]
    simp only [hcond, ↓reduceIte]
    have hvnil : $vField = [] := List.eq_nil_of_length_eq_zero hv0
    have hNextEq : $nextBs = $curBs := by simp [$nextBs:ident, hvnil, encodeBytesField_nil]
    have hJoin := $hNext $rvCur
    dsimp only [$fieldsId:ident] at hJoin; rw [hNextEq] at hJoin
    have hpack := pack_vec_elem block $fieldPtr vPtr dq vCap $vField hp24 hvLe hv63 hvNe hvBd
    exact Entails.trans (by sep_perm)
      (Entails.trans (AtomSep.sepConj_mono_left _ hpack) (Entails.trans (by sep_perm) hJoin))
  · have hvPos : 1 ≤ ($vField).length := by omega
    have hv63_len : ($vField).length < 2 ^ 63 := by omega
    have hcond : (BitVec.ofNat 64 ($vField).length == 0#64) = false :=
      bv64_ofNat_beq_zero_false hvPos hv63_len
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hvCap_pos : 1 ≤ vCap := by omega
    rw [vecElemTail_pos block vPtr dq vCap $vField hvCap_pos]
    have hkeyF : encodeKey $tag .lengthDelimited = [$tagByte] := by decide +kernel
    have hf_enc : encodeBytesField $tag $vField =
        [$tagByte] ++ encodeVarint (BitVec.ofNat 64 ($vField).length) ++ $vField := by
      rw [encodeBytesField_pos hvPos, hkeyF]
    have hf_pos : 1 ≤ (encodeBytesField $tag $vField).length := by rw [hf_enc]; simp
    let fRest : SepProp :=
      ptsToU64 $fieldPtr dq (BitVec.ofNat 64 vCap) ∗ ptsToU64 ($fieldPtr + 8#64) dq vPtr ∗
      ptsToU64 ($fieldPtr + 16#64) dq (BitVec.ofNat 64 ($vField).length) ∗
      ptsTo vPtr dq $vField ∗ VecElemExtra block vPtr dq vCap $vField ∗ $otherFields
    refine Entails.trans (by dsimp only [fRest]; sep_perm :
      _ ⊢ fRest ∗ SpqrByteVecCapOwn vecPtr bufPtr cap $curBs)
      (open_vec_cap_ent $curBs hpos_cap ?_)
    dsimp only [fRest]; prog_steps_block
    rw [ite_eq_right (fun h => absurd h (bv64_cap_ne_len (by omega) hcap63))]
    rw [uninit_split_at bufPtr ($curBs).length 1 cap (by omega) hbufBd]
    prog_steps_block
    let midBs := ($curBs ++ [$tagByte]) ++ encodeVarint (BitVec.ofNat 64 ($vField).length)
    refine Entails.trans (by dsimp only [fRest]; sep_perm)
      (close_vec_byte_ent (A := fRest)
        $curBs $tagByte ⟨hvec24, hcap63, hbufNe, hbufBd⟩ (by omega) ?_)
    have hmid_fit : ($curBs ++ [$tagByte]).length +
        (encodeVarint (BitVec.ofNat 64 ($vField).length)).length ≤ cap := by
      rw [hf_enc] at $hcurLe:ident
      simp only [List.length_append, List.length_singleton] at $hcurLe:ident ⊢; omega
    have hmid_v_fit : midBs.length + ($vField).length ≤ cap := by
      rw [hf_enc] at $hcurLe:ident
      simp only [midBs, List.length_append, List.length_singleton] at $hcurLe:ident ⊢; omega
    prog_ext_call! (ucExt_call1 _ _ _ _ _ _ _ _ _ _ _ _ _
      (BitVec.ofNat 64 ($vField).length) ($curBs ++ [$tagByte])) => _rVar
    change SpqrByteVecCapOwn vecPtr bufPtr cap midBs ∗ fRest ⊢ _
    rw [AtomSep.sepConj_comm]; refine open_vec_cap_ent midBs hpos_cap ?_
    dsimp only [fRest]; prog_steps_block
    have hnot_lt : ¬(BitVec.ofNat 64 cap - BitVec.ofNat 64 midBs.length <
        BitVec.ofNat 64 ($vField).length) := by
      rw [bv64_sub_lt_iff (by omega) hcap63 hv63_len]; omega
    rw [ite_eq_right (fun h => hnot_lt (BitVec.ult_iff_lt.mp h))]
    rw [uninit_split_at bufPtr midBs.length ($vField).length cap hmid_v_fit hbufBd]
    prog_steps_block
    have hmcb := memcpy_cap_bounds hvPos hmid_v_fit hcap63 hbufBd
      (by omega : vPtr.toNat + ($vField).length ≤ 2 ^ 64)
    prog_ext_call! (ucExt_call3 _ _ _ _ _ _ _ _ _ _ _ _ _ $vField) => rMc
    prog_steps_block
    refine Entails.trans (by dsimp only [fRest]; sep_perm)
      (close_vec_slice_ent (A := fRest)
        midBs $vField hpos_cap ⟨hvec24, hcap63, hbufNe, hbufBd⟩ hmid_v_fit ?_)
    dsimp only [fRest]
    have hNextEq : midBs ++ $vField = $nextBs := by
      simp [$nextBs:ident, midBs, hf_enc, List.append_assoc]
    rw [hNextEq]
    have hpack := pack_vec_elem block $fieldPtr vPtr dq vCap $vField hp24 hvLe hv63 hvNe hvBd
    rw [vecElemTail_pos block vPtr dq vCap $vField hvCap_pos] at hpack
    have hJoin := $hNext rMc; dsimp only [$fieldsId:ident] at hJoin
    exact Entails.trans (by sep_perm)
      (Entails.trans (AtomSep.sepConj_mono_left _ hpack) (Entails.trans (by sep_perm) hJoin))))

/-! ## 3. Main Theorems -/

/-- Pre-reserved `prost::encoding::message::encode<EkSentCt1Received, Vec<u8>>` (`msgEncEkSentCt1ReceivedAtom`, `150i`). -/
theorem msg_enc_ek_sent_ct1_received_cap_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.EkSentCt1Received) (cap : Nat) (bs : List (BitVec 8))
    {encLenStack : Nat} (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenEkSentCt1ReceivedAtom.id) ctx
      (prostEncodedLenSpec msgPtr (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u)
        (V1State.Unchunked.EkSentCt1Received.encodedLen u) encLenStack))
    (hsn : encLenStack ≤ 112 := by decide) :
    AbiCallOk onExit (pl.atomAddr msgEncEkSentCt1ReceivedAtom.id) ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u)
        (encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u) cap bs 176) := by
  have henc_len112 := AbiCallOk.mono_stackNeed hsn henc_len
  have hLink := ekLinked block msgPtr vecPtr bufPtr dq u cap hpl hctx henc_len112
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 5) (ccId := 0) (nArgs := 2) (nRets := 1)
    hLink
    (by simp only [ucExt, Arm64EnvCtx.withCallFam_callConvs, Arm64EnvCtx.withCall_callConvs,
      Arm64EnvCtx.empty]; decide +kernel)
    (le_refl 176)
    (preFn := fun args =>
      ⌜args = [msgPtr, vecPtr] ∧
        bs.length + (encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u).length ≤ cap⌝ ∗
      UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs)
    (postFn := fun _ _ =>
      UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap
        (bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u))
    (fun _ => by
      simp only [aapcs64GprVals, prostMsgEncodeFixedTagCapSpec, List.cons.injEq, and_true, and_assoc]
      exact Entails.refl _)
    (fun _ _ => Entails.refl _)
    (fun xs hLen => by
      match xs with
      | [x0, x1] =>
        step_v5_uc_b01 V1State.Unchunked.EkSentCt1Received.encodeRaw,
          V1State.Unchunked.EkSentCt1Received.encodedLen,
          (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u)
        let bs1 := bs0 ++ encodeUint64Field 1#32 u.epoch
        let bs2 := bs1 ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth
        let bs3 := bs2 ++ encodeBytesField 3#32 u.dk
        let bs4 := bs3 ++ encodeBytesField 4#32 u.ct1
        have hbs4_eq : bs4 = bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u := by
          simp [bs4, bs3, bs2, bs1, bs0, encodeMessage, hkey1,
            V1State.Unchunked.EkSentCt1Received.encodeRaw,
            V1State.Unchunked.EkSentCt1Received.encodedLen, List.append_assoc]
        have hbs4_le : bs4.length ≤ cap := by rw [hbs4_eq, List.length_append]; exact hfit
        have hbs3_le : bs3.length + (encodeBytesField 4#32 u.ct1).length ≤ cap := by
          simpa [bs4, List.length_append] using hbs4_le
        have hbs2_le : bs2.length + (encodeBytesField 3#32 u.dk).length ≤ cap := by
          simp only [bs3, List.length_append] at hbs3_le; omega
        have hbs1_le : bs1.length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length ≤ cap := by
          simp only [bs2, List.length_append] at hbs2_le; omega
        have hbs0_le : bs0.length + (encodeUint64Field 1#32 u.epoch).length ≤ cap := by
          simp only [bs1, List.length_append] at hbs1_le; omega
        change SpqrByteVecCapOwn vecPtr bufPtr cap bs0 ∗
            UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u ⊢ _
        rw [AtomSep.sepConj_comm]; refine unpack_ek_pb_ent fun hmsg104 => ?_
        prog_steps_block
        let ekFields : SepProp :=
          SpqrByteVecOwn block msgPtr dq u.dk ∗ SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
          OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗
          ptsToU64 (msgPtr + 0x60#64) dq u.epoch
        let bctx : MidBlockCtx arm64V4Arch .erased := {
          prog := ekProg
          ext := ucExt pl cliMsgEncEkSentCt1Recv_ccTable msgEncEkSentCt1ReceivedAtom
            encLenEkSentCt1ReceivedAtom block msgPtr 0x30#64 vecPtr bufPtr dq
            (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u) u.encodedLen cap
          cfg := { tlsBase := 0#64 }, onExit := fun o _ => onExit o
          fn := cliMsgEncEkSentCt1Recv_l2, ab := ab
          post := fun rets => ProofLib.Arm64.V4.Bridges.matchGprList 1 rets fun _ =>
            UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u ∗
            SpqrByteVecCapOwn vecPtr bufPtr cap
              (bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u)
        }
        suffices h_at_B4 : (ekFields ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs1) ⊢
            bctx.wpBlk 4 [.int .w64 vecPtr, .int .w64 msgPtr] by
          step_v5_uc_epoch ekFields, h_at_B4
        suffices h_at_B6 : ∀ rv : BitVec 64,
            (ekFields ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs2) ⊢
            bctx.wpBlk 6 [.int .w64 rv, .int .w64 vecPtr, .int .w64 msgPtr] by
          step_v5_uc_auth 0x30#64,
            (SpqrByteVecOwn block msgPtr dq u.dk ∗ SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
             ptsToU64 (msgPtr + 0x60#64) dq u.epoch), ekFields, h_at_B6
        intro rv
        suffices h_at_B10 : ∀ rv' : BitVec 64,
            (ekFields ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs3) ⊢
            bctx.wpBlk 10 [.int .w64 rv', .int .w64 vecPtr, .int .w64 msgPtr] by
          step_v5_uc_bytes msgPtr, u.dk,
            (SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
             OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗
             ptsToU64 (msgPtr + 0x60#64) dq u.epoch),
            3#32, 0x1a#8, bs2, bs3, hbs2_le, rv, ekFields, h_at_B10
        intro rv'
        suffices h_at_B14 : ∀ rv'' : BitVec 64,
            (ekFields ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs4) ⊢
            bctx.wpBlk 14 [.int .w64 rv''] by
          step_v5_uc_bytes (msgPtr + 0x18#64), u.ct1,
            (SpqrByteVecOwn block msgPtr dq u.dk ∗
             OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗
             ptsToU64 (msgPtr + 0x60#64) dq u.epoch),
            4#32, 0x22#8, bs3, bs4, hbs3_le, rv', ekFields, h_at_B14
        intro rv''
        prog_steps_block; rw [hbs4_eq]
        dsimp only [bctx, ekFields, ProofLib.Arm64.V4.Bridges.matchGprList]
        unfold UnchunkedEkSentCt1ReceivedPBOwn
        exact AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left hmsg104 (Entails.refl _))
      | [] | [_] | _ :: _ :: _ :: _ => simp at hLen)

private theorem ct1_sent_tail_at_B10
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.Ct1Sent) (cap : Nat) (bs bs3 : List (BitVec 8))
    (ab : ProofLib.V4.AllocaId → BitVec 64) (rv' : BitVec 64)
    (hpos_cap : 0 < cap) (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hcap63 : cap < 2 ^ 63)
    (hbufNe : bufPtr ≠ 0#64) (hbufBd : bufPtr.toNat + cap ≤ 2 ^ 64)
    (hmsg128 : msgPtr.toNat + 0x80 ≤ 2 ^ 64)
    (hbs3_le : bs3.length + (encodeBytesField 4#32 u.es).length ≤ cap)
    (hbs4_le : (bs3 ++ encodeBytesField 4#32 u.es).length +
      (encodeBytesField 5#32 u.ct1).length ≤ cap)
    (hbs5_eq : ((bs3 ++ encodeBytesField 4#32 u.es) ++ encodeBytesField 5#32 u.ct1) =
      bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u) :
    let ct1Fields : SepProp :=
      SpqrByteVecOwn block msgPtr dq u.hdr ∗ SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗
      SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
      OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗
      ptsToU64 (msgPtr + 0x78#64) dq u.epoch
    let bctx : MidBlockCtx arm64V4Arch .erased := {
      prog := ct1Prog
      ext := ucExt pl cliMsgEncCt1Sent_ccTable msgEncCt1SentAtom
        encLenCt1SentAtom block msgPtr 0x48#64 vecPtr bufPtr dq
        (UnchunkedCt1SentPBOwn block msgPtr dq u) u.encodedLen cap
      cfg := { tlsBase := 0#64 }, onExit := fun o _ => onExit o
      fn := cliMsgEncCt1Sent_l2, ab := ab
      post := fun rets => ProofLib.Arm64.V4.Bridges.matchGprList 1 rets fun _ =>
        UnchunkedCt1SentPBOwn block msgPtr dq u ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap
          (bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u)
    }
    (ct1Fields ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs3) ⊢
      bctx.wpBlk 10 [.int .w64 rv', .int .w64 vecPtr, .int .w64 msgPtr] := by
  intro ct1Fields bctx
  let bs4 := bs3 ++ encodeBytesField 4#32 u.es
  let bs5 := bs4 ++ encodeBytesField 5#32 u.ct1
  have hbs4_le' : bs4.length + (encodeBytesField 5#32 u.ct1).length ≤ cap := hbs4_le
  have hbs5_eq' : bs5 = bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u := hbs5_eq
  suffices h_at_B14 : ∀ rv'' : BitVec 64,
      (ct1Fields ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs4) ⊢
      bctx.wpBlk 14 [.int .w64 rv'', .int .w64 vecPtr, .int .w64 msgPtr] by
    step_v5_uc_bytes (msgPtr + 0x18#64), u.es,
      (SpqrByteVecOwn block msgPtr dq u.hdr ∗ SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
       OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗
       ptsToU64 (msgPtr + 0x78#64) dq u.epoch),
      4#32, 0x22#8, bs3, bs4, hbs3_le, rv', ct1Fields, h_at_B14
  intro rv''
  suffices h_at_B18 : ∀ rv''' : BitVec 64,
      (ct1Fields ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs5) ⊢
      bctx.wpBlk 18 [.int .w64 rv'''] by
    step_v5_uc_bytes (msgPtr + 0x30#64), u.ct1,
      (SpqrByteVecOwn block msgPtr dq u.hdr ∗ SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗
       OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗
       ptsToU64 (msgPtr + 0x78#64) dq u.epoch),
      5#32, 0x2a#8, bs4, bs5, hbs4_le', rv'', ct1Fields, h_at_B18
  intro rv'''
  prog_steps_block; rw [hbs5_eq']
  dsimp only [bctx, ct1Fields, ProofLib.Arm64.V4.Bridges.matchGprList]
  unfold UnchunkedCt1SentPBOwn
  exact AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left hmsg128 (Entails.refl _))

/-- Pre-reserved `prost::encoding::message::encode<Ct1Sent, Vec<u8>>` (`msgEncCt1SentAtom`, `197i`). -/
theorem msg_enc_ct1_sent_cap_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.Ct1Sent) (cap : Nat) (bs : List (BitVec 8))
    {encLenStack : Nat} (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenCt1SentAtom.id) ctx
      (prostEncodedLenSpec msgPtr (UnchunkedCt1SentPBOwn block msgPtr dq u)
        (V1State.Unchunked.Ct1Sent.encodedLen u) encLenStack))
    (hsn : encLenStack ≤ 112 := by decide) :
    AbiCallOk onExit (pl.atomAddr msgEncCt1SentAtom.id) ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (UnchunkedCt1SentPBOwn block msgPtr dq u)
        (encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u) cap bs 176) := by
  have henc_len112 := AbiCallOk.mono_stackNeed hsn henc_len
  have hLink := ct1Linked block msgPtr vecPtr bufPtr dq u cap hpl hctx henc_len112
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 5) (ccId := 0) (nArgs := 2) (nRets := 1)
    hLink
    (by simp only [ucExt, Arm64EnvCtx.withCallFam_callConvs, Arm64EnvCtx.withCall_callConvs,
      Arm64EnvCtx.empty]; decide +kernel)
    (le_refl 176)
    (preFn := fun args =>
      ⌜args = [msgPtr, vecPtr] ∧
        bs.length + (encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u).length ≤ cap⌝ ∗
      UnchunkedCt1SentPBOwn block msgPtr dq u ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs)
    (postFn := fun _ _ =>
      UnchunkedCt1SentPBOwn block msgPtr dq u ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap
        (bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u))
    (fun _ => by
      simp only [aapcs64GprVals, prostMsgEncodeFixedTagCapSpec, List.cons.injEq, and_true, and_assoc]
      exact Entails.refl _)
    (fun _ _ => Entails.refl _)
    (fun xs hLen => by
      match xs with
      | [x0, x1] =>
        step_v5_uc_b01 V1State.Unchunked.Ct1Sent.encodeRaw,
          V1State.Unchunked.Ct1Sent.encodedLen,
          (UnchunkedCt1SentPBOwn block msgPtr dq u)
        let bs1 := bs0 ++ encodeUint64Field 1#32 u.epoch
        let bs2 := bs1 ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth
        let bs3 := bs2 ++ encodeBytesField 3#32 u.hdr
        let bs4 := bs3 ++ encodeBytesField 4#32 u.es
        let bs5 := bs4 ++ encodeBytesField 5#32 u.ct1
        have hbs5_eq : bs5 = bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u := by
          simp [bs5, bs4, bs3, bs2, bs1, bs0, encodeMessage, hkey1,
            V1State.Unchunked.Ct1Sent.encodeRaw, V1State.Unchunked.Ct1Sent.encodedLen,
            List.append_assoc]
        have hbs5_le : bs5.length ≤ cap := by rw [hbs5_eq, List.length_append]; exact hfit
        have hbs4_le : bs4.length + (encodeBytesField 5#32 u.ct1).length ≤ cap := by
          simpa [bs5, List.length_append] using hbs5_le
        have hbs3_le : bs3.length + (encodeBytesField 4#32 u.es).length ≤ cap := by
          simp only [bs4, List.length_append] at hbs4_le; omega
        have hbs2_le : bs2.length + (encodeBytesField 3#32 u.hdr).length ≤ cap := by
          simp only [bs3, List.length_append] at hbs3_le; omega
        have hbs1_le : bs1.length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length ≤ cap := by
          simp only [bs2, List.length_append] at hbs2_le; omega
        have hbs0_le : bs0.length + (encodeUint64Field 1#32 u.epoch).length ≤ cap := by
          simp only [bs1, List.length_append] at hbs1_le; omega
        change SpqrByteVecCapOwn vecPtr bufPtr cap bs0 ∗
            UnchunkedCt1SentPBOwn block msgPtr dq u ⊢ _
        rw [AtomSep.sepConj_comm]; refine unpack_ct1_pb_ent fun hmsg128 => ?_
        prog_steps_block
        let ct1Fields : SepProp :=
          SpqrByteVecOwn block msgPtr dq u.hdr ∗ SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗
          SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
          OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗
          ptsToU64 (msgPtr + 0x78#64) dq u.epoch
        let bctx : MidBlockCtx arm64V4Arch .erased := {
          prog := ct1Prog
          ext := ucExt pl cliMsgEncCt1Sent_ccTable msgEncCt1SentAtom
            encLenCt1SentAtom block msgPtr 0x48#64 vecPtr bufPtr dq
            (UnchunkedCt1SentPBOwn block msgPtr dq u) u.encodedLen cap
          cfg := { tlsBase := 0#64 }, onExit := fun o _ => onExit o
          fn := cliMsgEncCt1Sent_l2, ab := ab
          post := fun rets => ProofLib.Arm64.V4.Bridges.matchGprList 1 rets fun _ =>
            UnchunkedCt1SentPBOwn block msgPtr dq u ∗
            SpqrByteVecCapOwn vecPtr bufPtr cap
              (bs ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u)
        }
        suffices h_at_B4 : (ct1Fields ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs1) ⊢
            bctx.wpBlk 4 [.int .w64 vecPtr, .int .w64 msgPtr] by
          step_v5_uc_epoch ct1Fields, h_at_B4
        suffices h_at_B6 : ∀ rv : BitVec 64,
            (ct1Fields ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs2) ⊢
            bctx.wpBlk 6 [.int .w64 rv, .int .w64 vecPtr, .int .w64 msgPtr] by
          step_v5_uc_auth 0x48#64,
            (SpqrByteVecOwn block msgPtr dq u.hdr ∗ SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗
             SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
             ptsToU64 (msgPtr + 0x78#64) dq u.epoch), ct1Fields, h_at_B6
        intro rv
        suffices h_at_B10 : ∀ rv' : BitVec 64,
            (ct1Fields ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs3) ⊢
            bctx.wpBlk 10 [.int .w64 rv', .int .w64 vecPtr, .int .w64 msgPtr] by
          step_v5_uc_bytes msgPtr, u.hdr,
            (SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.es ∗
             SpqrByteVecOwn block (msgPtr + 0x30#64) dq u.ct1 ∗
             OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) dq u.auth ∗
             ptsToU64 (msgPtr + 0x78#64) dq u.epoch),
            3#32, 0x1a#8, bs2, bs3, hbs2_le, rv, ct1Fields, h_at_B10
        intro rv'
        exact ct1_sent_tail_at_B10 block msgPtr vecPtr bufPtr dq u cap bs bs3 ab rv'
          hpos_cap hvec24 hcap63 hbufNe hbufBd hmsg128 hbs3_le hbs4_le hbs5_eq
      | [] | [_] | _ :: _ :: _ :: _ => simp at hLen)

end LibsignalBinary.Proofs.Cli.SpqrSendMsgEncode
