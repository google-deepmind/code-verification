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
import LibsignalBinary.Proofs.Spqr.ProtoVarint
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase
import GeneratedLean.VDec.SpqrV5EncEkSentCt1Decomp
import ProofLib.Arm64.V5

/-!
# SPQR v1.6.0 `unchunked::EkSentCt1Received::encode` (`ProtoEncodeMsgCBase`)

Shared 64-byte stack-frame, `u64` / `Option<Authenticator>` / `bytes` field helpers, and the
pre-reserved `AbiCallOk` contract for `prost::encoding::message::encode` on
`pqrpb::v1_state::unchunked::EkSentCt1Received` (`msgEncUcEkSentCt1RecvAtom`, hardcoded tag
`1#32`) for `LibsignalBinary`, proved via `ProofLib.Arm64.V5`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgCBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToUninit StackBelow regsOwn Reaches
  addPState subPState
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSpec CallSig)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (
  encodeVarint encodeKey encodeUint64Field encodeBytesField encodeMessage encodeOptMessage
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn ProtoAuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptProtoAuthenticatorOwn UnchunkedEkSentCt1ReceivedPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (prostEncodedLenSpec)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  encodeVarintAtom encLenUcEkSentCt1RecvAtom msgEncAuthenticatorAtom
  msgEncUcEkSentCt1RecvAtom msgEncUcCt1SentAtom
  ProtoEncodePlacement ProtoEncodeCodeCtx
  veneer_none_of_all SpqrByteVecCapOwn uninit_split_at
  prostEncodeVarintCapSpec prostMsgEncodeFixedTagCapSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (
  encodeVarint_len_pos reaches_perm_from_2nd prost_encode_varint_cap_atom_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  VecCapFacts
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase (
  ctx_code_encode_varint encodeMessage_len_eq
)
open GeneratedLean.VDec.SpqrV5EncEkSentCt1Decomp (
  spqrEncEkSentCt1_cc spqrEncEkSentCt1_ccEntries spqrEncEkSentCt1_ccTable
  spqrEncEkSentCt1_hints spqrEncEkSentCt1_l1 spqrEncEkSentCt1_l2
)
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5

/-! ## 1. 64-Byte Stack Frame, Callee-Saved Helpers, & Pure Field Lemmas -/

public section

theorem ctx_code_msg_uc_ek_ct1 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded msgEncUcEkSentCt1RecvAtom pl :=
  Entails.trans hctx (by unfold ProtoEncodeCodeCtx; sep_cancel)

theorem ctx_code_msg_uc_ct1 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded msgEncUcCt1SentAtom pl :=
  Entails.trans hctx (by unfold ProtoEncodeCodeCtx; sep_cancel)

theorem encodeUint64Field_zero (tag : BitVec 32) :
    encodeUint64Field tag 0#64 = [] := by
  simp [encodeUint64Field]

theorem encodeUint64Field_nonzero {tag : BitVec 32} {v : BitVec 64} (hv : v ≠ 0#64) :
    encodeUint64Field tag v = encodeKey tag .varint ++ encodeVarint v := by
  simp [encodeUint64Field, hv]

theorem encodeBytesField_nil (tag : BitVec 32) :
    encodeBytesField tag [] = [] := rfl

theorem encodeBytesField_pos {tag : BitVec 32} {v : List (BitVec 8)} (hpos : 1 ≤ v.length) :
    encodeBytesField tag v =
      encodeKey tag .lengthDelimited ++ encodeVarint (BitVec.ofNat 64 v.length) ++ v := by
  cases v with
  | nil => simp at hpos
  | cons _ _ => rfl

theorem cmn_one_ofNat_eq_zero_false {cap : Nat} (h63 : cap < 2 ^ 63) :
    ((BitVec.ofNat 64 cap + 1#64) == 0#64) = false := by
  apply beq_false_of_ne
  intro heq
  have h := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at h
  change (cap + 1) % 2 ^ 64 = 0 at h
  rw [Nat.mod_eq_of_lt (by omega : cap + 1 < 2 ^ 64)] at h
  omega

theorem reaches_perm_after_1 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A ctx : SepProp} {r : MachineRegs} {rest Q_rest : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ Q_rest) post)
    (hperm : A ∗ rest ⊢ Q_rest) :
    Reaches onExit pc (A ∗ ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre
    (by sep_perm : A ∗ ctx ∗ regsOwn r ∗ rest ⊢ ctx ∗ regsOwn r ∗ (A ∗ rest))
    (reaches_perm_from_2nd h hperm)

@[expose] def MsgCSavedRegs (rb rCur : MachineRegs) : Prop :=
  rCur.sp = rb.sp - 64#64 ∧
  CalleeSavedPreserved { rb with
    sp := rb.sp - 64#64,
    x19 := rCur.x19, x20 := rCur.x20, x21 := rCur.x21,
    x22 := rCur.x22, x23 := rCur.x23, x29 := rCur.x29 } rCur

theorem msgCSavedRegs_step {rb rCur rNext : MachineRegs}
    (hs : MsgCSavedRegs rb rCur)
    (hsp : rNext.sp = rb.sp - 64#64 := by rfl)
    (hnext : CalleeSavedPreserved
      { rCur with x19 := rNext.x19, x20 := rNext.x20, x21 := rNext.x21,
                  x22 := rNext.x22, x23 := rNext.x23, x29 := rNext.x29,
                  sp := rNext.sp } rNext := by exact {}) :
    MsgCSavedRegs rb rNext := by
  rcases hs with ⟨_, hcs⟩
  refine ⟨hsp, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
    x24_eq := hnext.x24_eq.trans hcs.x24_eq, x25_eq := hnext.x25_eq.trans hcs.x25_eq,
    x26_eq := hnext.x26_eq.trans hcs.x26_eq, x27_eq := hnext.x27_eq.trans hcs.x27_eq,
    x28_eq := hnext.x28_eq.trans hcs.x28_eq, x29_eq := rfl, sp_eq := hsp,
    d8_eq := hnext.d8_eq.trans hcs.d8_eq, d9_eq := hnext.d9_eq.trans hcs.d9_eq,
    d10_eq := hnext.d10_eq.trans hcs.d10_eq, d11_eq := hnext.d11_eq.trans hcs.d11_eq,
    d12_eq := hnext.d12_eq.trans hcs.d12_eq, d13_eq := hnext.d13_eq.trans hcs.d13_eq,
    d14_eq := hnext.d14_eq.trans hcs.d14_eq, d15_eq := hnext.d15_eq.trans hcs.d15_eq }⟩

theorem msgCSavedRegs_after_call {rb rCur rMid rbRet : MachineRegs}
    (hs : MsgCSavedRegs rb rCur) (hcall : CalleeSavedPreserved rMid rbRet)
    (hsp : rMid.sp = rb.sp - 64#64 := by rfl)
    (hmid : CalleeSavedPreserved
      { rCur with x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21,
                  x22 := rMid.x22, x23 := rMid.x23, x29 := rMid.x29,
                  sp := rMid.sp } rMid := by exact {}) :
    MsgCSavedRegs rb
      { rbRet with
        x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22,
        x23 := rMid.x23, x24 := rMid.x24, x25 := rMid.x25, x26 := rMid.x26,
        x27 := rMid.x27, x28 := rMid.x28, x29 := rMid.x29, sp := rMid.sp } := by
  rcases hs with ⟨_, hcs⟩
  refine ⟨hsp, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
    x24_eq := hmid.x24_eq.trans hcs.x24_eq, x25_eq := hmid.x25_eq.trans hcs.x25_eq,
    x26_eq := hmid.x26_eq.trans hcs.x26_eq, x27_eq := hmid.x27_eq.trans hcs.x27_eq,
    x28_eq := hmid.x28_eq.trans hcs.x28_eq, x29_eq := rfl, sp_eq := hsp,
    d8_eq := hcall.d8_eq.trans (hmid.d8_eq.trans hcs.d8_eq),
    d9_eq := hcall.d9_eq.trans (hmid.d9_eq.trans hcs.d9_eq),
    d10_eq := hcall.d10_eq.trans (hmid.d10_eq.trans hcs.d10_eq),
    d11_eq := hcall.d11_eq.trans (hmid.d11_eq.trans hcs.d11_eq),
    d12_eq := hcall.d12_eq.trans (hmid.d12_eq.trans hcs.d12_eq),
    d13_eq := hcall.d13_eq.trans (hmid.d13_eq.trans hcs.d13_eq),
    d14_eq := hcall.d14_eq.trans (hmid.d14_eq.trans hcs.d14_eq),
    d15_eq := hcall.d15_eq.trans (hmid.d15_eq.trans hcs.d15_eq) }⟩

theorem msgCSavedRegs_epilogue {rb rCur rRet : MachineRegs}
    (hs : MsgCSavedRegs rb rCur)
    (hx19 : rRet.x19 = rb.x19 := by rfl) (hx20 : rRet.x20 = rb.x20 := by rfl)
    (hx21 : rRet.x21 = rb.x21 := by rfl) (hx22 : rRet.x22 = rb.x22 := by rfl)
    (hx23 : rRet.x23 = rb.x23 := by rfl) (hx29 : rRet.x29 = rb.x29 := by rfl)
    (hsp : rRet.sp = rb.sp := by rfl)
    (hrest : CalleeSavedPreserved
      { rCur with x19 := rRet.x19, x20 := rRet.x20, x21 := rRet.x21,
                  x22 := rRet.x22, x23 := rRet.x23, x29 := rRet.x29,
                  sp := rRet.sp } rRet := by exact {}) :
    CalleeSavedPreserved rb rRet := by
  rcases hs with ⟨_, hcs⟩
  exact {
    x19_eq := hx19, x20_eq := hx20, x21_eq := hx21, x22_eq := hx22, x23_eq := hx23,
    x24_eq := hrest.x24_eq.trans hcs.x24_eq, x25_eq := hrest.x25_eq.trans hcs.x25_eq,
    x26_eq := hrest.x26_eq.trans hcs.x26_eq, x27_eq := hrest.x27_eq.trans hcs.x27_eq,
    x28_eq := hrest.x28_eq.trans hcs.x28_eq, x29_eq := hx29, sp_eq := hsp,
    d8_eq := hrest.d8_eq.trans hcs.d8_eq, d9_eq := hrest.d9_eq.trans hcs.d9_eq,
    d10_eq := hrest.d10_eq.trans hcs.d10_eq, d11_eq := hrest.d11_eq.trans hcs.d11_eq,
    d12_eq := hrest.d12_eq.trans hcs.d12_eq, d13_eq := hrest.d13_eq.trans hcs.d13_eq,
    d14_eq := hrest.d14_eq.trans hcs.d14_eq, d15_eq := hrest.d15_eq.trans hcs.d15_eq }

@[expose] def MsgCStackFrame (rb : MachineRegs) (subStack : Nat) : SepProp :=
  StackBelow (rb.sp - 64#64) subStack ∗
  ptsTo (rb.sp - 64#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsToU64 (rb.sp - 64#64 + 16#64) .full rb.x23 ∗
  ptsToUninit (rb.sp - 64#64 + 24#64) 8 ∗
  ptsTo (rb.sp - 64#64 + 32#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 64#64 + 48#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

end

/-! ## 2. ProofLib V5 Setup (`spqrEncEkSentCt1`) -/

private def ekSelfSym : SymId := 10

private def ekHints : Arm64AtomHints :=
  { spqrEncEkSentCt1_hints with
    callees := spqrEncEkSentCt1_hints.callees.take 4
    blocks := spqrEncEkSentCt1_hints.blocks.take 15 ++
      (spqrEncEkSentCt1_hints.blocks.drop 15).map fun b => { b with dead := true } }

private def ekL1 : V4Fn :=
  { spqrEncEkSentCt1_l1 with
    blocks := spqrEncEkSentCt1_l1.blocks.take 15 ++
      (spqrEncEkSentCt1_l1.blocks.drop 15).map fun b => { b with ops := [], term := .unreachable } }

private def ekL2 : V4Fn :=
  { spqrEncEkSentCt1_l2 with
    blocks := spqrEncEkSentCt1_l2.blocks.take 15 ++
      (spqrEncEkSentCt1_l2.blocks.drop 15).map fun b => { b with ops := [], term := .unreachable } }

private theorem ekAtom_ok :
    checkArm64Atom msgEncUcEkSentCt1RecvAtom spqrEncEkSentCt1_ccTable ekHints ekL1 = true := by
  decide +kernel

private theorem ekRaise_ok : checkRaise .erased ekL1 {} ekL2 = true := by
  decide +kernel

private theorem ekLiveOffs_ok :
    msgEncUcEkSentCt1RecvAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if ekHints.blocks.any (fun b =>
            !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) then
          LibsignalBinary.Proofs.Spqr.ProtoVarintBase.msgEncUcEkSentCt1RecvOffs.contains r.offset
        else true
      else true) = true := by
  decide +kernel

private theorem ekLiveVeneers_ok {pl : LinkPlacement} {ctx : SepProp}
    (hpl : ProtoEncodePlacement pl) :
    ctx ⊢ AtomLiveVeneersLoaded msgEncUcEkSentCt1RecvAtom ekHints pl := by
  refine Entails.trans (by sep_cancel : ctx ⊢ emp) (atomLiveVeneersLoaded_of_relocs ?_)
  intro r hr hkind hlive
  have hall := List.all_eq_true.mp ekLiveOffs_ok r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  have hl : ekHints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hlive with ⟨b, hb, hnd, hlo, hhi⟩
    exact List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hlo, hhi]⟩
  simp only [hk, hl, ↓reduceIte] at hall
  exact veneer_none_of_all hpl.ven_msg_enc_uc_ekct1 (List.contains_iff_mem.mp hall)

private theorem ccLookup0 : spqrEncEkSentCt1_ccTable.lookup 0 = some (aapcs64CallConv 2 1 0 0) := by
  decide +kernel
private theorem ccLookup1 : spqrEncEkSentCt1_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0) := by
  decide +kernel
private theorem ccLookup2 : spqrEncEkSentCt1_ccTable.lookup 2 = some (aapcs64CallConv 2 1 0 0) := by
  decide +kernel
private theorem ccLookup3 : spqrEncEkSentCt1_ccTable.lookup 3 = some (aapcs64CallConv 3 1 0 0) := by
  decide +kernel

private def ekSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr encLenUcEkSentCt1RecvAtom.id
  | 1 => pl.atomAddr encodeVarintAtom.id
  | 2 => pl.atomAddr msgEncAuthenticatorAtom.id
  | 3 => pl.symAddr "memcpy"
  | 10 => pl.atomAddr msgEncUcEkSentCt1RecvAtom.id
  | _ => 0#64

private def ekStackOf : SymId → Nat
  | 0 => 16
  | 1 => 48
  | 2 => 112
  | 3 => 0
  | 10 => 176
  | _ => 0

private def encLenPre (block : BitVec 64 → Nat → SepProp) (msgPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.EkSentCt1Received) : List (BitVec 64) → SepProp
  | [x0] =>
      ⌜x0 = msgPtr ∧ V1State.Unchunked.EkSentCt1Received.encodedLen u < 2 ^ 63⌝ ∗
      UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u
  | _ => ⌜False⌝

private def encLenPost (block : BitVec 64 → Nat → SepProp) (msgPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.EkSentCt1Received) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [_], [r0] =>
      ⌜r0 = BitVec.ofNat 64 (V1State.Unchunked.EkSentCt1Received.encodedLen u)⌝ ∗
      UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u
  | _, _ => ⌜False⌝

private def varintPre (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (p : BitVec 64 × List (BitVec 8)) : List (BitVec 64) → SepProp
  | [x0, x1] =>
      ⌜x0 = p.1 ∧ x1 = vecPtr ∧ p.2.length + (encodeVarint p.1).length ≤ cap⌝ ∗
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
      ⌜x0 = msgPtr + 0x30#64 ∧ x1 = vecPtr ∧
        p.2.length + (encodeMessage ProtoAuthenticator.encodeRaw 2#32 p.1).length ≤ cap⌝ ∗
      ProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq p.1 ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap p.2
  | _ => ⌜False⌝

private def authPost (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (cap : Nat) (p : ProtoAuthenticator × List (BitVec 8)) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [_, _], [_] =>
      ProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq p.1 ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap
        (p.2 ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 p.1)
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

private def ekExt (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.EkSentCt1Received) (cap : Nat) : Arm64EnvCtx :=
  (((((Arm64EnvCtx.empty (ekSymAddr pl) spqrEncEkSentCt1_ccTable)
    |>.withCall 0 1 (mkV4GprSpec 1 1 1 (encLenPre block msgPtr dq u) (encLenPost block msgPtr dq u)))
    |>.withCallFam 1 2 (fun p : BitVec 64 × List (BitVec 8) =>
        mkV4GprSpec 2 2 1 (varintPre vecPtr bufPtr cap p) (varintPost vecPtr bufPtr cap p)))
    |>.withCallFam 2 2 (fun p : ProtoAuthenticator × List (BitVec 8) =>
        mkV4GprSpec 2 2 1 (authPre block msgPtr vecPtr bufPtr dq cap p)
          (authPost block msgPtr vecPtr bufPtr dq cap p)))
    |>.withCallFam 3 3 (fun srcBs : List (BitVec 8) =>
        mkV4GprSpec 3 3 1 (memcpyPre dq srcBs) (memcpyPost dq srcBs)))

private def ekProg : MidProg :=
  MidProg.empty.add ekSelfSym { cc := 0, fn := ekL2, abPred := fun _ => True }

private theorem ekExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.EkSentCt1Received) (cap : Nat)
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenUcEkSentCt1RecvAtom.id) ctx
      (prostEncodedLenSpec msgPtr (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u)
        (V1State.Unchunked.EkSentCt1Received.encodedLen u) 16))
    (hauth : ∀ (a : ProtoAuthenticator) (curBs : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr msgEncAuthenticatorAtom.id) ctx
        (prostMsgEncodeFixedTagCapSpec (msgPtr + 0x30#64) vecPtr bufPtr
          (ProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq a)
          (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) cap curBs 112))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
    Arm64ExtSound onExit ctx (ekExt pl block msgPtr vecPtr bufPtr dq u cap) ekStackOf .sysv := by
  have hvarint := ctx_code_encode_varint hctx
  have h0 : Arm64ExtSound onExit ctx
      (Arm64EnvCtx.empty (ekSymAddr pl) spqrEncEkSentCt1_ccTable) ekStackOf .sysv :=
    arm64ExtSound_empty _ _ _
  have h1 := arm64ExtSound_withCall (sym := 0) (ccId := 1) (sig := CallSig.c 1 1 16 .sysv)
    h0 ccLookup1 (by rfl)
    (AtomSep.ABI.V2.FnSpecAt.ofAbiCallOk (ccId := 1) (preFn := encLenPre block msgPtr dq u)
      (postFn := encLenPost block msgPtr dq u) (Nat.le_refl _)
      (fun rb => by
        dsimp only [encLenPre, aapcs64GprVals, prostEncodedLenSpec]
        simp only [← AtomSep.pure_sepConj_pure]; sep_perm)
      (fun rb rb' => by
        dsimp only [encLenPost, aapcs64GprVals, prostEncodedLenSpec]
        exact Entails.refl _)
      henc_len)
  have h2 := arm64ExtSound_withCallFam (sym := 1) (ccId := 2) (sig := CallSig.c 2 1 48 .sysv)
    h1 ccLookup2 (by rfl)
    (fun p => AtomSep.ABI.V2.FnSpecAt.ofAbiCallOk (ccId := 2) (preFn := varintPre vecPtr bufPtr cap p)
      (postFn := varintPost vecPtr bufPtr cap p) (Nat.le_refl _)
      (fun rb => by
        dsimp only [varintPre, aapcs64GprVals, prostEncodeVarintCapSpec]
        simp only [← AtomSep.pure_sepConj_pure]; sep_perm)
      (fun rb rb' => by
        dsimp only [varintPost, aapcs64GprVals, prostEncodeVarintCapSpec]
        exact Entails.refl _)
      (prost_encode_varint_cap_atom_ok p.1 vecPtr bufPtr cap p.2 hvarint))
  have h3 := arm64ExtSound_withCallFam (sym := 2) (ccId := 2) (sig := CallSig.c 2 1 112 .sysv)
    h2 ccLookup2 (by rfl)
    (fun p => AtomSep.ABI.V2.FnSpecAt.ofAbiCallOk (ccId := 2)
      (preFn := authPre block msgPtr vecPtr bufPtr dq cap p)
      (postFn := authPost block msgPtr vecPtr bufPtr dq cap p) (Nat.le_refl _)
      (fun rb => by
        dsimp only [authPre, aapcs64GprVals, prostMsgEncodeFixedTagCapSpec]
        simp only [← AtomSep.pure_sepConj_pure]; sep_perm)
      (fun rb rb' => by
        dsimp only [authPost, aapcs64GprVals, prostMsgEncodeFixedTagCapSpec]
        exact Entails.refl _)
      (hauth p.1 p.2))
  exact arm64ExtSound_withCallFam (sym := 3) (ccId := 3) (sig := CallSig.c 3 1 0 .sysv)
    h3 ccLookup3 (by rfl)
    (fun srcBs => AtomSep.ABI.V2.FnSpecAt.ofAbiCallOk (ccId := 3)
      (preFn := memcpyPre dq srcBs) (postFn := memcpyPost dq srcBs) (Nat.le_refl _)
      (fun rb => by
        dsimp only [memcpyPre, aapcs64GprVals, memcpyUninitSpec]
        simp only [← AtomSep.pure_sepConj_pure]; sep_perm)
      (fun rb rb' => by
        dsimp only [memcpyPost, aapcs64GprVals, memcpyUninitSpec]
        exact Entails.refl _)
      (hmemcpy srcBs))

private theorem ekProg_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.EkSentCt1Received) (cap : Nat)
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodeCodeCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenUcEkSentCt1RecvAtom.id) ctx
      (prostEncodedLenSpec msgPtr (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u)
        (V1State.Unchunked.EkSentCt1Received.encodedLen u) 16))
    (hauth : ∀ (a : ProtoAuthenticator) (curBs : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr msgEncAuthenticatorAtom.id) ctx
        (prostMsgEncodeFixedTagCapSpec (msgPtr + 0x30#64) vecPtr bufPtr
          (ProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq a)
          (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) cap curBs 112))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
    Arm64ProgLinked onExit ctx ekProg (ekExt pl block msgPtr vecPtr bufPtr dq u cap)
      ekStackOf .sysv := by
  have hExt := ekExt_sound block msgPtr vecPtr bufPtr dq u cap hctx henc_len hauth hmemcpy
  have hflAll : ∀ d ∈ ekHints.callees, d.flavor = .sysv := by decide +kernel
  have hcasesAll : ∀ d ∈ ekHints.callees,
      d.sym = 0 ∧ d.target = .atom encLenUcEkSentCt1RecvAtom.id 0 ∧ d.addend = 0 ∨
      d.sym = 1 ∧ d.target = .atom encodeVarintAtom.id 0 ∧ d.addend = 0 ∨
      d.sym = 2 ∧ d.target = .atom msgEncAuthenticatorAtom.id 0 ∧ d.addend = 0 ∨
      d.sym = 3 ∧ d.target = .sym "memcpy" false ∧ d.addend = 0 := by
    decide +kernel
  have hdataNil : ekHints.dataRefs = [] := by decide +kernel
  have hindNil : ekHints.indCallees = [] := by decide +kernel
  refine (arm64ProgLinked_empty hExt).add ccLookup0 (fun envCtx hSym _ hCc hCalls => ?_)
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
    onExit msgEncUcEkSentCt1RecvAtom pl ctx spqrEncEkSentCt1_ccTable
    (aapcs64CallConv 2 1 0 0) ekHints ekL1 envCtx 112 (fun d => ekStackOf d.sym)
    ccLookup0 (fun _ hl => hl) (by decide +kernel)
    (ctx_code_msg_uc_ek_ct1 hctx) (ekLiveVeneers_ok hpl) ekAtom_ok
    (by decide +kernel)
    (by
      intro desc calleeCc sig spec hmem hcc hsig hcall
      have hcc' : (ekExt pl block msgPtr vecPtr bufPtr dq u cap).callConvs.lookup desc.ccId =
          some calleeCc := hcc
      have hfn := hCalls desc.sym desc.ccId calleeCc sig spec hcc'
        (by rw [← hflAll desc hmem]; exact hsig)
        hcall
      have hres : pl.isUndefWeakTarget desc.target = false ∧
          pl.resolveTarget desc.target desc.addend = ekSymAddr pl desc.sym := by
        rcases hcasesAll desc hmem with ⟨hs, ht, ha⟩ | ⟨hs, ht, ha⟩ | ⟨hs, ht, ha⟩ | ⟨hs, ht, ha⟩
        · rw [hs, ht, ha]; simp [ekSymAddr, LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget]
        · rw [hs, ht, ha]; simp [ekSymAddr, LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget]
        · rw [hs, ht, ha]; simp [ekSymAddr, LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget]
        · rw [hs, ht, ha]; simp [ekSymAddr, LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget]
      exact ⟨hres.1, by rw [hres.2]; exact hfn⟩)
    (by intro desc hmem; rw [hdataNil] at hmem; cases hmem)
    (fun _ => 0)
    (by intro _ _; omega)
    (by intro desc _ _ _ _ hmem; rw [hindNil] at hmem; cases hmem)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic) ekL2 ekL1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic) ekL1 ekL2 {}
      (by intro _ _ h; cases h) (by intro _ _ h; cases h) ekRaise_ok
  exact arm64NoTpidr_to_with (Arm64AbiLowerSoundTermNoTpidrWith.forget
    (Arm64AbiLowerSoundTermNoTpidrWith.of_refines (by rfl) (by sep_cancel) hRef hL1))

/-! ## 3. Ownership Helpers & Join-Point Block Proofs -/

private theorem sep_mono_l {P1 P2 Q : SepProp} (hp : P1 ⊢ P2) : (P1 ∗ Q) ⊢ (P2 ∗ Q) :=
  AtomSep.sepConj_mono_left Q hp

private theorem sep_mono_r {P Q1 Q2 : SepProp} (hq : Q1 ⊢ Q2) : (P ∗ Q1) ⊢ (P ∗ Q2) :=
  AtomSep.sepConj_mono_right P hq

private theorem pure_elim_sep_l {φ : Prop} {P Q : SepProp} (h : φ → (P ⊢ Q)) :
    (⌜φ⌝ ∗ P) ⊢ Q :=
  AtomSep.sepImp_elim (AtomSep.pure_elim fun hφ =>
    AtomSep.sepImp_intro (Entails.trans (by sep_perm) (h hφ)))

private theorem pure_intro_sep_l {φ : Prop} {P Q : SepProp} (hφ : φ) (h : P ⊢ Q) :
    P ⊢ (⌜φ⌝ ∗ Q) :=
  Entails.trans (by sep_perm : P ⊢ emp ∗ P) (AtomSep.sepConj_mono (AtomSep.pure_intro hφ) h)

private theorem exists_elim_sep_l {α : Sort _} {Φ : α → SepProp} {P Q : SepProp}
    (h : ∀ x, (Φ x ∗ P) ⊢ Q) : ((∃ₛ x, Φ x) ∗ P) ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_left]; exact AtomSep.sepExists_elim h

private theorem bv64_cap_eq_len_false {cap used : Nat} (hlt : used < cap) (h63 : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap == BitVec.ofNat 64 used) = false := by
  apply beq_false_of_ne
  intro h
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : used < 2 ^ 64)] at ht
  omega

private theorem ekExt_encLen (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.EkSentCt1Received) (cap : Nat) :
    (ekExt pl block msgPtr vecPtr bufPtr dq u cap).calls 0 1
      (mkV4GprSpec 1 1 1 (encLenPre block msgPtr dq u) (encLenPost block msgPtr dq u)) :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))

private theorem ekExt_varint (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.EkSentCt1Received) (cap : Nat)
    (p : BitVec 64 × List (BitVec 8)) :
    (ekExt pl block msgPtr vecPtr bufPtr dq u cap).calls 1 2
      (mkV4GprSpec 2 2 1 (varintPre vecPtr bufPtr cap p) (varintPost vecPtr bufPtr cap p)) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩))

private theorem ekExt_auth (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.EkSentCt1Received) (cap : Nat)
    (p : ProtoAuthenticator × List (BitVec 8)) :
    (ekExt pl block msgPtr vecPtr bufPtr dq u cap).calls 2 2
      (mkV4GprSpec 2 2 1 (authPre block msgPtr vecPtr bufPtr dq cap p)
        (authPost block msgPtr vecPtr bufPtr dq cap p)) :=
  Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩)

private theorem ekExt_memcpy (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.EkSentCt1Received) (cap : Nat)
    (srcBs : List (BitVec 8)) :
    (ekExt pl block msgPtr vecPtr bufPtr dq u cap).calls 3 3
      (mkV4GprSpec 3 3 1 (memcpyPre dq srcBs) (memcpyPost dq srcBs)) :=
  Or.inl ⟨rfl, rfl, srcBs, rfl⟩

open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  VecHdrFacts VecBody spqrByteVecCapOwn_drop_pure spqrByteVecCapOwn_close_byte
  spqrByteVecCapOwn_close_slice spqrByteVecOwn_pack vecBody_of_pos
  bv64_rem_lt_false bv64_dst_bound bv64_len_toNat
  list_nil_of_bv64_len_eq_zero list_ne_nil_of_bv64_len_ne_zero bytesField_split
)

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
  simp only [Nat.ne_of_gt hpos, ↓reduceIte, VecCapFacts, ← AtomSep.pure_sepConj_pure]
  sep_perm

private theorem vecCap_open_split {vecPtr bufPtr : BitVec 64} {cap k : Nat} {curBs : List (BitVec 8)}
    (hpos : 0 < cap) (hvf : VecCapFacts vecPtr bufPtr cap) (hle : curBs.length + k ≤ cap) :
    SpqrByteVecCapOwn vecPtr bufPtr cap curBs ⊢
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 curBs.length) ∗
      ptsTo bufPtr .full curBs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 curBs.length) k ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + k)) (cap - (curBs.length + k)) := by
  refine Entails.trans (spqrByteVecCapOwn_drop_pure cap curBs hpos) ?_
  rw [uninit_split_at bufPtr curBs.length k cap hle hvf.2.2.2]
  sep_perm

private theorem vecCap_close_byte_v5 {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (curBs : List (BitVec 8)) (b : BitVec 8)
    (hvf : VecCapFacts vecPtr bufPtr cap) (hle : curBs.length + 1 ≤ cap) :
    (ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full (Val.encodeLE .w8 (.int .w8 b)) ∗
     ptsTo (vecPtr + 16#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 curBs.length + 1#64))) ∗
     ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
     ptsTo bufPtr .full curBs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + 1)) (cap - (curBs.length + 1))) ⊢
      SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ [b]) := by
  have h1 : Val.encodeLE .w8 (.int .w8 b) = [b] := rfl
  have h2 : ptsTo (vecPtr + 16#64) .full
      (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 curBs.length + 1#64))) =
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 curBs.length + 1#64) := rfl
  rw [h1, h2]
  exact Entails.trans (by sep_perm) (spqrByteVecCapOwn_close_byte curBs b hvf hle)

private theorem vecCap_close_slice_v5 {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (curBs fbs : List (BitVec 8))
    (hpos : 0 < cap) (hvf : VecCapFacts vecPtr bufPtr cap) (hle : curBs.length + fbs.length ≤ cap) :
    (ptsTo (vecPtr + 16#64) .full
        (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 curBs.length + BitVec.ofNat 64 fbs.length))) ∗
     ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full fbs ∗
     ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
     ptsTo bufPtr .full curBs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + fbs.length)) (cap - (curBs.length + fbs.length))) ⊢
      SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ fbs) := by
  have h2 : ptsTo (vecPtr + 16#64) .full
      (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 curBs.length + BitVec.ofNat 64 fbs.length))) =
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 curBs.length + BitVec.ofNat 64 fbs.length) := rfl
  rw [h2]
  exact Entails.trans (by sep_perm) (spqrByteVecCapOwn_close_slice curBs fbs hpos hvf hle)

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
  refine AtomSep.sepExists_elim fun c => AtomSep.sepExists_elim fun fBuf => ?_
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ c)
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ fBuf)
  rw [← BitVec.add_assoc base off 8#64, ← BitVec.add_assoc base off 16#64]
  simp only [VecHdrFacts, VecBody, ← AtomSep.pure_sepConj_pure]
  sep_perm

private theorem vecOwn_close_at {block : BitVec 64 → Nat → SepProp}
    (base off fBuf : BitVec 64) (dq : Dfrac) (c : Nat) (fbs : List (BitVec 8))
    (hf : VecHdrFacts (base + off) fBuf c fbs) :
    (ptsToU64 (base + off) dq (BitVec.ofNat 64 c) ∗
     ptsToU64 (base + (off + 8#64)) dq fBuf ∗
     ptsToU64 (base + (off + 16#64)) dq (BitVec.ofNat 64 fbs.length) ∗
     VecBody block fBuf dq c fbs) ⊢
      SpqrByteVecOwn block (base + off) dq fbs := by
  rw [← BitVec.add_assoc base off 8#64, ← BitVec.add_assoc base off 16#64]
  exact spqrByteVecOwn_pack block (base + off) fBuf dq c fbs hf

private theorem ekMsg_open {block : BitVec 64 → Nat → SepProp} {msgPtr : BitVec 64} {dq : Dfrac}
    {u : V1State.Unchunked.EkSentCt1Received} :
    UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u ⊢
      ⌜msgPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
      SpqrByteVecOwn block msgPtr dq u.dk ∗
      SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
      OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗
      ptsToU64 (msgPtr + 0x60#64) dq u.epoch := by
  unfold UnchunkedEkSentCt1ReceivedPBOwn
  sep_perm

private def ekPost (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (u : V1State.Unchunked.EkSentCt1Received) (cap : Nat) (bs : List (BitVec 8)) :
    List Val → SepProp
  | [.int .w64 _] =>
      UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap
        (bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u)
  | _ => ⌜False⌝

private theorem ek_blk14_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {msgPtr vecPtr bufPtr : BitVec 64} {dq : Dfrac}
    {u : V1State.Unchunked.EkSentCt1Received} {cap : Nat} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} (rv : BitVec 64) :
    (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u ∗
     SpqrByteVecCapOwn vecPtr bufPtr cap
       (bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u)) ⊢
      wpBlockTerm
        (progArch arm64V4Arch .erased ekProg (ekExt pl block msgPtr vecPtr bufPtr dq u cap) {}
          (fun o _ => onExit o))
        .erased (ekExt pl block msgPtr vecPtr bufPtr dq u cap) {} ekL2 ab
        (ekPost block msgPtr vecPtr bufPtr dq u cap bs)
        (ekPost block msgPtr vecPtr bufPtr dq u cap bs)
        (fun o _ => onExit o) 14 [.int .w64 rv] := by
  prog_enter
  prog_term
  prog_term
  dsimp only [ekPost]
  exact Entails.refl _

private theorem ek_blk10_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {msgPtr vecPtr bufPtr : BitVec 64} {dq : Dfrac}
    {u : V1State.Unchunked.EkSentCt1Received} {cap : Nat} {bs curBs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} (rv : BitVec 64)
    (hcap_pos : 0 < cap) (hvf : VecCapFacts vecPtr bufPtr cap)
    (hfit : curBs.length + (encodeBytesField 4#32 u.ct1).length ≤ cap)
    (hout : curBs ++ encodeBytesField 4#32 u.ct1 =
      bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u) :
    (⌜msgPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
     SpqrByteVecOwn block msgPtr dq u.dk ∗
     SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
     OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗
     ptsToU64 (msgPtr + 0x60#64) dq u.epoch ∗
     SpqrByteVecCapOwn vecPtr bufPtr cap curBs) ⊢
      wpBlockTerm
        (progArch arm64V4Arch .erased ekProg (ekExt pl block msgPtr vecPtr bufPtr dq u cap) {}
          (fun o _ => onExit o))
        .erased (ekExt pl block msgPtr vecPtr bufPtr dq u cap) {} ekL2 ab
        (ekPost block msgPtr vecPtr bufPtr dq u cap bs)
        (ekPost block msgPtr vecPtr bufPtr dq u cap bs)
        (fun o _ => onExit o) 10 [.int .w64 rv, .int .w64 vecPtr, .int .w64 msgPtr] := by
  refine pure_elim_sep_l fun h104 => ?_
  refine Entails.trans (by sep_perm :
    (SpqrByteVecOwn block msgPtr dq u.dk ∗
     SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
     OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗
     ptsToU64 (msgPtr + 0x60#64) dq u.epoch ∗
     SpqrByteVecCapOwn vecPtr bufPtr cap curBs) ⊢
    (SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
     (SpqrByteVecOwn block msgPtr dq u.dk ∗
      OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗
      ptsToU64 (msgPtr + 0x60#64) dq u.epoch ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap curBs))) ?_
  refine Entails.trans (sep_mono_l (vecOwn_open_at msgPtr 0x18#64 dq u.ct1)) ?_
  refine exists_elim_sep_l fun c => exists_elim_sep_l fun fBuf => ?_
  have ho8 : (0x18#64 : BitVec 64) + 8#64 = 0x20#64 := rfl
  have ho16 : (0x18#64 : BitVec 64) + 16#64 = 0x28#64 := rfl
  rw [ho8, ho16]
  refine Entails.trans (by sep_perm :
    ((⌜VecHdrFacts (msgPtr + 0x18#64) fBuf c u.ct1⌝ ∗
      ptsToU64 (msgPtr + 0x18#64) dq (BitVec.ofNat 64 c) ∗
      ptsToU64 (msgPtr + 0x20#64) dq fBuf ∗
      ptsToU64 (msgPtr + 0x28#64) dq (BitVec.ofNat 64 u.ct1.length) ∗
      VecBody block fBuf dq c u.ct1) ∗ _) ⊢
    (⌜VecHdrFacts (msgPtr + 0x18#64) fBuf c u.ct1⌝ ∗
     (ptsToU64 (msgPtr + 0x18#64) dq (BitVec.ofNat 64 c) ∗
      ptsToU64 (msgPtr + 0x20#64) dq fBuf ∗
      ptsToU64 (msgPtr + 0x28#64) dq (BitVec.ofNat 64 u.ct1.length) ∗
      VecBody block fBuf dq c u.ct1 ∗
      SpqrByteVecOwn block msgPtr dq u.dk ∗
      OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗
      ptsToU64 (msgPtr + 0x60#64) dq u.epoch ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap curBs))) ?_
  refine pure_elim_sep_l fun hf => ?_
  have hlen64 : u.ct1.length < 2 ^ 64 := by have := hf.2.1; have := hf.2.2.1; omega
  have hkey4 : encodeKey 4#32 .lengthDelimited = [0x22#8] := by decide
  prog_enter
  prog_steps_block
  prog_branch
  · -- ct1.length == 0
    rename_i hcond
    have hnil : u.ct1 = [] := list_nil_of_bv64_len_eq_zero hlen64 (by simpa using hcond)
    have hcur : curBs = bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u := by
      rw [hnil, encodeBytesField_nil, List.append_nil] at hout; exact hout
    rw [hcur]
    refine Entails.trans ?_ (ek_blk14_wp rv)
    have hct1_pack :
        (ptsToU64 (msgPtr + 0x18#64) dq (BitVec.ofNat 64 c) ∗
         ptsToU64 (msgPtr + 0x20#64) dq fBuf ∗
         ptsToU64 (msgPtr + 0x28#64) dq (BitVec.ofNat 64 u.ct1.length) ∗
         VecBody block fBuf dq c u.ct1) ⊢
          SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 :=
      vecOwn_close_at msgPtr 0x18#64 fBuf dq c u.ct1 hf
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToU64 (msgPtr + 0x18#64) dq (BitVec.ofNat 64 c) ∗
            ptsToU64 (msgPtr + 0x20#64) dq fBuf ∗
            ptsToU64 (msgPtr + 0x28#64) dq (BitVec.ofNat 64 u.ct1.length) ∗
            VecBody block fBuf dq c u.ct1) ∗
           (SpqrByteVecOwn block msgPtr dq u.dk ∗
            OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗
            ptsToU64 (msgPtr + 0x60#64) dq u.epoch ∗
            SpqrByteVecCapOwn vecPtr bufPtr cap
              (bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u)))) ?_
    refine Entails.trans (sep_mono_l hct1_pack) ?_
    unfold UnchunkedEkSentCt1ReceivedPBOwn
    exact Entails.trans (pure_intro_sep_l h104 (Entails.refl _)) (by sep_perm)
  · -- ct1.length ≠ 0
    rename_i hcond
    have hne : u.ct1 ≠ [] := list_ne_nil_of_bv64_len_ne_zero hlen64 (by simpa using hcond)
    have hsp := bytesField_split (rem := 0) hkey4 hne (by simpa using hfit)
    rcases hsp with ⟨hpos_ct1, hbf_eq, hfit_sp⟩
    -- BLK 11
    refine Entails.trans (by sep_perm :
      _ ⊢ (SpqrByteVecCapOwn vecPtr bufPtr cap curBs ∗
           (ptsToU64 (msgPtr + 0x18#64) dq (BitVec.ofNat 64 c) ∗
            ptsToU64 (msgPtr + 0x20#64) dq fBuf ∗
            ptsToU64 (msgPtr + 0x28#64) dq (BitVec.ofNat 64 u.ct1.length) ∗
            VecBody block fBuf dq c u.ct1 ∗
            SpqrByteVecOwn block msgPtr dq u.dk ∗
            OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗
            ptsToU64 (msgPtr + 0x60#64) dq u.epoch))) ?_
    refine Entails.trans (sep_mono_l (vecCap_open_split hcap_pos hvf (by omega : curBs.length + 1 ≤ cap))) ?_
    prog_enter
    prog_steps_block
    prog_branch_false by exact bv64_cap_eq_len_false (by omega) hvf.2.1
    -- BLK 12: store 0x22#8, call encode_varint, check remaining capacity
    prog_enter
    prog_steps_block
    -- Now at CALL sym=1 (encodeVarint)
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full (Val.encodeLE .w8 (.int .w8 0x22#8)) ∗
            ptsTo (vecPtr + 16#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 curBs.length + 1#64))) ∗
            ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
            ptsTo bufPtr .full curBs ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + 1)) (cap - (curBs.length + 1))) ∗
           (ptsToU64 (msgPtr + 0x18#64) dq (BitVec.ofNat 64 c) ∗
            ptsToU64 (msgPtr + 0x20#64) dq fBuf ∗
            ptsToU64 (msgPtr + 0x28#64) dq (BitVec.ofNat 64 u.ct1.length) ∗
            VecBody block fBuf dq c u.ct1 ∗
            SpqrByteVecOwn block msgPtr dq u.dk ∗
            OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗
            ptsToU64 (msgPtr + 0x60#64) dq u.epoch))) ?_
    refine Entails.trans (sep_mono_l (vecCap_close_byte_v5 curBs 0x22#8 hvf (by omega))) ?_
    have hfit_vi : (curBs ++ [0x22#8]).length + (encodeVarint (BitVec.ofNat 64 u.ct1.length)).length ≤ cap := by
      simp only [List.length_append, List.length_singleton]; omega
    prog_ext_call! (ekExt_varint pl block msgPtr vecPtr bufPtr dq u cap (BitVec.ofNat 64 u.ct1.length, curBs ++ [0x22#8])) => _rv
    -- After varint call, open vecCap for remaining loads & memcpy
    let curBs1 := (curBs ++ [0x22#8]) ++ encodeVarint (BitVec.ofNat 64 u.ct1.length)
    have hlen1 : curBs1.length = curBs.length + 1 + (encodeVarint (BitVec.ofNat 64 u.ct1.length)).length := by
      simp only [curBs1, List.length_append, List.length_singleton]
    refine Entails.trans (sep_mono_l (vecCap_open_split (curBs := curBs1) hcap_pos hvf (by omega : curBs1.length + u.ct1.length ≤ cap))) ?_
    prog_steps_block
    prog_branch_false by
      rw [Bool.eq_false_iff]; intro hgt
      exact bv64_rem_lt_false (by omega : curBs1.length + u.ct1.length ≤ cap) hvf.2.1 (BitVec.ult_iff_lt.mp hgt)
    -- BLK 13: memcpy u.ct1 and store new len
    rw [vecBody_of_pos block fBuf dq c u.ct1 hpos_ct1 hf.2.1]
    have hlen_toNat : (BitVec.ofNat 64 u.ct1.length).toNat = u.ct1.length :=
      bv64_len_toNat hf.2.1 hf.2.2.1
    have hdst_bd : (bufPtr + BitVec.ofNat 64 curBs1.length).toNat + (BitVec.ofNat 64 u.ct1.length).toNat ≤ 2 ^ 64 :=
      bv64_dst_bound hpos_ct1 (by omega) hvf.2.1 hvf.2.2.2
    have hsrc_bd : fBuf.toNat + (BitVec.ofNat 64 u.ct1.length).toNat ≤ 2 ^ 64 := by
      rw [hlen_toNat]; have := hf.2.2.2.2; have := hf.2.1; omega
    have hu_eq : ptsToUninit (bufPtr + BitVec.ofNat 64 curBs1.length) u.ct1.length =
        ptsToUninit (bufPtr + BitVec.ofNat 64 curBs1.length) (BitVec.ofNat 64 u.ct1.length).toNat := by
      rw [hlen_toNat]
    prog_enter
    prog_steps_block
    rw [hu_eq]
    prog_ext_call! (ekExt_memcpy pl block msgPtr vecPtr bufPtr dq u cap u.ct1) => rvM
    prog_steps_block
    have hout1 : curBs1 ++ u.ct1 =
        bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u := by
      dsimp only [curBs1]; rw [← hout, hbf_eq]; simp only [List.append_assoc]
    refine Entails.trans ?_ (ek_blk14_wp rvM)
    have hbody_back : (ptsTo fBuf dq u.ct1 ∗
        (if dq = .full then ptsToUninit (fBuf + BitVec.ofNat 64 u.ct1.length) (c - u.ct1.length) ∗ block fBuf c else emp)) =
        VecBody block fBuf dq c u.ct1 := (vecBody_of_pos block fBuf dq c u.ct1 hpos_ct1 hf.2.1).symm
    have hct1_pack :
        (ptsToU64 (msgPtr + 0x18#64) dq (BitVec.ofNat 64 c) ∗
         ptsToU64 (msgPtr + 0x20#64) dq fBuf ∗
         ptsToU64 (msgPtr + 0x28#64) dq (BitVec.ofNat 64 u.ct1.length) ∗
         VecBody block fBuf dq c u.ct1) ⊢
          SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 :=
      vecOwn_close_at msgPtr 0x18#64 fBuf dq c u.ct1 hf
    refine Entails.trans (by sep_cancel :
      _ ⊢ ((ptsTo (vecPtr + 16#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 curBs1.length + BitVec.ofNat 64 u.ct1.length))) ∗
            ptsTo (bufPtr + BitVec.ofNat 64 curBs1.length) .full u.ct1 ∗
            ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
            ptsTo bufPtr .full curBs1 ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs1.length + u.ct1.length)) (cap - (curBs1.length + u.ct1.length))) ∗
           ((ptsToU64 (msgPtr + 0x18#64) dq (BitVec.ofNat 64 c) ∗
             ptsToU64 (msgPtr + 0x20#64) dq fBuf ∗
             ptsToU64 (msgPtr + 0x28#64) dq (BitVec.ofNat 64 u.ct1.length) ∗
             (ptsTo fBuf dq u.ct1 ∗
              (if dq = .full then ptsToUninit (fBuf + BitVec.ofNat 64 u.ct1.length) (c - u.ct1.length) ∗ block fBuf c else emp))) ∗
            (SpqrByteVecOwn block msgPtr dq u.dk ∗
             OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗
             ptsToU64 (msgPtr + 0x60#64) dq u.epoch)))) ?_
    refine Entails.trans (sep_mono_l (vecCap_close_slice_v5 curBs1 u.ct1 hcap_pos hvf (by omega))) ?_
    rw [hout1, hbody_back]
    refine Entails.trans (sep_mono_r (sep_mono_l hct1_pack)) ?_
    unfold UnchunkedEkSentCt1ReceivedPBOwn
    exact Entails.trans (pure_intro_sep_l h104 (Entails.refl _)) (by sep_perm)

private theorem ek_blk6_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {msgPtr vecPtr bufPtr : BitVec 64} {dq : Dfrac}
    {u : V1State.Unchunked.EkSentCt1Received} {cap : Nat} {bs curBs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} (rv : BitVec 64)
    (hcap_pos : 0 < cap) (hvf : VecCapFacts vecPtr bufPtr cap)
    (hfit : curBs.length + (encodeBytesField 3#32 u.dk).length + (encodeBytesField 4#32 u.ct1).length ≤ cap)
    (hout : curBs ++ encodeBytesField 3#32 u.dk ++ encodeBytesField 4#32 u.ct1 =
      bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u) :
    (⌜msgPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
     SpqrByteVecOwn block msgPtr dq u.dk ∗
     SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
     OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗
     ptsToU64 (msgPtr + 0x60#64) dq u.epoch ∗
     SpqrByteVecCapOwn vecPtr bufPtr cap curBs) ⊢
      wpBlockTerm
        (progArch arm64V4Arch .erased ekProg (ekExt pl block msgPtr vecPtr bufPtr dq u cap) {}
          (fun o _ => onExit o))
        .erased (ekExt pl block msgPtr vecPtr bufPtr dq u cap) {} ekL2 ab
        (ekPost block msgPtr vecPtr bufPtr dq u cap bs)
        (ekPost block msgPtr vecPtr bufPtr dq u cap bs)
        (fun o _ => onExit o) 6 [.int .w64 rv, .int .w64 vecPtr, .int .w64 msgPtr] := by
  have hdk_eq : SpqrByteVecOwn block msgPtr dq u.dk = SpqrByteVecOwn block (msgPtr + 0#64) dq u.dk := by
    rw [BitVec.add_zero]
  refine pure_elim_sep_l fun h104 => ?_
  rw [hdk_eq]
  refine Entails.trans (sep_mono_l (vecOwn_open_at msgPtr 0#64 dq u.dk)) ?_
  refine exists_elim_sep_l fun c => exists_elim_sep_l fun fBuf => ?_
  have ho8 : (0#64 : BitVec 64) + 8#64 = 8#64 := rfl
  have ho16 : (0#64 : BitVec 64) + 16#64 = 16#64 := rfl
  rw [ho8, ho16, BitVec.add_zero]
  refine Entails.trans (by sep_perm :
    ((⌜VecHdrFacts msgPtr fBuf c u.dk⌝ ∗
      ptsToU64 msgPtr dq (BitVec.ofNat 64 c) ∗
      ptsToU64 (msgPtr + 8#64) dq fBuf ∗
      ptsToU64 (msgPtr + 16#64) dq (BitVec.ofNat 64 u.dk.length) ∗
      VecBody block fBuf dq c u.dk) ∗ _) ⊢
    (⌜VecHdrFacts msgPtr fBuf c u.dk⌝ ∗
     (ptsToU64 msgPtr dq (BitVec.ofNat 64 c) ∗
      ptsToU64 (msgPtr + 8#64) dq fBuf ∗
      ptsToU64 (msgPtr + 16#64) dq (BitVec.ofNat 64 u.dk.length) ∗
      VecBody block fBuf dq c u.dk ∗
      SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
      OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗
      ptsToU64 (msgPtr + 0x60#64) dq u.epoch ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap curBs))) ?_
  refine pure_elim_sep_l fun hf => ?_
  have hlen64 : u.dk.length < 2 ^ 64 := by have := hf.2.1; have := hf.2.2.1; omega
  have hkey3 : encodeKey 3#32 .lengthDelimited = [0x1a#8] := by decide
  prog_enter
  prog_steps_block
  prog_branch
  · -- dk.length == 0
    rename_i hcond
    have hnil : u.dk = [] := list_nil_of_bv64_len_eq_zero hlen64 (by simpa using hcond)
    have hfit10 : curBs.length + (encodeBytesField 4#32 u.ct1).length ≤ cap := by
      rw [hnil, encodeBytesField_nil, List.length_nil] at hfit; omega
    have hout10 : curBs ++ encodeBytesField 4#32 u.ct1 =
        bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u := by
      rw [hnil, encodeBytesField_nil, List.append_nil] at hout; exact hout
    refine Entails.trans ?_ (ek_blk10_wp rv hcap_pos hvf hfit10 hout10)
    have hdk_pack :
        (ptsToU64 msgPtr dq (BitVec.ofNat 64 c) ∗
         ptsToU64 (msgPtr + 8#64) dq fBuf ∗
         ptsToU64 (msgPtr + 16#64) dq (BitVec.ofNat 64 u.dk.length) ∗
         VecBody block fBuf dq c u.dk) ⊢
          SpqrByteVecOwn block msgPtr dq u.dk :=
      spqrByteVecOwn_pack block msgPtr fBuf dq c u.dk hf
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToU64 msgPtr dq (BitVec.ofNat 64 c) ∗
            ptsToU64 (msgPtr + 8#64) dq fBuf ∗
            ptsToU64 (msgPtr + 16#64) dq (BitVec.ofNat 64 u.dk.length) ∗
            VecBody block fBuf dq c u.dk) ∗
           (SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
            OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗
            ptsToU64 (msgPtr + 0x60#64) dq u.epoch ∗
            SpqrByteVecCapOwn vecPtr bufPtr cap curBs))) ?_
    refine Entails.trans (sep_mono_l hdk_pack) ?_
    exact pure_intro_sep_l h104 (by sep_perm)
  · -- dk.length ≠ 0
    rename_i hcond
    have hne : u.dk ≠ [] := list_ne_nil_of_bv64_len_ne_zero hlen64 (by simpa using hcond)
    have hsp := bytesField_split (rem := (encodeBytesField 4#32 u.ct1).length) hkey3 hne hfit
    rcases hsp with ⟨hpos_dk, hbf_eq, hfit_sp⟩
    -- BLK 7
    refine Entails.trans (by sep_perm :
      _ ⊢ (SpqrByteVecCapOwn vecPtr bufPtr cap curBs ∗
           (ptsToU64 msgPtr dq (BitVec.ofNat 64 c) ∗
            ptsToU64 (msgPtr + 8#64) dq fBuf ∗
            ptsToU64 (msgPtr + 16#64) dq (BitVec.ofNat 64 u.dk.length) ∗
            VecBody block fBuf dq c u.dk ∗
            SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
            OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗
            ptsToU64 (msgPtr + 0x60#64) dq u.epoch))) ?_
    refine Entails.trans (sep_mono_l (vecCap_open_split hcap_pos hvf (by omega : curBs.length + 1 ≤ cap))) ?_
    prog_enter
    prog_steps_block
    prog_branch_false by exact bv64_cap_eq_len_false (by omega) hvf.2.1
    -- BLK 8: store 0x1a#8, call encode_varint, check remaining capacity
    prog_enter
    prog_steps_block
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full (Val.encodeLE .w8 (.int .w8 0x1a#8)) ∗
            ptsTo (vecPtr + 16#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 curBs.length + 1#64))) ∗
            ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
            ptsTo bufPtr .full curBs ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + 1)) (cap - (curBs.length + 1))) ∗
           (ptsToU64 msgPtr dq (BitVec.ofNat 64 c) ∗
            ptsToU64 (msgPtr + 8#64) dq fBuf ∗
            ptsToU64 (msgPtr + 16#64) dq (BitVec.ofNat 64 u.dk.length) ∗
            VecBody block fBuf dq c u.dk ∗
            SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
            OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗
            ptsToU64 (msgPtr + 0x60#64) dq u.epoch))) ?_
    refine Entails.trans (sep_mono_l (vecCap_close_byte_v5 curBs 0x1a#8 hvf (by omega))) ?_
    have hfit_vi : (curBs ++ [0x1a#8]).length + (encodeVarint (BitVec.ofNat 64 u.dk.length)).length ≤ cap := by
      simp only [List.length_append, List.length_singleton]; omega
    prog_ext_call! (ekExt_varint pl block msgPtr vecPtr bufPtr dq u cap (BitVec.ofNat 64 u.dk.length, curBs ++ [0x1a#8])) => _rv
    let curBs1 := (curBs ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 u.dk.length)
    have hlen1 : curBs1.length = curBs.length + 1 + (encodeVarint (BitVec.ofNat 64 u.dk.length)).length := by
      simp only [curBs1, List.length_append, List.length_singleton]
    refine Entails.trans (sep_mono_l (vecCap_open_split (curBs := curBs1) hcap_pos hvf (by omega : curBs1.length + u.dk.length ≤ cap))) ?_
    prog_steps_block
    prog_branch_false by
      rw [Bool.eq_false_iff]; intro hgt
      exact bv64_rem_lt_false (by omega : curBs1.length + u.dk.length ≤ cap) hvf.2.1 (BitVec.ult_iff_lt.mp hgt)
    -- BLK 9: memcpy u.dk and store new len
    rw [vecBody_of_pos block fBuf dq c u.dk hpos_dk hf.2.1]
    have hlen_toNat : (BitVec.ofNat 64 u.dk.length).toNat = u.dk.length :=
      bv64_len_toNat hf.2.1 hf.2.2.1
    have hdst_bd : (bufPtr + BitVec.ofNat 64 curBs1.length).toNat + (BitVec.ofNat 64 u.dk.length).toNat ≤ 2 ^ 64 :=
      bv64_dst_bound hpos_dk (by omega) hvf.2.1 hvf.2.2.2
    have hsrc_bd : fBuf.toNat + (BitVec.ofNat 64 u.dk.length).toNat ≤ 2 ^ 64 := by
      rw [hlen_toNat]; have := hf.2.2.2.2; have := hf.2.1; omega
    have hu_eq : ptsToUninit (bufPtr + BitVec.ofNat 64 curBs1.length) u.dk.length =
        ptsToUninit (bufPtr + BitVec.ofNat 64 curBs1.length) (BitVec.ofNat 64 u.dk.length).toNat := by
      rw [hlen_toNat]
    prog_enter
    prog_steps_block
    rw [hu_eq]
    prog_ext_call! (ekExt_memcpy pl block msgPtr vecPtr bufPtr dq u cap u.dk) => rvM
    prog_steps_block
    have hfit10 : (curBs1 ++ u.dk).length + (encodeBytesField 4#32 u.ct1).length ≤ cap := by
      simp only [List.length_append]; omega
    have hout10 : (curBs1 ++ u.dk) ++ encodeBytesField 4#32 u.ct1 =
        bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u := by
      dsimp only [curBs1]; rw [← hout, hbf_eq]; simp only [List.append_assoc]
    refine Entails.trans ?_ (ek_blk10_wp rvM hcap_pos hvf hfit10 hout10)
    have hbody_back : (ptsTo fBuf dq u.dk ∗
        (if dq = .full then ptsToUninit (fBuf + BitVec.ofNat 64 u.dk.length) (c - u.dk.length) ∗ block fBuf c else emp)) =
        VecBody block fBuf dq c u.dk := (vecBody_of_pos block fBuf dq c u.dk hpos_dk hf.2.1).symm
    have hdk_pack :
        (ptsToU64 msgPtr dq (BitVec.ofNat 64 c) ∗
         ptsToU64 (msgPtr + 8#64) dq fBuf ∗
         ptsToU64 (msgPtr + 16#64) dq (BitVec.ofNat 64 u.dk.length) ∗
         VecBody block fBuf dq c u.dk) ⊢
          SpqrByteVecOwn block msgPtr dq u.dk :=
      spqrByteVecOwn_pack block msgPtr fBuf dq c u.dk hf
    refine Entails.trans (by sep_cancel :
      _ ⊢ ((ptsTo (vecPtr + 16#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 curBs1.length + BitVec.ofNat 64 u.dk.length))) ∗
            ptsTo (bufPtr + BitVec.ofNat 64 curBs1.length) .full u.dk ∗
            ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
            ptsTo bufPtr .full curBs1 ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs1.length + u.dk.length)) (cap - (curBs1.length + u.dk.length))) ∗
           ((ptsToU64 msgPtr dq (BitVec.ofNat 64 c) ∗
             ptsToU64 (msgPtr + 8#64) dq fBuf ∗
             ptsToU64 (msgPtr + 16#64) dq (BitVec.ofNat 64 u.dk.length) ∗
             (ptsTo fBuf dq u.dk ∗
              (if dq = .full then ptsToUninit (fBuf + BitVec.ofNat 64 u.dk.length) (c - u.dk.length) ∗ block fBuf c else emp))) ∗
            (SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
             OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗
             ptsToU64 (msgPtr + 0x60#64) dq u.epoch)))) ?_
    refine Entails.trans (sep_mono_l (vecCap_close_slice_v5 curBs1 u.dk hcap_pos hvf (by omega))) ?_
    rw [hbody_back]
    refine Entails.trans (sep_mono_r (sep_mono_l hdk_pack)) ?_
    exact pure_intro_sep_l h104 (by sep_perm)

private theorem ek_blk4_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {msgPtr vecPtr bufPtr : BitVec 64} {dq : Dfrac}
    {u : V1State.Unchunked.EkSentCt1Received} {cap : Nat} {bs curBs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64}
    (hcap_pos : 0 < cap) (hvf : VecCapFacts vecPtr bufPtr cap)
    (hfit : curBs.length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
      (encodeBytesField 3#32 u.dk).length + (encodeBytesField 4#32 u.ct1).length ≤ cap)
    (hout : curBs ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
      encodeBytesField 3#32 u.dk ++ encodeBytesField 4#32 u.ct1 =
      bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u) :
    (⌜msgPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
     SpqrByteVecOwn block msgPtr dq u.dk ∗
     SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
     OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗
     ptsToU64 (msgPtr + 0x60#64) dq u.epoch ∗
     SpqrByteVecCapOwn vecPtr bufPtr cap curBs) ⊢
      wpBlockTerm
        (progArch arm64V4Arch .erased ekProg (ekExt pl block msgPtr vecPtr bufPtr dq u cap) {}
          (fun o _ => onExit o))
        .erased (ekExt pl block msgPtr vecPtr bufPtr dq u cap) {} ekL2 ab
        (ekPost block msgPtr vecPtr bufPtr dq u cap bs)
        (ekPost block msgPtr vecPtr bufPtr dq u cap bs)
        (fun o _ => onExit o) 4 [.int .w64 vecPtr, .int .w64 msgPtr] := by
  cases hauth_eq : u.auth with
  | none =>
      have hfit6 : curBs.length + (encodeBytesField 3#32 u.dk).length + (encodeBytesField 4#32 u.ct1).length ≤ cap := by
        rw [hauth_eq] at hfit; simpa [encodeOptMessage] using hfit
      have hout6 : curBs ++ encodeBytesField 3#32 u.dk ++ encodeBytesField 4#32 u.ct1 =
          bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u := by
        rw [hauth_eq] at hout; simpa [encodeOptMessage] using hout
      unfold OptProtoAuthenticatorOwn
      refine Entails.trans (by sep_perm :
        (⌜msgPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
         SpqrByteVecOwn block msgPtr dq u.dk ∗
         SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
         (∃ₛ tail : List (BitVec 8),
            ⌜(msgPtr + 0x30#64).toNat + 48 ≤ 2 ^ 64 ∧ tail.length = 40⌝ ∗
            ptsToU64 (msgPtr + 0x30#64) dq vecNoneNicheWord ∗
            ptsTo (msgPtr + 0x30#64 + 8#64) dq tail) ∗
         ptsToU64 (msgPtr + 0x60#64) dq u.epoch ∗
         SpqrByteVecCapOwn vecPtr bufPtr cap curBs) ⊢
        ((∃ₛ tail : List (BitVec 8),
            ⌜(msgPtr + 0x30#64).toNat + 48 ≤ 2 ^ 64 ∧ tail.length = 40⌝ ∗
            ptsToU64 (msgPtr + 0x30#64) dq vecNoneNicheWord ∗
            ptsTo (msgPtr + 0x30#64 + 8#64) dq tail) ∗
         (⌜msgPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
          SpqrByteVecOwn block msgPtr dq u.dk ∗
          SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
          ptsToU64 (msgPtr + 0x60#64) dq u.epoch ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap curBs))) ?_
      refine exists_elim_sep_l fun rem => ?_
      refine Entails.trans (by sep_perm :
        ((⌜(msgPtr + 0x30#64).toNat + 48 ≤ 2 ^ 64 ∧ rem.length = 40⌝ ∗
          ptsToU64 (msgPtr + 0x30#64) dq vecNoneNicheWord ∗
          ptsTo (msgPtr + 0x30#64 + 8#64) dq rem) ∗ _) ⊢
        (⌜(msgPtr + 0x30#64).toNat + 48 ≤ 2 ^ 64 ∧ rem.length = 40⌝ ∗
         (ptsToU64 (msgPtr + 0x30#64) dq vecNoneNicheWord ∗
          ptsTo (msgPtr + 0x30#64 + 8#64) dq rem ∗
          ⌜msgPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
          SpqrByteVecOwn block msgPtr dq u.dk ∗
          SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
          ptsToU64 (msgPtr + 0x60#64) dq u.epoch ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap curBs))) ?_
      refine pure_elim_sep_l fun hrem => ?_
      prog_enter
      prog_steps_block
      prog_branch_true by decide
      refine Entails.trans ?_ (ek_blk6_wp (msgPtr + 0x30#64) hcap_pos hvf hfit6 hout6)
      refine Entails.trans (by sep_perm :
        _ ⊢
        ((ptsToU64 (msgPtr + 0x30#64) dq vecNoneNicheWord ∗
          ptsTo (msgPtr + 0x30#64 + 8#64) dq rem) ∗
         (⌜msgPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
          SpqrByteVecOwn block msgPtr dq u.dk ∗
          SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
          ptsToU64 (msgPtr + 0x60#64) dq u.epoch ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap curBs))) ?_
      have hopt_pack :
          (ptsToU64 (msgPtr + 0x30#64) dq vecNoneNicheWord ∗
           ptsTo (msgPtr + 0x30#64 + 8#64) dq rem) ⊢
            OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth := by
        rw [hauth_eq]; unfold OptProtoAuthenticatorOwn; dsimp only []
        exact Entails.trans (pure_intro_sep_l hrem (Entails.refl _))
          (AtomSep.sepExists_intro (fun tail =>
            ⌜(msgPtr + 0x30#64).toNat + 48 ≤ 2 ^ 64 ∧ tail.length = 40⌝ ∗
            ptsToU64 (msgPtr + 0x30#64) dq vecNoneNicheWord ∗
            ptsTo (msgPtr + 0x30#64 + 8#64) dq tail) rem)
      exact Entails.trans (sep_mono_l hopt_pack) (by sep_perm)
  | some a =>
      have hfitA : curBs.length + (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a).length ≤ cap := by
        rw [hauth_eq] at hfit; simp only [encodeOptMessage] at hfit; omega
      have hfit6 : (curBs ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a).length +
          (encodeBytesField 3#32 u.dk).length + (encodeBytesField 4#32 u.ct1).length ≤ cap := by
        rw [hauth_eq] at hfit; simp only [encodeOptMessage, List.length_append] at hfit ⊢; omega
      have hout6 : (curBs ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) ++
          encodeBytesField 3#32 u.dk ++ encodeBytesField 4#32 u.ct1 =
          bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u := by
        rw [hauth_eq] at hout; simpa [encodeOptMessage] using hout
      unfold OptProtoAuthenticatorOwn ProtoAuthenticatorOwn
      refine Entails.trans (by sep_perm :
        (⌜msgPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
         SpqrByteVecOwn block msgPtr dq u.dk ∗
         SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
         (⌜(msgPtr + 0x30#64).toNat + 48 ≤ 2 ^ 64⌝ ∗
          SpqrByteVecOwn block (msgPtr + 0x30#64) dq a.rootKey ∗
          SpqrByteVecOwn block (msgPtr + 0x30#64 + 0x18#64) dq a.macKey) ∗
         ptsToU64 (msgPtr + 0x60#64) dq u.epoch ∗
         SpqrByteVecCapOwn vecPtr bufPtr cap curBs) ⊢
        (⌜(msgPtr + 0x30#64).toNat + 48 ≤ 2 ^ 64⌝ ∗
         (SpqrByteVecOwn block (msgPtr + 0x30#64) dq a.rootKey ∗
          (SpqrByteVecOwn block (msgPtr + 0x30#64 + 0x18#64) dq a.macKey ∗
           ⌜msgPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
           SpqrByteVecOwn block msgPtr dq u.dk ∗
           SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
           ptsToU64 (msgPtr + 0x60#64) dq u.epoch ∗
           SpqrByteVecCapOwn vecPtr bufPtr cap curBs)))) ?_
      refine pure_elim_sep_l fun h48 => ?_
      have hrt_eq : SpqrByteVecOwn block (msgPtr + 0x30#64) dq a.rootKey =
          SpqrByteVecOwn block ((msgPtr + 0x30#64) + 0#64) dq a.rootKey := by rw [BitVec.add_zero]
      rw [hrt_eq]
      refine Entails.trans (sep_mono_l (vecOwn_open_at (msgPtr + 0x30#64) 0#64 dq a.rootKey)) ?_
      refine exists_elim_sep_l fun cA => exists_elim_sep_l fun fBufA => ?_
      have ho8 : (0#64 : BitVec 64) + 8#64 = 8#64 := rfl
      have ho16 : (0#64 : BitVec 64) + 16#64 = 16#64 := rfl
      rw [ho8, ho16, BitVec.add_zero]
      refine Entails.trans (by sep_perm :
        ((⌜VecHdrFacts (msgPtr + 0x30#64) fBufA cA a.rootKey⌝ ∗
          ptsToU64 (msgPtr + 0x30#64) dq (BitVec.ofNat 64 cA) ∗
          ptsToU64 (msgPtr + 0x30#64 + 8#64) dq fBufA ∗
          ptsToU64 (msgPtr + 0x30#64 + 16#64) dq (BitVec.ofNat 64 a.rootKey.length) ∗
          VecBody block fBufA dq cA a.rootKey) ∗ _) ⊢
        (⌜VecHdrFacts (msgPtr + 0x30#64) fBufA cA a.rootKey⌝ ∗
         (ptsToU64 (msgPtr + 0x30#64) dq (BitVec.ofNat 64 cA) ∗
          ptsToU64 (msgPtr + 0x30#64 + 8#64) dq fBufA ∗
          ptsToU64 (msgPtr + 0x30#64 + 16#64) dq (BitVec.ofNat 64 a.rootKey.length) ∗
          VecBody block fBufA dq cA a.rootKey ∗
          SpqrByteVecOwn block (msgPtr + 0x30#64 + 0x18#64) dq a.macKey ∗
          ⌜msgPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
          SpqrByteVecOwn block msgPtr dq u.dk ∗
          SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
          ptsToU64 (msgPtr + 0x60#64) dq u.epoch ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap curBs))) ?_
      refine pure_elim_sep_l fun hfA => ?_
      prog_enter
      prog_steps_block
      prog_branch_false by
        have := cmn_one_ofNat_eq_zero_false hfA.2.2.1
        exact this
      -- Re-pack ProtoAuthenticatorOwn before calling msgEncAuthenticatorAtom in BLK 5
      refine Entails.trans (by sep_perm :
        _ ⊢ ((ptsToU64 (msgPtr + 0x30#64) dq (BitVec.ofNat 64 cA) ∗
              ptsToU64 (msgPtr + 0x30#64 + 8#64) dq fBufA ∗
              ptsToU64 (msgPtr + 0x30#64 + 16#64) dq (BitVec.ofNat 64 a.rootKey.length) ∗
              VecBody block fBufA dq cA a.rootKey) ∗
             (SpqrByteVecOwn block (msgPtr + 0x30#64 + 0x18#64) dq a.macKey ∗
              ⌜msgPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
              SpqrByteVecOwn block msgPtr dq u.dk ∗
              SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
              ptsToU64 (msgPtr + 0x60#64) dq u.epoch ∗
              SpqrByteVecCapOwn vecPtr bufPtr cap curBs))) ?_
      refine Entails.trans (sep_mono_l (spqrByteVecOwn_pack block (msgPtr + 0x30#64) fBufA dq cA a.rootKey hfA)) ?_
      have hpackA : (SpqrByteVecOwn block (msgPtr + 0x30#64) dq a.rootKey ∗
          SpqrByteVecOwn block (msgPtr + 0x30#64 + 0x18#64) dq a.macKey) ⊢
          ProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq a := by
        unfold ProtoAuthenticatorOwn
        exact pure_intro_sep_l h48 (Entails.refl _)
      refine Entails.trans (by sep_perm :
        _ ⊢ ((SpqrByteVecOwn block (msgPtr + 0x30#64) dq a.rootKey ∗
              SpqrByteVecOwn block (msgPtr + 0x30#64 + 0x18#64) dq a.macKey) ∗
             (⌜msgPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
              SpqrByteVecOwn block msgPtr dq u.dk ∗
              SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
              ptsToU64 (msgPtr + 0x60#64) dq u.epoch ∗
              SpqrByteVecCapOwn vecPtr bufPtr cap curBs))) ?_
      refine Entails.trans (sep_mono_l hpackA) ?_
      -- BLK 5: call sym 2 (msgEncAuthenticatorAtom), then br 6
      prog_enter
      prog_steps_block
      prog_ext_call! (ekExt_auth pl block msgPtr vecPtr bufPtr dq u cap (a, curBs)) => rvA
      prog_term
      refine Entails.trans ?_ (ek_blk6_wp rvA hcap_pos hvf hfit6 hout6)
      unfold OptProtoAuthenticatorOwn
      rw [hauth_eq]; dsimp only []
      sep_perm

public theorem prost_msg_encode_uc_ek_sent_ct1_recv_cap_with_deps_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.EkSentCt1Received) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodeCodeCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenUcEkSentCt1RecvAtom.id) ctx
      (prostEncodedLenSpec msgPtr (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u)
        (V1State.Unchunked.EkSentCt1Received.encodedLen u) 16))
    (hauth : ∀ (a : ProtoAuthenticator) (curBs : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr msgEncAuthenticatorAtom.id) ctx
        (prostMsgEncodeFixedTagCapSpec (msgPtr + 0x30#64) vecPtr bufPtr
          (ProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq a)
          (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) cap curBs 112))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
    AbiCallOk onExit (pl.atomAddr msgEncUcEkSentCt1RecvAtom.id) ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u)
        (encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u) cap bs 176) := by
  have hLinked := ekProg_linked block msgPtr vecPtr bufPtr dq u cap hpl hctx henc_len hauth hmemcpy
  let spec : V4CallSpec SepProp :=
    mkV4GprSpec 0 2 1
      (fun
        | [x0, x1] =>
            ⌜x0 = msgPtr ∧ x1 = vecPtr ∧
              bs.length + (encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u).length ≤ cap⌝ ∗
            UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u ∗
            SpqrByteVecCapOwn vecPtr bufPtr cap bs
        | _ => ⌜False⌝)
      (fun
        | [_, _], [_] =>
            UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u ∗
            SpqrByteVecCapOwn vecPtr bufPtr cap
              (bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u)
        | _, _ => ⌜False⌝)
  have hCallOk := abiCallOk_of_wpProgCall_noTpidr hLinked (sym := ekSelfSym) (ccId := 0)
    (sig := CallSig.c 2 1 176 .sysv) (spec := spec) (tp := 0#64) ccLookup0 (by rfl) (fun args => ?_)
  · refine AbiCallOk.conseq (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) hCallOk
    · dsimp only [prostMsgEncodeFixedTagCapSpec, V4CallSpec.toAbiSpec, spec, mkV4GprSpec,
        aapcs64GprVals, readCallConvArgs]
      simp only [← AtomSep.pure_sepConj_pure]; sep_perm
    · dsimp only [prostMsgEncodeFixedTagCapSpec, V4CallSpec.toAbiSpec, spec, mkV4GprSpec,
        aapcs64GprVals, readCallConvArgs, readCallConvRets]
      exact Entails.refl _
  · dsimp only [spec, mkV4GprSpec]
    refine matchGprList_elim2 (Q := fun a =>
      wpProgCall arm64V4Arch .erased ekProg (ekExt pl block msgPtr vecPtr bufPtr dq u cap) {}
        (fun o _ => onExit o) ekSelfSym 0 a (spec.post a)) fun x0 x1 => ?_
    refine pure_elim_sep_l fun ⟨hx0, hx1, hfit⟩ => ?_
    subst x0; subst x1
    have hmsg_len := encodeMessage_len_eq V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u
    have hkey1 : encodeKey 1#32 .lengthDelimited = [0x0a#8] := by decide
    have hkey1_v : encodeKey 1#32 .varint = [0x08#8] := by decide
    have hmsg_eq : encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u =
        [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.EkSentCt1Received.encodedLen u)) ++
          V1State.Unchunked.EkSentCt1Received.encodeRaw u := by
      unfold encodeMessage; rw [hkey1]; rfl
    have hraw_def : V1State.Unchunked.EkSentCt1Received.encodeRaw u =
        encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
          encodeBytesField 3#32 u.dk ++ encodeBytesField 4#32 u.ct1 := rfl
    have hlen_parts : bs.length + 1 +
        (encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.EkSentCt1Received.encodedLen u))).length +
        (encodeUint64Field 1#32 u.epoch).length +
        (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
        (encodeBytesField 3#32 u.dk).length + (encodeBytesField 4#32 u.ct1).length ≤ cap := by
      rw [hkey1, List.length_singleton] at hmsg_len
      dsimp only [V1State.Unchunked.EkSentCt1Received.encodedLen]
      have hrl : (V1State.Unchunked.EkSentCt1Received.encodeRaw u).length =
          (encodeUint64Field 1#32 u.epoch).length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
            (encodeBytesField 3#32 u.dk).length + (encodeBytesField 4#32 u.ct1).length := by
        rw [hraw_def]; simp only [List.length_append]
      omega
    have hcap_pos : 0 < cap := by omega
    refine Entails.trans (sep_mono_r (vecCap_open hcap_pos)) ?_
    refine Entails.trans (by sep_perm :
      (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u ∗
       (⌜VecCapFacts vecPtr bufPtr cap ∧ bs.length ≤ cap⌝ ∗
        ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo bufPtr .full bs ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length))) ⊢
      (⌜VecCapFacts vecPtr bufPtr cap ∧ bs.length ≤ cap⌝ ∗
       (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u ∗
        ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo bufPtr .full bs ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)))) ?_
    refine pure_elim_sep_l fun ⟨hvf, _⟩ => ?_
    have hlen_lt63 : V1State.Unchunked.EkSentCt1Received.encodedLen u < 2 ^ 63 := by
      rw [hkey1, List.length_singleton] at hmsg_len
      have := hvf.2.1
      dsimp only [V1State.Unchunked.EkSentCt1Received.encodedLen]; omega
    -- Split uninit for 0x0a#8 byte
    rw [uninit_split_at bufPtr bs.length 1 cap (by omega) hvf.2.2.2]
    have hpost_eq : ∀ rets, ekPost block msgPtr vecPtr bufPtr dq u cap bs rets ⊢
        spec.post [.int .w64 msgPtr, .int .w64 vecPtr] rets := by
      intro rets
      rcases rets with _ | ⟨v, _ | _⟩
      · exact AtomSep.false_elim _
      · cases v with
        | int w _ =>
          cases w
          · exact AtomSep.false_elim _
          · exact AtomSep.false_elim _
          · exact AtomSep.false_elim _
          · exact Entails.refl _
        | _ => exact AtomSep.false_elim _
      · simp only [ekPost]; exact AtomSep.false_elim _
    refine Entails.trans ?_ (wpProgCall_mono arm64V4Arch .erased ekProg _ {} (fun o _ => onExit o) hpost_eq)
    refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (P := ekProg)
      (mf := { cc := 0, fn := ekL2, abPred := fun _ => True })
      (MidProg.lookup_add_eq MidProg.empty ekSelfSym _) rfl (by rfl) fun ab _ => ?_
    -- Enter ekProg (ekSelfSym) -> BLK 0
    prog_enter
    prog_steps_block
    prog_branch_false by exact bv64_cap_eq_len_false (by omega) hvf.2.1
    -- BLK 1: store 0x0a#8, call encoded_len, call encode_varint, check epoch == 0
    prog_enter
    prog_steps_block
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full (Val.encodeLE .w8 (.int .w8 0x0a#8)) ∗
            ptsTo (vecPtr + 16#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 bs.length + 1#64))) ∗
            ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
            ptsTo bufPtr .full bs ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ∗
           UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u)) ?_
    refine Entails.trans (sep_mono_l (vecCap_close_byte_v5 bs 0x0a#8 hvf (by omega))) ?_
    prog_ext_call! (ekExt_encLen pl block msgPtr vecPtr bufPtr dq u cap) => rvLen
    -- Pure rvLen = BitVec.ofNat 64 encodedLen
    refine Entails.trans (by sep_perm :
      _ ⊢ (⌜rvLen = BitVec.ofNat 64 (V1State.Unchunked.EkSentCt1Received.encodedLen u)⌝ ∗
           (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u ∗
            SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ [0x0a#8])))) ?_
    refine pure_elim_sep_l fun hrvLen => ?_
    rw [hrvLen]
    have hfit_vi1 : (bs ++ [0x0a#8]).length +
        (encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.EkSentCt1Received.encodedLen u))).length ≤ cap := by
      simp only [List.length_append, List.length_singleton]; omega
    prog_steps_block
    prog_ext_call! (ekExt_varint pl block msgPtr vecPtr bufPtr dq u cap
      (BitVec.ofNat 64 (V1State.Unchunked.EkSentCt1Received.encodedLen u), bs ++ [0x0a#8])) => _rv
    -- Open msg to load epoch at +0x60
    set bs2 := (bs ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.EkSentCt1Received.encodedLen u))
    have hbs2_len : bs2.length = bs.length + 1 + (encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.EkSentCt1Received.encodedLen u))).length := by
      simp only [bs2, List.length_append, List.length_singleton]
    refine Entails.trans (by unfold SpqrByteVecCapOwn; sep_perm :
      _ ⊢ (UnchunkedEkSentCt1ReceivedPBOwn block msgPtr dq u ∗
           SpqrByteVecCapOwn vecPtr bufPtr cap bs2)) ?_
    refine Entails.trans (sep_mono_l ekMsg_open) ?_
    prog_steps_block
    prog_branch
    · -- epoch == 0 -> BLK 4
      rename_i hepoch0
      have hep : u.epoch = 0#64 := by simpa using hepoch0
      have hfit4 : bs2.length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
          (encodeBytesField 3#32 u.dk).length + (encodeBytesField 4#32 u.ct1).length ≤ cap := by
        rw [hep, encodeUint64Field_zero, List.length_nil] at hlen_parts; omega
      have hout4 : bs2 ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
          encodeBytesField 3#32 u.dk ++ encodeBytesField 4#32 u.ct1 =
          bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u := by
        dsimp only [bs2]; rw [hmsg_eq, hraw_def, hep, encodeUint64Field_zero, List.nil_append]
        simp only [List.append_assoc]
      refine Entails.trans (by sep_perm) (ek_blk4_wp hcap_pos hvf hfit4 hout4)
    · -- epoch ≠ 0 -> BLK 2 -> BLK 3 -> BLK 4
      rename_i hepochNe
      have hep : u.epoch ≠ 0#64 := by simpa using hepochNe
      have hep_eq : encodeUint64Field 1#32 u.epoch = [0x08#8] ++ encodeVarint u.epoch := by
        rw [encodeUint64Field_nonzero hep, hkey1_v]
      have hep_len : (encodeUint64Field 1#32 u.epoch).length = 1 + (encodeVarint u.epoch).length := by
        rw [hep_eq, List.length_append, List.length_singleton]
      -- BLK 2
      refine Entails.trans (by sep_perm :
        _ ⊢ (SpqrByteVecCapOwn vecPtr bufPtr cap bs2 ∗
             (⌜msgPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
              SpqrByteVecOwn block msgPtr dq u.dk ∗
              SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
              OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗
              ptsToU64 (msgPtr + 0x60#64) dq u.epoch))) ?_
      refine Entails.trans (sep_mono_l (vecCap_open_split hcap_pos hvf (by omega : bs2.length + 1 ≤ cap))) ?_
      prog_enter
      prog_steps_block
      prog_branch_false by exact bv64_cap_eq_len_false (by omega) hvf.2.1
      -- BLK 3: store 0x08#8, call encode_varint(epoch), br 4
      prog_enter
      prog_steps_block
      refine Entails.trans (by sep_perm :
        _ ⊢ ((ptsTo (bufPtr + BitVec.ofNat 64 bs2.length) .full (Val.encodeLE .w8 (.int .w8 0x08#8)) ∗
              ptsTo (vecPtr + 16#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 bs2.length + 1#64))) ∗
              ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
              ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
              ptsTo bufPtr .full bs2 ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 (bs2.length + 1)) (cap - (bs2.length + 1))) ∗
             (⌜msgPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
              SpqrByteVecOwn block msgPtr dq u.dk ∗
              SpqrByteVecOwn block (msgPtr + 0x18#64) dq u.ct1 ∗
              OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) dq u.auth ∗
              ptsToU64 (msgPtr + 0x60#64) dq u.epoch))) ?_
      refine Entails.trans (sep_mono_l (vecCap_close_byte_v5 bs2 0x08#8 hvf (by omega))) ?_
      have hfit_vi2 : (bs2 ++ [0x08#8]).length + (encodeVarint u.epoch).length ≤ cap := by
        simp only [List.length_append, List.length_singleton]; omega
      prog_ext_call! (ekExt_varint pl block msgPtr vecPtr bufPtr dq u cap (u.epoch, bs2 ++ [0x08#8])) => _rv
      prog_term
      have hfit4 : ((bs2 ++ [0x08#8]) ++ encodeVarint u.epoch).length +
          (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
          (encodeBytesField 3#32 u.dk).length + (encodeBytesField 4#32 u.ct1).length ≤ cap := by
        simp only [List.length_append, List.length_singleton]; omega
      have hout4 : ((bs2 ++ [0x08#8]) ++ encodeVarint u.epoch) ++
          encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
          encodeBytesField 3#32 u.dk ++ encodeBytesField 4#32 u.ct1 =
          bs ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u := by
        dsimp only [bs2]; rw [hmsg_eq, hraw_def, hep_eq]; simp only [List.append_assoc]
      refine Entails.trans (by unfold SpqrByteVecCapOwn; dsimp only []; sep_perm) (ek_blk4_wp hcap_pos hvf hfit4 hout4)

end LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgCBase
