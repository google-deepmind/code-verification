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
public import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoVarint
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase
import GeneratedLean.VDec.SpqrV5EncChainParamsDecomp
import GeneratedLean.VDec.SpqrV5EncAuthDecomp
import GeneratedLean.VDec.SpqrV5EncEpochDirDecomp
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `prost::encoding::message::encode` Leaf A (`LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgA`)

Proves `0-sorry` pre-reserved `AbiCallOk` contracts for `ChainParams::encode`,
`Authenticator::encode`, and `EpochDirection::encode` via **ProofLib V5** (`ProofLib.Arm64.V5`).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgA

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails ptsTo ptsToU32 ptsToU64 ptsToUninit
  emp sepExists_intro pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok)
open CryptoVerification.LibsignalSpqrV1 (ChainParamsPB ProtoAuthenticator AuthenticatorPB
  EpochDirectionPB)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType encodeVarint encodeKey encodeUint32Field
  encodeBytesField encodeMessage)
open CryptoVerification.SpqrV1.ProtoRepr (u32VarintFieldEncodedLen bytesFieldEncodedLen
  chainParamsPBEncodedLen authenticatorPBEncodedLen epochDirectionPBEncodedLen
  u32VarintFieldEncodedLen_le_six chainParamsPBEncodedLen_eq_proto
  authenticatorPBEncodedLen_eq_proto epochDirectionPBEncodedLen_eq_proto)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn ProtoAuthenticatorOwn EpochDirectionPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (msgEncChainParamsAtom
  msgEncAuthenticatorAtom msgEncEpochDirectionAtom msgEncChainParamsOffs msgEncAuthenticatorOffs
  msgEncEpochDirOffs veneersNone veneer_none_of_all ProtoEncodePlacement
  ProtoEncodeCodeCtx SpqrByteVecCapOwn uninit_split_at prostEncodeVarintCapSpec
  prostMsgEncodeChainParamsCapSpec prostMsgEncodeFixedTagCapSpec prostMsgEncodeDynTagCapSpec)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (encodeVarint_len_pos prost_encode_varint_cap_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (hw_u32_field_len_64 bv64_ofNat_add
  hw_bytes_field_len list_nil_of_bv64_len_eq_zero encodeKey_1_varint encodeKey_2_varint
  encodeKey_1_lenDelim encodeKey_2_lenDelim encodeKey_3_lenDelim encodeUint32Field_zero
  encodeUint32Field_ne_zero encodeBytesField_nil bytesField_split ctx_encode_varint
  ctx_msg_enc_cp ctx_msg_enc_auth ctx_msg_enc_dir VecCapFacts VecHdrFacts VecBody
  vecBody_of_pos TwoVecFrame twoVec_pack spqrByteVecCapOwn_close_byte spqrByteVecCapOwn_close_slice)
open GeneratedLean.VDec.SpqrV5EncChainParamsDecomp (spqrEncChainParams_cc spqrEncChainParams_ccTable
  spqrEncChainParams_hints spqrEncChainParams_l1)
open GeneratedLean.VDec.SpqrV5EncAuthDecomp (spqrEncAuth_cc spqrEncAuth_ccTable
  spqrEncAuth_hints spqrEncAuth_l1)
open GeneratedLean.VDec.SpqrV5EncEpochDirDecomp (spqrEncEpochDir_cc spqrEncEpochDir_ccTable
  spqrEncEpochDir_hints spqrEncEpochDir_l1)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open scoped LibsignalBinary.Proofs.Common.FastSep

/-! ## 1. Dead-Block Hints Overrides, Live-Veneer Bridge & Parametric Callees -/

private def markDeadHints (hints : Arm64AtomHints) (dead : List Nat) (liveSyms : List SymId) :
    Arm64AtomHints :=
  { hints with
    blocks := hints.blocks.mapIdx fun i b =>
      if dead.contains i then { b with dead := true } else b
    callees := hints.callees.filter fun c => liveSyms.contains c.sym
    syms := [] }

private def markDeadFn (fn : V4Fn) (dead : List Nat) : V4Fn :=
  { fn with
    blocks := fn.blocks.mapIdx fun i b =>
      if dead.contains i then { b with ops := [], term := .unreachable } else b }

private def cpDeadBlocks : List Nat := [11, 12]
private def authDeadBlocks : List Nat := [15, 16, 17, 18, 19, 20, 21, 22]
private def dirDeadBlocks : List Nat := [19, 20, 21, 22, 23, 24, 25, 26]

private def cpHints : Arm64AtomHints := markDeadHints spqrEncChainParams_hints cpDeadBlocks [0]
private def cpL1 : V4Fn := markDeadFn spqrEncChainParams_l1 cpDeadBlocks

private def authHints : Arm64AtomHints := markDeadHints spqrEncAuth_hints authDeadBlocks [0, 1]
private def authL1 : V4Fn := markDeadFn spqrEncAuth_l1 authDeadBlocks

private def dirHints : Arm64AtomHints := markDeadHints spqrEncEpochDir_hints dirDeadBlocks [0, 1]
private def dirL1 : V4Fn := markDeadFn spqrEncEpochDir_l1 dirDeadBlocks

private theorem cpAtom_noTpidr_fast_ok :
    checkArm64AtomNoTpidrFast msgEncChainParamsAtom spqrEncChainParams_ccTable cpHints cpL1 = true := by
  decide +kernel

private theorem cpAtom_ok :
    checkArm64Atom msgEncChainParamsAtom spqrEncChainParams_ccTable cpHints cpL1 = true :=
  checkArm64Atom_of_noTpidrFast msgEncChainParamsAtom spqrEncChainParams_ccTable cpHints cpL1 cpAtom_noTpidr_fast_ok

private theorem authAtom_noTpidr_fast_ok :
    checkArm64AtomNoTpidrFast msgEncAuthenticatorAtom spqrEncAuth_ccTable authHints authL1 = true := by
  decide +kernel

private theorem authAtom_ok :
    checkArm64Atom msgEncAuthenticatorAtom spqrEncAuth_ccTable authHints authL1 = true :=
  checkArm64Atom_of_noTpidrFast msgEncAuthenticatorAtom spqrEncAuth_ccTable authHints authL1 authAtom_noTpidr_fast_ok

private theorem dirAtom_noTpidr_fast_ok :
    checkArm64AtomNoTpidrFast msgEncEpochDirectionAtom spqrEncEpochDir_ccTable dirHints dirL1 = true := by
  decide +kernel

private theorem dirAtom_ok :
    checkArm64Atom msgEncEpochDirectionAtom spqrEncEpochDir_ccTable dirHints dirL1 = true :=
  checkArm64Atom_of_noTpidrFast msgEncEpochDirectionAtom spqrEncEpochDir_ccTable dirHints dirL1 dirAtom_noTpidr_fast_ok

private theorem cpLiveOffs_ok :
    msgEncChainParamsAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if cpHints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) then
          msgEncChainParamsOffs.contains r.offset
        else true
      else true) = true := by
  decide +kernel

private theorem authLiveOffs_ok :
    msgEncAuthenticatorAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if authHints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) then
          msgEncAuthenticatorOffs.contains r.offset
        else true
      else true) = true := by
  decide +kernel

private theorem dirLiveOffs_ok :
    msgEncEpochDirectionAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if dirHints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) then
          msgEncEpochDirOffs.contains r.offset
        else true
      else true) = true := by
  decide +kernel

private theorem atomLiveVeneersLoaded_of_offs {atom : CodeAtom} {hints : Arm64AtomHints}
    {pl : LinkPlacement} {ctx : SepProp} (offs : List Nat)
    (hven : veneersNone pl atom.id offs = true)
    (hchk : atom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if hints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) then
          offs.contains r.offset
        else true
      else true) = true) :
    ctx ⊢ AtomLiveVeneersLoaded atom hints pl := by
  refine Entails.trans (by sep_cancel : ctx ⊢ emp) (atomLiveVeneersLoaded_of_relocs ?_)
  intro r hmem hkind hlive
  rw [List.all_eq_true] at hchk
  have hr := hchk r hmem
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  simp only [hk, ↓reduceIte] at hr
  rcases hlive with ⟨b, hbmem, hnd, hlo, hhi⟩
  have hany : hints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rw [List.any_eq_true]
    exact ⟨b, hbmem, by simp [hnd, hlo, hhi]⟩
  simp only [hany, ↓reduceIte] at hr
  exact veneer_none_of_all hven (List.contains_iff_mem.mp hr)

private def vecCapOwn (vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) : SepProp :=
  SpqrByteVecCapOwn vecPtr bufPtr cap bs

private theorem vecCapOwn_eq (vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) :
    vecCapOwn vecPtr bufPtr cap bs = SpqrByteVecCapOwn vecPtr bufPtr cap bs := rfl

attribute [local irreducible] vecCapOwn

private def varintPre (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (p : BitVec 64 × List (BitVec 8)) (xs : List (BitVec 64)) : SepProp :=
  ⌜xs = [p.1, vecPtr] ∧ p.2.length + (encodeVarint p.1).length ≤ cap⌝ ∗
  vecCapOwn vecPtr bufPtr cap p.2

private def varintPost (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (p : BitVec 64 × List (BitVec 8)) (_ _ : List (BitVec 64)) : SepProp :=
  vecCapOwn vecPtr bufPtr cap (p.2 ++ encodeVarint p.1)

private def memcpyPre (dq : Dfrac) (srcBs : List (BitVec 8)) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [dst, src, n] =>
      ⌜srcBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst srcBs.length ∗ ptsTo src dq srcBs
  | _ => ⌜False⌝

private def memcpyPost (dq : Dfrac) (srcBs : List (BitVec 8)) (xs rs : List (BitVec 64)) : SepProp :=
  match xs, rs with
  | [dst, src, _], [r0] => ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜r0 = dst⌝
  | _, _ => ⌜False⌝

/-! ## 2. Shared V5 Arithmetic & Frame Helpers -/

private theorem bvClz64_eq_clz (v : BitVec 64) : BitVec.ofNat 64 (bvClz v) = v.clz := by
  have h1 : bvClz v = Arm64.countLeadingZeros v := by
    unfold bvClz Arm64.countLeadingZeros
    have hgo : ∀ k, bvClz.go v k = Arm64.countLeadingZeros.loop v k := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => unfold bvClz.go Arm64.countLeadingZeros.loop; simp [ih]
    exact hgo 64
  rw [h1]; exact ProtoEncodeMsgABase.countLeadingZeros64_bitvec_eq_clz v

private theorem hw_u32_clz {v : BitVec 32} (hne : v ≠ 0#32) :
    (((((v.zeroExtend 64 ||| 1#64).clz ^^^ 63#64) +
       (((v.zeroExtend 64 ||| 1#64).clz ^^^ 63#64) <<< 3) +
       73#64) >>> 6) + 1#64) =
      BitVec.ofNat 64 (u32VarintFieldEncodedLen v) :=
  hw_u32_field_len_64 hne

private theorem hw_u32_or1_clz {v : BitVec 32} (hne : v ≠ 0#32) :
    ((((BitVec.ofNat 64 (bvClz ((v ||| 1#32).zeroExtend 64)) ^^^ 63#64) +
       ((BitVec.ofNat 64 (bvClz ((v ||| 1#32).zeroExtend 64)) ^^^ 63#64) <<< 3) +
       73#64) >>> 6) + 1#64) =
      BitVec.ofNat 64 (u32VarintFieldEncodedLen v) := by
  rw [bvClz64_eq_clz]
  have h1 : (v ||| 1#32).zeroExtend 64 = v.zeroExtend 64 ||| 1#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_ofNat]
    have hv : v.toNat < 2 ^ 32 := v.isLt
    have hor : v.toNat ||| 1 < 2 ^ 32 := Nat.or_lt_two_pow hv (by decide)
    rw [Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32),
        Nat.mod_eq_of_lt (Nat.lt_trans hor (by decide)),
        Nat.mod_eq_of_lt (Nat.lt_trans hv (by decide)),
        Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
  rw [h1]; exact hw_u32_clz hne

private theorem hw_bytes_clz {bs : List (BitVec 8)} (hne : bs ≠ []) (hlt : bs.length < 2 ^ 63) :
    BitVec.ofNat 64 bs.length +
      (((BitVec.ofNat 64 (bvClz (BitVec.ofNat 64 bs.length ||| 1#64)) ^^^ 63#64) +
        ((BitVec.ofNat 64 (bvClz (BitVec.ofNat 64 bs.length ||| 1#64)) ^^^ 63#64) <<< 3) +
        73#64) >>> 6) + 1#64 =
      BitVec.ofNat 64 (bytesFieldEncodedLen bs) := by
  rw [bvClz64_eq_clz]; exact hw_bytes_field_len hne hlt

private theorem hw_u32_add1_clz {v : BitVec 32} {k : Nat} (hne : v ≠ 0#32)
    (hlt : u32VarintFieldEncodedLen v + k < 2 ^ 64) :
    ((((BitVec.ofNat 64 (bvClz ((v ||| 1#32).zeroExtend 64)) ^^^ 63#64) +
       ((BitVec.ofNat 64 (bvClz ((v ||| 1#32).zeroExtend 64)) ^^^ 63#64) <<< 3) +
       73#64) >>> 6) + 1#64) + BitVec.ofNat 64 k =
      BitVec.ofNat 64 (u32VarintFieldEncodedLen v + k) := by
  rw [hw_u32_or1_clz hne, bv64_ofNat_add hlt]

private theorem hw_bytes_add1_clz {bs : List (BitVec 8)} {k : Nat} (hne : bs ≠ [])
    (hlt : bs.length < 2 ^ 63) (hsum : bytesFieldEncodedLen bs + k < 2 ^ 64) :
    (BitVec.ofNat 64 bs.length +
      (((BitVec.ofNat 64 (bvClz (BitVec.ofNat 64 bs.length ||| 1#64)) ^^^ 63#64) +
        ((BitVec.ofNat 64 (bvClz (BitVec.ofNat 64 bs.length ||| 1#64)) ^^^ 63#64) <<< 3) +
        73#64) >>> 6) + 1#64) + BitVec.ofNat 64 k =
      BitVec.ofNat 64 (bytesFieldEncodedLen bs + k) := by
  rw [hw_bytes_clz hne hlt, bv64_ofNat_add hsum]

private theorem tag_wire_eq (tag : BitVec 32) :
    ((2#32 ||| (tag <<< 3)).zeroExtend 64) =
      ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64 := by
  dsimp only [WireType.toU32]; rw [BitVec.or_comm]

private theorem tag_wire_setWidth (tag : BitVec 32) :
    BitVec.setWidth 64 (tag <<< 3) ||| BitVec.setWidth 64 WireType.lengthDelimited.toU32 =
      ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_or]
  have h1 : (tag <<< 3).toNat < 2 ^ 32 := (tag <<< 3).isLt
  have h2 : WireType.lengthDelimited.toU32.toNat < 2 ^ 32 := WireType.lengthDelimited.toU32.isLt
  have hor : (tag <<< 3).toNat ||| WireType.lengthDelimited.toU32.toNat < 2 ^ 32 := Nat.or_lt_two_pow h1 h2
  rw [Nat.mod_eq_of_lt (Nat.lt_trans h1 (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans h2 (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans hor (by decide))]

private theorem encodeMessage_len {α : Type} (f : α → List (BitVec 8)) (tag : BitVec 32) (x : α) :
    (encodeMessage f tag x).length =
      (encodeKey tag .lengthDelimited).length +
        (encodeVarint (BitVec.ofNat 64 (f x).length)).length + (f x).length := by
  unfold encodeMessage; rw [List.length_append, List.length_append]

private theorem vecCap_facts {vecPtr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)} :
    vecCapOwn vecPtr bufPtr cap bs ⊢
      ⌜VecCapFacts vecPtr bufPtr cap ∧ bs.length ≤ cap⌝ ∗
      vecCapOwn vecPtr bufPtr cap bs := by
  unfold vecCapOwn SpqrByteVecCapOwn
  exact AtomSep.pure_sepConj_elim_left fun ⟨hv24, hle, hc63, hbne, hbbd⟩ =>
    pure_sepConj_intro_left ⟨⟨hv24, hc63, hbne, hbbd⟩, hle⟩
      (pure_sepConj_intro_left ⟨hv24, hle, hc63, hbne, hbbd⟩ Entails.rfl)

private theorem vecCap_open {vecPtr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hpos : 0 < cap) :
    vecCapOwn vecPtr bufPtr cap bs ⊢
      ⌜VecCapFacts vecPtr bufPtr cap ∧ bs.length ≤ cap⌝ ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) := by
  have hne : cap ≠ 0 := by omega
  unfold vecCapOwn SpqrByteVecCapOwn
  simp only [hne, ↓reduceIte]
  exact AtomSep.pure_sepConj_elim_left fun ⟨hv24, hle, hc63, hbne, hbbd⟩ =>
    pure_sepConj_intro_left ⟨⟨hv24, hc63, hbne, hbbd⟩, hle⟩ (by sep_perm)

private theorem vecCap_close_byte {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (curBs : List (BitVec 8)) (b : BitVec 8)
    (hvf : VecCapFacts vecPtr bufPtr cap) (hle : curBs.length + 1 ≤ cap) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 curBs.length + 1#64) ∗
      ptsTo bufPtr .full curBs ∗
      ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full [b] ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + 1)) (cap - (curBs.length + 1))) ⊢
    vecCapOwn vecPtr bufPtr cap (curBs ++ [b]) := by
  rw [vecCapOwn_eq]; exact spqrByteVecCapOwn_close_byte curBs b hvf hle

private theorem vecCap_close_slice {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (curBs fbs : List (BitVec 8)) (hpos : 0 < cap)
    (hvf : VecCapFacts vecPtr bufPtr cap) (hle : curBs.length + fbs.length ≤ cap) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 curBs.length + BitVec.ofNat 64 fbs.length) ∗
      ptsTo bufPtr .full curBs ∗
      ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full fbs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + fbs.length)) (cap - (curBs.length + fbs.length))) ⊢
    vecCapOwn vecPtr bufPtr cap (curBs ++ fbs) := by
  rw [vecCapOwn_eq]; exact spqrByteVecCapOwn_close_slice curBs fbs hpos hvf hle

private def vecBodyOwn (block : BitVec 64 → Nat → SepProp)
    (bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8)) : SepProp :=
  VecBody block bufPtr dq cap bs

private def vecBodyRest (block : BitVec 64 → Nat → SepProp)
    (bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8)) : SepProp :=
  if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
  else emp

private theorem vecBodyOwn_eq (block : BitVec 64 → Nat → SepProp)
    (bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8)) :
    vecBodyOwn block bufPtr dq cap bs = VecBody block bufPtr dq cap bs := rfl

private theorem vecBodyOwn_of_pos (block : BitVec 64 → Nat → SepProp)
    (bPtr : BitVec 64) (dq : Dfrac) (c : Nat) (fbs : List (BitVec 8))
    (hpos : 0 < fbs.length) (hle : fbs.length ≤ c) :
    vecBodyOwn block bPtr dq c fbs = (ptsTo bPtr dq fbs ∗ vecBodyRest block bPtr dq c fbs) :=
  vecBody_of_pos block bPtr dq c fbs hpos hle

attribute [local irreducible] vecBodyOwn vecBodyRest

private def twoVecPts (block : BitVec 64 → Nat → SepProp)
    (msgPtr bufPtr1 bufPtr2 : BitVec 64) (dq : Dfrac)
    (cap1 cap2 : Nat) (v1 v2 : List (BitVec 8)) : SepProp :=
  ptsToU64 msgPtr dq (BitVec.ofNat 64 cap1) ∗
  ptsToU64 (msgPtr + 8#64) dq bufPtr1 ∗
  ptsToU64 (msgPtr + 16#64) dq (BitVec.ofNat 64 v1.length) ∗
  vecBodyOwn block bufPtr1 dq cap1 v1 ∗
  ptsToU64 (msgPtr + 24#64) dq (BitVec.ofNat 64 cap2) ∗
  ptsToU64 (msgPtr + 32#64) dq bufPtr2 ∗
  ptsToU64 (msgPtr + 40#64) dq (BitVec.ofNat 64 v2.length) ∗
  vecBodyOwn block bufPtr2 dq cap2 v2

private theorem twoVecPts_eq (block : BitVec 64 → Nat → SepProp)
    (msgPtr bufPtr1 bufPtr2 : BitVec 64) (dq : Dfrac)
    (cap1 cap2 : Nat) (v1 v2 : List (BitVec 8)) :
    twoVecPts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 v1 v2 =
      TwoVecFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 v1 v2 := by
  dsimp only [twoVecPts, TwoVecFrame]; rw [vecBodyOwn_eq, vecBodyOwn_eq]

private theorem twoVec_open (block : BitVec 64 → Nat → SepProp) (msgPtr : BitVec 64)
    (dq : Dfrac) (v1 v2 : List (BitVec 8)) :
    (SpqrByteVecOwn block msgPtr dq v1 ∗ SpqrByteVecOwn block (msgPtr + 24#64) dq v2) ⊢
      ∃ₛ cap1 : Nat, ∃ₛ bufPtr1 : BitVec 64, ∃ₛ cap2 : Nat, ∃ₛ bufPtr2 : BitVec 64,
        ⌜VecHdrFacts msgPtr bufPtr1 cap1 v1 ∧ VecHdrFacts (msgPtr + 24#64) bufPtr2 cap2 v2⌝ ∗
        twoVecPts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 v1 v2 := by
  unfold SpqrByteVecOwn
  rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun c1 => ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun b1 => ?_
  rw [AtomSep.sepExists_sepConj_right]
  refine AtomSep.sepExists_elim fun c2 => ?_
  rw [AtomSep.sepExists_sepConj_right]
  refine AtomSep.sepExists_elim fun b2 => ?_
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun hp1 => ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ⌜VecHdrFacts (msgPtr + 24#64) b2 c2 v2⌝ ∗
        (ptsToU64 msgPtr dq (BitVec.ofNat 64 c1) ∗ ptsToU64 (msgPtr + 8#64) dq b1 ∗
         ptsToU64 (msgPtr + 16#64) dq (BitVec.ofNat 64 v1.length) ∗ VecBody block b1 dq c1 v1 ∗
         ptsToU64 (msgPtr + 24#64) dq (BitVec.ofNat 64 c2) ∗ ptsToU64 (msgPtr + 24#64 + 8#64) dq b2 ∗
         ptsToU64 (msgPtr + 24#64 + 16#64) dq (BitVec.ofNat 64 v2.length) ∗ VecBody block b2 dq c2 v2)) ?_
  refine AtomSep.pure_sepConj_elim_left fun hp2 => ?_
  have hoff32 : msgPtr + 24#64 + 8#64 = msgPtr + 32#64 := BitVec.add_assoc msgPtr 24#64 8#64
  have hoff40 : msgPtr + 24#64 + 16#64 = msgPtr + 40#64 := BitVec.add_assoc msgPtr 24#64 16#64
  rw [hoff32, hoff40]
  refine Entails.trans ?_ (sepExists_intro _ c1)
  refine Entails.trans ?_ (sepExists_intro _ b1)
  refine Entails.trans ?_ (sepExists_intro _ c2)
  refine Entails.trans ?_ (sepExists_intro _ b2)
  refine pure_sepConj_intro_left ⟨hp1, hp2⟩ ?_
  dsimp only [twoVecPts]; rw [vecBodyOwn_eq, vecBodyOwn_eq]; sep_perm

private def dirFramePts (block : BitVec 64 → Nat → SepProp)
    (msgPtr bufPtr1 bufPtr2 : BitVec 64) (dq : Dfrac) (cap1 cap2 : Nat)
    (ed : EpochDirectionPB) (pad : List (BitVec 8)) : SepProp :=
  twoVecPts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed.next ed.prev ∗
  ptsToU32 (msgPtr + 48#64) dq ed.ctr ∗
  ptsTo (msgPtr + 52#64) dq pad

private theorem dirFramePts_pack (block : BitVec 64 → Nat → SepProp)
    (msgPtr bufPtr1 bufPtr2 : BitVec 64) (dq : Dfrac) (cap1 cap2 : Nat)
    (ed : EpochDirectionPB) (pad : List (BitVec 8))
    (hpad : msgPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad.length = 4)
    (hp1 : VecHdrFacts msgPtr bufPtr1 cap1 ed.next)
    (hp2 : VecHdrFacts (msgPtr + 24#64) bufPtr2 cap2 ed.prev) :
    dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ⊢
      EpochDirectionPBOwn block msgPtr dq ed := by
  dsimp only [dirFramePts, EpochDirectionPBOwn]
  rw [twoVecPts_eq]
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left hpad ?_
  exact Entails.trans
    (AtomSep.sepConj_mono_left _ (twoVec_pack block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed.next ed.prev hp1 hp2))
    (by sep_perm)

private theorem pure_sepConj_elim_right {P : Prop} {A B C : SepProp}
    (h : P → (A ∗ B) ⊢ C) : (A ∗ (⌜P⌝ ∗ B)) ⊢ C :=
  Entails.trans (by sep_perm : (A ∗ (⌜P⌝ ∗ B)) ⊢ (⌜P⌝ ∗ (A ∗ B)))
    (AtomSep.pure_sepConj_elim_left h)

private theorem pure_sepConj_elim_left_assoc {P : Prop} {A B C : SepProp}
    (h : P → (A ∗ B) ⊢ C) : ((⌜P⌝ ∗ A) ∗ B) ⊢ C := by
  rw [AtomSep.sepConj_assoc]
  exact AtomSep.pure_sepConj_elim_left h

private theorem bv64_eq_false_of_lt {cap n : Nat} (hlt : n < cap) (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap - BitVec.ofNat 64 n == 0#64) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  have h' := congrArg (· + BitVec.ofNat 64 n) h
  rw [BitVec.sub_add_cancel, BitVec.zero_add] at h'
  have := congrArg BitVec.toNat h'
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

private theorem bv64_rem_ult_false {cap used n : Nat} (hle : used + n ≤ cap) (hcap : cap < 2 ^ 63) :
    ((BitVec.ofNat 64 cap - BitVec.ofNat 64 used).ule (BitVec.ofNat 64 n) &&
      !(BitVec.ofNat 64 n - (BitVec.ofNat 64 cap - BitVec.ofNat 64 used) == 0#64)) = false := by
  have hsub : BitVec.ofNat 64 cap - BitVec.ofNat 64 used = BitVec.ofNat 64 (cap - used) :=
    ProofLib.Core.V5.bv64_sub_ofNat (by omega)
  rw [hsub]
  by_cases heq : cap - used = n
  · rw [heq, BitVec.sub_self]; simp
  · have hlt : n < cap - used := by omega
    have hule : (BitVec.ofNat 64 (cap - used)).ule (BitVec.ofNat 64 n) = false := by
      rw [BitVec.ule, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_false (by omega)
    rw [hule, Bool.false_and]

private theorem evalOvfPred_addU_false {a b : Nat} (hsum : a + b < 2 ^ 64) :
    evalOvfPred .addU .w64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
  unfold evalOvfPred
  simp only [W.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
  exact decide_eq_false (by omega)

private theorem evalOvfPred_zero_addU_not_true (a : BitVec 64) :
    (!evalOvfPred .addU .w64 0#64 a) = true := by
  unfold evalOvfPred
  simp only [W.bits, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, Bool.not_eq_true']
  exact decide_eq_false (Nat.not_le.mpr a.isLt)

private theorem mkExtSound_varint_memcpy {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {symAddr : SymId → BitVec 64} {stackOf : SymId → Nat}
    (vecPtr bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat)
    (hcc1 : ccTable.lookup 1 = some (aapcs64CallConv 2 1 0 0 false))
    (hcc2 : ccTable.lookup 2 = some (aapcs64CallConv 3 1 0 0 false))
    (haddr0 : symAddr 0 = pl.atomAddr ProtoVarintBase.encodeVarintAtom.id)
    (haddr1 : symAddr 1 = pl.symAddr "memcpy")
    (hstk0 : 48 ≤ stackOf 0)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hvarint : ctx ⊢ CodeAtomLoaded ProtoVarintBase.encodeVarintAtom pl)
    (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl) :
    Arm64ExtSound onExit ctx
      (((Arm64EnvCtx.empty symAddr ccTable).withCallFam 0 1
        (fun q : BitVec 64 × List (BitVec 8) =>
          mkV4GprSpec 1 2 1 (varintPre vecPtr bufPtr cap q) (varintPost vecPtr bufPtr cap q))).withCallFam 1 2
        (fun srcBs : List (BitVec 8) =>
          mkV4GprSpec 2 3 1 (memcpyPre dq srcBs) (memcpyPost dq srcBs)))
      stackOf .sysv := by
  have hExt0 : Arm64ExtSound onExit ctx
      ((Arm64EnvCtx.empty symAddr ccTable).withCallFam 0 1
        (fun q : BitVec 64 × List (BitVec 8) =>
          mkV4GprSpec 1 2 1 (varintPre vecPtr bufPtr cap q) (varintPost vecPtr bufPtr cap q)))
      stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun q : BitVec 64 × List (BitVec 8) => prostEncodeVarintCapSpec q.1 vecPtr bufPtr cap q.2)
      (arm64ExtSound_empty symAddr ccTable stackOf)
      hcc1 (fun _ => hstk0)
      (fun q rb => by
        dsimp only [varintPre, prostEncodeVarintCapSpec, aapcs64GprVals]
        rw [vecCapOwn_eq]
        exact AtomSep.pure_sepConj_elim_left fun ⟨hxs, hfit⟩ => by
          simp only [List.cons.injEq, and_true] at hxs
          exact pure_sepConj_intro_left ⟨hxs.1, hxs.2, hfit⟩ Entails.rfl)
      (fun q _ _ => by dsimp only [varintPost, prostEncodeVarintCapSpec]; rw [vecCapOwn_eq]; exact Entails.rfl)
      (fun q => by
        dsimp only [Arm64EnvCtx.empty]; rw [haddr0]
        exact prost_encode_varint_cap_atom_ok q.1 vecPtr bufPtr cap q.2 hvarint)
  exact arm64ExtSound_withCallFam_abiCallOk_gpr
    (abiSpec := fun srcBs => memcpyUninitSpec dq srcBs) hExt0
    hcc2 (fun _ => Nat.zero_le _)
    (fun srcBs rb => by
      simp only [aapcs64GprVals]
      dsimp only [memcpyPre, memcpyUninitSpec]
      exact AtomSep.pure_sepConj_elim_left fun ⟨hlen, hd, hs⟩ => by
        rw [hlen]; exact pure_sepConj_intro_left ⟨rfl, hd, hs⟩ Entails.rfl)
    (fun srcBs rb rb' => by
      dsimp only [memcpyPost, memcpyUninitSpec, aapcs64GprVals]
      exact Entails.rfl)
    (fun srcBs => by
      dsimp only [Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty]; rw [haddr1]
      exact AtomSep.AbiCallOk.mono_ctx hmemcpy (memcpy_uninit_sym_ok dq srcBs hsym_memcpy))

/-! ## 3. Public Pre-Reserved `AbiCallOk` Contracts -/

/-- Pre-reserved `prost::encoding::message::encode<ChainParams, Vec<u8>>`. -/
public theorem prost_msg_encode_chain_params_cap_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (tag : BitVec 32) (p : ChainParamsPB) (vecPtr bufPtr : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr msgEncChainParamsAtom.id) ctx
      (prostMsgEncodeChainParamsCapSpec tag p vecPtr bufPtr cap bs) := by
  have hcode := ctx_msg_enc_cp hctx
  have hvarint := ctx_encode_varint hctx
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.atomAddr ProtoVarintBase.encodeVarintAtom.id
    else if s == 10 then pl.atomAddr msgEncChainParamsAtom.id
    else 0#64
  let stackOf : SymId → Nat := fun s =>
    if s == 0 then 48 else if s == 10 then 96 else 0
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr spqrEncChainParams_ccTable).withCallFam 0 1
      (fun q : BitVec 64 × List (BitVec 8) =>
        mkV4GprSpec 1 2 1 (varintPre vecPtr bufPtr cap q) (varintPost vecPtr bufPtr cap q))
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (arm64ExtSound_empty symAddr spqrEncChainParams_ccTable stackOf)
      rfl (fun _ => Nat.le_refl 48)
      (fun q rb => by
        dsimp only [varintPre, prostEncodeVarintCapSpec, aapcs64GprVals]
        rw [vecCapOwn_eq]
        exact AtomSep.pure_sepConj_elim_left fun ⟨hxs, hfit⟩ => by
          simp only [List.cons.injEq, and_true] at hxs
          exact pure_sepConj_intro_left ⟨hxs.1, hxs.2, hfit⟩ Entails.rfl)
      (fun q _ _ => by dsimp only [varintPost, prostEncodeVarintCapSpec]; rw [vecCapOwn_eq]; exact Entails.rfl)
      (fun q => prost_encode_varint_cap_atom_ok q.1 vecPtr bufPtr cap q.2 hvarint)
  let P : MidProg := MidProg.add MidProg.empty 10
    { fn := cpL1, cc := 0, abPred := FrameChunksAbLayout cpHints.frameSize cpHints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    (arm64ProgLinked_empty hExtSound).add rfl fun envCtx _ _ _ hEnvCalls =>
      arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit msgEncChainParamsAtom pl ctx
        spqrEncChainParams_ccTable spqrEncChainParams_cc cpHints cpL1 envCtx 48
        (fun d => stackOf d.sym) rfl (fun _ h => h) (by decide +kernel) hcode
        (atomLiveVeneersLoaded_of_offs msgEncChainParamsOffs hpl.ven_msg_enc_cp cpLiveOffs_ok)
        cpAtom_ok
        (by intro d hd; simp [cpHints, markDeadHints, spqrEncChainParams_hints] at hd; rcases hd with rfl; decide)
        (fun desc calleeCc sig spec hd hcc hsig hcall => by
          simp [cpHints, markDeadHints, spqrEncChainParams_hints] at hd
          rcases hd with rfl
          refine ⟨rfl, ?_⟩
          rw [LinkPlacement.resolveTarget_atom_zero]
          exact hEnvCalls 0 1 calleeCc sig spec hcc hsig hcall)
  let outFull := bs ++ encodeMessage ChainParamsPB.encodeRaw tag p
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0, x1, x2, x3] =>
        ⌜x0.truncate 32 = tag ∧ x1.truncate 32 = p.maxJump ∧
          x2.truncate 32 = p.maxOooKeys ∧ x3 = vecPtr ∧
          1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧
          bs.length + (encodeMessage ChainParamsPB.encodeRaw tag p).length ≤ cap⌝ ∗
        vecCapOwn vecPtr bufPtr cap bs
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ =>
    vecCapOwn vecPtr bufPtr cap outFull
  refine abiCallOk_of_wpProgCall_gpr (sym := 10) (ccId := 0) (nArgs := 4) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl 96) preFn postFn
    (fun rb => by dsimp only [prostMsgEncodeChainParamsCapSpec, preFn, aapcs64GprVals]; rw [vecCapOwn_eq]; exact Entails.rfl)
    (fun _ _ => by dsimp only [prostMsgEncodeChainParamsCapSpec, postFn, outFull]; rw [vecCapOwn_eq]; exact Entails.rfl)
    (fun xs hLen => ?_)
  match xs with
  | [x0, x1, x2, x3] =>
    dsimp only [preFn, postFn]
    refine Entails.trans (AtomSep.sepConj_elim_right ctx _) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, _, _, hfit⟩ => ?_
    subst x3
    refine Entails.trans vecCap_facts (AtomSep.pure_sepConj_elim_left fun ⟨hvf, hle0⟩ => ?_)
    have ⟨_, hc63, _, hbbd⟩ := hvf
    have hmsg_len := encodeMessage_len ChainParamsPB.encodeRaw tag p
    have hraw_len_eq : (ChainParamsPB.encodeRaw p).length = chainParamsPBEncodedLen p :=
      chainParamsPBEncodedLen_eq_proto p
    have hul_j := u32VarintFieldEncodedLen_le_six p.maxJump
    have hul_o := u32VarintFieldEncodedLen_le_six p.maxOooKeys
    let bs1 := bs ++ encodeKey tag .lengthDelimited
    let bs2 := bs1 ++ encodeVarint (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length)
    have hout2 : bs2 ++ ChainParamsPB.encodeRaw p = outFull := by
      dsimp only [bs2, bs1, outFull, encodeMessage]; simp only [List.append_assoc]
    have hfit_raw : bs2.length + (ChainParamsPB.encodeRaw p).length ≤ cap := by
      dsimp only [bs2, bs1]; rw [List.length_append, List.length_append]; rw [hmsg_len] at hfit; omega
    have hvi : ∀ val cur, ext.calls 0 1
        (mkV4GprSpec 1 2 1 (varintPre vecPtr bufPtr cap (val, cur))
          (varintPost vecPtr bufPtr cap (val, cur))) :=
      fun val cur => Arm64EnvCtx.withCallFam_self _ 0 1 _ (val, cur)
    prog_inline; intro ab _
    let post : List Val → SepProp := fun rets =>
      matchGprList 1 rets fun _ => vecCapOwn vecPtr bufPtr cap outFull
    let wpBlk := wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 } cpL1 ab post post (fun o _ => onExit o)
    have hRet : ∀ (rv : BitVec 64) (curBs : List (BitVec 8)), curBs = outFull →
        vecCapOwn vecPtr bufPtr cap curBs ⊢ wpBlk 10 [.int .w64 rv] := by
      intro rv curBs hEq; subst hEq
      prog_enter; prog_steps_block
      exact Entails.rfl
    have hB4 : ∀ (curBs : List (BitVec 8)), p.maxOooKeys ≠ 0#32 →
        curBs.length + (encodeUint32Field 2#32 p.maxOooKeys).length ≤ cap →
        curBs ++ encodeUint32Field 2#32 p.maxOooKeys = outFull →
        vecCapOwn vecPtr bufPtr cap curBs ⊢
          wpBlk 4 [.int .w64 vecPtr, .int .w64 (p.maxOooKeys.zeroExtend 64)] := by
      intro curBs hooo_ne hfit_o hout_o
      have henc_o : encodeUint32Field 2#32 p.maxOooKeys =
          [0x10#8] ++ encodeVarint (p.maxOooKeys.zeroExtend 64) := by
        rw [encodeUint32Field_ne_zero 2#32 p.maxOooKeys hooo_ne, encodeKey_2_varint]
      have hvpos := encodeVarint_len_pos (p.maxOooKeys.zeroExtend 64)
      have hfit_1 : curBs.length + 1 + (encodeVarint (p.maxOooKeys.zeroExtend 64)).length ≤ cap := by
        rw [henc_o, List.length_append, List.length_singleton] at hfit_o; omega
      have hout' : (curBs ++ [0x10#8]) ++ encodeVarint (p.maxOooKeys.zeroExtend 64) = outFull := by
        rw [List.append_assoc, ← henc_o]; exact hout_o
      refine Entails.trans (vecCap_open (by omega)) (AtomSep.pure_sepConj_elim_left fun _ => ?_)
      rw [uninit_split_at bufPtr curBs.length 1 cap (by omega) hbbd]
      prog_enter; prog_steps_block
      prog_branch_false by exact bv64_eq_false_of_lt (by omega) hc63
      prog_enter; prog_steps_block
      have hclose := vecCap_close_byte curBs 0x10#8 hvf (by omega)
      refine Entails.trans (by sep_rw [hclose]; sep_perm : _ ⊢ vecCapOwn vecPtr bufPtr cap (curBs ++ [0x10#8])) ?_
      refine wpProgTerm_tailCall_ext_gpr1 (xs := [p.maxOooKeys.zeroExtend 64, vecPtr]) (F := emp)
        rfl (hvi (p.maxOooKeys.zeroExtend 64) (curBs ++ [0x10#8]))
        (by simp) rfl
        (by
          dsimp only [varintPre]
          rw [AtomSep.sepConj_emp]
          exact pure_sepConj_intro_left ⟨rfl, by rw [List.length_append, List.length_singleton]; omega⟩ Entails.rfl)
        (fun rv => by
          dsimp only [varintPost, post, matchGprList]
          rw [hout', AtomSep.sepConj_emp]; exact Entails.rfl)
    have hB3 : ∀ (rv : BitVec 64), p.maxJump = 0#32 →
        vecCapOwn vecPtr bufPtr cap bs2 ⊢
          wpBlk 3 [.int .w64 rv, .int .w64 vecPtr, .int .w64 (p.maxOooKeys.zeroExtend 64)] := by
      intro rv hj0
      have hraw_j0 : ChainParamsPB.encodeRaw p = encodeUint32Field 2#32 p.maxOooKeys := by
        unfold ChainParamsPB.encodeRaw; rw [hj0, encodeUint32Field_zero, List.nil_append]
      prog_enter; prog_steps_block
      wp_erased_split hooo
      · have hooo0 : p.maxOooKeys = 0#32 := beq_iff_eq.mp hooo
        rw [hraw_j0, hooo0, encodeUint32Field_zero, List.append_nil] at hout2
        exact hRet rv bs2 hout2
      · have hooo_ne : p.maxOooKeys ≠ 0#32 := by simpa using hooo
        exact hB4 bs2 hooo_ne (by rw [← hraw_j0]; exact hfit_raw) (by rw [← hraw_j0]; exact hout2)
    have hB8 : p.maxJump ≠ 0#32 →
        vecCapOwn vecPtr bufPtr cap bs2 ⊢
          wpBlk 8 [.int .w64 vecPtr, .int .w64 (p.maxOooKeys.zeroExtend 64), .int .w64 (p.maxJump.zeroExtend 64)] := by
      intro hj_ne
      have henc_j : encodeUint32Field 1#32 p.maxJump =
          [0x08#8] ++ encodeVarint (p.maxJump.zeroExtend 64) := by
        rw [encodeUint32Field_ne_zero 1#32 p.maxJump hj_ne, encodeKey_1_varint]
      have hraw_eq : ChainParamsPB.encodeRaw p =
          ([0x08#8] ++ encodeVarint (p.maxJump.zeroExtend 64)) ++ encodeUint32Field 2#32 p.maxOooKeys := by
        unfold ChainParamsPB.encodeRaw; rw [henc_j]
      have hvpos := encodeVarint_len_pos (p.maxJump.zeroExtend 64)
      have hfit_j : bs2.length + 1 + (encodeVarint (p.maxJump.zeroExtend 64)).length +
          (encodeUint32Field 2#32 p.maxOooKeys).length ≤ cap := by
        rw [hraw_eq] at hfit_raw; simp only [List.length_append, List.length_singleton] at hfit_raw; omega
      refine Entails.trans (vecCap_open (by omega)) (AtomSep.pure_sepConj_elim_left fun _ => ?_)
      rw [uninit_split_at bufPtr bs2.length 1 cap (by omega) hbbd]
      prog_enter; prog_steps_block
      prog_branch_false by exact bv64_eq_false_of_lt (by omega) hc63
      prog_enter; prog_steps_block
      have hclose := vecCap_close_byte bs2 0x08#8 hvf (by omega)
      refine Entails.trans (by sep_rw [hclose]; sep_perm : _ ⊢ vecCapOwn vecPtr bufPtr cap (bs2 ++ [0x08#8])) ?_
      prog_ext_call! (hvi (p.maxJump.zeroExtend 64) (bs2 ++ [0x08#8])) => rv
      · refine ⟨by simp, by dsimp only; rw [List.length_append, List.length_singleton]; omega⟩
      rw [AtomSep.sepConj_emp]
      prog_steps_block
      let bsAfterJ := (bs2 ++ [0x08#8]) ++ encodeVarint (p.maxJump.zeroExtend 64)
      have hout_after : bsAfterJ ++ encodeUint32Field 2#32 p.maxOooKeys = outFull := by
        dsimp only [bsAfterJ]
        rw [List.append_assoc, List.append_assoc, ← List.append_assoc [0x08#8], ← hraw_eq, hout2]
      wp_erased_split hooo
      · have hooo_ne : p.maxOooKeys ≠ 0#32 := by simpa using hooo
        exact hB4 bsAfterJ hooo_ne
          (by dsimp only [bsAfterJ]; simp only [List.length_append, List.length_singleton]; omega) hout_after
      · have hooo0 : p.maxOooKeys = 0#32 := by simpa using hooo
        rw [hooo0, encodeUint32Field_zero, List.append_nil] at hout_after
        exact hRet rv bsAfterJ hout_after
    prog_enter; prog_steps_block
    have htag : ((2#32 ||| (BitVec.truncate 32 x0 <<< 3)).zeroExtend 64) =
        ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64 := by
      rw [hx0]; exact tag_wire_eq tag
    prog_ext_call! (hvi (((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64) bs) => rv0
    · refine ⟨by simp [htag], ?_⟩
      dsimp only
      have hklen : (encodeKey tag .lengthDelimited).length =
          (encodeVarint (((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64)).length := by
        unfold encodeKey; rfl
      omega
    rw [AtomSep.sepConj_emp]
    have hbs1_eq : bs ++ encodeVarint (((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64) = bs1 := by
      dsimp only [bs1, encodeKey]
    rw [hbs1_eq]
    prog_steps_block
    wp_erased_split hj
    · have hj0 : p.maxJump = 0#32 := by simpa [hx1] using hj
      prog_enter; prog_steps_block
      wp_erased_split ho
      · have ho_ne : p.maxOooKeys ≠ 0#32 := by simpa [hx2] using ho
        prog_enter; prog_steps_block
        have hlen_eq :
            ((((BitVec.ofNat 64 (bvClz ((p.maxOooKeys ||| 1#32).zeroExtend 64)) ^^^ 63#64) +
              ((BitVec.ofNat 64 (bvClz ((p.maxOooKeys ||| 1#32).zeroExtend 64)) ^^^ 63#64) <<< 3) +
              73#64) >>> 6) + 1#64) = BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length := by
          rw [hw_u32_or1_clz ho_ne, hraw_len_eq]
          unfold chainParamsPBEncodedLen; simp [hj0, u32VarintFieldEncodedLen]
        prog_ext_call! (hvi (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length) bs1) => rv2
        · refine ⟨by simp only [hx2, hlen_eq], by dsimp only [bs1]; rw [List.length_append]; omega⟩
        rw [AtomSep.sepConj_emp]
        prog_steps_block
        prog_branch_false by simp [hx1, hj0]
        rw [hx2]; exact hB3 rv2 hj0
      · have ho0 : p.maxOooKeys = 0#32 := by simpa [hx2] using ho
        prog_enter; prog_steps_block
        have hlen_eq : (0#64 : BitVec 64) = BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length := by
          rw [hraw_len_eq]; unfold chainParamsPBEncodedLen; simp [hj0, ho0, u32VarintFieldEncodedLen]
        prog_ext_call! (hvi (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length) bs1) => rv2
        · refine ⟨by simp only [hlen_eq], by dsimp only [bs1]; rw [List.length_append]; omega⟩
        rw [AtomSep.sepConj_emp]
        prog_steps_block
        prog_branch_true by simp [hx1, hj0]
        rw [hx2]; exact hB3 rv2 hj0
    · have hj_ne : p.maxJump ≠ 0#32 := by simpa [hx1] using hj
      prog_enter; prog_steps_block
      wp_erased_split ho
      · have ho0 : p.maxOooKeys = 0#32 := by simpa [hx2] using ho
        prog_enter; prog_steps_block
        have hlen_eq :
            ((((BitVec.ofNat 64 (bvClz ((p.maxJump ||| 1#32).zeroExtend 64)) ^^^ 63#64) +
              ((BitVec.ofNat 64 (bvClz ((p.maxJump ||| 1#32).zeroExtend 64)) ^^^ 63#64) <<< 3) +
              73#64) >>> 6) + 1#64) = BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length := by
          rw [hw_u32_or1_clz hj_ne, hraw_len_eq]
          unfold chainParamsPBEncodedLen; simp [ho0, u32VarintFieldEncodedLen]
        prog_ext_call! (hvi (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length) bs1) => rv2
        · refine ⟨by simp only [hx1, hlen_eq], by dsimp only [bs1]; rw [List.length_append]; omega⟩
        rw [AtomSep.sepConj_emp]
        prog_steps_block
        prog_branch_false by simp [hx1, hj_ne]
        rw [hx1, hx2]; exact hB8 hj_ne
      · have ho_ne : p.maxOooKeys ≠ 0#32 := by simpa [hx2] using ho
        prog_enter; prog_steps_block
        have hlen_eq :
            ((((BitVec.ofNat 64 (bvClz ((p.maxOooKeys ||| 1#32).zeroExtend 64)) ^^^ 63#64) +
              ((BitVec.ofNat 64 (bvClz ((p.maxOooKeys ||| 1#32).zeroExtend 64)) ^^^ 63#64) <<< 3) +
              73#64) >>> 6) + 1#64) +
             ((((BitVec.ofNat 64 (bvClz ((p.maxJump ||| 1#32).zeroExtend 64)) ^^^ 63#64) +
              ((BitVec.ofNat 64 (bvClz ((p.maxJump ||| 1#32).zeroExtend 64)) ^^^ 63#64) <<< 3) +
              73#64) >>> 6) + 1#64) = BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length := by
          rw [hw_u32_or1_clz hj_ne, hw_u32_add1_clz ho_ne (by omega), hraw_len_eq]
          unfold chainParamsPBEncodedLen; rw [Nat.add_comm]
        prog_ext_call! (hvi (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length) bs1) => rv2
        · refine ⟨by simp only [hx1, hx2, hlen_eq], by dsimp only [bs1]; rw [List.length_append]; omega⟩
        rw [AtomSep.sepConj_emp]
        prog_steps_block
        prog_branch_true by simp [hx1, hj_ne]
        rw [hx1, hx2]; exact hB8 hj_ne
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hLen

/-- Pre-reserved `prost::encoding::message::encode<Authenticator, Vec<u8>>` (hardcoded tag `2`). -/
public theorem prost_msg_encode_authenticator_cap_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (a : AuthenticatorPB) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl) :
    AbiCallOk onExit (pl.atomAddr msgEncAuthenticatorAtom.id) ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (ProtoAuthenticatorOwn block msgPtr dq a)
        (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) cap bs 112) := by
  have hcode := ctx_msg_enc_auth hctx
  have hvarint := ctx_encode_varint hctx
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.atomAddr ProtoVarintBase.encodeVarintAtom.id
    else if s == 1 then pl.symAddr "memcpy"
    else if s == 10 then pl.atomAddr msgEncAuthenticatorAtom.id
    else 0#64
  let stackOf : SymId → Nat := fun s =>
    if s == 0 then 48 else if s == 1 then 0 else if s == 10 then 112 else 0
  let ext : Arm64EnvCtx :=
    ((Arm64EnvCtx.empty symAddr spqrEncAuth_ccTable).withCallFam 0 1
      (fun q : BitVec 64 × List (BitVec 8) =>
        mkV4GprSpec 1 2 1 (varintPre vecPtr bufPtr cap q) (varintPost vecPtr bufPtr cap q))).withCallFam 1 2
      (fun srcBs : List (BitVec 8) =>
        mkV4GprSpec 2 3 1 (memcpyPre dq srcBs) (memcpyPost dq srcBs))
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    mkExtSound_varint_memcpy vecPtr bufPtr dq cap rfl rfl rfl rfl (Nat.le_refl 48)
      hsym_memcpy hvarint hmemcpy
  let P : MidProg := MidProg.add MidProg.empty 10
    { fn := authL1, cc := 0, abPred := FrameChunksAbLayout authHints.frameSize authHints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    (arm64ProgLinked_empty hExtSound).add rfl fun envCtx _ _ _ hEnvCalls =>
      arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit msgEncAuthenticatorAtom pl ctx
        spqrEncAuth_ccTable spqrEncAuth_cc authHints authL1 envCtx 48
        (fun d => stackOf d.sym) rfl (fun _ h => h) (by decide +kernel) hcode
        (atomLiveVeneersLoaded_of_offs msgEncAuthenticatorOffs hpl.ven_msg_enc_auth authLiveOffs_ok)
        authAtom_ok
        (by intro d hd; simp [authHints, markDeadHints, spqrEncAuth_hints] at hd; rcases hd with rfl | rfl <;> decide)
        (fun desc calleeCc sig spec hd hcc hsig hcall => by
          simp [authHints, markDeadHints, spqrEncAuth_hints] at hd
          rcases hd with rfl | rfl
          · refine ⟨rfl, ?_⟩
            rw [LinkPlacement.resolveTarget_atom_zero]
            exact hEnvCalls 0 1 calleeCc sig spec hcc hsig hcall
          · refine ⟨rfl, ?_⟩
            rw [LinkPlacement.resolveTarget_sym_zero]
            exact hEnvCalls 1 2 calleeCc sig spec hcc hsig hcall)
  let outFull := bs ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0, x1] =>
        ⌜x0 = msgPtr ∧ x1 = vecPtr ∧
          bs.length + (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a).length ≤ cap⌝ ∗
        ProtoAuthenticatorOwn block msgPtr dq a ∗ vecCapOwn vecPtr bufPtr cap bs
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ =>
    ProtoAuthenticatorOwn block msgPtr dq a ∗ vecCapOwn vecPtr bufPtr cap outFull
  refine abiCallOk_of_wpProgCall_gpr (sym := 10) (ccId := 0) (nArgs := 2) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl 112) preFn postFn
    (fun rb => by dsimp only [prostMsgEncodeFixedTagCapSpec, preFn, aapcs64GprVals]; rw [vecCapOwn_eq]; exact Entails.rfl)
    (fun _ _ => by dsimp only [prostMsgEncodeFixedTagCapSpec, postFn, outFull]; rw [vecCapOwn_eq]; exact Entails.rfl)
    (fun xs hLen => ?_)
  match xs with
  | [x0, x1] =>
    dsimp only [preFn, postFn]
    refine Entails.trans (AtomSep.sepConj_elim_right ctx _) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hx1, hfit⟩ => ?_
    subst x0; subst x1
    have hmsg_eq : encodeMessage ProtoAuthenticator.encodeRaw 2#32 a =
        [0x12#8] ++ encodeVarint (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length) ++
          ProtoAuthenticator.encodeRaw a := by
      unfold encodeMessage; rw [encodeKey_2_lenDelim]
    have hraw_def : ProtoAuthenticator.encodeRaw a =
        encodeBytesField 1#32 a.rootKey ++ encodeBytesField 2#32 a.macKey := rfl
    have hmsg_len := encodeMessage_len ProtoAuthenticator.encodeRaw 2#32 a
    rw [encodeKey_2_lenDelim, List.length_singleton] at hmsg_len
    have hraw_len_eq : (ProtoAuthenticator.encodeRaw a).length = authenticatorPBEncodedLen a :=
      authenticatorPBEncodedLen_eq_proto a
    refine Entails.trans (AtomSep.sepConj_mono_right _ vecCap_facts) ?_
    refine pure_sepConj_elim_right fun ⟨hvf, hle0⟩ => ?_
    have ⟨_, hc63, _, hbbd⟩ := hvf
    unfold ProtoAuthenticatorOwn
    refine pure_sepConj_elim_left_assoc fun hmsg48 => ?_
    refine Entails.trans (AtomSep.sepConj_mono_left _ (twoVec_open block msgPtr dq a.rootKey a.macKey)) ?_
    rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun cap1 => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun bufPtr1 => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun cap2 => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun bufPtr2 => ?_
    rw [AtomSep.sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun ⟨hp1, hp2⟩ => ?_
    have ⟨_, hr_le, hr_63, _, hr_bd⟩ := hp1
    have ⟨_, hm_le, hm_63, _, hm_bd⟩ := hp2
    have hr_lt63 : a.rootKey.length < 2 ^ 63 := by omega
    have hm_lt63 : a.macKey.length < 2 ^ 63 := by omega
    have hraw_lt64 : bytesFieldEncodedLen a.rootKey + bytesFieldEncodedLen a.macKey < 2 ^ 64 := by
      have : (ProtoAuthenticator.encodeRaw a).length < 2 ^ 63 := by omega
      rw [hraw_len_eq] at this; unfold authenticatorPBEncodedLen at this; omega
    have hpack_auth : twoVecPts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey ⊢
        ProtoAuthenticatorOwn block msgPtr dq a := by
      rw [twoVecPts_eq]
      exact pure_sepConj_intro_left hmsg48
        (twoVec_pack block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey hp1 hp2)
    have hvi : ∀ val cur, ext.calls 0 1
        (mkV4GprSpec 1 2 1 (varintPre vecPtr bufPtr cap (val, cur))
          (varintPost vecPtr bufPtr cap (val, cur))) :=
      fun val cur => Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 0 1 _ (val, cur))
    have hmem : ∀ srcBs, ext.calls 1 2
        (mkV4GprSpec 2 3 1 (memcpyPre dq srcBs) (memcpyPost dq srcBs)) :=
      fun srcBs => Arm64EnvCtx.withCallFam_self _ 1 2 _ srcBs
    prog_inline; intro ab _
    let post : List Val → SepProp := fun rets =>
      matchGprList 1 rets fun _ =>
        ProtoAuthenticatorOwn block msgPtr dq a ∗ vecCapOwn vecPtr bufPtr cap outFull
    let wpBlk := wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 } authL1 ab post post (fun o _ => onExit o)
    have hB12 : ∀ (rv : BitVec 64) (curBs : List (BitVec 8)), curBs = outFull →
        (twoVecPts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey ∗
          vecCapOwn vecPtr bufPtr cap curBs) ⊢ wpBlk 12 [.int .w64 rv] := by
      intro rv curBs hEq; subst hEq
      prog_enter; prog_steps_block
      exact AtomSep.sepConj_mono_left _ hpack_auth
    have hB8 : ∀ (curBs : List (BitVec 8)) (rv : BitVec 64),
        curBs.length + (encodeBytesField 2#32 a.macKey).length ≤ cap →
        curBs ++ encodeBytesField 2#32 a.macKey = outFull →
        (twoVecPts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey ∗
          vecCapOwn vecPtr bufPtr cap curBs) ⊢
        wpBlk 8 [.int .w64 rv, .int .w64 vecPtr, .int .w64 msgPtr,
                 .int .w64 (BitVec.ofNat 64 a.macKey.length)] := by
      intro curBs rv hfit_m hout_m
      prog_enter; prog_steps_block
      wp_erased_split hm
      · have hm0 : a.macKey = [] := list_nil_of_bv64_len_eq_zero (by omega) hm
        rw [hm0, encodeBytesField_nil, List.append_nil] at hout_m
        exact hB12 rv curBs hout_m
      · have hm_ne : a.macKey ≠ [] := fun h => by simp [h] at hm
        have ⟨hm_pos, henc_m, hm_fit⟩ :=
          bytesField_split (curBs := curBs) (cap := cap) (rem := 0) encodeKey_2_lenDelim hm_ne (by omega)
        have hm_vpos := encodeVarint_len_pos (BitVec.ofNat 64 a.macKey.length)
        dsimp only [twoVecPts]
        refine Entails.trans (AtomSep.sepConj_mono_right _ (vecCap_open (by omega))) ?_
        refine pure_sepConj_elim_right fun _ => ?_
        rw [uninit_split_at bufPtr curBs.length 1 cap (by omega) hbbd]
        prog_enter; prog_steps_block
        prog_branch_false by exact bv64_eq_false_of_lt (by omega) hc63
        prog_enter; prog_steps_block
        have hclose1 := vecCap_close_byte curBs 0x12#8 hvf (by omega)
        refine Entails.trans (by sep_rw [hclose1]; dsimp only [twoVecPts]; sep_perm :
          _ ⊢ vecCapOwn vecPtr bufPtr cap (curBs ++ [0x12#8]) ∗
              twoVecPts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey) ?_
        prog_ext_call! (hvi (BitVec.ofNat 64 a.macKey.length) (curBs ++ [0x12#8])) => rv2
        · refine ⟨by simp, by dsimp only; rw [List.length_append, List.length_singleton]; omega⟩
        let cur2 := (curBs ++ [0x12#8]) ++ encodeVarint (BitVec.ofNat 64 a.macKey.length)
        have hcur2_len : cur2.length = curBs.length + 1 + (encodeVarint (BitVec.ofNat 64 a.macKey.length)).length := by
          dsimp only [cur2]; simp only [List.length_append, List.length_singleton]
        change (vecCapOwn vecPtr bufPtr cap cur2 ∗ _) ⊢ _
        refine Entails.trans (AtomSep.sepConj_mono_left _ (vecCap_open (by omega))) ?_
        refine pure_sepConj_elim_left_assoc fun _ => ?_
        prog_steps_block
        prog_branch_false by exact bv64_rem_ult_false (by omega) hc63
        rw [uninit_split_at bufPtr cur2.length a.macKey.length cap (by omega) hbbd]
        dsimp only [twoVecPts]
        rw [vecBodyOwn_of_pos block bufPtr2 dq cap2 a.macKey hm_pos hm_le]
        prog_enter; prog_steps_block
        have hlen_m : (BitVec.ofNat 64 a.macKey.length).toNat = a.macKey.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        prog_ext_call! (hmem a.macKey) => rv3
        · exact ⟨hlen_m.symm, ProtoEncodeMsgABase.bv64_dst_bound hm_pos (by omega) hc63 hbbd,
            by rw [hlen_m]; omega⟩
        prog_steps_block
        have hclose2 := vecCap_close_slice cur2 a.macKey (by omega) hvf (by omega)
        have hout2 : cur2 ++ a.macKey = outFull := by
          dsimp only [cur2]; rw [List.append_assoc, List.append_assoc, ← List.append_assoc [0x12#8], ← henc_m]; exact hout_m
        refine Entails.trans (by
          sep_rw [hclose2]
          dsimp only [twoVecPts]
          rw [vecBodyOwn_of_pos block bufPtr2 dq cap2 a.macKey hm_pos hm_le]
          sep_cancel :
          _ ⊢ twoVecPts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey ∗
              vecCapOwn vecPtr bufPtr cap (cur2 ++ a.macKey)) ?_
        exact hB12 rv3 (cur2 ++ a.macKey) hout2
    have hB4 : (twoVecPts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey ∗
          vecCapOwn vecPtr bufPtr cap (bs ++ [0x12#8])) ⊢
        wpBlk 4 [.int .w64 (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length),
                 .int .w64 vecPtr, .int .w64 msgPtr,
                 .int .w64 (BitVec.ofNat 64 a.macKey.length),
                 .int .w64 (BitVec.ofNat 64 a.rootKey.length)] := by
      let bs1 := bs ++ [0x12#8]
      let bs2 := bs1 ++ encodeVarint (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length)
      have hbs2_len : bs2.length = bs.length + 1 +
          (encodeVarint (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length)).length := by
        dsimp only [bs2, bs1]; simp only [List.length_append, List.length_singleton]
      prog_enter; prog_steps_block
      prog_ext_call! (hvi (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length) bs1) => rv
      · refine ⟨by simp, by dsimp only [bs1]; rw [List.length_append, List.length_singleton]; omega⟩
      prog_steps_block
      wp_erased_split hr
      · have hr0 : a.rootKey = [] := list_nil_of_bv64_len_eq_zero (by omega) hr
        have hraw_r0 : ProtoAuthenticator.encodeRaw a = encodeBytesField 2#32 a.macKey := by
          rw [hraw_def, hr0, encodeBytesField_nil, List.nil_append]
        refine Entails.trans (by sep_perm) (hB8 bs2 rv
          (by rw [← hraw_r0]; omega)
          (by dsimp only [bs2, bs1, outFull]; rw [← hraw_r0, hmsg_eq]; simp only [List.append_assoc]))
      · have hr_ne : a.rootKey ≠ [] := fun h => by simp [h] at hr
        have hraw_len : (ProtoAuthenticator.encodeRaw a).length =
            (encodeBytesField 1#32 a.rootKey).length + (encodeBytesField 2#32 a.macKey).length := by
          rw [hraw_def, List.length_append]
        have ⟨hr_pos, henc_r, hr_fit⟩ :=
          bytesField_split (curBs := bs2) (cap := cap) (rem := (encodeBytesField 2#32 a.macKey).length)
            encodeKey_1_lenDelim hr_ne (by omega)
        have hr_vpos := encodeVarint_len_pos (BitVec.ofNat 64 a.rootKey.length)
        change (vecCapOwn vecPtr bufPtr cap bs2 ∗ _) ⊢ _
        dsimp only [twoVecPts]
        refine Entails.trans (AtomSep.sepConj_mono_left _ (vecCap_open (by omega))) ?_
        refine pure_sepConj_elim_left_assoc fun _ => ?_
        rw [uninit_split_at bufPtr bs2.length 1 cap (by omega) hbbd]
        prog_enter; prog_steps_block
        prog_branch_false by exact bv64_eq_false_of_lt (by omega) hc63
        prog_enter; prog_steps_block
        have hclose1 := vecCap_close_byte bs2 0x0a#8 hvf (by omega)
        refine Entails.trans (by sep_rw [hclose1]; dsimp only [twoVecPts]; sep_perm :
          _ ⊢ vecCapOwn vecPtr bufPtr cap (bs2 ++ [0x0a#8]) ∗
              twoVecPts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey) ?_
        prog_ext_call! (hvi (BitVec.ofNat 64 a.rootKey.length) (bs2 ++ [0x0a#8])) => rv2
        · refine ⟨by simp, by dsimp only; rw [List.length_append, List.length_singleton]; omega⟩
        let cur2 := (bs2 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 a.rootKey.length)
        have hcur2_len : cur2.length = bs2.length + 1 + (encodeVarint (BitVec.ofNat 64 a.rootKey.length)).length := by
          dsimp only [cur2]; simp only [List.length_append, List.length_singleton]
        change (vecCapOwn vecPtr bufPtr cap cur2 ∗ _) ⊢ _
        refine Entails.trans (AtomSep.sepConj_mono_left _ (vecCap_open (by omega))) ?_
        refine pure_sepConj_elim_left_assoc fun _ => ?_
        prog_steps_block
        prog_branch_false by exact bv64_rem_ult_false (by omega) hc63
        rw [uninit_split_at bufPtr cur2.length a.rootKey.length cap (by omega) hbbd]
        dsimp only [twoVecPts]
        rw [vecBodyOwn_of_pos block bufPtr1 dq cap1 a.rootKey hr_pos hr_le]
        prog_enter; prog_steps_block
        have hlen_r : (BitVec.ofNat 64 a.rootKey.length).toNat = a.rootKey.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        prog_ext_call! (hmem a.rootKey) => rv3
        · exact ⟨hlen_r.symm, ProtoEncodeMsgABase.bv64_dst_bound hr_pos (by omega) hc63 hbbd,
            by rw [hlen_r]; omega⟩
        prog_steps_block
        have hclose2 := vecCap_close_slice cur2 a.rootKey (by omega) hvf (by omega)
        have hbs3_eq : cur2 ++ a.rootKey = bs2 ++ encodeBytesField 1#32 a.rootKey := by
          dsimp only [cur2]; rw [List.append_assoc, List.append_assoc, ← List.append_assoc [0x0a#8], ← henc_r]
        refine Entails.trans (by
          sep_rw [hclose2]
          dsimp only [twoVecPts]
          rw [vecBodyOwn_of_pos block bufPtr1 dq cap1 a.rootKey hr_pos hr_le, hbs3_eq]
          sep_cancel :
          _ ⊢ twoVecPts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey ∗
              vecCapOwn vecPtr bufPtr cap (bs2 ++ encodeBytesField 1#32 a.rootKey)) ?_
        exact hB8 (bs2 ++ encodeBytesField 1#32 a.rootKey) rv3
          (by rw [List.length_append]; omega)
          (by dsimp only [bs2, bs1, outFull]; rw [hmsg_eq, hraw_def]; simp only [List.append_assoc])
    have hB14 : ∀ (acc : Nat), a.macKey = [] → acc = authenticatorPBEncodedLen a →
        (twoVecPts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey ∗
          vecCapOwn vecPtr bufPtr cap (bs ++ [0x12#8])) ⊢
        wpBlk 14 [.int .w64 (BitVec.ofNat 64 bs.length), .int .w64 vecPtr, .int .w64 msgPtr,
                  .int .w64 (BitVec.ofNat 64 a.macKey.length),
                  .int .w64 (BitVec.ofNat 64 a.rootKey.length), .int .w64 (BitVec.ofNat 64 acc)] := by
      intro acc hm0 hacc
      prog_enter; prog_steps_block
      prog_branch_true by exact evalOvfPred_zero_addU_not_true _
      rw [show BitVec.ofNat 64 acc = BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length by
        rw [hraw_len_eq, hacc]]
      exact hB4
    have hB3 : ∀ (acc : Nat), a.macKey ≠ [] → acc + bytesFieldEncodedLen a.macKey = authenticatorPBEncodedLen a →
        (twoVecPts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey ∗
          vecCapOwn vecPtr bufPtr cap (bs ++ [0x12#8])) ⊢
        wpBlk 3 [.int .w64 (BitVec.ofNat 64 bs.length), .int .w64 vecPtr, .int .w64 msgPtr,
                 .int .w64 (BitVec.ofNat 64 a.macKey.length),
                 .int .w64 (BitVec.ofNat 64 a.rootKey.length), .int .w64 (BitVec.ofNat 64 acc)] := by
      intro acc hm_ne hacc
      prog_enter; prog_steps_block
      have hlen_m := hw_bytes_clz hm_ne hm_lt63
      rw [hlen_m]
      prog_branch_false by exact evalOvfPred_addU_false (by omega)
      rw [bv64_ofNat_add (by omega),
        show BitVec.ofNat 64 (bytesFieldEncodedLen a.macKey + acc) =
          BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length by
        rw [hraw_len_eq, ← hacc, Nat.add_comm]]
      exact hB4
    refine Entails.trans (AtomSep.sepConj_mono_right _ (vecCap_open (by omega))) ?_
    refine pure_sepConj_elim_right fun _ => ?_
    rw [uninit_split_at bufPtr bs.length 1 cap (by omega) hbbd]
    dsimp only [twoVecPts]
    prog_enter; prog_steps_block
    prog_branch_false by exact bv64_eq_false_of_lt (by omega) hc63
    prog_enter; prog_steps_block
    have hclose0 := vecCap_close_byte bs 0x12#8 hvf (by omega)
    refine Entails.trans (by sep_rw [hclose0]; dsimp only [twoVecPts]; sep_perm :
      _ ⊢ twoVecPts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey ∗
          vecCapOwn vecPtr bufPtr cap (bs ++ [0x12#8])) ?_
    wp_erased_split hr
    · have hr0 : a.rootKey = [] := list_nil_of_bv64_len_eq_zero (by omega) hr
      prog_enter; prog_steps_block
      wp_erased_split hm
      · have hm_ne : a.macKey ≠ [] := fun h => by simp [h] at hm
        exact hB3 0 hm_ne (by unfold authenticatorPBEncodedLen; simp [hr0, bytesFieldEncodedLen])
      · have hm0 : a.macKey = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hm)
        exact hB14 0 hm0 (by unfold authenticatorPBEncodedLen; simp [hr0, hm0, bytesFieldEncodedLen])
    · have hr_ne : a.rootKey ≠ [] := fun h => by simp [h] at hr
      prog_enter; prog_steps_block
      rw [hw_bytes_clz hr_ne hr_lt63]
      wp_erased_split hm
      · have hm0 : a.macKey = [] := list_nil_of_bv64_len_eq_zero (by omega) hm
        exact hB14 (bytesFieldEncodedLen a.rootKey) hm0
          (by unfold authenticatorPBEncodedLen; simp [hm0, bytesFieldEncodedLen])
      · have hm_ne : a.macKey ≠ [] := fun h => by simp [h] at hm
        exact hB3 (bytesFieldEncodedLen a.rootKey) hm_ne (by unfold authenticatorPBEncodedLen; rfl)
  | [] | [_] | _ :: _ :: _ :: _ => simp at hLen

/-- Pre-reserved `prost::encoding::message::encode<EpochDirection, Vec<u8>>` (dynamic tag). -/
public theorem prost_msg_encode_epoch_direction_cap_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32) (msgPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (ed : EpochDirectionPB) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl) :
    AbiCallOk onExit (pl.atomAddr msgEncEpochDirectionAtom.id) ctx
      (prostMsgEncodeDynTagCapSpec tag msgPtr vecPtr bufPtr
        (EpochDirectionPBOwn block msgPtr dq ed)
        (encodeMessage EpochDirectionPB.encodeRaw tag ed) cap bs 112) := by
  have hcode := ctx_msg_enc_dir hctx
  have hvarint := ctx_encode_varint hctx
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.atomAddr ProtoVarintBase.encodeVarintAtom.id
    else if s == 1 then pl.symAddr "memcpy"
    else if s == 10 then pl.atomAddr msgEncEpochDirectionAtom.id
    else 0#64
  let stackOf : SymId → Nat := fun s =>
    if s == 0 then 48 else if s == 1 then 0 else if s == 10 then 112 else 0
  let ext : Arm64EnvCtx :=
    ((Arm64EnvCtx.empty symAddr spqrEncEpochDir_ccTable).withCallFam 0 1
      (fun q : BitVec 64 × List (BitVec 8) =>
        mkV4GprSpec 1 2 1 (varintPre vecPtr bufPtr cap q) (varintPost vecPtr bufPtr cap q))).withCallFam 1 2
      (fun srcBs : List (BitVec 8) =>
        mkV4GprSpec 2 3 1 (memcpyPre dq srcBs) (memcpyPost dq srcBs))
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    mkExtSound_varint_memcpy vecPtr bufPtr dq cap rfl rfl rfl rfl (Nat.le_refl 48)
      hsym_memcpy hvarint hmemcpy
  let P : MidProg := MidProg.add MidProg.empty 10
    { fn := dirL1, cc := 0, abPred := FrameChunksAbLayout dirHints.frameSize dirHints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    (arm64ProgLinked_empty hExtSound).add rfl fun envCtx _ _ _ hEnvCalls =>
      arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit msgEncEpochDirectionAtom pl ctx
        spqrEncEpochDir_ccTable spqrEncEpochDir_cc dirHints dirL1 envCtx 48
        (fun d => stackOf d.sym) rfl (fun _ h => h) (by decide +kernel) hcode
        (atomLiveVeneersLoaded_of_offs msgEncEpochDirOffs hpl.ven_msg_enc_dir dirLiveOffs_ok)
        dirAtom_ok
        (by intro d hd; simp [dirHints, markDeadHints, spqrEncEpochDir_hints] at hd; rcases hd with rfl | rfl <;> decide)
        (fun desc calleeCc sig spec hd hcc hsig hcall => by
          simp [dirHints, markDeadHints, spqrEncEpochDir_hints] at hd
          rcases hd with rfl | rfl
          · refine ⟨rfl, ?_⟩
            rw [LinkPlacement.resolveTarget_atom_zero]
            exact hEnvCalls 0 1 calleeCc sig spec hcc hsig hcall
          · refine ⟨rfl, ?_⟩
            rw [LinkPlacement.resolveTarget_sym_zero]
            exact hEnvCalls 1 2 calleeCc sig spec hcc hsig hcall)
  let outFull := bs ++ encodeMessage EpochDirectionPB.encodeRaw tag ed
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0, x1, x2] =>
        ⌜x0.truncate 32 = tag ∧ x1 = msgPtr ∧ x2 = vecPtr ∧
          1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧
          bs.length + (encodeMessage EpochDirectionPB.encodeRaw tag ed).length ≤ cap⌝ ∗
        EpochDirectionPBOwn block msgPtr dq ed ∗ vecCapOwn vecPtr bufPtr cap bs
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ =>
    EpochDirectionPBOwn block msgPtr dq ed ∗ vecCapOwn vecPtr bufPtr cap outFull
  refine abiCallOk_of_wpProgCall_gpr (sym := 10) (ccId := 0) (nArgs := 3) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl 112) preFn postFn
    (fun rb => by dsimp only [prostMsgEncodeDynTagCapSpec, preFn, aapcs64GprVals]; rw [vecCapOwn_eq]; exact Entails.rfl)
    (fun _ _ => by dsimp only [prostMsgEncodeDynTagCapSpec, postFn, outFull]; rw [vecCapOwn_eq]; exact Entails.rfl)
    (fun xs hLen => ?_)
  match xs with
  | [x0, x1, x2] =>
    dsimp only [preFn, postFn]
    refine Entails.trans (AtomSep.sepConj_elim_right ctx _) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, _, _, hfit⟩ => ?_
    subst x1; subst x2
    refine Entails.trans (AtomSep.sepConj_mono_right _ vecCap_facts) ?_
    refine pure_sepConj_elim_right fun ⟨hvf, hle0⟩ => ?_
    have ⟨_, hc63, _, hbbd⟩ := hvf
    unfold EpochDirectionPBOwn
    rw [AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun pad => ?_
    refine pure_sepConj_elim_left_assoc fun hpad => ?_
    refine Entails.trans (by sep_perm :
      ((SpqrByteVecOwn block msgPtr dq ed.next ∗ SpqrByteVecOwn block (msgPtr + 24#64) dq ed.prev ∗
        ptsToU32 (msgPtr + 48#64) dq ed.ctr ∗ ptsTo (msgPtr + 52#64) dq pad) ∗
        vecCapOwn vecPtr bufPtr cap bs) ⊢
      ((SpqrByteVecOwn block msgPtr dq ed.next ∗ SpqrByteVecOwn block (msgPtr + 24#64) dq ed.prev) ∗
        (ptsToU32 (msgPtr + 48#64) dq ed.ctr ∗ ptsTo (msgPtr + 52#64) dq pad ∗
          vecCapOwn vecPtr bufPtr cap bs))) ?_
    refine Entails.trans (AtomSep.sepConj_mono_left _ (twoVec_open block msgPtr dq ed.next ed.prev)) ?_
    rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun cap1 => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun bufPtr1 => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun cap2 => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun bufPtr2 => ?_
    refine pure_sepConj_elim_left_assoc fun ⟨hp1, hp2⟩ => ?_
    refine Entails.trans (by dsimp only [dirFramePts]; sep_perm :
      _ ⊢ dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
          vecCapOwn vecPtr bufPtr cap bs) ?_
    have ⟨_, hn_le, hn_63, _, hn_bd⟩ := hp1
    have ⟨_, hp_le, hp_63, _, hp_bd⟩ := hp2
    have hn_lt63 : ed.next.length < 2 ^ 63 := by omega
    have hp_lt63 : ed.prev.length < 2 ^ 63 := by omega
    have hraw_def : EpochDirectionPB.encodeRaw ed =
        encodeUint32Field 1#32 ed.ctr ++ encodeBytesField 2#32 ed.next ++ encodeBytesField 3#32 ed.prev := rfl
    have hraw_len_eq : (EpochDirectionPB.encodeRaw ed).length = epochDirectionPBEncodedLen ed :=
      epochDirectionPBEncodedLen_eq_proto ed
    have hmsg_len := encodeMessage_len EpochDirectionPB.encodeRaw tag ed
    have hraw_lt64 : epochDirectionPBEncodedLen ed < 2 ^ 64 := by omega
    have hpack_dir := dirFramePts_pack block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad hpad hp1 hp2
    have hvi : ∀ val cur, ext.calls 0 1
        (mkV4GprSpec 1 2 1 (varintPre vecPtr bufPtr cap (val, cur))
          (varintPost vecPtr bufPtr cap (val, cur))) :=
      fun val cur => Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 0 1 _ (val, cur))
    have hmem : ∀ srcBs, ext.calls 1 2
        (mkV4GprSpec 2 3 1 (memcpyPre dq srcBs) (memcpyPost dq srcBs)) :=
      fun srcBs => Arm64EnvCtx.withCallFam_self _ 1 2 _ srcBs
    let bs1 := bs ++ encodeKey tag .lengthDelimited
    let bs2 := bs1 ++ encodeVarint (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length)
    have hbs1_len : bs1.length = bs.length + (encodeKey tag .lengthDelimited).length := by
      dsimp only [bs1]; rw [List.length_append]
    have hbs2_len : bs2.length = bs1.length + (encodeVarint (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length)).length := by
      dsimp only [bs2]; rw [List.length_append]
    prog_inline; intro ab _
    let post : List Val → SepProp := fun rets =>
      matchGprList 1 rets fun _ =>
        EpochDirectionPBOwn block msgPtr dq ed ∗ vecCapOwn vecPtr bufPtr cap outFull
    let wpBlk := wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 } dirL1 ab post post (fun o _ => onExit o)
    have hB15 : ∀ (rv : BitVec 64) (curBs : List (BitVec 8)), curBs = outFull →
        (dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
          vecCapOwn vecPtr bufPtr cap curBs) ⊢ wpBlk 15 [.int .w64 rv] := by
      intro rv curBs hEq; subst hEq
      prog_enter; prog_steps_block
      exact AtomSep.sepConj_mono_left _ hpack_dir
    have hB11 : ∀ (curBs : List (BitVec 8)) (rv : BitVec 64),
        curBs.length + (encodeBytesField 3#32 ed.prev).length ≤ cap →
        curBs ++ encodeBytesField 3#32 ed.prev = outFull →
        (dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
          vecCapOwn vecPtr bufPtr cap curBs) ⊢
        wpBlk 11 [.int .w64 rv, .int .w64 vecPtr, .int .w64 msgPtr,
                  .int .w64 (BitVec.ofNat 64 ed.prev.length)] := by
      intro curBs rv hfit_p hout_p
      prog_enter; prog_steps_block
      wp_erased_split hp
      · have hp0 : ed.prev = [] := list_nil_of_bv64_len_eq_zero (by omega) hp
        rw [hp0, encodeBytesField_nil, List.append_nil] at hout_p
        exact hB15 rv curBs hout_p
      · have hp_ne : ed.prev ≠ [] := fun h => by simp [h] at hp
        have ⟨hp_pos, henc_p, hp_fit⟩ :=
          bytesField_split (curBs := curBs) (cap := cap) (rem := 0) encodeKey_3_lenDelim hp_ne (by omega)
        have hp_vpos := encodeVarint_len_pos (BitVec.ofNat 64 ed.prev.length)
        dsimp only [dirFramePts, twoVecPts]
        refine Entails.trans (AtomSep.sepConj_mono_right _ (vecCap_open (by omega))) ?_
        refine pure_sepConj_elim_right fun _ => ?_
        rw [uninit_split_at bufPtr curBs.length 1 cap (by omega) hbbd]
        prog_enter; prog_steps_block
        prog_branch_false by exact bv64_eq_false_of_lt (by omega) hc63
        prog_enter; prog_steps_block
        have hclose1 := vecCap_close_byte curBs 0x1a#8 hvf (by omega)
        refine Entails.trans (by sep_rw [hclose1]; dsimp only [dirFramePts, twoVecPts]; sep_perm :
          _ ⊢ vecCapOwn vecPtr bufPtr cap (curBs ++ [0x1a#8]) ∗
              dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad) ?_
        prog_ext_call! (hvi (BitVec.ofNat 64 ed.prev.length) (curBs ++ [0x1a#8])) => rv2
        · refine ⟨by simp, by dsimp only; rw [List.length_append, List.length_singleton]; omega⟩
        let cur2 := (curBs ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 ed.prev.length)
        have hcur2_len : cur2.length = curBs.length + 1 + (encodeVarint (BitVec.ofNat 64 ed.prev.length)).length := by
          dsimp only [cur2]; simp only [List.length_append, List.length_singleton]
        change (vecCapOwn vecPtr bufPtr cap cur2 ∗ _) ⊢ _
        refine Entails.trans (AtomSep.sepConj_mono_left _ (vecCap_open (by omega))) ?_
        refine pure_sepConj_elim_left_assoc fun _ => ?_
        prog_steps_block
        prog_branch_false by exact bv64_rem_ult_false (by omega) hc63
        rw [uninit_split_at bufPtr cur2.length ed.prev.length cap (by omega) hbbd]
        dsimp only [dirFramePts, twoVecPts]
        rw [vecBodyOwn_of_pos block bufPtr2 dq cap2 ed.prev hp_pos hp_le]
        prog_enter; prog_steps_block
        have hlen_p : (BitVec.ofNat 64 ed.prev.length).toNat = ed.prev.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        prog_ext_call! (hmem ed.prev) => rv3
        · exact ⟨hlen_p.symm, ProtoEncodeMsgABase.bv64_dst_bound hp_pos (by omega) hc63 hbbd,
            by rw [hlen_p]; omega⟩
        prog_steps_block
        have hclose2 := vecCap_close_slice cur2 ed.prev (by omega) hvf (by omega)
        have hout2 : cur2 ++ ed.prev = outFull := by
          dsimp only [cur2]; rw [List.append_assoc, List.append_assoc, ← List.append_assoc [0x1a#8], ← henc_p]; exact hout_p
        refine Entails.trans (by
          sep_rw [hclose2]
          dsimp only [dirFramePts, twoVecPts]
          rw [vecBodyOwn_of_pos block bufPtr2 dq cap2 ed.prev hp_pos hp_le]
          sep_cancel :
          _ ⊢ dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
              vecCapOwn vecPtr bufPtr cap (cur2 ++ ed.prev)) ?_
        exact hB15 rv3 (cur2 ++ ed.prev) hout2
    have hB7 : ∀ (curBs : List (BitVec 8)) (rv : BitVec 64),
        curBs.length + (encodeBytesField 2#32 ed.next).length + (encodeBytesField 3#32 ed.prev).length ≤ cap →
        curBs ++ encodeBytesField 2#32 ed.next ++ encodeBytesField 3#32 ed.prev = outFull →
        (dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
          vecCapOwn vecPtr bufPtr cap curBs) ⊢
        wpBlk 7 [.int .w64 rv, .int .w64 vecPtr, .int .w64 msgPtr,
                 .int .w64 (BitVec.ofNat 64 ed.next.length),
                 .int .w64 (BitVec.ofNat 64 ed.prev.length)] := by
      intro curBs rv hfit_np hout_np
      prog_enter; prog_steps_block
      wp_erased_split hn
      · have hn0 : ed.next = [] := list_nil_of_bv64_len_eq_zero (by omega) hn
        rw [hn0, encodeBytesField_nil, List.append_nil] at hout_np
        exact hB11 curBs rv (by rw [hn0, encodeBytesField_nil] at hfit_np; simpa using hfit_np) hout_np
      · have hn_ne : ed.next ≠ [] := fun h => by simp [h] at hn
        have ⟨hn_pos, henc_n, hn_fit⟩ :=
          bytesField_split (curBs := curBs) (cap := cap) (rem := (encodeBytesField 3#32 ed.prev).length)
            encodeKey_2_lenDelim hn_ne (by omega)
        have hn_vpos := encodeVarint_len_pos (BitVec.ofNat 64 ed.next.length)
        dsimp only [dirFramePts, twoVecPts]
        refine Entails.trans (AtomSep.sepConj_mono_right _ (vecCap_open (by omega))) ?_
        refine pure_sepConj_elim_right fun _ => ?_
        rw [uninit_split_at bufPtr curBs.length 1 cap (by omega) hbbd]
        prog_enter; prog_steps_block
        prog_branch_false by exact bv64_eq_false_of_lt (by omega) hc63
        prog_enter; prog_steps_block
        have hclose1 := vecCap_close_byte curBs 0x12#8 hvf (by omega)
        refine Entails.trans (by sep_rw [hclose1]; dsimp only [dirFramePts, twoVecPts]; sep_perm :
          _ ⊢ vecCapOwn vecPtr bufPtr cap (curBs ++ [0x12#8]) ∗
              dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad) ?_
        prog_ext_call! (hvi (BitVec.ofNat 64 ed.next.length) (curBs ++ [0x12#8])) => rv2
        · refine ⟨by simp, by dsimp only; rw [List.length_append, List.length_singleton]; omega⟩
        let cur2 := (curBs ++ [0x12#8]) ++ encodeVarint (BitVec.ofNat 64 ed.next.length)
        have hcur2_len : cur2.length = curBs.length + 1 + (encodeVarint (BitVec.ofNat 64 ed.next.length)).length := by
          dsimp only [cur2]; simp only [List.length_append, List.length_singleton]
        change (vecCapOwn vecPtr bufPtr cap cur2 ∗ _) ⊢ _
        refine Entails.trans (AtomSep.sepConj_mono_left _ (vecCap_open (by omega))) ?_
        refine pure_sepConj_elim_left_assoc fun _ => ?_
        prog_steps_block
        prog_branch_false by exact bv64_rem_ult_false (by omega) hc63
        rw [uninit_split_at bufPtr cur2.length ed.next.length cap (by omega) hbbd]
        dsimp only [dirFramePts, twoVecPts]
        rw [vecBodyOwn_of_pos block bufPtr1 dq cap1 ed.next hn_pos hn_le]
        prog_enter; prog_steps_block
        have hlen_n : (BitVec.ofNat 64 ed.next.length).toNat = ed.next.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        prog_ext_call! (hmem ed.next) => rv3
        · exact ⟨hlen_n.symm, ProtoEncodeMsgABase.bv64_dst_bound hn_pos (by omega) hc63 hbbd,
            by rw [hlen_n]; omega⟩
        prog_steps_block
        have hclose2 := vecCap_close_slice cur2 ed.next (by omega) hvf (by omega)
        have hcur3_eq : cur2 ++ ed.next = curBs ++ encodeBytesField 2#32 ed.next := by
          dsimp only [cur2]; rw [List.append_assoc, List.append_assoc, ← List.append_assoc [0x12#8], ← henc_n]
        refine Entails.trans (by
          sep_rw [hclose2]
          dsimp only [dirFramePts, twoVecPts]
          rw [vecBodyOwn_of_pos block bufPtr1 dq cap1 ed.next hn_pos hn_le, hcur3_eq]
          sep_cancel :
          _ ⊢ dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
              vecCapOwn vecPtr bufPtr cap (curBs ++ encodeBytesField 2#32 ed.next)) ?_
        exact hB11 (curBs ++ encodeBytesField 2#32 ed.next) rv3 (by rw [List.length_append]; omega) hout_np
    have hB4 : (dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
          vecCapOwn vecPtr bufPtr cap bs1) ⊢
        wpBlk 4 [.int .w64 (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length),
                 .int .w64 vecPtr, .int .w64 msgPtr, .int .w64 (ed.ctr.zeroExtend 64),
                 .int .w64 (BitVec.ofNat 64 ed.next.length),
                 .int .w64 (BitVec.ofNat 64 ed.prev.length)] := by
      prog_enter; prog_steps_block
      prog_ext_call! (hvi (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length) bs1) => rv
      · refine ⟨by simp, by dsimp only; omega⟩
      change (vecCapOwn vecPtr bufPtr cap bs2 ∗ _) ⊢ _
      prog_steps_block
      wp_erased_split hc
      · have hc0 : ed.ctr = 0#32 := by simpa using hc
        have hraw_c0 : EpochDirectionPB.encodeRaw ed =
            encodeBytesField 2#32 ed.next ++ encodeBytesField 3#32 ed.prev := by
          rw [hraw_def, hc0, encodeUint32Field_zero, List.nil_append]
        have hlen_c0 : (EpochDirectionPB.encodeRaw ed).length =
            (encodeBytesField 2#32 ed.next).length + (encodeBytesField 3#32 ed.prev).length := by
          rw [hraw_c0, List.length_append]
        refine Entails.trans (by sep_perm) (hB7 bs2 rv (by omega)
          (by dsimp only [bs2, bs1, outFull, encodeMessage]; rw [hraw_c0]; simp only [List.append_assoc]))
      · have hc_ne : ed.ctr ≠ 0#32 := by simpa using hc
        have henc_c : encodeUint32Field 1#32 ed.ctr = [0x08#8] ++ encodeVarint (ed.ctr.zeroExtend 64) := by
          rw [encodeUint32Field_ne_zero 1#32 ed.ctr hc_ne, encodeKey_1_varint]
        have hraw_c : EpochDirectionPB.encodeRaw ed =
            ([0x08#8] ++ encodeVarint (ed.ctr.zeroExtend 64)) ++
              encodeBytesField 2#32 ed.next ++ encodeBytesField 3#32 ed.prev := by
          rw [hraw_def, henc_c]
        have hlen_c : (EpochDirectionPB.encodeRaw ed).length =
            1 + (encodeVarint (ed.ctr.zeroExtend 64)).length +
              (encodeBytesField 2#32 ed.next).length + (encodeBytesField 3#32 ed.prev).length := by
          rw [hraw_c]; simp only [List.length_append, List.length_singleton]
        have hvpos_c := encodeVarint_len_pos (ed.ctr.zeroExtend 64)
        refine Entails.trans (AtomSep.sepConj_mono_left _ (vecCap_open (by omega))) ?_
        refine pure_sepConj_elim_left_assoc fun _ => ?_
        rw [uninit_split_at bufPtr bs2.length 1 cap (by omega) hbbd]
        prog_enter; prog_steps_block
        prog_branch_false by exact bv64_eq_false_of_lt (by omega) hc63
        prog_enter; prog_steps_block
        have hclose1 := vecCap_close_byte bs2 0x08#8 hvf (by omega)
        refine Entails.trans (by sep_rw [hclose1]; sep_perm :
          _ ⊢ vecCapOwn vecPtr bufPtr cap (bs2 ++ [0x08#8]) ∗
              dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad) ?_
        prog_ext_call! (hvi (ed.ctr.zeroExtend 64) (bs2 ++ [0x08#8])) => rv2
        · refine ⟨by simp, by dsimp only; rw [List.length_append, List.length_singleton]; omega⟩
        wp_erased_term
        refine Entails.trans (by sep_perm)
          (hB7 ((bs2 ++ [0x08#8]) ++ encodeVarint (ed.ctr.zeroExtend 64)) rv2
            (by simp only [List.length_append, List.length_singleton]; omega)
            (by dsimp only [bs2, bs1, outFull, encodeMessage]; rw [hraw_c]; simp only [List.append_assoc]))
    have hB18 : ∀ (acc : Nat), ed.prev = [] → acc = epochDirectionPBEncodedLen ed →
        (dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
          vecCapOwn vecPtr bufPtr cap bs1) ⊢
        wpBlk 18 [.int .w64 vecPtr, .int .w64 msgPtr, .int .w64 (ed.ctr.zeroExtend 64),
                  .int .w64 (BitVec.ofNat 64 acc),
                  .int .w64 (BitVec.ofNat 64 ed.next.length),
                  .int .w64 (BitVec.ofNat 64 ed.prev.length)] := by
      intro acc hp0 hacc
      prog_enter; prog_steps_block
      prog_branch_true by exact evalOvfPred_zero_addU_not_true _
      rw [show BitVec.ofNat 64 acc = BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length by
        rw [hraw_len_eq, hacc]]
      exact hB4
    have hB3 : ∀ (acc : Nat), ed.prev ≠ [] → acc + bytesFieldEncodedLen ed.prev = epochDirectionPBEncodedLen ed →
        (dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
          vecCapOwn vecPtr bufPtr cap bs1) ⊢
        wpBlk 3 [.int .w64 vecPtr, .int .w64 msgPtr, .int .w64 (ed.ctr.zeroExtend 64),
                 .int .w64 (BitVec.ofNat 64 acc),
                 .int .w64 (BitVec.ofNat 64 ed.next.length),
                 .int .w64 (BitVec.ofNat 64 ed.prev.length)] := by
      intro acc hp_ne hacc
      prog_enter; prog_steps_block
      rw [hw_bytes_clz hp_ne hp_lt63]
      prog_branch_false by exact evalOvfPred_addU_false (by omega)
      rw [bv64_ofNat_add (by omega),
        show BitVec.ofNat 64 (bytesFieldEncodedLen ed.prev + acc) =
          BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length by
        rw [hraw_len_eq, ← hacc, Nat.add_comm]]
      exact hB4
    have hB17 : ed.next = [] →
        (dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
          vecCapOwn vecPtr bufPtr cap bs1) ⊢
        wpBlk 17 [.int .w64 vecPtr, .int .w64 msgPtr, .int .w64 (ed.ctr.zeroExtend 64),
                  .int .w64 (BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr)),
                  .int .w64 (BitVec.ofNat 64 ed.next.length)] := by
      intro hn0
      dsimp only [dirFramePts, twoVecPts]
      prog_enter; prog_steps_block
      wp_erased_split hp
      · have hp_ne : ed.prev ≠ [] := fun h => by simp [h] at hp
        exact hB3 (u32VarintFieldEncodedLen ed.ctr) hp_ne
          (by unfold epochDirectionPBEncodedLen; simp [hn0, bytesFieldEncodedLen])
      · have hp0 : ed.prev = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hp)
        exact hB18 (u32VarintFieldEncodedLen ed.ctr) hp0
          (by unfold epochDirectionPBEncodedLen; simp [hn0, hp0, bytesFieldEncodedLen])
    have hB2 : ed.next ≠ [] →
        (dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
          vecCapOwn vecPtr bufPtr cap bs1) ⊢
        wpBlk 2 [.int .w64 vecPtr, .int .w64 msgPtr, .int .w64 (ed.ctr.zeroExtend 64),
                 .int .w64 (BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr)),
                 .int .w64 (BitVec.ofNat 64 ed.next.length)] := by
      intro hn_ne
      dsimp only [dirFramePts, twoVecPts]
      prog_enter; prog_steps_block
      rw [hw_bytes_add1_clz hn_ne hn_lt63 (by unfold epochDirectionPBEncodedLen at hraw_lt64; omega)]
      wp_erased_split hp
      · have hp0 : ed.prev = [] := list_nil_of_bv64_len_eq_zero (by omega) hp
        exact hB18 (bytesFieldEncodedLen ed.next + u32VarintFieldEncodedLen ed.ctr) hp0
          (by unfold epochDirectionPBEncodedLen; simp [hp0, bytesFieldEncodedLen, Nat.add_comm])
      · have hp_ne : ed.prev ≠ [] := fun h => by simp [h] at hp
        exact hB3 (bytesFieldEncodedLen ed.next + u32VarintFieldEncodedLen ed.ctr) hp_ne
          (by unfold epochDirectionPBEncodedLen; omega)
    prog_enter; prog_steps_block
    have htag : ((2#32 ||| (BitVec.truncate 32 x0 <<< 3)).zeroExtend 64) =
        ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64 := by
      rw [hx0]; exact tag_wire_eq tag
    prog_ext_call! (hvi (((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64) bs) => rv0
    · refine ⟨by simp [htag], ?_⟩
      dsimp only
      have hklen : (encodeKey tag .lengthDelimited).length =
          (encodeVarint (((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64)).length := by
        unfold encodeKey; rfl
      omega
    have hbs1_eq : bs ++ encodeVarint (((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64) = bs1 := by
      dsimp only [bs1, encodeKey]
    change (vecCapOwn vecPtr bufPtr cap _ ∗ _) ⊢ _
    rw [hbs1_eq]
    dsimp only [dirFramePts, twoVecPts]
    prog_steps_block
    wp_erased_split hc
    · have hc0 : ed.ctr = 0#32 := beq_iff_eq.mp hc
      prog_enter; prog_steps_block
      have h0 : Val.int .w64 0#64 = Val.int .w64 (BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr)) := by
        simp [hc0, u32VarintFieldEncodedLen]
      wp_erased_split hn
      · have hn_ne : ed.next ≠ [] := fun h => by simp [h] at hn
        rw [h0]
        refine Entails.trans (by dsimp only [dirFramePts, twoVecPts]; sep_perm :
          _ ⊢ dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
              vecCapOwn vecPtr bufPtr cap bs1) (hB2 hn_ne)
      · have hn0 : ed.next = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hn)
        rw [h0]
        refine Entails.trans (by dsimp only [dirFramePts, twoVecPts]; sep_perm :
          _ ⊢ dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
              vecCapOwn vecPtr bufPtr cap bs1) (hB17 hn0)
    · have hc_ne : ed.ctr ≠ 0#32 := by simpa using hc
      prog_enter; prog_steps_block
      have hclz_ctr :
          ((((BitVec.ofNat 64 (bvClz (ed.ctr.zeroExtend 64 ||| 1#64)) ^^^ 63#64) +
            ((BitVec.ofNat 64 (bvClz (ed.ctr.zeroExtend 64 ||| 1#64)) ^^^ 63#64) <<< 3) +
            73#64) >>> 6) + 1#64) = BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr) := by
        rw [bvClz64_eq_clz]; exact hw_u32_clz hc_ne
      rw [hclz_ctr]
      wp_erased_split hn
      · have hn0 : ed.next = [] := list_nil_of_bv64_len_eq_zero (by omega) hn
        refine Entails.trans (by dsimp only [dirFramePts, twoVecPts]; sep_perm) (hB17 hn0)
      · have hn_ne : ed.next ≠ [] := fun h => by simp [h] at hn
        refine Entails.trans (by dsimp only [dirFramePts, twoVecPts]; sep_perm) (hB2 hn_ne)
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hLen

end LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgA
