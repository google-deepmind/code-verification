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
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5MsgEncAuthenticatorDecomp
import GeneratedLean.VDec.CliV5MsgEncEpochDirDecomp
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs
import LibsignalBinary.Proofs.Cli.SpqrSendOwn
import LibsignalBinary.Proofs.Cli.SpqrSendVarint
import LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase

/-!
# SPQR `Authenticator::encode` & `EpochDirection::encode` (`Cli.SpqrSendMsgEncodeAuthDir`)

Verifies `msg_enc_authenticator_cap_atom_ok` (`msgEncAuthenticatorAtom`, `147i`) and
`msg_enc_epoch_direction_cap_atom_ok` (`msgEncEpochDirectionAtom`, `169i`) via ProofLib V5
(`MidProg`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeAuthDir

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left)
open AtomSep.ObjLink (AtomId LinkPlacement)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (Val SymId V4CallSpec CallConvTable)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx FrameChunksAbLayout arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg MidBlockCtx)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr fnSpecAt_of_abiCallOk_gpr aapcs64GprVals)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator EpochDirectionPB)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType encodeVarint encodeKey encodeUint32Field
  encodeBytesField encodeMessage)
open CryptoVerification.SpqrV1.ProtoRepr (u32VarintFieldEncodedLen bytesFieldEncodedLen
  authenticatorPBEncodedLen epochDirectionPBEncodedLen authenticatorPBEncodedLen_eq_proto
  epochDirectionPBEncodedLen_eq_proto)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendPlacement CliSpqrSendLoadedCtx
  ratchetEncodeVarintAtom msgEncAuthenticatorAtom msgEncEpochDirectionAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn ProtoAuthenticatorOwn EpochDirectionPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SpqrByteVecCapOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (prostEncodeVarintCapSpec uninit_split_at
  encodeVarint_len_pos bv64_cap_ne_len ratchet_encode_varint_cap_code_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes (ctx_memcpy_uninit_ok bv64_sub_lt_iff)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase (prostMsgEncodeFixedTagCapSpec
  prostMsgEncodeDynTagCapSpec ctx_encode_varint ctx_msg_enc_auth ctx_msg_enc_dir
  spqrByteVecCapOwn_close_byte spqrByteVecCapOwn_close_slice)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  countLeadingZeros64_bitvec_eq_clz hw_u32_field_len_64 bv64_ofNat_add hw_bytes_field_len
  list_nil_of_bv64_len_eq_zero bv64_dst_bound bv64_len_toNat encodeKey_1_varint encodeKey_1_lenDelim
  encodeKey_2_lenDelim encodeKey_3_lenDelim encodeUint32Field_zero encodeUint32Field_ne_zero
  encodeBytesField_nil bytesField_split VecCapFacts VecHdrFacts VecBody vecBody_of_pos
  TwoVecFrame twoVec_pack
)
open GeneratedLean.VDec.CliV5MsgEncAuthenticatorDecomp (
  cliMsgEncAuthenticator_ccTable cliMsgEncAuthenticator_hints
  cliMsgEncAuthenticator_l2 cliMsgEncAuthenticator_lowerSoundWith
)
open GeneratedLean.VDec.CliV5MsgEncEpochDirDecomp (
  cliMsgEncEpochDir_ccTable cliMsgEncEpochDir_hints
  cliMsgEncEpochDir_l2 cliMsgEncEpochDir_lowerSoundWith
)

/-! ## 1. Shared V5 Harness, Pure BitVec Lemmas, & Spatial Packing Helpers -/

private theorem bvClz_go_eq_loop (bv : BitVec 64) :
    ∀ k, ProofLib.V4.bvClz.go bv k = Arm64.countLeadingZeros.loop bv k := by
  intro k
  induction k with
  | zero => rfl
  | succ m ih =>
    unfold ProofLib.V4.bvClz.go Arm64.countLeadingZeros.loop
    split
    · rfl
    · exact ih

private theorem bvClz64_eq_clz (bv : BitVec 64) :
    BitVec.ofNat 64 (ProofLib.V4.bvClz bv) = bv.clz := by
  rw [← countLeadingZeros64_bitvec_eq_clz bv]
  exact congrArg (BitVec.ofNat 64) (bvClz_go_eq_loop bv 64)

private theorem hw_u32_len_v5 {v : BitVec 32} (hv : v ≠ 0#32) :
    ((((((BitVec.ofNat 64 (ProofLib.V4.bvClz (v.zeroExtend 64 ||| 1#64)) ^^^ 0x3f#64) +
        ((BitVec.ofNat 64 (ProofLib.V4.bvClz (v.zeroExtend 64 ||| 1#64)) ^^^ 0x3f#64) <<< 3)) + 0x49#64) >>>
      6) + 1#64)) = BitVec.ofNat 64 (u32VarintFieldEncodedLen v) := by
  rw [bvClz64_eq_clz]; exact hw_u32_field_len_64 hv

private theorem hw_bytes_len_v5 {fbs : List (BitVec 8)} (hne : fbs ≠ []) (hlen : fbs.length < 2 ^ 63) :
    BitVec.ofNat 64 fbs.length +
      (((((BitVec.ofNat 64 (ProofLib.V4.bvClz (BitVec.ofNat 64 fbs.length ||| 1#64)) ^^^ 0x3f#64) +
          ((BitVec.ofNat 64 (ProofLib.V4.bvClz (BitVec.ofNat 64 fbs.length ||| 1#64)) ^^^ 0x3f#64) <<< 3)) +
        0x49#64) >>> 6)) + 1#64 = BitVec.ofNat 64 (bytesFieldEncodedLen fbs) := by
  rw [bvClz64_eq_clz]; exact hw_bytes_field_len hne hlen

private theorem evalOvfPred_addU_false {a b : Nat} (h : a + b < 2 ^ 64) :
    ProofLib.V4.evalOvfPred .addU .w64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
  simp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits, BitVec.toNat_ofNat, decide_eq_false_iff_not]
  omega

private theorem bv64_sub_ult_false {used cap n : Nat} (hle : used + n ≤ cap) (hc63 : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap - BitVec.ofNat 64 used).ult (BitVec.ofNat 64 n) = false := by
  simp only [BitVec.ult, decide_eq_false_iff_not]; intro hlt
  have := (bv64_sub_lt_iff (by omega) hc63 (by omega)).mp (BitVec.lt_def.mpr hlt); omega

private theorem close_byte_v5 {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (curBs : List (BitVec 8)) (b : BitVec 8)
    (hvf : VecCapFacts vecPtr bufPtr cap) (hle : curBs.length + 1 ≤ cap) :
    (ptsTo vecPtr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
      ptsTo (vecPtr + 8#64) .full (leBytes64 bufPtr) ∗
      ptsTo (vecPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 curBs.length + 1#64)) ∗
      ptsTo bufPtr .full curBs ∗ ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full [b] ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + 1)) (cap - (curBs.length + 1))) ⊢
      SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ [b]) :=
  spqrByteVecCapOwn_close_byte curBs b hvf hle

private theorem close_slice_v5 {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (curBs fbs : List (BitVec 8)) (hpos : 0 < cap)
    (hvf : VecCapFacts vecPtr bufPtr cap) (hle : curBs.length + fbs.length ≤ cap) :
    (ptsTo vecPtr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
      ptsTo (vecPtr + 8#64) .full (leBytes64 bufPtr) ∗
      ptsTo (vecPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 curBs.length + BitVec.ofNat 64 fbs.length)) ∗
      ptsTo bufPtr .full curBs ∗ ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full fbs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + fbs.length))
        (cap - (curBs.length + fbs.length))) ⊢
      SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ fbs) :=
  spqrByteVecCapOwn_close_slice curBs fbs hpos hvf hle

private theorem twoVec_unpack (block : BitVec 64 → Nat → SepProp)
    (msgPtr : BitVec 64) (dq : Dfrac) (v1 v2 : List (BitVec 8)) :
    (SpqrByteVecOwn block msgPtr dq v1 ∗ SpqrByteVecOwn block (msgPtr + 24#64) dq v2) ⊢
      ∃ₛ cap1 : Nat, ∃ₛ bufPtr1 : BitVec 64, ∃ₛ cap2 : Nat, ∃ₛ bufPtr2 : BitVec 64,
        ⌜VecHdrFacts msgPtr bufPtr1 cap1 v1 ∧ VecHdrFacts (msgPtr + 24#64) bufPtr2 cap2 v2⌝ ∗
        TwoVecFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 v1 v2 := by
  unfold SpqrByteVecOwn LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own TwoVecFrame VecBody
  rw [show msgPtr + 24#64 + 8#64 = msgPtr + 32#64 by rw [BitVec.add_assoc]; rfl,
      show msgPtr + 24#64 + 16#64 = msgPtr + 40#64 by rw [BitVec.add_assoc]; rfl]
  ipm enter as [[exists cap1, exists bufPtr1, [pure hp1, h1c, h1p, h1l, h1b]],
                [exists cap2, exists bufPtr2, [pure hp2, h2c, h2p, h2l, h2b]]]
  ipm goal exists cap1; ipm goal exists bufPtr1; ipm goal exists cap2; ipm goal exists bufPtr2
  ipm goal split; · exact ⟨hp1, hp2⟩
  ipm frame!

private def encodeVarintV4Spec (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (val : BitVec 64) (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 1 2 1
    (fun
      | [x0, x1] =>
        ⌜x0 = val ∧ x1 = vecPtr ∧ bs.length + (encodeVarint val).length ≤ cap⌝ ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap bs
      | _ => ⌜False⌝)
    (fun _ _ => SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeVarint val))

private def memcpyV4Spec (dq : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 2 3 1
    (fun
      | [dst, src, len] =>
        ⌜srcBs.length = len.toNat ∧ dst.toNat + srcBs.length ≤ 2 ^ 64 ∧
          src.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst srcBs.length ∗ ptsTo src dq srcBs
      | _ => ⌜False⌝)
    (fun
      | [dst, src, _], [r0] => ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜r0 = dst⌝
      | _, _ => ⌜False⌝)

private def authDirStackOf : SymId → Nat | 5 => 112 | _ => 48

private def authDirExt (pl : LinkPlacement) (entryId : AtomId) (sym2Addr : BitVec 64)
    (ccTable : CallConvTable Arm64Loc) (vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (cap : Nat) : Arm64EnvCtx where
  symAddr
    | 0 => pl.atomAddr ratchetEncodeVarintAtom.id
    | 1 => pl.symAddr "memcpy"
    | 2 => sym2Addr
    | 3 => pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflow"
    | 4 => pl.atomAddr { unit := "libsignal_cli_ratchet", idx := 38 }
    | 5 => pl.atomAddr entryId
    | _ => 0#64
  calls := fun sym cc spec =>
    (sym = 0 ∧ cc = 1 ∧ ∃ val curBs, spec = encodeVarintV4Spec vecPtr bufPtr cap val curBs) ∨
    (sym = 1 ∧ cc = 2 ∧ ∃ srcBs, spec = memcpyV4Spec dq srcBs)
  callsInd := fun _ _ _ => False
  callConvs := ccTable

private theorem authDirExtSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (entryId : AtomId) (sym2Addr : BitVec 64)
    (ccTable : CallConvTable Arm64Loc) (vecPtr bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat)
    (hcc1 : ccTable.lookup 1 = some (ProofLib.Arm64.V4.aapcs64CallConv 2 1 0 0 false))
    (hcc2 : ccTable.lookup 2 = some (ProofLib.Arm64.V4.aapcs64CallConv 3 1 0 0 false))
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    Arm64ExtSound onExit ctx (authDirExt pl entryId sym2Addr ccTable vecPtr bufPtr dq cap) authDirStackOf .sysv := by
  intro _ _ _ _ _ hCall hCc hSig
  rcases hCall with ⟨rfl, rfl, val, curBs, rfl⟩ | ⟨rfl, rfl, srcBs, rfl⟩
  · dsimp only [authDirExt] at hCc; rw [hcc1] at hCc
    cases Option.some.inj hCc; cases Option.some.inj hSig
    exact fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 2) (nRets := 1) (stackNeed := 48)
      (by simp [prostEncodeVarintCapSpec])
      (fun _ => by dsimp only [aapcs64GprVals, prostEncodeVarintCapSpec]; exact Entails.rfl)
      (fun _ _ => by dsimp only [aapcs64GprVals, prostEncodeVarintCapSpec]; exact Entails.rfl)
      (ratchet_encode_varint_cap_code_ok (onExit := onExit) val vecPtr bufPtr cap curBs
        (ctx_encode_varint hctx))
  · dsimp only [authDirExt] at hCc; rw [hcc2] at hCc
    cases Option.some.inj hCc; cases Option.some.inj hSig
    exact fnSpecAt_of_abiCallOk_gpr (ccId := 2) (nArgs := 3) (nRets := 1) (stackNeed := 48)
      (by simp [memcpyUninitSpec])
      (fun rb => by
        dsimp only [memcpyUninitSpec]
        change (⌜srcBs.length = rb.x2.toNat ∧ rb.x0.toNat + srcBs.length ≤ 2 ^ 64 ∧
          rb.x1.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗ ptsToUninit rb.x0 srcBs.length ∗ ptsTo rb.x1 dq srcBs) ⊢ _
        ipm enter as [pure hp, hu, hs]; rcases hp with ⟨hlen, _, _⟩; rw [← hlen]; ipm frame!)
      (fun _ _ => by dsimp only [aapcs64GprVals, memcpyUninitSpec]; exact Entails.rfl)
      (ctx_memcpy_uninit_ok (onExit := onExit) dq srcBs hpl hctx)

private def hintsSym2Addr (pl : LinkPlacement) (h : ProofLib.Arm64.V4.Arm64AtomHints) : BitVec 64 :=
  match h.syms with
  | d :: _ => pl.resolveTarget d.target d.addend
  | [] => 0#64

/-! ## 2. `Authenticator::encode` Pre-Reserved (`msg_enc_authenticator_cap_atom_ok`) -/

private def authPre (a : ProtoAuthenticator) : List (BitVec 8) :=
  encodeVarint (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length) ++ ProtoAuthenticator.encodeRaw a

private theorem auth_pack (block : BitVec 64 → Nat → SepProp)
    (msgPtr bufPtr1 bufPtr2 : BitVec 64) (dq : Dfrac) (cap1 cap2 : Nat) (a : ProtoAuthenticator)
    (hmsg48 : msgPtr.toNat + 48 ≤ 2 ^ 64) (hp1 : VecHdrFacts msgPtr bufPtr1 cap1 a.rootKey)
    (hp2 : VecHdrFacts (msgPtr + 24#64) bufPtr2 cap2 a.macKey) :
    TwoVecFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey ⊢
      ProtoAuthenticatorOwn block msgPtr dq a :=
  pure_sepConj_intro_left hmsg48
    (twoVec_pack block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey hp1 hp2)

private def authProg : MidProg :=
  MidProg.add MidProg.empty 5
    { fn := cliMsgEncAuthenticator_l2, cc := 0
      abPred := FrameChunksAbLayout cliMsgEncAuthenticator_hints.frameSize
        cliMsgEncAuthenticator_hints.chunks }

private def authExt (pl : LinkPlacement) (vecPtr bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat) : Arm64EnvCtx :=
  authDirExt pl msgEncAuthenticatorAtom.id (hintsSym2Addr pl cliMsgEncAuthenticator_hints)
    cliMsgEncAuthenticator_ccTable vecPtr bufPtr dq cap

private theorem authLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vecPtr bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    Arm64ProgLinked onExit ctx authProg (authExt pl vecPtr bufPtr dq cap) authDirStackOf .sysv := by
  have hcode := ctx_msg_enc_auth hctx
  have hven : ctx ⊢ AtomVeneersLoaded msgEncAuthenticatorAtom pl :=
    Entails.trans (AtomSep.affine_elim ctx)
      (atomVeneersLoaded_of_noVeneers (hpl.no_veneers msgEncAuthenticatorAtom.id))
  refine arm64ProgLinked_add (arm64ProgLinked_empty
      (authDirExtSound msgEncAuthenticatorAtom.id (hintsSym2Addr pl cliMsgEncAuthenticator_hints)
        cliMsgEncAuthenticator_ccTable vecPtr bufPtr dq cap rfl rfl hpl hctx))
    (by rfl) fun envCtx hSym _ _ hFn => ?_
  refine cliMsgEncAuthenticator_lowerSoundWith onExit pl ctx envCtx 48 (fun _ => 48) hcode hven
    (fun _ _ => Nat.le_refl _) ?_ ?_
  · intro desc calleeCc sig spec hMem hCc hSig hCall
    simp only [cliMsgEncAuthenticator_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by
        dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] at *
        simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        first | exact hFn 0 1 calleeCc sig spec hCc hSig hCall
              | exact hFn 1 2 calleeCc sig spec hCc hSig hCall
              | exact hFn 3 3 calleeCc sig spec hCc hSig hCall
              | exact hFn 4 2 calleeCc sig spec hCc hSig hCall⟩
  · intro desc hMem
    rw [hSym]
    simp only [cliMsgEncAuthenticator_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl; rfl

private theorem auth_blk8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr bufPtr1 bufPtr2 : BitVec 64)
    (dq : Dfrac) (cap1 cap2 cap : Nat) (a : ProtoAuthenticator)
    (curBs outFull : List (BitVec 8)) (retVal : BitVec 64)
    (ab : ProofLib.V4.AllocaId → BitVec 64)
    (hmsg48 : msgPtr.toNat + 48 ≤ 2 ^ 64)
    (hp1 : VecHdrFacts msgPtr bufPtr1 cap1 a.rootKey)
    (hp2 : VecHdrFacts (msgPtr + 24#64) bufPtr2 cap2 a.macKey)
    (hfit_m : curBs.length + (encodeBytesField 2#32 a.macKey).length ≤ cap)
    (hout : curBs ++ encodeBytesField 2#32 a.macKey = outFull) :
    let ext := authExt pl vecPtr bufPtr dq cap
    let post : List Val → SepProp := fun rets =>
      matchGprList 1 rets (fun _ =>
        ProtoAuthenticatorOwn block msgPtr dq a ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull)
    let bctx : MidBlockCtx arm64V4Arch .erased :=
      { prog := authProg, ext := ext, cfg := { tlsBase := 0#64 },
        fn := cliMsgEncAuthenticator_l2, ab := ab, post := post, onExit := fun o _ => onExit o }
    (TwoVecFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap curBs) ⊢
      bctx.wpBlk 8 [.int .w64 retVal, .int .w64 vecPtr, .int .w64 msgPtr,
        .int .w64 (BitVec.ofNat 64 a.macKey.length)] := by
  intro ext post bctx
  have ⟨_, hm2_le, hm2_63, _, hm2_bd⟩ := hp2
  prog_steps_block
  prog_branch
  · next hbr_m =>
    have hm_nil : a.macKey = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hbr_m)
    rw [hm_nil, encodeBytesField_nil, List.append_nil] at hout; subst hout
    prog_steps
    simp only [bctx, post, matchGprList]
    ipm enter as [h2v, hcap]
    ipm have ha consuming [h2v] by auth_pack block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a hmsg48 hp1 hp2
    ipm frame!
  · next hbr_m =>
    have hm_ne : a.macKey ≠ [] := by intro h; simp [h] at hbr_m
    rcases bytesField_split encodeKey_2_lenDelim hm_ne (curBs := curBs) (rem := 0) (cap := cap)
      (by omega) with ⟨hm_pos, henc_m, hfit_s⟩
    have hc0 : cap ≠ 0 := by omega
    unfold SpqrByteVecCapOwn TwoVecFrame; rw [ite_eq_right hc0]
    ipm enter as [h2v, [pure hvf, hvCap, hvPtr, hvLen, hvBs, hvUn]]
    rcases hvf with ⟨hv24, _, hc63, hbne, hbbd⟩
    ipm ctx unfold [ptsToU64]; ipm exit
    prog_steps_block
    prog_branch_false by
      exact Bool.eq_false_iff.mpr fun h => bv64_cap_ne_len (by omega : curBs.length < cap) hc63 (beq_iff_eq.mp h)
    rw [uninit_split_at bufPtr curBs.length 1 cap (by omega) hbbd]
    prog_steps_block
    rw [show Val.encodeLE .w8 (.int .w8 0x12#8) = [0x12#8] from rfl,
        show Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 curBs.length + 1#64)) =
          leBytes64 (BitVec.ofNat 64 curBs.length + 1#64) from rfl]
    ipm enter as [hbyte, hlen', _, [[[h2v, hvCap'], hvPtr'], hvBs'], hun']
    ipm have hvec' consuming [hvCap', hvPtr', hlen', hvBs', hbyte, hun'] by
      close_byte_v5 curBs 0x12#8 ⟨hv24, hc63, hbne, hbbd⟩ (by omega)
    ipm exit
    prog_ext_call! (Or.inl ⟨rfl, rfl, BitVec.ofNat 64 a.macKey.length, curBs ++ [0x12#8], rfl⟩ : ext.calls 0 1 _) => _rv
    · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
    let midBs := (curBs ++ [0x12#8]) ++ encodeVarint (BitVec.ofNat 64 a.macKey.length)
    have hmid_len : midBs.length = curBs.length + 1 + (encodeVarint (BitVec.ofNat 64 a.macKey.length)).length := by
      simp only [midBs, List.length_append, List.length_singleton]
    change (SpqrByteVecCapOwn vecPtr bufPtr cap midBs ∗ _) ⊢ _
    unfold SpqrByteVecCapOwn; rw [ite_eq_right hc0]
    ipm enter as [[pure _, hmCap, hmPtr, hmLen, hmBs, hmUn], hrest]
    ipm ctx unfold [ptsToU64]; ipm exit
    prog_steps_block
    prog_branch_false by exact bv64_sub_ult_false (used := midBs.length) (cap := cap) (n := a.macKey.length) (by omega) hc63
    have hbody2 := vecBody_of_pos block bufPtr2 dq cap2 a.macKey (by omega) hm2_le
    rw [hbody2, uninit_split_at bufPtr midBs.length a.macKey.length cap (by omega) hbbd]
    prog_steps_block
    have hlen_nat := bv64_len_toNat hm2_le hm2_63
    prog_ext_call! (Or.inr ⟨rfl, rfl, a.macKey, rfl⟩ : ext.calls 1 2 _) => _rm
    · exact ⟨hlen_nat.symm, by rw [← hlen_nat]; exact bv64_dst_bound (used := midBs.length) (by omega) (by omega) hc63 hbbd,
        by omega⟩
    prog_steps_block; prog_steps
    rw [show Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 midBs.length + BitVec.ofNat 64 a.macKey.length)) =
          leBytes64 (BitVec.ofNat 64 midBs.length + BitVec.ofNat 64 a.macKey.length) from rfl]
    simp only [bctx, post, matchGprList]
    ipm enter as [hmLen', [hmDst, hmSrc, pure _], _, [[[hmCap', hmPtr'], hmBs'], hmUn'], _, h1c, h1p, h1l, h1b, h2c, h2p, h2l, h2ex]
    ipm have hvecOut consuming [hmCap', hmPtr', hmLen', hmBs', hmDst, hmUn'] by
      close_slice_v5 midBs a.macKey (by omega) ⟨hv24, hc63, hbne, hbbd⟩ (by omega)
    rw [show midBs ++ a.macKey = outFull by simp only [midBs, ← hout, henc_m, List.append_assoc]]
    ipm have h2b' := combine [hmSrc, h2ex]; rw [← hbody2]
    ipm have ha consuming [h1c, h1p, h1l, h1b, h2c, h2p, h2l, h2b'] by
      auth_pack block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a hmsg48 hp1 hp2
    ipm frame!

private theorem auth_blk4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr bufPtr1 bufPtr2 : BitVec 64)
    (dq : Dfrac) (cap1 cap2 cap : Nat) (a : ProtoAuthenticator)
    (bs1 outFull : List (BitVec 8)) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (hmsg48 : msgPtr.toNat + 48 ≤ 2 ^ 64)
    (hp1 : VecHdrFacts msgPtr bufPtr1 cap1 a.rootKey)
    (hp2 : VecHdrFacts (msgPtr + 24#64) bufPtr2 cap2 a.macKey)
    (hfit_rem : bs1.length + (authPre a).length ≤ cap)
    (hout : bs1 ++ authPre a = outFull) :
    let ext := authExt pl vecPtr bufPtr dq cap
    let post : List Val → SepProp := fun rets =>
      matchGprList 1 rets (fun _ =>
        ProtoAuthenticatorOwn block msgPtr dq a ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull)
    let bctx : MidBlockCtx arm64V4Arch .erased :=
      { prog := authProg, ext := ext, cfg := { tlsBase := 0#64 },
        fn := cliMsgEncAuthenticator_l2, ab := ab, post := post, onExit := fun o _ => onExit o }
    (TwoVecFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap bs1) ⊢
      bctx.wpBlk 4 [.int .w64 (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length),
        .int .w64 vecPtr, .int .w64 msgPtr,
        .int .w64 (BitVec.ofNat 64 a.macKey.length), .int .w64 (BitVec.ofNat 64 a.rootKey.length)] := by
  intro ext post bctx
  have ⟨_, hm1_le, hm1_63, _, hm1_bd⟩ := hp1
  have hfit_v : bs1.length + (encodeVarint (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length)).length +
      (ProtoAuthenticator.encodeRaw a).length ≤ cap := by
    simp only [authPre, List.length_append] at hfit_rem; omega
  prog_steps_block
  prog_ext_call! (Or.inl ⟨rfl, rfl, BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length, bs1, rfl⟩ : ext.calls 0 1 _) => rvLen
  · exact ⟨rfl, rfl, by omega⟩
  let bs2 := bs1 ++ encodeVarint (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length)
  have hbs2_len : bs2.length = bs1.length + (encodeVarint (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length)).length :=
    List.length_append
  have hraw_def : ProtoAuthenticator.encodeRaw a = encodeBytesField 1#32 a.rootKey ++ encodeBytesField 2#32 a.macKey := rfl
  have hraw_len_sp : (ProtoAuthenticator.encodeRaw a).length =
      (encodeBytesField 1#32 a.rootKey).length + (encodeBytesField 2#32 a.macKey).length := by rw [hraw_def, List.length_append]
  change (SpqrByteVecCapOwn vecPtr bufPtr cap bs2 ∗ _) ⊢ _
  prog_steps_block
  prog_branch
  · next hbr_r =>
    have hr_nil : a.rootKey = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hbr_r)
    have hraw_r0 : ProtoAuthenticator.encodeRaw a = encodeBytesField 2#32 a.macKey := by
      rw [hraw_def, hr_nil, encodeBytesField_nil, List.nil_append]
    have hr0_len : (encodeBytesField 1#32 a.rootKey).length = 0 := by simp [hr_nil, encodeBytesField_nil]
    refine Entails.trans ?_
      (auth_blk8 block msgPtr vecPtr bufPtr bufPtr1 bufPtr2 dq cap1 cap2 cap a bs2 outFull rvLen ab
        hmsg48 hp1 hp2 (by omega)
        (by simp only [bs2, authPre, ← hout, List.append_assoc]; rw [← hraw_r0]))
    ipm frame!
  · next hbr_r =>
    have hr_ne : a.rootKey ≠ [] := by intro h; simp [h] at hbr_r
    rcases bytesField_split encodeKey_1_lenDelim hr_ne (curBs := bs2)
        (rem := (encodeBytesField 2#32 a.macKey).length) (cap := cap) (by omega) with ⟨hr_pos, henc_r, hfit_s⟩
    have hc0 : cap ≠ 0 := by omega
    unfold SpqrByteVecCapOwn TwoVecFrame; rw [ite_eq_right hc0]
    ipm enter as [[pure hvf, hvCap, hvPtr, hvLen, hvBs, hvUn], h2v]
    rcases hvf with ⟨hv24, _, hc63, hbne, hbbd⟩
    ipm ctx unfold [ptsToU64]; ipm exit
    prog_steps_block
    prog_branch_false by
      exact Bool.eq_false_iff.mpr fun h => bv64_cap_ne_len (by omega : bs2.length < cap) hc63 (beq_iff_eq.mp h)
    rw [uninit_split_at bufPtr bs2.length 1 cap (by omega) hbbd]
    prog_steps_block
    rw [show Val.encodeLE .w8 (.int .w8 0x0a#8) = [0x0a#8] from rfl,
        show Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 bs2.length + 1#64)) =
          leBytes64 (BitVec.ofNat 64 bs2.length + 1#64) from rfl]
    ipm enter as [hbyte, hlen', _, [[[hvCap', hvPtr'], hvBs'], hun'], h2v]
    ipm have hvec' consuming [hvCap', hvPtr', hlen', hvBs', hbyte, hun'] by
      close_byte_v5 bs2 0x0a#8 ⟨hv24, hc63, hbne, hbbd⟩ (by omega)
    ipm exit
    prog_ext_call! (Or.inl ⟨rfl, rfl, BitVec.ofNat 64 a.rootKey.length, bs2 ++ [0x0a#8], rfl⟩ : ext.calls 0 1 _) => _rv
    · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
    let midBs := (bs2 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 a.rootKey.length)
    have hmid_len : midBs.length = bs2.length + 1 + (encodeVarint (BitVec.ofNat 64 a.rootKey.length)).length := by
      simp only [midBs, List.length_append, List.length_singleton]
    change (SpqrByteVecCapOwn vecPtr bufPtr cap midBs ∗ _) ⊢ _
    unfold SpqrByteVecCapOwn; rw [ite_eq_right hc0]
    ipm enter as [[pure _, hmCap, hmPtr, hmLen, hmBs, hmUn], hrest]
    ipm ctx unfold [ptsToU64]; ipm exit
    prog_steps_block
    prog_branch_false by exact bv64_sub_ult_false (used := midBs.length) (cap := cap) (n := a.rootKey.length) (by omega) hc63
    have hbody1 := vecBody_of_pos block bufPtr1 dq cap1 a.rootKey (by omega) hm1_le
    rw [hbody1, uninit_split_at bufPtr midBs.length a.rootKey.length cap (by omega) hbbd]
    prog_steps_block
    have hlen_nat := bv64_len_toNat hm1_le hm1_63
    prog_ext_call! (Or.inr ⟨rfl, rfl, a.rootKey, rfl⟩ : ext.calls 1 2 _) => rm
    · exact ⟨hlen_nat.symm, by rw [← hlen_nat]; exact bv64_dst_bound (used := midBs.length) (by omega) (by omega) hc63 hbbd,
        by omega⟩
    prog_steps_block
    rw [show Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 midBs.length + BitVec.ofNat 64 a.rootKey.length)) =
          leBytes64 (BitVec.ofNat 64 midBs.length + BitVec.ofNat 64 a.rootKey.length) from rfl]
    let bsAfterR := midBs ++ a.rootKey
    have hout_after : bsAfterR ++ encodeBytesField 2#32 a.macKey = outFull := by
      simp only [bsAfterR, midBs, bs2, authPre, ← hout, List.append_assoc]
      congr 2; rw [hraw_def, henc_r]; simp only [List.append_assoc]
    ipm enter as [hmLen', [hmDst, hmSrc, pure _], _, [[[hmCap', hmPtr'], hmBs'], hmUn'], _, h1c, h1p, h1l, h1ex, h2c, h2p, h2l, h2b]
    ipm have hvecOut consuming [hmCap', hmPtr', hmLen', hmBs', hmDst, hmUn'] by
      close_slice_v5 midBs a.rootKey (by omega) ⟨hv24, hc63, hbne, hbbd⟩ (by omega)
    ipm have h1b' := combine [hmSrc, h1ex]; rw [← hbody1]
    ipm goal apply by (auth_blk8 block msgPtr vecPtr bufPtr bufPtr1 bufPtr2 dq cap1 cap2 cap a
      bsAfterR outFull rm ab hmsg48 hp1 hp2
      (by dsimp only [bsAfterR]; rw [List.length_append, hmid_len]; omega) hout_after)
    ipm ctx unfold [TwoVecFrame]; ipm frame!

/-- Pre-reserved `prost::encoding::message::encode<Authenticator, Vec<u8>>` (`msgEncAuthenticatorAtom`, `147i`). -/
public theorem msg_enc_authenticator_cap_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (a : ProtoAuthenticator) (cap : Nat) (bs : List (BitVec 8))
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr msgEncAuthenticatorAtom.id) ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (ProtoAuthenticatorOwn block msgPtr dq a)
        (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) cap bs 112) := by
  let ext := authExt pl vecPtr bufPtr dq cap
  refine abiCallOk_of_wpProgCall_gpr (P := authProg) (ext := ext) (tp := 0#64)
    (stackOf := authDirStackOf) (sym := 5) (ccId := 0) (nArgs := 2) (nRets := 1)
    (authLinked vecPtr bufPtr dq cap hpl hctx) (by rfl)
    (by simp [authDirStackOf, prostMsgEncodeFixedTagCapSpec])
    (fun
      | [x0, x1] =>
        ⌜x0 = msgPtr ∧ x1 = vecPtr ∧ bs.length + (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a).length ≤ cap⌝ ∗
        ProtoAuthenticatorOwn block msgPtr dq a ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs
      | _ => ⌜False⌝)
    (fun _ _ =>
      ProtoAuthenticatorOwn block msgPtr dq a ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a))
    (fun _ => by dsimp only [aapcs64GprVals, prostMsgEncodeFixedTagCapSpec]; exact Entails.rfl)
    (fun _ _ => by dsimp only [aapcs64GprVals, prostMsgEncodeFixedTagCapSpec]; exact Entails.rfl)
    ?_
  intro xs hlen
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hlen
  ipm enter as [_, hpre]; ipm exit
  prog_inline; intro ab _
  ipm enter as [_, pure hp, ha, hcapOwn]
  rcases hp with ⟨hx0, hx1, hfit⟩; subst a0 a1
  dsimp only [ProofLib.V4.wpFnTerm, List.map]
  rw [show cliMsgEncAuthenticator_l2.entry = 0 from rfl]
  have hmsg_eq : encodeMessage ProtoAuthenticator.encodeRaw 2#32 a = [0x12#8] ++ authPre a := by
    unfold encodeMessage authPre; rw [encodeKey_2_lenDelim, List.append_assoc]
  have hpre_pos : 0 < (authPre a).length := by
    have := encodeVarint_len_pos (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length)
    simp only [authPre, List.length_append]; omega
  have hmsg_len : (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a).length = 1 + (authPre a).length := by
    rw [hmsg_eq, List.length_append, List.length_singleton]
  have hraw_len_eq : (ProtoAuthenticator.encodeRaw a).length = authenticatorPBEncodedLen a :=
    authenticatorPBEncodedLen_eq_proto a
  have hc0 : cap ≠ 0 := by omega
  ipm have [pure hmsg48, h2raw] consuming [ha] by
    (show ProtoAuthenticatorOwn block msgPtr dq a ⊢
        ⌜msgPtr.toNat + 48 ≤ 2 ^ 64⌝ ∗ SpqrByteVecOwn block msgPtr dq a.rootKey ∗
          SpqrByteVecOwn block (msgPtr + 24#64) dq a.macKey by
      unfold ProtoAuthenticatorOwn; exact Entails.rfl)
  ipm have [pure hvf, hvCap, hvPtr, hvLen, hvBs, hvUn] consuming [hcapOwn] by
    (show SpqrByteVecCapOwn vecPtr bufPtr cap bs ⊢
        ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) by
      unfold SpqrByteVecCapOwn; rw [ite_eq_right hc0]; exact Entails.rfl)
  rcases hvf with ⟨hv24, _, hc63, hbne, hbbd⟩
  ipm have h2u consuming [h2raw] by twoVec_unpack block msgPtr dq a.rootKey a.macKey
  ipm have exists cap1, h2u from hyp h2u
  ipm have exists bufPtr1, h2u from hyp h2u
  ipm have exists cap2, h2u from hyp h2u
  ipm have exists bufPtr2, h2u from hyp h2u
  ipm have [pure hp12, h2v] from hyp h2u
  rcases hp12 with ⟨hp1, hp2⟩
  have ⟨_, hr_le, hr_63, _, _⟩ := hp1; have ⟨_, hm_le, hm_63, _, _⟩ := hp2
  have hr_lt63 : a.rootKey.length < 2 ^ 63 := by omega
  have hm_lt63 : a.macKey.length < 2 ^ 63 := by omega
  let bs1 := bs ++ [0x12#8]
  let outFull := bs ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a
  have hout1 : bs1 ++ authPre a = outFull := by dsimp only [bs1, outFull]; rw [hmsg_eq, List.append_assoc]
  have hfit_rem : bs1.length + (authPre a).length ≤ cap := by
    dsimp only [bs1]; rw [List.length_append, List.length_singleton]; rw [hmsg_len] at hfit; omega
  have hraw_lt64 : bytesFieldEncodedLen a.rootKey + bytesFieldEncodedLen a.macKey < 2 ^ 64 := by
    have : (ProtoAuthenticator.encodeRaw a).length < 2 ^ 63 := by simp only [authPre, List.length_append] at hfit_rem; omega
    rw [hraw_len_eq] at this; unfold authenticatorPBEncodedLen at this; omega
  ipm ctx unfold [TwoVecFrame, ptsToU64]; ipm exit
  prog_steps_block
  prog_branch_false by
    exact Bool.eq_false_iff.mpr fun h => bv64_cap_ne_len (by omega : bs.length < cap) hc63 (beq_iff_eq.mp h)
  rw [uninit_split_at bufPtr bs.length 1 cap (by omega) hbbd]
  prog_steps_block
  rw [show Val.encodeLE .w8 (.int .w8 0x12#8) = [0x12#8] from rfl,
      show Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 bs.length + 1#64)) =
        leBytes64 (BitVec.ofNat 64 bs.length + 1#64) from rfl]
  ipm enter as [hbyte, hlen', _, [[[[hvCap', hvPtr'], hvBs'], hun'], h1c, h1p, h1l, h1b, h2c, h2p, h2l, h2b]]
  ipm have hvec1 consuming [hvCap', hvPtr', hlen', hvBs', hbyte, hun'] by
    close_byte_v5 bs 0x12#8 ⟨hv24, hc63, hbne, hbbd⟩ (by omega)
  ipm have h2v' := combine [h1c, h1p, h1l, h1b, h2c, h2p, h2l, h2b]
  ipm exit
  have hblk3 : a.macKey ≠ [] →
      (TwoVecFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap bs1) ⊢
        ({ prog := authProg, ext := ext, cfg := { tlsBase := 0#64 }, fn := cliMsgEncAuthenticator_l2,
           ab := ab,
           post := fun rets => matchGprList 1 rets (fun _ =>
             ProtoAuthenticatorOwn block msgPtr dq a ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull),
           onExit := fun o _ => onExit o } : MidBlockCtx arm64V4Arch .erased).wpBlk 3
          [.int .w64 (BitVec.ofNat 64 bs.length), .int .w64 vecPtr, .int .w64 msgPtr,
           .int .w64 (BitVec.ofNat 64 a.macKey.length), .int .w64 (BitVec.ofNat 64 a.rootKey.length),
           .int .w64 (BitVec.ofNat 64 (bytesFieldEncodedLen a.rootKey))] := by
    intro hm_ne
    prog_steps_block
    rw [hw_bytes_len_v5 hm_ne hm_lt63]
    prog_branch_false by
      exact evalOvfPred_addU_false (a := bytesFieldEncodedLen a.macKey)
        (b := bytesFieldEncodedLen a.rootKey) (by omega)
    rw [bv64_ofNat_add (by omega), show bytesFieldEncodedLen a.macKey + bytesFieldEncodedLen a.rootKey =
      (ProtoAuthenticator.encodeRaw a).length by rw [hraw_len_eq]; unfold authenticatorPBEncodedLen; omega]
    exact auth_blk4 block msgPtr vecPtr bufPtr bufPtr1 bufPtr2 dq cap1 cap2 cap a bs1 outFull ab
      hmsg48 hp1 hp2 hfit_rem hout1
  have hblk14 : a.macKey = [] →
      (TwoVecFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap bs1) ⊢
        ({ prog := authProg, ext := ext, cfg := { tlsBase := 0#64 }, fn := cliMsgEncAuthenticator_l2,
           ab := ab,
           post := fun rets => matchGprList 1 rets (fun _ =>
             ProtoAuthenticatorOwn block msgPtr dq a ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull),
           onExit := fun o _ => onExit o } : MidBlockCtx arm64V4Arch .erased).wpBlk 14
          [.int .w64 (BitVec.ofNat 64 bs.length), .int .w64 vecPtr, .int .w64 msgPtr,
           .int .w64 (BitVec.ofNat 64 a.macKey.length), .int .w64 (BitVec.ofNat 64 a.rootKey.length),
           .int .w64 (BitVec.ofNat 64 (bytesFieldEncodedLen a.rootKey))] := by
    intro hm0
    prog_steps_block
    prog_branch_false by exact evalOvfPred_addU_false (a := 0) (b := bytesFieldEncodedLen a.rootKey) (by omega)
    rw [show BitVec.ofNat 64 (bytesFieldEncodedLen a.rootKey) =
      BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length by
      rw [hraw_len_eq]; unfold authenticatorPBEncodedLen; simp [hm0, bytesFieldEncodedLen]]
    exact auth_blk4 block msgPtr vecPtr bufPtr bufPtr1 bufPtr2 dq cap1 cap2 cap a bs1 outFull ab
      hmsg48 hp1 hp2 hfit_rem hout1
  prog_branch
  · next hbr_r =>
    have hr0 : a.rootKey = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hbr_r)
    have hrl0 : BitVec.ofNat 64 (bytesFieldEncodedLen a.rootKey) = 0#64 := by
      simp [hr0, bytesFieldEncodedLen]
    prog_steps_block
    prog_branch
    · next hbr_m =>
      have hm_ne : a.macKey ≠ [] := by intro h; simp [h] at hbr_m
      have h3 := hblk3 hm_ne; rw [hrl0] at h3
      refine Entails.trans ?_ h3; ipm ctx unfold [TwoVecFrame, ptsToU64]; ipm frame!
    · next hbr_m =>
      have hm0 : a.macKey = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hbr_m)
      have h14 := hblk14 hm0; rw [hrl0] at h14
      refine Entails.trans ?_ h14; ipm ctx unfold [TwoVecFrame, ptsToU64]; ipm frame!
  · next hbr_r =>
    have hr_ne : a.rootKey ≠ [] := by intro h; simp [h] at hbr_r
    prog_steps_block
    rw [hw_bytes_len_v5 hr_ne hr_lt63]
    prog_branch
    · next hbr_m =>
      have hm0 : a.macKey = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hbr_m)
      refine Entails.trans ?_ (hblk14 hm0); ipm ctx unfold [TwoVecFrame, ptsToU64]; ipm frame!
    · next hbr_m =>
      have hm_ne : a.macKey ≠ [] := by intro h; simp [h] at hbr_m
      refine Entails.trans ?_ (hblk3 hm_ne); ipm ctx unfold [TwoVecFrame, ptsToU64]; ipm frame!

/-! ## 3. `EpochDirection::encode` Pre-Reserved (`msg_enc_epoch_direction_cap_atom_ok`) -/

private def dirPre (ed : EpochDirectionPB) : List (BitVec 8) :=
  encodeVarint (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length) ++ EpochDirectionPB.encodeRaw ed

private abbrev DirMsgFrame (block : BitVec 64 → Nat → SepProp)
    (msgPtr bufPtr1 bufPtr2 : BitVec 64) (dq : Dfrac)
    (cap1 cap2 : Nat) (ed : EpochDirectionPB) (pad : List (BitVec 8)) : SepProp :=
  TwoVecFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed.next ed.prev ∗
  ptsToU32 (msgPtr + 48#64) dq ed.ctr ∗ ptsTo (msgPtr + 52#64) dq pad

private theorem dir_pack (block : BitVec 64 → Nat → SepProp)
    (msgPtr bufPtr1 bufPtr2 : BitVec 64) (dq : Dfrac)
    (cap1 cap2 : Nat) (ed : EpochDirectionPB) (pad : List (BitVec 8))
    (hpad : msgPtr.toNat + 0x38 ≤ 2 ^ 64 ∧ pad.length = 4) (hp1 : VecHdrFacts msgPtr bufPtr1 cap1 ed.next)
    (hp2 : VecHdrFacts (msgPtr + 24#64) bufPtr2 cap2 ed.prev) :
    DirMsgFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ⊢
      EpochDirectionPBOwn block msgPtr dq ed := by
  unfold DirMsgFrame EpochDirectionPBOwn
  refine Entails.trans ?_ (sepExists_intro _ pad)
  have h2 : TwoVecFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed.next ed.prev ⊢
      SpqrByteVecOwn block msgPtr dq ed.next ∗ SpqrByteVecOwn block (msgPtr + 24#64) dq ed.prev :=
    twoVec_pack block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed.next ed.prev hp1 hp2
  sep_rw [h2]; exact pure_sepConj_intro_left hpad (by sep_perm)

private def dirProg : MidProg :=
  MidProg.add MidProg.empty 5
    { fn := cliMsgEncEpochDir_l2, cc := 0
      abPred := FrameChunksAbLayout cliMsgEncEpochDir_hints.frameSize
        cliMsgEncEpochDir_hints.chunks }

private def dirExt (pl : LinkPlacement) (vecPtr bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat) : Arm64EnvCtx :=
  authDirExt pl msgEncEpochDirectionAtom.id (hintsSym2Addr pl cliMsgEncEpochDir_hints)
    cliMsgEncEpochDir_ccTable vecPtr bufPtr dq cap

private theorem dirLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vecPtr bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    Arm64ProgLinked onExit ctx dirProg (dirExt pl vecPtr bufPtr dq cap) authDirStackOf .sysv := by
  have hcode := ctx_msg_enc_dir hctx
  have hven : ctx ⊢ AtomVeneersLoaded msgEncEpochDirectionAtom pl :=
    Entails.trans (AtomSep.affine_elim ctx)
      (atomVeneersLoaded_of_noVeneers (hpl.no_veneers msgEncEpochDirectionAtom.id))
  refine arm64ProgLinked_add (arm64ProgLinked_empty
      (authDirExtSound msgEncEpochDirectionAtom.id (hintsSym2Addr pl cliMsgEncEpochDir_hints)
        cliMsgEncEpochDir_ccTable vecPtr bufPtr dq cap rfl rfl hpl hctx))
    (by rfl) fun envCtx hSym _ _ hFn => ?_
  refine cliMsgEncEpochDir_lowerSoundWith onExit pl ctx envCtx 48 (fun _ => 48) hcode hven
    (fun _ _ => Nat.le_refl _) ?_ ?_
  · intro desc calleeCc sig spec hMem hCc hSig hCall
    simp only [cliMsgEncEpochDir_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by
        dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] at *
        simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        first | exact hFn 0 1 calleeCc sig spec hCc hSig hCall
              | exact hFn 1 2 calleeCc sig spec hCc hSig hCall
              | exact hFn 3 3 calleeCc sig spec hCc hSig hCall
              | exact hFn 4 2 calleeCc sig spec hCc hSig hCall⟩
  · intro desc hMem
    rw [hSym]
    simp only [cliMsgEncEpochDir_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl; rfl

private theorem dir_blk11 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr bufPtr1 bufPtr2 : BitVec 64)
    (dq : Dfrac) (cap1 cap2 cap : Nat) (ed : EpochDirectionPB) (pad : List (BitVec 8))
    (curBs outFull : List (BitVec 8)) (retVal : BitVec 64)
    (ab : ProofLib.V4.AllocaId → BitVec 64)
    (hpad : msgPtr.toNat + 0x38 ≤ 2 ^ 64 ∧ pad.length = 4)
    (hp1 : VecHdrFacts msgPtr bufPtr1 cap1 ed.next)
    (hp2 : VecHdrFacts (msgPtr + 24#64) bufPtr2 cap2 ed.prev)
    (hfit_p : curBs.length + (encodeBytesField 3#32 ed.prev).length ≤ cap)
    (hout : curBs ++ encodeBytesField 3#32 ed.prev = outFull) :
    let ext := dirExt pl vecPtr bufPtr dq cap
    let post : List Val → SepProp := fun rets =>
      matchGprList 1 rets (fun _ =>
        EpochDirectionPBOwn block msgPtr dq ed ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull)
    let bctx : MidBlockCtx arm64V4Arch .erased :=
      { prog := dirProg, ext := ext, cfg := { tlsBase := 0#64 },
        fn := cliMsgEncEpochDir_l2, ab := ab, post := post, onExit := fun o _ => onExit o }
    (DirMsgFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap curBs) ⊢
      bctx.wpBlk 11 [.int .w64 retVal, .int .w64 vecPtr, .int .w64 msgPtr,
        .int .w64 (BitVec.ofNat 64 ed.prev.length)] := by
  intro ext post bctx
  have ⟨_, hm2_le, hm2_63, _, hm2_bd⟩ := hp2
  prog_steps_block
  prog_branch
  · next hbr_p =>
    have hp_nil : ed.prev = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hbr_p)
    rw [hp_nil, encodeBytesField_nil, List.append_nil] at hout; subst hout
    prog_steps
    simp only [bctx, post, matchGprList]
    ipm enter as [hdm, hcap]
    ipm have hed consuming [hdm] by dir_pack block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad hpad hp1 hp2
    ipm frame!
  · next hbr_p =>
    have hp_ne : ed.prev ≠ [] := by intro h; simp [h] at hbr_p
    rcases bytesField_split encodeKey_3_lenDelim hp_ne (curBs := curBs) (rem := 0) (cap := cap)
      (by omega) with ⟨hp_pos, henc_p, hfit_s⟩
    have hc0 : cap ≠ 0 := by omega
    unfold SpqrByteVecCapOwn DirMsgFrame TwoVecFrame; rw [ite_eq_right hc0]
    ipm enter as [[h2v, hctr, hpd], [pure hvf, hvCap, hvPtr, hvLen, hvBs, hvUn]]
    rcases hvf with ⟨hv24, _, hc63, hbne, hbbd⟩
    ipm ctx unfold [ptsToU64]; ipm exit
    prog_steps_block
    prog_branch_false by
      exact Bool.eq_false_iff.mpr fun h => bv64_cap_ne_len (by omega : curBs.length < cap) hc63 (beq_iff_eq.mp h)
    rw [uninit_split_at bufPtr curBs.length 1 cap (by omega) hbbd]
    prog_steps_block
    rw [show Val.encodeLE .w8 (.int .w8 0x1a#8) = [0x1a#8] from rfl,
        show Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 curBs.length + 1#64)) =
          leBytes64 (BitVec.ofNat 64 curBs.length + 1#64) from rfl]
    ipm enter as [hbyte, hlen', _, [[[[[h2v, hctr'], hpd'], hvCap'], hvPtr'], hvBs'], hun']
    ipm have hvec' consuming [hvCap', hvPtr', hlen', hvBs', hbyte, hun'] by
      close_byte_v5 curBs 0x1a#8 ⟨hv24, hc63, hbne, hbbd⟩ (by omega)
    ipm exit
    prog_ext_call! (Or.inl ⟨rfl, rfl, BitVec.ofNat 64 ed.prev.length, curBs ++ [0x1a#8], rfl⟩ : ext.calls 0 1 _) => _rv
    · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
    let midBs := (curBs ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 ed.prev.length)
    have hmid_len : midBs.length = curBs.length + 1 + (encodeVarint (BitVec.ofNat 64 ed.prev.length)).length := by
      simp only [midBs, List.length_append, List.length_singleton]
    change (SpqrByteVecCapOwn vecPtr bufPtr cap midBs ∗ _) ⊢ _
    unfold SpqrByteVecCapOwn; rw [ite_eq_right hc0]
    ipm enter as [[pure _, hmCap, hmPtr, hmLen, hmBs, hmUn], hrest]
    ipm ctx unfold [ptsToU64]; ipm exit
    prog_steps_block
    prog_branch_false by exact bv64_sub_ult_false (used := midBs.length) (cap := cap) (n := ed.prev.length) (by omega) hc63
    have hbody2 := vecBody_of_pos block bufPtr2 dq cap2 ed.prev (by omega) hm2_le
    rw [hbody2, uninit_split_at bufPtr midBs.length ed.prev.length cap (by omega) hbbd]
    prog_steps_block
    have hlen_nat := bv64_len_toNat hm2_le hm2_63
    prog_ext_call! (Or.inr ⟨rfl, rfl, ed.prev, rfl⟩ : ext.calls 1 2 _) => _rm
    · exact ⟨hlen_nat.symm, by rw [← hlen_nat]; exact bv64_dst_bound (used := midBs.length) (by omega) (by omega) hc63 hbbd,
        by omega⟩
    prog_steps_block; prog_steps
    rw [show Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 midBs.length + BitVec.ofNat 64 ed.prev.length)) =
          leBytes64 (BitVec.ofNat 64 midBs.length + BitVec.ofNat 64 ed.prev.length) from rfl]
    simp only [bctx, post, matchGprList]
    ipm enter as [hmLen', [hmDst, hmSrc, pure _], _, [[[hmCap', hmPtr'], hmBs'], hmUn'], _, [[h1c, h1p, h1l, h1b, h2c, h2p, h2l, h2ex], hctr'], hpd']
    ipm have hvecOut consuming [hmCap', hmPtr', hmLen', hmBs', hmDst, hmUn'] by
      close_slice_v5 midBs ed.prev (by omega) ⟨hv24, hc63, hbne, hbbd⟩ (by omega)
    rw [show midBs ++ ed.prev = outFull by simp only [midBs, ← hout, henc_p, List.append_assoc]]
    ipm have h2b' := combine [hmSrc, h2ex]; rw [← hbody2]
    ipm have h2v' := combine [h1c, h1p, h1l, h1b, h2c, h2p, h2l, h2b']
    ipm have hed consuming [h2v', hctr', hpd'] by
      dir_pack block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad hpad hp1 hp2
    ipm frame!

private theorem dir_blk7 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr bufPtr1 bufPtr2 : BitVec 64)
    (dq : Dfrac) (cap1 cap2 cap : Nat) (ed : EpochDirectionPB) (pad : List (BitVec 8))
    (curBs outFull : List (BitVec 8)) (retVal : BitVec 64)
    (ab : ProofLib.V4.AllocaId → BitVec 64)
    (hpad : msgPtr.toNat + 0x38 ≤ 2 ^ 64 ∧ pad.length = 4)
    (hp1 : VecHdrFacts msgPtr bufPtr1 cap1 ed.next)
    (hp2 : VecHdrFacts (msgPtr + 24#64) bufPtr2 cap2 ed.prev)
    (hfit_np : curBs.length + (encodeBytesField 2#32 ed.next).length + (encodeBytesField 3#32 ed.prev).length ≤ cap)
    (hout : curBs ++ encodeBytesField 2#32 ed.next ++ encodeBytesField 3#32 ed.prev = outFull) :
    let ext := dirExt pl vecPtr bufPtr dq cap
    let post : List Val → SepProp := fun rets =>
      matchGprList 1 rets (fun _ =>
        EpochDirectionPBOwn block msgPtr dq ed ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull)
    let bctx : MidBlockCtx arm64V4Arch .erased :=
      { prog := dirProg, ext := ext, cfg := { tlsBase := 0#64 },
        fn := cliMsgEncEpochDir_l2, ab := ab, post := post, onExit := fun o _ => onExit o }
    (DirMsgFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap curBs) ⊢
      bctx.wpBlk 7 [.int .w64 retVal, .int .w64 vecPtr, .int .w64 msgPtr,
        .int .w64 (BitVec.ofNat 64 ed.next.length), .int .w64 (BitVec.ofNat 64 ed.prev.length)] := by
  intro ext post bctx
  have ⟨_, hm1_le, hm1_63, _, hm1_bd⟩ := hp1
  prog_steps_block
  prog_branch
  · next hbr_n =>
    have hn_nil : ed.next = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hbr_n)
    exact dir_blk11 block msgPtr vecPtr bufPtr bufPtr1 bufPtr2 dq cap1 cap2 cap ed pad curBs outFull
      retVal ab hpad hp1 hp2
      (by rw [hn_nil, encodeBytesField_nil] at hfit_np; simpa using hfit_np)
      (by rw [hn_nil, encodeBytesField_nil, List.append_nil] at hout; exact hout)
  · next hbr_n =>
    have hn_ne : ed.next ≠ [] := by intro h; simp [h] at hbr_n
    rcases bytesField_split encodeKey_2_lenDelim hn_ne hfit_np with ⟨hn_pos, henc_n, hfit_s⟩
    have hc0 : cap ≠ 0 := by omega
    unfold SpqrByteVecCapOwn DirMsgFrame TwoVecFrame; rw [ite_eq_right hc0]
    ipm enter as [[h2v, hctr, hpd], [pure hvf, hvCap, hvPtr, hvLen, hvBs, hvUn]]
    rcases hvf with ⟨hv24, _, hc63, hbne, hbbd⟩
    ipm ctx unfold [ptsToU64]; ipm exit
    prog_steps_block
    prog_branch_false by
      exact Bool.eq_false_iff.mpr fun h => bv64_cap_ne_len (by omega : curBs.length < cap) hc63 (beq_iff_eq.mp h)
    rw [uninit_split_at bufPtr curBs.length 1 cap (by omega) hbbd]
    prog_steps_block
    rw [show Val.encodeLE .w8 (.int .w8 0x12#8) = [0x12#8] from rfl,
        show Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 curBs.length + 1#64)) =
          leBytes64 (BitVec.ofNat 64 curBs.length + 1#64) from rfl]
    ipm enter as [hbyte, hlen', _, [[[[[h2v, hctr'], hpd'], hvCap'], hvPtr'], hvBs'], hun']
    ipm have hvec' consuming [hvCap', hvPtr', hlen', hvBs', hbyte, hun'] by
      close_byte_v5 curBs 0x12#8 ⟨hv24, hc63, hbne, hbbd⟩ (by omega)
    ipm exit
    prog_ext_call! (Or.inl ⟨rfl, rfl, BitVec.ofNat 64 ed.next.length, curBs ++ [0x12#8], rfl⟩ : ext.calls 0 1 _) => _rv
    · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
    let midBs := (curBs ++ [0x12#8]) ++ encodeVarint (BitVec.ofNat 64 ed.next.length)
    have hmid_len : midBs.length = curBs.length + 1 + (encodeVarint (BitVec.ofNat 64 ed.next.length)).length := by
      simp only [midBs, List.length_append, List.length_singleton]
    change (SpqrByteVecCapOwn vecPtr bufPtr cap midBs ∗ _) ⊢ _
    unfold SpqrByteVecCapOwn; rw [ite_eq_right hc0]
    ipm enter as [[pure _, hmCap, hmPtr, hmLen, hmBs, hmUn], hrest]
    ipm ctx unfold [ptsToU64]; ipm exit
    prog_steps_block
    prog_branch_false by exact bv64_sub_ult_false (used := midBs.length) (cap := cap) (n := ed.next.length) (by omega) hc63
    have hbody1 := vecBody_of_pos block bufPtr1 dq cap1 ed.next (by omega) hm1_le
    rw [hbody1, uninit_split_at bufPtr midBs.length ed.next.length cap (by omega) hbbd]
    prog_steps_block
    have hlen_nat := bv64_len_toNat hm1_le hm1_63
    prog_ext_call! (Or.inr ⟨rfl, rfl, ed.next, rfl⟩ : ext.calls 1 2 _) => rm
    · exact ⟨hlen_nat.symm, by rw [← hlen_nat]; exact bv64_dst_bound (used := midBs.length) (by omega) (by omega) hc63 hbbd,
        by omega⟩
    prog_steps_block
    rw [show Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 midBs.length + BitVec.ofNat 64 ed.next.length)) =
          leBytes64 (BitVec.ofNat 64 midBs.length + BitVec.ofNat 64 ed.next.length) from rfl]
    let bsAfterN := midBs ++ ed.next
    ipm enter as [hmLen', [hmDst, hmSrc, pure _], _, [[[hmCap', hmPtr'], hmBs'], hmUn'], _, [[h1c, h1p, h1l, h1ex, h2c, h2p, h2l, h2b], hctr'], hpd']
    ipm have hvecOut consuming [hmCap', hmPtr', hmLen', hmBs', hmDst, hmUn'] by
      close_slice_v5 midBs ed.next (by omega) ⟨hv24, hc63, hbne, hbbd⟩ (by omega)
    ipm have h1b' := combine [hmSrc, h1ex]; rw [← hbody1]
    ipm goal apply by (dir_blk11 block msgPtr vecPtr bufPtr bufPtr1 bufPtr2 dq cap1 cap2 cap ed pad
      bsAfterN outFull rm ab hpad hp1 hp2
      (by dsimp only [bsAfterN]; rw [List.length_append, hmid_len]; omega)
      (by simp only [bsAfterN, midBs, ← hout, henc_n, List.append_assoc]))
    ipm ctx unfold [DirMsgFrame, TwoVecFrame]; ipm frame!

private theorem dir_blk4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr bufPtr1 bufPtr2 : BitVec 64)
    (dq : Dfrac) (cap1 cap2 cap : Nat) (ed : EpochDirectionPB) (pad : List (BitVec 8))
    (bs1 outFull : List (BitVec 8)) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (hpad : msgPtr.toNat + 0x38 ≤ 2 ^ 64 ∧ pad.length = 4)
    (hp1 : VecHdrFacts msgPtr bufPtr1 cap1 ed.next)
    (hp2 : VecHdrFacts (msgPtr + 24#64) bufPtr2 cap2 ed.prev)
    (hfit_rem : bs1.length + (dirPre ed).length ≤ cap)
    (hout : bs1 ++ dirPre ed = outFull) :
    let ext := dirExt pl vecPtr bufPtr dq cap
    let post : List Val → SepProp := fun rets =>
      matchGprList 1 rets (fun _ =>
        EpochDirectionPBOwn block msgPtr dq ed ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull)
    let bctx : MidBlockCtx arm64V4Arch .erased :=
      { prog := dirProg, ext := ext, cfg := { tlsBase := 0#64 },
        fn := cliMsgEncEpochDir_l2, ab := ab, post := post, onExit := fun o _ => onExit o }
    (DirMsgFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap bs1) ⊢
      bctx.wpBlk 4 [.int .w64 (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length),
        .int .w64 vecPtr, .int .w64 msgPtr, .int .w64 (ed.ctr.zeroExtend 64),
        .int .w64 (BitVec.ofNat 64 ed.next.length), .int .w64 (BitVec.ofNat 64 ed.prev.length)] := by
  intro ext post bctx
  have hfit_v : bs1.length + (encodeVarint (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length)).length +
      (EpochDirectionPB.encodeRaw ed).length ≤ cap := by
    simp only [dirPre, List.length_append] at hfit_rem; omega
  prog_steps_block
  prog_ext_call! (Or.inl ⟨rfl, rfl, BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length, bs1, rfl⟩ : ext.calls 0 1 _) => rvLen
  · exact ⟨rfl, rfl, by omega⟩
  let bs2 := bs1 ++ encodeVarint (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length)
  have hbs2_len : bs2.length = bs1.length + (encodeVarint (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length)).length :=
    List.length_append
  have hraw_def : EpochDirectionPB.encodeRaw ed =
      encodeUint32Field 1#32 ed.ctr ++ encodeBytesField 2#32 ed.next ++ encodeBytesField 3#32 ed.prev := rfl
  have hraw_len_sp : (EpochDirectionPB.encodeRaw ed).length =
      (encodeUint32Field 1#32 ed.ctr).length + (encodeBytesField 2#32 ed.next).length +
        (encodeBytesField 3#32 ed.prev).length := by rw [hraw_def, List.length_append, List.length_append]
  change (SpqrByteVecCapOwn vecPtr bufPtr cap bs2 ∗ _) ⊢ _
  prog_steps_block
  prog_branch
  · next hbr_c =>
    have hc0 : ed.ctr = 0#32 := beq_iff_eq.mp (by simpa using hbr_c)
    have hraw_c0 : EpochDirectionPB.encodeRaw ed = encodeBytesField 2#32 ed.next ++ encodeBytesField 3#32 ed.prev := by
      rw [hraw_def, hc0, encodeUint32Field_zero, List.nil_append]
    have hc0_len : (encodeUint32Field 1#32 ed.ctr).length = 0 := by simp [hc0, encodeUint32Field_zero]
    refine Entails.trans ?_
      (dir_blk7 block msgPtr vecPtr bufPtr bufPtr1 bufPtr2 dq cap1 cap2 cap ed pad bs2 outFull rvLen ab
        hpad hp1 hp2 (by omega)
        (by simp only [bs2, dirPre, ← hout, List.append_assoc]; congr 2; rw [hraw_c0]))
    ipm frame!
  · next hbr_c =>
    have hc_ne : ed.ctr ≠ 0#32 := beq_eq_false_iff_ne.mp (by simpa using hbr_c)
    have henc_c : encodeUint32Field 1#32 ed.ctr = [0x08#8] ++ encodeVarint (ed.ctr.zeroExtend 64) := by
      rw [encodeUint32Field_ne_zero 1#32 ed.ctr hc_ne, encodeKey_1_varint]
    have hc_len : (encodeUint32Field 1#32 ed.ctr).length = 1 + (encodeVarint (ed.ctr.zeroExtend 64)).length := by
      rw [henc_c, List.length_append, List.length_singleton]
    have _ := encodeVarint_len_pos (ed.ctr.zeroExtend 64)
    have hfit_split : bs2.length + 1 + (encodeVarint (ed.ctr.zeroExtend 64)).length +
        (encodeBytesField 2#32 ed.next).length + (encodeBytesField 3#32 ed.prev).length ≤ cap := by omega
    have hcap_ne0 : cap ≠ 0 := by omega
    unfold SpqrByteVecCapOwn; rw [ite_eq_right hcap_ne0]
    ipm enter as [[pure hvf, hvCap, hvPtr, hvLen, hvBs, hvUn], hdm]
    rcases hvf with ⟨hv24, _, hc63, hbne, hbbd⟩
    ipm ctx unfold [ptsToU64]; ipm exit
    prog_steps_block
    prog_branch_false by
      exact Bool.eq_false_iff.mpr fun h => bv64_cap_ne_len (by omega : bs2.length < cap) hc63 (beq_iff_eq.mp h)
    rw [uninit_split_at bufPtr bs2.length 1 cap (by omega) hbbd]
    prog_steps_block
    rw [show Val.encodeLE .w8 (.int .w8 0x08#8) = [0x08#8] from rfl,
        show Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 bs2.length + 1#64)) =
          leBytes64 (BitVec.ofNat 64 bs2.length + 1#64) from rfl]
    ipm enter as [hbyte, hlen', _, [[[hvCap', hvPtr'], hvBs'], hun'], hdm']
    ipm have hvec' consuming [hvCap', hvPtr', hlen', hvBs', hbyte, hun'] by
      close_byte_v5 bs2 0x08#8 ⟨hv24, hc63, hbne, hbbd⟩ (by omega)
    ipm exit
    prog_ext_call! (Or.inl ⟨rfl, rfl, ed.ctr.zeroExtend 64, bs2 ++ [0x08#8], rfl⟩ : ext.calls 0 1 _) => rc
    · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
    let bsAfterC := (bs2 ++ [0x08#8]) ++ encodeVarint (ed.ctr.zeroExtend 64)
    change (SpqrByteVecCapOwn vecPtr bufPtr cap bsAfterC ∗ _) ⊢ _
    dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
    refine Entails.trans ?_
      (dir_blk7 block msgPtr vecPtr bufPtr bufPtr1 bufPtr2 dq cap1 cap2 cap ed pad bsAfterC outFull rc ab
        hpad hp1 hp2
        (by dsimp only [bsAfterC]; simp only [List.length_append, List.length_singleton]; omega)
        (by simp only [bsAfterC, bs2, dirPre, ← hout, List.append_assoc]; congr 2; rw [hraw_def, henc_c]; simp only [List.append_assoc]))
    ipm frame!

/-- Pre-reserved `prost::encoding::message::encode<EpochDirection, Vec<u8>>` (`msgEncEpochDirectionAtom`, `169i`). -/
public theorem msg_enc_epoch_direction_cap_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32) (msgPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (ed : EpochDirectionPB) (cap : Nat) (bs : List (BitVec 8))
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr msgEncEpochDirectionAtom.id) ctx
      (prostMsgEncodeDynTagCapSpec tag msgPtr vecPtr bufPtr
        (EpochDirectionPBOwn block msgPtr dq ed)
        (encodeMessage EpochDirectionPB.encodeRaw tag ed) cap bs 112) := by
  let ext := dirExt pl vecPtr bufPtr dq cap
  refine abiCallOk_of_wpProgCall_gpr (P := dirProg) (ext := ext) (tp := 0#64)
    (stackOf := authDirStackOf) (sym := 5) (ccId := 0) (nArgs := 3) (nRets := 1)
    (dirLinked vecPtr bufPtr dq cap hpl hctx) (by rfl)
    (by simp [authDirStackOf, prostMsgEncodeDynTagCapSpec])
    (fun
      | [x0, x1, x2] =>
        ⌜x0.truncate 32 = tag ∧ x1 = msgPtr ∧ x2 = vecPtr ∧
          1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧
          bs.length + (encodeMessage EpochDirectionPB.encodeRaw tag ed).length ≤ cap⌝ ∗
        EpochDirectionPBOwn block msgPtr dq ed ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs
      | _ => ⌜False⌝)
    (fun _ _ =>
      EpochDirectionPBOwn block msgPtr dq ed ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage EpochDirectionPB.encodeRaw tag ed))
    (fun _ => by dsimp only [aapcs64GprVals, prostMsgEncodeDynTagCapSpec]; exact Entails.rfl)
    (fun _ _ => by dsimp only [aapcs64GprVals, prostMsgEncodeDynTagCapSpec]; exact Entails.rfl)
    ?_
  intro xs hlen
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at hlen
  ipm enter as [_, hpre]; ipm exit
  prog_inline; intro ab _
  ipm enter as [_, pure hp, hed, hcapOwn]
  rcases hp with ⟨hx0, hx1, hx2, _, _, hfit⟩; subst a1 a2
  dsimp only [ProofLib.V4.wpFnTerm, List.map]
  rw [show cliMsgEncEpochDir_l2.entry = 0 from rfl]
  have hmsg_eq : encodeMessage EpochDirectionPB.encodeRaw tag ed = encodeKey tag .lengthDelimited ++ dirPre ed := by
    unfold encodeMessage dirPre; rw [List.append_assoc]
  have hmsg_len : (encodeMessage EpochDirectionPB.encodeRaw tag ed).length =
      (encodeKey tag .lengthDelimited).length + (dirPre ed).length := by rw [hmsg_eq, List.length_append]
  have hraw_len_eq : (EpochDirectionPB.encodeRaw ed).length = epochDirectionPBEncodedLen ed :=
    epochDirectionPBEncodedLen_eq_proto ed
  let keyVal := ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64
  have hkey_enc : encodeVarint keyVal = encodeKey tag .lengthDelimited := rfl
  let bs1 := bs ++ encodeKey tag .lengthDelimited
  let outFull := bs ++ encodeMessage EpochDirectionPB.encodeRaw tag ed
  have hout1 : bs1 ++ dirPre ed = outFull := by dsimp only [bs1, outFull]; rw [hmsg_eq, List.append_assoc]
  have hfit_rem : bs1.length + (dirPre ed).length ≤ cap := by
    dsimp only [bs1]; rw [List.length_append]; rw [hmsg_len] at hfit; omega
  ipm ctx unfold [EpochDirectionPBOwn]
  ipm have [exists pad, [pure hpad, hv1, hv2, hctr, hpd]] from hyp hed
  ipm have h2u consuming [hv1, hv2] by twoVec_unpack block msgPtr dq ed.next ed.prev
  ipm have exists cap1, h2u from hyp h2u
  ipm have exists bufPtr1, h2u from hyp h2u
  ipm have exists cap2, h2u from hyp h2u
  ipm have exists bufPtr2, h2u from hyp h2u
  ipm have [pure hp12, h2v] from hyp h2u
  rcases hp12 with ⟨hp1, hp2⟩
  have ⟨_, hn_le, hn_63, _, _⟩ := hp1; have ⟨_, hp_le, hp_63, _, _⟩ := hp2
  have hn_lt63 : ed.next.length < 2 ^ 63 := by omega
  have hp_lt63 : ed.prev.length < 2 ^ 63 := by omega
  -- Extract cap < 2^63 before stepping
  ipm have [pure hc63_fact, hcapOwn'] consuming [hcapOwn] by
    (show SpqrByteVecCapOwn vecPtr bufPtr cap bs ⊢ ⌜cap < 2 ^ 63⌝ ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs by
      unfold SpqrByteVecCapOwn; ipm enter as [pure hv, hrest]; ipm goal split; · exact hv.2.2.1
      ipm goal split; · exact hv
      ipm goal exact hrest)
  have hraw_lt64' : epochDirectionPBEncodedLen ed < 2 ^ 64 := by
    have : (EpochDirectionPB.encodeRaw ed).length < 2 ^ 63 := by
      simp only [dirPre, List.length_append] at hfit_rem; omega
    rw [hraw_len_eq] at this; omega
  ipm ctx unfold [TwoVecFrame, ptsToU64, ptsToU32]; ipm exit
  prog_steps_block
  have hkey_eq : BitVec.zeroExtend 64 (2#32 ||| BitVec.truncate 32 a0 <<< (3 % 32)) = keyVal := by
    rw [hx0]; exact congrArg (BitVec.zeroExtend 64) (BitVec.or_comm _ _)
  rw [hkey_eq]
  prog_ext_call! (Or.inl ⟨rfl, rfl, keyVal, bs, rfl⟩ : ext.calls 0 1 _) => _rk
  · exact ⟨rfl, rfl, by rw [hkey_enc]; rw [hmsg_len] at hfit; omega⟩
  change (SpqrByteVecCapOwn vecPtr bufPtr cap bs1 ∗ _) ⊢ _
  prog_steps_block
  -- Helpers for blk 3, blk 18, blk 2, blk 17
  let bctx : MidBlockCtx arm64V4Arch .erased :=
    { prog := dirProg, ext := ext, cfg := { tlsBase := 0#64 }, fn := cliMsgEncEpochDir_l2,
      ab := ab,
      post := fun rets => matchGprList 1 rets (fun _ =>
        EpochDirectionPBOwn block msgPtr dq ed ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull),
      onExit := fun o _ => onExit o }
  have hblk3 : ed.prev ≠ [] →
      (DirMsgFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap bs1) ⊢
        bctx.wpBlk 3 [.int .w64 vecPtr, .int .w64 msgPtr, .int .w64 (ed.ctr.zeroExtend 64),
          .int .w64 (BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr + bytesFieldEncodedLen ed.next)),
          .int .w64 (BitVec.ofNat 64 ed.next.length), .int .w64 (BitVec.ofNat 64 ed.prev.length)] := by
    intro hp_ne
    prog_steps_block
    rw [hw_bytes_len_v5 hp_ne hp_lt63]
    prog_branch_false by
      exact evalOvfPred_addU_false (a := bytesFieldEncodedLen ed.prev)
        (b := u32VarintFieldEncodedLen ed.ctr + bytesFieldEncodedLen ed.next)
        (by unfold epochDirectionPBEncodedLen at hraw_lt64'; omega)
    rw [bv64_ofNat_add (by unfold epochDirectionPBEncodedLen at hraw_lt64'; omega),
        show bytesFieldEncodedLen ed.prev + (u32VarintFieldEncodedLen ed.ctr + bytesFieldEncodedLen ed.next) =
          (EpochDirectionPB.encodeRaw ed).length by rw [hraw_len_eq]; unfold epochDirectionPBEncodedLen; omega]
    exact dir_blk4 block msgPtr vecPtr bufPtr bufPtr1 bufPtr2 dq cap1 cap2 cap ed pad bs1 outFull ab
      hpad hp1 hp2 hfit_rem hout1
  have hblk18 : ed.prev = [] →
      (DirMsgFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap bs1) ⊢
        bctx.wpBlk 18 [.int .w64 vecPtr, .int .w64 msgPtr, .int .w64 (ed.ctr.zeroExtend 64),
          .int .w64 (BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr + bytesFieldEncodedLen ed.next)),
          .int .w64 (BitVec.ofNat 64 ed.next.length), .int .w64 (BitVec.ofNat 64 ed.prev.length)] := by
    intro hp0
    prog_steps_block
    prog_branch_false by
      exact evalOvfPred_addU_false (a := 0)
        (b := u32VarintFieldEncodedLen ed.ctr + bytesFieldEncodedLen ed.next)
        (by unfold epochDirectionPBEncodedLen at hraw_lt64'; omega)
    rw [show BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr + bytesFieldEncodedLen ed.next) =
        BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length by
      rw [hraw_len_eq]; unfold epochDirectionPBEncodedLen; simp [hp0, bytesFieldEncodedLen]]
    exact dir_blk4 block msgPtr vecPtr bufPtr bufPtr1 bufPtr2 dq cap1 cap2 cap ed pad bs1 outFull ab
      hpad hp1 hp2 hfit_rem hout1
  have hblk2 : ed.next ≠ [] →
      (DirMsgFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap bs1) ⊢
        bctx.wpBlk 2 [.int .w64 vecPtr, .int .w64 msgPtr, .int .w64 (ed.ctr.zeroExtend 64),
          .int .w64 (BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr)),
          .int .w64 (BitVec.ofNat 64 ed.next.length)] := by
    intro hn_ne
    unfold DirMsgFrame TwoVecFrame ptsToU64
    prog_steps_block
    rw [hw_bytes_len_v5 hn_ne hn_lt63,
        bv64_ofNat_add (by unfold epochDirectionPBEncodedLen at hraw_lt64'; omega),
        show bytesFieldEncodedLen ed.next + u32VarintFieldEncodedLen ed.ctr =
          u32VarintFieldEncodedLen ed.ctr + bytesFieldEncodedLen ed.next by omega]
    prog_branch
    · next hbr_p =>
      have hp0 : ed.prev = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hbr_p)
      refine Entails.trans ?_ (hblk18 hp0); ipm ctx unfold [DirMsgFrame, TwoVecFrame, ptsToU64]; ipm frame!
    · next hbr_p =>
      have hp_ne : ed.prev ≠ [] := by intro h; simp [h] at hbr_p
      refine Entails.trans ?_ (hblk3 hp_ne); ipm ctx unfold [DirMsgFrame, TwoVecFrame, ptsToU64]; ipm frame!
  have hblk17 : ed.next = [] →
      (DirMsgFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap bs1) ⊢
        bctx.wpBlk 17 [.int .w64 vecPtr, .int .w64 msgPtr, .int .w64 (ed.ctr.zeroExtend 64),
          .int .w64 (BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr)),
          .int .w64 (BitVec.ofNat 64 ed.next.length)] := by
    intro hn0
    unfold DirMsgFrame TwoVecFrame ptsToU64
    prog_steps_block
    have hsum0 : BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr) =
        BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr + bytesFieldEncodedLen ed.next) := by
      simp [hn0, bytesFieldEncodedLen]
    prog_branch
    · next hbr_p =>
      have hp_ne : ed.prev ≠ [] := by intro h; simp [h] at hbr_p
      have h3 := hblk3 hp_ne; rw [← hsum0] at h3
      refine Entails.trans ?_ h3; ipm ctx unfold [DirMsgFrame, TwoVecFrame, ptsToU64]; ipm frame!
    · next hbr_p =>
      have hp0 : ed.prev = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hbr_p)
      have h18 := hblk18 hp0; rw [← hsum0] at h18
      refine Entails.trans ?_ h18; ipm ctx unfold [DirMsgFrame, TwoVecFrame, ptsToU64]; ipm frame!
  prog_branch
  · next hbr_c =>
    have hc0 : ed.ctr = 0#32 := beq_iff_eq.mp (by simpa using hbr_c)
    have hcl0 : BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr) = 0#64 := by
      simp [hc0, u32VarintFieldEncodedLen]
    prog_steps_block
    prog_branch
    · next hbr_n =>
      have hn_ne : ed.next ≠ [] := by intro h; simp [h] at hbr_n
      have h2 := hblk2 hn_ne; rw [hcl0] at h2
      refine Entails.trans ?_ h2; ipm ctx unfold [DirMsgFrame, TwoVecFrame, ptsToU64, ptsToU32]; ipm frame!
    · next hbr_n =>
      have hn0 : ed.next = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hbr_n)
      have h17 := hblk17 hn0; rw [hcl0] at h17
      refine Entails.trans ?_ h17; ipm ctx unfold [DirMsgFrame, TwoVecFrame, ptsToU64, ptsToU32]; ipm frame!
  · next hbr_c =>
    have hc_ne : ed.ctr ≠ 0#32 := beq_eq_false_iff_ne.mp (by simpa using hbr_c)
    prog_steps_block
    rw [hw_u32_len_v5 hc_ne]
    prog_branch
    · next hbr_n =>
      have hn0 : ed.next = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hbr_n)
      refine Entails.trans ?_ (hblk17 hn0); ipm ctx unfold [DirMsgFrame, TwoVecFrame, ptsToU64, ptsToU32]; ipm frame!
    · next hbr_n =>
      have hn_ne : ed.next ≠ [] := by intro h; simp [h] at hbr_n
      refine Entails.trans ?_ (hblk2 hn_ne); ipm ctx unfold [DirMsgFrame, TwoVecFrame, ptsToU64, ptsToU32]; ipm frame!

end LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeAuthDir
