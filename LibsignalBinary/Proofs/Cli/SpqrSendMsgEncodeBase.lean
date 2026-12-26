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
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5MsgEncChainParamsDecomp
import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs
import LibsignalBinary.Proofs.Cli.SpqrSendVarint
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase

/-!
# SPQR `prost::encoding::message::encode` Specs, Base Helpers, & `ChainParams` (`Cli.SpqrSendMsgEncodeBase`)

Defines pre-reserved `AbiSpec` contracts, delegates pure/spatial helpers to `Spqr.ProtoEncodeMsgABase`,
and proves `msg_enc_chain_params_cap_atom_ok` (`msgEncChainParamsAtom`, `80i`) via ProofLib V5
(`MidProg`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Entails MachineRegs
  ptsTo ptsToU64 ptsToUninit Reaches
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (Val SymId V4CallSpec)
open ProofLib.Arm64.V4 (Arm64EnvCtx FrameChunksAbLayout arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg MidBlockCtx)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr fnSpecAt_of_abiCallOk_gpr aapcs64GprVals)
open CryptoVerification.LibsignalSpqrV1 (ChainParamsPB)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType encodeVarint encodeKey encodeUint32Field encodeBytesField encodeMessage
)
open CryptoVerification.SpqrV1.ProtoRepr (
  u32VarintFieldEncodedLen chainParamsPBEncodedLen
  u32VarintFieldEncodedLen_le_six chainParamsPBEncodedLen_eq_proto
)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  CliSpqrSendPlacement CliSpqrSendLoadedCtx
  ratchetEncodeVarintAtom msgEncChainParamsAtom msgEncAuthenticatorAtom msgEncEpochDirectionAtom
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SpqrByteVecCapOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (
  prostEncodeVarintCapSpec uninit_split_at encodeVarint_len_pos bv64_cap_ne_len
  ratchet_encode_varint_cap_code_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  hw_u32_field_len_64 bv64_ofNat_add
  encodeKey_1_varint encodeKey_2_varint encodeUint32Field_zero encodeUint32Field_ne_zero
)
open GeneratedLean.VDec.CliV5MsgEncChainParamsDecomp (
  cliMsgEncChainParams_ccTable cliMsgEncChainParams_hints
  cliMsgEncChainParams_l2 cliMsgEncChainParams_lowerSoundWith
)

/-! ## 1. `AbiSpec` Contracts (`@[simp]` `FrameX16` & `FrameX30`) -/

/-- Generic `prost::Message::encoded_len(&self @ x0) -> usize @ x0` contract. -/
@[expose] def prostEncodedLenSpec (selfPtr : BitVec 64) (ownPred : SepProp)
    (encLen stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = selfPtr ∧ encLen < 2 ^ 63⌝ ∗ ownPred
  post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 encLen⌝ ∗ ownPred

#derive_abi_frames prostEncodedLenSpec

/-- Pre-reserved `ChainParams::encode(tag @ w0, maxJump @ w1, maxOooKeys @ w2, vecPtr @ x3)`. -/
@[expose] def prostMsgEncodeChainParamsCapSpec (tag : BitVec 32) (p : ChainParamsPB)
    (vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = tag ∧ rb.x1.truncate 32 = p.maxJump ∧
      rb.x2.truncate 32 = p.maxOooKeys ∧ rb.x3 = vecPtr ∧
      1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧
      bs.length + (encodeMessage ChainParamsPB.encodeRaw tag p).length ≤ cap⌝ ∗
    SpqrByteVecCapOwn vecPtr bufPtr cap bs
  post := fun _ _ =>
    SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage ChainParamsPB.encodeRaw tag p)

#derive_abi_frames prostMsgEncodeChainParamsCapSpec

/-- Generic pre-reserved `message::encode` with hardcoded field tag (`x0 = msgPtr, x1 = vecPtr`). -/
@[expose] def prostMsgEncodeFixedTagCapSpec (msgPtr vecPtr bufPtr : BitVec 64)
    (ownPred : SepProp) (outBytes : List (BitVec 8)) (cap : Nat)
    (bs : List (BitVec 8)) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = msgPtr ∧ rb.x1 = vecPtr ∧ bs.length + outBytes.length ≤ cap⌝ ∗
    ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs
  post := fun _ _ => ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ outBytes)

#derive_abi_frames prostMsgEncodeFixedTagCapSpec

/-- Generic pre-reserved `message::encode` with dynamic field tag (`w0 = tag, x1 = msgPtr, x2 = vecPtr`). -/
@[expose] def prostMsgEncodeDynTagCapSpec (tag : BitVec 32) (msgPtr vecPtr bufPtr : BitVec 64)
    (ownPred : SepProp) (outBytes : List (BitVec 8)) (cap : Nat)
    (bs : List (BitVec 8)) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = tag ∧ rb.x1 = msgPtr ∧ rb.x2 = vecPtr ∧
      1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧ bs.length + outBytes.length ≤ cap⌝ ∗
    ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs
  post := fun _ _ => ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ outBytes)

#derive_abi_frames prostMsgEncodeDynTagCapSpec

/-! ## 2. Pure/Spatial Helpers (Delegated to `Spqr.ProtoEncodeMsgABase`) & Context Extractors -/

theorem countLeadingZeros64_bitvec_eq_clz (bv : BitVec 64) :
    BitVec.ofNat 64 (Arm64.countLeadingZeros bv) = bv.clz :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase.countLeadingZeros64_bitvec_eq_clz bv

theorem encodeBytesField_nil (tag : BitVec 32) : encodeBytesField tag [] = [] := rfl

abbrev VecCapFacts (vecPtr bufPtr : BitVec 64) (cap : Nat) : Prop :=
  vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64

theorem reaches_extract_vecCapFacts {onExit : ProcessOutcome → Prop}
    {pc vecPtr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    {A B C : SepProp} {post : BitVec 64 → SepProp}
    (hk : VecCapFacts vecPtr bufPtr cap →
      Reaches onExit pc (A ∗ B ∗ C ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs) post :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase.reaches_extract_vecCapFacts hk

theorem spqrByteVecCapOwn_drop_pure {vecPtr bufPtr : BitVec 64} (cap : Nat)
    (bs : List (BitVec 8)) (hpos : 0 < cap) :
    SpqrByteVecCapOwn vecPtr bufPtr cap bs ⊢
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase.spqrByteVecCapOwn_drop_pure cap bs hpos

theorem spqrByteVecCapOwn_close_byte {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (curBs : List (BitVec 8)) (b : BitVec 8)
    (hvf : VecCapFacts vecPtr bufPtr cap) (hle : curBs.length + 1 ≤ cap) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 curBs.length + 1#64) ∗
      ptsTo bufPtr .full curBs ∗ ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full [b] ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + 1)) (cap - (curBs.length + 1))) ⊢
      SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ [b]) :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase.spqrByteVecCapOwn_close_byte curBs b hvf hle

theorem spqrByteVecCapOwn_close_slice {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (curBs fbs : List (BitVec 8)) (hpos : 0 < cap)
    (hvf : VecCapFacts vecPtr bufPtr cap) (hle : curBs.length + fbs.length ≤ cap) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 curBs.length + BitVec.ofNat 64 fbs.length) ∗
      ptsTo bufPtr .full curBs ∗ ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full fbs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + fbs.length))
        (cap - (curBs.length + fbs.length))) ⊢
      SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ fbs) :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase.spqrByteVecCapOwn_close_slice curBs fbs hpos hvf hle

theorem ctx_encode_varint {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) : ctx ⊢ CodeAtomLoaded ratchetEncodeVarintAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

theorem ctx_msg_enc_cp {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) : ctx ⊢ CodeAtomLoaded msgEncChainParamsAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

theorem ctx_msg_enc_auth {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) : ctx ⊢ CodeAtomLoaded msgEncAuthenticatorAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

theorem ctx_msg_enc_dir {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) : ctx ⊢ CodeAtomLoaded msgEncEpochDirectionAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

/-! ## 3. `ChainParams::encode` Pre-Reserved (`msg_enc_chain_params_cap_atom_ok`, ProofLib V5) -/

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

private theorem zext32_or_one (v : BitVec 32) :
    BitVec.zeroExtend 64 (v ||| 1#32) = v.zeroExtend 64 ||| 1#64 := by
  ext i hi; simp [BitVec.getElem_or, BitVec.getElem_setWidth]

private theorem hw_u32_len_v5 {v : BitVec 32} (hv : v ≠ 0#32) :
    ((((((BitVec.ofNat 64 (ProofLib.V4.bvClz (BitVec.zeroExtend 64 (v ||| 1#32))) ^^^ 0x3f#64) +
        ((BitVec.ofNat 64 (ProofLib.V4.bvClz (BitVec.zeroExtend 64 (v ||| 1#32))) ^^^ 0x3f#64) <<< 3)) + 0x49#64) >>>
      6) + 1#64)) = BitVec.ofNat 64 (u32VarintFieldEncodedLen v) := by
  rw [bvClz64_eq_clz, zext32_or_one]; exact hw_u32_field_len_64 hv

private def encodeVarintV4Spec (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (val : BitVec 64) (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 1 2 1
    (fun
      | [x0, x1] =>
        ⌜x0 = val ∧ x1 = vecPtr ∧ bs.length + (encodeVarint val).length ≤ cap⌝ ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap bs
      | _ => ⌜False⌝)
    (fun _ _ => SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeVarint val))

private def cpStackOf : SymId → Nat | 2 => 96 | _ => 48

private def cpExt (pl : LinkPlacement) (vecPtr bufPtr : BitVec 64) (cap : Nat) : Arm64EnvCtx where
  symAddr
    | 0 => pl.atomAddr ratchetEncodeVarintAtom.id
    | 1 => pl.atomAddr { unit := "libsignal_cli_ratchet", idx := 38 }
    | 2 => pl.atomAddr msgEncChainParamsAtom.id
    | _ => 0#64
  calls := fun sym cc spec =>
    sym = 0 ∧ cc = 1 ∧ ∃ val curBs, spec = encodeVarintV4Spec vecPtr bufPtr cap val curBs
  callsInd := fun _ _ _ => False
  callConvs := cliMsgEncChainParams_ccTable

private def cpProg : MidProg :=
  MidProg.add MidProg.empty 2
    { fn := cliMsgEncChainParams_l2, cc := 0
      abPred := FrameChunksAbLayout cliMsgEncChainParams_hints.frameSize
        cliMsgEncChainParams_hints.chunks }

private theorem cpExtSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    Arm64ExtSound onExit ctx (cpExt pl vecPtr bufPtr cap) cpStackOf .sysv := by
  intro _ _ _ _ _ hCall hCc hSig
  rcases hCall with ⟨rfl, rfl, val, curBs, rfl⟩
  cases Option.some.inj hCc; cases Option.some.inj hSig
  exact fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 2) (nRets := 1) (stackNeed := 48)
    (by simp [prostEncodeVarintCapSpec])
    (fun _ => by dsimp only [aapcs64GprVals, prostEncodeVarintCapSpec]; exact Entails.rfl)
    (fun _ _ => by dsimp only [aapcs64GprVals, prostEncodeVarintCapSpec]; exact Entails.rfl)
    (ratchet_encode_varint_cap_code_ok (onExit := onExit) val vecPtr bufPtr cap curBs
      (ctx_encode_varint hctx))

private theorem cpLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    Arm64ProgLinked onExit ctx cpProg (cpExt pl vecPtr bufPtr cap) cpStackOf .sysv := by
  have hcode := ctx_msg_enc_cp hctx
  have hven : ctx ⊢ AtomVeneersLoaded msgEncChainParamsAtom pl :=
    Entails.trans (AtomSep.affine_elim ctx)
      (atomVeneersLoaded_of_noVeneers (hpl.no_veneers msgEncChainParamsAtom.id))
  refine arm64ProgLinked_add (arm64ProgLinked_empty (cpExtSound vecPtr bufPtr cap hctx))
    (by rfl) fun envCtx _ _ _ hFn => ?_
  refine cliMsgEncChainParams_lowerSoundWith onExit pl ctx envCtx 48 (fun _ => 48) hcode hven
    (fun _ _ => Nat.le_refl _) ?_
  intro desc calleeCc sig spec hMem hCc hSig hCall
  simp only [cliMsgEncChainParams_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl <;>
    exact ⟨rfl, by
      dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] at *
      simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      first | exact hFn 0 1 calleeCc sig spec hCc hSig hCall
            | exact hFn 1 2 calleeCc sig spec hCc hSig hCall⟩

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

private theorem cp_blk4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (vecPtr bufPtr : BitVec 64) (cap : Nat) (maxOooKeys : BitVec 32)
    (curBs outFull : List (BitVec 8)) (ab : ProofLib.V4.AllocaId → BitVec 64) :
    let ext := cpExt pl vecPtr bufPtr cap
    let post : List Val → SepProp := fun rets =>
      matchGprList 1 rets (fun _ => SpqrByteVecCapOwn vecPtr bufPtr cap outFull)
    let bctx : MidBlockCtx arm64V4Arch .erased :=
      { prog := cpProg, ext := ext, cfg := { tlsBase := 0#64 },
        fn := cliMsgEncChainParams_l2, ab := ab, post := post, onExit := fun o _ => onExit o }
    maxOooKeys ≠ 0#32 →
    curBs.length + (encodeUint32Field 2#32 maxOooKeys).length ≤ cap →
    curBs ++ encodeUint32Field 2#32 maxOooKeys = outFull →
    SpqrByteVecCapOwn vecPtr bufPtr cap curBs ⊢
      bctx.wpBlk 4 [.int .w64 vecPtr, .int .w64 (maxOooKeys.zeroExtend 64)] := by
  intro ext post bctx hooo_ne hfit_ooo hout
  have henc_ooo : encodeUint32Field 2#32 maxOooKeys = [0x10#8] ++ encodeVarint (maxOooKeys.zeroExtend 64) := by
    rw [encodeUint32Field_ne_zero 2#32 maxOooKeys hooo_ne, encodeKey_2_varint]
  have hvpos := encodeVarint_len_pos (maxOooKeys.zeroExtend 64)
  have hlen2 : curBs.length + 1 + (encodeVarint (maxOooKeys.zeroExtend 64)).length ≤ cap := by
    rw [henc_ooo, List.length_append, List.length_singleton] at hfit_ooo; omega
  have hc0 : cap ≠ 0 := by omega
  unfold SpqrByteVecCapOwn; rw [ite_eq_right hc0]
  ipm enter as [pure hvf, hcap, hptr, hlen, hbs, hun]
  rcases hvf with ⟨hv24, _, hc63, hbne, hbbd⟩
  ipm ctx unfold [ptsToU64]; ipm exit
  prog_steps_block
  prog_branch_false by
    exact Bool.eq_false_iff.mpr fun h => bv64_cap_ne_len (by omega : curBs.length < cap) hc63 (beq_iff_eq.mp h)
  rw [uninit_split_at bufPtr curBs.length 1 cap (by omega) hbbd]
  prog_steps_block
  rw [show Val.encodeLE .w8 (.int .w8 0x10#8) = [0x10#8] from rfl,
      show Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 curBs.length + 1#64)) =
        leBytes64 (BitVec.ofNat 64 curBs.length + 1#64) from rfl]
  ipm enter as [hlen', hbyte, _, [[hcap', hptr'], hbs'], hun']
  ipm have hvec' consuming [hcap', hptr', hlen', hbs', hbyte, hun'] by
    close_byte_v5 curBs 0x10#8 ⟨hv24, hc63, hbne, hbbd⟩ (by omega)
  ipm exit
  prog_ext_call! (⟨rfl, rfl, maxOooKeys.zeroExtend 64, curBs ++ [0x10#8], rfl⟩ : ext.calls 0 1 _) => _r
  · exact ⟨rfl, rfl, by simp [List.length_append]; omega⟩
  change (SpqrByteVecCapOwn vecPtr bufPtr cap ((curBs ++ [0x10#8]) ++ encodeVarint (maxOooKeys.zeroExtend 64)) ∗ _) ⊢ _
  rw [show (curBs ++ [0x10#8]) ++ encodeVarint (maxOooKeys.zeroExtend 64) = outFull by
    simp only [← hout, henc_ooo, List.append_assoc]]
  simp only [bctx, post, matchGprList]; ipm frame!

private theorem cp_blk3 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (vecPtr bufPtr : BitVec 64) (cap : Nat) (p : ChainParamsPB)
    (curBs outFull : List (BitVec 8)) (retVal : BitVec 64) (ab : ProofLib.V4.AllocaId → BitVec 64) :
    let ext := cpExt pl vecPtr bufPtr cap
    let post : List Val → SepProp := fun rets =>
      matchGprList 1 rets (fun _ => SpqrByteVecCapOwn vecPtr bufPtr cap outFull)
    let bctx : MidBlockCtx arm64V4Arch .erased :=
      { prog := cpProg, ext := ext, cfg := { tlsBase := 0#64 },
        fn := cliMsgEncChainParams_l2, ab := ab, post := post, onExit := fun o _ => onExit o }
    p.maxJump = 0#32 →
    curBs.length + (ChainParamsPB.encodeRaw p).length ≤ cap →
    curBs ++ ChainParamsPB.encodeRaw p = outFull →
    SpqrByteVecCapOwn vecPtr bufPtr cap curBs ⊢
      bctx.wpBlk 3 [.int .w64 retVal, .int .w64 vecPtr, .int .w64 (p.maxOooKeys.zeroExtend 64)] := by
  intro ext post bctx hj0 hfit_raw hout
  have hraw_j0 : ChainParamsPB.encodeRaw p = encodeUint32Field 2#32 p.maxOooKeys := by
    unfold ChainParamsPB.encodeRaw; simp [hj0, encodeUint32Field_zero]
  prog_steps_block
  prog_branch
  · next hbr_ooo =>
    have hooo0 : p.maxOooKeys = 0#32 := beq_iff_eq.mp (by simpa using hbr_ooo)
    rw [hraw_j0, hooo0, encodeUint32Field_zero, List.append_nil] at hout
    subst hout; prog_steps; simp only [bctx, post, matchGprList]; ipm frame!
  · next hbr_ooo =>
    have hooo_ne : p.maxOooKeys ≠ 0#32 := beq_eq_false_iff_ne.mp (by simpa using hbr_ooo)
    exact cp_blk4 vecPtr bufPtr cap p.maxOooKeys curBs outFull ab hooo_ne
      (by rw [← hraw_j0]; exact hfit_raw) (by rw [← hraw_j0]; exact hout)

private theorem cp_blk8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (vecPtr bufPtr : BitVec 64) (cap : Nat) (p : ChainParamsPB)
    (curBs outFull : List (BitVec 8)) (ab : ProofLib.V4.AllocaId → BitVec 64) :
    let ext := cpExt pl vecPtr bufPtr cap
    let post : List Val → SepProp := fun rets =>
      matchGprList 1 rets (fun _ => SpqrByteVecCapOwn vecPtr bufPtr cap outFull)
    let bctx : MidBlockCtx arm64V4Arch .erased :=
      { prog := cpProg, ext := ext, cfg := { tlsBase := 0#64 },
        fn := cliMsgEncChainParams_l2, ab := ab, post := post, onExit := fun o _ => onExit o }
    p.maxJump ≠ 0#32 →
    curBs.length + (ChainParamsPB.encodeRaw p).length ≤ cap →
    curBs ++ ChainParamsPB.encodeRaw p = outFull →
    SpqrByteVecCapOwn vecPtr bufPtr cap curBs ⊢
      bctx.wpBlk 8 [.int .w64 vecPtr, .int .w64 (p.maxOooKeys.zeroExtend 64),
        .int .w64 (p.maxJump.zeroExtend 64)] := by
  intro ext post bctx hj_ne hfit_raw hout
  have henc_j : encodeUint32Field 1#32 p.maxJump = [0x08#8] ++ encodeVarint (p.maxJump.zeroExtend 64) := by
    rw [encodeUint32Field_ne_zero 1#32 p.maxJump hj_ne, encodeKey_1_varint]
  have hraw_eq : ChainParamsPB.encodeRaw p =
      ([0x08#8] ++ encodeVarint (p.maxJump.zeroExtend 64)) ++ encodeUint32Field 2#32 p.maxOooKeys := by
    unfold ChainParamsPB.encodeRaw; rw [henc_j]
  have hvpos := encodeVarint_len_pos (p.maxJump.zeroExtend 64)
  have hfit_j : curBs.length + 1 + (encodeVarint (p.maxJump.zeroExtend 64)).length +
      (encodeUint32Field 2#32 p.maxOooKeys).length ≤ cap := by
    rw [hraw_eq, List.length_append, List.length_append, List.length_singleton] at hfit_raw; omega
  have hc0 : cap ≠ 0 := by omega
  unfold SpqrByteVecCapOwn; rw [ite_eq_right hc0]
  ipm enter as [pure hvf, hcap, hptr, hlen, hbs, hun]
  rcases hvf with ⟨hv24, _, hc63, hbne, hbbd⟩
  ipm ctx unfold [ptsToU64]; ipm exit
  prog_steps_block
  prog_branch_false by
    exact Bool.eq_false_iff.mpr fun h => bv64_cap_ne_len (by omega : curBs.length < cap) hc63 (beq_iff_eq.mp h)
  rw [uninit_split_at bufPtr curBs.length 1 cap (by omega) hbbd]
  prog_steps_block
  rw [show Val.encodeLE .w8 (.int .w8 0x08#8) = [0x08#8] from rfl,
      show Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 curBs.length + 1#64)) =
        leBytes64 (BitVec.ofNat 64 curBs.length + 1#64) from rfl]
  ipm enter as [hbyte, hlen', _, [[hcap', hptr'], hbs'], hun']
  ipm have hvec' consuming [hcap', hptr', hlen', hbs', hbyte, hun'] by
    close_byte_v5 curBs 0x08#8 ⟨hv24, hc63, hbne, hbbd⟩ (by omega)
  ipm exit
  prog_ext_call! (⟨rfl, rfl, p.maxJump.zeroExtend 64, curBs ++ [0x08#8], rfl⟩ : ext.calls 0 1 _) => _rj
  · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
  let bsAfterJ := (curBs ++ [0x08#8]) ++ encodeVarint (p.maxJump.zeroExtend 64)
  change (SpqrByteVecCapOwn vecPtr bufPtr cap bsAfterJ ∗ _) ⊢ _
  have hout_after : bsAfterJ ++ encodeUint32Field 2#32 p.maxOooKeys = outFull := by
    dsimp only [bsAfterJ]; rw [List.append_assoc, List.append_assoc, ← List.append_assoc [0x08#8], ← hraw_eq, hout]
  prog_steps_block
  prog_branch
  · next hbr_ooo =>
    have hooo_ne : p.maxOooKeys ≠ 0#32 := by
      have : (p.maxOooKeys != 0#32) = true := by simpa using hbr_ooo
      simpa [bne_iff_ne] using this
    refine Entails.trans ?_
      (cp_blk4 vecPtr bufPtr cap p.maxOooKeys bsAfterJ outFull ab hooo_ne
        (by dsimp only [bsAfterJ]; simp only [List.length_append, List.length_singleton]; omega)
        hout_after)
    ipm enter as [hv, _]; ipm goal exact hv
  · next hbr_ooo =>
    have hooo0 : p.maxOooKeys = 0#32 := by
      have : (p.maxOooKeys != 0#32) = false := by simpa using hbr_ooo
      simpa [bne_eq_false_iff_eq] using this
    prog_steps
    rw [show bsAfterJ = outFull by
      rw [hooo0, encodeUint32Field_zero, List.append_nil] at hout_after; exact hout_after]
    simp only [bctx, post, matchGprList]; ipm frame!

/-- Pre-reserved `prost::encoding::message::encode<ChainParams, Vec<u8>>` (`msgEncChainParamsAtom`, `80i`). -/
theorem msg_enc_chain_params_cap_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (tag : BitVec 32) (p : ChainParamsPB) (vecPtr bufPtr : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8))
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr msgEncChainParamsAtom.id) ctx
      (prostMsgEncodeChainParamsCapSpec tag p vecPtr bufPtr cap bs) := by
  let ext := cpExt pl vecPtr bufPtr cap
  refine abiCallOk_of_wpProgCall_gpr (P := cpProg) (ext := ext) (tp := 0#64)
    (stackOf := cpStackOf) (sym := 2) (ccId := 0) (nArgs := 4) (nRets := 1)
    (cpLinked vecPtr bufPtr cap hpl hctx) (by rfl)
    (by simp [cpStackOf, prostMsgEncodeChainParamsCapSpec])
    (fun
      | [x0, x1, x2, x3] =>
        ⌜x0.truncate 32 = tag ∧ x1.truncate 32 = p.maxJump ∧
          x2.truncate 32 = p.maxOooKeys ∧ x3 = vecPtr ∧
          1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧
          bs.length + (encodeMessage ChainParamsPB.encodeRaw tag p).length ≤ cap⌝ ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap bs
      | _ => ⌜False⌝)
    (fun _ _ =>
      SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage ChainParamsPB.encodeRaw tag p))
    (fun _ => by dsimp only [aapcs64GprVals, prostMsgEncodeChainParamsCapSpec]; exact Entails.rfl)
    (fun _ _ => by dsimp only [aapcs64GprVals, prostMsgEncodeChainParamsCapSpec]; exact Entails.rfl)
    ?_
  intro xs hlen
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> simp at hlen
  ipm enter as [_, hpre]; ipm exit
  prog_inline; intro ab _
  ipm enter as [_, pure hp, hvec]
  rcases hp with ⟨hx0, hx1, hx2, hx3, _, _, hfit⟩; subst a3
  dsimp only [ProofLib.V4.wpFnTerm, List.map]
  rw [show cliMsgEncChainParams_l2.entry = 0 from rfl]
  have hmsg_eq : encodeMessage ChainParamsPB.encodeRaw tag p =
      encodeKey tag .lengthDelimited ++
        encodeVarint (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length) ++
        ChainParamsPB.encodeRaw p := rfl
  have hmsg_len : (encodeMessage ChainParamsPB.encodeRaw tag p).length =
      (encodeKey tag .lengthDelimited).length +
        (encodeVarint (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length)).length +
        (ChainParamsPB.encodeRaw p).length := by rw [hmsg_eq, List.length_append, List.length_append]
  have hraw_len_eq : (ChainParamsPB.encodeRaw p).length = chainParamsPBEncodedLen p :=
    chainParamsPBEncodedLen_eq_proto p
  have hul_j := u32VarintFieldEncodedLen_le_six p.maxJump
  have hul_o := u32VarintFieldEncodedLen_le_six p.maxOooKeys
  let keyVal := ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64
  have hkey_enc : encodeVarint keyVal = encodeKey tag .lengthDelimited := rfl
  let bs1 := bs ++ encodeKey tag .lengthDelimited
  let bs2 := bs1 ++ encodeVarint (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length)
  let outFull := bs ++ encodeMessage ChainParamsPB.encodeRaw tag p
  have hout2 : bs2 ++ ChainParamsPB.encodeRaw p = outFull := by
    dsimp only [bs2, bs1, outFull]; rw [hmsg_eq, List.append_assoc, List.append_assoc, List.append_assoc]
  have hfit_v : bs1.length + (encodeVarint (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length)).length ≤ cap := by
    dsimp only [bs1]; rw [List.length_append]; rw [hmsg_len] at hfit; omega
  have hfit_raw : bs2.length + (ChainParamsPB.encodeRaw p).length ≤ cap := by
    dsimp only [bs2, bs1]; rw [List.length_append, List.length_append]; rw [hmsg_len] at hfit; omega
  ipm exit
  prog_steps_block
  have hkey_eq : BitVec.zeroExtend 64 (2#32 ||| BitVec.truncate 32 a0 <<< (3 % 32)) = keyVal := by
    rw [hx0]; exact congrArg (BitVec.zeroExtend 64) (BitVec.or_comm _ _)
  rw [hkey_eq, hx1, hx2]
  prog_ext_call! (⟨rfl, rfl, keyVal, bs, rfl⟩ : ext.calls 0 1 _) => _rk
  · exact ⟨rfl, rfl, by rw [hkey_enc]; rw [hmsg_len] at hfit; omega⟩
  change (SpqrByteVecCapOwn vecPtr bufPtr cap bs1 ∗ _) ⊢ _
  have hblk2 : p.maxOooKeys ≠ 0#32 →
      SpqrByteVecCapOwn vecPtr bufPtr cap bs1 ⊢
        ({ prog := cpProg, ext := ext, cfg := { tlsBase := 0#64 }, fn := cliMsgEncChainParams_l2,
           ab := ab, post := fun rets => matchGprList 1 rets (fun _ => SpqrByteVecCapOwn vecPtr bufPtr cap outFull),
           onExit := fun o _ => onExit o } : MidBlockCtx arm64V4Arch .erased).wpBlk 2
          [.int .w64 vecPtr, .int .w64 (p.maxOooKeys.zeroExtend 64),
           .int .w64 (p.maxJump.zeroExtend 64), .int .w64 (BitVec.ofNat 64 (u32VarintFieldEncodedLen p.maxJump))] := by
    intro ho_ne
    prog_steps_block
    have hx0_eq : BitVec.ofNat 64 (u32VarintFieldEncodedLen p.maxOooKeys) +
        BitVec.ofNat 64 (u32VarintFieldEncodedLen p.maxJump) =
        BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length := by
      rw [bv64_ofNat_add (by omega), hraw_len_eq]; unfold chainParamsPBEncodedLen; rw [Nat.add_comm]
    rw [hw_u32_len_v5 ho_ne, hx0_eq]
    prog_ext_call! (⟨rfl, rfl, BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length, bs1, rfl⟩ : ext.calls 0 1 _) => rLen
    change (SpqrByteVecCapOwn vecPtr bufPtr cap bs2 ∗ _) ⊢ _
    prog_steps_block
    prog_branch
    · next hj =>
      have hj_ne : p.maxJump ≠ 0#32 := by simpa [bne_iff_ne] using hj
      refine Entails.trans ?_ (cp_blk8 vecPtr bufPtr cap p bs2 outFull ab hj_ne hfit_raw hout2)
      ipm enter as [hv, _]; ipm goal exact hv
    · next hj =>
      have hj0 : p.maxJump = 0#32 := by simpa [bne_eq_false_iff_eq] using hj
      refine Entails.trans ?_ (cp_blk3 vecPtr bufPtr cap p bs2 outFull rLen ab hj0 hfit_raw hout2)
      ipm enter as [hv, _]; ipm goal exact hv
  have hblk7 : p.maxOooKeys = 0#32 →
      SpqrByteVecCapOwn vecPtr bufPtr cap bs1 ⊢
        ({ prog := cpProg, ext := ext, cfg := { tlsBase := 0#64 }, fn := cliMsgEncChainParams_l2,
           ab := ab, post := fun rets => matchGprList 1 rets (fun _ => SpqrByteVecCapOwn vecPtr bufPtr cap outFull),
           onExit := fun o _ => onExit o } : MidBlockCtx arm64V4Arch .erased).wpBlk 7
          [.int .w64 vecPtr, .int .w64 (p.maxOooKeys.zeroExtend 64),
           .int .w64 (p.maxJump.zeroExtend 64), .int .w64 (BitVec.ofNat 64 (u32VarintFieldEncodedLen p.maxJump))] := by
    intro ho0
    prog_steps_block
    have hx0_eq : BitVec.ofNat 64 (u32VarintFieldEncodedLen p.maxJump) =
        BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length := by
      rw [hraw_len_eq]; unfold chainParamsPBEncodedLen; simp [ho0, u32VarintFieldEncodedLen]
    rw [hx0_eq]
    prog_ext_call! (⟨rfl, rfl, BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length, bs1, rfl⟩ : ext.calls 0 1 _) => rLen
    change (SpqrByteVecCapOwn vecPtr bufPtr cap bs2 ∗ _) ⊢ _
    prog_steps_block
    prog_branch
    · next hj =>
      have hj0 : p.maxJump = 0#32 := beq_iff_eq.mp (by simpa using hj)
      refine Entails.trans ?_ (cp_blk3 vecPtr bufPtr cap p bs2 outFull rLen ab hj0 hfit_raw hout2)
      ipm enter as [hv, _]; ipm goal exact hv
    · next hj =>
      have hj_ne : p.maxJump ≠ 0#32 := beq_eq_false_iff_ne.mp (by simpa using hj)
      refine Entails.trans ?_ (cp_blk8 vecPtr bufPtr cap p bs2 outFull ab hj_ne hfit_raw hout2)
      ipm enter as [hv, _]; ipm goal exact hv
  prog_steps_block
  prog_branch
  · next hbr_j =>
    have hj0 : p.maxJump = 0#32 := beq_iff_eq.mp (by simpa using hbr_j)
    have hjlen0 : BitVec.ofNat 64 (u32VarintFieldEncodedLen p.maxJump) = 0#64 := by
      simp [hj0, u32VarintFieldEncodedLen]
    prog_steps_block
    prog_branch
    · next hbr_o =>
      have ho_ne : p.maxOooKeys ≠ 0#32 := by simpa [bne_iff_ne] using hbr_o
      have h2 := hblk2 ho_ne; rw [hjlen0] at h2
      refine Entails.trans ?_ h2; ipm enter as [hv, _]; ipm goal exact hv
    · next hbr_o =>
      have ho0 : p.maxOooKeys = 0#32 := by simpa [bne_eq_false_iff_eq] using hbr_o
      have h7 := hblk7 ho0; rw [hjlen0] at h7
      refine Entails.trans ?_ h7; ipm enter as [hv, _]; ipm goal exact hv
  · next hbr_j =>
    have hj_ne : p.maxJump ≠ 0#32 := beq_eq_false_iff_ne.mp (by simpa using hbr_j)
    prog_steps_block
    rw [hw_u32_len_v5 hj_ne]
    prog_branch
    · next hbr_o =>
      have ho0 : p.maxOooKeys = 0#32 := beq_iff_eq.mp (by simpa using hbr_o)
      refine Entails.trans ?_ (hblk7 ho0); ipm enter as [hv, _]; ipm goal exact hv
    · next hbr_o =>
      have ho_ne : p.maxOooKeys ≠ 0#32 := beq_eq_false_iff_ne.mp (by simpa using hbr_o)
      refine Entails.trans ?_ (hblk2 ho_ne); ipm enter as [hv, _]; ipm goal exact hv

end LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase
