/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2a -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.ParseProstBytes1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1d

/-!
# `message_decrypt_prekey` Archived-Session Scalar & Bytes Field Steps (`Cli.HandshakeDecryptPrekeyPrev2b`)

Proves `ss_step_ver_at_2154`, `ss_step_u32_at_2148`, and `ss_step_bytes_at_2148` for the
`SessionStructure` merge loop (`+0x2154 -> +0x2148`, `+0x2148 -> +0x2148`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2b

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU32 ptsToU64 StackBelow regsOwn Reaches
  pure_sepConj_intro_left ptsTo_nil ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (encodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProstDecodeErrorInnerOwn RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire decodeVarintSlowCallSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl_atomAddr_self)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  messageDecryptPrekeyClosureAtom messageDecryptPrekeyJtAtom
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (CliProstBufCursorOwn)
open LibsignalBinary.Proofs.Cli.ParseProstBytes1 (bv_add_ofNat_assoc)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (simdV10To15Eq_step)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpArgs simdV10To15Eq_upd liftMdpAtomOk reaches_with_mdpSub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (reaches_exit_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  encodeVarint_length_bounds
  encodeProto3U32 encodeProto3Bytes
  bytesMergeFreshPhys bytesMergeFreshSlots proto3BytesDecodePhys proto3BytesDecodeSlots
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a (
  handshakeDecodeVarintEncodeSpec_frameX16 handshakeDecodeVarintEncodeSpec_frameX30
  handshake_decode_varint_encode_ok
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1b (
  handshakeBytesMergeFreshSpec_frameX16 handshakeBytesMergeFreshSpec_frameX30
  handshake_bytes_merge_fresh_nonempty_ok
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c (
  rawVecGrowCap0_le_max pack_empty_vec_u8 proto3U32_cursor_split proto3Bytes_cursor_split
  chainMergeSubStack chainMergeSubStack_bounds
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1d (reaches_cursor_bd)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2a (
  mdpPrevMergeCoreAtom mdpPrevVerAtom mdpPrevRegsAtom
  mdpPrevMergeCoreAtom_ok mdpPrevVerAtom_ok mdpPrevRegsAtom_ok
  MdpMergeSavedRegs mdpMergeSavedRegs_upd mdpMergeSavedRegs_call
  mdp_step_tag_from_2154 mdp_step_tag_from_2148
)

attribute [local simp]
  handshakeDecodeVarintEncodeSpec_frameX16 handshakeDecodeVarintEncodeSpec_frameX30
  handshakeBytesMergeFreshSpec_frameX16 handshakeBytesMergeFreshSpec_frameX30
attribute [local irreducible] mallocPhysCost mallocSlotsCost

private theorem resolve3 {α : Type _} {x y z t : α}
    (h : x = y ∨ x = z ∨ x = t) (hy : y = t) (hz : z = t) : x = t := by
  rcases h with rfl | rfl | h <;> assumption

private theorem regs_eq_x1_sp (r : MachineRegs) {v sp0 : BitVec 64}
    (hx1 : r.x1 = v) (hsp : r.sp = sp0) : r = { r with x1 := v, sp := sp0 } := by
  cases r; dsimp at hx1 hsp; subst hx1 hsp; rfl

theorem mdpMergeSavedRegs_call2 {rb0 : MachineRegs} {a : MdpArgs} {prevBuf : BitVec 64}
    {r0 rPre rCall rPost : MachineRegs}
    (hs0 : MdpMergeSavedRegs rb0 a prevBuf r0)
    (hs : MdpMergeSavedRegs rb0 a prevBuf rPre)
    (hcs : CalleeSavedPreserved rCall rPost)
    (hsp : rCall.sp = rPre.sp ∨ rCall.sp = r0.sp ∨ rCall.sp = rb0.sp - 0xcf0#64 := by
      first | left; with_reducible rfl | right; left; with_reducible rfl | right; right; with_reducible rfl)
    (hx19 : rCall.x19 = rPre.x19 ∨ rCall.x19 = r0.x19 ∨ rCall.x19 = a.futPtr := by
      first | left; with_reducible rfl | right; left; with_reducible rfl | right; right; with_reducible rfl)
    (hx20 : rCall.x20 = rPre.x20 ∨ rCall.x20 = r0.x20 ∨ rCall.x20 = a.pollSretPtr := by
      first | left; with_reducible rfl | right; left; with_reducible rfl | right; right; with_reducible rfl)
    (hx21 : rCall.x21 = rPre.x21 ∨ rCall.x21 = r0.x21 ∨ rCall.x21 = (rb0.sp - 0xcf0#64) + 0xa88#64 := by
      first | left; with_reducible rfl | right; left; with_reducible rfl | right; right; with_reducible rfl)
    (hx23 : rCall.x23 = rPre.x23 ∨ rCall.x23 = r0.x23 ∨ rCall.x23 = (rb0.sp - 0xcf0#64) + 0xaa0#64 := by
      first | left; with_reducible rfl | right; left; with_reducible rfl | right; right; with_reducible rfl)
    (hx24 : rCall.x24 = rPre.x24 ∨ rCall.x24 = r0.x24 ∨ rCall.x24 = (rb0.sp - 0xcf0#64) + 0x940#64 := by
      first | left; with_reducible rfl | right; left; with_reducible rfl | right; right; with_reducible rfl)
    (hx25 : rCall.x25 = rPre.x25 ∨ rCall.x25 = r0.x25 ∨ rCall.x25 = 0#64 := by
      first | left; with_reducible rfl | right; left; with_reducible rfl | right; right; with_reducible rfl)
    (hx26 : rCall.x26 = rPre.x26 ∨ rCall.x26 = r0.x26 ∨ rCall.x26 = prevBuf := by
      first | left; with_reducible rfl | right; left; with_reducible rfl | right; right; with_reducible rfl)
    (hx27 : rCall.x27 = rPre.x27 ∨ rCall.x27 = r0.x27 ∨ rCall.x27 = (rb0.sp - 0xcf0#64) + 0x940#64 := by
      first | left; with_reducible rfl | right; left; with_reducible rfl | right; right; with_reducible rfl)
    (hx28 : rCall.x28 = rPre.x28 ∨ rCall.x28 = r0.x28 ∨ rCall.x28 = 1#64 := by
      first | left; with_reducible rfl | right; left; with_reducible rfl | right; right; with_reducible rfl)
    (hx29 : rCall.x29 = rPre.x29 ∨ rCall.x29 = r0.x29 ∨ rCall.x29 = (rb0.sp - 0xcf0#64) + 0xc90#64 := by
      first | left; with_reducible rfl | right; left; with_reducible rfl | right; right; with_reducible rfl)
    (h10 : rCall.simd.v10 = rPre.simd.v10 := by with_reducible rfl) (h11 : rCall.simd.v11 = rPre.simd.v11 := by with_reducible rfl)
    (h12 : rCall.simd.v12 = rPre.simd.v12 := by with_reducible rfl) (h13 : rCall.simd.v13 = rPre.simd.v13 := by with_reducible rfl)
    (h14 : rCall.simd.v14 = rPre.simd.v14 := by with_reducible rfl) (h15 : rCall.simd.v15 = rPre.simd.v15 := by with_reducible rfl) :
    MdpMergeSavedRegs rb0 a prevBuf rPost :=
  ⟨hcs.sp_eq.trans (resolve3 hsp hs.1 hs0.1),
   hcs.x19_eq.trans (resolve3 hx19 hs.2.1 hs0.2.1),
   hcs.x20_eq.trans (resolve3 hx20 hs.2.2.1 hs0.2.2.1),
   hcs.x21_eq.trans (resolve3 hx21 hs.2.2.2.1 hs0.2.2.2.1),
   hcs.x23_eq.trans (resolve3 hx23 hs.2.2.2.2.1 hs0.2.2.2.2.1),
   hcs.x24_eq.trans (resolve3 hx24 hs.2.2.2.2.2.1 hs0.2.2.2.2.2.1),
   hcs.x25_eq.trans (resolve3 hx25 hs.2.2.2.2.2.2.1 hs0.2.2.2.2.2.2.1),
   hcs.x26_eq.trans (resolve3 hx26 hs.2.2.2.2.2.2.2.1 hs0.2.2.2.2.2.2.2.1),
   hcs.x27_eq.trans (resolve3 hx27 hs.2.2.2.2.2.2.2.2.1 hs0.2.2.2.2.2.2.2.2.1),
   hcs.x28_eq.trans (resolve3 hx28 hs.2.2.2.2.2.2.2.2.2.1 hs0.2.2.2.2.2.2.2.2.2.1),
   hcs.x29_eq.trans (resolve3 hx29 hs.2.2.2.2.2.2.2.2.2.2.1 hs0.2.2.2.2.2.2.2.2.2.2.1),
   simdV10To15Eq_step hs.2.2.2.2.2.2.2.2.2.2.2 hcs h10 h11 h12 h13 h14 h15⟩

theorem mdpMergeSavedRegs_postCall {rb0 : MachineRegs} {a : MdpArgs} {prevBuf : BitVec 64}
    {rPre rPost : MachineRegs} (rOut : MachineRegs)
    (hs : MdpMergeSavedRegs rb0 a prevBuf rPre)
    (hcall : MdpMergeSavedRegs rb0 a prevBuf rPost)
    (hsp : rOut.sp = rPost.sp ∨ rOut.sp = rPre.sp ∨ rOut.sp = rb0.sp - 0xcf0#64 := by
      first | left; with_reducible rfl | right; left; with_reducible rfl | right; right; with_reducible rfl)
    (hx19 : rOut.x19 = rPost.x19 ∨ rOut.x19 = rPre.x19 ∨ rOut.x19 = a.futPtr := by
      first | left; with_reducible rfl | right; left; with_reducible rfl | right; right; with_reducible rfl)
    (hx20 : rOut.x20 = rPost.x20 ∨ rOut.x20 = rPre.x20 ∨ rOut.x20 = a.pollSretPtr := by
      first | left; with_reducible rfl | right; left; with_reducible rfl | right; right; with_reducible rfl)
    (hx21 : rOut.x21 = rPost.x21 ∨ rOut.x21 = rPre.x21 ∨ rOut.x21 = (rb0.sp - 0xcf0#64) + 0xa88#64 := by
      first | left; with_reducible rfl | right; left; with_reducible rfl | right; right; with_reducible rfl)
    (hx23 : rOut.x23 = rPost.x23 ∨ rOut.x23 = rPre.x23 ∨ rOut.x23 = (rb0.sp - 0xcf0#64) + 0xaa0#64 := by
      first | left; with_reducible rfl | right; left; with_reducible rfl | right; right; with_reducible rfl)
    (hx24 : rOut.x24 = rPost.x24 ∨ rOut.x24 = rPre.x24 ∨ rOut.x24 = (rb0.sp - 0xcf0#64) + 0x940#64 := by
      first | left; with_reducible rfl | right; left; with_reducible rfl | right; right; with_reducible rfl)
    (hx25 : rOut.x25 = rPost.x25 ∨ rOut.x25 = rPre.x25 ∨ rOut.x25 = 0#64 := by
      first | left; with_reducible rfl | right; left; with_reducible rfl | right; right; with_reducible rfl)
    (hx26 : rOut.x26 = rPost.x26 ∨ rOut.x26 = rPre.x26 ∨ rOut.x26 = prevBuf := by
      first | left; with_reducible rfl | right; left; with_reducible rfl | right; right; with_reducible rfl)
    (hx27 : rOut.x27 = rPost.x27 ∨ rOut.x27 = rPre.x27 ∨ rOut.x27 = (rb0.sp - 0xcf0#64) + 0x940#64 := by
      first | left; with_reducible rfl | right; left; with_reducible rfl | right; right; with_reducible rfl)
    (hx28 : rOut.x28 = rPost.x28 ∨ rOut.x28 = rPre.x28 ∨ rOut.x28 = 1#64 := by
      first | left; with_reducible rfl | right; left; with_reducible rfl | right; right; with_reducible rfl)
    (hx29 : rOut.x29 = rPost.x29 ∨ rOut.x29 = rPre.x29 ∨ rOut.x29 = (rb0.sp - 0xcf0#64) + 0xc90#64 := by
      first | left; with_reducible rfl | right; left; with_reducible rfl | right; right; with_reducible rfl)
    (h10 : rOut.simd.v10 = rPost.simd.v10 := by with_reducible rfl) (h11 : rOut.simd.v11 = rPost.simd.v11 := by with_reducible rfl)
    (h12 : rOut.simd.v12 = rPost.simd.v12 := by with_reducible rfl) (h13 : rOut.simd.v13 = rPost.simd.v13 := by with_reducible rfl)
    (h14 : rOut.simd.v14 = rPost.simd.v14 := by with_reducible rfl) (h15 : rOut.simd.v15 = rPost.simd.v15 := by with_reducible rfl) :
    MdpMergeSavedRegs rb0 a prevBuf rOut :=
  ⟨resolve3 hsp hcall.1 hs.1,
   resolve3 hx19 hcall.2.1 hs.2.1,
   resolve3 hx20 hcall.2.2.1 hs.2.2.1,
   resolve3 hx21 hcall.2.2.2.1 hs.2.2.2.1,
   resolve3 hx23 hcall.2.2.2.2.1 hs.2.2.2.2.1,
   resolve3 hx24 hcall.2.2.2.2.2.1 hs.2.2.2.2.2.1,
   resolve3 hx25 hcall.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.1,
   resolve3 hx26 hcall.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1,
   resolve3 hx27 hcall.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.1,
   resolve3 hx28 hcall.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.1,
   resolve3 hx29 hcall.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.1,
   simdV10To15Eq_upd hcall.2.2.2.2.2.2.2.2.2.2.2 h10 h11 h12 h13 h14 h15⟩

/-! ## 1. `sessionVersion = 4` Step (`+0x2154 -> +0x2468 -> +0x2148`) -/

set_option maxHeartbeats 400000 in
/-- Steps `encodeProto3U32 0x08#8 4#32 = [0x08#8, 0x04#8]` from `+0x2154` via `+0x2468` to `+0x2148`. -/
theorem ss_step_ver_at_2154 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (a : MdpArgs)
    (prevBuf curPtr : BitVec 64) (dq : Dfrac) (rest : List (BitVec 8))
    (rem pa sa : Nat) (rb0 r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 240 + chainMergeSubStack m pops ≤ rem)
    (hlen62 : (encodeProto3U32 0x08#8 4#32 ++ rest).length < 2 ^ 62)
    (hp72 : mallocPhysCost 72 ≤ pa) (hs72 : mallocSlotsCost 72 ≤ sa)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : ∀ p s d dqO dqD b pa sa, AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
        (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
        (fun k bp => ProstDecodeErrorInnerOwn m.Block bp k 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (hs : MdpMergeSavedRegs rb0 a prevBuf r)
    (hk : ∀ rOut : MachineRegs,
      MdpMergeSavedRegs rb0 a prevBuf rOut →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2148#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow (rb0.sp - 0xcf0#64) rem ∗
          ptsToU32 ((rb0.sp - 0xcf0#64) + 0xa88#64) .full 4#32 ∗
          CliProstBufCursorOwn ((rb0.sp - 0xcf0#64) + 0xbf8#64) ((rb0.sp - 0xcf0#64) + 0x930#64)
            (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x08#8 4#32).length) rest ∗
          ptsTo (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x08#8 4#32).length) dq rest ∗
          m.Heap pa sa ∗ (ptsTo curPtr dq (encodeProto3U32 0x08#8 4#32) ∗ Frame)) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2154#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗
        ptsToU32 (spF + 0xa88#64) .full 0#32 ∗
        CliProstBufCursorOwn (spF + 0xbf8#64) (spF + 0x930#64) curPtr (encodeProto3U32 0x08#8 4#32 ++ rest) ∗
        ptsTo curPtr dq (encodeProto3U32 0x08#8 4#32 ++ rest) ∗
        m.Heap pa sa ∗ Frame) post := by
  intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bd : spF.toNat + 0xc90 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hdec_st := (chainMergeSubStack_bounds m pops).1
  let vBs := encodeVarint 4#64
  have hlist_eq : encodeProto3U32 0x08#8 4#32 ++ rest = 0x08#8 :: (vBs ++ rest) := rfl
  rw [hlist_eq] at hlen62 ⊢
  refine Reaches.mono_pre (by dsimp only [spF]; sep_frame) <|
    mdp_step_tag_from_2154 m pops a 0x08#8 8#64 0#64 0 0xa8 prevBuf curPtr dq (vBs ++ rest)
      rem pa sa rb0 r (ptsToU32 (spF + 0xa88#64) .full 0#32 ∗ Frame) post
      hsp0 hf_le hrem (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)
      (fun base => by rw [BitVec.add_assoc]; apply congrArg (base + ·); decide)
      hlen62 hp72 hs72 hpl hctx hwire hslow hs fun rJt hsJt hx0Jt _ => ?_
  refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun hbpp hsl _ => ?_
  refine reaches_with_mdpSub mdpPrevMergeCoreAtom 0x20fc 0xa8 hpl hctx mdpPrevMergeCoreAtom_ok
    (by decide) (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
  have _ := hsub; have _ := hven mdpPrevMergeCoreAtom.id 0xb0
  have hsp_j := hsJt.1; have hx29_j := hsJt.2.2.2.2.2.2.2.2.2.2.1
  have hr_j : rJt = { rJt with x0 := 0#64, sp := spF, x29 := spF + 0xc90#64 } := by
    cases rJt; dsimp [spF] at hx0Jt hsp_j hx29_j; subst hx0Jt hsp_j hx29_j; rfl
  rw [hr_j]; dsimp only [spF]; sym_steps
  rw [show ((rb0.sp - 0xcf0#64) + 0xc90#64) - 152#64 = (rb0.sp - 0xcf0#64) + 0xbf8#64 by bv_omega]
  have hlen_c1 : vBs.length + rest.length < 2 ^ 64 := by simp at hlen62; omega
  sym_call (liftMdpAtomOk mdpPrevMergeCoreAtom 0x20fc
    (handshake_decode_varint_encode_ok m ((rb0.sp - 0xcf0#64) + 0xbf8#64) ((rb0.sp - 0xcf0#64) + 0x930#64) (curPtr + 1#64) dq
      4#64 rest pa sa hpl hctx hwire
      (hslow ((rb0.sp - 0xcf0#64) + 0xbf8#64) ((rb0.sp - 0xcf0#64) + 0x930#64) (curPtr + 1#64) .full dq (vBs ++ rest) pa sa)))
  have hcs2 : CalleeSavedPreserved _ _ := ‹_›
  have hs2 := mdpMergeSavedRegs_call hsJt hcs2
  sym_open_inv as ⟨hx0_2, hx1_2⟩
  sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, hrem_bd⟩
  have hlen_seg : 1 + (encodeVarint 4#64).length = (encodeProto3U32 0x08#8 4#32).length := rfl
  have hptr2 : (curPtr + 1#64) + BitVec.ofNat 64 vBs.length =
      curPtr + BitVec.ofNat 64 (encodeProto3U32 0x08#8 4#32).length :=
    bv_add_ofNat_assoc curPtr 1 1 (by decide)
  have hsplit2 : ptsTo (curPtr + 1#64) dq (vBs ++ rest) =
      (ptsTo (curPtr + 1#64) dq vBs ∗
        ptsTo (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x08#8 4#32).length) dq rest) := by
    rw [← hptr2]; exact ptsTo_append (by omega)
  have hcomb_seg : (ptsTo curPtr dq [0x08#8] ∗ ptsTo (curPtr + 1#64) dq vBs) =
      ptsTo curPtr dq (encodeProto3U32 0x08#8 4#32) :=
    (ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [0x08#8]) (bs2 := vBs) (by decide)).symm
  rw [hlen_seg] at hrem_bd ⊢
  rw [hsplit2, hx0_2, hx1_2]; sym_steps; sym_bind_regs r2468
  refine reaches_exit_sub pl ctx 0x2468#64 ?_
  refine reaches_with_mdpSub mdpPrevVerAtom 0x2468 0 hpl hctx mdpPrevVerAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsubV _ => ?_
  have _ := hsubV
  have hsV := mdpMergeSavedRegs_postCall r2468 hsJt hs2
  rw [regs_eq_x1_sp r2468 rfl hsV.1]; dsimp only [ptsToU32, spF]; sym_steps 2; sym_bind_regs rOut
  refine reaches_exit_sub pl ctx 0x2148#64
    (hpc := by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
  have hpack_c :
      (ptsToU64 (spF + 0xbf8#64) .full (spF + 0x930#64) ∗
        ptsToU64 (spF + 0x930#64) .full (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x08#8 4#32).length) ∗
        ptsToU64 ((spF + 0x930#64) + 8#64) .full (BitVec.ofNat 64 rest.length)) ⊢
      CliProstBufCursorOwn (spF + 0xbf8#64) (spF + 0x930#64)
        (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x08#8 4#32).length) rest := by
    unfold CliProstBufCursorOwn; exact pure_sepConj_intro_left ⟨hbpp, hsl, hrem_bd⟩ Entails.rfl
  sep_rw [hpack_c]
  refine Reaches.mono_pre ?_ (hk rOut (mdpMergeSavedRegs_upd rOut hsV))
  dsimp only [ptsToU32, spF]; rw [← hcomb_seg]; sep_frame

/-! ## 2. `u32` & `bytes` Field Steps (`+0x2148 -> +0x2148`) -/

/-- Closed tag selector for the three remaining `u32` fields of `SessionStructure`. -/
inductive SsU32Tag where
  | prevCtr
  | remReg
  | locReg
  deriving DecidableEq

@[expose] def SsU32Tag.tagByte : SsU32Tag → BitVec 8
  | .prevCtr => 0x28#8 | .remReg => 0x50#8 | .locReg => 0x58#8

@[expose] def SsU32Tag.tagVal : SsU32Tag → BitVec 64
  | .prevCtr => 40#64 | .remReg => 80#64 | .locReg => 88#64

@[expose] def SsU32Tag.jtIdx : SsU32Tag → Nat
  | .prevCtr => 4 | .remReg => 9 | .locReg => 10

@[expose] def SsU32Tag.jtLocalOff : SsU32Tag → Nat
  | .prevCtr => 0xd4 | .remReg => 0x298 | .locReg => 0x280

@[expose] def SsU32Tag.spOff : SsU32Tag → BitVec 64
  | .prevCtr => 0xa8c#64 | .remReg => 0xa90#64 | .locReg => 0xa94#64

set_option maxHeartbeats 400000 in
/-- Steps `encodeProto3U32 tag.tagByte val` from `+0x2148` back to `+0x2148`. -/
theorem ss_step_u32_at_2148 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (a : MdpArgs)
    (tag : SsU32Tag) (val : BitVec 32)
    (prevBuf curPtr : BitVec 64) (dq : Dfrac) (rest : List (BitVec 8))
    (rem pa sa : Nat) (rb0 r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 240 + chainMergeSubStack m pops ≤ rem)
    (hlen62 : (encodeProto3U32 tag.tagByte val ++ rest).length < 2 ^ 62)
    (hp72 : mallocPhysCost 72 ≤ pa) (hs72 : mallocSlotsCost 72 ≤ sa)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : ∀ p s d dqO dqD b pa sa, AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
        (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
        (fun k bp => ProstDecodeErrorInnerOwn m.Block bp k 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (hs : MdpMergeSavedRegs rb0 a prevBuf r)
    (hk : ∀ rOut : MachineRegs,
      MdpMergeSavedRegs rb0 a prevBuf rOut →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2148#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow (rb0.sp - 0xcf0#64) rem ∗
          ptsToU32 ((rb0.sp - 0xcf0#64) + tag.spOff) .full val ∗
          CliProstBufCursorOwn ((rb0.sp - 0xcf0#64) + 0xbf8#64) ((rb0.sp - 0xcf0#64) + 0x930#64)
            (curPtr + BitVec.ofNat 64 (encodeProto3U32 tag.tagByte val).length) rest ∗
          ptsTo (curPtr + BitVec.ofNat 64 (encodeProto3U32 tag.tagByte val).length) dq rest ∗
          m.Heap pa sa ∗ (ptsTo curPtr dq (encodeProto3U32 tag.tagByte val) ∗ Frame)) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2148#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗
        ptsToU32 (spF + tag.spOff) .full 0#32 ∗
        CliProstBufCursorOwn (spF + 0xbf8#64) (spF + 0x930#64) curPtr
          (encodeProto3U32 tag.tagByte val ++ rest) ∗
        ptsTo curPtr dq (encodeProto3U32 tag.tagByte val ++ rest) ∗
        m.Heap pa sa ∗ Frame) post := by
  intro spF
  by_cases hv0 : val = 0#32
  · subst hv0
    simp only [encodeProto3U32, ↓reduceIte, List.nil_append, List.length_nil] at hk ⊢
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hk
    exact Reaches.mono_pre (by rw [ptsTo_nil curPtr dq]; dsimp only [spF]; sep_frame) (hk r hs)
  · have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
    have hspF_bd : spF.toNat + 0xc90 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
    have hdec_st := (chainMergeSubStack_bounds m pops).1
    have hv_ge1 := (encodeVarint_length_bounds (val.zeroExtend 64)).1
    have hseg_eq : encodeProto3U32 tag.tagByte val =
        [tag.tagByte] ++ encodeVarint (val.zeroExtend 64) := by
      simp [encodeProto3U32, hv0]
    have hlist_eq : encodeProto3U32 tag.tagByte val ++ rest =
        tag.tagByte :: (encodeVarint (val.zeroExtend 64) ++ rest) := by
      rw [hseg_eq]; rfl
    have hlen62' : (encodeProto3U32 tag.tagByte val ++ rest).length < 2 ^ 62 := hlen62
    rw [hlist_eq] at hlen62 ⊢
    refine Reaches.mono_pre (by dsimp only [spF]; sep_frame) <|
      mdp_step_tag_from_2148 m pops a tag.tagByte tag.tagVal 0#64 tag.jtIdx tag.jtLocalOff
        prevBuf curPtr dq (encodeVarint (val.zeroExtend 64) ++ rest) rem pa sa rb0 r
        (ptsToU32 (spF + tag.spOff) .full 0#32 ∗ Frame) post
        hsp0 hf_le hrem
        (by cases tag <;> decide) (by cases tag <;> rfl) (by cases tag <;> rfl) (by decide)
        (by cases tag <;> decide) (by cases tag <;> decide) (by cases tag <;> decide)
        (fun base => by cases tag <;> (rw [BitVec.add_assoc]; apply congrArg (base + ·); decide))
        hlen62 hp72 hs72 hpl hctx hwire hslow hs fun rJt hsJt hx0Jt _ => ?_
    refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun hbpp hsl _ => ?_
    have hlen_c1 : (encodeVarint (val.zeroExtend 64)).length + rest.length < 2 ^ 64 := by
      simp only [List.length_cons, List.length_append] at hlen62; omega
    obtain ⟨hlen_seg, _, hsplit2, hcomb_seg⟩ := proto3U32_cursor_split curPtr dq hv0 hlen62'
    have hsp_j := hsJt.1; have hx29_j := hsJt.2.2.2.2.2.2.2.2.2.2.1
    have hr_j : rJt = { rJt with x0 := 0#64, sp := spF, x29 := spF + 0xc90#64 } := by
      cases rJt; dsimp [spF] at hx0Jt hsp_j hx29_j; subst hx0Jt hsp_j hx29_j; rfl
    let loff := tag.jtLocalOff; let voff := tag.jtLocalOff + 8
    have henc_call := liftMdpAtomOk mdpPrevMergeCoreAtom 0x20fc
      (handshake_decode_varint_encode_ok m ((rb0.sp - 0xcf0#64) + 0xbf8#64)
        ((rb0.sp - 0xcf0#64) + 0x930#64) (curPtr + 1#64) dq
        (val.zeroExtend 64) rest pa sa hpl hctx hwire
        (hslow ((rb0.sp - 0xcf0#64) + 0xbf8#64) ((rb0.sp - 0xcf0#64) + 0x930#64)
          (curPtr + 1#64) .full dq (encodeVarint (val.zeroExtend 64) ++ rest) pa sa))
    cases tag <;> (
      dsimp only [SsU32Tag.jtLocalOff, SsU32Tag.spOff, SsU32Tag.tagByte] at hlen_seg hsplit2 hcomb_seg hk ⊢
      refine reaches_with_mdpSub mdpPrevMergeCoreAtom 0x20fc loff hpl hctx mdpPrevMergeCoreAtom_ok
        (by decide) (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
      have _ := hsub
      have hv := hven mdpPrevMergeCoreAtom.id voff
      dsimp only [loff, voff, SsU32Tag.jtLocalOff, Nat.reduceAdd] at hv ⊢
      rw [hr_j]; dsimp only [spF]; sym_steps
      rw [show ((rb0.sp - 0xcf0#64) + 0xc90#64) - 152#64 = (rb0.sp - 0xcf0#64) + 0xbf8#64 by bv_omega]
      sym_call henc_call
      have hcs2 : CalleeSavedPreserved _ _ := ‹_›
      have hs2 := mdpMergeSavedRegs_call2 hsJt hsJt hcs2
      sym_open_inv as ⟨hx0_2, hx1_2⟩
      sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, hrem_bd⟩
      rw [hlen_seg] at hrem_bd ⊢
      rw [hsplit2, hx0_2, hx1_2])
    · dsimp only [ptsToU32]; sym_steps to 0x4c; sym_bind_regs rOut
      refine reaches_exit_sub pl ctx 0x2148#64 ?_
      have hpack_c :
          (ptsToU64 (spF + 0xbf8#64) .full (spF + 0x930#64) ∗
            ptsToU64 (spF + 0x930#64) .full (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x28#8 val).length) ∗
            ptsToU64 ((spF + 0x930#64) + 8#64) .full (BitVec.ofNat 64 rest.length)) ⊢
          CliProstBufCursorOwn (spF + 0xbf8#64) (spF + 0x930#64)
            (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x28#8 val).length) rest :=
        pure_sepConj_intro_left ⟨hbpp, hsl, hrem_bd⟩ Entails.rfl
      sep_rw [hpack_c]
      refine Reaches.mono_pre ?_ (hk rOut (mdpMergeSavedRegs_postCall rOut hsJt hs2))
      dsimp only [ptsToU32, spF]; rw [← hcomb_seg]; sep_frame
    · sym_steps; sym_bind_regs r25a8
      refine reaches_exit_sub pl ctx 0x25a8#64 ?_
      refine reaches_with_mdpSub mdpPrevRegsAtom 0x25a0 8 hpl hctx mdpPrevRegsAtom_ok rfl
        (by sep_frame; exact Entails.rfl) fun hsubR _ => ?_
      have _ := hsubR; have hsR := mdpMergeSavedRegs_postCall r25a8 hsJt hs2
      rw [regs_eq_x1_sp r25a8 rfl hsR.1]; dsimp only [ptsToU32, spF]; sym_steps 2; sym_bind_regs rOut
      refine reaches_exit_sub pl ctx 0x2148#64 (hpc := by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
      have hpack_c :
          (ptsToU64 (spF + 0xbf8#64) .full (spF + 0x930#64) ∗
            ptsToU64 (spF + 0x930#64) .full (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x50#8 val).length) ∗
            ptsToU64 ((spF + 0x930#64) + 8#64) .full (BitVec.ofNat 64 rest.length)) ⊢
          CliProstBufCursorOwn (spF + 0xbf8#64) (spF + 0x930#64)
            (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x50#8 val).length) rest :=
        pure_sepConj_intro_left ⟨hbpp, hsl, hrem_bd⟩ Entails.rfl
      sep_rw [hpack_c]
      refine Reaches.mono_pre ?_ (hk rOut (mdpMergeSavedRegs_upd rOut hsR))
      dsimp only [ptsToU32, spF]; rw [← hcomb_seg]; sep_frame
    · sym_steps; sym_bind_regs r25a0
      refine reaches_exit_sub pl ctx 0x25a0#64 ?_
      refine reaches_with_mdpSub mdpPrevRegsAtom 0x25a0 0 hpl hctx mdpPrevRegsAtom_ok rfl
        (by sep_frame; exact Entails.rfl) fun hsubR _ => ?_
      have _ := hsubR; have hsR := mdpMergeSavedRegs_postCall r25a0 hsJt hs2
      rw [regs_eq_x1_sp r25a0 rfl hsR.1]; dsimp only [ptsToU32, spF]; sym_steps 2; sym_bind_regs rOut
      refine reaches_exit_sub pl ctx 0x2148#64 (hpc := by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
      have hpack_c :
          (ptsToU64 (spF + 0xbf8#64) .full (spF + 0x930#64) ∗
            ptsToU64 (spF + 0x930#64) .full (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x58#8 val).length) ∗
            ptsToU64 ((spF + 0x930#64) + 8#64) .full (BitVec.ofNat 64 rest.length)) ⊢
          CliProstBufCursorOwn (spF + 0xbf8#64) (spF + 0x930#64)
            (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x58#8 val).length) rest :=
        pure_sepConj_intro_left ⟨hbpp, hsl, hrem_bd⟩ Entails.rfl
      sep_rw [hpack_c]
      refine Reaches.mono_pre ?_ (hk rOut (mdpMergeSavedRegs_upd rOut hsR))
      dsimp only [ptsToU32, spF]; rw [← hcomb_seg]; sep_frame

/-- Closed tag selector for the five `bytes` fields of `SessionStructure`. -/
inductive SsBytesTag where
  | localIk
  | remoteIk
  | rootKey
  | aliceBk
  | pqState
  deriving DecidableEq

@[expose] def SsBytesTag.tagByte : SsBytesTag → BitVec 8
  | .localIk => 0x12#8 | .remoteIk => 0x1a#8 | .rootKey => 0x22#8
  | .aliceBk => 0x6a#8 | .pqState => 0x7a#8

@[expose] def SsBytesTag.tagVal : SsBytesTag → BitVec 64
  | .localIk => 18#64 | .remoteIk => 26#64 | .rootKey => 34#64
  | .aliceBk => 106#64 | .pqState => 122#64

@[expose] def SsBytesTag.jtIdx : SsBytesTag → Nat
  | .localIk => 1 | .remoteIk => 2 | .rootKey => 3
  | .aliceBk => 12 | .pqState => 14

@[expose] def SsBytesTag.jtLocalOff : SsBytesTag → Nat
  | .localIk => 0x1b8 | .remoteIk => 0x1a4 | .rootKey => 0x17c
  | .aliceBk => 0xc0 | .pqState => 0xec

@[expose] def SsBytesTag.spOff : SsBytesTag → BitVec 64
  | .localIk => 0x940#64 | .remoteIk => 0x958#64 | .rootKey => 0x970#64
  | .aliceBk => 0x9a0#64 | .pqState => 0x9b8#64

set_option maxHeartbeats 400000 in
/-- Steps `encodeProto3Bytes tag.tagByte fieldBs` from `+0x2148` back to `+0x2148`. -/
theorem ss_step_bytes_at_2148 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (a : MdpArgs)
    (tag : SsBytesTag) (fieldBs rest : List (BitVec 8))
    (prevBuf curPtr : BitVec 64) (dq : Dfrac)
    (rem pa sa : Nat) (rb0 r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 240 + chainMergeSubStack m pops ≤ rem)
    (h24 : fieldBs.length ≤ 2 ^ 24)
    (hlen62 : (encodeProto3Bytes tag.tagByte fieldBs ++ rest).length < 2 ^ 62)
    (hpa : mallocPhysCost 72 + proto3BytesDecodePhys fieldBs ≤ pa)
    (hsa : mallocSlotsCost 72 + proto3BytesDecodeSlots fieldBs ≤ sa)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrt : RuntimeSatisfiesModule pl) (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : ∀ p s d dqO dqD b pa sa, AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
        (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
        (fun k bp => ProstDecodeErrorInnerOwn m.Block bp k 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (hs : MdpMergeSavedRegs rb0 a prevBuf r)
    (hk : ∀ rOut : MachineRegs,
      MdpMergeSavedRegs rb0 a prevBuf rOut →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2148#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow (rb0.sp - 0xcf0#64) rem ∗
          RustVecU8Own m.Block ((rb0.sp - 0xcf0#64) + tag.spOff) .full fieldBs ∗
          CliProstBufCursorOwn ((rb0.sp - 0xcf0#64) + 0xbf8#64) ((rb0.sp - 0xcf0#64) + 0x930#64)
            (curPtr + BitVec.ofNat 64 (encodeProto3Bytes tag.tagByte fieldBs).length) rest ∗
          ptsTo (curPtr + BitVec.ofNat 64 (encodeProto3Bytes tag.tagByte fieldBs).length) dq rest ∗
          m.Heap (pa - proto3BytesDecodePhys fieldBs) (sa - proto3BytesDecodeSlots fieldBs) ∗
          (ptsTo curPtr dq (encodeProto3Bytes tag.tagByte fieldBs) ∗ Frame)) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2148#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗
        ptsToU64 (spF + tag.spOff) .full 0#64 ∗
        ptsToU64 ((spF + tag.spOff) + 8#64) .full 1#64 ∗
        ptsToU64 ((spF + tag.spOff) + 16#64) .full 0#64 ∗
        CliProstBufCursorOwn (spF + 0xbf8#64) (spF + 0x930#64) curPtr
          (encodeProto3Bytes tag.tagByte fieldBs ++ rest) ∗
        ptsTo curPtr dq (encodeProto3Bytes tag.tagByte fieldBs ++ rest) ∗
        m.Heap pa sa ∗ Frame) post := by
  intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bd : spF.toNat + 0xc90 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hvec24 : (spF + tag.spOff).toNat + 24 ≤ 2 ^ 64 := by
    cases tag <;> (dsimp only [SsBytesTag.spOff, spF]; bv_omega)
  by_cases hnil : fieldBs.length = 0
  · have hf0 : fieldBs = [] := List.eq_nil_of_length_eq_zero hnil
    subst hf0
    simp only [encodeProto3Bytes, proto3BytesDecodePhys, proto3BytesDecodeSlots,
      List.length_nil, ↓reduceIte, List.nil_append, Nat.sub_zero] at hk ⊢
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hk
    have hempty := pack_empty_vec_u8 (block := m.Block)
      (hdrPtr := spF + tag.spOff) (bufPtr := 1#64) hvec24 (by decide)
    sep_rw [hempty]
    exact Reaches.mono_pre (by rw [ptsTo_nil curPtr dq]; dsimp only [spF]; sep_frame) (hk r hs)
  · have hpos : 1 ≤ fieldBs.length := by omega
    have hmax := rawVecGrowCap0_le_max h24
    have hbm_st := (chainMergeSubStack_bounds m pops).2.1
    let vBs := encodeVarint (BitVec.ofNat 64 fieldBs.length)
    have hseg_eq : encodeProto3Bytes tag.tagByte fieldBs = [tag.tagByte] ++ (vBs ++ fieldBs) := by
      simp [encodeProto3Bytes, hnil, vBs]
    have hlist_eq : encodeProto3Bytes tag.tagByte fieldBs ++ rest =
        tag.tagByte :: (vBs ++ (fieldBs ++ rest)) := by rw [hseg_eq]; simp
    simp only [proto3BytesDecodePhys, proto3BytesDecodeSlots, hnil, ↓reduceIte] at hpa hsa hk ⊢
    have hlen62' : (encodeProto3Bytes tag.tagByte fieldBs ++ rest).length < 2 ^ 62 := hlen62
    rw [hlist_eq] at hlen62 ⊢
    have hp72 : mallocPhysCost 72 ≤ pa := by omega
    have hs72 : mallocSlotsCost 72 ≤ sa := by omega
    refine Reaches.mono_pre (by dsimp only [spF]; sep_frame) <|
      mdp_step_tag_from_2148 m pops a tag.tagByte tag.tagVal 2#64 tag.jtIdx tag.jtLocalOff
        prevBuf curPtr dq (vBs ++ (fieldBs ++ rest)) rem pa sa rb0 r
        (ptsToU64 (spF + tag.spOff) .full 0#64 ∗
          ptsToU64 ((spF + tag.spOff) + 8#64) .full 1#64 ∗
          ptsToU64 ((spF + tag.spOff) + 16#64) .full 0#64 ∗ Frame) post
        hsp0 hf_le hrem
        (by cases tag <;> decide) (by cases tag <;> rfl) (by cases tag <;> rfl) (by decide)
        (by cases tag <;> decide) (by cases tag <;> decide) (by cases tag <;> decide)
        (fun base => by cases tag <;> (rw [BitVec.add_assoc]; apply congrArg (base + ·); decide))
        hlen62 hp72 hs72 hpl hctx hwire hslow hs fun rJt hsJt hx0Jt _ => ?_
    have hlen_bm : (encodeVarint (BitVec.ofNat 64 fieldBs.length)).length + (fieldBs.length + rest.length) < 2 ^ 62 := by
      simp [vBs, List.length_append] at hlen62; omega
    have hpa_bm : bytesMergeFreshPhys fieldBs.length ≤ pa := by omega
    have hsa_bm : bytesMergeFreshSlots fieldBs.length ≤ sa := by omega
    obtain ⟨hlen_seg, _, hsplit2, hcomb_seg⟩ := proto3Bytes_cursor_split curPtr dq hnil hlen62'
    have hsp_j := hsJt.1; have hx24_j := hsJt.2.2.2.2.2.1; have hx29_j := hsJt.2.2.2.2.2.2.2.2.2.2.1
    have hr_j : rJt = { rJt with x0 := 2#64, sp := spF, x24 := spF + 0x940#64, x29 := spF + 0xc90#64 } := by
      cases rJt; dsimp [spF] at hx0Jt hsp_j hx24_j hx29_j; subst hx0Jt hsp_j hx24_j hx29_j; rfl
    let loff := tag.jtLocalOff; let voff := tag.jtLocalOff + 8
    have hbm := liftMdpAtomOk mdpPrevMergeCoreAtom 0x20fc
      (handshake_bytes_merge_fresh_nonempty_ok m ((rb0.sp - 0xcf0#64) + tag.spOff) 1#64
        ((rb0.sp - 0xcf0#64) + 0xbf8#64) ((rb0.sp - 0xcf0#64) + 0x930#64) (curPtr + 1#64) dq
        fieldBs rest pa sa hpl hctx hrt_ctx hm hrt hwire hslow)
    cases tag <;> (
      dsimp only [SsBytesTag.jtLocalOff, SsBytesTag.spOff, SsBytesTag.tagByte, spF] at hvec24 hlen_seg hsplit2 hcomb_seg hbm hk ⊢
      refine reaches_with_mdpSub mdpPrevMergeCoreAtom 0x20fc loff hpl hctx mdpPrevMergeCoreAtom_ok
        (by decide) (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
      have _ := hsub
      have hv := hven mdpPrevMergeCoreAtom.id voff
      dsimp only [loff, voff, SsBytesTag.jtLocalOff, Nat.reduceAdd] at hv ⊢
      rw [hr_j]; dsimp only [spF]; sym_steps
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [show ((rb0.sp - 0xcf0#64) + 0xc90#64) - 152#64 = (rb0.sp - 0xcf0#64) + 0xbf8#64 by bv_omega]
      sym_call hbm
      have hcs2 : CalleeSavedPreserved _ _ := ‹_›
      have hs2 := mdpMergeSavedRegs_call2 hsJt hsJt hcs2
      sym_open_inv as ⟨hx0_2⟩; rw [hlen_seg, hsplit2, hx0_2]; sym_steps to 0x4c; sym_bind_regs rOut
      refine reaches_exit_sub pl ctx 0x2148#64 ?_
      refine Reaches.mono_pre ?_ (hk rOut (mdpMergeSavedRegs_postCall rOut hsJt hs2))
      rw [← hcomb_seg]; sep_frame)

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2b
