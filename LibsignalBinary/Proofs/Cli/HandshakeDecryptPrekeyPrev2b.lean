/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ParseProstBytes1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `message_decrypt_prekey` Archived-Session Scalar & Bytes Field Steps (`Cli.HandshakeDecryptPrekeyPrev2b`)

Proves `ss_step_ver_b324`, `ss_step_u32_b323`, and `ss_step_bytes_b323` for the
`SessionStructure` merge loop (`b324 -> b323`, `b323 -> b323`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2b

open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open ProofLib.V4 (AllocaId Val wpOps)
open ProofLib.Arm64.V5 (aapcs64GprVals)
open GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecomp (cliHsMsgDecryptPrekey_hints)
open AtomSep (
  SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU32 ptsToU64
  ptsTo_nil ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (encodeVarint)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (CliProstBufCursorOwn)
open LibsignalBinary.Proofs.Cli.ParseProstBytes1 (bv_add_ofNat_assoc)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpArgs MdpEnv MdpHab mdpMcs mdpSymAddr mdpWpBlock mdpWpOps mdpRegsOfGprs ab0_bound
  mdp_envs_rhs mdp_wp_abi_1 mdp_wp_abi_2
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  encodeVarint_length_bounds
  encodeProto3U32 encodeProto3Bytes
  bytesMergeFreshPhys bytesMergeFreshSlots proto3BytesDecodePhys proto3BytesDecodeSlots
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a (
  handshakeDecodeVarintEncodeSpec handshake_decode_varint_encode_ok
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1b (
  handshakeBytesMergeFreshSpec handshake_bytes_merge_fresh_nonempty_ok
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c (
  rawVecGrowCap0_le_max pack_empty_vec_u8 proto3U32_cursor_split proto3Bytes_cursor_split
  chainMergeSubStack_bounds chainMergeSubStack_le
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2a (
  mdpPrevLoopArgs mdp_step_tag_b324 mdp_step_tag_b323
)

attribute [local irreducible] mallocPhysCost mallocSlotsCost

/-! ## 1. `sessionVersion = 4` Step (`b324 -> b330 -> b331 -> b396 -> b323`) -/

set_option maxHeartbeats 400000 in
/-- Steps `encodeProto3U32 0x08#8 4#32 = [0x08#8, 0x04#8]` from `b324` (`+0x2154`) via `b396`
to `b323` (`+0x2148`). -/
theorem ss_step_ver_b324 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp) (a : MdpArgs)
    (prevBuf curPtr : BitVec 64) (dq : Dfrac) (rest : List (BitVec 8))
    (pa sa : Nat) (v8 v9 : BitVec 128)
    (hlen62 : (encodeProto3U32 0x08#8 4#32 ++ rest).length < 2 ^ 62)
    (hp72 : mallocPhysCost 72 ≤ pa) (hs72 : mallocSlotsCost 72 ≤ sa) :
    (ctx ∗
     ptsToU32 (ab 0 + 0xa88#64) .full 0#32 ∗
     CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64) curPtr
       (encodeProto3U32 0x08#8 4#32 ++ rest) ∗
     ptsTo curPtr dq (encodeProto3U32 0x08#8 4#32 ++ rest) ∗
     m.Heap pa sa ∗
     (∀ₛ v8' v9' : BitVec 128,
       (ctx ∗
        ptsToU32 (ab 0 + 0xa88#64) .full 4#32 ∗
        CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64)
          (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x08#8 4#32).length) rest ∗
        ptsTo (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x08#8 4#32).length) dq rest ∗
        ptsTo curPtr dq (encodeProto3U32 0x08#8 4#32) ∗
        m.Heap pa sa) -∗
       mdpWpBlock pl ctx m pops sops ab retPost tailPost 323
         (mdpPrevLoopArgs ab a prevBuf v8' v9'))) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 324
      (mdpPrevLoopArgs ab a prevBuf v8 v9) := by
  let vBs := encodeVarint 4#64
  have hlist_eq : encodeProto3U32 0x08#8 4#32 ++ rest = 0x08#8 :: (vBs ++ rest) := rfl
  rw [hlist_eq] at hlen62 ⊢
  ipm enter as [hctx, hver, hcur, hpts, hheap, hk]
  ipm goal apply by mdp_step_tag_b324 E hab retPost tailPost a 0x08#8 8#64 0#64 0 prevBuf
    curPtr dq (vBs ++ rest) pa sa v8 v9 (by decide) rfl rfl (by decide) (by decide)
    (by decide) (by decide) hlen62 hp72 hs72
  ipm goal split left [hctx]; · ipm goal exact hctx
  ipm goal split left [hcur]; · ipm goal exact hcur
  ipm goal split left [hpts]; · ipm goal exact hpts
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm intro pure v8_1; ipm intro pure v9_1
  ipm intro hpost1
  ipm have [hctx1, hcur1, hpts1, hheap1] from hyp hpost1
  have hlen_c1 : (vBs ++ rest).length < 2 ^ 64 := by simp [List.length_cons, List.length_append] at hlen62 ⊢; omega
  have hsplit1 : ptsTo curPtr dq (0x08#8 :: (vBs ++ rest)) =
      (ptsTo curPtr dq [0x08#8] ∗ ptsTo (curPtr + 1#64) dq (vBs ++ rest)) :=
    ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [0x08#8]) (bs2 := vBs ++ rest)
      (by simp only [List.length_cons, List.length_nil, List.length_append] at hlen62 ⊢; omega)
  ipm have [hpts_tag, hpts_tail] consuming [hpts1] by Entails.of_eq hsplit1
  dsimp only [HandshakeDecryptPrekeyPrev2a.mdpPrevSwitchTarget, List.singleton_append]
  v5_ipm_do prog_steps_block
  mdp_exec 55, 12, 1, 2,
    (handshake_decode_varint_encode_ok m (ab 0 + 0xbf8#64) (ab 0 + 0x930#64) (curPtr + 1#64) dq
      4#64 rest pa sa E.hpl E.hctx E.hproto.wire (E.hs.decode_varint_slow_ok _ _ _ .full dq _ pa sa)),
    handshakeDecodeVarintEncodeSpec, [hcur1, hpts_tail, hheap1] by
    ipm goal split left []
    · ipm goal pure; exact ⟨rfl, hlen_c1, hp72, hs72⟩
    · ipm frame
  ipm intro pure r0; ipm intro pure r1; ipm intro hpost2
  ipm have [pure hres2, hcur2, hpts_tail2, hheap2] from hyp hpost2
  rcases hres2 with ⟨hr0, hr1⟩
  subst hr0 hr1
  mdp_step_ops
  v5_ipm_do prog_steps_block
  have hptr2 : (curPtr + 1#64) + BitVec.ofNat 64 vBs.length =
      curPtr + BitVec.ofNat 64 (encodeProto3U32 0x08#8 4#32).length :=
    bv_add_ofNat_assoc curPtr 1 1 (by decide)
  have hsplit2 : ptsTo (curPtr + 1#64) dq (vBs ++ rest) =
      (ptsTo (curPtr + 1#64) dq vBs ∗
        ptsTo (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x08#8 4#32).length) dq rest) := by
    rw [← hptr2]; exact ptsTo_append (by simp [vBs] at hlen62 ⊢; omega)
  have hcomb_seg : (ptsTo curPtr dq [0x08#8] ∗ ptsTo (curPtr + 1#64) dq vBs) =
      ptsTo curPtr dq (encodeProto3U32 0x08#8 4#32) :=
    (ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [0x08#8]) (bs2 := vBs) (by decide)).symm
  ipm have [hpts_v, hpts_rest] consuming [hpts_tail2] by Entails.of_eq hsplit2
  ipm have hpts_seg consuming [hpts_tag, hpts_v] by Entails.of_eq hcomb_seg
  ipm have hcur2 consuming [hcur2] by
    Entails.of_eq (by rw [hptr2] :
      CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64)
        ((curPtr + 1#64) + BitVec.ofNat 64 vBs.length) rest =
      CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64)
        (curPtr + BitVec.ofNat 64 (encodeProto3U32 0x08#8 4#32).length) rest)
  rename_i v8_2 _hv8 v9_2 _hv9
  ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ v8_2
  ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ v9_2
  ipm goal apply hyp hk2
  ipm frame

/-! ## 2. `u32` & `bytes` Field Steps (`b323 -> b323`) -/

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

@[expose] def SsU32Tag.spOff : SsU32Tag → BitVec 64
  | .prevCtr => 0xa8c#64 | .remReg => 0xa90#64 | .locReg => 0xa94#64

set_option maxHeartbeats 400000 in
/-- Steps `encodeProto3U32 tag.tagByte val` from `b323` (`+0x2148`) back to `b323`. -/
theorem ss_step_u32_b323 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp) (a : MdpArgs)
    (tag : SsU32Tag) (val : BitVec 32)
    (prevBuf curPtr : BitVec 64) (dq : Dfrac) (rest : List (BitVec 8))
    (pa sa : Nat) (v8 v9 : BitVec 128)
    (hlen62 : (encodeProto3U32 tag.tagByte val ++ rest).length < 2 ^ 62)
    (hp72 : mallocPhysCost 72 ≤ pa) (hs72 : mallocSlotsCost 72 ≤ sa) :
    (ctx ∗
     ptsToU32 (ab 0 + tag.spOff) .full 0#32 ∗
     CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64) curPtr
       (encodeProto3U32 tag.tagByte val ++ rest) ∗
     ptsTo curPtr dq (encodeProto3U32 tag.tagByte val ++ rest) ∗
     m.Heap pa sa ∗
     (∀ₛ v8' v9' : BitVec 128,
       (ctx ∗
        ptsToU32 (ab 0 + tag.spOff) .full val ∗
        CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64)
          (curPtr + BitVec.ofNat 64 (encodeProto3U32 tag.tagByte val).length) rest ∗
        ptsTo (curPtr + BitVec.ofNat 64 (encodeProto3U32 tag.tagByte val).length) dq rest ∗
        ptsTo curPtr dq (encodeProto3U32 tag.tagByte val) ∗
        m.Heap pa sa) -∗
       mdpWpBlock pl ctx m pops sops ab retPost tailPost 323
         (mdpPrevLoopArgs ab a prevBuf v8' v9'))) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 323
      (mdpPrevLoopArgs ab a prevBuf v8 v9) := by
  by_cases hv0 : val = 0#32
  · subst hv0
    simp only [encodeProto3U32, ↓reduceIte, List.nil_append, List.length_nil]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ptsTo_nil curPtr dq]
    ipm enter as [hctx, hu32, hcur, hpts, hheap, hk]
    ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ v8
    ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ v9
    ipm goal apply hyp hk2
    ipm frame
  · have hseg_eq : encodeProto3U32 tag.tagByte val =
        [tag.tagByte] ++ encodeVarint (val.zeroExtend 64) := by
      simp [encodeProto3U32, hv0]
    have hlist_eq : encodeProto3U32 tag.tagByte val ++ rest =
        tag.tagByte :: (encodeVarint (val.zeroExtend 64) ++ rest) := by
      rw [hseg_eq]; rfl
    have hlen62' : (encodeProto3U32 tag.tagByte val ++ rest).length < 2 ^ 62 := hlen62
    obtain ⟨hlen_seg, hptr2, hsplit2, hcomb_seg⟩ := proto3U32_cursor_split curPtr dq hv0 hlen62'
    rw [hlist_eq] at hlen62 ⊢
    ipm enter as [hctx, hu32, hcur, hpts, hheap, hk]
    ipm goal apply by mdp_step_tag_b323 E hab retPost tailPost a tag.tagByte tag.tagVal 0#64
      tag.jtIdx prevBuf curPtr dq (encodeVarint (val.zeroExtend 64) ++ rest) pa sa v8 v9
      (by cases tag <;> decide) (by cases tag <;> rfl) (by cases tag <;> rfl) (by decide)
      (by cases tag <;> decide) (by cases tag <;> decide) (by cases tag <;> decide)
      hlen62 hp72 hs72
    ipm goal split left [hctx]; · ipm goal exact hctx
    ipm goal split left [hcur]; · ipm goal exact hcur
    ipm goal split left [hpts]; · ipm goal exact hpts
    ipm goal split left [hheap]; · ipm goal exact hheap
    ipm intro pure v8_1; ipm intro pure v9_1
    ipm intro hpost1
    ipm have [hctx1, hcur1, hpts1, hheap1] from hyp hpost1
    have hsplit1 : ptsTo curPtr dq (tag.tagByte :: (encodeVarint (val.zeroExtend 64) ++ rest)) =
        (ptsTo curPtr dq [tag.tagByte] ∗
         ptsTo (curPtr + 1#64) dq (encodeVarint (val.zeroExtend 64) ++ rest)) :=
      ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [tag.tagByte])
        (bs2 := encodeVarint (val.zeroExtend 64) ++ rest)
        (by simp only [List.length_cons, List.length_nil, List.length_append] at hlen62 ⊢; omega)
    ipm have [hpts_tag, hpts_tail] consuming [hpts1] by Entails.of_eq hsplit1
    have hlen_c1 : (encodeVarint (val.zeroExtend 64) ++ rest).length < 2 ^ 64 := by
      simp only [List.length_cons, List.length_append] at hlen62 ⊢; omega
    cases tag <;> (
      dsimp only [SsU32Tag.jtIdx, SsU32Tag.spOff, SsU32Tag.tagByte,
        HandshakeDecryptPrekeyPrev2a.mdpPrevSwitchTarget, List.singleton_append] at *
      v5_ipm_do prog_steps_block
      mdp_exec 55, 12, 1, 2,
        (handshake_decode_varint_encode_ok m (ab 0 + 0xbf8#64) (ab 0 + 0x930#64) (curPtr + 1#64) dq
          (val.zeroExtend 64) rest pa sa E.hpl E.hctx E.hproto.wire
          (E.hs.decode_varint_slow_ok _ _ _ .full dq _ pa sa)),
        handshakeDecodeVarintEncodeSpec, [hcur1, hpts_tail, hheap1] by
        ipm goal split left []
        · ipm goal pure; exact ⟨rfl, hlen_c1, hp72, hs72⟩
        · ipm frame
      ipm intro pure r0; ipm intro pure r1; ipm intro hpost2
      ipm have [pure hres2, hcur2, hpts_tail2, hheap2] from hyp hpost2
      rcases hres2 with ⟨hr0, hr1⟩
      subst hr0 hr1
      mdp_step_ops
      v5_ipm_do prog_steps_block
      ipm have [hpts_v, hpts_rest] consuming [hpts_tail2] by Entails.of_eq hsplit2
      ipm have hpts_seg consuming [hpts_tag, hpts_v] by Entails.of_eq hcomb_seg
      ipm have hcur2 consuming [hcur2] by
        Entails.of_eq (by rw [hptr2] :
          CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64)
            ((curPtr + 1#64) + BitVec.ofNat 64 (encodeVarint (val.zeroExtend 64)).length) rest =
          CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64)
            (curPtr + BitVec.ofNat 64 (encodeProto3U32 _ val).length) rest)
      rename_i v8_2 _hv8 v9_2 _hv9
      ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ v8_2
      ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ v9_2
      ipm goal apply hyp hk2
      ipm frame
      ipm goal exact H)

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

@[expose] def SsBytesTag.spOff : SsBytesTag → BitVec 64
  | .localIk => 0x940#64 | .remoteIk => 0x958#64 | .rootKey => 0x970#64
  | .aliceBk => 0x9a0#64 | .pqState => 0x9b8#64

set_option maxHeartbeats 400000 in
/-- Steps `encodeProto3Bytes tag.tagByte fieldBs` from `b323` (`+0x2148`) back to `b323`. -/
theorem ss_step_bytes_b323 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp) (a : MdpArgs)
    (tag : SsBytesTag) (fieldBs rest : List (BitVec 8))
    (prevBuf curPtr : BitVec 64) (dq : Dfrac)
    (pa sa : Nat) (v8 v9 : BitVec 128)
    (h24 : fieldBs.length ≤ 2 ^ 24)
    (hlen62 : (encodeProto3Bytes tag.tagByte fieldBs ++ rest).length < 2 ^ 62)
    (hpa : mallocPhysCost 72 + proto3BytesDecodePhys fieldBs ≤ pa)
    (hsa : mallocSlotsCost 72 + proto3BytesDecodeSlots fieldBs ≤ sa) :
    (ctx ∗
     ptsToU64 (ab 0 + tag.spOff) .full 0#64 ∗
     ptsToU64 ((ab 0 + tag.spOff) + 8#64) .full 1#64 ∗
     ptsToU64 ((ab 0 + tag.spOff) + 16#64) .full 0#64 ∗
     CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64) curPtr
       (encodeProto3Bytes tag.tagByte fieldBs ++ rest) ∗
     ptsTo curPtr dq (encodeProto3Bytes tag.tagByte fieldBs ++ rest) ∗
     m.Heap pa sa ∗
     (∀ₛ v8' v9' : BitVec 128,
       (ctx ∗
        RustVecU8Own m.Block (ab 0 + tag.spOff) .full fieldBs ∗
        CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64)
          (curPtr + BitVec.ofNat 64 (encodeProto3Bytes tag.tagByte fieldBs).length) rest ∗
        ptsTo (curPtr + BitVec.ofNat 64 (encodeProto3Bytes tag.tagByte fieldBs).length) dq rest ∗
        ptsTo curPtr dq (encodeProto3Bytes tag.tagByte fieldBs) ∗
        m.Heap (pa - proto3BytesDecodePhys fieldBs) (sa - proto3BytesDecodeSlots fieldBs)) -∗
       mdpWpBlock pl ctx m pops sops ab retPost tailPost 323
         (mdpPrevLoopArgs ab a prevBuf v8' v9'))) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 323
      (mdpPrevLoopArgs ab a prevBuf v8 v9) := by
  have hvec24 : (ab 0 + tag.spOff).toNat + 24 ≤ 2 ^ 64 := by
    cases tag
    · exact ab0_bound hab (off := 0x940) (len := 24) (by decide)
    · exact ab0_bound hab (off := 0x958) (len := 24) (by decide)
    · exact ab0_bound hab (off := 0x970) (len := 24) (by decide)
    · exact ab0_bound hab (off := 0x9a0) (len := 24) (by decide)
    · exact ab0_bound hab (off := 0x9b8) (len := 24) (by decide)
  by_cases hnil : fieldBs.length = 0
  · have hf0 : fieldBs = [] := List.eq_nil_of_length_eq_zero hnil
    subst hf0
    simp only [encodeProto3Bytes, proto3BytesDecodePhys, proto3BytesDecodeSlots,
      List.length_nil, ↓reduceIte, List.nil_append, Nat.sub_zero]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ptsTo_nil curPtr dq]
    ipm enter as [hctx, hw0, hw1, hw2, hcur, hpts, hheap, hk]
    ipm have hvec consuming [hw0, hw1, hw2] by
      pack_empty_vec_u8 (block := m.Block) (hdrPtr := ab 0 + tag.spOff) (bufPtr := 1#64)
        hvec24 (by decide)
    ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ v8
    ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ v9
    ipm goal apply hyp hk2
    ipm frame
  · have hpos : 1 ≤ fieldBs.length := by omega
    have hmax := rawVecGrowCap0_le_max h24
    let vBs := encodeVarint (BitVec.ofNat 64 fieldBs.length)
    have hseg_eq : encodeProto3Bytes tag.tagByte fieldBs = [tag.tagByte] ++ (vBs ++ fieldBs) := by
      simp [encodeProto3Bytes, hnil, vBs]
    have hlist_eq : encodeProto3Bytes tag.tagByte fieldBs ++ rest =
        tag.tagByte :: (vBs ++ (fieldBs ++ rest)) := by rw [hseg_eq]; simp
    simp only [proto3BytesDecodePhys, proto3BytesDecodeSlots, hnil, ↓reduceIte] at hpa hsa ⊢
    have hlen62' : (encodeProto3Bytes tag.tagByte fieldBs ++ rest).length < 2 ^ 62 := hlen62
    obtain ⟨hlen_seg, hptr2, hsplit2, hcomb_seg⟩ := proto3Bytes_cursor_split curPtr dq hnil hlen62'
    rw [hlist_eq] at hlen62 ⊢
    have hp72 : mallocPhysCost 72 ≤ pa := by omega
    have hs72 : mallocSlotsCost 72 ≤ sa := by omega
    have hpa_bm : bytesMergeFreshPhys fieldBs.length ≤ pa := by omega
    have hsa_bm : bytesMergeFreshSlots fieldBs.length ≤ sa := by omega
    have hlen_bm : (vBs ++ (fieldBs ++ rest)).length < 2 ^ 62 := by
      simp [vBs, List.length_append] at hlen62 ⊢; omega
    ipm enter as [hctx, hw0, hw1, hw2, hcur, hpts, hheap, hk]
    ipm goal apply by mdp_step_tag_b323 E hab retPost tailPost a tag.tagByte tag.tagVal 2#64
      tag.jtIdx prevBuf curPtr dq (vBs ++ (fieldBs ++ rest)) pa sa v8 v9
      (by cases tag <;> decide) (by cases tag <;> rfl) (by cases tag <;> rfl) (by decide)
      (by cases tag <;> decide) (by cases tag <;> decide) (by cases tag <;> decide)
      hlen62 hp72 hs72
    ipm goal split left [hctx]; · ipm goal exact hctx
    ipm goal split left [hcur]; · ipm goal exact hcur
    ipm goal split left [hpts]; · ipm goal exact hpts
    ipm goal split left [hheap]; · ipm goal exact hheap
    ipm intro pure v8_1; ipm intro pure v9_1
    ipm intro hpost1
    ipm have [hctx1, hcur1, hpts1, hheap1] from hyp hpost1
    have hsplit1 : ptsTo curPtr dq (tag.tagByte :: (vBs ++ (fieldBs ++ rest))) =
        (ptsTo curPtr dq [tag.tagByte] ∗
         ptsTo (curPtr + 1#64) dq (vBs ++ (fieldBs ++ rest))) :=
      ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [tag.tagByte])
        (bs2 := vBs ++ (fieldBs ++ rest))
        (by simp only [List.length_cons, List.length_nil, List.length_append] at hlen62 ⊢; omega)
    ipm have [hpts_tag, hpts_tail] consuming [hpts1] by Entails.of_eq hsplit1
    have _hbm_b := (chainMergeSubStack_bounds m pops).2.1
    have _hcm_le := chainMergeSubStack_le m pops
    have hbm := handshake_bytes_merge_fresh_nonempty_ok m (ab 0 + tag.spOff) 1#64
      (ab 0 + 0xbf8#64) (ab 0 + 0x930#64) (curPtr + 1#64) dq fieldBs rest pa sa
      E.hpl E.hctx E.hs.runtimeCtx E.hm E.hs.runtime E.hproto.wire
      (fun p s d dqO dqD b pa0 sa0 => E.hs.decode_varint_slow_ok p s d dqO dqD b pa0 sa0)
    cases tag <;> (
      dsimp only [SsBytesTag.jtIdx, SsBytesTag.spOff, SsBytesTag.tagByte,
        HandshakeDecryptPrekeyPrev2a.mdpPrevSwitchTarget, List.singleton_append] at *
      v5_ipm_do (prog_enter; prog_steps)
      mdp_exec 58, 3, 3, 1, hbm,
        handshakeBytesMergeFreshSpec, [hw0, hw1, hw2, hcur1, hpts_tail, hheap1] by
        ipm goal split left []
        · ipm goal pure
          exact ⟨rfl, rfl, rfl, hvec24, hpos, hlen_bm, hmax, hp72, hs72, hpa_bm, hsa_bm⟩
        · ipm frame
      ipm intro pure r0; ipm intro hpost2
      ipm have [pure hr0, hvec, hcur2, hpts_tail2, hheap2] from hyp hpost2
      subst hr0
      mdp_step_ops
      ipm have [hpts_v, hpts_rest] consuming [hpts_tail2] by Entails.of_eq hsplit2
      ipm have hpts_seg consuming [hpts_tag, hpts_v] by Entails.of_eq hcomb_seg
      ipm have hcur2 consuming [hcur2] by
        Entails.of_eq (by rw [hptr2] :
          CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64)
            ((curPtr + 1#64) + BitVec.ofNat 64 (vBs.length + fieldBs.length)) rest =
          CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64)
            (curPtr + BitVec.ofNat 64 (encodeProto3Bytes _ fieldBs).length) rest)
      rename_i v8_2 _hv8 v9_2 _hv9
      ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ v8_2
      ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ v9_2
      ipm goal apply hyp hk2
      ipm frame)

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2b
