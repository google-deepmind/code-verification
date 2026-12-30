/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSignalMessage -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2c -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.ParseProstBytes1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2c
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `message_decrypt_prekey` Archived-Session `receiverChains` Steps (`Cli.HandshakeDecryptPrekeyPrev2d`)

Proves `ss_step_one_rchain_b323` and `ss_step_rchains_b323` (`receiverChains`, repeated tag
`0x3a#8` with `grow_one_chain` + `104`-byte SIMD copy) for the `SessionStructure` merge loop
(`b323 -> b360 -> b361 -> b362 -> (b363) -> b322 -> b323`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2d

open Arm64 (leBytes64 leBytes128 word128OfBytesLE)
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open ProofLib.V4 (AllocaId Val wpOps)
open ProofLib.Arm64.V5 (aapcs64GprVals)
open GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecomp (cliHsMsgDecryptPrekey_hints)
open AtomSep (
  SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToU128 ptsToUninit
  emp_sepConj sepExists_intro
  pure_sepConj_intro_left ptsTo_nil ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalProtoCodec (encodeVarint)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (rawVecGrowOneSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HandshakeBase (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (CliProstBufCursorOwn)
open LibsignalBinary.Proofs.Cli.ParseProstBytes1 (bv_add_ofNat_assoc uninit_split_at)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpArgs MdpEnv MdpHab mdpMcs mdpSymAddr mdpWpBlock mdpWpOps mdpRegsOfGprs
  ab0_bound ab0_mod8 mdp_envs_rhs mdp_wp_abi_0 mdp_wp_abi_1
  mdp_wpBlock_elimBupd_of_pures_load mdp_reclaim_ptsTo_post
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPool)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2c (
  mdp_materialize_post mdp_wpBlock_elimUninit_of_pures_load
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  encodeDelimited encodeChainRaw encodeChainList
  chainDecodePhys chainDecodeSlots chainListDecodePhys chainListDecodeSlots
  ProtoChainSmall64Bounded
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c (
  protoChainSliceOwn_nil protoChainSliceOwn_append
  relocAny_protoChain relocAny_chainSlice
  leBytes128_of_len16 leBytes64_of_len8 split_bytes_104 ptsTo_chunks_104 uninit_chunks_104
  madd_104_eq chainMergeSubStack_le
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1 (
  EmptyProtoChainHdrOwn handshakeChainMergeFreshSpec handshake_chain_merge_fresh_ok
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2a (
  mdpPrevLoopArgs mdp_step_tag_b323
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2c (
  cst16Off20Val cst16Off20Val_split pack_empty_protoChainHdr
)

attribute [local simp]
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
attribute [local irreducible] mallocPhysCost mallocSlotsCost

local instance instMdpElimBupdBlk323 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 323 args) :=
  mdp_wpBlock_elimBupd_of_pures_load
    [(.const .w64 18446744073709551464#64, []), (.bin .add .w64, [7, 0])] .w64 0 _ (by rfl) (by rfl)

local instance instMdpElimUninitBlk361 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimUninit (mdpWpBlock pl ctx m pops sops ab retPost tailPost 361 args) :=
  mdp_wpBlock_elimUninit_of_pures_load
    [(.const .w64 144#64, []), (.bin .sub .w64, [7, 0]), (.allocaAddr 0 208, [])] .w128 0 _ (by rfl) (by rfl)

/-! ## 1. `receiverChains` `104`-Byte SIMD Copy (`b322 -> b323`) -/

private abbrev mdpCopyRchainArgs (ab : AllocaId → BitVec 64) (a : MdpArgs)
    (prevBuf : BitVec 64) (len : Nat) (v8 v9 : BitVec 128) : List Val :=
  [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 prevBuf,
   .int .w64 (ab 0 + 0x940#64), .int .w64 1#64, .int .w64 (ab 0 + 0xc90#64),
   .int .w64 (ab 0 + 0x940#64), .int .w64 (ab 0 + 0xa88#64),
   .int .w64 (BitVec.ofNat 64 len), .int .w64 (ab 0 + 0xaa0#64),
   .int .w64 0#64, .v128 v8, .v128 v9]

set_option maxHeartbeats 400000 in
/-- Copies the `104`-byte decoded `Chain` from `ab 0 + 0xaa0` into `bufPtr' + 104 * chs.length`
(`b322 -> b323`), reconstituting `VecProtoChainOwn ... (chs ++ [ch])` and reclaiming both
`ab 0 + 0xaa0..0xb08` and `ab 0 + 0xc00..0xc68` back to `ptsToUninit`. -/
private theorem ss_copy_rchain_b322 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp) (a : MdpArgs)
    (cap' : Nat) (prevBuf bufPtr' : BitVec 64)
    (ch : ProtoChainData) (chs : List ProtoChainData)
    (c0 c1 c2 c3 c4 c5 c6 : List (BitVec 8)) (H : SepProp)
    (pa' sa' : Nat) (v8 v9 : BitVec 128)
    (hlt_cap : chs.length < cap') (hc63 : cap' < 2 ^ 63) (h104c63 : 104 * cap' < 2 ^ 63)
    (hbp_ne : bufPtr' ≠ 0#64) (hbp_al : bufPtr'.toNat % 8 = 0)
    (hbp_bd : bufPtr'.toNat + 104 * cap' ≤ 2 ^ 64)
    (hc0 : c0.length = 16) (hc1 : c1.length = 16) (hc2 : c2.length = 16)
    (hc3 : c3.length = 16) (hc4 : c4.length = 16) (hc5 : c5.length = 16) (hc6 : c6.length = 8)
    (hreconst : ∀ dst : BitVec 64, dst.toNat + 104 ≤ 2 ^ 64 →
      (ptsTo dst .full (c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ c6)))))) ∗ H ⊢
        ProtoChainOwn m.Block dst .full ch)) :
    (ctx ∗
     ptsToU64 (ab 0 + 0x988#64) .full (BitVec.ofNat 64 cap') ∗
     ptsToU64 (ab 0 + 0x990#64) .full bufPtr' ∗
     ptsToU64 (ab 0 + 0x998#64) .full (BitVec.ofNat 64 chs.length) ∗
     ProtoChainSliceOwn m.Block bufPtr' .full chs ∗
     ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap' - chs.length)) ∗
     m.Block bufPtr' (104 * cap') ∗
     ptsTo (ab 0 + 0xaa0#64) .full (c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ c6)))))) ∗
     ptsTo (ab 0 + 0xc00#64) .full (c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ c6)))))) ∗
     H ∗ m.Heap pa' sa' ∗
     ((ctx ∗
       VecProtoChainOwn m.Block (ab 0 + 0x988#64) .full (chs ++ [ch]) ∗
       ptsToUninit (ab 0 + 0xaa0#64) 104 ∗
       ptsToUninit (ab 0 + 0xc00#64) 104 ∗
       m.Heap pa' sa') -∗
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 323
        (mdpPrevLoopArgs ab a prevBuf v8 v9))) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 322
      (mdpCopyRchainArgs ab a prevBuf chs.length v8 v9) := by
  let len := chs.length
  let dst := bufPtr' + BitVec.ofNat 64 (104 * len)
  have h104_lt64 : 104 * len < 2 ^ 64 := by dsimp [len]; omega
  have hdst104 : dst.toNat + 104 ≤ 2 ^ 64 := by
    dsimp only [dst]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h104_lt64,
        Nat.mod_eq_of_lt (by dsimp [len]; omega : bufPtr'.toNat + 104 * len < 2 ^ 64)]
    dsimp [len]; omega
  have hu_tail : ptsToUninit dst (104 * (cap' - len)) =
      (ptsToUninit dst 104 ∗
        ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (len + 1))) (104 * (cap' - (len + 1)))) := by
    have hsplit := uninit_split_at bufPtr' (104 * len) 104 (104 * cap') (by dsimp [len]; omega) hbp_bd
    rwa [show 104 * cap' - 104 * len = 104 * (cap' - len) by dsimp [len]; omega,
         show 104 * len + 104 = 104 * (len + 1) by dsimp [len]; omega,
         show 104 * cap' - 104 * (len + 1) = 104 * (cap' - (len + 1)) by dsimp [len]; omega] at hsplit
  have hsrc_split : ptsTo (ab 0 + 0xaa0#64) .full (c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ c6)))))) =
      (ptsTo (ab 0 + 0xaa0#64) .full c0 ∗ ptsTo (ab 0 + 0xab0#64) .full c1 ∗
       ptsTo (ab 0 + 0xac0#64) .full c2 ∗ ptsTo (ab 0 + 0xad0#64) .full c3 ∗
       ptsTo (ab 0 + 0xae0#64) .full c4 ∗ ptsTo (ab 0 + 0xaf0#64) .full c5 ∗
       ptsTo (ab 0 + 0xb00#64) .full c6) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      ptsTo_chunks_104 (ab 0 + 0xaa0#64) .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6
  have hdst_uninit : ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap' - chs.length)) =
      (ptsToUninit dst 16 ∗ ptsToUninit (dst + 16#64) 16 ∗ ptsToUninit (dst + 32#64) 16 ∗
       ptsToUninit (dst + 48#64) 16 ∗ ptsToUninit (dst + 64#64) 16 ∗ ptsToUninit (dst + 80#64) 16 ∗
       ptsToUninit (dst + 96#64) 8 ∗
       ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (len + 1))) (104 * (cap' - (len + 1)))) := by
    change ptsToUninit dst (104 * (cap' - len)) = _
    rw [hu_tail, uninit_chunks_104 dst hdst104]
    simp only [AtomSep.sepConj_assoc]
  have hmadd : bufPtr' + BitVec.ofNat 64 len * 104#64 = dst := madd_104_eq bufPtr' len h104_lt64
  have hlen_succ : BitVec.ofNat 64 len + 1#64 = BitVec.ofNat 64 (len + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; dsimp [len]; omega
  ipm enter as [hctx, hcap, hbuf, hlen, hsl, hun, hblk, haa0, hc00, hH, hheap, hk]
  ipm have [hs0, hs1, hs2, hs3, hs4, hs5, hs6] consuming [haa0] by Entails.of_eq hsrc_split
  ipm have [hd0, hd1, hd2, hd3, hd4, hd5, hd6, hu_rem] consuming [hun] by Entails.of_eq hdst_uninit
  have hs0' : ptsTo (ab 0 + 0xaa0#64) .full c0 = ptsToU128 (ab 0 + 0xaa0#64) .full (word128OfBytesLE c0 0) :=
    congrArg (ptsTo _ .full) (leBytes128_of_len16 hc0).symm
  have hs1' : ptsTo (ab 0 + 0xab0#64) .full c1 = ptsToU128 (ab 0 + 0xab0#64) .full (word128OfBytesLE c1 0) :=
    congrArg (ptsTo _ .full) (leBytes128_of_len16 hc1).symm
  have hs2' : ptsTo (ab 0 + 0xac0#64) .full c2 = ptsToU128 (ab 0 + 0xac0#64) .full (word128OfBytesLE c2 0) :=
    congrArg (ptsTo _ .full) (leBytes128_of_len16 hc2).symm
  have hs3' : ptsTo (ab 0 + 0xad0#64) .full c3 = ptsToU128 (ab 0 + 0xad0#64) .full (word128OfBytesLE c3 0) :=
    congrArg (ptsTo _ .full) (leBytes128_of_len16 hc3).symm
  have hs4' : ptsTo (ab 0 + 0xae0#64) .full c4 = ptsToU128 (ab 0 + 0xae0#64) .full (word128OfBytesLE c4 0) :=
    congrArg (ptsTo _ .full) (leBytes128_of_len16 hc4).symm
  have hs5' : ptsTo (ab 0 + 0xaf0#64) .full c5 = ptsToU128 (ab 0 + 0xaf0#64) .full (word128OfBytesLE c5 0) :=
    congrArg (ptsTo _ .full) (leBytes128_of_len16 hc5).symm
  have hs6' : ptsTo (ab 0 + 0xb00#64) .full c6 = ptsToU64 (ab 0 + 0xb00#64) .full (Arm64.word64OfBytesLE c6 0) :=
    congrArg (ptsTo _ .full) (leBytes64_of_len8 hc6).symm
  ipm have hs0 consuming [hs0] by Entails.of_eq hs0'
  ipm have hs1 consuming [hs1] by Entails.of_eq hs1'
  ipm have hs2 consuming [hs2] by Entails.of_eq hs2'
  ipm have hs3 consuming [hs3] by Entails.of_eq hs3'
  ipm have hs4 consuming [hs4] by Entails.of_eq hs4'
  ipm have hs5 consuming [hs5] by Entails.of_eq hs5'
  ipm have hs6 consuming [hs6] by Entails.of_eq hs6'
  v5_ipm_do (prog_enter; prog_pure_n 1; prog_load; prog_pure_n 4; prog_load; prog_pure_n 4)
  rw [hmadd]
  v5_ipm_do prog_steps_block
  have hdst_comb :
      (ptsToU128 dst .full (word128OfBytesLE c0 0) ∗
       ptsToU128 (dst + 16#64) .full (word128OfBytesLE c1 0) ∗
       ptsToU128 (dst + 32#64) .full (word128OfBytesLE c2 0) ∗
       ptsToU128 (dst + 48#64) .full (word128OfBytesLE c3 0) ∗
       ptsToU128 (dst + 64#64) .full (word128OfBytesLE c4 0) ∗
       ptsToU128 (dst + 80#64) .full (word128OfBytesLE c5 0) ∗
       ptsToU64 (dst + 96#64) .full (Arm64.word64OfBytesLE c6 0)) =
      ptsTo dst .full (c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ c6)))))) := by
    change (ptsTo dst .full (leBytes128 _) ∗ ptsTo _ .full (leBytes128 _) ∗
      ptsTo _ .full (leBytes128 _) ∗ ptsTo _ .full (leBytes128 _) ∗
      ptsTo _ .full (leBytes128 _) ∗ ptsTo _ .full (leBytes128 _) ∗
      ptsTo _ .full (leBytes64 _)) = _
    rw [leBytes128_of_len16 hc0, leBytes128_of_len16 hc1, leBytes128_of_len16 hc2,
        leBytes128_of_len16 hc3, leBytes128_of_len16 hc4, leBytes128_of_len16 hc5,
        leBytes64_of_len8 hc6]
    exact (ptsTo_chunks_104 dst .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6).symm
  have hsrc_comb :
      (ptsToU128 (ab 0 + 0xaa0#64) .full (word128OfBytesLE c0 0) ∗
       ptsToU128 (ab 0 + 0xab0#64) .full (word128OfBytesLE c1 0) ∗
       ptsToU128 (ab 0 + 0xac0#64) .full (word128OfBytesLE c2 0) ∗
       ptsToU128 (ab 0 + 0xad0#64) .full (word128OfBytesLE c3 0) ∗
       ptsToU128 (ab 0 + 0xae0#64) .full (word128OfBytesLE c4 0) ∗
       ptsToU128 (ab 0 + 0xaf0#64) .full (word128OfBytesLE c5 0) ∗
       ptsToU64 (ab 0 + 0xb00#64) .full (Arm64.word64OfBytesLE c6 0)) =
      ptsTo (ab 0 + 0xaa0#64) .full (c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ c6)))))) := by
    rw [← hs0', ← hs1', ← hs2', ← hs3', ← hs4', ← hs5', ← hs6', ← hsrc_split]
  have hraw104 : (c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ c6)))))).length = 104 := by
    simp [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
  have hhdr24 : (ab 0 + 0x988#64).toNat + 24 ≤ 2 ^ 64 :=
    ab0_bound hab (off := 0x988) (len := 24) (by decide)
  have hc_ne0 : cap' ≠ 0 := by omega
  have hlen_app : (chs ++ [ch]).length = len + 1 := by simp [len]
  have hpack_vec :
      (ptsToU64 (ab 0 + 0x988#64) .full (BitVec.ofNat 64 cap') ∗
       ptsToU64 (ab 0 + 0x990#64) .full bufPtr' ∗
       ptsToU64 (ab 0 + 0x998#64) .full (BitVec.ofNat 64 len + 1#64) ∗
       ProtoChainSliceOwn m.Block bufPtr' .full chs ∗
       ptsToU128 dst .full (word128OfBytesLE c0 0) ∗
       ptsToU128 (dst + 16#64) .full (word128OfBytesLE c1 0) ∗
       ptsToU128 (dst + 32#64) .full (word128OfBytesLE c2 0) ∗
       ptsToU128 (dst + 48#64) .full (word128OfBytesLE c3 0) ∗
       ptsToU128 (dst + 64#64) .full (word128OfBytesLE c4 0) ∗
       ptsToU128 (dst + 80#64) .full (word128OfBytesLE c5 0) ∗
       ptsToU64 (dst + 96#64) .full (Arm64.word64OfBytesLE c6 0) ∗
       H ∗
       ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (len + 1))) (104 * (cap' - (len + 1))) ∗
       m.Block bufPtr' (104 * cap')) ⊢
      VecProtoChainOwn m.Block (ab 0 + 0x988#64) .full (chs ++ [ch]) := by
    ipm enter as [hc, hb, hl, hsl0, hd0', hd1', hd2', hd3', hd4', hd5', hd6', hH0, hurem, hbk]
    ipm have hdst_raw consuming [hd0', hd1', hd2', hd3', hd4', hd5', hd6'] by Entails.of_eq hdst_comb
    ipm have hch_own consuming [hdst_raw, hH0] by hreconst dst hdst104
    ipm have hsl_app consuming [hsl0, hch_own] by
      Entails.of_eq (protoChainSliceOwn_append m.Block .full chs ch bufPtr' h104_lt64).symm
    ipm have hl consuming [hl] by
      Entails.of_eq (by rw [hlen_succ] :
        ptsToU64 (ab 0 + 0x998#64) .full (BitVec.ofNat 64 len + 1#64) =
        ptsToU64 (ab 0 + 0x998#64) .full (BitVec.ofNat 64 (len + 1)))
    unfold VecProtoChainOwn
    ipm goal exists cap'; ipm goal exists bufPtr'
    simp only [hc_ne0, ↓reduceIte, hlen_app, BitVec.add_assoc, BitVec.reduceAdd]
    ipm goal split left []
    · ipm goal pure; exact ⟨hhdr24, by dsimp [len]; omega, hc63, h104c63, hbp_ne, hbp_al, hbp_bd⟩
    · ipm frame
  ipm have hsrc_raw consuming [hs0, hs1, hs2, hs3, hs4, hs5, hs6] by Entails.of_eq hsrc_comb
  ipm goal apply by mdp_reclaim_ptsTo_post (p := ab 0 + 0xaa0#64) hraw104
  ipm goal split left [hsrc_raw]; · ipm goal exact hsrc_raw
  ipm intro hu_aa0
  ipm goal apply by mdp_reclaim_ptsTo_post (p := ab 0 + 0xc00#64) hraw104
  ipm goal split left [hc00]; · ipm goal exact hc00
  ipm intro hu_c00
  ipm have hvec consuming [hcap, hbuf, H, hsl, H111, H11, H1, H1111111, H111111, H11111, H1111, hH, hu_rem, hblk] by hpack_vec
  ipm goal apply hyp hk
  ipm frame

/-! ## 2. Single-`Chain` & Repeated `receiverChains` Steps (`b323 -> b323`) -/

set_option maxHeartbeats 600000 in
/-- Steps one `encodeDelimited 0x3a#8 (encodeChainRaw ch)` element from `b323` back to `b323`,
appending `ch` to `VecProtoChainOwn m.Block (ab 0 + 0x988#64) .full chs`. -/
theorem ss_step_one_rchain_b323 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (hpool : HandshakeSmallPool onExit pl ctx m)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp) (a : MdpArgs)
    (ch : ProtoChainData) (chs : List ProtoChainData) (rest : List (BitVec 8))
    (prevBuf curPtr : BitVec 64) (dq : Dfrac)
    (pa sa : Nat) (v8 v9 : BitVec 128)
    (hbody24 : (encodeChainRaw ch).length ≤ 2 ^ 24)
    (hch_b : ProtoChainSmall64Bounded ch)
    (hchs64 : chs.length ≤ 64)
    (hlen62 : (encodeDelimited 0x3a#8 (encodeChainRaw ch) ++ rest).length < 2 ^ 62)
    (hpa : mallocPhysCost 72 + chainDecodePhys pops ch + pops.callPhys ≤ pa)
    (hsa : mallocSlotsCost 72 + chainDecodeSlots pops ch + pops.callSlots ≤ sa) :
    (ctx ∗
     ptsToU128 (ab 0 + 0xd0#64) .full cst16Off20Val ∗
     VecProtoChainOwn m.Block (ab 0 + 0x988#64) .full chs ∗
     ptsToUninit (ab 0 + 0xaa0#64) 104 ∗
     ptsToUninit (ab 0 + 0xc00#64) 104 ∗
     CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64) curPtr
       (encodeDelimited 0x3a#8 (encodeChainRaw ch) ++ rest) ∗
     ptsTo curPtr dq (encodeDelimited 0x3a#8 (encodeChainRaw ch) ++ rest) ∗
     m.Heap pa sa ∗
     (∀ₛ (v8' v9' : BitVec 128) (pa' sa' : Nat),
       (⌜pa - (chainDecodePhys pops ch + pops.callPhys) ≤ pa' ∧
         sa - (chainDecodeSlots pops ch + pops.callSlots) ≤ sa'⌝ ∗
        ctx ∗
        ptsToU128 (ab 0 + 0xd0#64) .full cst16Off20Val ∗
        VecProtoChainOwn m.Block (ab 0 + 0x988#64) .full (chs ++ [ch]) ∗
        ptsToUninit (ab 0 + 0xaa0#64) 104 ∗
        ptsToUninit (ab 0 + 0xc00#64) 104 ∗
        CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64)
          (curPtr + BitVec.ofNat 64 (encodeDelimited 0x3a#8 (encodeChainRaw ch)).length) rest ∗
        ptsTo (curPtr + BitVec.ofNat 64 (encodeDelimited 0x3a#8 (encodeChainRaw ch)).length) dq rest ∗
        ptsTo curPtr dq (encodeDelimited 0x3a#8 (encodeChainRaw ch)) ∗
        m.Heap pa' sa') -∗
       mdpWpBlock pl ctx m pops sops ab retPost tailPost 323
         (mdpPrevLoopArgs ab a prevBuf v8' v9'))) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 323
      (mdpPrevLoopArgs ab a prevBuf v8 v9) := by
  let body := encodeChainRaw ch
  let vBs := encodeVarint (BitVec.ofNat 64 body.length)
  have hseg_eq : encodeDelimited 0x3a#8 body = [0x3a#8] ++ (vBs ++ body) := by
    simp [encodeDelimited, body, vBs]
  have hlist_eq : encodeDelimited 0x3a#8 body ++ rest = 0x3a#8 :: (vBs ++ (body ++ rest)) := by
    rw [hseg_eq]; simp
  rw [show encodeDelimited 0x3a#8 (encodeChainRaw ch) = encodeDelimited 0x3a#8 body from rfl, hlist_eq] at hlen62 ⊢
  ipm enter as [hctx, hc16, hvec, huaa0, huc00, hcur, hpts, hheap, hk]
  ipm goal apply by mdp_step_tag_b323 E hab retPost tailPost a 0x3a#8 58#64 2#64 6 prevBuf
    curPtr dq (vBs ++ (body ++ rest)) pa sa v8 v9 (by decide) rfl rfl (by decide) (by decide)
    (by decide) (by decide) hlen62 (by omega) (by omega)
  ipm goal split left [hctx]; · ipm goal exact hctx
  ipm goal split left [hcur]; · ipm goal exact hcur
  ipm goal split left [hpts]; · ipm goal exact hpts
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm intro pure v8_1; ipm intro pure v9_1
  ipm intro hpost1
  ipm have [hctx1, hcur1, hpts1, hheap1] from hyp hpost1
  have hsplit1 : ptsTo curPtr dq (0x3a#8 :: (vBs ++ (body ++ rest))) =
      (ptsTo curPtr dq [0x3a#8] ∗ ptsTo (curPtr + 1#64) dq (vBs ++ (body ++ rest))) :=
    ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [0x3a#8]) (bs2 := vBs ++ (body ++ rest))
      (by simp only [List.length_cons, List.length_nil, List.length_append] at hlen62 ⊢; omega)
  ipm have [hpts_tag, hpts_tail] consuming [hpts1] by Entails.of_eq hsplit1
  rw [show HandshakeDecryptPrekeyPrev2a.mdpPrevSwitchTarget 6 = 360 from rfl]
  dsimp only [List.singleton_append]
  v5_ipm_do (prog_enter; repeat prog_pure)
  dsimp only [wpOps]
  v5_ipm_do prog_term
  have hc00_104 : (ab 0 + 0xc00#64).toNat + 104 ≤ 2 ^ 64 :=
    ab0_bound hab (off := 0xc00) (len := 104) (by decide)
  have hc00_al : (ab 0 + 0xc00#64).toNat % 8 = 0 :=
    ab0_mod8 hab (off := 0xc00) (by decide) (by decide)
  have huc00_split : ptsToUninit (ab 0 + 0xc00#64) 104 =
      (ptsToUninit (ab 0 + 0xc00#64) 8 ∗ ptsToUninit (ab 0 + 0xc08#64) 8 ∗
       ptsToUninit (ab 0 + 0xc10#64) 8 ∗ ptsToUninit (ab 0 + 0xc18#64) 8 ∗
       ptsToUninit (ab 0 + 0xc20#64) 8 ∗ ptsToUninit (ab 0 + 0xc28#64) 8 ∗
       ptsToUninit (ab 0 + 0xc30#64) 8 ∗ ptsToUninit (ab 0 + 0xc38#64) 8 ∗
       ptsToUninit (ab 0 + 0xc40#64) 16 ∗ ptsToUninit (ab 0 + 0xc50#64) 24) := by
    have h0 : ptsToUninit (ab 0 + 0xc00#64) 104 = ptsToUninit ((ab 0 + 0xc00#64) + 0#64) (104 - 0) := by
      rw [BitVec.add_zero]
    rw [h0,
      uninit_split_at (ab 0 + 0xc00#64) 0 8 104 (by omega) hc00_104,
      uninit_split_at (ab 0 + 0xc00#64) 8 8 104 (by omega) hc00_104,
      uninit_split_at (ab 0 + 0xc00#64) 16 8 104 (by omega) hc00_104,
      uninit_split_at (ab 0 + 0xc00#64) 24 8 104 (by omega) hc00_104,
      uninit_split_at (ab 0 + 0xc00#64) 32 8 104 (by omega) hc00_104,
      uninit_split_at (ab 0 + 0xc00#64) 40 8 104 (by omega) hc00_104,
      uninit_split_at (ab 0 + 0xc00#64) 48 8 104 (by omega) hc00_104,
      uninit_split_at (ab 0 + 0xc00#64) 56 8 104 (by omega) hc00_104,
      uninit_split_at (ab 0 + 0xc00#64) 64 16 104 (by omega) hc00_104]
    dsimp only [Nat.zero_add, Nat.reduceAdd, Nat.reduceSub, BitVec.ofNat_eq_ofNat]
    rw [BitVec.add_zero]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ipm have [hu0a, hu0b, hu1a, hu1b, hu2a, hu2b, hu3a, hu3b, hu4, hu24] consuming [huc00] by Entails.of_eq huc00_split
  ipm goal apply by mdp_materialize_post (ab 0 + 0xc50#64) 24
  ipm goal split left [hu24]; · ipm goal exact hu24
  ipm intro pure tail24; ipm intro pure ht24; ipm intro htail24
  v5_ipm_do (prog_enter; prog_steps)
  have hpack_hdr :
      (ptsToU64 (ab 0 + 0xc00#64) .full 0#64 ∗ ptsToU64 (ab 0 + 0xc08#64) .full 1#64 ∗
       ptsToU64 (ab 0 + 0xc10#64) .full 0#64 ∗ ptsToU64 (ab 0 + 0xc18#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 0xc20#64) .full 1#64 ∗ ptsToU64 (ab 0 + 0xc28#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 0xc30#64) .full 0#64 ∗ ptsToU64 (ab 0 + 0xc38#64) .full 8#64 ∗
       ptsTo (ab 0 + 0xc40#64) .full (leBytes128 cst16Off20Val) ∗
       ptsTo (ab 0 + 0xc50#64) .full tail24) ⊢
      EmptyProtoChainHdrOwn m.Block (ab 0 + 0xc00#64) := by
    rw [cst16Off20Val_split (ab 0 + 0xc40#64)]
    have hp := pack_empty_protoChainHdr (block := m.Block) hc00_104 ht24
    simpa only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc] using hp
  have hlen_cm : (vBs ++ (body ++ rest)).length < 2 ^ 62 := by
    simp only [List.length_cons, List.length_append] at hlen62 ⊢; omega
  have _hcm_le := chainMergeSubStack_le m pops
  ipm have hhdr consuming [H111111, H11111, H11111111, H1111111, H1111, H111, H11, H1, H, htail24] by hpack_hdr
  mdp_exec 59, 3, 3, 1,
    (handshake_chain_merge_fresh_ok m hpool pops (ab 0 + 0xc00#64) (ab 0 + 0xbf8#64)
      (ab 0 + 0x930#64) (curPtr + 1#64) dq ch rest pa sa
      E.hpl E.hctx E.hs.runtimeCtx E.hs.runtime E.hproto),
    handshakeChainMergeFreshSpec, [hhdr, hcur1, hpts_tail, hheap1] by
    ipm goal split left []
    · ipm goal pure
      exact ⟨rfl, rfl, rfl, hc00_al, hc00_104, hbody24, hch_b, hlen_cm, by omega, by omega⟩
    · ipm frame
  ipm intro pure r0; ipm intro hpost2
  ipm have ⟨pure pa1, pure sa1, pure hres2, hch, hcur2, hpts_tail2, hheap2⟩ from hyp hpost2
  rcases hres2 with ⟨hr0, hpa1, hsa1⟩
  subst hr0
  mdp_step_ops
  rename_i v8_2 _hv8 v9_2 _hv9
  have hlen_seg : 1 + (vBs.length + body.length) = (encodeDelimited 0x3a#8 body).length := by
    rw [hseg_eq]; simp; omega
  have hv_bd : 1 + (vBs.length + body.length) + rest.length < 2 ^ 62 := by
    simp only [List.length_cons, List.length_append] at hlen62; omega
  have hptr2 : (curPtr + 1#64) + BitVec.ofNat 64 (vBs.length + body.length) =
      curPtr + BitVec.ofNat 64 (encodeDelimited 0x3a#8 body).length := by
    rw [← hlen_seg]; exact bv_add_ofNat_assoc curPtr 1 _ (by omega)
  have hsplit2 : ptsTo (curPtr + 1#64) dq (vBs ++ (body ++ rest)) =
      (ptsTo (curPtr + 1#64) dq (vBs ++ body) ∗
        ptsTo (curPtr + BitVec.ofNat 64 (encodeDelimited 0x3a#8 body).length) dq rest) := by
    rw [← List.append_assoc, ← hptr2, ← List.length_append]
    exact ptsTo_append (by simp only [List.length_append]; omega)
  have hcomb_seg : (ptsTo curPtr dq [0x3a#8] ∗ ptsTo (curPtr + 1#64) dq (vBs ++ body)) =
      ptsTo curPtr dq (encodeDelimited 0x3a#8 body) := by
    rw [hseg_eq]
    exact (ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [0x3a#8]) (bs2 := vBs ++ body)
      (by simp only [List.length_singleton, List.length_append]; omega)).symm
  ipm have [hpts_v, hpts_rest] consuming [hpts_tail2] by Entails.of_eq hsplit2
  ipm have hpts_seg consuming [hpts_tag, hpts_v] by Entails.of_eq hcomb_seg
  ipm have hcur2 consuming [hcur2] by
    Entails.of_eq (by rw [hptr2] :
      CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64)
        ((curPtr + 1#64) + BitVec.ofNat 64 (vBs.length + body.length)) rest =
      CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64)
        (curPtr + BitVec.ofNat 64 (encodeDelimited 0x3a#8 body).length) rest)
  ipm have ⟨pure chRaw, pure H, pure hrel_p, hc00_raw, hH⟩ consuming [hch] by
    relocAny_protoChain m.Block .full ch (ab 0 + 0xc00#64)
  rcases hrel_p with ⟨hraw104, hreconst⟩
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hcat⟩ :=
    split_bytes_104 hraw104
  subst hcat
  have hsrc_chunks :
      ptsTo (ab 0 + 0xc00#64) .full (c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ c6)))))) =
      (ptsToU128 (ab 0 + 0xc00#64) .full (word128OfBytesLE c0 0) ∗
       ptsToU128 (ab 0 + 0xc10#64) .full (word128OfBytesLE c1 0) ∗
       ptsToU128 (ab 0 + 0xc20#64) .full (word128OfBytesLE c2 0) ∗
       ptsToU128 (ab 0 + 0xc30#64) .full (word128OfBytesLE c3 0) ∗
       ptsToU128 (ab 0 + 0xc40#64) .full (word128OfBytesLE c4 0) ∗
       ptsToU128 (ab 0 + 0xc50#64) .full (word128OfBytesLE c5 0) ∗
       ptsToU64 (ab 0 + 0xc60#64) .full (Arm64.word64OfBytesLE c6 0)) := by
    change _ = (ptsTo _ .full (leBytes128 _) ∗ ptsTo _ .full (leBytes128 _) ∗
      ptsTo _ .full (leBytes128 _) ∗ ptsTo _ .full (leBytes128 _) ∗
      ptsTo _ .full (leBytes128 _) ∗ ptsTo _ .full (leBytes128 _) ∗ ptsTo _ .full (leBytes64 _))
    rw [leBytes128_of_len16 hc0, leBytes128_of_len16 hc1, leBytes128_of_len16 hc2,
        leBytes128_of_len16 hc3, leBytes128_of_len16 hc4, leBytes128_of_len16 hc5,
        leBytes64_of_len8 hc6]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      ptsTo_chunks_104 (ab 0 + 0xc00#64) .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6
  have haa0_104 : (ab 0 + 0xaa0#64).toNat + 104 ≤ 2 ^ 64 :=
    ab0_bound hab (off := 0xaa0) (len := 104) (by decide)
  have huaa0_split : ptsToUninit (ab 0 + 0xaa0#64) 104 =
      (ptsToUninit (ab 0 + 0xaa0#64) 16 ∗ ptsToUninit (ab 0 + 0xab0#64) 16 ∗
       ptsToUninit (ab 0 + 0xac0#64) 16 ∗ ptsToUninit (ab 0 + 0xad0#64) 16 ∗
       ptsToUninit (ab 0 + 0xae0#64) 16 ∗ ptsToUninit (ab 0 + 0xaf0#64) 16 ∗
       ptsToUninit (ab 0 + 0xb00#64) 8) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      uninit_chunks_104 (ab 0 + 0xaa0#64) haa0_104
  ipm have [hsp0, hsp1, hsp2, hsp3, hsp4, hsp5, hsp6] consuming [hc00_raw] by Entails.of_eq hsrc_chunks
  ipm have [hua0, hua1, hua2, hua3, hua4, hua5, hua6] consuming [huaa0] by Entails.of_eq huaa0_split
  ipm have ⟨pure cap, pure bufPtr, pure hvec_p, hvcap, hvbuf, hvlen, hvs⟩ consuming [hvec] by
    (show VecProtoChainOwn m.Block (ab 0 + 0x988#64) .full chs ⊢ _ from Entails.rfl)
  rcases hvec_p with ⟨hhdr24, hle_cap, hc63, h104c63, hbp_ne, hbp_al, hbp_bd⟩
  ipm have hvbuf consuming [hvbuf] by
    Entails.of_eq (by rw [BitVec.add_assoc]; rfl :
      ptsToU64 ((ab 0 + 0x988#64) + 8#64) .full bufPtr = ptsToU64 (ab 0 + 0x990#64) .full bufPtr)
  ipm have hvlen consuming [hvlen] by
    Entails.of_eq (by rw [BitVec.add_assoc]; rfl :
      ptsToU64 ((ab 0 + 0x988#64) + 16#64) .full (BitVec.ofNat 64 chs.length) =
      ptsToU64 (ab 0 + 0x998#64) .full (BitVec.ofNat 64 chs.length))
  v5_ipm_do prog_steps_block
  have hcomb_aa0 :
      (ptsToU128 (ab 0 + 0xaa0#64) .full (word128OfBytesLE c0 0) ∗
       ptsToU128 (ab 0 + 0xab0#64) .full (word128OfBytesLE c1 0) ∗
       ptsToU128 (ab 0 + 0xac0#64) .full (word128OfBytesLE c2 0) ∗
       ptsToU128 (ab 0 + 0xad0#64) .full (word128OfBytesLE c3 0) ∗
       ptsToU128 (ab 0 + 0xae0#64) .full (word128OfBytesLE c4 0) ∗
       ptsToU128 (ab 0 + 0xaf0#64) .full (word128OfBytesLE c5 0) ∗
       ptsToU64 (ab 0 + 0xb00#64) .full (Arm64.word64OfBytesLE c6 0)) =
      ptsTo (ab 0 + 0xaa0#64) .full (c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ c6)))))) := by
    change (ptsTo _ .full (leBytes128 _) ∗ ptsTo _ .full (leBytes128 _) ∗
      ptsTo _ .full (leBytes128 _) ∗ ptsTo _ .full (leBytes128 _) ∗
      ptsTo _ .full (leBytes128 _) ∗ ptsTo _ .full (leBytes128 _) ∗ ptsTo _ .full (leBytes64 _)) = _
    rw [leBytes128_of_len16 hc0, leBytes128_of_len16 hc1, leBytes128_of_len16 hc2,
        leBytes128_of_len16 hc3, leBytes128_of_len16 hc4, leBytes128_of_len16 hc5,
        leBytes64_of_len8 hc6]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      (ptsTo_chunks_104 (ab 0 + 0xaa0#64) .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6).symm
  ipm have haa0_raw consuming [H111, H11, H1, H, H11111, H1111, H111111] by Entails.of_eq hcomb_aa0
  ipm have hc00_raw consuming [hsp0, hsp1, hsp2, hsp3, hsp4, hsp5, hsp6] by Entails.of_eq hsrc_chunks.symm
  have h988_al : (ab 0 + 0x988#64).toNat % 8 = 0 := ab0_mod8 hab (off := 0x988) (by decide) (by decide)
  have h988_16 : (ab 0 + 0x988#64).toNat + 16 ≤ 2 ^ 64 := ab0_bound hab (off := 0x988) (len := 16) (by decide)
  by_cases hlt_cap : chs.length < cap
  · have hne_bv : (BitVec.ofNat 64 chs.length - BitVec.ofNat 64 cap == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have h1 : BitVec.ofNat 64 chs.length = BitVec.ofNat 64 cap := by bv_omega
      have ht := congrArg BitVec.toNat h1
      simp only [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : chs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at ht
      omega
    have hc_ne0 : cap ≠ 0 := by omega
    simp only [hne_bv, Bool.not_false, ↓reduceIte]
    ipm have [hsl, hu_sl, hblk] consuming [hvs] by
      Entails.of_eq (by simp [hc_ne0] :
        (if cap = 0 then emp else ProtoChainSliceOwn m.Block bufPtr .full chs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) ∗ m.Block bufPtr (104 * cap)) =
        (ProtoChainSliceOwn m.Block bufPtr .full chs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) ∗ m.Block bufPtr (104 * cap)))
    ipm goal apply by ss_copy_rchain_b322 hab retPost tailPost a cap prevBuf bufPtr ch chs
      c0 c1 c2 c3 c4 c5 c6 H pa1 sa1 v8_2 v9_2 hlt_cap hc63 h104c63 hbp_ne hbp_al hbp_bd
      hc0 hc1 hc2 hc3 hc4 hc5 hc6 hreconst
    ipm goal split left [hctx1]; · ipm goal exact hctx1
    ipm goal split left [hvcap]; · ipm goal exact hvcap
    ipm goal split left [hvbuf]; · ipm goal exact hvbuf
    ipm goal split left [hvlen]; · ipm goal exact hvlen
    ipm goal split left [hsl]; · ipm goal exact hsl
    ipm goal split left [hu_sl]; · ipm goal exact hu_sl
    ipm goal split left [hblk]; · ipm goal exact hblk
    ipm goal split left [haa0_raw]; · ipm goal exact haa0_raw
    ipm goal split left [hc00_raw]; · ipm goal exact hc00_raw
    ipm goal split left [hH]; · ipm goal exact hH
    ipm goal split left [hheap2]; · ipm goal exact hheap2
    ipm intro hcopy_post
    ipm have [hctx3, hvec3, huaa0_3, huc00_3, hheap3] from hyp hcopy_post
    ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ v8_2
    ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ v9_2
    ipm have hk3 consuming [hk2] by AtomSep.sepForall_elim _ pa1
    ipm have hk4 consuming [hk3] by AtomSep.sepForall_elim _ sa1
    ipm goal apply hyp hk4
    ipm goal split left []
    · ipm goal pure; exact ⟨by omega, by omega⟩
    · ipm frame
  · have heq_cap : chs.length = cap := by omega
    have heq_bv : (BitVec.ofNat 64 chs.length - BitVec.ofNat 64 cap == 0#64) = true := by
      rw [heq_cap, BitVec.sub_self]; rfl
    simp only [heq_bv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do (prog_enter; prog_steps)
    by_cases hc0_z : cap = 0
    · subst hc0_z
      have hchs_nil : chs = [] := List.eq_nil_of_length_eq_zero heq_cap
      ipm have hvs consuming [hvs] by
        Entails.of_eq (by simp :
          (if (0 : Nat) = 0 then emp else ProtoChainSliceOwn m.Block bufPtr .full chs ∗
            (if (Dfrac.full : Dfrac) = .full then
              ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * chs.length)) (104 * (0 - chs.length)) ∗ m.Block bufPtr (104 * 0)
             else emp)) = emp)
      mdp_exec 61, 23, 1, 0,
        (E.hproto.grow_one_chain_ok (ab 0 + 0x988#64) bufPtr 0 [] pa1 sa1 (by decide)),
        rawVecGrowOneSpec, [hvcap, hvbuf, hvs, hheap2] by
        ipm goal split left []
        · ipm goal pure; exact ⟨rfl, h988_al, h988_16, by decide, by decide, by decide, by omega, by omega⟩
        · simp only [↓reduceIte]; ipm frame
      ipm intro hpostG
      ipm have ⟨pure newCap, pure newBuf, pure pa2, pure sa2, pure hresG,
        hcapG, hbufG, husedG, hunG, hblkG, hheapG⟩ from hyp hpostG
      rcases hresG with ⟨hgt0, hnc63, h104nc63, hnb_ne, hnb_al, hnb_bd, hpa2, hsa2⟩
      mdp_step_ops
      rename_i v8_3 _hv8' v9_3 _hv9'
      ipm have hbufG consuming [hbufG] by
        Entails.of_eq (by rw [BitVec.add_assoc]; rfl :
          ptsToU64 ((ab 0 + 0x988#64) + 8#64) .full newBuf = ptsToU64 (ab 0 + 0x990#64) .full newBuf)
      ipm have hsl_nil consuming [husedG] by
        Entails.of_eq (by rw [hchs_nil, protoChainSliceOwn_nil m.Block newBuf .full, ptsTo_nil] :
          ptsTo newBuf .full [] = ProtoChainSliceOwn m.Block newBuf .full chs)
      ipm have hunG consuming [hunG] by
        Entails.of_eq (by rw [hchs_nil]; simp :
          ptsToUninit (newBuf + BitVec.ofNat 64 ([] : List (BitVec 8)).length) (104 * newCap - ([] : List (BitVec 8)).length) =
          ptsToUninit (newBuf + BitVec.ofNat 64 (104 * chs.length)) (104 * (newCap - chs.length)))
      ipm goal apply by ss_copy_rchain_b322 hab retPost tailPost a newCap prevBuf newBuf ch chs
        c0 c1 c2 c3 c4 c5 c6 H pa2 sa2 v8_3 v9_3 (by omega) hnc63 h104nc63 hnb_ne hnb_al hnb_bd
        hc0 hc1 hc2 hc3 hc4 hc5 hc6 hreconst
      ipm goal split left [hctx1]; · ipm goal exact hctx1
      ipm goal split left [hcapG]; · ipm goal exact hcapG
      ipm goal split left [hbufG]; · ipm goal exact hbufG
      ipm goal split left [hvlen]; · ipm goal exact hvlen
      ipm goal split left [hsl_nil]; · ipm goal exact hsl_nil
      ipm goal split left [hunG]; · ipm goal exact hunG
      ipm goal split left [hblkG]; · ipm goal exact hblkG
      ipm goal split left [haa0_raw]; · ipm goal exact haa0_raw
      ipm goal split left [hc00_raw]; · ipm goal exact hc00_raw
      ipm goal split left [hH]; · ipm goal exact hH
      ipm goal split left [hheapG]; · ipm goal exact hheapG
      ipm intro hcopy_post
      ipm have [hctx3, hvec3, huaa0_3, huc00_3, hheap3] from hyp hcopy_post
      ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ v8_3
      ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ v9_3
      ipm have hk3 consuming [hk2] by AtomSep.sepForall_elim _ pa2
      ipm have hk4 consuming [hk3] by AtomSep.sepForall_elim _ sa2
      ipm goal apply hyp hk4
      ipm goal split left []
      · ipm goal pure; exact ⟨by omega, by omega⟩
      · ipm frame
    · ipm have [hsl, hu_sl, hblk] consuming [hvs] by
        Entails.of_eq (by simp [hc0_z] :
          (if cap = 0 then emp else ProtoChainSliceOwn m.Block bufPtr .full chs ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) ∗ m.Block bufPtr (104 * cap)) =
          (ProtoChainSliceOwn m.Block bufPtr .full chs ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) ∗ m.Block bufPtr (104 * cap)))
      ipm have ⟨pure usedBytes, pure Hsl, pure hrel_sl, hused, hHsl⟩ consuming [hsl] by
        relocAny_chainSlice m.Block .full chs (by omega) bufPtr
      rcases hrel_sl with ⟨hub_len, hrec_sl⟩
      have hu_sl_eq : ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) =
          ptsToUninit (bufPtr + BitVec.ofNat 64 usedBytes.length) (104 * cap - usedBytes.length) := by
        rw [show 104 * chs.length = usedBytes.length by omega,
            show 104 * (cap - chs.length) = 104 * cap - usedBytes.length by omega]
      ipm have hu_sl consuming [hu_sl] by Entails.of_eq hu_sl_eq
      have hif_pre :
          (ptsTo bufPtr .full usedBytes ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 usedBytes.length) (104 * cap - usedBytes.length) ∗
           m.Block bufPtr (104 * cap)) =
          (if cap = 0 then emp
           else ptsTo bufPtr .full usedBytes ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 usedBytes.length) (104 * cap - usedBytes.length) ∗
             m.Block bufPtr (104 * cap)) := by simp [hc0_z]
      ipm have hbuf_pre consuming [hused, hu_sl, hblk] by Entails.of_eq hif_pre
      have hg_max : 104 * max 4 (2 * cap) < 2 ^ 62 := by
        by_cases h : 4 ≤ 2 * cap <;> [rw [Nat.max_eq_right h]; rw [Nat.max_eq_left (by omega)]] <;> omega
      mdp_exec 61, 23, 1, 0,
        (E.hproto.grow_one_chain_ok (ab 0 + 0x988#64) bufPtr cap usedBytes pa1 sa1 (by omega)),
        rawVecGrowOneSpec, [hvcap, hvbuf, hbuf_pre, hheap2] by
        ipm goal split left []
        · ipm goal pure; exact ⟨rfl, h988_al, h988_16, by decide, by omega, hg_max, by omega, by omega⟩
        · ipm frame
      ipm intro hpostG
      ipm have ⟨pure newCap, pure newBuf, pure pa2, pure sa2, pure hresG,
        hcapG, hbufG, husedG, hunG, hblkG, hheapG⟩ from hyp hpostG
      rcases hresG with ⟨hgt_c, hnc63, h104nc63, hnb_ne, hnb_al, hnb_bd, hpa2, hsa2⟩
      mdp_step_ops
      rename_i v8_3 _hv8' v9_3 _hv9'
      ipm have hbufG consuming [hbufG] by
        Entails.of_eq (by rw [BitVec.add_assoc]; rfl :
          ptsToU64 ((ab 0 + 0x988#64) + 8#64) .full newBuf = ptsToU64 (ab 0 + 0x990#64) .full newBuf)
      ipm have hslG consuming [husedG, hHsl] by hrec_sl newBuf (by omega)
      ipm have hunG consuming [hunG] by
        Entails.of_eq (by
          rw [hub_len, heq_cap, show 104 * newCap - 104 * cap = 104 * (newCap - cap) by omega] :
          ptsToUninit (newBuf + BitVec.ofNat 64 usedBytes.length) (104 * newCap - usedBytes.length) =
          ptsToUninit (newBuf + BitVec.ofNat 64 (104 * chs.length)) (104 * (newCap - chs.length)))
      ipm goal apply by ss_copy_rchain_b322 hab retPost tailPost a newCap prevBuf newBuf ch chs
        c0 c1 c2 c3 c4 c5 c6 H pa2 sa2 v8_3 v9_3 (by omega) hnc63 h104nc63 hnb_ne hnb_al hnb_bd
        hc0 hc1 hc2 hc3 hc4 hc5 hc6 hreconst
      ipm goal split left [hctx1]; · ipm goal exact hctx1
      ipm goal split left [hcapG]; · ipm goal exact hcapG
      ipm goal split left [hbufG]; · ipm goal exact hbufG
      ipm goal split left [hvlen]; · ipm goal exact hvlen
      ipm goal split left [hslG]; · ipm goal exact hslG
      ipm goal split left [hunG]; · ipm goal exact hunG
      ipm goal split left [hblkG]; · ipm goal exact hblkG
      ipm goal split left [haa0_raw]; · ipm goal exact haa0_raw
      ipm goal split left [hc00_raw]; · ipm goal exact hc00_raw
      ipm goal split left [hH]; · ipm goal exact hH
      ipm goal split left [hheapG]; · ipm goal exact hheapG
      ipm intro hcopy_post
      ipm have [hctx3, hvec3, huaa0_3, huc00_3, hheap3] from hyp hcopy_post
      ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ v8_3
      ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ v9_3
      ipm have hk3 consuming [hk2] by AtomSep.sepForall_elim _ pa2
      ipm have hk4 consuming [hk3] by AtomSep.sepForall_elim _ sa2
      ipm goal apply hyp hk4
      ipm goal split left []
      · ipm goal pure; exact ⟨by omega, by omega⟩
      · ipm frame

/-- Steps an entire `encodeChainList chs` sequence from `b323` back to `b323`. -/
theorem ss_step_rchains_b323 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (hpool : HandshakeSmallPool onExit pl ctx m)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp) (a : MdpArgs)
    (prevBuf : BitVec 64) (dq : Dfrac) (rest : List (BitVec 8)) :
    ∀ (chs acc : List ProtoChainData) (curPtr : BitVec 64) (pa sa : Nat) (v8 v9 : BitVec 128),
      (∀ ch ∈ chs, (encodeChainRaw ch).length ≤ 2 ^ 24) →
      (∀ ch ∈ chs, ProtoChainSmall64Bounded ch) →
      acc.length + chs.length ≤ 64 →
      (encodeChainList chs ++ rest).length < 2 ^ 62 →
      mallocPhysCost 72 + chainListDecodePhys pops chs + chs.length * pops.callPhys ≤ pa →
      mallocSlotsCost 72 + chainListDecodeSlots pops chs + chs.length * pops.callSlots ≤ sa →
      (ctx ∗
       ptsToU128 (ab 0 + 0xd0#64) .full cst16Off20Val ∗
       VecProtoChainOwn m.Block (ab 0 + 0x988#64) .full acc ∗
       ptsToUninit (ab 0 + 0xaa0#64) 104 ∗
       ptsToUninit (ab 0 + 0xc00#64) 104 ∗
       CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64) curPtr
         (encodeChainList chs ++ rest) ∗
       ptsTo curPtr dq (encodeChainList chs ++ rest) ∗
       m.Heap pa sa ∗
       (∀ₛ (v8' v9' : BitVec 128) (pa' sa' : Nat),
         (⌜pa - (chainListDecodePhys pops chs + chs.length * pops.callPhys) ≤ pa' ∧
           sa - (chainListDecodeSlots pops chs + chs.length * pops.callSlots) ≤ sa'⌝ ∗
          ctx ∗
          ptsToU128 (ab 0 + 0xd0#64) .full cst16Off20Val ∗
          VecProtoChainOwn m.Block (ab 0 + 0x988#64) .full (acc ++ chs) ∗
          ptsToUninit (ab 0 + 0xaa0#64) 104 ∗
          ptsToUninit (ab 0 + 0xc00#64) 104 ∗
          CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64)
            (curPtr + BitVec.ofNat 64 (encodeChainList chs).length) rest ∗
          ptsTo (curPtr + BitVec.ofNat 64 (encodeChainList chs).length) dq rest ∗
          ptsTo curPtr dq (encodeChainList chs) ∗
          m.Heap pa' sa') -∗
         mdpWpBlock pl ctx m pops sops ab retPost tailPost 323
           (mdpPrevLoopArgs ab a prevBuf v8' v9'))) ⊢
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 323
        (mdpPrevLoopArgs ab a prevBuf v8 v9)
  | [], acc, curPtr, pa, sa, v8, v9, _, _, _, _, _, _ => by
    simp only [encodeChainList, chainListDecodePhys, chainListDecodeSlots,
      List.nil_append, List.append_nil, List.length_nil, Nat.zero_mul, Nat.add_zero, Nat.sub_zero]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ptsTo_nil curPtr dq]
    ipm enter as [hctx, hc16, hvec, huaa0, huc00, hcur, hpts, hheap, hk]
    ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ v8
    ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ v9
    ipm have hk3 consuming [hk2] by AtomSep.sepForall_elim _ pa
    ipm have hk4 consuming [hk3] by AtomSep.sepForall_elim _ sa
    ipm goal apply hyp hk4
    ipm goal split left []
    · ipm goal pure; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · ipm frame
  | ch :: chs, acc, curPtr, pa, sa, v8, v9, hb24, hmk, h64, hlen62, hpa, hsa => by
    let seg := encodeDelimited 0x3a#8 (encodeChainRaw ch)
    let tail := encodeChainList chs
    have hlist_eq : encodeChainList (ch :: chs) ++ rest = seg ++ (tail ++ rest) := by
      dsimp [encodeChainList, seg, tail]; rw [List.append_assoc]
    simp only [List.length_cons, chainListDecodePhys, chainListDecodeSlots] at h64 hpa hsa
    have hmul_p : (chs.length + 1) * pops.callPhys = pops.callPhys + chs.length * pops.callPhys := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hmul_s : (chs.length + 1) * pops.callSlots = pops.callSlots + chs.length * pops.callSlots := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hlist_eq] at hlen62 ⊢
    ipm enter as [hctx, hc16, hvec, huaa0, huc00, hcur, hpts, hheap, hk]
    ipm goal apply by ss_step_one_rchain_b323 E hpool hab retPost tailPost a ch acc (tail ++ rest)
      prevBuf curPtr dq pa sa v8 v9 (hb24 ch List.mem_cons_self) (hmk ch List.mem_cons_self)
      (by omega) hlen62 (by omega) (by omega)
    ipm goal split left [hctx]; · ipm goal exact hctx
    ipm goal split left [hc16]; · ipm goal exact hc16
    ipm goal split left [hvec]; · ipm goal exact hvec
    ipm goal split left [huaa0]; · ipm goal exact huaa0
    ipm goal split left [huc00]; · ipm goal exact huc00
    ipm goal split left [hcur]; · ipm goal exact hcur
    ipm goal split left [hpts]; · ipm goal exact hpts
    ipm goal split left [hheap]; · ipm goal exact hheap
    ipm intro pure v8_1; ipm intro pure v9_1; ipm intro pure pa1; ipm intro pure sa1
    ipm intro hpost1
    ipm have [pure hres1, hctx1, hc16_1, hvec1, huaa0_1, huc00_1, hcur1, hpts_tr1, hpts_seg1, hheap1] from hyp hpost1
    rcases hres1 with ⟨hpa1, hsa1⟩
    ipm goal apply by ss_step_rchains_b323 E hpool hab retPost tailPost a prevBuf dq rest
      chs (acc ++ [ch]) (curPtr + BitVec.ofNat 64 seg.length) pa1 sa1 v8_1 v9_1
      (fun c hm => hb24 c (List.mem_cons_of_mem ch hm))
      (fun c hm => hmk c (List.mem_cons_of_mem ch hm))
      (by simp; omega)
      (by dsimp only [seg, tail] at hlen62; simp only [List.length_append] at hlen62 ⊢; omega)
      (by omega) (by omega)
    ipm goal split left [hctx1]; · ipm goal exact hctx1
    ipm goal split left [hc16_1]; · ipm goal exact hc16_1
    ipm goal split left [hvec1]; · ipm goal exact hvec1
    ipm goal split left [huaa0_1]; · ipm goal exact huaa0_1
    ipm goal split left [huc00_1]; · ipm goal exact huc00_1
    ipm goal split left [hcur1]; · ipm goal exact hcur1
    ipm goal split left [hpts_tr1]; · ipm goal exact hpts_tr1
    ipm goal split left [hheap1]; · ipm goal exact hheap1
    ipm intro pure v8_2; ipm intro pure v9_2; ipm intro pure pa2; ipm intro pure sa2
    ipm intro hpost2
    ipm have [pure hres2, hctx2, hc16_2, hvec2, huaa0_2, huc00_2, hcur2, hpts_r2, hpts_t2, hheap2] from hyp hpost2
    rcases hres2 with ⟨hpa2, hsa2⟩
    have hptr_eq : (curPtr + BitVec.ofNat 64 seg.length) + BitVec.ofNat 64 tail.length =
        curPtr + BitVec.ofNat 64 (encodeChainList (ch :: chs)).length := by
      have hl : (encodeChainList (ch :: chs)).length = seg.length + tail.length := by
        dsimp [encodeChainList, seg, tail]; simp
      rw [hl]; exact bv_add_ofNat_assoc curPtr seg.length tail.length
        (by simp [List.length_append] at hlen62; omega)
    have hcomb : (ptsTo curPtr dq seg ∗ ptsTo (curPtr + BitVec.ofNat 64 seg.length) dq tail) =
        ptsTo curPtr dq (encodeChainList (ch :: chs)) := by
      dsimp [encodeChainList, seg, tail]
      exact (ptsTo_append (addr := curPtr) (dq := dq) (bs1 := seg) (bs2 := tail)
        (by simp [List.length_append] at hlen62; omega)).symm
    have hacc_eq : (acc ++ [ch]) ++ chs = acc ++ (ch :: chs) := by simp
    ipm have hpts_all consuming [hpts_seg1, hpts_t2] by Entails.of_eq hcomb
    ipm have hcur2 consuming [hcur2] by
      Entails.of_eq (by rw [show encodeChainList chs = tail from rfl, hptr_eq] :
        CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64)
          ((curPtr + BitVec.ofNat 64 seg.length) + BitVec.ofNat 64 (encodeChainList chs).length) rest =
        CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64)
          (curPtr + BitVec.ofNat 64 (encodeChainList (ch :: chs)).length) rest)
    ipm have hpts_r2 consuming [hpts_r2] by
      Entails.of_eq (by rw [show encodeChainList chs = tail from rfl, hptr_eq] :
        ptsTo ((curPtr + BitVec.ofNat 64 seg.length) + BitVec.ofNat 64 (encodeChainList chs).length) dq rest =
        ptsTo (curPtr + BitVec.ofNat 64 (encodeChainList (ch :: chs)).length) dq rest)
    ipm have hvec2 consuming [hvec2] by
      Entails.of_eq (by rw [hacc_eq] :
        VecProtoChainOwn m.Block (ab 0 + 0x988#64) .full ((acc ++ [ch]) ++ chs) =
        VecProtoChainOwn m.Block (ab 0 + 0x988#64) .full (acc ++ (ch :: chs)))
    ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ v8_2
    ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ v9_2
    ipm have hk3 consuming [hk2] by AtomSep.sepForall_elim _ pa2
    ipm have hk4 consuming [hk3] by AtomSep.sepForall_elim _ sa2
    ipm goal apply hyp hk4
    ipm goal split left []
    · ipm goal pure
      exact ⟨by simp only [chainListDecodePhys, List.length_cons, hmul_p]; omega,
             by simp only [chainListDecodeSlots, List.length_cons, hmul_s]; omega⟩
    · ipm frame

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2d
