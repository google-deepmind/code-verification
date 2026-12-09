/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSignalMessage -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2c -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.ParseProstBytes1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1d
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2b

/-!
# `message_decrypt_prekey` Archived-Session `receiverChains` Steps (`Cli.HandshakeDecryptPrekeyPrev2d`)

Proves `ss_step_one_rchain_at_2148` and `ss_step_rchains_at_2148` (`receiverChains`, repeated tag
`0x3a#8` with `grow_one_chain` + `104`-byte SIMD copy) for the `SessionStructure` merge loop
(`+0x2148 -> +0x2148`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2d

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToU128 ptsToUninit StackBelow regsOwn Reaches
  emp_sepConj sepExists_intro sepExists_sepConj_left
  pure_sepConj_intro_left ptsTo_nil ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalProtoCodec (encodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProstDecodeErrorInnerOwn ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (decodeVarintSlowCallSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl_atomAddr_self)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  rawVecGrowOneSpec_frameX16 rawVecGrowOneSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (reaches_mat_uninit reaches_forget_ptsTo)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (CliProstBufCursorOwn)
open LibsignalBinary.Proofs.Cli.ParseProstBytes1 (bv_add_ofNat_assoc uninit_split_at)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpArgs simdV10To15Eq_upd liftMdpSymOk liftMdpAtomOk reaches_with_mdpSub
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPool reaches_exit_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  encodeDelimited encodeChainRaw encodeChainList
  chainDecodePhys chainDecodeSlots chainListDecodePhys chainListDecodeSlots
  ProtoChainSmall64Bounded
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c (
  reaches_sep_pure_left protoChainSliceOwn_nil protoChainSliceOwn_append
  relocAny_protoChain relocAny_chainSlice
  leBytes128_of_len16 leBytes64_of_len8 split_bytes_104 ptsTo_chunks_104 uninit_chunks_104
  madd_104_eq chainMergeSubStack chainMergeSubStack_bounds
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1d (reaches_cursor_bd)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1 (
  handshakeChainMergeFreshSpec_frameX16 handshakeChainMergeFreshSpec_frameX30
  handshake_chain_merge_fresh_ok
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2a (
  mdpPrevMergeCoreAtom mdpPrevMergeCoreAtom_ok
  MdpMergeSavedRegs mdpMergeSavedRegs_upd mdp_step_tag_from_2148
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2b (
  mdpMergeSavedRegs_call2 mdpMergeSavedRegs_postCall
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2c (
  cst16Off20Val cst16Off20Val_split pack_empty_protoChainHdr
)

attribute [local simp]
  rawVecGrowOneSpec_frameX16 rawVecGrowOneSpec_frameX30
  handshakeChainMergeFreshSpec_frameX16 handshakeChainMergeFreshSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
attribute [local irreducible] mallocPhysCost mallocSlotsCost

/-! ## 1. `receiverChains` `104`-Byte SIMD Copy (`+0x20fc -> +0x2148`) -/

set_option maxHeartbeats 400000 in
/-- Copies the `104`-byte decoded `Chain` from `spF + 0xaa0` (`x23` + `spF + 0xb00`) into
`bufPtr' + 104 * chs.length` (`+0x20fc..+0x2148`), reconstituting `VecProtoChainOwn ... (chs ++ [ch])`
and forgetting both `spF + 0xaa0..0xb08` and `spF + 0xc00..0xc68` back to `ptsToUninit`. -/
private theorem ss_copy_rchain_at_20fc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpArgs)
    (cap' : Nat) (prevBuf bufPtr' : BitVec 64)
    (ch : ProtoChainData) (chs : List ProtoChainData)
    (c0 c1 c2 c3 c4 c5 c6 : List (BitVec 8)) (H : SepProp)
    (rem pa' sa' : Nat) (rb0 r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hlt_cap : chs.length < cap') (hc63 : cap' < 2 ^ 63) (h104c63 : 104 * cap' < 2 ^ 63)
    (hbp_ne : bufPtr' ≠ 0#64) (hbp_al : bufPtr'.toNat % 8 = 0)
    (hbp_bd : bufPtr'.toNat + 104 * cap' ≤ 2 ^ 64)
    (hc0 : c0.length = 16) (hc1 : c1.length = 16) (hc2 : c2.length = 16)
    (hc3 : c3.length = 16) (hc4 : c4.length = 16) (hc5 : c5.length = 16) (hc6 : c6.length = 8)
    (hreconst : ∀ dst : BitVec 64, dst.toNat + 104 ≤ 2 ^ 64 →
      (ptsTo dst .full (c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ c6)))))) ∗ H ⊢
        ProtoChainOwn m.Block dst .full ch))
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hs : MdpMergeSavedRegs rb0 a prevBuf r)
    (hx22 : r.x22 = BitVec.ofNat 64 chs.length)
    (hk : ∀ rOut : MachineRegs,
      MdpMergeSavedRegs rb0 a prevBuf rOut →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2148#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow (rb0.sp - 0xcf0#64) rem ∗
          VecProtoChainOwn m.Block ((rb0.sp - 0xcf0#64) + 0x988#64) .full (chs ++ [ch]) ∗
          ptsToUninit ((rb0.sp - 0xcf0#64) + 0xaa0#64) 104 ∗
          ptsToUninit ((rb0.sp - 0xcf0#64) + 0xc00#64) 104 ∗
          m.Heap pa' sa' ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x20fc#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗
        ptsToU64 (spF + 0x988#64) .full (BitVec.ofNat 64 cap') ∗
        ptsToU64 (spF + 0x990#64) .full bufPtr' ∗
        ptsToU64 (spF + 0x998#64) .full (BitVec.ofNat 64 chs.length) ∗
        ProtoChainSliceOwn m.Block bufPtr' .full chs ∗
        ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap' - chs.length)) ∗
        m.Block bufPtr' (104 * cap') ∗
        ptsTo (spF + 0xaa0#64) .full (c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ c6)))))) ∗
        ptsTo (spF + 0xc00#64) .full (c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ c6)))))) ∗
        H ∗ m.Heap pa' sa' ∗ Frame) post := by
  intro spF
  have _ := hsp0; have hspF_bd : spF.toNat + 0xc90 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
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
  rw [ptsTo_chunks_104 (spF + 0xaa0#64) .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6,
      show bufPtr' + BitVec.ofNat 64 (104 * chs.length) = dst from rfl,
      show cap' - chs.length = cap' - len from rfl,
      hu_tail, uninit_chunks_104 dst hdst104]
  refine reaches_with_mdpSub mdpPrevMergeCoreAtom 0x20fc 0 hpl hctx mdpPrevMergeCoreAtom_ok
    (by decide) (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
  have _ := hsub
  have hsp_r := hs.1; have hx23_r := hs.2.2.2.2.1
  have hr_eq : r = { r with sp := spF, x22 := BitVec.ofNat 64 len, x23 := spF + 0xaa0#64 } := by
    cases r; dsimp [spF, len] at hsp_r hx22 hx23_r; subst hsp_r hx22 hx23_r; rfl
  rw [hr_eq]; dsimp only [spF]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hmadd : bufPtr' + BitVec.ofNat 64 len * 104#64 = dst := madd_104_eq bufPtr' len h104_lt64
  have hlen_succ : BitVec.ofNat 64 len + 1#64 = BitVec.ofNat 64 (len + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; dsimp [len]; omega
  sym_steps 4
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) = 104#64 from rfl, hmadd]
  sym_steps to 0x4c; sym_bind_regs rOut
  refine reaches_exit_sub pl ctx 0x2148#64 ?_
  rw [leBytes128_of_len16 hc0, leBytes128_of_len16 hc1, leBytes128_of_len16 hc2,
      leBytes128_of_len16 hc3, leBytes128_of_len16 hc4, leBytes128_of_len16 hc5,
      leBytes64_of_len8 hc6, hlen_succ]
  have hdst_comb := (ptsTo_chunks_104 dst .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6).symm
  have hsrc_comb :
      (ptsTo ((rb0.sp - 0xcf0#64) + 0xaa0#64) .full c0 ∗
        ptsTo ((rb0.sp - 0xcf0#64) + 0xab0#64) .full c1 ∗
        ptsTo ((rb0.sp - 0xcf0#64) + 0xac0#64) .full c2 ∗
        ptsTo ((rb0.sp - 0xcf0#64) + 0xad0#64) .full c3 ∗
        ptsTo ((rb0.sp - 0xcf0#64) + 0xae0#64) .full c4 ∗
        ptsTo ((rb0.sp - 0xcf0#64) + 0xaf0#64) .full c5 ∗
        ptsTo ((rb0.sp - 0xcf0#64) + 0xb00#64) .full c6) =
      ptsTo ((rb0.sp - 0xcf0#64) + 0xaa0#64) .full
        (c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ c6)))))) := by
    have h := (ptsTo_chunks_104 ((rb0.sp - 0xcf0#64) + 0xaa0#64) .full c0 c1 c2 c3 c4 c5 c6
      hc0 hc1 hc2 hc3 hc4 hc5 hc6).symm
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  sep_rw [Entails.of_eq hdst_comb]
  sep_rw [Entails.of_eq hsrc_comb]
  sep_rw [hreconst dst hdst104]
  have happ_ch := (protoChainSliceOwn_append m.Block .full chs ch bufPtr' h104_lt64).symm
  sep_rw [Entails.of_eq happ_ch]
  have hraw104 : (c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ c6)))))).length = 104 := by
    simp [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
  refine reaches_forget_ptsTo ((rb0.sp - 0xcf0#64) + 0xaa0#64) 104
    (by sep_frame; exact Entails.rfl) hraw104 ?_
  refine reaches_forget_ptsTo ((rb0.sp - 0xcf0#64) + 0xc00#64) 104
    (by sep_frame; exact Entails.rfl) hraw104 ?_
  have hc_ne0 : cap' ≠ 0 := by omega
  have hpack_vec :
      (ptsToU64 ((rb0.sp - 0xcf0#64) + 0x988#64) .full (BitVec.ofNat 64 cap') ∗
        ptsToU64 ((rb0.sp - 0xcf0#64) + 0x990#64) .full bufPtr' ∗
        ptsToU64 ((rb0.sp - 0xcf0#64) + 0x998#64) .full (BitVec.ofNat 64 (len + 1)) ∗
        ProtoChainSliceOwn m.Block bufPtr' .full (chs ++ [ch]) ∗
        ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (len + 1))) (104 * (cap' - (len + 1))) ∗
        m.Block bufPtr' (104 * cap')) ⊢
      VecProtoChainOwn m.Block ((rb0.sp - 0xcf0#64) + 0x988#64) .full (chs ++ [ch]) := by
    unfold VecProtoChainOwn
    have hhdr24 : ((rb0.sp - 0xcf0#64) + 0x988#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
    have hlen_app : (chs ++ [ch]).length = len + 1 := by simp [len]
    let qVec : Nat → BitVec 64 → SepProp := fun c bp =>
      ⌜((rb0.sp - 0xcf0#64) + 0x988#64).toNat + 24 ≤ 2 ^ 64 ∧
        (chs ++ [ch]).length ≤ c ∧ c < 2 ^ 63 ∧ 104 * c < 2 ^ 63 ∧
        bp ≠ 0#64 ∧ bp.toNat % 8 = 0 ∧ bp.toNat + 104 * c ≤ 2 ^ 64⌝ ∗
      ptsToU64 ((rb0.sp - 0xcf0#64) + 0x988#64) .full (BitVec.ofNat 64 c) ∗
      ptsToU64 (((rb0.sp - 0xcf0#64) + 0x988#64) + 8#64) .full bp ∗
      ptsToU64 (((rb0.sp - 0xcf0#64) + 0x988#64) + 16#64) .full (BitVec.ofNat 64 (chs ++ [ch]).length) ∗
      (if c = 0 then emp
       else ProtoChainSliceOwn m.Block bp .full (chs ++ [ch]) ∗
         (if (Dfrac.full : Dfrac) = .full then
            ptsToUninit (bp + BitVec.ofNat 64 (104 * (chs ++ [ch]).length))
              (104 * (c - (chs ++ [ch]).length)) ∗ m.Block bp (104 * c)
          else emp))
    refine Entails.trans ?_
      (Entails.trans (sepExists_intro (qVec cap') bufPtr') (sepExists_intro (fun c => ∃ₛ bp, qVec c bp) cap'))
    dsimp only [qVec]
    simp only [hc_ne0, ↓reduceIte, hlen_app, BitVec.add_assoc, BitVec.reduceAdd]
    exact pure_sepConj_intro_left
      ⟨hhdr24, by dsimp [len]; omega, hc63, h104c63, hbp_ne, hbp_al, hbp_bd⟩ (by sep_frame)
  sep_rw [hpack_vec]
  refine Reaches.mono_pre (by sep_frame) (hk rOut ⟨rfl, hs.2.1, hs.2.2.1, hs.2.2.2.1, rfl,
    hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1,
    simdV10To15Eq_upd hs.2.2.2.2.2.2.2.2.2.2.2⟩)

/-! ## 2. Single-`Chain` & Repeated `receiverChains` Steps (`+0x2148 -> +0x2148`) -/

set_option maxHeartbeats 400000 in
/-- Steps one `encodeDelimited 0x3a#8 (encodeChainRaw ch)` element from `+0x2148` back to `+0x2148`,
appending `ch` to `VecProtoChainOwn m.Block (spF + 0x988#64) .full chs`. -/
theorem ss_step_one_rchain_at_2148 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {K : MlKem}
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (pops : CliProtocolModelOps) (a : MdpArgs)
    (ch : ProtoChainData) (chs : List ProtoChainData) (rest : List (BitVec 8))
    (prevBuf curPtr : BitVec 64) (dq : Dfrac)
    (rem pa sa : Nat) (rb0 r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 240 + chainMergeSubStack m pops ≤ rem)
    (hbody24 : (encodeChainRaw ch).length ≤ 2 ^ 24)
    (hch_b : ProtoChainSmall64Bounded ch)
    (hchs64 : chs.length ≤ 64)
    (hlen62 : (encodeDelimited 0x3a#8 (encodeChainRaw ch) ++ rest).length < 2 ^ 62)
    (hpa : mallocPhysCost 72 + chainDecodePhys pops ch + pops.callPhys ≤ pa)
    (hsa : mallocSlotsCost 72 + chainDecodeSlots pops ch + pops.callSlots ≤ sa)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrt : RuntimeSatisfiesModule pl)
    {abortPre : SepProp} (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hslow : ∀ p s d dqO dqD b pa sa, AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
        (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
        (fun k bp => ProstDecodeErrorInnerOwn m.Block bp k 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (hs : MdpMergeSavedRegs rb0 a prevBuf r)
    (hk : ∀ (rOut : MachineRegs) (pa' sa' : Nat),
      MdpMergeSavedRegs rb0 a prevBuf rOut →
      pa - (chainDecodePhys pops ch + pops.callPhys) ≤ pa' →
      sa - (chainDecodeSlots pops ch + pops.callSlots) ≤ sa' →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2148#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow (rb0.sp - 0xcf0#64) rem ∗
          ptsToU128 ((rb0.sp - 0xcf0#64) + 0xd0#64) .full cst16Off20Val ∗
          VecProtoChainOwn m.Block ((rb0.sp - 0xcf0#64) + 0x988#64) .full (chs ++ [ch]) ∗
          ptsToUninit ((rb0.sp - 0xcf0#64) + 0xaa0#64) 104 ∗
          ptsToUninit ((rb0.sp - 0xcf0#64) + 0xc00#64) 104 ∗
          CliProstBufCursorOwn ((rb0.sp - 0xcf0#64) + 0xbf8#64) ((rb0.sp - 0xcf0#64) + 0x930#64)
            (curPtr + BitVec.ofNat 64 (encodeDelimited 0x3a#8 (encodeChainRaw ch)).length) rest ∗
          ptsTo (curPtr + BitVec.ofNat 64 (encodeDelimited 0x3a#8 (encodeChainRaw ch)).length) dq rest ∗
          m.Heap pa' sa' ∗
          (ptsTo curPtr dq (encodeDelimited 0x3a#8 (encodeChainRaw ch)) ∗ Frame)) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2148#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗
        ptsToU128 (spF + 0xd0#64) .full cst16Off20Val ∗
        VecProtoChainOwn m.Block (spF + 0x988#64) .full chs ∗
        ptsToUninit (spF + 0xaa0#64) 104 ∗
        ptsToUninit (spF + 0xc00#64) 104 ∗
        CliProstBufCursorOwn (spF + 0xbf8#64) (spF + 0x930#64) curPtr
          (encodeDelimited 0x3a#8 (encodeChainRaw ch) ++ rest) ∗
        ptsTo curPtr dq (encodeDelimited 0x3a#8 (encodeChainRaw ch) ++ rest) ∗
        m.Heap pa sa ∗ Frame) post := by
  intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bd : spF.toNat + 0xc90 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  let body := encodeChainRaw ch
  let vBs := encodeVarint (BitVec.ofNat 64 body.length)
  have hseg_eq : encodeDelimited 0x3a#8 body = [0x3a#8] ++ (vBs ++ body) := by
    simp [encodeDelimited, body, vBs]
  have hlist_eq : encodeDelimited 0x3a#8 body ++ rest = 0x3a#8 :: (vBs ++ (body ++ rest)) := by
    rw [hseg_eq]; simp
  rw [show encodeDelimited 0x3a#8 (encodeChainRaw ch) = encodeDelimited 0x3a#8 body from rfl, hlist_eq] at hlen62 ⊢
  refine Reaches.mono_pre (by dsimp only [spF]; sep_frame) <|
    mdp_step_tag_from_2148 m pops a 0x3a#8 58#64 2#64 6 0x1cc
      prevBuf curPtr dq (vBs ++ (body ++ rest)) rem pa sa rb0 r
      (ptsToU128 (spF + 0xd0#64) .full cst16Off20Val ∗
        VecProtoChainOwn m.Block (spF + 0x988#64) .full chs ∗
        ptsToUninit (spF + 0xaa0#64) 104 ∗
        ptsToUninit (spF + 0xc00#64) 104 ∗ Frame) post
      hsp0 hf_le hrem (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)
      (fun base => by rw [BitVec.add_assoc]; apply congrArg (base + ·); decide)
      hlen62 (by omega) (by omega) hpl hctx pext.wire hslow hs fun rJt hsJt hx0Jt _ => ?_
  have huc00 : ptsToUninit (spF + 0xc00#64) 104 =
      (ptsToUninit (spF + 0xc00#64) 16 ∗ ptsToUninit (spF + 0xc10#64) 16 ∗
        ptsToUninit (spF + 0xc20#64) 16 ∗ ptsToUninit (spF + 0xc30#64) 16 ∗
        ptsToUninit (spF + 0xc40#64) 16 ∗ ptsToUninit (spF + 0xc50#64) 24) := by
    have h0 : ptsToUninit (spF + 0xc00#64) 104 = ptsToUninit ((spF + 0xc00#64) + 0#64) (104 - 0) := by
      rw [BitVec.add_zero]
    rw [h0,
      uninit_split_at (spF + 0xc00#64) 0 16 104 (by omega) (by dsimp [spF]; bv_omega),
      uninit_split_at (spF + 0xc00#64) 16 16 104 (by omega) (by dsimp [spF]; bv_omega),
      uninit_split_at (spF + 0xc00#64) 32 16 104 (by omega) (by dsimp [spF]; bv_omega),
      uninit_split_at (spF + 0xc00#64) 48 16 104 (by omega) (by dsimp [spF]; bv_omega),
      uninit_split_at (spF + 0xc00#64) 64 16 104 (by omega) (by dsimp [spF]; bv_omega)]
    dsimp only [Nat.zero_add, Nat.reduceAdd, Nat.reduceSub, BitVec.ofNat_eq_ofNat]
    rw [BitVec.add_zero]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [huc00]
  refine reaches_mat_uninit (spF + 0xc50#64) 24 (by sep_frame; exact Entails.rfl) fun tail24 ht24 => ?_
  refine reaches_with_mdpSub mdpPrevMergeCoreAtom 0x20fc 0x1cc hpl hctx mdpPrevMergeCoreAtom_ok
    (by decide) (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
  have _ := hsub
  have _ := hven mdpPrevMergeCoreAtom.id 0x1fc
  have _ := hven mdpPrevMergeCoreAtom.id 0x238
  have hsp_j := hsJt.1; have hx23_j := hsJt.2.2.2.2.1; have hx24_j := hsJt.2.2.2.2.2.1
  have hx28_j := hsJt.2.2.2.2.2.2.2.2.2.1; have hx29_j := hsJt.2.2.2.2.2.2.2.2.2.2.1
  have hr_j : rJt =
      { rJt with
        x0 := 2#64, sp := spF, x23 := spF + 0xaa0#64,
        x24 := spF + 0x940#64, x28 := 1#64, x29 := spF + 0xc90#64 } := by
    cases rJt; dsimp only [spF] at hx0Jt hsp_j hx23_j hx24_j hx28_j hx29_j ⊢
    rw [hx0Jt, hsp_j, hx23_j, hx24_j, hx28_j, hx29_j]
  rw [hr_j]; dsimp only [spF]
  sym_steps to 0x1fc
  have hx1_eq : ((rb0.sp - 0xcf0#64) + 0xc90#64) - 144#64 = (rb0.sp - 0xcf0#64) + 0xc00#64 := by bv_omega
  have hx2_eq : ((rb0.sp - 0xcf0#64) + 0xc90#64) - 152#64 = (rb0.sp - 0xcf0#64) + 0xbf8#64 := by bv_omega
  rw [hx1_eq, hx2_eq,
      show BitVec.ofNat 64 (3072 + 16) = 0xc10#64 from rfl,
      show BitVec.ofNat 64 (2720 + 416) = 0xc40#64 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 from rfl,
      cst16Off20Val_split ((rb0.sp - 0xcf0#64) + 0xc40#64),
      ← ptsToU64_pair_eq ((rb0.sp - 0xcf0#64) + 0xc00#64) 0#64 1#64,
      ← ptsToU64_pair_eq ((rb0.sp - 0xcf0#64) + 0xc10#64) 0#64 0#64,
      ← ptsToU64_pair_eq ((rb0.sp - 0xcf0#64) + 0xc20#64) 1#64 0#64,
      ← ptsToU64_pair_eq ((rb0.sp - 0xcf0#64) + 0xc30#64) 0#64 8#64]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hc00_104 : ((rb0.sp - 0xcf0#64) + 0xc00#64).toNat + 104 ≤ 2 ^ 64 := by bv_omega
  have hc00_al : ((rb0.sp - 0xcf0#64) + 0xc00#64).toNat % 8 = 0 := by bv_omega
  have hpack_hdr := pack_empty_protoChainHdr (block := m.Block) hc00_104 ht24
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_hdr
  sep_rw [hpack_hdr]
  have hlen_cm : (encodeVarint (BitVec.ofNat 64 body.length) ++ (body ++ rest)).length < 2 ^ 62 := by
    dsimp [vBs] at hlen62; omega
  have hlen_cm_add :
      (encodeVarint (BitVec.ofNat 64 (encodeChainRaw ch).length)).length +
        ((encodeChainRaw ch).length + rest.length) < 2 ^ 62 := by
    simpa [List.length_append, body] using hlen_cm
  have hpa_cm : mallocPhysCost 72 + chainDecodePhys pops ch ≤ pa := by omega
  have hsa_cm : mallocSlotsCost 72 + chainDecodeSlots pops ch ≤ sa := by omega
  have _ := hm; have _ := hpa_cm; have _ := hsa_cm
  sym_call (liftMdpAtomOk mdpPrevMergeCoreAtom 0x20fc
    (handshake_chain_merge_fresh_ok m hpool pops ((rb0.sp - 0xcf0#64) + 0xc00#64)
      ((rb0.sp - 0xcf0#64) + 0xbf8#64) ((rb0.sp - 0xcf0#64) + 0x930#64) (curPtr + 1#64) dq
      ch rest pa sa hpl hctx hrt_ctx hrt pext))
  have hcs2 : CalleeSavedPreserved _ _ := ‹_›
  have hs2 := mdpMergeSavedRegs_call2 hsJt hsJt hcs2
  sym_open_inv as ⟨pa1, sa1, hx0_2, hpa1, hsa1⟩
  have hlen_seg : 1 + (vBs.length + body.length) = (encodeDelimited 0x3a#8 body).length := by
    rw [hseg_eq]; simp; omega
  have hv_bd : 1 + (vBs.length + body.length) + rest.length < 2 ^ 62 := by
    dsimp only [vBs, body] at hlen62 ⊢
    simp only [List.length_cons, List.length_append] at hlen62
    omega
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
  rw [show (encodeVarint (BitVec.ofNat 64 (encodeChainRaw ch).length)).length + (encodeChainRaw ch).length =
        vBs.length + body.length from rfl, hlen_seg]
  rw [show encodeVarint (BitVec.ofNat 64 (encodeChainRaw ch).length) ++ (encodeChainRaw ch ++ rest) =
        vBs ++ (body ++ rest) from rfl, hsplit2, hx0_2]
  have hrel_ch := relocAny_protoChain m.Block .full ch ((rb0.sp - 0xcf0#64) + 0xc00#64)
  sep_rw [hrel_ch]
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun chRaw => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun H => ?_
  refine reaches_sep_pure_left fun ⟨hraw104, hreconst⟩ => ?_
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hcat⟩ :=
    split_bytes_104 hraw104
  subst hcat
  have hc0_eq := (leBytes128_of_len16 hc0).symm
  have hc1_eq := (leBytes128_of_len16 hc1).symm
  have hc2_eq := (leBytes128_of_len16 hc2).symm
  have hc3_eq := (leBytes128_of_len16 hc3).symm
  have hc4_eq := (leBytes128_of_len16 hc4).symm
  have hc5_eq := (leBytes128_of_len16 hc5).symm
  have hcomb_104 : ∀ base : BitVec 64,
      (ptsTo base .full (c0 ++ c1) ∗ ptsTo (base + 32#64) .full (c2 ++ c3) ∗
        ptsTo (base + 64#64) .full (c4 ++ c5) ∗ ptsTo (base + 96#64) .full c6) =
      ptsTo base .full (c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ c6)))))) := by
    intro base
    have h456 := (ptsTo_append (addr := base + 64#64) (dq := .full)
      (bs1 := c4 ++ c5) (bs2 := c6) (by simp [hc4, hc5, hc6])).symm
    rw [show (c4 ++ c5).length = 32 by simp [hc4, hc5],
        show (base + 64#64) + BitVec.ofNat 64 32 = base + 96#64 by bv_omega] at h456
    have h23 := (ptsTo_append (addr := base + 32#64) (dq := .full)
      (bs1 := c2 ++ c3) (bs2 := (c4 ++ c5) ++ c6) (by simp [hc2, hc3, hc4, hc5, hc6])).symm
    rw [show (c2 ++ c3).length = 32 by simp [hc2, hc3],
        show (base + 32#64) + BitVec.ofNat 64 32 = base + 64#64 by bv_omega] at h23
    have h01 := (ptsTo_append (addr := base) (dq := .full)
      (bs1 := c0 ++ c1) (bs2 := (c2 ++ c3) ++ ((c4 ++ c5) ++ c6))
      (by simp [hc0, hc1, hc2, hc3, hc4, hc5, hc6])).symm
    rw [show (c0 ++ c1).length = 32 by simp [hc0, hc1],
        show base + BitVec.ofNat 64 32 = base + 32#64 from rfl] at h01
    rw [h456, h23, h01]
    simp only [List.append_assoc]
  have hsrc_pairs :
      ptsTo ((rb0.sp - 0xcf0#64) + 0xc00#64) .full (c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ c6)))))) =
        (ptsTo ((rb0.sp - 0xcf0#64) + 0xc00#64) .full
            (leBytes128 (word128OfBytesLE c0 0) ++ leBytes128 (word128OfBytesLE c1 0)) ∗
          ptsTo ((rb0.sp - 0xcf0#64) + 0xc20#64) .full
            (leBytes128 (word128OfBytesLE c2 0) ++ leBytes128 (word128OfBytesLE c3 0)) ∗
          ptsTo ((rb0.sp - 0xcf0#64) + 0xc40#64) .full
            (leBytes128 (word128OfBytesLE c4 0) ++ leBytes128 (word128OfBytesLE c5 0)) ∗
          ptsTo ((rb0.sp - 0xcf0#64) + 0xc60#64) .full c6) := by
    rw [← hcomb_104 ((rb0.sp - 0xcf0#64) + 0xc00#64),
        ← hc0_eq, ← hc1_eq, ← hc2_eq, ← hc3_eq, ← hc4_eq, ← hc5_eq]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have huaa0 : ptsToUninit ((rb0.sp - 0xcf0#64) + 0xaa0#64) 104 =
      (ptsToUninit ((rb0.sp - 0xcf0#64) + 0xaa0#64) 32 ∗
        ptsToUninit ((rb0.sp - 0xcf0#64) + 0xac0#64) 32 ∗
        ptsToUninit ((rb0.sp - 0xcf0#64) + 0xae0#64) 32 ∗
        ptsToUninit ((rb0.sp - 0xcf0#64) + 0xb00#64) 8) := by
    have h0 : ptsToUninit ((rb0.sp - 0xcf0#64) + 0xaa0#64) 104 =
        ptsToUninit (((rb0.sp - 0xcf0#64) + 0xaa0#64) + 0#64) (104 - 0) := by rw [BitVec.add_zero]
    rw [h0,
      uninit_split_at ((rb0.sp - 0xcf0#64) + 0xaa0#64) 0 32 104 (by omega) (by bv_omega),
      uninit_split_at ((rb0.sp - 0xcf0#64) + 0xaa0#64) 32 32 104 (by omega) (by bv_omega),
      uninit_split_at ((rb0.sp - 0xcf0#64) + 0xaa0#64) 64 32 104 (by omega) (by bv_omega)]
    dsimp only [Nat.zero_add, Nat.reduceAdd, Nat.reduceSub, BitVec.ofNat_eq_ofNat]
    rw [BitVec.add_zero]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsrc_pairs, huaa0]
  sym_open_inv [VecProtoChainOwn] as ⟨cap, bufPtr, hhdr24, hle_cap, hc63, h104c63, hbp_ne, hbp_al, hbp_bd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
  sym_steps 2
  sym_steps to 0x230
  rw [← hc0_eq, ← hc1_eq, ← hc2_eq, ← hc3_eq, ← hc4_eq, ← hc5_eq, leBytes64_of_len8 hc6]
  have hcomb_aa0 := hcomb_104 ((rb0.sp - 0xcf0#64) + 0xaa0#64)
  have hcomb_c00 := hcomb_104 ((rb0.sp - 0xcf0#64) + 0xc00#64)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcomb_aa0 hcomb_c00
  sep_rw [Entails.of_eq hcomb_aa0]
  sep_rw [Entails.of_eq hcomb_c00]
  have hgrow_st : pops.callStack ≤ rem := by
    have := (chainMergeSubStack_bounds m pops).2.2; omega
  have h988_al : ((rb0.sp - 0xcf0#64) + 0x988#64).toNat % 8 = 0 := by bv_omega
  have h988_16 : ((rb0.sp - 0xcf0#64) + 0x988#64).toNat + 16 ≤ 2 ^ 64 := by bv_omega
  sym_branch hbne_cap
  · have hlt_cap : chs.length < cap := by
      by_contra hge
      have heq : chs.length = cap := by omega
      rw [heq] at hbne_cap; simp at hbne_cap
    have hc_ne0 : cap ≠ 0 := by omega
    simp only [hc_ne0, ↓reduceIte]
    sym_bind_regs rCopy
    refine reaches_exit_sub pl ctx 0x20fc#64
      (hpc := by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
    have hsCopy := mdpMergeSavedRegs_postCall rCopy hsJt hs2
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
      ss_copy_rchain_at_20fc m a cap prevBuf bufPtr ch chs c0 c1 c2 c3 c4 c5 c6 H
        rem pa1 sa1 rb0 rCopy _ post
        hsp0 hf_le hlt_cap hc63 h104c63 hbp_ne hbp_al hbp_bd
        hc0 hc1 hc2 hc3 hc4 hc5 hc6 hreconst hpl hctx hsCopy rfl fun rOut hsOut => ?_
    refine Reaches.mono_pre ?_ (hk rOut pa1 sa1 hsOut (by omega) (by omega))
    rw [← hcomb_seg]; sep_frame
  · have heq_cap : chs.length = cap := by
      simp only [bne_eq_false_iff_eq] at hbne_cap
      have ht := congrArg BitVec.toNat hbne_cap
      simp only [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : chs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at ht
      omega
    let copyFrame : SepProp :=
      ptsToU128 ((rb0.sp - 0xcf0#64) + 0xd0#64) .full cst16Off20Val ∗
      CliProstBufCursorOwn ((rb0.sp - 0xcf0#64) + 0xbf8#64) ((rb0.sp - 0xcf0#64) + 0x930#64)
        (curPtr + BitVec.ofNat 64 (encodeDelimited 0x3a#8 body).length) rest ∗
      ptsTo (curPtr + BitVec.ofNat 64 (encodeDelimited 0x3a#8 body).length) dq rest ∗
      ptsTo curPtr dq [0x3a#8] ∗
      ptsTo (curPtr + 1#64) dq (vBs ++ body) ∗ Frame
    by_cases hc0_z : cap = 0
    · subst hc0_z
      have hchs_nil : chs = [] := List.eq_nil_of_length_eq_zero heq_cap
      simp only [↓reduceIte]
      sym_steps 1
      rw [show BitVec.ofNat 64 (2368 + 72) = 0x988#64 from rfl]
      have hg_max : 104 * max 4 (2 * 0) < 2 ^ 62 := by decide
      have hpa_g : pops.callPhys ≤ pa1 := by omega
      have hsa_g : pops.callSlots ≤ sa1 := by omega
      sym_call (liftMdpSymOk mdpPrevMergeCoreAtom 0x20fc
        (pext.grow_one_chain_ok ((rb0.sp - 0xcf0#64) + 0x988#64) bufPtr 0 [] pa1 sa1 (by decide)))
      have hcsG : CalleeSavedPreserved _ _ := ‹_›
      have hsG := mdpMergeSavedRegs_call2 hsJt hs2 hcsG
      sym_open_inv as ⟨newCap, newBuf, pa2, sa2, hgt0, hnc63, h104nc63, hnb_ne, hnb_al, hnb_bd, hpa2, hsa2⟩
      simp only [Nat.sub_zero, ptsTo_nil, emp_sepConj]
      sym_steps 1; sym_bind_regs rCopy
      refine reaches_exit_sub pl ctx 0x20fc#64
        (hpc := by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
      have hsCopy := mdpMergeSavedRegs_postCall rCopy hsJt hsG
      refine Reaches.mono_pre ?_ <|
        ss_copy_rchain_at_20fc m a newCap prevBuf newBuf ch chs c0 c1 c2 c3 c4 c5 c6 H
          rem pa2 sa2 rb0 rCopy copyFrame post
          hsp0 hf_le (by omega) hnc63 h104nc63 hnb_ne hnb_al hnb_bd
          hc0 hc1 hc2 hc3 hc4 hc5 hc6 hreconst hpl hctx hsCopy rfl fun rOut hsOut => ?_
      · dsimp only [copyFrame]
        rw [hchs_nil, protoChainSliceOwn_nil m.Block newBuf .full]
        dsimp only [List.length_nil]
        rw [Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, emp_sepConj]
        sep_frame
      refine Reaches.mono_pre ?_ (hk rOut pa2 sa2 hsOut (by omega) (by omega))
      dsimp only [copyFrame]; rw [← hcomb_seg]; sep_frame
    · simp only [hc0_z, ↓reduceIte]
      have hrel_sl := relocAny_chainSlice m.Block .full chs (by omega) bufPtr
      sep_rw [hrel_sl]
      rw [sepExists_sepConj_left]; refine Reaches.exists_left fun usedBytes => ?_
      rw [sepExists_sepConj_left]; refine Reaches.exists_left fun Hsl => ?_
      refine reaches_sep_pure_left fun ⟨hub_len, hrec_sl⟩ => ?_
      sym_steps 1
      rw [show BitVec.ofNat 64 (2368 + 72) = 0x988#64 from rfl]
      rw [show 104 * chs.length = usedBytes.length by omega,
          show 104 * (cap - chs.length) = 104 * cap - usedBytes.length by omega]
      have hif_pre :
          (ptsTo bufPtr .full usedBytes ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 usedBytes.length) (104 * cap - usedBytes.length) ∗
            m.Block bufPtr (104 * cap)) =
          (if cap = 0 then emp
           else ptsTo bufPtr .full usedBytes ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 usedBytes.length) (104 * cap - usedBytes.length) ∗
             m.Block bufPtr (104 * cap)) := by simp [hc0_z]
      sep_rw [Entails.of_eq hif_pre]
      have hg_le : usedBytes.length ≤ 104 * cap := by omega
      have hg_max : 104 * max 4 (2 * cap) < 2 ^ 62 := by
        by_cases h : 4 ≤ 2 * cap <;> [rw [Nat.max_eq_right h]; rw [Nat.max_eq_left (by omega)]] <;> omega
      have hpa_g : pops.callPhys ≤ pa1 := by omega
      have hsa_g : pops.callSlots ≤ sa1 := by omega
      sym_call (liftMdpSymOk mdpPrevMergeCoreAtom 0x20fc
        (pext.grow_one_chain_ok ((rb0.sp - 0xcf0#64) + 0x988#64) bufPtr cap usedBytes pa1 sa1 (by omega)))
      have hcsG : CalleeSavedPreserved _ _ := ‹_›
      have hsG := mdpMergeSavedRegs_call2 hsJt hs2 hcsG
      sym_open_inv as ⟨newCap, newBuf, pa2, sa2, hgt_c, hnc63, h104nc63, hnb_ne, hnb_al, hnb_bd, hpa2, hsa2⟩
      rw [hub_len]
      sep_rw [hrec_sl newBuf (by omega)]
      sym_steps 1; sym_bind_regs rCopy
      refine reaches_exit_sub pl ctx 0x20fc#64
        (hpc := by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
      have hsCopy := mdpMergeSavedRegs_postCall rCopy hsJt hsG
      refine Reaches.mono_pre ?_ <|
        ss_copy_rchain_at_20fc m a newCap prevBuf newBuf ch chs c0 c1 c2 c3 c4 c5 c6 H
          rem pa2 sa2 rb0 rCopy copyFrame post
          hsp0 hf_le (by omega) hnc63 h104nc63 hnb_ne hnb_al hnb_bd
          hc0 hc1 hc2 hc3 hc4 hc5 hc6 hreconst hpl hctx hsCopy rfl fun rOut hsOut => ?_
      · dsimp only [copyFrame]
        rw [heq_cap, show 104 * newCap - 104 * cap = 104 * (newCap - cap) by omega]
        sep_frame
      refine Reaches.mono_pre ?_ (hk rOut pa2 sa2 hsOut (by omega) (by omega))
      dsimp only [copyFrame]; rw [← hcomb_seg]; sep_frame

/-- Steps an entire `encodeChainList chs` sequence from `+0x2148` back to `+0x2148`. -/
theorem ss_step_rchains_at_2148 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {K : MlKem}
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (pops : CliProtocolModelOps) (a : MdpArgs)
    (prevBuf : BitVec 64) (dq : Dfrac) (rest : List (BitVec 8))
    (rem : Nat) (rb0 : MachineRegs) {post : BitVec 64 → SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 240 + chainMergeSubStack m pops ≤ rem)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrt : RuntimeSatisfiesModule pl)
    {abortPre : SepProp} (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hslow : ∀ p s d dqO dqD b pa sa, AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
        (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
        (fun k bp => ProstDecodeErrorInnerOwn m.Block bp k 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)))) :
    ∀ (chs acc : List ProtoChainData) (curPtr : BitVec 64) (pa sa : Nat)
      (r : MachineRegs) (Frame : SepProp),
      (∀ ch ∈ chs, (encodeChainRaw ch).length ≤ 2 ^ 24) →
      (∀ ch ∈ chs, ProtoChainSmall64Bounded ch) →
      acc.length + chs.length ≤ 64 →
      (encodeChainList chs ++ rest).length < 2 ^ 62 →
      mallocPhysCost 72 + chainListDecodePhys pops chs + chs.length * pops.callPhys ≤ pa →
      mallocSlotsCost 72 + chainListDecodeSlots pops chs + chs.length * pops.callSlots ≤ sa →
      MdpMergeSavedRegs rb0 a prevBuf r →
      (∀ (rOut : MachineRegs) (pa' sa' : Nat),
        MdpMergeSavedRegs rb0 a prevBuf rOut →
        pa - (chainListDecodePhys pops chs + chs.length * pops.callPhys) ≤ pa' →
        sa - (chainListDecodeSlots pops chs + chs.length * pops.callSlots) ≤ sa' →
        Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2148#64)
          (ctx ∗ regsOwn rOut ∗ StackBelow (rb0.sp - 0xcf0#64) rem ∗
            ptsToU128 ((rb0.sp - 0xcf0#64) + 0xd0#64) .full cst16Off20Val ∗
            VecProtoChainOwn m.Block ((rb0.sp - 0xcf0#64) + 0x988#64) .full (acc ++ chs) ∗
            ptsToUninit ((rb0.sp - 0xcf0#64) + 0xaa0#64) 104 ∗
            ptsToUninit ((rb0.sp - 0xcf0#64) + 0xc00#64) 104 ∗
            CliProstBufCursorOwn ((rb0.sp - 0xcf0#64) + 0xbf8#64) ((rb0.sp - 0xcf0#64) + 0x930#64)
              (curPtr + BitVec.ofNat 64 (encodeChainList chs).length) rest ∗
            ptsTo (curPtr + BitVec.ofNat 64 (encodeChainList chs).length) dq rest ∗
            m.Heap pa' sa' ∗
            (ptsTo curPtr dq (encodeChainList chs) ∗ Frame)) post) →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2148#64)
        (ctx ∗ regsOwn r ∗ StackBelow (rb0.sp - 0xcf0#64) rem ∗
          ptsToU128 ((rb0.sp - 0xcf0#64) + 0xd0#64) .full cst16Off20Val ∗
          VecProtoChainOwn m.Block ((rb0.sp - 0xcf0#64) + 0x988#64) .full acc ∗
          ptsToUninit ((rb0.sp - 0xcf0#64) + 0xaa0#64) 104 ∗
          ptsToUninit ((rb0.sp - 0xcf0#64) + 0xc00#64) 104 ∗
          CliProstBufCursorOwn ((rb0.sp - 0xcf0#64) + 0xbf8#64) ((rb0.sp - 0xcf0#64) + 0x930#64)
            curPtr (encodeChainList chs ++ rest) ∗
          ptsTo curPtr dq (encodeChainList chs ++ rest) ∗
          m.Heap pa sa ∗ Frame) post
  | [], acc, curPtr, pa, sa, r, Frame, _, _, _, _, _, _, hs, hk => by
    simp only [encodeChainList, chainListDecodePhys, chainListDecodeSlots,
      List.nil_append, List.append_nil, List.length_nil, Nat.zero_mul, Nat.add_zero, Nat.sub_zero] at hk ⊢
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hk
    exact Reaches.mono_pre (by rw [ptsTo_nil curPtr dq]; sep_frame)
      (hk r pa sa hs (Nat.le_refl _) (Nat.le_refl _))
  | ch :: chs, acc, curPtr, pa, sa, r, Frame, hb24, hmk, h64, hlen62, hpa, hsa, hs, hk => by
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
    refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun _ _ _ => ?_
    refine Reaches.mono_pre (by sep_frame) <|
      ss_step_one_rchain_at_2148 m hpool pops a ch acc (tail ++ rest) prevBuf curPtr dq
        rem pa sa rb0 r Frame post hsp0 hf_le hrem
        (hb24 ch List.mem_cons_self) (hmk ch List.mem_cons_self) (by omega) hlen62
        (by omega) (by omega) hpl hctx hrt_ctx hm hrt pext hslow hs
        fun r1 pa1 sa1 hs1 hpa1 hsa1 => ?_
    refine ss_step_rchains_at_2148 m hpool pops a prevBuf dq rest rem rb0
      hsp0 hf_le hrem hpl hctx hrt_ctx hm hrt pext hslow
      chs (acc ++ [ch]) (curPtr + BitVec.ofNat 64 seg.length) pa1 sa1 r1
      (ptsTo curPtr dq seg ∗ Frame)
      (fun c hm => hb24 c (List.mem_cons_of_mem ch hm))
      (fun c hm => hmk c (List.mem_cons_of_mem ch hm))
      (by simp; omega)
      (by dsimp only [seg, tail] at hlen62; simp only [List.length_append] at hlen62 ⊢; omega)
      (by omega) (by omega) hs1
      fun r2 pa2 sa2 hs2 hpa2 hsa2 => ?_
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
    refine Reaches.mono_pre ?_
      (hk r2 pa2 sa2 hs2
        (by simp only [chainListDecodePhys, List.length_cons, hmul_p]; omega)
        (by simp only [chainListDecodeSlots, List.length_cons, hmul_s]; omega))
    rw [show encodeChainList chs = tail from rfl, hptr_eq, hacc_eq, ← hcomb]
    sep_frame

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2d
