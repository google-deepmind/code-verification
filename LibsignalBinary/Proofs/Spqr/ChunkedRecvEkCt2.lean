/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.RawVecBase
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrBase
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `EkSentCt1Received::recv_ct2_chunk` Contract (`ChunkedRecvEkCt2`)

Proves `0-sorry` `ek_sent_ct1_recv_recv_ct2_chunk_ok` (`AbiCallOk` for
`ekSentCt1RecvRecvCt2ChunkAtom` against `ekSentCt1RecvRecvCt2ChunkSpec`) via ProofLib V5
(`GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj pers_dup
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro bupd_mono
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.ABI.V2 (AtomVeneersLoaded FnSpecAt atomVeneersLoaded_of_relocs)
open AtomSep.Pure (readSlice writeSlice readSlice_length writeSlice_length)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open ProofLib.V4 (AllocaId BlockId CallConvId SymId Val V4CallSpec)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx Arm64AtomCalleeDesc FrameChunksAbLayout
  frameChunksAb frameChunkAllocaOff aapcs64CallConv aapcs64Sret
)
open ProofLib.Core.V5 (
  MidProg MidFn MidBlockCtx midAllocaRes midAllocaRes_singleton
  wpProgCall wpBlockTerm_elim_bupd wpBlockTerm_elim_uninit
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty
  abiCallOk_of_wpProgCall_ctx mkV4SretSpec
)
open VerifiedLibraries.Mallocng (CALLOC_ALLZEROP_ZERO_MAX MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rustAllocSym rdlAllocSpec rustAllocZeroedSym rdlAllocZeroedSpec
  rustDeallocSym rustNoAllocShimSym rustNoAllocShimSpec
  doReserveGrowSpec rawVecGrowCapGen rawVecGrowCapGen_ge_req
)
open CryptoGames.HMAC (toBEBytes hmacWith)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch Chunk PolyDecoder Authenticator StatesResult MlKem
  sckaKeyInfoPrefix hkdfToSliceUnchecked u64ToBeBytes
  compare_prefix isNonZero spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Chunked.SendEk (EkSentCt1ReceivedRecvChunk)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord
  SpqrByteVecOwn SpqrOptByteVecOwn AuthenticatorOwn ChunkOwn SpqrErrorOwn
  SortedSetSliceOwn PolyDecoderOwn
  extLibcruxHmacSym extMlKemDecapsSym spqrAuthUpdateSym
  spqrPolyDecoderAddChunkSym spqrPolyDecoderDecodedMsgSym
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (roDataAtomLoaded_ptsTo_bounds EpochSecretOwn)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound relocatable_polyDecoderOwn ptsTo_128_split ptsTo_128_split_add
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Spqr.PolyBase (PolyDecoderWf reclaim_byteVec_buf)
open LibsignalBinary.Proofs.Spqr.RawVecBase (spqrDoReserveAtom)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedEkSentCt1ReceivedOwn ChunkedEkSentCt1ReceivedOwn
  UnchunkedNoHeaderReceivedOwn dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx DecoderRecvWf resultErrNicheWord
  optAllocPhysCost optAllocSlotsCost cap_ne_niche_words
  decodedMessage_some_length req_le_max_of_phys_avail
  ekSentCt1RecvRecvCt2ChunkAtom dropGlueSortedSet16Atom
  hkdfToSliceAtom isNonZeroAtom sliceConcatAtom
  ctLabelAtom sckaLabelAtom zeroSalt32Atom
  ctLabelAtom_bytes sckaLabelAtom_bytes zeroSalt32Atom_bytes
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps polyDecoderAddChunkCallSpec polyDecoderDecodedMsgCallSpec
  mlKemDecapsCallSpec sliceConcat2CallSpec sliceConcat3CallSpec
  hkdfToSliceCallSpec authUpdateCallSpec libcruxHmacSha256CallSpec isNonZeroCallSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  EkSentCt1RecvCt2ResOwn ekSentCt1RecvRecvCt2ChunkSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase (
  maxUpTo le_maxUpTo emptyPolyDecoder emptyPolyDecoder_wf relocatable_auth_dk_ct1
  abiCallOk_frame_ctx leBytes64_eq_self leBytes128_eq_self
  ptsTo_split_at ptsTo_48_to_3x16 ptsTo_64_to_4x16 ptsTo_96_to_6x16 ptsTo_128_to_8x16
  ptsTo_96_join_rt ptsTo_128_join_rt spqrByteVecOwn_unpack spqrOptByteVecOwn_some_elim
  ptsToU64_48_emptyPolyDecoderOwn cap_eq_zero_of_bv
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrBase (
  xorOrBytes compare_prefix_eq_xorOrBytes
  xorOrBytes_nil_left xorOrBytes_cons xorOrBytes_acc_or xorOrBytes_append
  reduceOr64 reduceOr64_def_zext reduceOr64_zero reduceOr64_or
  reduceOr64_xor_word64 word128_xor_lo_hi
  leBytes64_word64_readSlice8 leBytes128_word128_readSlice16
  ptsTo_macErr_entails_spqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure (
  add_one_eq_zero_iff polyDecoder_prepare_drop leBytes64_rev64_eq_u64ToBeBytes
  u64ToBeBytes_eq_toBEBytes8 hkdfToSliceUnchecked_length authUpdate_lengths
  EkSentCt1SomeWitness unpack_ekSentCt1_nonPanic
)
open GeneratedLean.VDec.SpqrV5RecvCt2ChunkDecomp (
  spqrRecvCt2Chunk_cc spqrRecvCt2Chunk_ccTable spqrRecvCt2Chunk_hints
  spqrRecvCt2Chunk_l2 spqrRecvCt2Chunk_lowerSoundWith
)

attribute [local irreducible] maxUpTo hkdfToSliceUnchecked hmacWith Authenticator.update word64OfBytesLE word128OfBytesLE

/-! ## 1. Resource Budgets -/

@[expose] def ekSentCt1PhysNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F)) : Nat :=
  deps.addChunkPhysNeed + deps.decodedMsgPhysNeed self.receiving_ct2.ptsNeeded +
  maxUpTo mallocPhysCost 32 + mallocPhysCost 128 + mallocPhysCost 32 +
  optAllocPhysCost 41 + mallocPhysCost 32 + deps.authUpdatePhysNeed self.uc.auth +
  maxUpTo reallocPhysCost 2174 + optAllocPhysCost 1131 + deps.hmacPhysNeed + mallocPhysCost 32

@[expose] def ekSentCt1SlotsNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F)) : Nat :=
  deps.addChunkSlotsNeed + deps.decodedMsgSlotsNeed self.receiving_ct2.ptsNeeded +
  maxUpTo mallocSlotsCost 32 + mallocSlotsCost 128 + mallocSlotsCost 32 +
  optAllocSlotsCost 41 + mallocSlotsCost 32 + deps.authUpdateSlotsNeed self.uc.auth +
  maxUpTo reallocSlotsCost 2174 + optAllocSlotsCost 1131 + deps.hmacSlotsNeed + mallocSlotsCost 32

@[expose] def ekSentCt1MidSN {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  Nat.max deps.allocSN (Nat.max deps.allocZeroedSN
    (Nat.max deps.deallocSN (Nat.max (112 + deps.reallocSN)
      (Nat.max deps.decapsSN (Nat.max deps.concat2SN
        (Nat.max deps.hkdfSN (Nat.max deps.authUpdateSN
          (Nat.max deps.concat3SN (Nat.max deps.hmacSN deps.dropSortedSet16SN)))))))))

@[expose] def ekSentCt1StackNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  0x9c0 + Nat.max 16 (Nat.max deps.addChunkSN (Nat.max deps.decodedMsgSN (ekSentCt1MidSN deps)))

/-! ## 2. Spatial Abbrevs & Pure/SL Helpers -/

private abbrev authBsOf (rkCap : Nat) (rkBuf : BitVec 64) (rkLen mkCap : Nat) (mkBuf : BitVec 64) (mkLen : Nat) : List (BitVec 8) :=
  leBytes64 (BitVec.ofNat 64 rkCap) ++ leBytes64 rkBuf ++ leBytes64 (BitVec.ofNat 64 rkLen) ++
  leBytes64 (BitVec.ofNat 64 mkCap) ++ leBytes64 mkBuf ++ leBytes64 (BitVec.ofNat 64 mkLen)

private theorem rodata_3_extract {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl) :
    ctx ⊢
      ⌜(pl.atomAddr sckaLabelAtom.id).toNat + 33 ≤ 2 ^ 48 ∧
        (pl.atomAddr zeroSalt32Atom.id).toNat + 32 ≤ 2 ^ 48 ∧
        (pl.atomAddr ctLabelAtom.id).toNat + 35 ≤ 2 ^ 48⌝ ∗
      ctx ∗
      ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
      ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗
      ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel := by
  have hs1 : ctx ⊢ RODataAtomLoaded sckaLabelAtom pl := Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hs2 : ctx ⊢ RODataAtomLoaded zeroSalt32Atom pl := Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hs3 : ctx ⊢ RODataAtomLoaded ctLabelAtom pl := Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hb1 := Entails.trans hs1 roDataAtomLoaded_ptsTo_bounds
  have hb2 := Entails.trans hs2 roDataAtomLoaded_ptsTo_bounds
  have hb3 := Entails.trans hs3 roDataAtomLoaded_ptsTo_bounds
  have hs1_sz : sckaLabelAtom.size = 33 := by decide
  have hs2_sz : zeroSalt32Atom.size = 32 := by decide
  have hs3_sz : ctLabelAtom.size = 35 := by decide
  rw [sckaLabelAtom_bytes, hs1_sz] at hb1
  rw [zeroSalt32Atom_bytes, hs2_sz] at hb2
  rw [ctLabelAtom_bytes, hs3_sz] at hb3
  have h1 : ctx ⊢ ⌜(pl.atomAddr sckaLabelAtom.id).toNat + 33 ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix := by
    refine Entails.trans hb1 ?_; sep_cancel; omega
  have h2 : ctx ⊢ ⌜(pl.atomAddr zeroSalt32Atom.id).toNat + 32 ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) := by
    refine Entails.trans hb2 ?_; sep_cancel; omega
  have h3 : ctx ⊢ ⌜(pl.atomAddr ctLabelAtom.id).toNat + 35 ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel := by
    refine Entails.trans hb3 ?_; sep_cancel; omega
  have hdup : ctx ⊢ ctx ∗ ctx ∗ ctx ∗ ctx := by
    conv_lhs => rw [pers_dup ctx]
    exact sepConj_mono Entails.rfl
      (Entails.trans (Entails.of_eq (pers_dup ctx))
        (sepConj_mono Entails.rfl (Entails.of_eq (pers_dup ctx))))
  refine Entails.trans hdup ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono h1 (sepConj_mono h2 h3))) ?_
  sep_cancel

private theorem ptsTo_focus_slice (p : BitVec 64) (bs : List (BitVec 8)) (off len : Nat)
    (h : off + len ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64 := by omega) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take off) ∗ ptsTo (p + BitVec.ofNat 64 off) .full (readSlice bs off len) ∗
       ptsTo (p + BitVec.ofNat 64 (off + len)) .full (bs.drop (off + len))) := by
  have h1 : bs = bs.take off ++ (readSlice bs off len ++ bs.drop (off + len)) := by
    unfold readSlice; rw [show bs.drop (off + len) = (bs.drop off).drop len by rw [List.drop_drop], List.take_append_drop, List.take_append_drop]
  have ht : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hr : (readSlice bs off len).length = len := readSlice_length h
  have hd : (bs.drop (off + len)).length = bs.length - (off + len) := by simp
  conv_lhs => rw [h1]
  rw [ptsTo_append (by rw [ht, List.length_append, hr, hd]; omega), ht, ptsTo_append (by rw [hr, hd]; omega), hr, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsTo_join_15_8 (p : BitVec 64) (b15 : List (BitVec 8)) (w8 : BitVec 64) (h15 : b15.length = 15) :
    (ptsTo p .full b15 ∗ ptsToU64 (p + 15#64) .full w8) = ptsTo p .full (b15 ++ leBytes64 w8) := by
  change (ptsTo p .full b15 ∗ ptsTo (p + 15#64) .full (leBytes64 w8)) = _; rw [ptsTo_append (by simp [h15]), h15]

private theorem ptsTo_join_16_7 (p : BitVec 64) (b16 b7 : List (BitVec 8)) (h16 : b16.length = 16) (h7 : b7.length = 7) :
    (ptsTo p .full b16 ∗ ptsTo (p + 16#64) .full b7) = ptsTo p .full (b16 ++ b7) := by
  rw [ptsTo_append (by simp [h16, h7]), h16]

private theorem ptsTo_focus_u8 (p : BitVec 64) (bs : List (BitVec 8)) (off : Nat)
    (h : off + 1 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64 := by omega) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take off) ∗ ptsToU8 (p + BitVec.ofNat 64 off) .full (bs.getD off 0#8) ∗
       ptsTo (p + BitVec.ofNat 64 (off + 1)) .full (bs.drop (off + 1))) := by
  rw [ptsTo_focus_slice p bs off 1 h hlen]; congr 1; congr 1
  change ptsTo _ .full (readSlice bs off 1) = ptsTo _ .full [bs.getD off 0#8]; congr 1; unfold readSlice
  have hlt : off < bs.length := by omega
  have h1 : (bs.drop off).take 1 = [bs[off]] := by rw [List.drop_eq_getElem_cons hlt]; rfl
  rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl

private theorem ptsTo_16_zero_to_2x8 (p : BitVec 64) :
    ptsTo p .full (leBytes128 0#128) = (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 0#64) := by
  rw [show leBytes128 0#128 = leBytes64 0#64 ++ leBytes64 0#64 by decide, ptsTo_append (by decide), AtomSep.Pure.leBytes64_length]; rfl

private theorem ptsTo_32_to_2x16 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 32) :
    ptsTo p .full bs = (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full (bs.drop 16)) :=
  ptsTo_split_at p bs 16 (by omega) (by omega)

private theorem bv_trunc64_zext128 (x : BitVec 64) : (x.zeroExtend 128).truncate 64 = x := by bv_solve

private theorem reduceOr64_trunc8 (w : BitVec 64) :
    ((((w ||| (w >>> 32)) ||| ((w ||| (w >>> 32)) >>> 16)).truncate 32 |||
      (((w ||| (w >>> 32)) ||| ((w ||| (w >>> 32)) >>> 16)) >>> 8).truncate 32).zeroExtend 64).truncate 8 = reduceOr64 w :=
  reduceOr64_def_zext w

private theorem bv_acc_byte (a b : BitVec 8) (c : BitVec 64) :
    ((((b.zeroExtend 32 ^^^ a.zeroExtend 32) ||| c.truncate 32).zeroExtend 64).truncate 8) = c.truncate 8 ||| (a ^^^ b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_xor]
  by_cases hi : i < 8
  · simp only [hi, show i < 32 by omega, show i < 64 by omega, decide_true, Bool.true_and]
    cases c.getLsbD i <;> cases a.getLsbD i <;> cases b.getLsbD i <;> exact fun _ => rfl
  · simp [hi]

private theorem xorOrBytes_32_eq_simd (m c : List (BitVec 8)) (hm : m.length = 32) (hc : c.length = 32) :
    let v0 := word128OfBytesLE (c.take 16) 0 ^^^ word128OfBytesLE (m.take 16) 0
    let v1 := word128OfBytesLE (c.drop 16) 0 ^^^ word128OfBytesLE (m.drop 16) 0
    let v := v1 ||| v0
    reduceOr64 (v.truncate 64 ||| v.extractLsb' 64 64) = xorOrBytes m c 0#8 := by
  intro v0 v1 v
  have hw0 : reduceOr64 (v0.truncate 64 ||| v0.extractLsb' 64 64) = xorOrBytes (m.take 16) (c.take 16) 0#8 :=
    word128_xor_lo_hi (xs := m.take 16) (ys := c.take 16) (by simp [hm]) (by simp [hc])
  have hw1 : reduceOr64 (v1.truncate 64 ||| v1.extractLsb' 64 64) = xorOrBytes (m.drop 16) (c.drop 16) 0#8 :=
    word128_xor_lo_hi (xs := m.drop 16) (ys := c.drop 16) (by simp [hm]) (by simp [hc])
  have htr : v.truncate 64 = v1.truncate 64 ||| v0.truncate 64 := by dsimp only [v]; bv_solve
  have hex : v.extractLsb' 64 64 = v1.extractLsb' 64 64 ||| v0.extractLsb' 64 64 := by dsimp only [v]; bv_solve
  rw [htr, hex,
      show ((v1.truncate 64 ||| v0.truncate 64) ||| (v1.extractLsb' 64 64 ||| v0.extractLsb' 64 64)) =
        (v0.truncate 64 ||| v0.extractLsb' 64 64) ||| (v1.truncate 64 ||| v1.extractLsb' 64 64) by bv_solve,
      reduceOr64_or, hw0, hw1]
  conv_rhs => rw [(List.take_append_drop 16 m).symm, (List.take_append_drop 16 c).symm]
  rw [xorOrBytes_append 0#8 (by simp [hm, hc])]
  simpa using (xorOrBytes_acc_or (m.drop 16) (c.drop 16) (xorOrBytes (m.take 16) (c.take 16) 0#8) 0#8).symm

private theorem auth_unpack_48 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (auth : Authenticator) :
    AuthenticatorOwn block p .full auth ⊢
      ∃ₛ rkCap mkCap : Nat, ∃ₛ rkBuf mkBuf : BitVec 64,
        ⌜p.toNat + 48 ≤ 2 ^ 64 ∧ auth.rootKey.length ≤ rkCap ∧ rkCap < 2 ^ 63 ∧ rkBuf ≠ 0#64 ∧ rkBuf.toNat + rkCap ≤ 2 ^ 64 ∧
          auth.macKey.length ≤ mkCap ∧ mkCap < 2 ^ 63 ∧ mkBuf ≠ 0#64 ∧ mkBuf.toNat + mkCap ≤ 2 ^ 64⌝ ∗
        ptsTo p .full (authBsOf rkCap rkBuf auth.rootKey.length mkCap mkBuf auth.macKey.length) ∗
        (if rkCap = 0 then emp else ptsTo rkBuf .full auth.rootKey ∗ ptsToUninit (rkBuf + BitVec.ofNat 64 auth.rootKey.length) (rkCap - auth.rootKey.length) ∗ block rkBuf rkCap) ∗
        (if mkCap = 0 then emp else ptsTo mkBuf .full auth.macKey ∗ ptsToUninit (mkBuf + BitVec.ofNat 64 auth.macKey.length) (mkCap - auth.macKey.length) ∗ block mkBuf mkCap) := by
  unfold AuthenticatorOwn SpqrByteVecOwn
  apply pure_sepConj_elim_left; intro hp48
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro rkCap; rw [sepExists_sepConj_left]; apply sepExists_elim; intro rkBuf
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨_, hrk_le, hrk_63, hrk_ne, hrk_bnd⟩
  refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro mkCap; rw [sepExists_sepConj_left]; apply sepExists_elim; intro mkBuf
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨_, hmk_le, hmk_63, hmk_ne, hmk_bnd⟩
  refine Entails.trans ?_ (sepExists_intro _ rkCap); refine Entails.trans ?_ (sepExists_intro _ mkCap)
  refine Entails.trans ?_ (sepExists_intro _ rkBuf); refine Entails.trans ?_ (sepExists_intro _ mkBuf)
  apply pure_sepConj_intro_left ⟨hp48, hrk_le, hrk_63, hrk_ne, hrk_bnd, hmk_le, hmk_63, hmk_ne, hmk_bnd⟩
  have h48 : ptsTo p .full (authBsOf rkCap rkBuf auth.rootKey.length mkCap mkBuf auth.macKey.length) =
      (ptsToU64 p .full (BitVec.ofNat 64 rkCap) ∗ ptsToU64 (p + 8#64) .full rkBuf ∗
       ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 auth.rootKey.length) ∗
       ptsToU64 (p + 24#64) .full (BitVec.ofNat 64 mkCap) ∗ ptsToU64 (p + 32#64) .full mkBuf ∗
       ptsToU64 (p + 40#64) .full (BitVec.ofNat 64 auth.macKey.length)) := by
    dsimp only [authBsOf]; simp only [List.append_assoc]
    rw [ptsTo_append (by simp), AtomSep.Pure.leBytes64_length, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
        ptsTo_append (by simp), AtomSep.Pure.leBytes64_length, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
        ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; rfl
  rw [h48]; simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem auth_pack_48_if (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (auth : Authenticator) (rkCap mkCap : Nat) (rkBuf mkBuf : BitVec 64)
    (hp48 : p.toNat + 48 ≤ 2 ^ 64)
    (hrk_le : auth.rootKey.length ≤ rkCap) (hrk_63 : rkCap < 2 ^ 63) (hrk_ne : rkBuf ≠ 0#64) (hrk_bnd : rkBuf.toNat + rkCap ≤ 2 ^ 64)
    (hmk_le : auth.macKey.length ≤ mkCap) (hmk_63 : mkCap < 2 ^ 63) (hmk_ne : mkBuf ≠ 0#64) (hmk_bnd : mkBuf.toNat + mkCap ≤ 2 ^ 64) :
    (ptsTo p .full (authBsOf rkCap rkBuf auth.rootKey.length mkCap mkBuf auth.macKey.length) ∗
     (if rkCap = 0 then emp else ptsTo rkBuf .full auth.rootKey ∗ ptsToUninit (rkBuf + BitVec.ofNat 64 auth.rootKey.length) (rkCap - auth.rootKey.length) ∗ block rkBuf rkCap) ∗
     (if mkCap = 0 then emp else ptsTo mkBuf .full auth.macKey ∗ ptsToUninit (mkBuf + BitVec.ofNat 64 auth.macKey.length) (mkCap - auth.macKey.length) ∗ block mkBuf mkCap)) ⊢ AuthenticatorOwn block p .full auth := by
  have hsp : ptsTo p .full (authBsOf rkCap rkBuf auth.rootKey.length mkCap mkBuf auth.macKey.length) =
      (ptsToU64 p .full (BitVec.ofNat 64 rkCap) ∗ ptsToU64 (p + 8#64) .full rkBuf ∗
       ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 auth.rootKey.length) ∗
       ptsToU64 (p + 24#64) .full (BitVec.ofNat 64 mkCap) ∗ ptsToU64 (p + 32#64) .full mkBuf ∗
       ptsToU64 (p + 40#64) .full (BitVec.ofNat 64 auth.macKey.length)) := by
    dsimp only [authBsOf]; simp only [List.append_assoc]
    rw [ptsTo_append (by simp), AtomSep.Pure.leBytes64_length, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
        ptsTo_append (by simp), AtomSep.Pure.leBytes64_length, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
        ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; rfl
  rw [hsp]; unfold AuthenticatorOwn SpqrByteVecOwn; apply pure_sepConj_intro_left hp48
  have h1 : (ptsToU64 p .full (BitVec.ofNat 64 rkCap) ∗ ptsToU64 (p + 8#64) .full rkBuf ∗
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 auth.rootKey.length) ∗
      (if rkCap = 0 then emp else ptsTo rkBuf .full auth.rootKey ∗ ptsToUninit (rkBuf + BitVec.ofNat 64 auth.rootKey.length) (rkCap - auth.rootKey.length) ∗ block rkBuf rkCap)) ⊢ SpqrByteVecOwn block p .full auth.rootKey := by
    unfold SpqrByteVecOwn; refine Entails.trans ?_ (sepExists_intro _ rkCap); refine Entails.trans ?_ (sepExists_intro _ rkBuf)
    apply pure_sepConj_intro_left ⟨by omega, hrk_le, hrk_63, hrk_ne, hrk_bnd⟩; simp only [↓reduceIte]; exact Entails.rfl
  have h2 : (ptsToU64 (p + 24#64) .full (BitVec.ofNat 64 mkCap) ∗ ptsToU64 (p + 32#64) .full mkBuf ∗
      ptsToU64 (p + 40#64) .full (BitVec.ofNat 64 auth.macKey.length) ∗
      (if mkCap = 0 then emp else ptsTo mkBuf .full auth.macKey ∗ ptsToUninit (mkBuf + BitVec.ofNat 64 auth.macKey.length) (mkCap - auth.macKey.length) ∗ block mkBuf mkCap)) ⊢ SpqrByteVecOwn block (p + 24#64) .full auth.macKey := by
    unfold SpqrByteVecOwn; refine Entails.trans ?_ (sepExists_intro _ mkCap); refine Entails.trans ?_ (sepExists_intro _ mkBuf)
    apply pure_sepConj_intro_left ⟨add_ofNat_bound (ptr := p) (n1 := 24) (n2 := 24) hp48, hmk_le, hmk_63, hmk_ne, hmk_bnd⟩
    simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine Entails.trans ?_ (sepConj_mono h1 h2); sep_perm

private theorem auth_pack_48 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (auth : Authenticator) (rkCap mkCap : Nat) (rkBuf mkBuf : BitVec 64)
    (hp48 : p.toNat + 48 ≤ 2 ^ 64) (hrk_nz : rkCap ≠ 0)
    (hrk_le : auth.rootKey.length ≤ rkCap) (hrk_63 : rkCap < 2 ^ 63) (hrk_ne : rkBuf ≠ 0#64) (hrk_bnd : rkBuf.toNat + rkCap ≤ 2 ^ 64)
    (hmk_nz : mkCap ≠ 0) (hmk_le : auth.macKey.length ≤ mkCap) (hmk_63 : mkCap < 2 ^ 63) (hmk_ne : mkBuf ≠ 0#64) (hmk_bnd : mkBuf.toNat + mkCap ≤ 2 ^ 64) :
    (ptsTo p .full (authBsOf rkCap rkBuf auth.rootKey.length mkCap mkBuf auth.macKey.length) ∗
     ptsTo rkBuf .full auth.rootKey ∗ ptsToUninit (rkBuf + BitVec.ofNat 64 auth.rootKey.length) (rkCap - auth.rootKey.length) ∗ block rkBuf rkCap ∗
     ptsTo mkBuf .full auth.macKey ∗ ptsToUninit (mkBuf + BitVec.ofNat 64 auth.macKey.length) (mkCap - auth.macKey.length) ∗ block mkBuf mkCap) ⊢
      AuthenticatorOwn block p .full auth := by
  simpa only [hrk_nz, hmk_nz, ↓reduceIte, sepConj_assoc] using
    auth_pack_48_if block p auth rkCap mkCap rkBuf mkBuf hp48 hrk_le hrk_63 hrk_ne hrk_bnd hmk_le hmk_63 hmk_ne hmk_bnd

/-! ## 3. V5 External Callee Specs, `Arm64EnvCtx`, & `Arm64ProgLinked` -/

private def ekCt2EntrySym : SymId := 100

private def ekCt2SymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "memcpy"
  | 1 => pl.symAddr spqrPolyDecoderAddChunkSym
  | 2 => pl.symAddr spqrPolyDecoderDecodedMsgSym
  | 3 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 4 => pl.symAddr rustNoAllocShimSym
  | 5 => pl.symAddr rustAllocSym
  | 6 => pl.symAddr extMlKemDecapsSym
  | 7 => pl.atomAddr sckaLabelAtom.id
  | 8 => pl.atomAddr sliceConcatAtom.id
  | 9 => pl.symAddr rustAllocZeroedSym
  | 10 => pl.atomAddr zeroSalt32Atom.id
  | 11 => pl.atomAddr hkdfToSliceAtom.id
  | 12 => pl.symAddr spqrAuthUpdateSym
  | 13 => pl.atomAddr ctLabelAtom.id
  | 14 => pl.symAddr extLibcruxHmacSym
  | 15 => pl.symAddr rustDeallocSym
  | 16 => pl.atomAddr isNonZeroAtom.id
  | 17 => pl.atomAddr dropGlueSortedSet16Atom.id
  | 18 => pl.atomAddr { unit := "spqr", idx := 424 }
  | 19 => pl.symAddr "_RINvNtCs2kXltWtc1W_4core9panicking13assert_failedyyEB4_"
  | 20 => pl.atomAddr { unit := "spqr", idx := 425 }
  | 21 => pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core5slice5index16slice_index_fail"
  | 22 => pl.atomAddr { unit := "spqr", idx := 486 }
  | 23 => pl.atomAddr { unit := "spqr", idx := 392 }
  | 24 => pl.atomAddr { unit := "spqr", idx := 488 }
  | 25 => pl.symAddr "_RNvNtCs2kXltWtc1W_4core6result13unwrap_failed"
  | 26 => pl.atomAddr spqrDoReserveAtom.id
  | 27 => pl.atomAddr { unit := "spqr", idx := 487 }
  | 28 => pl.atomAddr { unit := "spqr", idx := 492 }
  | 29 => pl.symAddr "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check"
  | 30 => pl.atomAddr { unit := "spqr", idx := 423 }
  | 31 => pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflow"
  | 100 => pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id
  | _ => 0#64

private def ekCt2StackOf {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) : SymId → Nat
  | 1 => deps.addChunkSN
  | 2 => deps.decodedMsgSN
  | 5 => deps.allocSN
  | 6 => deps.decapsSN
  | 8 => Nat.max deps.concat2SN deps.concat3SN
  | 9 => deps.allocZeroedSN
  | 11 => deps.hkdfSN
  | 12 => deps.authUpdateSN
  | 14 => deps.hmacSN
  | 15 => deps.deallocSN
  | 16 => 16
  | 17 => deps.dropSortedSet16SN
  | 26 => 112 + deps.reallocSN
  | 100 => ekSentCt1StackNeed deps
  | _ => 0

private def memcpyV4Spec (srcBs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 1
    (fun xs => match xs with
      | [dst, src, len] =>
          ⌜srcBs.length = len.toNat ∧ dst.toNat + len.toNat ≤ 2 ^ 64 ∧ src.toNat + len.toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit dst len.toNat ∗ ptsTo src .full srcBs
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst, src, _], [rv] => ptsTo dst .full srcBs ∗ ptsTo src .full srcBs ∗ ⌜rv = dst⌝
      | _, _ => ⌜False⌝)

private def polyAddChunkV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac) (dec dec' : PolyDecoder) (chunk : Chunk)
    (pa sa physNeed slotsNeed : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 2 0
    (fun xs => match xs with
      | [x0, x1] =>
          ⌜x0 = selfPtr ∧ x1 = chunkPtr ∧
            dec.addChunk chunk = .ok dec' ∧ PolyDecoderWf dec ∧
            selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x190 ≤ 2 ^ 64 ∧
            chunkPtr.toNat + 34 ≤ 2 ^ 64 ∧
            physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
          PolyDecoderOwn block selfPtr .full dec ∗
          ChunkOwn chunkPtr dqChunk chunk ∗
          heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜pa - physNeed ≤ physAfter ∧ sa - slotsNeed ≤ slotsAfter ∧
          PolyDecoderWf dec' ∧ dec'.ptsNeeded = dec.ptsNeeded⌝ ∗
        PolyDecoderOwn block selfPtr .full dec' ∗
        ChunkOwn chunkPtr dqChunk chunk ∗
        heap physAfter slotsAfter)

private def polyDecodedMsgV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (dqDec : Dfrac) (dec : PolyDecoder) (optMsg : Option (List (BitVec 8)))
    (pa sa physNeed slotsNeed : Nat) : V4CallSpec SepProp :=
  mkV4SretSpec 3 1
    (fun sret xs => match xs with
      | [x0] =>
          ⌜x0 = selfPtr ∧ sret = sretPtr ∧
            dec.decodedMessage = .ok optMsg ∧ DecoderRecvWf dec ∧
            selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x190 ≤ 2 ^ 64 ∧
            sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
            physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
          ptsToUninit sretPtr 24 ∗
          PolyDecoderOwn block selfPtr dqDec dec ∗
          heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜pa - physNeed ≤ physAfter ∧ sa - slotsNeed ≤ slotsAfter⌝ ∗
        SpqrOptByteVecOwn block sretPtr .full optMsg ∗
        PolyDecoderOwn block selfPtr dqDec dec ∗
        heap physAfter slotsAfter)

private def shimV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 5 0 0 (fun _ => emp) (fun _ _ => emp)

private def rdlAllocV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 6 2 1
    (fun xs => match xs with
      | [sz, al] =>
          ⌜1 ≤ sz.toNat ∧ sz.toNat ≤ MAX_MALLOC_REQ ∧ al.toNat ≤ 16 ∧ al.toNat ≤ sz.toNat ∧
            mallocPhysCost sz.toNat ≤ pa ∧ mallocSlotsCost sz.toNat ≤ sa⌝ ∗
          heap pa sa
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [sz, _], [rv] =>
          ⌜rv ≠ 0#64 ∧ rv.toNat % 16 = 0 ∧ rv.toNat + sz.toNat ≤ USER_VA_LIMIT ∧ rv.toNat + sz.toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit rv sz.toNat ∗ block rv sz.toNat ∗
          heap (pa - mallocPhysCost sz.toNat) (sa - mallocSlotsCost sz.toNat)
      | _, _ => ⌜False⌝)

private def rdlAllocZeroedV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 6 2 1
    (fun xs => match xs with
      | [sz, al] =>
          ⌜1 ≤ sz.toNat ∧ sz.toNat ≤ CALLOC_ALLZEROP_ZERO_MAX ∧ al.toNat ≤ 16 ∧ al.toNat ≤ sz.toNat ∧
            mallocPhysCost sz.toNat ≤ pa ∧ mallocSlotsCost sz.toNat ≤ sa⌝ ∗
          heap pa sa
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [sz, _], [rv] =>
          ⌜rv ≠ 0#64 ∧ rv.toNat % 16 = 0 ∧ rv.toNat + sz.toNat ≤ USER_VA_LIMIT ∧ rv.toNat + sz.toNat ≤ 2 ^ 64⌝ ∗
          ptsTo rv .full (List.replicate sz.toNat 0#8) ∗ block rv sz.toNat ∗
          heap (pa - mallocPhysCost sz.toNat) (sa - mallocSlotsCost sz.toNat)
      | _, _ => ⌜False⌝)

private def mlKemDecapsV4Spec (K : MlKem) (dkPtr ct1Ptr ct2Ptr sretPtr : BitVec 64)
    (dkVec : List.Vector (BitVec 8) 2400) (ct1Vec : List.Vector (BitVec 8) 960)
    (ct2Vec : List.Vector (BitVec 8) 128) : V4CallSpec SepProp :=
  mkV4SretSpec 7 3
    (fun sret xs => match xs with
      | [x0, x1, x2] =>
          ⌜x0 = dkPtr ∧ x1 = ct1Ptr ∧ x2 = ct2Ptr ∧ sret = sretPtr ∧
            dkPtr.toNat + 2400 ≤ 2 ^ 64 ∧ ct1Ptr.toNat + 960 ≤ 2 ^ 64 ∧
            ct2Ptr.toNat + 128 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
          ptsTo dkPtr .full dkVec.toList ∗
          ptsTo ct1Ptr .full ct1Vec.toList ∗
          ptsTo ct2Ptr .full ct2Vec.toList ∗
          ptsToUninit sretPtr 32
      | _ => ⌜False⌝)
    (fun _ _ =>
      ptsTo dkPtr .full dkVec.toList ∗
      ptsTo ct1Ptr .full ct1Vec.toList ∗
      ptsTo ct2Ptr .full ct2Vec.toList ∗
      ptsTo sretPtr .full (K.decaps dkVec ct1Vec ct2Vec).toList)

private def sliceConcat2V4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sret slicesPtr p0 p1 : BitVec 64) (s0 s1 : List (BitVec 8)) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 1
    (fun xs => match xs with
      | [x0, x1, x2] =>
          ⌜x0 = sret ∧ x1 = slicesPtr ∧ x2 = 2#64 ∧
            sret.toNat + 24 ≤ 2 ^ 64 ∧ slicesPtr.toNat + 32 ≤ 2 ^ 64 ∧
            p0.toNat + s0.length ≤ 2 ^ 64 ∧ p1.toNat + s1.length ≤ 2 ^ 64 ∧
            s0.length + s1.length ≤ MAX_MALLOC_REQ ∧
            optAllocPhysCost (s0.length + s1.length) ≤ pa ∧ optAllocSlotsCost (s0.length + s1.length) ≤ sa⌝ ∗
          ptsToUninit sret 24 ∗
          ptsToU64 slicesPtr .full p0 ∗
          ptsToU64 (slicesPtr + 8#64) .full (BitVec.ofNat 64 s0.length) ∗
          ptsToU64 (slicesPtr + 16#64) .full p1 ∗
          ptsToU64 (slicesPtr + 24#64) .full (BitVec.ofNat 64 s1.length) ∗
          ptsTo p0 .discarded s0 ∗ ptsTo p1 .full s1 ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ =>
      SpqrByteVecOwn block sret .full (s0 ++ s1) ∗
      ptsToU64 slicesPtr .full p0 ∗
      ptsToU64 (slicesPtr + 8#64) .full (BitVec.ofNat 64 s0.length) ∗
      ptsToU64 (slicesPtr + 16#64) .full p1 ∗
      ptsToU64 (slicesPtr + 24#64) .full (BitVec.ofNat 64 s1.length) ∗
      ptsTo p0 .discarded s0 ∗ ptsTo p1 .full s1 ∗
      heap (pa - optAllocPhysCost (s0.length + s1.length)) (sa - optAllocSlotsCost (s0.length + s1.length)))

private def sliceConcat3V4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sret slicesPtr p0 p1 p2 : BitVec 64) (s0 s1 s2 : List (BitVec 8)) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 1
    (fun xs => match xs with
      | [x0, x1, x2] =>
          ⌜x0 = sret ∧ x1 = slicesPtr ∧ x2 = 3#64 ∧
            sret.toNat + 24 ≤ 2 ^ 64 ∧ slicesPtr.toNat + 48 ≤ 2 ^ 64 ∧
            p0.toNat + s0.length ≤ 2 ^ 64 ∧ p1.toNat + s1.length ≤ 2 ^ 64 ∧
            p2.toNat + s2.length ≤ 2 ^ 64 ∧
            s0.length + s1.length + s2.length ≤ MAX_MALLOC_REQ ∧
            optAllocPhysCost (s0.length + s1.length + s2.length) ≤ pa ∧
            optAllocSlotsCost (s0.length + s1.length + s2.length) ≤ sa⌝ ∗
          ptsToUninit sret 24 ∗
          ptsToU64 slicesPtr .full p0 ∗
          ptsToU64 (slicesPtr + 8#64) .full (BitVec.ofNat 64 s0.length) ∗
          ptsToU64 (slicesPtr + 16#64) .full p1 ∗
          ptsToU64 (slicesPtr + 24#64) .full (BitVec.ofNat 64 s1.length) ∗
          ptsToU64 (slicesPtr + 32#64) .full p2 ∗
          ptsToU64 (slicesPtr + 40#64) .full (BitVec.ofNat 64 s2.length) ∗
          ptsTo p0 .discarded s0 ∗ ptsTo p1 .full s1 ∗ ptsTo p2 .full s2 ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ =>
      SpqrByteVecOwn block sret .full (s0 ++ s1 ++ s2) ∗
      ptsToU64 slicesPtr .full p0 ∗
      ptsToU64 (slicesPtr + 8#64) .full (BitVec.ofNat 64 s0.length) ∗
      ptsToU64 (slicesPtr + 16#64) .full p1 ∗
      ptsToU64 (slicesPtr + 24#64) .full (BitVec.ofNat 64 s1.length) ∗
      ptsToU64 (slicesPtr + 32#64) .full p2 ∗
      ptsToU64 (slicesPtr + 40#64) .full (BitVec.ofNat 64 s2.length) ∗
      ptsTo p0 .discarded s0 ∗ ptsTo p1 .full s1 ∗ ptsTo p2 .full s2 ∗
      heap (pa - optAllocPhysCost (s0.length + s1.length + s2.length))
        (sa - optAllocSlotsCost (s0.length + s1.length + s2.length)))

private def hkdfToSliceV4Spec (F : ShaCompress) (shaInv : SepProp)
    (saltPtr ikmPtr infoPtr okmPtr : BitVec 64)
    (salt ikm info : List (BitVec 8)) (okmLen : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 8 8 1
    (fun xs => match xs with
      | [x0, x1, x2, x3, x4, x5, x6, x7] =>
          ⌜x0 = saltPtr ∧ x1 = BitVec.ofNat 64 salt.length ∧
            x2 = ikmPtr ∧ x3 = BitVec.ofNat 64 ikm.length ∧
            x4 = infoPtr ∧ x5 = BitVec.ofNat 64 info.length ∧
            x6 = okmPtr ∧ x7 = BitVec.ofNat 64 okmLen ∧
            salt.length < 2 ^ 61 ∧ ikm.length < 2 ^ 61 ∧ info.length < 2 ^ 61 ∧
            okmLen ≤ CryptoVerification.LibsignalSpqrV1.hkdfMaxOkmLen ∧
            saltPtr.toNat + salt.length ≤ 2 ^ 64 ∧ ikmPtr.toNat + ikm.length ≤ 2 ^ 64 ∧
            infoPtr.toNat + info.length ≤ 2 ^ 64 ∧ okmPtr.toNat + okmLen ≤ 2 ^ 64⌝ ∗
          shaInv ∗
          ptsTo saltPtr .discarded salt ∗
          ptsTo ikmPtr .full ikm ∗
          ptsTo infoPtr .full info ∗
          ptsToUninit okmPtr okmLen
      | _ => ⌜False⌝)
    (fun _ _ =>
      shaInv ∗
      ptsTo saltPtr .discarded salt ∗
      ptsTo ikmPtr .full ikm ∗
      ptsTo infoPtr .full info ∗
      ptsTo okmPtr .full (hkdfToSliceUnchecked F salt ikm info okmLen))

private def authUpdateV4Spec (F : ShaCompress) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr kPtr : BitVec 64) (auth : Authenticator) (ep : Epoch) (k : List (BitVec 8))
    (pa sa physNeed slotsNeed : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 9 4 0
    (fun xs => match xs with
      | [x0, x1, x2, x3] =>
          ⌜x0 = selfPtr ∧ x1 = ep ∧ x2 = kPtr ∧ x3 = BitVec.ofNat 64 k.length ∧
            selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
            kPtr.toNat + k.length ≤ 2 ^ 64 ∧
            auth.rootKey.length + k.length ≤ MAX_MALLOC_REQ ∧
            physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
          AuthenticatorOwn block selfPtr .full auth ∗
          ptsTo kPtr .full k ∗
          heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜pa - physNeed ≤ physAfter ∧ sa - slotsNeed ≤ slotsAfter⌝ ∗
        AuthenticatorOwn block selfPtr .full (auth.update F ep k) ∗
        ptsTo kPtr .full k ∗
        heap physAfter slotsAfter)

private def hmacV4Spec (F : ShaCompress) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr keyPtr dataPtr : BitVec 64) (key data : List (BitVec 8))
    (pa sa physNeed slotsNeed : Nat) : V4CallSpec SepProp :=
  mkV4SretSpec 10 7
    (fun sret xs => match xs with
      | [x0, x1, x2, x3, x4, x5, x6] =>
          ⌜x0.truncate 8 = 0#8 ∧
            x1 = keyPtr ∧ x2 = BitVec.ofNat 64 key.length ∧
            x3 = dataPtr ∧ x4 = BitVec.ofNat 64 data.length ∧
            x5.truncate 8 = 1#8 ∧ x6 = 32#64 ∧ sret = sretPtr ∧
            key.length < 2 ^ 32 ∧ data.length < 2 ^ 32 ∧
            keyPtr.toNat + key.length ≤ 2 ^ 64 ∧ dataPtr.toNat + data.length ≤ 2 ^ 64 ∧
            sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
            physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
          ptsToUninit sretPtr 24 ∗
          ptsTo keyPtr .full key ∗
          ptsTo dataPtr .full data ∗
          heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜pa - physNeed ≤ physAfter ∧ sa - slotsNeed ≤ slotsAfter⌝ ∗
        SpqrByteVecOwn block sretPtr .full ((hmacWith F key data).take 32) ∗
        ptsTo keyPtr .full key ∗
        ptsTo dataPtr .full data ∗
        heap physAfter slotsAfter)

private def freeV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 11 3 0
    (fun xs => match xs with
      | [x0, _, _] =>
          ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ => heap pa sa)

private def isNonZeroV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 12 1 1
    (fun _ => emp)
    (fun xs rs => match xs, rs with
      | [x0], [rv] => ⌜rv = (isNonZero (x0.truncate 8)).zeroExtend 64⌝
      | _, _ => ⌜False⌝)

private def dropSortedSet16V4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sets : List CryptoVerification.LibsignalSpqrV1.SortedSetPt) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 13 1 0
    (fun xs => match xs with
      | [x0] =>
          ⌜x0 = ptr ∧ ptr.toNat + 0x180 ≤ 2 ^ 64⌝ ∗
          SortedSetSliceOwn block ptr .full sets ∗
          heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ =>
      ∃ₛ physAfter : Nat,
        ⌜pa ≤ physAfter⌝ ∗ ptsToUninit ptr 0x180 ∗ heap physAfter sa)

private def doReserveGrowV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 14 5 0
    (fun xs => match xs with
      | [x0, x1, x2, x3, x4] =>
          ⌜x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ x3 = 1#64 ∧ x4 = 1#64 ∧
            1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧
            1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldCap ∧
            rawVecGrowCapGen 1 oldCap (x1.toNat + x2.toNat) ≤ MAX_MALLOC_REQ ∧
            reallocPhysCost (rawVecGrowCapGen 1 oldCap (x1.toNat + x2.toNat)) ≤ pa ∧
            reallocSlotsCost (rawVecGrowCapGen 1 oldCap (x1.toNat + x2.toNat)) ≤ sa⌝ ∗
          ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
          ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
          ptsTo oldPtr .full bs ∗
          ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
          block oldPtr oldCap ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun xs _ => match xs with
      | [_, x1, x2, _, _] =>
          ∃ₛ newPtr : BitVec 64,
            ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
              newPtr.toNat + rawVecGrowCapGen 1 oldCap (x1.toNat + x2.toNat) ≤ USER_VA_LIMIT ∧
              newPtr.toNat + rawVecGrowCapGen 1 oldCap (x1.toNat + x2.toNat) ≤ 2 ^ 64⌝ ∗
            ptsToU64 selfPtr .full (BitVec.ofNat 64 (rawVecGrowCapGen 1 oldCap (x1.toNat + x2.toNat))) ∗
            ptsToU64 (selfPtr + 8#64) .full newPtr ∗
            ptsTo newPtr .full bs ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length)
              (rawVecGrowCapGen 1 oldCap (x1.toNat + x2.toNat) - bs.length) ∗
            block newPtr (rawVecGrowCapGen 1 oldCap (x1.toNat + x2.toNat)) ∗
            heap (pa - reallocPhysCost (rawVecGrowCapGen 1 oldCap (x1.toNat + x2.toNat)) + freePhysRefund oldCap)
              (sa - reallocSlotsCost (rawVecGrowCapGen 1 oldCap (x1.toNat + x2.toNat)))
      | _ => ⌜False⌝)

private def ekCt2Ext {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) : Arm64EnvCtx where
  symAddr := ekCt2SymAddr pl
  callConvs := spqrRecvCt2Chunk_ccTable
  calls := fun sym ccId sp =>
    match sym, ccId with
    | 0, 1 => ∃ srcBs, sp = memcpyV4Spec srcBs
    | 1, 2 => ∃ selfP chkP dq dec dec' chk pa' sa',
        sp = polyAddChunkV4Spec m.Heap m.Block selfP chkP dq dec dec' chk pa' sa'
          deps.addChunkPhysNeed deps.addChunkSlotsNeed
    | 2, 3 => ∃ selfP sretP dq dec opt pa' sa',
        sp = polyDecodedMsgV4Spec m.Heap m.Block selfP sretP dq dec opt pa' sa'
          (deps.decodedMsgPhysNeed dec.ptsNeeded) (deps.decodedMsgSlotsNeed dec.ptsNeeded)
    | 4, 5 => sp = shimV4Spec
    | 5, 6 => ∃ pa' sa', sp = rdlAllocV4Spec m.Heap m.Block pa' sa'
    | 6, 7 => ∃ dkP ct1P ct2P sretP dkV ct1V ct2V,
        sp = mlKemDecapsV4Spec K dkP ct1P ct2P sretP dkV ct1V ct2V
    | 8, 1 =>
        (∃ sret slicesP p0 p1 s0 s1 pa' sa',
          sp = sliceConcat2V4Spec m.Heap m.Block sret slicesP p0 p1 s0 s1 pa' sa') ∨
        (∃ sret slicesP p0 p1 p2 s0 s1 s2 pa' sa',
          sp = sliceConcat3V4Spec m.Heap m.Block sret slicesP p0 p1 p2 s0 s1 s2 pa' sa')
    | 9, 6 => ∃ pa' sa', sp = rdlAllocZeroedV4Spec m.Heap m.Block pa' sa'
    | 11, 8 => ∃ pa' sa' saltP ikmP infoP okmP salt ikm info okmLen,
        sp = hkdfToSliceV4Spec F (m.Heap pa' sa') saltP ikmP infoP okmP salt ikm info okmLen
    | 12, 9 => ∃ selfP kP auth ep k pa' sa', k.length ≤ 32 ∧
        sp = authUpdateV4Spec F m.Heap m.Block selfP kP auth ep k pa' sa'
          (deps.authUpdatePhysNeed auth) (deps.authUpdateSlotsNeed auth)
    | 14, 10 => ∃ sretP keyP dataP key data pa' sa',
        sp = hmacV4Spec F m.Heap m.Block sretP keyP dataP key data pa' sa'
          deps.hmacPhysNeed deps.hmacSlotsNeed
    | 15, 11 => ∃ ptr req pa' sa', sp = freeV4Spec m.Heap m.Block ptr req pa' sa'
    | 16, 12 => sp = isNonZeroV4Spec
    | 17, 13 => ∃ ptr sets pa' sa', sets.length = 16 ∧
        sp = dropSortedSet16V4Spec m.Heap m.Block ptr sets pa' sa'
    | 26, 14 => ∃ selfP oldP oldCap bs pa' sa',
        sp = doReserveGrowV4Spec m.Heap m.Block selfP oldP oldCap bs pa' sa'
    | _, _ => False
  callsInd := fun _ _ _ => False

private theorem ekCt2ExtSound {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m) :
    Arm64ExtSound onExit ctx (ekCt2Ext deps) (ekCt2StackOf deps) .sysv := by
  intro sym ccId cc sig sp hCall hLk hSig
  match sym, ccId with
  | 0, 1 =>
    rcases hCall with ⟨srcBs, rfl⟩
    rw [show (ekCt2Ext deps).callConvs.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) from rfl] at hLk
    cases hLk
    have hs : AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv = sig := by simpa [ekCt2StackOf] using hSig
    subst hs
    exact FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (deps.memcpy_ok .full srcBs)
  | 1, 2 =>
    rcases hCall with ⟨selfP, chkP, dq, dec, dec', chk, pa', sa', rfl⟩
    rw [show (ekCt2Ext deps).callConvs.lookup 2 = some (aapcs64CallConv 2 0 0 0 false) from rfl] at hLk
    cases hLk
    have hs : AtomSep.ABI.V2.CallSig.c 2 0 deps.addChunkSN .sysv = sig := by simpa [ekCt2StackOf] using hSig
    subst hs
    exact FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (deps.poly_add_chunk_ok selfP chkP dq dec dec' chk pa' sa')
  | 2, 3 =>
    rcases hCall with ⟨selfP, sretP, dq, dec, opt, pa', sa', rfl⟩
    rw [show (ekCt2Ext deps).callConvs.lookup 3 = some (aapcs64Sret 1) from rfl] at hLk
    cases hLk
    have hs : ProofLib.Arm64.V4.aapcs64SretCallSig 1 deps.decodedMsgSN .sysv = sig := by simpa [ekCt2StackOf] using hSig
    subst hs
    exact FnSpecAt.ofAbiCallOk_sret (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (deps.poly_decoded_msg_ok selfP sretP dq dec opt pa' sa')
  | 4, 5 =>
    subst hCall
    rw [show (ekCt2Ext deps).callConvs.lookup 5 = some (aapcs64CallConv 0 0 0 0 false) from rfl] at hLk
    cases hLk
    have hs : AtomSep.ABI.V2.CallSig.c 0 0 0 .sysv = sig := by simpa [ekCt2StackOf] using hSig
    subst hs
    exact FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) deps.shim_ok
  | 5, 6 =>
    rcases hCall with ⟨pa', sa', rfl⟩
    rw [show (ekCt2Ext deps).callConvs.lookup 6 = some (aapcs64CallConv 2 1 0 0 false) from rfl] at hLk
    cases hLk
    have hs : AtomSep.ABI.V2.CallSig.c 2 1 deps.allocSN .sysv = sig := by simpa [ekCt2StackOf] using hSig
    subst hs
    exact FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (deps.alloc_ok pa' sa')
  | 6, 7 =>
    rcases hCall with ⟨dkP, ct1P, ct2P, sretP, dkV, ct1V, ct2V, rfl⟩
    rw [show (ekCt2Ext deps).callConvs.lookup 7 = some (aapcs64Sret 3) from rfl] at hLk
    cases hLk
    have hs : ProofLib.Arm64.V4.aapcs64SretCallSig 3 deps.decapsSN .sysv = sig := by simpa [ekCt2StackOf] using hSig
    subst hs
    exact FnSpecAt.ofAbiCallOk_sret (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (deps.decaps_ok dkP ct1P ct2P sretP .full .full .full dkV ct1V ct2V)
  | 8, 1 =>
    rw [show (ekCt2Ext deps).callConvs.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) from rfl] at hLk
    cases hLk
    have hs : AtomSep.ABI.V2.CallSig.c 3 1 (Nat.max deps.concat2SN deps.concat3SN) .sysv = sig := by
      simpa [ekCt2StackOf] using hSig
    subst hs
    rcases hCall with ⟨sret, slicesP, p0, p1, s0, s1, pa', sa', rfl⟩ |
      ⟨sret, slicesP, p0, p1, p2, s0, s1, s2, pa', sa', rfl⟩
    · exact FnSpecAt.ofAbiCallOk (Nat.le_max_left _ _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (deps.slice_concat2_ok sret slicesP p0 p1 .full .discarded .full s0 s1 pa' sa')
    · exact FnSpecAt.ofAbiCallOk (Nat.le_max_right _ _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (deps.slice_concat3_ok sret slicesP p0 p1 p2 .full .discarded .full .full s0 s1 s2 pa' sa')
  | 9, 6 =>
    rcases hCall with ⟨pa', sa', rfl⟩
    rw [show (ekCt2Ext deps).callConvs.lookup 6 = some (aapcs64CallConv 2 1 0 0 false) from rfl] at hLk
    cases hLk
    have hs : AtomSep.ABI.V2.CallSig.c 2 1 deps.allocZeroedSN .sysv = sig := by simpa [ekCt2StackOf] using hSig
    subst hs
    exact FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (deps.alloc_zeroed_ok pa' sa')
  | 11, 8 =>
    rcases hCall with ⟨pa', sa', saltP, ikmP, infoP, okmP, salt, ikm, info, okmLen, rfl⟩
    rw [show (ekCt2Ext deps).callConvs.lookup 8 = some (aapcs64CallConv 8 1 0 0 false) from rfl] at hLk
    cases hLk
    have hs : AtomSep.ABI.V2.CallSig.c 8 1 deps.hkdfSN .sysv = sig := by simpa [ekCt2StackOf] using hSig
    subst hs
    exact FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (deps.hkdf_to_slice_ok pa' sa' saltP ikmP infoP okmP .discarded .full .full salt ikm info okmLen)
  | 12, 9 =>
    rcases hCall with ⟨selfP, kP, auth, ep, k, pa', sa', hk32, rfl⟩
    rw [show (ekCt2Ext deps).callConvs.lookup 9 = some (aapcs64CallConv 4 0 0 0 false) from rfl] at hLk
    cases hLk
    have hs : AtomSep.ABI.V2.CallSig.c 4 0 deps.authUpdateSN .sysv = sig := by simpa [ekCt2StackOf] using hSig
    subst hs
    exact FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (deps.auth_update_ok selfP kP .full auth ep k pa' sa' hk32)
  | 14, 10 =>
    rcases hCall with ⟨sretP, keyP, dataP, key, data, pa', sa', rfl⟩
    rw [show (ekCt2Ext deps).callConvs.lookup 10 = some (aapcs64Sret 7) from rfl] at hLk
    cases hLk
    have hs : ProofLib.Arm64.V4.aapcs64SretCallSig 7 deps.hmacSN .sysv = sig := by simpa [ekCt2StackOf] using hSig
    subst hs
    exact FnSpecAt.ofAbiCallOk_sret (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (deps.hmac_ok sretP keyP dataP .full .full key data pa' sa')
  | 15, 11 =>
    rcases hCall with ⟨ptr, req, pa', sa', rfl⟩
    rw [show (ekCt2Ext deps).callConvs.lookup 11 = some (aapcs64CallConv 3 0 0 0 false) from rfl] at hLk
    cases hLk
    have hs : AtomSep.ABI.V2.CallSig.c 3 0 deps.deallocSN .sysv = sig := by simpa [ekCt2StackOf] using hSig
    subst hs
    exact FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (deps.dealloc_no_refund_ok ptr req pa' sa')
  | 16, 12 =>
    subst hCall
    rw [show (ekCt2Ext deps).callConvs.lookup 12 = some (aapcs64CallConv 1 1 0 0 false) from rfl] at hLk
    cases hLk
    have hs : AtomSep.ABI.V2.CallSig.c 1 1 16 .sysv = sig := by simpa [ekCt2StackOf] using hSig
    subst hs
    exact FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) deps.is_non_zero_ok
  | 17, 13 =>
    rcases hCall with ⟨ptr, sets, pa', sa', h16, rfl⟩
    rw [show (ekCt2Ext deps).callConvs.lookup 13 = some (aapcs64CallConv 1 0 0 0 false) from rfl] at hLk
    cases hLk
    have hs : AtomSep.ABI.V2.CallSig.c 1 0 deps.dropSortedSet16SN .sysv = sig := by simpa [ekCt2StackOf] using hSig
    subst hs
    exact FnSpecAt.ofAbiCallOk (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (deps.drop_sorted_set16_ok ptr sets pa' sa' h16)
  | 26, 14 =>
    rcases hCall with ⟨selfP, oldP, oldCap, bs, pa', sa', rfl⟩
    rw [show (ekCt2Ext deps).callConvs.lookup 14 = some (aapcs64CallConv 5 0 0 0 false) from rfl] at hLk
    cases hLk
    have hs : AtomSep.ABI.V2.CallSig.c 5 0 (112 + deps.reallocSN) .sysv = sig := by simpa [ekCt2StackOf] using hSig
    subst hs
    exact FnSpecAt.ofAbiCallOk (Nat.le_refl _)
      (fun rb => by dsimp only [doReserveGrowSpec, ProofLib.Arm64.V5.aapcs64GprVals]; simp only [Nat.one_mul]; exact Entails.rfl)
      (fun rb _ => by dsimp only [doReserveGrowSpec, ProofLib.Arm64.V5.aapcs64GprVals]; simp only [Nat.one_mul]; exact Entails.rfl)
      (deps.do_reserve_grow_ok hpl hctx selfP oldP 1 1 oldCap bs pa' sa')
  | 0, 0 | 0, _ + 2 | 1, 0 | 1, 1 | 1, _ + 3 | 2, 0 | 2, 1 | 2, 2 | 2, _ + 4
  | 3, _ | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, _ + 6
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 | 5, _ + 7
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 6 | 6, _ + 8
  | 7, _ | 8, 0 | 8, _ + 2
  | 9, 0 | 9, 1 | 9, 2 | 9, 3 | 9, 4 | 9, 5 | 9, _ + 7
  | 10, _ | 11, 0 | 11, 1 | 11, 2 | 11, 3 | 11, 4 | 11, 5 | 11, 6 | 11, 7 | 11, _ + 9
  | 12, 0 | 12, 1 | 12, 2 | 12, 3 | 12, 4 | 12, 5 | 12, 6 | 12, 7 | 12, 8 | 12, _ + 10
  | 13, _ | 14, 0 | 14, 1 | 14, 2 | 14, 3 | 14, 4 | 14, 5 | 14, 6 | 14, 7 | 14, 8 | 14, 9 | 14, _ + 11
  | 15, 0 | 15, 1 | 15, 2 | 15, 3 | 15, 4 | 15, 5 | 15, 6 | 15, 7 | 15, 8 | 15, 9 | 15, 10 | 15, _ + 12
  | 16, 0 | 16, 1 | 16, 2 | 16, 3 | 16, 4 | 16, 5 | 16, 6 | 16, 7 | 16, 8 | 16, 9 | 16, 10 | 16, 11 | 16, _ + 13
  | 17, 0 | 17, 1 | 17, 2 | 17, 3 | 17, 4 | 17, 5 | 17, 6 | 17, 7 | 17, 8 | 17, 9 | 17, 10 | 17, 11 | 17, 12 | 17, _ + 14
  | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _
  | 26, 0 | 26, 1 | 26, 2 | 26, 3 | 26, 4 | 26, 5 | 26, 6 | 26, 7 | 26, 8 | 26, 9 | 26, 10 | 26, 11 | 26, 12 | 26, 13 | 26, _ + 15
  | _ + 27, _ => cases hCall

private def ekCt2Prog : MidProg :=
  MidProg.add MidProg.empty ekCt2EntrySym
    { fn := spqrRecvCt2Chunk_l2
      cc := 0
      abPred := FrameChunksAbLayout spqrRecvCt2Chunk_hints.frameSize spqrRecvCt2Chunk_hints.chunks }

private theorem ekCt2_noVeneers {pl : LinkPlacement} (hpl : SpqrRecvPlacement pl) :
    ∀ r ∈ ekSentCt1RecvRecvCt2ChunkAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      pl.veneerAt ekSentCt1RecvRecvCt2ChunkAtom.id r.offset = none := by
  intro r hr hk
  have hall : (ekSentCt1RecvRecvCt2ChunkAtom.relocs.all fun x =>
      !(x.kind == .call26 || x.kind == .jump26) ||
      decide (x.offset ∈ [0x50, 0x5c, 0x68, 0x94, 0xa8, 0xd8, 0xec, 0xfc, 0x110, 0x114, 0x120, 0x194,
           0x1dc, 0x1e0, 0x1ec, 0x238, 0x240, 0x24c, 0x280, 0x294, 0x31c, 0x344, 0x358,
           0x394, 0x3a0, 0x3b0, 0x4c4, 0x4dc, 0x4f8, 0x50c, 0x51c, 0x534, 0x548, 0x55c,
           0x570, 0x584, 0x594, 0x5d4, 0x5dc, 0x60c, 0x618, 0x65c, 0x670, 0x680, 0x698,
           0x6ac, 0x6c0, 0x6d0, 0x838, 0x84c, 0x870, 0x888, 0x8a4, 0x8c8, 0x8d8, 0x8e4])) = true := by
    decide +kernel
  have hr' := List.all_eq_true.mp hall r hr
  have hck : (r.kind == .call26 || r.kind == .jump26) = true := by rcases hk with h | h <;> simp [h]
  simp only [hck, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hr'
  exact hpl.ven_ek_sent_ct1 r.offset hr'

private theorem ekCt2Linked {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m) :
    Arm64ProgLinked onExit ctx ekCt2Prog (ekCt2Ext deps) (ekCt2StackOf deps) .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded ekSentCt1RecvRecvCt2ChunkAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_relocs (ekCt2_noVeneers hpl))
  let mcs := Nat.max 16 (Nat.max deps.addChunkSN (Nat.max deps.decodedMsgSN (ekSentCt1MidSN deps)))
  refine (arm64ProgLinked_empty (ekCt2ExtSound hpl hctx deps)).add rfl ?_
  intro envCtx hSym _hInd hConv hEnv
  have hStackEq : spqrRecvCt2Chunk_hints.frameSize + mcs = ekCt2StackOf deps ekCt2EntrySym := rfl
  rw [← hStackEq]
  refine spqrRecvCt2Chunk_lowerSoundWith onExit pl ctx envCtx mcs (fun d => ekCt2StackOf deps d.sym)
    hcode hven ?_ ?_ ?_
  · intro d hd
    have hne : d.sym ≠ 100 := by
      have hall : spqrRecvCt2Chunk_hints.callees.all (fun x => x.sym != 100) = true := by decide +kernel
      simpa using List.all_eq_true.mp hall d hd
    have lM : ∀ {a b : Nat}, a ≤ Nat.max a b := Nat.le_max_left _ _
    have rM : ∀ {x a b : Nat}, x ≤ b → x ≤ Nat.max a b := fun h => Nat.le_trans h (Nat.le_max_right _ _)
    have mid : ∀ {x : Nat}, x ≤ ekSentCt1MidSN deps → x ≤ mcs := fun h => rM (rM (rM h))
    have hle : ∀ s : SymId, s ≠ 100 → ekCt2StackOf deps s ≤ mcs := by
      intro s hs
      unfold ekCt2StackOf
      split
      · exact rM lM
      · exact rM (rM lM)
      · exact mid lM
      · exact mid (rM (rM (rM (rM lM))))
      · exact Nat.max_le.mpr ⟨mid (rM (rM (rM (rM (rM lM))))), mid (rM (rM (rM (rM (rM (rM (rM (rM lM))))))))⟩
      · exact mid (rM lM)
      · exact mid (rM (rM (rM (rM (rM (rM lM))))))
      · exact mid (rM (rM (rM (rM (rM (rM (rM lM)))))))
      · exact mid (rM (rM (rM (rM (rM (rM (rM (rM (rM lM)))))))))
      · exact mid (rM (rM lM))
      · exact lM
      · exact mid (rM (rM (rM (rM (rM (rM (rM (rM (rM (Nat.le_max_right _ _))))))))))
      · exact mid (rM (rM (rM lM)))
      · exact absurd rfl hs
      · exact Nat.zero_le _
    exact hle d.sym hne
  · intro desc calleeCc sig spec hd hLk hSig hCall
    dsimp only [spqrRecvCt2Chunk_hints] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      have hFn := hEnv _ _ calleeCc sig spec hLk hSig hCall
      refine ⟨rfl, ?_⟩
      simp only [LinkPlacement.resolveTarget_sym_zero, LinkPlacement.resolveTarget_atom_zero]
      exact hFn
  · intro desc hd
    rw [hSym]
    dsimp only [spqrRecvCt2Chunk_hints] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [LinkPlacement.resolveTarget_atom_zero, ekCt2Ext, ekCt2SymAddr]
      rfl

/-- Compact `MidBlockCtx` for `spqrRecvCt2Chunk_l2`. -/
private abbrev ct2Ctx {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp) :
    MidBlockCtx ProofLib.Arm64.V4.arm64V4Arch .erased where
  prog := ekCt2Prog
  ext := ekCt2Ext deps
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := spqrRecvCt2Chunk_l2
  ab := ab
  post := fun rv => |==> (midAllocaRes ProofLib.Arm64.V4.arm64V4Arch.logic spqrRecvCt2Chunk_l2.allocas ab ∗ tailPost rv)

private theorem ext_memcpy {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (srcBs : List (BitVec 8)) :
    (ekCt2Ext deps).calls 0 1 (memcpyV4Spec srcBs) := ⟨srcBs, rfl⟩

private theorem ext_polyAddChunk {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (selfP chkP : BitVec 64) (dq : Dfrac) (dec dec' : PolyDecoder) (chk : Chunk) (pa' sa' : Nat) :
    (ekCt2Ext deps).calls 1 2 (polyAddChunkV4Spec m.Heap m.Block selfP chkP dq dec dec' chk pa' sa'
      deps.addChunkPhysNeed deps.addChunkSlotsNeed) :=
  ⟨selfP, chkP, dq, dec, dec', chk, pa', sa', rfl⟩

private theorem ext_polyDecodedMsg {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (selfP sretP : BitVec 64) (dq : Dfrac) (dec : PolyDecoder) (opt : Option (List (BitVec 8))) (pa' sa' : Nat) :
    (ekCt2Ext deps).calls 2 3 (polyDecodedMsgV4Spec m.Heap m.Block selfP sretP dq dec opt pa' sa'
      (deps.decodedMsgPhysNeed dec.ptsNeeded) (deps.decodedMsgSlotsNeed dec.ptsNeeded)) :=
  ⟨selfP, sretP, dq, dec, opt, pa', sa', rfl⟩

private theorem ext_shim {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) :
    (ekCt2Ext deps).calls 4 5 shimV4Spec := rfl

private theorem ext_alloc {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (pa' sa' : Nat) :
    (ekCt2Ext deps).calls 5 6 (rdlAllocV4Spec m.Heap m.Block pa' sa') := ⟨pa', sa', rfl⟩

private theorem ext_decaps {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (dkP ct1P ct2P sretP : BitVec 64)
    (dkV : List.Vector (BitVec 8) 2400) (ct1V : List.Vector (BitVec 8) 960) (ct2V : List.Vector (BitVec 8) 128) :
    (ekCt2Ext deps).calls 6 7 (mlKemDecapsV4Spec K dkP ct1P ct2P sretP dkV ct1V ct2V) :=
  ⟨dkP, ct1P, ct2P, sretP, dkV, ct1V, ct2V, rfl⟩

private theorem ext_concat2 {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (sret slicesP p0 p1 : BitVec 64) (s0 s1 : List (BitVec 8)) (pa' sa' : Nat) :
    (ekCt2Ext deps).calls 8 1 (sliceConcat2V4Spec m.Heap m.Block sret slicesP p0 p1 s0 s1 pa' sa') :=
  Or.inl ⟨sret, slicesP, p0, p1, s0, s1, pa', sa', rfl⟩

private theorem ext_concat3 {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (sret slicesP p0 p1 p2 : BitVec 64) (s0 s1 s2 : List (BitVec 8)) (pa' sa' : Nat) :
    (ekCt2Ext deps).calls 8 1 (sliceConcat3V4Spec m.Heap m.Block sret slicesP p0 p1 p2 s0 s1 s2 pa' sa') :=
  Or.inr ⟨sret, slicesP, p0, p1, p2, s0, s1, s2, pa', sa', rfl⟩

private theorem ext_allocZeroed {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (pa' sa' : Nat) :
    (ekCt2Ext deps).calls 9 6 (rdlAllocZeroedV4Spec m.Heap m.Block pa' sa') := ⟨pa', sa', rfl⟩

private theorem ext_hkdf {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (pa' sa' : Nat) (saltP ikmP infoP okmP : BitVec 64) (salt ikm info : List (BitVec 8)) (okmLen : Nat) :
    (ekCt2Ext deps).calls 11 8 (hkdfToSliceV4Spec F (m.Heap pa' sa') saltP ikmP infoP okmP salt ikm info okmLen) :=
  ⟨pa', sa', saltP, ikmP, infoP, okmP, salt, ikm, info, okmLen, rfl⟩

private theorem ext_authUpdate {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (selfP kP : BitVec 64) (auth : Authenticator) (ep : Epoch) (k : List (BitVec 8))
    (pa' sa' : Nat) (hk32 : k.length ≤ 32) :
    (ekCt2Ext deps).calls 12 9 (authUpdateV4Spec F m.Heap m.Block selfP kP auth ep k pa' sa'
      (deps.authUpdatePhysNeed auth) (deps.authUpdateSlotsNeed auth)) :=
  ⟨selfP, kP, auth, ep, k, pa', sa', hk32, rfl⟩

private theorem ext_hmac {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (sretP keyP dataP : BitVec 64) (key data : List (BitVec 8)) (pa' sa' : Nat) :
    (ekCt2Ext deps).calls 14 10 (hmacV4Spec F m.Heap m.Block sretP keyP dataP key data pa' sa'
      deps.hmacPhysNeed deps.hmacSlotsNeed) :=
  ⟨sretP, keyP, dataP, key, data, pa', sa', rfl⟩

private theorem ext_free {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (ptr : BitVec 64) (req pa' sa' : Nat) :
    (ekCt2Ext deps).calls 15 11 (freeV4Spec m.Heap m.Block ptr req pa' sa') :=
  ⟨ptr, req, pa', sa', rfl⟩

private theorem ext_isNonZero {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) :
    (ekCt2Ext deps).calls 16 12 isNonZeroV4Spec := rfl

private theorem ext_dropSortedSet16 {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (ptr : BitVec 64) (sets : List CryptoVerification.LibsignalSpqrV1.SortedSetPt) (pa' sa' : Nat) (h16 : sets.length = 16) :
    (ekCt2Ext deps).calls 17 13 (dropSortedSet16V4Spec m.Heap m.Block ptr sets pa' sa') :=
  ⟨ptr, sets, pa', sa', h16, rfl⟩

private theorem ext_doReserveGrow {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (selfP oldP : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (pa' sa' : Nat) :
    (ekCt2Ext deps).calls 26 14 (doReserveGrowV4Spec m.Heap m.Block selfP oldP oldCap bs pa' sa') :=
  ⟨selfP, oldP, oldCap, bs, pa', sa', rfl⟩

/-! ### Helper: `bupd` elimination and `ptsTo` -> `ptsToUninit` reclaim for stack slots -/

private abbrev v64 (x : BitVec 64) : Val := .int .w64 x
private abbrev v32 (x : BitVec 32) : Val := .int .w32 x
private abbrev v8 (x : BitVec 8) : Val := .int .w8 x

private theorem ptsTo_reclaim_len (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hn : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  simpa only [hn] using ptsTo_uninit_of_full p bs

private theorem ptsToU64_reclaim_8 (p v : BitVec 64) :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := by
  unfold ptsToU64
  simpa only [AtomSep.Pure.leBytes64_length] using ptsTo_uninit_of_full p (leBytes64 v)

private theorem ptsTo_drop15_reclaim (p : BitVec 64) (v : BitVec 128) :
    ptsTo p .full ((leBytes128 v).drop 15) ⊢ |==> ptsToUninit p 1 :=
  ptsTo_reclaim_len p ((leBytes128 v).drop 15) 1 (by simp)

private theorem join_uninit_2 (p : BitVec 64) (n1 n2 : Nat) (h : n1 + n2 ≤ 2 ^ 64 := by omega) :
    (ptsToUninit p n1 ∗ ptsToUninit (p + BitVec.ofNat 64 n1) n2) = ptsToUninit p (n1 + n2) :=
  (AtomSep.ptsToUninit_split p n1 n2 h).symm

private theorem pers_emp_ent : (□ (emp : SepProp)) ⊢ emp :=
  AtomSep.pers_elim emp

private theorem sep_drop_pers_emp {P Q : SepProp} (h : P ⊢ Q) : (P ∗ □ emp) ⊢ Q :=
  Entails.trans (sepConj_mono_right P pers_emp_ent) (by rw [sepConj_emp]; exact h)

private theorem sep_drop_pers_emp2 {P Q : SepProp} (h : P ⊢ Q) : (P ∗ □ emp ∗ □ emp) ⊢ Q :=
  Entails.trans (by sep_perm : (P ∗ □ emp ∗ □ emp) ⊢ (P ∗ □ emp) ∗ □ emp)
    (sep_drop_pers_emp (sep_drop_pers_emp h))

private theorem ptsTo_16_const_to_2x8 (p : BitVec 64) (lo hi : BitVec 64) :
    ptsTo p .full (leBytes128 (hi ++ lo)) = (ptsToU64 p .full lo ∗ ptsToU64 (p + 8#64) .full hi) := by
  have h : leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi := by
    simp only [leBytes128, leBytes64, List.cons_append, List.nil_append]
    congr 1 <;> bv_solve
  rw [h, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]; rfl

private theorem ct2_free_step {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) {ab : AllocaId → BitVec 64}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {Frm : SepProp}
    (ptr : BitVec 64) (req pa sa : Nat)
    (hArgs : ProofLib.V4.envGetList env argVars = [v64 ptr, v64 (BitVec.ofNat 64 req), v64 1#64])
    (hne : ptr ≠ 0#64)
    (hCont : (m.Heap pa sa ∗ Frm) ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased ekCt2Prog (ekCt2Ext deps) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (ekCt2Ext deps) { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k) :
    ((ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa) ∗ Frm) ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased ekCt2Prog (ekCt2Ext deps) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (ekCt2Ext deps) { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call 15 11 argVars :: rest) env k :=
  ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl (ext_free deps ptr req pa sa)
    (xs := [ptr, BitVec.ofNat 64 req, 1#64]) hArgs rfl
    (sepConj_mono_left _ (by apply pure_sepConj_intro_left ⟨rfl, hne⟩; exact Entails.refl _))
    hCont

private theorem ct2_not_of_ne {α : Sort _} {a b : α} (h : a ≠ b) (h' : a = b) : False := h h'
private theorem ct2_bv_ofNat_zero (n : Nat) : BitVec.ofNat n 0 = 0#n := rfl
private theorem ct2_bv_ule_iff_le {n : Nat} {a b : BitVec n} : (a.ule b = true) ↔ a ≤ b := by
  simp [BitVec.ule, BitVec.le_def]
private theorem ct2_bv_ult_iff_lt {n : Nat} {a b : BitVec n} : (a.ult b = true) ↔ a < b := by
  simp [BitVec.ult, BitVec.lt_def]

/-- Fast `prog_branch` without `grind` or `decide`: tries reducible `assumption`/negation matching
    on both polarities before falling back to `omega` (avoids 200k-hb `grind` scans over large
    `SepProp` contexts and `isDefEq` unfolding blowups on open `BitVec.ofNat` terms). -/
local macro "prog_branch_fast" : tactic =>
  `(tactic|
    first
    | rw [ProofLib.Core.V5.ite_true_branch (by
        first | with_reducible assumption |
          (try simp only [ProofLib.V4.evalCmpPred, ProofLib.V4.evalOvfPred,
            ProofLib.Core.V5.cmp_hi_iff, ProofLib.Core.V5.cmp_ls_iff,
            ProofLib.Core.V5.cmp_sub_eq_zero_iff, ProofLib.Core.V5.cmp_lt_signed_iff,
            ProofLib.Core.V5.cmp_ge_signed_iff, ProofLib.Core.V5.cmp_gt_signed_iff,
            ProofLib.Core.V5.cmp_le_signed_iff,
            ct2_bv_ofNat_zero, ct2_bv_ule_iff_le, ct2_bv_ult_iff_lt,
            beq_iff_eq, bne_iff_ne, ne_eq]
           first | done | with_reducible assumption |
             (try simp only [BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle, decide_eq_true_eq]
              first | done | with_reducible assumption)))]
    | rw [ProofLib.Core.V5.ite_false_branch (by
        first | with_reducible assumption |
          (rw [Bool.eq_false_iff]; intro hBrC
           try simp only [ProofLib.V4.evalCmpPred, ProofLib.V4.evalOvfPred,
             ProofLib.Core.V5.cmp_hi_iff, ProofLib.Core.V5.cmp_ls_iff,
             ProofLib.Core.V5.cmp_sub_eq_zero_iff, ProofLib.Core.V5.cmp_lt_signed_iff,
             ProofLib.Core.V5.cmp_ge_signed_iff, ProofLib.Core.V5.cmp_gt_signed_iff,
             ProofLib.Core.V5.cmp_le_signed_iff,
             ct2_bv_ofNat_zero, ct2_bv_ule_iff_le, ct2_bv_ult_iff_lt,
             beq_iff_eq, bne_iff_ne] at hBrC
           first
           | exact hBrC
           | exact hBrC (by with_reducible assumption)
           | exact ct2_not_of_ne (by with_reducible assumption) hBrC
           | exact absurd hBrC (by with_reducible assumption)
           | (try simp only [ne_eq, not_true_eq_false] at hBrC
              first
              | exact hBrC
              | (try simp only [BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle, decide_eq_true_eq] at hBrC
                 first | exact hBrC | exact absurd hBrC (by with_reducible assumption)))))]
    | rw [ProofLib.Core.V5.ite_true_branch (by
        try simp only [ProofLib.V4.evalCmpPred, ProofLib.V4.evalOvfPred,
          ProofLib.Core.V5.cmp_hi_iff, ProofLib.Core.V5.cmp_ls_iff,
          ProofLib.Core.V5.cmp_sub_eq_zero_iff, ProofLib.Core.V5.cmp_lt_signed_iff,
          ProofLib.Core.V5.cmp_ge_signed_iff, ProofLib.Core.V5.cmp_gt_signed_iff,
          ProofLib.Core.V5.cmp_le_signed_iff, ct2_bv_ofNat_zero]
        try simp only [BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle,
          beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
        first | done | omega)]
    | rw [ProofLib.Core.V5.ite_false_branch (by
        rw [Bool.eq_false_iff]; intro hBrC
        try simp only [ProofLib.V4.evalCmpPred, ProofLib.V4.evalOvfPred,
          ProofLib.Core.V5.cmp_hi_iff, ProofLib.Core.V5.cmp_ls_iff,
          ProofLib.Core.V5.cmp_sub_eq_zero_iff, ProofLib.Core.V5.cmp_lt_signed_iff,
          ProofLib.Core.V5.cmp_ge_signed_iff, ProofLib.Core.V5.cmp_gt_signed_iff,
          ProofLib.Core.V5.cmp_le_signed_iff, ct2_bv_ofNat_zero] at hBrC
        try simp only [BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle,
          beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hBrC
        first
        | exact hBrC
        | omega
        | (have hToNat := congrArg BitVec.toNat hBrC
           simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_and] at hToNat
           omega))])

/-- Shared exit chain `B55` (`dropGlueSortedSet16` -> `B56`), `B54` (free `decBuf` -> `B55`),
and `B53` (write `Err(MacVerifyFailed)` -> `B55`/`B54`). -/
private theorem ek_ct2_b53_b55_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (pa sa : Nat)
    (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp)
    (dec1 : PolyDecoder) (decCap : Nat) (decBuf : BitVec 64)
    (roCell : SepProp)
    (hab_bnd : (ab 0).toNat + 2400 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hdec_63 : decCap < 2 ^ 63) (hdec_ne : decBuf ≠ 0#64)
    (htail_post : ∀ (paF saF : Nat),
      pa - ekSentCt1PhysNeed deps self ≤ paF → sa - ekSentCt1SlotsNeed deps self ≤ saF →
      (EkSentCt1RecvCt2ResOwn m.Block outPtr .full (self.recv_ct2_chunk K ep chunk) ∗
       ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
       m.Heap paF saF ∗ ctx ∗ roCell) ⊢ tailPost []) :
    (∀ (paF saF : Nat),
      pa - ekSentCt1PhysNeed deps self ≤ paF → sa - ekSentCt1SlotsNeed deps self ≤ saF →
      (EkSentCt1RecvCt2ResOwn m.Block outPtr .full (self.recv_ct2_chunk K ep chunk) ∗
       ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
       ptsToUninit (ab 0) 72 ∗
       PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1 ∗ ptsToUninit (ab 0 + 472#64) 1928 ∗
       m.Heap paF saF ∗ ctx ∗ roCell) ⊢ (ct2Ctx deps ab tailPost).wpBlk 55 []) ∧
    (∀ (paF saF : Nat),
      decCap ≠ 0 →
      pa - ekSentCt1PhysNeed deps self ≤ paF → sa - ekSentCt1SlotsNeed deps self ≤ saF →
      (EkSentCt1RecvCt2ResOwn m.Block outPtr .full (self.recv_ct2_chunk K ep chunk) ∗
       ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
       ptsToUninit (ab 0) 72 ∗
       PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1 ∗ ptsToUninit (ab 0 + 472#64) 1928 ∗
       ptsToUninit decBuf decCap ∗ m.Block decBuf decCap ∗
       m.Heap paF saF ∗ ctx ∗ roCell) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 54 [v64 (BitVec.ofNat 64 decCap), v64 decBuf]) ∧
    (∀ (paF saF : Nat),
      self.recv_ct2_chunk K ep chunk = .error (.err .macVerifyFailed) →
      pa - ekSentCt1PhysNeed deps self ≤ paF → sa - ekSentCt1SlotsNeed deps self ≤ saF →
      (ptsToUninit outPtr 0x1f8 ∗
       ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
       ptsToUninit (ab 0) 72 ∗
       PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1 ∗ ptsToUninit (ab 0 + 472#64) 1928 ∗
       (if decCap = 0 then emp else ptsToUninit decBuf decCap ∗ m.Block decBuf decCap) ∗
       m.Heap paF saF ∗ ctx ∗ roCell) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 53
          [v64 (BitVec.ofNat 64 decCap), v64 outPtr, v64 (ab 0 + 496#64), v64 decBuf, v64 3#64]) := by
  have hB55 : ∀ (paF saF : Nat),
      pa - ekSentCt1PhysNeed deps self ≤ paF → sa - ekSentCt1SlotsNeed deps self ≤ saF →
      (EkSentCt1RecvCt2ResOwn m.Block outPtr .full (self.recv_ct2_chunk K ep chunk) ∗
       ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
       ptsToUninit (ab 0) 72 ∗
       PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1 ∗ ptsToUninit (ab 0 + 472#64) 1928 ∗
       m.Heap paF saF ∗ ctx ∗ roCell) ⊢ (ct2Ctx deps ab tailPost).wpBlk 55 [] := by
    intro paF saF hpaF hsaF
    have hab72_bnd : (ab 0 + 72#64).toNat + 0x180 ≤ 2 ^ 64 :=
      add_ofNat_bound (ptr := ab 0) (n1 := 72) (n2 := 0x180) (by omega)
    prog_enter; prog_steps_block
    ipm enter as [hRes, hSelf, hChk, hAb0, hDec, hAb472, hHeap, hCtx, hRo]
    ipm update [pure h16, hSets, hDecTail] consuming hDec by polyDecoder_prepare_drop m.Block (ab 0 + 72#64) dec1
    ipm exit
    prog_ext_call! (ext_dropSortedSet16 deps (ab 0 + 72#64) dec1.pts paF saF h16) => _
    ipm enter as [[exists paFin, [pure hpaFin, hSetsU, hHeapFin]], _hPers, hRest]
    ipm exit
    prog_steps_block
    dsimp only [ct2Ctx]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have halloc_eq : midAllocaRes ProofLib.Arm64.V4.arm64V4Arch.logic spqrRecvCt2Chunk_l2.allocas ab =
        (⌜(ab 0).toNat + 2400 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 2400 ∗ emp) := rfl
    rw [halloc_eq]
    have hjoin_all :
        (ptsToUninit (ab 0) 72 ∗ ptsToUninit (ab 0 + 72#64) 384 ∗
         ptsToUninit (ab 0 + 456#64) 16 ∗ ptsToUninit (ab 0 + 472#64) 1928) ⊢
          ptsToUninit (ab 0) 2400 := by
      have h1 := join_uninit_2 (ab 0) 72 384
      have h2 := join_uninit_2 (ab 0) 456 16
      have h3 := join_uninit_2 (ab 0) 472 1928
      rw [← h3, ← h2, ← h1]; sep_perm
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans (by sep_perm : _ ⊢
      ((ptsToUninit (ab 0) 72 ∗ ptsToUninit (ab 0 + 72#64) 384 ∗
        ptsToUninit (ab 0 + 456#64) 16 ∗ ptsToUninit (ab 0 + 472#64) 1928) ∗
       (EkSentCt1RecvCt2ResOwn m.Block outPtr .full (self.recv_ct2_chunk K ep chunk) ∗
        ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
        m.Heap paFin saF ∗ ctx ∗ roCell)) ∗ (□ emp ∗ □ emp)) ?_
    refine sep_drop_pers_emp2 ?_
    refine sepConj_mono ?_ (htail_post paFin saF (by omega) hsaF)
    refine Entails.trans hjoin_all ?_
    rw [show (ptsToUninit (ab 0) 2400 ∗ emp) = ptsToUninit (ab 0) 2400 from sepConj_emp _]
    apply pure_sepConj_intro_left hab_bnd; exact Entails.refl _
  have hB54 : ∀ (paF saF : Nat),
      decCap ≠ 0 →
      pa - ekSentCt1PhysNeed deps self ≤ paF → sa - ekSentCt1SlotsNeed deps self ≤ saF →
      (EkSentCt1RecvCt2ResOwn m.Block outPtr .full (self.recv_ct2_chunk K ep chunk) ∗
       ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
       ptsToUninit (ab 0) 72 ∗
       PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1 ∗ ptsToUninit (ab 0 + 472#64) 1928 ∗
       ptsToUninit decBuf decCap ∗ m.Block decBuf decCap ∗
       m.Heap paF saF ∗ ctx ∗ roCell) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 54 [v64 (BitVec.ofNat 64 decCap), v64 decBuf] := by
    intro paF saF hnz hpaF hsaF
    prog_enter; prog_steps_block
    prog_ext_call! (ext_free deps decBuf decCap paF saF) => _
    dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
    exact Entails.trans (by sep_perm) (hB55 paF saF hpaF hsaF)
  refine ⟨hB55, hB54, ?_⟩
  intro paF saF herr hpaF hsaF
  prog_enter
  dsimp only [ct2Ctx]
  prog_alloca_split (ab 0 + 472#64) into [24, 16, 7, 9, 32, 1840]
  prog_alloca_split outPtr into [8, 1, 16, 7, 472]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_pure
  prog_materialize (ab 0 + 528#64); intro sp32 hsp32
  prog_materialize (outPtr + 32#64); intro tail472 htail472
  have hsp32_16 : ptsTo (ab 0 + 528#64) .full sp32 =
      (ptsTo (ab 0 + 528#64) .full (leBytes128 (word128OfBytesLE (sp32.take 16) 0)) ∗
       ptsTo (ab 0 + 544#64) .full (sp32.drop 16)) := by
    have h := ptsTo_append (addr := ab 0 + 528#64) (dq := .full) (bs1 := sp32.take 16) (bs2 := sp32.drop 16) (by simp [hsp32])
    rw [List.take_append_drop, show (sp32.take 16).length = 16 by simp [hsp32]] at h
    have hle := leBytes128_eq_self (sp32.take 16) (by simp [hsp32])
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
    rw [h, hle]
  have hsp32_15 : ptsTo (ab 0 + 528#64) .full sp32 =
      (ptsTo (ab 0 + 528#64) .full (sp32.take 15) ∗
       ptsToU64 (ab 0 + 543#64) .full (word64OfBytesLE (readSlice sp32 15 8) 0) ∗
       ptsTo (ab 0 + 551#64) .full (sp32.drop 23)) := by
    have h := ptsTo_focus_slice (ab 0 + 528#64) sp32 15 8 (by omega)
    simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at h
    have hle := leBytes64_eq_self (readSlice sp32 15 8) (readSlice_length (by omega))
    rw [h]; unfold ptsToU64; rw [hle]
  -- Step 1: ld.w128[(ab+528)]
  conv_lhs => rw [hsp32_16]
  prog_steps_block 1
  conv_lhs => rw [← hsp32_16]
  -- Step 2: ld.w64[(ab+543)], st.w8[(outPtr+8)], st.w128[(ab+496)]
  conv_lhs => rw [hsp32_15]
  prog_steps_block
  -- Split `ab+496` (16B written) into 15B + 1B, merge 1B with `ab+512` (7B) to form `ab+511` (8B uninit)
  have hsplit_ab496 :
      ptsTo (ab 0 + 496#64) .full (leBytes128 (word128OfBytesLE (sp32.take 16) 0)) =
      (ptsTo (ab 0 + 496#64) .full ((leBytes128 (word128OfBytesLE (sp32.take 16) 0)).take 15) ∗
       ptsTo (ab 0 + 511#64) .full ((leBytes128 (word128OfBytesLE (sp32.take 16) 0)).drop 15)) := by
    have h := ptsTo_append (addr := ab 0 + 496#64) (dq := .full)
      (bs1 := (leBytes128 (word128OfBytesLE (sp32.take 16) 0)).take 15)
      (bs2 := (leBytes128 (word128OfBytesLE (sp32.take 16) 0)).drop 15) (by simp)
    rw [List.take_append_drop, show ((leBytes128 (word128OfBytesLE (sp32.take 16) 0)).take 15).length = 15 by simp] at h
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  have hjoin_ab511 :
      (ptsToUninit (ab 0 + 511#64) 1 ∗ ptsToUninit (ab 0 + 512#64) 7) = ptsToUninit (ab 0 + 511#64) 8 := by
    have h := join_uninit_2 (ab 0 + 511#64) 1 7
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  conv_lhs => dsimp only [ProofLib.V4.Val.encodeLE]; rw [hsplit_ab496]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (ab 0 + 511#64) .full ((leBytes128 (word128OfBytesLE (sp32.take 16) 0)).drop 15) ∗
    ptsToUninit (ab 0 + 512#64) 7 ∗ _) ?_
  ipm enter as [hAb511_1, hAb512, hRest]
  ipm update hAb511_u1 consuming hAb511_1 by ptsTo_drop15_reclaim _ _
  ipm have hAb511_u8 consuming [hAb511_u1, hAb512] by hjoin_ab511
  ipm exit
  -- Step 3: st.w64[(ab+511)]
  prog_steps_block
  -- Re-slice `ab+496` (15B) + `ab+511` (8B) into `ab+496` (16B) + `ab+512` (7B) for ld.w128[(ab+496)]
  set spxs := (leBytes128 (word128OfBytesLE (sp32.take 16) 0)).take 15 ++
      leBytes64 (word64OfBytesLE (readSlice sp32 15 8) 0)
  have hspxs_len : spxs.length = 23 := by simp [spxs]
  have hsp_j :
      (ptsTo (ab 0 + 496#64) .full ((leBytes128 (word128OfBytesLE (sp32.take 16) 0)).take 15) ∗
       ptsToU64 (ab 0 + 511#64) .full (word64OfBytesLE (readSlice sp32 15 8) 0)) =
      (ptsTo (ab 0 + 496#64) .full (leBytes128 (word128OfBytesLE (spxs.take 16) 0)) ∗
       ptsTo (ab 0 + 512#64) .full (spxs.drop 16)) := by
    have h1 := ptsTo_join_15_8 (ab 0 + 496#64)
      ((leBytes128 (word128OfBytesLE (sp32.take 16) 0)).take 15)
      (word64OfBytesLE (readSlice sp32 15 8) 0) (by simp)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1
    rw [h1]
    have h2 := ptsTo_append (addr := ab 0 + 496#64) (dq := .full) (bs1 := spxs.take 16) (bs2 := spxs.drop 16) (by simp [hspxs_len])
    rw [List.take_append_drop, show (spxs.take 16).length = 16 by simp [hspxs_len]] at h2
    have hle := leBytes128_eq_self (spxs.take 16) (by simp [hspxs_len])
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h2
    rw [h2, hle]
  conv_lhs => dsimp only [ProofLib.V4.Val.encodeLE]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (ab 0 + 496#64) .full ((leBytes128 (word128OfBytesLE (sp32.take 16) 0)).take 15) ∗
     ptsToU64 (ab 0 + 511#64) .full (word64OfBytesLE (readSlice sp32 15 8) 0)) ∗ _) ?_
  conv_lhs => rw [hsp_j]
  -- Step 4: ld.w128[(ab+496)], st.w64[outPtr], st.w128[(outPtr+9)]
  prog_steps_block
  -- Split `outPtr+9` (16B) into 15B + 1B, merge 1B with `outPtr+25` (7B) -> `outPtr+24` (8B uninit)
  have hsplit_out9 :
      ptsTo (outPtr + 9#64) .full (leBytes128 (word128OfBytesLE (spxs.take 16) 0)) =
      (ptsTo (outPtr + 9#64) .full ((leBytes128 (word128OfBytesLE (spxs.take 16) 0)).take 15) ∗
       ptsTo (outPtr + 24#64) .full ((leBytes128 (word128OfBytesLE (spxs.take 16) 0)).drop 15)) := by
    have h := ptsTo_append (addr := outPtr + 9#64) (dq := .full)
      (bs1 := (leBytes128 (word128OfBytesLE (spxs.take 16) 0)).take 15)
      (bs2 := (leBytes128 (word128OfBytesLE (spxs.take 16) 0)).drop 15) (by simp)
    rw [List.take_append_drop, show ((leBytes128 (word128OfBytesLE (spxs.take 16) 0)).take 15).length = 15 by simp] at h
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  have hjoin_out24 :
      (ptsToUninit (outPtr + 24#64) 1 ∗ ptsToUninit (outPtr + 25#64) 7) = ptsToUninit (outPtr + 24#64) 8 := by
    have h := join_uninit_2 (outPtr + 24#64) 1 7
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  have hjoin_ab472_all :
      (ptsToUninit (ab 0 + 472#64) 24 ∗ ptsToUninit (ab 0 + 496#64) 16 ∗ ptsToUninit (ab 0 + 512#64) 7 ∗
       ptsToUninit (ab 0 + 519#64) 9 ∗ ptsToUninit (ab 0 + 528#64) 32 ∗ ptsToUninit (ab 0 + 560#64) 1840) ⊢
        ptsToUninit (ab 0 + 472#64) 1928 := by
    have h1 := join_uninit_2 (ab 0 + 472#64) 24 16
    have h2 := join_uninit_2 (ab 0 + 472#64) 40 7
    have h3 := join_uninit_2 (ab 0 + 472#64) 47 9
    have h4 := join_uninit_2 (ab 0 + 472#64) 56 32
    have h5 := join_uninit_2 (ab 0 + 472#64) 88 1840
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4 h5
    rw [← h5, ← h4, ← h3, ← h2, ← h1]; sep_perm
  have hrecl_v128 : ptsTo (ab 0 + 496#64) .full (leBytes128 (word128OfBytesLE (spxs.take 16) 0)) ⊢ |==> ptsToUninit (ab 0 + 496#64) 16 :=
    ptsTo_reclaim_len _ _ 16 (by simp)
  conv_lhs => dsimp only [ProofLib.V4.Val.encodeLE]; rw [hsplit_out9]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (outPtr + 24#64) .full ((leBytes128 (word128OfBytesLE (spxs.take 16) 0)).drop 15) ∗
    ptsToUninit (outPtr + 25#64) 7 ∗
    ptsTo (ab 0 + 528#64) .full (sp32.take 15) ∗
    ptsToU64 (ab 0 + 543#64) .full (word64OfBytesLE (readSlice sp32 15 8) 0) ∗
    ptsTo (ab 0 + 551#64) .full (sp32.drop 23) ∗
    ptsTo (ab 0 + 496#64) .full (leBytes128 (word128OfBytesLE (spxs.take 16) 0)) ∗
    ptsTo (ab 0 + 512#64) .full (spxs.drop 16) ∗
    ptsToUninit (ab 0 + 472#64) 24 ∗ ptsToUninit (ab 0 + 519#64) 9 ∗ ptsToUninit (ab 0 + 560#64) 1840 ∗ _) ?_
  ipm enter as [hOut24_1, hOut25, hSp15, hSp543, hSp551, hAb496_16, hAb512_7, hAb472, hAb519, hAb560, hRest]
  ipm update hOut24_u1 consuming hOut24_1 by ptsTo_drop15_reclaim _ _
  ipm have hOut24_u8 consuming [hOut24_u1, hOut25] by hjoin_out24
  ipm have hSp32 consuming [hSp15, hSp543, hSp551] by hsp32_15.symm
  ipm update hAb496_u16 consuming hAb496_16 by hrecl_v128
  ipm update hAb512_u7 consuming hAb512_7 by ptsTo_reclaim_len (ab 0 + 512#64) (spxs.drop 16) 7 (by simp [hspxs_len])
  ipm update hAb528_u32 consuming hSp32 by ptsTo_reclaim_len (ab 0 + 528#64) sp32 32 hsp32
  ipm have hAb472_all consuming [hAb472, hAb496_u16, hAb512_u7, hAb519, hAb528_u32, hAb560] by hjoin_ab472_all
  ipm exit
  -- Step 5: st.w64[(outPtr+24)] and stop at condBr
  prog_steps_block
  conv_lhs => dsimp only [ProofLib.V4.Val.encodeLE]
  have herr24_join : ∀ (b15 : List (BitVec 8)) (w8 : BitVec 64), b15.length = 15 →
      (ptsToU8 (outPtr + 8#64) .full 3#8 ∗ ptsTo (outPtr + 9#64) .full b15 ∗ ptsToU64 (outPtr + 24#64) .full w8) ⊢
        SpqrErrorOwn (outPtr + 8#64) .full .macVerifyFailed := by
    intro b15 w8 hb15
    have hjoin : (ptsToU8 (outPtr + 8#64) .full 3#8 ∗ ptsTo (outPtr + 9#64) .full b15 ∗ ptsToU64 (outPtr + 24#64) .full w8) =
        ptsTo (outPtr + 8#64) .full ([3#8] ++ (b15 ++ leBytes64 w8)) := by
      change (ptsTo (outPtr + 8#64) .full [3#8] ∗ ptsTo (outPtr + 9#64) .full b15 ∗ ptsTo (outPtr + 24#64) .full (leBytes64 w8)) = _
      rw [ptsTo_append (by simp [hb15]), ptsTo_append (by simp [hb15])]
      simp only [List.length_singleton, hb15, BitVec.add_assoc, BitVec.reduceAdd]
    rw [hjoin]
    exact ptsTo_macErr_entails_spqrErrorOwn (outPtr + 8#64)
      (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 24) (by omega))
      (by simp only [List.length_append, List.length_singleton, hb15, AtomSep.Pure.leBytes64_length]) rfl
  have hpack_err :
      (ptsToU64 outPtr .full resultErrNicheWord ∗ SpqrErrorOwn (outPtr + 8#64) .full .macVerifyFailed ∗
       ptsTo (outPtr + 32#64) .full tail472) ⊢
        EkSentCt1RecvCt2ResOwn m.Block outPtr .full (self.recv_ct2_chunk K ep chunk) := by
    rw [herr]; unfold EkSentCt1RecvCt2ResOwn
    refine Entails.trans ?_ (sepExists_intro _ tail472)
    apply pure_sepConj_intro_left ⟨hout_bnd, htail472⟩; sep_perm
  have hpack_all :
      (ptsToU8 (outPtr + 8#64) .full 3#8 ∗
       ptsTo (outPtr + 9#64) .full ((leBytes128 (word128OfBytesLE (spxs.take 16) 0)).take 15) ∗
       ptsToU64 (outPtr + 24#64) .full (word64OfBytesLE (readSlice sp32 15 8) 0) ∗
       ptsToU64 outPtr .full resultErrNicheWord ∗ ptsTo (outPtr + 32#64) .full tail472) ⊢
        EkSentCt1RecvCt2ResOwn m.Block outPtr .full (self.recv_ct2_chunk K ep chunk) :=
    Entails.trans (by sep_perm : _ ⊢
      ptsToU64 outPtr .full resultErrNicheWord ∗
      (ptsToU8 (outPtr + 8#64) .full 3#8 ∗
       ptsTo (outPtr + 9#64) .full ((leBytes128 (word128OfBytesLE (spxs.take 16) 0)).take 15) ∗
       ptsToU64 (outPtr + 24#64) .full (word64OfBytesLE (readSlice sp32 15 8) 0)) ∗
      ptsTo (outPtr + 32#64) .full tail472)
      (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (herr24_join _ _ (by simp)))) hpack_err)
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsToU8 (outPtr + 8#64) .full 3#8 ∗
      ptsTo (outPtr + 9#64) .full ((leBytes128 (word128OfBytesLE (spxs.take 16) 0)).take 15) ∗
      ptsToU64 (outPtr + 24#64) .full (word64OfBytesLE (readSlice sp32 15 8) 0) ∗
      ptsToU64 outPtr .full resultErrNicheWord ∗ ptsTo (outPtr + 32#64) .full tail472) ∗
     (ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
      ptsToUninit (ab 0) 72 ∗ PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1 ∗
      ptsToUninit (ab 0 + 472#64) 1928 ∗
      (if decCap = 0 then emp else ptsToUninit decBuf decCap ∗ m.Block decBuf decCap) ∗
      m.Heap paF saF ∗ ctx ∗ roCell)) ∗ (□ emp ∗ □ emp)) ?_
  refine sep_drop_pers_emp2 (Entails.trans (sepConj_mono_left _ hpack_all) ?_)
  by_cases hc0 : decCap = 0
  · simp only [hc0, ↓reduceIte]
    prog_branch_fast
    exact Entails.trans (by sep_perm) (hB55 paF saF hpaF hsaF)
  · simp only [hc0, ↓reduceIte]
    prog_branch_fast
    exact Entails.trans (by sep_perm) (hB54 paF saF hc0 hpaF hsaF)

/-- MAC mismatch error drop chain (`B40..B52 -> B53`). -/
private theorem ek_ct2_b40_err_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F))
    (_ep : Epoch) (chunk : Chunk) (pa sa : Nat)
    (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp)
    (dec1 : PolyDecoder) (auth' : Authenticator)
    (rkCap' mkCap' decCap dkCap ct1Cap infoCap : Nat)
    (rkBuf' mkBuf' decBuf dkBuf ct1Buf ct2Buf macBuf ss0Buf infoBuf sckaBuf : BitVec 64)
    (scka ss0 info dk ct12 mac : List (BitVec 8))
    (roCell : SepProp)
    (hrk_len : auth'.rootKey.length = 32) (hmk_len : auth'.macKey.length = 32)
    (hrk_le : auth'.rootKey.length ≤ rkCap') (hrk_63 : rkCap' < 2 ^ 63) (hrk_ne : rkBuf' ≠ 0#64)
    (hmk_le : auth'.macKey.length ≤ mkCap') (hmk_63 : mkCap' < 2 ^ 63) (hmk_ne : mkBuf' ≠ 0#64)
    (hdk_len : dk.length = 2400) (hdk_le : dk.length ≤ dkCap) (hdk_63 : dkCap < 2 ^ 63) (hdk_ne : dkBuf ≠ 0#64)
    (hct1_len : ct12.length = 1088) (hct1_le : ct12.length ≤ ct1Cap) (hct1_63 : ct1Cap < 2 ^ 63) (hct1_ne : ct1Buf ≠ 0#64)
    (hinfo_len : info.length = 41) (hinfo_le : info.length ≤ infoCap) (hinfo_63 : infoCap < 2 ^ 63) (hinfo_ne : infoBuf ≠ 0#64)
    (hscka_len : scka.length = 32) (hscka_ne : sckaBuf ≠ 0#64)
    (hss0_len : ss0.length = 32) (hss0_ne : ss0Buf ≠ 0#64)
    (hct2_ne : ct2Buf ≠ 0#64)
    (hmac_len_lt : mac.length < 2 ^ 63)
    (hmac_ok : mac.length ≠ 0 → macBuf ≠ 0#64)
    (hB53 : ∀ (paF saF : Nat),
      pa - ekSentCt1PhysNeed deps self ≤ paF → sa - ekSentCt1SlotsNeed deps self ≤ saF →
      (ptsToUninit outPtr 0x1f8 ∗
       ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
       ptsToUninit (ab 0) 72 ∗
       PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1 ∗ ptsToUninit (ab 0 + 472#64) 1928 ∗
       (if decCap = 0 then emp else ptsToUninit decBuf decCap ∗ m.Block decBuf decCap) ∗
       m.Heap paF saF ∗ ctx ∗ roCell) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 53
          [v64 (BitVec.ofNat 64 decCap), v64 outPtr, v64 (ab 0 + 496#64), v64 decBuf, v64 3#64])
    (paCur saCur : Nat)
    (hpaCur : pa - ekSentCt1PhysNeed deps self ≤ paCur)
    (hsaCur : sa - ekSentCt1SlotsNeed deps self ≤ saCur) :
    let authBs' := authBsOf rkCap' rkBuf' auth'.rootKey.length mkCap' mkBuf' auth'.macKey.length
    (ptsToUninit outPtr 0x1f8 ∗ ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
     ptsToU64 (ab 0) .full mkBuf' ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
     ptsToU64 (ab 0 + 16#64) .full infoBuf ∗ ptsToU64 (ab 0 + 24#64) .full dkBuf ∗
     ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 decCap) ∗ ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 dkCap) ∗
     ptsToU64 (ab 0 + 48#64) .full macBuf ∗ ptsToU64 (ab 0 + 56#64) .full ct1Buf ∗
     ptsToUninit (ab 0 + 64#64) 8 ∗
     PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1 ∗
     ptsToUninit (ab 0 + 472#64) 696 ∗
     ptsTo (ab 0 + 1168#64) .full authBs' ∗
     ptsToU64 (ab 0 + 1216#64) .full (BitVec.ofNat 64 ct1Cap) ∗
     ptsToUninit (ab 0 + 1224#64) 1120 ∗
     ptsToU64 (ab 0 + 2344#64) .full (BitVec.ofNat 64 infoCap) ∗
     ptsToUninit (ab 0 + 2352#64) 48 ∗
     ptsTo sckaBuf .full scka ∗ m.Block sckaBuf 32 ∗
     ptsTo infoBuf .full info ∗ ptsToUninit (infoBuf + BitVec.ofNat 64 info.length) (infoCap - info.length) ∗ m.Block infoBuf infoCap ∗
     ptsTo ss0Buf .full ss0 ∗ m.Block ss0Buf 32 ∗
     ptsTo ct1Buf .full ct12 ∗ ptsToUninit (ct1Buf + BitVec.ofNat 64 ct12.length) (ct1Cap - ct12.length) ∗ m.Block ct1Buf ct1Cap ∗
     ptsTo dkBuf .full dk ∗ ptsToUninit (dkBuf + BitVec.ofNat 64 dk.length) (dkCap - dk.length) ∗ m.Block dkBuf dkCap ∗
     ptsTo rkBuf' .full auth'.rootKey ∗ ptsToUninit (rkBuf' + BitVec.ofNat 64 auth'.rootKey.length) (rkCap' - auth'.rootKey.length) ∗ m.Block rkBuf' rkCap' ∗
     ptsTo mkBuf' .full auth'.macKey ∗ ptsToUninit (mkBuf' + BitVec.ofNat 64 auth'.macKey.length) (mkCap' - auth'.macKey.length) ∗ m.Block mkBuf' mkCap' ∗
     (if mac.length = 0 then emp else ptsTo macBuf .full mac ∗ m.Block macBuf mac.length) ∗
     ptsToUninit ct2Buf 128 ∗ m.Block ct2Buf 128 ∗
     (if decCap = 0 then emp else ptsToUninit decBuf decCap ∗ m.Block decBuf decCap) ∗
     m.Heap paCur saCur ∗ ctx ∗ roCell) ⊢
      (ct2Ctx deps ab tailPost).wpBlk 40
        [v64 ss0Buf, v64 (ab 0 + 2400#64), v64 outPtr, v64 (ab 0 + 496#64),
         v64 decBuf, v64 (BitVec.ofNat 64 mac.length), v64 ct2Buf, v64 sckaBuf] := by
  intro authBs'
  have hauth_sp : ptsTo (ab 0 + 1168#64) .full authBs' =
      (ptsToU64 (ab 0 + 1168#64) .full (BitVec.ofNat 64 rkCap') ∗ ptsToU64 (ab 0 + 1176#64) .full rkBuf' ∗
       ptsToU64 (ab 0 + 1184#64) .full (BitVec.ofNat 64 auth'.rootKey.length) ∗ ptsToU64 (ab 0 + 1192#64) .full (BitVec.ofNat 64 mkCap') ∗
       ptsToU64 (ab 0 + 1200#64) .full mkBuf' ∗
       ptsToU64 (ab 0 + 1208#64) .full (BitVec.ofNat 64 auth'.macKey.length)) := by
    dsimp only [authBs']; simp only [List.append_assoc]
    rw [ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
        ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
        ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
        ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
        ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; rfl
  rw [hauth_sp]; simp only [sepConj_assoc]
  prog_enter; prog_steps_block
  -- Reclaim all 7 owned heap buffers up front before the free chain
  ipm enter as [hOut, hSelf, hChk, hS0, hS8, hS16, hS24, hS32, hS40, hS48, hS56, hS64, hDec, hU472,
    hRkCap, hRkBuf, hRkLen, hMkCap, hMkBuf, hMkLen, hCt1Cap, hU1224, hInfoCap, hU2352,
    hScka, hSckaB, hInfo, hInfoT, hInfoB, hSs0, hSs0B, hCt1, hCt1T, hCt1B, hDk, hDkT, hDkB,
    hRk, hRkT, hRkB, hMk, hMkT, hMkB, hMac, hCt2U, hCt2B, hDecBuf, hHeap, hCtx, hRo]
  ipm update hSckaU consuming hScka by ptsTo_reclaim_len _ _ 32 hscka_len
  ipm update [hInfoU, hInfoB] consuming [hInfo, hInfoT, hInfoB] by reclaim_byteVec_buf m hinfo_le hinfo_63
  ipm update hSs0U consuming hSs0 by ptsTo_reclaim_len _ _ 32 hss0_len
  ipm update [hCt1U, hCt1B] consuming [hCt1, hCt1T, hCt1B] by reclaim_byteVec_buf m hct1_le hct1_63
  ipm update [hDkU, hDkB] consuming [hDk, hDkT, hDkB] by reclaim_byteVec_buf m hdk_le hdk_63
  ipm update [hRkU, hRkB] consuming [hRk, hRkT, hRkB] by reclaim_byteVec_buf m hrk_le hrk_63
  ipm update [hMkU, hMkB] consuming [hMk, hMkT, hMkB] by reclaim_byteVec_buf m hmk_le hmk_63
  ipm exit
  -- B40: free sckaBuf (32B), branch infoCap == 0 (pruned automatically)
  prog_ext_call! (ext_free deps sckaBuf 32 paCur saCur) => _
  prog_steps_block
  prog_branch_fast
  -- B41: free infoBuf (infoCap) -> B42
  prog_enter; prog_steps_block
  prog_ext_call! (ext_free deps infoBuf infoCap paCur saCur) => _
  prog_steps_block
  -- B42: free ss0Buf (32B), branch ct1Cap == 0 (pruned automatically)
  prog_ext_call! (ext_free deps ss0Buf 32 paCur saCur) => _
  prog_steps_block
  prog_branch_fast
  -- B43: free ct1Buf (ct1Cap) -> B44
  prog_enter; prog_steps_block
  prog_ext_call! (ext_free deps ct1Buf ct1Cap paCur saCur) => _
  prog_steps_block
  -- B44: branch dkCap == 0 (pruned automatically)
  prog_branch_fast
  -- B45: free dkBuf (dkCap) -> B46
  prog_enter; prog_steps_block
  prog_ext_call! (ext_free deps dkBuf dkCap paCur saCur) => _
  prog_steps_block
  -- B46: branch rkCap' == 0 (pruned automatically)
  prog_branch_fast
  -- B47: free rkBuf' (rkCap') -> B48
  prog_enter; prog_steps_block
  prog_ext_call! (ext_free deps rkBuf' rkCap' paCur saCur) => _
  prog_steps_block
  -- B48: branch mkCap' == 0 (pruned automatically)
  prog_branch_fast
  -- B49: free mkBuf' (mkCap') -> B50
  prog_enter; prog_steps_block
  prog_ext_call! (ext_free deps mkBuf' mkCap' paCur saCur) => _
  prog_steps_block
  -- Shared B52: free ct2Buf (128B) -> reclaim all stack slots -> B53
  have hB52 :
      (ptsToUninit outPtr 0x1f8 ∗ ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
       ptsToU64 (ab 0) .full mkBuf' ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
       ptsToU64 (ab 0 + 16#64) .full infoBuf ∗ ptsToU64 (ab 0 + 24#64) .full dkBuf ∗
       ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 decCap) ∗ ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 dkCap) ∗
       ptsToU64 (ab 0 + 48#64) .full macBuf ∗ ptsToU64 (ab 0 + 56#64) .full ct1Buf ∗
       ptsToUninit (ab 0 + 64#64) 8 ∗
       PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1 ∗
       ptsToUninit (ab 0 + 472#64) 696 ∗
       ptsToU64 (ab 0 + 1168#64) .full (BitVec.ofNat 64 rkCap') ∗ ptsToU64 (ab 0 + 1176#64) .full rkBuf' ∗
       ptsToU64 (ab 0 + 1184#64) .full (BitVec.ofNat 64 auth'.rootKey.length) ∗ ptsToU64 (ab 0 + 1192#64) .full (BitVec.ofNat 64 mkCap') ∗
       ptsToU64 (ab 0 + 1200#64) .full mkBuf' ∗ ptsToU64 (ab 0 + 1208#64) .full (BitVec.ofNat 64 auth'.macKey.length) ∗
       ptsToU64 (ab 0 + 1216#64) .full (BitVec.ofNat 64 ct1Cap) ∗
       ptsToUninit (ab 0 + 1224#64) 1120 ∗
       ptsToU64 (ab 0 + 2344#64) .full (BitVec.ofNat 64 infoCap) ∗
       ptsToUninit (ab 0 + 2352#64) 48 ∗
       ptsToUninit ct2Buf 128 ∗ m.Block ct2Buf 128 ∗
       (if decCap = 0 then emp else ptsToUninit decBuf decCap ∗ m.Block decBuf decCap) ∗
       m.Heap paCur saCur ∗ ctx ∗ roCell) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 52
          [v64 (BitVec.ofNat 64 decCap), v64 outPtr, v64 (ab 0 + 496#64), v64 decBuf, v64 ct2Buf] := by
    prog_enter; prog_steps_block
    have hjoin_ab0_72 :
        (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
         ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
         ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8) ⊢
          ptsToUninit (ab 0) 72 := by
      have h1 := join_uninit_2 (ab 0) 8 8
      have h2 := join_uninit_2 (ab 0) 16 8
      have h3 := join_uninit_2 (ab 0) 24 8
      have h4 := join_uninit_2 (ab 0) 32 8
      have h5 := join_uninit_2 (ab 0) 40 8
      have h6 := join_uninit_2 (ab 0) 48 8
      have h7 := join_uninit_2 (ab 0) 56 8
      have h8 := join_uninit_2 (ab 0) 64 8
      rw [← h8, ← h7, ← h6, ← h5, ← h4, ← h3, ← h2, ← h1]; sep_perm
    have hjoin_ab472_1928 :
        (ptsToUninit (ab 0 + 472#64) 696 ∗ ptsToUninit (ab 0 + 1168#64) 8 ∗ ptsToUninit (ab 0 + 1176#64) 8 ∗
         ptsToUninit (ab 0 + 1184#64) 8 ∗ ptsToUninit (ab 0 + 1192#64) 8 ∗ ptsToUninit (ab 0 + 1200#64) 8 ∗
         ptsToUninit (ab 0 + 1208#64) 8 ∗ ptsToUninit (ab 0 + 1216#64) 8 ∗ ptsToUninit (ab 0 + 1224#64) 1120 ∗
         ptsToUninit (ab 0 + 2344#64) 8 ∗ ptsToUninit (ab 0 + 2352#64) 48) ⊢
          ptsToUninit (ab 0 + 472#64) 1928 := by
      have h1 := join_uninit_2 (ab 0 + 472#64) 696 8
      have h2 := join_uninit_2 (ab 0 + 472#64) 704 8
      have h3 := join_uninit_2 (ab 0 + 472#64) 712 8
      have h4 := join_uninit_2 (ab 0 + 472#64) 720 8
      have h5 := join_uninit_2 (ab 0 + 472#64) 728 8
      have h6 := join_uninit_2 (ab 0 + 472#64) 736 8
      have h7 := join_uninit_2 (ab 0 + 472#64) 744 8
      have h8 := join_uninit_2 (ab 0 + 472#64) 752 1120
      have h9 := join_uninit_2 (ab 0 + 472#64) 1872 8
      have h10 := join_uninit_2 (ab 0 + 472#64) 1880 48
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      rw [← h10, ← h9, ← h8, ← h7, ← h6, ← h5, ← h4, ← h3, ← h2, ← h1]; sep_perm
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 (ab 0) .full mkBuf' ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
      ptsToU64 (ab 0 + 16#64) .full infoBuf ∗ ptsToU64 (ab 0 + 24#64) .full dkBuf ∗
      ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 decCap) ∗ ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 dkCap) ∗
      ptsToU64 (ab 0 + 48#64) .full macBuf ∗ ptsToU64 (ab 0 + 56#64) .full ct1Buf ∗
      ptsToUninit (ab 0 + 64#64) 8 ∗
      ptsToUninit (ab 0 + 472#64) 696 ∗
      ptsToU64 (ab 0 + 1168#64) .full (BitVec.ofNat 64 rkCap') ∗ ptsToU64 (ab 0 + 1176#64) .full rkBuf' ∗
      ptsToU64 (ab 0 + 1184#64) .full (BitVec.ofNat 64 auth'.rootKey.length) ∗ ptsToU64 (ab 0 + 1192#64) .full (BitVec.ofNat 64 mkCap') ∗
      ptsToU64 (ab 0 + 1200#64) .full mkBuf' ∗ ptsToU64 (ab 0 + 1208#64) .full (BitVec.ofNat 64 auth'.macKey.length) ∗
      ptsToU64 (ab 0 + 1216#64) .full (BitVec.ofNat 64 ct1Cap) ∗
      ptsToUninit (ab 0 + 1224#64) 1120 ∗
      ptsToU64 (ab 0 + 2344#64) .full (BitVec.ofNat 64 infoCap) ∗
      ptsToUninit (ab 0 + 2352#64) 48 ∗ _) ?_
    ipm enter as [hS0, hS8, hS16, hS24, hS32, hS40, hS48, hS56, hS64, hU472,
      hRkCap, hRkBuf, hRkLen, hMkCap, hMkBuf, hMkLen, hCt1Cap, hU1224, hInfoCap, hU2352, hRest]
    ipm update hS0u consuming hS0 by ptsToU64_reclaim_8 _ _
    ipm update hS16u consuming hS16 by ptsToU64_reclaim_8 _ _
    ipm update hS24u consuming hS24 by ptsToU64_reclaim_8 _ _
    ipm update hS32u consuming hS32 by ptsToU64_reclaim_8 _ _
    ipm update hS40u consuming hS40 by ptsToU64_reclaim_8 _ _
    ipm update hS48u consuming hS48 by ptsToU64_reclaim_8 _ _
    ipm update hS56u consuming hS56 by ptsToU64_reclaim_8 _ _
    ipm have hAb0_72 consuming [hS0u, hS8, hS16u, hS24u, hS32u, hS40u, hS48u, hS56u, hS64] by hjoin_ab0_72
    ipm update hRkCapU consuming hRkCap by ptsToU64_reclaim_8 _ _
    ipm update hRkBufU consuming hRkBuf by ptsToU64_reclaim_8 _ _
    ipm update hRkLenU consuming hRkLen by ptsToU64_reclaim_8 _ _
    ipm update hMkCapU consuming hMkCap by ptsToU64_reclaim_8 _ _
    ipm update hMkBufU consuming hMkBuf by ptsToU64_reclaim_8 _ _
    ipm update hMkLenU consuming hMkLen by ptsToU64_reclaim_8 _ _
    ipm update hCt1CapU consuming hCt1Cap by ptsToU64_reclaim_8 _ _
    ipm update hInfoCapU consuming hInfoCap by ptsToU64_reclaim_8 _ _
    ipm have hAb472_1928 consuming [hU472, hRkCapU, hRkBufU, hRkLenU, hMkCapU, hMkBufU, hMkLenU, hCt1CapU, hU1224, hInfoCapU, hU2352] by hjoin_ab472_1928
    ipm exit
    prog_ext_call! (ext_free deps ct2Buf 128 paCur saCur) => _
    prog_pure
    change _ ⊢ (ct2Ctx deps ab tailPost).wpBlk 53
      [v64 (BitVec.ofNat 64 decCap), v64 outPtr, v64 (ab 0 + 496#64), v64 decBuf, v64 3#64]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit outPtr 0x1f8 ∗
       ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
       ptsToUninit (ab 0) 72 ∗
       PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1 ∗ ptsToUninit (ab 0 + 472#64) 1928 ∗
       (if decCap = 0 then emp else ptsToUninit decBuf decCap ∗ m.Block decBuf decCap) ∗
       m.Heap paCur saCur ∗ ctx ∗ roCell) ∗ □ emp) ?_
    exact sep_drop_pers_emp (hB53 paCur saCur hpaCur hsaCur)
  -- B50: branch mac.length == 0 -> B52 | B51
  by_cases hm0 : mac.length = 0
  · simp only [hm0, ↓reduceIte]
    prog_branch_fast
    exact Entails.trans (by sep_perm) (sep_drop_pers_emp hB52)
  · simp only [hm0, ↓reduceIte]
    prog_branch_fast
    -- B51: free macBuf (mac.length) -> B52
    prog_enter; prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo macBuf .full mac ∗ _) ?_
    ipm enter as [hMac, hRest]
    ipm update hMacU consuming hMac by ptsTo_uninit_of_full macBuf mac
    ipm exit
    prog_ext_call! (ext_free deps macBuf mac.length paCur saCur) => _
    · exact ⟨rfl, hmac_ok hm0⟩
    change _ ⊢ (ct2Ctx deps ab tailPost).wpBlk 52
      [v64 (BitVec.ofNat 64 decCap), v64 outPtr, v64 (ab 0 + 496#64), v64 decBuf, v64 ct2Buf]
    exact Entails.trans (by sep_perm) (sep_drop_pers_emp2 hB52)

/-! ## 4. MAC-OK Output Assembly Tail (`B57..B70 -> B54/B55`) -/

private theorem list_take15_drop9_eq (l : List (BitVec 8)) :
    (l.drop 9).take 15 ++ (l.drop 24).take 8 = (l.drop 9).take 16 ++ (l.drop 25).take 7 := by
  have h1 : (l.drop 9).take 16 = (l.drop 9).take 15 ++ ((l.drop 24).take 1) := by
    have := List.take_add (i := 15) (j := 1) (l := l.drop 9)
    simpa [List.drop_drop] using this
  have h2 : (l.drop 24).take 8 = (l.drop 24).take 1 ++ (l.drop 25).take 7 := by
    have := List.take_add (i := 1) (j := 7) (l := l.drop 24)
    simpa [List.drop_drop] using this
  rw [h1, h2, List.append_assoc]

private theorem list_drop1_take8_eq (l : List (BitVec 8)) :
    ((l.drop 24).take 8).drop 1 = (l.drop 25).take 7 := by
  simp [List.drop_take, List.drop_drop]

private theorem ct2_materialize_load
    {A : ProofLib.V4.V4Arch SepProp} (hL : A.logic = AtomSep.IPM.instIpmLogicAtomSep)
    {ext : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : ProofLib.V4.MemW} {addrVar : ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    (addr : BitVec 64) (len : Nat) {R : SepProp}
    (hk : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ R) ⊢ ProofLib.V4.wpOps A .erased ext cfg ab onExit (.load w addrVar :: rest) env k) :
    (ptsToUninit addr len ∗ R) ⊢ ProofLib.V4.wpOps A .erased ext cfg ab onExit (.load w addrVar :: rest) env k := by
  have : AtomSep.IPM.ElimUninit (ProofLib.V4.wpOps A .erased ext cfg ab onExit (.load w addrVar :: rest) env k) := by
    have hE := ProofLib.Core.V5.instElimUninitWpOpsLoad A ext cfg ab onExit w addrVar rest env k
    rw [hL] at hE
    exact hE
  ipm enter as [hU, hR]
  ipm update [exists bs, [pure hbs, hBs]] from hyp hU
  ipm exit
  exact Entails.trans (by simp only [AtomSep.pers_emp, emp_sepConj]; sep_perm) (hk bs hbs)

set_option maxRecDepth 2000 in
private theorem ek_ct2_b69_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr decBuf newSckaBuf : BitVec 64) (ep : Epoch)
    (decCap : Nat) (b8 : BitVec 8)
    (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp)
    (R : SepProp)
    (hdec_63 : decCap < 2 ^ 63)
    (hB55 : decCap = 0 →
      (ptsToU8 (outPtr + 0x10#64) .full b8 ∗
       ptsTo (outPtr + 0xf8#64) .full (leBytes128 0#128) ∗
       ptsTo (outPtr + 0x128#64) .full (leBytes128 0#128) ∗
       ptsTo (outPtr + 0x158#64) .full (leBytes128 0#128) ∗
       ptsToU64 (outPtr + 0x178#64) .full 0#64 ∗ ptsToU64 (outPtr + 0x180#64) .full 2#64 ∗
       ptsTo (outPtr + 0x188#64) .full (leBytes128 0#128) ∗
       ptsToU64 (outPtr + 0x198#64) .full 2#64 ∗ ptsTo (outPtr + 0x1a0#64) .full (leBytes128 0#128) ∗
       ptsToU64 (outPtr + 0x1b0#64) .full 2#64 ∗
       ptsTo (outPtr + 0x1b8#64) .full (leBytes128 (48#64 ++ 0#64)) ∗
       ptsToU8 (outPtr + 0x1c8#64) .full 0#8 ∗
       ptsToU64 (outPtr + 0x1d0#64) .full 32#64 ∗ ptsToU64 (outPtr + 0x1d8#64) .full newSckaBuf ∗
       ptsToU64 (outPtr + 0x1e0#64) .full 32#64 ∗ ptsToU64 (outPtr + 0x1e8#64) .full ep ∗ R) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 55 [])
    (hB54 : decCap ≠ 0 →
      (ptsToU8 (outPtr + 0x10#64) .full b8 ∗
       ptsTo (outPtr + 0xf8#64) .full (leBytes128 0#128) ∗
       ptsTo (outPtr + 0x128#64) .full (leBytes128 0#128) ∗
       ptsTo (outPtr + 0x158#64) .full (leBytes128 0#128) ∗
       ptsToU64 (outPtr + 0x178#64) .full 0#64 ∗ ptsToU64 (outPtr + 0x180#64) .full 2#64 ∗
       ptsTo (outPtr + 0x188#64) .full (leBytes128 0#128) ∗
       ptsToU64 (outPtr + 0x198#64) .full 2#64 ∗ ptsTo (outPtr + 0x1a0#64) .full (leBytes128 0#128) ∗
       ptsToU64 (outPtr + 0x1b0#64) .full 2#64 ∗
       ptsTo (outPtr + 0x1b8#64) .full (leBytes128 (48#64 ++ 0#64)) ∗
       ptsToU8 (outPtr + 0x1c8#64) .full 0#8 ∗
       ptsToU64 (outPtr + 0x1d0#64) .full 32#64 ∗ ptsToU64 (outPtr + 0x1d8#64) .full newSckaBuf ∗
       ptsToU64 (outPtr + 0x1e0#64) .full 32#64 ∗ ptsToU64 (outPtr + 0x1e8#64) .full ep ∗ R) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 54 [v64 (BitVec.ofNat 64 decCap), v64 decBuf]) :
    (ptsToUninit (outPtr + 0x10#64) 1 ∗
     ptsToUninit (outPtr + 0xf8#64) 16 ∗
     ptsToUninit (outPtr + 0x128#64) 16 ∗
     ptsToUninit (outPtr + 0x158#64) 16 ∗
     ptsToUninit (outPtr + 0x178#64) 81 ∗
     ptsToUninit (outPtr + 0x1d0#64) 32 ∗ R) ⊢
      (ct2Ctx deps ab tailPost).wpBlk 69
        [v64 (BitVec.ofNat 64 decCap), v64 outPtr, v64 decBuf, v64 ep, v64 2#64,
         v64 ((b8.zeroExtend 32).zeroExtend 64), v64 newSckaBuf, Val.v128 0#128] := by
  prog_enter; dsimp only [ct2Ctx]
  prog_alloca_split (outPtr + 0x178#64) into [8, 8, 16, 8, 16, 8, 16, 1]
  prog_alloca_split (outPtr + 0x1d0#64) into [8, 8, 8, 8]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  conv_lhs =>
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64, ProofLib.V4.Val.as128, ProofLib.V4.Val.asInt, v64]
  have htr : BitVec.truncate 8 (BitVec.zeroExtend 64 (b8.zeroExtend 32)) = b8 := by bv_solve
  have h48_128 : (885443715538058477568#128 : BitVec 128) = (48#64 ++ 0#64) := by decide +kernel
  conv_lhs => simp only [htr, h48_128, ↓reduceDIte, BitVec.add_assoc, BitVec.reduceAdd]
  by_cases hc0 : decCap = 0
  · subst hc0
    prog_branch_false by decide
    prog_enter; dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm]
    exact Entails.trans (by unfold ptsToU64 ptsToU8; sep_perm) (hB55 rfl)
  · have hne : BitVec.ofNat 64 decCap ≠ 0#64 := by
      intro h; apply hc0
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    prog_branch_fast
    exact Entails.trans (by unfold ptsToU64 ptsToU8; sep_perm) (hB54 hc0)

private theorem ek_ct2_b68_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr decBuf newSckaBuf : BitVec 64) (ep : Epoch)
    (decCap : Nat) (authBs' : List (BitVec 8))
    (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp)
    (R : SepProp)
    (hauth_len : authBs'.length = 48)
    (hB69 :
      (ptsToU64 outPtr .full vecNoneNicheWord ∗
       ptsToU64 (outPtr + 8#64) .full (word64OfBytesLE (authBs'.take 8) 0) ∗
       ptsTo (outPtr + 17#64) .full ((leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)).take 15) ∗
       ptsToU64 (outPtr + 32#64) .full (word64OfBytesLE ((authBs'.drop 24).take 8) 0) ∗
       ptsTo (outPtr + 40#64) .full (leBytes128 (word128OfBytesLE (authBs'.drop 32) 0)) ∗
       ptsToU64 (outPtr + 0x38#64) .full (ep + 1#64) ∗
       ptsTo (outPtr + 0x40#64) .full (leBytes128 (2#64 ++ 0#64)) ∗
       ptsTo (outPtr + 0x50#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0x60#64) .full 2#64 ∗
       ptsTo (outPtr + 0x68#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0x78#64) .full 2#64 ∗
       ptsTo (outPtr + 0x80#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0x90#64) .full 2#64 ∗
       ptsTo (outPtr + 0x98#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0xa8#64) .full 2#64 ∗
       ptsTo (outPtr + 0xb0#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0xc0#64) .full 2#64 ∗
       ptsTo (outPtr + 0xc8#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0xd8#64) .full 2#64 ∗
       ptsTo (outPtr + 0xe0#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0xf0#64) .full 2#64 ∗
       ptsTo (outPtr + 0x108#64) .full (leBytes128 (0#64 ++ 2#64)) ∗
       ptsTo (outPtr + 0x118#64) .full (leBytes128 (2#64 ++ 0#64)) ∗
       ptsTo (outPtr + 0x138#64) .full (leBytes128 (0#64 ++ 2#64)) ∗
       ptsTo (outPtr + 0x148#64) .full (leBytes128 (2#64 ++ 0#64)) ∗
       ptsTo (outPtr + 0x168#64) .full (leBytes128 (0#64 ++ 2#64)) ∗
       ptsToUninit (ab 0) 8 ∗
       ptsToUninit (ab 0 + 8#64) 8 ∗
       ptsToUninit (ab 0 + 496#64) 32 ∗
       ptsToUninit (ab 0 + 528#64) 39 ∗
       ptsToUninit (ab 0 + 576#64) 16 ∗
       ptsToUninit (ab 0 + 592#64) 16 ∗
       ptsToUninit (ab 0 + 608#64) 24 ∗
       ptsToUninit (ab 0 + 1152#64) 16 ∗
       ptsToUninit (ab 0 + 1168#64) 16 ∗
       ptsToUninit (ab 0 + 1216#64) 16 ∗
       ptsToUninit (ab 0 + 1248#64) 16 ∗
       ptsToUninit (ab 0 + 2208#64) 16 ∗
       ptsToUninit (ab 0 + 2344#64) 16 ∗ R) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 69
          [v64 (BitVec.ofNat 64 decCap), v64 outPtr, v64 decBuf, v64 ep, v64 2#64,
           v64 ((((authBs'.drop 8).take 1).headD 0#8).zeroExtend 32 |>.zeroExtend 64),
           v64 newSckaBuf, Val.v128 0#128]) :
    (ptsToU64 (ab 0) .full (ep + 1#64) ∗
     ptsToU64 (ab 0 + 8#64) .full (word64OfBytesLE (authBs'.take 8) 0) ∗
     ptsToUninit (ab 0 + 496#64) 32 ∗
     ptsTo (ab 0 + 528#64) .full (authBs'.drop 9) ∗
     ptsToUninit (ab 0 + 576#64) 16 ∗
     ptsToUninit (ab 0 + 592#64) 16 ∗
     ptsToUninit (ab 0 + 608#64) 24 ∗
     ptsToUninit (ab 0 + 1152#64) 16 ∗
     ptsToUninit (ab 0 + 1168#64) 16 ∗
     ptsToUninit (ab 0 + 1216#64) 16 ∗
     ptsToUninit (ab 0 + 1248#64) 16 ∗
     ptsToUninit (ab 0 + 2208#64) 16 ∗
     ptsToUninit (ab 0 + 2344#64) 16 ∗
     ptsToUninit outPtr 16 ∗
     ptsToUninit (outPtr + 17#64) 23 ∗
     ptsToUninit (outPtr + 40#64) 208 ∗
     ptsToUninit (outPtr + 0x108#64) 32 ∗
     ptsToUninit (outPtr + 0x138#64) 32 ∗
     ptsToUninit (outPtr + 0x168#64) 16 ∗ R) ⊢
      (ct2Ctx deps ab tailPost).wpBlk 68
        [v64 (BitVec.ofNat 64 decCap), v64 (ab 0 + 2400#64), v64 outPtr, v64 (ab 0 + 496#64),
         v64 decBuf, v64 ep,
         v64 ((((authBs'.drop 8).take 1).headD 0#8).zeroExtend 32 |>.zeroExtend 64),
         v64 newSckaBuf, v64 (word64OfBytesLE (authBs'.take 8) 0)] := by
  prog_enter; dsimp only [ct2Ctx]
  prog_alloca_split (ab 0 + 496#64) into [16, 7, 9]
  prog_alloca_split (ab 0 + 576#64) into [8, 8]
  prog_alloca_split (ab 0 + 592#64) into [8, 8]
  prog_alloca_split (ab 0 + 608#64) into [16, 7, 1]
  prog_alloca_split (ab 0 + 1168#64) into [8, 8]
  prog_alloca_split (ab 0 + 1216#64) into [8, 8]
  prog_alloca_split (ab 0 + 1248#64) into [8, 8]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have ha9_len : (authBs'.drop 9).length = 39 := by simp [hauth_len]
  have ha9_s1 : ptsTo (ab 0 + 528#64) .full (authBs'.drop 9) =
      (ptsTo (ab 0 + 528#64) .full ((authBs'.drop 9).take 15) ∗
       ptsToU64 (ab 0 + 543#64) .full (word64OfBytesLE ((authBs'.drop 24).take 8) 0) ∗
       ptsTo (ab 0 + 551#64) .full (leBytes128 (word128OfBytesLE (authBs'.drop 32) 0))) := by
    unfold ptsToU64
    rw [leBytes64_eq_self _ (by simp [hauth_len]), leBytes128_eq_self _ (by simp [hauth_len])]
    have hcat : (authBs'.drop 9).take 15 ++ ((authBs'.drop 24).take 8 ++ authBs'.drop 32) = authBs'.drop 9 := by
      have h1 : (authBs'.drop 24).take 8 ++ authBs'.drop 32 = authBs'.drop 24 := by
        have := List.take_append_drop 8 (authBs'.drop 24); simpa [List.drop_drop] using this
      rw [h1]
      have := List.take_append_drop 15 (authBs'.drop 9); simpa [List.drop_drop] using this
    conv_lhs => rw [← hcat]
    rw [ptsTo_append (by simp [hauth_len]), ptsTo_append (by simp [hauth_len])]
    simp only [List.length_take, List.length_drop, hauth_len, Nat.reduceSub,
      Nat.min_eq_left (by decide : 15 ≤ 39), Nat.min_eq_left (by decide : 8 ≤ 24),
      BitVec.add_assoc, BitVec.reduceAdd]
  have ha9_s2 : ptsTo (ab 0 + 528#64) .full (authBs'.drop 9) =
      (ptsTo (ab 0 + 528#64) .full (leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)) ∗
       ptsTo (ab 0 + 544#64) .full (authBs'.drop 25)) := by
    rw [leBytes128_eq_self _ (by simp [hauth_len])]
    have h := ptsTo_append (addr := ab 0 + 528#64) (dq := .full)
      (bs1 := (authBs'.drop 9).take 16) (bs2 := (authBs'.drop 9).drop 16) (by simp [hauth_len])
    rw [List.take_append_drop, show ((authBs'.drop 9).take 16).length = 16 by simp [ha9_len], List.drop_drop] at h
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  -- Step 1 [0..3]: pure-run + ld.w64[ab+543] + pure-run (3 batches)
  conv_lhs => rw [ha9_s1]
  prog_steps_block 3
  -- Step 2 [4..6]: ld.w128[ab+528] + pure-run (2 batches)
  conv_lhs => rw [← ha9_s1, ha9_s2]
  prog_steps_block 2
  -- Re-slice `ab+496` (16B) + `ab+512` (7B) -> `ab+496` (15B) + `ab+511` (8B) for [15] `st.w64[ab+511]`
  have hab496_15_8 :
      (ptsToUninit (ab 0 + 496#64) 16 ∗ ptsToUninit (ab 0 + 512#64) 7) =
      (ptsToUninit (ab 0 + 496#64) 15 ∗ ptsToUninit (ab 0 + 511#64) 8) := by
    have h1 := AtomSep.ptsToUninit_split (ab 0 + 496#64) 16 7 (by omega)
    have h2 := AtomSep.ptsToUninit_split (ab 0 + 496#64) 15 8 (by omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
    rw [← h1, h2]
  conv_lhs => rw [← ha9_s2, ha9_s1]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToUninit (ab 0 + 496#64) 16 ∗ ptsToUninit (ab 0 + 512#64) 7) ∗ _) ?_
  conv_lhs => rw [hab496_15_8]
  -- Step 3 [7..15]: ld.w128[ab+551], pure-run, st.w64[ab+600]:=0, st.w64[ab+511] (4 batches)
  prog_steps_block 4
  conv_lhs => dsimp only [ProofLib.V4.Val.encodeLE]
  have hsplit_511 :
      ptsTo (ab 0 + 511#64) .full (leBytes64 (word64OfBytesLE ((authBs'.drop 24).take 8) 0)) =
      (ptsTo (ab 0 + 511#64) .full ((leBytes64 (word64OfBytesLE ((authBs'.drop 24).take 8) 0)).take 1) ∗
       ptsTo (ab 0 + 512#64) .full ((leBytes64 (word64OfBytesLE ((authBs'.drop 24).take 8) 0)).drop 1)) := by
    have h := ptsTo_append (addr := ab 0 + 511#64) (dq := .full)
      (bs1 := (leBytes64 (word64OfBytesLE ((authBs'.drop 24).take 8) 0)).take 1)
      (bs2 := (leBytes64 (word64OfBytesLE ((authBs'.drop 24).take 8) 0)).drop 1) (by simp)
    rw [List.take_append_drop, show ((leBytes64 (word64OfBytesLE ((authBs'.drop 24).take 8) 0)).take 1).length = 1 by simp] at h
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  have hjoin_496_16 :
      (ptsToUninit (ab 0 + 496#64) 15 ∗ ptsToUninit (ab 0 + 511#64) 1) = ptsToUninit (ab 0 + 496#64) 16 := by
    have h := join_uninit_2 (ab 0 + 496#64) 15 1
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  conv_lhs => rw [hsplit_511]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (ab 0 + 511#64) .full ((leBytes64 (word64OfBytesLE ((authBs'.drop 24).take 8) 0)).take 1) ∗
    ptsToUninit (ab 0 + 496#64) 15 ∗ _) ?_
  ipm enter as [h511_1, h496_15, hRest]
  ipm update h511_u1 consuming h511_1 by
    ptsTo_reclaim_len (ab 0 + 511#64) ((leBytes64 (word64OfBytesLE ((authBs'.drop 24).take 8) 0)).take 1) 1 (by simp)
  ipm have h496_u16 consuming [h496_15, h511_u1] by hjoin_496_16
  ipm exit
  -- Step 4 [16..19]: st.w128[ab+496], ld.w128[ab+496], pure-run (3 batches)
  prog_steps_block 3
  have ht496_s :
      (ptsTo (ab 0 + 496#64) .full (leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)) ∗
       ptsTo (ab 0 + 512#64) .full ((leBytes64 (word64OfBytesLE ((authBs'.drop 24).take 8) 0)).drop 1)) =
      (ptsTo (ab 0 + 496#64) .full ((authBs'.drop 9).take 15) ∗
       ptsToU64 (ab 0 + 511#64) .full (word64OfBytesLE ((authBs'.drop 24).take 8) 0)) := by
    rw [leBytes128_eq_self _ (by simp [hauth_len]),
        leBytes64_eq_self _ (by simp [hauth_len])]
    have h1 := ptsTo_join_16_7 (ab 0 + 496#64) ((authBs'.drop 9).take 16)
      (((authBs'.drop 24).take 8).drop 1) (by simp [hauth_len]) (by simp [hauth_len])
    have h2 := ptsTo_join_15_8 (ab 0 + 496#64) ((authBs'.drop 9).take 15)
      (word64OfBytesLE ((authBs'.drop 24).take 8) 0) (by simp [hauth_len])
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
    rw [h1, h2, leBytes64_eq_self _ (by simp [hauth_len]), list_drop1_take8_eq, list_take15_drop9_eq]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (ab 0 + 496#64) .full (leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)) ∗
     ptsTo (ab 0 + 512#64) .full ((leBytes64 (word64OfBytesLE ((authBs'.drop 24).take 8) 0)).drop 1)) ∗ _) ?_
  conv_lhs => rw [ht496_s]
  -- Step 5 [20..31]: ld.w64[ab+511], pure-run, st.w128[ab+1152], st.w64[ab+592]:=0, st.w128[ab+608] (5 batches)
  prog_steps_block 5
  conv_lhs => dsimp only [ProofLib.V4.Val.encodeLE]
  have hsplit_608 :
      ptsTo (ab 0 + 608#64) .full (leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)) =
      (ptsTo (ab 0 + 608#64) .full ((leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)).take 15) ∗
       ptsTo (ab 0 + 623#64) .full ((leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)).drop 15)) := by
    have h := ptsTo_append (addr := ab 0 + 608#64) (dq := .full)
      (bs1 := (leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)).take 15)
      (bs2 := (leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)).drop 15) (by simp)
    rw [List.take_append_drop, show ((leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)).take 15).length = 15 by simp] at h
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  have hjoin_623 :
      (ptsToUninit (ab 0 + 623#64) 1 ∗ ptsToUninit (ab 0 + 624#64) 7) = ptsToUninit (ab 0 + 623#64) 8 := by
    have h := join_uninit_2 (ab 0 + 623#64) 1 7
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  conv_lhs => rw [hsplit_608]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (ab 0 + 623#64) .full ((leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)).drop 15) ∗
    ptsToUninit (ab 0 + 624#64) 7 ∗ _) ?_
  ipm enter as [h623_1, h624, hRest]
  ipm update h623_u1 consuming h623_1 by ptsTo_drop15_reclaim _ _
  ipm have h623_u8 consuming [h623_u1, h624] by hjoin_623
  ipm exit
  -- Step 6 [32]: st.w64[ab+623]
  prog_steps_block 1
  conv_lhs => dsimp only [ProofLib.V4.Val.encodeLE]
  have ht608_s :
      (ptsTo (ab 0 + 608#64) .full ((leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)).take 15) ∗
       ptsToU64 (ab 0 + 623#64) .full (word64OfBytesLE ((authBs'.drop 24).take 8) 0)) =
      (ptsTo (ab 0 + 608#64) .full (leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)) ∗
       ptsTo (ab 0 + 624#64) .full ((authBs'.drop 25).take 7)) := by
    rw [leBytes128_eq_self _ (by simp [hauth_len]),
        List.take_take, Nat.min_eq_left (by decide : 15 ≤ 16)]
    have h1 := ptsTo_join_15_8 (ab 0 + 608#64) ((authBs'.drop 9).take 15)
      (word64OfBytesLE ((authBs'.drop 24).take 8) 0) (by simp [hauth_len])
    have h2 := ptsTo_join_16_7 (ab 0 + 608#64) ((authBs'.drop 9).take 16)
      ((authBs'.drop 25).take 7) (by simp [hauth_len]) (by simp [hauth_len])
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
    rw [h1, h2, leBytes64_eq_self _ (by simp [hauth_len]), list_take15_drop9_eq]
  have hsplit_528_u : ptsToUninit (ab 0 + 528#64) 39 =
      (ptsToUninit (ab 0 + 528#64) 8 ∗ ptsToUninit (ab 0 + 536#64) 8 ∗ ptsToUninit (ab 0 + 544#64) 23) := by
    have h1 := AtomSep.ptsToUninit_split (ab 0 + 528#64) 8 31 (by omega)
    have h2 := AtomSep.ptsToUninit_split (ab 0 + 528#64 + 8#64) 8 23 (by omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
    rw [h1, h2]
  have hz16 : ∀ p : BitVec 64,
      (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 0#64) = ptsTo p .full (leBytes128 0#128) :=
    fun p => (ptsTo_16_zero_to_2x8 p).symm
  have h592 := hz16 (ab 0 + 592#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at h592
  have h1248 := hz16 (ab 0 + 1248#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1248
  have h1168 := hz16 (ab 0 + 1168#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1168
  have h528 := hz16 (ab 0 + 528#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at h528
  have h1216 := hz16 (ab 0 + 1216#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1216
  have h576 := hz16 (ab 0 + 576#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at h576
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (ab 0 + 608#64) .full ((leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)).take 15) ∗
     ptsToU64 (ab 0 + 623#64) .full (word64OfBytesLE ((authBs'.drop 24).take 8) 0)) ∗
    (ptsTo (ab 0 + 528#64) .full ((authBs'.drop 9).take 15) ∗
     ptsToU64 (ab 0 + 543#64) .full (word64OfBytesLE ((authBs'.drop 24).take 8) 0) ∗
     ptsTo (ab 0 + 551#64) .full (leBytes128 (word128OfBytesLE (authBs'.drop 32) 0))) ∗
    (ptsToU64 (ab 0 + 592#64) .full 0#64 ∗ ptsToU64 (ab 0 + 600#64) .full 0#64) ∗ _) ?_
  conv_lhs => rw [ht608_s, ← ha9_s1, h592]
  ipm enter as [[h608_16, h624_7], hA9, h592_16, hRest]
  ipm update hA9_u consuming hA9 by ptsTo_reclaim_len (ab 0 + 528#64) (authBs'.drop 9) 39 ha9_len
  ipm exit
  conv_lhs => rw [hsplit_528_u]
  -- Lazy split of outPtr for Step 7 (`+17 (16,7)`, `+40 (16,8,16,16,152)`)
  prog_alloca_split (outPtr + 17#64) into [16, 7]
  prog_alloca_split (outPtr + 40#64) into [16, 8, 16, 16, 152]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Step 7 [33..60]: 13 batches -> stops at [61] `ld.w128[ab+1248]`
  prog_steps_block 13
  conv_lhs => dsimp only [ProofLib.V4.Val.encodeLE]
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (ab 0 + 1248#64) .full 0#64 ∗ ptsToU64 (ab 0 + 1256#64) .full 0#64) ∗ _) ?_
  conv_lhs => rw [h1248]
  -- Lazy split of outPtr+0x60 (152) -> `[8, 16, 8, 16, 104]` for Step 8 (`+0x68`, `+0x80`)
  prog_alloca_split (outPtr + 0x60#64) into [8, 16, 8, 16, 104]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Step 8 [61..77]: 8 batches -> stops at [78] `ld.w128[ab+1168]`
  prog_steps_block 8
  conv_lhs => dsimp only [ProofLib.V4.Val.encodeLE]
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (ab 0 + 1168#64) .full 0#64 ∗ ptsToU64 (ab 0 + 1176#64) .full 0#64) ∗ _) ?_
  conv_lhs => rw [h1168]
  -- Lazy split of outPtr+0x90 (104) -> `[8, 16, 8, 16, 56]` for Step 9 (`+0x98`) & Step 10 (`+0xb0`)
  prog_alloca_split (outPtr + 0x90#64) into [8, 16, 8, 16, 56]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Step 9 [78..85]: 4 batches -> stops at [86] `ld.w128[ab+528]`
  prog_steps_block 4
  conv_lhs => dsimp only [ProofLib.V4.Val.encodeLE]
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (ab 0 + 528#64) .full 0#64 ∗ ptsToU64 (ab 0 + 536#64) .full 0#64) ∗ _) ?_
  conv_lhs => rw [h528]
  -- Lazy split of outPtr (16) -> `[8, 8]` for Step 10 (`+0x00`, `+0x08`)
  prog_alloca_split outPtr into [8, 8]
  -- Step 10 [86..96]: 5 batches -> stops at [97] `ld.w64[ab+623]`
  prog_steps_block 5
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (ab 0 + 608#64) .full (leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)) ∗
     ptsTo (ab 0 + 624#64) .full ((authBs'.drop 25).take 7)) ∗ _) ?_
  conv_lhs => rw [← ht608_s]
  -- Lazy split of outPtr+0xc0 (56) -> `[8, 16, 8, 16, 8]` for Step 11 (`+0xc8`) & Step 12 (`+0xc0..+0xf0`)
  prog_alloca_split (outPtr + 0xc0#64) into [8, 16, 8, 16, 8]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Step 11 [97..112]: 7 batches -> stops at [113] `st.w64[outPtr+32]`
  prog_steps_block 7
  conv_lhs => dsimp only [ProofLib.V4.Val.encodeLE]
  have hsplit_out11 :
      ptsTo (outPtr + 17#64) .full (leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)) =
      (ptsTo (outPtr + 17#64) .full ((leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)).take 15) ∗
       ptsTo (outPtr + 32#64) .full ((leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)).drop 15)) := by
    have h := ptsTo_append (addr := outPtr + 17#64) (dq := .full)
      (bs1 := (leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)).take 15)
      (bs2 := (leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)).drop 15) (by simp)
    rw [List.take_append_drop, show ((leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)).take 15).length = 15 by simp] at h
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  have hjoin_out20 :
      (ptsToUninit (outPtr + 32#64) 1 ∗ ptsToUninit (outPtr + 33#64) 7) = ptsToUninit (outPtr + 32#64) 8 := by
    have h := join_uninit_2 (outPtr + 32#64) 1 7
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  conv_lhs => rw [hsplit_out11]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (outPtr + 32#64) .full ((leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)).drop 15) ∗
    ptsToUninit (outPtr + 33#64) 7 ∗
    (ptsToU64 (ab 0 + 1216#64) .full 0#64 ∗ ptsToU64 (ab 0 + 1224#64) .full 0#64) ∗ _) ?_
  conv_lhs => rw [h1216]
  ipm enter as [hOut32_1, hOut33, h1216_16, hRest]
  ipm update hOut32_u1 consuming hOut32_1 by ptsTo_drop15_reclaim _ _
  ipm have hOut32_u8 consuming [hOut32_u1, hOut33] by hjoin_out20
  ipm exit
  -- Step 12 [113..155]: 18 batches -> stops at [156] `ld.w128[ab+576]`
  prog_steps_block 18
  conv_lhs => dsimp only [ProofLib.V4.Val.encodeLE]
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (ab 0 + 576#64) .full 0#64 ∗ ptsToU64 (ab 0 + 584#64) .full 0#64) ∗ _) ?_
  conv_lhs => rw [h576]
  -- Step 13 [156..168]: `ld.w128[ab+576]` + pure-run (2 batches) -> stops at [169] `st.w64[outPtr+0xf0]`!
  prog_steps_block 2
  -- Every `ab` scratch cell is now dead! Reclaim all 12 `ab` scratch cells right here before [169] `Op.store`!
  have hjoin_496 : (ptsToUninit (ab 0 + 496#64) 15 ∗ ptsToUninit (ab 0 + 511#64) 8 ∗ ptsToUninit (ab 0 + 519#64) 9) ⊢
      ptsToUninit (ab 0 + 496#64) 32 := by
    have h1 := join_uninit_2 (ab 0 + 496#64) 15 8
    have h2 := join_uninit_2 (ab 0 + 496#64) 23 9
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
    rw [← h2, ← h1]; sep_perm
  have hjoin_528 : (ptsToUninit (ab 0 + 528#64) 16 ∗ ptsToUninit (ab 0 + 544#64) 23) ⊢
      ptsToUninit (ab 0 + 528#64) 39 := by
    have h1 := join_uninit_2 (ab 0 + 528#64) 16 23
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1
    rw [← h1]; exact Entails.rfl
  have hjoin_608 : (ptsToUninit (ab 0 + 608#64) 15 ∗ ptsToUninit (ab 0 + 623#64) 8 ∗ ptsToUninit (ab 0 + 631#64) 1) ⊢
      ptsToUninit (ab 0 + 608#64) 24 := by
    have h1 := join_uninit_2 (ab 0 + 608#64) 15 8
    have h2 := join_uninit_2 (ab 0 + 608#64) 23 1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
    rw [← h2, ← h1]; sep_perm
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 (ab 0) .full (ep + 1#64) ∗
    ptsToU64 (ab 0 + 8#64) .full (word64OfBytesLE (authBs'.take 8) 0) ∗
    ptsTo (ab 0 + 496#64) .full ((authBs'.drop 9).take 15) ∗
    ptsToU64 (ab 0 + 511#64) .full (word64OfBytesLE ((authBs'.drop 24).take 8) 0) ∗
    ptsToUninit (ab 0 + 519#64) 9 ∗
    ptsTo (ab 0 + 528#64) .full (leBytes128 0#128) ∗ ptsToUninit (ab 0 + 544#64) 23 ∗
    ptsTo (ab 0 + 576#64) .full (leBytes128 0#128) ∗
    ptsTo (ab 0 + 592#64) .full (leBytes128 0#128) ∗
    ptsTo (ab 0 + 608#64) .full ((leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)).take 15) ∗
    ptsToU64 (ab 0 + 623#64) .full (word64OfBytesLE ((authBs'.drop 24).take 8) 0) ∗
    ptsToUninit (ab 0 + 631#64) 1 ∗
    ptsTo (ab 0 + 1152#64) .full (leBytes128 (word128OfBytesLE (authBs'.drop 32) 0)) ∗
    ptsTo (ab 0 + 1168#64) .full (leBytes128 0#128) ∗
    ptsTo (ab 0 + 1216#64) .full (leBytes128 0#128) ∗
    ptsTo (ab 0 + 1248#64) .full (leBytes128 0#128) ∗
    ptsTo (ab 0 + 2208#64) .full (leBytes128 0#128) ∗
    ptsTo (ab 0 + 2344#64) .full (leBytes128 0#128) ∗ _) ?_
  ipm enter as [hS0, hS8, h496, h511, hU519, h528, hU544, h576, h592, h608, h623, hU631,
    h1152, h1168, h1216, h1248, h2208, h2344, hRest]
  ipm update hS0u consuming hS0 by ptsToU64_reclaim_8 _ _
  ipm update hS8u consuming hS8 by ptsToU64_reclaim_8 _ _
  ipm update h496u consuming h496 by ptsTo_reclaim_len (ab 0 + 496#64) ((authBs'.drop 9).take 15) 15 (by simp [hauth_len])
  ipm update h511u consuming h511 by ptsToU64_reclaim_8 _ _
  ipm have hAb496 consuming [h496u, h511u, hU519] by hjoin_496
  ipm update h528u consuming h528 by ptsTo_reclaim_len (ab 0 + 528#64) (leBytes128 0#128) 16 (by simp)
  ipm have hAb528 consuming [h528u, hU544] by hjoin_528
  ipm update h576u consuming h576 by ptsTo_reclaim_len (ab 0 + 576#64) (leBytes128 0#128) 16 (by simp)
  ipm update h592u consuming h592 by ptsTo_reclaim_len (ab 0 + 592#64) (leBytes128 0#128) 16 (by simp)
  ipm update h608u consuming h608 by ptsTo_reclaim_len (ab 0 + 608#64) ((leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)).take 15) 15 (by simp)
  ipm update h623u consuming h623 by ptsToU64_reclaim_8 _ _
  ipm have hAb608 consuming [h608u, h623u, hU631] by hjoin_608
  ipm update h1152u consuming h1152 by ptsTo_reclaim_len (ab 0 + 1152#64) (leBytes128 (word128OfBytesLE (authBs'.drop 32) 0)) 16 (by simp)
  ipm update h1168u consuming h1168 by ptsTo_reclaim_len (ab 0 + 1168#64) (leBytes128 0#128) 16 (by simp)
  ipm update h1216u consuming h1216 by ptsTo_reclaim_len (ab 0 + 1216#64) (leBytes128 0#128) 16 (by simp)
  ipm update h1248u consuming h1248 by ptsTo_reclaim_len (ab 0 + 1248#64) (leBytes128 0#128) 16 (by simp)
  ipm update h2208u consuming h2208 by ptsTo_reclaim_len (ab 0 + 2208#64) (leBytes128 0#128) 16 (by simp)
  ipm update h2344u consuming h2344 by ptsTo_reclaim_len (ab 0 + 2344#64) (leBytes128 0#128) 16 (by simp)
  ipm exit
  -- Lazy split of `outPtr+0x108` (32) and `outPtr+0x138` (32) for final 6 stores [169..179]
  prog_alloca_split (outPtr + 0x108#64) into [16, 16]
  prog_alloca_split (outPtr + 0x138#64) into [16, 16]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  conv_lhs =>
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64, ProofLib.V4.Val.as128, v64]
  have h2_hi : (0x00000000000000020000000000000000#128 : BitVec 128) = (2#64 ++ 0#64) := by decide +kernel
  have h2_lo : (2#128 : BitVec 128) = (0#64 ++ 2#64) := by decide +kernel
  have hdec0 : ProofLib.V4.Val.decodeLE ProofLib.V4.MemW.w128
      (List.take ProofLib.V4.MemW.w128.bytes (List.drop 0 (leBytes128 0#128))) = Val.v128 0#128 := by decide +kernel
  conv_lhs =>
    simp only [hdec0, h2_hi, h2_lo, AtomSep.pers_emp, sepConj_emp, emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd]
  conv_rhs => simp only [hdec0]
  refine Entails.trans ?_ hB69
  unfold ptsToU64 vecNoneNicheWord; sep_perm

private theorem ct2_b67_ho_join (outPtr : BitVec 64) {authBs' : List (BitVec 8)}
    (hauth_len : authBs'.length = 48) :
    (ptsToU64 (outPtr + 8#64) .full (word64OfBytesLE (authBs'.take 8) 0) ∗
     ptsToU8 (outPtr + 16#64) .full (((authBs'.drop 8).take 1).headD 0#8) ∗
     ptsTo (outPtr + 17#64) .full ((leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)).take 15) ∗
     ptsToU64 (outPtr + 32#64) .full (word64OfBytesLE ((authBs'.drop 24).take 8) 0) ∗
     ptsTo (outPtr + 40#64) .full (leBytes128 (word128OfBytesLE (authBs'.drop 32) 0))) =
    ptsTo (outPtr + 8#64) .full authBs' := by
  unfold ptsToU64 ptsToU8
  rw [leBytes64_eq_self _ (by simp [hauth_len]),
      leBytes128_eq_self _ (by simp [hauth_len]),
      List.take_take, Nat.min_eq_left (by decide : 15 ≤ 16),
      leBytes64_eq_self _ (by simp [hauth_len]),
      leBytes128_eq_self _ (by simp [hauth_len])]
  have hb8 : [((authBs'.drop 8).take 1).headD 0#8] = (authBs'.drop 8).take 1 := by
    have hne : authBs'.drop 8 ≠ [] := by intro h; have := congrArg List.length h; simp [hauth_len] at this
    cases h : authBs'.drop 8 with
    | nil => exact absurd h hne
    | cons x xs => rfl
  rw [hb8]
  have hcat : authBs'.take 8 ++ ((authBs'.drop 8).take 1 ++
      ((authBs'.drop 9).take 15 ++ ((authBs'.drop 24).take 8 ++ authBs'.drop 32))) = authBs' := by
    have h4 : (authBs'.drop 24).take 8 ++ authBs'.drop 32 = authBs'.drop 24 := by
      have := List.take_append_drop 8 (authBs'.drop 24); simpa [List.drop_drop] using this
    have h3 : (authBs'.drop 9).take 15 ++ authBs'.drop 24 = authBs'.drop 9 := by
      have := List.take_append_drop 15 (authBs'.drop 9); simpa [List.drop_drop] using this
    have h2 : (authBs'.drop 8).take 1 ++ authBs'.drop 9 = authBs'.drop 8 := by
      have := List.take_append_drop 1 (authBs'.drop 8); simpa [List.drop_drop] using this
    rw [h4, h3, h2, List.take_append_drop]
  conv_rhs => rw [← hcat]
  rw [ptsTo_append (by simp [hauth_len]), ptsTo_append (by simp [hauth_len]),
      ptsTo_append (by simp [hauth_len]), ptsTo_append (by simp [hauth_len])]
  simp only [List.length_take, List.length_drop, hauth_len, Nat.reduceSub,
    Nat.min_eq_left (by decide : 8 ≤ 48), Nat.min_eq_left (by decide : 1 ≤ 40),
    Nat.min_eq_left (by decide : 15 ≤ 39), Nat.min_eq_left (by decide : 8 ≤ 24),
    BitVec.add_assoc, BitVec.reduceAdd]

private theorem ct2_b67_dec48_fold {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr : BitVec 64) (pad7 : List (BitVec 8))
    (hout_bnd : outPtr.toNat + 0x1f8 ≤ 2 ^ 64) (hpad7 : pad7.length = 7) :
    (ptsTo (outPtr + 0x40#64) .full (leBytes128 (2#64 ++ 0#64)) ∗
     ptsTo (outPtr + 0x50#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0x60#64) .full 2#64 ∗
     ptsTo (outPtr + 0x68#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0x78#64) .full 2#64 ∗
     ptsTo (outPtr + 0x80#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0x90#64) .full 2#64 ∗
     ptsTo (outPtr + 0x98#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0xa8#64) .full 2#64 ∗
     ptsTo (outPtr + 0xb0#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0xc0#64) .full 2#64 ∗
     ptsTo (outPtr + 0xc8#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0xd8#64) .full 2#64 ∗
     ptsTo (outPtr + 0xe0#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0xf0#64) .full 2#64 ∗
     ptsTo (outPtr + 0xf8#64) .full (leBytes128 0#128) ∗
     ptsTo (outPtr + 0x108#64) .full (leBytes128 (0#64 ++ 2#64)) ∗
     ptsTo (outPtr + 0x118#64) .full (leBytes128 (2#64 ++ 0#64)) ∗
     ptsTo (outPtr + 0x128#64) .full (leBytes128 0#128) ∗
     ptsTo (outPtr + 0x138#64) .full (leBytes128 (0#64 ++ 2#64)) ∗
     ptsTo (outPtr + 0x148#64) .full (leBytes128 (2#64 ++ 0#64)) ∗
     ptsTo (outPtr + 0x158#64) .full (leBytes128 0#128) ∗
     ptsTo (outPtr + 0x168#64) .full (leBytes128 (0#64 ++ 2#64)) ∗
     ptsToU64 (outPtr + 0x178#64) .full 0#64 ∗ ptsToU64 (outPtr + 0x180#64) .full 2#64 ∗
     ptsTo (outPtr + 0x188#64) .full (leBytes128 0#128) ∗
     ptsToU64 (outPtr + 0x198#64) .full 2#64 ∗ ptsTo (outPtr + 0x1a0#64) .full (leBytes128 0#128) ∗
     ptsToU64 (outPtr + 0x1b0#64) .full 2#64 ∗
     ptsTo (outPtr + 0x1b8#64) .full (leBytes128 (48#64 ++ 0#64)) ∗
     ptsToU8 (outPtr + 0x1c8#64) .full 0#8 ∗ ptsTo (outPtr + 0x1c9#64) .full pad7) ⊢
      PolyDecoderOwn m.Block (outPtr + 0x40#64) .full (emptyPolyDecoder 48) := by
  rw [ptsTo_16_const_to_2x8 (outPtr + 0x40#64) 0#64 2#64,
      ptsTo_16_zero_to_2x8 (outPtr + 0x50#64), ptsTo_16_zero_to_2x8 (outPtr + 0x68#64),
      ptsTo_16_zero_to_2x8 (outPtr + 0x80#64), ptsTo_16_zero_to_2x8 (outPtr + 0x98#64),
      ptsTo_16_zero_to_2x8 (outPtr + 0xb0#64), ptsTo_16_zero_to_2x8 (outPtr + 0xc8#64),
      ptsTo_16_zero_to_2x8 (outPtr + 0xe0#64), ptsTo_16_zero_to_2x8 (outPtr + 0xf8#64),
      ptsTo_16_const_to_2x8 (outPtr + 0x108#64) 2#64 0#64,
      ptsTo_16_const_to_2x8 (outPtr + 0x118#64) 0#64 2#64,
      ptsTo_16_zero_to_2x8 (outPtr + 0x128#64),
      ptsTo_16_const_to_2x8 (outPtr + 0x138#64) 2#64 0#64,
      ptsTo_16_const_to_2x8 (outPtr + 0x148#64) 0#64 2#64,
      ptsTo_16_zero_to_2x8 (outPtr + 0x158#64),
      ptsTo_16_const_to_2x8 (outPtr + 0x168#64) 2#64 0#64,
      ptsTo_16_zero_to_2x8 (outPtr + 0x188#64),
      ptsTo_16_zero_to_2x8 (outPtr + 0x1a0#64),
      ptsTo_16_const_to_2x8 (outPtr + 0x1b8#64) 0#64 48#64]
  have hm := ptsToU64_48_emptyPolyDecoderOwn m.Block (outPtr + 0x40#64) 48 pad7
    (add_ofNat_bound (ptr := outPtr) (n1 := 0x40) (n2 := 0x190) (by omega)) (by decide) hpad7
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm ⊢
  exact Entails.trans (by sep_perm) hm

private theorem ct2_b67_ab472_join (p : BitVec 64) :
    (ptsToUninit (p + 472#64) 24 ∗ ptsToUninit (p + 496#64) 32 ∗
     ptsToUninit (p + 528#64) 39 ∗ ptsToUninit (p + 567#64) 9 ∗
     ptsToUninit (p + 576#64) 16 ∗ ptsToUninit (p + 592#64) 16 ∗
     ptsToUninit (p + 608#64) 24 ∗ ptsToUninit (p + 632#64) 520 ∗
     ptsToUninit (p + 1152#64) 16 ∗ ptsToUninit (p + 1168#64) 16 ∗
     ptsToUninit (p + 1184#64) 32 ∗ ptsToUninit (p + 1216#64) 16 ∗
     ptsToUninit (p + 1232#64) 16 ∗ ptsToUninit (p + 1248#64) 16 ∗
     ptsToUninit (p + 1264#64) 944 ∗ ptsToUninit (p + 2208#64) 16 ∗
     ptsToUninit (p + 2224#64) 120 ∗ ptsToUninit (p + 2344#64) 16 ∗
     ptsToUninit (p + 2360#64) 40) ⊢ ptsToUninit (p + 472#64) 1928 := by
  have h1 := join_uninit_2 (p + 472#64) 24 32
  have h2 := join_uninit_2 (p + 472#64) 56 39
  have h3 := join_uninit_2 (p + 472#64) 95 9
  have h4 := join_uninit_2 (p + 472#64) 104 16
  have h5 := join_uninit_2 (p + 472#64) 120 16
  have h6 := join_uninit_2 (p + 472#64) 136 24
  have h7 := join_uninit_2 (p + 472#64) 160 520
  have h8 := join_uninit_2 (p + 472#64) 680 16
  have h9 := join_uninit_2 (p + 472#64) 696 16
  have h10 := join_uninit_2 (p + 472#64) 712 32
  have h11 := join_uninit_2 (p + 472#64) 744 16
  have h12 := join_uninit_2 (p + 472#64) 760 16
  have h13 := join_uninit_2 (p + 472#64) 776 16
  have h14 := join_uninit_2 (p + 472#64) 792 944
  have h15 := join_uninit_2 (p + 472#64) 1736 16
  have h16 := join_uninit_2 (p + 472#64) 1752 120
  have h17 := join_uninit_2 (p + 472#64) 1872 16
  have h18 := join_uninit_2 (p + 472#64) 1888 40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  rw [← h18, ← h17, ← h16, ← h15, ← h14, ← h13, ← h12, ← h11, ← h10, ← h9, ← h8, ← h7,
      ← h6, ← h5, ← h4, ← h3, ← h2, ← h1]; sep_perm

private theorem ek_ct2_b67_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (pa sa : Nat)
    (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp)
    (dec1 : PolyDecoder) (auth' : Authenticator)
    (rkCap' mkCap' decCap dkCap ct1Cap infoCap : Nat)
    (rkBuf' mkBuf' decBuf dkBuf ct1Buf ct2Buf macBuf infoBuf newSckaBuf : BitVec 64)
    (scka : List (BitVec 8)) (roCell : SepProp)
    (hout_bnd : outPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hres_done : self.recv_ct2_chunk K ep chunk = .ok (.done (⟨⟨ep + 1#64, auth'⟩, emptyPolyDecoder 48⟩, ⟨ep, scka⟩)))
    (hrk_len : auth'.rootKey.length = 32) (hmk_len : auth'.macKey.length = 32)
    (hrk_le : auth'.rootKey.length ≤ rkCap') (hrk_63 : rkCap' < 2 ^ 63) (hrk_ne : rkBuf' ≠ 0#64) (hrk_bnd : rkBuf'.toNat + rkCap' ≤ 2 ^ 64)
    (hmk_le : auth'.macKey.length ≤ mkCap') (hmk_63 : mkCap' < 2 ^ 63) (hmk_ne : mkBuf' ≠ 0#64) (hmk_bnd : mkBuf'.toNat + mkCap' ≤ 2 ^ 64)
    (hdec_63 : decCap < 2 ^ 63) (hscka_len : scka.length = 32) (hns_ne : newSckaBuf ≠ 0#64) (hns_bnd : newSckaBuf.toNat + 32 ≤ 2 ^ 64)
    (hct2_ne : ct2Buf ≠ 0#64)
    (hB55 : ∀ (paF saF : Nat),
      pa - ekSentCt1PhysNeed deps self ≤ paF → sa - ekSentCt1SlotsNeed deps self ≤ saF →
      (EkSentCt1RecvCt2ResOwn m.Block outPtr .full (self.recv_ct2_chunk K ep chunk) ∗
       ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
       ptsToUninit (ab 0) 72 ∗
       PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1 ∗ ptsToUninit (ab 0 + 472#64) 1928 ∗
       m.Heap paF saF ∗ ctx ∗ roCell) ⊢ (ct2Ctx deps ab tailPost).wpBlk 55 [])
    (hB54 : ∀ (paF saF : Nat),
      decCap ≠ 0 →
      pa - ekSentCt1PhysNeed deps self ≤ paF → sa - ekSentCt1SlotsNeed deps self ≤ saF →
      (EkSentCt1RecvCt2ResOwn m.Block outPtr .full (self.recv_ct2_chunk K ep chunk) ∗
       ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
       ptsToUninit (ab 0) 72 ∗
       PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1 ∗ ptsToUninit (ab 0 + 472#64) 1928 ∗
       ptsToUninit decBuf decCap ∗ m.Block decBuf decCap ∗
       m.Heap paF saF ∗ ctx ∗ roCell) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 54 [v64 (BitVec.ofNat 64 decCap), v64 decBuf])
    (paN saN : Nat)
    (hpaAfter : pa - ekSentCt1PhysNeed deps self ≤ paN)
    (hsaAfter : sa - ekSentCt1SlotsNeed deps self ≤ saN) :
    let authBs' := authBsOf rkCap' rkBuf' auth'.rootKey.length mkCap' mkBuf' auth'.macKey.length
    (ptsToUninit outPtr 0x1f8 ∗
     ptsToU64 (ab 0) .full (ep + 1#64) ∗ ptsToU64 (ab 0 + 8#64) .full (word64OfBytesLE (authBs'.take 8) 0) ∗
     ptsToU64 (ab 0 + 16#64) .full infoBuf ∗ ptsToU64 (ab 0 + 24#64) .full dkBuf ∗
     ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 decCap) ∗ ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 dkCap) ∗
     ptsToU64 (ab 0 + 48#64) .full macBuf ∗ ptsToU64 (ab 0 + 56#64) .full ct1Buf ∗
     ptsToUninit (ab 0 + 64#64) 8 ∗
     ptsToUninit (ab 0 + 472#64) 24 ∗ ptsToUninit (ab 0 + 496#64) 32 ∗
     ptsTo (ab 0 + 528#64) .full (authBs'.drop 9) ∗
     ptsToUninit (ab 0 + 567#64) 9 ∗ ptsToUninit (ab 0 + 576#64) 16 ∗
     ptsToUninit (ab 0 + 592#64) 16 ∗ ptsToUninit (ab 0 + 608#64) 24 ∗
     ptsToUninit (ab 0 + 632#64) 520 ∗ ptsToUninit (ab 0 + 1152#64) 16 ∗
     ptsToUninit (ab 0 + 1168#64) 48 ∗
     ptsToU64 (ab 0 + 1216#64) .full (BitVec.ofNat 64 ct1Cap) ∗
     ptsToUninit (ab 0 + 1224#64) 1120 ∗
     ptsToU64 (ab 0 + 2344#64) .full (BitVec.ofNat 64 infoCap) ∗
     ptsToUninit (ab 0 + 2352#64) 48 ∗
     ptsToUninit ct2Buf 128 ∗ m.Block ct2Buf 128 ∗ m.Heap paN saN ∗
     (ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
      PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1 ∗
      ptsTo newSckaBuf .full scka ∗ m.Block newSckaBuf 32 ∗
      ptsTo rkBuf' .full auth'.rootKey ∗ ptsToUninit (rkBuf' + BitVec.ofNat 64 auth'.rootKey.length) (rkCap' - auth'.rootKey.length) ∗ m.Block rkBuf' rkCap' ∗
      ptsTo mkBuf' .full auth'.macKey ∗ ptsToUninit (mkBuf' + BitVec.ofNat 64 auth'.macKey.length) (mkCap' - auth'.macKey.length) ∗ m.Block mkBuf' mkCap' ∗
      (if decCap = 0 then emp else ptsToUninit decBuf decCap ∗ m.Block decBuf decCap) ∗
      ctx ∗ roCell)) ⊢
      (ct2Ctx deps ab tailPost).wpBlk 67
        [v64 (BitVec.ofNat 64 decCap), v64 (ab 0 + 2400#64), v64 outPtr, v64 (ab 0 + 496#64),
         v64 decBuf, v64 ep, v64 ct2Buf,
         v64 ((((authBs'.drop 8).take 1).headD 0#8).zeroExtend 32 |>.zeroExtend 64),
         v64 newSckaBuf] := by
  intro authBs'
  have hauth_len : authBs'.length = 48 := by simp [authBs']
  have hauth_w0 : word64OfBytesLE (authBs'.take 8) 0 = BitVec.ofNat 64 rkCap' := by
    have h0 : authBs'.take 8 = leBytes64 (BitVec.ofNat 64 rkCap') := by
      dsimp only [authBs']; simp only [List.append_assoc]
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    rw [h0, AtomSep.Pure.word64OfBytesLE_leBytes64]
  -- Run B67..B69 with `F_keep` completely opaque to `whnf` and `sep_perm`!
  have hb67_core : ∀ (F_keep : SepProp),
      (∀ (pad7 tail8 : List (BitVec 8)), pad7.length = 7 → tail8.length = 8 →
        (decCap = 0 →
          (ptsToU8 (outPtr + 0x10#64) .full (((authBs'.drop 8).take 1).headD 0#8) ∗
           ptsTo (outPtr + 0xf8#64) .full (leBytes128 0#128) ∗
           ptsTo (outPtr + 0x128#64) .full (leBytes128 0#128) ∗
           ptsTo (outPtr + 0x158#64) .full (leBytes128 0#128) ∗
           ptsToU64 (outPtr + 0x178#64) .full 0#64 ∗ ptsToU64 (outPtr + 0x180#64) .full 2#64 ∗
           ptsTo (outPtr + 0x188#64) .full (leBytes128 0#128) ∗
           ptsToU64 (outPtr + 0x198#64) .full 2#64 ∗ ptsTo (outPtr + 0x1a0#64) .full (leBytes128 0#128) ∗
           ptsToU64 (outPtr + 0x1b0#64) .full 2#64 ∗
           ptsTo (outPtr + 0x1b8#64) .full (leBytes128 (48#64 ++ 0#64)) ∗
           ptsToU8 (outPtr + 0x1c8#64) .full 0#8 ∗
           ptsToU64 (outPtr + 0x1d0#64) .full 32#64 ∗ ptsToU64 (outPtr + 0x1d8#64) .full newSckaBuf ∗
           ptsToU64 (outPtr + 0x1e0#64) .full 32#64 ∗ ptsToU64 (outPtr + 0x1e8#64) .full ep ∗
           ptsToU64 outPtr .full vecNoneNicheWord ∗
           ptsToU64 (outPtr + 8#64) .full (word64OfBytesLE (authBs'.take 8) 0) ∗
           ptsTo (outPtr + 17#64) .full ((leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)).take 15) ∗
           ptsToU64 (outPtr + 32#64) .full (word64OfBytesLE ((authBs'.drop 24).take 8) 0) ∗
           ptsTo (outPtr + 40#64) .full (leBytes128 (word128OfBytesLE (authBs'.drop 32) 0)) ∗
           ptsToU64 (outPtr + 0x38#64) .full (ep + 1#64) ∗
           ptsTo (outPtr + 0x40#64) .full (leBytes128 (2#64 ++ 0#64)) ∗
           ptsTo (outPtr + 0x50#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0x60#64) .full 2#64 ∗
           ptsTo (outPtr + 0x68#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0x78#64) .full 2#64 ∗
           ptsTo (outPtr + 0x80#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0x90#64) .full 2#64 ∗
           ptsTo (outPtr + 0x98#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0xa8#64) .full 2#64 ∗
           ptsTo (outPtr + 0xb0#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0xc0#64) .full 2#64 ∗
           ptsTo (outPtr + 0xc8#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0xd8#64) .full 2#64 ∗
           ptsTo (outPtr + 0xe0#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0xf0#64) .full 2#64 ∗
           ptsTo (outPtr + 0x108#64) .full (leBytes128 (0#64 ++ 2#64)) ∗
           ptsTo (outPtr + 0x118#64) .full (leBytes128 (2#64 ++ 0#64)) ∗
           ptsTo (outPtr + 0x138#64) .full (leBytes128 (0#64 ++ 2#64)) ∗
           ptsTo (outPtr + 0x148#64) .full (leBytes128 (2#64 ++ 0#64)) ∗
           ptsTo (outPtr + 0x168#64) .full (leBytes128 (0#64 ++ 2#64)) ∗
           ptsTo (outPtr + 0x1c9#64) .full pad7 ∗ ptsTo (outPtr + 0x1f0#64) .full tail8 ∗
           ptsToUninit (ab 0) 72 ∗ ptsToUninit (ab 0 + 472#64) 1928 ∗ m.Heap paN saN ∗ F_keep) ⊢
            (ct2Ctx deps ab tailPost).wpBlk 55 []) ∧
        (decCap ≠ 0 →
          (ptsToU8 (outPtr + 0x10#64) .full (((authBs'.drop 8).take 1).headD 0#8) ∗
           ptsTo (outPtr + 0xf8#64) .full (leBytes128 0#128) ∗
           ptsTo (outPtr + 0x128#64) .full (leBytes128 0#128) ∗
           ptsTo (outPtr + 0x158#64) .full (leBytes128 0#128) ∗
           ptsToU64 (outPtr + 0x178#64) .full 0#64 ∗ ptsToU64 (outPtr + 0x180#64) .full 2#64 ∗
           ptsTo (outPtr + 0x188#64) .full (leBytes128 0#128) ∗
           ptsToU64 (outPtr + 0x198#64) .full 2#64 ∗ ptsTo (outPtr + 0x1a0#64) .full (leBytes128 0#128) ∗
           ptsToU64 (outPtr + 0x1b0#64) .full 2#64 ∗
           ptsTo (outPtr + 0x1b8#64) .full (leBytes128 (48#64 ++ 0#64)) ∗
           ptsToU8 (outPtr + 0x1c8#64) .full 0#8 ∗
           ptsToU64 (outPtr + 0x1d0#64) .full 32#64 ∗ ptsToU64 (outPtr + 0x1d8#64) .full newSckaBuf ∗
           ptsToU64 (outPtr + 0x1e0#64) .full 32#64 ∗ ptsToU64 (outPtr + 0x1e8#64) .full ep ∗
           ptsToU64 outPtr .full vecNoneNicheWord ∗
           ptsToU64 (outPtr + 8#64) .full (word64OfBytesLE (authBs'.take 8) 0) ∗
           ptsTo (outPtr + 17#64) .full ((leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)).take 15) ∗
           ptsToU64 (outPtr + 32#64) .full (word64OfBytesLE ((authBs'.drop 24).take 8) 0) ∗
           ptsTo (outPtr + 40#64) .full (leBytes128 (word128OfBytesLE (authBs'.drop 32) 0)) ∗
           ptsToU64 (outPtr + 0x38#64) .full (ep + 1#64) ∗
           ptsTo (outPtr + 0x40#64) .full (leBytes128 (2#64 ++ 0#64)) ∗
           ptsTo (outPtr + 0x50#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0x60#64) .full 2#64 ∗
           ptsTo (outPtr + 0x68#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0x78#64) .full 2#64 ∗
           ptsTo (outPtr + 0x80#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0x90#64) .full 2#64 ∗
           ptsTo (outPtr + 0x98#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0xa8#64) .full 2#64 ∗
           ptsTo (outPtr + 0xb0#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0xc0#64) .full 2#64 ∗
           ptsTo (outPtr + 0xc8#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0xd8#64) .full 2#64 ∗
           ptsTo (outPtr + 0xe0#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0xf0#64) .full 2#64 ∗
           ptsTo (outPtr + 0x108#64) .full (leBytes128 (0#64 ++ 2#64)) ∗
           ptsTo (outPtr + 0x118#64) .full (leBytes128 (2#64 ++ 0#64)) ∗
           ptsTo (outPtr + 0x138#64) .full (leBytes128 (0#64 ++ 2#64)) ∗
           ptsTo (outPtr + 0x148#64) .full (leBytes128 (2#64 ++ 0#64)) ∗
           ptsTo (outPtr + 0x168#64) .full (leBytes128 (0#64 ++ 2#64)) ∗
           ptsTo (outPtr + 0x1c9#64) .full pad7 ∗ ptsTo (outPtr + 0x1f0#64) .full tail8 ∗
           ptsToUninit (ab 0) 72 ∗ ptsToUninit (ab 0 + 472#64) 1928 ∗ m.Heap paN saN ∗ F_keep) ⊢
            (ct2Ctx deps ab tailPost).wpBlk 54 [v64 (BitVec.ofNat 64 decCap), v64 decBuf])) →
      (ptsToUninit outPtr 0x1f8 ∗
       ptsToU64 (ab 0) .full (ep + 1#64) ∗ ptsToU64 (ab 0 + 8#64) .full (word64OfBytesLE (authBs'.take 8) 0) ∗
       ptsToU64 (ab 0 + 16#64) .full infoBuf ∗ ptsToU64 (ab 0 + 24#64) .full dkBuf ∗
       ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 decCap) ∗ ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 dkCap) ∗
       ptsToU64 (ab 0 + 48#64) .full macBuf ∗ ptsToU64 (ab 0 + 56#64) .full ct1Buf ∗
       ptsToUninit (ab 0 + 64#64) 8 ∗
       ptsToUninit (ab 0 + 472#64) 24 ∗ ptsToUninit (ab 0 + 496#64) 32 ∗
       ptsTo (ab 0 + 528#64) .full (authBs'.drop 9) ∗
       ptsToUninit (ab 0 + 567#64) 9 ∗ ptsToUninit (ab 0 + 576#64) 16 ∗
       ptsToUninit (ab 0 + 592#64) 16 ∗ ptsToUninit (ab 0 + 608#64) 24 ∗
       ptsToUninit (ab 0 + 632#64) 520 ∗ ptsToUninit (ab 0 + 1152#64) 16 ∗
       ptsToUninit (ab 0 + 1168#64) 48 ∗
       ptsToU64 (ab 0 + 1216#64) .full (BitVec.ofNat 64 ct1Cap) ∗
       ptsToUninit (ab 0 + 1224#64) 1120 ∗
       ptsToU64 (ab 0 + 2344#64) .full (BitVec.ofNat 64 infoCap) ∗
       ptsToUninit (ab 0 + 2352#64) 48 ∗
       ptsToUninit ct2Buf 128 ∗ m.Block ct2Buf 128 ∗ m.Heap paN saN ∗ F_keep) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 67
          [v64 (BitVec.ofNat 64 decCap), v64 (ab 0 + 2400#64), v64 outPtr, v64 (ab 0 + 496#64),
           v64 decBuf, v64 ep, v64 ct2Buf,
           v64 ((((authBs'.drop 8).take 1).headD 0#8).zeroExtend 32 |>.zeroExtend 64),
           v64 newSckaBuf] := by
    intro F_keep hcont
    prog_enter; dsimp only [ct2Ctx]; prog_steps_block
    have hjoin_16_72 :
        (ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
         ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
         ptsToUninit (ab 0 + 64#64) 8) ⊢ ptsToUninit (ab 0 + 16#64) 56 := by
      have h1 := join_uninit_2 (ab 0 + 16#64) 8 8
      have h2 := join_uninit_2 (ab 0 + 16#64) 16 8
      have h3 := join_uninit_2 (ab 0 + 16#64) 24 8
      have h4 := join_uninit_2 (ab 0 + 16#64) 32 8
      have h5 := join_uninit_2 (ab 0 + 16#64) 40 8
      have h6 := join_uninit_2 (ab 0 + 16#64) 48 8
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4 h5 h6
      rw [← h6, ← h5, ← h4, ← h3, ← h2, ← h1]; sep_perm
    have hjoin_1168_2400 :
        (ptsToUninit (ab 0 + 1168#64) 48 ∗ ptsToUninit (ab 0 + 1216#64) 8 ∗
         ptsToUninit (ab 0 + 1224#64) 1120 ∗ ptsToUninit (ab 0 + 2344#64) 8 ∗
         ptsToUninit (ab 0 + 2352#64) 48) ⊢ ptsToUninit (ab 0 + 1168#64) 1232 := by
      have h1 := join_uninit_2 (ab 0 + 1168#64) 48 8
      have h2 := join_uninit_2 (ab 0 + 1168#64) 56 1120
      have h3 := join_uninit_2 (ab 0 + 1168#64) 1176 8
      have h4 := join_uninit_2 (ab 0 + 1168#64) 1184 48
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4
      rw [← h4, ← h3, ← h2, ← h1]; sep_perm
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 (ab 0 + 16#64) .full infoBuf ∗ ptsToU64 (ab 0 + 24#64) .full dkBuf ∗
      ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 decCap) ∗ ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 dkCap) ∗
      ptsToU64 (ab 0 + 48#64) .full macBuf ∗ ptsToU64 (ab 0 + 56#64) .full ct1Buf ∗
      ptsToUninit (ab 0 + 64#64) 8 ∗
      ptsToUninit (ab 0 + 1168#64) 48 ∗ ptsToU64 (ab 0 + 1216#64) .full (BitVec.ofNat 64 ct1Cap) ∗
      ptsToUninit (ab 0 + 1224#64) 1120 ∗ ptsToU64 (ab 0 + 2344#64) .full (BitVec.ofNat 64 infoCap) ∗
      ptsToUninit (ab 0 + 2352#64) 48 ∗ _) ?_
    ipm enter as [hS16, hS24, hS32, hS40, hS48, hS56, hS64, hU1168, hCt1Cap, hU1224, hInfoCap, hU2352, hRest]
    ipm update hS16u consuming hS16 by ptsToU64_reclaim_8 _ _
    ipm update hS24u consuming hS24 by ptsToU64_reclaim_8 _ _
    ipm update hS32u consuming hS32 by ptsToU64_reclaim_8 _ _
    ipm update hS40u consuming hS40 by ptsToU64_reclaim_8 _ _
    ipm update hS48u consuming hS48 by ptsToU64_reclaim_8 _ _
    ipm update hS56u consuming hS56 by ptsToU64_reclaim_8 _ _
    ipm have hAb16_56 consuming [hS16u, hS24u, hS32u, hS40u, hS48u, hS56u, hS64] by hjoin_16_72
    ipm update hCt1CapU consuming hCt1Cap by ptsToU64_reclaim_8 _ _
    ipm update hInfoCapU consuming hInfoCap by ptsToU64_reclaim_8 _ _
    ipm have hAb1168_1232 consuming [hU1168, hCt1CapU, hU1224, hInfoCapU, hU2352] by hjoin_1168_2400
    ipm exit
    -- B67: free ct2Buf (128B), check rkCap' + 1 == 0 (pruned) -> B68
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit ct2Buf 128 ∗ m.Block ct2Buf 128 ∗ m.Heap paN saN) ∗ _)
      (ct2_free_step deps ct2Buf 128 paN saN rfl hct2_ne ?_)
    prog_alloca_split outPtr into [16, 1, 23, 208, 16, 32, 16, 32, 16, 16, 81, 7, 32, 8]
    repeat prog_pure
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (outPtr + 0x1c9#64) 7 ∗ _)
      (ct2_materialize_load rfl (outPtr + 0x1c9#64) 7 fun pad7 hpad7 => ?_)
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (outPtr + 0x1f0#64) 8 ∗ _)
      (ct2_materialize_load rfl (outPtr + 0x1f0#64) 8 fun tail8 htail8 => ?_)
    prog_steps_block
    have hrk_ne_m1 : word64OfBytesLE (authBs'.take 8) 0 + 1#64 ≠ 0#64 := by
      rw [hauth_w0]
      intro h
      exact (cap_ne_niche_words hrk_63).1 ((add_one_eq_zero_iff _).mp h)
    prog_branch_fast
    prog_alloca_split (ab 0 + 1168#64) into [16, 32, 16, 16, 16, 944, 16, 120, 16, 40]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans (by sep_perm) (ek_ct2_b68_ok deps outPtr decBuf newSckaBuf ep decCap authBs' ab tailPost _ hauth_len ?_)
    have hjoin_ab0_72 :
        (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 56) ⊢
          ptsToUninit (ab 0) 72 := by
      have h1 := join_uninit_2 (ab 0) 8 8
      have h2 := join_uninit_2 (ab 0) 16 56
      rw [← h2, ← h1]; sep_perm
    have hfold_ab := sepConj_mono hjoin_ab0_72 (ct2_b67_ab472_join (ab 0))
    refine Entails.trans (by sep_perm : _ ⊢
      ((ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 56) ∗
       (ptsToUninit (ab 0 + 472#64) 24 ∗ ptsToUninit (ab 0 + 496#64) 32 ∗
        ptsToUninit (ab 0 + 528#64) 39 ∗ ptsToUninit (ab 0 + 567#64) 9 ∗
        ptsToUninit (ab 0 + 576#64) 16 ∗ ptsToUninit (ab 0 + 592#64) 16 ∗
        ptsToUninit (ab 0 + 608#64) 24 ∗ ptsToUninit (ab 0 + 632#64) 520 ∗
        ptsToUninit (ab 0 + 1152#64) 16 ∗ ptsToUninit (ab 0 + 1168#64) 16 ∗
        ptsToUninit (ab 0 + 1184#64) 32 ∗ ptsToUninit (ab 0 + 1216#64) 16 ∗
        ptsToUninit (ab 0 + 1232#64) 16 ∗ ptsToUninit (ab 0 + 1248#64) 16 ∗
        ptsToUninit (ab 0 + 1264#64) 944 ∗ ptsToUninit (ab 0 + 2208#64) 16 ∗
        ptsToUninit (ab 0 + 2224#64) 120 ∗ ptsToUninit (ab 0 + 2344#64) 16 ∗
        ptsToUninit (ab 0 + 2360#64) 40)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hfold_ab) ?_
    refine Entails.trans (by sep_perm)
      (ek_ct2_b69_ok deps outPtr decBuf newSckaBuf ep decCap
        (((authBs'.drop 8).take 1).headD 0#8) ab tailPost _ hdec_63 ?_ ?_)
    · intro hc0; exact Entails.trans (by sep_perm) ((hcont pad7 tail8 hpad7 htail8).1 hc0)
    · intro hc0; exact Entails.trans (by sep_perm) ((hcont pad7 tail8 hpad7 htail8).2 hc0)
  refine hb67_core _ fun pad7 tail8 hpad7 htail8 => ?_
  have hes_fold :
      (ptsToU64 (outPtr + 0x1d0#64) .full 32#64 ∗
       ptsToU64 (outPtr + 0x1d8#64) .full newSckaBuf ∗
       ptsToU64 (outPtr + 0x1e0#64) .full 32#64 ∗
       ptsToU64 (outPtr + 0x1e8#64) .full ep ∗
       ptsTo newSckaBuf .full scka ∗ m.Block newSckaBuf 32) ⊢
        EpochSecretOwn m.Block (outPtr + 0x1d0#64) .full ⟨ep, scka⟩ := by
    unfold EpochSecretOwn SpqrByteVecOwn
    apply pure_sepConj_intro_left (add_ofNat_bound (ptr := outPtr) (n1 := 0x1d0) (n2 := 0x20) (by omega))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ 32))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ newSckaBuf))
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨add_ofNat_bound (ptr := outPtr) (n1 := 0x1d0) (n2 := 24) (by omega),
       by simp [hscka_len], by decide, hns_ne, hns_bnd⟩ Entails.rfl))
    simp only [show (32 : Nat) ≠ 0 by decide, ↓reduceIte, hscka_len, Nat.sub_self,
      AtomSep.ptsToUninit_zero, emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd]
    sep_perm
  have hres_fold :
      (ptsToU64 outPtr .full vecNoneNicheWord ∗
       AuthenticatorOwn m.Block (outPtr + 8#64) .full auth' ∗
       ptsToU64 (outPtr + 0x38#64) .full (ep + 1#64) ∗
       PolyDecoderOwn m.Block (outPtr + 0x40#64) .full (emptyPolyDecoder 48) ∗
       EpochSecretOwn m.Block (outPtr + 0x1d0#64) .full ⟨ep, scka⟩ ∗
       ptsTo (outPtr + 0x1f0#64) .full tail8) ⊢
        EkSentCt1RecvCt2ResOwn m.Block outPtr .full (self.recv_ct2_chunk K ep chunk) := by
    rw [hres_done]; unfold EkSentCt1RecvCt2ResOwn UnchunkedNoHeaderReceivedOwn
    refine Entails.trans ?_ (sepExists_intro _ tail8)
    apply pure_sepConj_intro_left ⟨hout_bnd, htail8, ⟨emptyPolyDecoder_wf 48, by dsimp [emptyPolyDecoder]; decide⟩⟩
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
      (pure_sepConj_intro_left (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 0x38) (by omega)) Entails.rfl)))
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  have hauth_pack := auth_pack_48 m.Block (outPtr + 8#64) auth' rkCap' mkCap' rkBuf' mkBuf'
    (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 48) (by omega))
    (by omega) hrk_le hrk_63 hrk_ne hrk_bnd (by omega) hmk_le hmk_63 hmk_ne hmk_bnd
  have hpack_done :
      (ptsToU8 (outPtr + 0x10#64) .full (((authBs'.drop 8).take 1).headD 0#8) ∗
       ptsTo (outPtr + 0xf8#64) .full (leBytes128 0#128) ∗
       ptsTo (outPtr + 0x128#64) .full (leBytes128 0#128) ∗
       ptsTo (outPtr + 0x158#64) .full (leBytes128 0#128) ∗
       ptsToU64 (outPtr + 0x178#64) .full 0#64 ∗ ptsToU64 (outPtr + 0x180#64) .full 2#64 ∗
       ptsTo (outPtr + 0x188#64) .full (leBytes128 0#128) ∗
       ptsToU64 (outPtr + 0x198#64) .full 2#64 ∗ ptsTo (outPtr + 0x1a0#64) .full (leBytes128 0#128) ∗
       ptsToU64 (outPtr + 0x1b0#64) .full 2#64 ∗
       ptsTo (outPtr + 0x1b8#64) .full (leBytes128 (48#64 ++ 0#64)) ∗
       ptsToU8 (outPtr + 0x1c8#64) .full 0#8 ∗
       ptsToU64 (outPtr + 0x1d0#64) .full 32#64 ∗ ptsToU64 (outPtr + 0x1d8#64) .full newSckaBuf ∗
       ptsToU64 (outPtr + 0x1e0#64) .full 32#64 ∗ ptsToU64 (outPtr + 0x1e8#64) .full ep ∗
       ptsToU64 outPtr .full vecNoneNicheWord ∗
       ptsToU64 (outPtr + 8#64) .full (word64OfBytesLE (authBs'.take 8) 0) ∗
       ptsTo (outPtr + 17#64) .full ((leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)).take 15) ∗
       ptsToU64 (outPtr + 32#64) .full (word64OfBytesLE ((authBs'.drop 24).take 8) 0) ∗
       ptsTo (outPtr + 40#64) .full (leBytes128 (word128OfBytesLE (authBs'.drop 32) 0)) ∗
       ptsToU64 (outPtr + 0x38#64) .full (ep + 1#64) ∗
       ptsTo (outPtr + 0x40#64) .full (leBytes128 (2#64 ++ 0#64)) ∗
       ptsTo (outPtr + 0x50#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0x60#64) .full 2#64 ∗
       ptsTo (outPtr + 0x68#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0x78#64) .full 2#64 ∗
       ptsTo (outPtr + 0x80#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0x90#64) .full 2#64 ∗
       ptsTo (outPtr + 0x98#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0xa8#64) .full 2#64 ∗
       ptsTo (outPtr + 0xb0#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0xc0#64) .full 2#64 ∗
       ptsTo (outPtr + 0xc8#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0xd8#64) .full 2#64 ∗
       ptsTo (outPtr + 0xe0#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0xf0#64) .full 2#64 ∗
       ptsTo (outPtr + 0x108#64) .full (leBytes128 (0#64 ++ 2#64)) ∗
       ptsTo (outPtr + 0x118#64) .full (leBytes128 (2#64 ++ 0#64)) ∗
       ptsTo (outPtr + 0x138#64) .full (leBytes128 (0#64 ++ 2#64)) ∗
       ptsTo (outPtr + 0x148#64) .full (leBytes128 (2#64 ++ 0#64)) ∗
       ptsTo (outPtr + 0x168#64) .full (leBytes128 (0#64 ++ 2#64)) ∗
       ptsTo (outPtr + 0x1c9#64) .full pad7 ∗ ptsTo (outPtr + 0x1f0#64) .full tail8 ∗
       ptsTo newSckaBuf .full scka ∗ m.Block newSckaBuf 32 ∗
       ptsTo rkBuf' .full auth'.rootKey ∗ ptsToUninit (rkBuf' + BitVec.ofNat 64 auth'.rootKey.length) (rkCap' - auth'.rootKey.length) ∗ m.Block rkBuf' rkCap' ∗
       ptsTo mkBuf' .full auth'.macKey ∗ ptsToUninit (mkBuf' + BitVec.ofNat 64 auth'.macKey.length) (mkCap' - auth'.macKey.length) ∗ m.Block mkBuf' mkCap') ⊢
        EkSentCt1RecvCt2ResOwn m.Block outPtr .full (self.recv_ct2_chunk K ep chunk) := by
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 outPtr .full vecNoneNicheWord ∗
      ((ptsToU64 (outPtr + 8#64) .full (word64OfBytesLE (authBs'.take 8) 0) ∗
        ptsToU8 (outPtr + 16#64) .full (((authBs'.drop 8).take 1).headD 0#8) ∗
        ptsTo (outPtr + 17#64) .full ((leBytes128 (word128OfBytesLE ((authBs'.drop 9).take 16) 0)).take 15) ∗
        ptsToU64 (outPtr + 32#64) .full (word64OfBytesLE ((authBs'.drop 24).take 8) 0) ∗
        ptsTo (outPtr + 40#64) .full (leBytes128 (word128OfBytesLE (authBs'.drop 32) 0))) ∗
       ptsTo rkBuf' .full auth'.rootKey ∗ ptsToUninit (rkBuf' + BitVec.ofNat 64 auth'.rootKey.length) (rkCap' - auth'.rootKey.length) ∗ m.Block rkBuf' rkCap' ∗
       ptsTo mkBuf' .full auth'.macKey ∗ ptsToUninit (mkBuf' + BitVec.ofNat 64 auth'.macKey.length) (mkCap' - auth'.macKey.length) ∗ m.Block mkBuf' mkCap') ∗
      ptsToU64 (outPtr + 0x38#64) .full (ep + 1#64) ∗
      (ptsTo (outPtr + 0x40#64) .full (leBytes128 (2#64 ++ 0#64)) ∗
       ptsTo (outPtr + 0x50#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0x60#64) .full 2#64 ∗
       ptsTo (outPtr + 0x68#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0x78#64) .full 2#64 ∗
       ptsTo (outPtr + 0x80#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0x90#64) .full 2#64 ∗
       ptsTo (outPtr + 0x98#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0xa8#64) .full 2#64 ∗
       ptsTo (outPtr + 0xb0#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0xc0#64) .full 2#64 ∗
       ptsTo (outPtr + 0xc8#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0xd8#64) .full 2#64 ∗
       ptsTo (outPtr + 0xe0#64) .full (leBytes128 0#128) ∗ ptsToU64 (outPtr + 0xf0#64) .full 2#64 ∗
       ptsTo (outPtr + 0xf8#64) .full (leBytes128 0#128) ∗
       ptsTo (outPtr + 0x108#64) .full (leBytes128 (0#64 ++ 2#64)) ∗
       ptsTo (outPtr + 0x118#64) .full (leBytes128 (2#64 ++ 0#64)) ∗
       ptsTo (outPtr + 0x128#64) .full (leBytes128 0#128) ∗
       ptsTo (outPtr + 0x138#64) .full (leBytes128 (0#64 ++ 2#64)) ∗
       ptsTo (outPtr + 0x148#64) .full (leBytes128 (2#64 ++ 0#64)) ∗
       ptsTo (outPtr + 0x158#64) .full (leBytes128 0#128) ∗
       ptsTo (outPtr + 0x168#64) .full (leBytes128 (0#64 ++ 2#64)) ∗
       ptsToU64 (outPtr + 0x178#64) .full 0#64 ∗ ptsToU64 (outPtr + 0x180#64) .full 2#64 ∗
       ptsTo (outPtr + 0x188#64) .full (leBytes128 0#128) ∗
       ptsToU64 (outPtr + 0x198#64) .full 2#64 ∗ ptsTo (outPtr + 0x1a0#64) .full (leBytes128 0#128) ∗
       ptsToU64 (outPtr + 0x1b0#64) .full 2#64 ∗
       ptsTo (outPtr + 0x1b8#64) .full (leBytes128 (48#64 ++ 0#64)) ∗
       ptsToU8 (outPtr + 0x1c8#64) .full 0#8 ∗ ptsTo (outPtr + 0x1c9#64) .full pad7) ∗
      (ptsToU64 (outPtr + 0x1d0#64) .full 32#64 ∗ ptsToU64 (outPtr + 0x1d8#64) .full newSckaBuf ∗
       ptsToU64 (outPtr + 0x1e0#64) .full 32#64 ∗ ptsToU64 (outPtr + 0x1e8#64) .full ep ∗
       ptsTo newSckaBuf .full scka ∗ m.Block newSckaBuf 32) ∗
      ptsTo (outPtr + 0x1f0#64) .full tail8) ?_
    rw [ct2_b67_ho_join outPtr hauth_len]
    exact Entails.trans
      (sepConj_mono_right _ (sepConj_mono hauth_pack
        (sepConj_mono_right _ (sepConj_mono (ct2_b67_dec48_fold m outPtr pad7 hout_bnd hpad7)
          (sepConj_mono_left _ hes_fold)))))
      hres_fold
  refine ⟨?_, ?_⟩
  · intro hc0
    simp only [hc0, ↓reduceIte, emp_sepConj]
    exact Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left
      (ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
       ptsToUninit (ab 0) 72 ∗ PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1 ∗
       ptsToUninit (ab 0 + 472#64) 1928 ∗ m.Heap paN saN ∗ ctx ∗ roCell) hpack_done))
      (hB55 paN saN hpaAfter hsaAfter)
  · intro hc0
    simp only [hc0, ↓reduceIte]
    exact Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left
      (ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
       ptsToUninit (ab 0) 72 ∗ PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1 ∗
       ptsToUninit (ab 0 + 472#64) 1928 ∗ ptsToUninit decBuf decCap ∗ m.Block decBuf decCap ∗
       m.Heap paN saN ∗ ctx ∗ roCell) hpack_done))
      (hB54 paN saN hc0 hpaAfter hsaAfter)

private theorem ek_ct2_b57_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (pa sa : Nat)
    (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp)
    (p0_unused : Val)
    (dec1 : PolyDecoder) (auth' : Authenticator)
    (rkCap' mkCap' decCap dkCap ct1Cap infoCap : Nat)
    (rkBuf' mkBuf' decBuf dkBuf ct1Buf ct2Buf macBuf ss0Buf infoBuf sckaBuf : BitVec 64)
    (scka ss0 info dk ct12 mac : List (BitVec 8))
    (roCell : SepProp)
    (hout_bnd : outPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hep_ne : ep ≠ BitVec.allOnes 64)
    (hres_done : self.recv_ct2_chunk K ep chunk = .ok (.done (⟨⟨ep + 1#64, auth'⟩, emptyPolyDecoder 48⟩, ⟨ep, scka⟩)))
    (hrk_len : auth'.rootKey.length = 32) (hmk_len : auth'.macKey.length = 32)
    (hrk_le : auth'.rootKey.length ≤ rkCap') (hrk_63 : rkCap' < 2 ^ 63) (hrk_ne : rkBuf' ≠ 0#64) (hrk_bnd : rkBuf'.toNat + rkCap' ≤ 2 ^ 64)
    (hmk_le : auth'.macKey.length ≤ mkCap') (hmk_63 : mkCap' < 2 ^ 63) (hmk_ne : mkBuf' ≠ 0#64) (hmk_bnd : mkBuf'.toNat + mkCap' ≤ 2 ^ 64)
    (hdec_63 : decCap < 2 ^ 63)
    (hdk_len : dk.length = 2400) (hdk_le : dk.length ≤ dkCap) (hdk_63 : dkCap < 2 ^ 63) (hdk_ne : dkBuf ≠ 0#64)
    (hct1_len : ct12.length = 1088) (hct1_le : ct12.length ≤ ct1Cap) (hct1_63 : ct1Cap < 2 ^ 63) (hct1_ne : ct1Buf ≠ 0#64)
    (hinfo_len : info.length = 41) (hinfo_le : info.length ≤ infoCap) (hinfo_63 : infoCap < 2 ^ 63) (hinfo_ne : infoBuf ≠ 0#64)
    (hscka_len : scka.length = 32) (hscka_ne : sckaBuf ≠ 0#64)
    (hss0_len : ss0.length = 32) (hss0_ne : ss0Buf ≠ 0#64)
    (hct2_ne : ct2Buf ≠ 0#64)
    (hmac_len_lt : mac.length < 2 ^ 63)
    (hmac_ok : mac.length ≠ 0 → macBuf ≠ 0#64)
    (hB55 : ∀ (paF saF : Nat),
      pa - ekSentCt1PhysNeed deps self ≤ paF → sa - ekSentCt1SlotsNeed deps self ≤ saF →
      (EkSentCt1RecvCt2ResOwn m.Block outPtr .full (self.recv_ct2_chunk K ep chunk) ∗
       ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
       ptsToUninit (ab 0) 72 ∗
       PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1 ∗ ptsToUninit (ab 0 + 472#64) 1928 ∗
       m.Heap paF saF ∗ ctx ∗ roCell) ⊢ (ct2Ctx deps ab tailPost).wpBlk 55 [])
    (hB54 : ∀ (paF saF : Nat),
      decCap ≠ 0 →
      pa - ekSentCt1PhysNeed deps self ≤ paF → sa - ekSentCt1SlotsNeed deps self ≤ saF →
      (EkSentCt1RecvCt2ResOwn m.Block outPtr .full (self.recv_ct2_chunk K ep chunk) ∗
       ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
       ptsToUninit (ab 0) 72 ∗
       PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1 ∗ ptsToUninit (ab 0 + 472#64) 1928 ∗
       ptsToUninit decBuf decCap ∗ m.Block decBuf decCap ∗
       m.Heap paF saF ∗ ctx ∗ roCell) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 54 [v64 (BitVec.ofNat 64 decCap), v64 decBuf])
    (paCur saCur : Nat)
    (hpa_al32 : mallocPhysCost 32 ≤ paCur) (hsa_al32 : mallocSlotsCost 32 ≤ saCur)
    (hpaAfter : pa - ekSentCt1PhysNeed deps self ≤ paCur - mallocPhysCost 32)
    (hsaAfter : sa - ekSentCt1SlotsNeed deps self ≤ saCur - mallocSlotsCost 32) :
    let authBs' := authBsOf rkCap' rkBuf' auth'.rootKey.length mkCap' mkBuf' auth'.macKey.length
    (ptsToUninit outPtr 0x1f8 ∗ ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
     ptsToU64 (ab 0) .full mkBuf' ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
     ptsToU64 (ab 0 + 16#64) .full infoBuf ∗ ptsToU64 (ab 0 + 24#64) .full dkBuf ∗
     ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 decCap) ∗ ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 dkCap) ∗
     ptsToU64 (ab 0 + 48#64) .full macBuf ∗ ptsToU64 (ab 0 + 56#64) .full ct1Buf ∗
     ptsToUninit (ab 0 + 64#64) 8 ∗
     PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1 ∗
     ptsToUninit (ab 0 + 472#64) 696 ∗
     ptsTo (ab 0 + 1168#64) .full authBs' ∗
     ptsToU64 (ab 0 + 1216#64) .full (BitVec.ofNat 64 ct1Cap) ∗
     ptsToUninit (ab 0 + 1224#64) 1120 ∗
     ptsToU64 (ab 0 + 2344#64) .full (BitVec.ofNat 64 infoCap) ∗
     ptsToUninit (ab 0 + 2352#64) 48 ∗
     ptsTo sckaBuf .full scka ∗ m.Block sckaBuf 32 ∗
     ptsTo infoBuf .full info ∗ ptsToUninit (infoBuf + BitVec.ofNat 64 info.length) (infoCap - info.length) ∗ m.Block infoBuf infoCap ∗
     ptsTo ss0Buf .full ss0 ∗ m.Block ss0Buf 32 ∗
     ptsTo ct1Buf .full ct12 ∗ ptsToUninit (ct1Buf + BitVec.ofNat 64 ct12.length) (ct1Cap - ct12.length) ∗ m.Block ct1Buf ct1Cap ∗
     ptsTo dkBuf .full dk ∗ ptsToUninit (dkBuf + BitVec.ofNat 64 dk.length) (dkCap - dk.length) ∗ m.Block dkBuf dkCap ∗
     ptsTo rkBuf' .full auth'.rootKey ∗ ptsToUninit (rkBuf' + BitVec.ofNat 64 auth'.rootKey.length) (rkCap' - auth'.rootKey.length) ∗ m.Block rkBuf' rkCap' ∗
     ptsTo mkBuf' .full auth'.macKey ∗ ptsToUninit (mkBuf' + BitVec.ofNat 64 auth'.macKey.length) (mkCap' - auth'.macKey.length) ∗ m.Block mkBuf' mkCap' ∗
     (if mac.length = 0 then emp else ptsTo macBuf .full mac ∗ m.Block macBuf mac.length) ∗
     ptsToUninit ct2Buf 128 ∗ m.Block ct2Buf 128 ∗
     (if decCap = 0 then emp else ptsToUninit decBuf decCap ∗ m.Block decBuf decCap) ∗
     m.Heap paCur saCur ∗ ctx ∗ roCell) ⊢
      (ct2Ctx deps ab tailPost).wpBlk 57
        [p0_unused, v64 ss0Buf, v64 (ab 0 + 2400#64), v64 outPtr, v64 (ab 0 + 496#64),
         v64 decBuf, v64 ep, v64 (BitVec.ofNat 64 mac.length), v64 ct2Buf, v64 sckaBuf] := by
  intro authBs'
  have hauth_len : authBs'.length = 48 := by simp [authBs']
  have hno_ovf : BitVec.uaddOverflow ep 1#64 = false := by
    have hlt : ep.toNat < 2 ^ 64 - 1 := by
      have h1 := ep.isLt
      have h2 : ep.toNat ≠ 2 ^ 64 - 1 := fun h =>
        hep_ne (BitVec.eq_of_toNat_eq (by simpa [BitVec.toNat_allOnes] using h))
      omega
    simp [BitVec.uaddOverflow]; omega
  -- Run B57..B66 with `F_done` and `authBs` completely opaque (`∀`) to `whnf` and `sep_perm`!
  set_option maxRecDepth 2000 in
  have hb57_core : ∀ (authBs : List (BitVec 8)) (_hauth_len : authBs.length = 48) (F_done : SepProp),
      (∀ (newSckaBuf : BitVec 64), newSckaBuf ≠ 0#64 → newSckaBuf.toNat + 32 ≤ 2 ^ 64 →
        (ptsToU64 (ab 0) .full (ep + 1#64) ∗
         ptsToU64 (ab 0 + 8#64) .full (word64OfBytesLE (authBs.take 8) 0) ∗
         ptsToU64 (ab 0 + 16#64) .full infoBuf ∗ ptsToU64 (ab 0 + 24#64) .full dkBuf ∗
         ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 decCap) ∗ ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 dkCap) ∗
         ptsToU64 (ab 0 + 48#64) .full macBuf ∗ ptsToU64 (ab 0 + 56#64) .full ct1Buf ∗
         ptsToUninit (ab 0 + 472#64) 24 ∗ ptsToUninit (ab 0 + 496#64) 32 ∗
         ptsTo (ab 0 + 528#64) .full (authBs.drop 9) ∗
         ptsToUninit (ab 0 + 567#64) 9 ∗ ptsToUninit (ab 0 + 576#64) 16 ∗
         ptsToUninit (ab 0 + 592#64) 16 ∗ ptsToUninit (ab 0 + 608#64) 24 ∗
         ptsToUninit (ab 0 + 632#64) 520 ∗ ptsToUninit (ab 0 + 1152#64) 16 ∗
         ptsToUninit (ab 0 + 1168#64) 48 ∗
         ptsToU64 (ab 0 + 1216#64) .full (BitVec.ofNat 64 ct1Cap) ∗
         ptsToU64 (ab 0 + 2344#64) .full (BitVec.ofNat 64 infoCap) ∗
         ptsTo newSckaBuf .full scka ∗ m.Block newSckaBuf 32 ∗
         m.Heap (paCur - mallocPhysCost 32) (saCur - mallocSlotsCost 32) ∗ F_done) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 67
          [v64 (BitVec.ofNat 64 decCap), v64 (ab 0 + 2400#64), v64 outPtr, v64 (ab 0 + 496#64),
           v64 decBuf, v64 ep, v64 ct2Buf,
           v64 ((((authBs.drop 8).take 1).headD 0#8).zeroExtend 32 |>.zeroExtend 64),
           v64 newSckaBuf]) →
      (ptsToU64 (ab 0) .full mkBuf' ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
       ptsToU64 (ab 0 + 16#64) .full infoBuf ∗ ptsToU64 (ab 0 + 24#64) .full dkBuf ∗
       ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 decCap) ∗ ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 dkCap) ∗
       ptsToU64 (ab 0 + 48#64) .full macBuf ∗ ptsToU64 (ab 0 + 56#64) .full ct1Buf ∗
       ptsToUninit (ab 0 + 472#64) 696 ∗
       ptsTo (ab 0 + 1168#64) .full authBs ∗
       ptsToU64 (ab 0 + 1216#64) .full (BitVec.ofNat 64 ct1Cap) ∗
       ptsToU64 (ab 0 + 2344#64) .full (BitVec.ofNat 64 infoCap) ∗
       ptsTo sckaBuf .full scka ∗ m.Block sckaBuf 32 ∗
       ptsTo infoBuf .full info ∗ ptsToUninit (infoBuf + BitVec.ofNat 64 info.length) (infoCap - info.length) ∗ m.Block infoBuf infoCap ∗
       ptsTo ss0Buf .full ss0 ∗ m.Block ss0Buf 32 ∗
       ptsTo ct1Buf .full ct12 ∗ ptsToUninit (ct1Buf + BitVec.ofNat 64 ct12.length) (ct1Cap - ct12.length) ∗ m.Block ct1Buf ct1Cap ∗
       ptsTo dkBuf .full dk ∗ ptsToUninit (dkBuf + BitVec.ofNat 64 dk.length) (dkCap - dk.length) ∗ m.Block dkBuf dkCap ∗
       (if mac.length = 0 then emp else ptsTo macBuf .full mac ∗ m.Block macBuf mac.length) ∗
       m.Heap paCur saCur ∗ F_done) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 57
          [p0_unused, v64 ss0Buf, v64 (ab 0 + 2400#64), v64 outPtr, v64 (ab 0 + 496#64),
           v64 decBuf, v64 ep, v64 (BitVec.ofNat 64 mac.length), v64 ct2Buf, v64 sckaBuf] := by
    intro authBs hauth_len F_done hB67_cont
    -- Hide all 20 free-chain conjuncts behind opaque `F_frees` during B57..B59 staging!
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 (ab 0) .full mkBuf' ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
      ptsToUninit (ab 0 + 472#64) 696 ∗ ptsTo (ab 0 + 1168#64) .full authBs ∗
      ptsTo sckaBuf .full scka ∗ m.Heap paCur saCur ∗
      (ptsToU64 (ab 0 + 16#64) .full infoBuf ∗ ptsToU64 (ab 0 + 24#64) .full dkBuf ∗
       ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 decCap) ∗ ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 dkCap) ∗
       ptsToU64 (ab 0 + 48#64) .full macBuf ∗ ptsToU64 (ab 0 + 56#64) .full ct1Buf ∗
       ptsToU64 (ab 0 + 1216#64) .full (BitVec.ofNat 64 ct1Cap) ∗
       ptsToU64 (ab 0 + 2344#64) .full (BitVec.ofNat 64 infoCap) ∗
       m.Block sckaBuf 32 ∗
       ptsTo infoBuf .full info ∗ ptsToUninit (infoBuf + BitVec.ofNat 64 info.length) (infoCap - info.length) ∗ m.Block infoBuf infoCap ∗
       ptsTo ss0Buf .full ss0 ∗ m.Block ss0Buf 32 ∗
       ptsTo ct1Buf .full ct12 ∗ ptsToUninit (ct1Buf + BitVec.ofNat 64 ct12.length) (ct1Cap - ct12.length) ∗ m.Block ct1Buf ct1Cap ∗
       ptsTo dkBuf .full dk ∗ ptsToUninit (dkBuf + BitVec.ofNat 64 dk.length) (dkCap - dk.length) ∗ m.Block dkBuf dkCap ∗
       (if mac.length = 0 then emp else ptsTo macBuf .full mac ∗ m.Block macBuf mac.length) ∗
       F_done)) ?_
    generalize hF_frees :
      (ptsToU64 (ab 0 + 16#64) .full infoBuf ∗ ptsToU64 (ab 0 + 24#64) .full dkBuf ∗
       ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 decCap) ∗ ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 dkCap) ∗
       ptsToU64 (ab 0 + 48#64) .full macBuf ∗ ptsToU64 (ab 0 + 56#64) .full ct1Buf ∗
       ptsToU64 (ab 0 + 1216#64) .full (BitVec.ofNat 64 ct1Cap) ∗
       ptsToU64 (ab 0 + 2344#64) .full (BitVec.ofNat 64 infoCap) ∗
       m.Block sckaBuf 32 ∗
       ptsTo infoBuf .full info ∗ ptsToUninit (infoBuf + BitVec.ofNat 64 info.length) (infoCap - info.length) ∗ m.Block infoBuf infoCap ∗
       ptsTo ss0Buf .full ss0 ∗ m.Block ss0Buf 32 ∗
       ptsTo ct1Buf .full ct12 ∗ ptsToUninit (ct1Buf + BitVec.ofNat 64 ct12.length) (ct1Cap - ct12.length) ∗ m.Block ct1Buf ct1Cap ∗
       ptsTo dkBuf .full dk ∗ ptsToUninit (dkBuf + BitVec.ofNat 64 dk.length) (dkCap - dk.length) ∗ m.Block dkBuf dkCap ∗
       (if mac.length = 0 then emp else ptsTo macBuf .full mac ∗ m.Block macBuf mac.length) ∗
       F_done) = F_frees
    -- B57: check ep + 1 does not overflow -> B58
    prog_enter; dsimp only [ct2Ctx]; prog_steps_block
    prog_branch_false by
      dsimp only [ProofLib.V4.evalOvfPred]; exact hno_ovf
    -- B58: store ep+1 at ab+0, shim + alloc(32, 1) -> newSckaBuf -> B59
    prog_enter
    repeat prog_pure
    refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0) .full mkBuf' ∗ _) ?_
    ipm enter as [hAb0, hRest]
    ipm update hAb0u consuming hAb0 by ptsToU64_reclaim_8 _ _
    ipm exit
    prog_steps_block
    prog_ext_call! (ext_shim deps) => _
    prog_steps_block
    have hal32_ok : 1 ≤ (32#64 : BitVec 64).toNat ∧ (32#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
        (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (32#64 : BitVec 64).toNat ∧
        mallocPhysCost (32#64 : BitVec 64).toNat ≤ paCur ∧ mallocSlotsCost (32#64 : BitVec 64).toNat ≤ saCur :=
      ⟨by decide, by decide, by decide, by decide, hpa_al32, hsa_al32⟩
    refine Entails.trans (by sep_perm : _ ⊢ m.Heap paCur saCur ∗ _) ?_
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl (ext_alloc deps paCur saCur)
      (xs := [32#64, 1#64]) rfl rfl
      (sepConj_mono_left _ (by apply pure_sepConj_intro_left hal32_ok; exact Entails.refl _))
      (fun newSckaBuf => ?_)
    ipm enter as [[pure hns_p, hnsU, hnsB, hHeapN], hRest]
    ipm exit
    rcases hns_p with ⟨hns_ne, _, _, hns_bnd⟩
    conv_lhs => simp only [show (32#64 : BitVec 64).toNat = 32 from rfl]
    simp only [show (32#64 : BitVec 64).toNat = 32 from rfl] at hns_bnd
    set paN := paCur - mallocPhysCost 32
    set saN := saCur - mallocSlotsCost 32
    prog_steps_block
    prog_branch_fast
    -- B59: copy scka (32B) to newSckaBuf, stage auth'[9..48] at ab+528..567, store rkCap' at ab+8
    prog_enter
    prog_alloca_split (ab 0 + 472#64) into [24, 32, 16, 16, 7, 9, 16, 16, 24, 520, 16]
    prog_alloca_split newSckaBuf into [16, 16]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hauth_s1 : ptsTo (ab 0 + 1168#64) .full authBs =
        (ptsToU64 (ab 0 + 1168#64) .full (word64OfBytesLE (authBs.take 8) 0) ∗
         ptsToU8 (ab 0 + 1176#64) .full (((authBs.drop 8).take 1).headD 0#8) ∗
         ptsTo (ab 0 + 1177#64) .full (leBytes128 (word128OfBytesLE ((authBs.drop 9).take 16) 0)) ∗
         ptsTo (ab 0 + 1193#64) .full (leBytes128 (word128OfBytesLE ((authBs.drop 25).take 16) 0)) ∗
         ptsTo (ab 0 + 1209#64) .full (authBs.drop 41)) := by
      unfold ptsToU64 ptsToU8
      rw [leBytes64_eq_self _ (by simp [hauth_len]),
          leBytes128_eq_self _ (by simp [hauth_len]),
          leBytes128_eq_self _ (by simp [hauth_len])]
      have hb8 : [((authBs.drop 8).take 1).headD 0#8] = (authBs.drop 8).take 1 := by
        have hne : authBs.drop 8 ≠ [] := by intro h; have := congrArg List.length h; simp [hauth_len] at this
        cases h : authBs.drop 8 with
        | nil => exact absurd h hne
        | cons x xs => rfl
      rw [hb8]
      have hcat : authBs.take 8 ++ ((authBs.drop 8).take 1 ++
          ((authBs.drop 9).take 16 ++ ((authBs.drop 25).take 16 ++ authBs.drop 41))) = authBs := by
        have h4 : (authBs.drop 25).take 16 ++ authBs.drop 41 = authBs.drop 25 := by
          have := List.take_append_drop 16 (authBs.drop 25); simpa [List.drop_drop] using this
        have h3 : (authBs.drop 9).take 16 ++ authBs.drop 25 = authBs.drop 9 := by
          have := List.take_append_drop 16 (authBs.drop 9); simpa [List.drop_drop] using this
        have h2 : (authBs.drop 8).take 1 ++ authBs.drop 9 = authBs.drop 8 := by
          have := List.take_append_drop 1 (authBs.drop 8); simpa [List.drop_drop] using this
        rw [h4, h3, h2, List.take_append_drop]
      conv_lhs => rw [← hcat]
      rw [ptsTo_append (by simp [hauth_len]), ptsTo_append (by simp [hauth_len]),
          ptsTo_append (by simp [hauth_len]), ptsTo_append (by simp [hauth_len])]
      simp only [List.length_take, List.length_drop, hauth_len, Nat.reduceSub,
        Nat.min_eq_left (by decide : 8 ≤ 48), Nat.min_eq_left (by decide : 1 ≤ 40),
        Nat.min_eq_left (by decide : 16 ≤ 39), Nat.min_eq_left (by decide : 16 ≤ 23),
        BitVec.add_assoc, BitVec.reduceAdd]
    have hauth_s2 : ptsTo (ab 0 + 1168#64) .full authBs =
        (ptsTo (ab 0 + 1168#64) .full (authBs.take 40) ∗
         ptsToU64 (ab 0 + 1208#64) .full (word64OfBytesLE (authBs.drop 40) 0)) := by
      unfold ptsToU64
      rw [leBytes64_eq_self _ (by simp [hauth_len])]
      have h := ptsTo_append (addr := ab 0 + 1168#64) (dq := .full)
        (bs1 := authBs.take 40) (bs2 := authBs.drop 40) (by simp [hauth_len])
      rw [List.take_append_drop, show (authBs.take 40).length = 40 by simp [hauth_len]] at h
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
    have hscka_2x16 : ptsTo sckaBuf .full scka =
        (ptsTo sckaBuf .full (leBytes128 (word128OfBytesLE (scka.take 16) 0)) ∗
         ptsTo (sckaBuf + 16#64) .full (leBytes128 (word128OfBytesLE (scka.drop 16) 0))) := by
      rw [leBytes128_eq_self _ (by simp [hscka_len]), leBytes128_eq_self _ (by simp [hscka_len])]
      exact ptsTo_32_to_2x16 sckaBuf scka hscka_len
    conv_lhs => rw [hscka_2x16, hauth_s1]
    prog_steps_block 15
    conv_lhs => rw [← hauth_s1, hauth_s2]
    prog_steps_block 15
    conv_lhs => dsimp only [ProofLib.V4.Val.encodeLE]
    have hsplit_ab544 :
        ptsTo (ab 0 + 544#64) .full (leBytes128 (word128OfBytesLE ((authBs.drop 25).take 16) 0)) =
        (ptsTo (ab 0 + 544#64) .full ((leBytes128 (word128OfBytesLE ((authBs.drop 25).take 16) 0)).take 15) ∗
         ptsTo (ab 0 + 559#64) .full ((leBytes128 (word128OfBytesLE ((authBs.drop 25).take 16) 0)).drop 15)) := by
      have h := ptsTo_append (addr := ab 0 + 544#64) (dq := .full)
        (bs1 := (leBytes128 (word128OfBytesLE ((authBs.drop 25).take 16) 0)).take 15)
        (bs2 := (leBytes128 (word128OfBytesLE ((authBs.drop 25).take 16) 0)).drop 15) (by simp)
      rw [List.take_append_drop, show ((leBytes128 (word128OfBytesLE ((authBs.drop 25).take 16) 0)).take 15).length = 15 by simp] at h
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
    have hjoin_ab559 :
        (ptsToUninit (ab 0 + 559#64) 1 ∗ ptsToUninit (ab 0 + 560#64) 7) = ptsToUninit (ab 0 + 559#64) 8 := by
      have h := join_uninit_2 (ab 0 + 559#64) 1 7
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
    conv_lhs => rw [hsplit_ab544]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (ab 0 + 559#64) .full ((leBytes128 (word128OfBytesLE ((authBs.drop 25).take 16) 0)).drop 15) ∗
      ptsToUninit (ab 0 + 560#64) 7 ∗ _) ?_
    ipm enter as [hAb559_1, hAb560, hRest]
    ipm update hAb559_u1 consuming hAb559_1 by ptsTo_drop15_reclaim _ _
    ipm have hAb559_u8 consuming [hAb559_u1, hAb560] by hjoin_ab559
    ipm exit
    prog_steps_block
    conv_lhs => dsimp only [ProofLib.V4.Val.encodeLE]
    have hst_join :
        (ptsTo (ab 0 + 528#64) .full (leBytes128 (word128OfBytesLE ((authBs.drop 9).take 16) 0)) ∗
         ptsTo (ab 0 + 544#64) .full ((leBytes128 (word128OfBytesLE ((authBs.drop 25).take 16) 0)).take 15) ∗
         ptsToU64 (ab 0 + 559#64) .full (word64OfBytesLE (authBs.drop 40) 0)) =
        ptsTo (ab 0 + 528#64) .full (authBs.drop 9) := by
      rw [leBytes128_eq_self _ (by simp [hauth_len]),
          leBytes128_eq_self _ (by simp [hauth_len]),
          List.take_take, Nat.min_eq_left (by decide : 15 ≤ 16)]
      change (ptsTo (ab 0 + 528#64) .full ((authBs.drop 9).take 16) ∗
        ptsTo (ab 0 + 544#64) .full ((authBs.drop 25).take 15) ∗
        ptsTo (ab 0 + 559#64) .full (leBytes64 (word64OfBytesLE (authBs.drop 40) 0))) = _
      rw [leBytes64_eq_self _ (by simp [hauth_len])]
      have hcat : (authBs.drop 9).take 16 ++ ((authBs.drop 25).take 15 ++ authBs.drop 40) = authBs.drop 9 := by
        have h1 : (authBs.drop 25).take 15 ++ authBs.drop 40 = authBs.drop 25 := by
          have := List.take_append_drop 15 (authBs.drop 25); simpa [List.drop_drop] using this
        rw [h1]
        have := List.take_append_drop 16 (authBs.drop 9); simpa [List.drop_drop] using this
      conv_rhs => rw [← hcat]
      rw [ptsTo_append (by simp [hauth_len]), ptsTo_append (by simp [hauth_len])]
      simp only [List.length_take, List.length_drop, hauth_len, Nat.reduceSub,
        Nat.min_eq_left (by decide : 16 ≤ 39), Nat.min_eq_left (by decide : 15 ≤ 23),
        BitVec.add_assoc, BitVec.reduceAdd]
    have hns_join :
        (ptsTo newSckaBuf .full (leBytes128 (word128OfBytesLE (scka.take 16) 0)) ∗
         ptsTo (newSckaBuf + 16#64) .full (leBytes128 (word128OfBytesLE (scka.drop 16) 0))) =
        ptsTo newSckaBuf .full scka := by
      rw [leBytes128_eq_self _ (by simp [hscka_len]), leBytes128_eq_self _ (by simp [hscka_len]),
          ← ptsTo_32_to_2x16 newSckaBuf scka hscka_len]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ab 0 + 528#64) .full (leBytes128 (word128OfBytesLE ((authBs.drop 9).take 16) 0)) ∗
       ptsTo (ab 0 + 544#64) .full ((leBytes128 (word128OfBytesLE ((authBs.drop 25).take 16) 0)).take 15) ∗
       ptsToU64 (ab 0 + 559#64) .full (word64OfBytesLE (authBs.drop 40) 0)) ∗
      (ptsTo newSckaBuf .full (leBytes128 (word128OfBytesLE (scka.take 16) 0)) ∗
       ptsTo (newSckaBuf + 16#64) .full (leBytes128 (word128OfBytesLE (scka.drop 16) 0))) ∗
      (ptsTo sckaBuf .full (leBytes128 (word128OfBytesLE (scka.take 16) 0)) ∗
       ptsTo (sckaBuf + 16#64) .full (leBytes128 (word128OfBytesLE (scka.drop 16) 0))) ∗
      (ptsTo (ab 0 + 1168#64) .full (authBs.take 40) ∗
       ptsToU64 (ab 0 + 1208#64) .full (word64OfBytesLE (authBs.drop 40) 0)) ∗ _) ?_
    conv_lhs => rw [hst_join, hns_join, ← hscka_2x16, ← hauth_s2]
    ipm enter as [hSt39, hNs, hScka, hAuth48, hRest]
    ipm update hSckaU consuming hScka by ptsTo_reclaim_len _ _ 32 hscka_len
    ipm update hAuth48U consuming hAuth48 by ptsTo_reclaim_len _ _ 48 hauth_len
    ipm exit
    -- Hide all 14 staged outputs behind opaque `F_staged` during the B59..B66 free chain!
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit sckaBuf 32 ∗ m.Heap paN saN ∗ F_frees ∗
      (ptsToU64 (ab 0) .full (ep + 1#64) ∗
       ptsToU64 (ab 0 + 8#64) .full (word64OfBytesLE (authBs.take 8) 0) ∗
       ptsToUninit (ab 0 + 472#64) 24 ∗ ptsToUninit (ab 0 + 496#64) 32 ∗
       ptsTo (ab 0 + 528#64) .full (authBs.drop 9) ∗
       ptsToUninit (ab 0 + 567#64) 9 ∗ ptsToUninit (ab 0 + 576#64) 16 ∗
       ptsToUninit (ab 0 + 592#64) 16 ∗ ptsToUninit (ab 0 + 608#64) 24 ∗
       ptsToUninit (ab 0 + 632#64) 520 ∗ ptsToUninit (ab 0 + 1152#64) 16 ∗
       ptsToUninit (ab 0 + 1168#64) 48 ∗
       ptsTo newSckaBuf .full scka ∗ m.Block newSckaBuf 32)) ?_
    generalize hF_staged :
      (ptsToU64 (ab 0) .full (ep + 1#64) ∗
       ptsToU64 (ab 0 + 8#64) .full (word64OfBytesLE (authBs.take 8) 0) ∗
       ptsToUninit (ab 0 + 472#64) 24 ∗ ptsToUninit (ab 0 + 496#64) 32 ∗
       ptsTo (ab 0 + 528#64) .full (authBs.drop 9) ∗
       ptsToUninit (ab 0 + 567#64) 9 ∗ ptsToUninit (ab 0 + 576#64) 16 ∗
       ptsToUninit (ab 0 + 592#64) 16 ∗ ptsToUninit (ab 0 + 608#64) 24 ∗
       ptsToUninit (ab 0 + 632#64) 520 ∗ ptsToUninit (ab 0 + 1152#64) 16 ∗
       ptsToUninit (ab 0 + 1168#64) 48 ∗
       ptsTo newSckaBuf .full scka ∗ m.Block newSckaBuf 32) = F_staged
    rw [← hF_frees]; clear hF_frees F_frees
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo infoBuf .full info ∗ ptsToUninit (infoBuf + BitVec.ofNat 64 info.length) (infoCap - info.length) ∗ m.Block infoBuf infoCap ∗
      ptsTo ss0Buf .full ss0 ∗
      ptsTo ct1Buf .full ct12 ∗ ptsToUninit (ct1Buf + BitVec.ofNat 64 ct12.length) (ct1Cap - ct12.length) ∗ m.Block ct1Buf ct1Cap ∗
      ptsTo dkBuf .full dk ∗ ptsToUninit (dkBuf + BitVec.ofNat 64 dk.length) (dkCap - dk.length) ∗ m.Block dkBuf dkCap ∗ _) ?_
    ipm enter as [hInfo, hInfoT, hInfoB, hSs0, hCt1, hCt1T, hCt1B, hDk, hDkT, hDkB, hRest]
    ipm update [hInfoU, hInfoB] consuming [hInfo, hInfoT, hInfoB] by reclaim_byteVec_buf m hinfo_le hinfo_63
    ipm update hSs0U consuming hSs0 by ptsTo_reclaim_len _ _ 32 hss0_len
    ipm update [hCt1U, hCt1B] consuming [hCt1, hCt1T, hCt1B] by reclaim_byteVec_buf m hct1_le hct1_63
    ipm update [hDkU, hDkB] consuming [hDk, hDkT, hDkB] by reclaim_byteVec_buf m hdk_le hdk_63
    ipm exit
    -- B59 tail: free sckaBuf (32B), branch infoCap == 0 (pruned) -> B60
    have hinfo_bv_ne0 : BitVec.ofNat 64 infoCap ≠ 0#64 := fun h => by
      have := cap_eq_zero_of_bv hinfo_63 h; omega
    have hct1_bv_ne0 : BitVec.ofNat 64 ct1Cap ≠ 0#64 := fun h => by
      have := cap_eq_zero_of_bv hct1_63 h; omega
    have hdk_bv_ne0 : BitVec.ofNat 64 dkCap ≠ 0#64 := fun h => by
      have := cap_eq_zero_of_bv hdk_63 h; omega
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit sckaBuf 32 ∗ m.Block sckaBuf 32 ∗ m.Heap paN saN) ∗ _)
      (ct2_free_step deps sckaBuf 32 paN saN rfl hscka_ne ?_)
    prog_steps_block
    prog_branch_fast
    -- B60: free infoBuf (infoCap) -> B61
    prog_enter; prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit infoBuf infoCap ∗ m.Block infoBuf infoCap ∗ m.Heap paN saN) ∗ _)
      (ct2_free_step deps infoBuf infoCap paN saN rfl hinfo_ne ?_)
    prog_steps_block
    -- B61: free ss0Buf (32B), branch ct1Cap == 0 (pruned) -> B62
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit ss0Buf 32 ∗ m.Block ss0Buf 32 ∗ m.Heap paN saN) ∗ _)
      (ct2_free_step deps ss0Buf 32 paN saN rfl hss0_ne ?_)
    prog_steps_block
    prog_branch_fast
    -- B62: free ct1Buf (ct1Cap) -> B63
    prog_enter; prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit ct1Buf ct1Cap ∗ m.Block ct1Buf ct1Cap ∗ m.Heap paN saN) ∗ _)
      (ct2_free_step deps ct1Buf ct1Cap paN saN rfl hct1_ne ?_)
    prog_steps_block
    -- B63: branch dkCap == 0 (pruned) -> B64
    prog_branch_fast
    -- B64: free dkBuf (dkCap) -> B65
    prog_enter; prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit dkBuf dkCap ∗ m.Block dkBuf dkCap ∗ m.Heap paN saN) ∗ _)
      (ct2_free_step deps dkBuf dkCap paN saN rfl hdk_ne ?_)
    prog_steps_block
    -- B65: branch mac.length == 0 -> B67 | B66 (free macBuf) -> B67
    have h67_go :
        (ptsToU64 (ab 0 + 16#64) .full infoBuf ∗ ptsToU64 (ab 0 + 24#64) .full dkBuf ∗
         ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 decCap) ∗ ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 dkCap) ∗
         ptsToU64 (ab 0 + 48#64) .full macBuf ∗ ptsToU64 (ab 0 + 56#64) .full ct1Buf ∗
         ptsToU64 (ab 0 + 1216#64) .full (BitVec.ofNat 64 ct1Cap) ∗
         ptsToU64 (ab 0 + 2344#64) .full (BitVec.ofNat 64 infoCap) ∗
         m.Heap paN saN ∗ F_done ∗ F_staged) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 67
          [v64 (BitVec.ofNat 64 decCap), v64 (ab 0 + 2400#64), v64 outPtr, v64 (ab 0 + 496#64),
           v64 decBuf, v64 ep, v64 ct2Buf,
           v64 ((((authBs.drop 8).take 1).headD 0#8).zeroExtend 32 |>.zeroExtend 64),
           v64 newSckaBuf] := by
      rw [← hF_staged]
      exact Entails.trans (by sep_perm) (hB67_cont newSckaBuf hns_ne hns_bnd)
    by_cases hm0 : mac.length = 0
    · simp only [hm0, ↓reduceIte]
      prog_branch_fast
      conv_lhs => simp only [AtomSep.pers_emp, sepConj_emp, emp_sepConj]
      exact Entails.trans (by sep_perm) h67_go
    · simp only [hm0, ↓reduceIte]
      prog_branch_fast
      prog_enter; prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢ ptsTo macBuf .full mac ∗ _) ?_
      ipm enter as [hMac, hRest]
      ipm update hMacU consuming hMac by ptsTo_uninit_of_full macBuf mac
      ipm exit
      refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit macBuf mac.length ∗ m.Block macBuf mac.length ∗ m.Heap paN saN) ∗ _)
        (ct2_free_step deps macBuf mac.length paN saN rfl (hmac_ok hm0) ?_)
      change _ ⊢ (ct2Ctx deps ab tailPost).wpBlk 67
        [v64 (BitVec.ofNat 64 decCap), v64 (ab 0 + 2400#64), v64 outPtr, v64 (ab 0 + 496#64),
         v64 decBuf, v64 ep, v64 ct2Buf,
         v64 ((((authBs.drop 8).take 1).headD 0#8).zeroExtend 32 |>.zeroExtend 64),
         v64 newSckaBuf]
      conv_lhs => simp only [AtomSep.pers_emp, sepConj_emp, emp_sepConj]
      exact Entails.trans (by sep_perm) h67_go
  refine Entails.trans (by sep_perm) (hb57_core authBs' hauth_len _ fun newSckaBuf hns_ne hns_bnd => ?_)
  exact Entails.trans (by sep_perm)
    (ek_ct2_b67_ok deps outPtr selfPtr chunkPtr dqChunk self ep chunk pa sa ab tailPost
      dec1 auth' rkCap' mkCap' decCap dkCap ct1Cap infoCap
      rkBuf' mkBuf' decBuf dkBuf ct1Buf ct2Buf macBuf infoBuf newSckaBuf scka roCell
      hout_bnd hres_done hrk_len hmk_len hrk_le hrk_63 hrk_ne hrk_bnd hmk_le hmk_63 hmk_ne hmk_bnd
      hdec_63 hscka_len hns_ne hns_bnd hct2_ne hB55 hB54
      (paCur - mallocPhysCost 32) (saCur - mallocSlotsCost 32) hpaAfter hsaAfter)

/-! ## 5. Constant-Time MAC Compare (`B19..B39`) -/

private theorem ct2_isNonZero_step {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    {ab : AllocaId → BitVec 64} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    {x0 : BitVec 64} {R : SepProp}
    (hArgs : ProofLib.V4.envGetList env argVars = [.int .w64 x0])
    (hCont : R ⊢ ProofLib.V4.wpOps
      (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased ekCt2Prog (ekCt2Ext deps) {} (fun o _ => onExit o))
      .erased (ekCt2Ext deps) {} ab (fun o _ => onExit o) rest
      (Val.int .w64 ((isNonZero (x0.truncate 8)).zeroExtend 64) :: env) k) :
    R ⊢ ProofLib.V4.wpOps
      (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased ekCt2Prog (ekCt2Ext deps) {} (fun o _ => onExit o))
      .erased (ekCt2Ext deps) {} ab (fun o _ => onExit o) (.call 16 12 argVars :: rest) env k := by
  refine Entails.trans (by rw [emp_sepConj]; exact Entails.rfl : R ⊢ emp ∗ R) ?_
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl (ext_isNonZero deps) (xs := [x0]) hArgs rfl Entails.rfl (fun rv => ?_)
  refine pure_sepConj_elim_left (fun hrv => ?_)
  subst hrv
  exact hCont

private theorem simdEval_ext16b_8 (vn vm : BitVec 128) :
    ProofLib.Arm64.V4.arm64RawSimdEval 2136 [.v128 vn, .v128 vm] =
      some [.v128 (ProofLib.Arm64.V4.evalSimdExtVal true 8#4 vn vm)] := by
  rw [← ProofLib.Arm64.V4.arm64RawSimdRel_iff_eval 2136 _ _ (by decide)]
  change ProofLib.Arm64.V4.arm64RawSimdRel (ProofLib.Arm64.V4.SimdRawKey.ext true 8#4).toRawId _ _
  rw [ProofLib.Arm64.V4.arm64RawSimdRel_ext_iff (by decide)]

private theorem evalSimdExtVal_8_trunc64 (vn vm : BitVec 128) :
    (ProofLib.Arm64.V4.evalSimdExtVal true 8#4 vn vm).truncate 64 = vn.extractLsb' 64 64 := by
  unfold ProofLib.Arm64.V4.evalSimdExtVal
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
    show (8#4 : BitVec 4).toNat * 8 = 64 by decide,
    show 64 + i < 128 by omega, show i < 128 by omega, ↓reduceIte]

private theorem bv_trunc64_or (a b : BitVec 128) :
    (a ||| b).truncate 64 = a.truncate 64 ||| b.truncate 64 :=
  BitVec.setWidth_or

private theorem bv_trunc64_xor (a b : BitVec 128) :
    (a ^^^ b).truncate 64 = a.truncate 64 ^^^ b.truncate 64 :=
  BitVec.setWidth_xor

private theorem simdEval_ins_b0_zero :
    ProofLib.Arm64.V4.arm64RawSimdEval 5139 [.v128 0#128, .int .w64 0#64] = some [.v128 0#128] := by
  decide +kernel

private theorem ek_ct2_b36_loop_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (ss0Buf outPtr decBuf ct2Buf sckaBuf macBuf cmacBuf : BitVec 64) (ep : Epoch)
    (mac cmac : List (BitVec 8))
    (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp)
    (R : SepProp)
    (hmac_le32 : mac.length ≤ 32) (hcmac_len : cmac.length = 32)
    (hB37 : ∀ (acc64 : BitVec 64),
      acc64.truncate 8 = xorOrBytes mac cmac 0#8 →
      (ptsTo macBuf .full mac ∗ ptsTo cmacBuf .full cmac ∗ R) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 37
          [v64 acc64, v64 ss0Buf, v64 (ab 0 + 2400#64), v64 outPtr, v64 decBuf, v64 ep,
           v64 (BitVec.ofNat 64 mac.length), v64 ct2Buf, v64 sckaBuf, v64 cmacBuf]) :
    ∀ (k off : Nat) (acc64 : BitVec 64),
      off + (k + 1) = mac.length →
      acc64.truncate 8 = xorOrBytes (mac.take off) (cmac.take off) 0#8 →
      (ptsTo macBuf .full mac ∗ ptsTo cmacBuf .full cmac ∗ R) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 36
          [v64 acc64, v64 ss0Buf, v64 (ab 0 + 2400#64), v64 outPtr, v64 decBuf, v64 ep,
           v64 (BitVec.ofNat 64 mac.length), v64 ct2Buf, v64 sckaBuf,
           v64 (macBuf + BitVec.ofNat 64 off), v64 cmacBuf,
           v64 (cmacBuf + BitVec.ofNat 64 off), v64 (BitVec.ofNat 64 (k + 1))] := by
  intro k; induction k with
  | zero =>
    intro off acc64 hoff hacc
    have hm1 : off + 1 ≤ mac.length := by omega
    have hc1 : off + 1 ≤ cmac.length := by omega
    conv_lhs => rw [ptsTo_focus_u8 macBuf mac off hm1, ptsTo_focus_u8 cmacBuf cmac off hc1]
    prog_enter; dsimp only [ct2Ctx]; prog_steps_block
    conv_lhs => rw [← ptsTo_focus_u8 macBuf mac off hm1, ← ptsTo_focus_u8 cmacBuf cmac off hc1]
    have hacc_fin :
        ((((((cmac.getD off 0#8).zeroExtend 32 ^^^
            (mac.getD off 0#8).zeroExtend 32) |||
           acc64.truncate 32).zeroExtend 64)).truncate 8) = xorOrBytes mac cmac 0#8 := by
      have hb_m : mac.getD off 0#8 = mac[off]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      have hb_c : cmac.getD off 0#8 = cmac[off]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [hb_m, hb_c, bv_acc_byte, hacc]
      have hm_t : mac = mac.take off ++ [mac[off]'(by omega)] := by
        have := List.take_succ_eq_append_getElem (by omega : off < mac.length)
        rw [← this, show off + 1 = mac.length by omega, List.take_length]
      have hc_t : cmac = (cmac.take off ++ [cmac[off]'(by omega)]) ++ cmac.drop (off + 1) := by
        have := List.take_succ_eq_append_getElem (by omega : off < cmac.length)
        rw [← this, List.take_append_drop]
      conv_rhs => rw [hm_t, hc_t, List.append_assoc]
      rw [xorOrBytes_append 0#8 (by simp; omega), List.singleton_append, xorOrBytes_cons, xorOrBytes_nil_left]
    exact hB37 _ hacc_fin
  | succ j ih =>
    intro off acc64 hoff hacc
    have hm1 : off + 1 ≤ mac.length := by omega
    have hc1 : off + 1 ≤ cmac.length := by omega
    conv_lhs => rw [ptsTo_focus_u8 macBuf mac off hm1, ptsTo_focus_u8 cmacBuf cmac off hc1]
    prog_enter; dsimp only [ct2Ctx]; prog_steps_block
    have hne1 : BitVec.ofNat 64 (j + 1 + 1) ≠ 1#64 := by
      intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j + 1 + 1 < 2 ^ 64)] at ht
      change j + 1 + 1 = 1 at ht; omega
    prog_branch_fast
    conv_lhs => rw [← ptsTo_focus_u8 macBuf mac off hm1, ← ptsTo_focus_u8 cmacBuf cmac off hc1]
    have hsub1 : BitVec.ofNat 64 (j + 1 + 1) - 1#64 = BitVec.ofNat 64 (j + 1) := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le] <;>
        simp [BitVec.le_def, BitVec.toNat_ofNat] <;> omega
    have hadd_m : macBuf + BitVec.ofNat 64 off + 1#64 = macBuf + BitVec.ofNat 64 (off + 1) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hadd_c : cmacBuf + BitVec.ofNat 64 off + 1#64 = cmacBuf + BitVec.ofNat 64 (off + 1) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hacc' :
        ((((((cmac.getD off 0#8).zeroExtend 32 ^^^
            (mac.getD off 0#8).zeroExtend 32) |||
           acc64.truncate 32).zeroExtend 64)).truncate 8) =
          xorOrBytes (mac.take (off + 1)) (cmac.take (off + 1)) 0#8 := by
      have hb_m : mac.getD off 0#8 = mac[off]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      have hb_c : cmac.getD off 0#8 = cmac[off]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [hb_m, hb_c, bv_acc_byte, hacc,
          List.take_succ_eq_append_getElem (by omega : off < mac.length),
          List.take_succ_eq_append_getElem (by omega : off < cmac.length),
          xorOrBytes_append 0#8 (by simp; omega), xorOrBytes_cons, xorOrBytes_nil_left]
    conv_rhs => simp only [hsub1, hadd_m, hadd_c]
    exact ih (off + 1) _ (by omega) hacc'

private theorem b33_acc_trunc64 (a b : BitVec 64) (accV : BitVec 128) :
    BitVec.truncate 64 (BitVec.zeroExtend 128 (BitVec.truncate 64
      (BitVec.zeroExtend 128 (BitVec.truncate 64
        (a.zeroExtend 128 ^^^ b.zeroExtend 128)) ||| accV))) =
    (a ^^^ b) ||| accV.truncate 64 := by
  simp only [bv_trunc64_zext128, bv_trunc64_or, bv_trunc64_xor]

private theorem b33_rem_ne0 (r' : Nat) (hr' : 8 * (r' + 1 + 1) < 2 ^ 64) :
    0#64 - BitVec.ofNat 64 (8 * (r' + 1 + 1)) + 8#64 ≠ 0#64 := by
  intro h0
  have ht := congrArg BitVec.toNat h0
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hr'] at ht
  omega

private theorem b33_rem_step (r' : Nat) :
    0#64 - BitVec.ofNat 64 (8 * (r' + 1 + 1)) + 8#64 =
      0#64 - BitVec.ofNat 64 (8 * (r' + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : 8 * (r' + 1 + 1) = 8 * (r' + 1) + 8 := by omega
  rw [h1]
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

private theorem b33_step_acc {mac cmac : List (BitVec 8)} {off : Nat} {accV : BitVec 128}
    (hm8 : off + 8 ≤ mac.length) (hc8 : off + 8 ≤ cmac.length)
    (hacc : reduceOr64 (accV.truncate 64) = xorOrBytes (mac.take off) (cmac.take off) 0#8) :
    reduceOr64 ((word64OfBytesLE (readSlice cmac off 8) 0 ^^^
      word64OfBytesLE (readSlice mac off 8) 0) ||| accV.truncate 64) =
      xorOrBytes (mac.take (off + 8)) (cmac.take (off + 8)) 0#8 := by
  have hm8_len : (readSlice mac off 8).length = 8 := readSlice_length hm8
  have hc8_len : (readSlice cmac off 8).length = 8 := readSlice_length hc8
  rw [reduceOr64_or, reduceOr64_xor_word64 hm8_len hc8_len, hacc, BitVec.or_comm]
  have hsp_m : mac.take (off + 8) = mac.take off ++ readSlice mac off 8 := by
    unfold readSlice; rw [List.take_add]
  have hsp_c : cmac.take (off + 8) = cmac.take off ++ readSlice cmac off 8 := by
    unfold readSlice; rw [List.take_add]
  rw [hsp_m, hsp_c, xorOrBytes_append 0#8 (by simp; omega)]
  have h0 := (xorOrBytes_acc_or (readSlice mac off 8) (readSlice cmac off 8)
    (xorOrBytes (mac.take off) (cmac.take off) 0#8) 0#8).symm
  simpa only [BitVec.or_zero] using h0

private theorem ek_ct2_b33_step_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (ss0Buf outPtr decBuf ct2Buf sckaBuf macBuf cmacBuf : BitVec 64) (ep : Epoch)
    (mac cmac : List (BitVec 8)) (decLen q8 off : Nat) (rem : BitVec 64) (accV : BitVec 128)
    (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp) (R : SepProp)
    (hmac_le32 : mac.length < 32) (hcmac_len : cmac.length = 32)
    (hm8 : off + 8 ≤ mac.length) (hc8 : off + 8 ≤ cmac.length)
    (hDone : rem + 8#64 = 0#64 →
      (ptsTo macBuf .full mac ∗ ptsTo cmacBuf .full cmac ∗ R) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 34
          [v64 ss0Buf, v64 (ab 0 + 2400#64), v64 outPtr, v64 decBuf, v64 ep,
           v64 (BitVec.ofNat 64 mac.length), v64 ct2Buf, v64 sckaBuf,
           v64 (BitVec.ofNat 64 (8 * q8)), v64 cmacBuf, v64 (BitVec.ofNat 64 decLen),
           Val.v128 (BitVec.zeroExtend 128 (BitVec.truncate 64
             (BitVec.zeroExtend 128 (BitVec.truncate 64
               ((word64OfBytesLE (readSlice cmac off 8) 0).zeroExtend 128 ^^^
                (word64OfBytesLE (readSlice mac off 8) 0).zeroExtend 128)) ||| accV)))])
    (hLoop : rem + 8#64 ≠ 0#64 →
      (ptsTo macBuf .full mac ∗ ptsTo cmacBuf .full cmac ∗ R) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 33
          [v64 ss0Buf, v64 (ab 0 + 2400#64), v64 outPtr, v64 decBuf, v64 ep,
           v64 (BitVec.ofNat 64 mac.length), v64 ct2Buf, v64 sckaBuf,
           v64 (BitVec.ofNat 64 (8 * q8)), v64 cmacBuf, v64 (BitVec.ofNat 64 decLen),
           v64 (rem + 8#64),
           v64 (cmacBuf + BitVec.ofNat 64 off + 8#64), v64 (macBuf + BitVec.ofNat 64 off + 8#64),
           Val.v128 (BitVec.zeroExtend 128 (BitVec.truncate 64
             (BitVec.zeroExtend 128 (BitVec.truncate 64
               ((word64OfBytesLE (readSlice cmac off 8) 0).zeroExtend 128 ^^^
                (word64OfBytesLE (readSlice mac off 8) 0).zeroExtend 128)) ||| accV)))]) :
    (ptsTo macBuf .full mac ∗ ptsTo cmacBuf .full cmac ∗ R) ⊢
      (ct2Ctx deps ab tailPost).wpBlk 33
        [v64 ss0Buf, v64 (ab 0 + 2400#64), v64 outPtr, v64 decBuf, v64 ep,
         v64 (BitVec.ofNat 64 mac.length), v64 ct2Buf, v64 sckaBuf,
         v64 (BitVec.ofNat 64 (8 * q8)), v64 cmacBuf, v64 (BitVec.ofNat 64 decLen),
         v64 rem, v64 (cmacBuf + BitVec.ofNat 64 off), v64 (macBuf + BitVec.ofNat 64 off),
         Val.v128 accV] := by
  have hm8_len : (readSlice mac off 8).length = 8 := readSlice_length hm8
  have hc8_len : (readSlice cmac off 8).length = 8 := readSlice_length hc8
  have hfm := ptsTo_focus_slice macBuf mac off 8 hm8
  have hfc := ptsTo_focus_slice cmacBuf cmac off 8 hc8
  have hrm : ptsTo (macBuf + BitVec.ofNat 64 off) .full (readSlice mac off 8) =
      ptsToU64 (macBuf + BitVec.ofNat 64 off) .full (word64OfBytesLE (readSlice mac off 8) 0) := by
    unfold ptsToU64; rw [leBytes64_eq_self _ hm8_len]
  have hrc : ptsTo (cmacBuf + BitVec.ofNat 64 off) .full (readSlice cmac off 8) =
      ptsToU64 (cmacBuf + BitVec.ofNat 64 off) .full (word64OfBytesLE (readSlice cmac off 8) 0) := by
    unfold ptsToU64; rw [leBytes64_eq_self _ hc8_len]
  conv_lhs => rw [hfm, hfc, hrm, hrc]
  prog_enter; dsimp only [ct2Ctx]; prog_steps_block
  conv_lhs => rw [← hrm, ← hrc, ← hfm, ← hfc]
  by_cases h0 : rem + 8#64 = 0#64
  · prog_branch_fast; exact hDone h0
  · prog_branch_fast; exact hLoop h0

private theorem ek_ct2_b33_loop_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (ss0Buf outPtr decBuf ct2Buf sckaBuf macBuf cmacBuf : BitVec 64) (ep : Epoch)
    (mac cmac : List (BitVec 8)) (decLen q8 : Nat)
    (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp)
    (R : SepProp)
    (hmac_le32 : mac.length < 32) (hcmac_len : cmac.length = 32)
    (hq8_eq : q8 = mac.length / 8) (hq8_pos : 1 ≤ q8 ∧ q8 ≤ 3)
    (hB37 : ∀ (acc64 : BitVec 64),
      acc64.truncate 8 = xorOrBytes mac cmac 0#8 →
      (ptsTo macBuf .full mac ∗ ptsTo cmacBuf .full cmac ∗ R) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 37
          [v64 acc64, v64 ss0Buf, v64 (ab 0 + 2400#64), v64 outPtr, v64 decBuf, v64 ep,
           v64 (BitVec.ofNat 64 mac.length), v64 ct2Buf, v64 sckaBuf, v64 cmacBuf])
    (hB35 : ∀ (acc64 : BitVec 64),
      8 * q8 < mac.length →
      acc64.truncate 8 = xorOrBytes (mac.take (8 * q8)) (cmac.take (8 * q8)) 0#8 →
      (ptsTo macBuf .full mac ∗ ptsTo cmacBuf .full cmac ∗ R) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 35
          [v64 acc64, v64 ss0Buf, v64 (ab 0 + 2400#64), v64 outPtr, v64 decBuf, v64 ep,
           v64 (BitVec.ofNat 64 mac.length), v64 ct2Buf, v64 sckaBuf,
           v64 (BitVec.ofNat 64 (8 * q8)), v64 cmacBuf, v64 (BitVec.ofNat 64 decLen)]) :
    ∀ (r off : Nat) (accV : BitVec 128),
      off + 8 * (r + 1) = 8 * q8 →
      reduceOr64 (accV.truncate 64) = xorOrBytes (mac.take off) (cmac.take off) 0#8 →
      (ptsTo macBuf .full mac ∗ ptsTo cmacBuf .full cmac ∗ R) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 33
          [v64 ss0Buf, v64 (ab 0 + 2400#64), v64 outPtr, v64 decBuf, v64 ep,
           v64 (BitVec.ofNat 64 mac.length), v64 ct2Buf, v64 sckaBuf,
           v64 (BitVec.ofNat 64 (8 * q8)), v64 cmacBuf, v64 (BitVec.ofNat 64 decLen),
           v64 (0#64 - BitVec.ofNat 64 (8 * (r + 1))),
           v64 (cmacBuf + BitVec.ofNat 64 off), v64 (macBuf + BitVec.ofNat 64 off),
           Val.v128 accV] := by
  intro r; induction r with
  | zero =>
    intro off accV hoff hacc
    have hm8 : off + 8 ≤ mac.length := by omega
    have hc8 : off + 8 ≤ cmac.length := by omega
    refine ek_ct2_b33_step_ok deps ss0Buf outPtr decBuf ct2Buf sckaBuf macBuf cmacBuf ep
      mac cmac decLen q8 off _ accV ab tailPost R hmac_le32 hcmac_len hm8 hc8 ?_ (fun hne => absurd (by decide) hne)
    intro _
    prog_enter; dsimp only [ct2Ctx]; prog_steps_block
    have hred_eq :
        reduceOr64 ((word64OfBytesLE (readSlice cmac off 8) 0 ^^^
          word64OfBytesLE (readSlice mac off 8) 0) ||| accV.truncate 64) =
          xorOrBytes (mac.take (8 * q8)) (cmac.take (8 * q8)) 0#8 := by
      have h := b33_step_acc hm8 hc8 hacc
      rwa [show off + 8 = 8 * q8 by omega] at h
    by_cases hml_eq : mac.length = 8 * q8
    · have hbv_eq : BitVec.ofNat 64 mac.length = BitVec.ofNat 64 (8 * q8) := by rw [hml_eq]
      prog_branch_fast
      apply hB37
      rw [b33_acc_trunc64, reduceOr64_trunc8, hred_eq, ← hml_eq, List.take_length]
      have hc_sp : cmac = cmac.take mac.length ++ cmac.drop mac.length := (List.take_append_drop _ _).symm
      conv_rhs => rw [hc_sp]
      have : mac = mac ++ [] := by simp
      conv_rhs => rw [this, xorOrBytes_append 0#8 (by simp; omega), xorOrBytes_nil_left]
      simp
    · have hbv_ne : BitVec.ofNat 64 mac.length ≠ BitVec.ofNat 64 (8 * q8) := by
        intro h; apply hml_eq
        have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; exact ht
      prog_branch_fast
      apply hB35 _ (by omega)
      rw [b33_acc_trunc64, reduceOr64_trunc8, hred_eq]
  | succ r' ih =>
    intro off accV hoff hacc
    have hm8 : off + 8 ≤ mac.length := by omega
    have hc8 : off + 8 ≤ cmac.length := by omega
    have hne0 := b33_rem_ne0 r' (by omega)
    refine ek_ct2_b33_step_ok deps ss0Buf outPtr decBuf ct2Buf sckaBuf macBuf cmacBuf ep
      mac cmac decLen q8 off _ accV ab tailPost R hmac_le32 hcmac_len hm8 hc8 (fun h0 => absurd h0 hne0) ?_
    intro _
    have hadd_m : macBuf + BitVec.ofNat 64 off + 8#64 = macBuf + BitVec.ofNat 64 (off + 8) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hadd_c : cmacBuf + BitVec.ofNat 64 off + 8#64 = cmacBuf + BitVec.ofNat 64 (off + 8) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hacc' :
        reduceOr64 (BitVec.truncate 64 (BitVec.zeroExtend 128 (BitVec.truncate 64
          (BitVec.zeroExtend 128 (BitVec.truncate 64
            ((word64OfBytesLE (readSlice cmac off 8) 0).zeroExtend 128 ^^^
             (word64OfBytesLE (readSlice mac off 8) 0).zeroExtend 128)) ||| accV)))) =
          xorOrBytes (mac.take (off + 8)) (cmac.take (off + 8)) 0#8 := by
      rw [b33_acc_trunc64]; exact b33_step_acc hm8 hc8 hacc
    conv_rhs => simp only [b33_rem_step, hadd_m, hadd_c]
    exact ih (off + 8) _ (by omega) hacc'

private theorem ek_ct2_b29_30_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (ss0Buf outPtr decBuf ct2Buf sckaBuf macBuf cmacBuf : BitVec 64) (ep : Epoch)
    (mac cmac : List (BitVec 8)) (decLen : Nat)
    (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp)
    (R : SepProp)
    (hml32 : mac.length = 32) (hcmac_len : cmac.length = 32)
    (hB37 : ∀ (acc64 : BitVec 64),
      acc64.truncate 8 = xorOrBytes mac cmac 0#8 →
      (ptsTo macBuf .full mac ∗ ptsTo cmacBuf .full cmac ∗ R) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 37
          [v64 acc64, v64 ss0Buf, v64 (ab 0 + 2400#64), v64 outPtr, v64 decBuf, v64 ep,
           v64 (BitVec.ofNat 64 mac.length), v64 ct2Buf, v64 sckaBuf, v64 cmacBuf]) :
    (ptsTo macBuf .full mac ∗ ptsTo cmacBuf .full cmac ∗ R) ⊢
      (ct2Ctx deps ab tailPost).wpBlk 29
        [v64 ss0Buf, v64 (ab 0 + 2400#64), v64 outPtr, v64 decBuf, v64 ep,
         v64 (BitVec.ofNat 64 mac.length), v64 ct2Buf, v64 sckaBuf,
         v64 32#64, v64 cmacBuf, v64 (BitVec.ofNat 64 decLen),
         v64 (BitVec.ofNat 64 decLen &&& 24#64),
         v64 (cmacBuf + 16#64), v64 (macBuf + 16#64), v64 32#64,
         Val.v128 0#128, Val.v128 0#128] := by
  have hm2x16 : ptsTo macBuf .full mac =
      (ptsTo macBuf .full (leBytes128 (word128OfBytesLE (mac.take 16) 0)) ∗
       ptsTo (macBuf + 16#64) .full (leBytes128 (word128OfBytesLE (mac.drop 16) 0))) := by
    rw [leBytes128_eq_self _ (by simp [hml32]), leBytes128_eq_self _ (by simp [hml32]),
        ptsTo_32_to_2x16 macBuf mac hml32]
  have hc2x16 : ptsTo cmacBuf .full cmac =
      (ptsTo cmacBuf .full (leBytes128 (word128OfBytesLE (cmac.take 16) 0)) ∗
       ptsTo (cmacBuf + 16#64) .full (leBytes128 (word128OfBytesLE (cmac.drop 16) 0))) := by
    rw [leBytes128_eq_self _ (by simp [hcmac_len]), leBytes128_eq_self _ (by simp [hcmac_len]),
        ptsTo_32_to_2x16 cmacBuf cmac hcmac_len]
  conv_lhs => rw [hm2x16, hc2x16]
  prog_enter; dsimp only [ct2Ctx]; prog_steps_block
  conv_lhs => rw [← hm2x16, ← hc2x16]
  prog_enter
  prog_steps_block 2
  refine ProofLib.Arm64.V5.wpOps_isaRaw_arm64_simd_eval1 (by decide) (by decide) rfl rfl (simdEval_ext16b_8 _ _) ?_
  prog_steps_block
  have hml_bv : BitVec.ofNat 64 mac.length = 32#64 := by rw [hml32]
  prog_branch_fast
  apply hB37
  simp only [BitVec.or_zero, bv_trunc64_zext128]
  rw [reduceOr64_trunc8, bv_trunc64_or, evalSimdExtVal_8_trunc64,
      xorOrBytes_32_eq_simd mac cmac hml32 hcmac_len]

private theorem bv64_and_align8_lt32 (n : Nat) (hn : n < 32) :
    BitVec.ofNat 64 n &&& 0x7ffffffffffffff8#64 = BitVec.ofNat 64 (8 * (n / 8)) := by
  have h : ∀ k : Fin 32,
      BitVec.ofNat 64 k.val &&& 0x7ffffffffffffff8#64 = BitVec.ofNat 64 (8 * (k.val / 8)) := by
    decide
  exact h ⟨n, hn⟩

private theorem ek_ct2_b19_cmp_core {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr : BitVec 64)
    (ep : Epoch) (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp)
    (cmacCap : Nat)
    (decBuf ct2Buf macBuf ss0Buf sckaBuf cmacBuf : BitVec 64)
    (decoded mac cmac : List (BitVec 8))
    (Frame : SepProp)
    (hdec_len : 128 ≤ decoded.length)
    (hmac_eq : mac = decoded.drop 128) (hmac_le32 : mac.length ≤ 32)
    (hcmac_len : cmac.length = 32)
    (hcmac_le : cmac.length ≤ cmacCap) (hcmac_63 : cmacCap < 2 ^ 63) (hcmac_ne : cmacBuf ≠ 0#64)
    (paCur saCur : Nat)
    (hB57 : ∀ (p0_undef : Val), compare_prefix mac cmac = 0#8 →
      (ptsToUninit (ab 0 + 8#64) 8 ∗
       ptsToU64 (ab 0 + 48#64) .full macBuf ∗
       ptsToUninit (ab 0 + 1224#64) 1120 ∗
       (if mac.length = 0 then emp else ptsTo macBuf .full mac ∗ m.Block macBuf mac.length) ∗
       m.Heap paCur saCur ∗ Frame) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 57
          [p0_undef, v64 ss0Buf, v64 (ab 0 + 2400#64), v64 outPtr, v64 (ab 0 + 496#64),
           v64 decBuf, v64 ep, v64 (BitVec.ofNat 64 mac.length), v64 ct2Buf, v64 sckaBuf])
    (hB40 : compare_prefix mac cmac ≠ 0#8 →
      (ptsToUninit (ab 0 + 8#64) 8 ∗
       ptsToU64 (ab 0 + 48#64) .full macBuf ∗
       ptsToUninit (ab 0 + 1224#64) 1120 ∗
       (if mac.length = 0 then emp else ptsTo macBuf .full mac ∗ m.Block macBuf mac.length) ∗
       m.Heap paCur saCur ∗ Frame) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 40
          [v64 ss0Buf, v64 (ab 0 + 2400#64), v64 outPtr, v64 (ab 0 + 496#64),
           v64 decBuf, v64 (BitVec.ofNat 64 mac.length), v64 ct2Buf, v64 sckaBuf]) :
    (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 decoded.length) ∗
     ptsToU64 (ab 0 + 48#64) .full macBuf ∗
     ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 cmacCap) ∗
     ptsToU64 (ab 0 + 1256#64) .full cmacBuf ∗
     ptsToU64 (ab 0 + 1264#64) .full (BitVec.ofNat 64 cmac.length) ∗
     ptsTo cmacBuf .full cmac ∗
     (if mac.length = 0 then emp else ptsTo macBuf .full mac ∗ m.Block macBuf mac.length) ∗
     (ptsToUninit (ab 0 + 1224#64) 24 ∗ ptsToUninit (ab 0 + 1272#64) 1072 ∗
      ptsToUninit (cmacBuf + BitVec.ofNat 64 cmac.length) (cmacCap - cmac.length) ∗
      m.Block cmacBuf cmacCap ∗ m.Heap paCur saCur ∗ Frame)) ⊢
      (ct2Ctx deps ab tailPost).wpBlk 19
        [v64 ss0Buf, v64 (ab 0 + 2400#64), v64 outPtr, v64 decBuf, v64 ep,
         v64 (BitVec.ofNat 64 mac.length), v64 ct2Buf, v64 sckaBuf] := by
  have hmac_len : mac.length = decoded.length - 128 := by rw [hmac_eq, List.length_drop]
  have hdec_le160 : decoded.length ≤ 160 := by omega
  have hcmac_nz : cmacCap ≠ 0 := by omega
  -- Shared B37 -> B38 -> B39 -> B57 (ok) | B40 (err)
  have hB37 : ∀ (acc64 : BitVec 64),
      acc64.truncate 8 = xorOrBytes mac cmac 0#8 →
      (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 decoded.length) ∗
       ptsToU64 (ab 0 + 48#64) .full macBuf ∗
       ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 cmacCap) ∗
       ptsToU64 (ab 0 + 1256#64) .full cmacBuf ∗
       ptsToU64 (ab 0 + 1264#64) .full (BitVec.ofNat 64 cmac.length) ∗
       ptsTo cmacBuf .full cmac ∗
       (if mac.length = 0 then emp else ptsTo macBuf .full mac ∗ m.Block macBuf mac.length) ∗
       (ptsToUninit (ab 0 + 1224#64) 24 ∗ ptsToUninit (ab 0 + 1272#64) 1072 ∗
        ptsToUninit (cmacBuf + BitVec.ofNat 64 cmac.length) (cmacCap - cmac.length) ∗
        m.Block cmacBuf cmacCap ∗ m.Heap paCur saCur ∗ Frame)) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 37
          [v64 acc64, v64 ss0Buf, v64 (ab 0 + 2400#64), v64 outPtr, v64 decBuf, v64 ep,
           v64 (BitVec.ofNat 64 mac.length), v64 ct2Buf, v64 sckaBuf, v64 cmacBuf] := by
    intro acc64 hacc
    prog_enter; dsimp only [ct2Ctx]
    refine ct2_isNonZero_step deps rfl ?_
    prog_steps_block
    have hcm_ne0 : BitVec.ofNat 64 cmacCap ≠ 0#64 := by
      intro h; apply hcmac_nz
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    prog_branch_fast
    -- B38: reclaim ab+8, ab+1248..1264, and cmacBuf, then free(cmacBuf) -> B39
    prog_enter; prog_steps_block
    have hjoin_1224 :
        (ptsToUninit (ab 0 + 1224#64) 24 ∗ ptsToUninit (ab 0 + 1248#64) 8 ∗
         ptsToUninit (ab 0 + 1256#64) 8 ∗ ptsToUninit (ab 0 + 1264#64) 8 ∗
         ptsToUninit (ab 0 + 1272#64) 1072) ⊢ ptsToUninit (ab 0 + 1224#64) 1120 := by
      have h1 := join_uninit_2 (ab 0 + 1224#64) 24 8
      have h2 := join_uninit_2 (ab 0 + 1224#64) 32 8
      have h3 := join_uninit_2 (ab 0 + 1224#64) 40 8
      have h4 := join_uninit_2 (ab 0 + 1224#64) 48 1072
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4
      rw [← h4, ← h3, ← h2, ← h1]; sep_perm
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 decoded.length) ∗
      ptsToUninit (ab 0 + 1224#64) 24 ∗
      ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 cmacCap) ∗
      ptsToU64 (ab 0 + 1256#64) .full cmacBuf ∗
      ptsToU64 (ab 0 + 1264#64) .full (BitVec.ofNat 64 cmac.length) ∗
      ptsToUninit (ab 0 + 1272#64) 1072 ∗
      (ptsTo cmacBuf .full cmac ∗ ptsToUninit (cmacBuf + BitVec.ofNat 64 cmac.length) (cmacCap - cmac.length) ∗ m.Block cmacBuf cmacCap) ∗ _) ?_
    ipm enter as [hS8, hU1224, hC0, hC1, hC2, hU1272, hCm, hRest]
    ipm update hS8u consuming hS8 by ptsToU64_reclaim_8 _ _
    ipm update hC0u consuming hC0 by ptsToU64_reclaim_8 _ _
    ipm update hC1u consuming hC1 by ptsToU64_reclaim_8 _ _
    ipm update hC2u consuming hC2 by ptsToU64_reclaim_8 _ _
    ipm have hAb1224 consuming [hU1224, hC0u, hC1u, hC2u, hU1272] by hjoin_1224
    ipm update [hCmU, hCmB] consuming hCm by reclaim_byteVec_buf m hcmac_le hcmac_63
    ipm exit
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit cmacBuf cmacCap ∗ m.Block cmacBuf cmacCap ∗ m.Heap paCur saCur) ∗ _)
      (ct2_free_step deps cmacBuf cmacCap paCur saCur (by simp) hcmac_ne ?_)
    -- B38 ends with Op.undef (.int .w64) -> BR B39
    refine ProofLib.V4.Tactics.wpOps_undef_erased
      (A := ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased ekCt2Prog (ekCt2Ext deps) {} (fun o _ => onExit o))
      (fun p0_undef _ => ?_)
    dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm]
    -- B39: check (resNz.truncate 32 &&& 0xff#32) == 0 -> B57 (MAC OK) | B40 (MAC FAIL)
    prog_enter; prog_steps_block
    have hcmp_eq : compare_prefix mac cmac = isNonZero (acc64.truncate 8) := by
      rw [compare_prefix_eq_xorOrBytes, hacc]
    have hnz_bv :
        (((BitVec.zeroExtend 64 ((BitVec.zeroExtend 64 (isNonZero (acc64.truncate 8))).truncate 32)).truncate 32) &&&
          255#32) = (compare_prefix mac cmac).zeroExtend 32 := by
      rw [hcmp_eq]; bv_solve
    conv_lhs => simp only [AtomSep.pers_emp, sepConj_emp, emp_sepConj]
    by_cases hcmp0 : compare_prefix mac cmac = 0#8
    · have hcond : (((BitVec.zeroExtend 64 ((BitVec.zeroExtend 64 (isNonZero (acc64.truncate 8))).truncate 32)).truncate 32) &&&
          255#32) = 0#32 := by rw [hnz_bv, hcmp0]; rfl
      prog_branch_fast
      exact Entails.trans (by sep_perm) (hB57 p0_undef hcmp0)
    · have hcond : (((BitVec.zeroExtend 64 ((BitVec.zeroExtend 64 (isNonZero (acc64.truncate 8))).truncate 32)).truncate 32) &&&
          255#32) ≠ 0#32 := by
        rw [hnz_bv]; intro h; apply hcmp0
        have ht := congrArg BitVec.toNat h
        have hlt := (compare_prefix mac cmac).isLt
        simp [BitVec.toNat_setWidth] at ht
        rw [Nat.mod_eq_of_lt (by omega : (compare_prefix mac cmac).toNat < 4294967296)] at ht
        exact BitVec.eq_of_toNat_eq ht
      prog_branch_fast
      exact Entails.trans (by sep_perm) (hB40 hcmp0)
  -- Shared B35: enter B36 from `(off, acc64)` with `off < mac.length`
  have hB35 : ∀ (off : Nat) (acc64 : BitVec 64),
      off < mac.length → mac.length ≠ 0 →
      acc64.truncate 8 = xorOrBytes (mac.take off) (cmac.take off) 0#8 →
      (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 decoded.length) ∗
       ptsToU64 (ab 0 + 48#64) .full macBuf ∗
       ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 cmacCap) ∗
       ptsToU64 (ab 0 + 1256#64) .full cmacBuf ∗
       ptsToU64 (ab 0 + 1264#64) .full (BitVec.ofNat 64 cmac.length) ∗
       ptsTo cmacBuf .full cmac ∗
       ptsTo macBuf .full mac ∗ m.Block macBuf mac.length ∗
       (ptsToUninit (ab 0 + 1224#64) 24 ∗ ptsToUninit (ab 0 + 1272#64) 1072 ∗
        ptsToUninit (cmacBuf + BitVec.ofNat 64 cmac.length) (cmacCap - cmac.length) ∗
        m.Block cmacBuf cmacCap ∗ m.Heap paCur saCur ∗ Frame)) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 35
          [v64 acc64, v64 ss0Buf, v64 (ab 0 + 2400#64), v64 outPtr, v64 decBuf, v64 ep,
           v64 (BitVec.ofNat 64 mac.length), v64 ct2Buf, v64 sckaBuf,
           v64 (BitVec.ofNat 64 off), v64 cmacBuf, v64 (BitVec.ofNat 64 decoded.length)] := by
    intro off acc64 hoff hmac_nz hacc
    prog_enter; dsimp only [ct2Ctx]; prog_steps_block
    have hrem_eq : BitVec.ofNat 64 decoded.length - BitVec.ofNat 64 off - 128#64 =
        BitVec.ofNat 64 ((mac.length - off - 1) + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le, BitVec.toNat_sub_of_le] <;>
        simp [BitVec.le_def, BitVec.toNat_ofNat] <;> omega
    conv_rhs => simp only [hrem_eq]
    refine Entails.trans (by sep_perm)
      (ek_ct2_b36_loop_ok deps ss0Buf outPtr decBuf ct2Buf sckaBuf macBuf cmacBuf ep
        mac cmac ab tailPost _ hmac_le32 hcmac_len
        (fun a ha => Entails.trans (by simp only [hmac_nz, ↓reduceIte]; sep_perm) (hB37 a ha))
        (mac.length - off - 1) off acc64 (by omega) hacc)
  -- Hide CmacDead + Frame behind one opaque `Rest` during B19..B36!
  generalize hRest :
    (ptsToUninit (ab 0 + 1224#64) 24 ∗ ptsToUninit (ab 0 + 1272#64) 1072 ∗
     ptsToUninit (cmacBuf + BitVec.ofNat 64 cmac.length) (cmacCap - cmac.length) ∗
     m.Block cmacBuf cmacCap ∗ m.Heap paCur saCur ∗ Frame) = Rest
  rw [hRest] at hB37 hB35
  -- B19: load cmacBuf, branch mac.length == 0
  prog_enter; dsimp only [ct2Ctx]; prog_steps_block
  by_cases hmac0 : mac.length = 0
  · simp only [hmac0, ↓reduceIte, emp_sepConj]
    prog_branch_fast
    prog_enter; prog_steps_block
    have hmac_nil : mac = [] := List.eq_nil_of_length_eq_zero hmac0
    have h37_0 := hB37 0#64 (by rw [hmac_nil, xorOrBytes_nil_left]; rfl)
    simp only [hmac0, ↓reduceIte, emp_sepConj] at h37_0
    exact Entails.trans (by sep_perm) h37_0
  · simp only [hmac0, ↓reduceIte]
    have hmac_bv_ne0 : BitVec.ofNat 64 mac.length ≠ 0#64 := by
      intro h; apply hmac0
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    prog_branch_fast
    -- B20: load decoded.length, cmac.length; check cmac.length ≤ decoded.length - 129 (false!)
    prog_enter; prog_steps_block
    have hgt128 : ¬ (BitVec.ofNat 64 cmac.length ≤ BitVec.ofNat 64 decoded.length - 129#64) := by
      intro hle
      have hle129 : (129#64 : BitVec 64) ≤ BitVec.ofNat 64 decoded.length := by
        simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : decoded.length < 2 ^ 64)]; omega
      have hsub129 : (BitVec.ofNat 64 decoded.length - 129#64).toNat = mac.length - 1 := by
        simp only [BitVec.toNat_sub_of_le hle129, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : decoded.length < 2 ^ 64)]; omega
      simp only [BitVec.le_def, hsub129, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : cmac.length < 2 ^ 64)] at hle; omega
    prog_branch_fast
    -- B21: branch 8 ≤ mac.length -> B26 | B22 -> B35
    prog_enter; prog_steps_block
    by_cases hge8 : 8 ≤ mac.length
    · have hbv_ge8 : (8#64 : BitVec 64) ≤ BitVec.ofNat 64 mac.length := by
        simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : mac.length < 2 ^ 64)]; omega
      prog_branch_fast
      -- B26: branch 32 ≤ mac.length -> B28..B30 | B27..B34
      prog_enter; prog_steps_block
      by_cases hge32 : 32 ≤ mac.length
      · have hml32 : mac.length = 32 := by omega
        have hbv_ge32 : (32#64 : BitVec 64) ≤ BitVec.ofNat 64 mac.length := by
          rw [hml32]; decide
        prog_branch_fast
        -- B28: load macBuf -> B29
        prog_enter; prog_steps_block
        have hand32 : BitVec.ofNat 64 mac.length &&& 0x7fffffffffffffe0#64 = 32#64 := by rw [hml32]; rfl
        conv_rhs => simp only [hand32]
        refine Entails.trans (by sep_perm)
          (ek_ct2_b29_30_ok deps ss0Buf outPtr decBuf ct2Buf sckaBuf macBuf cmacBuf ep
            mac cmac decoded.length ab tailPost _ hml32 hcmac_len
            (fun a ha => Entails.trans (by simp only [hmac0, ↓reduceIte]; sep_perm) (hB37 a ha)))
      · -- B27 -> B32 -> B33 (8B loop, 1..3 iters) -> B34 -> B37 | B35
        have hml_lt32 : mac.length < 32 := by omega
        have hbv_lt32 : ¬ ((32#64 : BitVec 64) ≤ BitVec.ofNat 64 mac.length) := by
          simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : mac.length < 2 ^ 64)]; omega
        prog_branch_fast
        let q8 := mac.length / 8
        have hq8_pos : 1 ≤ q8 ∧ q8 ≤ 3 := by omega
        have hand8 : BitVec.ofNat 64 mac.length &&& 0x7ffffffffffffff8#64 = BitVec.ofNat 64 (8 * q8) :=
          bv64_and_align8_lt32 mac.length hml_lt32
        prog_enter; prog_steps_block
        prog_enter; prog_steps_block 3
        refine ProofLib.Arm64.V5.wpOps_isaRaw_arm64_simd_eval1 (by decide) (by decide) rfl rfl simdEval_ins_b0_zero ?_
        conv_rhs => simp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList,
          ProofLib.V4.envGet, List.map, List.getD_eq_getElem?_getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        have hq8_sub : (0#64 : BitVec 64) - BitVec.ofNat 64 (8 * q8) =
            0#64 - BitVec.ofNat 64 (8 * (q8 - 1 + 1)) := by
          rw [show 8 * (q8 - 1 + 1) = 8 * q8 by omega]
        conv_rhs => simp only [hand8, BitVec.or_zero, BitVec.add_zero, hq8_sub]
        refine Entails.trans
          (by sep_perm : _ ⊢ ptsTo macBuf .full mac ∗ ptsTo cmacBuf .full cmac ∗ _) ?_
        have hargs33 :
            [Val.int .w64 ss0Buf, Val.int .w64 (ab 0 + 2400#64), Val.int .w64 outPtr, Val.int .w64 decBuf, Val.int .w64 ep,
             Val.int .w64 (BitVec.ofNat 64 mac.length), Val.int .w64 ct2Buf, Val.int .w64 sckaBuf,
             Val.int .w64 (BitVec.ofNat 64 (8 * q8)), Val.int .w64 cmacBuf, Val.int .w64 (BitVec.ofNat 64 decoded.length),
             Val.int .w64 (0#64 - BitVec.ofNat 64 (8 * (q8 - 1 + 1))),
             Val.int .w64 cmacBuf, Val.int .w64 macBuf, Val.v128 0#128] =
            [v64 ss0Buf, v64 (ab 0 + 2400#64), v64 outPtr, v64 decBuf, v64 ep,
             v64 (BitVec.ofNat 64 mac.length), v64 ct2Buf, v64 sckaBuf,
             v64 (BitVec.ofNat 64 (8 * q8)), v64 cmacBuf, v64 (BitVec.ofNat 64 decoded.length),
             v64 (0#64 - BitVec.ofNat 64 (8 * (q8 - 1 + 1))),
             v64 (cmacBuf + BitVec.ofNat 64 0), v64 (macBuf + BitVec.ofNat 64 0), Val.v128 0#128] := by
          simp [v64]
        rw [hargs33]
        refine ek_ct2_b33_loop_ok deps ss0Buf outPtr decBuf ct2Buf sckaBuf macBuf cmacBuf ep
          mac cmac decoded.length q8 ab tailPost _ hml_lt32 hcmac_len rfl hq8_pos ?_ ?_
          (q8 - 1) 0 0#128 (by omega) (by simp [reduceOr64_zero])
        · intro a ha
          exact Entails.trans (by simp only [hmac0, ↓reduceIte]; sep_perm) (hB37 a ha)
        · intro a hlt ha
          exact Entails.trans (by sep_perm) (hB35 (8 * q8) a hlt hmac0 ha)
    · -- B22 (`1 ≤ mac.length < 8`) -> B35 -> B36
      have hbv_lt8 : ¬ ((8#64 : BitVec 64) ≤ BitVec.ofNat 64 mac.length) := by
        simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : mac.length < 2 ^ 64)]; omega
      prog_branch_fast
      prog_enter; prog_steps_block
      exact Entails.trans (by sep_perm) (hB35 0 0#64 (by omega) hmac0 (by simp))

private theorem ek_ct2_b19_cmp_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (pa sa : Nat)
    (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp)
    (dec1 : PolyDecoder) (auth' : Authenticator)
    (rkCap' mkCap' decCap dkCap ct1Cap infoCap cmacCap : Nat)
    (rkBuf' mkBuf' decBuf dkBuf ct1Buf ct2Buf macBuf ss0Buf infoBuf sckaBuf cmacBuf : BitVec 64)
    (scka ss0 info dk ct12 decoded mac cmac : List (BitVec 8))
    (roCell : SepProp)
    (hab_bnd : (ab 0).toNat + 2400 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hdec_len : 128 ≤ decoded.length)
    (hmac_eq : mac = decoded.drop 128) (hmac_le32 : mac.length ≤ 32)
    (hcmac_len : cmac.length = 32)
    (hcmac_le : cmac.length ≤ cmacCap) (hcmac_63 : cmacCap < 2 ^ 63) (hcmac_ne : cmacBuf ≠ 0#64)
    (herr_fn : (compare_prefix mac cmac != 0#8) = true →
      self.recv_ct2_chunk K ep chunk = .error (.err .macVerifyFailed))
    (hok_fn : (compare_prefix mac cmac != 0#8) = false →
      ep ≠ BitVec.allOnes 64 ∧
      self.recv_ct2_chunk K ep chunk = .ok (.done (⟨⟨ep + 1#64, auth'⟩, emptyPolyDecoder 48⟩, ⟨ep, scka⟩)))
    (hrk_len : auth'.rootKey.length = 32) (hmk_len : auth'.macKey.length = 32)
    (hrk_le : auth'.rootKey.length ≤ rkCap') (hrk_63 : rkCap' < 2 ^ 63) (hrk_ne : rkBuf' ≠ 0#64) (hrk_bnd : rkBuf'.toNat + rkCap' ≤ 2 ^ 64)
    (hmk_le : auth'.macKey.length ≤ mkCap') (hmk_63 : mkCap' < 2 ^ 63) (hmk_ne : mkBuf' ≠ 0#64) (hmk_bnd : mkBuf'.toNat + mkCap' ≤ 2 ^ 64)
    (hdec_63 : decCap < 2 ^ 63) (hdec_ne : decBuf ≠ 0#64)
    (hdk_len : dk.length = 2400) (hdk_le : dk.length ≤ dkCap) (hdk_63 : dkCap < 2 ^ 63) (hdk_ne : dkBuf ≠ 0#64)
    (hct1_len : ct12.length = 1088) (hct1_le : ct12.length ≤ ct1Cap) (hct1_63 : ct1Cap < 2 ^ 63) (hct1_ne : ct1Buf ≠ 0#64)
    (hinfo_len : info.length = 41) (hinfo_le : info.length ≤ infoCap) (hinfo_63 : infoCap < 2 ^ 63) (hinfo_ne : infoBuf ≠ 0#64)
    (hscka_len : scka.length = 32) (hscka_ne : sckaBuf ≠ 0#64)
    (hss0_len : ss0.length = 32) (hss0_ne : ss0Buf ≠ 0#64)
    (hct2_ne : ct2Buf ≠ 0#64)
    (hmac_ok : mac.length ≠ 0 → macBuf ≠ 0#64)
    (htail_post : ∀ (paF saF : Nat),
      pa - ekSentCt1PhysNeed deps self ≤ paF → sa - ekSentCt1SlotsNeed deps self ≤ saF →
      (EkSentCt1RecvCt2ResOwn m.Block outPtr .full (self.recv_ct2_chunk K ep chunk) ∗
       ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
       m.Heap paF saF ∗ ctx ∗ roCell) ⊢ tailPost [])
    (paCur saCur : Nat)
    (hpa_al32 : mallocPhysCost 32 ≤ paCur) (hsa_al32 : mallocSlotsCost 32 ≤ saCur)
    (hpaAfter : pa - ekSentCt1PhysNeed deps self ≤ paCur - mallocPhysCost 32)
    (hsaAfter : sa - ekSentCt1SlotsNeed deps self ≤ saCur - mallocSlotsCost 32) :
    let authBs' := authBsOf rkCap' rkBuf' auth'.rootKey.length mkCap' mkBuf' auth'.macKey.length
    (ptsToUninit outPtr 0x1f8 ∗ ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
     ptsToU64 (ab 0) .full mkBuf' ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 decoded.length) ∗
     ptsToU64 (ab 0 + 16#64) .full infoBuf ∗ ptsToU64 (ab 0 + 24#64) .full dkBuf ∗
     ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 decCap) ∗ ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 dkCap) ∗
     ptsToU64 (ab 0 + 48#64) .full macBuf ∗ ptsToU64 (ab 0 + 56#64) .full ct1Buf ∗
     ptsToUninit (ab 0 + 64#64) 8 ∗
     PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1 ∗
     ptsToUninit (ab 0 + 472#64) 696 ∗
     ptsTo (ab 0 + 1168#64) .full authBs' ∗
     ptsToU64 (ab 0 + 1216#64) .full (BitVec.ofNat 64 ct1Cap) ∗
     ptsToUninit (ab 0 + 1224#64) 24 ∗
     ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 cmacCap) ∗
     ptsToU64 (ab 0 + 1256#64) .full cmacBuf ∗
     ptsToU64 (ab 0 + 1264#64) .full (BitVec.ofNat 64 cmac.length) ∗
     ptsToUninit (ab 0 + 1272#64) 1072 ∗
     ptsToU64 (ab 0 + 2344#64) .full (BitVec.ofNat 64 infoCap) ∗
     ptsToUninit (ab 0 + 2352#64) 48 ∗
     ptsTo cmacBuf .full cmac ∗ ptsToUninit (cmacBuf + BitVec.ofNat 64 cmac.length) (cmacCap - cmac.length) ∗ m.Block cmacBuf cmacCap ∗
     ptsTo sckaBuf .full scka ∗ m.Block sckaBuf 32 ∗
     ptsTo infoBuf .full info ∗ ptsToUninit (infoBuf + BitVec.ofNat 64 info.length) (infoCap - info.length) ∗ m.Block infoBuf infoCap ∗
     ptsTo ss0Buf .full ss0 ∗ m.Block ss0Buf 32 ∗
     ptsTo ct1Buf .full ct12 ∗ ptsToUninit (ct1Buf + BitVec.ofNat 64 ct12.length) (ct1Cap - ct12.length) ∗ m.Block ct1Buf ct1Cap ∗
     ptsTo dkBuf .full dk ∗ ptsToUninit (dkBuf + BitVec.ofNat 64 dk.length) (dkCap - dk.length) ∗ m.Block dkBuf dkCap ∗
     ptsTo rkBuf' .full auth'.rootKey ∗ ptsToUninit (rkBuf' + BitVec.ofNat 64 auth'.rootKey.length) (rkCap' - auth'.rootKey.length) ∗ m.Block rkBuf' rkCap' ∗
     ptsTo mkBuf' .full auth'.macKey ∗ ptsToUninit (mkBuf' + BitVec.ofNat 64 auth'.macKey.length) (mkCap' - auth'.macKey.length) ∗ m.Block mkBuf' mkCap' ∗
     (if mac.length = 0 then emp else ptsTo macBuf .full mac ∗ m.Block macBuf mac.length) ∗
     ptsToUninit ct2Buf 128 ∗ m.Block ct2Buf 128 ∗
     (if decCap = 0 then emp else ptsToUninit decBuf decCap ∗ m.Block decBuf decCap) ∗
     m.Heap paCur saCur ∗ ctx ∗ roCell) ⊢
      (ct2Ctx deps ab tailPost).wpBlk 19
        [v64 ss0Buf, v64 (ab 0 + 2400#64), v64 outPtr, v64 decBuf, v64 ep,
         v64 (BitVec.ofNat 64 mac.length), v64 ct2Buf, v64 sckaBuf] := by
  intro authBs'
  have hmac_lt63 : mac.length < 2 ^ 63 := by omega
  obtain ⟨hB55, hB54, hB53⟩ := ek_ct2_b53_b55_ok deps outPtr selfPtr chunkPtr dqChunk self ep chunk
    pa sa ab tailPost dec1 decCap decBuf roCell hab_bnd hout_bnd hdec_63 hdec_ne htail_post
  let Frame : SepProp :=
    ptsToUninit outPtr 0x1f8 ∗ ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
    ptsToU64 (ab 0) .full mkBuf' ∗
    ptsToU64 (ab 0 + 16#64) .full infoBuf ∗ ptsToU64 (ab 0 + 24#64) .full dkBuf ∗
    ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 decCap) ∗ ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 dkCap) ∗
    ptsToU64 (ab 0 + 56#64) .full ct1Buf ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
    PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1 ∗
    ptsToUninit (ab 0 + 472#64) 696 ∗
    ptsTo (ab 0 + 1168#64) .full authBs' ∗
    ptsToU64 (ab 0 + 1216#64) .full (BitVec.ofNat 64 ct1Cap) ∗
    ptsToU64 (ab 0 + 2344#64) .full (BitVec.ofNat 64 infoCap) ∗
    ptsToUninit (ab 0 + 2352#64) 48 ∗
    ptsTo sckaBuf .full scka ∗ m.Block sckaBuf 32 ∗
    ptsTo infoBuf .full info ∗ ptsToUninit (infoBuf + BitVec.ofNat 64 info.length) (infoCap - info.length) ∗ m.Block infoBuf infoCap ∗
    ptsTo ss0Buf .full ss0 ∗ m.Block ss0Buf 32 ∗
    ptsTo ct1Buf .full ct12 ∗ ptsToUninit (ct1Buf + BitVec.ofNat 64 ct12.length) (ct1Cap - ct12.length) ∗ m.Block ct1Buf ct1Cap ∗
    ptsTo dkBuf .full dk ∗ ptsToUninit (dkBuf + BitVec.ofNat 64 dk.length) (dkCap - dk.length) ∗ m.Block dkBuf dkCap ∗
    ptsTo rkBuf' .full auth'.rootKey ∗ ptsToUninit (rkBuf' + BitVec.ofNat 64 auth'.rootKey.length) (rkCap' - auth'.rootKey.length) ∗ m.Block rkBuf' rkCap' ∗
    ptsTo mkBuf' .full auth'.macKey ∗ ptsToUninit (mkBuf' + BitVec.ofNat 64 auth'.macKey.length) (mkCap' - auth'.macKey.length) ∗ m.Block mkBuf' mkCap' ∗
    ptsToUninit ct2Buf 128 ∗ m.Block ct2Buf 128 ∗
    (if decCap = 0 then emp else ptsToUninit decBuf decCap ∗ m.Block decBuf decCap) ∗
    ctx ∗ roCell
  refine Entails.trans (by dsimp only [Frame]; sep_perm)
    (ek_ct2_b19_cmp_core deps outPtr ep ab tailPost cmacCap decBuf ct2Buf macBuf ss0Buf sckaBuf cmacBuf
      decoded mac cmac Frame hdec_len hmac_eq hmac_le32 hcmac_len hcmac_le hcmac_63 hcmac_ne
      paCur saCur ?_ ?_)
  · intro p0_undef hcmp0
    obtain ⟨hep_ne, hres_done⟩ := hok_fn (by rw [hcmp0]; rfl)
    exact Entails.trans (by dsimp only [Frame]; sep_perm)
      (ek_ct2_b57_ok deps outPtr selfPtr chunkPtr dqChunk self ep chunk pa sa ab tailPost p0_undef
        dec1 auth' rkCap' mkCap' decCap dkCap ct1Cap infoCap
        rkBuf' mkBuf' decBuf dkBuf ct1Buf ct2Buf macBuf ss0Buf infoBuf sckaBuf
        scka ss0 info dk ct12 mac roCell hout_bnd hep_ne hres_done
        hrk_len hmk_len hrk_le hrk_63 hrk_ne hrk_bnd hmk_le hmk_63 hmk_ne hmk_bnd
        hdec_63 hdk_len hdk_le hdk_63 hdk_ne hct1_len hct1_le hct1_63 hct1_ne
        hinfo_len hinfo_le hinfo_63 hinfo_ne hscka_len hscka_ne hss0_len hss0_ne
        hct2_ne hmac_lt63 hmac_ok hB55 hB54 paCur saCur hpa_al32 hsa_al32 hpaAfter hsaAfter)
  · intro hcmp0
    have hcmp_nz : (compare_prefix mac cmac != 0#8) = true := by simp [bne_iff_ne, hcmp0]
    exact Entails.trans (by dsimp only [Frame]; sep_perm)
      (ek_ct2_b40_err_ok deps outPtr selfPtr chunkPtr dqChunk self ep chunk pa sa ab tailPost
        dec1 auth' rkCap' mkCap' decCap dkCap ct1Cap infoCap
        rkBuf' mkBuf' decBuf dkBuf ct1Buf ct2Buf macBuf ss0Buf infoBuf sckaBuf
        scka ss0 info dk ct12 mac roCell
        hrk_len hmk_len hrk_le hrk_63 hrk_ne hmk_le hmk_63 hmk_ne
        hdk_len hdk_le hdk_63 hdk_ne hct1_len hct1_le hct1_63 hct1_ne
        hinfo_len hinfo_le hinfo_63 hinfo_ne hscka_len hscka_ne hss0_len hss0_ne
        hct2_ne hmac_lt63 hmac_ok
        (fun paF saF hpaF hsaF => hB53 paF saF (herr_fn hcmp_nz) hpaF hsaF)
        paCur saCur (by omega) (by omega))

/-! ## 5b. Ciphertext Concat, HMAC, & MAC-Input Free (`B17..B18`) -/

private theorem ct2_bupd_pair {A A' B B' : SepProp} (h1 : A ⊢ |==> A') (h2 : B ⊢ |==> B') :
    (A ∗ B) ⊢ |==> (A' ∗ B') :=
  Entails.trans (sepConj_mono h1 h2) (AtomSep.bupd_sepConj A' B')

private theorem ct2_bupd_left_of {A A' B G : SepProp} (hElim : (|==> G) ⊢ G)
    (h1 : A ⊢ |==> A') (hCont : (A' ∗ B) ⊢ G) : (A ∗ B) ⊢ G :=
  Entails.trans (Entails.trans (sepConj_mono_left B h1) (AtomSep.bupd_frame_r A' B))
    (Entails.trans (AtomSep.bupd_mono hCont) hElim)

private theorem ct2_bupd_left {A A' B G : SepProp} [hE : AtomSep.IPM.ElimBupd G]
    (h1 : A ⊢ |==> A') (hCont : (A' ∗ B) ⊢ G) : (A ∗ B) ⊢ G :=
  ct2_bupd_left_of hE.elim_bupd h1 hCont

private local instance instElimBupdWpOpsLoadProg (P : ProofLib.Core.V5.MidProg)
    (ext : ProofLib.Arm64.V4.Arm64EnvCtx) (cfg : ProofLib.Arm64.V4.Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect ProofLib.Arm64.V4.arm64V4Arch.DivW) → Prop)
    (w : ProofLib.V4.MemW) (addrVar : ProofLib.V4.VarId) (rest : List ProofLib.V4.Op)
    (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased P ext cfg onExit)
        .erased ext cfg ab onExit (.load w addrVar :: rest) env k) :=
  ProofLib.Core.V5.instElimBupdWpOpsLoad
    (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased P ext cfg onExit)
    ext cfg ab onExit w addrVar rest env k

private local instance instElimBupdWpOpsPureProg (P : ProofLib.Core.V5.MidProg)
    (ext : ProofLib.Arm64.V4.Arm64EnvCtx) (cfg : ProofLib.Arm64.V4.Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect ProofLib.Arm64.V4.arm64V4Arch.DivW) → Prop)
    (pop : ProofLib.V4.CorePureOp) (argVars : List ProofLib.V4.VarId) (rest : List ProofLib.V4.Op)
    (env : List Val) (k : List Val → SepProp)
    [hRest : AtomSep.IPM.ElimBupd
      (ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased P ext cfg onExit)
        .erased ext cfg ab onExit rest
        (ProofLib.V4.evalCorePureOp
          ((ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased P ext cfg onExit).symAddr ext)
          ab ((ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased P ext cfg onExit).tlsBase cfg)
          pop (ProofLib.V4.envGetList env argVars) :: env) k)] :
    AtomSep.IPM.ElimBupd
      (ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased P ext cfg onExit)
        .erased ext cfg ab onExit (.pure pop argVars :: rest) env k) :=
  ProofLib.Core.V5.instElimBupdWpOpsPure
    (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased P ext cfg onExit)
    ext cfg ab onExit pop argVars rest env k (hRest := hRest)

private theorem ptsTo_encodeLE64 (p v : BitVec 64) :
    ptsTo p .full (ProofLib.V4.Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 p .full v := rfl

private theorem progArch_symAddr_ekCt2 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (s : SymId) :
    (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased ekCt2Prog (ekCt2Ext deps)
      { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr (ekCt2Ext deps) s = ekCt2SymAddr pl s := rfl

private theorem bvBswap64_eq_rev64 (v : BitVec 64) : ProofLib.V4.bvBswap .w64 v = rev64 v := by
  unfold ProofLib.V4.bvBswap AsmCore.rev64; bv_solve

private theorem ptsTo_32_split (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 32) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) := by
  have h1 := LibsignalBinary.Proofs.Spqr.RelocOwn.ptsTo_split_16 p .full bs (by omega) (by omega)
  have h2 : bs.drop 16 = leBytes128 (word128OfBytesLE bs 16) := by
    have hr := AtomSep.Pure.leBytes128_word128OfBytesLE_eq_readSlice (bs := bs) (off := 16) (by omega)
    unfold readSlice at hr
    rw [List.take_of_length_le (by simp [h])] at hr; exact hr.symm
  rw [h1, h2]

private theorem ptsTo_48_split (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 48) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32))) := by
  have h1 := LibsignalBinary.Proofs.Spqr.RelocOwn.ptsTo_split_16 p .full bs (by omega) (by omega)
  have h2 := ptsTo_32_split (p + 16#64) (bs := bs.drop 16) (by simp [h])
  have hw16 : leBytes128 (word128OfBytesLE (bs.drop 16) 0) = leBytes128 (word128OfBytesLE bs 16) := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE_eq_readSlice (by simp [h]),
        AtomSep.Pure.leBytes128_word128OfBytesLE_eq_readSlice (by omega)]
    simp [readSlice]
  have hw32 : leBytes128 (word128OfBytesLE (bs.drop 16) 16) = leBytes128 (word128OfBytesLE bs 32) := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE_eq_readSlice (by simp [h]),
        AtomSep.Pure.leBytes128_word128OfBytesLE_eq_readSlice (by omega)]
    simp [readSlice, List.drop_drop]
  rw [h1, h2, hw16, hw32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsTo_48_split_add (b o : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 48) :
    ptsTo (b + o) .full bs =
      (ptsTo (b + o) .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (b + (o + 16#64)) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (b + (o + 32#64)) .full (leBytes128 (word128OfBytesLE bs 32))) := by
  simpa only [BitVec.add_assoc] using ptsTo_48_split (b + o) h

private theorem ptsToUninit_128_split (p : BitVec 64) :
    ptsToUninit p 128 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
       ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16 ∗
       ptsToUninit (p + 96#64) 16 ∗ ptsToUninit (p + 112#64) 16) := by
  have h1 := AtomSep.ptsToUninit_split p 16 112 (by omega)
  have h2 := AtomSep.ptsToUninit_split (p + 16#64) 16 96 (by omega)
  have h3 := AtomSep.ptsToUninit_split (p + 32#64) 16 80 (by omega)
  have h4 := AtomSep.ptsToUninit_split (p + 48#64) 16 64 (by omega)
  have h5 := AtomSep.ptsToUninit_split (p + 64#64) 16 48 (by omega)
  have h6 := AtomSep.ptsToUninit_split (p + 80#64) 16 32 (by omega)
  have h7 := AtomSep.ptsToUninit_split (p + 96#64) 16 16 (by omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, h3, h4, h5, h6, h7]

private theorem ptsToUninit_128_split_add (b o : BitVec 64) :
    ptsToUninit (b + o) 128 =
      (ptsToUninit (b + o) 16 ∗ ptsToUninit (b + (o + 16#64)) 16 ∗ ptsToUninit (b + (o + 32#64)) 16 ∗
       ptsToUninit (b + (o + 48#64)) 16 ∗ ptsToUninit (b + (o + 64#64)) 16 ∗ ptsToUninit (b + (o + 80#64)) 16 ∗
       ptsToUninit (b + (o + 96#64)) 16 ∗ ptsToUninit (b + (o + 112#64)) 16) := by
  simpa only [BitVec.add_assoc] using ptsToUninit_128_split (b + o)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2000 in
private theorem ek_ct2_b17_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (pa sa : Nat)
    (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp)
    (dec1 : PolyDecoder) (auth' : (spqrAuthApi F).Authenticator)
    (rkCap' mkCap' decCap dkCap ct1Cap' infoCap : Nat)
    (rkBuf' mkBuf' decBuf dkBuf ct1Buf' ct2Buf macBuf ss0Buf infoBuf sckaBuf : BitVec 64)
    (scka ss0 info dk ct1Self decoded ct2 mac : List (BitVec 8))
    (hab_bnd : (ab 0).toNat + 2400 ≤ 2 ^ 64) (hab0_al8 : (ab 0).toNat % 8 = 0)
    (hout_bnd : outPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hctl_ro_bnd : (pl.atomAddr ctLabelAtom.id).toNat + 35 ≤ 2 ^ 48)
    (hdec_ge128 : 128 ≤ decoded.length) (_hct2_eq : ct2 = decoded.take 128) (hmac_eq : mac = decoded.drop 128)
    (hct2_len : ct2.length = 128) (hmac_le32 : mac.length ≤ 32)
    (herr_fn :
      let cmac := (hmacWith F auth'.macKey (Authenticator.ctLabel ++ toBEBytes 8 ep ++ (ct1Self ++ ct2))).take 32
      (compare_prefix mac cmac != 0#8) = true → self.recv_ct2_chunk K ep chunk = .error (.err .macVerifyFailed))
    (hok_fn :
      let cmac := (hmacWith F auth'.macKey (Authenticator.ctLabel ++ toBEBytes 8 ep ++ (ct1Self ++ ct2))).take 32
      (compare_prefix mac cmac != 0#8) = false →
        ep ≠ BitVec.allOnes 64 ∧
        self.recv_ct2_chunk K ep chunk = .ok (.done (⟨⟨ep + 1#64, auth'⟩, emptyPolyDecoder 48⟩, ⟨ep, scka⟩)))
    (hrk_len' : auth'.rootKey.length = 32) (hmk_len' : auth'.macKey.length = 32)
    (hrk_le' : auth'.rootKey.length ≤ rkCap') (hrk_63' : rkCap' < 2 ^ 63) (hrk_ne' : rkBuf' ≠ 0#64) (hrk_bnd' : rkBuf'.toNat + rkCap' ≤ 2 ^ 64)
    (hmk_le' : auth'.macKey.length ≤ mkCap') (hmk_63' : mkCap' < 2 ^ 63) (hmk_ne' : mkBuf' ≠ 0#64) (hmk_bnd' : mkBuf'.toNat + mkCap' ≤ 2 ^ 64)
    (hdec_nz : decCap ≠ 0) (hdec_63 : decCap < 2 ^ 63) (hdec_ne : decBuf ≠ 0#64)
    (hdk_len : dk.length = 2400) (hdk_le : dk.length ≤ dkCap) (hdk_63 : dkCap < 2 ^ 63) (hdk_ne : dkBuf ≠ 0#64)
    (hct1_len : ct1Self.length = 960) (hcap_ge : 1088 ≤ ct1Cap') (hcap_63 : ct1Cap' < 2 ^ 63) (hbuf'_ne : ct1Buf' ≠ 0#64) (hbuf'_bnd : ct1Buf'.toNat + ct1Cap' ≤ 2 ^ 64)
    (hinfo_len : info.length = 41) (hinfo_le : info.length ≤ infoCap) (hinfo_63 : infoCap < 2 ^ 63) (hinfo_ne : infoBuf ≠ 0#64)
    (hscka_len32 : scka.length = 32) (hscka_ne : sckaBuf ≠ 0#64)
    (hss0_len : ss0.length = 32) (hss0_ne : ss0Buf ≠ 0#64)
    (hct2_ne : ct2Buf ≠ 0#64) (hmac_ok : mac.length ≠ 0 → macBuf ≠ 0#64)
    (roOther : SepProp)
    (htp : ∀ (paF saF : Nat),
      pa - ekSentCt1PhysNeed deps self ≤ paF → sa - ekSentCt1SlotsNeed deps self ≤ saF →
      (EkSentCt1RecvCt2ResOwn m.Block outPtr .full (self.recv_ct2_chunk K ep chunk) ∗
       ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
       m.Heap paF saF ∗ ctx ∗ (roOther ∗ ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel)) ⊢ tailPost [])
    (pa8 sa8 : Nat)
    (hpa8 : pa - ekSentCt1PhysNeed deps self + (optAllocPhysCost 1131 + deps.hmacPhysNeed + mallocPhysCost 32) ≤ pa8)
    (hsa8 : sa - ekSentCt1SlotsNeed deps self + (optAllocSlotsCost 1131 + deps.hmacSlotsNeed + mallocSlotsCost 32) ≤ sa8) :
    let authBs' := authBsOf rkCap' rkBuf' auth'.rootKey.length mkCap' mkBuf' auth'.macKey.length
    (ptsToUninit outPtr 0x1f8 ∗ ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
     ptsToUninit (ab 0) 8 ∗
     ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 decoded.length) ∗
     ptsToU64 (ab 0 + 16#64) .full infoBuf ∗ ptsToU64 (ab 0 + 24#64) .full dkBuf ∗
     ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 decCap) ∗ ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 dkCap) ∗
     ptsToU64 (ab 0 + 48#64) .full macBuf ∗ ptsToU64 (ab 0 + 56#64) .full ct1Buf' ∗
     ptsToUninit (ab 0 + 64#64) 8 ∗
     PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1 ∗
     ptsToUninit (ab 0 + 472#64) 696 ∗
     ptsTo (ab 0 + 1168#64) .full authBs' ∗
     ptsToU64 (ab 0 + 1216#64) .full (BitVec.ofNat 64 ct1Cap') ∗
     ptsToU64 (ab 0 + 1224#64) .full ct1Buf' ∗
     ptsToU64 (ab 0 + 1232#64) .full 960#64 ∗
     ptsToUninit (ab 0 + 1240#64) 1104 ∗
     ptsToU64 (ab 0 + 2344#64) .full (BitVec.ofNat 64 infoCap) ∗
     ptsToUninit (ab 0 + 2352#64) 48 ∗
     ptsTo sckaBuf .full scka ∗ m.Block sckaBuf 32 ∗
     ptsTo infoBuf .full info ∗ ptsToUninit (infoBuf + BitVec.ofNat 64 info.length) (infoCap - info.length) ∗ m.Block infoBuf infoCap ∗
     ptsTo ss0Buf .full ss0 ∗ m.Block ss0Buf 32 ∗
     ptsTo ct1Buf' .full ct1Self ∗ ptsToUninit (ct1Buf' + 960#64) (ct1Cap' - 960) ∗ m.Block ct1Buf' ct1Cap' ∗
     ptsTo dkBuf .full dk ∗ ptsToUninit (dkBuf + BitVec.ofNat 64 dk.length) (dkCap - dk.length) ∗ m.Block dkBuf dkCap ∗
     ptsTo rkBuf' .full auth'.rootKey ∗ ptsToUninit (rkBuf' + BitVec.ofNat 64 auth'.rootKey.length) (rkCap' - auth'.rootKey.length) ∗ m.Block rkBuf' rkCap' ∗
     ptsTo mkBuf' .full auth'.macKey ∗ ptsToUninit (mkBuf' + BitVec.ofNat 64 auth'.macKey.length) (mkCap' - auth'.macKey.length) ∗ m.Block mkBuf' mkCap' ∗
     (if mac.length = 0 then emp else ptsTo macBuf .full mac ∗ m.Block macBuf mac.length) ∗
     ptsTo ct2Buf .full ct2 ∗ m.Block ct2Buf 128 ∗
     ptsToUninit decBuf decCap ∗ m.Block decBuf decCap ∗
     m.Heap pa8 sa8 ∗ ctx ∗ roOther ∗ ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢
      (ct2Ctx deps ab tailPost).wpBlk 17
        [v64 ss0Buf, v64 (ab 0 + 2400#64), v64 outPtr, v64 (rev64 ep), v64 decBuf, v64 ep,
         v64 (BitVec.ofNat 64 mac.length), v64 ct2Buf, v64 sckaBuf, v64 960#64] := by
  intro authBs'
  have hauth'_len : authBs'.length = 48 := by simp [authBs']
  -- Split `ab+472` (696 = 104 + 8 + 584) for `ab+576` (`rev64 ep`),
  -- and `ab+1224` (1120 = 24 + 8*6 + 912 + 24 + 112) for slice3 (`ab+1248..1296`) & concat3 sret (`ab+2208..2232`).
  have hsp_472 : ptsToUninit (ab 0 + 472#64) 696 =
      (ptsToUninit (ab 0 + 472#64) 104 ∗ ptsToUninit (ab 0 + 576#64) 8 ∗ ptsToUninit (ab 0 + 584#64) 584) := by
    have h1 := AtomSep.ptsToUninit_split (ab 0 + 472#64) 104 592 (by omega)
    have h2 := AtomSep.ptsToUninit_split (ab 0 + 576#64) 8 584 (by omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2; rw [h1, h2]
  have hsp_1224 : ptsToUninit (ab 0 + 1224#64) 1120 =
      (ptsToUninit (ab 0 + 1224#64) 24 ∗
       ptsToUninit (ab 0 + 1248#64) 8 ∗ ptsToUninit (ab 0 + 1256#64) 8 ∗ ptsToUninit (ab 0 + 1264#64) 8 ∗
       ptsToUninit (ab 0 + 1272#64) 8 ∗ ptsToUninit (ab 0 + 1280#64) 8 ∗ ptsToUninit (ab 0 + 1288#64) 8 ∗
       ptsToUninit (ab 0 + 1296#64) 912 ∗ ptsToUninit (ab 0 + 2208#64) 24 ∗ ptsToUninit (ab 0 + 2232#64) 112) := by
    have h0 := AtomSep.ptsToUninit_split (ab 0 + 1224#64) 24 1096 (by omega)
    have h1 := AtomSep.ptsToUninit_split (ab 0 + 1248#64) 8 1088 (by omega)
    have h2 := AtomSep.ptsToUninit_split (ab 0 + 1256#64) 8 1080 (by omega)
    have h3 := AtomSep.ptsToUninit_split (ab 0 + 1264#64) 8 1072 (by omega)
    have h4 := AtomSep.ptsToUninit_split (ab 0 + 1272#64) 8 1064 (by omega)
    have h5 := AtomSep.ptsToUninit_split (ab 0 + 1280#64) 8 1056 (by omega)
    have h6 := AtomSep.ptsToUninit_split (ab 0 + 1288#64) 8 1048 (by omega)
    have h7 := AtomSep.ptsToUninit_split (ab 0 + 1296#64) 912 136 (by omega)
    have h8 := AtomSep.ptsToUninit_split (ab 0 + 2208#64) 24 112 (by omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h0 h1 h2 h3 h4 h5 h6 h7 h8
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  have hct1_rem : ptsToUninit (ct1Buf' + 960#64) (ct1Cap' - 960) =
      (ptsToUninit (ct1Buf' + 960#64) 128 ∗ ptsToUninit (ct1Buf' + 1088#64) (ct1Cap' - 1088)) := by
    have h := AtomSep.ptsToUninit_split (ct1Buf' + 960#64) 128 (ct1Cap' - 1088) (by omega)
    rw [show 128 + (ct1Cap' - 1088) = ct1Cap' - 960 by omega] at h
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
  have hct1_dst8 := ptsToUninit_128_split_add ct1Buf' 960#64
  simp only [BitVec.reduceAdd] at hct1_dst8
  have hct2_src8 := ptsTo_128_split ct2Buf hct2_len
  have h32_pair : ptsTo (ab 0 + 1168#64) .full authBs' =
      (ptsTo (ab 0 + 1168#64) .full (authBs'.take 32) ∗
       ptsToU64 (ab 0 + 1200#64) .full mkBuf' ∗
       ptsToU64 (ab 0 + 1208#64) .full (BitVec.ofNat 64 auth'.macKey.length)) := by
    have h1 := ptsTo_append (addr := ab 0 + 1168#64) (dq := .full)
      (bs1 := authBs'.take 32) (bs2 := authBs'.drop 32) (by simp [hauth'_len])
    rw [List.take_append_drop, show (authBs'.take 32).length = 32 by simp [hauth'_len]] at h1
    have hd32 : authBs'.drop 32 = leBytes64 mkBuf' ++ leBytes64 (BitVec.ofNat 64 auth'.macKey.length) := by
      dsimp only [authBs']; simp only [List.append_assoc]
      have h32L : (leBytes64 (BitVec.ofNat 64 rkCap') ++ (leBytes64 rkBuf' ++
          (leBytes64 (BitVec.ofNat 64 auth'.rootKey.length) ++
           leBytes64 (BitVec.ofNat 64 mkCap')))).length = 32 := by simp
      rw [show leBytes64 (BitVec.ofNat 64 rkCap') ++ (leBytes64 rkBuf' ++
            (leBytes64 (BitVec.ofNat 64 auth'.rootKey.length) ++
             (leBytes64 (BitVec.ofNat 64 mkCap') ++ (leBytes64 mkBuf' ++
              leBytes64 (BitVec.ofNat 64 auth'.macKey.length))))) =
          (leBytes64 (BitVec.ofNat 64 rkCap') ++ (leBytes64 rkBuf' ++
            (leBytes64 (BitVec.ofNat 64 auth'.rootKey.length) ++
             leBytes64 (BitVec.ofNat 64 mkCap')))) ++
          (leBytes64 mkBuf' ++ leBytes64 (BitVec.ofNat 64 auth'.macKey.length)) by simp only [List.append_assoc],
          List.drop_left' h32L]
    have h2 := ptsTo_append (addr := (ab 0 + 1168#64) + 32#64) (dq := .full)
      (bs1 := leBytes64 mkBuf') (bs2 := leBytes64 (BitVec.ofNat 64 auth'.macKey.length)) (by simp)
    rw [AtomSep.Pure.leBytes64_length] at h2
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
    rw [hd32, h2] at h1; exact h1
  prog_enter; dsimp only [ct2Ctx]
  refine Entails.trans
    (by sep_perm : _ ⊢ (ptsToU64 (ab 0 + 1224#64) .full ct1Buf' ∗ ptsToU64 (ab 0 + 1232#64) .full 960#64) ∗ _) ?_
  refine ct2_bupd_left (ct2_bupd_pair (ptsToU64_reclaim_8 _ _) (ptsToU64_reclaim_8 _ _)) ?_
  have h1224_in : (ptsToUninit (ab 0 + 1224#64) 8 ∗ ptsToUninit (ab 0 + 1232#64) 8 ∗
      ptsToUninit (ab 0 + 1240#64) 1104) = ptsToUninit (ab 0 + 1224#64) 1120 := by
    have h1 := join_uninit_2 (ab 0 + 1224#64) 8 8
    have h2 := join_uninit_2 (ab 0 + 1224#64) 16 1104
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2; rw [← sepConj_assoc, h1, h2]
  refine Entails.trans
    (by sep_perm : _ ⊢
      (ptsToUninit (ab 0 + 1224#64) 8 ∗ ptsToUninit (ab 0 + 1232#64) 8 ∗
       ptsToUninit (ab 0 + 1240#64) 1104) ∗ _) ?_
  rw [h1224_in]
  conv_lhs => rw [hsp_472, hsp_1224, hct1_rem, hct1_dst8, hct2_src8, h32_pair]
  prog_steps_block
  conv_lhs => simp only [ptsTo_encodeLE64, progArch_symAddr_ekCt2]
  -- Rejoin authBs', ct2Buf -> uninit 128, ct1Buf' + 960 -> ct12, ab+576 -> toBEBytes 8 ep
  let ct12 := ct1Self ++ ct2
  have hct12_len : ct12.length = 1088 := by simp [ct12, hct1_len, hct2_len]
  have hct1_dst_j := ptsTo_128_split_add ct1Buf' 960#64 hct2_len
  simp only [BitVec.reduceAdd] at hct1_dst_j
  have hct12_j : (ptsTo ct1Buf' .full ct1Self ∗ ptsTo (ct1Buf' + 960#64) .full ct2) = ptsTo ct1Buf' .full ct12 := by
    have hp := ptsTo_append (addr := ct1Buf') (dq := .full) (bs1 := ct1Self) (bs2 := ct2) (by simp [hct1_len, hct2_len])
    rw [hct1_len] at hp; exact hp.symm
  have hbe8_2 : ptsToU64 (ab 0 + 576#64) .full (rev64 ep) = ptsTo (ab 0 + 576#64) .full (toBEBytes 8 ep) := by
    unfold ptsToU64; rw [leBytes64_rev64_eq_u64ToBeBytes, u64ToBeBytes_eq_toBEBytes8]
  have hctl_len : Authenticator.ctLabel.length = 35 := by decide
  have hbe8_2_len : (toBEBytes 8 ep).length = 8 := by simp [toBEBytes]
  have htot1131 : Authenticator.ctLabel.length + (toBEBytes 8 ep).length + ct12.length = 1131 := by omega
  have hsym13 : ekCt2SymAddr pl 13 = pl.atomAddr ctLabelAtom.id := rfl
  have hpre_rw :
      (ptsTo (ab 0 + 1168#64) .full (authBs'.take 32) ∗
       ptsToU64 (ab 0 + 1200#64) .full mkBuf' ∗
       ptsToU64 (ab 0 + 1208#64) .full (BitVec.ofNat 64 auth'.macKey.length)) =
      ptsTo (ab 0 + 1168#64) .full authBs' := h32_pair.symm
  refine Entails.trans
    (by sep_perm : _ ⊢
      (ptsTo ct1Buf' .full ct1Self ∗
       (ptsTo (ct1Buf' + 960#64) .full (leBytes128 (word128OfBytesLE ct2 0)) ∗
        ptsTo (ct1Buf' + 976#64) .full (leBytes128 (word128OfBytesLE ct2 16)) ∗
        ptsTo (ct1Buf' + 992#64) .full (leBytes128 (word128OfBytesLE ct2 32)) ∗
        ptsTo (ct1Buf' + 1008#64) .full (leBytes128 (word128OfBytesLE ct2 48)) ∗
        ptsTo (ct1Buf' + 1024#64) .full (leBytes128 (word128OfBytesLE ct2 64)) ∗
        ptsTo (ct1Buf' + 1040#64) .full (leBytes128 (word128OfBytesLE ct2 80)) ∗
        ptsTo (ct1Buf' + 1056#64) .full (leBytes128 (word128OfBytesLE ct2 96)) ∗
        ptsTo (ct1Buf' + 1072#64) .full (leBytes128 (word128OfBytesLE ct2 112)))) ∗
      (ptsTo ct2Buf .full (leBytes128 (word128OfBytesLE ct2 0)) ∗
       ptsTo (ct2Buf + 16#64) .full (leBytes128 (word128OfBytesLE ct2 16)) ∗
       ptsTo (ct2Buf + 32#64) .full (leBytes128 (word128OfBytesLE ct2 32)) ∗
       ptsTo (ct2Buf + 48#64) .full (leBytes128 (word128OfBytesLE ct2 48)) ∗
       ptsTo (ct2Buf + 64#64) .full (leBytes128 (word128OfBytesLE ct2 64)) ∗
       ptsTo (ct2Buf + 80#64) .full (leBytes128 (word128OfBytesLE ct2 80)) ∗
       ptsTo (ct2Buf + 96#64) .full (leBytes128 (word128OfBytesLE ct2 96)) ∗
       ptsTo (ct2Buf + 112#64) .full (leBytes128 (word128OfBytesLE ct2 112))) ∗
      (ptsTo (ab 0 + 1168#64) .full (authBs'.take 32) ∗
       ptsToU64 (ab 0 + 1200#64) .full mkBuf' ∗
       ptsToU64 (ab 0 + 1208#64) .full (BitVec.ofNat 64 auth'.macKey.length)) ∗ _) ?_
  rw [← hct1_dst_j, hct12_j, ← hct2_src8, hpre_rw, hbe8_2]
  simp only [hsym13,
    show (35#64 : BitVec 64) = BitVec.ofNat 64 Authenticator.ctLabel.length by simp [hctl_len],
    show (8#64 : BitVec 64) = BitVec.ofNat 64 (toBEBytes 8 ep).length by simp [hbe8_2_len],
    show (1088#64 : BitVec 64) = BitVec.ofNat 64 ct12.length by simp [hct12_len]]
  refine Entails.trans
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm : _ ⊢
      (ptsToUninit (ab 0 + 2208#64) 24 ∗
       ptsToU64 (ab 0 + 1248#64) .full (pl.atomAddr ctLabelAtom.id) ∗
       ptsToU64 ((ab 0 + 1248#64) + 8#64) .full (BitVec.ofNat 64 Authenticator.ctLabel.length) ∗
       ptsToU64 ((ab 0 + 1248#64) + 16#64) .full (ab 0 + 576#64) ∗
       ptsToU64 ((ab 0 + 1248#64) + 24#64) .full (BitVec.ofNat 64 (toBEBytes 8 ep).length) ∗
       ptsToU64 ((ab 0 + 1248#64) + 32#64) .full ct1Buf' ∗
       ptsToU64 ((ab 0 + 1248#64) + 40#64) .full (BitVec.ofNat 64 ct12.length) ∗
       ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel ∗
       ptsTo (ab 0 + 576#64) .full (toBEBytes 8 ep) ∗
       ptsTo ct1Buf' .full ct12 ∗ m.Heap pa8 sa8) ∗ _) ?_
  -- Call `sliceConcat3` (`sym 8, cc 1`)
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl
    (ext_concat3 deps (ab 0 + 2208#64) (ab 0 + 1248#64) (pl.atomAddr ctLabelAtom.id)
      (ab 0 + 576#64) ct1Buf' Authenticator.ctLabel (toBEBytes 8 ep) ct12 pa8 sa8)
    (xs := [ab 0 + 2208#64, ab 0 + 1248#64, 3#64]) (by simp [ProofLib.V4.envGetList]) rfl
    (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, rfl, rfl,
       add_ofNat_bound (ptr := ab 0) (n1 := 2208) (n2 := 24) (by omega),
       add_ofNat_bound (ptr := ab 0) (n1 := 1248) (n2 := 48) (by omega),
       by omega,
       add_ofNat_bound (ptr := ab 0) (n1 := 576) (n2 := 8) (by omega),
       by omega,
       by rw [htot1131]; dsimp only [MAX_MALLOC_REQ]; omega,
       by rw [htot1131]; omega, by rw [htot1131]; omega⟩ Entails.rfl)) ?_
  · intro _rvC3
    let macIn := Authenticator.ctLabel ++ toBEBytes 8 ep ++ ct12
    have hmi_len : macIn.length = 1131 := by simp [macIn, hctl_len, hbe8_2_len, hct12_len]
    rw [htot1131]
    set pa9 := pa8 - optAllocPhysCost 1131
    set sa9 := sa8 - optAllocSlotsCost 1131
    -- Unpack `macIn` Vec at `ab+2208`, reclaim `ct2Buf`, `ab+576`, and `ab+1248..1296`!
    rw [sepConj_assoc]
    refine Entails.trans (sepConj_mono_left _ (spqrByteVecOwn_unpack m.Block (ab 0 + 2208#64) macIn)) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun miCap => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun miBuf => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hmi_le, hmi_63, hmi_ne, hmi_bnd⟩ => ?_
    have hmi_nz : miCap ≠ 0 := by omega
    simp only [hmi_nz, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block
    conv_lhs => simp only [ptsTo_encodeLE64]
    -- Reclaim `ct2Buf` (128B), `ab+576` (8B), and slice3 `ab+1248..1296` (6×8B)
    refine Entails.trans
      (by sep_perm : _ ⊢
        (ptsTo ct2Buf .full ct2 ∗ ptsTo (ab 0 + 576#64) .full (toBEBytes 8 ep) ∗
         ptsToU64 (ab 0 + 1248#64) .full (pl.atomAddr ctLabelAtom.id) ∗
         ptsToU64 (ab 0 + 1256#64) .full (BitVec.ofNat 64 Authenticator.ctLabel.length) ∗
         ptsToU64 (ab 0 + 1264#64) .full (ab 0 + 576#64) ∗
         ptsToU64 (ab 0 + 1272#64) .full (BitVec.ofNat 64 (toBEBytes 8 ep).length) ∗
         ptsToU64 (ab 0 + 1280#64) .full ct1Buf' ∗
         ptsToU64 (ab 0 + 1288#64) .full (BitVec.ofNat 64 ct12.length)) ∗ _) ?_
    refine ct2_bupd_left_of
      (ProofLib.Arm64.V5.instElimBupdArm64WpOpsProgCall _ _ _ _ _ _ _ _ _ _ _).elim_bupd
      (ct2_bupd_pair (ptsTo_reclaim_len _ _ 128 hct2_len)
      (ct2_bupd_pair (ptsTo_reclaim_len _ _ 8 hbe8_2_len)
      (ct2_bupd_pair (ptsToU64_reclaim_8 _ _)
      (ct2_bupd_pair (ptsToU64_reclaim_8 _ _)
      (ct2_bupd_pair (ptsToU64_reclaim_8 _ _)
      (ct2_bupd_pair (ptsToU64_reclaim_8 _ _)
      (ct2_bupd_pair (ptsToU64_reclaim_8 _ _)
        (ptsToU64_reclaim_8 _ _)))))))) ?_
    -- Rejoin `ab+472` (696B), `ab+1248` (24B for hmac sret) and `ab+1272` (24B)
    have h472_j : (ptsToUninit (ab 0 + 472#64) 104 ∗ ptsToUninit (ab 0 + 576#64) 8 ∗
        ptsToUninit (ab 0 + 584#64) 584) = ptsToUninit (ab 0 + 472#64) 696 := hsp_472.symm
    have h1248_j : (ptsToUninit (ab 0 + 1248#64) 8 ∗ ptsToUninit (ab 0 + 1256#64) 8 ∗
        ptsToUninit (ab 0 + 1264#64) 8) = ptsToUninit (ab 0 + 1248#64) 24 := by
      have h1 := join_uninit_2 (ab 0 + 1248#64) 8 8
      have h2 := join_uninit_2 (ab 0 + 1248#64) 16 8
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2; rw [← sepConj_assoc, h1, h2]
    have h1272_j : (ptsToUninit (ab 0 + 1272#64) 8 ∗ ptsToUninit (ab 0 + 1280#64) 8 ∗
        ptsToUninit (ab 0 + 1288#64) 8 ∗ ptsToUninit (ab 0 + 1296#64) 912) =
        ptsToUninit (ab 0 + 1272#64) 936 := by
      have h1 := join_uninit_2 (ab 0 + 1272#64) 8 8
      have h2 := join_uninit_2 (ab 0 + 1272#64) 16 8
      have h3 := join_uninit_2 (ab 0 + 1272#64) 24 912
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3
      rw [← sepConj_assoc, ← sepConj_assoc, h1, h2, h3]
    refine Entails.trans
      (by sep_perm : _ ⊢
        (ptsToUninit (ab 0 + 472#64) 104 ∗ ptsToUninit (ab 0 + 576#64) 8 ∗ ptsToUninit (ab 0 + 584#64) 584) ∗
        (ptsToUninit (ab 0 + 1248#64) 8 ∗ ptsToUninit (ab 0 + 1256#64) 8 ∗ ptsToUninit (ab 0 + 1264#64) 8) ∗
        (ptsToUninit (ab 0 + 1272#64) 8 ∗ ptsToUninit (ab 0 + 1280#64) 8 ∗ ptsToUninit (ab 0 + 1288#64) 8 ∗ ptsToUninit (ab 0 + 1296#64) 912) ∗ _) ?_
    rw [h472_j, h1248_j, h1272_j]
    -- Call `hmac` (`sym 14, cc 10`, sret at `ab+1248`)
    refine Entails.trans
      (by sep_perm : _ ⊢
        (ptsToUninit (ab 0 + 1248#64) 24 ∗ ptsTo mkBuf' .full auth'.macKey ∗
         ptsTo miBuf .full macIn ∗ m.Heap pa9 sa9) ∗ _) ?_
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_sret rfl
      (ext_hmac deps (ab 0 + 1248#64) mkBuf' miBuf auth'.macKey macIn pa9 sa9)
      (sretPtr := ab 0 + 1248#64)
      (xs := [0#64, mkBuf', BitVec.ofNat 64 auth'.macKey.length, miBuf, BitVec.ofNat 64 macIn.length, 1#64, 32#64])
      (by simp [ProofLib.V4.envGetList]) rfl
      (sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         by omega, by omega, by omega, by omega,
         by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega,
         add_ofNat_bound (ptr := ab 0) (n1 := 1248) (n2 := 24) (by omega),
         by omega, by omega⟩ Entails.rfl)) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun pa10 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun sa10 => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpa10, hsa10⟩ => ?_
    let cmac := (hmacWith F auth'.macKey macIn).take 32
    have hcmac_len : cmac.length = 32 := by
      rw [List.length_take, CryptoVerification.LibsignalSpqrV1.length_hmacWith]; rfl
    rw [sepConj_assoc]
    refine Entails.trans (sepConj_mono_left _ (spqrByteVecOwn_unpack m.Block (ab 0 + 1248#64) cmac)) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun cmacCap => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun cmacBuf => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hcm_le, hcm_63, hcm_ne, hcm_bnd⟩ => ?_
    have hcm_nz : cmacCap ≠ 0 := by omega
    simp only [hcm_nz, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block
    have hmi_ne0 : BitVec.ofNat 64 miCap ≠ 0#64 := by
      intro h; exact hmi_nz (cap_eq_zero_of_bv hmi_63 h)
    prog_branch_fast
    -- B18: free `miBuf` (`call 15 11`) -> `B19`
    prog_enter; prog_steps_block
    -- Reclaim `miBuf` (`reclaim_byteVec_buf`) and `ab+2208..2232` (3×8B)
    refine Entails.trans
      (by sep_perm : _ ⊢
        ((ptsTo miBuf .full macIn ∗ ptsToUninit (miBuf + BitVec.ofNat 64 macIn.length) (miCap - macIn.length) ∗ m.Block miBuf miCap) ∗
         ptsToU64 (ab 0 + 2208#64) .full (BitVec.ofNat 64 miCap) ∗
         ptsToU64 (ab 0 + 2216#64) .full miBuf ∗
         ptsToU64 (ab 0 + 2224#64) .full (BitVec.ofNat 64 macIn.length)) ∗ _) ?_
    refine ct2_bupd_left
      (ct2_bupd_pair (reclaim_byteVec_buf m hmi_le hmi_63)
      (ct2_bupd_pair (ptsToU64_reclaim_8 _ _)
      (ct2_bupd_pair (ptsToU64_reclaim_8 _ _) (ptsToU64_reclaim_8 _ _)))) ?_
    refine Entails.trans
      (by sep_perm : _ ⊢ (ptsToUninit miBuf miCap ∗ m.Block miBuf miCap ∗ m.Heap pa10 sa10) ∗ _) ?_
    refine ct2_free_step deps miBuf miCap pa10 sa10 (by simp [ProofLib.V4.envGetList]) hmi_ne ?_
    -- Join `ab+1272..2344`: `936 + 8 + 8 + 8 + 112 = 1072`
    have h1272_all : (ptsToUninit (ab 0 + 1272#64) 936 ∗ ptsToUninit (ab 0 + 2208#64) 8 ∗
        ptsToUninit (ab 0 + 2216#64) 8 ∗ ptsToUninit (ab 0 + 2224#64) 8 ∗
        ptsToUninit (ab 0 + 2232#64) 112) = ptsToUninit (ab 0 + 1272#64) 1072 := by
      have h1 := join_uninit_2 (ab 0 + 1272#64) 936 8
      have h2 := join_uninit_2 (ab 0 + 1272#64) 944 8
      have h3 := join_uninit_2 (ab 0 + 1272#64) 952 8
      have h4 := join_uninit_2 (ab 0 + 1272#64) 960 112
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4
      rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, h1, h2, h3, h4]
    dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm]
    refine Entails.trans
      (by sep_perm : _ ⊢
        (ptsToUninit (ab 0 + 1272#64) 936 ∗ ptsToUninit (ab 0 + 2208#64) 8 ∗
         ptsToUninit (ab 0 + 2216#64) 8 ∗ ptsToUninit (ab 0 + 2224#64) 8 ∗
         ptsToUninit (ab 0 + 2232#64) 112) ∗ _) ?_
    rw [h1272_all]
    exact Entails.trans (by simp only [hdec_nz, ↓reduceIte, hct12_len, hbe8_2_len]; sep_perm)
      (ek_ct2_b19_cmp_ok deps outPtr selfPtr chunkPtr dqChunk
        self ep chunk pa sa ab tailPost
        dec1 auth' rkCap' mkCap' decCap dkCap ct1Cap' infoCap cmacCap
        rkBuf' mkBuf' decBuf dkBuf ct1Buf' ct2Buf macBuf ss0Buf infoBuf sckaBuf cmacBuf
        scka ss0 info dk ct12 decoded mac cmac
        (roOther ∗ ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel)
        hab_bnd hout_bnd hdec_ge128 hmac_eq hmac_le32 hcmac_len hcm_le hcm_63 hcm_ne
        herr_fn hok_fn hrk_len' hmk_len' hrk_le' hrk_63' hrk_ne' hrk_bnd'
        hmk_le' hmk_63' hmk_ne' hmk_bnd' hdec_63 hdec_ne hdk_len hdk_le hdk_63 hdk_ne
        hct12_len (by omega) hcap_63 hbuf'_ne hinfo_len hinfo_le hinfo_63 hinfo_ne
        hscka_len32 hscka_ne hss0_len hss0_ne hct2_ne hmac_ok htp
        pa10 sa10 (by omega) (by omega) (by omega) (by omega))

/-! ## 5c. Decapsulation, HKDF, Authenticator Update, & Reserve (`B10..B16/B74`) -/

/-- Framed HKDF + `authUpdate` + `ct1` reserve tail (`B14..B16/B74 -> B17`):
    hides all 14 untouched outer conjuncts behind `F_b14`. -/
private theorem ek_ct2_b14_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr decBuf ct1Buf ct2Buf ss0Buf : BitVec 64)
    (ep : Epoch) (authSelf : Authenticator) (ct1Self ct2 mac ss0 : List (BitVec 8))
    (ct1Cap : Nat) (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp)
    (pa4 sa4 : Nat) (F_b14 : SepProp)
    (hab_bnd : (ab 0).toNat + 2400 ≤ 2 ^ 64) (hab0_al8 : (ab 0).toNat % 8 = 0)
    (hscka_ro_bnd : (pl.atomAddr sckaLabelAtom.id).toNat + 33 ≤ 2 ^ 48)
    (hsalt_ro_bnd : (pl.atomAddr zeroSalt32Atom.id).toNat + 32 ≤ 2 ^ 48)
    (hroot_max : authSelf.rootKey.length + 32 ≤ MAX_MALLOC_REQ)
    (hct1_len : ct1Self.length = 960) (hct2_len : ct2.length = 128)
    (hss0_len : ss0.length = 32) (hss0_bnd : ss0Buf.toNat + 32 ≤ 2 ^ 64)
    (hct1_le : ct1Self.length ≤ ct1Cap) (hct1_63 : ct1Cap < 2 ^ 63)
    (hct1_ne : ct1Buf ≠ 0#64) (hct1_bnd : ct1Buf.toNat + ct1Cap ≤ 2 ^ 64)
    (hpa4_need : optAllocPhysCost 41 + mallocPhysCost 32 +
      deps.authUpdatePhysNeed authSelf + maxUpTo reallocPhysCost 2174 ≤ pa4)
    (hsa4_need : optAllocSlotsCost 41 + mallocSlotsCost 32 +
      deps.authUpdateSlotsNeed authSelf + maxUpTo reallocSlotsCost 2174 ≤ sa4)
    (hB17 : ∀ (rkCap' mkCap' infoCap ct1Cap' : Nat)
      (rkBuf' mkBuf' infoBuf sckaBuf ct1Buf' : BitVec 64) (pa8 sa8 : Nat),
      let info := sckaKeyInfoPrefix ++ u64ToBeBytes ep
      let scka := hkdfToSliceUnchecked F (List.replicate 32 0#8) ss0 info 32
      let auth' := authSelf.update F ep scka
      auth'.rootKey.length ≤ rkCap' → rkCap' < 2 ^ 63 → rkBuf' ≠ 0#64 → rkBuf'.toNat + rkCap' ≤ 2 ^ 64 →
      auth'.macKey.length ≤ mkCap' → mkCap' < 2 ^ 63 → mkBuf' ≠ 0#64 → mkBuf'.toNat + mkCap' ≤ 2 ^ 64 →
      info.length ≤ infoCap → infoCap < 2 ^ 63 → infoBuf ≠ 0#64 →
      sckaBuf ≠ 0#64 →
      1088 ≤ ct1Cap' → ct1Cap' < 2 ^ 63 → ct1Buf' ≠ 0#64 → ct1Buf'.toNat + ct1Cap' ≤ 2 ^ 64 →
      pa4 - (optAllocPhysCost 41 + mallocPhysCost 32 +
        deps.authUpdatePhysNeed authSelf + maxUpTo reallocPhysCost 2174) ≤ pa8 →
      sa4 - (optAllocSlotsCost 41 + mallocSlotsCost 32 +
        deps.authUpdateSlotsNeed authSelf + maxUpTo reallocSlotsCost 2174) ≤ sa8 →
      (F_b14 ∗
       ptsToU64 (ab 0 + 16#64) .full infoBuf ∗
       ptsToU64 (ab 0 + 56#64) .full ct1Buf' ∗
       ptsTo (ab 0 + 1168#64) .full
         (authBsOf rkCap' rkBuf' auth'.rootKey.length mkCap' mkBuf' auth'.macKey.length) ∗
       ptsToU64 (ab 0 + 1216#64) .full (BitVec.ofNat 64 ct1Cap') ∗
       ptsToU64 (ab 0 + 1224#64) .full ct1Buf' ∗
       ptsToU64 (ab 0 + 1232#64) .full 960#64 ∗
       ptsToUninit (ab 0 + 1240#64) 1104 ∗
       ptsToU64 (ab 0 + 2344#64) .full (BitVec.ofNat 64 infoCap) ∗
       ptsToUninit (ab 0 + 2352#64) 48 ∗
       ptsTo sckaBuf .full scka ∗ m.Block sckaBuf 32 ∗
       ptsTo infoBuf .full info ∗ ptsToUninit (infoBuf + BitVec.ofNat 64 info.length) (infoCap - info.length) ∗ m.Block infoBuf infoCap ∗
       ptsTo ss0Buf .full ss0 ∗
       ptsTo ct1Buf' .full ct1Self ∗ ptsToUninit (ct1Buf' + 960#64) (ct1Cap' - 960) ∗ m.Block ct1Buf' ct1Cap' ∗
       ptsTo rkBuf' .full auth'.rootKey ∗ ptsToUninit (rkBuf' + BitVec.ofNat 64 auth'.rootKey.length) (rkCap' - auth'.rootKey.length) ∗ m.Block rkBuf' rkCap' ∗
       ptsTo mkBuf' .full auth'.macKey ∗ ptsToUninit (mkBuf' + BitVec.ofNat 64 auth'.macKey.length) (mkCap' - auth'.macKey.length) ∗ m.Block mkBuf' mkCap' ∗
       ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
       ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗
       m.Heap pa8 sa8) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 17
          [v64 ss0Buf, v64 (ab 0 + 2400#64), v64 outPtr, v64 (ProofLib.V4.bvBswap .w64 ep),
           v64 decBuf, v64 ep, v64 (BitVec.ofNat 64 mac.length), v64 ct2Buf, v64 sckaBuf, v64 960#64]) :
    (F_b14 ∗
     ptsToUninit (ab 0 + 16#64) 8 ∗
     ptsToU64 (ab 0 + 56#64) .full ct1Buf ∗
     AuthenticatorOwn m.Block (ab 0 + 1168#64) .full authSelf ∗
     ptsToU64 (ab 0 + 1216#64) .full (BitVec.ofNat 64 ct1Cap) ∗
     ptsToU64 (ab 0 + 1224#64) .full ct1Buf ∗
     ptsToU64 (ab 0 + 1232#64) .full (BitVec.ofNat 64 ct1Self.length) ∗
     ptsToUninit (ab 0 + 1240#64) 8 ∗
     ptsTo (ab 0 + 1248#64) .full ct1Self ∗
     ptsTo (ab 0 + 2208#64) .full ct2 ∗
     ptsToUninit (ab 0 + 2336#64) 8 ∗
     ptsTo (ab 0 + 2344#64) .full ss0 ∗
     ptsToUninit (ab 0 + 2376#64) 24 ∗
     ptsToUninit ss0Buf 32 ∗
     ptsTo ct1Buf .full ct1Self ∗ ptsToUninit (ct1Buf + BitVec.ofNat 64 ct1Self.length) (ct1Cap - ct1Self.length) ∗ m.Block ct1Buf ct1Cap ∗
     ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
     ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗
     m.Heap pa4 sa4) ⊢
      (ct2Ctx deps ab tailPost).wpBlk 14
        [v64 ss0Buf, v64 (ab 0 + 2400#64), v64 outPtr, v64 decBuf, v64 ep,
         v64 (BitVec.ofNat 64 mac.length), v64 ct2Buf, v64 (ab 0 + 2208#64)] := by
  -- Hide `ct1`-reserve conjuncts + `F_b14` behind `F_s3` during `B14..B15 mid`
  refine Entails.trans
    (by sep_perm : _ ⊢
      (F_b14 ∗
       ptsToU64 (ab 0 + 56#64) .full ct1Buf ∗
       ptsToU64 (ab 0 + 1216#64) .full (BitVec.ofNat 64 ct1Cap) ∗
       ptsToU64 (ab 0 + 1224#64) .full ct1Buf ∗
       ptsToU64 (ab 0 + 1232#64) .full (BitVec.ofNat 64 ct1Self.length) ∗
       ptsTo ct1Buf .full ct1Self ∗ ptsToUninit (ct1Buf + BitVec.ofNat 64 ct1Self.length) (ct1Cap - ct1Self.length) ∗ m.Block ct1Buf ct1Cap) ∗ _) ?_
  generalize hF_s3 :
    (F_b14 ∗
     ptsToU64 (ab 0 + 56#64) .full ct1Buf ∗
     ptsToU64 (ab 0 + 1216#64) .full (BitVec.ofNat 64 ct1Cap) ∗
     ptsToU64 (ab 0 + 1224#64) .full ct1Buf ∗
     ptsToU64 (ab 0 + 1232#64) .full (BitVec.ofNat 64 ct1Self.length) ∗
     ptsTo ct1Buf .full ct1Self ∗ ptsToUninit (ct1Buf + BitVec.ofNat 64 ct1Self.length) (ct1Cap - ct1Self.length) ∗ m.Block ct1Buf ct1Cap) = F_s3
  -- `B14`: reclaim `ab+1248` (`ct1Self`) & `ab+2208` (`ct2`), copy `ss0` to `ss0Buf`, `sliceConcat2`
  prog_enter; dsimp only [ct2Ctx]
  refine Entails.trans
    (by sep_perm : _ ⊢ (ptsTo (ab 0 + 1248#64) .full ct1Self ∗ ptsTo (ab 0 + 2208#64) .full ct2) ∗ _) ?_
  refine ct2_bupd_left
    (ct2_bupd_pair (ptsTo_reclaim_len _ _ 960 hct1_len) (ptsTo_reclaim_len _ _ 128 hct2_len)) ?_
  have hsp_1248 : ptsToUninit (ab 0 + 1248#64) 960 =
      (ptsToUninit (ab 0 + 1248#64) 8 ∗ ptsToUninit (ab 0 + 1256#64) 8 ∗
       ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1272#64) 8 ∗
       ptsToUninit (ab 0 + 1280#64) 928) := by
    have h1 := AtomSep.ptsToUninit_split (ab 0 + 1248#64) 8 952 (by omega)
    have h2 := AtomSep.ptsToUninit_split (ab 0 + 1256#64) 8 944 (by omega)
    have h3 := AtomSep.ptsToUninit_split (ab 0 + 1264#64) 8 936 (by omega)
    have h4 := AtomSep.ptsToUninit_split (ab 0 + 1272#64) 8 928 (by omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4; rw [h1, h2, h3, h4]
  have hsp_2208 : ptsToUninit (ab 0 + 2208#64) 128 =
      (ptsToUninit (ab 0 + 2208#64) 8 ∗ ptsToUninit (ab 0 + 2216#64) 120) := by
    have h1 := AtomSep.ptsToUninit_split (ab 0 + 2208#64) 8 120 (by omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1; exact h1
  have hss0_src2 := ptsTo_32_split (ab 0 + 2344#64) hss0_len
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hss0_src2
  have hss0_dst2 : ptsToUninit ss0Buf 32 = (ptsToUninit ss0Buf 16 ∗ ptsToUninit (ss0Buf + 16#64) 16) :=
    AtomSep.ptsToUninit_split ss0Buf 16 16 (by omega)
  conv_lhs => rw [hsp_1248, hsp_2208, hss0_src2, hss0_dst2]
  prog_steps_block
  conv_lhs => simp only [ptsTo_encodeLE64, progArch_symAddr_ekCt2]
  -- Rejoin `ss0Buf` and `ab+2344`, reclaim `ab+2344` (`ss0`) -> split `24 + 8` for `sliceConcat2` sret!
  have hss0_dst_j := ptsTo_32_split ss0Buf hss0_len
  refine Entails.trans
    (by sep_perm : _ ⊢
      (ptsTo ss0Buf .full (leBytes128 (word128OfBytesLE ss0 0)) ∗
       ptsTo (ss0Buf + 16#64) .full (leBytes128 (word128OfBytesLE ss0 16))) ∗
      (ptsTo (ab 0 + 2344#64) .full (leBytes128 (word128OfBytesLE ss0 0)) ∗
       ptsTo (ab 0 + 2360#64) .full (leBytes128 (word128OfBytesLE ss0 16))) ∗ _) ?_
  rw [← hss0_dst_j, ← hss0_src2]
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 2344#64) .full ss0 ∗ _) ?_
  refine ct2_bupd_left (ptsTo_reclaim_len _ _ 32 hss0_len) ?_
  have hsp_2344 : ptsToUninit (ab 0 + 2344#64) 32 =
      (ptsToUninit (ab 0 + 2344#64) 24 ∗ ptsToUninit (ab 0 + 2368#64) 8) := by
    have h1 := AtomSep.ptsToUninit_split (ab 0 + 2344#64) 24 8 (by omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1; exact h1
  have hbe8_1 : ptsToU64 (ab 0 + 2208#64) .full (ProofLib.V4.bvBswap .w64 ep) =
      ptsTo (ab 0 + 2208#64) .full (u64ToBeBytes ep) := by
    rw [bvBswap64_eq_rev64]; unfold ptsToU64; rw [leBytes64_rev64_eq_u64ToBeBytes]
  have hscka_len : sckaKeyInfoPrefix.length = 33 := by decide
  have hbe8_len : (u64ToBeBytes ep).length = 8 := by simp [u64ToBeBytes]
  have htot41 : sckaKeyInfoPrefix.length + (u64ToBeBytes ep).length = 41 := by omega
  have hsym7 : ekCt2SymAddr pl 7 = pl.atomAddr sckaLabelAtom.id := rfl
  conv_lhs => rw [hsp_2344, hbe8_1]
  simp only [hsym7,
    show (33#64 : BitVec 64) = BitVec.ofNat 64 sckaKeyInfoPrefix.length by simp [hscka_len],
    show (8#64 : BitVec 64) = BitVec.ofNat 64 (u64ToBeBytes ep).length by simp [hbe8_len]]
  refine Entails.trans
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm : _ ⊢
      (ptsToUninit (ab 0 + 2344#64) 24 ∗
       ptsToU64 (ab 0 + 1248#64) .full (pl.atomAddr sckaLabelAtom.id) ∗
       ptsToU64 ((ab 0 + 1248#64) + 8#64) .full (BitVec.ofNat 64 sckaKeyInfoPrefix.length) ∗
       ptsToU64 ((ab 0 + 1248#64) + 16#64) .full (ab 0 + 2208#64) ∗
       ptsToU64 ((ab 0 + 1248#64) + 24#64) .full (BitVec.ofNat 64 (u64ToBeBytes ep).length) ∗
       ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
       ptsTo (ab 0 + 2208#64) .full (u64ToBeBytes ep) ∗
       m.Heap pa4 sa4) ∗ _) ?_
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl
    (ext_concat2 deps (ab 0 + 2344#64) (ab 0 + 1248#64) (pl.atomAddr sckaLabelAtom.id)
      (ab 0 + 2208#64) sckaKeyInfoPrefix (u64ToBeBytes ep) pa4 sa4)
    (xs := [ab 0 + 2344#64, ab 0 + 1248#64, 2#64]) (by simp [ProofLib.V4.envGetList]) rfl
    (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, rfl, rfl,
       add_ofNat_bound (ptr := ab 0) (n1 := 2344) (n2 := 24) (by omega),
       add_ofNat_bound (ptr := ab 0) (n1 := 1248) (n2 := 32) (by omega),
       by omega,
       add_ofNat_bound (ptr := ab 0) (n1 := 2208) (n2 := 8) (by omega),
       by rw [htot41]; dsimp only [MAX_MALLOC_REQ]; omega,
       by rw [htot41]; omega, by rw [htot41]; omega⟩ Entails.rfl)) ?_
  intro _rvC2
  let info := sckaKeyInfoPrefix ++ u64ToBeBytes ep
  have hinfo_len : info.length = 41 := by simp [info, hscka_len, hbe8_len]
  rw [htot41]
  set pa5 := pa4 - optAllocPhysCost 41
  set sa5 := sa4 - optAllocSlotsCost 41
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_left _ (spqrByteVecOwn_unpack m.Block (ab 0 + 2344#64) info)) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun infoCap => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun infoBuf => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hinfo_le, hinfo_63, hinfo_ne, hinfo_bnd⟩ => ?_
  have hinfo_nz : infoCap ≠ 0 := by omega
  simp only [hinfo_nz, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  -- Call `shim` (`sym 4, cc 5`), then `allocZeroed(32, 1)` (`sym 9, cc 6`) -> `sckaBuf`
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl (ext_shim deps)
    (xs := []) rfl rfl (by rw [emp_sepConj]; exact Entails.rfl) ?_
  rw [emp_sepConj]
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢ m.Heap pa5 sa5 ∗ _) ?_
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl (ext_allocZeroed deps pa5 sa5)
    (xs := [32#64, 1#64]) (by simp [ProofLib.V4.envGetList]) rfl
    (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by decide, by decide, by decide, by decide,
       by simp only [show (32#64 : BitVec 64).toNat = 32 from rfl]; omega,
       by simp only [show (32#64 : BitVec 64).toNat = 32 from rfl]; omega⟩ Entails.rfl)) ?_
  intro sckaBuf
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hscka_ne, _, _, hscka_bnd⟩ => ?_
  simp only [show (32#64 : BitVec 64).toNat = 32 from rfl] at hscka_bnd ⊢
  set pa6 := pa5 - mallocPhysCost 32
  set sa6 := sa5 - mallocSlotsCost 32
  prog_steps_block
  prog_branch_fast
  -- `B15`: reclaim `sckaBuf` zeros -> `hkdfToSlice` (`sym 11, cc 8`) -> `authUpdate` (`sym 12, cc 9`)
  prog_enter
  prog_steps_block
  conv_lhs => simp only [ptsTo_encodeLE64]
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo sckaBuf .full (List.replicate 32 0#8) ∗ _) ?_
  refine ct2_bupd_left (ptsTo_reclaim_len _ _ 32 (by simp)) ?_
  have hsym10 : ekCt2SymAddr pl 10 = pl.atomAddr zeroSalt32Atom.id := rfl
  refine Entails.trans
    (by sep_perm : _ ⊢
      (m.Heap pa6 sa6 ∗ ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗
       ptsTo ss0Buf .full ss0 ∗ ptsTo infoBuf .full info ∗ ptsToUninit sckaBuf 32) ∗ _) ?_
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl
    (ext_hkdf deps pa6 sa6 (pl.atomAddr zeroSalt32Atom.id) ss0Buf infoBuf sckaBuf
      (List.replicate 32 0#8) ss0 info 32)
    (xs := [pl.atomAddr zeroSalt32Atom.id, 32#64, ss0Buf, 32#64, infoBuf, BitVec.ofNat 64 info.length, sckaBuf, 32#64])
    (by simp [ProofLib.V4.envGetList, progArch_symAddr_ekCt2, hsym10]) rfl
    (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, by simp, rfl, by simp [hss0_len], rfl, by simp [hinfo_len], rfl, by decide,
       by simp, by simp [hss0_len], by simp [hinfo_len], by decide,
       by simp; omega, by simp [hss0_len]; omega, by simp [hinfo_len]; omega, by omega⟩ Entails.rfl)) ?_
  intro _rvHkdf
  let scka := hkdfToSliceUnchecked F (List.replicate 32 0#8) ss0 info 32
  have hscka_len32 : scka.length = 32 := hkdfToSliceUnchecked_length F _ _ _ 32
  prog_steps_block
  -- Call `authUpdate` (`sym 12, cc 9`)
  refine Entails.trans
    (by sep_perm : _ ⊢
      (AuthenticatorOwn m.Block (ab 0 + 1168#64) .full authSelf ∗
       ptsTo sckaBuf .full scka ∗ m.Heap pa6 sa6) ∗ _) ?_
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl
    (ext_authUpdate deps (ab 0 + 1168#64) sckaBuf authSelf ep scka pa6 sa6 (by omega))
    (xs := [ab 0 + 1168#64, ep, sckaBuf, 32#64])
    (by simp [ProofLib.V4.envGetList]) rfl
    (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, rfl, rfl, by simp [hscka_len32],
       by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega,
       add_ofNat_bound (ptr := ab 0) (n1 := 1168) (n2 := 48) (by omega),
       by omega, by rw [hscka_len32]; exact hroot_max, by omega, by omega⟩ Entails.rfl)) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun pa7 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun sa7 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpa7, hsa7⟩ => ?_
  let auth' := authSelf.update F ep scka
  obtain ⟨hrk_len', hmk_len'⟩ := authUpdate_lengths F authSelf ep scka
  change auth'.rootKey.length = 32 at hrk_len'
  change auth'.macKey.length = 32 at hmk_len'
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_left _ (auth_unpack_48 m.Block (ab 0 + 1168#64) auth')) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun rkCap' => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun mkCap' => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun rkBuf' => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun mkBuf' => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun
    ⟨_, hrk_le', hrk_63', hrk_ne', hrk_bnd', hmk_le', hmk_63', hmk_ne', hmk_bnd'⟩ => ?_
  have hrk_nz' : rkCap' ≠ 0 := by omega
  have hmk_nz' : mkCap' ≠ 0 := by omega
  simp only [hrk_nz', hmk_nz', ↓reduceIte]
  -- Reclaim `ab+2208` (`u64ToBeBytes ep`), `ab+1248..1280` (slice2), `ab+2352..2368` (`infoBuf, infoLen`)
  refine Entails.trans
    (by sep_perm : _ ⊢
      (ptsTo (ab 0 + 2208#64) .full (u64ToBeBytes ep) ∗
       ptsToU64 (ab 0 + 1248#64) .full (pl.atomAddr sckaLabelAtom.id) ∗
       ptsToU64 (ab 0 + 1256#64) .full (BitVec.ofNat 64 sckaKeyInfoPrefix.length) ∗
       ptsToU64 (ab 0 + 1264#64) .full (ab 0 + 2208#64) ∗
       ptsToU64 (ab 0 + 1272#64) .full (BitVec.ofNat 64 (u64ToBeBytes ep).length) ∗
       ptsToU64 (ab 0 + 2352#64) .full infoBuf ∗
       ptsToU64 (ab 0 + 2360#64) .full (BitVec.ofNat 64 info.length)) ∗ _) ?_
  prog_steps_block 1
  refine ct2_bupd_left_of (instElimBupdWpOpsLoadProg _ _ _ _ _ _ _ _ _ _).elim_bupd
    (ct2_bupd_pair (ptsTo_reclaim_len _ _ 8 hbe8_len)
    (ct2_bupd_pair (ptsToU64_reclaim_8 _ _)
    (ct2_bupd_pair (ptsToU64_reclaim_8 _ _)
    (ct2_bupd_pair (ptsToU64_reclaim_8 _ _)
    (ct2_bupd_pair (ptsToU64_reclaim_8 _ _)
    (ct2_bupd_pair (ptsToU64_reclaim_8 _ _) (ptsToU64_reclaim_8 _ _))))))) ?_
  have h1240_j : (ptsToUninit (ab 0 + 1240#64) 8 ∗ ptsToUninit (ab 0 + 1248#64) 8 ∗
      ptsToUninit (ab 0 + 1256#64) 8 ∗ ptsToUninit (ab 0 + 1264#64) 8 ∗
      ptsToUninit (ab 0 + 1272#64) 8 ∗ ptsToUninit (ab 0 + 1280#64) 928 ∗
      ptsToUninit (ab 0 + 2208#64) 8 ∗ ptsToUninit (ab 0 + 2216#64) 120 ∗
      ptsToUninit (ab 0 + 2336#64) 8) = ptsToUninit (ab 0 + 1240#64) 1104 := by
    have h1 := join_uninit_2 (ab 0 + 1240#64) 8 8
    have h2 := join_uninit_2 (ab 0 + 1240#64) 16 8
    have h3 := join_uninit_2 (ab 0 + 1240#64) 24 8
    have h4 := join_uninit_2 (ab 0 + 1240#64) 32 8
    have h5 := join_uninit_2 (ab 0 + 1240#64) 40 928
    have h6 := join_uninit_2 (ab 0 + 1240#64) 968 8
    have h7 := join_uninit_2 (ab 0 + 1240#64) 976 120
    have h8 := join_uninit_2 (ab 0 + 1240#64) 1096 8
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4 h5 h6 h7 h8
    rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc,
        ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc,
        h1, h2, h3, h4, h5, h6, h7, h8]
  have h2352_j : (ptsToUninit (ab 0 + 2352#64) 8 ∗ ptsToUninit (ab 0 + 2360#64) 8 ∗
      ptsToUninit (ab 0 + 2368#64) 8 ∗ ptsToUninit (ab 0 + 2376#64) 24) =
      ptsToUninit (ab 0 + 2352#64) 48 := by
    have h1 := join_uninit_2 (ab 0 + 2352#64) 8 8
    have h2 := join_uninit_2 (ab 0 + 2352#64) 16 8
    have h3 := join_uninit_2 (ab 0 + 2352#64) 24 24
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3
    rw [← sepConj_assoc, ← sepConj_assoc, h1, h2, h3]
  refine Entails.trans
    (by sep_perm : _ ⊢
      (ptsToUninit (ab 0 + 1240#64) 8 ∗ ptsToUninit (ab 0 + 1248#64) 8 ∗
       ptsToUninit (ab 0 + 1256#64) 8 ∗ ptsToUninit (ab 0 + 1264#64) 8 ∗
       ptsToUninit (ab 0 + 1272#64) 8 ∗ ptsToUninit (ab 0 + 1280#64) 928 ∗
       ptsToUninit (ab 0 + 2208#64) 8 ∗ ptsToUninit (ab 0 + 2216#64) 120 ∗
       ptsToUninit (ab 0 + 2336#64) 8) ∗
      (ptsToUninit (ab 0 + 2352#64) 8 ∗ ptsToUninit (ab 0 + 2360#64) 8 ∗
       ptsToUninit (ab 0 + 2368#64) 8 ∗ ptsToUninit (ab 0 + 2376#64) 24) ∗ _) ?_
  rw [h1240_j, h2352_j]
  -- Stage 4 (`B15 tail..B74/B16 -> B17`): unfold `F_s3`, hide ALL idle conjuncts behind `F_s4`
  rw [← hF_s3]; clear hF_s3 F_s3
  refine Entails.trans
    (by sep_perm : _ ⊢
      (F_b14 ∗
       ptsToU64 (ab 0 + 16#64) .full infoBuf ∗
       ptsTo (ab 0 + 1168#64) .full
         (authBsOf rkCap' rkBuf' auth'.rootKey.length mkCap' mkBuf' auth'.macKey.length) ∗
       ptsToUninit (ab 0 + 1240#64) 1104 ∗
       ptsToU64 (ab 0 + 2344#64) .full (BitVec.ofNat 64 infoCap) ∗
       ptsToUninit (ab 0 + 2352#64) 48 ∗
       ptsTo sckaBuf .full scka ∗ m.Block sckaBuf 32 ∗
       ptsTo infoBuf .full info ∗ ptsToUninit (infoBuf + BitVec.ofNat 64 info.length) (infoCap - info.length) ∗ m.Block infoBuf infoCap ∗
       ptsTo ss0Buf .full ss0 ∗
       ptsTo rkBuf' .full auth'.rootKey ∗ ptsToUninit (rkBuf' + BitVec.ofNat 64 auth'.rootKey.length) (rkCap' - auth'.rootKey.length) ∗ m.Block rkBuf' rkCap' ∗
       ptsTo mkBuf' .full auth'.macKey ∗ ptsToUninit (mkBuf' + BitVec.ofNat 64 auth'.macKey.length) (mkCap' - auth'.macKey.length) ∗ m.Block mkBuf' mkCap' ∗
       ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
       ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8)) ∗ _) ?_
  generalize hF_s4 :
    (F_b14 ∗
     ptsToU64 (ab 0 + 16#64) .full infoBuf ∗
     ptsTo (ab 0 + 1168#64) .full
       (authBsOf rkCap' rkBuf' auth'.rootKey.length mkCap' mkBuf' auth'.macKey.length) ∗
     ptsToUninit (ab 0 + 1240#64) 1104 ∗
     ptsToU64 (ab 0 + 2344#64) .full (BitVec.ofNat 64 infoCap) ∗
     ptsToUninit (ab 0 + 2352#64) 48 ∗
     ptsTo sckaBuf .full scka ∗ m.Block sckaBuf 32 ∗
     ptsTo infoBuf .full info ∗ ptsToUninit (infoBuf + BitVec.ofNat 64 info.length) (infoCap - info.length) ∗ m.Block infoBuf infoCap ∗
     ptsTo ss0Buf .full ss0 ∗
     ptsTo rkBuf' .full auth'.rootKey ∗ ptsToUninit (rkBuf' + BitVec.ofNat 64 auth'.rootKey.length) (rkCap' - auth'.rootKey.length) ∗ m.Block rkBuf' rkCap' ∗
     ptsTo mkBuf' .full auth'.macKey ∗ ptsToUninit (mkBuf' + BitVec.ofNat 64 auth'.macKey.length) (mkCap' - auth'.macKey.length) ∗ m.Block mkBuf' mkCap' ∗
     ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
     ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8)) = F_s4
  have hcall17 : ∀ (ct1Cap' : Nat) (ct1Buf' : BitVec 64) (pa8 sa8 : Nat),
      1088 ≤ ct1Cap' → ct1Cap' < 2 ^ 63 → ct1Buf' ≠ 0#64 → ct1Buf'.toNat + ct1Cap' ≤ 2 ^ 64 →
      pa7 - maxUpTo reallocPhysCost 2174 ≤ pa8 →
      sa7 - maxUpTo reallocSlotsCost 2174 ≤ sa8 →
      (F_s4 ∗
       ptsToU64 (ab 0 + 56#64) .full ct1Buf' ∗
       ptsToU64 (ab 0 + 1216#64) .full (BitVec.ofNat 64 ct1Cap') ∗
       ptsToU64 (ab 0 + 1224#64) .full ct1Buf' ∗
       ptsToU64 (ab 0 + 1232#64) .full 960#64 ∗
       ptsTo ct1Buf' .full ct1Self ∗ ptsToUninit (ct1Buf' + 960#64) (ct1Cap' - 960) ∗ m.Block ct1Buf' ct1Cap' ∗
       m.Heap pa8 sa8) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 17
          [v64 ss0Buf, v64 (ab 0 + 2400#64), v64 outPtr, v64 (ProofLib.V4.bvBswap .w64 ep),
           v64 decBuf, v64 ep, v64 (BitVec.ofNat 64 mac.length), v64 ct2Buf, v64 sckaBuf, v64 960#64] := by
    intro ct1Cap' ct1Buf' pa8 sa8 hcap_ge hcap_63 hbuf'_ne hbuf'_bnd hpa8 hsa8
    rw [← hF_s4]
    exact Entails.trans (by sep_perm)
      (hB17 rkCap' mkCap' infoCap ct1Cap' rkBuf' mkBuf' infoBuf sckaBuf ct1Buf' pa8 sa8
        hrk_le' hrk_63' hrk_ne' hrk_bnd' hmk_le' hmk_63' hmk_ne' hmk_bnd'
        hinfo_le hinfo_63 hinfo_ne hscka_ne hcap_ge hcap_63 hbuf'_ne hbuf'_bnd
        (by omega) (by omega))
  -- Load `ct1Cap` at `ab+1216`, branch `ct1Cap - 960 ≤ 127` -> `B74` | `B16`
  prog_steps_block
  by_cases hcap_le1087 : ct1Cap ≤ 1087
  · have hsub_le : BitVec.ofNat 64 ct1Cap - 960#64 ≤ 127#64 := by
      have hle960 : (960#64 : BitVec 64) ≤ BitVec.ofNat 64 ct1Cap := by
        simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ct1Cap < 2 ^ 64)]; omega
      simp only [BitVec.le_def, BitVec.toNat_sub_of_le hle960, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : ct1Cap < 2 ^ 64)]; omega
    prog_branch_fast
    -- `B74`: `doReserveGrow(ab+1216, 960, 128, 1, 1)` -> load `ab+1232`, `ab+1224`, store `ab+56` -> `B17`
    let newCap := rawVecGrowCapGen 1 ct1Cap (960 + 128)
    have hnew_ge : 1088 ≤ newCap := rawVecGrowCapGen_ge_req 1 ct1Cap 1088
    have hnew_le : newCap ≤ 2174 := by
      dsimp only [newCap, rawVecGrowCapGen, VerifiedLibraries.RustStd.rawVecMinNonZeroCap]
      simp only [Nat.max_def]; split_ifs <;> omega
    have hrc_p := le_maxUpTo reallocPhysCost hnew_le
    have hrc_s := le_maxUpTo reallocSlotsCost hnew_le
    prog_enter; prog_steps_block
    refine Entails.trans
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd, hct1_len]; sep_perm : _ ⊢
        (ptsToU64 (ab 0 + 1216#64) .full (BitVec.ofNat 64 ct1Cap) ∗
         ptsToU64 ((ab 0 + 1216#64) + 8#64) .full ct1Buf ∗
         ptsTo ct1Buf .full ct1Self ∗
         ptsToUninit (ct1Buf + BitVec.ofNat 64 ct1Self.length) (ct1Cap - ct1Self.length) ∗
         m.Block ct1Buf ct1Cap ∗ m.Heap pa7 sa7) ∗ _) ?_
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl
      (ext_doReserveGrow deps (ab 0 + 1216#64) ct1Buf ct1Cap ct1Self pa7 sa7)
      (xs := [ab 0 + 1216#64, 960#64, 128#64, 1#64, 1#64])
      (by simp [ProofLib.V4.envGetList]) rfl
      (sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨rfl, add_ofNat_bound (ptr := ab 0) (n1 := 1216) (n2 := 16) (by omega),
         rfl, rfl, by decide, by decide, by decide,
         by omega, hct1_ne, by omega,
         by simp only [show (960#64 : BitVec 64).toNat = 960 from rfl,
              show (128#64 : BitVec 64).toNat = 128 from rfl]
            dsimp only [MAX_MALLOC_REQ]; change newCap ≤ _; omega,
         by simp only [show (960#64 : BitVec 64).toNat = 960 from rfl,
              show (128#64 : BitVec 64).toNat = 128 from rfl]
            exact Nat.le_trans hrc_p (by omega),
         by simp only [show (960#64 : BitVec 64).toNat = 960 from rfl,
              show (128#64 : BitVec 64).toNat = 128 from rfl]
            exact Nat.le_trans hrc_s (by omega)⟩ Entails.rfl)) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun ct1Buf' => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbuf'_ne, _, _, hbuf'_bnd⟩ => ?_
    simp only [show (960#64 : BitVec 64).toNat = 960 from rfl,
      show (128#64 : BitVec 64).toNat = 128 from rfl, BitVec.add_assoc, BitVec.reduceAdd] at hbuf'_bnd ⊢
    -- Reclaim old `ab+56` (`ct1Buf`) before `B74` overwrites it with `ct1Buf'`
    prog_steps_block 1
    refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 56#64) .full ct1Buf ∗ _) ?_
    refine ct2_bupd_left_of (instElimBupdWpOpsLoadProg _ _ _ _ _ _ _ _ _ _).elim_bupd (ptsToU64_reclaim_8 _ _) ?_
    rw [hct1_len]
    prog_steps_block
    conv_lhs => simp only [ptsTo_encodeLE64]
    refine Entails.trans ?_
      (hcall17 newCap ct1Buf' (pa7 - reallocPhysCost newCap + freePhysRefund ct1Cap)
        (sa7 - reallocSlotsCost newCap) hnew_ge (by omega) hbuf'_ne hbuf'_bnd (by omega) (by omega))
    sep_perm
  · have hsub_gt : ¬ (BitVec.ofNat 64 ct1Cap - 960#64 ≤ 127#64) := by
      have hle960 : (960#64 : BitVec 64) ≤ BitVec.ofNat 64 ct1Cap := by
        simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ct1Cap < 2 ^ 64)]; omega
      simp only [BitVec.le_def, BitVec.toNat_sub_of_le hle960, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : ct1Cap < 2 ^ 64)]; omega
    prog_branch_fast
    -- `B16`: `BR B17[..., 960#64]`
    prog_enter; prog_steps_block
    refine Entails.trans ?_
      (hcall17 ct1Cap ct1Buf pa7 sa7 (by omega) hct1_63 hct1_ne hct1_bnd (by omega) (by omega))
    simp only [hct1_len]; sep_perm

private theorem ek_ct2_b10_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (ep : Epoch) (authSelf : Authenticator) (dkSelf ct1Self : List (BitVec 8))
    (receivingCt2 : PolyDecoder) (chunk : Chunk) (pa sa : Nat)
    (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp)
    (dec1 : PolyDecoder) (decCap : Nat) (decBuf : BitVec 64)
    (decoded ct2 mac : List (BitVec 8))
    (wit : EkSentCt1SomeWitness F K ep authSelf dkSelf ct1Self decoded
      ((⟨⟨ep, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ :
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F)).recv_ct2_chunk K ep chunk))
    (hab_bnd : (ab 0).toNat + 2400 ≤ 2 ^ 64) (hab0_al8 : (ab 0).toNat % 8 = 0)
    (hout_bnd : outPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hscka_ro_bnd : (pl.atomAddr sckaLabelAtom.id).toNat + 33 ≤ 2 ^ 48)
    (hsalt_ro_bnd : (pl.atomAddr zeroSalt32Atom.id).toNat + 32 ≤ 2 ^ 48)
    (hctl_ro_bnd : (pl.atomAddr ctLabelAtom.id).toNat + 35 ≤ 2 ^ 48)
    (hroot_max : authSelf.rootKey.length + 32 ≤ MAX_MALLOC_REQ)
    (hdec_ge128 : 128 ≤ decoded.length) (hct2_eq : ct2 = decoded.take 128) (hmac_eq : mac = decoded.drop 128)
    (hct2_len : ct2.length = 128) (hmac_le32 : mac.length ≤ 32)
    (hdk_len : dkSelf.length = 2400) (hct1_len : ct1Self.length = 960)
    (hdec_le : decoded.length ≤ decCap) (hdec_63 : decCap < 2 ^ 63) (hdec_nz : decCap ≠ 0)
    (hdec_ne : decBuf ≠ 0#64) (_hdec_bnd : decBuf.toNat + decCap ≤ 2 ^ 64)
    (htp : ∀ (paF saF : Nat),
      pa - ekSentCt1PhysNeed deps ⟨⟨ep, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ ≤ paF →
      sa - ekSentCt1SlotsNeed deps ⟨⟨ep, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ ≤ saF →
      (EkSentCt1RecvCt2ResOwn m.Block outPtr .full
        ((⟨⟨ep, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ :
          CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F)).recv_ct2_chunk K ep chunk) ∗
       ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
       m.Heap paF saF ∗ ctx ∗
       ((ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
         ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8)) ∗
        ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel)) ⊢ tailPost [])
    (macBuf ct2Buf : BitVec 64) (pa3 sa3 : Nat)
    (hmac_ok : mac.length ≠ 0 → macBuf ≠ 0#64)
    (hct2_ne : ct2Buf ≠ 0#64) (_hct2_bnd : ct2Buf.toNat + 128 ≤ 2 ^ 64)
    (hpa3 : pa - ekSentCt1PhysNeed deps ⟨⟨ep, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ +
      (mallocPhysCost 32 + optAllocPhysCost 41 + mallocPhysCost 32 +
       deps.authUpdatePhysNeed authSelf + maxUpTo reallocPhysCost 2174 +
       optAllocPhysCost 1131 + deps.hmacPhysNeed + mallocPhysCost 32) ≤ pa3)
    (hsa3 : sa - ekSentCt1SlotsNeed deps ⟨⟨ep, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ +
      (mallocSlotsCost 32 + optAllocSlotsCost 41 + mallocSlotsCost 32 +
       deps.authUpdateSlotsNeed authSelf + maxUpTo reallocSlotsCost 2174 +
       optAllocSlotsCost 1131 + deps.hmacSlotsNeed + mallocSlotsCost 32) ≤ sa3) :
    (ptsToUninit outPtr 0x1f8 ∗
     AuthenticatorOwn m.Block selfPtr .full authSelf ∗
     SpqrByteVecOwn m.Block (selfPtr + 0x30#64) .full dkSelf ∗
     SpqrByteVecOwn m.Block (selfPtr + 0x48#64) .full ct1Self ∗
     ptsToU64 (selfPtr + 0x60#64) .full ep ∗
     ptsToUninit (selfPtr + 0x68#64) 400 ∗
     ChunkOwn chunkPtr dqChunk chunk ∗
     ptsToUninit (ab 0) 8 ∗
     ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 decoded.length) ∗
     ptsToUninit (ab 0 + 16#64) 32 ∗
     ptsToU64 (ab 0 + 48#64) .full macBuf ∗
     ptsToUninit (ab 0 + 56#64) 16 ∗
     PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1 ∗
     ptsToUninit (ab 0 + 472#64) 1928 ∗
     ptsTo decBuf .full decoded ∗
     ptsToUninit (decBuf + BitVec.ofNat 64 decoded.length) (decCap - decoded.length) ∗
     m.Block decBuf decCap ∗
     ptsToUninit ct2Buf 128 ∗ m.Block ct2Buf 128 ∗
     (if mac.length = 0 then emp else ptsTo macBuf .full mac ∗ m.Block macBuf mac.length) ∗
     m.Heap pa3 sa3 ∗ ctx ∗
     ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
     ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗
     ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢
      (ct2Ctx deps ab tailPost).wpBlk 10
        [v64 ct2Buf, v64 selfPtr, v64 (ab 0 + 2400#64), v64 outPtr, v64 decBuf, v64 ep,
         v64 (BitVec.ofNat 64 mac.length), v64 (BitVec.ofNat 64 decCap)] := by
  -- Split `ab+16`, `ab+56`, `ab+472` up front and hide 11 forever-untouched conjuncts behind `F_const`
  have hsp_16 : ptsToUninit (ab 0 + 16#64) 32 =
      (ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
       ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8) := by
    have h1 := AtomSep.ptsToUninit_split (ab 0 + 16#64) 8 24 (by omega)
    have h2 := AtomSep.ptsToUninit_split (ab 0 + 24#64) 8 16 (by omega)
    have h3 := AtomSep.ptsToUninit_split (ab 0 + 32#64) 8 8 (by omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3; rw [h1, h2, h3]
  have hsp_56 : ptsToUninit (ab 0 + 56#64) 16 =
      (ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8) := by
    have h1 := AtomSep.ptsToUninit_split (ab 0 + 56#64) 8 8 (by omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1; exact h1
  have hsp_472 : ptsToUninit (ab 0 + 472#64) 1928 =
      (ptsToUninit (ab 0 + 472#64) 696 ∗
       ptsToUninit (ab 0 + 1168#64) 16 ∗ ptsToUninit (ab 0 + 1184#64) 16 ∗ ptsToUninit (ab 0 + 1200#64) 16 ∗
       ptsToUninit (ab 0 + 1216#64) 16 ∗ ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8 ∗
       ptsToUninit (ab 0 + 1248#64) 960 ∗ ptsToUninit (ab 0 + 2208#64) 128 ∗ ptsToUninit (ab 0 + 2336#64) 8 ∗
       ptsToUninit (ab 0 + 2344#64) 32 ∗ ptsToUninit (ab 0 + 2376#64) 24) := by
    have h0 := AtomSep.ptsToUninit_split (ab 0 + 472#64) 696 1232 (by omega)
    have h1 := AtomSep.ptsToUninit_split (ab 0 + 1168#64) 16 1216 (by omega)
    have h2 := AtomSep.ptsToUninit_split (ab 0 + 1184#64) 16 1200 (by omega)
    have h3 := AtomSep.ptsToUninit_split (ab 0 + 1200#64) 16 1184 (by omega)
    have h4 := AtomSep.ptsToUninit_split (ab 0 + 1216#64) 16 1168 (by omega)
    have h5 := AtomSep.ptsToUninit_split (ab 0 + 1232#64) 8 1160 (by omega)
    have h6 := AtomSep.ptsToUninit_split (ab 0 + 1240#64) 8 1152 (by omega)
    have h7 := AtomSep.ptsToUninit_split (ab 0 + 1248#64) 960 192 (by omega)
    have h8 := AtomSep.ptsToUninit_split (ab 0 + 2208#64) 128 64 (by omega)
    have h9 := AtomSep.ptsToUninit_split (ab 0 + 2336#64) 8 56 (by omega)
    have h10 := AtomSep.ptsToUninit_split (ab 0 + 2344#64) 32 24 (by omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  conv_lhs => rw [hsp_16, hsp_56, hsp_472]
  refine Entails.trans
    (by sep_perm : _ ⊢
      (ptsToUninit outPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
       ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 decoded.length) ∗
       ptsToU64 (ab 0 + 48#64) .full macBuf ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
       PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1 ∗ ptsToUninit (ab 0 + 472#64) 696 ∗
       (if mac.length = 0 then emp else ptsTo macBuf .full mac ∗ m.Block macBuf mac.length) ∗
       ctx ∗ ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ∗ _) ?_
  generalize hF_const :
    (ptsToUninit outPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
     ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 decoded.length) ∗
     ptsToU64 (ab 0 + 48#64) .full macBuf ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
     PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1 ∗ ptsToUninit (ab 0 + 472#64) 696 ∗
     (if mac.length = 0 then emp else ptsTo macBuf .full mac ∗ m.Block macBuf mac.length) ∗
     ctx ∗ ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) = F_const
  -- Unpack `AuthenticatorOwn selfPtr`, `dkSelf`, `ct1Self`
  refine Entails.trans (by sep_perm : _ ⊢ AuthenticatorOwn m.Block selfPtr .full authSelf ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (auth_unpack_48 m.Block selfPtr authSelf)) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun rkCap0 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun mkCap0 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun rkBuf0 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun mkBuf0 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun
    ⟨_, hrk0_le, hrk0_63, hrk0_ne, hrk0_bnd, hmk0_le, hmk0_63, hmk0_ne, hmk0_bnd⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ SpqrByteVecOwn m.Block (selfPtr + 0x30#64) .full dkSelf ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (spqrByteVecOwn_unpack m.Block (selfPtr + 0x30#64) dkSelf)) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun dkCap => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun dkBuf => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hdk_le, hdk_63, hdk_ne, hdk_bnd⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ SpqrByteVecOwn m.Block (selfPtr + 0x48#64) .full ct1Self ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (spqrByteVecOwn_unpack m.Block (selfPtr + 0x48#64) ct1Self)) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun ct1Cap => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun ct1Buf => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hct1_le, hct1_63, hct1_ne, hct1_bnd⟩ => ?_
  have hdk_nz : dkCap ≠ 0 := by omega
  have hct1_nz : ct1Cap ≠ 0 := by omega
  simp only [hdk_nz, hct1_nz, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  -- Prepare splits for `B10`, keeping `authBs0` opaque via `generalize`
  have hauth0_len_raw : (authBsOf rkCap0 rkBuf0 authSelf.rootKey.length mkCap0 mkBuf0 authSelf.macKey.length).length = 48 := by simp
  generalize hauthBs0_eq : authBsOf rkCap0 rkBuf0 authSelf.rootKey.length mkCap0 mkBuf0 authSelf.macKey.length = authBs0
  have hauth0_len : authBs0.length = 48 := hauthBs0_eq ▸ hauth0_len_raw
  have hdec_sp : ptsTo decBuf .full decoded = (ptsTo decBuf .full ct2 ∗ ptsTo (decBuf + 128#64) .full mac) := by
    have h := ptsTo_append (addr := decBuf) (dq := .full) (bs1 := ct2) (bs2 := mac) (by omega)
    rw [show ct2 ++ mac = decoded by rw [hct2_eq, hmac_eq, List.take_append_drop], hct2_len] at h; exact h
  have hdec_ct2_8 := ptsTo_128_split decBuf hct2_len
  have hct2_dst8 := ptsToUninit_128_split ct2Buf
  have hauth0_3 := ptsTo_48_split selfPtr hauth0_len
  have hct1_16 : (ptsToU64 (selfPtr + 0x48#64) .full (BitVec.ofNat 64 ct1Cap) ∗
      ptsToU64 (selfPtr + 0x50#64) .full ct1Buf) =
      ptsTo (selfPtr + 0x48#64) .full (leBytes128 (ct1Buf ++ BitVec.ofNat 64 ct1Cap)) := by
    have h := (ptsTo_16_const_to_2x8 (selfPtr + 0x48#64) (BitVec.ofNat 64 ct1Cap) ct1Buf).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
  -- Stage 1 (`B10`): hide 20 idle conjuncts behind `F_s1`
  refine Entails.trans
    (by sep_perm : _ ⊢
      (ptsToU64 (selfPtr + 0x48#64) .full (BitVec.ofNat 64 ct1Cap) ∗
       ptsToU64 (selfPtr + 0x50#64) .full ct1Buf) ∗
      (F_const ∗
       (if rkCap0 = 0 then emp else ptsTo rkBuf0 .full authSelf.rootKey ∗ ptsToUninit (rkBuf0 + BitVec.ofNat 64 authSelf.rootKey.length) (rkCap0 - authSelf.rootKey.length) ∗ m.Block rkBuf0 rkCap0) ∗
       (if mkCap0 = 0 then emp else ptsTo mkBuf0 .full authSelf.macKey ∗ ptsToUninit (mkBuf0 + BitVec.ofNat 64 authSelf.macKey.length) (mkCap0 - authSelf.macKey.length) ∗ m.Block mkBuf0 mkCap0) ∗
       ptsTo dkBuf .full dkSelf ∗ ptsToUninit (dkBuf + BitVec.ofNat 64 dkSelf.length) (dkCap - dkSelf.length) ∗ m.Block dkBuf dkCap ∗
       ptsTo ct1Buf .full ct1Self ∗ ptsToUninit (ct1Buf + BitVec.ofNat 64 ct1Self.length) (ct1Cap - ct1Self.length) ∗ m.Block ct1Buf ct1Cap ∗
       ptsToUninit (decBuf + BitVec.ofNat 64 decoded.length) (decCap - decoded.length) ∗ m.Block decBuf decCap ∗
       m.Block ct2Buf 128 ∗ m.Heap pa3 sa3 ∗
       ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
       ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗
       ptsToUninit (selfPtr + 0x68#64) 400 ∗
       ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
       ptsToUninit (ab 0 + 1240#64) 8 ∗ ptsToUninit (ab 0 + 1248#64) 960 ∗
       ptsToUninit (ab 0 + 2208#64) 128 ∗ ptsToUninit (ab 0 + 2336#64) 8 ∗
       ptsToUninit (ab 0 + 2344#64) 32 ∗ ptsToUninit (ab 0 + 2376#64) 24) ∗ _) ?_
  generalize hF_s1 :
    (F_const ∗
     (if rkCap0 = 0 then emp else ptsTo rkBuf0 .full authSelf.rootKey ∗ ptsToUninit (rkBuf0 + BitVec.ofNat 64 authSelf.rootKey.length) (rkCap0 - authSelf.rootKey.length) ∗ m.Block rkBuf0 rkCap0) ∗
     (if mkCap0 = 0 then emp else ptsTo mkBuf0 .full authSelf.macKey ∗ ptsToUninit (mkBuf0 + BitVec.ofNat 64 authSelf.macKey.length) (mkCap0 - authSelf.macKey.length) ∗ m.Block mkBuf0 mkCap0) ∗
     ptsTo dkBuf .full dkSelf ∗ ptsToUninit (dkBuf + BitVec.ofNat 64 dkSelf.length) (dkCap - dkSelf.length) ∗ m.Block dkBuf dkCap ∗
     ptsTo ct1Buf .full ct1Self ∗ ptsToUninit (ct1Buf + BitVec.ofNat 64 ct1Self.length) (ct1Cap - ct1Self.length) ∗ m.Block ct1Buf ct1Cap ∗
     ptsToUninit (decBuf + BitVec.ofNat 64 decoded.length) (decCap - decoded.length) ∗ m.Block decBuf decCap ∗
     m.Block ct2Buf 128 ∗ m.Heap pa3 sa3 ∗
     ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
     ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗
     ptsToUninit (selfPtr + 0x68#64) 400 ∗
     ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
     ptsToUninit (ab 0 + 1240#64) 8 ∗ ptsToUninit (ab 0 + 1248#64) 960 ∗
     ptsToUninit (ab 0 + 2208#64) 128 ∗ ptsToUninit (ab 0 + 2336#64) 8 ∗
     ptsToUninit (ab 0 + 2344#64) 32 ∗ ptsToUninit (ab 0 + 2376#64) 24) = F_s1
  rw [hct1_16]
  conv_lhs => rw [hdec_sp, hdec_ct2_8, hct2_dst8, hauth0_3]
  -- Step `B10` -> `B11`
  prog_enter; dsimp only [ct2Ctx]; prog_steps_block
  have hct1_eq960 : BitVec.ofNat 64 ct1Self.length = 960#64 := by rw [hct1_len]
  prog_branch_fast
  -- Rejoin `decBuf`, `selfPtr`, `ab+1168`, split `ab+1216`, restore `self+0x48`
  have hab_auth_j := ptsTo_48_split_add (ab 0) 1168#64 hauth0_len
  simp only [BitVec.reduceAdd] at hab_auth_j
  have hab_ct1_sp := ptsTo_16_const_to_2x8 (ab 0 + 1216#64) (BitVec.ofNat 64 ct1Cap) ct1Buf
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hab_ct1_sp
  refine Entails.trans
    (by sep_perm : _ ⊢
      ((ptsTo decBuf .full (leBytes128 (word128OfBytesLE ct2 0)) ∗
        ptsTo (decBuf + 16#64) .full (leBytes128 (word128OfBytesLE ct2 16)) ∗
        ptsTo (decBuf + 32#64) .full (leBytes128 (word128OfBytesLE ct2 32)) ∗
        ptsTo (decBuf + 48#64) .full (leBytes128 (word128OfBytesLE ct2 48)) ∗
        ptsTo (decBuf + 64#64) .full (leBytes128 (word128OfBytesLE ct2 64)) ∗
        ptsTo (decBuf + 80#64) .full (leBytes128 (word128OfBytesLE ct2 80)) ∗
        ptsTo (decBuf + 96#64) .full (leBytes128 (word128OfBytesLE ct2 96)) ∗
        ptsTo (decBuf + 112#64) .full (leBytes128 (word128OfBytesLE ct2 112))) ∗
       ptsTo (decBuf + 128#64) .full mac) ∗
      (ptsTo selfPtr .full (leBytes128 (word128OfBytesLE authBs0 0)) ∗
       ptsTo (selfPtr + 16#64) .full (leBytes128 (word128OfBytesLE authBs0 16)) ∗
       ptsTo (selfPtr + 32#64) .full (leBytes128 (word128OfBytesLE authBs0 32))) ∗
      (ptsTo (ab 0 + 1168#64) .full (leBytes128 (word128OfBytesLE authBs0 0)) ∗
       ptsTo (ab 0 + 1184#64) .full (leBytes128 (word128OfBytesLE authBs0 16)) ∗
       ptsTo (ab 0 + 1200#64) .full (leBytes128 (word128OfBytesLE authBs0 32))) ∗
      ptsTo (ab 0 + 1216#64) .full (leBytes128 (ct1Buf ++ BitVec.ofNat 64 ct1Cap)) ∗
      ptsTo (selfPtr + 0x48#64) .full (leBytes128 (ct1Buf ++ BitVec.ofNat 64 ct1Cap)) ∗ _) ?_
  rw [← hdec_ct2_8, ← hdec_sp, ← hauth0_3, ← hab_auth_j, hab_ct1_sp, ← hct1_16]
  -- Unfold `F_s1` to reclaim `decBuf` & `selfPtr` and pack `AuthenticatorOwn (ab+1168)`
  rw [← hF_s1]; clear hF_s1 F_s1
  prog_enter
  refine Entails.trans
    (by sep_perm : _ ⊢
      ((ptsTo decBuf .full decoded ∗ ptsToUninit (decBuf + BitVec.ofNat 64 decoded.length) (decCap - decoded.length) ∗ m.Block decBuf decCap) ∗
       (ptsTo (ab 0 + 1168#64) .full authBs0 ∗
        (if rkCap0 = 0 then emp else ptsTo rkBuf0 .full authSelf.rootKey ∗ ptsToUninit (rkBuf0 + BitVec.ofNat 64 authSelf.rootKey.length) (rkCap0 - authSelf.rootKey.length) ∗ m.Block rkBuf0 rkCap0) ∗
        (if mkCap0 = 0 then emp else ptsTo mkBuf0 .full authSelf.macKey ∗ ptsToUninit (mkBuf0 + BitVec.ofNat 64 authSelf.macKey.length) (mkCap0 - authSelf.macKey.length) ∗ m.Block mkBuf0 mkCap0)) ∗
       ptsTo selfPtr .full authBs0 ∗
       ptsToU64 (selfPtr + 0x30#64) .full (BitVec.ofNat 64 dkCap) ∗
       ptsToU64 (selfPtr + 0x38#64) .full dkBuf ∗
       ptsToU64 (selfPtr + 0x40#64) .full (BitVec.ofNat 64 dkSelf.length) ∗
       ptsToU64 (selfPtr + 0x48#64) .full (BitVec.ofNat 64 ct1Cap) ∗
       ptsToU64 (selfPtr + 0x50#64) .full ct1Buf ∗
       ptsToU64 (selfPtr + 0x58#64) .full (BitVec.ofNat 64 ct1Self.length) ∗
       ptsToU64 (selfPtr + 0x60#64) .full ep) ∗ _) ?_
  have hpack_auth0 := hauthBs0_eq ▸ auth_pack_48_if m.Block (ab 0 + 1168#64) authSelf rkCap0 mkCap0 rkBuf0 mkBuf0
    (add_ofNat_bound (ptr := ab 0) (n1 := 1168) (n2 := 48) (by omega))
    hrk0_le hrk0_63 hrk0_ne hrk0_bnd hmk0_le hmk0_63 hmk0_ne hmk0_bnd
  refine ct2_bupd_left
    (ct2_bupd_pair (reclaim_byteVec_buf m hdec_le hdec_63)
    (ct2_bupd_pair (Entails.trans hpack_auth0 (bupd_intro _))
    (ct2_bupd_pair (ptsTo_reclaim_len _ _ 48 hauth0_len)
    (ct2_bupd_pair (ptsToU64_reclaim_8 _ _)
    (ct2_bupd_pair (ptsToU64_reclaim_8 _ _)
    (ct2_bupd_pair (ptsToU64_reclaim_8 _ _)
    (ct2_bupd_pair (ptsToU64_reclaim_8 _ _)
    (ct2_bupd_pair (ptsToU64_reclaim_8 _ _)
    (ct2_bupd_pair (ptsToU64_reclaim_8 _ _) (ptsToU64_reclaim_8 _ _)))))))))) ?_
  -- Join `selfPtr` into `ptsToUninit selfPtr 0x1f8`
  have hself_j : (ptsToUninit selfPtr 48 ∗ ptsToUninit (selfPtr + 0x30#64) 8 ∗
      ptsToUninit (selfPtr + 0x38#64) 8 ∗ ptsToUninit (selfPtr + 0x40#64) 8 ∗
      ptsToUninit (selfPtr + 0x48#64) 8 ∗ ptsToUninit (selfPtr + 0x50#64) 8 ∗
      ptsToUninit (selfPtr + 0x58#64) 8 ∗ ptsToUninit (selfPtr + 0x60#64) 8 ∗
      ptsToUninit (selfPtr + 0x68#64) 400) = ptsToUninit selfPtr 0x1f8 := by
    have h1 := join_uninit_2 selfPtr 48 8
    have h2 := join_uninit_2 selfPtr 56 8
    have h3 := join_uninit_2 selfPtr 64 8
    have h4 := join_uninit_2 selfPtr 72 8
    have h5 := join_uninit_2 selfPtr 80 8
    have h6 := join_uninit_2 selfPtr 88 8
    have h7 := join_uninit_2 selfPtr 96 8
    have h8 := join_uninit_2 selfPtr 104 400
    rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc,
        ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc,
        h1, h2, h3, h4, h5, h6, h7, h8]
  refine Entails.trans
    (by sep_perm : _ ⊢
      (ptsToUninit selfPtr 48 ∗ ptsToUninit (selfPtr + 0x30#64) 8 ∗
       ptsToUninit (selfPtr + 0x38#64) 8 ∗ ptsToUninit (selfPtr + 0x40#64) 8 ∗
       ptsToUninit (selfPtr + 0x48#64) 8 ∗ ptsToUninit (selfPtr + 0x50#64) 8 ∗
       ptsToUninit (selfPtr + 0x58#64) 8 ∗ ptsToUninit (selfPtr + 0x60#64) 8 ∗
       ptsToUninit (selfPtr + 0x68#64) 400) ∗ _) ?_
  rw [hself_j]
  -- Stage 2 (`B11..B13`): hide 18 idle conjuncts behind `F_s2`
  refine Entails.trans
    (by sep_perm : _ ⊢
      (F_const ∗ ptsToUninit selfPtr 0x1f8 ∗
       ptsToUninit decBuf decCap ∗ m.Block decBuf decCap ∗
       AuthenticatorOwn m.Block (ab 0 + 1168#64) .full authSelf ∗
       ptsToUninit (ab 0 + 16#64) 8 ∗
       ptsToU64 (ab 0 + 1216#64) .full (BitVec.ofNat 64 ct1Cap) ∗
       ptsToUninit (ab 0 + 1240#64) 8 ∗ ptsToUninit (ab 0 + 2336#64) 8 ∗
       ptsToUninit (ab 0 + 2376#64) 24 ∗
       ptsToUninit (ct1Buf + BitVec.ofNat 64 ct1Self.length) (ct1Cap - ct1Self.length) ∗ m.Block ct1Buf ct1Cap ∗
       ptsToUninit (dkBuf + BitVec.ofNat 64 dkSelf.length) (dkCap - dkSelf.length) ∗ m.Block dkBuf dkCap ∗
       m.Block ct2Buf 128 ∗
       ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
       ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8)) ∗ _) ?_
  generalize hF_s2 :
    (F_const ∗ ptsToUninit selfPtr 0x1f8 ∗
     ptsToUninit decBuf decCap ∗ m.Block decBuf decCap ∗
     AuthenticatorOwn m.Block (ab 0 + 1168#64) .full authSelf ∗
     ptsToUninit (ab 0 + 16#64) 8 ∗
     ptsToU64 (ab 0 + 1216#64) .full (BitVec.ofNat 64 ct1Cap) ∗
     ptsToUninit (ab 0 + 1240#64) 8 ∗ ptsToUninit (ab 0 + 2336#64) 8 ∗
     ptsToUninit (ab 0 + 2376#64) 24 ∗
     ptsToUninit (ct1Buf + BitVec.ofNat 64 ct1Self.length) (ct1Cap - ct1Self.length) ∗ m.Block ct1Buf ct1Cap ∗
     ptsToUninit (dkBuf + BitVec.ofNat 64 dkSelf.length) (dkCap - dkSelf.length) ∗ m.Block dkBuf dkCap ∗
     m.Block ct2Buf 128 ∗
     ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
     ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8)) = F_s2
  prog_steps_block
  conv_lhs => simp only [ptsTo_encodeLE64]
  -- `B11`: `memcpy(ab+1248, ct1Buf, 960)`
  refine Entails.trans
    (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 1248#64) (960#64).toNat ∗ ptsTo ct1Buf .full ct1Self) ∗ _) ?_
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl (ext_memcpy deps ct1Self)
    (xs := [ab 0 + 1248#64, ct1Buf, 960#64]) (by simp [ProofLib.V4.envGetList]) rfl
    (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by simp [hct1_len],
       add_ofNat_bound (ptr := ab 0) (n1 := 1248) (n2 := 960) (by omega),
       by change ct1Buf.toNat + 960 ≤ 2 ^ 64; omega⟩ Entails.rfl)) ?_
  intro _rvMc3
  -- Split `ab+2208` (128B) into 8x16 for `ct2` copy
  have hab_ct2_dst8 := ptsToUninit_128_split_add (ab 0) 2208#64
  simp only [BitVec.reduceAdd] at hab_ct2_dst8
  conv_lhs => rw [hab_ct2_dst8]
  prog_steps_block
  have hdk_eq2400 : BitVec.ofNat 64 dkSelf.length = 2400#64 := by rw [hdk_len]
  prog_branch_fast
  -- `B12`: check `dkBuf == 0#64` (false by `hdk_ne`) -> `B13`
  prog_enter; prog_steps_block
  prog_branch_fast
  -- Rejoin `ct2Buf` and `ab+2208` (`ct2`)
  have hab_ct2_j := ptsTo_128_split_add (ab 0) 2208#64 hct2_len
  simp only [BitVec.reduceAdd] at hab_ct2_j
  have hct2_j := ptsTo_128_split ct2Buf hct2_len
  refine Entails.trans
    (by sep_perm : _ ⊢
      (ptsTo ct2Buf .full (leBytes128 (word128OfBytesLE ct2 0)) ∗
       ptsTo (ct2Buf + 16#64) .full (leBytes128 (word128OfBytesLE ct2 16)) ∗
       ptsTo (ct2Buf + 32#64) .full (leBytes128 (word128OfBytesLE ct2 32)) ∗
       ptsTo (ct2Buf + 48#64) .full (leBytes128 (word128OfBytesLE ct2 48)) ∗
       ptsTo (ct2Buf + 64#64) .full (leBytes128 (word128OfBytesLE ct2 64)) ∗
       ptsTo (ct2Buf + 80#64) .full (leBytes128 (word128OfBytesLE ct2 80)) ∗
       ptsTo (ct2Buf + 96#64) .full (leBytes128 (word128OfBytesLE ct2 96)) ∗
       ptsTo (ct2Buf + 112#64) .full (leBytes128 (word128OfBytesLE ct2 112))) ∗
      (ptsTo (ab 0 + 2208#64) .full (leBytes128 (word128OfBytesLE ct2 0)) ∗
       ptsTo (ab 0 + 2224#64) .full (leBytes128 (word128OfBytesLE ct2 16)) ∗
       ptsTo (ab 0 + 2240#64) .full (leBytes128 (word128OfBytesLE ct2 32)) ∗
       ptsTo (ab 0 + 2256#64) .full (leBytes128 (word128OfBytesLE ct2 48)) ∗
       ptsTo (ab 0 + 2272#64) .full (leBytes128 (word128OfBytesLE ct2 64)) ∗
       ptsTo (ab 0 + 2288#64) .full (leBytes128 (word128OfBytesLE ct2 80)) ∗
       ptsTo (ab 0 + 2304#64) .full (leBytes128 (word128OfBytesLE ct2 96)) ∗
       ptsTo (ab 0 + 2320#64) .full (leBytes128 (word128OfBytesLE ct2 112))) ∗ _) ?_
  rw [← hct2_j, ← hab_ct2_j]
  -- `B13`: store `dkBuf` (`ab+24`) and `decCap` (`ab+32`), call `mlKemDecaps` (`sym 6, cc 7`)
  prog_enter; prog_steps_block
  conv_lhs => simp only [ptsTo_encodeLE64]
  have hdk_r : ptsTo dkBuf .full dkSelf = ptsTo dkBuf .full wit.dkVec.toList := by rw [wit.hdk_eq]
  have hct1_r : ptsTo (ab 0 + 1248#64) .full ct1Self = ptsTo (ab 0 + 1248#64) .full wit.ct1Vec.toList := by rw [wit.hct1_eq]
  have hct2_r : ptsTo (ab 0 + 2208#64) .full ct2 = ptsTo (ab 0 + 2208#64) .full wit.ct2Vec.toList := by rw [wit.hct2_eq, hct2_eq]
  conv_lhs => rw [hdk_r, hct1_r, hct2_r]
  refine Entails.trans
    (by sep_perm : _ ⊢
      (ptsTo dkBuf .full wit.dkVec.toList ∗ ptsTo (ab 0 + 1248#64) .full wit.ct1Vec.toList ∗
       ptsTo (ab 0 + 2208#64) .full wit.ct2Vec.toList ∗ ptsToUninit (ab 0 + 2344#64) 32) ∗ _) ?_
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_sret rfl
    (ext_decaps deps dkBuf (ab 0 + 1248#64) (ab 0 + 2208#64) (ab 0 + 2344#64)
      wit.dkVec wit.ct1Vec wit.ct2Vec)
    (sretPtr := ab 0 + 2344#64) (xs := [dkBuf, ab 0 + 1248#64, ab 0 + 2208#64])
    (by simp [ProofLib.V4.envGetList]) rfl
    (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, rfl, rfl, rfl, by omega,
       add_ofNat_bound (ptr := ab 0) (n1 := 1248) (n2 := 960) (by omega),
       add_ofNat_bound (ptr := ab 0) (n1 := 2208) (n2 := 128) (by omega),
       add_ofNat_bound (ptr := ab 0) (n1 := 2344) (n2 := 32) (by omega)⟩ Entails.rfl)) ?_
  conv_lhs => rw [← hdk_r, ← hct1_r, ← hct2_r]
  let ss0 := (K.decaps wit.dkVec wit.ct1Vec wit.ct2Vec).toList
  have hss0_len : ss0.length = 32 := (K.decaps wit.dkVec wit.ct1Vec wit.ct2Vec).toList_length
  -- Call `shim` (`sym 4, cc 5`), then `alloc(32, 1)` (`sym 5, cc 6`) -> `ss0Buf`
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl (ext_shim deps)
    (xs := []) rfl rfl (by rw [emp_sepConj]; exact Entails.rfl) ?_
  rw [emp_sepConj]
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢ m.Heap pa3 sa3 ∗ _) ?_
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl (ext_alloc deps pa3 sa3)
    (xs := [32#64, 1#64]) (by simp [ProofLib.V4.envGetList]) rfl
    (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by decide, by decide, by decide, by decide,
       by simp only [show (32#64 : BitVec 64).toNat = 32 from rfl]; omega,
       by simp only [show (32#64 : BitVec 64).toNat = 32 from rfl]; omega⟩ Entails.rfl)) ?_
  intro ss0Buf
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hss0_ne, _, _, hss0_bnd⟩ => ?_
  simp only [show (32#64 : BitVec 64).toNat = 32 from rfl] at hss0_bnd ⊢
  set pa4 := pa3 - mallocPhysCost 32
  set sa4 := sa3 - mallocSlotsCost 32
  prog_steps_block
  prog_branch_fast
  -- Dispatch `B14..B16/B74 -> B17` via framed `ek_ct2_b14_ok`
  rw [← hF_s2]; clear hF_s2 F_s2
  refine Entails.trans (by sep_perm)
    (ek_ct2_b14_ok deps outPtr decBuf ct1Buf ct2Buf ss0Buf ep authSelf ct1Self ct2 mac ss0 ct1Cap ab tailPost pa4 sa4
      (F_const ∗ ptsToUninit selfPtr 0x1f8 ∗
       ptsToUninit decBuf decCap ∗ m.Block decBuf decCap ∗
       ptsToU64 (ab 0 + 24#64) .full dkBuf ∗
       ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 decCap) ∗
       ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 dkCap) ∗
       ptsTo dkBuf .full dkSelf ∗ ptsToUninit (dkBuf + BitVec.ofNat 64 dkSelf.length) (dkCap - dkSelf.length) ∗ m.Block dkBuf dkCap ∗
       ptsTo ct2Buf .full ct2 ∗ m.Block ct2Buf 128 ∗
       m.Block ss0Buf 32)
      hab_bnd hab0_al8 hscka_ro_bnd hsalt_ro_bnd hroot_max
      hct1_len hct2_len hss0_len hss0_bnd hct1_le hct1_63 hct1_ne hct1_bnd
      (by omega) (by omega)
      fun rkCap' mkCap' infoCap ct1Cap' rkBuf' mkBuf' infoBuf sckaBuf ct1Buf' pa8 sa8
          hrk_le' hrk_63' hrk_ne' hrk_bnd' hmk_le' hmk_63' hmk_ne' hmk_bnd'
          hinfo_le hinfo_63 hinfo_ne hscka_ne hcap_ge hcap_63 hbuf'_ne hbuf'_bnd hpa8 hsa8 => by
        let info := sckaKeyInfoPrefix ++ u64ToBeBytes ep
        let scka := hkdfToSliceUnchecked F (List.replicate 32 0#8) ss0 info 32
        let auth' := authSelf.update F ep scka
        have hinfo_len : info.length = 41 := by simp [info, u64ToBeBytes]; decide
        have hscka_len32 : scka.length = 32 := hkdfToSliceUnchecked_length F _ _ _ 32
        obtain ⟨hrk_len', hmk_len'⟩ := authUpdate_lengths F authSelf ep scka
        change auth'.rootKey.length = 32 at hrk_len'
        change auth'.macKey.length = 32 at hmk_len'
        rw [bvBswap64_eq_rev64, ← hF_const]
        exact Entails.trans (by sep_perm)
          (ek_ct2_b17_ok deps outPtr selfPtr chunkPtr dqChunk
            ⟨⟨ep, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ ep chunk pa sa ab tailPost
            dec1 auth' rkCap' mkCap' decCap dkCap ct1Cap' infoCap
            rkBuf' mkBuf' decBuf dkBuf ct1Buf' ct2Buf macBuf ss0Buf infoBuf sckaBuf
            scka ss0 info dkSelf ct1Self decoded ct2 mac hab_bnd hab0_al8 hout_bnd hctl_ro_bnd
            hdec_ge128 hct2_eq hmac_eq hct2_len hmac_le32
            (by simpa only [← hct2_eq, ← hmac_eq] using wit.herr)
            (by simpa only [← hct2_eq, ← hmac_eq] using wit.hok)
            hrk_len' hmk_len' hrk_le' hrk_63' hrk_ne' hrk_bnd'
            hmk_le' hmk_63' hmk_ne' hmk_bnd' hdec_nz hdec_63 hdec_ne
            hdk_len hdk_le hdk_63 hdk_ne hct1_len hcap_ge hcap_63 hbuf'_ne hbuf'_bnd
            hinfo_len hinfo_le hinfo_63 hinfo_ne hscka_len32 hscka_ne hss0_len hss0_ne
            hct2_ne hmac_ok
            (ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
             ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8))
            htp pa8 sa8 (by omega) (by omega)))

/-! ## 6. Main Theorem (`ek_sent_ct1_recv_recv_ct2_chunk_ok`) -/

private theorem ptsTo_96_split (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 96) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE bs 64)) ∗
       ptsTo (p + 80#64) .full (leBytes128 (word128OfBytesLE bs 80))) := by
  have he0 := AtomSep.Pure.leBytes128_word128OfBytesLE_eq_readSlice (bs := bs) (off := 0) (by omega)
  have he1 := AtomSep.Pure.leBytes128_word128OfBytesLE_eq_readSlice (bs := bs) (off := 16) (by omega)
  have he2 := AtomSep.Pure.leBytes128_word128OfBytesLE_eq_readSlice (bs := bs) (off := 32) (by omega)
  have he3 := AtomSep.Pure.leBytes128_word128OfBytesLE_eq_readSlice (bs := bs) (off := 48) (by omega)
  have he4 := AtomSep.Pure.leBytes128_word128OfBytesLE_eq_readSlice (bs := bs) (off := 64) (by omega)
  have he5 := AtomSep.Pure.leBytes128_word128OfBytesLE_eq_readSlice (bs := bs) (off := 80) (by omega)
  rw [he0, he1, he2, he3, he4, he5]
  have h1 := ptsTo_append (addr := p) (dq := .full) (bs1 := readSlice bs 0 16) (bs2 := bs.drop 16) (by simp [readSlice, h])
  have h2 := ptsTo_append (addr := p + 16#64) (dq := .full) (bs1 := readSlice bs 16 16) (bs2 := bs.drop 32) (by simp [readSlice, h])
  have h3 := ptsTo_append (addr := p + 32#64) (dq := .full) (bs1 := readSlice bs 32 16) (bs2 := bs.drop 48) (by simp [readSlice, h])
  have h4 := ptsTo_append (addr := p + 48#64) (dq := .full) (bs1 := readSlice bs 48 16) (bs2 := bs.drop 64) (by simp [readSlice, h])
  have h5 := ptsTo_append (addr := p + 64#64) (dq := .full) (bs1 := readSlice bs 64 16) (bs2 := readSlice bs 80 16) (by simp [readSlice, h])
  have hj5 : readSlice bs 64 16 ++ readSlice bs 80 16 = bs.drop 64 := by
    apply List.ext_getElem (by simp [readSlice, h])
    intro i hi1 hi2; simp only [readSlice, List.getElem_append, List.length_take, List.length_drop, h]
    split_ifs
    · simp only [List.getElem_take, List.getElem_drop]
    · simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
  have hj4 : readSlice bs 48 16 ++ bs.drop 64 = bs.drop 48 := by
    apply List.ext_getElem (by simp [readSlice, h])
    intro i hi1 hi2; simp only [readSlice, List.getElem_append, List.length_take, List.length_drop, h]
    split_ifs
    · simp only [List.getElem_take, List.getElem_drop]
    · simp only [List.getElem_drop]; congr 1; omega
  have hj3 : readSlice bs 32 16 ++ bs.drop 48 = bs.drop 32 := by
    apply List.ext_getElem (by simp [readSlice, h])
    intro i hi1 hi2; simp only [readSlice, List.getElem_append, List.length_take, List.length_drop, h]
    split_ifs
    · simp only [List.getElem_take, List.getElem_drop]
    · simp only [List.getElem_drop]; congr 1; omega
  have hj2 : readSlice bs 16 16 ++ bs.drop 32 = bs.drop 16 := by
    apply List.ext_getElem (by simp [readSlice, h])
    intro i hi1 hi2; simp only [readSlice, List.getElem_append, List.length_take, List.length_drop, h]
    split_ifs
    · simp only [List.getElem_take, List.getElem_drop]
    · simp only [List.getElem_drop]; congr 1; omega
  have hj1 : readSlice bs 0 16 ++ bs.drop 16 = bs := by
    simp [readSlice, List.take_append_drop]
  rw [hj5] at h5; rw [hj4] at h4; rw [hj3] at h3; rw [hj2] at h2; rw [hj1] at h1
  simp only [readSlice_length (by omega : 0 + 16 ≤ bs.length),
    readSlice_length (by omega : 16 + 16 ≤ bs.length),
    readSlice_length (by omega : 32 + 16 ≤ bs.length),
    readSlice_length (by omega : 48 + 16 ≤ bs.length),
    readSlice_length (by omega : 64 + 16 ≤ bs.length),
    BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]

private theorem ptsTo_96_split_add (base off : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 96) :
    ptsTo (base + off) .full bs =
      (ptsTo (base + off) .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (base + (off + 16#64)) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (base + (off + 32#64)) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (base + (off + 48#64)) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (base + (off + 64#64)) .full (leBytes128 (word128OfBytesLE bs 64)) ∗
       ptsTo (base + (off + 80#64)) .full (leBytes128 (word128OfBytesLE bs 80))) := by
  have h0 := ptsTo_96_split (base + off) h
  simp only [BitVec.add_assoc] at h0; exact h0

private theorem ptsToUninit_96_split_add (base off : BitVec 64) :
    ptsToUninit (base + off) 96 =
      (ptsToUninit (base + off) 16 ∗
       ptsToUninit (base + (off + 16#64)) 16 ∗
       ptsToUninit (base + (off + 32#64)) 16 ∗
       ptsToUninit (base + (off + 48#64)) 16 ∗
       ptsToUninit (base + (off + 64#64)) 16 ∗
       ptsToUninit (base + (off + 80#64)) 16) := by
  have h1 := AtomSep.ptsToUninit_split (base + off) 16 80 (by omega)
  have h2 := AtomSep.ptsToUninit_split (base + (off + 16#64)) 16 64 (by omega)
  have h3 := AtomSep.ptsToUninit_split (base + (off + 32#64)) 16 48 (by omega)
  have h4 := AtomSep.ptsToUninit_split (base + (off + 48#64)) 16 32 (by omega)
  have h5 := AtomSep.ptsToUninit_split (base + (off + 64#64)) 16 16 (by omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]

private theorem memcpy_drop_rv {dst src rv : BitVec 64} {bs : List (BitVec 8)} {F G : SepProp}
    (h : (ptsTo dst .full bs ∗ ptsTo src .full bs ∗ F) ⊢ G) :
    ((ptsTo dst .full bs ∗ ptsTo src .full bs ∗ ⌜rv = dst⌝) ∗ F) ⊢ G := by
  rw [sepConj_assoc, sepConj_assoc]
  exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_elim_left fun _ => Entails.rfl))) h

private theorem ek_ct2_b6_none_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (epoch : Epoch) (authSelf : Authenticator) (dkSelf ct1Self : List (BitVec 8))
    (receivingCt2 dec1 : PolyDecoder) (chunk : Chunk)
    (pa2 sa2 : Nat)
    (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp)
    (optTail : List (BitVec 8)) (R : SepProp)
    (hab_bnd : (ab 0).toNat + 2400 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hoptTail : optTail.length = 16)
    (hd_wf1 : DecoderRecvWf dec1)
    (hres_still :
      ((⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ :
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F)).recv_ct2_chunk K epoch chunk) =
        .ok (.stillReceiving ⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, dec1⟩))
    (htp_still :
      (EkSentCt1RecvCt2ResOwn m.Block outPtr .full
        ((⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ :
          CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F)).recv_ct2_chunk K epoch chunk) ∗
       ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
       m.Heap pa2 sa2 ∗ R) ⊢ tailPost []) :
    (ptsToUninit outPtr 0x1f8 ∗
     AuthenticatorOwn m.Block selfPtr .full authSelf ∗
     SpqrByteVecOwn m.Block (selfPtr + 0x30#64) .full dkSelf ∗
     SpqrByteVecOwn m.Block (selfPtr + 0x48#64) .full ct1Self ∗
     ptsToU64 (selfPtr + 0x60#64) .full epoch ∗
     ptsToUninit (selfPtr + 0x68#64) 400 ∗
     ChunkOwn chunkPtr dqChunk chunk ∗
     ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 32 ∗
     ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
     PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1 ∗
     ptsToU64 (ab 0 + 472#64) .full (BitVec.ofNat 64 (2 ^ 64 - 1)) ∗
     ptsTo (ab 0 + 480#64) .full optTail ∗
     ptsToUninit (ab 0 + 496#64) 1904 ∗
     m.Heap pa2 sa2 ∗ R) ⊢
      (ct2Ctx deps ab tailPost).wpBlk 6 [v64 selfPtr, v64 outPtr] := by
  prog_enter; dsimp only [ct2Ctx]; prog_steps_block
  refine Entails.trans
    (by sep_perm : _ ⊢
      (ptsToU64 (ab 0 + 472#64) .full (BitVec.ofNat 64 (2 ^ 64 - 1)) ∗
       ptsTo (ab 0 + 480#64) .full optTail) ∗ _) ?_
  refine ct2_bupd_left_of
    (ProofLib.Arm64.V5.instElimBupdArm64WpOpsProgCall _ _ _ _ _ _ _ _ _ _ _).elim_bupd
    (ct2_bupd_pair (ptsToU64_reclaim_8 _ _) (ptsTo_reclaim_len _ _ 16 hoptTail)) ?_
  have h472_j : (ptsToUninit (ab 0 + 472#64) 8 ∗ ptsToUninit (ab 0 + 480#64) 16 ∗
      ptsToUninit (ab 0 + 496#64) 1904) = ptsToUninit (ab 0 + 472#64) 1928 := by
    have h1 := join_uninit_2 (ab 0 + 472#64) 8 16
    have h2 := join_uninit_2 (ab 0 + 472#64) 24 1904
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2; rw [← sepConj_assoc, h1, h2]
  have h472_sp : ptsToUninit (ab 0 + 472#64) 1928 =
      (ptsToUninit (ab 0 + 472#64) 168 ∗ ptsToUninit (ab 0 + 640#64) 96 ∗
       ptsToUninit (ab 0 + 736#64) 8 ∗ ptsToUninit (ab 0 + 744#64) 400 ∗
       ptsToUninit (ab 0 + 1144#64) 1256) := by
    have h1 := AtomSep.ptsToUninit_split (ab 0 + 472#64) 168 1760 (by omega)
    have h2 := AtomSep.ptsToUninit_split (ab 0 + 640#64) 96 1664 (by omega)
    have h3 := AtomSep.ptsToUninit_split (ab 0 + 736#64) 8 1656 (by omega)
    have h4 := AtomSep.ptsToUninit_split (ab 0 + 744#64) 400 1256 (by omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4; rw [h1, h2, h3, h4]
  refine Entails.trans
    (by sep_perm : _ ⊢
      (ptsToUninit (ab 0 + 472#64) 8 ∗ ptsToUninit (ab 0 + 480#64) 16 ∗
       ptsToUninit (ab 0 + 496#64) 1904) ∗ _) ?_
  rw [h472_j, h472_sp]
  refine Entails.trans (by sep_perm : _ ⊢ PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (relocatable_polyDecoderOwn m.Block dec1 (ab 0 + 72#64)
    (add_ofNat_bound (ptr := ab 0) (n1 := 72) (n2 := 400) (by omega)))) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun dec1Bs => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun Hdec1 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hdec1_len, hdec1_rec⟩ => ?_
  have hrel_uc := relocatable_auth_dk_ct1 m.Block
    (⟨epoch, authSelf, dkSelf, ct1Self⟩ :
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSentCt1Received (spqrAuthApi F))
    selfPtr (by omega)
  dsimp only at hrel_uc
  refine Entails.trans
    (by sep_perm : _ ⊢
      (AuthenticatorOwn m.Block selfPtr .full authSelf ∗
       SpqrByteVecOwn m.Block (selfPtr + 0x30#64) .full dkSelf ∗
       SpqrByteVecOwn m.Block (selfPtr + 0x48#64) .full ct1Self) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hrel_uc) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun uc96 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun Huc => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨huc96_len, huc96_rec⟩ => ?_
  refine Entails.trans
    (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 744#64) (400#64).toNat ∗ ptsTo (ab 0 + 72#64) .full dec1Bs) ∗ _) ?_
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl (ext_memcpy deps dec1Bs)
    (xs := [ab 0 + 744#64, ab 0 + 72#64, 400#64]) (by simp [ProofLib.V4.envGetList]) rfl
    (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by simp [hdec1_len],
       add_ofNat_bound (ptr := ab 0) (n1 := 744) (n2 := 400) (by omega),
       add_ofNat_bound (ptr := ab 0) (n1 := 72) (n2 := 400) (by omega)⟩ Entails.rfl)) ?_
  intro _rvMc1
  dsimp only
  refine memcpy_drop_rv ?_
  have huc_src6 := ptsTo_96_split selfPtr huc96_len
  have huc_dst6 := ptsToUninit_96_split_add (ab 0) 640#64
  simp only [BitVec.reduceAdd] at huc_dst6
  conv_lhs => rw [huc_src6, huc_dst6]
  prog_steps_block
  set still504 := uc96 ++ leBytes64 epoch ++ dec1Bs
  have h504_len : still504.length = 504 := by simp [still504, huc96_len, hdec1_len]
  have huc_dst_j := ptsTo_96_split_add (ab 0) 640#64 huc96_len
  simp only [BitVec.reduceAdd] at huc_dst_j
  have h504_j :
      (ptsTo (ab 0 + 640#64) .full uc96 ∗ ptsToU64 (ab 0 + 736#64) .full epoch ∗
       ptsTo (ab 0 + 744#64) .full dec1Bs) = ptsTo (ab 0 + 640#64) .full still504 := by
    dsimp only [still504]; rw [List.append_assoc]
    have h1 := ptsTo_append (addr := ab 0 + 640#64) (dq := .full)
      (bs1 := uc96) (bs2 := leBytes64 epoch ++ dec1Bs) (by simp [huc96_len, hdec1_len])
    have h2 := ptsTo_append (addr := (ab 0 + 640#64) + 96#64) (dq := .full)
      (bs1 := leBytes64 epoch) (bs2 := dec1Bs) (by simp [hdec1_len])
    rw [huc96_len] at h1; rw [AtomSep.Pure.leBytes64_length] at h2
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2; rw [h1, h2]; rfl
  refine Entails.trans
    (by sep_perm : _ ⊢
      (ptsTo (ab 0 + 640#64) .full (leBytes128 (word128OfBytesLE uc96 0)) ∗
       ptsTo (ab 0 + 656#64) .full (leBytes128 (word128OfBytesLE uc96 16)) ∗
       ptsTo (ab 0 + 672#64) .full (leBytes128 (word128OfBytesLE uc96 32)) ∗
       ptsTo (ab 0 + 688#64) .full (leBytes128 (word128OfBytesLE uc96 48)) ∗
       ptsTo (ab 0 + 704#64) .full (leBytes128 (word128OfBytesLE uc96 64)) ∗
       ptsTo (ab 0 + 720#64) .full (leBytes128 (word128OfBytesLE uc96 80))) ∗
      (ptsTo selfPtr .full (leBytes128 (word128OfBytesLE uc96 0)) ∗
       ptsTo (selfPtr + 16#64) .full (leBytes128 (word128OfBytesLE uc96 16)) ∗
       ptsTo (selfPtr + 32#64) .full (leBytes128 (word128OfBytesLE uc96 32)) ∗
       ptsTo (selfPtr + 48#64) .full (leBytes128 (word128OfBytesLE uc96 48)) ∗
       ptsTo (selfPtr + 64#64) .full (leBytes128 (word128OfBytesLE uc96 64)) ∗
       ptsTo (selfPtr + 80#64) .full (leBytes128 (word128OfBytesLE uc96 80))) ∗ _) ?_
  rw [← huc_dst_j, ← huc_src6]
  refine Entails.trans
    (by sep_perm : _ ⊢
      (ptsTo (ab 0 + 640#64) .full uc96 ∗ ptsToU64 (ab 0 + 736#64) .full epoch ∗
       ptsTo (ab 0 + 744#64) .full dec1Bs) ∗ _) ?_
  rw [h504_j]
  refine Entails.trans
    (by sep_perm : _ ⊢ (ptsToUninit outPtr (0x1f8#64).toNat ∗ ptsTo (ab 0 + 640#64) .full still504) ∗ _) ?_
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl (ext_memcpy deps still504)
    (xs := [outPtr, ab 0 + 640#64, 0x1f8#64]) (by simp [ProofLib.V4.envGetList]) rfl
    (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by simp [h504_len], hout_bnd, add_ofNat_bound (ptr := ab 0) (n1 := 640) (n2 := 504) (by omega)⟩ Entails.rfl)) ?_
  intro _rvMc2
  dsimp only
  refine memcpy_drop_rv ?_
  dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm]
  prog_enter; dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm]
  have hout_sp :
      ptsTo outPtr .full still504 =
        (ptsTo outPtr .full uc96 ∗ ptsToU64 (outPtr + 0x60#64) .full epoch ∗
         ptsTo (outPtr + 0x68#64) .full dec1Bs) := by
    dsimp only [still504]; rw [List.append_assoc]
    have h1 := ptsTo_append (addr := outPtr) (dq := .full)
      (bs1 := uc96) (bs2 := leBytes64 epoch ++ dec1Bs) (by simp [huc96_len, hdec1_len])
    have h2 := ptsTo_append (addr := outPtr + 96#64) (dq := .full)
      (bs1 := leBytes64 epoch) (bs2 := dec1Bs) (by simp [hdec1_len])
    rw [huc96_len] at h1; rw [AtomSep.Pure.leBytes64_length] at h2
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2; rw [h1, h2]; rfl
  conv_lhs => rw [hout_sp]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo selfPtr .full uc96 ∗ ptsToU64 (selfPtr + 0x60#64) .full epoch ∗
     ptsTo (ab 0 + 72#64) .full dec1Bs ∗ ptsTo (ab 0 + 640#64) .full still504) ∗ _) ?_
  refine ct2_bupd_left
    (ct2_bupd_pair (ptsTo_reclaim_len _ _ 96 huc96_len)
    (ct2_bupd_pair (ptsToU64_reclaim_8 _ _)
    (ct2_bupd_pair (ptsTo_reclaim_len _ _ 400 hdec1_len) (ptsTo_reclaim_len _ _ 504 h504_len)))) ?_
  have hself_j : (ptsToUninit selfPtr 96 ∗ ptsToUninit (selfPtr + 0x60#64) 8 ∗
      ptsToUninit (selfPtr + 0x68#64) 400) = ptsToUninit selfPtr 0x1f8 := by
    have h1 := join_uninit_2 selfPtr 96 8
    have h2 := join_uninit_2 selfPtr 104 400
    rw [← sepConj_assoc, h1, h2]
  have hab_all : (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 32 ∗
      ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
      ptsToUninit (ab 0 + 72#64) 400 ∗ ptsToUninit (ab 0 + 472#64) 168 ∗
      ptsToUninit (ab 0 + 640#64) 504 ∗ ptsToUninit (ab 0 + 1144#64) 1256) =
      ptsToUninit (ab 0) 2400 := by
    have h1 := join_uninit_2 (ab 0) 8 8
    have h2 := join_uninit_2 (ab 0) 16 32
    have h3 := join_uninit_2 (ab 0) 48 8
    have h4 := join_uninit_2 (ab 0) 56 8
    have h5 := join_uninit_2 (ab 0) 64 8
    have h6 := join_uninit_2 (ab 0) 72 400
    have h7 := join_uninit_2 (ab 0) 472 168
    have h8 := join_uninit_2 (ab 0) 640 504
    have h9 := join_uninit_2 (ab 0) 1144 1256
    rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc,
        ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc,
        h1, h2, h3, h4, h5, h6, h7, h8, h9]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToUninit selfPtr 96 ∗ ptsToUninit (selfPtr + 0x60#64) 8 ∗ ptsToUninit (selfPtr + 0x68#64) 400) ∗
    (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 32 ∗
     ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
     ptsToUninit (ab 0 + 72#64) 400 ∗ ptsToUninit (ab 0 + 472#64) 168 ∗
     ptsToUninit (ab 0 + 640#64) 504 ∗ ptsToUninit (ab 0 + 1144#64) 1256) ∗ _) ?_
  rw [hself_j, hab_all]
  refine Entails.trans (by sep_perm : _ ⊢ (ptsTo outPtr .full uc96 ∗ Huc) ∗
    (ptsTo (outPtr + 0x68#64) .full dec1Bs ∗ Hdec1) ∗ _) ?_
  refine Entails.trans (sepConj_mono (huc96_rec outPtr (by omega))
    (sepConj_mono_left _ (hdec1_rec (outPtr + 0x68#64)
      (add_ofNat_bound (ptr := outPtr) (n1 := 0x68) (n2 := 0x190) (by omega))))) ?_
  have hstill_pack :
      (AuthenticatorOwn m.Block outPtr .full authSelf ∗
       SpqrByteVecOwn m.Block (outPtr + 0x30#64) .full dkSelf ∗
       SpqrByteVecOwn m.Block (outPtr + 0x48#64) .full ct1Self ∗
       ptsToU64 (outPtr + 0x60#64) .full epoch ∗
       PolyDecoderOwn m.Block (outPtr + 0x68#64) .full dec1) ⊢
      EkSentCt1RecvCt2ResOwn m.Block outPtr .full
        ((⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ :
          CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F)).recv_ct2_chunk K epoch chunk) := by
    rw [hres_still]
    unfold EkSentCt1RecvCt2ResOwn ChunkedEkSentCt1ReceivedOwn UnchunkedEkSentCt1ReceivedOwn
    dsimp only [spqrPolyApi, spqrAuthApi]
    apply pure_sepConj_intro_left hd_wf1
    apply pure_sepConj_intro_left hout_bnd
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left (by omega) Entails.rfl))
    sep_perm
  refine Entails.trans (by sep_perm : _ ⊢
    (AuthenticatorOwn m.Block outPtr .full authSelf ∗
     SpqrByteVecOwn m.Block (outPtr + 0x30#64) .full dkSelf ∗
     SpqrByteVecOwn m.Block (outPtr + 0x48#64) .full ct1Self ∗
     ptsToU64 (outPtr + 0x60#64) .full epoch ∗
     PolyDecoderOwn m.Block (outPtr + 0x68#64) .full dec1) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hstill_pack) ?_
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  have hS : ∀ P Q : SepProp, ProofLib.Arm64.V4.arm64V4Arch.logic.sepConj P Q = (P ∗ Q) := fun _ _ => rfl
  have hP : ∀ p : Prop, ProofLib.Arm64.V4.arm64V4Arch.logic.pure p = ⌜p⌝ := fun _ => rfl
  have hU : ∀ a n, ProofLib.Arm64.V4.arm64V4Arch.logic.ptsToUninit a n = ptsToUninit a n := fun _ _ => rfl
  have hEmp : ProofLib.Arm64.V4.arm64V4Arch.logic.emp = emp := rfl
  rw [show spqrRecvCt2Chunk_l2.allocas = [{ size := 2400, align := 16 }] from rfl,
      ProofLib.Core.V5.midAllocaRes_singleton, hS, hS, hP, hU, hEmp]
  refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left hab_bnd (by rw [sepConj_emp]; exact Entails.rfl)) htp_still)
  sep_perm

/-- Framed `| some decoded =>` tail (`B2..B3..B7..B23/B8..B9 -> B10`):
    hides all 14 untouched outer conjuncts behind `F_some`. -/
private theorem ek_ct2_b2_some_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr : BitVec 64) (epoch : Epoch)
    (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp)
    (decCap : Nat) (decBuf : BitVec 64) (p3 : Val)
    (decoded ct2 mac : List (BitVec 8))
    (pa2 sa2 : Nat) (F_some : SepProp)
    (hdec_ge128 : 128 ≤ decoded.length)
    (hct2_eq : ct2 = decoded.take 128) (hmac_eq : mac = decoded.drop 128)
    (hct2_len : ct2.length = 128) (hmac_le32 : mac.length ≤ 32)
    (hdec_le : decoded.length ≤ decCap) (_hdec_63 : decCap < 2 ^ 63)
    (_hdec_nz : decCap ≠ 0) (_hdec_ne : decBuf ≠ 0#64) (hdec_bnd : decBuf.toNat + decCap ≤ 2 ^ 64)
    (hpa2_need : maxUpTo mallocPhysCost 32 + mallocPhysCost 128 ≤ pa2)
    (hsa2_need : maxUpTo mallocSlotsCost 32 + mallocSlotsCost 128 ≤ sa2)
    (hB10 : ∀ (macBuf ct2Buf : BitVec 64) (pa3 sa3 : Nat),
      (mac.length ≠ 0 → macBuf ≠ 0#64) →
      ct2Buf ≠ 0#64 → ct2Buf.toNat + 128 ≤ 2 ^ 64 →
      pa2 - (maxUpTo mallocPhysCost 32 + mallocPhysCost 128) ≤ pa3 →
      sa2 - (maxUpTo mallocSlotsCost 32 + mallocSlotsCost 128) ≤ sa3 →
      (F_some ∗
       ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 decoded.length) ∗
       ptsToU64 (ab 0 + 48#64) .full macBuf ∗
       ptsToUninit (ab 0 + 56#64) 16 ∗
       ptsToUninit (ab 0 + 472#64) 1928 ∗
       ptsTo decBuf .full decoded ∗
       ptsToUninit (decBuf + BitVec.ofNat 64 decoded.length) (decCap - decoded.length) ∗
       m.Block decBuf decCap ∗
       ptsToUninit ct2Buf 128 ∗ m.Block ct2Buf 128 ∗
       (if mac.length = 0 then emp else ptsTo macBuf .full mac ∗ m.Block macBuf mac.length) ∗
       m.Heap pa3 sa3) ⊢
        (ct2Ctx deps ab tailPost).wpBlk 10
          [v64 ct2Buf, v64 selfPtr, v64 (ab 0 + 2400#64), v64 outPtr, v64 decBuf, v64 epoch,
           v64 (BitVec.ofNat 64 mac.length), v64 (BitVec.ofNat 64 decCap)]) :
    (F_some ∗
     ptsToU64 (ab 0 + 472#64) .full (BitVec.ofNat 64 decCap) ∗
     ptsToU64 (ab 0 + 480#64) .full decBuf ∗
     ptsToU64 (ab 0 + 488#64) .full (BitVec.ofNat 64 decoded.length) ∗
     ptsTo decBuf .full decoded ∗
     ptsToUninit (decBuf + BitVec.ofNat 64 decoded.length) (decCap - decoded.length) ∗
     m.Block decBuf decCap ∗
     ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
     ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
     ptsToUninit (ab 0 + 496#64) 1904 ∗ m.Heap pa2 sa2) ⊢
      (ct2Ctx deps ab tailPost).wpBlk 2
        [v64 selfPtr, v64 (ab 0 + 2400#64), v64 outPtr, p3, v64 epoch, v64 (BitVec.ofNat 64 decCap)] := by
  have hmac_len : mac.length = decoded.length - 128 := by rw [hmac_eq]; simp
  have hdec_le160 : decoded.length ≤ 160 := by omega
  -- `B2`: 2× `Op.undef`, load `ab+488` (`decoded.length`), check `ult(decoded.length, 128)` (false) -> `B3`
  prog_enter; dsimp only [ct2Ctx]
  refine ProofLib.V4.Tactics.wpOps_undef_erased
    (A := ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased ekCt2Prog (ekCt2Ext deps)
      { tlsBase := 0#64 } (fun o _ => onExit o)) (fun _ _ => ?_)
  refine ProofLib.V4.Tactics.wpOps_undef_erased
    (A := ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased ekCt2Prog (ekCt2Ext deps)
      { tlsBase := 0#64 } (fun o _ => onExit o)) (fun _ _ => ?_)
  prog_steps_block
  have hnot_ult128 : ¬ (BitVec.ofNat 64 decoded.length < 128#64) := by
    simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : decoded.length < 2 ^ 64)]; omega
  prog_branch_fast
  -- `B3`: check `slt(decoded.length - 128, 0)` (false) -> `B7`
  have hsub128 : BitVec.ofNat 64 decoded.length - 128#64 = BitVec.ofNat 64 mac.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le] <;> simp [BitVec.le_def, BitVec.toNat_ofNat] <;> omega
  have hnot_slt0 : ¬ (BitVec.slt (BitVec.ofNat 64 decoded.length - 128#64) 0#64 = true) := by
    rw [hsub128]
    have htoInt : (BitVec.ofNat 64 mac.length).toInt = (mac.length : Int) := by
      rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [BitVec.slt, htoInt, BitVec.toInt_zero, decide_eq_true_eq]
    omega
  prog_enter; prog_steps_block
  prog_branch_fast
  -- `B7`: load `ab+480` (`decBuf`), store `ab+8 := decoded.length`, branch `mac.length == 0` -> `B23` | `B8`
  prog_enter; prog_steps_block
  conv_lhs => simp only [ptsTo_encodeLE64]
  rw [hsub128]
  have h472_join : (ptsToUninit (ab 0 + 472#64) 8 ∗ ptsToUninit (ab 0 + 480#64) 8 ∗
      ptsToUninit (ab 0 + 488#64) 8 ∗ ptsToUninit (ab 0 + 496#64) 1904) =
      ptsToUninit (ab 0 + 472#64) 1928 := by
    have h1 := join_uninit_2 (ab 0 + 472#64) 8 8
    have h2 := join_uninit_2 (ab 0 + 472#64) 16 8
    have h3 := join_uninit_2 (ab 0 + 472#64) 24 1904
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3
    rw [← sepConj_assoc, ← sepConj_assoc, h1, h2, h3]
  have h56_j : (ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8) =
      ptsToUninit (ab 0 + 56#64) 16 := by
    have h1 := join_uninit_2 (ab 0 + 56#64) 8 8
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1; exact h1
  by_cases hmac0 : mac.length = 0
  · have hbv0 : BitVec.ofNat 64 mac.length = 0#64 := by rw [hmac0]
    prog_branch_fast
    -- `B23`: 2× `Op.undef`, `ab+48 := 1#64`, `shim`, `alloc(128, 1)` -> `ct2Buf`, `condBr (ct2Buf != 0)` (true) -> `B10`
    prog_enter
    refine ProofLib.V4.Tactics.wpOps_undef_erased
      (A := ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased ekCt2Prog (ekCt2Ext deps)
        { tlsBase := 0#64 } (fun o _ => onExit o)) (fun _ _ => ?_)
    refine ProofLib.V4.Tactics.wpOps_undef_erased
      (A := ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased ekCt2Prog (ekCt2Ext deps)
        { tlsBase := 0#64 } (fun o _ => onExit o)) (fun _ _ => ?_)
    prog_steps_block
    conv_lhs => simp only [ptsTo_encodeLE64]
    refine Entails.trans
      (by sep_perm : _ ⊢
        (ptsToU64 (ab 0 + 472#64) .full (BitVec.ofNat 64 decCap) ∗
         ptsToU64 (ab 0 + 480#64) .full decBuf ∗
         ptsToU64 (ab 0 + 488#64) .full (BitVec.ofNat 64 decoded.length)) ∗ _) ?_
    refine ct2_bupd_left_of
      (ProofLib.Arm64.V5.instElimBupdArm64WpOpsProgCall _ _ _ _ _ _ _ _ _ _ _).elim_bupd
      (ct2_bupd_pair (ptsToU64_reclaim_8 _ _)
      (ct2_bupd_pair (ptsToU64_reclaim_8 _ _) (ptsToU64_reclaim_8 _ _))) ?_
    refine Entails.trans
      (by sep_perm : _ ⊢
        (ptsToUninit (ab 0 + 472#64) 8 ∗ ptsToUninit (ab 0 + 480#64) 8 ∗
         ptsToUninit (ab 0 + 488#64) 8 ∗ ptsToUninit (ab 0 + 496#64) 1904) ∗
        (ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8) ∗ _) ?_
    rw [h472_join, h56_j]
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl (ext_shim deps)
      (xs := []) rfl rfl (by rw [emp_sepConj]; exact Entails.rfl) ?_
    rw [emp_sepConj]
    prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢ m.Heap pa2 sa2 ∗ _) ?_
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl (ext_alloc deps pa2 sa2)
      (xs := [128#64, 1#64]) (by simp [ProofLib.V4.envGetList]) rfl
      (sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨by decide, by decide, by decide, by decide,
         by simp only [show (128#64 : BitVec 64).toNat = 128 from rfl]; omega,
         by simp only [show (128#64 : BitVec 64).toNat = 128 from rfl]; omega⟩ Entails.rfl)) ?_
    intro ct2Buf
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hct2_ne, _, _, hct2_bnd⟩ => ?_
    simp only [show (128#64 : BitVec 64).toNat = 128 from rfl] at hct2_bnd ⊢
    prog_steps_block
    prog_branch_fast
    refine Entails.trans ?_
      (hB10 1#64 ct2Buf (pa2 - mallocPhysCost 128) (sa2 - mallocSlotsCost 128)
        (fun h => absurd hmac0 h) hct2_ne hct2_bnd (by omega) (by omega))
    simp only [hmac0, ↓reduceIte, emp_sepConj]
    sep_perm
  · have hbv_ne0 : BitVec.ofNat 64 mac.length ≠ 0#64 := fun h =>
      hmac0 (cap_eq_zero_of_bv (by omega) h)
    prog_branch_fast
    -- `B8`: `shim`, `alloc(mac.length, 1)` -> `macBuf`, `condBr (macBuf == 0)` (false) -> `B9`
    prog_enter
    refine Entails.trans
      (by sep_perm : _ ⊢
        (ptsToU64 (ab 0 + 472#64) .full (BitVec.ofNat 64 decCap) ∗
         ptsToU64 (ab 0 + 480#64) .full decBuf ∗
         ptsToU64 (ab 0 + 488#64) .full (BitVec.ofNat 64 decoded.length)) ∗ _) ?_
    refine ct2_bupd_left_of
      (ProofLib.Arm64.V5.instElimBupdArm64WpOpsProgCall _ _ _ _ _ _ _ _ _ _ _).elim_bupd
      (ct2_bupd_pair (ptsToU64_reclaim_8 _ _)
      (ct2_bupd_pair (ptsToU64_reclaim_8 _ _) (ptsToU64_reclaim_8 _ _))) ?_
    refine Entails.trans
      (by sep_perm : _ ⊢
        (ptsToUninit (ab 0 + 472#64) 8 ∗ ptsToUninit (ab 0 + 480#64) 8 ∗
         ptsToUninit (ab 0 + 488#64) 8 ∗ ptsToUninit (ab 0 + 496#64) 1904) ∗
        (ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8) ∗ _) ?_
    rw [h472_join, h56_j]
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl (ext_shim deps)
      (xs := []) rfl rfl (by rw [emp_sepConj]; exact Entails.rfl) ?_
    rw [emp_sepConj]
    prog_steps_block
    have hml_nat : (BitVec.ofNat 64 mac.length).toNat = mac.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hmp := le_maxUpTo mallocPhysCost hmac_le32
    have hms := le_maxUpTo mallocSlotsCost hmac_le32
    refine Entails.trans (by sep_perm : _ ⊢ m.Heap pa2 sa2 ∗ _) ?_
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl (ext_alloc deps pa2 sa2)
      (xs := [BitVec.ofNat 64 mac.length, 1#64]) (by simp [ProofLib.V4.envGetList]) rfl
      (sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨by rw [hml_nat]; omega, by rw [hml_nat]; dsimp only [MAX_MALLOC_REQ]; omega,
         by decide, by simp only [hml_nat, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega,
         by rw [hml_nat]; omega,
         by rw [hml_nat]; omega⟩ Entails.rfl)) ?_
    intro macBuf
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hmac_ne, _, _, hmac_bnd⟩ => ?_
    simp only [hml_nat] at hmac_bnd ⊢
    set pa2b := pa2 - mallocPhysCost mac.length
    set sa2b := sa2 - mallocSlotsCost mac.length
    prog_steps_block
    prog_branch_fast
    -- `B9`: 1× `Op.undef`, `ab+48 := macBuf`, `memcpy(macBuf, decBuf+128, mac.length)`, `shim`, `alloc(128, 1)` -> `ct2Buf` -> `B10`
    prog_enter
    refine ProofLib.V4.Tactics.wpOps_undef_erased
      (A := ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased ekCt2Prog (ekCt2Ext deps)
        { tlsBase := 0#64 } (fun o _ => onExit o)) (fun _ _ => ?_)
    prog_steps_block
    conv_lhs => simp only [ptsTo_encodeLE64]
    have hdec_sp : ptsTo decBuf .full decoded =
        (ptsTo decBuf .full ct2 ∗ ptsTo (decBuf + 128#64) .full mac) := by
      have h := ptsTo_append (addr := decBuf) (dq := .full) (bs1 := ct2) (bs2 := mac) (by rw [hct2_len]; omega)
      rw [show ct2 ++ mac = decoded by rw [hct2_eq, hmac_eq, List.take_append_drop], hct2_len] at h; exact h
    conv_lhs => rw [hdec_sp]
    refine Entails.trans
      (by rw [hml_nat]; sep_perm : _ ⊢
        (ptsToUninit macBuf (BitVec.ofNat 64 mac.length).toNat ∗ ptsTo (decBuf + 128#64) .full mac) ∗ _) ?_
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl (ext_memcpy deps mac)
      (xs := [macBuf, decBuf + 128#64, BitVec.ofNat 64 mac.length]) (by simp [ProofLib.V4.envGetList]) rfl
      (sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨by rw [hml_nat], by rw [hml_nat]; exact hmac_bnd,
         by rw [hml_nat]; exact add_ofNat_bound (ptr := decBuf) (n1 := 128) (n2 := mac.length) (by omega)⟩ Entails.rfl)) ?_
    intro _rvMcM
    dsimp only
    refine memcpy_drop_rv ?_
    refine Entails.trans
      (by sep_perm : _ ⊢ (ptsTo decBuf .full ct2 ∗ ptsTo (decBuf + 128#64) .full mac) ∗ _) ?_
    rw [← hdec_sp]
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl (ext_shim deps)
      (xs := []) rfl rfl (by rw [emp_sepConj]; exact Entails.rfl) ?_
    rw [emp_sepConj]
    prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢ m.Heap pa2b sa2b ∗ _) ?_
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl (ext_alloc deps pa2b sa2b)
      (xs := [128#64, 1#64]) (by simp [ProofLib.V4.envGetList]) rfl
      (sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨by decide, by decide, by decide, by decide,
         by simp only [show (128#64 : BitVec 64).toNat = 128 from rfl]; omega,
         by simp only [show (128#64 : BitVec 64).toNat = 128 from rfl]; omega⟩ Entails.rfl)) ?_
    intro ct2Buf
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hct2_ne, _, _, hct2_bnd⟩ => ?_
    simp only [show (128#64 : BitVec 64).toNat = 128 from rfl] at hct2_bnd ⊢
    prog_steps_block
    prog_branch_fast
    refine Entails.trans ?_
      (hB10 macBuf ct2Buf (pa2b - mallocPhysCost 128) (sa2b - mallocSlotsCost 128)
        (fun _ => hmac_ne) hct2_ne hct2_bnd (by omega) (by omega))
    simp only [hmac0, ↓reduceIte]
    sep_perm

private theorem ct2_unpack_self {F : ShaCompress}
    (Block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (epoch : Epoch) (authSelf : Authenticator) (dkSelf ct1Self : List (BitVec 8))
    (receivingCt2 : PolyDecoder) :
    ChunkedEkSentCt1ReceivedOwn Block selfPtr .full
      (⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ :
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F)) ⊢
      (AuthenticatorOwn Block selfPtr .full authSelf ∗
       SpqrByteVecOwn Block (selfPtr + 0x30#64) .full dkSelf ∗
       SpqrByteVecOwn Block (selfPtr + 0x48#64) .full ct1Self ∗
       ptsToU64 (selfPtr + 0x60#64) .full epoch ∗
       PolyDecoderOwn Block (selfPtr + 0x68#64) .full receivingCt2) := by
  unfold ChunkedEkSentCt1ReceivedOwn UnchunkedEkSentCt1ReceivedOwn
  dsimp only [spqrPolyApi, spqrAuthApi]
  apply pure_sepConj_elim_left; intro _
  rw [sepConj_assoc]
  apply pure_sepConj_elim_left; intro _
  sep_perm

private theorem ct2_ab_sp0 (base : BitVec 64) :
    ptsToUninit base 2400 =
      (ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8 ∗ ptsToUninit (base + 16#64) 32 ∗
       ptsToUninit (base + 48#64) 8 ∗ ptsToUninit (base + 56#64) 8 ∗ ptsToUninit (base + 64#64) 8 ∗
       ptsToUninit (base + 72#64) 400 ∗ ptsToUninit (base + 472#64) 24 ∗ ptsToUninit (base + 496#64) 1904) := by
  have h1 := AtomSep.ptsToUninit_split base 8 2392 (by omega)
  have h2 := AtomSep.ptsToUninit_split (base + 8#64) 8 2384 (by omega)
  have h3 := AtomSep.ptsToUninit_split (base + 16#64) 32 2352 (by omega)
  have h4 := AtomSep.ptsToUninit_split (base + 48#64) 8 2344 (by omega)
  have h5 := AtomSep.ptsToUninit_split (base + 56#64) 8 2336 (by omega)
  have h6 := AtomSep.ptsToUninit_split (base + 64#64) 8 2328 (by omega)
  have h7 := AtomSep.ptsToUninit_split (base + 72#64) 400 1928 (by omega)
  have h8 := AtomSep.ptsToUninit_split (base + 472#64) 24 1904 (by omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1, h2, h3, h4, h5, h6, h7, h8]

/-- `AbiCallOk` for `EkSentCt1Received::recv_ct2_chunk` (`ekSentCt1RecvRecvCt2ChunkAtom`). -/
public theorem ek_sent_ct1_recv_recv_ct2_chunk_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F))
    (epoch : Epoch) (chunk : Chunk)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id) ctx
      (ekSentCt1RecvRecvCt2ChunkSpec F K m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
        self epoch chunk physAvail slotsAvail
        (ekSentCt1PhysNeed deps self) (ekSentCt1SlotsNeed deps self) (ekSentCt1StackNeed deps)) := by
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0, x1, x2, x3] =>
        ⌜x0 = outPtr ∧ x1 = selfPtr ∧ x2 = epoch ∧ x3 = chunkPtr ∧
          !(self.recv_ct2_chunk K epoch chunk).isPanic ∧ DecoderRecvWf self.receiving_ct2 ∧
          (self.uc.auth.rootKey.length + 32 ≤ MAX_MALLOC_REQ ∨ physAvail ≤ MAX_MALLOC_REQ) ∧
          outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x1f8 ≤ 2 ^ 64 ∧
          selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x1f8 ≤ 2 ^ 64 ∧
          chunkPtr.toNat + 34 ≤ 2 ^ 64 ∧
          ekSentCt1PhysNeed deps self ≤ physAvail ∧ ekSentCt1SlotsNeed deps self ≤ slotsAvail⌝ ∗
        ptsToUninit outPtr 0x1f8 ∗
        ChunkedEkSentCt1ReceivedOwn m.Block selfPtr .full self ∗
        ChunkOwn chunkPtr dqChunk chunk ∗
        m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - ekSentCt1PhysNeed deps self ≤ physAfter ∧
        slotsAvail - ekSentCt1SlotsNeed deps self ≤ slotsAfter⌝ ∗
      EkSentCt1RecvCt2ResOwn m.Block outPtr .full (self.recv_ct2_chunk K epoch chunk) ∗
      ptsToUninit selfPtr 0x1f8 ∗
      ChunkOwn chunkPtr dqChunk chunk ∗
      m.Heap physAfter slotsAfter
  refine ProofLib.Arm64.V5.abiCallOk_of_wpProgCall_gpr (ekCt2Linked hpl hctx deps)
    (sym := ekCt2EntrySym) (ccId := 0) (nArgs := 4) (nRets := 0) (tp := 0#64)
    rfl (Nat.le_refl _) preFn postFn
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hxs
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hxs
  refine ProofLib.Core.V5.wpProgCall_enter (A := ProofLib.Arm64.V4.arm64V4Arch)
    (P := ekCt2Prog) (sym := ekCt2EntrySym)
    (mf := { fn := spqrRecvCt2Chunk_l2, cc := 0,
             abPred := FrameChunksAbLayout spqrRecvCt2Chunk_hints.frameSize spqrRecvCt2Chunk_hints.chunks })
    rfl rfl ?_
  intro ab hab
  have hab0_al8 : (ab 0).toNat % 8 = 0 := by
    rcases hab with ⟨sp0, hsp0_16, rfl⟩
    have hmod : (ProofLib.Arm64.V4.frameChunksAb 0#64 spqrRecvCt2Chunk_hints.frameSize
        spqrRecvCt2Chunk_hints.chunks 0).toNat % 8 = 0 := by decide +kernel
    unfold ProofLib.Arm64.V4.frameChunksAb at hmod ⊢
    simp only [BitVec.zero_add] at hmod
    rw [BitVec.toNat_add]; omega
  dsimp only [ProofLib.V4.wpFnTerm, preFn, List.map]
  have hE : ∀ P Q : SepProp, ProofLib.Arm64.V4.arm64V4Arch.logic.Entails P Q = (P ⊢ Q) := fun _ _ => rfl
  have hS : ∀ P Q : SepProp, ProofLib.Arm64.V4.arm64V4Arch.logic.sepConj P Q = (P ∗ Q) := fun _ _ => rfl
  have hP : ∀ p : Prop, ProofLib.Arm64.V4.arm64V4Arch.logic.pure p = ⌜p⌝ := fun _ => rfl
  have hU : ∀ a n, ProofLib.Arm64.V4.arm64V4Arch.logic.ptsToUninit a n = ptsToUninit a n := fun _ _ => rfl
  have hEmp : ProofLib.Arm64.V4.arm64V4Arch.logic.emp = emp := rfl
  have hB : ∀ P : SepProp, ProofLib.Arm64.V4.arm64V4Arch.logic.bupd P = (|==> P) := fun _ => rfl
  rw [hE, hS]
  conv_lhs =>
    rw [show spqrRecvCt2Chunk_l2.allocas = [{ size := 2400, align := 16 }] from rfl,
        ProofLib.Core.V5.midAllocaRes_singleton, hS, hS, hP, hU, hEmp]
  conv_rhs => simp only [hB, hS]
  -- Extract pure hypotheses from `preFn` and `midAllocaRes` cleanly (no duplicates left behind)
  rw [sepConj_emp, sepConj_comm (ctx ∗ _), sepConj_assoc]
  refine pure_sepConj_elim_left fun hab_bnd => ?_
  rw [sepConj_comm (ptsToUninit (ab 0) 2400), sepConj_assoc, sepConj_comm ctx, sepConj_assoc, sepConj_assoc]
  refine pure_sepConj_elim_left fun
    ⟨hx0, hx1, hx2, hx3, hnp, hd_wf0, hroot_or,
     hout_al, hout_bnd, hself_al, hself_bnd, hchk_bnd, hpa, hsa⟩ => ?_
  subst x0; subst x1; subst x2; subst x3
  have hroot_max : self.uc.auth.rootKey.length + 32 ≤ MAX_MALLOC_REQ :=
    req_le_max_of_phys_avail
      (Nat.le_trans (deps.auth_update_phys_ge self.uc.auth) (by dsimp only [ekSentCt1PhysNeed] at hpa; omega))
      hroot_or
  rcases self with ⟨⟨epSelf, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩
  obtain ⟨hep, dec1, optMsg, hadd, hmsg, hbranch⟩ := unpack_ekSentCt1_nonPanic hnp
  dsimp only [spqrPolyApi, spqrAuthApi] at *
  have hep' : epSelf = epoch := hep.symm
  subst epSelf
  let tailPost : List Val → SepProp := fun rets =>
    ProofLib.Arm64.V4.Bridges.matchGprList 0 rets (postFn [outPtr, selfPtr, epoch, chunkPtr])
  -- Extract the 3 rodata atoms from `ctx` (retaining `ctx`)
  refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (rodata_3_extract hctx)) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hscka_ro_bnd, hsalt_ro_bnd, hctl_ro_bnd⟩ => ?_
  -- Unpack `ChunkedEkSentCt1ReceivedOwn` and relocate `receivingCt2`
  refine Entails.trans (by sep_perm : _ ⊢
    ChunkedEkSentCt1ReceivedOwn m.Block selfPtr .full ⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (ct2_unpack_self (F := F) m.Block selfPtr epoch authSelf dkSelf ct1Self receivingCt2)) ?_
  have hdec0_bnd := add_ofNat_bound (ptr := selfPtr) (n1 := 0x68) (n2 := 0x190) (by omega)
  refine Entails.trans (by sep_perm : _ ⊢ PolyDecoderOwn m.Block (selfPtr + 0x68#64) .full receivingCt2 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (relocatable_polyDecoderOwn m.Block receivingCt2 (selfPtr + 0x68#64) hdec0_bnd)) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun dec0Bs => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun Hdec0 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hdec0_len, hdec0_rec⟩ => ?_
  conv_lhs => rw [ct2_ab_sp0 (ab 0)]
  -- Hide 9 forever-untouched conjuncts behind `F_b0`
  refine Entails.trans
    (by sep_perm : _ ⊢
      (ptsToUninit outPtr 0x1f8 ∗
       AuthenticatorOwn m.Block selfPtr .full authSelf ∗
       SpqrByteVecOwn m.Block (selfPtr + 0x30#64) .full dkSelf ∗
       SpqrByteVecOwn m.Block (selfPtr + 0x48#64) .full ct1Self ∗
       ptsToUninit (ab 0 + 16#64) 32 ∗
       ctx ∗
       ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
       ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗
       ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ∗ _) ?_
  generalize hF_b0 :
    (ptsToUninit outPtr 0x1f8 ∗
     AuthenticatorOwn m.Block selfPtr .full authSelf ∗
     SpqrByteVecOwn m.Block (selfPtr + 0x30#64) .full dkSelf ∗
     SpqrByteVecOwn m.Block (selfPtr + 0x48#64) .full ct1Self ∗
     ptsToUninit (ab 0 + 16#64) 32 ∗
     ctx ∗
     ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
     ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗
     ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) = F_b0
  -- `B0`: `ab+0 := 0`, `ld self+0x60`, `ab+64 := ep`, `condBr (ep != ep)` (false) -> `B1`
  rw [show spqrRecvCt2Chunk_l2.entry = 0 from rfl]
  prog_enter; prog_steps_block
  conv_lhs => simp only [ptsTo_encodeLE64]
  prog_branch_fast
  -- `B1`: reclaim `ab+0` & `ab+64`, `memcpy(ab+72, self+0x68, 400)`, `add_chunk`, `decoded_message`
  prog_enter; prog_steps_block
  refine Entails.trans
    (by sep_perm : _ ⊢ (ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 64#64) .full epoch) ∗ _) ?_
  refine ct2_bupd_left_of
    (ProofLib.Arm64.V5.instElimBupdArm64WpOpsProgCall _ _ _ _ _ _ _ _ _ _ _).elim_bupd
    (ct2_bupd_pair (ptsToU64_reclaim_8 _ _) (ptsToU64_reclaim_8 _ _)) ?_
  refine Entails.trans
    (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 72#64) (400#64).toNat ∗ ptsTo (selfPtr + 0x68#64) .full dec0Bs) ∗ _) ?_
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl (ext_memcpy deps dec0Bs)
    (xs := [ab 0 + 72#64, selfPtr + 0x68#64, 400#64]) (by simp [ProofLib.V4.envGetList]) rfl
    (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by simp [hdec0_len], add_ofNat_bound (ptr := ab 0) (n1 := 72) (n2 := 400) (by omega), hdec0_bnd⟩ Entails.rfl)) ?_
  intro _rvMc0
  dsimp only
  refine memcpy_drop_rv ?_
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (selfPtr + 0x68#64) .full dec0Bs ∗ _) ?_
  refine ct2_bupd_left_of
    (ProofLib.Arm64.V5.instElimBupdArm64WpOpsProgCall _ _ _ _ _ _ _ _ _ _ _).elim_bupd
    (ptsTo_reclaim_len _ _ 400 hdec0_len) ?_
  refine Entails.trans (by sep_perm : _ ⊢ (ptsTo (ab 0 + 72#64) .full dec0Bs ∗ Hdec0) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (hdec0_rec (ab 0 + 72#64)
    (add_ofNat_bound (ptr := ab 0) (n1 := 72) (n2 := 400) (by omega)))) ?_
  refine Entails.trans
    (by sep_perm : _ ⊢
      (PolyDecoderOwn m.Block (ab 0 + 72#64) .full receivingCt2 ∗
       ChunkOwn chunkPtr dqChunk chunk ∗ m.Heap physAvail slotsAvail) ∗ _) ?_
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl
    (ext_polyAddChunk deps (ab 0 + 72#64) chunkPtr dqChunk receivingCt2 dec1 chunk physAvail slotsAvail)
    (xs := [ab 0 + 72#64, chunkPtr]) (by simp [ProofLib.V4.envGetList]) rfl
    (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, rfl, hadd, hd_wf0.1,
       by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega,
       add_ofNat_bound (ptr := ab 0) (n1 := 72) (n2 := 400) (by omega), hchk_bnd,
       by dsimp only [ekSentCt1PhysNeed] at hpa; omega,
       by dsimp only [ekSentCt1SlotsNeed] at hsa; omega⟩ Entails.rfl)) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun pa1 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun sa1 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpa1, hsa1, hwf_dec1, hpts_eq⟩ => ?_
  have hd_wf1 : DecoderRecvWf dec1 := ⟨hwf_dec1, by rw [hpts_eq]; exact hd_wf0.2⟩
  prog_steps_block
  refine Entails.trans
    (by sep_perm : _ ⊢
      (ptsToUninit (ab 0 + 472#64) 24 ∗
       PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1 ∗ m.Heap pa1 sa1) ∗ _) ?_
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_sret rfl
    (ext_polyDecodedMsg deps (ab 0 + 72#64) (ab 0 + 472#64) .full dec1 optMsg pa1 sa1)
    (sretPtr := ab 0 + 472#64) (xs := [ab 0 + 72#64]) (by simp [ProofLib.V4.envGetList]) rfl
    (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, rfl, hmsg, hd_wf1,
       by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega,
       add_ofNat_bound (ptr := ab 0) (n1 := 72) (n2 := 400) (by omega),
       by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega,
       add_ofNat_bound (ptr := ab 0) (n1 := 472) (n2 := 24) (by omega),
       by dsimp only [ekSentCt1PhysNeed] at hpa hpa1; rw [hpts_eq]; omega,
       by dsimp only [ekSentCt1SlotsNeed] at hsa hsa1; rw [hpts_eq]; omega⟩ Entails.rfl)) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun pa2 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun sa2 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpa2, hsa2⟩ => ?_
  rw [hpts_eq] at hpa2 hsa2
  have hpa2_ge : physAvail - ekSentCt1PhysNeed deps ⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ +
      (maxUpTo mallocPhysCost 32 + mallocPhysCost 128 +
       mallocPhysCost 32 + optAllocPhysCost 41 + mallocPhysCost 32 +
       deps.authUpdatePhysNeed authSelf + maxUpTo reallocPhysCost 2174 +
       optAllocPhysCost 1131 + deps.hmacPhysNeed + mallocPhysCost 32) ≤ pa2 := by
    dsimp only [ekSentCt1PhysNeed] at hpa hpa1 hpa2 ⊢; omega
  have hsa2_ge : slotsAvail - ekSentCt1SlotsNeed deps ⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ +
      (maxUpTo mallocSlotsCost 32 + mallocSlotsCost 128 +
       mallocSlotsCost 32 + optAllocSlotsCost 41 + mallocSlotsCost 32 +
       deps.authUpdateSlotsNeed authSelf + maxUpTo reallocSlotsCost 2174 +
       optAllocSlotsCost 1131 + deps.hmacSlotsNeed + mallocSlotsCost 32) ≤ sa2 := by
    dsimp only [ekSentCt1SlotsNeed] at hsa hsa1 hsa2 ⊢; omega
  cases optMsg with
  | none =>
    have hres_still :
        ((⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ :
          CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F)).recv_ct2_chunk K epoch chunk) =
          .ok (.stillReceiving ⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, dec1⟩) := hbranch
    dsimp only [SpqrOptByteVecOwn]
    rw [sepConj_assoc]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun optTail => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hoptTail⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block
    prog_branch_true by decide
    rw [← hF_b0]
    refine Entails.trans ?_
      (ek_ct2_b6_none_ok deps outPtr selfPtr chunkPtr dqChunk epoch authSelf dkSelf ct1Self
        receivingCt2 dec1 chunk pa2 sa2 ab tailPost optTail
        (ctx ∗ ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
         ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗
         ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel)
        hab_bnd hout_bnd hself_bnd hoptTail hd_wf1 hres_still (by
          dsimp only [tailPost, ProofLib.Arm64.V4.Bridges.matchGprList, postFn]
          refine Entails.trans ?_ (sepExists_intro _ pa2)
          refine Entails.trans ?_ (sepExists_intro _ sa2)
          apply pure_sepConj_intro_left ⟨by omega, by omega⟩
          sep_cancel))
    sep_perm
  | some decoded =>
    obtain ⟨wit⟩ := hbranch
    have hdec_ge128 : 128 ≤ decoded.length := wit.hlen_ge
    let ct2 := decoded.take 128
    let mac := decoded.drop 128
    have hct2_len : ct2.length = 128 := by simp [ct2]; omega
    have hmac_le32 : mac.length ≤ 32 := wit.hmac_le
    have hdk_len : dkSelf.length = 2400 := by rw [← wit.hdk_eq]; exact wit.dkVec.toList_length
    have hct1_len : ct1Self.length = 960 := by rw [← wit.hct1_eq]; exact wit.ct1Vec.toList_length
    have htp : ∀ (paF saF : Nat),
        physAvail - ekSentCt1PhysNeed deps ⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ ≤ paF →
        slotsAvail - ekSentCt1SlotsNeed deps ⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ ≤ saF →
        (EkSentCt1RecvCt2ResOwn m.Block outPtr .full
          ((⟨⟨epoch, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ :
            CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F)).recv_ct2_chunk K epoch chunk) ∗
         ptsToUninit selfPtr 0x1f8 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
         m.Heap paF saF ∗ ctx ∗
         ((ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
           ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8)) ∗
          ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel)) ⊢
        tailPost [] := by
      intro paF saF hpaF hsaF
      dsimp only [tailPost, ProofLib.Arm64.V4.Bridges.matchGprList, postFn]
      refine Entails.trans ?_ (sepExists_intro _ paF)
      refine Entails.trans ?_ (sepExists_intro _ saF)
      apply pure_sepConj_intro_left ⟨hpaF, hsaF⟩; sep_cancel
    refine Entails.trans (by sep_perm : _ ⊢ SpqrOptByteVecOwn m.Block (ab 0 + 472#64) .full (some decoded) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (spqrOptByteVecOwn_some_elim m.Block (ab 0 + 472#64) decoded)) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun decCap => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun decBuf => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hdec_le, hdec_63, hdec_ne, hdec_bnd⟩ => ?_
    have hdec_nz : decCap ≠ 0 := by omega
    simp only [hdec_nz, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block
    have hcap_ne_niche : BitVec.ofNat 64 decCap + 1#64 ≠ 0#64 := fun h =>
      (cap_ne_niche_words hdec_63).1 ((add_one_eq_zero_iff _).mp h)
    prog_branch_fast
    have hB10_cont : ∀ (macBuf ct2Buf : BitVec 64) (pa3 sa3 : Nat),
        (mac.length ≠ 0 → macBuf ≠ 0#64) →
        ct2Buf ≠ 0#64 → ct2Buf.toNat + 128 ≤ 2 ^ 64 →
        pa2 - (maxUpTo mallocPhysCost 32 + mallocPhysCost 128) ≤ pa3 →
        sa2 - (maxUpTo mallocSlotsCost 32 + mallocSlotsCost 128) ≤ sa3 →
        ((F_b0 ∗
          ptsToU64 (selfPtr + 0x60#64) .full epoch ∗
          ptsToUninit (selfPtr + 0x68#64) 400 ∗
          ChunkOwn chunkPtr dqChunk chunk ∗
          ptsToUninit (ab 0) 8 ∗
          PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1) ∗
         ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 decoded.length) ∗
         ptsToU64 (ab 0 + 48#64) .full macBuf ∗
         ptsToUninit (ab 0 + 56#64) 16 ∗
         ptsToUninit (ab 0 + 472#64) 1928 ∗
         ptsTo decBuf .full decoded ∗
         ptsToUninit (decBuf + BitVec.ofNat 64 decoded.length) (decCap - decoded.length) ∗
         m.Block decBuf decCap ∗
         ptsToUninit ct2Buf 128 ∗ m.Block ct2Buf 128 ∗
         (if mac.length = 0 then emp else ptsTo macBuf .full mac ∗ m.Block macBuf mac.length) ∗
         m.Heap pa3 sa3) ⊢
          (ct2Ctx deps ab tailPost).wpBlk 10
            [v64 ct2Buf, v64 selfPtr, v64 (ab 0 + 2400#64), v64 outPtr, v64 decBuf, v64 epoch,
             v64 (BitVec.ofNat 64 mac.length), v64 (BitVec.ofNat 64 decCap)] := by
      intro macBuf ct2Buf pa3 sa3 hmac_ok hct2_ne hct2_bnd hpa3 hsa3
      rw [← hF_b0]
      exact Entails.trans (by sep_perm)
        (ek_ct2_b10_ok deps outPtr selfPtr chunkPtr dqChunk
          epoch authSelf dkSelf ct1Self receivingCt2 chunk physAvail slotsAvail ab tailPost
          dec1 decCap decBuf decoded ct2 mac wit hab_bnd hab0_al8 hout_bnd
          hscka_ro_bnd hsalt_ro_bnd hctl_ro_bnd hroot_max
          hdec_ge128 rfl rfl hct2_len hmac_le32 hdk_len hct1_len
          hdec_le hdec_63 hdec_nz hdec_ne hdec_bnd htp macBuf ct2Buf pa3 sa3
          hmac_ok hct2_ne hct2_bnd (by omega) (by omega))
    refine Entails.trans ?_
      (ek_ct2_b2_some_ok deps outPtr selfPtr epoch ab tailPost decCap decBuf _ decoded ct2 mac pa2 sa2
        (F_b0 ∗
         ptsToU64 (selfPtr + 0x60#64) .full epoch ∗
         ptsToUninit (selfPtr + 0x68#64) 400 ∗
         ChunkOwn chunkPtr dqChunk chunk ∗
         ptsToUninit (ab 0) 8 ∗
         PolyDecoderOwn m.Block (ab 0 + 72#64) .full dec1)
        hdec_ge128 rfl rfl hct2_len hmac_le32 hdec_le hdec_63 hdec_nz hdec_ne hdec_bnd
        (by omega) (by omega) hB10_cont)
    sep_perm

end LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2
