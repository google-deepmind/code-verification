/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Core
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesRecvDefs
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrBase -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `NoHeaderReceived::recv_hdr_chunk` Branch & Path Proofs (`ChunkedRecvNoHdrPaths`)

Consolidates all post-`decoded_message` paths of `noHdrRecvHdrChunkAtom`:
- `StillReceiving` (`0x0b4..0x0f8` -> `0x4dc`)
- `Some(hdrFull)` dispatch & allocations (`0x088..0x140`, `0x2e8..0x2fc`)
- Mid-path `hdr` copy, `PolyDecoder.new 1152`, `slice::concat`, `hmac`, `compare` (`0x140..0x434`)
- `Ok(.done)` (`0x4fc..0x584` -> `0x4dc`) and `Err(.macVerifyFailed)` (`0x434..0x4dc`)
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrPaths

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_nil ptsTo_append ptsToUninit_add ptsToUninit_zero ptsToUninit_remerge_eq ptsTo_uninit_of_full
  sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_intro
  pure_sepConj_elim_left pure_sepConj_intro_left pers_dup bupd_intro bupd_frame_l
)
open AtomSep.Pure (readSlice writeSlice writeSlice_length)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.HMAC (toBEBytes hmacWith)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch Chunk PolyDecoder Authenticator MlKem compare_prefix spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn PolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound relocatable_polyDecoderOwn reaches_reloc_4th
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (roDataAtomLoaded_ptsTo_bounds)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedNoHeaderReceivedOwn UnchunkedHeaderReceivedOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  reaches_materialize_4th reaches_materialize_5th
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement DecoderRecvWf resultErrNicheWord optAllocPhysCost optAllocSlotsCost
  hdrLabelAtom hdrLabelAtom_bytes noHdrRecvHdrChunkAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (NoHdrRecvHdrResOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrBase (
  pure_intro_left toNat_ofNat_lt bv64_ofNat_ne_zero leBytes64_len ws_len
  bupd_sep bupd_ptsTo_uninit uninitList uninitList_split uninitList0_split
  reaches_perm_tail reaches_bupd_in reaches_unpack_vec_in
  reaches_unpack_call_exists reaches_unpack_call_exists2 reaches_pull_pure
  SimdEq ekDec ekDec_wf recv_hdr_chunk_some_props
  xorOrBytes compare_prefix_eq_xorOrBytes leBytes64_rev64_eq_toBEBytes8 align16_orr_nine
  getElem_writeSlice leBytes64_word64_readSlice8 leBytes128_word128_readSlice16
  byte_zext_trunc_readSlice1 done_auth_shuffle_eq
  ekDecBucketBytes ekDecBytes ekDecBuckets_length ekDecBytes_length ekDecBytes_head_split
  ptsTo_ekDecBuckets_entails_sortedSetSliceOwn ptsTo_ekDecBytes_entails_polyDecoderOwn
  ptsTo_macErr_entails_spqrErrorOwn
  vecHdrBytes vecHdrBytes_length SpqrByteVecBufOwn NoHdrExitStackOwn
  spqrByteVecOwn_pack spqrByteVecBufOwn_split spqrByteVecBufOwn_dealloc_bupd
  readSlice_leBytes64_0 readSlice_vecHdr_0 readSlice_vecHdr_8 readSlice_vecHdr_16
  readSlice_vecHdr_8_pair readSlice_auth48_0 readSlice_auth48_8 readSlice_auth48_24
  cap_cmn_one_false auth48_copy_merge stack5_bupd_exit self_56_400_bupd_uninit full_frame_bupd_610
  no_hdr_compare_reaches no_hdr_cleanup_4c0_reaches no_hdr_cleanup_4b0_reaches no_hdr_cleanup_4ac_reaches
)

attribute [local simp]
  AtomSep.Pure.leBytes16_length AtomSep.Pure.leBytes32_length
  AtomSep.Pure.leBytes64_length AtomSep.Pure.leBytes128_length

/-! ## 1. Outcome Constructors & Local Pure/Spatial Helpers -/

@[expose] def stillRes (F : ShaCompress)
    (uc : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived (spqrAuthApi F))
    (dec' : PolyDecoder) :
    CryptoVerification.LibsignalSpqrV1.StatesResult
      (CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceivedRecvChunk spqrPolyApi (spqrAuthApi F)) :=
  .ok (.stillReceiving { uc := uc, receiving_hdr := dec' })

@[expose] def doneRes (F : ShaCompress) (auth : Authenticator) (hdr : List (BitVec 8)) (ep : Epoch) :
    CryptoVerification.LibsignalSpqrV1.StatesResult
      (CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceivedRecvChunk spqrPolyApi (spqrAuthApi F)) :=
  .ok (.done { uc := { epoch := ep, auth := auth, hdr := hdr }, receiving_ek := ekDec })

@[expose] def errMacRes (F : ShaCompress) :
    CryptoVerification.LibsignalSpqrV1.StatesResult
      (CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceivedRecvChunk spqrPolyApi (spqrAuthApi F)) :=
  .error (.err .macVerifyFailed)

private theorem ekDecBytes_split384 (ptr : BitVec 64) {pad7 : List (BitVec 8)} (hp : pad7.length = 7) :
    ptsTo ptr .full (ekDecBytes pad7) =
      (ptsTo ptr .full (List.replicate 16 ekDecBucketBytes).flatten ∗
        ptsTo (ptr + 0x180#64) .full (leBytes64 576#64 ++ [0#8] ++ pad7)) := by
  unfold ekDecBytes
  have h16 : (leBytes64 576#64 ++ ([0#8] ++ pad7)).length = 16 := by simp [hp]
  rw [List.append_assoc, List.append_assoc, ptsTo_append (by rw [ekDecBuckets_length, h16]; decide), ekDecBuckets_length]
  simp only [List.append_assoc]

private def ekBucketAtoms (sp0 : BitVec 64) (off : Nat) : Nat → SepProp
  | 0 => emp
  | k + 1 =>
    ptsTo (sp0 + BitVec.ofNat 64 off) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + BitVec.ofNat 64 (off + 8)) .full (leBytes64 2#64) ∗
    ptsTo (sp0 + BitVec.ofNat 64 (off + 16)) .full (leBytes64 0#64) ∗
    ekBucketAtoms sp0 (off + 24) k

private theorem ekBucketAtoms_eq_ptsTo (sp0 : BitVec 64) :
    ∀ (k off : Nat), off + 24 * k < 2 ^ 64 →
      ekBucketAtoms sp0 off k = ptsTo (sp0 + BitVec.ofNat 64 off) .full (List.replicate k ekDecBucketBytes).flatten
  | 0, _, _ => by simp [ekBucketAtoms, ptsTo_nil]
  | k + 1, off, hlt => by
    have htail : (List.replicate k ekDecBucketBytes).flatten.length = 24 * k := by simp [ekDecBucketBytes]; omega
    dsimp only [ekBucketAtoms, List.replicate_succ, List.flatten_cons]
    rw [ekBucketAtoms_eq_ptsTo sp0 k (off + 24) (by omega)]
    conv_rhs => rw [ptsTo_append (by rw [htail]; change 24 + 24 * k ≤ 2 ^ 64; omega)]
    have hb24 : ptsTo (sp0 + BitVec.ofNat 64 off) .full ekDecBucketBytes =
        (ptsTo (sp0 + BitVec.ofNat 64 off) .full (leBytes64 0#64) ∗
          ptsTo (sp0 + BitVec.ofNat 64 (off + 8)) .full (leBytes64 2#64) ∗
          ptsTo (sp0 + BitVec.ofNat 64 (off + 16)) .full (leBytes64 0#64)) := by
      unfold ekDecBucketBytes
      rw [List.append_assoc, ptsTo_append (by simp), ptsTo_append (by simp)]
      simp only [leBytes64_len, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hb24]
    have h24 : (sp0 + BitVec.ofNat 64 off) + BitVec.ofNat 64 ekDecBucketBytes.length = sp0 + BitVec.ofNat 64 (off + 24) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
    rw [h24]; simp only [AtomSep.sepConj_assoc]

private theorem ekDec_50atoms_merge (sp0 : BitVec 64) {pad7Ek : List (BitVec 8)} (hpad7 : pad7Ek.length = 7) :
    (ekBucketAtoms sp0 0x200 16 ∗ ptsTo (sp0 + 0x380#64) .full (leBytes64 576#64) ∗
      ptsTo (sp0 + 0x388#64) .full [0#8] ∗ ptsTo (sp0 + 0x389#64) .full pad7Ek) =
      ptsTo (sp0 + 0x200#64) .full (ekDecBytes pad7Ek) := by
  rw [ekBucketAtoms_eq_ptsTo sp0 16 0x200 (by decide)]; unfold ekDecBytes
  have hl16 : (leBytes64 576#64 ++ ([0#8] ++ pad7Ek)).length = 16 := by simp [hpad7]
  conv_rhs =>
    rw [List.append_assoc, List.append_assoc,
        ptsTo_append (by rw [ekDecBuckets_length, hl16]; decide),
        ptsTo_append (by simp [hpad7]), ptsTo_append (by simp [hpad7])]
  rw [ekDecBuckets_length]; simp only [leBytes64_len, List.length_singleton, BitVec.add_assoc]; rfl

private def ekUninitN (sp0 : BitVec 64) (off : Nat) : Nat → SepProp
  | 0 => emp
  | 1 => ptsToUninit (sp0 + BitVec.ofNat 64 off) 8
  | k + 2 => ptsToUninit (sp0 + BitVec.ofNat 64 off) 8 ∗ ekUninitN sp0 (off + 8) (k + 1)

private theorem ekUninitN_eq (sp0 : BitVec 64) :
    ∀ (k off : Nat), 8 * k ≤ 2 ^ 64 → ekUninitN sp0 off k = ptsToUninit (sp0 + BitVec.ofNat 64 off) (8 * k)
  | 0, _, _ => by simp [ekUninitN]
  | 1, _, _ => rfl
  | k + 2, off, hlt => by
    dsimp only [ekUninitN]
    rw [ekUninitN_eq sp0 (k + 1) (off + 8) (by omega)]
    conv_rhs => rw [show 8 * (k + 2) = 8 + 8 * (k + 1) by omega, ptsToUninit_add (by omega)]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]

attribute [local irreducible] ekDecBytes

private theorem macErr_write32_props {out32 : List (BitVec 8)} (h32 : out32.length = 32) (q0 : BitVec 128) (w8 : BitVec 64) :
    let final32 := writeSlice (writeSlice (writeSlice (writeSlice out32 8 [3#8]) 0 (leBytes64 0xfffffffffffffffe#64)) 9 (leBytes128 q0)) 24 (leBytes64 w8)
    final32.length = 32 ∧ final32.take 8 = leBytes64 resultErrNicheWord ∧ (final32.drop 8).length = 24 ∧ (final32.drop 8)[0]? = some 3#8 := by
  dsimp only
  set d1 := writeSlice out32 8 [3#8]; have hd1 : d1.length = 32 := ws_len h32 (by simp)
  set d2 := writeSlice d1 0 (leBytes64 0xfffffffffffffffe#64); have hd2 : d2.length = 32 := ws_len hd1 (by simp)
  set d3 := writeSlice d2 9 (leBytes128 q0); have hd3 : d3.length = 32 := ws_len hd2 (by simp)
  set final32 := writeSlice d3 24 (leBytes64 w8)
  have hfin : final32.length = 32 := ws_len hd3 (by simp)
  have htake : final32.take 8 = leBytes64 resultErrNicheWord := by
    refine List.ext_getElem (by rw [List.length_take_of_le (by omega)]; rfl) fun i hi _ => ?_
    have hi8 : i < 8 := by rw [List.length_take_of_le (by omega)] at hi; exact hi
    rw [List.getElem_take]; dsimp only [final32]
    rw [getElem_writeSlice (by simp [hd3]) (by omega)]; simp only [show i < 24 by omega, ↓reduceDIte]
    dsimp only [d3]; rw [getElem_writeSlice (by simp [hd2]) (by omega)]; simp only [show i < 9 by omega, ↓reduceDIte]
    dsimp only [d2]; rw [getElem_writeSlice (by simp [hd1]) (by omega)]
    simp only [show ¬i < 0 by omega, show i < 0 + (leBytes64 0xfffffffffffffffe#64).length by simp; omega, ↓reduceDIte]; rfl
  have hdrop0 : (final32.drop 8)[0]? = some 3#8 := by
    rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem (by omega)]; congr 1
    dsimp only [final32]
    rw [getElem_writeSlice (by simp [hd3]) (by omega)]; simp only [show (8 : Nat) < 24 by omega, ↓reduceDIte]
    dsimp only [d3]; rw [getElem_writeSlice (by simp [hd2]) (by omega)]; simp only [show (8 : Nat) < 9 by omega, ↓reduceDIte]
    dsimp only [d2]; rw [getElem_writeSlice (by simp [hd1]) (by omega)]
    simp only [show ¬(8 : Nat) < 0 by omega, show ¬(8 : Nat) < 0 + (leBytes64 0xfffffffffffffffe#64).length by simp, ↓reduceDIte]
    dsimp only [d1]; rw [getElem_writeSlice (by simp [h32]) (by omega)]
    simp only [show ¬(8 : Nat) < 8 by omega, show (8 : Nat) < 8 + ([3#8] : List (BitVec 8)).length by simp, ↓reduceDIte]; rfl
  exact ⟨hfin, htake, by rw [List.length_drop, hfin], hdrop0⟩

private theorem tst_w_ff_eq_zero {c : BitVec 8}
    (h : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 c)) &&& 1095216660735#64) = 0#32) :
    c = 0#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hbit := congrArg (fun v => v.getLsbD i) h
  have hm : (1095216660735#64).getLsbD i = true := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  simpa only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero,
    hi, show i < 32 by omega, show i < 64 by omega, hm, decide_true, Bool.true_and, Bool.false_or, Bool.and_true] using hbit

private theorem u64x3_bupd_uninit24 (p : BitVec 64) (w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢ |==> ptsToUninit p 24 := by
  unfold ptsToU64
  have hb := bupd_sep (bupd_ptsTo_uninit p (leBytes64_len w0))
    (bupd_sep (bupd_ptsTo_uninit (p + 8#64) (leBytes64_len w1)) (bupd_ptsTo_uninit (p + 16#64) (leBytes64_len w2)))
  have hm : (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) = ptsToUninit p 24 := by
    simpa only [uninitList, BitVec.add_zero] using (uninitList0_split p [8, 8, 8] 24 (by decide) rfl).symm
  rw [hm] at hb; exact hb

private theorem temp_slots_bupd_uninit (sp0 : BitVec 64)
    {b50 b5a8 b5b0 b5c8 b5e0 b5e8 b5f0 b5f8 : List (BitVec 8)}
    (h50 : b50.length = 8) (h5a8 : b5a8.length = 8) (h5b0 : b5b0.length = 24) (h5c8 : b5c8.length = 24)
    (h5e0 : b5e0.length = 8) (h5e8 : b5e8.length = 8) (h5f0 : b5f0.length = 8) (h5f8 : b5f8.length = 8) :
    (ptsTo (sp0 + 0x50#64) .full b50 ∗ ptsTo (sp0 + 0x5a8#64) .full b5a8 ∗ ptsTo (sp0 + 0x5b0#64) .full b5b0 ∗
      ptsTo (sp0 + 0x5c8#64) .full b5c8 ∗ ptsTo (sp0 + 0x5e0#64) .full b5e0 ∗ ptsTo (sp0 + 0x5e8#64) .full b5e8 ∗
      ptsTo (sp0 + 0x5f0#64) .full b5f0 ∗ ptsTo (sp0 + 0x5f8#64) .full b5f8) ⊢
      |==> (ptsToUninit (sp0 + 0x50#64) 8 ∗ ptsToUninit (sp0 + 0x5a8#64) 0x58) := by
  have hb := bupd_sep (bupd_ptsTo_uninit (sp0 + 0x50#64) h50)
    (bupd_sep (bupd_ptsTo_uninit (sp0 + 0x5a8#64) h5a8) (bupd_sep (bupd_ptsTo_uninit (sp0 + 0x5b0#64) h5b0)
      (bupd_sep (bupd_ptsTo_uninit (sp0 + 0x5c8#64) h5c8) (bupd_sep (bupd_ptsTo_uninit (sp0 + 0x5e0#64) h5e0)
        (bupd_sep (bupd_ptsTo_uninit (sp0 + 0x5e8#64) h5e8) (bupd_sep (bupd_ptsTo_uninit (sp0 + 0x5f0#64) h5f0)
          (bupd_ptsTo_uninit (sp0 + 0x5f8#64) h5f8)))))))
  have hm : (ptsToUninit (sp0 + 0x5a8#64) 8 ∗ ptsToUninit (sp0 + 0x5b0#64) 24 ∗ ptsToUninit (sp0 + 0x5c8#64) 24 ∗
      ptsToUninit (sp0 + 0x5e0#64) 8 ∗ ptsToUninit (sp0 + 0x5e8#64) 8 ∗ ptsToUninit (sp0 + 0x5f0#64) 8 ∗
      ptsToUninit (sp0 + 0x5f8#64) 8) = ptsToUninit (sp0 + 0x5a8#64) 0x58 := by
    simpa only [uninitList] using (uninitList_split sp0 0x5a8 [8, 24, 24, 8, 8, 8, 8] 0x58 (by decide) rfl (by decide)).symm
  rw [hm] at hb; exact hb

private theorem hdr64_copy_merge (hdrPtr : BitVec 64) {hdr : List (BitVec 8)} (hhdr64 : hdr.length = 64) :
    (ptsTo hdrPtr .full (leBytes128 (word128OfBytesLE (readSlice hdr 0 32) 0) ++ leBytes128 (word128OfBytesLE (readSlice hdr 0 32) 16)) ∗
      ptsTo (hdrPtr + 32#64) .full (leBytes128 (word128OfBytesLE (readSlice hdr 32 32) 0) ++ leBytes128 (word128OfBytesLE (readSlice hdr 32 32) 16))) =
      ptsTo hdrPtr .full hdr := by
  have hr0 : (readSlice hdr 0 32).length = 32 := by unfold readSlice; simp [hhdr64]
  have hr32 : (readSlice hdr 32 32).length = 32 := by unfold readSlice; simp [hhdr64]
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
  simp only [List.drop_zero]
  have ht0 : ((readSlice hdr 0 32).drop 16).take 16 = (readSlice hdr 0 32).drop 16 := List.take_of_length_le (by rw [List.length_drop, hr0])
  have ht32 : ((readSlice hdr 32 32).drop 16).take 16 = (readSlice hdr 32 32).drop 16 := List.take_of_length_le (by rw [List.length_drop, hr32])
  rw [ht0, ht32, List.take_append_drop, List.take_append_drop,
      show readSlice hdr 0 32 = hdr.take 32 by unfold readSlice; simp,
      show readSlice hdr 32 32 = hdr.drop 32 by unfold readSlice; exact List.take_of_length_le (by rw [List.length_drop, hhdr64])]
  have htl : (hdr.take 32).length = 32 := List.length_take_of_le (by omega)
  conv_rhs => rw [← List.take_append_drop 32 hdr]
  rw [ptsTo_append (by rw [htl, List.length_drop, hhdr64]; omega), htl]

private theorem out_done_pack {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (outPtr hdrPtr rootPtr macKeyPtr : BitVec 64) (ep : Epoch) (rootCap macKeyCap : Nat)
    (auth : Authenticator) (hdr pad7Ek : List (BitVec 8))
    (hout_bnd : outPtr.toNat + 0x1e0 ≤ 2 ^ 64) (hhdr64 : hdr.length = 64)
    (hhdr_nz : hdrPtr ≠ 0#64) (hhdr_bnd : hdrPtr.toNat + 64 ≤ 2 ^ 64)
    (hr_le : auth.rootKey.length ≤ rootCap) (hr_cap : rootCap < 2 ^ 63) (hr_nz : rootPtr ≠ 0#64) (hr_bnd : rootPtr.toNat + rootCap ≤ 2 ^ 64)
    (hm_le : auth.macKey.length ≤ macKeyCap) (hm_cap : macKeyCap < 2 ^ 63) (hm_nz : macKeyPtr ≠ 0#64) (hm_bnd : macKeyPtr.toNat + macKeyCap ≤ 2 ^ 64)
    (hpad7_ek : pad7Ek.length = 7) :
    (ptsTo outPtr .full (vecHdrBytes rootCap rootPtr auth.rootKey.length ++ vecHdrBytes macKeyCap macKeyPtr auth.macKey.length) ∗
      ptsTo (outPtr + 0x30#64) .full (leBytes64 64#64 ++ leBytes64 hdrPtr) ∗
      ptsTo (outPtr + 0x40#64) .full (leBytes64 64#64 ++ leBytes64 ep) ∗
      ptsTo (outPtr + 0x50#64) .full (leBytes64 0#64) ∗ ptsTo (outPtr + 0x58#64) .full [2#8] ∗
      ptsTo (outPtr + 0x59#64) .full ((ekDecBytes pad7Ek).drop 9) ∗
      SpqrByteVecBufOwn block rootCap rootPtr auth.rootKey ∗ SpqrByteVecBufOwn block macKeyCap macKeyPtr auth.macKey ∗
      ptsTo hdrPtr .full hdr ∗ block hdrPtr 64) ⊢ NoHdrRecvHdrResOwn block outPtr .full (doneRes F auth hdr ep) := by
  unfold NoHdrRecvHdrResOwn UnchunkedHeaderReceivedOwn AuthenticatorOwn
  refine Entails.trans ?_ (pure_intro_left ⟨hout_bnd, ekDec_wf⟩)
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_intro_left (by omega)))
  have hauth_sp : ptsTo outPtr .full (vecHdrBytes rootCap rootPtr auth.rootKey.length ++ vecHdrBytes macKeyCap macKeyPtr auth.macKey.length) =
      (ptsTo outPtr .full (vecHdrBytes rootCap rootPtr auth.rootKey.length) ∗ ptsTo (outPtr + 24#64) .full (vecHdrBytes macKeyCap macKeyPtr auth.macKey.length)) := by
    rw [ptsTo_append (by rw [vecHdrBytes_length, vecHdrBytes_length]; decide)]; rfl
  have h40_sp : ptsTo (outPtr + 0x40#64) .full (leBytes64 64#64 ++ leBytes64 ep) =
      (ptsTo (outPtr + 0x40#64) .full (leBytes64 64#64) ∗ ptsToU64 (outPtr + 0x48#64) .full ep) := by
    unfold ptsToU64; rw [ptsTo_append (by simp)]; simp only [leBytes64_len, BitVec.add_assoc]; rfl
  have hhdr_m : (ptsTo (outPtr + 0x30#64) .full (leBytes64 64#64 ++ leBytes64 hdrPtr) ∗ ptsTo (outPtr + 0x40#64) .full (leBytes64 64#64)) =
      ptsTo (outPtr + 0x30#64) .full (vecHdrBytes 64 hdrPtr hdr.length) := by
    conv_rhs => rw [hhdr64]; unfold vecHdrBytes; rw [ptsTo_append (by simp)]
    simp only [List.length_append, leBytes64_len, BitVec.add_assoc]; rfl
  have hhdr_buf : (ptsTo hdrPtr .full hdr ∗ block hdrPtr 64) = SpqrByteVecBufOwn block 64 hdrPtr hdr := by
    unfold SpqrByteVecBufOwn; simp only [show (64 : Nat) ≠ 0 by decide, ↓reduceIte, hhdr64, Nat.sub_self, ptsToUninit_zero, AtomSep.emp_sepConj]
  have hek_m : (ptsTo (outPtr + 0x50#64) .full (leBytes64 0#64) ∗ ptsTo (outPtr + 0x58#64) .full [2#8] ∗
      ptsTo (outPtr + 0x59#64) .full ((ekDecBytes pad7Ek).drop 9)) = ptsTo (outPtr + 0x50#64) .full (ekDecBytes pad7Ek) := by
    have hd9 : ((ekDecBytes pad7Ek).drop 9).length = 391 := by rw [List.length_drop, ekDecBytes_length hpad7_ek]
    conv_rhs => rw [← ekDecBytes_head_split]
    rw [ptsTo_append (by rw [List.length_append, hd9]; decide), ptsTo_append (by rw [hd9]; decide)]
    change _ = (ptsTo (outPtr + 0x50#64) .full _ ∗ (ptsTo ((outPtr + 0x50#64) + 8#64) .full _ ∗ ptsTo (((outPtr + 0x50#64) + 8#64) + 1#64) .full _))
    simp only [BitVec.add_assoc]; rfl
  rw [hauth_sp, h40_sp]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo outPtr .full (vecHdrBytes rootCap rootPtr auth.rootKey.length) ∗ SpqrByteVecBufOwn block rootCap rootPtr auth.rootKey) ∗
    (ptsTo (outPtr + 24#64) .full (vecHdrBytes macKeyCap macKeyPtr auth.macKey.length) ∗ SpqrByteVecBufOwn block macKeyCap macKeyPtr auth.macKey) ∗
    ((ptsTo (outPtr + 0x30#64) .full (leBytes64 64#64 ++ leBytes64 hdrPtr) ∗ ptsTo (outPtr + 0x40#64) .full (leBytes64 64#64)) ∗ (ptsTo hdrPtr .full hdr ∗ block hdrPtr 64)) ∗
    ptsToU64 (outPtr + 0x48#64) .full ep ∗
    (ptsTo (outPtr + 0x50#64) .full (leBytes64 0#64) ∗ ptsTo (outPtr + 0x58#64) .full [2#8] ∗ ptsTo (outPtr + 0x59#64) .full ((ekDecBytes pad7Ek).drop 9))) ?_
  rw [hhdr_m, hhdr_buf, hek_m]
  refine Entails.trans (sepConj_mono
    (spqrByteVecOwn_pack block outPtr rootCap rootPtr auth.rootKey (by omega) hr_le hr_cap hr_nz hr_bnd)
    (sepConj_mono (spqrByteVecOwn_pack block (outPtr + 24#64) macKeyCap macKeyPtr auth.macKey (add_ofNat_bound (n1 := 24) (n2 := 24) (by omega)) hm_le hm_cap hm_nz hm_bnd)
      (sepConj_mono (spqrByteVecOwn_pack block (outPtr + 0x30#64) 64 hdrPtr hdr (add_ofNat_bound (n1 := 0x30) (n2 := 24) (by omega)) (by omega) (by decide) hhdr_nz hhdr_bnd)
        (sepConj_mono Entails.rfl (ptsTo_ekDecBytes_entails_polyDecoderOwn block (outPtr + 0x50#64) (add_ofNat_bound (n1 := 0x50) (n2 := 0x190) (by omega)) hpad7_ek))))) ?_
  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ (pure_intro_left (by omega)))); sep_perm

private theorem out_still_pack {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (outPtr rootPtr macKeyPtr : BitVec 64) (rootCap macKeyCap : Nat)
    (uc : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived (spqrAuthApi F))
    (dec' : PolyDecoder) {dec'Bs tail16 : List (BitVec 8)} {Hdec' : SepProp}
    (hout_bnd : outPtr.toNat + 0x1e0 ≤ 2 ^ 64) (htail16 : tail16.length = 16) (hwf' : DecoderRecvWf dec')
    (hr_le : uc.auth.rootKey.length ≤ rootCap) (hr_cap : rootCap < 2 ^ 63) (hr_nz : rootPtr ≠ 0#64) (hr_bnd : rootPtr.toNat + rootCap ≤ 2 ^ 64)
    (hm_le : uc.auth.macKey.length ≤ macKeyCap) (hm_cap : macKeyCap < 2 ^ 63) (hm_nz : macKeyPtr ≠ 0#64) (hm_bnd : macKeyPtr.toNat + macKeyCap ≤ 2 ^ 64)
    (hdec'_len : dec'Bs.length = 0x190)
    (hdec'_rec : ∀ dst : BitVec 64, dst.toNat + 0x190 ≤ 2 ^ 64 → (ptsTo dst .full dec'Bs ∗ Hdec') ⊢ PolyDecoderOwn block dst .full dec') :
    (ptsTo outPtr .full (leBytes64 vecNoneNicheWord) ∗
      ptsTo (outPtr + 8#64) .full ((vecHdrBytes rootCap rootPtr uc.auth.rootKey.length ++ vecHdrBytes macKeyCap macKeyPtr uc.auth.macKey.length) ++ leBytes64 uc.epoch ++ dec'Bs) ∗
      ptsTo (outPtr + 0x1d0#64) .full tail16 ∗
      SpqrByteVecBufOwn block rootCap rootPtr uc.auth.rootKey ∗ SpqrByteVecBufOwn block macKeyCap macKeyPtr uc.auth.macKey ∗ Hdec') ⊢
      NoHdrRecvHdrResOwn block outPtr .full (stillRes F uc dec') := by
  unfold NoHdrRecvHdrResOwn stillRes UnchunkedNoHeaderReceivedOwn AuthenticatorOwn
  refine Entails.trans ?_ (sepExists_intro _ tail16)
  refine Entails.trans ?_ (pure_intro_left ⟨hout_bnd, htail16, hwf'⟩)
  have hsp : ptsTo (outPtr + 8#64) .full ((vecHdrBytes rootCap rootPtr uc.auth.rootKey.length ++ vecHdrBytes macKeyCap macKeyPtr uc.auth.macKey.length) ++ leBytes64 uc.epoch ++ dec'Bs) =
      (ptsTo (outPtr + 8#64) .full (vecHdrBytes rootCap rootPtr uc.auth.rootKey.length) ∗
        ptsTo (outPtr + 0x20#64) .full (vecHdrBytes macKeyCap macKeyPtr uc.auth.macKey.length) ∗
        ptsToU64 (outPtr + 0x38#64) .full uc.epoch ∗ ptsTo (outPtr + 0x40#64) .full dec'Bs) := by
    unfold ptsToU64
    rw [List.append_assoc, List.append_assoc,
        ptsTo_append (by rw [vecHdrBytes_length, List.length_append, List.length_append, vecHdrBytes_length, leBytes64_len, hdec'_len]; decide),
        ptsTo_append (by rw [vecHdrBytes_length, List.length_append, leBytes64_len, hdec'_len]; decide),
        ptsTo_append (by rw [leBytes64_len, hdec'_len]; decide), vecHdrBytes_length, vecHdrBytes_length, leBytes64_len]
    simp only [BitVec.add_assoc]; rfl
  rw [hsp]
  have hp_r := spqrByteVecOwn_pack block (outPtr + 8#64) rootCap rootPtr uc.auth.rootKey (add_ofNat_bound (n1 := 8) (n2 := 24) (by omega)) hr_le hr_cap hr_nz hr_bnd
  have hp_m := spqrByteVecOwn_pack block (outPtr + 0x20#64) macKeyCap macKeyPtr uc.auth.macKey (add_ofNat_bound (n1 := 0x20) (n2 := 24) (by omega)) hm_le hm_cap hm_nz hm_bnd
  have hp_d := hdec'_rec (outPtr + 0x40#64) (add_ofNat_bound (n1 := 0x40) (n2 := 0x190) (by omega))
  have hb8_38 : (outPtr + 8#64).toNat + 0x38 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 8) (n2 := 0x38) (by omega)
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 outPtr .full vecNoneNicheWord ∗
    (ptsTo (outPtr + 8#64) .full (vecHdrBytes rootCap rootPtr uc.auth.rootKey.length) ∗ SpqrByteVecBufOwn block rootCap rootPtr uc.auth.rootKey) ∗
    (ptsTo (outPtr + 0x20#64) .full (vecHdrBytes macKeyCap macKeyPtr uc.auth.macKey.length) ∗ SpqrByteVecBufOwn block macKeyCap macKeyPtr uc.auth.macKey) ∗
    ptsToU64 (outPtr + 0x38#64) .full uc.epoch ∗ (ptsTo (outPtr + 0x40#64) .full dec'Bs ∗ Hdec') ∗ ptsTo (outPtr + 0x1d0#64) .full tail16) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono hp_r (sepConj_mono hp_m (sepConj_mono_right _ (sepConj_mono_left _ hp_d))))) ?_
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_intro_left hb8_38)))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_left _ (pure_intro_left (by omega)))))
  dsimp only
  rw [show (outPtr + 8#64) + 24#64 = outPtr + 0x20#64 by rw [BitVec.add_assoc]; rfl,
      show (outPtr + 8#64) + 0x30#64 = outPtr + 0x38#64 by rw [BitVec.add_assoc]; rfl]
  sep_perm

/-! ## 2. `ekDec` 50-Store Stack Initialization (`0x168..0x22c`) -/

private theorem ekDec_init_168_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hcode : ctx ⊢ CodeAtomLoaded noHdrRecvHdrChunkAtom pl)
    (sp0 : BitVec 64) (hsp_al : sp0.toNat % 16 = 0) {pad7Ek : List (BitVec 8)} (hpad7 : pad7Ek.length = 7)
    (rb : MachineRegs) (R : SepProp) {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp0) (hx8 : rb.x8 = 2#64)
    (hcont : Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x22c#64)
      (ctx ∗ regsOwn rb ∗ ptsTo (sp0 + 0x200#64) .full (ekDecBytes pad7Ek) ∗ R) post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x168#64)
      (ctx ∗ regsOwn rb ∗ ptsToUninit (sp0 + 0x200#64) 384 ∗ ptsTo (sp0 + 0x380#64) .full (leBytes64 576#64) ∗
        ptsToUninit (sp0 + 0x388#64) 1 ∗ ptsTo (sp0 + 0x389#64) .full pad7Ek ∗ R) post := by
  have hu : ptsToUninit (sp0 + 0x200#64) 384 = ekUninitN sp0 0x200 48 := (ekUninitN_eq sp0 48 0x200 (by decide)).symm
  rw [hu]
  have hrb : rb = { rb with sp := sp0, x8 := 2#64 } := by cases rb; dsimp only at hsp hx8; subst hsp hx8; rfl
  rw [hrb]; dsimp only [ekUninitN]
  sym_steps to 0x1c8
  sym_steps to 0x22c
  rw [show BitVec.truncate 8 0#64 = 0#8 from rfl, ← hrb]
  refine reaches_perm_tail hcont ?_
  rw [← ekDec_50atoms_merge sp0 hpad7]; dsimp only [ekBucketAtoms]; simp only [AtomSep.sepConj_emp]; sep_perm

/-! ## 3. Shared Phase Bundle (`Err`, `End`, `Mid2`, `Mid`, `Some`, `Still`) -/

private abbrev NoHdrExitPre (block : BitVec 64 → Nat → SepProp)
    (outPtr sp0 hdrPtr macPtr hdrFullPtr rootPtr macKeyPtr : BitVec 64)
    (rootCap macKeyCap hdrFullCap : Nat) (auth : Authenticator)
    (hdr mac hdrFull outInit480 scratch80 pad7Ek : List (BitVec 8)) (dec' : PolyDecoder) : SepProp :=
  ptsTo outPtr .full outInit480 ∗
  ptsTo (sp0 + 0x8#64) .full (leBytes64 macKeyPtr) ∗
  ptsTo (sp0 + 0x10#64) .full (leBytes64 hdrFullPtr) ∗
  ptsTo (sp0 + 0x20#64) .full (vecHdrBytes rootCap rootPtr auth.rootKey.length ++ vecHdrBytes macKeyCap macKeyPtr auth.macKey.length) ∗
  PolyDecoderOwn block (sp0 + 0x58#64) .full dec' ∗
  ptsTo (sp0 + 0x200#64) .full (ekDecBytes pad7Ek) ∗
  ptsTo (sp0 + 0x390#64) .full scratch80 ∗
  ptsTo hdrPtr .full hdr ∗ block hdrPtr 64 ∗
  (if mac.length = 0 then emp else ptsTo macPtr .full mac ∗ block macPtr mac.length) ∗
  SpqrByteVecBufOwn block rootCap rootPtr auth.rootKey ∗
  SpqrByteVecBufOwn block macKeyCap macKeyPtr auth.macKey ∗
  SpqrByteVecBufOwn block hdrFullCap hdrFullPtr hdrFull

section NoHdrPhases
variable {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (hpl : SpqrRecvPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded noHdrRecvHdrChunkAtom pl)
  (deps : SpqrRecvDeps F K onExit pl ctx m)
include hpl hcode deps

/-! ### 3a. `Err(.macVerifyFailed)` Path (`0x434..0x4dc`) -/

private theorem no_hdr_err_434_reaches
    (outPtr sp0 hdrPtr macPtr hdrFullPtr rootPtr macKeyPtr : BitVec 64)
    (rootCap macKeyCap hdrFullCap : Nat)
    (auth : Authenticator) (hdr mac hdrFull outInit480 scratch80 pad7Ek : List (BitVec 8))
    (dec' : PolyDecoder) (pa sa stackCap : Nat)
    (hout_bnd : outPtr.toNat + 0x1e0 ≤ 2 ^ 64) (hout_len : outInit480.length = 0x1e0)
    (hsp_al : sp0.toNat % 16 = 0) (hsp_bnd : sp0.toNat + 0x610 ≤ 2 ^ 64)
    (hscr_len : scratch80.length = 0x50) (hpad7_ek : pad7Ek.length = 7)
    (hhdr64 : hdr.length = 64) (hhdr_nz : hdrPtr ≠ 0#64)
    (hmac_le : mac.length ≤ 32) (hmac_nz : macPtr ≠ 0#64)
    (hr_le : auth.rootKey.length ≤ rootCap) (hr_cap : rootCap < 2 ^ 63) (hr_nz : rootPtr ≠ 0#64) (hr_bnd : rootPtr.toNat + rootCap ≤ 2 ^ 64)
    (hm_le : auth.macKey.length ≤ macKeyCap) (hm_cap : macKeyCap < 2 ^ 63) (hm_nz : macKeyPtr ≠ 0#64) (hm_bnd : macKeyPtr.toNat + macKeyCap ≤ 2 ^ 64)
    (hhf_le : hdrFull.length ≤ hdrFullCap) (hhf_cap : hdrFullCap < 2 ^ 63) (hhf_nz : hdrFullPtr ≠ 0#64) (hhf_bnd : hdrFullPtr.toNat + hdrFullCap ≤ 2 ^ 64)
    (hsn_dealloc : deps.deallocSN ≤ stackCap) (hsn_drop : deps.dropSortedSet16SN ≤ stackCap)
    {rb : MachineRegs} {post : BitVec 64 → SepProp} (R : SepProp)
    (hsp : rb.sp = sp0) (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = BitVec.ofNat 64 hdrFullCap)
    (hx22 : rb.x22 = BitVec.ofNat 64 mac.length) (hx23 : rb.x23 = macPtr) (hx25 : rb.x25 = hdrPtr)
    (hcont : ∀ (rb' : MachineRegs) (pa' : Nat), rb'.sp = sp0 → SimdEq rb rb' → pa ≤ pa' →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4dc#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow sp0 stackCap ∗ NoHdrRecvHdrResOwn (F := F) m.Block outPtr .full (.error (.err .macVerifyFailed)) ∗
          NoHdrExitStackOwn sp0 ∗ m.Heap pa' sa ∗ R) post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x434#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 stackCap ∗
        NoHdrExitPre m.Block outPtr sp0 hdrPtr macPtr hdrFullPtr rootPtr macKeyPtr rootCap macKeyCap hdrFullCap auth hdr mac hdrFull outInit480 scratch80 pad7Ek dec' ∗
        m.Heap pa sa ∗ R) post := by
  have _hv440 := hpl.ven_no_hdr 0x440 (by decide); have _hv45c := hpl.ven_no_hdr 0x45c (by decide)
  have _hv470 := hpl.ven_no_hdr 0x470 (by decide); have _hv4a8 := hpl.ven_no_hdr 0x4a8 (by decide)
  unfold NoHdrExitPre
  set auth48 := vecHdrBytes rootCap rootPtr auth.rootKey.length ++ vecHdrBytes macKeyCap macKeyPtr auth.macKey.length
  have hauth48_len : auth48.length = 48 := rfl
  have hdec_bnd : (sp0 + 0x58#64).toNat + 0x190 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 0x58) (n2 := 0x190) (by omega)
  have hek_bnd : (sp0 + 0x200#64).toNat + 0x190 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 0x200) (n2 := 0x190) (by omega)
  let baseMid : SepProp :=
    ptsTo outPtr .full outInit480 ∗ ptsTo (sp0 + 0x8#64) .full (leBytes64 macKeyPtr) ∗
    ptsTo (sp0 + 0x10#64) .full (leBytes64 hdrFullPtr) ∗ ptsTo (sp0 + 0x20#64) .full auth48 ∗
    PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗ ptsTo (sp0 + 0x200#64) .full (ekDecBytes pad7Ek) ∗
    ptsTo (sp0 + 0x390#64) .full scratch80 ∗
    (if mac.length = 0 then emp else ptsTo macPtr .full mac ∗ m.Block macPtr mac.length) ∗
    SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull
  have hat474 : ∀ rb3 : MachineRegs, rb3.sp = sp0 → SimdEq rb rb3 → rb3.x19 = outPtr →
      rb3.x20 = BitVec.ofNat 64 hdrFullCap → rb3.x21 = hdrFullPtr → rb3.x22 = BitVec.ofNat 64 mac.length →
      rb3.x23 = macPtr → rb3.x26 = sp0 + 0x390#64 →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x474#64)
        (ctx ∗ regsOwn rb3 ∗ StackBelow sp0 stackCap ∗ baseMid ∗ m.Heap pa sa ∗ R) post := by
    intro rb3 hsp3 hsimd3 hx19_3 hx20_3 hx21_3 hx22_3 hx23_3 hx26_3; dsimp only [baseMid]
    set out32 := outInit480.take 32
    have hout32_len : out32.length = 32 := List.length_take_of_le (by omega)
    have hout_sp : ptsTo outPtr .full outInit480 = (ptsTo outPtr .full out32 ∗ ptsTo (outPtr + 0x20#64) .full (outInit480.drop 32)) := by
      dsimp only [out32]; conv_lhs => rw [← List.take_append_drop 32 outInit480]
      rw [ptsTo_append (by rw [hout32_len, List.length_drop, hout_len]; omega), hout32_len]
    rw [hout_sp, ekDecBytes_split384 (sp0 + 0x200#64) hpad7_ek]
    have hrb3 : rb3 = { rb3 with sp := sp0, x19 := outPtr, x26 := sp0 + 0x390#64 } := by
      cases rb3; dsimp only at hsp3 hx19_3 hx26_3; subst hsp3 hx19_3 hx26_3; rfl
    rw [hrb3]; sym_steps to 0x490
    set o1 := writeSlice out32 _ _; have ho1 : o1.length = 32 := ws_len hout32_len (by simp)
    set s1 := writeSlice scratch80 _ _; have hs1 : s1.length = 80 := ws_len hscr_len (by simp)
    sym_steps to 0x494
    set scratch80' := writeSlice s1 _ _; have hscr'_len : scratch80'.length = 0x50 := ws_len hs1 (by simp)
    sym_steps to 0x4a0
    set o2 := writeSlice o1 _ _; have ho2 : o2.length = 32 := ws_len ho1 (by simp)
    sym_steps to 0x4a4
    set o3 := writeSlice o2 _ _; have ho3 : o3.length = 32 := ws_len ho2 (by simp)
    sym_steps to 0x4a8
    dsimp only [o1, o2, o3, s1, scratch80'] at hscr'_len ⊢
    let scratch80_fin := writeSlice (writeSlice scratch80 0 (leBytes128 (word128OfBytesLE (readSlice scratch80 32 16) 0)))
      15 (leBytes64 (word64OfBytesLE (readSlice scratch80 47 8) 0))
    obtain ⟨_, hfin_take, hfin_drop_len, hfin_drop0⟩ := macErr_write32_props hout32_len
      (word128OfBytesLE (readSlice scratch80_fin 0 16) 0) (word64OfBytesLE (readSlice scratch80 47 8) 0)
    let final32 := writeSlice (writeSlice (writeSlice (writeSlice out32 8 [3#8]) 0 (leBytes64 0xfffffffffffffffe#64))
      9 (leBytes128 (word128OfBytesLE (readSlice scratch80_fin 0 16) 0))) 24 (leBytes64 (word64OfBytesLE (readSlice scratch80 47 8) 0))
    have hout_err : (ptsTo outPtr .full final32 ∗ ptsTo (outPtr + 0x20#64) .full (outInit480.drop 32)) ⊢
        NoHdrRecvHdrResOwn (F := F) m.Block outPtr .full (.error (.err .macVerifyFailed)) := by
      unfold NoHdrRecvHdrResOwn
      refine Entails.trans ?_ (sepExists_intro _ (outInit480.drop 32))
      refine Entails.trans ?_ (pure_intro_left ⟨hout_bnd, by rw [List.length_drop, hout_len]⟩)
      have hsp32 : ptsTo outPtr .full final32 = (ptsTo outPtr .full (final32.take 8) ∗ ptsTo (outPtr + 8#64) .full (final32.drop 8)) := by
        conv_lhs => rw [← List.take_append_drop 8 final32]
        have ht8 : (final32.take 8).length = 8 := by rw [hfin_take]; rfl
        rw [ptsTo_append (by rw [ht8, hfin_drop_len]; decide), ht8]
      rw [hsp32, hfin_take]
      change (ptsToU64 outPtr .full resultErrNicheWord ∗ ptsTo (outPtr + 8#64) .full (final32.drop 8)) ∗ ptsTo (outPtr + 0x20#64) .full (outInit480.drop 32) ⊢ _
      refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ (ptsTo_macErr_entails_spqrErrorOwn (outPtr + 8#64) (add_ofNat_bound (n1 := 8) (n2 := 0x18) (by omega)) hfin_drop_len hfin_drop0))) ?_
      sep_perm
    sep_rw [ptsTo_ekDecBuckets_entails_sortedSetSliceOwn m.Block 16 (sp0 + 0x200#64) (by omega), hout_err]
    have hpure_drop : sp0 + 0x200#64 = sp0 + 0x200#64 ∧ (sp0 + 0x200#64).toNat + 0x180 ≤ 2 ^ 64 := ⟨rfl, by omega⟩
    sym_call (deps.drop_sorted_set16_ok (sp0 + 0x200#64) ekDec.pts pa sa (by decide))
    have hsimd4 := hsimd3.step_cs hcs (by unfold ChunkedRecvNoHdrBase.simdCallee8; rfl)
    refine reaches_unpack_call_exists fun pa1 hpa1 => ?_
    have hek_tail_bupd : (ptsToUninit (sp0 + 0x200#64) 0x180 ∗ ptsTo ((sp0 + 0x200#64) + 0x180#64) .full (leBytes64 576#64 ++ [0#8] ++ pad7Ek)) ⊢
        |==> ptsToUninit (sp0 + 0x200#64) 0x190 := by
      have hb := Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full ((sp0 + 0x200#64) + 0x180#64) (leBytes64 576#64 ++ [0#8] ++ pad7Ek)))
        (bupd_frame_l (ptsToUninit (sp0 + 0x200#64) 0x180) _)
      have hl16 : (leBytes64 576#64 ++ [0#8] ++ pad7Ek).length = 16 := by simp [hpad7_ek]
      rw [hl16, ptsToUninit_remerge_eq (outCap := 0x190) (by decide) rfl (by decide)] at hb; exact hb
    refine reaches_bupd_in hek_tail_bupd (by sep_cancel; exact Entails.rfl) ?_
    refine reaches_perm_tail
      (no_hdr_cleanup_4ac_reaches hpl hcode deps sp0 hdrFullPtr hdrFullCap hdrFull dec' pa1 sa stackCap macPtr mac
        hsp_al hdec_bnd hmac_le hmac_nz hhf_le hhf_cap hhf_nz hhf_bnd hsn_dealloc hsn_drop
        (NoHdrRecvHdrResOwn (F := F) m.Block outPtr .full (.error (.err .macVerifyFailed)) ∗
          ptsTo (sp0 + 0x8#64) .full (leBytes64 macKeyPtr) ∗ ptsTo (sp0 + 0x10#64) .full (leBytes64 hdrFullPtr) ∗
          ptsTo (sp0 + 0x20#64) .full auth48 ∗ ptsToUninit (sp0 + 0x200#64) 0x190 ∗ ptsTo (sp0 + 0x390#64) .full scratch80_fin ∗ R)
        rfl hx22_3 hx23_3 hx20_3 hx21_3 fun rb5 pa2 hsp5 hsimd5 hpa2 =>
        reaches_bupd_in (stack5_bupd_exit sp0 (b8 := leBytes64 macKeyPtr) (b10 := leBytes64 hdrFullPtr) (b20 := auth48) (leBytes64_len _) (leBytes64_len _) hauth48_len hscr'_len)
          (by sep_cancel; exact Entails.rfl)
          (reaches_perm_tail (hcont rb5 pa2 hsp5 (hsimd4.step_simd hsimd5) (Nat.le_trans hpa1 hpa2)) (by sep_perm)))
      (by sep_perm)
  have hat460 : ∀ rb2 : MachineRegs, rb2.sp = sp0 → SimdEq rb rb2 → rb2.x19 = outPtr →
      rb2.x20 = BitVec.ofNat 64 hdrFullCap → rb2.x21 = hdrFullPtr → rb2.x22 = BitVec.ofNat 64 mac.length →
      rb2.x23 = macPtr → rb2.x26 = sp0 + 0x390#64 →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x460#64)
        (ctx ∗ regsOwn rb2 ∗ StackBelow sp0 stackCap ∗ baseMid ∗ SpqrByteVecBufOwn m.Block macKeyCap macKeyPtr auth.macKey ∗ m.Heap pa sa ∗ R) post := by
    intro rb2 hsp2 hsimd2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx26_2; dsimp only [baseMid]
    have hrb2 : rb2 = { rb2 with sp := sp0 } := by cases rb2; dsimp only at hsp2; subst hsp2; rfl
    rw [hrb2]; sym_steps
    have hx1_mc := readSlice_auth48_24 rootCap rootPtr auth.rootKey.length macKeyCap macKeyPtr auth.macKey.length
    by_cases hmc0 : macKeyCap = 0
    · subst hmc0; sym_branch hbr_mc
      · rw [show SpqrByteVecBufOwn m.Block 0 macKeyPtr auth.macKey = emp from rfl]
        exact reaches_perm_tail (hat474 _ rfl hsimd2.trans_rfl hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx26_2) (by dsimp only [baseMid]; sep_perm)
      · exfalso; rw [hx1_mc] at hbr_mc; simp at hbr_mc
    · sym_branch hbr_mc
      · exfalso; rw [hx1_mc] at hbr_mc; exact bv64_ofNat_ne_zero (by omega) (by omega) (beq_iff_eq.mp hbr_mc)
      · refine reaches_bupd_in (spqrByteVecBufOwn_dealloc_bupd m.Block hmc0 hm_le hm_bnd) (by sep_cancel; exact Entails.rfl) ?_
        sym_steps
        have hpure_f : word64OfBytesLE (readSlice (leBytes64 macKeyPtr) 0 8) 0 = macKeyPtr ∧ macKeyPtr ≠ 0#64 := ⟨readSlice_leBytes64_0 macKeyPtr, hm_nz⟩
        sym_call (deps.dealloc_no_refund_ok macKeyPtr macKeyCap pa sa)
        exact reaches_perm_tail (hat474 _ rfl (hsimd2.step_cs hcs).trans_rfl hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx26_2) (by dsimp only [baseMid]; sep_perm)
  refine reaches_bupd_in (bupd_ptsTo_uninit hdrPtr hhdr64) (by sep_cancel; exact Entails.rfl) ?_
  have hrb_sp : rb = { rb with sp := sp0 } := by cases rb; dsimp only at hsp; subst hsp; rfl
  rw [hrb_sp]; sym_steps
  have hpure_f0 : rb.x25 = hdrPtr ∧ hdrPtr ≠ 0#64 := ⟨hx25, hhdr_nz⟩
  sym_call (deps.dealloc_no_refund_ok hdrPtr 64 pa sa)
  have hc_hf := hcs; sym_steps
  have hx1_rc := readSlice_auth48_0 rootCap rootPtr auth.rootKey.length (vecHdrBytes macKeyCap macKeyPtr auth.macKey.length)
  by_cases hrc0 : rootCap = 0
  · subst hrc0; sym_branch hbr_rc
    · rw [show SpqrByteVecBufOwn m.Block 0 rootPtr auth.rootKey = emp from rfl]
      exact reaches_perm_tail (hat460 _ rfl ((SimdEq.refl rb).step_cs hc_hf).trans_rfl hx19 hx20 rfl hx22 hx23 rfl) (by dsimp only [baseMid]; sep_perm)
    · exfalso; rw [hx1_rc] at hbr_rc; simp at hbr_rc
  · sym_branch hbr_rc
    · exfalso; rw [hx1_rc] at hbr_rc; exact bv64_ofNat_ne_zero (by omega) (by omega) (beq_iff_eq.mp hbr_rc)
    · refine reaches_bupd_in (spqrByteVecBufOwn_dealloc_bupd m.Block hrc0 hr_le hr_bnd) (by sep_cancel; exact Entails.rfl) ?_
      sym_steps
      have hpure_f1 : word64OfBytesLE (readSlice auth48 8 8) 0 = rootPtr ∧ rootPtr ≠ 0#64 := ⟨readSlice_auth48_8 rootCap rootPtr auth.rootKey.length _, hr_nz⟩
      sym_call (deps.dealloc_no_refund_ok rootPtr rootCap pa sa)
      exact reaches_perm_tail (hat460 _ rfl (((SimdEq.refl rb).step_cs hc_hf).step_cs hcs).trans_rfl hx19 hx20 rfl hx22 hx23 rfl) (by dsimp only [baseMid]; sep_perm)

/-! ### 3b. `Ok(.done)` Path (`0x4fc..0x584` -> `0x4dc`) -/

private theorem no_hdr_done_4fc_reaches
    (outPtr sp0 hdrPtr macPtr hdrFullPtr rootPtr macKeyPtr : BitVec 64)
    (ep : Epoch) (rootCap macKeyCap hdrFullCap : Nat)
    (auth : Authenticator) (hdr mac hdrFull outInit480 scratch80 pad7Ek : List (BitVec 8))
    (dec' : PolyDecoder) (pa sa stackCap : Nat)
    (hout_bnd : outPtr.toNat + 0x1e0 ≤ 2 ^ 64) (hout_len : outInit480.length = 0x1e0)
    (hsp_al : sp0.toNat % 16 = 0) (hsp_bnd : sp0.toNat + 0x610 ≤ 2 ^ 64)
    (hscr_len : scratch80.length = 0x50) (hpad7_ek : pad7Ek.length = 7)
    (hhdr64 : hdr.length = 64) (hhdr_nz : hdrPtr ≠ 0#64) (hhdr_bnd : hdrPtr.toNat + 64 ≤ 2 ^ 64)
    (hmac_le : mac.length ≤ 32) (hmac_nz : macPtr ≠ 0#64)
    (hr_le : auth.rootKey.length ≤ rootCap) (hr_cap : rootCap < 2 ^ 63) (hr_nz : rootPtr ≠ 0#64) (hr_bnd : rootPtr.toNat + rootCap ≤ 2 ^ 64)
    (hm_le : auth.macKey.length ≤ macKeyCap) (hm_cap : macKeyCap < 2 ^ 63) (hm_nz : macKeyPtr ≠ 0#64) (hm_bnd : macKeyPtr.toNat + macKeyCap ≤ 2 ^ 64)
    (hhf_le : hdrFull.length ≤ hdrFullCap) (hhf_cap : hdrFullCap < 2 ^ 63) (hhf_nz : hdrFullPtr ≠ 0#64) (hhf_bnd : hdrFullPtr.toNat + hdrFullCap ≤ 2 ^ 64)
    (hsn_mc : 16 ≤ stackCap) (hsn_dealloc : deps.deallocSN ≤ stackCap) (hsn_drop : deps.dropSortedSet16SN ≤ stackCap)
    {rb : MachineRegs} {post : BitVec 64 → SepProp} (R : SepProp)
    (hsp : rb.sp = sp0) (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = BitVec.ofNat 64 hdrFullCap)
    (hx22 : rb.x22 = BitVec.ofNat 64 mac.length) (hx23 : rb.x23 = macPtr) (hx24 : rb.x24 = ep) (hx25 : rb.x25 = hdrPtr)
    (hcont : ∀ (rb' : MachineRegs) (pa' : Nat), rb'.sp = sp0 → SimdEq rb rb' → pa ≤ pa' →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4dc#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow sp0 stackCap ∗ NoHdrRecvHdrResOwn m.Block outPtr .full (doneRes F auth hdr ep) ∗
          NoHdrExitStackOwn sp0 ∗ m.Heap pa' sa ∗ R) post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4fc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 stackCap ∗
        NoHdrExitPre m.Block outPtr sp0 hdrPtr macPtr hdrFullPtr rootPtr macKeyPtr rootCap macKeyCap hdrFullCap auth hdr mac hdrFull outInit480 scratch80 pad7Ek dec' ∗
        m.Heap pa sa ∗ R) post := by
  have _hv57c := hpl.ven_no_hdr 0x57c (by decide)
  unfold NoHdrExitPre
  set auth48 := vecHdrBytes rootCap rootPtr auth.rootKey.length ++ vecHdrBytes macKeyCap macKeyPtr auth.macKey.length
  have hauth48_len : auth48.length = 48 := rfl
  have hdec_bnd : (sp0 + 0x58#64).toNat + 0x190 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 0x58) (n2 := 0x190) (by omega)
  set out48 := outInit480.take 48; have hout48_len : out48.length = 48 := List.length_take_of_le (by omega)
  have hout_sp : ptsTo outPtr .full outInit480 = (ptsTo outPtr .full out48 ∗ ptsTo (outPtr + 0x30#64) .full (outInit480.drop 48)) := by
    dsimp only [out48]; conv_lhs => rw [← List.take_append_drop 48 outInit480]
    rw [ptsTo_append (by rw [hout48_len, List.length_drop, hout_len]; omega), hout48_len]
  have hout_bupd : ptsTo (outPtr + 0x30#64) .full (outInit480.drop 48) ⊢
      |==> (ptsToUninit (outPtr + 0x30#64) 16 ∗ ptsToUninit (outPtr + 0x40#64) 16 ∗
        ptsToUninit (outPtr + 0x50#64) 8 ∗ ptsToUninit (outPtr + 0x58#64) 1 ∗ ptsToUninit (outPtr + 0x59#64) 391) := by
    have hb := bupd_ptsTo_uninit (outPtr + 0x30#64) (by rw [List.length_drop, hout_len] : (outInit480.drop 48).length = 432)
    have hsp432 : ptsToUninit (outPtr + 0x30#64) 432 = (ptsToUninit (outPtr + 0x30#64) 16 ∗ ptsToUninit (outPtr + 0x40#64) 16 ∗
        ptsToUninit (outPtr + 0x50#64) 8 ∗ ptsToUninit (outPtr + 0x58#64) 1 ∗ ptsToUninit (outPtr + 0x59#64) 391) := by
      simpa only [uninitList] using uninitList_split outPtr 0x30 [16, 16, 8, 1, 391] 432 (by decide) rfl (by decide)
    rw [← hsp432]; exact hb
  rw [hout_sp]
  refine reaches_bupd_in hout_bupd (by sep_cancel; exact Entails.rfl) ?_
  have hrb : rb = { rb with sp := sp0, x19 := outPtr, x24 := ep, x25 := hdrPtr } := by
    cases rb; dsimp only at hsp hx19 hx24 hx25; subst hsp hx19 hx24 hx25; rfl
  rw [hrb]; sym_steps to 0x520
  set s1 := writeSlice scratch80 _ _; have hs1 : s1.length = 80 := ws_len hscr_len (by simp)
  sym_steps to 0x524
  have hx9_rc := readSlice_auth48_0 rootCap rootPtr auth.rootKey.length (vecHdrBytes macKeyCap macKeyPtr auth.macKey.length)
  obtain ⟨hrc_ne, hrc_a1⟩ := cap_cmn_one_false hr_cap
  sym_branch hbr_niche
  · exfalso; rw [hx9_rc] at hbr_niche; simp [vecNoneNicheWord] at hbr_niche hrc_ne hrc_a1
    try exact hrc_ne hbr_niche
    try exact hrc_a1 hbr_niche
  · have hsp20_al : (sp0 + 0x20#64).toNat % 16 = 0 := by
      have ha : (sp0 + 0x20#64).toNat = sp0.toNat + 32 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change sp0.toNat + 32 < 2 ^ 64; omega)]; rfl
      omega
    have horr9 : (sp0 + 0x20#64) ||| 9#64 = sp0 + 0x29#64 := by rw [align16_orr_nine hsp20_al, BitVec.add_assoc]; rfl
    sym_steps to 0x538; set o1 := writeSlice out48 _ _; have ho1 : o1.length = 48 := ws_len hout48_len (by simp)
    sym_steps to 0x544; simp only [horr9, show BitVec.zeroExtend 64 (BitVec.truncate 32 9#64) = 9#64 from rfl]
    set o2 := writeSlice o1 _ _; have ho2 : o2.length = 48 := ws_len ho1 (by simp)
    sym_steps to 0x550; set o3 := writeSlice o2 _ _; have ho3 : o3.length = 48 := ws_len ho2 (by simp)
    sym_steps to 0x568; set o4 := writeSlice o3 _ _; have ho4 : o4.length = 48 := ws_len ho3 (by simp)
    sym_steps to 0x57c; dsimp only [o1, o2, o3, o4, s1]
    simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 391#64) = 391#64 from rfl]
    have hshuf : writeSlice (writeSlice (writeSlice (writeSlice (writeSlice out48 0
        (leBytes64 (word64OfBytesLE (readSlice auth48 0 8) 0))) 32 (leBytes128 (word128OfBytesLE (readSlice auth48 32 16) 0)))
        8 ([((((readSlice auth48 8 1).getD 0 0#8).zeroExtend 64).truncate 8)])) 9 (leBytes128 (word128OfBytesLE (readSlice auth48 9 16) 0)))
        24 (leBytes64 (word64OfBytesLE (readSlice auth48 24 8) 0)) = auth48 := by
      rw [leBytes64_word64_readSlice8 (by omega), leBytes128_word128_readSlice16 (by omega), byte_zext_trunc_readSlice1 (by omega),
          leBytes128_word128_readSlice16 (by omega), leBytes64_word64_readSlice8 (by omega)]
      exact done_auth_shuffle_eq hauth48_len hout48_len
    rw [hshuf]
    have hek_len : (ekDecBytes pad7Ek).length = 400 := ekDecBytes_length hpad7_ek
    have hek9_sp : ptsTo (sp0 + 0x200#64) .full (ekDecBytes pad7Ek) =
        (ptsTo (sp0 + 0x200#64) .full ((ekDecBytes pad7Ek).take 9) ∗ ptsTo (sp0 + 0x209#64) .full ((ekDecBytes pad7Ek).drop 9)) := by
      conv_lhs => rw [← List.take_append_drop 9 (ekDecBytes pad7Ek)]
      have ht9 : ((ekDecBytes pad7Ek).take 9).length = 9 := List.length_take_of_le (by omega)
      rw [ptsTo_append (by rw [ht9, List.length_drop, hek_len]; decide), ht9]; simp only [BitVec.add_assoc]; rfl
    rw [hek9_sp]
    let scratch80' := writeSlice (writeSlice scratch80 32 (leBytes128 (word128OfBytesLE (readSlice auth48 9 16) 0) ++ leBytes128 (word128OfBytesLE (readSlice auth48 25 16) 0)))
      63 (leBytes64 (word64OfBytesLE (readSlice auth48 40 8) 0))
    have hscr'_len : scratch80'.length = 0x50 := by
      have hs1' : (writeSlice scratch80 32 (leBytes128 (word128OfBytesLE (readSlice auth48 9 16) 0) ++ leBytes128 (word128OfBytesLE (readSlice auth48 25 16) 0))).length = 80 :=
        ws_len hscr_len (by simp)
      exact ws_len hs1' (by simp)
    have hd391 : ((ekDecBytes pad7Ek).drop 9).length = 391 := by rw [List.length_drop, hek_len]
    have hdst_bnd : (outPtr + 0x59#64).toNat + 391 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 0x59) (n2 := 391) (by omega)
    have hsrc_bnd : (sp0 + 0x209#64).toNat + 391 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 0x209) (n2 := 391) (by omega)
    have hpure_mc : outPtr + 0x59#64 = outPtr + 0x59#64 ∧ sp0 + 0x209#64 = sp0 + 0x209#64 ∧
        (391#64 : BitVec 64).toNat = ((ekDecBytes pad7Ek).drop 9).length ∧
        (outPtr + 0x59#64).toNat + ((ekDecBytes pad7Ek).drop 9).length ≤ 2 ^ 64 ∧
        (sp0 + 0x209#64).toNat + ((ekDecBytes pad7Ek).drop 9).length ≤ 2 ^ 64 :=
      ⟨rfl, rfl, hd391.symm, by omega, by omega⟩
    sym_call (deps.memcpy_ok .full ((ekDecBytes pad7Ek).drop 9))
    have hc_mc := hcs
    simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) = 64#64 from rfl,
      show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)) = 2#8 from rfl]
    have hpack := out_done_pack (F := F) m.Block outPtr hdrPtr rootPtr macKeyPtr ep rootCap macKeyCap auth hdr pad7Ek
      hout_bnd hhdr64 hhdr_nz hhdr_bnd hr_le hr_cap hr_nz hr_bnd hm_le hm_cap hm_nz hm_bnd hpad7_ek
    have hek_uninit : (ptsTo (sp0 + 0x200#64) .full ((ekDecBytes pad7Ek).take 9) ∗ ptsTo (sp0 + 0x209#64) .full ((ekDecBytes pad7Ek).drop 9)) ⊢
        |==> ptsToUninit (sp0 + 0x200#64) 0x190 := by
      rw [← hek9_sp]; exact bupd_ptsTo_uninit (sp0 + 0x200#64) hek_len
    refine reaches_bupd_in hek_uninit (by sep_rw [hpack]; sep_cancel; exact Entails.rfl) ?_
    let doneRest : SepProp :=
      NoHdrRecvHdrResOwn m.Block outPtr .full (doneRes F auth hdr ep) ∗
      ptsTo (sp0 + 0x8#64) .full (leBytes64 macKeyPtr) ∗ ptsTo (sp0 + 0x10#64) .full (leBytes64 hdrFullPtr) ∗
      ptsTo (sp0 + 0x20#64) .full auth48 ∗ ptsToUninit (sp0 + 0x200#64) 0x190 ∗ ptsTo (sp0 + 0x390#64) .full scratch80' ∗ R
    have finishDone : ∀ (rb2 : MachineRegs) (pa' : Nat), rb2.sp = sp0 → SimdEq rb rb2 → pa ≤ pa' →
        Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4dc#64)
          (ctx ∗ regsOwn rb2 ∗ StackBelow sp0 stackCap ∗ ptsToUninit (sp0 + 0x58#64) 0x190 ∗ m.Heap pa' sa ∗ doneRest) post := fun rb2 pa' hsp2 hsimd2 hpa' =>
      reaches_bupd_in (stack5_bupd_exit sp0 (b8 := leBytes64 macKeyPtr) (b10 := leBytes64 hdrFullPtr) (b20 := auth48) rfl rfl hauth48_len hscr'_len)
        (by dsimp only [doneRest]; sep_cancel; exact Entails.rfl)
        (reaches_perm_tail (hcont rb2 pa' hsp2 hsimd2 hpa') (by sep_perm))
    by_cases hm0 : mac.length = 0
    · have hx22_0 : rb.x22 = 0#64 := by simp [hx22, hm0]
      simp only [hm0, ↓reduceIte]; sym_branch hbr_m
      · exfalso; rw [hx22_0] at hbr_m; simp at hbr_m
      · sym_steps 1
        exact reaches_perm_tail
          (no_hdr_cleanup_4c0_reaches hpl hcode deps sp0 hdrFullPtr hdrFullCap hdrFull dec' pa sa stackCap
            hsp_al hdec_bnd hhf_le hhf_cap hhf_nz hhf_bnd hsn_dealloc hsn_drop doneRest rfl hx20 rfl
            fun rb2 pa' hsp2 hsimd2 hpa' => finishDone rb2 pa' hsp2 (((SimdEq.refl rb).step_cs hc_mc).step_simd hsimd2) hpa')
          (by dsimp only [doneRest]; sep_perm)
    · have hx22_nz : rb.x22 ≠ 0#64 := by rw [hx22]; exact bv64_ofNat_ne_zero (by omega) (by omega)
      simp only [hm0, ↓reduceIte]; sym_branch hbr_m
      · exact reaches_perm_tail
          (no_hdr_cleanup_4b0_reaches hpl hcode deps sp0 hdrFullPtr hdrFullCap hdrFull dec' pa sa stackCap macPtr mac
            hsp_al hdec_bnd hmac_nz hhf_le hhf_cap hhf_nz hhf_bnd hsn_dealloc hsn_drop doneRest rfl hx23 hx20 rfl
            fun rb2 pa' hsp2 hsimd2 hpa' => finishDone rb2 pa' hsp2 (((SimdEq.refl rb).step_cs hc_mc).step_simd hsimd2) hpa')
          (by dsimp only [doneRest]; sep_perm)
      · exfalso; exact hx22_nz (bne_eq_false_iff_eq.mp hbr_m)

/-! ### 3c. Tail-Mid `0x27c..0x434` (`hmac`, `compare`, `is_non_zero`, Outcome Dispatch) -/

set_option maxHeartbeats 400000 in
private theorem no_hdr_mid_27c_reaches
    (outPtr sp0 hdrPtr macPtr hdrFullPtr rootPtr macKeyPtr : BitVec 64)
    (rootCap macKeyCap hdrFullCap : Nat)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (hdr mac hdrFull outInit480 scratch80 pad7Ek : List (BitVec 8))
    (dec' : PolyDecoder) (pa1 sa1 stackCap : Nat)
    (hout_bnd : outPtr.toNat + 0x1e0 ≤ 2 ^ 64) (hout_len : outInit480.length = 0x1e0)
    (hsp_al : sp0.toNat % 16 = 0) (hsp_bnd : sp0.toNat + 0x670 ≤ 2 ^ 64)
    (hscr_len : scratch80.length = 0x50) (hpad7_ek : pad7Ek.length = 7)
    (hhdr64 : hdr.length = 64) (hhdr_nz : hdrPtr ≠ 0#64) (hhdr_bnd : hdrPtr.toNat + 64 ≤ 2 ^ 64)
    (hmac_eq : mac.length = hdrFull.length - 64) (hmac_le : mac.length ≤ 32)
    (hmac_nz : macPtr ≠ 0#64) (hmac_bnd : mac.length = 0 ∨ macPtr.toNat + mac.length ≤ 2 ^ 64)
    (hhf_ge : 64 ≤ hdrFull.length)
    (hr_le : self.uc.auth.rootKey.length ≤ rootCap) (hr_cap : rootCap < 2 ^ 63) (hr_nz : rootPtr ≠ 0#64) (hr_bnd : rootPtr.toNat + rootCap ≤ 2 ^ 64)
    (hm_lt32 : self.uc.auth.macKey.length < 2 ^ 32) (hm_le : self.uc.auth.macKey.length ≤ macKeyCap) (hm_cap : macKeyCap < 2 ^ 63)
    (hm_nz : macKeyPtr ≠ 0#64) (hm_bnd : macKeyPtr.toNat + macKeyCap ≤ 2 ^ 64)
    (hhf_le : hdrFull.length ≤ hdrFullCap) (hhf_cap : hdrFullCap < 2 ^ 63) (hhf_nz : hdrFullPtr ≠ 0#64) (hhf_bnd : hdrFullPtr.toNat + hdrFullCap ≤ 2 ^ 64)
    (hpa_hmac : deps.hmacPhysNeed ≤ pa1) (hsa_hmac : deps.hmacSlotsNeed ≤ sa1)
    (hsn_mc : 16 ≤ stackCap) (hsn_hmac : deps.hmacSN ≤ stackCap) (hsn_dealloc : deps.deallocSN ≤ stackCap) (hsn_drop : deps.dropSortedSet16SN ≤ stackCap)
    (hok_eq : compare_prefix mac ((hmacWith F self.uc.auth.macKey (Authenticator.hdrLabel ++ toBEBytes 8 ep ++ hdr)).take 32) = 0#8 →
      self.recv_hdr_chunk ep chunk = doneRes F self.uc.auth hdr ep)
    (herr_eq : compare_prefix mac ((hmacWith F self.uc.auth.macKey (Authenticator.hdrLabel ++ toBEBytes 8 ep ++ hdr)).take 32) ≠ 0#8 →
      self.recv_hdr_chunk ep chunk = errMacRes F)
    {rb : MachineRegs} {post : BitVec 64 → SepProp} (R : SepProp)
    (hsp : rb.sp = sp0) (hx29 : rb.x29 = sp0 + 0x610#64) (hx19 : rb.x19 = outPtr)
    (hx20 : rb.x20 = BitVec.ofNat 64 hdrFullCap) (hx21 : rb.x21 = macPtr) (hx22 : rb.x22 = BitVec.ofNat 64 mac.length)
    (hx23 : rb.x23 = BitVec.ofNat 64 self.uc.auth.macKey.length) (hx24 : rb.x24 = ep) (hx25 : rb.x25 = hdrPtr)
    (hx26 : rb.x26 = BitVec.ofNat 64 hdrFull.length) (hx27 : rb.x27 = macKeyPtr)
    (hcont : ∀ (rb' : MachineRegs) (pa' sa' : Nat), rb'.sp = sp0 → SimdEq rb rb' →
      pa1 - deps.hmacPhysNeed ≤ pa' → sa1 - deps.hmacSlotsNeed ≤ sa' →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4dc#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow sp0 stackCap ∗ NoHdrRecvHdrResOwn m.Block outPtr .full (self.recv_hdr_chunk ep chunk) ∗
          NoHdrExitStackOwn sp0 ∗ ptsToUninit (sp0 + 0x50#64) 8 ∗ ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗ m.Heap pa' sa' ∗ R) post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x27c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 stackCap ∗
        ptsTo outPtr .full outInit480 ∗ ptsToUninit (sp0 + 0x8#64) 8 ∗ ptsTo (sp0 + 0x10#64) .full (leBytes64 hdrFullPtr) ∗
        ptsTo (sp0 + 0x20#64) .full (vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length ++ vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length) ∗
        ptsTo (sp0 + 0x50#64) .full (leBytes64 self.uc.epoch) ∗ PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
        ptsTo (sp0 + 0x200#64) .full (ekDecBytes pad7Ek) ∗ ptsTo (sp0 + 0x390#64) .full scratch80 ∗
        ptsTo (sp0 + 0x5a8#64) .full (leBytes64 ep) ∗
        SpqrByteVecOwn m.Block (sp0 + 0x5b0#64) .full (Authenticator.hdrLabel ++ toBEBytes 8 ep ++ hdr) ∗
        ptsToU64 (sp0 + 0x5c8#64) .full (pl.atomAddr hdrLabelAtom.id) ∗ ptsToU64 (sp0 + 0x5d0#64) .full 33#64 ∗
        ptsToU64 (sp0 + 0x5d8#64) .full (sp0 + 0x5f8#64) ∗ ptsToU64 (sp0 + 0x5e0#64) .full 8#64 ∗
        ptsToU64 (sp0 + 0x5e8#64) .full hdrPtr ∗ ptsToU64 (sp0 + 0x5f0#64) .full 64#64 ∗
        ptsTo (sp0 + 0x5f8#64) .full (toBEBytes 8 ep) ∗ ptsTo hdrPtr .full hdr ∗ m.Block hdrPtr 64 ∗
        (if mac.length = 0 then emp else ptsTo macPtr .full mac ∗ m.Block macPtr mac.length) ∗
        SpqrByteVecBufOwn m.Block rootCap rootPtr self.uc.auth.rootKey ∗
        SpqrByteVecBufOwn m.Block macKeyCap macKeyPtr self.uc.auth.macKey ∗
        SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull ∗ m.Heap pa1 sa1 ∗ R) post := by
  have _hv2a0 := hpl.ven_no_hdr 0x2a0 (by decide); have _hv2b4 := hpl.ven_no_hdr 0x2b4 (by decide)
  have _hv410 := hpl.ven_no_hdr 0x410 (by decide); have _hv428 := hpl.ven_no_hdr 0x428 (by decide)
  let macData := Authenticator.hdrLabel ++ toBEBytes 8 ep ++ hdr
  have hmacData_len : macData.length = 105 := by
    dsimp only [macData]; have hlbl : Authenticator.hdrLabel.length = 33 := by decide
    have hbe : (toBEBytes 8 ep).length = 8 := by simp [toBEBytes]
    rw [List.length_append, List.length_append, hlbl, hbe, hhdr64]
  refine reaches_unpack_vec_in m.Block (sp0 + 0x5b0#64) macData (by sep_cancel; exact Entails.rfl)
    fun concatCap concatPtr _ hcat_le hcat_cap hcat_nz hcat_bnd => ?_
  have hv_cat_len : (vecHdrBytes concatCap concatPtr macData.length).length = 24 := rfl
  have hu64_bupd : (ptsToU64 (sp0 + 0x5c8#64) .full (pl.atomAddr hdrLabelAtom.id) ∗ ptsToU64 (sp0 + 0x5d0#64) .full 33#64 ∗
      ptsToU64 (sp0 + 0x5d8#64) .full (sp0 + 0x5f8#64)) ⊢ |==> ptsToUninit (sp0 + 0x5c8#64) 24 := by
    have hb := u64x3_bupd_uninit24 (sp0 + 0x5c8#64) (pl.atomAddr hdrLabelAtom.id) 33#64 (sp0 + 0x5f8#64)
    simp only [BitVec.add_assoc] at hb; exact hb
  refine reaches_bupd_in hu64_bupd (by sep_cancel; exact Entails.rfl) ?_
  rw [spqrByteVecBufOwn_split m.Block hcat_le, spqrByteVecBufOwn_split m.Block hm_le]
  have hrb : rb = { rb with sp := sp0, x29 := sp0 + 0x610#64, x23 := BitVec.ofNat 64 self.uc.auth.macKey.length, x27 := macKeyPtr } := by
    cases rb; dsimp only at hsp hx29 hx23 hx27; subst hsp hx29 hx23 hx27; rfl
  rw [hrb]; sym_steps to 0x2a0
  obtain ⟨hcat_ptr, hcat_len⟩ := readSlice_vecHdr_8_pair concatCap concatPtr macData.length
  have h5c8_al8 : (sp0 + 0x5c8#64).toNat % 8 = 0 := by
    have ha : (sp0 + 0x5c8#64).toNat = sp0.toNat + 0x5c8 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change sp0.toNat + 1480 < 2 ^ 64; omega)]; rfl
    omega
  have h5c8_bnd : (sp0 + 0x5c8#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 0x5c8) (n2 := 24) (by omega)
  have h5c8_sub : sp0 + 0x610#64 + (-0x48#64 : BitVec 64) = sp0 + 0x5c8#64 := by rw [BitVec.add_assoc]; rfl
  simp only [BitVec.sub_eq_add_neg, h5c8_sub, hcat_ptr, hcat_len]
  have hpure_hmac : (0#64 : BitVec 64).truncate 8 = 0#8 ∧ self.uc.auth.macKey.length < 2 ^ 32 ∧ macData.length < 2 ^ 32 ∧
      macKeyPtr.toNat + self.uc.auth.macKey.length ≤ 2 ^ 64 ∧ concatPtr.toNat + macData.length ≤ 2 ^ 64 ∧
      (sp0 + 0x5c8#64).toNat % 8 = 0 ∧ (sp0 + 0x5c8#64).toNat + 24 ≤ 2 ^ 64 ∧ deps.hmacPhysNeed ≤ pa1 ∧ deps.hmacSlotsNeed ≤ sa1 :=
    ⟨rfl, hm_lt32, by omega, by omega, by omega, h5c8_al8, h5c8_bnd, hpa_hmac, hsa_hmac⟩
  sym_call (deps.hmac_ok (sp0 + 0x5c8#64) macKeyPtr concatPtr .full .full self.uc.auth.macKey macData pa1 sa1)
  have hsimd_h := (SimdEq.refl rb).step_cs hcs
  refine reaches_unpack_call_exists2 fun paH saH ⟨hpaH, hsaH⟩ => ?_
  have hfold_cat := (spqrByteVecBufOwn_split m.Block (bufPtr := concatPtr) hcat_le).symm
  have hfold_mk := (spqrByteVecBufOwn_split m.Block (bufPtr := macKeyPtr) hm_le).symm
  have hcat_nz_cap : concatCap ≠ 0 := by omega
  sym_steps to 0x2a8
  have hx1_cat := readSlice_vecHdr_0 concatCap concatPtr macData.length
  sym_branch hbr_cat
  · exfalso; rw [hx1_cat] at hbr_cat; exact bv64_ofNat_ne_zero (by omega) (by omega) (beq_iff_eq.mp hbr_cat)
  · refine reaches_bupd_in (spqrByteVecBufOwn_dealloc_bupd m.Block hcat_nz_cap hcat_le hcat_bnd)
      (by sep_rw [Entails.of_eq hfold_mk]; rw [← hfold_cat]; sep_cancel; exact Entails.rfl) ?_
    sym_steps to 0x2b4; rw [hx1_cat]
    have hpure_fcat : concatPtr = concatPtr ∧ concatPtr ≠ 0#64 := ⟨rfl, hcat_nz⟩
    sym_call (deps.dealloc_no_refund_ok concatPtr concatCap paH saH)
    have hsimd_fc := hsimd_h.step_cs hcs
    let cmac := (hmacWith F self.uc.auth.macKey macData).take 32
    have hcmac_len : cmac.length = 32 := by dsimp only [cmac]; simp [CryptoVerification.LibsignalSpqrV1.length_hmacWith]
    refine reaches_unpack_vec_in m.Block (sp0 + 0x5c8#64) cmac (by sep_cancel; exact Entails.rfl)
      fun cmacCap cmacPtr _ hcm_le hcm_cap hcm_nz hcm_bnd => ?_
    have hv_cm_len : (vecHdrBytes cmacCap cmacPtr cmac.length).length = 24 := rfl
    rw [spqrByteVecBufOwn_split m.Block hcm_le]; sym_steps to 0x2c0
    have hx28_cmac := readSlice_vecHdr_8 cmacCap cmacPtr cmac.length
    have h5c8_sp : ptsTo (sp0 + 0x5c8#64) .full (vecHdrBytes cmacCap cmacPtr cmac.length) =
        (ptsTo (sp0 + 0x5c8#64) .full (leBytes64 (BitVec.ofNat 64 cmacCap) ++ leBytes64 cmacPtr) ∗
          ptsTo ((sp0 + 0x610#64) - 0x38#64) .full (leBytes64 32#64)) := by
      rw [hcmac_len]; unfold vecHdrBytes; rw [ptsTo_append (by simp)]
      rw [show (sp0 + 0x610#64) - 0x38#64 = (sp0 + 0x5c8#64) + 16#64 by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]; rfl]
      simp only [List.length_append, leBytes64_len]
    have hmac_sp_if : (if mac.length = 0 then emp else ptsTo macPtr .full mac ∗ m.Block macPtr mac.length) =
        ((if mac.length = 0 then emp else ptsTo macPtr .full mac) ∗ (if mac.length = 0 then emp else m.Block macPtr mac.length)) := by
      by_cases hm0 : mac.length = 0 <;> simp [hm0]
    rw [h5c8_sp, hmac_sp_if]
    apply reaches_perm_tail
    swap
    · sep_rw [show (ptsTo ((sp0 + 0x610#64) - 0x38#64) .full (leBytes64 32#64) ∗
          (if mac.length = 0 then emp else ptsTo macPtr .full mac) ∗ ptsTo cmacPtr .full cmac) ⊢ _ from Entails.rfl]
      exact Entails.rfl
    · apply no_hdr_compare_reaches hcode mac cmac hmac_le hcmac_len macPtr cmacPtr hmac_bnd (by omega)
      · exact hx22
      · exact hx26.trans (congrArg (BitVec.ofNat 64) (by omega))
      · exact hx21
      · exact hx28_cmac
      intro rb_cmp hcs_cmp hx0_cmp
      have hsimd_cmp := hsimd_fc.step_cs hcs_cmp
      have hrb_cmp : rb_cmp = { rb_cmp with sp := sp0, x19 := rb.x19, x20 := rb.x20, x22 := rb.x22, x23 := macPtr, x24 := rb.x24, x25 := rb.x25, x28 := cmacPtr, x29 := sp0 + 0x610#64 } := by
        have ⟨hsp', h19', h20', h22', h23', h24', h25', h28', h29'⟩ :=
          (⟨hcs_cmp.sp_eq, hcs_cmp.x19_eq, hcs_cmp.x20_eq, hcs_cmp.x22_eq, hcs_cmp.x23_eq.trans hx21,
            hcs_cmp.x24_eq, hcs_cmp.x25_eq, hcs_cmp.x28_eq.trans hx28_cmac, hcs_cmp.x29_eq⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
        cases rb_cmp; dsimp only at hsp' h19' h20' h22' h23' h24' h25' h28' h29'
        subst hsp' h19' h20' h22' h23' h24' h25' h28' h29'; rfl
      have hx0_cmp' : ({ rb_cmp with sp := sp0, x19 := rb.x19, x20 := rb.x20, x22 := rb.x22, x23 := macPtr, x24 := rb.x24, x25 := rb.x25, x28 := cmacPtr, x29 := sp0 + 0x610#64 } : MachineRegs).x0.truncate 8 =
          xorOrBytes mac cmac 0#8 := hx0_cmp
      rw [hrb_cmp]; sym_call deps.is_non_zero_ok
      have hsimd_inz := hsimd_cmp.step_cs hcs
      refine reaches_pull_pure fun hx0_inz => ?_
      rw [hx0_inz.trans (by rw [hx0_cmp', ← compare_prefix_eq_xorOrBytes])]
      have hcm_nz_cap : cmacCap ≠ 0 := by omega
      sep_rw [Entails.of_eq h5c8_sp.symm, Entails.of_eq hmac_sp_if.symm]
      have _ : (vecHdrBytes cmacCap cmacPtr cmac.length).length = 24 := hv_cm_len
      sym_steps to 0x41c
      have hx1_cm := readSlice_vecHdr_0 cmacCap cmacPtr cmac.length
      sym_branch hbr_cm
      · exfalso; rw [hx1_cm] at hbr_cm; exact bv64_ofNat_ne_zero (by omega) (by omega) (beq_iff_eq.mp hbr_cm)
      · have hfold_cm := (spqrByteVecBufOwn_split m.Block (bufPtr := cmacPtr) hcm_le).symm
        refine reaches_bupd_in (spqrByteVecBufOwn_dealloc_bupd m.Block hcm_nz_cap hcm_le hcm_bnd)
          (by rw [← hfold_cm]; sep_cancel; exact Entails.rfl) ?_
        sym_steps to 0x428; rw [hx1_cm]
        have hpure_fcm : cmacPtr = cmacPtr ∧ cmacPtr ≠ 0#64 := ⟨rfl, hcm_nz⟩
        sym_call (deps.dealloc_no_refund_ok cmacPtr cmacCap paH saH)
        have hsimd_fcm := hsimd_inz.step_cs hcs
        have hbe8_len : (toBEBytes 8 ep).length = 8 := by simp [toBEBytes]
        refine reaches_bupd_in (temp_slots_bupd_uninit sp0 (leBytes64_len self.uc.epoch) (leBytes64_len ep)
            (vecHdrBytes_length concatCap concatPtr macData.length) (vecHdrBytes_length cmacCap cmacPtr cmac.length)
            (leBytes64_len 8#64) (leBytes64_len hdrPtr) (leBytes64_len 64#64) hbe8_len) (by sep_cancel; exact Entails.rfl) ?_
        sym_steps to 0x430
        by_cases hcmp0 : compare_prefix mac cmac = 0#8
        · sym_branch hbr_res
          · rw [hok_eq hcmp0] at hcont
            exact reaches_perm_tail
              (no_hdr_done_4fc_reaches hpl hcode deps outPtr sp0 hdrPtr macPtr hdrFullPtr rootPtr macKeyPtr ep
                rootCap macKeyCap hdrFullCap self.uc.auth hdr mac hdrFull outInit480 scratch80 pad7Ek dec'
                paH saH stackCap hout_bnd hout_len hsp_al (by omega) hscr_len hpad7_ek
                hhdr64 hhdr_nz hhdr_bnd hmac_le hmac_nz hr_le hr_cap hr_nz hr_bnd hm_le hm_cap hm_nz hm_bnd
                hhf_le hhf_cap hhf_nz hhf_bnd hsn_mc hsn_dealloc hsn_drop
                (ptsToUninit (sp0 + 0x50#64) 8 ∗ ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗ R)
                rfl hx19 hx20 hx22 rfl hx24 hx25 fun rb_fin pa_fin hsp_fin hsimd_fin hpa_fin =>
                reaches_perm_tail (hcont rb_fin pa_fin saH hsp_fin (hsimd_fcm.step_simd hsimd_fin) (Nat.le_trans hpaH hpa_fin) hsaH) (by sep_perm))
              (by unfold NoHdrExitPre; sep_perm)
          · exfalso; rw [hcmp0] at hbr_res; simp at hbr_res
        · sym_branch hbr_res
          · exfalso; exact hcmp0 (tst_w_ff_eq_zero (beq_iff_eq.mp hbr_res))
          · rw [herr_eq hcmp0] at hcont
            exact reaches_perm_tail
              (no_hdr_err_434_reaches hpl hcode deps outPtr sp0 hdrPtr macPtr hdrFullPtr rootPtr macKeyPtr
                rootCap macKeyCap hdrFullCap self.uc.auth hdr mac hdrFull outInit480 scratch80 pad7Ek dec'
                paH saH stackCap hout_bnd hout_len hsp_al (by omega) hscr_len hpad7_ek
                hhdr64 hhdr_nz hmac_le hmac_nz hr_le hr_cap hr_nz hr_bnd hm_le hm_cap hm_nz hm_bnd
                hhf_le hhf_cap hhf_nz hhf_bnd hsn_dealloc hsn_drop
                (ptsToUninit (sp0 + 0x50#64) 8 ∗ ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗ R)
                rfl hx19 hx20 hx22 rfl hx25 fun rb_fin pa_fin hsp_fin hsimd_fin hpa_fin =>
                reaches_perm_tail (hcont rb_fin pa_fin saH hsp_fin (hsimd_fcm.step_simd hsimd_fin) (Nat.le_trans hpaH hpa_fin) hsaH) (by sep_perm))
              (by unfold NoHdrExitPre; sep_perm)

/-! ### 3d. Entry-Mid `0x140..0x27c` (`hdr` Copy, `ekDec` Init, `slice::concat`) -/

private theorem no_hdr_mid_140_reaches (hro_hdr : ctx ⊢ RODataAtomLoaded hdrLabelAtom pl)
    (outPtr sp0 hdrPtr macPtr hdrFullPtr rootPtr macKeyPtr : BitVec 64)
    (rootCap macKeyCap hdrFullCap : Nat)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (hdr mac hdrFull : List (BitVec 8))
    (dec' : PolyDecoder) (pa0 sa0 stackCap : Nat)
    (hep : ep = self.uc.epoch) (hout_bnd : outPtr.toNat + 0x1e0 ≤ 2 ^ 64)
    (hsp_al : sp0.toNat % 16 = 0) (hsp_bnd : sp0.toNat + 0x670 ≤ 2 ^ 64)
    (hhdr64 : hdr.length = 64) (hhdr_nz : hdrPtr ≠ 0#64) (hhdr_bnd : hdrPtr.toNat + 64 ≤ 2 ^ 64)
    (hhf_eq : hdrFull = hdr ++ mac) (hmac_eq : mac.length = hdrFull.length - 64) (hmac_le : mac.length ≤ 32)
    (hmac_nz : macPtr ≠ 0#64) (hmac_bnd : mac.length = 0 ∨ macPtr.toNat + mac.length ≤ 2 ^ 64) (hhf_ge : 64 ≤ hdrFull.length)
    (hr_le : self.uc.auth.rootKey.length ≤ rootCap) (hr_cap : rootCap < 2 ^ 63) (hr_nz : rootPtr ≠ 0#64) (hr_bnd : rootPtr.toNat + rootCap ≤ 2 ^ 64)
    (hm_lt32 : self.uc.auth.macKey.length < 2 ^ 32) (hm_le : self.uc.auth.macKey.length ≤ macKeyCap) (hm_cap : macKeyCap < 2 ^ 63)
    (hm_nz : macKeyPtr ≠ 0#64) (hm_bnd : macKeyPtr.toNat + macKeyCap ≤ 2 ^ 64)
    (hhf_le : hdrFull.length ≤ hdrFullCap) (hhf_cap : hdrFullCap < 2 ^ 63) (hhf_nz : hdrFullPtr ≠ 0#64) (hhf_bnd : hdrFullPtr.toNat + hdrFullCap ≤ 2 ^ 64)
    (hpa_need : mallocPhysCost 105 + deps.hmacPhysNeed ≤ pa0) (hsa_need : mallocSlotsCost 105 + deps.hmacSlotsNeed ≤ sa0)
    (hsn_mc : 16 ≤ stackCap) (hsn_cat3 : deps.concat3SN ≤ stackCap) (hsn_hmac : deps.hmacSN ≤ stackCap)
    (hsn_dealloc : deps.deallocSN ≤ stackCap) (hsn_drop : deps.dropSortedSet16SN ≤ stackCap)
    (hok_eq : compare_prefix mac ((hmacWith F self.uc.auth.macKey (Authenticator.hdrLabel ++ toBEBytes 8 ep ++ hdr)).take 32) = 0#8 →
      self.recv_hdr_chunk ep chunk = doneRes F self.uc.auth hdr ep)
    (herr_eq : compare_prefix mac ((hmacWith F self.uc.auth.macKey (Authenticator.hdrLabel ++ toBEBytes 8 ep ++ hdr)).take 32) ≠ 0#8 →
      self.recv_hdr_chunk ep chunk = errMacRes F)
    {rb : MachineRegs} {post : BitVec 64 → SepProp} (R : SepProp)
    (hsp : rb.sp = sp0) (hx29 : rb.x29 = sp0 + 0x610#64) (hx0 : rb.x0 = hdrPtr)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = BitVec.ofNat 64 hdrFullCap) (hx21 : rb.x21 = hdrFullPtr)
    (hx22 : rb.x22 = BitVec.ofNat 64 mac.length) (hx23 : rb.x23 = macPtr) (hx24 : rb.x24 = ep)
    (hx26 : rb.x26 = BitVec.ofNat 64 hdrFull.length)
    (hcont : ∀ (rb' : MachineRegs) (pa' sa' : Nat), rb'.sp = sp0 → SimdEq rb rb' →
      pa0 - (mallocPhysCost 105 + deps.hmacPhysNeed) ≤ pa' → sa0 - (mallocSlotsCost 105 + deps.hmacSlotsNeed) ≤ sa' →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4dc#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow sp0 stackCap ∗ NoHdrRecvHdrResOwn m.Block outPtr .full (self.recv_hdr_chunk ep chunk) ∗
          NoHdrExitStackOwn sp0 ∗ ptsToUninit (sp0 + 0x50#64) 8 ∗ ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗ m.Heap pa' sa' ∗ R) post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x140#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 stackCap ∗ ptsToUninit outPtr 0x1e0 ∗
        ptsToUninit (sp0 + 0x8#64) 8 ∗ ptsToUninit (sp0 + 0x10#64) 8 ∗
        ptsTo (sp0 + 0x20#64) .full (vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length ++ vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length) ∗
        ptsTo (sp0 + 0x50#64) .full (leBytes64 self.uc.epoch) ∗ PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
        ptsToUninit (sp0 + 0x200#64) 0x190 ∗ ptsToUninit (sp0 + 0x390#64) 0x50 ∗ ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗
        ptsToUninit hdrPtr 64 ∗ m.Block hdrPtr 64 ∗
        (if mac.length = 0 then emp else ptsTo macPtr .full mac ∗ m.Block macPtr mac.length) ∗
        SpqrByteVecBufOwn m.Block rootCap rootPtr self.uc.auth.rootKey ∗
        SpqrByteVecBufOwn m.Block macKeyCap macKeyPtr self.uc.auth.macKey ∗
        SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull ∗ m.Heap pa0 sa0 ∗ R) post := by
  have _hv278 := hpl.ven_no_hdr 0x278 (by decide)
  rw [uninitList_split sp0 0x200 [384, 8, 1, 7] 0x190 (by decide) rfl (by decide),
      uninitList_split sp0 0x5a8 [8, 24, 16, 16, 8, 16] 0x58 (by decide) rfl (by decide)]
  dsimp only [uninitList]
  refine reaches_materialize_4th outPtr 0x1e0 fun outInit480 hout_len => ?_
  refine reaches_perm_tail ?_ (by sep_rw [show (StackBelow sp0 stackCap ∗ ptsToUninit (sp0 + 0x389#64) 7 ∗ ptsToUninit (sp0 + 0x390#64) 0x50) ⊢ _ from Entails.rfl]; exact Entails.rfl)
  refine reaches_materialize_4th (sp0 + 0x389#64) 7 fun pad7Ek hpad7_ek => ?_
  refine reaches_materialize_5th (sp0 + 0x390#64) 0x50 fun scratch80 hscr_len => ?_
  rw [spqrByteVecBufOwn_split m.Block hhf_le]
  have hhf_sp : ptsTo hdrFullPtr .full hdrFull = (ptsTo hdrFullPtr .full hdr ∗ ptsTo (hdrFullPtr + 64#64) .full mac) := by
    rw [hhf_eq, ptsTo_append (by rw [hhdr64]; omega), hhdr64]
  rw [hhf_sp]
  have hrb : rb = { rb with sp := sp0, x29 := sp0 + 0x610#64, x0 := hdrPtr, x19 := outPtr, x20 := BitVec.ofNat 64 hdrFullCap, x21 := hdrFullPtr, x22 := BitVec.ofNat 64 mac.length, x23 := macPtr, x24 := ep, x26 := BitVec.ofNat 64 hdrFull.length } := by
    cases rb; dsimp only at hsp hx29 hx0 hx19 hx20 hx21 hx22 hx23 hx24 hx26
    subst hsp hx29 hx0 hx19 hx20 hx21 hx22 hx23 hx24 hx26; rfl
  rw [hrb]
  sym_steps to 0x14c; rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 576#64) = 576#64 from rfl]
  sym_steps to 0x15c; rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = 2#64 from rfl]
  sym_steps to 0x168
  have hfold_hf : (ptsTo hdrFullPtr .full hdr ∗ ptsTo (hdrFullPtr + 64#64) .full mac ∗
      if hdrFullCap = 0 then emp else ptsToUninit (hdrFullPtr + BitVec.ofNat 64 hdrFull.length) (hdrFullCap - hdrFull.length) ∗ m.Block hdrFullPtr hdrFullCap) =
      SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull := by
    rw [← AtomSep.sepConj_assoc, ← hhf_sp]; exact (spqrByteVecBufOwn_split m.Block hhf_le).symm
  apply reaches_perm_tail
  swap
  · sep_rw [Entails.of_eq (hdr64_copy_merge hdrPtr hhdr64), Entails.of_eq hfold_hf]
    sep_rw [show (ptsToUninit (sp0 + 0x200#64) 384 ∗ ptsTo (sp0 + 0x380#64) .full (leBytes64 576#64) ∗
        ptsToUninit (sp0 + 0x388#64) 1 ∗ ptsTo (sp0 + 0x389#64) .full pad7Ek) ⊢ _ from Entails.rfl]
    exact Entails.rfl
  refine ekDec_init_168_reaches hcode sp0 hsp_al hpad7_ek _ _ rfl rfl ?_
  sym_steps to 0x230
  have hx9_ep : word64OfBytesLE (readSlice (leBytes64 self.uc.epoch) 0 8) 0 = ep := by
    rw [readSlice_leBytes64_0, hep]
  sym_branch hbr_ep
  · exfalso
    try rw [hx9_ep] at hbr_ep
    try rw [hep] at hbr_ep
    simp at hbr_ep
  · have _ : (vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length ++ vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length).length = 48 := rfl
    sym_steps to 0x278
    simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 3#64) = 3#64 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 33#64) = 33#64 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) = 64#64 from rfl,
      show sp0 + 0x610#64 - 0x18#64 = sp0 + 0x5f8#64 by bv_omega,
      show sp0 + 0x610#64 - 0x60#64 = sp0 + 0x5b0#64 by bv_omega,
      show sp0 + 0x610#64 - 0x48#64 = sp0 + 0x5c8#64 by bv_omega]
    obtain ⟨hm_ptr_pair, hm_len_pair⟩ := readSlice_vecHdr_8_pair macKeyCap macKeyPtr self.uc.auth.macKey.length
    have h32_eq : readSlice (vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length ++
        vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length) 32 16 =
        readSlice (vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length) 8 16 := by
      unfold readSlice
      rw [List.drop_append, vecHdrBytes_length, List.drop_eq_nil_of_le (by rw [vecHdrBytes_length]; decide), List.nil_append]
    rw [h32_eq, hm_ptr_pair, hm_len_pair]
    have hro_ent : ctx ⊢ ⌜(pl.atomAddr hdrLabelAtom.id).toNat + Authenticator.hdrLabel.length ≤ 2 ^ 64⌝ ∗
        (ctx ∗ ptsTo (pl.atomAddr hdrLabelAtom.id) .discarded Authenticator.hdrLabel) := by
      refine Entails.trans (Entails.of_eq (pers_dup ctx)) (Entails.trans (sepConj_mono_right _ (Entails.trans hro_hdr (roDataAtomLoaded_ptsTo_bounds (atom := hdrLabelAtom)))) ?_)
      rw [hdrLabelAtom_bytes]
      refine Entails.trans (Entails.of_eq (AtomSep.sepConj_left_comm _ _ _)) (pure_sepConj_elim_left fun ⟨_, hb48⟩ => ?_)
      have hsz : Authenticator.hdrLabel.length = hdrLabelAtom.size := by decide
      exact pure_sepConj_intro_left (by omega) Entails.rfl
    refine Reaches.mono_pre (Entails.trans (sepConj_mono_left _ hro_ent) (Entails.of_eq (AtomSep.sepConj_assoc _ _ _))) (Reaches.pure_left fun hlbl_bnd => ?_)
    have h5c8_p : ∀ (aid : AtomSep.ObjLink.AtomId), aid = hdrLabelAtom.id →
        ptsTo (sp0 + 0x5c8#64) .full (leBytes64 (pl.atomAddr aid) ++ leBytes64 33#64) =
          (ptsToU64 (sp0 + 0x5c8#64) .full (pl.atomAddr hdrLabelAtom.id) ∗ ptsToU64 (sp0 + 0x5d0#64) .full (BitVec.ofNat 64 Authenticator.hdrLabel.length)) := by
      rintro _ rfl; unfold ptsToU64; rw [show BitVec.ofNat 64 Authenticator.hdrLabel.length = 33#64 from rfl, ptsTo_append (by simp)]
      simp only [leBytes64_len, BitVec.add_assoc]; rfl
    have h5d8_p : ptsTo (sp0 + 0x5d8#64) .full (leBytes64 (sp0 + 0x5f8#64) ++ leBytes64 8#64) =
        (ptsToU64 (sp0 + 0x5d8#64) .full (sp0 + 0x5f8#64) ∗ ptsToU64 (sp0 + 0x5e0#64) .full (BitVec.ofNat 64 (toBEBytes 8 ep).length)) := by
      unfold ptsToU64; rw [show BitVec.ofNat 64 (toBEBytes 8 ep).length = 8#64 by simp [toBEBytes], ptsTo_append (by simp)]
      simp only [leBytes64_len, BitVec.add_assoc]; rfl
    have h5f0_p : ptsTo (sp0 + 0x5f0#64) .full (leBytes64 64#64 ++ leBytes64 (rev64 ep)) =
        (ptsToU64 (sp0 + 0x5f0#64) .full (BitVec.ofNat 64 hdr.length) ∗ ptsTo (sp0 + 0x5f8#64) .full (toBEBytes 8 ep)) := by
      unfold ptsToU64; rw [show BitVec.ofNat 64 hdr.length = 64#64 by rw [hhdr64], ptsTo_append (by simp), leBytes64_rev64_eq_toBEBytes8]
      simp only [leBytes64_len, BitVec.add_assoc]; rfl
    have htot105 : Authenticator.hdrLabel.length + (toBEBytes 8 ep).length + hdr.length = 105 := by
      have h1 : Authenticator.hdrLabel.length = 33 := by decide
      have h2 : (toBEBytes 8 ep).length = 8 := by simp [toBEBytes]
      rw [h1, h2, hhdr64]
    have hopt_p : optAllocPhysCost (Authenticator.hdrLabel.length + (toBEBytes 8 ep).length + hdr.length) = mallocPhysCost 105 := by rw [htot105]; rfl
    have hopt_s : optAllocSlotsCost (Authenticator.hdrLabel.length + (toBEBytes 8 ep).length + hdr.length) = mallocSlotsCost 105 := by rw [htot105]; rfl
    have h5e8_u64 : ptsTo (sp0 + 0x5e8#64) .full (leBytes64 hdrPtr) = ptsToU64 (sp0 + 0x5e8#64) .full hdrPtr := rfl
    rw [show BitVec.ofNat 64 (1448 + 8) = 0x5b0#64 from rfl,
      show BitVec.ofNat 64 (1448 + 8 + 24) = 0x5c8#64 from rfl,
      show BitVec.ofNat 64 (1448 + 8 + 24 + 16) = 0x5d8#64 from rfl,
      show BitVec.ofNat 64 (1448 + 8 + 24 + 16 + 16) = 0x5e8#64 from rfl,
      show BitVec.ofNat 64 (1448 + 8 + 24 + 16 + 16 + 8) = 0x5f0#64 from rfl,
      h5c8_p Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_140AtomId rfl, h5d8_p, h5e8_u64, h5f0_p]
    have hcode_full : (ctx ∗ ptsTo (pl.atomAddr hdrLabelAtom.id) .discarded Authenticator.hdrLabel) ⊢ CodeAtomLoaded noHdrRecvHdrChunkAtom pl := Entails.trans (by sep_cancel) hcode
    have hctx_full : (ctx ∗ ptsTo (pl.atomAddr hdrLabelAtom.id) .discarded Authenticator.hdrLabel) ⊢ ctx := by sep_cancel
    have hdrop_lbl : ptsTo (pl.atomAddr hdrLabelAtom.id) .discarded Authenticator.hdrLabel ⊢ emp := AtomSep.affine_elim _
    have hpure_cat3 : (sp0 + 0x5b0#64).toNat + 24 ≤ 2 ^ 64 ∧ (sp0 + 0x5c8#64).toNat + 48 ≤ 2 ^ 64 ∧
        (pl.atomAddr hdrLabelAtom.id).toNat + Authenticator.hdrLabel.length ≤ 2 ^ 64 ∧
        (sp0 + 0x5f8#64).toNat + (toBEBytes 8 ep).length ≤ 2 ^ 64 ∧ hdrPtr.toNat + hdr.length ≤ 2 ^ 64 ∧
        Authenticator.hdrLabel.length + (toBEBytes 8 ep).length + hdr.length ≤ MAX_MALLOC_REQ ∧
        optAllocPhysCost (Authenticator.hdrLabel.length + (toBEBytes 8 ep).length + hdr.length) ≤ pa0 ∧
        optAllocSlotsCost (Authenticator.hdrLabel.length + (toBEBytes 8 ep).length + hdr.length) ≤ sa0 :=
      ⟨add_ofNat_bound (n1 := 0x5b0) (n2 := 24) (by omega), add_ofNat_bound (n1 := 0x5c8) (n2 := 48) (by omega),
       hlbl_bnd, by rw [show (toBEBytes 8 ep).length = 8 by simp [toBEBytes]]; exact add_ofNat_bound (n1 := 0x5f8) (n2 := 8) (by omega),
       by rw [hhdr64]; exact hhdr_bnd, by rw [htot105]; unfold MAX_MALLOC_REQ; decide, by rw [hopt_p]; omega, by rw [hopt_s]; omega⟩
    sym_call (deps.slice_concat3_ok (sp0 + 0x5b0#64) (sp0 + 0x5c8#64) (pl.atomAddr hdrLabelAtom.id) (sp0 + 0x5f8#64) hdrPtr
      .full .discarded .full .full Authenticator.hdrLabel (toBEBytes 8 ep) hdr pa0 sa0)
    have hc_cat3 := hcs
    refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_left _ hdrop_lbl)) ?_
    rw [AtomSep.emp_sepConj, hopt_p, hopt_s]
    apply reaches_perm_tail
    · apply no_hdr_mid_27c_reaches hpl hcode deps outPtr sp0 hdrPtr macPtr hdrFullPtr rootPtr macKeyPtr rootCap macKeyCap hdrFullCap
        self ep chunk hdr mac hdrFull outInit480 scratch80 pad7Ek dec' (pa0 - mallocPhysCost 105) (sa0 - mallocSlotsCost 105) stackCap
        hout_bnd hout_len hsp_al hsp_bnd hscr_len hpad7_ek hhdr64 hhdr_nz hhdr_bnd hmac_eq hmac_le hmac_nz hmac_bnd hhf_ge
        hr_le hr_cap hr_nz hr_bnd hm_lt32 hm_le hm_cap hm_nz hm_bnd hhf_le hhf_cap hhf_nz hhf_bnd (by omega) (by omega)
        hsn_mc hsn_hmac hsn_dealloc hsn_drop hok_eq herr_eq R
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · intro rb_fin pa_fin sa_fin hsp_fin hsimd_fin hpa_fin hsa_fin
        exact hcont rb_fin pa_fin sa_fin hsp_fin
          (((SimdEq.refl rb).step_cs hc_cat3 (by unfold ChunkedRecvNoHdrBase.simdCallee8; rfl)).step_simd hsimd_fin (by unfold ChunkedRecvNoHdrBase.simdCallee8; rfl)) (by omega) (by omega)
    · try sep_rw [hdrop_lbl]
      rw [show BitVec.ofNat 64 Authenticator.hdrLabel.length = 33#64 from rfl,
          show BitVec.ofNat 64 (toBEBytes 8 ep).length = 8#64 by simp [toBEBytes],
          show BitVec.ofNat 64 hdr.length = 64#64 by rw [hhdr64]]
      sep_perm

/-! ### 3e. `StillReceiving` Branch (`0x0b4..0x0f8` -> `0x4dc`) -/

theorem no_hdr_still_b4_reaches
    (outPtr selfPtr sp0 rootPtr macKeyPtr : BitVec 64) (rootCap macKeyCap : Nat)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (dec' : PolyDecoder) (decInitBs tail16Opt : List (BitVec 8)) (pa2 sa2 stackCap : Nat)
    (hres_eq : self.recv_hdr_chunk ep chunk = stillRes F self.uc dec') (hwf' : DecoderRecvWf dec')
    (hout_bnd : outPtr.toNat + 0x1e0 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 0x1c8 ≤ 2 ^ 64)
    (hsp_al : sp0.toNat % 16 = 0) (hsp_bnd : sp0.toNat + 0x670 ≤ 2 ^ 64)
    (hdecInit_len : decInitBs.length = 0x190) (htail16Opt_len : tail16Opt.length = 16)
    (hr_le : self.uc.auth.rootKey.length ≤ rootCap) (hr_cap : rootCap < 2 ^ 63) (hr_nz : rootPtr ≠ 0#64) (hr_bnd : rootPtr.toNat + rootCap ≤ 2 ^ 64)
    (hm_le : self.uc.auth.macKey.length ≤ macKeyCap) (hm_cap : macKeyCap < 2 ^ 63) (hm_nz : macKeyPtr ≠ 0#64) (hm_bnd : macKeyPtr.toNat + macKeyCap ≤ 2 ^ 64)
    (hsn_mc : 16 ≤ stackCap) {rb : MachineRegs} {post : BitVec 64 → SepProp} (R : SepProp)
    (hsp : rb.sp = sp0) (hx19 : rb.x19 = outPtr) (hx21 : rb.x21 = selfPtr) (hx22 : rb.x22 = sp0 + 0x390#64)
    (hcont : ∀ rb' : MachineRegs, rb'.sp = sp0 → SimdEq rb rb' →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4dc#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow sp0 stackCap ∗ NoHdrRecvHdrResOwn m.Block outPtr .full (self.recv_hdr_chunk ep chunk) ∗
          ptsToUninit selfPtr 0x1c8 ∗ ptsToUninit sp0 0x610 ∗ m.Heap pa2 sa2 ∗ R) post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0xb4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 stackCap ∗ PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
        ptsToUninit outPtr 0x1e0 ∗
        ptsTo selfPtr .full (vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length ++ vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length) ∗
        ptsTo (selfPtr + 0x30#64) .full (leBytes64 self.uc.epoch) ∗ ptsTo (selfPtr + 0x38#64) .full decInitBs ∗
        ptsTo sp0 .full (leBytes64 0#64) ∗ ptsToUninit (sp0 + 0x8#64) 8 ∗ ptsToUninit (sp0 + 0x10#64) 8 ∗
        ptsTo (sp0 + 0x18#64) .full (leBytes64 ep) ∗
        ptsTo (sp0 + 0x20#64) .full (vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length ++ vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length) ∗
        ptsTo (sp0 + 0x50#64) .full (leBytes64 self.uc.epoch) ∗ ptsToU64 (sp0 + 0x1e8#64) .full vecNoneNicheWord ∗
        ptsTo (sp0 + 0x1f0#64) .full tail16Opt ∗ ptsToUninit (sp0 + 0x200#64) 0x190 ∗ ptsToUninit (sp0 + 0x390#64) 0x50 ∗
        ptsToUninit (sp0 + 0x3e0#64) 0x1c8 ∗ ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗ ptsToUninit (sp0 + 0x600#64) 16 ∗
        SpqrByteVecBufOwn m.Block rootCap rootPtr self.uc.auth.rootKey ∗
        SpqrByteVecBufOwn m.Block macKeyCap macKeyPtr self.uc.auth.macKey ∗ m.Heap pa2 sa2 ∗ R) post := by
  have _hvc4 := hpl.ven_no_hdr 0xc4 (by decide); have _hvf4 := hpl.ven_no_hdr 0xf4 (by decide)
  set auth48 := vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length ++ vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length
  have hauth48_len : auth48.length = 48 := rfl
  refine reaches_reloc_4th (relocatable_polyDecoderOwn m.Block dec') (add_ofNat_bound (n1 := 0x58) (n2 := 0x190) (by omega))
    fun dec'Bs Hdec' hdec'_len hdec'_rec => ?_
  rw [uninitList0_split outPtr [8, 456, 16] 0x1e0 (by decide) rfl,
      uninitList_split sp0 0x3e0 [32, 16, 8, 400] 0x1c8 (by decide) rfl (by decide)]
  dsimp only [uninitList]; rw [BitVec.add_zero]
  refine reaches_perm_tail ?_ (by sep_rw [show (StackBelow sp0 stackCap ∗ ptsToUninit (outPtr + 0x1d0#64) 16) ⊢ _ from Entails.rfl]; exact Entails.rfl)
  refine reaches_materialize_4th (outPtr + 0x1d0#64) 16 fun tail16 htail16 => ?_
  have hrb : rb = { rb with sp := sp0, x19 := outPtr, x21 := selfPtr, x22 := sp0 + 0x390#64 } := by
    cases rb; dsimp only at hsp hx19 hx21 hx22; subst hsp hx19 hx21 hx22; rfl
  rw [hrb]; sym_steps to 0xc4
  have h418_bnd := add_ofNat_bound (n1 := 0x418) (n2 := 0x190) (by omega : sp0.toNat + 0x418 + 0x190 ≤ 2 ^ 64)
  have h58_bnd := add_ofNat_bound (n1 := 0x58) (n2 := 0x190) (by omega : sp0.toNat + 0x58 + 0x190 ≤ 2 ^ 64)
  have hpure_mc1 : (400#64 : BitVec 64).toNat = dec'Bs.length ∧ (sp0 + 0x418#64).toNat + dec'Bs.length ≤ 2 ^ 64 ∧ (sp0 + 0x58#64).toNat + dec'Bs.length ≤ 2 ^ 64 :=
    ⟨hdec'_len.symm, by omega, by omega⟩
  sym_call (deps.memcpy_ok .full dec'Bs); have hc_mc1 := hcs
  have _ : auth48.length = 48 := hauth48_len
  sym_steps to 0xf4
  try rw [show ~~~((0#16 : BitVec 16).zeroExtend 64 <<< 0) = vecNoneNicheWord from rfl]
  try rw [show (~~~(0#64 : BitVec 64)) = vecNoneNicheWord from rfl]
  try rw [show (0xffffffffffffffff#64 : BitVec 64) = vecNoneNicheWord from rfl]
  have h3e0_48 := auth48_copy_merge hauth48_len (sp0 + 0x3e0#64) (add_ofNat_bound (n1 := 0x3e0) (n2 := 48) (by omega))
  simp only [BitVec.add_assoc] at h3e0_48
  let full456 := (auth48 ++ leBytes64 self.uc.epoch) ++ dec'Bs
  have hfull456_len : full456.length = 0x1c8 := by dsimp only [full456]; simp [hauth48_len, hdec'_len]
  have h3e0_m : (ptsTo (sp0 + 0x3e0#64) .full auth48 ∗ ptsTo (sp0 + 0x410#64) .full (leBytes64 self.uc.epoch) ∗ ptsTo (sp0 + 0x418#64) .full dec'Bs) =
      ptsTo (sp0 + 0x3e0#64) .full full456 := by
    dsimp only [full456]; conv_rhs => rw [ptsTo_append (by simp [hauth48_len, hdec'_len]), ptsTo_append (by simp [hauth48_len])]
    rw [hauth48_len, List.length_append, hauth48_len, leBytes64_len, AtomSep.sepConj_assoc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq h3e0_48, Entails.of_eq h3e0_m]
  have hout8_bnd := add_ofNat_bound (n1 := 8) (n2 := 0x1c8) (by omega : outPtr.toNat + 8 + 0x1c8 ≤ 2 ^ 64)
  have h3e0_bnd := add_ofNat_bound (n1 := 0x3e0) (n2 := 0x1c8) (by omega : sp0.toNat + 0x3e0 + 0x1c8 ≤ 2 ^ 64)
  have hpure_mc2 : (456#64 : BitVec 64).toNat = full456.length ∧ (outPtr + 8#64).toNat + full456.length ≤ 2 ^ 64 ∧ (sp0 + 0x3e0#64).toNat + full456.length ≤ 2 ^ 64 :=
    ⟨hfull456_len.symm, by omega, by omega⟩
  sym_call (deps.memcpy_ok .full full456); have hc_mc2 := hcs
  sym_steps 1; rw [hres_eq] at hcont
  have hpack := out_still_pack (F := F) m.Block outPtr rootPtr macKeyPtr rootCap macKeyCap self.uc dec'
    hout_bnd htail16 hwf' hr_le hr_cap hr_nz hr_bnd hm_le hm_cap hm_nz hm_bnd hdec'_len hdec'_rec
  have hb_self := self_56_400_bupd_uninit selfPtr self.uc.epoch hauth48_len hdecInit_len
  have hb_1e8 : (ptsToU64 (sp0 + 0x1e8#64) .full vecNoneNicheWord ∗ ptsTo (sp0 + 0x1f0#64) .full tail16Opt) ⊢ |==> ptsToUninit (sp0 + 0x1e8#64) 24 := by
    unfold ptsToU64
    have h1 := bupd_sep (bupd_ptsTo_uninit (sp0 + 0x1e8#64) (leBytes64_len vecNoneNicheWord)) (bupd_ptsTo_uninit (sp0 + 0x1f0#64) htail16Opt_len)
    have hm1 : (ptsToUninit (sp0 + 0x1e8#64) 8 ∗ ptsToUninit (sp0 + 0x1f0#64) 16) = ptsToUninit (sp0 + 0x1e8#64) 24 := by
      simpa only [uninitList] using (uninitList_split sp0 0x1e8 [8, 16] 24 (by decide) rfl (by decide)).symm
    rw [hm1] at h1; exact h1
  have hb_stk : (ptsTo sp0 .full (leBytes64 0#64) ∗ ptsToUninit (sp0 + 0x8#64) 8 ∗ ptsToUninit (sp0 + 0x10#64) 8 ∗
      ptsTo (sp0 + 0x18#64) .full (leBytes64 ep) ∗ ptsTo (sp0 + 0x20#64) .full auth48 ∗ ptsTo (sp0 + 0x50#64) .full (leBytes64 self.uc.epoch) ∗
      ptsTo (sp0 + 0x58#64) .full dec'Bs ∗ ptsToU64 (sp0 + 0x1e8#64) .full vecNoneNicheWord ∗ ptsTo (sp0 + 0x1f0#64) .full tail16Opt ∗
      ptsToUninit (sp0 + 0x200#64) 0x190 ∗ ptsToUninit (sp0 + 0x390#64) 0x50 ∗ ptsTo (sp0 + 0x3e0#64) .full full456 ∗
      ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗ ptsToUninit (sp0 + 0x600#64) 16) ⊢ |==> ptsToUninit sp0 0x610 := by
    sep_rw [bupd_ptsTo_uninit (sp0 + 0x20#64) hauth48_len, bupd_ptsTo_uninit (sp0 + 0x50#64) (leBytes64_len self.uc.epoch),
      bupd_ptsTo_uninit (sp0 + 0x58#64) hdec'_len, hb_1e8, bupd_ptsTo_uninit (sp0 + 0x3e0#64) hfull456_len]
    refine Entails.trans ?_ (full_frame_bupd_610 sp0 (leBytes64_len 0#64) (leBytes64_len ep))
    unfold NoHdrExitStackOwn; sep_perm
  dsimp only [full456, auth48] at hpack hb_self hb_stk ⊢
  refine reaches_bupd_in (bupd_sep hb_self hb_stk) (by sep_rw [hpack]; sep_cancel; exact Entails.rfl) ?_
  exact reaches_perm_tail (hcont _ rfl ((((SimdEq.refl rb).step_cs hc_mc1 (by unfold ChunkedRecvNoHdrBase.simdCallee8; rfl)).step_cs hc_mc2 (by unfold ChunkedRecvNoHdrBase.simdCallee8; rfl)).trans_rfl (by unfold ChunkedRecvNoHdrBase.simdCallee8; rfl))) (by sep_perm)

/-! ### 3f. `Some(hdrFull)` Niche Check, Allocation & Dispatch (`0x088..0x140`, `0x2e8..0x2fc`) -/

theorem no_hdr_opt_some_88_reaches (hro_hdr : ctx ⊢ RODataAtomLoaded hdrLabelAtom pl)
    (outPtr selfPtr sp0 rootPtr macKeyPtr : BitVec 64) (rootCap macKeyCap : Nat)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (dec' : PolyDecoder) (hdrFull decInitBs : List (BitVec 8)) (pa2 sa2 stackCap : Nat)
    (hpan : !(self.recv_hdr_chunk ep chunk).isPanic) (hep : ep = self.uc.epoch)
    (hadd : self.receiving_hdr.addChunk chunk = .ok dec') (hpts_eq : dec'.ptsNeeded = self.receiving_hdr.ptsNeeded)
    (hdec : dec'.decodedMessage = .ok (some hdrFull))
    (hout_bnd : outPtr.toNat + 0x1e0 ≤ 2 ^ 64) (hsp_al : sp0.toNat % 16 = 0) (hsp_bnd : sp0.toNat + 0x670 ≤ 2 ^ 64)
    (hdecInit_len : decInitBs.length = 0x190)
    (hr_le : self.uc.auth.rootKey.length ≤ rootCap) (hr_cap : rootCap < 2 ^ 63) (hr_nz : rootPtr ≠ 0#64) (hr_bnd : rootPtr.toNat + rootCap ≤ 2 ^ 64)
    (hm_le : self.uc.auth.macKey.length ≤ macKeyCap) (hm_cap : macKeyCap < 2 ^ 63) (hm_nz : macKeyPtr ≠ 0#64) (hm_bnd : macKeyPtr.toNat + macKeyCap ≤ 2 ^ 64)
    (hpa2_need : optAllocPhysCost (2 * self.receiving_hdr.ptsNeeded - 64) + mallocPhysCost 64 + mallocPhysCost 105 + deps.hmacPhysNeed ≤ pa2)
    (hsa2_need : optAllocSlotsCost (2 * self.receiving_hdr.ptsNeeded - 64) + mallocSlotsCost 64 + mallocSlotsCost 105 + deps.hmacSlotsNeed ≤ sa2)
    (hsn_mc : 16 ≤ stackCap) (hsn_alloc : deps.allocSN ≤ stackCap) (hsn_cat3 : deps.concat3SN ≤ stackCap)
    (hsn_hmac : deps.hmacSN ≤ stackCap) (hsn_dealloc : deps.deallocSN ≤ stackCap) (hsn_drop : deps.dropSortedSet16SN ≤ stackCap)
    {rb : MachineRegs} {post : BitVec 64 → SepProp} (R : SepProp)
    (hsp : rb.sp = sp0) (hx29 : rb.x29 = sp0 + 0x610#64) (hx19 : rb.x19 = outPtr) (hx24 : rb.x24 = ep)
    (hcont : ∀ (rb_e : MachineRegs) (pa_fin sa_fin : Nat), rb_e.sp = sp0 → SimdEq rb rb_e →
      pa2 - (optAllocPhysCost (2 * self.receiving_hdr.ptsNeeded - 64) + mallocPhysCost 64 + mallocPhysCost 105 + deps.hmacPhysNeed) ≤ pa_fin →
      sa2 - (optAllocSlotsCost (2 * self.receiving_hdr.ptsNeeded - 64) + mallocSlotsCost 64 + mallocSlotsCost 105 + deps.hmacSlotsNeed) ≤ sa_fin →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4dc#64)
        (ctx ∗ regsOwn rb_e ∗ StackBelow sp0 stackCap ∗ NoHdrRecvHdrResOwn m.Block outPtr .full (self.recv_hdr_chunk ep chunk) ∗
          ptsToUninit selfPtr 0x1c8 ∗ ptsToUninit sp0 0x610 ∗ m.Heap pa_fin sa_fin ∗ R) post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x88#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 stackCap ∗ SpqrByteVecOwn m.Block (sp0 + 0x1e8#64) .full hdrFull ∗
        PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗ m.Heap pa2 sa2 ∗ ptsToUninit outPtr 0x1e0 ∗
        ptsTo selfPtr .full (vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length ++ vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length) ∗
        ptsTo (selfPtr + 0x30#64) .full (leBytes64 self.uc.epoch) ∗ ptsTo (selfPtr + 0x38#64) .full decInitBs ∗
        ptsTo sp0 .full (leBytes64 0#64) ∗ ptsToUninit (sp0 + 0x8#64) 8 ∗ ptsToUninit (sp0 + 0x10#64) 8 ∗
        ptsTo (sp0 + 0x18#64) .full (leBytes64 ep) ∗
        ptsTo (sp0 + 0x20#64) .full (vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length ++ vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length) ∗
        ptsTo (sp0 + 0x50#64) .full (leBytes64 self.uc.epoch) ∗
        ptsToUninit (sp0 + 0x200#64) 0x190 ∗ ptsToUninit (sp0 + 0x390#64) 0x50 ∗
        ptsToUninit (sp0 + 0x3e0#64) 0x1c8 ∗ ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗ ptsToUninit (sp0 + 0x600#64) 16 ∗
        SpqrByteVecBufOwn m.Block rootCap rootPtr self.uc.auth.rootKey ∗
        SpqrByteVecBufOwn m.Block macKeyCap macKeyPtr self.uc.auth.macKey ∗ R) post := by
  have _hv104 := hpl.ven_no_hdr 0x104 (by decide); have _hv114 := hpl.ven_no_hdr 0x114 (by decide)
  have _hv128 := hpl.ven_no_hdr 0x128 (by decide); have _hv12c := hpl.ven_no_hdr 0x12c (by decide)
  have _hv138 := hpl.ven_no_hdr 0x138 (by decide); have _hv2ec := hpl.ven_no_hdr 0x2ec (by decide)
  have _hv2f8 := hpl.ven_no_hdr 0x2f8 (by decide)
  refine reaches_unpack_vec_in m.Block (sp0 + 0x1e8#64) hdrFull (by sep_cancel; exact Entails.rfl)
    fun hdrFullCap hdrFullPtr _ hhf_le hhf_cap hhf_nz hhf_bnd => ?_
  have hv_hf_len : (vecHdrBytes hdrFullCap hdrFullPtr hdrFull.length).length = 24 := rfl
  obtain ⟨hhf_2n, hhf_ge64, hhf_le96, hmac_len_eq, hmac_le32, hhdr64, hhf_eq, hm_lt32, hok_eq0, herr_eq⟩ :=
    recv_hdr_chunk_some_props self ep chunk dec' hdrFull hpan hep hadd hpts_eq hdec
  let hdr := hdrFull.take 64; let mac := hdrFull.drop 64
  have hok_eq : compare_prefix mac ((hmacWith F self.uc.auth.macKey (Authenticator.hdrLabel ++ toBEBytes 8 ep ++ hdr)).take 32) = 0#8 →
      self.recv_hdr_chunk ep chunk = doneRes F self.uc.auth hdr ep := fun hc => by subst hep; exact hok_eq0 hc
  obtain ⟨hhf_ne_niche, hhf_add1_nz⟩ := cap_cmn_one_false hhf_cap
  have hrb : rb = { rb with sp := sp0, x29 := sp0 + 0x610#64, x19 := outPtr, x24 := ep } := by
    cases rb; dsimp only at hsp hx29 hx19 hx24; subst hsp hx29 hx19 hx24; rfl
  rw [hrb]; sym_steps to 0x90
  have hx20_cap := readSlice_vecHdr_0 hdrFullCap hdrFullPtr hdrFull.length
  sym_branch hbr_niche
  · exfalso; rw [hx20_cap] at hbr_niche; simp [vecNoneNicheWord] at hbr_niche hhf_ne_niche hhf_add1_nz
    try exact hhf_ne_niche hbr_niche
    try exact hhf_add1_nz hbr_niche
  · sym_steps to 0x9c
    rw [readSlice_vecHdr_16 hdrFullCap hdrFullPtr hdrFull.length]
    have hsub_len : BitVec.ofNat 64 hdrFull.length - 0x40#64 = BitVec.ofNat 64 mac.length := by
      rw [hmac_len_eq]; apply BitVec.eq_of_toNat_eq
      have hle64 : 0x40#64 ≤ BitVec.ofNat 64 hdrFull.length := by rw [BitVec.le_def, toNat_ofNat_lt (n := hdrFull.length) (by omega)]; exact hhf_ge64
      rw [BitVec.toNat_sub_of_le hle64, toNat_ofNat_lt (n := hdrFull.length) (by omega), toNat_ofNat_lt (n := hdrFull.length - 64) (by omega)]; rfl
    sym_branch hbr_lo
    · exfalso; have hlt : BitVec.ofNat 64 hdrFull.length < 0x40#64 := of_decide_eq_true hbr_lo
      rw [BitVec.lt_def, toNat_ofNat_lt (n := hdrFull.length) (by omega)] at hlt; change hdrFull.length < 64 at hlt; omega
    · sym_branch hbr_pl
      · refine reaches_bupd_in (self_56_400_bupd_uninit selfPtr self.uc.epoch (rfl : (vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length ++ vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length).length = 48) hdecInit_len)
            (by sep_cancel; exact Entails.rfl) ?_
        sym_steps to 0x100
        have hx21_hf := readSlice_vecHdr_8 hdrFullCap hdrFullPtr hdrFull.length
        refine reaches_bupd_in (ptsTo_uninit_of_full (sp0 + 0x1e8#64) (vecHdrBytes hdrFullCap hdrFullPtr hdrFull.length))
            (by sep_cancel; exact Entails.rfl) ?_
        rw [hsub_len]
        have h2n_sub : 2 * self.receiving_hdr.ptsNeeded - 64 = mac.length := by dsimp only [mac]; omega
        let midRest : SepProp := ptsToUninit selfPtr 0x1c8 ∗ ptsTo sp0 .full (leBytes64 0#64) ∗
          ptsTo (sp0 + 0x18#64) .full (leBytes64 ep) ∗ ptsToUninit (sp0 + 0x1e8#64) 24 ∗
          ptsToUninit (sp0 + 0x3e0#64) 0x1c8 ∗ ptsToUninit (sp0 + 0x600#64) 16 ∗ R
        let contMid (pa3 sa3 : Nat) (hpa3 : pa2 - optAllocPhysCost mac.length - mallocPhysCost 64 ≤ pa3)
            (hsa3 : sa2 - optAllocSlotsCost mac.length - mallocSlotsCost 64 ≤ sa3) :
            ∀ (rb' : MachineRegs) (pa' sa' : Nat), rb'.sp = sp0 → SimdEq rb rb' →
              pa3 - (mallocPhysCost 105 + deps.hmacPhysNeed) ≤ pa' → sa3 - (mallocSlotsCost 105 + deps.hmacSlotsNeed) ≤ sa' →
              Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4dc#64)
                (ctx ∗ regsOwn rb' ∗ StackBelow sp0 stackCap ∗ NoHdrRecvHdrResOwn m.Block outPtr .full (self.recv_hdr_chunk ep chunk) ∗
                  NoHdrExitStackOwn sp0 ∗ ptsToUninit (sp0 + 0x50#64) 8 ∗ ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗ m.Heap pa' sa' ∗ midRest) post :=
          fun rb' pa' sa' hsp' hsimd' hpa' hsa' =>
            reaches_bupd_in (full_frame_bupd_610 sp0 (leBytes64_len 0#64) (leBytes64_len ep))
              (by dsimp only [midRest]; sep_cancel; exact Entails.rfl)
              (reaches_perm_tail (hcont rb' pa' sa' hsp' hsimd' (by rw [h2n_sub]; omega) (by rw [h2n_sub]; omega)) (by sep_perm))
        by_cases hm0 : mac.length = 0
        · have hopt_p0 : optAllocPhysCost mac.length = 0 := by simp [optAllocPhysCost, hm0]
          have hopt_s0 : optAllocSlotsCost mac.length = 0 := by simp [optAllocSlotsCost, hm0]
          sym_branch hbr_m0
          · sym_steps to 0x2ec; sym_call deps.shim_ok; have hs_s1 := (SimdEq.refl rb).step_cs hcs
            sym_steps to 0x2f8
            have hpure_a64 : 1 ≤ (64#64 : BitVec 64).toNat ∧ (64#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
                (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (64#64 : BitVec 64).toNat ∧
                mallocPhysCost (64#64 : BitVec 64).toNat ≤ pa2 ∧ mallocSlotsCost (64#64 : BitVec 64).toNat ≤ sa2 :=
              ⟨by decide, by unfold MAX_MALLOC_REQ; decide, by decide, by decide, by change mallocPhysCost 64 ≤ pa2; omega, by change mallocSlotsCost 64 ≤ sa2; omega⟩
            sym_call (deps.alloc_ok pa2 sa2); have hs_a64 := hs_s1.step_cs hcs
            refine reaches_pull_pure fun ⟨hhdr_nz, _, _, hhdr_bnd⟩ => ?_
            sym_branch hbr_hdr_nz
            · exact reaches_perm_tail
                (no_hdr_mid_140_reaches hpl hcode deps hro_hdr outPtr sp0 _ 1#64 hdrFullPtr rootPtr macKeyPtr
                  rootCap macKeyCap hdrFullCap self ep chunk hdr mac hdrFull dec' (pa2 - mallocPhysCost 64) (sa2 - mallocSlotsCost 64) stackCap
                  hep hout_bnd hsp_al hsp_bnd hhdr64 hhdr_nz hhdr_bnd hhf_eq hmac_len_eq hmac_le32 (by decide) (Or.inl hm0) hhf_ge64
                  hr_le hr_cap hr_nz hr_bnd hm_lt32 hm_le hm_cap hm_nz hm_bnd hhf_le hhf_cap hhf_nz hhf_bnd
                  (by rw [h2n_sub, hopt_p0] at hpa2_need; omega) (by rw [h2n_sub, hopt_s0] at hsa2_need; omega)
                  hsn_mc hsn_cat3 hsn_hmac hsn_dealloc hsn_drop hok_eq herr_eq midRest
                  rfl rfl rfl rfl hx20_cap hx21_hf rfl rfl rfl rfl fun rb' pa' sa' hsp' hsimd' hpa' hsa' =>
                  contMid (pa2 - mallocPhysCost 64) (sa2 - mallocSlotsCost 64) (by rw [hopt_p0]; omega) (by rw [hopt_s0]; omega)
                    rb' pa' sa' hsp' (hs_a64.step_simd hsimd') hpa' hsa')
                (by simp only [hm0, ↓reduceIte]; dsimp only [midRest]; sep_perm)
            · exfalso; exact hhdr_nz (bne_eq_false_iff_eq.mp hbr_hdr_nz)
          · exfalso; simp [hm0] at hbr_m0
        · have hm_pos : 1 ≤ mac.length := by omega
          have hopt_pm : optAllocPhysCost mac.length = mallocPhysCost mac.length := by simp [optAllocPhysCost, hm0]
          have hopt_sm : optAllocSlotsCost mac.length = mallocSlotsCost mac.length := by simp [optAllocSlotsCost, hm0]
          sym_branch hbr_m0
          · exfalso; exact bv64_ofNat_ne_zero (by omega) (by omega) (beq_iff_eq.mp hbr_m0)
          · sym_call deps.shim_ok; have hs_s1 := (SimdEq.refl rb).step_cs hcs
            sym_steps to 0x114
            have hx0_nat : (BitVec.ofNat 64 mac.length).toNat = mac.length := toNat_ofNat_lt (by omega)
            have hpure_am : 1 ≤ (BitVec.ofNat 64 mac.length).toNat ∧ (BitVec.ofNat 64 mac.length).toNat ≤ MAX_MALLOC_REQ ∧
                (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 mac.length).toNat ∧
                mallocPhysCost (BitVec.ofNat 64 mac.length).toNat ≤ pa2 ∧ mallocSlotsCost (BitVec.ofNat 64 mac.length).toNat ≤ sa2 := by
              rw [hx0_nat]; refine ⟨hm_pos, by unfold MAX_MALLOC_REQ; omega, by decide, hm_pos, ?_, ?_⟩
              · rw [h2n_sub, hopt_pm] at hpa2_need; omega
              · rw [h2n_sub, hopt_sm] at hsa2_need; omega
            sym_call (deps.alloc_ok pa2 sa2); have hs_am := hs_s1.step_cs hcs
            refine reaches_pull_pure fun ⟨hmac_nz, _, _, hmac_bnd⟩ => ?_
            rw [hx0_nat] at hmac_bnd ⊢
            sym_branch hbr_m_oom
            · exfalso; exact hmac_nz (beq_iff_eq.mp hbr_m_oom)
            · rw [spqrByteVecBufOwn_split m.Block hhf_le]
              have hhf_sp : ptsTo hdrFullPtr .full hdrFull = (ptsTo hdrFullPtr .full hdr ∗ ptsTo (hdrFullPtr + 64#64) .full mac) := by
                rw [hhf_eq, ptsTo_append (by rw [hhdr64]; omega), hhdr64]
              rw [hhf_sp]; sym_steps to 0x128; rw [hx21_hf]
              have hpure_mcm : (BitVec.ofNat 64 mac.length).toNat = mac.length ∧ (hdrFullPtr + 64#64).toNat + mac.length ≤ 2 ^ 64 :=
                ⟨hx0_nat, add_ofNat_bound (n1 := 64) (n2 := mac.length) (by omega)⟩
              sym_call (deps.memcpy_ok .full mac); have hs_mc := hs_am.step_cs hcs
              have hfold_hf : (ptsTo hdrFullPtr .full hdr ∗ ptsTo (hdrFullPtr + 64#64) .full mac ∗
                  if hdrFullCap = 0 then emp else ptsToUninit (hdrFullPtr + BitVec.ofNat 64 hdrFull.length) (hdrFullCap - hdrFull.length) ∗ m.Block hdrFullPtr hdrFullCap) =
                  SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull := by
                rw [← AtomSep.sepConj_assoc, ← hhf_sp]; exact (spqrByteVecBufOwn_split m.Block hhf_le).symm
              sym_call deps.shim_ok; have hs_s2 := hs_mc.step_cs hcs
              sym_steps to 0x138
              have hpure_a64 : 1 ≤ (64#64 : BitVec 64).toNat ∧ (64#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
                  (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (64#64 : BitVec 64).toNat ∧
                  mallocPhysCost (64#64 : BitVec 64).toNat ≤ pa2 - mallocPhysCost mac.length ∧
                  mallocSlotsCost (64#64 : BitVec 64).toNat ≤ sa2 - mallocSlotsCost mac.length := by
                refine ⟨by decide, by unfold MAX_MALLOC_REQ; decide, by decide, by decide, ?_, ?_⟩
                · change mallocPhysCost 64 ≤ _; rw [h2n_sub, hopt_pm] at hpa2_need; omega
                · change mallocSlotsCost 64 ≤ _; rw [h2n_sub, hopt_sm] at hsa2_need; omega
              sym_call (deps.alloc_ok (pa2 - mallocPhysCost mac.length) (sa2 - mallocSlotsCost mac.length))
              have hs_a64 := hs_s2.step_cs hcs
              refine reaches_pull_pure fun ⟨hhdr_nz, _, _, hhdr_bnd⟩ => ?_
              sym_branch hbr_h_oom
              · exfalso; exact hhdr_nz (beq_iff_eq.mp hbr_h_oom)
              · exact reaches_perm_tail
                  (no_hdr_mid_140_reaches hpl hcode deps hro_hdr outPtr sp0 _ _ hdrFullPtr rootPtr macKeyPtr
                    rootCap macKeyCap hdrFullCap self ep chunk hdr mac hdrFull dec'
                    (pa2 - mallocPhysCost mac.length - mallocPhysCost 64) (sa2 - mallocSlotsCost mac.length - mallocSlotsCost 64) stackCap
                    hep hout_bnd hsp_al hsp_bnd hhdr64 hhdr_nz hhdr_bnd hhf_eq hmac_len_eq hmac_le32 hmac_nz (Or.inr hmac_bnd) hhf_ge64
                    hr_le hr_cap hr_nz hr_bnd hm_lt32 hm_le hm_cap hm_nz hm_bnd hhf_le hhf_cap hhf_nz hhf_bnd
                    (by rw [h2n_sub, hopt_pm] at hpa2_need; omega) (by rw [h2n_sub, hopt_sm] at hsa2_need; omega)
                    hsn_mc hsn_cat3 hsn_hmac hsn_dealloc hsn_drop hok_eq herr_eq midRest
                    rfl rfl rfl rfl hx20_cap rfl rfl rfl rfl rfl fun rb' pa' sa' hsp' hsimd' hpa' hsa' =>
                    contMid (pa2 - mallocPhysCost mac.length - mallocPhysCost 64) (sa2 - mallocSlotsCost mac.length - mallocSlotsCost 64)
                      (by rw [hopt_pm]) (by rw [hopt_sm]) rb' pa' sa' hsp' (hs_a64.step_simd hsimd') hpa' hsa')
                  (by simp only [hm0, ↓reduceIte]; dsimp only [midRest]; sep_rw [Entails.of_eq hfold_hf]; sep_cancel)
      · exfalso
        have hmac_le : mac.length ≤ 32 := hmac_le32
        have hmsb : (BitVec.ofNat 64 mac.length).msb = false := by
          rw [BitVec.msb_eq_toNat, toNat_ofNat_lt (by omega), decide_eq_false_iff_not]; omega
        rw [hsub_len] at hbr_pl; simp [hmsb] at hbr_pl

end NoHdrPhases

end LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrPaths
