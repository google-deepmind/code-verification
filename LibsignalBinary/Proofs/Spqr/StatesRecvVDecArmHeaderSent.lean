/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5StatesRecvDecomp
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3

/-!
# SPQR v1.6.0 `States::recv` V5 Proof — Arm 2 `HeaderSent` (`StatesRecvVDecArmHeaderSent`)

ProofLib V5 proof of Arm 2 (`HeaderSent`, tag `4`,
`blk 22 → {85, 23} → {86 → {140 → 141 → 70 → 174, 87 → 89 → 70 → 174}, 122 → 123 → 174, 118 → 123 → 174, 24 → tailCall 6}`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmHeaderSent

open Arm64 (leBytes32 leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (AllocaId Val V4Fn)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem States StatesResult Message MessagePayload spqrPolyApi spqrAuthApi
)
open GeneratedLean.VDec.SpqrV5StatesRecvDecomp (
  spqrStatesRecv_ccTable spqrStatesRecv_hints spqrStatesRecv_l1 spqrStatesRecv_atom_ok
)
open LibsignalBinary.Proofs.Spqr.Defs (
  MessageOwn ChunkOwn AuthenticatorOwn SpqrByteVecOwn PolyEncoderOwn PolyDecoderOwn
  PointSliceOwn PolySliceOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesOwn UnchunkedEkSentOwn UnchunkedEkSentCt1ReceivedOwn
  ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx StatesWf LogFilterOff statesRecvJtAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SpqrChunkedRecvContracts HeaderSentRecvCt1OutOwn headerSentRecvCt1ChunkSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom StatesRecvResultOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound ptsToUninit_split2
  relocatable_authenticatorOwn relocatable_spqrByteVecOwn relocatable_polyDecoderOwn
  relocatable_pointSliceOwn relocatable_polySliceOwn relocatable_ptsToU32 relocatable_ptsTo
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase (
  StatesRecvAbOk statesRecvPatchFn statesRecvEnvCtx statesRecvL2
  epilogueStateBytes epilogueStateBytes_length epilogueOut_to_raw
  epilogue_174_elimUninit epilogue_174_elimBupd bupd_elim_blk174 epilogue_174_finish_ok
  hab_ab_bnd hab_ab_al8 statesRecvJtAtom_bytes_len
  MessagePayloadOwn messageOwn_eq_split messageOwn_of_split messageOwn_close_chunk
  statesRecvResultOwn_err_epochOutOfRange
  ptsTo_bytes8_eq_u64 ptsTo_discarded_elim ptsTo_take_drop_eq wpOps_call_memcpy
  ptsTo_split_out960_err reclaim_16_4 reclaim_self_tag_bs_tail
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3 (
  statesRecvTailPost statesRecvIrPost StatesRecvReaches
  wpOps_call_v5_void_args wpOps_call_v5_1_args wpTerm_tailCall_v5_void_args
  bupd_apply_before_store ptsTo_leBytes64_eq_u64 ptsTo_bupd_uninit_len ptsToU64_bupd_uninit
  ptsTo_discarded_subslice val_decodeLE_w64_slice val_decodeLE_w128_slice
  reclaim_self_after_drop
  epilogue174Args epilogue174PreFlex pack_epilogue_result_none
  logFilterOff_ule2 logFilterOff_repack
  messageOwn_open_tag_ne relocatable_chunkedCt1Received_prefix
  epilogueSliceBytes epilogueStateBytes_take512_split epilogueStateBytes_take888_off
  leBytes64_word64OfBytesLE_eq_take_drop
  ptsTo_join_cells448_lo ptsTo_join_cells448_hi ptsTo_join_cells48_tail
  ptsTo_join_take_drop
)

attribute [local instance] epilogue_174_elimUninit epilogue_174_elimBupd

local macro "reclaim_from " base:term "," off:term : tactic =>
  `(tactic| (
    generalize hbase_p : ($base) + ($off) = _p
    have hbase_eq : ($base) = _p + (-($off)) := by rw [← hbase_p]; simp [BitVec.add_assoc]
    conv_lhs => rw [hbase_eq]; simp only [BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, BitVec.add_zero]
    prog_alloca_reclaim))

/-! ## 0. Local V5 Epilogue & Reclaim Helpers -/

private theorem ptsTo_take8_drop_eq_u64 (p : BitVec 64) (bs : List (BitVec 8)) (k : Nat)
    (h : k + 8 ≤ bs.length) :
    ptsToU64 (p + BitVec.ofNat 64 k) .full (word64OfBytesLE bs k) =
      ptsTo (p + BitVec.ofNat 64 k) .full (List.take 8 (List.drop k bs)) := by
  rw [← ptsTo_leBytes64_eq_u64, leBytes64_word64OfBytesLE_eq_take_drop bs k h]

private theorem take_drop_prefix_only (tag : BitVec 64) (bs : List (BitVec 8)) (k n : Nat)
    (hk : 8 ≤ k) :
    List.take n (List.drop k (leBytes64 tag ++ bs)) = List.take n (List.drop (k - 8) bs) := by
  rw [List.drop_append, AtomSep.Pure.leBytes64_length,
      List.drop_eq_nil_of_le (by simp; omega), List.nil_append]

private theorem reclaim_16_4_off (ab0 o0 o1 o2 o3 : BitVec 64)
    (h1 : o0 + 16#64 = o1) (h2 : o0 + 32#64 = o2) (h3 : o0 + 48#64 = o3)
    (a b c d : BitVec 128) :
    (ptsTo (ab0 + o0) .full (leBytes128 a) ∗ ptsTo (ab0 + o1) .full (leBytes128 b) ∗
      ptsTo (ab0 + o2) .full (leBytes128 c) ∗ ptsTo (ab0 + o3) .full (leBytes128 d)) ⊢
      |==> ptsToUninit (ab0 + o0) 64 := by
  subst h1 h2 h3
  simpa only [BitVec.add_assoc] using reclaim_16_4 (ab0 + o0) a b c d

private theorem reclaim_abLo_hdrSent_6x64 (ab0 w40 : BitVec 64) :
    (ptsToU64 ab0 .full 0#64 ∗ ptsToUninit (ab0 + 8#64) 32 ∗
      ptsToU64 (ab0 + 40#64) .full w40 ∗
      ptsToUninit (ab0 + 48#64) 64 ∗ ptsToUninit (ab0 + 112#64) 64 ∗
      ptsToUninit (ab0 + 176#64) 64 ∗ ptsToUninit (ab0 + 240#64) 64 ∗
      ptsToUninit (ab0 + 304#64) 64 ∗ ptsToUninit (ab0 + 368#64) 64) ⊢
      |==> ptsToUninit ab0 432 := by
  prog_alloca_reclaim

private theorem reclaim_abHi_done (ab0 ep : BitVec 64)
    (bs496 tail368 : List (BitVec 8)) (v3808 : BitVec 128)
    (hbs496 : bs496.length = 496) (htail368 : tail368.length = 368) :
    (ptsToU64 (ab0 + 928#64) .full 2#64 ∗ ptsTo (ab0 + 936#64) .full bs496 ∗
      ptsToU64 (ab0 + 1432#64) .full ep ∗ ptsTo (ab0 + 1440#64) .full tail368 ∗
      ptsToUninit (ab0 + 1808#64) 880 ∗ ptsToUninit (ab0 + 2688#64) 1120 ∗
      ptsTo (ab0 + 3808#64) .full (leBytes128 v3808) ∗
      ptsToUninit (ab0 + 3824#64) 272) ⊢ |==> ptsToUninit (ab0 + 928#64) 3168 := by
  reclaim_from ab0, 928#64

private theorem pack_headerSent_result {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr w480 : BitVec 64)
    (hs : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (bs880 b432 b448 : List (BitVec 8)) (H880 : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hbs880_len : bs880.length = 880) (hb432 : b432.length = 16) (hb448 : b448.length = 32)
    (h880_rec : ∀ dst : BitVec 64, dst.toNat + 880 ≤ 2 ^ 64 →
      (ptsTo dst .full bs880 ∗ H880 ⊢ ChunkedHeaderSentOwn block dst .full hs)) :
    (ptsTo outPtr .full
      (epilogueSliceBytes (word64OfBytesLE bs880 496) 4#64
        (word64OfBytesLE bs880 464) (word64OfBytesLE bs880 472)
        (word64OfBytesLE bs880 456) (word64OfBytesLE bs880 448)
        w480 bs880 b448 (bs880.drop 504)
        (leBytes128 (word128OfBytesLE bs880 480)) 0) ∗
      ptsTo (outPtr + 0x3a0#64) .full
        (leBytes64 18446744073709551615#64 ++
          (leBytes64 (word64OfBytesLE bs880 472) ++ b432)) ∗ H880) ⊢
      StatesRecvResultOwn (F := F) block outPtr .full
        (.ok { key := none, state := .headerSent hs }) := by
  have hpref := epilogueStateBytes_take888_off 4#64 w480 bs880 b448 0 (by omega)
  rw [List.drop_zero, List.take_of_length_le (by omega : bs880.length ≤ 880),
      Nat.zero_add, List.take_of_length_le (l := bs880.drop 504) (by simp [hbs880_len])] at hpref
  refine pack_epilogue_result_none block outPtr 4#64 880 (.headerSent hs) _ bs880
    b432 H880 (word64OfBytesLE bs880 472) hout_bnd
    (epilogueStateBytes_length hb448 (by simp [hbs880_len]) (by simp))
    (by omega) hbs880_len hb432
    (by simpa only [Nat.zero_add] using hpref)
    fun tail htail => ?_
  dsimp only [StatesOwn]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
  have h888 : BitVec.ofNat 64 (8 + 880) = 0x378#64 := by decide
  rw [h888]
  sep_rw [h880_rec (outPtr + 8#64)
    (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 880) (by omega))]
  sep_cancel

/-! ## 1. `HeaderSent` Byte-Slice Opener -/

private theorem word64_leBytes32_ne2 (t : BitVec 32) (pad : List (BitVec 8))
    (ht : t = 0#32 ∨ t = 1#32) (hpad : pad.length = 4) :
    word64OfBytesLE (leBytes32 t ++ pad) 0 ≠ 2#64 := by
  intro h
  have h1 := congrArg (fun v : BitVec 64 => v.getLsbD 1) h
  rcases pad with _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩ <;> simp at hpad
  rcases ht with rfl | rfl <;> (
    simp only [word64OfBytesLE, Arm64.word64OfBytesLE, Arm64.word32OfBytesLE, leBytes32,
      Arm64.leBytes32, List.cons_append, List.nil_append, BitVec.getLsbD_append] at h1
    simp at h1)

private theorem open_polyEncoder_ne2 (block : BitVec 64 → Nat → SepProp)
    (enc : CryptoVerification.LibsignalSpqrV1.PolyEncoder) (ptr : BitVec 64) :
    PolyEncoderOwn block ptr .full enc ⊢
      ∃ₛ (bs400 : List (BitVec 8)) (He : SepProp),
        ⌜bs400.length = 400 ∧ word64OfBytesLE bs400 0 ≠ 2#64 ∧
          ∀ dst : BitVec 64, dst.toNat + 400 ≤ 2 ^ 64 →
            (ptsTo dst .full bs400 ∗ He ⊢ PolyEncoderOwn block dst .full enc)⌝ ∗
        ptsTo ptr .full bs400 ∗ He := by
  let Goal := ∃ₛ (bs400 : List (BitVec 8)) (He : SepProp),
    ⌜bs400.length = 400 ∧ word64OfBytesLE bs400 0 ≠ 2#64 ∧
      ∀ dst : BitVec 64, dst.toNat + 400 ≤ 2 ^ 64 →
        (ptsTo dst .full bs400 ∗ He ⊢ PolyEncoderOwn block dst .full enc)⌝ ∗
    ptsTo ptr .full bs400 ∗ He
  change PolyEncoderOwn block ptr .full enc ⊢ Goal
  dsimp only [PolyEncoderOwn]
  refine sepExists_elim fun pad0 => sepExists_elim fun pad1 =>
    pure_sepConj_elim_left fun ⟨hbnd, hpad0, hpad1⟩ => ?_
  have hbranch : ∀ (t : BitVec 32) (P384 : BitVec 64 → SepProp),
      (t = 0#32 ∨ t = 1#32) → Relocatable 384 P384 →
      (∀ dst : BitVec 64, dst.toNat + 400 ≤ 2 ^ 64 →
        (ptsToU32 dst .full t ∗ ptsTo (dst + 4#64) .full pad0 ∗
          P384 (dst + 8#64) ∗ ptsToU32 (dst + 0x188#64) .full enc.idx ∗
          ptsTo (dst + 0x18c#64) .full pad1 ⊢ PolyEncoderOwn block dst .full enc)) →
      (ptsToU32 ptr .full t ∗ ptsTo (ptr + 4#64) .full pad0 ∗ P384 (ptr + 8#64) ∗
        ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1) ⊢ Goal := by
    intro t P384 ht hrel384 hpack
    have htail392 : Relocatable 392 (fun p =>
        P384 p ∗ ptsToU32 (p + 0x180#64) .full enc.idx ∗ ptsTo (p + 0x184#64) .full pad1) :=
      ((hrel384.seq (relocatable_ptsToU32 enc.idx)).seq (relocatable_ptsTo pad1 hpad1)).congr
        fun _ _ => ⟨by simp only [sepConj_assoc]; exact Entails.rfl,
          by simp only [sepConj_assoc]; exact Entails.rfl⟩
    have hopen392 := htail392 (ptr + 8#64)
      (add_ofNat_bound (ptr := ptr) (n1 := 8) (n2 := 392) (by omega))
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopen392
    refine Entails.trans (by sep_perm : _ ⊢
      (P384 (ptr + 8#64) ∗ ptsToU32 (ptr + 0x188#64) .full enc.idx ∗
        ptsTo (ptr + 0x18c#64) .full pad1) ∗ (ptsToU32 ptr .full t ∗ ptsTo (ptr + 4#64) .full pad0)) ?_
    refine Entails.trans (sepConj_mono_left _ hopen392) ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs392 => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun He => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs392, hrec392⟩ => ?_
    let bs400 := (leBytes32 t ++ pad0) ++ bs392
    have hsplit : ∀ p : BitVec 64, ptsTo p .full bs400 =
        (ptsToU32 p .full t ∗ ptsTo (p + 4#64) .full pad0 ∗ ptsTo (p + 8#64) .full bs392) := by
      intro p; dsimp only [bs400]
      rw [ptsTo_append (by simp [hpad0, hbs392]), ptsTo_append (by simp [hpad0])]
      have h4 : BitVec.ofNat 64 (leBytes32 t).length = 4#64 := by simp
      have h8 : BitVec.ofNat 64 (leBytes32 t ++ pad0).length = 8#64 := by simp [hpad0]
      rw [h4, h8, sepConj_assoc]; rfl
    have hw0 : word64OfBytesLE bs400 0 ≠ 2#64 := by
      rw [← LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3.word64OfBytesLE_readSlice bs400 0]
      have htk : AtomSep.Pure.readSlice bs400 0 8 = leBytes32 t ++ pad0 := by
        dsimp only [bs400, AtomSep.Pure.readSlice]; exact List.take_left' (by simp [hpad0])
      rw [htk]; exact word64_leBytes32_ne2 t pad0 ht hpad0
    dsimp only [Goal]
    refine Entails.trans ?_ (sepExists_intro _ bs400)
    refine Entails.trans ?_ (sepExists_intro _ He)
    refine pure_sepConj_intro_left ⟨by simp [bs400, hpad0, hbs392], hw0, fun dst hdst => ?_⟩ ?_
    · rw [hsplit dst]
      have hr := hrec392 (dst + 8#64) (add_ofNat_bound (ptr := dst) (n1 := 8) (n2 := 392) (by omega))
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hr
      refine Entails.trans ?_ (hpack dst hdst)
      sep_rw [hr]; sep_perm
    · rw [hsplit ptr]; sep_perm
  cases hs : enc.s with
  | points pts =>
    dsimp only; refine Entails.trans (by sep_perm : _ ⊢ ⌜pts.length = 16⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hpts => ?_
    have hrel := relocatable_pointSliceOwn block pts; rw [hpts] at hrel
    refine Entails.trans (by sep_perm) (hbranch 0#32 _ (Or.inl rfl) hrel fun dst hdst => ?_)
    dsimp only [PolyEncoderOwn]; rw [hs]
    refine Entails.trans ?_ (sepExists_intro _ pad0)
    refine Entails.trans ?_ (sepExists_intro _ pad1)
    refine pure_sepConj_intro_left ⟨hdst, hpad0, hpad1⟩ ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left hpts Entails.rfl))))
    sep_perm
  | polys polys =>
    dsimp only; refine Entails.trans (by sep_perm : _ ⊢ ⌜polys.length = 16⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hpolys => ?_
    have hrel := relocatable_polySliceOwn block polys; rw [hpolys] at hrel
    refine Entails.trans (by sep_perm) (hbranch 1#32 _ (Or.inr rfl) hrel fun dst hdst => ?_)
    dsimp only [PolyEncoderOwn]; rw [hs]
    refine Entails.trans ?_ (sepExists_intro _ pad0)
    refine Entails.trans ?_ (sepExists_intro _ pad1)
    refine pure_sepConj_intro_left ⟨hdst, hpad0, hpad1⟩ ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left hpolys Entails.rfl))))
    sep_perm

/-- Open `ChunkedHeaderSentOwn` (`880` B) into flat `bs880` + frame `H880`, exposing
`word64OfBytesLE bs880 0 ≠ 2#64` and `word64OfBytesLE bs880 472 = s.uc.epoch`. -/
private theorem open_chunkedHeaderSentOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (ptr : BitVec 64) :
    ChunkedHeaderSentOwn block ptr .full s ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 880 ∧ word64OfBytesLE bs 0 ≠ 2#64 ∧
          word64OfBytesLE bs 472 = s.uc.epoch ∧
          ∀ dst : BitVec 64, dst.toNat + 880 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢ ChunkedHeaderSentOwn block dst .full s)⌝ ∗
        ptsTo ptr .full bs ∗ H := by
  dsimp only [ChunkedHeaderSentOwn, UnchunkedEkSentOwn]
  refine pure_sepConj_elim_left fun hbnd => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ptr + 0x190#64).toNat + 0x50 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  have hrel72 := Relocatable.seq (relocatable_authenticatorOwn block s.uc.auth)
    (relocatable_spqrByteVecOwn block s.uc.dk)
  have hopen72 := hrel72 (ptr + 0x190#64)
    (add_ofNat_bound (ptr := ptr) (n1 := 0x190) (n2 := 72) (by omega))
  have hopen_dec := relocatable_polyDecoderOwn block s.receiving_ct1 (ptr + 0x1e0#64)
    (add_ofNat_bound (ptr := ptr) (n1 := 0x1e0) (n2 := 400) (by omega))
  dsimp only at hopen72 hopen_dec
  refine Entails.trans (by sep_perm : _ ⊢
    PolyEncoderOwn block ptr .full s.sending_ek ∗
    (AuthenticatorOwn block (ptr + 0x190#64) .full s.uc.auth ∗
     SpqrByteVecOwn block (ptr + 0x190#64 + 0x30#64) .full s.uc.dk) ∗
    PolyDecoderOwn block (ptr + 0x1e0#64) .full s.receiving_ct1 ∗
    ptsToU64 (ptr + 0x190#64 + 0x48#64) .full s.uc.epoch) ?_
  refine Entails.trans (sepConj_mono_left _ (open_polyEncoder_ne2 block s.sending_ek ptr)) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs400 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun He => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs400, hne2, hrec400⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (AuthenticatorOwn block (ptr + 0x190#64) .full s.uc.auth ∗
     SpqrByteVecOwn block (ptr + 0x190#64 + 0x30#64) .full s.uc.dk) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hopen72) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs72 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H72 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs72, hrec72⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ PolyDecoderOwn block (ptr + 0x1e0#64) .full s.receiving_ct1 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hopen_dec) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs400d => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Hd => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs400d, hrecd⟩ => ?_
  let bsAll := bs400 ++ (bs72 ++ (leBytes64 s.uc.epoch ++ bs400d))
  have hsplit : ∀ p : BitVec 64, ptsTo p .full bsAll =
      (ptsTo p .full bs400 ∗ ptsTo (p + 0x190#64) .full bs72 ∗
        ptsToU64 (p + 0x190#64 + 0x48#64) .full s.uc.epoch ∗
        ptsTo (p + 0x1e0#64) .full bs400d) := fun p => by
    dsimp only [bsAll]
    rw [ptsTo_append (by simp [hbs400, hbs72, hbs400d]),
        ptsTo_append (by simp [hbs72, hbs400d]), ptsTo_append (by simp [hbs400d])]
    have h400 : BitVec.ofNat 64 bs400.length = 0x190#64 := by rw [hbs400]
    have h72 : BitVec.ofNat 64 bs72.length = 0x48#64 := by rw [hbs72]
    have h8 : BitVec.ofNat 64 (leBytes64 s.uc.epoch).length = 8#64 := by simp
    rw [h400, h72, h8]
    have hoff : p + 0x190#64 + 0x48#64 + 8#64 = p + 0x1e0#64 := by
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hoff]; rfl
  have hw0 : word64OfBytesLE bsAll 0 = word64OfBytesLE bs400 0 := by
    rw [← LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3.word64OfBytesLE_readSlice bsAll 0,
        ← LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3.word64OfBytesLE_readSlice bs400 0]
    congr 1
    simp [bsAll, AtomSep.Pure.readSlice, List.take_append_of_le_length (by omega : 8 ≤ bs400.length)]
  have hwEp : word64OfBytesLE bsAll 472 = s.uc.epoch := by
    rw [← LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3.word64OfBytesLE_readSlice bsAll 472]
    have htk : AtomSep.Pure.readSlice bsAll 472 8 = leBytes64 s.uc.epoch := by
      dsimp only [bsAll, AtomSep.Pure.readSlice]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
          show 472 - bs400.length = 72 by omega,
          List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
          show 72 - bs72.length = 0 by omega, List.drop_zero]
      exact List.take_left' (by simp)
    rw [htk]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
  refine Entails.trans ?_ (sepExists_intro _ bsAll)
  refine Entails.trans ?_ (sepExists_intro _ (He ∗ H72 ∗ Hd))
  refine pure_sepConj_intro_left ⟨by simp [bsAll, hbs400, hbs72, hbs400d],
      by rw [hw0]; exact hne2, hwEp, fun dst hdst => ?_⟩ ?_
  · rw [hsplit dst]; refine pure_sepConj_intro_left hdst ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
      (pure_sepConj_intro_left (add_ofNat_bound (ptr := dst) (n1 := 0x190) (n2 := 0x50) (by omega))
        Entails.rfl)))
    have hr1 := hrec400 dst (by omega)
    have hr2 := hrec72 (dst + 0x190#64) (add_ofNat_bound (ptr := dst) (n1 := 0x190) (n2 := 72) (by omega))
    have hr3 := hrecd (dst + 0x1e0#64) (add_ofNat_bound (ptr := dst) (n1 := 0x1e0) (n2 := 400) (by omega))
    sep_rw [hr1, hr2, hr3]; sep_perm
  · rw [hsplit ptr]; sep_perm

/-! ## 2. Shared Unchanged Return Macro (`blk 118` / `blk 122 → blk 123 → blk 174`) -/

local macro "finish_headerSent_unchanged"
    pl:ident m:ident deps:ident contracts:ident ab:ident hab:ident
    outPtr:ident selfPtr:ident msgPtr:ident dqMsg:ident dqLog:ident logVal:ident
    s:ident msg:ident H880:ident physAvail:ident slotsAvail:ident
    bs880:ident tail40:ident hout_bnd:ident _hself_bnd:ident hbs880_len:ident htail40:ident
    hepoch_self:ident hself_join:ident hselfBs:ident houtBs:ident
    h880_rec:ident hrecv_same:ident : tactic => `(tactic| (
  prog_alloca_split ($ab 0 + 48#64) into
    [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
     16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  prog_alloca_split ($ab 0 + 464#64) into [16, 32, 8, 8, 376, 8, 16, 3168]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [← $hselfBs:ident]
  sep_rw [← $hself_join:ident]
  have hsp880 := ptsTo_take_drop_eq ($selfPtr + 8#64) .full $bs880 504 (by omega) (by omega)
  have hsp504 := ptsTo_take_drop_eq ($selfPtr + 8#64) .full (($bs880).take 504) 496
    (by simp [$hbs880_len:ident]) (by simp [$hbs880_len:ident])
  have hlo := ptsTo_join_cells448_lo ($selfPtr + 8#64) $bs880 (by omega)
  have hhi := ptsTo_join_cells448_hi ($selfPtr + 8#64) $bs880 (by omega)
  have h48 := ptsTo_join_cells48_tail ($selfPtr + 8#64) $bs880 (by omega)
  have hjn1 := ptsTo_join_take_drop ($selfPtr + 8#64) $bs880 (n := 192) (m := 256) (by omega)
  have hjn2 := ptsTo_join_take_drop ($selfPtr + 8#64) $bs880 (n := 448) (m := 48) (by omega)
  have h496 := ptsTo_take8_drop_eq_u64 ($selfPtr + 8#64) $bs880 496 (by omega)
  have htk496 : (($bs880).take 504).take 496 = ($bs880).take 496 := by rw [List.take_take]; simp
  have hdp496 : (($bs880).take 504).drop 496 = (($bs880).drop 496).take 8 := by rw [List.drop_take]
  rw [htk496, hdp496] at hsp504
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp880 hsp504 hlo hhi h48 hjn1 hjn2 h496
  sep_rw [hsp880, hsp504, ← h496, ← hjn2, ← hjn1, ← hlo, ← hhi, ← h48]
  prog_enter; prog_steps_block
  apply wpOps_call_memcpy .full ($ab 0 + 528#64) ($selfPtr + 512#64) 376 (($bs880).drop 504)
    (by simp [$hbs880_len:ident]) (hab_ab_bnd $hab 528 376 (by omega))
    (add_ofNat_bound (ptr := $selfPtr) (n1 := 512) (n2 := 376) (by omega))
  · rfl
  · sep_frame; exact Entails.rfl
  · prog_steps_block
    prog_enter; prog_steps_block
    rw [$hrecv_same:ident]
    refine Entails.trans ?_ (bupd_elim_blk174 $deps $contracts $ab _ _ _)
    sep_rw [ptsTo_bupd_uninit_len (addr := $outPtr) $houtBs,
      reclaim_16_4_off ($ab 0) 48#64 64#64 80#64 96#64 rfl rfl rfl,
      reclaim_16_4_off ($ab 0) 112#64 128#64 144#64 160#64 rfl rfl rfl,
      reclaim_16_4_off ($ab 0) 176#64 192#64 208#64 224#64 rfl rfl rfl,
      reclaim_16_4_off ($ab 0) 240#64 256#64 272#64 288#64 rfl rfl rfl,
      reclaim_16_4_off ($ab 0) 304#64 320#64 336#64 352#64 rfl rfl rfl,
      reclaim_16_4_off ($ab 0) 368#64 384#64 400#64 416#64 rfl rfl rfl]
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    sep_rw [h48, hhi, hlo, hjn1, hjn2, h496, ← hsp504, ← hsp880]
    prog_materialize ($ab 0 + 464#64); intro b432 hb432
    prog_materialize ($ab 0 + 480#64); intro b448 hb448
    prog_materialize ($ab 0 + 512#64); intro b480 hb480
    sep_rw [ptsTo_bytes8_eq_u64 ($ab 0 + 512#64) b480 hb480]
    sep_rw [ptsTo_discarded_elim (($pl).atomAddr statesRecvJtAtom.id + 4#64) [0x89#8, 0x00#8]]
    have habLo_sp := reclaim_abLo_hdrSent_6x64 ($ab 0) (word64OfBytesLE $bs880 120)
    have hself_rec := reclaim_self_tag_bs_tail $selfPtr 4#64 880 40 $bs880 $tail40 $hbs880_len $htail40 rfl
    refine Entails.trans ?_
      (epilogue_174_finish_ok $deps $contracts $ab $hab $outPtr $selfPtr
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (word64OfBytesLE $bs880 456) (word64OfBytesLE $bs880 72)
        (word64OfBytesLE $bs880 448) (word64OfBytesLE $bs880 8) (word64OfBytesLE b480 0)
        b432 b448 (($bs880).drop 504) (leBytes128 (word128OfBytesLE $bs880 480)) _ _ _
        (.headerSent $s) (.ok { key := none, state := .headerSent $s })
        $H880 (MessageOwn $msgPtr $dqMsg $msg) (LogFilterOff $pl $dqLog $logVal)
        $physAvail $slotsAvail $physAvail $slotsAvail $hout_bnd hb432 hb448
        (by simp [$hbs880_len:ident]) (by simp)
        (Nat.sub_le _ _) (Nat.sub_le _ _)
        habLo_sp (AtomSep.bupd_intro _) hself_rec
        (by
          have hp := pack_headerSent_result ($m).Block $outPtr (word64OfBytesLE b480 0) $s
            $bs880 b432 b448 $H880 $hout_bnd $hbs880_len hb432 hb448 $h880_rec
          rwa [$hepoch_self:ident] at hp))
    sep_cancel))

/-! ## 3. Arm 2 (`HeaderSent`, tag `4`, `blk 22`) -/

set_option maxHeartbeats 800000 in
/-- Arm 2 (`HeaderSent`): `States::recv` via VDec (`blk 22`). -/
theorem arm_headerSent_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (hwf : StatesWf (.headerSent s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.headerSent s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.headerSent s))
        (statesRecvSlotsNeed deps contracts (.headerSent s))
        (statesRecvStackNeed deps contracts)) := by
  v5_statesRecv_lift deps, contracts, hctx, hpl,
    spqrStatesRecv_ccTable, spqrStatesRecv_hints, spqrStatesRecv_l1, statesRecvL2,
    spqrStatesRecv_atom_ok
  intro ab x0 x1 x2 v0 v1 v2 v3 hab
  dsimp only [statesRecvSpec]
  rw [sepConj_assoc, AtomSep.sepConj_left_comm]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hout_nn, hout_al, hout_bnd,
    hself_nn, hself_al, hself_bnd, hmsg_nn, hmsg_al, hmsg_bnd, hnp, hphys, hslots⟩ => ?_
  subst x0 x1 x2
  dsimp only [StatesOwn]
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ tail, ⌜selfPtr.toNat + 928 ≤ 2 ^ 64 ∧ tail.length = 40⌝ ∗
      ptsToU64 selfPtr .full 4#64 ∗ ChunkedHeaderSentOwn m.Block (selfPtr + 8#64) .full s ∗
      ptsTo (selfPtr + 0x378#64) .full tail) ∗ _) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun tail40 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, htail40⟩ => ?_
  sep_rw [open_chunkedHeaderSentOwn m.Block s (selfPtr + 8#64)]
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs880 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H880 => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hbs880_len, _hne2_self, hepoch_self, h880_rec⟩ => ?_
  have hjt_slice :
      ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ⊢
      ptsTo (pl.atomAddr statesRecvJtAtom.id + 4#64) .discarded [0x89#8, 0x00#8] := by
    have hsub := ptsTo_discarded_subslice (pl.atomAddr statesRecvJtAtom.id)
      statesRecvJtAtom.bytes 4 2
      (by rw [statesRecvJtAtom_bytes_len]; omega)
      (by rw [statesRecvJtAtom_bytes_len]; omega)
    have heq : (statesRecvJtAtom.bytes.drop 4).take 2 = [0x89#8, 0x00#8] := by decide +kernel
    simpa only [heq] using hsub
  sep_rw [hjt_slice]
  sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
  sep_rw [messageOwn_eq_split msgPtr dqMsg msg]
  sep_rw [ptsToUninit_split2 (ab 0) 8 4088 (by omega)]
  prog_alloca_split (ab 0 + 8#64) into [32, 8, 368, 16, 8, 8, 8, 8, 3632]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter
  prog_steps 7
  refine ProofLib.V4.Tactics.wpOps_assert_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_ ?_
  · simp [ProofLib.V4.envGet, ProofLib.V4.Val.asBool, ProofLib.V4.evalCorePureOp,
      ProofLib.V4.evalCmpPred, ProofLib.V4.evalBinOp, ProofLib.V4.Val.decodeLE, BitVec.add_assoc]
    decide
  prog_steps_block
  have hself_join :
      (ptsToU64 selfPtr .full 4#64 ∗ ptsTo (selfPtr + 8#64) .full bs880) =
      ptsTo selfPtr .full (leBytes64 4#64 ++ bs880) := by
    rw [ptsTo_append (by simp [hbs880_len]), AtomSep.Pure.leBytes64_length]
    rfl
  sep_rw [hself_join]
  generalize hselfBs : (leBytes64 4#64 ++ bs880) = selfBs
  have hselfBs_len : selfBs.length = 888 := by rw [← hselfBs]; simp [hbs880_len]
  prog_materialize outPtr; intro outBs houtBs
  prog_steps_block
  simp (discharger := omega) only [← hselfBs,
    take_drop_prefix_only, val_decodeLE_w64_slice, val_decodeLE_w128_slice,
    Nat.reduceSub, ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w128,
    ptsTo_leBytes64_eq_u64, hepoch_self]
  rw [hselfBs]
  by_cases heq : msg.epoch = s.uc.epoch
  · prog_branch_true by
      rw [heq]; simp [BitVec.ule]
    by_cases hct1 : ∃ c, msg.payload = .ct1 c
    · rcases hct1 with ⟨c, hpay⟩
      rw [hpay]; dsimp only [MessagePayloadOwn]
      refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ p0, ∃ₛ p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
          ptsToU8 (msgPtr + 8#64) dqMsg 5#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
          ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1) ∗ _) ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun p0 => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun p1 => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hp0, hp1⟩ => ?_
      have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hrecv_unfold : States.recv K (.headerSent s) msg =
          match s.recv_ct1_chunk msg.epoch c with
          | .error e => .error (.panic e)
          | .ok (.stillReceiving s') => .ok { key := none, state := .headerSent s' }
          | .ok (.done s') => .ok { key := none, state := .ct1Received s' } := by
        unfold States.recv
        dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.epoch]
        simp only [hgt_f, hlt_f, hpay, ↓reduceIte, StatesResult.ofPanic, Bind.bind, Except.bind]
        cases s.recv_ct1_chunk msg.epoch c with
        | error _ => rfl
        | ok r => cases r <;> rfl
      rw [hrecv_unfold] at hnp ⊢
      cases hres : s.recv_ct1_chunk msg.epoch c with
      | error err =>
        simp [hres, StatesResult.isPanic,
          CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hnp
      | ok res =>
        prog_enter; prog_steps_block
        rw [← hselfBs]
        sep_rw [← hself_join]
        prog_alloca_split (ab 0 + 464#64) into [16, 32, 8, 8, 376, 8, 16, 880, 880, 1120, 16, 272]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        prog_enter; prog_steps_block
        apply wpOps_call_memcpy .full (ab 0 + 1808#64) (selfPtr + 8#64) 880 bs880
          hbs880_len (hab_ab_bnd hab 1808 880 (by omega))
          (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 880) (by omega))
        · rfl
        · sep_frame; exact Entails.rfl
        · sep_rw [h880_rec (ab 0 + 1808#64) (hab_ab_bnd hab 1808 880 (by omega))]
          prog_steps_block
          apply wpOps_call_v5_void_args (nArgs := 4)
            (abi := headerSentRecvCt1ChunkSpec F m.Heap m.Block
              (ab 0 + 928#64) (ab 0 + 1808#64) (msgPtr + 10#64) dqMsg s msg.epoch c res
              physAvail slotsAvail (contracts.hdrSentPN s) (contracts.hdrSentSlN s)
              contracts.hdrSentSN)
            (xs := [ab 0 + 928#64, ab 0 + 1808#64, msg.epoch, msgPtr + 10#64])
            (Q := ptsToUninit (ab 0 + 928#64) 0x370 ∗
              ChunkedHeaderSentOwn m.Block (ab 0 + 1808#64) .full s ∗
              ChunkOwn (msgPtr + 10#64) dqMsg c ∗ m.Heap physAvail slotsAvail)
          · exact ⟨ab 0 + 928#64, ab 0 + 1808#64, msgPtr + 10#64, dqMsg, s, msg.epoch, c, res,
              physAvail, slotsAvail, rfl⟩
          · rfl
          · rfl
          · dsimp only [headerSentRecvCt1ChunkSpec,
              LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.regsOfGprList,
              List.getD_cons_zero, List.getD_cons_succ]
            simp only [statesRecvPhysNeed, statesRecvSlotsNeed, StatesWf] at hphys hslots hwf
            exact pure_sepConj_intro_left
              ⟨rfl, rfl, rfl, rfl, hres, hwf,
                hab_ab_al8 hab 928 (by decide) (by omega), hab_ab_bnd hab 928 0x370 (by omega),
                hab_ab_al8 hab 1808 (by decide) (by omega), hab_ab_bnd hab 1808 0x370 (by omega),
                add_ofNat_bound (ptr := msgPtr) (n1 := 10) (n2 := 34) (by omega),
                by omega, by omega⟩ Entails.rfl
          · sep_frame; exact Entails.rfl
          · dsimp only [headerSentRecvCt1ChunkSpec]
            rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun physAfter => ?_
            rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun slotsAfter => ?_
            rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpa, hsa⟩ => ?_
            have hpa' : physAvail - statesRecvPhysNeed deps contracts (.headerSent s) ≤ physAfter := by
              simp only [statesRecvPhysNeed]; omega
            have hsa' : slotsAvail - statesRecvSlotsNeed deps contracts (.headerSent s) ≤ slotsAfter := by
              simp only [statesRecvSlotsNeed]; omega
            have hself_rec := reclaim_self_tag_bs_tail selfPtr 4#64 880 40 bs880 tail40 hbs880_len htail40 rfl
            cases res with
            | stillReceiving hs =>
              dsimp only [HeaderSentRecvCt1OutOwn]
              rw [sepConj_assoc, sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
              sep_rw [open_chunkedHeaderSentOwn m.Block hs (ab 0 + 928#64)]
              rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs880' => ?_
              rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H880' => ?_
              rw [sepConj_assoc]
              refine pure_sepConj_elim_left fun ⟨hbs880'_len, hne2', _hep', h880'_rec⟩ => ?_
              have hsp880' := ptsTo_take_drop_eq (ab 0 + 928#64) .full bs880' 504 (by omega) (by omega)
              have hsp504' := ptsTo_take_drop_eq (ab 0 + 928#64) .full (bs880'.take 504) 496
                (by simp [hbs880'_len]) (by simp [hbs880'_len])
              have hlo' := ptsTo_join_cells448_lo (ab 0 + 928#64) bs880' (by omega)
              have hhi' := ptsTo_join_cells448_hi (ab 0 + 928#64) bs880' (by omega)
              have h48' := ptsTo_join_cells48_tail (ab 0 + 928#64) bs880' (by omega)
              have hjn1' := ptsTo_join_take_drop (ab 0 + 928#64) bs880' (n := 192) (m := 256) (by omega)
              have hjn2' := ptsTo_join_take_drop (ab 0 + 928#64) bs880' (n := 448) (m := 48) (by omega)
              have h496' := ptsTo_take8_drop_eq_u64 (ab 0 + 928#64) bs880' 496 (by omega)
              have htk496' : (bs880'.take 504).take 496 = bs880'.take 496 := by rw [List.take_take]; simp
              have hdp496' : (bs880'.take 504).drop 496 = (bs880'.drop 496).take 8 := by rw [List.drop_take]
              rw [htk496', hdp496'] at hsp504'
              simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp880' hsp504' hlo' hhi' h48' hjn1' hjn2' h496'
              sep_rw [hsp880', hsp504', ← h496', ← hjn2', ← hjn1', ← hlo', ← hhi', ← h48']
              prog_steps_block
              have hne2_bv : (word64OfBytesLE bs880' 0 != 2#64) = true := by
                simp only [bne_iff_ne]; exact hne2'
              prog_branch_true by exact hne2_bv
              prog_alloca_split (ab 0 + 48#64) into
                [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
                 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              prog_enter; prog_steps_block; prog_steps_block
              apply wpOps_call_memcpy .full (ab 0 + 528#64) (ab 0 + 1432#64) 376 (bs880'.drop 504)
                (by simp [hbs880'_len]) (hab_ab_bnd hab 528 376 (by omega))
                (hab_ab_bnd hab 1432 376 (by omega))
              · rfl
              · sep_frame; exact Entails.rfl
              · prog_steps_block
                prog_enter; prog_steps_block
                prog_enter; prog_steps_block
                simp only [ptsTo_leBytes64_eq_u64]
                refine Entails.trans ?_ (bupd_elim_blk174 deps contracts ab _ _ _)
                sep_rw [ptsTo_bupd_uninit_len (addr := outPtr) houtBs,
                  reclaim_16_4_off (ab 0) 48#64 64#64 80#64 96#64 rfl rfl rfl,
                  reclaim_16_4_off (ab 0) 112#64 128#64 144#64 160#64 rfl rfl rfl,
                  reclaim_16_4_off (ab 0) 176#64 192#64 208#64 224#64 rfl rfl rfl,
                  reclaim_16_4_off (ab 0) 240#64 256#64 272#64 288#64 rfl rfl rfl,
                  reclaim_16_4_off (ab 0) 304#64 320#64 336#64 352#64 rfl rfl rfl,
                  reclaim_16_4_off (ab 0) 368#64 384#64 400#64 416#64 rfl rfl rfl]
                refine Entails.trans ?_ (AtomSep.bupd_intro _)
                sep_rw [h48', hhi', hlo', hjn1', hjn2', h496', ← hsp504', ← hsp880']
                prog_materialize (ab 0 + 464#64); intro b432 hb432
                prog_materialize (ab 0 + 480#64); intro b448 hb448
                prog_materialize (ab 0 + 512#64); intro b480 hb480
                sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 512#64) b480 hb480]
                sep_rw [messageOwn_close_chunk msgPtr dqMsg msg 5#8 c p0 p1 hmsg_bnd hp0 hp1
                  (.inr (.inr (.inr (.inl ⟨hpay, rfl⟩))))]
                sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id + 4#64) [0x89#8, 0x00#8]]
                have habLo_sp := reclaim_abLo_hdrSent_6x64 (ab 0) (word64OfBytesLE bs880 120)
                have habHi_sr :
                    (ptsTo (ab 0 + 928#64) .full bs880' ∗ ptsToUninit (ab 0 + 1808#64) 880 ∗
                      ptsToUninit (ab 0 + 2688#64) 1120 ∗ ptsToUninit (ab 0 + 3808#64) 16 ∗
                      ptsToUninit (ab 0 + 3824#64) 272) ⊢ |==> ptsToUninit (ab 0 + 928#64) 3168 := by
                  reclaim_from (ab 0), 928#64
                refine Entails.trans ?_
                  (epilogue_174_finish_ok deps contracts ab hab outPtr selfPtr
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                    (word64OfBytesLE bs880' 456) (word64OfBytesLE bs880' 72)
                    (word64OfBytesLE bs880' 448) (word64OfBytesLE bs880' 8) (word64OfBytesLE b480 0)
                    b432 b448 (bs880'.drop 504) (leBytes128 (word128OfBytesLE bs880' 480)) _ _ _
                    (.headerSent s) (.ok { key := none, state := .headerSent hs })
                    H880' (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
                    physAvail slotsAvail physAfter slotsAfter hout_bnd hb432 hb448
                    (by simp [hbs880'_len]) (by simp)
                    hpa' hsa' habLo_sp habHi_sr hself_rec
                    (pack_headerSent_result m.Block outPtr (word64OfBytesLE b480 0) hs
                      bs880' b432 b448 H880' hout_bnd hbs880'_len hb432 hb448 h880'_rec))
                sep_cancel
            | done ct1r =>
              dsimp only [HeaderSentRecvCt1OutOwn]
              rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_left]
              refine sepExists_elim fun tail368 => ?_
              rw [sepConj_assoc, sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, htail368⟩ => ?_
              prog_steps_block
              dsimp only [ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn]
              conv_lhs => simp only [BitVec.add_assoc, BitVec.reduceAdd]
              refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0 + 936#64).toNat + 504 ≤ 2 ^ 64⌝ ∗ _) ?_
              refine pure_sepConj_elim_left fun _ => ?_
              refine Entails.trans (by sep_perm : _ ⊢
                ⌜(ab 0 + 1336#64).toNat + 0x68 ≤ 2 ^ 64⌝ ∗ _) ?_
              refine pure_sepConj_elim_left fun _ => ?_
              have hopen496 := relocatable_chunkedCt1Received_prefix m.Block ct1r (ab 0 + 936#64)
                (hab_ab_bnd hab 936 496 (by omega))
              simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopen496 ⊢
              sep_rw [hopen496]
              rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs496 => ?_
              rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H496 => ?_
              rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs496_len, h496_rec⟩ => ?_
              have hlo := ptsTo_join_cells448_lo (ab 0 + 936#64) bs496 (by omega)
              have hhi := ptsTo_join_cells448_hi (ab 0 + 936#64) bs496 (by omega)
              have h48 := ptsTo_join_cells48_tail (ab 0 + 936#64) bs496 (by omega)
              have hjn1 := ptsTo_join_take_drop (ab 0 + 936#64) bs496 (n := 192) (m := 256) (by omega)
              have hjn2 := ptsTo_join_take_drop (ab 0 + 936#64) bs496 (n := 448) (m := 48) (by omega)
              rw [List.take_of_length_le (by omega : bs496.length ≤ 448 + 48)] at hjn2
              simp only [BitVec.add_assoc, BitVec.reduceAdd] at hlo hhi h48 hjn1 hjn2
              sep_rw [← hjn2, ← hjn1, ← hlo, ← hhi, ← h48]
              v5_open_log_filter pl, dqLog, logVal, hlog_le
              prog_enter; prog_steps_block
              prog_branch_true by exact logFilterOff_ule2 hlog_le
              prog_enter; prog_steps_block
              prog_enter; prog_steps_block
              simp only [ProofLib.V4.Tactics.val_encodeLE_w128, ptsTo_leBytes64_eq_u64]
              sep_rw [h48, hhi, hlo, hjn1, hjn2]
              prog_materialize (ab 0 + 464#64); intro b432 hb432
              prog_materialize (ab 0 + 480#64); intro b448 hb448
              prog_materialize (ab 0 + 512#64); intro b480 hb480
              prog_materialize (ab 0 + 528#64); intro b496 hb496
              sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 512#64) b480 hb480]
              sep_rw [logFilterOff_repack pl dqLog logVal hlog_le]
              sep_rw [messageOwn_close_chunk msgPtr dqMsg msg 5#8 c p0 p1 hmsg_bnd hp0 hp1
                (.inr (.inr (.inr (.inl ⟨hpay, rfl⟩))))]
              sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id + 4#64) [0x89#8, 0x00#8]]
              refine Entails.trans (by sep_perm : _ ⊢ ptsTo outPtr .full _ ∗ _)
                (Entails.trans (sepConj_mono_left _ (ptsTo_bupd_uninit_len (addr := outPtr) houtBs))
                  (Entails.trans (AtomSep.bupd_frame_r _ _)
                    (Entails.trans (AtomSep.bupd_mono ?_)
                      (bupd_elim_blk174 deps contracts ab _ _ _))))
              have habLo_done :
                  (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 32 ∗
                    ptsToU64 (ab 0 + 40#64) .full (word64OfBytesLE bs880 120) ∗
                    ptsToUninit (ab 0 + 48#64) 368 ∗
                    ptsTo (ab 0 + 416#64) .full (leBytes128 (word128OfBytesLE bs880 432))) ⊢
                    |==> ptsToUninit (ab 0) 432 := by
                prog_alloca_reclaim
              have habHi_done := reclaim_abHi_done (ab 0) ct1r.uc.epoch bs496 tail368
                (word128OfBytesLE bs496 480) hbs496_len htail368
              refine Entails.trans ?_
                (epilogue_174_finish_ok deps contracts ab hab outPtr selfPtr
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  (word64OfBytesLE bs496 456) (word64OfBytesLE bs496 72)
                  (word64OfBytesLE bs496 448) (word64OfBytesLE bs496 8) (word64OfBytesLE b480 0)
                  b432 b448 b496 (leBytes128 (word128OfBytesLE bs496 480)) _ _ _
                  (.headerSent s) (.ok { key := none, state := .ct1Received ct1r })
                  H496 (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
                  physAvail slotsAvail physAfter slotsAfter hout_bnd hb432 hb448 hb496 (by simp)
                  hpa' hsa' habLo_done habHi_done hself_rec ?_)
              · sep_cancel
              · refine pack_epilogue_result_none m.Block outPtr 5#64 504 (.ct1Received ct1r) _
                  (bs496 ++ leBytes64 ct1r.uc.epoch) b432 H496 (word64OfBytesLE bs496 472) hout_bnd
                  (epilogueStateBytes_length hb448 hb496 (by simp))
                  (by omega) (by simp [hbs496_len]) hb432 ?_ ?_
                · have h0 := epilogueStateBytes_take512_split 5#64 ct1r.uc.epoch
                    (word64OfBytesLE b480 0) bs496 b448 b496 0 (by omega)
                  simpa only [epilogueSliceBytes, Nat.zero_add, List.drop_zero,
                    List.take_of_length_le (by omega : bs496.length ≤ 496)] using h0
                · intro tail htail
                  dsimp only [StatesOwn, ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn]
                  refine Entails.trans ?_ (sepExists_intro _ tail)
                  refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
                  have h512 : BitVec.ofNat 64 (8 + 504) = 0x200#64 := by decide
                  have h496_bv : BitVec.ofNat 64 bs496.length = 496#64 := by rw [hbs496_len]
                  rw [h512, ptsTo_append (by simp [hbs496_len]), h496_bv, ptsTo_leBytes64_eq_u64]
                  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                    (pure_sepConj_intro_left
                      (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 504) (by omega))
                      Entails.rfl)))
                  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                    (sepConj_mono_right _ (pure_sepConj_intro_left
                      (add_ofNat_bound (ptr := outPtr + 8#64) (n1 := 0x190) (n2 := 0x68)
                        (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega))
                      Entails.rfl))))
                  have hrec := h496_rec (outPtr + 8#64)
                    (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 496) (by omega))
                  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrec ⊢
                  sep_rw [hrec]; sep_cancel
    · have hne_ct1 : ∀ c, msg.payload ≠ .ct1 c := fun c h => hct1 ⟨c, h⟩
      sep_rw [messageOwn_of_split msgPtr dqMsg msg hmsg_bnd]
      sep_rw [messageOwn_open_tag_ne msgPtr dqMsg msg (· ≠ 5#8)
        (by cases h : msg.payload <;> simp_all)]
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun tag => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Rmsg => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨htag5, hclose_msg⟩ => ?_
      prog_enter; prog_steps_block
      have hne5_bv : (BitVec.zeroExtend 32 tag != 5#32) = true := by
        simp only [bne_iff_ne]
        intro h; apply htag5
        have h1 := congrArg BitVec.toNat h
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
        exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
      prog_branch_true by exact hne5_bv
      sep_rw [hclose_msg]
      have hrecv_same : States.recv K (.headerSent s) msg =
          .ok { key := none, state := .headerSent s } := by
        have hgt_f : ¬ (s.uc.epoch < msg.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
        have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
        cases hpay : msg.payload with
        | ct1 c => exact absurd hpay (hne_ct1 c)
        | none | hdr _ | ek _ | ekCt1Ack _ | ct1Ack _ | ct2 _ =>
          simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.epoch,
            hgt_f, hlt_f, hpay]
      finish_headerSent_unchanged pl m deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
        s msg H880 physAvail slotsAvail bs880 tail40 hout_bnd hself_bnd hbs880_len htail40
        hepoch_self hself_join hselfBs houtBs h880_rec hrecv_same
  · by_cases hlt : msg.epoch < s.uc.epoch
    · have hlt_n : msg.epoch.toNat < s.uc.epoch.toNat := by simpa [BitVec.lt_def] using hlt
      prog_branch_false by
        have h1 : BitVec.ule s.uc.epoch msg.epoch = false := by simp [BitVec.ule]; omega
        simp [h1]
      sep_rw [messageOwn_of_split msgPtr dqMsg msg hmsg_bnd]
      prog_enter; prog_steps_block
      prog_branch_true by
        have h1 : BitVec.ule s.uc.epoch msg.epoch = false := by simp [BitVec.ule]; omega
        simp [h1]
      have hrecv_same : States.recv K (.headerSent s) msg =
          .ok { key := none, state := .headerSent s } := by
        have hgt_f : ¬ (s.uc.epoch < msg.epoch) := by simp only [BitVec.lt_def] at hlt ⊢; omega
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.epoch,
          hgt_f, hlt]
      finish_headerSent_unchanged pl m deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
        s msg H880 physAvail slotsAvail bs880 tail40 hout_bnd hself_bnd hbs880_len htail40
        hepoch_self hself_join hselfBs houtBs h880_rec hrecv_same
    · have hgt : s.uc.epoch < msg.epoch := by
        simp only [BitVec.lt_def] at hlt ⊢
        have hne : msg.epoch.toNat ≠ s.uc.epoch.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        omega
      have hgt_n : s.uc.epoch.toNat < msg.epoch.toNat := by simpa [BitVec.lt_def] using hgt
      prog_branch_false by
        have h1 : BitVec.ule s.uc.epoch msg.epoch = true := by simp [BitVec.ule]; omega
        have h2 : BitVec.ule msg.epoch s.uc.epoch = false := by simp [BitVec.ule]; omega
        simp [h1, h2]
      sep_rw [messageOwn_of_split msgPtr dqMsg msg hmsg_bnd]
      prog_enter; prog_steps_block
      prog_branch_false by
        have h1 : BitVec.ule s.uc.epoch msg.epoch = true := by simp [BitVec.ule]; omega
        have h2 : BitVec.ule msg.epoch s.uc.epoch = false := by simp [BitVec.ule]; omega
        simp [h1, h2]
      have hrecv_err : States.recv K (.headerSent s) msg =
          .error (.err (.epochOutOfRange msg.epoch)) := by
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.epoch, hgt]
      rw [hrecv_err]
      rw [← hselfBs]
      sep_rw [← hself_join]
      sep_rw [h880_rec (selfPtr + 8#64)
        (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 880) (by omega))]
      sep_rw [ptsTo_split_out960_err outPtr outBs houtBs]
      have hout0 : (outBs.take 8).length = 8 := by simp [houtBs]
      have hout8 : ((outBs.drop 8).take 1).length = 1 := by simp [houtBs]
      have hout16 : ((outBs.drop 16).take 8).length = 8 := by simp [houtBs]
      have hpad7 : ((outBs.drop 9).take 7).length = 7 := by simp [houtBs]
      have hpad8 : ((outBs.drop 24).take 8).length = 8 := by simp [houtBs]
      have htail928 : (outBs.drop 32).length = 928 := by simp [houtBs]
      prog_enter
      prog_steps 3
      have hab_all :
          (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 32 ∗
            ptsToU64 (ab 0 + 40#64) .full (word64OfBytesLE bs880 120) ∗
            ptsToUninit (ab 0 + 48#64) 368 ∗
            ptsTo (ab 0 + 416#64) .full (leBytes128 (word128OfBytesLE bs880 432)) ∗
            ptsToU64 (ab 0 + 432#64) .full (word64OfBytesLE bs880 456) ∗
            ptsToU64 (ab 0 + 440#64) .full (word64OfBytesLE bs880 72) ∗
            ptsToU64 (ab 0 + 448#64) .full (word64OfBytesLE bs880 448) ∗
            ptsToU64 (ab 0 + 456#64) .full (word64OfBytesLE bs880 8) ∗
            ptsToUninit (ab 0 + 464#64) 3632) ⊢ |==> ptsToUninit (ab 0) 4096 := by
        prog_alloca_reclaim
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 32 ∗
          ptsToU64 (ab 0 + 40#64) .full (word64OfBytesLE bs880 120) ∗
          ptsToUninit (ab 0 + 48#64) 368 ∗
          ptsTo (ab 0 + 416#64) .full (leBytes128 (word128OfBytesLE bs880 432)) ∗
          ptsToU64 (ab 0 + 432#64) .full (word64OfBytesLE bs880 456) ∗
          ptsToU64 (ab 0 + 440#64) .full (word64OfBytesLE bs880 72) ∗
          ptsToU64 (ab 0 + 448#64) .full (word64OfBytesLE bs880 448) ∗
          ptsToU64 (ab 0 + 456#64) .full (word64OfBytesLE bs880 8) ∗
          ptsToUninit (ab 0 + 464#64) 3632) ∗ _)
        (bupd_apply_before_store hab_all ?_)
      prog_steps_block
      apply wpTerm_tailCall_v5_void_args (nArgs := 1)
        (abi := dropGlueSpec m.Heap (selfPtr + 8#64) 0x370
          (ChunkedHeaderSentOwn m.Block (selfPtr + 8#64) .full s)
          physAvail slotsAvail deps.dropHeaderSentSN)
        (xs := [selfPtr + 8#64])
        (Q := ChunkedHeaderSentOwn m.Block (selfPtr + 8#64) .full s ∗ m.Heap physAvail slotsAvail)
        hab
      · exact ⟨selfPtr + 8#64, s, physAvail, slotsAvail, rfl⟩
      · rfl
      · rfl
      · dsimp only [dropGlueSpec, LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.regsOfGprList,
          List.getD_cons_zero]
        exact pure_sepConj_intro_left
          ⟨rfl, add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 0x370) (by omega)⟩ Entails.rfl
      · sep_frame; exact Entails.rfl
      · dsimp only [dropGlueSpec, statesRecvTailPost]
        rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun physAfter => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hpa => ?_
        simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w8,
          ptsTo_leBytes64_eq_u64]
        sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id + 4#64) [0x89#8, 0x00#8]]
        have herr := statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
          ((outBs.drop 9).take 7) ((outBs.drop 24).take 8) (outBs.drop 32)
          hout_bnd hpad7 hpad8 htail928
        sep_rw [herr]
        have hself_err :
            (ptsToU64 selfPtr .full 4#64 ∗ ptsToUninit (selfPtr + 8#64) 880 ∗
              ptsTo (selfPtr + 888#64) .full tail40) ⊢ |==> ptsToUninit selfPtr 928 :=
          reclaim_self_after_drop selfPtr 4#64 880 40 tail40 htail40 rfl
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 selfPtr .full 4#64 ∗ ptsToUninit (selfPtr + 8#64) 880 ∗
            ptsTo (selfPtr + 888#64) .full tail40) ∗ _) ?_
        refine AtomSep.goal_bupd_trans _ _ _
          (Entails.trans (sepConj_mono_left _ hself_err) (AtomSep.bupd_frame_r _ _)) ?_
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        refine Entails.trans ?_ (sepExists_intro _ physAfter)
        refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
        refine pure_sepConj_intro_left ⟨Nat.le_trans (Nat.sub_le _ _) hpa, Nat.sub_le _ _⟩ ?_
        sep_cancel

end LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmHeaderSent
