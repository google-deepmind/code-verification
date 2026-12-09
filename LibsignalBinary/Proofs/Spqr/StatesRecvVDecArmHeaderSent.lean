/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
import GeneratedLean.VDec.SpqrStatesRecvDecomp
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecSliceHelpers
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecSliceHelpers2
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics

/-!
# SPQR v1.6.0 `States::recv` VDec Arm 2 `HeaderSent` (`StatesRecvVDecArmHeaderSent`)

VDec proof of Arm 2 (`HeaderSent`, tag `4`,
`blk 22 → {83, 23} → {84 → {131 → 70 → 163, 85 → 87 → 70 → 163}, 116 → 117 → 163, 113 → 117 → 163, 24 → tailCall 8}`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmHeaderSent

open Arm64 (leBytes32 leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  bupd_intro ptsTo_append ptsToUninit_add
  sepConj_mono_left sepConj_mono_right sepConj_assoc
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement)
open VDec.IR (AllocaId AllocaBaseOk Val IRReaches)
open VDec.Lift (abiCallSpec FrameLayout)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem States StatesResult Message MessagePayload spqrPolyApi spqrAuthApi
)
open GeneratedLean.VDec.SpqrStatesRecvDecomp (
  spqrStatesRecvMachCFG spqrStatesRecvHints spqrStatesRecvIR
  spqrStatesRecv_decompiled spqrStatesRecv_all64 spqrStatesRecv_noVen
)
open LibsignalBinary.Proofs.Spqr.Defs (
  MessageOwn ChunkOwn AuthenticatorOwn SpqrByteVecOwn PolyEncoderOwn PolyDecoderOwn
  PointSliceOwn PolySliceOwn extMaxLogLevelFilterSym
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
  statesRecvMaxCalleeSN statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
  pack_tagged_statesOwn pack_optEpochSecret_none
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound ptsToUninit_split2
  relocatable_authenticatorOwn relocatable_spqrByteVecOwn relocatable_polyDecoderOwn
  relocatable_pointSliceOwn relocatable_polySliceOwn relocatable_ptsToU32 relocatable_ptsTo
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase (
  statesRecvJtAtom_bytes_len statesRecvJtAtom_entry_eq
  statesRecvCalleeEnv statesRecv_lift_abi
  EpilogueOut epilogueStateBytes epilogueStateBytes_length epilogueOut_to_raw
  MessagePayloadOwn messageOwn_eq_split messageOwn_of_split
  statesRecvResultOwn_err_epochOutOfRange
  ptsTo_bytes8_eq_u64 ptsTo_discarded_elim
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecSliceHelpers (
  rustOrd64_eval
  ptsTo_of_cells448 ptsTo_of_cells448_lo ptsTo_of_cells448_hi ptsTo_join_448_split
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecSliceHelpers2 (
  ptsTo_of_cells48_tail ptsTo_split_496_448
  ptsTo_of_cells56_tail ptsTo_split_504_448 ptsTo_split_880_504
  epilogueStateBytes_take512_of_slice epilogueStateBytes_take888_of_slice880
  relocatable_chunkedCt1Received_prefix subPState_u8_ne_true
)

/-! ## 1. Private VDec lifting, epilogue `blk 163 → 166`, and `HeaderSent` byte-slice openers -/

private theorem statesRecv_lift_spec {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl) (hpl : SpqrRecvPlacement pl)
    (abiSpec : AbiSpec)
    (hstack : abiSpec.stackNeed = 0x10a0 + statesRecvMaxCalleeSN deps contracts)
    (hpre_args : ∀ rb, abiSpec.pre rb = abiSpec.pre { x0 := rb.x0, x1 := rb.x1, x2 := rb.x2 })
    (hpost_indep : ∀ rb rb', abiSpec.post rb rb' = abiSpec.post {} {})
    (hok : ∀ (ab : AllocaId → BitVec 64) (x0 x1 x2 : BitVec 64) (v2 v3 : BitVec 128),
      AllocaBaseOk [4064] ab →
      IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
        (fun _ => abiSpec.post {} {} ∗ ptsToUninit (ab 0) 4064 ∗ emp)
        0 [.i64 x0, .i64 x1, .i64 x2, .v128 v2, .v128 v3]
        (ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
          abiSpec.pre { x0 := x0, x1 := x1, x2 := x2 } ∗
          ptsToUninit (ab 0) 4064 ∗ emp)
        (tailPost := fun _ => abiSpec.post {} {})) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx abiSpec :=
  statesRecv_lift_abi deps contracts spqrStatesRecvMachCFG spqrStatesRecvHints spqrStatesRecvIR
    hctx spqrStatesRecv_decompiled spqrStatesRecv_all64 rfl (by decide) (by decide)
    rfl rfl (by decide)
    (fun _ r hr hk ht => spqrStatesRecv_noVen pl hpl.ven_states_recv r hr hk ht)
    (by decide)
    (FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
    abiSpec hstack hpre_args hpost_indep hok

set_option maxHeartbeats 1200000 in
private theorem epilogue_163_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (post tailPost : List Val → SepProp) (frame : SepProp)
    (outPtr p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 p36 : BitVec 64)
    (p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20 : BitVec 128)
    (p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : BitVec 128)
    (w400 w408 w416 w424 w480 : BitVec 64)
    (b432 b448 b496 b880 : List (BitVec 8))
    (hbndOut : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (h432 : b432.length = 16) (h448 : b448.length = 32)
    (h496 : b496.length = 376) (h880 : b880.length = 16)
    (hpost :
      (EpilogueOut outPtr p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 p36
        p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20
        p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33
        w400 w408 w416 w424 w480 b432 b448 b496 b880 ∗
        ptsToUninit (ab 0) 4064 ∗ frame) ⊢ |==> post []) :
    IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
      post 163
      [.i64 outPtr, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .v128 p6, .i64 p7, .v128 p8,
       .v128 p9, .i64 p10, .v128 p11, .i64 p12, .v128 p13, .v128 p14, .v128 p15, .v128 p16,
       .v128 p17, .v128 p18, .v128 p19, .v128 p20, .i64 (outPtr + 0x108#64),
       .v128 p22, .v128 p23, .v128 p24, .v128 p25, .v128 p26, .v128 p27, .v128 p28, .v128 p29,
       .v128 p30, .v128 p31, .v128 p32, .v128 p33, .i64 p34, .i64 p35, .i64 p36]
      (ptsToUninit outPtr 0x3c0 ∗
        ptsToUninit (ab 0) 400 ∗
        ptsToU64 (ab 0 + 400#64) .full w400 ∗ ptsToU64 (ab 0 + 408#64) .full w408 ∗
        ptsToU64 (ab 0 + 416#64) .full w416 ∗ ptsToU64 (ab 0 + 424#64) .full w424 ∗
        ptsTo (ab 0 + 432#64) .full b432 ∗ ptsTo (ab 0 + 448#64) .full b448 ∗
        ptsToU64 (ab 0 + 480#64) .full w480 ∗ ptsToUninit (ab 0 + 488#64) 8 ∗
        ptsTo (ab 0 + 496#64) .full b496 ∗ ptsToUninit (ab 0 + 872#64) 8 ∗
        ptsTo (ab 0 + 880#64) .full b880 ∗ ptsToUninit (ab 0 + 896#64) 3168 ∗
        frame)
      (tailPost := tailPost) := by
  have ⟨hab_nn, _, hab_va⟩ := hab 0 4064 rfl
  have hab_bnd : (ab 0).toNat + 4064 ≤ 2 ^ 64 := by
    have : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega
  ir_enter; ir_steps
  ir_enter; ir_steps
  ir_enter; ir_steps
  ir_sep_rw [ptsToUninit_split2 (outPtr + 512#64) 376 72 (by decide)]
  have h1 : (outPtr + 512#64).toNat + 376 ≤ 2 ^ 64 :=
    add_ofNat_bound (ptr := outPtr) (n1 := 512) (n2 := 376) (by omega)
  have h2 : (ab 0 + 496#64).toNat + 376 ≤ 2 ^ 64 :=
    add_ofNat_bound (ptr := ab 0) (n1 := 496) (n2 := 376) (by omega)
  ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full b496)) with rvMc
  rotate_left 1
  · exact ⟨.full, b496, rfl⟩
  ir_steps
  ir_alloca_reclaim (ab 0) 4064 [400, 8, 8, 8, 8, 16, 32, 8, 8, 376, 8, 16, 3168]
  refine VDec.IR.IRReaches.bupd (AtomSep.Entails.trans ?_ hpost) ?_
  · simp only [EpilogueOut, BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd,
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega : 0 + 16 ≤ b880.length),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega : 0 + 16 ≤ b432.length),
      List.drop_zero, List.take_of_length_le (by omega : b880.length ≤ 16),
      List.take_of_length_le (by omega : b432.length ≤ 16)]
    sep_cancel
  · ir_enter; ir_ret

private theorem epilogue_163_raw_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (post tailPost : List Val → SepProp) (frame : SepProp)
    (outPtr p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 p36 : BitVec 64)
    (p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20 : BitVec 128)
    (p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : BitVec 128)
    (w400 w408 w416 w424 w480 : BitVec 64)
    (b432 b448 b496 b880 : List (BitVec 8))
    (hbndOut : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (h432 : b432.length = 16) (h448 : b448.length = 32)
    (h496 : b496.length = 376) (h880 : b880.length = 16)
    (hpost :
      (ptsTo outPtr .full (epilogueStateBytes p1 p2 p3 p4 p5 p7 p10 p12 p34 p35
          p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20
          p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33
          w400 w408 w416 w424 w480 b448 b496 b880) ∗
        ptsTo (outPtr + 0x3a0#64) .full (leBytes64 p36 ++ (leBytes64 p35 ++ b432)) ∗
        ptsToUninit (ab 0) 4064 ∗ frame) ⊢ |==> post []) :
    IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
      post 163
      [.i64 outPtr, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .v128 p6, .i64 p7, .v128 p8,
       .v128 p9, .i64 p10, .v128 p11, .i64 p12, .v128 p13, .v128 p14, .v128 p15, .v128 p16,
       .v128 p17, .v128 p18, .v128 p19, .v128 p20, .i64 (outPtr + 0x108#64),
       .v128 p22, .v128 p23, .v128 p24, .v128 p25, .v128 p26, .v128 p27, .v128 p28, .v128 p29,
       .v128 p30, .v128 p31, .v128 p32, .v128 p33, .i64 p34, .i64 p35, .i64 p36]
      (ptsToUninit outPtr 0x3c0 ∗
        ptsToUninit (ab 0) 400 ∗
        ptsToU64 (ab 0 + 400#64) .full w400 ∗ ptsToU64 (ab 0 + 408#64) .full w408 ∗
        ptsToU64 (ab 0 + 416#64) .full w416 ∗ ptsToU64 (ab 0 + 424#64) .full w424 ∗
        ptsTo (ab 0 + 432#64) .full b432 ∗ ptsTo (ab 0 + 448#64) .full b448 ∗
        ptsToU64 (ab 0 + 480#64) .full w480 ∗ ptsToUninit (ab 0 + 488#64) 8 ∗
        ptsTo (ab 0 + 496#64) .full b496 ∗ ptsToUninit (ab 0 + 872#64) 8 ∗
        ptsTo (ab 0 + 880#64) .full b880 ∗ ptsToUninit (ab 0 + 896#64) 3168 ∗
        frame)
      (tailPost := tailPost) :=
  epilogue_163_ok deps contracts ab hab post tailPost frame
    outPtr p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 p36
    p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20
    p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33
    w400 w408 w416 w424 w480 b432 b448 b496 b880 hbndOut h432 h448 h496 h880
    (by
      rw [epilogueOut_to_raw outPtr p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 p36
        p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20
        p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33
        w400 w408 w416 w424 w480 b432 b448 b496 b880 h432 h448 h496 h880, sepConj_assoc]
      exact hpost)

private theorem word64_leBytes32_ne2 (t : BitVec 32) (pad : List (BitVec 8))
    (ht : t = 0#32 ∨ t = 1#32) (hpad : pad.length = 4) :
    word64OfBytesLE (leBytes32 t ++ pad) 0 ≠ 2#64 := by
  intro h
  have h1 := congrArg (fun v : BitVec 64 => v.getLsbD 1) h
  rcases pad with _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩ <;> simp at hpad
  rcases ht with rfl | rfl
  · simp only [word64OfBytesLE, Arm64.word64OfBytesLE, Arm64.word32OfBytesLE, leBytes32,
      Arm64.leBytes32, List.cons_append, List.nil_append, BitVec.getLsbD_append] at h1
    simp at h1
  · simp only [word64OfBytesLE, Arm64.word64OfBytesLE, Arm64.word32OfBytesLE, leBytes32,
      Arm64.leBytes32, List.cons_append, List.nil_append, BitVec.getLsbD_append] at h1
    simp at h1

/-- Open `ChunkedHeaderSentOwn` (`880` B) into flat `bs880` + frame `H880`, exposing BOTH:
- `word64OfBytesLE (List.take 8 bs880) 0 ≠ 2#64` (discriminant of `PolyEncoderOwn` is `0` or `1`), and
- `word64OfBytesLE (List.take 8 (List.drop 472 bs880)) 0 = s.uc.epoch`. -/
private theorem open_chunkedHeaderSentOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (ptr : BitVec 64) :
    ChunkedHeaderSentOwn block ptr .full s ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 880 ∧
          word64OfBytesLE (List.take 8 bs) 0 ≠ 2#64 ∧
          word64OfBytesLE (List.take 8 (List.drop 472 bs)) 0 = s.uc.epoch ∧
          ∀ dst : BitVec 64, dst.toNat + 880 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢ ChunkedHeaderSentOwn block dst .full s)⌝ ∗
        ptsTo ptr .full bs ∗ H := by
  dsimp only [ChunkedHeaderSentOwn, UnchunkedEkSentOwn]
  refine pure_sepConj_elim_left fun hbnd => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ptr + 0x190#64).toNat + 0x50 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  -- Step 1: open `PolyEncoderOwn` (`400` B) keeping first `4` B tag explicit
  have hopen_enc : PolyEncoderOwn block ptr .full s.sending_ek ⊢
      ∃ₛ (bs400 : List (BitVec 8)) (He : SepProp),
        ⌜bs400.length = 400 ∧ word64OfBytesLE (List.take 8 bs400) 0 ≠ 2#64 ∧
          ∀ dst : BitVec 64, dst.toNat + 400 ≤ 2 ^ 64 →
            (ptsTo dst .full bs400 ∗ He ⊢ PolyEncoderOwn block dst .full s.sending_ek)⌝ ∗
        ptsTo ptr .full bs400 ∗ He := by
    dsimp only [PolyEncoderOwn]
    refine sepExists_elim fun pad0 => sepExists_elim fun pad1 => ?_
    refine pure_sepConj_elim_left fun ⟨_, hpad0, hpad1⟩ => ?_
    cases hs : s.sending_ek.s with
    | points pts =>
      dsimp only
      refine Entails.trans (by sep_perm : _ ⊢ ⌜pts.length = 16⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun hpts => ?_
      have htail392 : Relocatable 392 (fun p =>
          PointSliceOwn block p .full pts ∗ ptsToU32 (p + 0x180#64) .full s.sending_ek.idx ∗
          ptsTo (p + 0x184#64) .full pad1) := by
        have h1 := relocatable_pointSliceOwn block pts
        rw [hpts] at h1
        have h2 := Relocatable.seq h1 (relocatable_ptsToU32 s.sending_ek.idx)
        have h3 := Relocatable.seq h2 (relocatable_ptsTo pad1 hpad1)
        refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h3
        · change ((PointSliceOwn block p .full pts ∗ ptsToU32 (p + 0x180#64) .full s.sending_ek.idx) ∗
            ptsTo (p + 0x184#64) .full pad1) ⊢ _; sep_perm
        · change _ ⊢ ((PointSliceOwn block p .full pts ∗ ptsToU32 (p + 0x180#64) .full s.sending_ek.idx) ∗
            ptsTo (p + 0x184#64) .full pad1); sep_perm
      have hopen392 := htail392 (ptr + 8#64) (add_ofNat_bound (ptr := ptr) (n1 := 8) (n2 := 392) (by omega))
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopen392
      refine Entails.trans (by sep_perm : _ ⊢
        (PointSliceOwn block (ptr + 8#64) .full pts ∗ ptsToU32 (ptr + 0x188#64) .full s.sending_ek.idx ∗
          ptsTo (ptr + 0x18c#64) .full pad1) ∗ (ptsToU32 ptr .full 0#32 ∗ ptsTo (ptr + 4#64) .full pad0)) ?_
      refine Entails.trans (sepConj_mono_left _ hopen392) ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs392 => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun He => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hbs392, hrec392⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ ((leBytes32 0#32 ++ pad0) ++ bs392))
      refine Entails.trans ?_ (sepExists_intro _ He)
      refine pure_sepConj_intro_left ⟨by simp [hpad0, hbs392], ?_, ?_⟩ ?_
      · rw [List.take_left' (by simp [hpad0])]
        exact word64_leBytes32_ne2 0#32 pad0 (Or.inl rfl) hpad0
      · intro dst hdst
        rw [ptsTo_append (by simp [hpad0, hbs392]), ptsTo_append (by simp [hpad0])]
        have hlen4 : BitVec.ofNat 64 (leBytes32 0#32).length = 4#64 := by decide
        have hlen8 : BitVec.ofNat 64 (leBytes32 0#32 ++ pad0).length = 8#64 := by simp [hpad0]
        rw [hlen4, hlen8]
        have hr := hrec392 (dst + 8#64) (add_ofNat_bound (ptr := dst) (n1 := 8) (n2 := 392) (by omega))
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hr
        refine Entails.trans ?_ (sepExists_intro _ pad0)
        refine Entails.trans ?_ (sepExists_intro _ pad1)
        refine pure_sepConj_intro_left ⟨hdst, hpad0, hpad1⟩ ?_
        refine Entails.trans (by sep_perm : _ ⊢ (ptsTo (dst + 8#64) .full bs392 ∗ He) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ hr) ?_
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_left hpts Entails.rfl))))
        change _ ⊢ ptsTo (dst + 4#64) .full pad0 ∗ ptsToU32 (dst + 0x188#64) .full s.sending_ek.idx ∗
          ptsTo (dst + 0x18c#64) .full pad1 ∗ ptsTo dst .full (leBytes32 0#32) ∗
          PointSliceOwn block (dst + 8#64) .full pts
        sep_perm
      · rw [ptsTo_append (by simp [hpad0, hbs392]), ptsTo_append (by simp [hpad0])]
        have hlen4 : BitVec.ofNat 64 (leBytes32 0#32).length = 4#64 := by decide
        have hlen8 : BitVec.ofNat 64 (leBytes32 0#32 ++ pad0).length = 8#64 := by simp [hpad0]
        rw [hlen4, hlen8]
        dsimp only [ptsToU32]
        sep_perm
    | polys polys =>
      dsimp only
      refine Entails.trans (by sep_perm : _ ⊢ ⌜polys.length = 16⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun hpolys => ?_
      have htail392 : Relocatable 392 (fun p =>
          PolySliceOwn block p .full polys ∗ ptsToU32 (p + 0x180#64) .full s.sending_ek.idx ∗
          ptsTo (p + 0x184#64) .full pad1) := by
        have h1 := relocatable_polySliceOwn block polys
        rw [hpolys] at h1
        have h2 := Relocatable.seq h1 (relocatable_ptsToU32 s.sending_ek.idx)
        have h3 := Relocatable.seq h2 (relocatable_ptsTo pad1 hpad1)
        refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h3
        · change ((PolySliceOwn block p .full polys ∗ ptsToU32 (p + 0x180#64) .full s.sending_ek.idx) ∗
            ptsTo (p + 0x184#64) .full pad1) ⊢ _; sep_perm
        · change _ ⊢ ((PolySliceOwn block p .full polys ∗ ptsToU32 (p + 0x180#64) .full s.sending_ek.idx) ∗
            ptsTo (p + 0x184#64) .full pad1); sep_perm
      have hopen392 := htail392 (ptr + 8#64) (add_ofNat_bound (ptr := ptr) (n1 := 8) (n2 := 392) (by omega))
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopen392
      refine Entails.trans (by sep_perm : _ ⊢
        (PolySliceOwn block (ptr + 8#64) .full polys ∗ ptsToU32 (ptr + 0x188#64) .full s.sending_ek.idx ∗
          ptsTo (ptr + 0x18c#64) .full pad1) ∗ (ptsToU32 ptr .full 1#32 ∗ ptsTo (ptr + 4#64) .full pad0)) ?_
      refine Entails.trans (sepConj_mono_left _ hopen392) ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs392 => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun He => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hbs392, hrec392⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ ((leBytes32 1#32 ++ pad0) ++ bs392))
      refine Entails.trans ?_ (sepExists_intro _ He)
      refine pure_sepConj_intro_left ⟨by simp [hpad0, hbs392], ?_, ?_⟩ ?_
      · rw [List.take_left' (by simp [hpad0])]
        exact word64_leBytes32_ne2 1#32 pad0 (Or.inr rfl) hpad0
      · intro dst hdst
        rw [ptsTo_append (by simp [hpad0, hbs392]), ptsTo_append (by simp [hpad0])]
        have hlen4 : BitVec.ofNat 64 (leBytes32 1#32).length = 4#64 := by decide
        have hlen8 : BitVec.ofNat 64 (leBytes32 1#32 ++ pad0).length = 8#64 := by simp [hpad0]
        rw [hlen4, hlen8]
        have hr := hrec392 (dst + 8#64) (add_ofNat_bound (ptr := dst) (n1 := 8) (n2 := 392) (by omega))
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hr
        refine Entails.trans ?_ (sepExists_intro _ pad0)
        refine Entails.trans ?_ (sepExists_intro _ pad1)
        refine pure_sepConj_intro_left ⟨hdst, hpad0, hpad1⟩ ?_
        refine Entails.trans (by sep_perm : _ ⊢ (ptsTo (dst + 8#64) .full bs392 ∗ He) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ hr) ?_
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_left hpolys Entails.rfl))))
        change _ ⊢ ptsTo (dst + 4#64) .full pad0 ∗ ptsToU32 (dst + 0x188#64) .full s.sending_ek.idx ∗
          ptsTo (dst + 0x18c#64) .full pad1 ∗ ptsTo dst .full (leBytes32 1#32) ∗
          PolySliceOwn block (dst + 8#64) .full polys
        sep_perm
      · rw [ptsTo_append (by simp [hpad0, hbs392]), ptsTo_append (by simp [hpad0])]
        have hlen4 : BitVec.ofNat 64 (leBytes32 1#32).length = 4#64 := by decide
        have hlen8 : BitVec.ofNat 64 (leBytes32 1#32 ++ pad0).length = 8#64 := by simp [hpad0]
        rw [hlen4, hlen8]
        dsimp only [ptsToU32]
        sep_perm
  -- Step 2: open `auth + dk` (`72` B) and `PolyDecoderOwn` (`400` B), join with `s.uc.epoch` (`8` B)
  have hrel72 := Relocatable.seq (relocatable_authenticatorOwn block s.uc.auth)
    (relocatable_spqrByteVecOwn block s.uc.dk)
  have hopen72 := hrel72 (ptr + 0x190#64) (add_ofNat_bound (ptr := ptr) (n1 := 0x190) (n2 := 72) (by omega))
  have hopen_dec := relocatable_polyDecoderOwn block s.receiving_ct1 (ptr + 0x1e0#64)
    (add_ofNat_bound (ptr := ptr) (n1 := 0x1e0) (n2 := 400) (by omega))
  dsimp only at hopen72 hopen_dec
  refine Entails.trans (by sep_perm : _ ⊢
    PolyEncoderOwn block ptr .full s.sending_ek ∗
    (AuthenticatorOwn block (ptr + 0x190#64) .full s.uc.auth ∗
     SpqrByteVecOwn block (ptr + 0x190#64 + 0x30#64) .full s.uc.dk) ∗
    PolyDecoderOwn block (ptr + 0x1e0#64) .full s.receiving_ct1 ∗
    ptsToU64 (ptr + 0x190#64 + 0x48#64) .full s.uc.epoch) ?_
  refine Entails.trans (sepConj_mono_left _ hopen_enc) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs400 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun He => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hbs400, hne2, hrec400⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (AuthenticatorOwn block (ptr + 0x190#64) .full s.uc.auth ∗
     SpqrByteVecOwn block (ptr + 0x190#64 + 0x30#64) .full s.uc.dk) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hopen72) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs72 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H72 => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hbs72, hrec72⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ PolyDecoderOwn block (ptr + 0x1e0#64) .full s.receiving_ct1 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hopen_dec) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs400d => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Hd => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hbs400d, hrecd⟩ => ?_
  let bsAll := bs400 ++ (bs72 ++ (leBytes64 s.uc.epoch ++ bs400d))
  refine Entails.trans ?_ (sepExists_intro _ bsAll)
  refine Entails.trans ?_ (sepExists_intro _ (He ∗ H72 ∗ Hd))
  have hlen_all : bsAll.length = 880 := by simp [bsAll, hbs400, hbs72, hbs400d]
  have htake8 : List.take 8 bsAll = List.take 8 bs400 := by
    dsimp only [bsAll]; rw [List.take_append_of_le_length (by omega)]
  have hdrop472 : List.take 8 (List.drop 472 bsAll) = leBytes64 s.uc.epoch := by
    dsimp only [bsAll]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, show 472 - bs400.length = 72 by omega]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, show 72 - bs72.length = 0 by omega, List.drop_zero]
    exact List.take_left' (by simp)
  have hepoch_eq : word64OfBytesLE (List.take 8 (List.drop 472 bsAll)) 0 = s.uc.epoch := by
    rw [hdrop472]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 s.uc.epoch
  refine pure_sepConj_intro_left ⟨hlen_all, by rw [htake8]; exact hne2, hepoch_eq, ?_⟩ ?_
  · intro dst hdst
    dsimp only [bsAll]
    rw [ptsTo_append (by simp [hbs400, hbs72, hbs400d]),
        ptsTo_append (by simp [hbs72, hbs400d]),
        ptsTo_append (by simp [hbs400d])]
    have h400 : BitVec.ofNat 64 bs400.length = 0x190#64 := by rw [hbs400]
    have h72 : BitVec.ofNat 64 bs72.length = 0x48#64 := by rw [hbs72]
    have h8 : BitVec.ofNat 64 (leBytes64 s.uc.epoch).length = 8#64 := by simp
    rw [h400, h72, h8]
    have hdec_off : dst + 0x190#64 + 0x48#64 + 8#64 = dst + 0x1e0#64 := by
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hdec_off]
    refine pure_sepConj_intro_left hdst ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
      (pure_sepConj_intro_left (add_ofNat_bound (ptr := dst) (n1 := 0x190) (n2 := 0x50) (by omega)) Entails.rfl)))
    have hr1 := hrec400 dst (by omega)
    have hr2 := hrec72 (dst + 0x190#64) (add_ofNat_bound (ptr := dst) (n1 := 0x190) (n2 := 72) (by omega))
    have hr3 := hrecd (dst + 0x1e0#64) (add_ofNat_bound (ptr := dst) (n1 := 0x1e0) (n2 := 400) (by omega))
    change _ ⊢ PolyEncoderOwn block dst .full s.sending_ek ∗
      (AuthenticatorOwn block (dst + 0x190#64) .full s.uc.auth ∗
       SpqrByteVecOwn block (dst + 0x190#64 + 0x30#64) .full s.uc.dk ∗
       ptsTo (dst + 0x190#64 + 0x48#64) .full (leBytes64 s.uc.epoch)) ∗
      PolyDecoderOwn block (dst + 0x1e0#64) .full s.receiving_ct1
    sep_rw [hr1, hr2, hr3]
    sep_perm
  · dsimp only [bsAll]
    rw [ptsTo_append (by simp [hbs400, hbs72, hbs400d]),
        ptsTo_append (by simp [hbs72, hbs400d]),
        ptsTo_append (by simp [hbs400d])]
    have h400 : BitVec.ofNat 64 bs400.length = 0x190#64 := by rw [hbs400]
    have h72 : BitVec.ofNat 64 bs72.length = 0x48#64 := by rw [hbs72]
    have h8 : BitVec.ofNat 64 (leBytes64 s.uc.epoch).length = 8#64 := by simp
    rw [h400, h72, h8]
    have hdec_off : ptr + 0x190#64 + 0x48#64 + 8#64 = ptr + 0x1e0#64 := by
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hdec_off]
    change _ ⊢ (ptsTo ptr .full bs400 ∗ ptsTo (ptr + 0x190#64) .full bs72 ∗
      ptsToU64 (ptr + 0x190#64 + 0x48#64) .full s.uc.epoch ∗
      ptsTo (ptr + 0x1e0#64) .full bs400d) ∗ He ∗ H72 ∗ Hd
    sep_perm

private theorem messageOwn_open_tag_ne5 (msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : Message spqrPolyApi)
    (h5 : ∀ c, msg.payload ≠ .ct1 c) :
    MessageOwn msgPtr dqMsg msg ⊢
      ∃ₛ (tag : BitVec 8) (R : SepProp),
        ⌜tag ≠ 5#8 ∧ (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ R ⊢
          MessageOwn msgPtr dqMsg msg)⌝ ∗
        ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ R := by
  dsimp only [MessageOwn]
  refine pure_sepConj_elim_left fun hbnd => ?_
  cases hpay : msg.payload with
  | none =>
    rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun tail => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜tail.length = 39⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hlen => ?_
    refine Entails.trans ?_ (sepExists_intro _ 0#8)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (msgPtr + 9#64) dqMsg tail))
    refine pure_sepConj_intro_left ⟨by decide, ?_⟩ (by sep_perm)
    refine pure_sepConj_intro_left hbnd ?_
    refine Entails.trans ?_ (sepExists_intro _ tail)
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hlen Entails.rfl))
    sep_perm
  | hdr c =>
    rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun p0 => ?_
    rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun p1 => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hlen => ?_
    refine Entails.trans ?_ (sepExists_intro _ 1#8)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1))
    refine pure_sepConj_intro_left ⟨by decide, ?_⟩ (by sep_perm)
    refine pure_sepConj_intro_left hbnd ?_
    refine Entails.trans ?_ (sepExists_intro _ p0)
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p1))
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hlen Entails.rfl))
    sep_perm
  | ek c =>
    rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun p0 => ?_
    rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun p1 => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hlen => ?_
    refine Entails.trans ?_ (sepExists_intro _ 2#8)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1))
    refine pure_sepConj_intro_left ⟨by decide, ?_⟩ (by sep_perm)
    refine pure_sepConj_intro_left hbnd ?_
    refine Entails.trans ?_ (sepExists_intro _ p0)
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p1))
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hlen Entails.rfl))
    sep_perm
  | ekCt1Ack c =>
    rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun p0 => ?_
    rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun p1 => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hlen => ?_
    refine Entails.trans ?_ (sepExists_intro _ 3#8)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1))
    refine pure_sepConj_intro_left ⟨by decide, ?_⟩ (by sep_perm)
    refine pure_sepConj_intro_left hbnd ?_
    refine Entails.trans ?_ (sepExists_intro _ p0)
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p1))
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hlen Entails.rfl))
    sep_perm
  | ct1Ack _ =>
    rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun tail => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜tail.length = 39⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hlen => ?_
    refine Entails.trans ?_ (sepExists_intro _ 4#8)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (msgPtr + 9#64) dqMsg tail))
    refine pure_sepConj_intro_left ⟨by decide, ?_⟩ (by sep_perm)
    refine pure_sepConj_intro_left hbnd ?_
    refine Entails.trans ?_ (sepExists_intro _ tail)
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hlen Entails.rfl))
    sep_perm
  | ct1 c => exact absurd hpay (h5 c)
  | ct2 c =>
    rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun p0 => ?_
    rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun p1 => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hlen => ?_
    refine Entails.trans ?_ (sepExists_intro _ 6#8)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1))
    refine pure_sepConj_intro_left ⟨by decide, ?_⟩ (by sep_perm)
    refine pure_sepConj_intro_left hbnd ?_
    refine Entails.trans ?_ (sepExists_intro _ p0)
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p1))
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hlen Entails.rfl))
    sep_perm

/-! ## 2. Arm 2 (`HeaderSent`, `blk 22`) -/

set_option maxHeartbeats 1200000 in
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
  refine statesRecv_lift_spec deps contracts hctx hpl _ rfl (fun _ => rfl) (fun _ _ => rfl) ?_
  intro ab x0 x1 x2 v2 v3 hab
  dsimp only [statesRecvSpec]
  ir_pure_left ⟨hx0, hx1, hx2, hout_nn, hout_al, hout_bnd, hself_nn, hself_al, hself_bnd,
    hmsg_nn, hmsg_al, hmsg_bnd, hnp, hphys, hslots⟩
  subst x0 x1 x2
  have ⟨hab_nn, hab_al, hab_va⟩ := hab 0 4064 rfl
  have hab_bnd : (ab 0).toNat + 4064 ≤ 2 ^ 64 := by
    have : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega
  -- Unpack `StatesOwn (.headerSent s)` at `selfPtr` (`8 + 880 + 40 = 928`)
  dsimp only [StatesOwn]
  ir_exists tail40
  ir_pure_left ⟨_, htail40⟩
  ir_sep_apply (open_chunkedHeaderSentOwn m.Block s (selfPtr + 8#64))
  ir_exists bs880
  ir_exists H880
  ir_pure_left ⟨hbs880_len, _hne2_self, hepoch_self, h880_rec⟩
  have hbs504_len : (bs880.take 504).length = 504 := by simp [hbs880_len]
  have hbs448_len : ((bs880.take 504).take 448).length = 448 := by simp [hbs880_len]
  have h880_split := ptsTo_split_880_504 (selfPtr + 8#64) bs880 hbs880_len
  have h504_split := ptsTo_split_504_448 (selfPtr + 8#64) (bs880.take 504) hbs504_len
  have hcells448 := ptsTo_of_cells448 (selfPtr + 8#64) ((bs880.take 504).take 448) hbs448_len
  have hself_lo := ptsTo_of_cells448_lo (selfPtr + 8#64) ((bs880.take 504).take 448) hbs448_len
  have hself_hi := ptsTo_of_cells448_hi (selfPtr + 8#64) ((bs880.take 504).take 448) hbs448_len
  have hself_jn := ptsTo_join_448_split (selfPtr + 8#64) ((bs880.take 504).take 448) hbs448_len
  have hcells56 := ptsTo_of_cells56_tail (selfPtr + 8#64) (bs880.take 504) hbs504_len
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h880_split h504_split hcells448 hself_lo hself_hi hself_jn hcells56
  have hslice880 : ∀ o n, o + n ≤ 448 →
      List.take n (List.drop o ((bs880.take 504).take 448)) = List.take n (List.drop o bs880) := by
    intro o n hon
    rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hslice504 : ∀ o n, o + n ≤ 504 →
      List.take n (List.drop o (bs880.take 504)) = List.take n (List.drop o bs880) := by
    intro o n hon
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have h432_880 : List.drop 432 ((bs880.take 504).take 448) = List.take 16 (List.drop 432 bs880) := by
    rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take]
  have h496_880 : List.drop 496 (bs880.take 504) = List.take 8 (List.drop 496 bs880) := by
    rw [List.drop_take]
  have hepoch_504 : word64OfBytesLE (List.take 8 (List.drop 472 (bs880.take 504))) 0 = s.uc.epoch := by
    rw [hslice504 472 8 (by omega)]; exact hepoch_self
  -- Shared packer for returning unchanged `.headerSent s` (`blk 113 / 116 → 117 → 163`)
  have hstate_self : ∀ (w480 : BitVec 64) (b448 : List (BitVec 8)),
      b448.length = 32 →
      (ptsTo outPtr .full
        (epilogueStateBytes
          (word64OfBytesLE (List.drop 496 (bs880.take 504)) 0)
          (word64OfBytesLE (List.take 8 (List.drop 16 ((bs880.take 504).take 448))) 0)
          (BitVec.zeroExtend 64 4#32)
          (word64OfBytesLE (List.take 8 ((bs880.take 504).take 448)) 0)
          (word64OfBytesLE (List.take 8 (List.drop 24 ((bs880.take 504).take 448))) 0)
          (word64OfBytesLE (List.take 8 (List.drop 48 ((bs880.take 504).take 448))) 0)
          (word64OfBytesLE (List.take 8 (List.drop 96 ((bs880.take 504).take 448))) 0)
          (word64OfBytesLE (List.take 8 (List.drop 120 ((bs880.take 504).take 448))) 0)
          (word64OfBytesLE (List.take 8 (List.drop 464 (bs880.take 504))) 0)
          s.uc.epoch
          (word128OfBytesLE (List.take 16 (List.drop 32 ((bs880.take 504).take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 56 ((bs880.take 504).take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 80 ((bs880.take 504).take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 104 ((bs880.take 504).take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 128 ((bs880.take 504).take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 144 ((bs880.take 504).take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 160 ((bs880.take 504).take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 176 ((bs880.take 504).take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 192 ((bs880.take 504).take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 208 ((bs880.take 504).take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 224 ((bs880.take 504).take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 240 ((bs880.take 504).take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 256 ((bs880.take 504).take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 272 ((bs880.take 504).take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 288 ((bs880.take 504).take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 304 ((bs880.take 504).take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 320 ((bs880.take 504).take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 336 ((bs880.take 504).take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 352 ((bs880.take 504).take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 368 ((bs880.take 504).take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 384 ((bs880.take 504).take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 400 ((bs880.take 504).take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 416 ((bs880.take 504).take 448))) 0)
          (word128OfBytesLE (List.drop 432 ((bs880.take 504).take 448)) 0)
          (word64OfBytesLE (List.take 8 (List.drop 456 (bs880.take 504))) 0)
          (word64OfBytesLE (List.take 8 (List.drop 72 ((bs880.take 504).take 448))) 0)
          (word64OfBytesLE (List.take 8 (List.drop 448 (bs880.take 504))) 0)
          (word64OfBytesLE (List.take 8 (List.drop 8 ((bs880.take 504).take 448))) 0)
          w480 b448 (bs880.drop 504)
          (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 480 (bs880.take 504))) 0))) ∗ H880) ⊢
        StatesOwn m.Block outPtr .full (.headerSent s) := by
    intro w480 b448 hb448
    set stBytes := epilogueStateBytes
      (word64OfBytesLE (List.drop 496 (bs880.take 504)) 0)
      (word64OfBytesLE (List.take 8 (List.drop 16 ((bs880.take 504).take 448))) 0)
      (BitVec.zeroExtend 64 4#32)
      (word64OfBytesLE (List.take 8 ((bs880.take 504).take 448)) 0)
      (word64OfBytesLE (List.take 8 (List.drop 24 ((bs880.take 504).take 448))) 0)
      (word64OfBytesLE (List.take 8 (List.drop 48 ((bs880.take 504).take 448))) 0)
      (word64OfBytesLE (List.take 8 (List.drop 96 ((bs880.take 504).take 448))) 0)
      (word64OfBytesLE (List.take 8 (List.drop 120 ((bs880.take 504).take 448))) 0)
      (word64OfBytesLE (List.take 8 (List.drop 464 (bs880.take 504))) 0)
      s.uc.epoch
      (word128OfBytesLE (List.take 16 (List.drop 32 ((bs880.take 504).take 448))) 0)
      (word128OfBytesLE (List.take 16 (List.drop 56 ((bs880.take 504).take 448))) 0)
      (word128OfBytesLE (List.take 16 (List.drop 80 ((bs880.take 504).take 448))) 0)
      (word128OfBytesLE (List.take 16 (List.drop 104 ((bs880.take 504).take 448))) 0)
      (word128OfBytesLE (List.take 16 (List.drop 128 ((bs880.take 504).take 448))) 0)
      (word128OfBytesLE (List.take 16 (List.drop 144 ((bs880.take 504).take 448))) 0)
      (word128OfBytesLE (List.take 16 (List.drop 160 ((bs880.take 504).take 448))) 0)
      (word128OfBytesLE (List.take 16 (List.drop 176 ((bs880.take 504).take 448))) 0)
      (word128OfBytesLE (List.take 16 (List.drop 192 ((bs880.take 504).take 448))) 0)
      (word128OfBytesLE (List.take 16 (List.drop 208 ((bs880.take 504).take 448))) 0)
      (word128OfBytesLE (List.take 16 (List.drop 224 ((bs880.take 504).take 448))) 0)
      (word128OfBytesLE (List.take 16 (List.drop 240 ((bs880.take 504).take 448))) 0)
      (word128OfBytesLE (List.take 16 (List.drop 256 ((bs880.take 504).take 448))) 0)
      (word128OfBytesLE (List.take 16 (List.drop 272 ((bs880.take 504).take 448))) 0)
      (word128OfBytesLE (List.take 16 (List.drop 288 ((bs880.take 504).take 448))) 0)
      (word128OfBytesLE (List.take 16 (List.drop 304 ((bs880.take 504).take 448))) 0)
      (word128OfBytesLE (List.take 16 (List.drop 320 ((bs880.take 504).take 448))) 0)
      (word128OfBytesLE (List.take 16 (List.drop 336 ((bs880.take 504).take 448))) 0)
      (word128OfBytesLE (List.take 16 (List.drop 352 ((bs880.take 504).take 448))) 0)
      (word128OfBytesLE (List.take 16 (List.drop 368 ((bs880.take 504).take 448))) 0)
      (word128OfBytesLE (List.take 16 (List.drop 384 ((bs880.take 504).take 448))) 0)
      (word128OfBytesLE (List.take 16 (List.drop 400 ((bs880.take 504).take 448))) 0)
      (word128OfBytesLE (List.take 16 (List.drop 416 ((bs880.take 504).take 448))) 0)
      (word128OfBytesLE (List.drop 432 ((bs880.take 504).take 448)) 0)
      (word64OfBytesLE (List.take 8 (List.drop 456 (bs880.take 504))) 0)
      (word64OfBytesLE (List.take 8 (List.drop 72 ((bs880.take 504).take 448))) 0)
      (word64OfBytesLE (List.take 8 (List.drop 448 (bs880.take 504))) 0)
      (word64OfBytesLE (List.take 8 (List.drop 8 ((bs880.take 504).take 448))) 0)
      w480 b448 (bs880.drop 504)
      (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 480 (bs880.take 504))) 0))
    have hst_len : stBytes.length = 928 :=
      epilogueStateBytes_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb448 (by simp [hbs880_len]) (by simp)
    have hst_pref : stBytes.take 888 = leBytes64 4#64 ++ bs880 := by
      dsimp only [stBytes]
      have h0 : List.take 8 ((bs880.take 504).take 448) = List.take 8 bs880 := by
        rw [List.take_take, List.take_take]; rfl
      rw [h0, h432_880, h496_880, ← hepoch_self]
      simp (discharger := omega) only [hslice880, hslice504, BitVec.reduceZeroExtend]
      exact epilogueStateBytes_take888_of_slice880 4#64 w480 bs880 b448 hbs880_len
    refine pack_tagged_statesOwn m.Block outPtr 4#64 880 (.headerSent s) stBytes
      bs880 H880 hst_len (by omega) hbs880_len hst_pref ?_
    dsimp only [StatesOwn]
    refine Entails.trans ?_ (sepExists_intro _ (List.drop (8 + 880) stBytes))
    refine pure_sepConj_intro_left ⟨by omega, by simp [hst_len]⟩ ?_
    have h888 : BitVec.ofNat 64 (8 + 880) = 0x378#64 := by decide
    rw [h888]
    have hrec := h880_rec (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 880) (by omega))
    sep_rw [hrec]
    sep_cancel
  -- `blk 0`: jump-table dispatch tag `4` → index `2` → `0x0089 = 137` → `blk 22`
  have hjt : (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs).symAddr 23 =
      pl.atomAddr statesRecvJtAtom.id := BitVec.add_zero _
  ir_enter
  ir_steps
  ir_load16_u32_slice_dq .discarded, (pl.atomAddr statesRecvJtAtom.id), 2, statesRecvJtAtom.bytes,
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [hjt]; congr 1),
    (by rw [statesRecvJtAtom_bytes_len]; omega)
  rw [statesRecvJtAtom_entry_eq 2 (by omega)]
  ir_switch (137#64)
  -- `blk 22`: split `MessageOwn`, split `bs880` (`448 + 56 + 376`), step
  ir_sep_rw [messageOwn_eq_split msgPtr dqMsg msg]
  ir_pure_left _
  ir_enter
  rw [hepoch_504] at hcells56
  ir_sep_rw [← h880_split, ← h504_split, ← hcells448, ← hcells56]
  ir_steps
  have hord := rustOrd64_eval msg.epoch s.uc.epoch
  simp only [AtomSep.logicalPState, hord]
  -- Branch on `msg.epoch == s.uc.epoch`
  by_cases heq : msg.epoch = s.uc.epoch
  · -- `msg.epoch = s.uc.epoch` → `blk 83`
    have hcmp_eq :
        (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
         else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 0#32 := by
      rw [heq]; simp
    rw [hcmp_eq]
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    refine VDec.IR.IRReaches.conseq (by
      sep_rw [Entails.of_eq hself_hi, Entails.of_eq hself_lo, Entails.of_eq hself_jn,
              Entails.of_eq hcells56, Entails.of_eq h504_split]
      exact Entails.rfl) ?_
    cases hpay : msg.payload with
    | ct1 c =>
      -- `blk 83` (`tag = 5#8`) → `blk 84` (`sym 3` memcpy 880B, `sym 12` headerSentRecvCt1ChunkSpec)
      dsimp only [MessagePayloadOwn]
      ir_exists p0
      ir_exists p1
      ir_pure_left ⟨hp0, hp1⟩
      ir_enter; ir_steps
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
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
        | error e => rfl
        | ok r => cases r <;> rfl
      rw [hrecv_unfold] at hnp ⊢
      cases hres : s.recv_ct1_chunk msg.epoch c with
      | error err =>
        simp [hres, StatesResult.isPanic,
          CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hnp
      | ok res =>
        -- `blk 84`: rejoin full `880` B `bs880` at `selfPtr + 8`, call `memcpy(ab 0 + 1776, selfPtr + 8, 880)`
        ir_enter
        ir_sep_rw [h880_split]
        ir_alloca_split (ab 0 + 432#64) [464, 880, 880, 1408]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofInt_ofNat]
        ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full bs880)) with rvMc0
        rotate_left 1
        · exact ⟨.full, bs880, rfl⟩
        · refine ⟨by simp [hbs880_len],
            add_ofNat_bound (ptr := ab 0) (n1 := 1776) (n2 := 880) (by omega),
            add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 880) (by omega)⟩
        ir_pure_left _
        ir_steps
        -- Re-pack `ChunkedHeaderSentOwn` at `ab 0 + 1776` for `sym 12`
        ir_sep_apply (h880_rec (ab 0 + 1776#64) (add_ofNat_bound (ptr := ab 0) (n1 := 1776) (n2 := 880) (by omega)))
        ir_call (abiCallSpec 4 0 (headerSentRecvCt1ChunkSpec F m.Heap m.Block
            (ab 0 + 896#64) (ab 0 + 1776#64) (msgPtr + 10#64) dqMsg s msg.epoch c res
            physAvail slotsAvail (contracts.hdrSentPN s) (contracts.hdrSentSlN s) contracts.hdrSentSN))
        rotate_left 1
        · exact ⟨ab 0 + 896#64, ab 0 + 1776#64, msgPtr + 10#64, dqMsg, s, msg.epoch, c, res, physAvail, slotsAvail, rfl⟩
        · simp only [statesRecvPhysNeed, statesRecvSlotsNeed, StatesWf] at hphys hslots hwf
          refine ⟨rfl, rfl, rfl, rfl, hres, hwf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
          · exact add_ofNat_bound (ptr := ab 0) (n1 := 896) (n2 := 0x370) (by omega)
          · rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
          · exact add_ofNat_bound (ptr := ab 0) (n1 := 1776) (n2 := 0x370) (by omega)
          · exact add_ofNat_bound (ptr := msgPtr) (n1 := 10) (n2 := 34) (by omega)
          · omega
          · omega
        ir_exists physAfter
        ir_exists slotsAfter
        ir_pure_left ⟨hpa, hsa⟩
        have hmsg_close :
            (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 5#8 ∗
             ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
             ptsTo (msgPtr + 0x2c#64) dqMsg p1) ⊢ MessageOwn msgPtr dqMsg msg := by
          dsimp only [MessageOwn]; rw [hpay]
          refine pure_sepConj_intro_left hmsg_bnd ?_
          refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p0))
          refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p1))
          refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hp0, hp1⟩ Entails.rfl))
          sep_perm
        cases res with
        | stillReceiving hs =>
          -- `HeaderSentRecvCt1OutOwn (.stillReceiving hs)`: first word ≠ 2 → `blk 131 → blk 70 → blk 163`
          dsimp only [HeaderSentRecvCt1OutOwn]
          ir_pure_left _
          ir_sep_apply (open_chunkedHeaderSentOwn m.Block hs (ab 0 + 896#64))
          ir_exists bs880'
          ir_exists H880'
          ir_pure_left ⟨hbs880'_len, hne2', _hep', h880'_rec⟩
          have hbs504'_len : (bs880'.take 504).length = 504 := by simp [hbs880'_len]
          have hbs448'_len : ((bs880'.take 504).take 448).length = 448 := by simp [hbs880'_len]
          have h880'_split := ptsTo_split_880_504 (ab 0 + 896#64) bs880' hbs880'_len
          have h504'_split := ptsTo_split_504_448 (ab 0 + 896#64) (bs880'.take 504) hbs504'_len
          have h896_448 := ptsTo_of_cells448 (ab 0 + 896#64) ((bs880'.take 504).take 448) hbs448'_len
          have h896_lo := ptsTo_of_cells448_lo (ab 0 + 896#64) ((bs880'.take 504).take 448) hbs448'_len
          have h896_hi := ptsTo_of_cells448_hi (ab 0 + 896#64) ((bs880'.take 504).take 448) hbs448'_len
          have h896_jn := ptsTo_join_448_split (ab 0 + 896#64) ((bs880'.take 504).take 448) hbs448'_len
          have h896_56 := ptsTo_of_cells56_tail (ab 0 + 896#64) (bs880'.take 504) hbs504'_len
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at h880'_split h504'_split h896_448 h896_lo h896_hi h896_jn h896_56
          ir_sep_rw [← h880'_split, ← h504'_split, ← h896_448, ← h896_56]
          ir_steps
          have hne2_flag : Arm64.ConditionHolds .NE
              (AtomSep.subPState (word64OfBytesLE (List.take 8 ((bs880'.take 504).take 448)) 0) 2#64) = true := by
            have h0 : List.take 8 ((bs880'.take 504).take 448) = List.take 8 bs880' := by
              rw [List.take_take, List.take_take]; rfl
            rw [h0]
            simp only [Arm64.ConditionHolds, AtomSep.subPState, AtomSep.AddWithCarry, ↓reduceIte,
              Bool.not_eq_true', beq_eq_false_iff_ne]
            intro h
            apply hne2'
            apply BitVec.eq_of_toNat_eq
            have h1 := congrArg BitVec.toNat h
            simp at h1 ⊢
            omega
          refine ⟨fun _ => ?_, fun h => absurd hne2_flag (by rw [h]; decide)⟩
          -- `blk 131`: copy `0..504` of `ab 0 + 896`, call `sym 3` `memcpy(ab 0 + 496, ab 0 + 1400, 376)`, jump `70 → 163`
          ir_enter
          ir_steps
          ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8, 376, 8]
          simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofInt_ofNat]
          ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full (bs880'.drop 504))) with rvMc1
          rotate_left 1
          · exact ⟨.full, bs880'.drop 504, rfl⟩
          · refine ⟨by simp [hbs880'_len],
              add_ofNat_bound (ptr := ab 0) (n1 := 496) (n2 := 376) (by omega),
              add_ofNat_bound (ptr := ab 0) (n1 := 1400) (n2 := 376) (by omega)⟩
          ir_steps
          -- `blk 70 → blk 163`
          ir_enter; ir_steps
          simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
          ir_alloca_reclaim (ab 0) 400 [8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
          refine VDec.IR.IRReaches.conseq (by
            simp only [BitVec.ofNat_eq_ofNat]
            sep_rw [Entails.of_eq h896_hi, Entails.of_eq h896_lo, Entails.of_eq h896_jn,
                    Entails.of_eq h896_56, Entails.of_eq h504'_split, Entails.of_eq h880'_split]
            exact Entails.rfl) ?_
          ir_alloca_reclaim selfPtr 928 [8, 880, 40]
          ir_alloca_reclaim (ab 0 + 896#64) 3168 [880, 880, 1408]
          ir_materialize_uninit (ab 0 + 432#64) b432 hb432
          ir_materialize_uninit (ab 0 + 448#64) b448 hb448
          ir_materialize_uninit (ab 0 + 480#64) b480 hb480
          ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
          refine VDec.IR.IRReaches.conseq ?_
            (epilogue_163_raw_ok deps contracts ab hab _ _
              (ptsToUninit selfPtr 928 ∗ H880' ∗
                ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 5#8 ∗
                ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
                ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal)
              outPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (word64OfBytesLE (List.take 8 (List.drop 456 (bs880'.take 504))) 0)
              (word64OfBytesLE (List.take 8 (List.drop 72 ((bs880'.take 504).take 448))) 0)
              (word64OfBytesLE (List.take 8 (List.drop 448 (bs880'.take 504))) 0)
              (word64OfBytesLE (List.take 8 (List.drop 8 ((bs880'.take 504).take 448))) 0)
              (word64OfBytesLE b480 0) b432 b448 (bs880'.drop 504)
              (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 480 (bs880'.take 504))) 0))
              hout_bnd hb432 hb448 (by simp [hbs880'_len]) (by simp) ?_)
          · simp only [BitVec.ofNat_eq_ofNat]
            sep_cancel
          · refine Entails.trans ?_ (bupd_intro _)
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAfter))
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAfter))
            have hpa' : physAvail - statesRecvPhysNeed deps contracts (.headerSent s) ≤ physAfter := by
              simp only [statesRecvPhysNeed]; omega
            have hsa' : slotsAvail - statesRecvSlotsNeed deps contracts (.headerSent s) ≤ slotsAfter := by
              simp only [statesRecvSlotsNeed]; omega
            refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpa', hsa'⟩ Entails.rfl))
            have hslice880' : ∀ o n, o + n ≤ 448 →
                List.take n (List.drop o ((bs880'.take 504).take 448)) = List.take n (List.drop o bs880') := by
              intro o n hon
              rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
            have hslice504' : ∀ o n, o + n ≤ 504 →
                List.take n (List.drop o (bs880'.take 504)) = List.take n (List.drop o bs880') := by
              intro o n hon
              rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
            have h432' : List.drop 432 ((bs880'.take 504).take 448) = List.take 16 (List.drop 432 bs880') := by
              rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take]
            have h496' : List.drop 496 (bs880'.take 504) = List.take 8 (List.drop 496 bs880') := by
              rw [List.drop_take]
            have hstate :
                (ptsTo outPtr .full
                  (epilogueStateBytes
                    (word64OfBytesLE (List.drop 496 (bs880'.take 504)) 0)
                    (word64OfBytesLE (List.take 8 (List.drop 16 ((bs880'.take 504).take 448))) 0)
                    (BitVec.zeroExtend 64 4#32)
                    (word64OfBytesLE (List.take 8 ((bs880'.take 504).take 448)) 0)
                    (word64OfBytesLE (List.take 8 (List.drop 24 ((bs880'.take 504).take 448))) 0)
                    (word64OfBytesLE (List.take 8 (List.drop 48 ((bs880'.take 504).take 448))) 0)
                    (word64OfBytesLE (List.take 8 (List.drop 96 ((bs880'.take 504).take 448))) 0)
                    (word64OfBytesLE (List.take 8 (List.drop 120 ((bs880'.take 504).take 448))) 0)
                    (word64OfBytesLE (List.take 8 (List.drop 464 (bs880'.take 504))) 0)
                    (word64OfBytesLE (List.take 8 (List.drop 472 (bs880'.take 504))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 32 ((bs880'.take 504).take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 56 ((bs880'.take 504).take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 80 ((bs880'.take 504).take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 104 ((bs880'.take 504).take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 128 ((bs880'.take 504).take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 144 ((bs880'.take 504).take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 160 ((bs880'.take 504).take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 176 ((bs880'.take 504).take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 192 ((bs880'.take 504).take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 208 ((bs880'.take 504).take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 224 ((bs880'.take 504).take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 240 ((bs880'.take 504).take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 256 ((bs880'.take 504).take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 272 ((bs880'.take 504).take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 288 ((bs880'.take 504).take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 304 ((bs880'.take 504).take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 320 ((bs880'.take 504).take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 336 ((bs880'.take 504).take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 352 ((bs880'.take 504).take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 368 ((bs880'.take 504).take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 384 ((bs880'.take 504).take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 400 ((bs880'.take 504).take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 416 ((bs880'.take 504).take 448))) 0)
                    (word128OfBytesLE (List.drop 432 ((bs880'.take 504).take 448)) 0)
                    (word64OfBytesLE (List.take 8 (List.drop 456 (bs880'.take 504))) 0)
                    (word64OfBytesLE (List.take 8 (List.drop 72 ((bs880'.take 504).take 448))) 0)
                    (word64OfBytesLE (List.take 8 (List.drop 448 (bs880'.take 504))) 0)
                    (word64OfBytesLE (List.take 8 (List.drop 8 ((bs880'.take 504).take 448))) 0)
                    (word64OfBytesLE b480 0) b448 (bs880'.drop 504)
                    (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 480 (bs880'.take 504))) 0))) ∗ H880') ⊢
                  StatesOwn m.Block outPtr .full (.headerSent hs) := by
              set stBytes := epilogueStateBytes
                (word64OfBytesLE (List.drop 496 (bs880'.take 504)) 0)
                (word64OfBytesLE (List.take 8 (List.drop 16 ((bs880'.take 504).take 448))) 0)
                (BitVec.zeroExtend 64 4#32)
                (word64OfBytesLE (List.take 8 ((bs880'.take 504).take 448)) 0)
                (word64OfBytesLE (List.take 8 (List.drop 24 ((bs880'.take 504).take 448))) 0)
                (word64OfBytesLE (List.take 8 (List.drop 48 ((bs880'.take 504).take 448))) 0)
                (word64OfBytesLE (List.take 8 (List.drop 96 ((bs880'.take 504).take 448))) 0)
                (word64OfBytesLE (List.take 8 (List.drop 120 ((bs880'.take 504).take 448))) 0)
                (word64OfBytesLE (List.take 8 (List.drop 464 (bs880'.take 504))) 0)
                (word64OfBytesLE (List.take 8 (List.drop 472 (bs880'.take 504))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 32 ((bs880'.take 504).take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 56 ((bs880'.take 504).take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 80 ((bs880'.take 504).take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 104 ((bs880'.take 504).take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 128 ((bs880'.take 504).take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 144 ((bs880'.take 504).take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 160 ((bs880'.take 504).take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 176 ((bs880'.take 504).take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 192 ((bs880'.take 504).take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 208 ((bs880'.take 504).take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 224 ((bs880'.take 504).take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 240 ((bs880'.take 504).take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 256 ((bs880'.take 504).take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 272 ((bs880'.take 504).take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 288 ((bs880'.take 504).take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 304 ((bs880'.take 504).take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 320 ((bs880'.take 504).take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 336 ((bs880'.take 504).take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 352 ((bs880'.take 504).take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 368 ((bs880'.take 504).take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 384 ((bs880'.take 504).take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 400 ((bs880'.take 504).take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 416 ((bs880'.take 504).take 448))) 0)
                (word128OfBytesLE (List.drop 432 ((bs880'.take 504).take 448)) 0)
                (word64OfBytesLE (List.take 8 (List.drop 456 (bs880'.take 504))) 0)
                (word64OfBytesLE (List.take 8 (List.drop 72 ((bs880'.take 504).take 448))) 0)
                (word64OfBytesLE (List.take 8 (List.drop 448 (bs880'.take 504))) 0)
                (word64OfBytesLE (List.take 8 (List.drop 8 ((bs880'.take 504).take 448))) 0)
                (word64OfBytesLE b480 0) b448 (bs880'.drop 504)
                (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 480 (bs880'.take 504))) 0))
              have hst_len : stBytes.length = 928 :=
                epilogueStateBytes_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb448 (by simp [hbs880'_len]) (by simp)
              have hst_pref : stBytes.take 888 = leBytes64 4#64 ++ bs880' := by
                dsimp only [stBytes]
                have h0 : List.take 8 ((bs880'.take 504).take 448) = List.take 8 bs880' := by
                  rw [List.take_take, List.take_take]; rfl
                rw [h0, h432', h496']
                simp (discharger := omega) only [hslice880', hslice504', BitVec.reduceZeroExtend]
                exact epilogueStateBytes_take888_of_slice880 4#64 (word64OfBytesLE b480 0) bs880' b448 hbs880'_len
              refine pack_tagged_statesOwn m.Block outPtr 4#64 880 (.headerSent hs) stBytes
                bs880' H880' hst_len (by omega) hbs880'_len hst_pref ?_
              dsimp only [StatesOwn]
              refine Entails.trans ?_ (sepExists_intro _ (List.drop (8 + 880) stBytes))
              refine pure_sepConj_intro_left ⟨by omega, by simp [hst_len]⟩ ?_
              have h888 : BitVec.ofNat 64 (8 + 880) = 0x378#64 := by decide
              rw [h888]
              have hrec := h880'_rec (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 880) (by omega))
              sep_rw [hrec]
              sep_cancel
            have hopt := pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64)
              (word64OfBytesLE (List.take 8 (List.drop 472 (bs880'.take 504))) 0) b432
              (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
            dsimp only [StatesRecvResultOwn]
            set optBytes := leBytes64 18446744073709551615#64 ++
              (leBytes64 (word64OfBytesLE (List.take 8 (List.drop 472 (bs880'.take 504))) 0) ++ b432)
            refine Entails.trans (sepConj_mono_right _ (by sep_perm :
                (ptsTo (outPtr + 0x3a0#64) .full optBytes ∗
                  ptsToUninit (ab 0) 4064 ∗ ptsToUninit selfPtr 928 ∗ H880' ∗
                  ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 5#8 ∗
                  ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                  ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
                  ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                  m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal) ⊢
                (H880' ∗ ptsTo (outPtr + 0x3a0#64) .full optBytes ∗
                  ptsToUninit selfPtr 928 ∗
                  (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 5#8 ∗
                   ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                   ptsTo (msgPtr + 0x2c#64) dqMsg p1) ∗
                  ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                  m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal ∗
                  ptsToUninit (ab 0) 4064))) ?_
            rw [← sepConj_assoc]
            refine Entails.trans (sepConj_mono_left _ hstate) ?_
            sep_rw [hopt, hmsg_close,
              ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
            sep_cancel
        | done ct1r =>
          -- `HeaderSentRecvCt1OutOwn (.done ct1r)`: tag `2#64` → `blk 85 → blk 87 → blk 70 → blk 163`
          dsimp only [HeaderSentRecvCt1OutOwn, ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn]
          ir_exists tail368
          ir_pure_left ⟨_, htail368⟩
          ir_pure_left _
          ir_pure_left _
          ir_steps
          refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          have hopen496 := relocatable_chunkedCt1Received_prefix m.Block ct1r (ab 0 + 904#64)
            (add_ofNat_bound (ptr := ab 0) (n1 := 904) (n2 := 496) (by omega))
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopen496 ⊢
          ir_sep_apply hopen496
          ir_exists bs496
          ir_exists H496
          ir_pure_left ⟨hbs496_len, h496_rec⟩
          have hbs448_ct1 : (bs496.take 448).length = 448 := by simp [hbs496_len]
          have h496_split := ptsTo_split_496_448 (ab 0 + 904#64) bs496 hbs496_len
          have h904_448 := ptsTo_of_cells448 (ab 0 + 904#64) (bs496.take 448) hbs448_ct1
          have h904_lo := ptsTo_of_cells448_lo (ab 0 + 904#64) (bs496.take 448) hbs448_ct1
          have h904_hi := ptsTo_of_cells448_hi (ab 0 + 904#64) (bs496.take 448) hbs448_ct1
          have h904_jn := ptsTo_join_448_split (ab 0 + 904#64) (bs496.take 448) hbs448_ct1
          have h904_48 := ptsTo_of_cells48_tail (ab 0 + 904#64) bs496 hbs496_len
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at h496_split h904_448 h904_lo h904_hi h904_jn h904_48
          have _hlog_sym : (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs).symAddr 24 =
              pl.symAddr extMaxLogLevelFilterSym := rfl
          ir_sep_apply (show LogFilterOff pl dqLog logVal ⊢
            ⌜logVal.toNat ≤ 1⌝ ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal from Entails.rfl)
          ir_pure_left hlog_le
          ir_enter
          ir_sep_rw [← h496_split, ← h904_448, ← h904_48]
          ir_steps
          refine ⟨fun _ => ?_, fun h => absurd
            (by simp [BitVec.le_def]; omega : Arm64.ConditionHolds .LS (AtomSep.subPState logVal 2#64) = true)
            (by rw [h]; decide)⟩
          -- `blk 87 → blk 70 → blk 163`
          ir_enter; ir_steps
          ir_enter; ir_steps
          simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
          ir_alloca_reclaim (ab 0) 400 [8, 8, 368, 16]
          refine VDec.IR.IRReaches.conseq (by
            simp only [BitVec.ofNat_eq_ofNat]
            sep_rw [Entails.of_eq h904_hi, Entails.of_eq h904_lo, Entails.of_eq h904_jn,
                    Entails.of_eq h904_48, Entails.of_eq h496_split]
            exact Entails.rfl) ?_
          ir_alloca_reclaim selfPtr 928 [8, 880, 40]
          ir_alloca_reclaim (ab 0 + 896#64) 3168 [8, 496, 8, 368, 880, 1120, 16, 272]
          ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8, 376, 8]
          ir_materialize_uninit (ab 0 + 432#64) b432 hb432
          ir_materialize_uninit (ab 0 + 448#64) b448 hb448
          ir_materialize_uninit (ab 0 + 480#64) b480 hb480
          ir_materialize_uninit (ab 0 + 496#64) b496 hb496
          ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
          refine VDec.IR.IRReaches.conseq ?_
            (epilogue_163_raw_ok deps contracts ab hab _ _
              (ptsToUninit selfPtr 928 ∗ H496 ∗
                ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 5#8 ∗
                ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
                ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                m.Heap physAfter slotsAfter ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal)
              outPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (word64OfBytesLE (List.take 8 (List.drop 456 bs496)) 0)
              (word64OfBytesLE (List.take 8 (List.drop 72 (bs496.take 448))) 0)
              (word64OfBytesLE (List.take 8 (List.drop 448 bs496)) 0)
              (word64OfBytesLE (List.take 8 (List.drop 8 (bs496.take 448))) 0)
              (word64OfBytesLE b480 0) b432 b448 b496
              (leBytes128 (word128OfBytesLE (List.drop 480 bs496) 0))
              hout_bnd hb432 hb448 hb496 (by simp) ?_)
          · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
            sep_cancel
          · refine Entails.trans ?_ (bupd_intro _)
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAfter))
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAfter))
            have hpa' : physAvail - statesRecvPhysNeed deps contracts (.headerSent s) ≤ physAfter := by
              simp only [statesRecvPhysNeed]; omega
            have hsa' : slotsAvail - statesRecvSlotsNeed deps contracts (.headerSent s) ≤ slotsAfter := by
              simp only [statesRecvSlotsNeed]; omega
            refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpa', hsa'⟩ Entails.rfl))
            have hslice496 : ∀ o n, o + n ≤ 448 →
                List.take n (List.drop o (bs496.take 448)) = List.take n (List.drop o bs496) := by
              intro o n hon
              rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
            have h432_496 : List.drop 432 (bs496.take 448) = List.take 16 (List.drop 432 bs496) := by
              rw [List.drop_take]
            have hstate :
                (ptsTo outPtr .full
                  (epilogueStateBytes ct1r.uc.epoch
                    (word64OfBytesLE (List.take 8 (List.drop 16 (bs496.take 448))) 0)
                    (BitVec.zeroExtend 64 5#32)
                    (word64OfBytesLE (List.take 8 (bs496.take 448)) 0)
                    (word64OfBytesLE (List.take 8 (List.drop 24 (bs496.take 448))) 0)
                    (word64OfBytesLE (List.take 8 (List.drop 48 (bs496.take 448))) 0)
                    (word64OfBytesLE (List.take 8 (List.drop 96 (bs496.take 448))) 0)
                    (word64OfBytesLE (List.take 8 (List.drop 120 (bs496.take 448))) 0)
                    (word64OfBytesLE (List.take 8 (List.drop 464 bs496)) 0)
                    (word64OfBytesLE (List.take 8 (List.drop 472 bs496)) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 32 (bs496.take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 56 (bs496.take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 80 (bs496.take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 104 (bs496.take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 128 (bs496.take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 144 (bs496.take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 160 (bs496.take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 176 (bs496.take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 192 (bs496.take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 208 (bs496.take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 224 (bs496.take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 240 (bs496.take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 256 (bs496.take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 272 (bs496.take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 288 (bs496.take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 304 (bs496.take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 320 (bs496.take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 336 (bs496.take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 352 (bs496.take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 368 (bs496.take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 384 (bs496.take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 400 (bs496.take 448))) 0)
                    (word128OfBytesLE (List.take 16 (List.drop 416 (bs496.take 448))) 0)
                    (word128OfBytesLE (List.drop 432 (bs496.take 448)) 0)
                    (word64OfBytesLE (List.take 8 (List.drop 456 bs496)) 0)
                    (word64OfBytesLE (List.take 8 (List.drop 72 (bs496.take 448))) 0)
                    (word64OfBytesLE (List.take 8 (List.drop 448 bs496)) 0)
                    (word64OfBytesLE (List.take 8 (List.drop 8 (bs496.take 448))) 0)
                    (word64OfBytesLE b480 0) b448 b496
                    (leBytes128 (word128OfBytesLE (List.drop 480 bs496) 0))) ∗ H496) ⊢
                  StatesOwn m.Block outPtr .full (.ct1Received ct1r) := by
              set stBytes := epilogueStateBytes ct1r.uc.epoch
                (word64OfBytesLE (List.take 8 (List.drop 16 (bs496.take 448))) 0)
                (BitVec.zeroExtend 64 5#32)
                (word64OfBytesLE (List.take 8 (bs496.take 448)) 0)
                (word64OfBytesLE (List.take 8 (List.drop 24 (bs496.take 448))) 0)
                (word64OfBytesLE (List.take 8 (List.drop 48 (bs496.take 448))) 0)
                (word64OfBytesLE (List.take 8 (List.drop 96 (bs496.take 448))) 0)
                (word64OfBytesLE (List.take 8 (List.drop 120 (bs496.take 448))) 0)
                (word64OfBytesLE (List.take 8 (List.drop 464 bs496)) 0)
                (word64OfBytesLE (List.take 8 (List.drop 472 bs496)) 0)
                (word128OfBytesLE (List.take 16 (List.drop 32 (bs496.take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 56 (bs496.take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 80 (bs496.take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 104 (bs496.take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 128 (bs496.take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 144 (bs496.take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 160 (bs496.take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 176 (bs496.take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 192 (bs496.take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 208 (bs496.take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 224 (bs496.take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 240 (bs496.take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 256 (bs496.take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 272 (bs496.take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 288 (bs496.take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 304 (bs496.take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 320 (bs496.take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 336 (bs496.take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 352 (bs496.take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 368 (bs496.take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 384 (bs496.take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 400 (bs496.take 448))) 0)
                (word128OfBytesLE (List.take 16 (List.drop 416 (bs496.take 448))) 0)
                (word128OfBytesLE (List.drop 432 (bs496.take 448)) 0)
                (word64OfBytesLE (List.take 8 (List.drop 456 bs496)) 0)
                (word64OfBytesLE (List.take 8 (List.drop 72 (bs496.take 448))) 0)
                (word64OfBytesLE (List.take 8 (List.drop 448 bs496)) 0)
                (word64OfBytesLE (List.take 8 (List.drop 8 (bs496.take 448))) 0)
                (word64OfBytesLE b480 0) b448 b496
                (leBytes128 (word128OfBytesLE (List.drop 480 bs496) 0))
              have hst_len : stBytes.length = 928 :=
                epilogueStateBytes_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb448 hb496 (by simp)
              have hst_pref : stBytes.take 512 = leBytes64 5#64 ++ (bs496 ++ leBytes64 ct1r.uc.epoch) := by
                dsimp only [stBytes]
                have h0 : List.take 8 (bs496.take 448) = List.take 8 bs496 := by rw [List.take_take]; rfl
                rw [h0, h432_496]
                simp (discharger := omega) only [hslice496, BitVec.reduceZeroExtend]
                exact epilogueStateBytes_take512_of_slice 5#64 ct1r.uc.epoch (word64OfBytesLE b480 0) bs496 b448 b496 hbs496_len
              refine pack_tagged_statesOwn m.Block outPtr 5#64 504 (.ct1Received ct1r) stBytes
                (bs496 ++ leBytes64 ct1r.uc.epoch) H496 hst_len (by omega) (by simp [hbs496_len]) hst_pref ?_
              dsimp only [StatesOwn, ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn]
              refine Entails.trans ?_ (sepExists_intro _ (List.drop (8 + 504) stBytes))
              refine pure_sepConj_intro_left ⟨by omega, by simp [hst_len]⟩ ?_
              have h512 : BitVec.ofNat 64 (8 + 504) = 0x200#64 := by decide
              rw [h512, ptsTo_append (by simp [hbs496_len])]
              have h496_bv : BitVec.ofNat 64 bs496.length = 496#64 := by rw [hbs496_len]
              rw [h496_bv]
              refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                (pure_sepConj_intro_left (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 504) (by omega)) Entails.rfl)))
              refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _
                (pure_sepConj_intro_left (add_ofNat_bound (ptr := outPtr + 8#64) (n1 := 0x190) (n2 := 0x68)
                  (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)) Entails.rfl))))
              have hrec := h496_rec (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 496) (by omega))
              simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrec ⊢
              sep_rw [hrec]
              sep_cancel
            have hopt := pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64)
              (word64OfBytesLE (List.take 8 (List.drop 472 bs496)) 0) b432
              (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
            dsimp only [StatesRecvResultOwn]
            set optBytes := leBytes64 18446744073709551615#64 ++
              (leBytes64 (word64OfBytesLE (List.take 8 (List.drop 472 bs496)) 0) ++ b432)
            refine Entails.trans (sepConj_mono_right _ (by sep_perm :
                (ptsTo (outPtr + 0x3a0#64) .full optBytes ∗
                  ptsToUninit (ab 0) 4064 ∗ ptsToUninit selfPtr 928 ∗ H496 ∗
                  ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 5#8 ∗
                  ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                  ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
                  ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                  m.Heap physAfter slotsAfter ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal) ⊢
                (H496 ∗ ptsTo (outPtr + 0x3a0#64) .full optBytes ∗
                  ptsToUninit selfPtr 928 ∗
                  (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 5#8 ∗
                   ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                   ptsTo (msgPtr + 0x2c#64) dqMsg p1) ∗
                  ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                  m.Heap physAfter slotsAfter ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
                  ptsToUninit (ab 0) 4064))) ?_
            rw [← sepConj_assoc]
            refine Entails.trans (sepConj_mono_left _ hstate) ?_
            have hlog_repack : ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ⊢
                LogFilterOff pl dqLog logVal := pure_sepConj_intro_left hlog_le Entails.rfl
            sep_rw [hopt, hmsg_close, hlog_repack,
              ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
            sep_cancel
    | none | hdr _ | ek _ | ekCt1Ack _ | ct1Ack _ | ct2 _ =>
      -- Non-`.ct1` payload (`tag ≠ 5#8`): `blk 83 → blk 116 → blk 117 → blk 163`
      rw [← hpay]
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_sep_apply (messageOwn_open_tag_ne5 msgPtr dqMsg msg (by intro c hc; rw [hpay] at hc; cases hc))
      ir_exists tag
      ir_exists Rmsg
      ir_pure_left ⟨htag5, hclose_msg⟩
      ir_enter; ir_steps
      have hne5 : Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.zeroExtend 32 tag) 5#32) = true :=
        subPState_u8_ne_true tag 5#8 htag5
      refine ⟨fun _ => ?_, fun h => absurd hne5 (by rw [h]; decide)⟩
      -- `blk 116`: load `selfPtr + 0x1e8` (16B) → `ab 0 + 880`, call `memcpy(ab 0 + 496, selfPtr + 512, 376)`, jump `117 → 163`
      ir_enter
      ir_sep_rw [← h504_split, ← hcells56]
      ir_steps
      ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8, 376, 8]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofInt_ofNat]
      ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full (bs880.drop 504))) with rvMc2
      rotate_left 1
      · exact ⟨.full, bs880.drop 504, rfl⟩
      · refine ⟨by simp [hbs880_len],
          add_ofNat_bound (ptr := ab 0) (n1 := 496) (n2 := 376) (by omega),
          add_ofNat_bound (ptr := selfPtr) (n1 := 512) (n2 := 376) (by omega)⟩
      ir_steps
      ir_enter; ir_steps
      simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
      ir_alloca_reclaim (ab 0) 400 [8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
      refine VDec.IR.IRReaches.conseq (by
        simp only [BitVec.ofNat_eq_ofNat]
        sep_rw [Entails.of_eq hcells56, Entails.of_eq h504_split, Entails.of_eq h880_split, hclose_msg]
        exact Entails.rfl) ?_
      ir_alloca_reclaim selfPtr 928 [8, 880, 40]
      ir_materialize_uninit (ab 0 + 432#64) b432 hb432
      ir_materialize_uninit (ab 0 + 448#64) b448 hb448
      ir_materialize_uninit (ab 0 + 480#64) b480 hb480
      ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
      have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hrecv_same : States.recv K (.headerSent s) msg = .ok { key := none, state := .headerSent s } := by
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.epoch, hgt_f, hlt_f, hpay]
      rw [hrecv_same]
      refine VDec.IR.IRReaches.conseq ?_
        (epilogue_163_raw_ok deps contracts ab hab _ _
          (ptsToUninit selfPtr 928 ∗ H880 ∗ MessageOwn msgPtr dqMsg msg ∗
            ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
            m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
          outPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (word64OfBytesLE (List.take 8 (List.drop 456 (bs880.take 504))) 0)
          (word64OfBytesLE (List.take 8 (List.drop 72 ((bs880.take 504).take 448))) 0)
          (word64OfBytesLE (List.take 8 (List.drop 448 (bs880.take 504))) 0)
          (word64OfBytesLE (List.take 8 (List.drop 8 ((bs880.take 504).take 448))) 0)
          (word64OfBytesLE b480 0) b432 b448 (bs880.drop 504)
          (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 480 (bs880.take 504))) 0))
          hout_bnd hb432 hb448 (by simp [hbs880_len]) (by simp) ?_)
      · simp only [BitVec.ofNat_eq_ofNat]
        sep_cancel
      · refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAvail))
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAvail))
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩ Entails.rfl))
        have hopt := pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64) s.uc.epoch b432
          (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
        dsimp only [StatesRecvResultOwn]
        set optBytes := leBytes64 18446744073709551615#64 ++ (leBytes64 s.uc.epoch ++ b432)
        refine Entails.trans (sepConj_mono_right _ (by sep_perm :
            (ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit (ab 0) 4064 ∗ ptsToUninit selfPtr 928 ∗ H880 ∗
              MessageOwn msgPtr dqMsg msg ∗
              ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
              m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal) ⊢
            (H880 ∗ ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit selfPtr 928 ∗
              MessageOwn msgPtr dqMsg msg ∗
              ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
              m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗ ptsToUninit (ab 0) 4064))) ?_
        rw [← sepConj_assoc]
        refine Entails.trans (sepConj_mono_left _ (hstate_self _ _ hb448)) ?_
        sep_rw [hopt, ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
        sep_cancel
  · -- `msg.epoch ≠ s.uc.epoch` → `blk 23`
    have hrepack_msg := messageOwn_of_split msgPtr dqMsg msg hmsg_bnd
    by_cases hlt : msg.epoch < s.uc.epoch
    · -- `msg.epoch < s.uc.epoch`: `blk 23 → blk 113 → blk 117 → blk 163`
      have hlt_n : msg.epoch.toNat < s.uc.epoch.toNat := by simpa [BitVec.lt_def] using hlt
      simp only [hlt_n, ↓reduceIte]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      refine VDec.IR.IRReaches.conseq (by
        sep_rw [Entails.of_eq hself_hi, Entails.of_eq hself_lo, Entails.of_eq hself_jn,
                Entails.of_eq hcells56, Entails.of_eq h504_split, hrepack_msg]
        exact Entails.rfl) ?_
      ir_enter; ir_steps
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      -- `blk 113 → blk 117 → blk 163`
      ir_enter
      ir_sep_rw [← h504_split, ← hcells56]
      ir_steps
      ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8, 376, 8]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofInt_ofNat]
      ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full (bs880.drop 504))) with rvMc3
      rotate_left 1
      · exact ⟨.full, bs880.drop 504, rfl⟩
      · refine ⟨by simp [hbs880_len],
          add_ofNat_bound (ptr := ab 0) (n1 := 496) (n2 := 376) (by omega),
          add_ofNat_bound (ptr := selfPtr) (n1 := 512) (n2 := 376) (by omega)⟩
      ir_steps
      ir_enter; ir_steps
      simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
      ir_alloca_reclaim (ab 0) 400 [8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
      refine VDec.IR.IRReaches.conseq (by
        simp only [BitVec.ofNat_eq_ofNat]
        sep_rw [Entails.of_eq hcells56, Entails.of_eq h504_split, Entails.of_eq h880_split]
        exact Entails.rfl) ?_
      ir_alloca_reclaim selfPtr 928 [8, 880, 40]
      ir_materialize_uninit (ab 0 + 432#64) b432 hb432
      ir_materialize_uninit (ab 0 + 448#64) b448 hb448
      ir_materialize_uninit (ab 0 + 480#64) b480 hb480
      ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
      have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by
        simp only [GT.gt, BitVec.lt_def] at hlt ⊢; omega
      have hrecv_same : States.recv K (.headerSent s) msg = .ok { key := none, state := .headerSent s } := by
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.epoch, hgt_f, hlt]
      rw [hrecv_same]
      refine VDec.IR.IRReaches.conseq ?_
        (epilogue_163_raw_ok deps contracts ab hab _ _
          (ptsToUninit selfPtr 928 ∗ H880 ∗ MessageOwn msgPtr dqMsg msg ∗
            ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
            m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
          outPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (word64OfBytesLE (List.take 8 (List.drop 456 (bs880.take 504))) 0)
          (word64OfBytesLE (List.take 8 (List.drop 72 ((bs880.take 504).take 448))) 0)
          (word64OfBytesLE (List.take 8 (List.drop 448 (bs880.take 504))) 0)
          (word64OfBytesLE (List.take 8 (List.drop 8 ((bs880.take 504).take 448))) 0)
          (word64OfBytesLE b480 0) b432 b448 (bs880.drop 504)
          (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 480 (bs880.take 504))) 0))
          hout_bnd hb432 hb448 (by simp [hbs880_len]) (by simp) ?_)
      · simp only [BitVec.ofNat_eq_ofNat]
        sep_cancel
      · refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAvail))
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAvail))
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩ Entails.rfl))
        have hopt := pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64) s.uc.epoch b432
          (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
        dsimp only [StatesRecvResultOwn]
        set optBytes := leBytes64 18446744073709551615#64 ++ (leBytes64 s.uc.epoch ++ b432)
        refine Entails.trans (sepConj_mono_right _ (by sep_perm :
            (ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit (ab 0) 4064 ∗ ptsToUninit selfPtr 928 ∗ H880 ∗
              MessageOwn msgPtr dqMsg msg ∗
              ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
              m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal) ⊢
            (H880 ∗ ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit selfPtr 928 ∗
              MessageOwn msgPtr dqMsg msg ∗
              ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
              m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗ ptsToUninit (ab 0) 4064))) ?_
        rw [← sepConj_assoc]
        refine Entails.trans (sepConj_mono_left _ (hstate_self _ _ hb448)) ?_
        sep_rw [hopt, ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
        sep_cancel
    · -- `msg.epoch > s.uc.epoch`: `blk 23 → blk 24 → tailCall 8` (`dropGlueSpec` on `ChunkedHeaderSentOwn`)
      have hgt : msg.epoch > s.uc.epoch := by
        simp only [GT.gt, BitVec.lt_def] at hlt ⊢
        have hne : msg.epoch.toNat ≠ s.uc.epoch.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        omega
      have hlt_n : ¬ (msg.epoch.toNat < s.uc.epoch.toNat) := by simpa [BitVec.lt_def] using hlt
      simp only [hlt_n, heq, ↓reduceIte]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      refine VDec.IR.IRReaches.conseq (by
        sep_rw [Entails.of_eq hself_hi, Entails.of_eq hself_lo, Entails.of_eq hself_jn,
                Entails.of_eq hcells56, Entails.of_eq h504_split, Entails.of_eq h880_split, hrepack_msg]
        exact Entails.rfl) ?_
      ir_enter; ir_steps
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have hrecv_err : States.recv K (.headerSent s) msg = .error (.err (.epochOutOfRange msg.epoch)) := by
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.epoch, hgt]
      rw [hrecv_err]
      ir_enter
      ir_alloca_split outPtr [8, 1, 7, 8, 8, 928]
      ir_materialize_uninit (outPtr + 9#64) pad7 hpad7
      ir_materialize_uninit (outPtr + 24#64) pad8 hpad8
      ir_materialize_uninit (outPtr + 32#64) tail928 htail928
      ir_alloca_reclaim (ab 0) 4064 [8, 8, 368, 16, 8, 8, 8, 8, 3632]
      ir_alloca_reclaim selfPtr 8 [8]
      ir_alloca_reclaim (selfPtr + 888#64) 40 [40]
      ir_sep_apply (h880_rec (selfPtr + 8#64) (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 880) (by omega)))
      ir_steps
      have herr_pack := statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
        pad7 pad8 tail928 hout_bnd hpad7 hpad8 htail928
      ir_call (abiCallSpec 1 0
        (dropGlueSpec m.Heap (selfPtr + 8#64) 0x370
          (ChunkedHeaderSentOwn m.Block (selfPtr + 8#64) .full s)
          physAvail slotsAvail deps.dropHeaderSentSN))
      rotate_left 1
      · exact ⟨selfPtr + 8#64, s, physAvail, slotsAvail, rfl⟩
      · exact ⟨rfl, add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 0x370) (by omega)⟩
      intro rv
      dsimp only [VDec.Lift.abiCallPost, dropGlueSpec]
      cases rv with
      | nil =>
        change ((∃ₛ physAfter, ⌜physAvail ≤ physAfter⌝ ∗ ptsToUninit (selfPtr + 8#64) 0x370 ∗ m.Heap physAfter slotsAvail) ∗ _) ⊢ _
        rw [AtomSep.sepExists_sepConj_left]
        refine sepExists_elim fun physAfter => ?_
        refine Entails.trans (by sep_perm : _ ⊢ ⌜physAvail ≤ physAfter⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun hpa => ?_
        refine Entails.trans ?_ (sepExists_intro _ physAfter)
        refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
        refine Entails.trans ?_ (pure_sepConj_intro_left ⟨Nat.le_trans (Nat.sub_le _ _) hpa, Nat.sub_le _ _⟩ Entails.rfl)
        have hself_reclaim :
            (ptsToUninit selfPtr 8 ∗ ptsToUninit (selfPtr + 8#64) 0x370 ∗ ptsToUninit (selfPtr + 888#64) 40) ⊢
              ptsToUninit selfPtr 928 := by
          have h1 := ptsToUninit_add (addr := selfPtr + 8#64) (m := 880) (n := 40) (by decide)
          have h2 := ptsToUninit_add (addr := selfPtr) (m := 8) (n := 920) (by decide)
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1
          exact Entails.trans (by sep_perm : _ ⊢ ptsToUninit selfPtr 8 ∗ (ptsToUninit (selfPtr + 8#64) 880 ∗ ptsToUninit (selfPtr + 888#64) 40))
            (Entails.trans (sepConj_mono_right _ (Entails.of_eq h1.symm)) (Entails.of_eq h2.symm))
        have h4 : BitVec.truncate 8 4#32 = 4#8 := by decide
        rw [h4]
        sep_rw [herr_pack, hself_reclaim, ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
        sep_cancel
      | cons _ _ =>
        change (⌜False⌝ ∗ _) ⊢ _
        exact pure_sepConj_elim_left False.elim

end LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmHeaderSent
