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
# SPQR v1.6.0 `States::recv` VDec `send_ek` Arms 1 & 3 (`StatesRecvVDecArmsSendEk1`)

VDec proofs of:
- Arm 1 (`KeysSampled`, tag `3`, `blk 41 → {96, 42} → {97 → 99 → 100 → 163, 101 → 163, 43 → 166}`),
- Arm 3 (`Ct1Received`, tag `5`, `blk 25 → {88, 26} → {89 → 91 → 163, 27 → 92 → 163, 43 → 166}`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSendEk1

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  bupd_intro ptsTo_append
  sepConj_mono_left sepConj_mono_right sepConj_assoc
  sepExists_intro pure_sepConj_intro_left pure_sepConj_elim_left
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
  MessageOwn ChunkOwn AuthenticatorOwn SpqrByteVecOwn PolyEncoderOwn extMaxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesOwn UnchunkedHeaderSentOwn UnchunkedEkSentCt1ReceivedOwn
  ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn ChunkedEkSentCt1ReceivedOwn dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx StatesWf LogFilterOff statesRecvJtAtom
  relocatable_chunkedHeaderSentOwn relocatable_chunkedEkSentCt1Own
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SpqrChunkedRecvContracts keysSampledRecvCt1ChunkSpec ct1RecvRecvCt2ChunkSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom StatesRecvResultOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvMaxCalleeSN statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
  pack_tagged_statesOwn pack_optEpochSecret_none
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound ptsToUninit_split2)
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
  epilogueStateBytes_take512_of_slice epilogueStateBytes_take512_of_slice504
  epilogueStateBytes_take888_of_slice880
  relocatable_chunkedKeysSampled_prefix relocatable_chunkedCt1Received_prefix
  subPState_u8_ne_true
)

/-! ## 1. Private VDec lifting, shared epilogue `blk 163 → 166`, and `MessageOwn` tag splitter -/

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

private theorem messageOwn_open_tag_ne (msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : Message spqrPolyApi)
    (target : BitVec 8)
    (h1 : msg.payload = .none → target ≠ 0#8)
    (h2 : ∀ c, msg.payload = .hdr c → target ≠ 1#8)
    (h3 : ∀ c, msg.payload = .ek c → target ≠ 2#8)
    (h4 : ∀ c, msg.payload = .ekCt1Ack c → target ≠ 3#8)
    (h5 : ∀ b, msg.payload = .ct1Ack b → target ≠ 4#8)
    (h6 : ∀ c, msg.payload = .ct1 c → target ≠ 5#8)
    (h7 : ∀ c, msg.payload = .ct2 c → target ≠ 6#8) :
    MessageOwn msgPtr dqMsg msg ⊢
      ∃ₛ (tag : BitVec 8) (R : SepProp),
        ⌜tag ≠ target ∧ (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ R ⊢
          MessageOwn msgPtr dqMsg msg)⌝ ∗
        ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ R := by
  dsimp only [MessageOwn]
  refine pure_sepConj_elim_left fun hbnd => ?_
  cases hpay : msg.payload with
  | none =>
    rw [AtomSep.sepExists_sepConj_right]; refine AtomSep.sepExists_elim fun tail => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜tail.length = 39⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hlen => ?_
    refine Entails.trans ?_ (sepExists_intro _ 0#8)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (msgPtr + 9#64) dqMsg tail))
    refine pure_sepConj_intro_left ⟨(h1 hpay).symm, ?_⟩ (by sep_perm)
    refine pure_sepConj_intro_left hbnd ?_
    refine Entails.trans ?_ (sepExists_intro _ tail)
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hlen Entails.rfl))
    sep_perm
  | hdr c =>
    rw [AtomSep.sepExists_sepConj_right]; refine AtomSep.sepExists_elim fun p0 => ?_
    rw [AtomSep.sepExists_sepConj_right]; refine AtomSep.sepExists_elim fun p1 => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hlen => ?_
    refine Entails.trans ?_ (sepExists_intro _ 1#8)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1))
    refine pure_sepConj_intro_left ⟨(h2 c hpay).symm, ?_⟩ (by sep_perm)
    refine pure_sepConj_intro_left hbnd ?_
    refine Entails.trans ?_ (sepExists_intro _ p0)
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p1))
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hlen Entails.rfl))
    sep_perm
  | ek c =>
    rw [AtomSep.sepExists_sepConj_right]; refine AtomSep.sepExists_elim fun p0 => ?_
    rw [AtomSep.sepExists_sepConj_right]; refine AtomSep.sepExists_elim fun p1 => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hlen => ?_
    refine Entails.trans ?_ (sepExists_intro _ 2#8)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1))
    refine pure_sepConj_intro_left ⟨(h3 c hpay).symm, ?_⟩ (by sep_perm)
    refine pure_sepConj_intro_left hbnd ?_
    refine Entails.trans ?_ (sepExists_intro _ p0)
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p1))
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hlen Entails.rfl))
    sep_perm
  | ekCt1Ack c =>
    rw [AtomSep.sepExists_sepConj_right]; refine AtomSep.sepExists_elim fun p0 => ?_
    rw [AtomSep.sepExists_sepConj_right]; refine AtomSep.sepExists_elim fun p1 => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hlen => ?_
    refine Entails.trans ?_ (sepExists_intro _ 3#8)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1))
    refine pure_sepConj_intro_left ⟨(h4 c hpay).symm, ?_⟩ (by sep_perm)
    refine pure_sepConj_intro_left hbnd ?_
    refine Entails.trans ?_ (sepExists_intro _ p0)
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p1))
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hlen Entails.rfl))
    sep_perm
  | ct1Ack b =>
    rw [AtomSep.sepExists_sepConj_right]; refine AtomSep.sepExists_elim fun tail => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜tail.length = 39⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hlen => ?_
    refine Entails.trans ?_ (sepExists_intro _ 4#8)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (msgPtr + 9#64) dqMsg tail))
    refine pure_sepConj_intro_left ⟨(h5 b hpay).symm, ?_⟩ (by sep_perm)
    refine pure_sepConj_intro_left hbnd ?_
    refine Entails.trans ?_ (sepExists_intro _ tail)
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hlen Entails.rfl))
    sep_perm
  | ct1 c =>
    rw [AtomSep.sepExists_sepConj_right]; refine AtomSep.sepExists_elim fun p0 => ?_
    rw [AtomSep.sepExists_sepConj_right]; refine AtomSep.sepExists_elim fun p1 => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hlen => ?_
    refine Entails.trans ?_ (sepExists_intro _ 5#8)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1))
    refine pure_sepConj_intro_left ⟨(h6 c hpay).symm, ?_⟩ (by sep_perm)
    refine pure_sepConj_intro_left hbnd ?_
    refine Entails.trans ?_ (sepExists_intro _ p0)
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p1))
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hlen Entails.rfl))
    sep_perm
  | ct2 c =>
    rw [AtomSep.sepExists_sepConj_right]; refine AtomSep.sepExists_elim fun p0 => ?_
    rw [AtomSep.sepExists_sepConj_right]; refine AtomSep.sepExists_elim fun p1 => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hlen => ?_
    refine Entails.trans ?_ (sepExists_intro _ 6#8)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1))
    refine pure_sepConj_intro_left ⟨(h7 c hpay).symm, ?_⟩ (by sep_perm)
    refine pure_sepConj_intro_left hbnd ?_
    refine Entails.trans ?_ (sepExists_intro _ p0)
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p1))
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hlen Entails.rfl))
    sep_perm

set_option maxHeartbeats 800000 in
/-- Arm 1 (`KeysSampled`): `States::recv` via VDec (`blk 41`). -/
theorem arm_keysSampled_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (_hwf : StatesWf (.keysSampled s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.keysSampled s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.keysSampled s))
        (statesRecvSlotsNeed deps contracts (.keysSampled s))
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
  -- Unpack `StatesOwn (.keysSampled s)` at `selfPtr` (`8 + 496 + 8 + 416 = 928`)
  dsimp only [StatesOwn, UnchunkedHeaderSentOwn]
  ir_exists tail416
  ir_pure_left ⟨_, htail416⟩
  ir_pure_left _
  -- Open `496`-byte prefix (`PolyEncoderOwn + auth + ek + dk`) into `bs496` + `H496`
  have hopen496 := relocatable_chunkedKeysSampled_prefix m.Block s (selfPtr + 8#64)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 496) (by omega))
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopen496 ⊢
  ir_sep_apply hopen496
  ir_exists bs496
  ir_exists H496
  ir_pure_left ⟨hbs496_len, h496_rec⟩
  have hrec_ks : ∀ q : BitVec 64, q.toNat + 504 ≤ 2 ^ 64 →
      (ptsTo q .full bs496 ∗ ptsToU64 (q + 496#64) .full s.uc.epoch ∗ H496) ⊢
        (PolyEncoderOwn m.Block q .full s.sending_hdr ∗
         UnchunkedHeaderSentOwn m.Block (q + 0x190#64) .full s.uc) := by
    intro q hq
    dsimp only [UnchunkedHeaderSentOwn]
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left
      (add_ofNat_bound (ptr := q) (n1 := 0x190) (n2 := 0x68) (by omega)) Entails.rfl))
    have h496p := h496_rec q (by omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h496p ⊢
    sep_rw [h496p]
    sep_perm
  have hbs448_len : (bs496.take 448).length = 448 := by simp [hbs496_len]
  have h496_split := ptsTo_split_496_448 (selfPtr + 8#64) bs496 hbs496_len
  have hcells448 := ptsTo_of_cells448 (selfPtr + 8#64) (bs496.take 448) hbs448_len
  have hself_lo := ptsTo_of_cells448_lo (selfPtr + 8#64) (bs496.take 448) hbs448_len
  have hself_hi := ptsTo_of_cells448_hi (selfPtr + 8#64) (bs496.take 448) hbs448_len
  have hself_jn := ptsTo_join_448_split (selfPtr + 8#64) (bs496.take 448) hbs448_len
  have hcells48 := ptsTo_of_cells48_tail (selfPtr + 8#64) bs496 hbs496_len
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h496_split hcells448 hself_lo hself_hi hself_jn hcells48
  have hslice_eq : ∀ o n, o + n ≤ 448 →
      List.take n (List.drop o (bs496.take 448)) = List.take n (List.drop o bs496) := by
    intro o n hon
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have h432_eq : List.drop 432 (bs496.take 448) = List.take 16 (List.drop 432 bs496) := by
    rw [List.drop_take]
  -- Shared packer for returning unchanged `.keysSampled s` via `blk 101 → 163`
  have hstate_self : ∀ (w480 : BitVec 64) (b448 b496 : List (BitVec 8)),
      b448.length = 32 → b496.length = 376 →
      (ptsTo outPtr .full
        (epilogueStateBytes s.uc.epoch
          (word64OfBytesLE (List.take 8 (List.drop 16 (bs496.take 448))) 0)
          (BitVec.zeroExtend 64 3#32)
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
          w480 b448 b496
          (leBytes128 (word128OfBytesLE (List.drop 480 bs496) 0))) ∗ H496) ⊢
        StatesOwn m.Block outPtr .full (.keysSampled s) := by
    intro w480 b448 b496 hb448 hb496
    set stBytes := epilogueStateBytes s.uc.epoch
      (word64OfBytesLE (List.take 8 (List.drop 16 (bs496.take 448))) 0)
      (BitVec.zeroExtend 64 3#32)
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
      w480 b448 b496
      (leBytes128 (word128OfBytesLE (List.drop 480 bs496) 0))
    have hst_len : stBytes.length = 928 :=
      epilogueStateBytes_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb448 hb496 (by simp)
    have hst_pref : stBytes.take 512 = leBytes64 3#64 ++ (bs496 ++ leBytes64 s.uc.epoch) := by
      dsimp only [stBytes]
      have h0 : List.take 8 (bs496.take 448) = List.take 8 bs496 := by rw [List.take_take]; rfl
      rw [h0, h432_eq]
      simp (discharger := omega) only [hslice_eq, BitVec.reduceZeroExtend]
      exact epilogueStateBytes_take512_of_slice 3#64 s.uc.epoch w480 bs496 b448 b496 hbs496_len
    refine pack_tagged_statesOwn m.Block outPtr 3#64 504 (.keysSampled s) stBytes
      (bs496 ++ leBytes64 s.uc.epoch) H496 hst_len (by omega) (by simp [hbs496_len]) hst_pref ?_
    dsimp only [StatesOwn]
    refine Entails.trans ?_ (sepExists_intro _ (List.drop (8 + 504) stBytes))
    refine pure_sepConj_intro_left ⟨by omega, by simp [hst_len]⟩ ?_
    have h512 : BitVec.ofNat 64 (8 + 504) = 0x200#64 := by decide
    rw [h512, ptsTo_append (by simp [hbs496_len])]
    have h496_bv : BitVec.ofNat 64 bs496.length = 496#64 := by rw [hbs496_len]
    rw [h496_bv]
    have hrec := hrec_ks (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 504) (by omega))
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrec ⊢
    sep_rw [hrec]
    sep_cancel
  -- `blk 0`: jump-table dispatch tag `3` → index `1` → `0x012d = 301` → `blk 41`
  have hjt : (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs).symAddr 23 =
      pl.atomAddr statesRecvJtAtom.id := BitVec.add_zero _
  ir_enter
  ir_steps
  ir_load16_u32_slice_dq .discarded, (pl.atomAddr statesRecvJtAtom.id), 1, statesRecvJtAtom.bytes,
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [hjt]; congr 1),
    (by rw [statesRecvJtAtom_bytes_len]; omega)
  rw [statesRecvJtAtom_entry_eq 1 (by omega)]
  ir_switch (301#64)
  -- `blk 41`: expose `msg.epoch` from `MessageOwn`, split `496` B cells, step
  ir_sep_rw [messageOwn_eq_split msgPtr dqMsg msg]
  ir_pure_left _
  ir_enter
  ir_sep_rw [← h496_split, ← hcells448, ← hcells48]
  ir_steps
  -- Simplify `Ord::cmp(msg.epoch, s.uc.epoch)` and rejoin `selfPtr + 8` (`496` B)
  have hord := rustOrd64_eval msg.epoch s.uc.epoch
  simp only [AtomSep.logicalPState, hord]
  -- Branch on `msg.epoch == s.uc.epoch`
  by_cases heq : msg.epoch = s.uc.epoch
  · -- `msg.epoch = s.uc.epoch` → `blk 96`
    have hcmp_eq :
        (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
         else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 0#32 := by
      rw [heq]; simp
    rw [hcmp_eq]
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    refine VDec.IR.IRReaches.conseq (by
      sep_rw [Entails.of_eq hself_lo, Entails.of_eq hself_hi, Entails.of_eq hself_jn,
              Entails.of_eq hcells48, Entails.of_eq h496_split]
      exact Entails.rfl) ?_
    -- Split on `msg.payload` = `.ct1 c` vs other
    cases hpay : msg.payload with
    | ct1 c =>
      -- `blk 96` (`tag = 5#8`) → `blk 97` → `blk 99` (`sym 21`, `sym 3`) → `blk 100` → `blk 163`
      dsimp only [MessagePayloadOwn]
      ir_exists p0
      ir_exists p1
      ir_pure_left ⟨hp0, hp1⟩
      ir_enter; ir_steps
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      -- Unfold `States.recv` on `.keysSampled s` with `msg.epoch = s.uc.epoch` and `.ct1 c`
      have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hrecv_unfold : States.recv K (.keysSampled s) msg =
          (do let s' ← StatesResult.ofPanic (s.recv_ct1_chunk msg.epoch c); .ok { key := none, state := .headerSent s' }) := by
        unfold States.recv
        dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.epoch]
        simp only [hgt_f, hlt_f, hpay, ↓reduceIte]
      rw [hrecv_unfold] at hnp ⊢
      cases hres : s.recv_ct1_chunk msg.epoch c with
      | error err =>
        simp [hres, StatesResult.ofPanic, StatesResult.isPanic,
          CryptoVerification.LibsignalSpqrV1.StatesError.isPanic, Bind.bind, Except.bind] at hnp
      | ok res =>
        simp only [StatesResult.ofPanic, Bind.bind, Except.bind]
        -- `blk 97`: check `LogFilterOff` → `blk 99`
        have _hlog_sym : (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs).symAddr 24 =
            pl.symAddr extMaxLogLevelFilterSym := rfl
        unfold LogFilterOff
        ir_pure_left hlog_le
        ir_enter; ir_steps
        refine ⟨fun _ => ?_, fun h => absurd
          (by simp [BitVec.le_def]; omega : Arm64.ConditionHolds .LS (AtomSep.subPState logVal 2#64) = true)
          (by rw [h]; decide)⟩
        -- `blk 99`: write `504` B to `ab 0 + 896..1400`, call `sym 21` (`outPtr = ab 0 + 1776`, `880` B)
        ir_enter
        ir_alloca_split (ab 0 + 432#64) [464, 504, 376, 880, 16]
        ir_steps
        simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
        -- Rejoin `496` B at `ab 0 + 896` + `s.uc.epoch` at `ab 0 + 1392`
        have h896_lo := ptsTo_of_cells448_lo (ab 0 + 896#64) (bs496.take 448) hbs448_len
        have h896_hi := ptsTo_of_cells448_hi (ab 0 + 896#64) (bs496.take 448) hbs448_len
        have h896_jn := ptsTo_join_448_split (ab 0 + 896#64) (bs496.take 448) hbs448_len
        have h896_48 := ptsTo_of_cells48_tail (ab 0 + 896#64) bs496 hbs496_len
        have h896_496 := ptsTo_split_496_448 (ab 0 + 896#64) bs496 hbs496_len
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h896_lo h896_hi h896_jn h896_48 h896_496
        refine VDec.IR.wpOps.conseq (by
          simp only [BitVec.ofInt_ofNat, BitVec.add_assoc, BitVec.reduceAdd]
          sep_rw [Entails.of_eq h896_lo, Entails.of_eq h896_hi, Entails.of_eq h896_jn,
                  Entails.of_eq h896_48, Entails.of_eq h896_496]
          exact Entails.rfl) ?_
        have hpack_896 := hrec_ks (ab 0 + 896#64)
          (add_ofNat_bound (ptr := ab 0) (n1 := 896) (n2 := 504) (by omega))
        have h896_ep : ab 0 + 896#64 + 496#64 = ab 0 + 1392#64 := by
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [h896_ep] at hpack_896
        ir_sep_apply hpack_896
        ir_call (abiCallSpec 4 0 (keysSampledRecvCt1ChunkSpec F m.Heap m.Block
            (ab 0 + 1776#64) (ab 0 + 896#64) (msgPtr + 10#64) dqMsg s msg.epoch c res
            physAvail slotsAvail (contracts.keysSampledPN s) (contracts.keysSampledSlN s) contracts.keysSampledSN))
        rotate_left 1
        · exact ⟨ab 0 + 1776#64, ab 0 + 896#64, msgPtr + 10#64, dqMsg, s, msg.epoch, c, res, physAvail, slotsAvail, rfl⟩
        · simp only [statesRecvPhysNeed, statesRecvSlotsNeed] at hphys hslots
          refine ⟨rfl, rfl, rfl, rfl, hres, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
          · exact add_ofNat_bound (ptr := ab 0) (n1 := 1776) (n2 := 0x370) (by omega)
          · rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
          · exact add_ofNat_bound (ptr := ab 0) (n1 := 896) (n2 := 0x1f8) (by omega)
          · exact add_ofNat_bound (ptr := msgPtr) (n1 := 10) (n2 := 34) (by omega)
          · omega
          · omega
        ir_exists physAfter
        ir_exists slotsAfter
        ir_pure_left ⟨hpa, hsa, _⟩
        -- Open `ChunkedHeaderSentOwn` (`880` B) at `ab 0 + 1776` into flat `bs880` + `H880`
        have hopen880 := relocatable_chunkedHeaderSentOwn m.Block res (ab 0 + 1776#64)
          (add_ofNat_bound (ptr := ab 0) (n1 := 1776) (n2 := 880) (by omega))
        dsimp only at hopen880
        ir_sep_apply hopen880
        ir_exists bs880
        ir_exists H880
        ir_pure_left ⟨hbs880_len, h880_rec⟩
        have hbs504_len : (bs880.take 504).length = 504 := by simp [hbs880_len]
        have hbs448_len' : ((bs880.take 504).take 448).length = 448 := by simp [hbs880_len]
        have h880_split := ptsTo_split_880_504 (ab 0 + 1776#64) bs880 hbs880_len
        have h504_split := ptsTo_split_504_448 (ab 0 + 1776#64) (bs880.take 504) hbs504_len
        have h1776_448 := ptsTo_of_cells448 (ab 0 + 1776#64) ((bs880.take 504).take 448) hbs448_len'
        have h1776_lo := ptsTo_of_cells448_lo (ab 0 + 1776#64) ((bs880.take 504).take 448) hbs448_len'
        have h1776_hi := ptsTo_of_cells448_hi (ab 0 + 1776#64) ((bs880.take 504).take 448) hbs448_len'
        have h1776_jn := ptsTo_join_448_split (ab 0 + 1776#64) ((bs880.take 504).take 448) hbs448_len'
        have h1776_56 := ptsTo_of_cells56_tail (ab 0 + 1776#64) (bs880.take 504) hbs504_len
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h880_split h504_split h1776_448 h1776_lo h1776_hi h1776_jn h1776_56
        ir_sep_rw [← h880_split, ← h504_split, ← h1776_448, ← h1776_56]
        ir_steps
        -- Now at `sym 3`: `memcpy(ab 0 + 496, ab 0 + 2280, 376)`
        ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8, 376, 8]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofInt_ofNat]
        ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full (bs880.drop 504))) with rvMc
        rotate_left 1
        · exact ⟨.full, bs880.drop 504, rfl⟩
        · refine ⟨by simp [hbs880_len],
            add_ofNat_bound (ptr := ab 0) (n1 := 496) (n2 := 376) (by omega),
            add_ofNat_bound (ptr := ab 0) (n1 := 2280) (n2 := 376) (by omega)⟩
        ir_steps
        -- `blk 100` → `blk 163`
        ir_enter; ir_steps
        simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
        -- Reclaim `ab 0 + 0..400` first, then rejoin `ab 0 + 1776` (`880` B) and reclaim
        ir_alloca_reclaim (ab 0) 400 [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
        refine VDec.IR.IRReaches.conseq (by
          simp only [BitVec.ofNat_eq_ofNat]
          sep_rw [Entails.of_eq h1776_hi, Entails.of_eq h1776_lo, Entails.of_eq h1776_jn,
                  Entails.of_eq h1776_56, Entails.of_eq h504_split, Entails.of_eq h880_split]
          exact Entails.rfl) ?_
        ir_alloca_reclaim selfPtr 928 [8, 496, 8, 416]
        ir_alloca_reclaim (ab 0 + 896#64) 3168 [504, 376, 880, 16, 16, 1376]
        ir_materialize_uninit (ab 0 + 432#64) b432 hb432
        ir_materialize_uninit (ab 0 + 448#64) b448 hb448
        ir_materialize_uninit (ab 0 + 480#64) b480 hb480
        ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
        refine VDec.IR.IRReaches.conseq ?_
          (epilogue_163_raw_ok deps contracts ab hab _ _
            (ptsToUninit selfPtr 928 ∗ H880 ∗
              ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 5#8 ∗
              ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
              ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
              ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
              m.Heap physAfter slotsAfter ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal)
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
          refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAfter))
          refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAfter))
          have hpa' : physAvail - statesRecvPhysNeed deps contracts (.keysSampled s) ≤ physAfter := by
            simp only [statesRecvPhysNeed]; omega
          have hsa' : slotsAvail - statesRecvSlotsNeed deps contracts (.keysSampled s) ≤ slotsAfter := by
            simp only [statesRecvSlotsNeed]; omega
          refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpa', hsa'⟩ Entails.rfl))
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
          have hstate :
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
                  (word64OfBytesLE (List.take 8 (List.drop 472 (bs880.take 504))) 0)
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
                  (word64OfBytesLE b480 0) b448 (bs880.drop 504)
                  (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 480 (bs880.take 504))) 0))) ∗ H880) ⊢
                StatesOwn m.Block outPtr .full (.headerSent res) := by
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
              (word64OfBytesLE (List.take 8 (List.drop 472 (bs880.take 504))) 0)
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
              (word64OfBytesLE b480 0) b448 (bs880.drop 504)
              (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 480 (bs880.take 504))) 0))
            have hst_len : stBytes.length = 928 :=
              epilogueStateBytes_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb448 (by simp [hbs880_len]) (by simp)
            have hst_pref : stBytes.take 888 = leBytes64 4#64 ++ bs880 := by
              dsimp only [stBytes]
              have h0 : List.take 8 ((bs880.take 504).take 448) = List.take 8 bs880 := by
                rw [List.take_take, List.take_take]; rfl
              rw [h0, h432_880, h496_880]
              simp (discharger := omega) only [hslice880, hslice504, BitVec.reduceZeroExtend]
              exact epilogueStateBytes_take888_of_slice880 4#64 (word64OfBytesLE b480 0) bs880 b448 hbs880_len
            refine pack_tagged_statesOwn m.Block outPtr 4#64 880 (.headerSent res) stBytes
              bs880 H880 hst_len (by omega) hbs880_len hst_pref ?_
            dsimp only [StatesOwn]
            refine Entails.trans ?_ (sepExists_intro _ (List.drop (8 + 880) stBytes))
            refine pure_sepConj_intro_left ⟨by omega, by simp [hst_len]⟩ ?_
            have h888 : BitVec.ofNat 64 (8 + 880) = 0x378#64 := by decide
            rw [h888]
            have hrec := h880_rec (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 880) (by omega))
            sep_rw [hrec]
            sep_cancel
          have hopt (w : BitVec 64) := pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64) w b432
            (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
          dsimp only [StatesRecvResultOwn]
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
          set optBytes := leBytes64 18446744073709551615#64 ++
            (leBytes64 (word64OfBytesLE (List.take 8 (List.drop 472 (bs880.take 504))) 0) ++ b432)
          refine Entails.trans (sepConj_mono_right _ (by sep_perm :
              (ptsTo (outPtr + 0x3a0#64) .full optBytes ∗
                ptsToUninit (ab 0) 4064 ∗ ptsToUninit selfPtr 928 ∗ H880 ∗
                ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 5#8 ∗
                ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
                ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                m.Heap physAfter slotsAfter ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal) ⊢
              (H880 ∗ ptsTo (outPtr + 0x3a0#64) .full optBytes ∗
                ptsToUninit selfPtr 928 ∗
                (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 5#8 ∗
                 ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                 ptsTo (msgPtr + 0x2c#64) dqMsg p1) ∗
                ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                m.Heap physAfter slotsAfter ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
                ptsToUninit (ab 0) 4064))) ?_
          rw [← sepConj_assoc]
          refine Entails.trans (sepConj_mono_left _ hstate) ?_
          sep_rw [hopt (word64OfBytesLE (List.take 8 (List.drop 472 (bs880.take 504))) 0), hmsg_close,
            ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
          sep_cancel
    | none | hdr _ | ek _ | ekCt1Ack _ | ct1Ack _ | ct2 _ =>
      -- Non-`.ct1` payload (`tag ≠ 5#8`): `blk 96 → blk 101 → blk 163`
      rw [← hpay]
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_sep_apply (messageOwn_open_tag_ne msgPtr dqMsg msg 5#8
        (by intro _; decide) (by intro _ _; decide) (by intro _ _; decide)
        (by intro _ _; decide) (by intro _ _; decide)
        (by intro c hc; rw [hpay] at hc; cases hc) (by intro _ _; decide))
      ir_exists tag
      ir_exists Rmsg
      ir_pure_left ⟨htag5, hclose_msg⟩
      ir_enter; ir_steps
      have hne5 : Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.zeroExtend 32 tag) 5#32) = true :=
        subPState_u8_ne_true tag 5#8 htag5
      refine ⟨fun _ => ?_, fun h => absurd hne5 (by rw [h]; decide)⟩
      -- `blk 101 → blk 163`: return `.keysSampled s` unchanged
      ir_enter
      ir_sep_rw [← h496_split, ← hcells48]
      ir_steps
      simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
      refine VDec.IR.IRReaches.conseq (by
        simp only [BitVec.ofInt_ofNat]
        sep_rw [Entails.of_eq hcells48, Entails.of_eq h496_split, hclose_msg]
        exact Entails.rfl) ?_
      ir_alloca_reclaim selfPtr 928 [8, 496, 8, 416]
      ir_alloca_reclaim (ab 0 + 896#64) 3168 [1776, 16, 1376]
      ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8, 376, 8]
      ir_materialize_uninit (ab 0 + 432#64) b432 hb432
      ir_materialize_uninit (ab 0 + 448#64) b448 hb448
      ir_materialize_uninit (ab 0 + 480#64) b480 hb480
      ir_materialize_uninit (ab 0 + 496#64) b496 hb496
      ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
      have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hrecv_same : States.recv K (.keysSampled s) msg = .ok { key := none, state := .keysSampled s } := by
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.epoch,
          hgt_f, hlt_f, hpay]
      rw [hrecv_same]
      refine VDec.IR.IRReaches.conseq ?_
        (epilogue_163_raw_ok deps contracts ab hab _ _
          (ptsToUninit selfPtr 928 ∗ H496 ∗ MessageOwn msgPtr dqMsg msg ∗
            ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
            m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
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
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAvail))
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAvail))
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩ Entails.rfl))
        have hopt := pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64)
          (word64OfBytesLE (List.take 8 (List.drop 472 bs496)) 0) b432
          (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
        dsimp only [StatesRecvResultOwn]
        set optBytes := leBytes64 18446744073709551615#64 ++
          (leBytes64 (word64OfBytesLE (List.take 8 (List.drop 472 bs496)) 0) ++ b432)
        refine Entails.trans (sepConj_mono_right _ (by sep_perm :
            (ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit (ab 0) 4064 ∗ ptsToUninit selfPtr 928 ∗ H496 ∗
              MessageOwn msgPtr dqMsg msg ∗
              ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
              m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal) ⊢
            (H496 ∗ ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit selfPtr 928 ∗
              MessageOwn msgPtr dqMsg msg ∗
              ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
              m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗ ptsToUninit (ab 0) 4064))) ?_
        rw [← sepConj_assoc]
        refine Entails.trans (sepConj_mono_left _ (hstate_self _ _ _ hb448 hb496)) ?_
        sep_rw [hopt, ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
        sep_cancel
  · -- `msg.epoch ≠ s.uc.epoch` → `blk 42`
    have hrepack_msg := messageOwn_of_split msgPtr dqMsg msg hmsg_bnd
    by_cases hlt : msg.epoch < s.uc.epoch
    · -- `msg.epoch < s.uc.epoch`: `blk 42 → blk 101 → blk 163`
      have hlt_n : msg.epoch.toNat < s.uc.epoch.toNat := by simpa [BitVec.lt_def] using hlt
      simp only [hlt_n, ↓reduceIte]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      refine VDec.IR.IRReaches.conseq (by
        sep_rw [Entails.of_eq hself_lo, Entails.of_eq hself_hi, Entails.of_eq hself_jn,
                Entails.of_eq hcells48, Entails.of_eq h496_split, hrepack_msg]
        exact Entails.rfl) ?_
      ir_enter; ir_steps
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      -- `blk 101 → blk 163`
      ir_enter
      ir_sep_rw [← h496_split, ← hcells48]
      ir_steps
      simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
      refine VDec.IR.IRReaches.conseq (by
        simp only [BitVec.ofInt_ofNat]
        sep_rw [Entails.of_eq hcells48, Entails.of_eq h496_split]
        exact Entails.rfl) ?_
      ir_alloca_reclaim selfPtr 928 [8, 496, 8, 416]
      ir_alloca_reclaim (ab 0 + 896#64) 3168 [1776, 16, 1376]
      ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8, 376, 8]
      ir_materialize_uninit (ab 0 + 432#64) b432 hb432
      ir_materialize_uninit (ab 0 + 448#64) b448 hb448
      ir_materialize_uninit (ab 0 + 480#64) b480 hb480
      ir_materialize_uninit (ab 0 + 496#64) b496 hb496
      ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
      have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by
        simp only [GT.gt, BitVec.lt_def] at hlt ⊢; omega
      have hrecv_same : States.recv K (.keysSampled s) msg = .ok { key := none, state := .keysSampled s } := by
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.epoch, hgt_f, hlt]
      rw [hrecv_same]
      refine VDec.IR.IRReaches.conseq ?_
        (epilogue_163_raw_ok deps contracts ab hab _ _
          (ptsToUninit selfPtr 928 ∗ H496 ∗ MessageOwn msgPtr dqMsg msg ∗
            ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
            m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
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
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAvail))
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAvail))
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩ Entails.rfl))
        have hopt := pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64)
          (word64OfBytesLE (List.take 8 (List.drop 472 bs496)) 0) b432
          (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
        dsimp only [StatesRecvResultOwn]
        set optBytes := leBytes64 18446744073709551615#64 ++
          (leBytes64 (word64OfBytesLE (List.take 8 (List.drop 472 bs496)) 0) ++ b432)
        refine Entails.trans (sepConj_mono_right _ (by sep_perm :
            (ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit (ab 0) 4064 ∗ ptsToUninit selfPtr 928 ∗ H496 ∗
              MessageOwn msgPtr dqMsg msg ∗
              ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
              m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal) ⊢
            (H496 ∗ ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit selfPtr 928 ∗
              MessageOwn msgPtr dqMsg msg ∗
              ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
              m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗ ptsToUninit (ab 0) 4064))) ?_
        rw [← sepConj_assoc]
        refine Entails.trans (sepConj_mono_left _ (hstate_self _ _ _ hb448 hb496)) ?_
        sep_rw [hopt, ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
        sep_cancel
    · -- `msg.epoch > s.uc.epoch`: `blk 42 → blk 43 → sym 9 → blk 166`
      have hgt : msg.epoch > s.uc.epoch := by
        simp only [GT.gt, BitVec.lt_def] at hlt ⊢
        have hne : msg.epoch.toNat ≠ s.uc.epoch.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        omega
      have hlt_n : ¬ (msg.epoch.toNat < s.uc.epoch.toNat) := by simpa [BitVec.lt_def] using hlt
      simp only [hlt_n, heq, ↓reduceIte]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      refine VDec.IR.IRReaches.conseq (by
        sep_rw [Entails.of_eq hself_lo, Entails.of_eq hself_hi, Entails.of_eq hself_jn,
                Entails.of_eq hcells48, Entails.of_eq h496_split, hrepack_msg]
        exact Entails.rfl) ?_
      ir_enter; ir_steps
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_enter
      ir_alloca_split outPtr [8, 1, 7, 8, 8, 928]
      ir_steps
      -- Re-pack `selfPtr + 8` (`504` B) as `ChunkedCt1ReceivedOwn` for ICF-merged drop glue `sym 9`
      let sDrop : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F) :=
        { sending_ek := s.sending_hdr, uc := { auth := s.uc.auth, dk := s.uc.ek, ct1 := s.uc.dk, epoch := s.uc.epoch } }
      have hpack_drop :
          (ptsTo (selfPtr + 8#64) .full bs496 ∗ ptsToU64 (selfPtr + 504#64) .full s.uc.epoch ∗ H496) ⊢
            ChunkedCt1ReceivedOwn m.Block (selfPtr + 8#64) .full sDrop := by
        dsimp only [ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn, sDrop]
        refine pure_sepConj_intro_left (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 504) (by omega)) ?_
        refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left
          (add_ofNat_bound (ptr := selfPtr + 8#64) (n1 := 0x190) (n2 := 0x68)
            (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)) Entails.rfl))
        have h496p := h496_rec (selfPtr + 8#64) (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 496) (by omega))
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h496p ⊢
        sep_rw [h496p]
        sep_perm
      ir_sep_apply hpack_drop
      ir_call (abiCallSpec 1 0 (dropGlueSpec m.Heap (selfPtr + 8#64) 0x1f8
          (ChunkedCt1ReceivedOwn m.Block (selfPtr + 8#64) .full sDrop)
          physAvail slotsAvail deps.dropCt1RecvSN))
      rotate_left 1
      · exact ⟨selfPtr + 8#64, sDrop, physAvail, slotsAvail, rfl⟩
      · exact ⟨rfl, add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 0x1f8) (by omega)⟩
      ir_exists physAfter
      ir_pure_left hpa
      ir_steps
      ir_alloca_reclaim selfPtr 928 [8, 504, 416]
      ir_alloca_reclaim (ab 0) 4064 [400, 8, 8, 8, 8, 2240, 16, 1376]
      ir_materialize_uninit (outPtr + 9#64) pad7 hpad7
      ir_materialize_uninit (outPtr + 24#64) pad8 hpad8
      ir_materialize_uninit (outPtr + 32#64) tail928 htail928
      have hrecv_err : States.recv K (.keysSampled s) msg =
          .error (.err (.epochOutOfRange msg.epoch)) := by
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.epoch, hgt]
      rw [hrecv_err]
      ir_enter; ir_ret_auto
      refine Entails.trans ?_ (sepExists_intro _ physAfter)
      refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
      refine Entails.trans ?_ (pure_sepConj_intro_left ⟨Nat.le_trans (Nat.sub_le _ _) hpa, Nat.sub_le _ _⟩ Entails.rfl)
      have herr := statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
        pad7 pad8 tail928 hout_bnd hpad7 hpad8 htail928
      sep_rw [herr, ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
      sep_cancel

set_option maxHeartbeats 800000 in
/-- Arm 3 (`Ct1Received`): `States::recv` via VDec (`blk 25`). -/
theorem arm_ct1Received_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (_hwf : StatesWf (.ct1Received s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Received s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.ct1Received s))
        (statesRecvSlotsNeed deps contracts (.ct1Received s))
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
  -- Unpack `StatesOwn (.ct1Received s)` at `selfPtr` (`8 + 496 + 8 + 416 = 928`)
  dsimp only [StatesOwn, ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn]
  ir_exists tail416
  ir_pure_left ⟨_, htail416⟩
  ir_pure_left _
  ir_pure_left _
  -- Open `496`-byte prefix (`PolyEncoderOwn + auth + dk + ct1`) into `bs496` + `H496`
  have hopen496 := relocatable_chunkedCt1Received_prefix m.Block s (selfPtr + 8#64)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 496) (by omega))
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopen496 ⊢
  ir_sep_apply hopen496
  ir_exists bs496
  ir_exists H496
  ir_pure_left ⟨hbs496_len, h496_rec⟩
  have hrec_ct1 : ∀ q : BitVec 64, q.toNat + 504 ≤ 2 ^ 64 →
      (ptsTo q .full bs496 ∗ ptsToU64 (q + 496#64) .full s.uc.epoch ∗ H496) ⊢
        ChunkedCt1ReceivedOwn m.Block q .full s := by
    intro q hq
    dsimp only [ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn]
    refine pure_sepConj_intro_left hq ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left
      (add_ofNat_bound (ptr := q) (n1 := 0x190) (n2 := 0x68) (by omega)) Entails.rfl))
    have h496p := h496_rec q (by omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h496p ⊢
    sep_rw [h496p]
    sep_perm
  have hbs448_len : (bs496.take 448).length = 448 := by simp [hbs496_len]
  have h496_split := ptsTo_split_496_448 (selfPtr + 8#64) bs496 hbs496_len
  have hcells448 := ptsTo_of_cells448 (selfPtr + 8#64) (bs496.take 448) hbs448_len
  have hself_lo := ptsTo_of_cells448_lo (selfPtr + 8#64) (bs496.take 448) hbs448_len
  have hself_hi := ptsTo_of_cells448_hi (selfPtr + 8#64) (bs496.take 448) hbs448_len
  have hself_jn := ptsTo_join_448_split (selfPtr + 8#64) (bs496.take 448) hbs448_len
  have hcells48 := ptsTo_of_cells48_tail (selfPtr + 8#64) bs496 hbs496_len
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h496_split hcells448 hself_lo hself_hi hself_jn hcells48
  have hslice_eq : ∀ o n, o + n ≤ 448 →
      List.take n (List.drop o (bs496.take 448)) = List.take n (List.drop o bs496) := by
    intro o n hon
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have h432_eq : List.drop 432 (bs496.take 448) = List.take 16 (List.drop 432 bs496) := by
    rw [List.drop_take]
  -- Shared packer for returning unchanged `.ct1Received s` via `blk 92 → 163`
  have hstate_self : ∀ (w480 : BitVec 64) (b448 b496 : List (BitVec 8)),
      b448.length = 32 → b496.length = 376 →
      (ptsTo outPtr .full
        (epilogueStateBytes s.uc.epoch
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
          w480 b448 b496
          (leBytes128 (word128OfBytesLE (List.drop 480 bs496) 0))) ∗ H496) ⊢
        StatesOwn m.Block outPtr .full (.ct1Received s) := by
    intro w480 b448 b496 hb448 hb496
    set stBytes := epilogueStateBytes s.uc.epoch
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
      w480 b448 b496
      (leBytes128 (word128OfBytesLE (List.drop 480 bs496) 0))
    have hst_len : stBytes.length = 928 :=
      epilogueStateBytes_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb448 hb496 (by simp)
    have hst_pref : stBytes.take 512 = leBytes64 5#64 ++ (bs496 ++ leBytes64 s.uc.epoch) := by
      dsimp only [stBytes]
      have h0 : List.take 8 (bs496.take 448) = List.take 8 bs496 := by rw [List.take_take]; rfl
      rw [h0, h432_eq]
      simp (discharger := omega) only [hslice_eq, BitVec.reduceZeroExtend]
      exact epilogueStateBytes_take512_of_slice 5#64 s.uc.epoch w480 bs496 b448 b496 hbs496_len
    refine pack_tagged_statesOwn m.Block outPtr 5#64 504 (.ct1Received s) stBytes
      (bs496 ++ leBytes64 s.uc.epoch) H496 hst_len (by omega) (by simp [hbs496_len]) hst_pref ?_
    dsimp only [StatesOwn]
    refine Entails.trans ?_ (sepExists_intro _ (List.drop (8 + 504) stBytes))
    refine pure_sepConj_intro_left ⟨by omega, by simp [hst_len]⟩ ?_
    have h512 : BitVec.ofNat 64 (8 + 504) = 0x200#64 := by decide
    rw [h512, ptsTo_append (by simp [hbs496_len])]
    have h496_bv : BitVec.ofNat 64 bs496.length = 496#64 := by rw [hbs496_len]
    rw [h496_bv]
    have hrec := hrec_ct1 (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 504) (by omega))
    sep_rw [hrec]
    sep_cancel
  -- `blk 0`: jump-table dispatch tag `5` → index `3` → `0x00c0 = 192` → `blk 25`
  have hjt : (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs).symAddr 23 =
      pl.atomAddr statesRecvJtAtom.id := BitVec.add_zero _
  ir_enter
  ir_steps
  ir_load16_u32_slice_dq .discarded, (pl.atomAddr statesRecvJtAtom.id), 3, statesRecvJtAtom.bytes,
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [hjt]; congr 1),
    (by rw [statesRecvJtAtom_bytes_len]; omega)
  rw [statesRecvJtAtom_entry_eq 3 (by omega)]
  ir_switch (192#64)
  -- `blk 25`: expose `msg.epoch` from `MessageOwn`, split `496` B cells, step
  ir_sep_rw [messageOwn_eq_split msgPtr dqMsg msg]
  ir_pure_left _
  ir_enter
  ir_sep_rw [← h496_split, ← hcells448, ← hcells48]
  ir_steps
  have hord := rustOrd64_eval msg.epoch s.uc.epoch
  simp only [AtomSep.logicalPState, hord]
  -- Branch on `msg.epoch == s.uc.epoch`
  by_cases heq : msg.epoch = s.uc.epoch
  · -- `msg.epoch = s.uc.epoch` → `blk 88`
    have hcmp_eq :
        (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
         else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 0#32 := by
      rw [heq]; simp
    rw [hcmp_eq]
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    refine VDec.IR.IRReaches.conseq (by
      sep_rw [Entails.of_eq hself_lo, Entails.of_eq hself_hi, Entails.of_eq hself_jn,
              Entails.of_eq hcells48, Entails.of_eq h496_split]
      exact Entails.rfl) ?_
    cases hpay : msg.payload with
    | ct2 c =>
      -- `blk 88` (`tag = 6#8`) → `blk 89` → `blk 91` (`sym 15`) → `blk 163`
      dsimp only [MessagePayloadOwn]
      ir_exists p0
      ir_exists p1
      ir_pure_left ⟨hp0, hp1⟩
      ir_enter; ir_steps
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hrecv_unfold : States.recv K (.ct1Received s) msg =
          (do let s' ← StatesResult.ofPanic (s.recv_ct2_chunk msg.epoch c); .ok { key := none, state := .ekSentCt1Received s' }) := by
        unfold States.recv
        dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.epoch]
        simp only [hgt_f, hlt_f, hpay, ↓reduceIte]
      rw [hrecv_unfold] at hnp ⊢
      cases hres : s.recv_ct2_chunk msg.epoch c with
      | error err =>
        simp [hres, StatesResult.ofPanic, StatesResult.isPanic,
          CryptoVerification.LibsignalSpqrV1.StatesError.isPanic, Bind.bind, Except.bind] at hnp
      | ok res =>
        simp only [StatesResult.ofPanic, Bind.bind, Except.bind]
        -- `blk 89`: check `LogFilterOff` → `blk 91`
        have _hlog_sym : (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs).symAddr 24 =
            pl.symAddr extMaxLogLevelFilterSym := rfl
        unfold LogFilterOff
        ir_pure_left hlog_le
        ir_enter; ir_steps
        refine ⟨fun _ => ?_, fun h => absurd
          (by simp [BitVec.le_def]; omega : Arm64.ConditionHolds .LS (AtomSep.subPState logVal 2#64) = true)
          (by rw [h]; decide)⟩
        -- `blk 91`: write `504` B to `ab 0 + 1776..2280`, call `sym 15` (`outPtr = ab 0 + 896`, `504` B)
        ir_enter
        ir_alloca_split (ab 0 + 432#64) [464, 504, 376, 504, 392]
        ir_steps
        simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
        have h1776_lo := ptsTo_of_cells448_lo (ab 0 + 1776#64) (bs496.take 448) hbs448_len
        have h1776_hi := ptsTo_of_cells448_hi (ab 0 + 1776#64) (bs496.take 448) hbs448_len
        have h1776_jn := ptsTo_join_448_split (ab 0 + 1776#64) (bs496.take 448) hbs448_len
        have h1776_48 := ptsTo_of_cells48_tail (ab 0 + 1776#64) bs496 hbs496_len
        have h1776_496 := ptsTo_split_496_448 (ab 0 + 1776#64) bs496 hbs496_len
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1776_lo h1776_hi h1776_jn h1776_48 h1776_496
        refine VDec.IR.wpOps.conseq (by
          simp only [BitVec.ofInt_ofNat, BitVec.add_assoc, BitVec.reduceAdd]
          sep_rw [Entails.of_eq h1776_lo, Entails.of_eq h1776_hi, Entails.of_eq h1776_jn,
                  Entails.of_eq h1776_48, Entails.of_eq h1776_496]
          exact Entails.rfl) ?_
        have hpack_1776 := hrec_ct1 (ab 0 + 1776#64)
          (add_ofNat_bound (ptr := ab 0) (n1 := 1776) (n2 := 504) (by omega))
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_1776
        ir_sep_apply hpack_1776
        ir_call (abiCallSpec 4 0 (ct1RecvRecvCt2ChunkSpec F m.Heap m.Block
            (ab 0 + 896#64) (ab 0 + 1776#64) (msgPtr + 10#64) dqMsg s msg.epoch c res
            physAvail slotsAvail contracts.ct1RecvPN contracts.ct1RecvSlN contracts.ct1RecvSN))
        rotate_left 1
        · exact ⟨ab 0 + 896#64, ab 0 + 1776#64, msgPtr + 10#64, dqMsg, s, msg.epoch, c, res, physAvail, slotsAvail, rfl⟩
        · simp only [statesRecvPhysNeed, statesRecvSlotsNeed] at hphys hslots
          refine ⟨rfl, rfl, rfl, rfl, hres, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
          · exact add_ofNat_bound (ptr := ab 0) (n1 := 896) (n2 := 0x1f8) (by omega)
          · rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
          · exact add_ofNat_bound (ptr := ab 0) (n1 := 1776) (n2 := 0x1f8) (by omega)
          · exact add_ofNat_bound (ptr := msgPtr) (n1 := 10) (n2 := 34) (by omega)
          · omega
          · omega
        ir_exists physAfter
        ir_exists slotsAfter
        ir_pure_left ⟨hpa, hsa, _⟩
        -- Open `ChunkedEkSentCt1ReceivedOwn` (`504` B) at `ab 0 + 896` into flat `bs504` + `H504`
        have hopen504 := relocatable_chunkedEkSentCt1Own m.Block res (ab 0 + 896#64)
          (add_ofNat_bound (ptr := ab 0) (n1 := 896) (n2 := 504) (by omega))
        dsimp only at hopen504
        ir_sep_apply hopen504
        ir_exists bs504
        ir_exists H504
        ir_pure_left ⟨hbs504_len, h504_rec⟩
        have hbs448_len' : (bs504.take 448).length = 448 := by simp [hbs504_len]
        have h504_split := ptsTo_split_504_448 (ab 0 + 896#64) bs504 hbs504_len
        have h896_448 := ptsTo_of_cells448 (ab 0 + 896#64) (bs504.take 448) hbs448_len'
        have h896_lo := ptsTo_of_cells448_lo (ab 0 + 896#64) (bs504.take 448) hbs448_len'
        have h896_hi := ptsTo_of_cells448_hi (ab 0 + 896#64) (bs504.take 448) hbs448_len'
        have h896_jn := ptsTo_join_448_split (ab 0 + 896#64) (bs504.take 448) hbs448_len'
        have h896_56 := ptsTo_of_cells56_tail (ab 0 + 896#64) bs504 hbs504_len
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h504_split h896_448 h896_lo h896_hi h896_jn h896_56
        ir_sep_rw [← h504_split, ← h896_448, ← h896_56]
        ir_steps
        simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
        -- Rejoin `ab 0 + 896` (`504` B) and reclaim
        refine VDec.IR.IRReaches.conseq (by
          simp only [BitVec.ofInt_ofNat, BitVec.ofNat_eq_ofNat]
          sep_rw [Entails.of_eq h896_hi, Entails.of_eq h896_lo, Entails.of_eq h896_jn,
                  Entails.of_eq h896_56, Entails.of_eq h504_split]
          exact Entails.rfl) ?_
        ir_alloca_reclaim selfPtr 928 [8, 496, 8, 416]
        ir_alloca_reclaim (ab 0 + 896#64) 3168 [504, 376, 504, 392, 16, 1376]
        ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8, 376, 8]
        ir_materialize_uninit (ab 0 + 432#64) b432 hb432
        ir_materialize_uninit (ab 0 + 448#64) b448 hb448
        ir_materialize_uninit (ab 0 + 480#64) b480 hb480
        ir_materialize_uninit (ab 0 + 496#64) b496 hb496
        ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
        refine VDec.IR.IRReaches.conseq ?_
          (epilogue_163_raw_ok deps contracts ab hab _ _
            (ptsToUninit selfPtr 928 ∗ H504 ∗
              ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗
              ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
              ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
              ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
              m.Heap physAfter slotsAfter ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal)
            outPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            (word64OfBytesLE (List.take 8 (List.drop 456 bs504)) 0)
            (word64OfBytesLE (List.take 8 (List.drop 72 (bs504.take 448))) 0)
            (word64OfBytesLE (List.take 8 (List.drop 448 bs504)) 0)
            (word64OfBytesLE (List.take 8 (List.drop 8 (bs504.take 448))) 0)
            (word64OfBytesLE b480 0) b432 b448 b496
            (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 480 bs504)) 0))
            hout_bnd hb432 hb448 hb496 (by simp) ?_)
        · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
          sep_cancel
        · refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAfter))
          refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAfter))
          have hpa' : physAvail - statesRecvPhysNeed deps contracts (.ct1Received s) ≤ physAfter := by
            simp only [statesRecvPhysNeed]; omega
          have hsa' : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Received s) ≤ slotsAfter := by
            simp only [statesRecvSlotsNeed]; omega
          refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpa', hsa'⟩ Entails.rfl))
          have hslice504 : ∀ o n, o + n ≤ 448 →
              List.take n (List.drop o (bs504.take 448)) = List.take n (List.drop o bs504) := by
            intro o n hon
            rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
          have h432_504 : List.drop 432 (bs504.take 448) = List.take 16 (List.drop 432 bs504) := by
            rw [List.drop_take]
          have hstate :
              (ptsTo outPtr .full
                (epilogueStateBytes
                  (word64OfBytesLE (List.drop 496 bs504) 0)
                  (word64OfBytesLE (List.take 8 (List.drop 16 (bs504.take 448))) 0)
                  (BitVec.zeroExtend 64 6#32)
                  (word64OfBytesLE (List.take 8 (bs504.take 448)) 0)
                  (word64OfBytesLE (List.take 8 (List.drop 24 (bs504.take 448))) 0)
                  (word64OfBytesLE (List.take 8 (List.drop 48 (bs504.take 448))) 0)
                  (word64OfBytesLE (List.take 8 (List.drop 96 (bs504.take 448))) 0)
                  (word64OfBytesLE (List.take 8 (List.drop 120 (bs504.take 448))) 0)
                  (word64OfBytesLE (List.take 8 (List.drop 464 bs504)) 0)
                  (word64OfBytesLE (List.take 8 (List.drop 472 bs504)) 0)
                  (word128OfBytesLE (List.take 16 (List.drop 32 (bs504.take 448))) 0)
                  (word128OfBytesLE (List.take 16 (List.drop 56 (bs504.take 448))) 0)
                  (word128OfBytesLE (List.take 16 (List.drop 80 (bs504.take 448))) 0)
                  (word128OfBytesLE (List.take 16 (List.drop 104 (bs504.take 448))) 0)
                  (word128OfBytesLE (List.take 16 (List.drop 128 (bs504.take 448))) 0)
                  (word128OfBytesLE (List.take 16 (List.drop 144 (bs504.take 448))) 0)
                  (word128OfBytesLE (List.take 16 (List.drop 160 (bs504.take 448))) 0)
                  (word128OfBytesLE (List.take 16 (List.drop 176 (bs504.take 448))) 0)
                  (word128OfBytesLE (List.take 16 (List.drop 192 (bs504.take 448))) 0)
                  (word128OfBytesLE (List.take 16 (List.drop 208 (bs504.take 448))) 0)
                  (word128OfBytesLE (List.take 16 (List.drop 224 (bs504.take 448))) 0)
                  (word128OfBytesLE (List.take 16 (List.drop 240 (bs504.take 448))) 0)
                  (word128OfBytesLE (List.take 16 (List.drop 256 (bs504.take 448))) 0)
                  (word128OfBytesLE (List.take 16 (List.drop 272 (bs504.take 448))) 0)
                  (word128OfBytesLE (List.take 16 (List.drop 288 (bs504.take 448))) 0)
                  (word128OfBytesLE (List.take 16 (List.drop 304 (bs504.take 448))) 0)
                  (word128OfBytesLE (List.take 16 (List.drop 320 (bs504.take 448))) 0)
                  (word128OfBytesLE (List.take 16 (List.drop 336 (bs504.take 448))) 0)
                  (word128OfBytesLE (List.take 16 (List.drop 352 (bs504.take 448))) 0)
                  (word128OfBytesLE (List.take 16 (List.drop 368 (bs504.take 448))) 0)
                  (word128OfBytesLE (List.take 16 (List.drop 384 (bs504.take 448))) 0)
                  (word128OfBytesLE (List.take 16 (List.drop 400 (bs504.take 448))) 0)
                  (word128OfBytesLE (List.take 16 (List.drop 416 (bs504.take 448))) 0)
                  (word128OfBytesLE (List.drop 432 (bs504.take 448)) 0)
                  (word64OfBytesLE (List.take 8 (List.drop 456 bs504)) 0)
                  (word64OfBytesLE (List.take 8 (List.drop 72 (bs504.take 448))) 0)
                  (word64OfBytesLE (List.take 8 (List.drop 448 bs504)) 0)
                  (word64OfBytesLE (List.take 8 (List.drop 8 (bs504.take 448))) 0)
                  (word64OfBytesLE b480 0) b448 b496
                  (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 480 bs504)) 0))) ∗ H504) ⊢
                StatesOwn m.Block outPtr .full (.ekSentCt1Received res) := by
            set stBytes := epilogueStateBytes
              (word64OfBytesLE (List.drop 496 bs504) 0)
              (word64OfBytesLE (List.take 8 (List.drop 16 (bs504.take 448))) 0)
              (BitVec.zeroExtend 64 6#32)
              (word64OfBytesLE (List.take 8 (bs504.take 448)) 0)
              (word64OfBytesLE (List.take 8 (List.drop 24 (bs504.take 448))) 0)
              (word64OfBytesLE (List.take 8 (List.drop 48 (bs504.take 448))) 0)
              (word64OfBytesLE (List.take 8 (List.drop 96 (bs504.take 448))) 0)
              (word64OfBytesLE (List.take 8 (List.drop 120 (bs504.take 448))) 0)
              (word64OfBytesLE (List.take 8 (List.drop 464 bs504)) 0)
              (word64OfBytesLE (List.take 8 (List.drop 472 bs504)) 0)
              (word128OfBytesLE (List.take 16 (List.drop 32 (bs504.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 56 (bs504.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 80 (bs504.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 104 (bs504.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 128 (bs504.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 144 (bs504.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 160 (bs504.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 176 (bs504.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 192 (bs504.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 208 (bs504.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 224 (bs504.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 240 (bs504.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 256 (bs504.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 272 (bs504.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 288 (bs504.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 304 (bs504.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 320 (bs504.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 336 (bs504.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 352 (bs504.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 368 (bs504.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 384 (bs504.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 400 (bs504.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 416 (bs504.take 448))) 0)
              (word128OfBytesLE (List.drop 432 (bs504.take 448)) 0)
              (word64OfBytesLE (List.take 8 (List.drop 456 bs504)) 0)
              (word64OfBytesLE (List.take 8 (List.drop 72 (bs504.take 448))) 0)
              (word64OfBytesLE (List.take 8 (List.drop 448 bs504)) 0)
              (word64OfBytesLE (List.take 8 (List.drop 8 (bs504.take 448))) 0)
              (word64OfBytesLE b480 0) b448 b496
              (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 480 bs504)) 0))
            have hst_len : stBytes.length = 928 :=
              epilogueStateBytes_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb448 hb496 (by simp)
            have hst_pref : stBytes.take 512 = leBytes64 6#64 ++ bs504 := by
              dsimp only [stBytes]
              have h0 : List.take 8 (bs504.take 448) = List.take 8 bs504 := by rw [List.take_take]; rfl
              rw [h0, h432_504]
              simp (discharger := omega) only [hslice504, BitVec.reduceZeroExtend]
              exact epilogueStateBytes_take512_of_slice504 6#64 (word64OfBytesLE b480 0) bs504 b448 b496 hbs504_len
            refine pack_tagged_statesOwn m.Block outPtr 6#64 504 (.ekSentCt1Received res) stBytes
              bs504 H504 hst_len (by omega) hbs504_len hst_pref ?_
            dsimp only [StatesOwn]
            refine Entails.trans ?_ (sepExists_intro _ (List.drop (8 + 504) stBytes))
            refine pure_sepConj_intro_left ⟨by omega, by simp [hst_len]⟩ ?_
            have h512 : BitVec.ofNat 64 (8 + 504) = 0x200#64 := by decide
            rw [h512]
            have hrec := h504_rec (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 504) (by omega))
            sep_rw [hrec]
            sep_cancel
          have hopt (w : BitVec 64) := pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64) w b432
            (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
          dsimp only [StatesRecvResultOwn]
          have hmsg_close :
              (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗
               ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
               ptsTo (msgPtr + 0x2c#64) dqMsg p1) ⊢ MessageOwn msgPtr dqMsg msg := by
            dsimp only [MessageOwn]; rw [hpay]
            refine pure_sepConj_intro_left hmsg_bnd ?_
            refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p0))
            refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p1))
            refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hp0, hp1⟩ Entails.rfl))
            sep_perm
          refine Entails.trans (sepConj_mono_right _ (by sep_perm :
              (ptsTo (outPtr + 0x3a0#64) .full (leBytes64 18446744073709551615#64 ++ (leBytes64 (word64OfBytesLE (List.take 8 (List.drop 472 bs504)) 0) ++ b432)) ∗
                ptsToUninit (ab 0) 4064 ∗ ptsToUninit selfPtr 928 ∗ H504 ∗
                ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗
                ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
                ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                m.Heap physAfter slotsAfter ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal) ⊢
              (H504 ∗ ptsTo (outPtr + 0x3a0#64) .full (leBytes64 18446744073709551615#64 ++ (leBytes64 (word64OfBytesLE (List.take 8 (List.drop 472 bs504)) 0) ++ b432)) ∗
                ptsToUninit selfPtr 928 ∗
                (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗
                 ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                 ptsTo (msgPtr + 0x2c#64) dqMsg p1) ∗
                ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                m.Heap physAfter slotsAfter ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
                ptsToUninit (ab 0) 4064))) ?_
          rw [← sepConj_assoc]
          refine Entails.trans (sepConj_mono_left _ hstate) ?_
          sep_rw [hopt (word64OfBytesLE (List.take 8 (List.drop 472 bs504)) 0), hmsg_close,
            ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
          sep_cancel
    | none | hdr _ | ek _ | ekCt1Ack _ | ct1Ack _ | ct1 _ =>
      -- Non-`.ct2` payload (`tag ≠ 6#8`): `blk 88 → blk 92 → blk 163`
      rw [← hpay]
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_sep_apply (messageOwn_open_tag_ne msgPtr dqMsg msg 6#8
        (by intro _; decide) (by intro _ _; decide) (by intro _ _; decide)
        (by intro _ _; decide) (by intro _ _; decide)
        (by intro _ _; decide) (by intro c hc; rw [hpay] at hc; cases hc))
      ir_exists tag
      ir_exists Rmsg
      ir_pure_left ⟨htag6, hclose_msg⟩
      ir_enter; ir_steps
      have hne6 : Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.zeroExtend 32 tag) 6#32) = true :=
        subPState_u8_ne_true tag 6#8 htag6
      refine ⟨fun _ => ?_, fun h => absurd hne6 (by rw [h]; decide)⟩
      -- `blk 92 → blk 163`: return `.ct1Received s` unchanged
      ir_enter
      ir_sep_rw [← h496_split, ← hcells48]
      ir_steps
      simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
      refine VDec.IR.IRReaches.conseq (by
        simp only [BitVec.ofInt_ofNat]
        sep_rw [Entails.of_eq hcells48, Entails.of_eq h496_split, hclose_msg]
        exact Entails.rfl) ?_
      ir_alloca_reclaim selfPtr 928 [8, 496, 8, 416]
      ir_alloca_reclaim (ab 0 + 896#64) 3168 [1776, 16, 1376]
      ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8, 376, 8]
      ir_materialize_uninit (ab 0 + 432#64) b432 hb432
      ir_materialize_uninit (ab 0 + 448#64) b448 hb448
      ir_materialize_uninit (ab 0 + 480#64) b480 hb480
      ir_materialize_uninit (ab 0 + 496#64) b496 hb496
      ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
      have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hrecv_same : States.recv K (.ct1Received s) msg = .ok { key := none, state := .ct1Received s } := by
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.epoch,
          hgt_f, hlt_f, hpay]
      rw [hrecv_same]
      refine VDec.IR.IRReaches.conseq ?_
        (epilogue_163_raw_ok deps contracts ab hab _ _
          (ptsToUninit selfPtr 928 ∗ H496 ∗ MessageOwn msgPtr dqMsg msg ∗
            ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
            m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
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
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAvail))
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAvail))
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩ Entails.rfl))
        have hopt := pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64)
          (word64OfBytesLE (List.take 8 (List.drop 472 bs496)) 0) b432
          (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
        dsimp only [StatesRecvResultOwn]
        set optBytes := leBytes64 18446744073709551615#64 ++
          (leBytes64 (word64OfBytesLE (List.take 8 (List.drop 472 bs496)) 0) ++ b432)
        refine Entails.trans (sepConj_mono_right _ (by sep_perm :
            (ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit (ab 0) 4064 ∗ ptsToUninit selfPtr 928 ∗ H496 ∗
              MessageOwn msgPtr dqMsg msg ∗
              ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
              m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal) ⊢
            (H496 ∗ ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit selfPtr 928 ∗
              MessageOwn msgPtr dqMsg msg ∗
              ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
              m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗ ptsToUninit (ab 0) 4064))) ?_
        rw [← sepConj_assoc]
        refine Entails.trans (sepConj_mono_left _ (hstate_self _ _ _ hb448 hb496)) ?_
        sep_rw [hopt, ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
        sep_cancel
  · -- `msg.epoch ≠ s.uc.epoch` → `blk 26`
    have hrepack_msg := messageOwn_of_split msgPtr dqMsg msg hmsg_bnd
    by_cases hlt : msg.epoch < s.uc.epoch
    · -- `msg.epoch < s.uc.epoch`: `blk 26 → blk 27 → blk 92 → blk 163`
      have hlt_n : msg.epoch.toNat < s.uc.epoch.toNat := by simpa [BitVec.lt_def] using hlt
      simp only [hlt_n, ↓reduceIte]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      refine VDec.IR.IRReaches.conseq (by
        sep_rw [Entails.of_eq hself_lo, Entails.of_eq hself_hi, Entails.of_eq hself_jn,
                Entails.of_eq hcells48, Entails.of_eq h496_split, hrepack_msg]
        exact Entails.rfl) ?_
      ir_enter; ir_steps
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      -- `blk 27 → blk 92 → blk 163`
      ir_enter; ir_steps
      ir_enter
      ir_sep_rw [← h496_split, ← hcells48]
      ir_steps
      simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
      refine VDec.IR.IRReaches.conseq (by
        simp only [BitVec.ofInt_ofNat]
        sep_rw [Entails.of_eq hcells48, Entails.of_eq h496_split]
        exact Entails.rfl) ?_
      ir_alloca_reclaim selfPtr 928 [8, 496, 8, 416]
      ir_alloca_reclaim (ab 0 + 896#64) 3168 [1776, 16, 1376]
      ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8, 376, 8]
      ir_materialize_uninit (ab 0 + 432#64) b432 hb432
      ir_materialize_uninit (ab 0 + 448#64) b448 hb448
      ir_materialize_uninit (ab 0 + 480#64) b480 hb480
      ir_materialize_uninit (ab 0 + 496#64) b496 hb496
      ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
      have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by
        simp only [GT.gt, BitVec.lt_def] at hlt ⊢; omega
      have hrecv_same : States.recv K (.ct1Received s) msg = .ok { key := none, state := .ct1Received s } := by
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.epoch, hgt_f, hlt]
      rw [hrecv_same]
      refine VDec.IR.IRReaches.conseq ?_
        (epilogue_163_raw_ok deps contracts ab hab _ _
          (ptsToUninit selfPtr 928 ∗ H496 ∗ MessageOwn msgPtr dqMsg msg ∗
            ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
            m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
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
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAvail))
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAvail))
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩ Entails.rfl))
        have hopt := pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64)
          (word64OfBytesLE (List.take 8 (List.drop 472 bs496)) 0) b432
          (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
        dsimp only [StatesRecvResultOwn]
        set optBytes := leBytes64 18446744073709551615#64 ++
          (leBytes64 (word64OfBytesLE (List.take 8 (List.drop 472 bs496)) 0) ++ b432)
        refine Entails.trans (sepConj_mono_right _ (by sep_perm :
            (ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit (ab 0) 4064 ∗ ptsToUninit selfPtr 928 ∗ H496 ∗
              MessageOwn msgPtr dqMsg msg ∗
              ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
              m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal) ⊢
            (H496 ∗ ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit selfPtr 928 ∗
              MessageOwn msgPtr dqMsg msg ∗
              ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
              m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗ ptsToUninit (ab 0) 4064))) ?_
        rw [← sepConj_assoc]
        refine Entails.trans (sepConj_mono_left _ (hstate_self _ _ _ hb448 hb496)) ?_
        sep_rw [hopt, ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
        sep_cancel
    · -- `msg.epoch > s.uc.epoch`: `blk 26 → blk 43 → sym 9 → blk 166`
      have hgt : msg.epoch > s.uc.epoch := by
        simp only [GT.gt, BitVec.lt_def] at hlt ⊢
        have hne : msg.epoch.toNat ≠ s.uc.epoch.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        omega
      have hlt_n : ¬ (msg.epoch.toNat < s.uc.epoch.toNat) := by simpa [BitVec.lt_def] using hlt
      simp only [hlt_n, heq, ↓reduceIte]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      refine VDec.IR.IRReaches.conseq (by
        sep_rw [Entails.of_eq hself_lo, Entails.of_eq hself_hi, Entails.of_eq hself_jn,
                Entails.of_eq hcells48, Entails.of_eq h496_split, hrepack_msg]
        exact Entails.rfl) ?_
      ir_enter; ir_steps
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      ir_enter
      ir_alloca_split outPtr [8, 1, 7, 8, 8, 928]
      ir_steps
      have hpack_self := hrec_ct1 (selfPtr + 8#64)
        (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 504) (by omega))
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_self
      ir_sep_apply hpack_self
      ir_call (abiCallSpec 1 0 (dropGlueSpec m.Heap (selfPtr + 8#64) 0x1f8
          (ChunkedCt1ReceivedOwn m.Block (selfPtr + 8#64) .full s)
          physAvail slotsAvail deps.dropCt1RecvSN))
      rotate_left 1
      · exact ⟨selfPtr + 8#64, s, physAvail, slotsAvail, rfl⟩
      ir_exists physAfter
      ir_pure_left hpa
      ir_steps
      ir_alloca_reclaim selfPtr 928 [8, 504, 416]
      ir_alloca_reclaim (ab 0) 4064 [400, 8, 8, 8, 8, 2240, 16, 1376]
      ir_materialize_uninit (outPtr + 9#64) pad7 hpad7
      ir_materialize_uninit (outPtr + 24#64) pad8 hpad8
      ir_materialize_uninit (outPtr + 32#64) tail928 htail928
      have hrecv_err : States.recv K (.ct1Received s) msg =
          .error (.err (.epochOutOfRange msg.epoch)) := by
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.epoch, hgt]
      rw [hrecv_err]
      ir_enter; ir_ret_auto
      refine Entails.trans ?_ (sepExists_intro _ physAfter)
      refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
      refine Entails.trans ?_ (pure_sepConj_intro_left ⟨Nat.le_trans (Nat.sub_le _ _) hpa, Nat.sub_le _ _⟩ Entails.rfl)
      have herr := statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
        pad7 pad8 tail928 hout_bnd hpad7 hpad8 htail928
      sep_rw [herr, ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
      sep_cancel

end LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSendEk1
