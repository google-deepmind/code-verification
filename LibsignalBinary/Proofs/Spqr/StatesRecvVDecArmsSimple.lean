/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.SpqrStatesRecvDecomp
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase

/-!
# SPQR v1.6.0 `States::recv` Simple Arms (VDec) (`StatesRecvVDecArmsSimple`)

Proves `AbiCallOk` for the 4 simple `States::recv` arms via `ProofLib.VDec`
(`GeneratedLean.VDec.SpqrStatesRecvDecomp`):
- `KeysUnsampled` (`arm_keysUnsampled_ok`),
- `HeaderReceived` (`arm_headerReceived_ok`),
- `EkReceivedCt1Sampled` (`arm_ekReceivedCt1Sampled_ok` & `arm_ekReceivedCt1Sampled_ct1Ack_reaches`),
- `Ct2Sampled` (`arm_ct2Sampled_ok`)
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSimple

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_emp emp_sepConj sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement)
open VDec.IR (IRReaches AllocaId AllocaBaseOk Val wpOps)
open VDec.Lift (abiCallSpec FrameLayout)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch EpochSecret Error States Message MlKem spqrPolyApi spqrAuthApi
)
open GeneratedLean.VDec.SpqrStatesRecvDecomp (
  spqrStatesRecvMachCFG spqrStatesRecvHints spqrStatesRecvIR
  spqrStatesRecv_decompiled spqrStatesRecv_all64 spqrStatesRecv_noVen
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn MessageOwn PolyDecoderOwn PolyEncoderOwn
  SortedSetSliceOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvMaxCalleeSN statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
  pack_tagged_statesOwn pack_optEpochSecret_none
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound ptsToUninit_split2 relocatable_polyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedKeysUnsampledOwn UnchunkedHeaderReceivedOwn StatesOwn dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom OptEpochSecretOwn StatesRecvResultOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx StatesWf LogFilterOff statesRecvJtAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps freeBlockNoRefundSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SpqrChunkedRecvContracts)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase (
  statesRecvCalleeEnv statesRecv_lift_abi SplitCt1AckMsgOwn ByteVecTail
  spqrByteVecOwn_unpack spqrByteVecOwn_pack byteVecTail_zero byteVecTail_reclaim
  cap_eq_zero_of_bv statesRecvResultOwn_err_epochOutOfRange
  statesRecvJtAtom_bytes_len statesRecvJtAtom_entry_eq
  EpilogueOut epilogueStateBytes epilogueStateBytes_length epilogueOut_to_raw
  epilogue_optEs_none epilogue_tail864
  ptsTo_discarded_elim ptsTo_bytes8_eq_u64 ptsTo_take_drop_eq
  slice_append_contig slice_take_all leBytes64_word64_slice leBytes128_word128_slice
  MessagePayloadOwn messageOwn_eq_split messageOwn_of_split
  ir_reloc_open relocatable_chunkedCt2SampledOwn relocatable_headerReceivedPayload
)

/-! ## 1. Shared Epilogue (`blk 163 → 164 → 165 → 166`) -/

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
/-- Shared `blk 163 → 164 → 165 → 166` epilogue: writes `outPtr + 0x00..0x3c0` (`960` B) from the
37 SSA parameters and staging alloca `[ab 0 + 400 .. ab 0 + 896)`, then reclaims the alloca. -/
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

/-- Raw-byte wrapper around `epilogue_163_ok`: merges `EpilogueOut` into `ptsTo outPtr .full (epilogueStateBytes ...)`
(`928` B) and `ptsTo (outPtr + 0x3a0#64) .full (leBytes64 p36 ++ (leBytes64 p35 ++ b432))` (`32` B). -/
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

/-! ## 2. Arm 0: `KeysUnsampled` (`blk 1..5, 68`) -/

private theorem epilogueOut_collapse864 (block : BitVec 64 → Nat → SepProp)
    {outPtr p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 : BitVec 64}
    {p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20 : BitVec 128}
    {p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : BitVec 128}
    {w400 w408 w416 w424 w480 : BitVec 64}
    {b432 b448 b496 b880 : List (BitVec 8)}
    (hbnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (h432 : b432.length = 16) (h448 : b448.length = 32)
    (h496 : b496.length = 376) (h880 : b880.length = 16) :
    EpilogueOut outPtr p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 vecNoneNicheWord
      p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20
      p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33
      w400 w408 w416 w424 w480 b432 b448 b496 b880 ⊢
      (∃ₛ t864 : List (BitVec 8),
        ⌜t864.length = 864⌝ ∗
        ptsToU64 outPtr .full p3 ∗ ptsToU64 (outPtr + 8#64) .full p4 ∗
        ptsToU64 (outPtr + 0x10#64) .full w424 ∗ ptsToU64 (outPtr + 0x18#64) .full p2 ∗
        ptsToU64 (outPtr + 0x20#64) .full p5 ∗ ptsTo (outPtr + 0x28#64) .full (leBytes128 p6) ∗
        ptsToU64 (outPtr + 0x38#64) .full p7 ∗
        ptsTo (outPtr + 0x40#64) .full t864 ∗
        OptEpochSecretOwn block (outPtr + 0x3a0#64) .full none) := by
  unfold EpilogueOut
  have hopt := epilogue_optEs_none block outPtr p35 b432 hbnd h432
  have ht := epilogue_tail864 outPtr w408 p10 p12 w416 w400 p34 p35 p1 w480
    p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20
    p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33
    b880 b496 b448 h880 h496 h448
  refine AtomSep.Entails.trans (sepConj_mono
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ht))))))) hopt) ?_
  simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun t864 => AtomSep.Entails.trans ?_ (sepExists_intro _ t864)
  sep_cancel

set_option maxHeartbeats 1200000 in
theorem arm_keysUnsampled_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (_hwf : StatesWf (.keysUnsampled s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.keysUnsampled s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.keysUnsampled s))
        (statesRecvSlotsNeed deps contracts (.keysUnsampled s))
        (statesRecvStackNeed deps contracts)) := by
  refine statesRecv_lift_spec deps contracts hctx hpl _ rfl (fun _ => rfl) (fun _ _ => rfl) ?_
  intro ab x0 x1 x2 v2 v3 hab
  dsimp only [statesRecvSpec]
  ir_pure_left ⟨hx0, hx1, hx2, hout_nn, hout_al, hout_bnd, hself_nn, hself_al, hself_bnd,
    hmsg_nn, hmsg_al, hmsg_bnd, _, hphys, hslots⟩
  subst x0 x1 x2
  have ⟨hab_nn, _, hab_va⟩ := hab 0 4064 rfl
  have hab_bnd : (ab 0).toNat + 4064 ≤ 2 ^ 64 := by
    have : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega
  dsimp only [StatesOwn, UnchunkedKeysUnsampledOwn, AuthenticatorOwn]
  have hmsg_open : MessageOwn msgPtr dqMsg msg =
      (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗
        (match msg.payload with
        | .none => ∃ₛ tail, ⌜tail.length = 39⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 0#8 ∗ ptsTo (msgPtr + 9#64) dqMsg tail
        | .hdr c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 1#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
        | .ek c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 2#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
        | .ekCt1Ack c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 3#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
        | .ct1Ack _ => ∃ₛ tail, ⌜tail.length = 39⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 4#8 ∗ ptsTo (msgPtr + 9#64) dqMsg tail
        | .ct1 c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 5#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
        | .ct2 c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1)) := rfl
  ir_sep_rw [hmsg_open]
  ir_exists tail864; ir_pure_left ⟨_, htail864⟩
  ir_pure_left _; ir_pure_left _; ir_pure_left _
  ir_open_inv (spqrByteVecOwn_unpack m.Block (selfPtr + 8#64) s.uc.auth.rootKey)
    as [rkCap, rkPtr, hrk_bnd, hrk_le, hrk_cap, hrk_nn, hrk_buf]
  ir_open_inv (spqrByteVecOwn_unpack m.Block (selfPtr + 8#64 + 24#64) s.uc.auth.macKey)
    as [mkCap, mkPtr, hmk_bnd, hmk_le, hmk_cap, hmk_nn, hmk_buf]
  have hjt : (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs).symAddr 23 =
      pl.atomAddr statesRecvJtAtom.id := BitVec.add_zero _
  ir_enter
  ir_steps
  ir_load16_u32_slice_dq .discarded, (pl.atomAddr statesRecvJtAtom.id), 0, statesRecvJtAtom.bytes,
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [hjt]; congr 1),
    (by rw [statesRecvJtAtom_bytes_len]; omega)
  rw [statesRecvJtAtom_entry_eq 0 (by omega)]
  ir_switch (0#64)
  ir_enter
  ir_steps
  ir_branch_bv hle
  · -- `msg.epoch ≤ s.uc.epoch`: `blk 68 → 163` (unchanged `.keysUnsampled s`, `key := none`)
    have hrecv : States.recv K (.keysUnsampled s) msg = .ok { key := none, state := .keysUnsampled s } := by
      unfold States.recv; dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.epoch]
      exact ite_eq_right_iff.mpr fun hgt => by
        simp only [BitVec.lt_def] at hgt; simp only [decide_eq_true_eq] at hle; omega
    rw [hrecv]
    have hmk16 :
        (ptsToU64 (selfPtr + 8#64 + 24#64 + 8#64) .full mkPtr ∗
          ptsToU64 (selfPtr + 8#64 + 24#64 + 16#64) .full (BitVec.ofNat 64 s.uc.auth.macKey.length)) =
          ptsTo (selfPtr + 0x28#64) .full
            (leBytes64 mkPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.auth.macKey.length)) := by
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
      have h1 : (8#64 : BitVec 64) + (24#64 + 8#64) = 0x28#64 := by decide
      have h2 : (8#64 : BitVec 64) + (24#64 + 16#64) = 0x30#64 := by decide
      rw [h1, h2]
      exact StatesRecvVDecBase.ptsTo_join_u64 selfPtr mkPtr (by decide) (by simp)
    ir_sep_rw [hmk16]
    ir_enter
    ir_steps; ir_undefs
    ir_alloca_split (ab 0) [400, 8, 8, 8]
    ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8, 376, 8, 16, 3168]
    ir_materialize_uninit (ab 0 + 400#64) b400 hb400
    ir_materialize_uninit (ab 0 + 408#64) b408 hb408
    ir_materialize_uninit (ab 0 + 416#64) b416 hb416
    ir_materialize_uninit (ab 0 + 432#64) b432 hb432
    ir_materialize_uninit (ab 0 + 448#64) b448 hb448
    ir_materialize_uninit (ab 0 + 480#64) b480 hb480
    ir_materialize_uninit (ab 0 + 496#64) b496 hb496
    ir_materialize_uninit (ab 0 + 880#64) b880 hb880
    have h8eq : ∀ (p : BitVec 64) (bs : List (BitVec 8)), bs.length = 8 →
        ptsTo p .full bs = ptsToU64 p .full (word64OfBytesLE bs 0) := fun p bs hbs => by
      change _ = ptsTo _ _ (leBytes64 _)
      rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero,
        List.take_of_length_le (by omega)]
    ir_sep_rw [h8eq (ab 0 + 400#64) b400 hb400, h8eq (ab 0 + 408#64) b408 hb408,
      h8eq (ab 0 + 416#64) b416 hb416, h8eq (ab 0 + 480#64) b480 hb480]
    ir_alloca_reclaim selfPtr 928 [8, 8, 8, 8, 8, 16, 8, 864]
    refine VDec.IR.IRReaches.conseq ?_
      (epilogue_163_ok deps contracts ab hab _ _
        (ptsToUninit selfPtr 928 ∗
          ptsTo rkPtr .full s.uc.auth.rootKey ∗
          ByteVecTail m.Block rkCap rkPtr s.uc.auth.rootKey.length ∗
          ptsTo mkPtr .full s.uc.auth.macKey ∗
          ByteVecTail m.Block mkCap mkPtr s.uc.auth.macKey.length ∗
          ptsToU64 msgPtr dqMsg msg.epoch ∗
          (match msg.payload with
          | .none => ∃ₛ tail, ⌜tail.length = 39⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 0#8 ∗ ptsTo (msgPtr + 9#64) dqMsg tail
          | .hdr c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 1#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
          | .ek c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 2#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
          | .ekCt1Ack c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 3#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
          | .ct1Ack _ => ∃ₛ tail, ⌜tail.length = 39⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 4#8 ∗ ptsTo (msgPtr + 9#64) dqMsg tail
          | .ct1 c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 5#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
          | .ct2 c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1) ∗
          ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
          m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
        outPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (word64OfBytesLE b400 0) (word64OfBytesLE b408 0) (word64OfBytesLE b416 0) rkPtr (word64OfBytesLE b480 0)
        b432 b448 b496 b880 hout_bnd hb432 hb448 hb496 hb880 ?_)
    · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, BitVec.ofInt_ofNat]
      sep_cancel
    · -- Assemble `StatesRecvResultOwn (.ok { key := none, state := .keysUnsampled s })` + `ptsToUninit selfPtr 928`
      refine AtomSep.Entails.trans (sepConj_mono_left _
        (epilogueOut_collapse864 m.Block hout_bnd hb432 hb448 hb496 hb880)) ?_
      simp only [AtomSep.sepExists_sepConj_left]
      refine sepExists_elim fun t864 => ?_
      refine AtomSep.Entails.trans (by sep_perm : _ ⊢ ⌜t864.length = 864⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun ht864_len => ?_
      dsimp only [StatesRecvResultOwn, StatesOwn, UnchunkedKeysUnsampledOwn, AuthenticatorOwn]
      have hmk_split :
          ptsTo (outPtr + 0x28#64) .full
            (leBytes128 (word128OfBytesLE (leBytes64 mkPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.auth.macKey.length)) 0)) =
            (ptsToU64 (outPtr + 8#64 + 24#64 + 8#64) .full mkPtr ∗
              ptsToU64 (outPtr + 8#64 + 24#64 + 16#64) .full (BitVec.ofNat 64 s.uc.auth.macKey.length)) := by
        rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
          List.take_of_length_le (by simp)]
        rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
        have h1 : (8#64 : BitVec 64) + (24#64 + 8#64) = 0x28#64 := by decide
        have h2 : (8#64 : BitVec 64) + (24#64 + 16#64) = 0x30#64 := by decide
        rw [h1, h2]
        exact (StatesRecvVDecBase.ptsTo_join_u64 outPtr mkPtr (by decide) (by simp)).symm
      have hmsg_close :
          (ptsToU64 msgPtr dqMsg msg.epoch ∗
            (match msg.payload with
            | .none => ∃ₛ tail, ⌜tail.length = 39⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 0#8 ∗ ptsTo (msgPtr + 9#64) dqMsg tail
            | .hdr c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 1#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
            | .ek c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 2#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
            | .ekCt1Ack c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 3#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
            | .ct1Ack _ => ∃ₛ tail, ⌜tail.length = 39⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 4#8 ∗ ptsTo (msgPtr + 9#64) dqMsg tail
            | .ct1 c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 5#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
            | .ct2 c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1)) ⊢
            MessageOwn msgPtr dqMsg msg := by
        rw [hmsg_open]; exact pure_sepConj_intro_left hmsg_bnd AtomSep.Entails.rfl
      have hrk_pack := spqrByteVecOwn_pack m.Block (outPtr + 8#64) rkPtr rkCap s.uc.auth.rootKey
        (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 24) (by omega)) hrk_le hrk_cap hrk_nn hrk_buf
      have hmk_pack := spqrByteVecOwn_pack m.Block (outPtr + 8#64 + 24#64) mkPtr mkCap s.uc.auth.macKey
        (by
          rw [BitVec.add_assoc, (by decide : (8#64 : BitVec 64) + 24#64 = 32#64)]
          exact add_ofNat_bound (ptr := outPtr) (n1 := 32) (n2 := 24) (by omega))
        hmk_le hmk_cap hmk_nn hmk_buf
      refine AtomSep.Entails.trans ?_ (bupd_intro _)
      refine AtomSep.Entails.trans ?_ (sepExists_intro _ physAvail)
      refine AtomSep.Entails.trans ?_ (sepExists_intro _ slotsAvail)
      refine AtomSep.Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩ AtomSep.Entails.rfl))
      rw [hmk_split]
      have hro_drop : ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ⊢ emp := by
        rw [← emp_sepConj (ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes)]
        exact AtomSep.sepConj_elim_left _ _
      simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceZeroExtend] at hmk_pack hrk_pack ⊢
      refine AtomSep.Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _
        (sepExists_intro _ t864))))
      refine AtomSep.Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _
        (pure_sepConj_intro_left ⟨by omega, ht864_len⟩ AtomSep.Entails.rfl))))
      refine AtomSep.Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _
        (sepConj_mono_right _ (sepConj_mono_left _
          (pure_sepConj_intro_left (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 56) (by omega))
            (sepConj_mono_left _ (pure_sepConj_intro_left (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 48) (by omega)) AtomSep.Entails.rfl))))))))
      sep_rw [hmsg_close, hro_drop, hrk_pack, hmk_pack]
      sep_cancel
  · -- `s.uc.epoch < msg.epoch`: `blk 2 → 3/4 → 5/166` (error `.epochOutOfRange msg.epoch`)
    have hrecv : States.recv K (.keysUnsampled s) msg = .error (.err (.epochOutOfRange msg.epoch)) := by
      unfold States.recv; dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.epoch]
      exact ite_eq_left_iff.mpr fun hngt => by
        simp only [BitVec.lt_def] at hngt; simp only [decide_eq_false_iff_not] at hle; omega
    rw [hrecv]
    ir_enter
    ir_alloca_split outPtr [8, 1, 7, 8, 8, 928]
    ir_materialize_uninit (outPtr + 9#64) pad7 hpad7
    ir_materialize_uninit (outPtr + 24#64) pad8 hpad8
    ir_materialize_uninit (outPtr + 32#64) tail928 htail928
    ir_steps
    have hmsg_close :
        (ptsToU64 msgPtr dqMsg msg.epoch ∗
          (match msg.payload with
          | .none => ∃ₛ tail, ⌜tail.length = 39⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 0#8 ∗ ptsTo (msgPtr + 9#64) dqMsg tail
          | .hdr c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 1#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
          | .ek c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 2#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
          | .ekCt1Ack c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 3#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
          | .ct1Ack _ => ∃ₛ tail, ⌜tail.length = 39⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 4#8 ∗ ptsTo (msgPtr + 9#64) dqMsg tail
          | .ct1 c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 5#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
          | .ct2 c => ∃ₛ p0 p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1)) ⊢
          MessageOwn msgPtr dqMsg msg := by
      rw [hmsg_open]; exact pure_sepConj_intro_left hmsg_bnd AtomSep.Entails.rfl
    have herr_pack := statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
      pad7 pad8 tail928 hout_bnd hpad7 hpad8 htail928
    have hro_drop : ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ⊢ emp := by
      rw [← emp_sepConj (ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes)]
      exact AtomSep.sepConj_elim_left _ _
    have hblk4 : ∀ (pa sa : Nat), physAvail - statesRecvPhysNeed deps contracts (.keysUnsampled s) ≤ pa →
        slotsAvail - statesRecvSlotsNeed deps contracts (.keysUnsampled s) ≤ sa →
        IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
          (fun _ =>
            (∃ₛ physAfter slotsAfter,
              ⌜physAvail - statesRecvPhysNeed deps contracts (.keysUnsampled s) ≤ physAfter ∧
                slotsAvail - statesRecvSlotsNeed deps contracts (.keysUnsampled s) ≤ slotsAfter⌝ ∗
              StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
              ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
              m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal) ∗
            ptsToUninit (ab 0) 4064 ∗ emp)
          4 [.i64 (BitVec.ofNat 64 mkCap), .i64 mkPtr]
          (StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
            ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
            ptsTo mkPtr .full s.uc.auth.macKey ∗ ByteVecTail m.Block mkCap mkPtr s.uc.auth.macKey.length ∗
            m.Heap pa sa ∗ LogFilterOff pl dqLog logVal ∗ ptsToUninit (ab 0) 4064)
          (tailPost := fun _ =>
            ∃ₛ physAfter slotsAfter,
              ⌜physAvail - statesRecvPhysNeed deps contracts (.keysUnsampled s) ≤ physAfter ∧
                slotsAvail - statesRecvSlotsNeed deps contracts (.keysUnsampled s) ≤ slotsAfter⌝ ∗
              StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
              ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
              m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal) := by
      intro pa sa hpa hsa
      ir_enter
      ir_branch_bv hmk0
      · -- `mkCap = 0`: `blk 166` (`ret`)
        have hmkz : mkCap = 0 := cap_eq_zero_of_bv hmk_cap (beq_iff_eq.mp hmk0)
        subst hmkz
        ir_sep_apply (byteVecTail_zero (block := m.Block) (bufPtr := mkPtr) hmk_le)
        ir_enter
        refine AtomSep.Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pa))
        refine AtomSep.Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ sa))
        refine AtomSep.Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpa, hsa⟩ AtomSep.Entails.rfl))
        sep_cancel
      · -- `mkCap ≠ 0`: `blk 5` (`tailCall 0` = `__rust_dealloc`)
        have hmknz : mkCap ≠ 0 := fun h => by subst h; simp at hmk0
        ir_sep_apply (byteVecTail_reclaim m hmknz hmk_le hmk_cap)
        ir_enter
        ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block mkPtr mkCap pa sa))
        rotate_left 1
        · exact ⟨mkPtr, mkCap, pa, sa, rfl⟩
        intro rv
        dsimp only [VDec.Lift.abiCallPost, freeBlockNoRefundSpec]
        cases rv with
        | nil =>
          change (m.Heap pa sa ∗ _) ⊢ _
          refine AtomSep.Entails.trans ?_ (sepExists_intro _ pa)
          refine AtomSep.Entails.trans ?_ (sepExists_intro _ sa)
          refine AtomSep.Entails.trans ?_ (pure_sepConj_intro_left ⟨hpa, hsa⟩ AtomSep.Entails.rfl)
          sep_cancel
        | cons _ _ =>
          exact pure_sepConj_elim_left False.elim
    ir_branch_bv hrk0
    · -- `rkCap = 0`: jump directly to `blk 4`
      have hrkz : rkCap = 0 := cap_eq_zero_of_bv hrk_cap (beq_iff_eq.mp hrk0)
      subst hrkz
      ir_sep_apply (byteVecTail_zero (block := m.Block) (bufPtr := rkPtr) hrk_le)
      ir_alloca_reclaim (ab 0) 4064 [424, 8, 3632]
      ir_alloca_reclaim selfPtr 928 [8, 8, 8, 8, 8, 8, 8, 8, 864]
      refine VDec.IR.IRReaches.conseq ?_ (hblk4 physAvail slotsAvail (Nat.sub_le _ _) (Nat.sub_le _ _))
      have h4 : BitVec.truncate 8 4#32 = 4#8 := by decide
      simp only [BitVec.ofNat_eq_ofNat, h4]
      dsimp only [vecNoneNicheWord] at herr_pack
      sep_rw [hmsg_close, herr_pack, hro_drop]
      sep_cancel
    · -- `rkCap ≠ 0`: `blk 3` calls `__rust_dealloc(rkPtr, rkCap, 1)` then jumps to `blk 4`
      have hrknz : rkCap ≠ 0 := fun h => by subst h; simp at hrk0
      ir_sep_apply (byteVecTail_reclaim m hrknz hrk_le hrk_cap)
      ir_enter; ir_steps
      ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block rkPtr rkCap physAvail slotsAvail))
      rotate_left 1
      · exact ⟨rkPtr, rkCap, physAvail, slotsAvail, rfl⟩
      ir_steps
      ir_alloca_reclaim (ab 0) 4064 [424, 8, 3632]
      ir_alloca_reclaim selfPtr 928 [8, 8, 8, 8, 8, 8, 8, 8, 864]
      refine VDec.IR.IRReaches.conseq ?_ (hblk4 physAvail slotsAvail (Nat.sub_le _ _) (Nat.sub_le _ _))
      have h4 : BitVec.truncate 8 4#32 = 4#8 := by decide
      simp only [BitVec.ofNat_eq_ofNat, h4]
      dsimp only [vecNoneNicheWord] at herr_pack
      sep_rw [hmsg_close, herr_pack, hro_drop]
      sep_cancel

/-! ## 3. Arm 6: `HeaderReceived` (`blk 51..58, 69, 70`) -/

private theorem take_append_left {α : Type*} (a b : List α) {n m k : Nat}
    (ha : a.length = n) (h : n + m = k) : (a ++ b).take k = a ++ b.take m := by
  rw [List.take_append, ha, List.take_of_length_le (by omega), show k - n = m by omega]

private theorem slice_cons_right (bs : List (BitVec 8)) {o1 n1 o2 n2 : Nat} {tl : List (BitVec 8)}
    (heq : o1 + n1 = o2) (hle : o1 + n1 + n2 ≤ bs.length) :
    (bs.drop o1).take n1 ++ ((bs.drop o2).take n2 ++ tl) = (bs.drop o1).take (n1 + n2) ++ tl := by
  rw [← List.append_assoc, slice_append_contig bs heq (by omega)]

private theorem epilogueStateBytes_take488_of_slice
    (p1 tag w72 : BitVec 64) (bs : List (BitVec 8)) (b480 b448 b496 b880 : List (BitVec 8))
    (hbs : bs.length = 480) (hw72 : word64OfBytesLE (List.take 8 (List.drop 72 bs)) 0 = w72) :
    (epilogueStateBytes p1
      (word64OfBytesLE (List.take 8 (List.drop 16 bs)) 0)
      tag
      (word64OfBytesLE (List.take 8 (List.drop 0 bs)) 0)
      (word64OfBytesLE (List.take 8 (List.drop 24 bs)) 0)
      (word64OfBytesLE (List.take 8 (List.drop 48 bs)) 0)
      (word64OfBytesLE (List.take 8 (List.drop 96 bs)) 0)
      (word64OfBytesLE (List.take 8 (List.drop 120 bs)) 0)
      (word64OfBytesLE (List.take 8 (List.drop 464 bs)) 0)
      (word64OfBytesLE (List.take 8 (List.drop 472 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 32 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 56 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 80 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 104 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 128 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 144 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 160 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 176 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 192 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 208 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 224 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 240 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 256 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 272 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 288 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 304 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 320 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 336 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 352 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 368 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 384 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 400 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 416 bs)) 0)
      (word128OfBytesLE (List.take 16 (List.drop 432 bs)) 0)
      (word64OfBytesLE (List.take 8 (List.drop 456 bs)) 0)
      w72
      (word64OfBytesLE (List.take 8 (List.drop 448 bs)) 0)
      (word64OfBytesLE (List.take 8 (List.drop 8 bs)) 0)
      (word64OfBytesLE b480 0) b448 b496 b880).take 488 =
    leBytes64 tag ++ bs := by
  have h64 : ∀ off, off + 8 ≤ 480 →
      leBytes64 (word64OfBytesLE (List.take 8 (List.drop off bs)) 0) = (bs.drop off).take 8 := fun off ho => by
    have hl : (List.take 8 (List.drop off bs)).length = 8 := by simp [hbs]; omega
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  have h128 : ∀ off, off + 16 ≤ 480 →
      leBytes128 (word128OfBytesLE (List.take 16 (List.drop off bs)) 0) = (bs.drop off).take 16 := fun off ho => by
    have hl : (List.take 16 (List.drop off bs)).length = 16 := by simp [hbs]; omega
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  unfold epilogueStateBytes
  rw [← hw72]
  simp (discharger := omega) only [h64, h128]
  rw [take_append_left (leBytes64 tag) _ (by simp) (by rfl : 8 + 480 = 488)]
  congr 1
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  rw [take_append_left _ _ (by simp [hbs]) (by rfl : 480 + 0 = 480), List.take_zero, List.append_nil]
  exact slice_take_all bs hbs

set_option maxHeartbeats 1600000 in
theorem arm_headerReceived_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (_hwf : StatesWf (.headerReceived s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.headerReceived s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.headerReceived s))
        (statesRecvSlotsNeed deps contracts (.headerReceived s))
        (statesRecvStackNeed deps contracts)) := by
  refine statesRecv_lift_spec deps contracts hctx hpl _ rfl (fun _ => rfl) (fun _ _ => rfl) ?_
  intro ab x0 x1 x2 v2 v3 hab
  dsimp only [statesRecvSpec]
  ir_pure_left ⟨hx0, hx1, hx2, hout_nn, hout_al, hout_bnd, hself_nn, hself_al, hself_bnd,
    hmsg_nn, hmsg_al, hmsg_bnd, _, hphys, hslots⟩
  subst x0 x1 x2
  have ⟨hab_nn, hab_al, hab_va⟩ := hab 0 4064 rfl
  have hab_bnd : (ab 0).toNat + 4064 ≤ 2 ^ 64 := by
    have : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega
  dsimp only [StatesOwn, UnchunkedHeaderReceivedOwn, AuthenticatorOwn]
  ir_sep_rw [messageOwn_eq_split msgPtr dqMsg msg]
  ir_exists tail440; ir_pure_left ⟨_, htail440⟩
  ir_pure_left _; ir_pure_left _; ir_pure_left _
  ir_open_inv (spqrByteVecOwn_unpack m.Block (selfPtr + 8#64) s.uc.auth.rootKey)
    as [rkCap, rkPtr, hrk_bnd, hrk_le, hrk_cap, hrk_nn, hrk_buf]
  ir_open_inv (spqrByteVecOwn_unpack m.Block (selfPtr + 8#64 + 24#64) s.uc.auth.macKey)
    as [mkCap, mkPtr, hmk_bnd, hmk_le, hmk_cap, hmk_nn, hmk_buf]
  ir_open_inv (spqrByteVecOwn_unpack m.Block (selfPtr + 8#64 + 0x30#64) s.uc.hdr)
    as [hdrCap, hdrPtr, hhdr_bnd, hhdr_le, hhdr_cap, hhdr_nn, hhdr_buf]
  -- Open `PolyDecoderOwn` at `selfPtr + 0x58` into flat 400 B `decBs` + pointer-independent `Hdec`
  refine VDec.IR.IRReaches.conseq (by sep_perm : _ ⊢
    PolyDecoderOwn m.Block (selfPtr + 0x58#64) .full s.receiving_ek ∗ _) ?_
  refine ir_reloc_open (relocatable_polyDecoderOwn m.Block s.receiving_ek)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 0x58) (n2 := 0x190) (by omega))
    fun decBs Hdec hdec_len hdec_rec => ?_
  -- Build flat 80 B header `bs80` and 480 B payload `bs480 = bs80 ++ decBs` at `selfPtr + 8`
  let bs80 : List (BitVec 8) :=
    leBytes64 (BitVec.ofNat 64 rkCap) ++ (leBytes64 rkPtr ++
    (leBytes64 (BitVec.ofNat 64 s.uc.auth.rootKey.length) ++
    (leBytes64 (BitVec.ofNat 64 mkCap) ++ (leBytes64 mkPtr ++
    (leBytes64 (BitVec.ofNat 64 s.uc.auth.macKey.length) ++
    (leBytes64 (BitVec.ofNat 64 hdrCap) ++ (leBytes64 hdrPtr ++
    (leBytes64 (BitVec.ofNat 64 s.uc.hdr.length) ++ leBytes64 s.uc.epoch))))))))
  have hbs80_len : bs80.length = 80 := by simp [bs80]
  obtain ⟨bs480, hbs480_def⟩ : ∃ b : List (BitVec 8), b = bs80 ++ decBs := ⟨_, rfl⟩
  have hbs480_len : bs480.length = 480 := by simp [hbs480_def, hbs80_len, hdec_len]
  have hjoin480 :
      (ptsToU64 (selfPtr + 8#64) .full (BitVec.ofNat 64 rkCap) ∗
        ptsToU64 (selfPtr + 8#64 + 8#64) .full rkPtr ∗
        ptsToU64 (selfPtr + 8#64 + 16#64) .full (BitVec.ofNat 64 s.uc.auth.rootKey.length) ∗
        ptsToU64 (selfPtr + 8#64 + 24#64) .full (BitVec.ofNat 64 mkCap) ∗
        ptsToU64 (selfPtr + 8#64 + 24#64 + 8#64) .full mkPtr ∗
        ptsToU64 (selfPtr + 8#64 + 24#64 + 16#64) .full (BitVec.ofNat 64 s.uc.auth.macKey.length) ∗
        ptsToU64 (selfPtr + 8#64 + 0x30#64) .full (BitVec.ofNat 64 hdrCap) ∗
        ptsToU64 (selfPtr + 8#64 + 0x30#64 + 8#64) .full hdrPtr ∗
        ptsToU64 (selfPtr + 8#64 + 0x30#64 + 16#64) .full (BitVec.ofNat 64 s.uc.hdr.length) ∗
        ptsToU64 (selfPtr + 8#64 + 0x48#64) .full s.uc.epoch ∗
        ptsTo (selfPtr + 0x58#64) .full decBs) =
        ptsTo (selfPtr + 8#64) .full bs480 := by
    simp only [BitVec.add_assoc, BitVec.reduceAdd, hbs480_def, bs80, List.append_assoc]
    rw [StatesRecvVDecBase.ptsTo_join_u64 selfPtr s.uc.epoch (by decide) (by omega),
        StatesRecvVDecBase.ptsTo_join_u64 selfPtr (BitVec.ofNat 64 s.uc.hdr.length) (by decide) (by simp [hdec_len]),
        StatesRecvVDecBase.ptsTo_join_u64 selfPtr hdrPtr (by decide) (by simp [hdec_len]),
        StatesRecvVDecBase.ptsTo_join_u64 selfPtr (BitVec.ofNat 64 hdrCap) (by decide) (by simp [hdec_len]),
        StatesRecvVDecBase.ptsTo_join_u64 selfPtr (BitVec.ofNat 64 s.uc.auth.macKey.length) (by decide) (by simp [hdec_len]),
        StatesRecvVDecBase.ptsTo_join_u64 selfPtr mkPtr (by decide) (by simp [hdec_len]),
        StatesRecvVDecBase.ptsTo_join_u64 selfPtr (BitVec.ofNat 64 mkCap) (by decide) (by simp [hdec_len]),
        StatesRecvVDecBase.ptsTo_join_u64 selfPtr (BitVec.ofNat 64 s.uc.auth.rootKey.length) (by decide) (by simp [hdec_len]),
        StatesRecvVDecBase.ptsTo_join_u64 selfPtr rkPtr (by decide) (by simp [hdec_len]),
        StatesRecvVDecBase.ptsTo_join_u64 selfPtr (BitVec.ofNat 64 rkCap) (by decide) (by simp [hdec_len])]
  ir_sep_rw [hjoin480]
  have hjt : (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs).symAddr 23 =
      pl.atomAddr statesRecvJtAtom.id := BitVec.add_zero _
  ir_enter
  ir_steps
  ir_load16_u32_slice_dq .discarded, (pl.atomAddr statesRecvJtAtom.id), 6, statesRecvJtAtom.bytes,
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [hjt]; congr 1),
    (by rw [statesRecvJtAtom_bytes_len]; omega)
  rw [statesRecvJtAtom_entry_eq 6 (by omega)]
  ir_switch (379#64)
  -- `blk 51`: `memcpy(ab 0 + 1776, selfPtr + 8, 480)`, then compare `msg.epoch ≤ s.uc.epoch`
  ir_enter
  ir_alloca_split (ab 0) [1776, 480, 1808]
  ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full bs480)) with rvMc
  rotate_left 1
  · exact ⟨.full, bs480, rfl⟩
  · exact ⟨by simp [hbs480_len],
      add_ofNat_bound (ptr := ab 0) (n1 := 1776) (n2 := 480) (by omega),
      add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 480) (by omega)⟩
  ir_pure_left _
  have hw_slice : ∀ (off : Nat) (w : BitVec 64) (p tl : List (BitVec 8)),
      p.length = off → bs480 = p ++ leBytes64 w ++ tl →
      word64OfBytesLE (List.take 8 (List.drop off bs480)) 0 = w := by
    intro off w p tl hp heq
    subst hp
    rw [heq, List.append_assoc, List.drop_append, Nat.sub_self, List.drop_zero,
      List.drop_eq_nil_of_le (Nat.le_refl _), List.nil_append,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    exact AtomSep.Pure.word64OfBytesLE_leBytes64 w
  have hep_eq : word64OfBytesLE (List.take 8 (List.drop 72 bs480)) 0 = s.uc.epoch :=
    hw_slice 72 s.uc.epoch
      (leBytes64 (BitVec.ofNat 64 rkCap) ++ leBytes64 rkPtr ++
        leBytes64 (BitVec.ofNat 64 s.uc.auth.rootKey.length) ++
        leBytes64 (BitVec.ofNat 64 mkCap) ++ leBytes64 mkPtr ++
        leBytes64 (BitVec.ofNat 64 s.uc.auth.macKey.length) ++
        leBytes64 (BitVec.ofNat 64 hdrCap) ++ leBytes64 hdrPtr ++
        leBytes64 (BitVec.ofNat 64 s.uc.hdr.length)) decBs (by simp) (by simp [hbs480_def, bs80])
  ir_alloca_reclaim selfPtr 928 [8, 480, 440]
  ir_steps
  rw [hep_eq]
  ir_branch_bv hle
  · -- `msg.epoch ≤ s.uc.epoch`: `blk 69 → 70 → 163` (unchanged `.headerReceived s`, `key := none`)
    have hrecv : States.recv K (.headerReceived s) msg = .ok { key := none, state := .headerReceived s } := by
      unfold States.recv; dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.epoch]
      exact ite_eq_right_iff.mpr fun hgt => by
        simp only [BitVec.lt_def] at hgt; simp only [decide_eq_true_eq] at hle; omega
    rw [hrecv]
    ir_enter
    ir_steps
    ir_undefs
    rename_i u69
    ir_enter; ir_steps
    ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8, 376, 8, 16, 880]
    ir_materialize_uninit (ab 0 + 432#64) b432 hb432
    ir_materialize_uninit (ab 0 + 448#64) b448 hb448
    ir_materialize_uninit (ab 0 + 480#64) b480 hb480
    ir_materialize_uninit (ab 0 + 496#64) b496 hb496
    ir_materialize_uninit (ab 0 + 880#64) b880 hb880
    ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
    ir_alloca_reclaim (ab 0 + 896#64) 3168 [880, 480, 1808]
    refine VDec.IR.IRReaches.conseq ?_
      (epilogue_163_raw_ok deps contracts ab hab _ _
        (ptsToUninit selfPtr 928 ∗
          Hdec ∗
          ptsTo hdrPtr .full s.uc.hdr ∗ ByteVecTail m.Block hdrCap hdrPtr s.uc.hdr.length ∗
          ptsTo mkPtr .full s.uc.auth.macKey ∗ ByteVecTail m.Block mkCap mkPtr s.uc.auth.macKey.length ∗
          ptsTo rkPtr .full s.uc.auth.rootKey ∗ ByteVecTail m.Block rkCap rkPtr s.uc.auth.rootKey.length ∗
          ptsToU64 msgPtr dqMsg msg.epoch ∗ MessagePayloadOwn msgPtr dqMsg msg.payload ∗
          ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
          m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
        outPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (word64OfBytesLE (List.take 8 (List.drop 456 bs480)) 0)
        s.uc.epoch
        (word64OfBytesLE (List.take 8 (List.drop 448 bs480)) 0)
        (word64OfBytesLE (List.take 8 (List.drop 8 bs480)) 0)
        (word64OfBytesLE b480 0) b432 b448 b496 b880 hout_bnd hb432 hb448 hb496 hb880 ?_)
    · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, BitVec.ofInt_ofNat]
      sep_cancel
    · refine AtomSep.Entails.trans ?_ (bupd_intro _)
      refine AtomSep.Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAvail))
      refine AtomSep.Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAvail))
      refine AtomSep.Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩ AtomSep.Entails.rfl))
      generalize hstBytes_def :
        epilogueStateBytes u69
          (word64OfBytesLE (List.take 8 (List.drop 16 bs480)) 0)
          (BitVec.zeroExtend 64 8#32)
          (word64OfBytesLE (List.take 8 bs480) 0)
          (word64OfBytesLE (List.take 8 (List.drop 24 bs480)) 0)
          (word64OfBytesLE (List.take 8 (List.drop 48 bs480)) 0)
          (word64OfBytesLE (List.take 8 (List.drop 96 bs480)) 0)
          (word64OfBytesLE (List.take 8 (List.drop 120 bs480)) 0)
          (word64OfBytesLE (List.take 8 (List.drop 464 bs480)) 0)
          (word64OfBytesLE (List.drop 472 bs480) 0)
          (word128OfBytesLE (List.take 16 (List.drop 32 bs480)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 56 bs480)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 80 bs480)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 104 bs480)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 128 bs480)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 144 bs480)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 160 bs480)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 176 bs480)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 192 bs480)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 208 bs480)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 224 bs480)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 240 bs480)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 256 bs480)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 272 bs480)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 288 bs480)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 304 bs480)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 320 bs480)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 336 bs480)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 352 bs480)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 368 bs480)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 384 bs480)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 400 bs480)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 416 bs480)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 432 bs480)) 0)
          (word64OfBytesLE (List.take 8 (List.drop 456 bs480)) 0)
          s.uc.epoch
          (word64OfBytesLE (List.take 8 (List.drop 448 bs480)) 0)
          (word64OfBytesLE (List.take 8 (List.drop 8 bs480)) 0)
          (word64OfBytesLE b480 0) b448 b496 b880 = stBytes
      have hstBytes_len : stBytes.length = 928 := by
        rw [← hstBytes_def]
        exact epilogueStateBytes_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb448 hb496 hb880
      have hstBytes_pref : stBytes.take 488 = leBytes64 8#64 ++ bs480 := by
        rw [← hstBytes_def]
        have h472 : List.take 8 (List.drop 472 bs480) = List.drop 472 bs480 :=
          List.take_of_length_le (by simp [hbs480_len])
        simpa only [BitVec.reduceZeroExtend, List.drop_zero, h472] using
          epilogueStateBytes_take488_of_slice u69 8#64 s.uc.epoch bs480 b480 b448 b496 b880 hbs480_len hep_eq
      have hstate :
          (ptsTo outPtr .full stBytes ∗
            (Hdec ∗
              ptsTo hdrPtr .full s.uc.hdr ∗ ByteVecTail m.Block hdrCap hdrPtr s.uc.hdr.length ∗
              ptsTo mkPtr .full s.uc.auth.macKey ∗ ByteVecTail m.Block mkCap mkPtr s.uc.auth.macKey.length ∗
              ptsTo rkPtr .full s.uc.auth.rootKey ∗ ByteVecTail m.Block rkCap rkPtr s.uc.auth.rootKey.length)) ⊢
            StatesOwn m.Block outPtr .full (.headerReceived s) := by
        refine pack_tagged_statesOwn m.Block outPtr 8#64 480 (.headerReceived s) stBytes bs480 _
          hstBytes_len (by omega) hbs480_len hstBytes_pref ?_
        dsimp only [StatesOwn, UnchunkedHeaderReceivedOwn, AuthenticatorOwn]
        refine AtomSep.Entails.trans ?_ (sepExists_intro _ (List.drop (8 + 480) stBytes))
        refine pure_sepConj_intro_left ⟨by omega, by simp [hstBytes_len]⟩ ?_
        have hsplit_out :
            ptsTo (outPtr + 8#64) .full bs480 =
              (ptsToU64 (outPtr + 8#64) .full (BitVec.ofNat 64 rkCap) ∗
                ptsToU64 (outPtr + 8#64 + 8#64) .full rkPtr ∗
                ptsToU64 (outPtr + 8#64 + 16#64) .full (BitVec.ofNat 64 s.uc.auth.rootKey.length) ∗
                ptsToU64 (outPtr + 8#64 + 24#64) .full (BitVec.ofNat 64 mkCap) ∗
                ptsToU64 (outPtr + 8#64 + 24#64 + 8#64) .full mkPtr ∗
                ptsToU64 (outPtr + 8#64 + 24#64 + 16#64) .full (BitVec.ofNat 64 s.uc.auth.macKey.length) ∗
                ptsToU64 (outPtr + 8#64 + 0x30#64) .full (BitVec.ofNat 64 hdrCap) ∗
                ptsToU64 (outPtr + 8#64 + 0x30#64 + 8#64) .full hdrPtr ∗
                ptsToU64 (outPtr + 8#64 + 0x30#64 + 16#64) .full (BitVec.ofNat 64 s.uc.hdr.length) ∗
                ptsToU64 (outPtr + 8#64 + 0x48#64) .full s.uc.epoch ∗
                ptsTo (outPtr + 0x58#64) .full decBs) := by
          simp only [BitVec.add_assoc, BitVec.reduceAdd, hbs480_def, bs80, List.append_assoc]
          rw [StatesRecvVDecBase.ptsTo_join_u64 outPtr s.uc.epoch (by decide) (by omega),
              StatesRecvVDecBase.ptsTo_join_u64 outPtr (BitVec.ofNat 64 s.uc.hdr.length) (by decide) (by simp [hdec_len]),
              StatesRecvVDecBase.ptsTo_join_u64 outPtr hdrPtr (by decide) (by simp [hdec_len]),
              StatesRecvVDecBase.ptsTo_join_u64 outPtr (BitVec.ofNat 64 hdrCap) (by decide) (by simp [hdec_len]),
              StatesRecvVDecBase.ptsTo_join_u64 outPtr (BitVec.ofNat 64 s.uc.auth.macKey.length) (by decide) (by simp [hdec_len]),
              StatesRecvVDecBase.ptsTo_join_u64 outPtr mkPtr (by decide) (by simp [hdec_len]),
              StatesRecvVDecBase.ptsTo_join_u64 outPtr (BitVec.ofNat 64 mkCap) (by decide) (by simp [hdec_len]),
              StatesRecvVDecBase.ptsTo_join_u64 outPtr (BitVec.ofNat 64 s.uc.auth.rootKey.length) (by decide) (by simp [hdec_len]),
              StatesRecvVDecBase.ptsTo_join_u64 outPtr rkPtr (by decide) (by simp [hdec_len]),
              StatesRecvVDecBase.ptsTo_join_u64 outPtr (BitVec.ofNat 64 rkCap) (by decide) (by simp [hdec_len])]
        have hrk_p := spqrByteVecOwn_pack m.Block (outPtr + 8#64) rkPtr rkCap s.uc.auth.rootKey
          (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 24) (by omega)) hrk_le hrk_cap hrk_nn hrk_buf
        have hmk_p := spqrByteVecOwn_pack m.Block (outPtr + 8#64 + 24#64) mkPtr mkCap s.uc.auth.macKey
          (by rw [BitVec.add_assoc, (by decide : (8#64 : BitVec 64) + 24#64 = 32#64)]; exact add_ofNat_bound (ptr := outPtr) (n1 := 32) (n2 := 24) (by omega))
          hmk_le hmk_cap hmk_nn hmk_buf
        have hhdr_p := spqrByteVecOwn_pack m.Block (outPtr + 8#64 + 0x30#64) hdrPtr hdrCap s.uc.hdr
          (by rw [BitVec.add_assoc, (by decide : (8#64 : BitVec 64) + 0x30#64 = 56#64)]; exact add_ofNat_bound (ptr := outPtr) (n1 := 56) (n2 := 24) (by omega))
          hhdr_le hhdr_cap hhdr_nn hhdr_buf
        have hdec_p := hdec_rec (outPtr + 0x58#64)
          (add_ofNat_bound (ptr := outPtr) (n1 := 0x58) (n2 := 0x190) (by omega))
        have h488 : BitVec.ofNat 64 (8 + 480) = 488#64 := by decide
        rw [hsplit_out, h488]
        refine sepConj_mono_right _ ?_
        have hinner :
            ((ptsToU64 (outPtr + 8#64) .full (BitVec.ofNat 64 rkCap) ∗
                ptsToU64 (outPtr + 8#64 + 8#64) .full rkPtr ∗
                ptsToU64 (outPtr + 8#64 + 16#64) .full (BitVec.ofNat 64 s.uc.auth.rootKey.length) ∗
                ptsToU64 (outPtr + 8#64 + 24#64) .full (BitVec.ofNat 64 mkCap) ∗
                ptsToU64 (outPtr + 8#64 + 24#64 + 8#64) .full mkPtr ∗
                ptsToU64 (outPtr + 8#64 + 24#64 + 16#64) .full (BitVec.ofNat 64 s.uc.auth.macKey.length) ∗
                ptsToU64 (outPtr + 8#64 + 0x30#64) .full (BitVec.ofNat 64 hdrCap) ∗
                ptsToU64 (outPtr + 8#64 + 0x30#64 + 8#64) .full hdrPtr ∗
                ptsToU64 (outPtr + 8#64 + 0x30#64 + 16#64) .full (BitVec.ofNat 64 s.uc.hdr.length) ∗
                ptsToU64 (outPtr + 8#64 + 0x48#64) .full s.uc.epoch ∗
                ptsTo (outPtr + 0x58#64) .full decBs) ∗
              (Hdec ∗
                ptsTo hdrPtr .full s.uc.hdr ∗ ByteVecTail m.Block hdrCap hdrPtr s.uc.hdr.length ∗
                ptsTo mkPtr .full s.uc.auth.macKey ∗ ByteVecTail m.Block mkCap mkPtr s.uc.auth.macKey.length ∗
                ptsTo rkPtr .full s.uc.auth.rootKey ∗ ByteVecTail m.Block rkCap rkPtr s.uc.auth.rootKey.length)) ⊢
              ((⌜(outPtr + 8#64).toNat + 80 ≤ 2 ^ 64⌝ ∗
                  (⌜(outPtr + 8#64).toNat + 48 ≤ 2 ^ 64⌝ ∗
                    SpqrByteVecOwn m.Block (outPtr + 8#64) .full s.uc.auth.rootKey ∗
                    SpqrByteVecOwn m.Block (outPtr + 8#64 + 24#64) .full s.uc.auth.macKey) ∗
                  SpqrByteVecOwn m.Block (outPtr + 8#64 + 0x30#64) .full s.uc.hdr ∗
                  ptsToU64 (outPtr + 8#64 + 0x48#64) .full s.uc.epoch) ∗
                PolyDecoderOwn m.Block (outPtr + 0x58#64) .full s.receiving_ek) := by
          refine AtomSep.Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
            (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 80) (by omega))
            (sepConj_mono_left _ (pure_sepConj_intro_left
              (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 48) (by omega)) AtomSep.Entails.rfl))))
          sep_rw [hrk_p, hmk_p, hhdr_p, hdec_p]
          sep_cancel
        sep_rw [hinner]
        sep_cancel
      have hopt : ∀ w20 : BitVec 64,
          ptsTo (outPtr + 0x3a0#64) .full (leBytes64 18446744073709551615#64 ++ (leBytes64 w20 ++ b432)) ⊢
            OptEpochSecretOwn m.Block (outPtr + 0x3a0#64) .full none := fun w20 =>
        pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64) w20 b432
          (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
      dsimp only [StatesRecvResultOwn]
      sep_rw [hstate, hopt (word64OfBytesLE (List.drop 472 bs480) 0),
        messageOwn_of_split msgPtr dqMsg msg hmsg_bnd, ptsTo_discarded_elim]
      sep_cancel
  · -- `s.uc.epoch < msg.epoch`: `blk 52..58 → 166` (error `.epochOutOfRange msg.epoch`)
    have hrecv : States.recv K (.headerReceived s) msg = .error (.err (.epochOutOfRange msg.epoch)) := by
      unfold States.recv; dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.epoch]
      exact ite_eq_left_iff.mpr fun hngt => by
        simp only [BitVec.lt_def] at hngt; simp only [decide_eq_false_iff_not] at hle; omega
    rw [hrecv]
    -- Re-split `ptsTo (ab 0 + 1776) .full bs480` into 80 B header words + `PolyDecoderOwn` at `ab 0 + 1856`
    have hsplit_ab :
        ptsTo (ab 0 + 1776#64) .full bs480 =
          (ptsToU64 (ab 0 + 1776#64) .full (BitVec.ofNat 64 rkCap) ∗
            ptsToU64 (ab 0 + 1784#64) .full rkPtr ∗
            ptsToU64 (ab 0 + 1792#64) .full (BitVec.ofNat 64 s.uc.auth.rootKey.length) ∗
            ptsToU64 (ab 0 + 1800#64) .full (BitVec.ofNat 64 mkCap) ∗
            ptsToU64 (ab 0 + 1808#64) .full mkPtr ∗
            ptsToU64 (ab 0 + 1816#64) .full (BitVec.ofNat 64 s.uc.auth.macKey.length) ∗
            ptsToU64 (ab 0 + 1824#64) .full (BitVec.ofNat 64 hdrCap) ∗
            ptsToU64 (ab 0 + 1832#64) .full hdrPtr ∗
            ptsToU64 (ab 0 + 1840#64) .full (BitVec.ofNat 64 s.uc.hdr.length) ∗
            ptsToU64 (ab 0 + 1848#64) .full s.uc.epoch ∗
            ptsTo (ab 0 + 1856#64) .full decBs) := by
      simp only [hbs480_def, bs80, List.append_assoc]
      rw [StatesRecvVDecBase.ptsTo_join_u64 (ab 0) s.uc.epoch (by decide) (by omega),
          StatesRecvVDecBase.ptsTo_join_u64 (ab 0) (BitVec.ofNat 64 s.uc.hdr.length) (by decide) (by simp [hdec_len]),
          StatesRecvVDecBase.ptsTo_join_u64 (ab 0) hdrPtr (by decide) (by simp [hdec_len]),
          StatesRecvVDecBase.ptsTo_join_u64 (ab 0) (BitVec.ofNat 64 hdrCap) (by decide) (by simp [hdec_len]),
          StatesRecvVDecBase.ptsTo_join_u64 (ab 0) (BitVec.ofNat 64 s.uc.auth.macKey.length) (by decide) (by simp [hdec_len]),
          StatesRecvVDecBase.ptsTo_join_u64 (ab 0) mkPtr (by decide) (by simp [hdec_len]),
          StatesRecvVDecBase.ptsTo_join_u64 (ab 0) (BitVec.ofNat 64 mkCap) (by decide) (by simp [hdec_len]),
          StatesRecvVDecBase.ptsTo_join_u64 (ab 0) (BitVec.ofNat 64 s.uc.auth.rootKey.length) (by decide) (by simp [hdec_len]),
          StatesRecvVDecBase.ptsTo_join_u64 (ab 0) rkPtr (by decide) (by simp [hdec_len]),
          StatesRecvVDecBase.ptsTo_join_u64 (ab 0) (BitVec.ofNat 64 rkCap) (by decide) (by simp [hdec_len])]
    ir_sep_rw [hsplit_ab]
    ir_sep_apply (hdec_rec (ab 0 + 1856#64) (add_ofNat_bound (ptr := ab 0) (n1 := 1856) (n2 := 400) (by omega)))
    dsimp only [PolyDecoderOwn]
    ir_exists decPad
    ir_pure_left ⟨_, hdec_pts16, _, hdec_pad7⟩
    ir_enter
    ir_alloca_split outPtr [8, 1, 7, 8, 8, 928]
    ir_materialize_uninit (outPtr + 9#64) pad7 hpad7
    ir_materialize_uninit (outPtr + 24#64) pad8 hpad8
    ir_materialize_uninit (outPtr + 32#64) tail928 htail928
    ir_steps
    let tailPost52 : List VDec.IR.Val → SepProp := fun _ =>
      ∃ₛ physAfter slotsAfter,
        ⌜physAvail - statesRecvPhysNeed deps contracts (.headerReceived s) ≤ physAfter ∧
          slotsAvail - statesRecvSlotsNeed deps contracts (.headerReceived s) ≤ slotsAfter⌝ ∗
        StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
        ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
        m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal
    let post52 : List VDec.IR.Val → SepProp := fun rv =>
      tailPost52 rv ∗ ptsToUninit (ab 0) 4064 ∗ emp
    -- Factor `blk 58` (drop `SortedSetSliceOwn` via `sym 4` and return)
    have hblk58 :
        IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
          post52 58 []
          (StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
            ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
            SortedSetSliceOwn m.Block (ab 0 + 1856#64) .full s.receiving_ek.pts ∗
            ptsToUninit (ab 0) 1856 ∗ ptsToUninit (ab 0 + 2240#64) 1824 ∗
            m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
          (tailPost := tailPost52) := by
      ir_enter
      ir_call (abiCallSpec 1 0
        (dropGlueSpec m.Heap (ab 0 + 1856#64) 0x180
          (SortedSetSliceOwn m.Block (ab 0 + 1856#64) .full s.receiving_ek.pts)
          physAvail slotsAvail deps.dropSortedSet16SN))
      rotate_left 1
      · exact ⟨ab 0 + 1856#64, s.receiving_ek.pts, physAvail, slotsAvail, hdec_pts16, rfl⟩
      · exact ⟨rfl, add_ofNat_bound (ptr := ab 0) (n1 := 1856) (n2 := 0x180) (by omega)⟩
      ir_exists physAfter
      ir_pure_left hpa
      ir_steps
      ir_alloca_reclaim (ab 0) 4064 [1856, 384, 1824]
      ir_enter
      dsimp only [post52, tailPost52]
      refine AtomSep.Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAfter))
      refine AtomSep.Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAvail))
      refine AtomSep.Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨Nat.le_trans (Nat.sub_le _ _) hpa, Nat.sub_le _ _⟩ AtomSep.Entails.rfl))
      sep_cancel
    -- Factor `blk 56` (optional free of `hdrPtr`, then `blk 58`)
    have hblk56 :
        IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
          post52 56 []
          (StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
            ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
            ptsToU64 (ab 0 + 1824#64) .full (BitVec.ofNat 64 hdrCap) ∗
            ptsToU64 (ab 0 + 1832#64) .full hdrPtr ∗
            ptsTo hdrPtr .full s.uc.hdr ∗ ByteVecTail m.Block hdrCap hdrPtr s.uc.hdr.length ∗
            SortedSetSliceOwn m.Block (ab 0 + 1856#64) .full s.receiving_ek.pts ∗
            ptsToUninit (ab 0) 1824 ∗ ptsToUninit (ab 0 + 1840#64) 16 ∗ ptsToUninit (ab 0 + 2240#64) 1824 ∗
            m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
          (tailPost := tailPost52) := by
      ir_enter; ir_steps
      ir_branch_bv hhdr0
      · have hz : hdrCap = 0 := cap_eq_zero_of_bv hhdr_cap (beq_iff_eq.mp hhdr0)
        subst hz
        ir_sep_apply (byteVecTail_zero (block := m.Block) (bufPtr := hdrPtr) hhdr_le)
        ir_alloca_reclaim (ab 0) 1856 [1824, 8, 8, 16]
        exact VDec.IR.IRReaches.conseq (by sep_cancel) hblk58
      · have hnz : hdrCap ≠ 0 := fun h => by subst h; simp at hhdr0
        ir_sep_apply (byteVecTail_reclaim m hnz hhdr_le hhdr_cap)
        ir_enter; ir_steps
        ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block hdrPtr hdrCap physAvail slotsAvail))
        rotate_left 1
        · exact ⟨hdrPtr, hdrCap, physAvail, slotsAvail, rfl⟩
        ir_steps
        ir_alloca_reclaim (ab 0) 1856 [1824, 8, 8, 16]
        exact VDec.IR.IRReaches.conseq (by sep_cancel) hblk58
    -- Factor `blk 54` (optional free of `mkPtr`, then `blk 56`)
    have hblk54 :
        IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
          post52 54 []
          (StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
            ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
            ptsToU64 (ab 0 + 1800#64) .full (BitVec.ofNat 64 mkCap) ∗
            ptsToU64 (ab 0 + 1808#64) .full mkPtr ∗
            ptsTo mkPtr .full s.uc.auth.macKey ∗ ByteVecTail m.Block mkCap mkPtr s.uc.auth.macKey.length ∗
            ptsToU64 (ab 0 + 1824#64) .full (BitVec.ofNat 64 hdrCap) ∗
            ptsToU64 (ab 0 + 1832#64) .full hdrPtr ∗
            ptsTo hdrPtr .full s.uc.hdr ∗ ByteVecTail m.Block hdrCap hdrPtr s.uc.hdr.length ∗
            SortedSetSliceOwn m.Block (ab 0 + 1856#64) .full s.receiving_ek.pts ∗
            ptsToUninit (ab 0) 1800 ∗ ptsToUninit (ab 0 + 1816#64) 8 ∗ ptsToUninit (ab 0 + 1840#64) 16 ∗ ptsToUninit (ab 0 + 2240#64) 1824 ∗
            m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
          (tailPost := tailPost52) := by
      ir_enter; ir_steps
      ir_branch_bv hmk0
      · have hz : mkCap = 0 := cap_eq_zero_of_bv hmk_cap (beq_iff_eq.mp hmk0)
        subst hz
        ir_sep_apply (byteVecTail_zero (block := m.Block) (bufPtr := mkPtr) hmk_le)
        ir_alloca_reclaim (ab 0) 1824 [1800, 8, 8, 8]
        exact VDec.IR.IRReaches.conseq (by sep_cancel) hblk56
      · have hnz : mkCap ≠ 0 := fun h => by subst h; simp at hmk0
        ir_sep_apply (byteVecTail_reclaim m hnz hmk_le hmk_cap)
        ir_enter; ir_steps
        ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block mkPtr mkCap physAvail slotsAvail))
        rotate_left 1
        · exact ⟨mkPtr, mkCap, physAvail, slotsAvail, rfl⟩
        ir_steps
        ir_alloca_reclaim (ab 0) 1824 [1800, 8, 8, 8]
        exact VDec.IR.IRReaches.conseq (by sep_cancel) hblk56
    -- `blk 52 → 53/54` (optional free of `rkPtr`)
    have herr_pack := statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
      pad7 pad8 tail928 hout_bnd hpad7 hpad8 htail928
    have h4 : BitVec.truncate 8 4#32 = 4#8 := by decide
    ir_branch_bv hrk0
    · have hz : rkCap = 0 := cap_eq_zero_of_bv hrk_cap (beq_iff_eq.mp hrk0)
      subst hz
      ir_sep_apply (byteVecTail_zero (block := m.Block) (bufPtr := rkPtr) hrk_le)
      ir_alloca_reclaim (ab 0) 1800 [408, 8, 1360, 8, 8, 8]
      ir_alloca_reclaim (ab 0 + 1816#64) 8 [8]
      ir_alloca_reclaim (ab 0 + 1840#64) 16 [8, 8]
      ir_alloca_reclaim (ab 0 + 2240#64) 1824 [8, 1, 7, 1808]
      refine VDec.IR.IRReaches.conseq ?_ hblk54
      simp only [BitVec.ofNat_eq_ofNat, h4]
      dsimp only [vecNoneNicheWord] at herr_pack
      sep_rw [herr_pack, messageOwn_of_split msgPtr dqMsg msg hmsg_bnd,
        ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
      sep_cancel
    · have hnz : rkCap ≠ 0 := fun h => by subst h; simp at hrk0
      ir_sep_apply (byteVecTail_reclaim m hnz hrk_le hrk_cap)
      ir_enter; ir_steps
      ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block rkPtr rkCap physAvail slotsAvail))
      rotate_left 1
      · exact ⟨rkPtr, rkCap, physAvail, slotsAvail, rfl⟩
      ir_steps
      ir_alloca_reclaim (ab 0) 1800 [408, 8, 1360, 8, 8, 8]
      ir_alloca_reclaim (ab 0 + 1816#64) 8 [8]
      ir_alloca_reclaim (ab 0 + 1840#64) 16 [8, 8]
      ir_alloca_reclaim (ab 0 + 2240#64) 1824 [8, 1, 7, 1808]
      refine VDec.IR.IRReaches.conseq ?_ hblk54
      simp only [BitVec.ofNat_eq_ofNat, h4]
      dsimp only [vecNoneNicheWord] at herr_pack
      sep_rw [herr_pack, messageOwn_of_split msgPtr dqMsg msg hmsg_bnd,
        ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
      sep_cancel

end LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSimple
