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
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecSliceHelpers

/-!
# SPQR v1.6.0 `States::recv` Simple Arms Part 2 (VDec) (`StatesRecvVDecArmsSimple2`)

Proves `AbiCallOk` for:
- `Ct2Sampled` (`arm_ct2Sampled_ok`, Arm 10),
- `EkReceivedCt1Sampled` (`arm_ekReceivedCt1Sampled_ok` and `arm_ekReceivedCt1Sampled_ct1Ack_reaches`, Arm 8)
via `ProofLib.VDec` (`GeneratedLean.VDec.SpqrStatesRecvDecomp`)
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSimple2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs Reaches
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn StackBelow CalleeSavedPreserved
  pers_dup
  sepConj_assoc sepConj_emp emp_sepConj sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_mono pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement)
open VDec.IR (IRReaches AllocaId AllocaBaseOk Val wpOps)
open VDec.Lift (abiCallSpec FrameLayout)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch EpochSecret Error States Message MessagePayload StatesResult V1Recv MlKem spqrPolyApi spqrAuthApi
)
open GeneratedLean.VDec.SpqrStatesRecvDecomp (
  spqrStatesRecvMachCFG spqrStatesRecvHints spqrStatesRecvIR
  spqrStatesRecv_decompiled spqrStatesRecv_all64 spqrStatesRecv_noVen
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn MessageOwn PolyDecoderOwn PolyEncoderOwn
  SortedSetSliceOwn extMaxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvMaxCalleeSN statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
  pack_tagged_statesOwn pack_optEpochSecret_none
  relocatable_unchunkedKeysUnsampledOwn relocatable_chunkedEkRecvCt1SampledOwn
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx StatesWf LogFilterOff statesRecvJtAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SpqrChunkedRecvContracts ct2SampledRecvNextEpochSpec ekRecvCt1SampledRecvCt1AckSpec
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesOwn ChunkedCt2SampledOwn UnchunkedCt2SentOwn UnchunkedKeysUnsampledOwn
  ChunkedEkReceivedCt1SampledOwn UnchunkedCt1SentEkReceivedOwn dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom OptEpochSecretOwn StatesRecvResultOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound ptsToUninit_split2)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase (
  statesRecvCalleeEnv statesRecv_lift_abi
  statesRecvJtAtom_bytes_len statesRecvJtAtom_entry_eq
  statesRecvResultOwn_err_epochOutOfRange
  EpilogueOut epilogueStateBytes epilogueStateBytes_length epilogueOut_to_raw
  MessagePayloadOwn messageOwn_eq_split messageOwn_of_split
  ptsTo_discarded_elim ptsTo_bytes8_eq_u64 ptsTo_join_off ir_reloc_open
  relocatable_chunkedCt2SampledOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecSliceHelpers (
  rustOrd64_eval ptsTo_of_cells448 ptsTo_of_cells448_lo ptsTo_of_cells448_hi
  ptsTo_join_448_split ptsTo_of_cells56 ptsTo_of_cells72_tail
  epilogueStateBytes_take464_of_slice epilogueStateBytes_take64_of_slice
  epilogueStateBytes_take536_of_slice
  relocatable_chunkedCt2Sampled_prefix relocatable_chunkedEkRecvCt1Sampled_prefix
)

/-! ## 1. Private VDec lifting and shared epilogue `blk 163 → 166` -/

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

/-! ## 2. Arm 10: `Ct2Sampled` (`blk 59..64, 71, 72, 115`) -/

set_option maxHeartbeats 1600000 in
theorem arm_ct2Sampled_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (_hwf : StatesWf (.ct2Sampled s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct2Sampled s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.ct2Sampled s))
        (statesRecvSlotsNeed deps contracts (.ct2Sampled s))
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
  dsimp only [StatesOwn, ChunkedCt2SampledOwn, UnchunkedCt2SentOwn]
  ir_sep_rw [messageOwn_eq_split msgPtr dqMsg msg]
  ir_exists tail464; ir_pure_left ⟨_, htail464⟩
  ir_pure_left _; ir_pure_left _; ir_pure_left _
  -- Open `448`-byte prefix (`PolyEncoderOwn + AuthenticatorOwn`) at `selfPtr + 8` via `Relocatable`
  refine VDec.IR.IRReaches.conseq (by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_perm : _ ⊢
    (PolyEncoderOwn m.Block (selfPtr + 8#64) .full s.sending_ct2 ∗
      AuthenticatorOwn m.Block (selfPtr + 8#64 + 0x190#64) .full s.uc.auth) ∗ _) ?_
  refine ir_reloc_open (relocatable_chunkedCt2Sampled_prefix m.Block s)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 448) (by omega))
    fun bs448 H448 hbs448_len h448_rec => ?_
  have hrec_ct2 : ∀ q : BitVec 64, q.toNat + 0x1c8 ≤ 2 ^ 64 →
      (ptsTo q .full bs448 ∗ ptsToU64 (q + 0x1c0#64) .full s.uc.epoch ∗ H448) ⊢
        ChunkedCt2SampledOwn m.Block q .full s := fun q hq => by
    dsimp only [ChunkedCt2SampledOwn, UnchunkedCt2SentOwn]
    refine pure_sepConj_intro_left hq ?_
    have hq1 : (q + 0x190#64).toNat + 0x38 ≤ 2 ^ 64 :=
      add_ofNat_bound (ptr := q) (n1 := 0x190) (n2 := 0x38) (by omega)
    have h448 := h448_rec q (by omega)
    have h1c0 : q + 0x190#64 + 0x30#64 = q + 0x1c0#64 := by
      rw [BitVec.add_assoc]; congr 1
    rw [h1c0]
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hq1 Entails.rfl))
    sep_rw [h448]
    sep_cancel
  have hjt : (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs).symAddr 23 =
      pl.atomAddr statesRecvJtAtom.id := BitVec.add_zero _
  ir_enter; ir_steps
  ir_load16_u32_slice_dq .discarded, (pl.atomAddr statesRecvJtAtom.id), 10, statesRecvJtAtom.bytes,
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [hjt]; congr 1),
    (by rw [statesRecvJtAtom_bytes_len])
  rw [statesRecvJtAtom_entry_eq 10 (by omega)]
  ir_switch (412#64)
  -- `blk 59`: load all `448` B + `s.uc.epoch` from `selfPtr + 8`, compare `msg.epoch` vs `s.uc.epoch`
  have hep_addr : selfPtr + (8#64 + (400#64 + 48#64)) = selfPtr + 8#64 + 448#64 := by
    rw [BitVec.add_assoc]; congr 1
  have hcells_self := ptsTo_of_cells448 (selfPtr + 8#64) bs448 hbs448_len
  ir_enter
  ir_sep_rw [show ptsToU64 (selfPtr + (OfNat.ofNat 8 + (OfNat.ofNat 400 + OfNat.ofNat 48))) .full s.uc.epoch =
      ptsToU64 (selfPtr + 8#64 + 448#64) .full s.uc.epoch by rw [← hep_addr]; rfl,
    ← hcells_self]
  ir_steps
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  rw [rustOrd64_eval msg.epoch s.uc.epoch]
  ir_branch_bv hord_ne
  · -- `msg.epoch ≤ s.uc.epoch`: `blk 71 → 72 → 163` (unchanged `.ct2Sampled s`, `key := none`)
    have hle : msg.epoch.toNat ≤ s.uc.epoch.toNat := by
      by_cases hlt : msg.epoch.toNat < s.uc.epoch.toNat
      · omega
      · by_cases heq : msg.epoch = s.uc.epoch
        · rw [heq]
        · simp [hlt, heq] at hord_ne
    have hrecv : States.recv K (.ct2Sampled s) msg = .ok { key := none, state := .ct2Sampled s } := by
      unfold States.recv; dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.epoch]
      exact ite_eq_right_iff.mpr fun hgt => by simp only [BitVec.lt_def] at hgt; omega
    rw [hrecv]
    ir_enter; ir_steps
    ir_enter; ir_steps
    ir_sep_rw [hcells_self]
    ir_alloca_reclaim selfPtr 928 [8, 448, 8, 464]
    ir_alloca_split (ab 0) [400, 8]
    ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8, 376, 8, 16, 3168]
    ir_materialize_uninit (ab 0 + 400#64) b400 hb400
    ir_materialize_uninit (ab 0 + 432#64) b432 hb432
    ir_materialize_uninit (ab 0 + 448#64) b448 hb448
    ir_materialize_uninit (ab 0 + 480#64) b480 hb480
    ir_materialize_uninit (ab 0 + 496#64) b496 hb496
    ir_materialize_uninit (ab 0 + 880#64) b880 hb880
    ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 400#64) b400 hb400,
               ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
    refine VDec.IR.IRReaches.conseq ?_
      (epilogue_163_raw_ok deps contracts ab hab _ _
        (ptsToUninit selfPtr 928 ∗ H448 ∗
          ptsToU64 msgPtr dqMsg msg.epoch ∗ MessagePayloadOwn msgPtr dqMsg msg.payload ∗
          ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
          m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
        outPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (word64OfBytesLE b400 0)
        (word64OfBytesLE (List.take 8 (List.drop 72 bs448)) 0)
        s.uc.epoch
        (word64OfBytesLE (List.take 8 (List.drop 8 bs448)) 0)
        (word64OfBytesLE b480 0) b432 b448 b496 b880 hout_bnd hb432 hb448 hb496 hb880 ?_)
    · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, BitVec.ofInt_ofNat]
      sep_cancel
    · refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAvail))
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAvail))
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩ Entails.rfl))
      generalize hstBytes_def :
        epilogueStateBytes msgPtr
          (word64OfBytesLE (List.take 8 (List.drop 16 bs448)) 0)
          (BitVec.zeroExtend 64 12#32)
          (word64OfBytesLE (List.take 8 bs448) 0)
          (word64OfBytesLE (List.take 8 (List.drop 24 bs448)) 0)
          (word64OfBytesLE (List.take 8 (List.drop 48 bs448)) 0)
          (word64OfBytesLE (List.take 8 (List.drop 96 bs448)) 0)
          (word64OfBytesLE (List.take 8 (List.drop 120 bs448)) 0)
          (selfPtr + 264#64) (ab 0 + 1160#64)
          (word128OfBytesLE (List.take 16 (List.drop 32 bs448)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 56 bs448)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 80 bs448)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 104 bs448)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 128 bs448)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 144 bs448)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 160 bs448)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 176 bs448)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 192 bs448)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 208 bs448)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 224 bs448)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 240 bs448)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 256 bs448)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 272 bs448)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 288 bs448)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 304 bs448)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 320 bs448)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 336 bs448)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 352 bs448)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 368 bs448)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 384 bs448)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 400 bs448)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 416 bs448)) 0)
          (word128OfBytesLE (List.drop 432 bs448) 0)
          (word64OfBytesLE b400 0)
          (word64OfBytesLE (List.take 8 (List.drop 72 bs448)) 0)
          s.uc.epoch
          (word64OfBytesLE (List.take 8 (List.drop 8 bs448)) 0)
          (word64OfBytesLE b480 0) b448 b496 b880 = stBytes
      have hstBytes_len : stBytes.length = 928 := by
        rw [← hstBytes_def]
        exact epilogueStateBytes_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb448 hb496 hb880
      have hstBytes_pref : stBytes.take 464 = leBytes64 12#64 ++ (bs448 ++ leBytes64 s.uc.epoch) := by
        rw [← hstBytes_def]
        simpa only [BitVec.reduceZeroExtend] using
          epilogueStateBytes_take464_of_slice msgPtr 12#64 s.uc.epoch (selfPtr + 264#64) (ab 0 + 1160#64)
            (word64OfBytesLE b400 0) (word64OfBytesLE b480 0) bs448 b448 b496 b880 hbs448_len
      have hstate : (ptsTo outPtr .full stBytes ∗ H448) ⊢ StatesOwn m.Block outPtr .full (.ct2Sampled s) := by
        refine pack_tagged_statesOwn m.Block outPtr 12#64 456 (.ct2Sampled s) stBytes
          (bs448 ++ leBytes64 s.uc.epoch) H448 hstBytes_len (by omega)
          (by simp [hbs448_len]) hstBytes_pref ?_
        dsimp only [StatesOwn]
        refine Entails.trans ?_ (sepExists_intro _ (List.drop (8 + 456) stBytes))
        refine pure_sepConj_intro_left ⟨by omega, by simp [hstBytes_len]⟩ ?_
        have h464 : BitVec.ofNat 64 (8 + 456) = 464#64 := by decide
        have hsplit : ptsTo (outPtr + 8#64) .full (bs448 ++ leBytes64 s.uc.epoch) =
            (ptsTo (outPtr + 8#64) .full bs448 ∗ ptsToU64 (outPtr + 8#64 + 0x1c0#64) .full s.uc.epoch) := by
          rw [ptsTo_append (by simp [hbs448_len]), hbs448_len]; rfl
        rw [h464, hsplit]
        have hct2_p := hrec_ct2 (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 0x1c8) (by omega))
        sep_rw [hct2_p]
        sep_cancel
      have hopt : ∀ w20 : BitVec 64,
          ptsTo (outPtr + 0x3a0#64) .full (leBytes64 18446744073709551615#64 ++ (leBytes64 w20 ++ b432)) ⊢
            OptEpochSecretOwn m.Block (outPtr + 0x3a0#64) .full none := fun w20 =>
        pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64) w20 b432
          (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
      dsimp only [StatesRecvResultOwn]
      sep_rw [hstate, hopt (ab 0 + 1160#64), messageOwn_of_split msgPtr dqMsg msg hmsg_bnd,
        ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
      sep_cancel
  · -- `s.uc.epoch < msg.epoch`: `blk 60 → 61 → {115 (err) | 62 → 64 → 70 → 163 (next epoch)}`
    have hgt : s.uc.epoch.toNat < msg.epoch.toNat := by
      by_cases hlt : msg.epoch.toNat < s.uc.epoch.toNat
      · simp [hlt] at hord_ne
      · by_cases heq : msg.epoch = s.uc.epoch
        · rw [heq] at hord_ne; simp at hord_ne
        · have : msg.epoch.toNat ≠ s.uc.epoch.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
          omega
    -- `blk 60`: check `s.uc.epoch + 1 == 0` (impossible since `s.uc.epoch < msg.epoch`)
    ir_enter; ir_steps
    ir_branch_bv hovf
    · exfalso
      have hsum : (s.uc.epoch + 1#64).toNat = s.uc.epoch.toNat + 1 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      have h0 : (s.uc.epoch + 1#64).toNat = 0 := by rw [beq_iff_eq.mp hovf]; rfl
      omega
    -- `blk 61`: check `msg.epoch ≠ s.uc.epoch + 1`
    ir_enter; ir_steps
    ir_branch_bv hne_next
    · -- `msg.epoch ≠ s.uc.epoch + 1`: `blk 115` → write `.epochOutOfRange` + `tailCall 6` (drop `ChunkedCt2SampledOwn`)
      have hneq : msg.epoch ≠ s.uc.epoch + 1#64 := bne_iff_ne.mp hne_next
      have hrecv : States.recv K (.ct2Sampled s) msg = .error (.err (.epochOutOfRange msg.epoch)) := by
        unfold States.recv; dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.epoch]
        have hgt_bv : s.uc.epoch < msg.epoch := BitVec.lt_def.mpr hgt
        simp [hgt_bv, hneq]
      rw [hrecv]
      ir_enter
      ir_alloca_split outPtr [8, 1, 7, 8, 8, 928]
      ir_materialize_uninit (outPtr + 9#64) pad7 hpad7
      ir_materialize_uninit (outPtr + 24#64) pad8 hpad8
      ir_materialize_uninit (outPtr + 32#64) tail928 htail928
      ir_alloca_reclaim (ab 0) 4064 [408, 8, 8, 8, 3632]
      ir_alloca_reclaim selfPtr 8 [8]
      ir_alloca_reclaim (selfPtr + 464#64) 464 [464]
      ir_sep_rw [hcells_self]
      ir_sep_apply (hrec_ct2 (selfPtr + 8#64) (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 0x1c8) (by omega)))
      ir_steps
      have herr_pack := statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
        pad7 pad8 tail928 hout_bnd hpad7 hpad8 htail928
      have h4 : BitVec.truncate 8 4#32 = 4#8 := by decide
      ir_call (abiCallSpec 1 0
        (dropGlueSpec m.Heap (selfPtr + 8#64) 0x1c8
          (ChunkedCt2SampledOwn m.Block (selfPtr + 8#64) .full s)
          physAvail slotsAvail deps.dropCt2SampledSN))
      rotate_left 1
      · exact ⟨selfPtr + 8#64, s, physAvail, slotsAvail, rfl⟩
      intro rv
      dsimp only [VDec.Lift.abiCallPost, dropGlueSpec]
      cases rv with
      | nil =>
        change ((∃ₛ physAfter, ⌜physAvail ≤ physAfter⌝ ∗ ptsToUninit (selfPtr + 8#64) 0x1c8 ∗ m.Heap physAfter slotsAvail) ∗ _) ⊢ _
        rw [AtomSep.sepExists_sepConj_left]
        refine sepExists_elim fun physAfter => ?_
        refine Entails.trans (by sep_perm : _ ⊢ ⌜physAvail ≤ physAfter⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun hpa => ?_
        refine Entails.trans ?_ (sepExists_intro _ physAfter)
        refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
        refine Entails.trans ?_ (pure_sepConj_intro_left ⟨Nat.le_trans (Nat.sub_le _ _) hpa, Nat.sub_le _ _⟩ Entails.rfl)
        have hself_reclaim :
            (ptsToUninit selfPtr 8 ∗ ptsToUninit (selfPtr + 8#64) 0x1c8 ∗ ptsToUninit (selfPtr + 464#64) 464) ⊢
              ptsToUninit selfPtr 928 := by
          have h1 := ptsToUninit_add (addr := selfPtr + 8#64) (m := 456) (n := 464) (by decide)
          have h2 := ptsToUninit_add (addr := selfPtr) (m := 8) (n := 920) (by decide)
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1
          rw [← h1, ← h2]
          exact Entails.rfl
        simp only [BitVec.ofNat_eq_ofNat, h4]
        dsimp only [vecNoneNicheWord] at herr_pack
        sep_rw [hself_reclaim, herr_pack, messageOwn_of_split msgPtr dqMsg msg hmsg_bnd,
          ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
        sep_cancel
      | cons _ _ =>
        change (⌜False⌝ ∗ _) ⊢ _
        exact pure_sepConj_elim_left False.elim
    · -- `msg.epoch = s.uc.epoch + 1`: `blk 62 → 64 → 70 → 163` (`sym 19` = `ct2SampledRecvNextEpochAtom`)
      have heq_next : msg.epoch = s.uc.epoch + 1#64 := by
        simpa [bne_iff_ne] using hne_next
      have hgt_bv : msg.epoch > s.uc.epoch := BitVec.lt_def.mpr hgt
      have hbeq_next : (msg.epoch == s.uc.epoch + 1#64) = true := beq_iff_eq.mpr heq_next
      cases hne_res : s.recv_next_epoch msg.epoch with
      | error e =>
        exfalso
        unfold States.recv at hnp
        dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.epoch] at hnp
        simp only [hgt_bv, hbeq_next, ↓reduceIte, hne_res,
          CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
          CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic] at hnp
        exact Bool.noConfusion hnp
      | ok res =>
        have hrecv : States.recv K (.ct2Sampled s) msg = .ok { key := none, state := .keysUnsampled res } := by
          unfold States.recv; dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.epoch]
          simp only [hgt_bv, hbeq_next, ↓reduceIte, hne_res,
            CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic]
          rfl
        rw [hrecv]
        -- `blk 62`: check `LogFilterOff` (`logVal ≤ 1 ≤ 2`, prune `blk 63`)
        have _hlog_sym : (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs).symAddr 24 =
            pl.symAddr extMaxLogLevelFilterSym := rfl
        unfold LogFilterOff
        ir_pure_left hlog_le
        ir_enter
        ir_steps
        refine ⟨fun _ => ?_, fun h => absurd
          (by simp [BitVec.le_def]; omega : Arm64.ConditionHolds .LS (AtomSep.subPState logVal 2#64) = true)
          (by rw [h]; decide)⟩
        -- `blk 64`: store 456 B `ChunkedCt2SampledOwn` at `ab 0 + 1776`, call `sym 19`
        ir_enter
        ir_alloca_split (ab 0 + 432#64) [464, 56, 824, 456, 1832]
        ir_steps
        -- Rejoin `448` B cells at `ab 0 + 1776` + `s.uc.epoch` at `ab 0 + 2224` into `ChunkedCt2SampledOwn`
        have hcells_lo := ptsTo_of_cells448_lo (ab 0 + 1776#64) bs448 hbs448_len
        have hcells_hi := ptsTo_of_cells448_hi (ab 0 + 1776#64) bs448 hbs448_len
        have hcells_jn := ptsTo_join_448_split (ab 0 + 1776#64) bs448 hbs448_len
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcells_lo hcells_hi hcells_jn
        have hself_lo := ptsTo_of_cells448_lo (selfPtr + 8#64) bs448 hbs448_len
        have hself_hi := ptsTo_of_cells448_hi (selfPtr + 8#64) bs448 hbs448_len
        have hself_jn := ptsTo_join_448_split (selfPtr + 8#64) bs448 hbs448_len
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hself_lo hself_hi hself_jn
        simp only [BitVec.ofInt_ofNat, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd]
        refine VDec.IR.wpOps.conseq (by
          sep_rw [Entails.of_eq hcells_lo, Entails.of_eq hcells_hi, Entails.of_eq hcells_jn,
                  Entails.of_eq hself_lo, Entails.of_eq hself_hi, Entails.of_eq hself_jn]
          exact Entails.rfl) ?_
        ir_sep_apply (hrec_ct2 (ab 0 + 1776#64) (add_ofNat_bound (ptr := ab 0) (n1 := 1776) (n2 := 0x1c8) (by omega)))
        ir_call (abiCallSpec 3 0
          (ct2SampledRecvNextEpochSpec F m.Heap m.Block (ab 0 + 896#64) (ab 0 + 1776#64) s msg.epoch res
            physAvail slotsAvail contracts.ct2NextSN))
        rotate_left 1
        · exact ⟨ab 0 + 896#64, ab 0 + 1776#64, s, msg.epoch, res, physAvail, slotsAvail, rfl⟩
        · refine ⟨rfl, rfl, rfl, hne_res, ?_,
            add_ofNat_bound (ptr := ab 0) (n1 := 896) (n2 := 0x38) (by omega), ?_,
            add_ofNat_bound (ptr := ab 0) (n1 := 1776) (n2 := 0x1c8) (by omega)⟩
          · rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
          · rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
        ir_exists physAfter
        ir_pure_left hpa
        -- Open `UnchunkedKeysUnsampledOwn` at `ab 0 + 896` into flat `56` B `bs56`
        ir_sep_apply (relocatable_unchunkedKeysUnsampledOwn m.Block res.uc (ab 0 + 896#64)
          (add_ofNat_bound (ptr := ab 0) (n1 := 896) (n2 := 56) (by omega)))
        ir_exists bs56
        ir_exists H56
        ir_pure_left ⟨hbs56_len, h56_rec⟩
        have hcells56 := ptsTo_of_cells56 (ab 0 + 896#64) bs56 hbs56_len
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcells56
        ir_undefs
        ir_sep_rw [← hcells56]
        ir_steps
        simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
        ir_undefs
        -- `blk 70 → 163`
        ir_enter; ir_steps
        dsimp only [VDec.IR.envGetList, VDec.IR.envGet]
        refine VDec.IR.IRReaches.conseq (by
          simp only [BitVec.ofNat_eq_ofNat]
          sep_rw [Entails.of_eq hcells56]; exact Entails.rfl) ?_
        ir_alloca_reclaim selfPtr 928 [8, 448, 8, 464]
        ir_alloca_reclaim (ab 0 + 896#64) 3168 [56, 824, 456, 1832]
        ir_alloca_split (ab 0) [400, 8]
        ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8, 376, 8, 16]
        ir_materialize_uninit (ab 0 + 400#64) b400 hb400
        ir_materialize_uninit (ab 0 + 432#64) b432 hb432
        ir_materialize_uninit (ab 0 + 448#64) b448 hb448
        ir_materialize_uninit (ab 0 + 480#64) b480 hb480
        ir_materialize_uninit (ab 0 + 496#64) b496 hb496
        ir_materialize_uninit (ab 0 + 880#64) b880 hb880
        ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 400#64) b400 hb400,
                   ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
        refine VDec.IR.IRReaches.conseq ?_
          (epilogue_163_raw_ok deps contracts ab hab _ _
            (ptsToUninit selfPtr 928 ∗ H56 ∗
              ptsToU64 msgPtr dqMsg msg.epoch ∗ MessagePayloadOwn msgPtr dqMsg msg.payload ∗
              ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
              m.Heap physAfter slotsAvail ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal)
            outPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            (word64OfBytesLE b400 0) (word64OfBytesLE (List.take 8 (List.drop 72 bs448)) 0) s.uc.epoch
            (word64OfBytesLE (List.take 8 (List.drop 8 bs56)) 0)
            (word64OfBytesLE b480 0) b432 b448 b496 b880 hout_bnd hb432 hb448 hb496 hb880 ?_)
        · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
          sep_cancel
        · refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAfter))
          refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAvail))
          refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨Nat.le_trans (Nat.sub_le _ _) hpa, Nat.sub_le _ _⟩ Entails.rfl))
          have hstate : ∀ (p1 p5 p6 p7 p8 : BitVec 64)
              (q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 : BitVec 128)
              (p37 p38 p39 : BitVec 64),
              (ptsTo outPtr .full
                (epilogueStateBytes p1
                  (word64OfBytesLE (List.take 8 (List.drop 16 bs56)) 0)
                  (BitVec.zeroExtend 64 2#32)
                  (word64OfBytesLE (List.take 8 bs56) 0)
                  (word64OfBytesLE (List.take 8 (List.drop 24 bs56)) 0)
                  (word64OfBytesLE (List.drop 48 bs56) 0)
                  p5 p6 p7 p8
                  (word128OfBytesLE (List.take 16 (List.drop 32 bs56)) 0)
                  q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23
                  p37 p38 p39
                  (word64OfBytesLE (List.take 8 (List.drop 8 bs56)) 0)
                  (word64OfBytesLE b480 0) b448 b496 b880) ∗ H56) ⊢
              StatesOwn m.Block outPtr .full (.keysUnsampled res) := by
            intro p1 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 p37 p38 p39
            set stBytes := epilogueStateBytes p1
              (word64OfBytesLE (List.take 8 (List.drop 16 bs56)) 0)
              (BitVec.zeroExtend 64 2#32)
              (word64OfBytesLE (List.take 8 bs56) 0)
              (word64OfBytesLE (List.take 8 (List.drop 24 bs56)) 0)
              (word64OfBytesLE (List.drop 48 bs56) 0)
              p5 p6 p7 p8
              (word128OfBytesLE (List.take 16 (List.drop 32 bs56)) 0)
              q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23
              p37 p38 p39
              (word64OfBytesLE (List.take 8 (List.drop 8 bs56)) 0)
              (word64OfBytesLE b480 0) b448 b496 b880
            have hst_len : stBytes.length = 928 :=
              epilogueStateBytes_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb448 hb496 hb880
            have hst_pref : stBytes.take 64 = leBytes64 2#64 ++ bs56 := by
              dsimp only [stBytes]
              simpa only [BitVec.reduceZeroExtend] using
                epilogueStateBytes_take64_of_slice p1 2#64 p5 p6 p7 p8
                  q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23
                  p37 p38 p39 (word64OfBytesLE b480 0) bs56 b448 b496 b880 hbs56_len
            refine pack_tagged_statesOwn m.Block outPtr 2#64 56 (.keysUnsampled res) stBytes bs56 H56
              hst_len (by omega) hbs56_len hst_pref ?_
            dsimp only [StatesOwn]
            refine Entails.trans ?_ (sepExists_intro _ (List.drop (8 + 56) stBytes))
            refine pure_sepConj_intro_left ⟨by omega, by simp [hst_len]⟩ ?_
            have h64 : BitVec.ofNat 64 (8 + 56) = 64#64 := by decide
            rw [h64]
            have h56_p := h56_rec (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 56) (by omega))
            sep_rw [h56_p]
            sep_cancel
          have hopt := pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64) (ab 0 + 1160#64) b432
            (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
          dsimp only [StatesRecvResultOwn]
          refine Entails.trans (sepConj_mono_right _ (by sep_perm :
              (ptsTo (outPtr + 0x3a0#64) .full (leBytes64 18446744073709551615#64 ++ (leBytes64 (ab 0 + 1160#64) ++ b432)) ∗
                ptsToUninit (ab 0) 4064 ∗ ptsToUninit selfPtr 928 ∗ H56 ∗
                ptsToU64 msgPtr dqMsg msg.epoch ∗ MessagePayloadOwn msgPtr dqMsg msg.payload ∗
                ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                m.Heap physAfter slotsAvail ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal) ⊢
              (H56 ∗ ptsTo (outPtr + 0x3a0#64) .full (leBytes64 18446744073709551615#64 ++ (leBytes64 (ab 0 + 1160#64) ++ b432)) ∗
                ptsToUninit selfPtr 928 ∗
                ptsToU64 msgPtr dqMsg msg.epoch ∗ MessagePayloadOwn msgPtr dqMsg msg.payload ∗
                ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                m.Heap physAfter slotsAvail ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
                ptsToUninit (ab 0) 4064))) ?_
          rw [← sepConj_assoc]
          refine Entails.trans (sepConj_mono_left _ (hstate _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) ?_
          sep_rw [hopt, messageOwn_of_split msgPtr dqMsg msg hmsg_bnd,
            ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
          sep_cancel

/-! ## 3. Arm 8 (`EkReceivedCt1Sampled`): `arm_ekReceivedCt1Sampled_ok` & `arm_ekReceivedCt1Sampled_ct1Ack_reaches` -/

/-- `MessageOwn` specialized to `.ct1Ack b` with its single-byte payload exposed at `+0x09`
(`1#8` for `true`, `0#8` for `false`, `38` B trailing padding at `+0x0a..+0x30`). -/
@[expose] def SplitCt1AckMsgOwn (msgPtr : BitVec 64) (dqMsg : Dfrac)
    (ep : Epoch) (b : Bool) (tail38 : List (BitVec 8)) : SepProp :=
  ⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗
  ptsToU64 msgPtr dqMsg ep ∗
  (⌜tail38.length = 38⌝ ∗
    ptsToU8 (msgPtr + 8#64) dqMsg 4#8 ∗
    ptsToU8 (msgPtr + 9#64) dqMsg (if b then 1#8 else 0#8) ∗
    ptsTo (msgPtr + 0x0a#64) dqMsg tail38)

/-- Shared postcondition body for `States::recv` with an arbitrary `msgFull` predicate. -/
@[expose] def RecvPostOut {F : ShaCompress}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr : BitVec 64)
    (res : StatesResult (V1Recv spqrPolyApi (spqrAuthApi F)))
    (msgFull extraPost : SepProp)
    (physAvail slotsAvail physNeed slotsNeed : Nat) : SepProp :=
  ∃ₛ physAfter slotsAfter : Nat,
    ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
    StatesRecvResultOwn (F := F) block outPtr .full res ∗
    ptsToUninit selfPtr 0x3a0 ∗
    msgFull ∗
    heap physAfter slotsAfter ∗
    extraPost

private theorem ekRecv_ptsTo_520_cells (base : BitVec 64) (bs520 : List (BitVec 8))
    (h520 : bs520.length = 520) :
    (ptsTo base .full (bs520.take 448) ∗ ptsTo (base + 448#64) .full (bs520.drop 448)) =
      ptsTo base .full bs520 := by
  have hlen448 : (bs520.take 448).length = 448 := by simp [h520]
  have hlen72 : (bs520.drop 448).length = 72 := by simp [h520]
  have h := ptsTo_join_off base (o1 := 0#64) (o2 := 448#64)
    (bs1 := bs520.take 448) (bs2 := bs520.drop 448) (by simp [hlen448]) (by simp [hlen448, hlen72])
  simp only [BitVec.add_zero, List.take_append_drop] at h
  exact h

set_option maxHeartbeats 800000 in
private theorem arm_ekReceivedCt1Sampled_core {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (msgPay : SepProp)
    (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (hpay_split :
      msg.epoch = s.uc.epoch →
        ((∃ c, msg.payload = .ekCt1Ack c) ∧
          msgPay ⊢ ∃ₛ R : SepProp,
            ⌜ptsToU8 (msgPtr + 8#64) dqMsg 3#8 ∗ R ⊢ msgPay⌝ ∗
            ptsToU8 (msgPtr + 8#64) dqMsg 3#8 ∗ R) ∨
        ((match msg.payload with | .ct1Ack true => true | .ekCt1Ack _ => true | _ => false) = false ∧
          ∃ tag : BitVec 8, tag ≠ 3#8 ∧ tag ≠ 4#8 ∧
            msgPay ⊢ ∃ₛ R : SepProp,
              ⌜ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ R ⊢ msgPay⌝ ∗
              ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ R) ∨
        (∃ b : Bool, msg.payload = .ct1Ack b ∧
          msgPay ⊢ ∃ₛ R : SepProp,
            ⌜ptsToU8 (msgPtr + 8#64) dqMsg 4#8 ∗ ptsToU8 (msgPtr + 9#64) dqMsg (if b then 1#8 else 0#8) ∗ R ⊢ msgPay⌝ ∗
            ptsToU8 (msgPtr + 8#64) dqMsg 4#8 ∗ ptsToU8 (msgPtr + 9#64) dqMsg (if b then 1#8 else 0#8) ∗ R)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      { stackNeed := statesRecvStackNeed deps contracts
        pre := fun rb =>
          ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = msgPtr ∧
            outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x3c0 ≤ 2 ^ 64 ∧
            selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧
            msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
            !(States.recv K (.ekReceivedCt1Sampled s) msg).isPanic ∧
            statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s) ≤ physAvail ∧
            statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s) ≤ slotsAvail⌝ ∗
          ptsToUninit outPtr 0x3c0 ∗
          StatesOwn m.Block selfPtr .full (.ekReceivedCt1Sampled s) ∗
          (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay) ∗
          m.Heap physAvail slotsAvail ∗
          LogFilterOff pl dqLog logVal
        post := fun _ _ =>
          RecvPostOut m.Heap m.Block outPtr selfPtr
            (States.recv K (.ekReceivedCt1Sampled s) msg)
            (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay)
            (LogFilterOff pl dqLog logVal)
            physAvail slotsAvail
            (statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s))
            (statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s)) } := by
  refine statesRecv_lift_spec deps contracts hctx hpl _ rfl (fun _ => rfl) (fun _ _ => rfl) ?_
  intro ab x0 x1 x2 v2 v3 hab
  dsimp only
  ir_pure_left ⟨hx0, hx1, hx2, hout_nn, hout_al, hout_bnd, hself_nn, hself_al, hself_bnd,
    hmsg_nn, hmsg_al, hmsg_bnd, hnp, hphys, hslots⟩
  subst x0 x1 x2
  have ⟨hab_nn, hab_al, hab_va⟩ := hab 0 4064 rfl
  have hab_bnd : (ab 0).toNat + 4064 ≤ 2 ^ 64 := by
    have : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega
  -- Unpack `StatesOwn (.ekReceivedCt1Sampled s)` and split `520` B prefix + `epoch`
  dsimp only [StatesOwn, ChunkedEkReceivedCt1SampledOwn, UnchunkedCt1SentEkReceivedOwn]
  ir_exists tail392
  ir_pure_left ⟨_, htail392⟩
  ir_pure_left _
  ir_pure_left _
  ir_pure_left _
  -- Open `520` B prefix of `ChunkedEkReceivedCt1SampledOwn` via `Relocatable 520`
  have hopen520 := relocatable_chunkedEkRecvCt1Sampled_prefix m.Block s (selfPtr + 8#64)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 520) (by omega))
  dsimp only at hopen520
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopen520
  refine VDec.IR.IRReaches.conseq (by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl) ?_
  ir_sep_apply hopen520
  ir_exists bs520
  ir_exists H520
  ir_pure_left ⟨hbs520_len, h520_rec⟩
  have hrec_ek : ∀ q : BitVec 64, q.toNat + 528 ≤ 2 ^ 64 →
      (ptsTo q .full bs520 ∗ ptsToU64 (q + 520#64) .full s.uc.epoch ∗ H520) ⊢
        ChunkedEkReceivedCt1SampledOwn m.Block q .full s := by
    intro q hq
    dsimp only [ChunkedEkReceivedCt1SampledOwn, UnchunkedCt1SentEkReceivedOwn]
    refine pure_sepConj_intro_left hq ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left
      (add_ofNat_bound (ptr := q) (n1 := 0x190) (n2 := 0x80) (by omega)) Entails.rfl))
    have h520p := h520_rec q (by omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h520p ⊢
    sep_rw [h520p]
    sep_perm
  have hjt : (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs).symAddr 23 =
      pl.atomAddr statesRecvJtAtom.id := BitVec.add_zero _
  -- Entry `blk 0`: tag = 10 → jump table entry 8 = 567 → `blk 65`
  ir_enter; ir_steps
  ir_load16_u32_slice_dq .discarded, (pl.atomAddr statesRecvJtAtom.id), 8, statesRecvJtAtom.bytes,
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [hjt]; congr 1),
    (by rw [statesRecvJtAtom_bytes_len]; omega)
  rw [statesRecvJtAtom_entry_eq 8 (by omega)]
  ir_switch (567#64)
  -- `blk 65`: split `bs520` into `448` B cells + `72` B tail cells
  have h520_split := ekRecv_ptsTo_520_cells (selfPtr + 8#64) bs520 hbs520_len
  have hbs448_len : (bs520.take 448).length = 448 := by simp [hbs520_len]
  have hcells448 := ptsTo_of_cells448 (selfPtr + 8#64) (bs520.take 448) hbs448_len
  have hcells72 := ptsTo_of_cells72_tail (selfPtr + 8#64) bs520 hbs520_len
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcells448 hcells72
  have hslice_eq : ∀ k n, k + n ≤ 448 →
      List.take n (List.drop k (bs520.take 448)) = List.take n (List.drop k bs520) := by
    intro k n hkn
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have h432_eq : List.drop 432 (bs520.take 448) = List.take 16 (List.drop 432 bs520) := by
    rw [List.drop_take]
  have hself_lo := ptsTo_of_cells448_lo (selfPtr + 8#64) (bs520.take 448) hbs448_len
  have hself_hi := ptsTo_of_cells448_hi (selfPtr + 8#64) (bs520.take 448) hbs448_len
  have hself_jn := ptsTo_join_448_split (selfPtr + 8#64) (bs520.take 448) hbs448_len
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hself_lo hself_hi hself_jn
  ir_enter
  ir_sep_rw [← h520_split, ← hcells448, ← hcells72]
  ir_steps
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  -- Evaluate `Ord::cmp(msg.epoch, s.uc.epoch)` (`and32 (rustOrd64) 0xff`)
  rw [rustOrd64_eval msg.epoch s.uc.epoch]
  -- Prepare `blk 112` (ignore path: keeps `.ekReceivedCt1Sampled s`) as a local helper
  have h_ignore_112 :
      States.recv K (.ekReceivedCt1Sampled s) msg = .ok { key := none, state := .ekReceivedCt1Sampled s } →
      IRReaches spqrStatesRecvIR
        (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
        (fun _ =>
          RecvPostOut m.Heap m.Block outPtr selfPtr
            (States.recv K (.ekReceivedCt1Sampled s) msg)
            (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay)
            (LogFilterOff pl dqLog logVal)
            physAvail slotsAvail
            (statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s))
            (statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s)) ∗
          ptsToUninit (ab 0) 4064 ∗ emp)
        112
        [.i64 selfPtr,
         .i64 (word64OfBytesLE (List.take 8 (List.drop 472 bs520)) 0),
         .i64 outPtr,
         .i64 (word64OfBytesLE (List.take 8 (List.drop 496 bs520)) 0),
         .i64 (word64OfBytesLE (List.take 8 (List.drop 16 (bs520.take 448))) 0),
         .i64 (word64OfBytesLE (List.take 8 (bs520.take 448)) 0),
         .i64 (word64OfBytesLE (List.take 8 (List.drop 24 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 32 (bs520.take 448))) 0),
         .i64 (word64OfBytesLE (List.take 8 (List.drop 48 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 56 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 80 (bs520.take 448))) 0),
         .i64 (word64OfBytesLE (List.take 8 (List.drop 96 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 104 (bs520.take 448))) 0),
         .i64 (word64OfBytesLE (List.take 8 (List.drop 120 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 128 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 144 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 160 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 176 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 192 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 208 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 224 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 240 (bs520.take 448))) 0),
         .i64 (outPtr + 264#64),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 256 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 272 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 288 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 304 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 320 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 336 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 352 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 368 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 384 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 400 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 416 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.drop 432 (bs520.take 448)) 0),
         .i64 (word64OfBytesLE (List.take 8 (List.drop 464 bs520)) 0)]
        (ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE (List.take 8 (List.drop 456 bs520)) 0) ∗
         ptsToU64 (ab 0 + 408#64) .full (word64OfBytesLE (List.take 8 (List.drop 72 (bs520.take 448))) 0) ∗
         ptsToU64 (ab 0 + 416#64) .full (word64OfBytesLE (List.take 8 (List.drop 448 bs520)) 0) ∗
         ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE (List.take 8 (List.drop 8 (bs520.take 448))) 0) ∗
         ptsTo (ab 0 + 2672#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 480 bs520)) 0)) ∗
         ptsTo (ab 0 + 3776#64) .full (leBytes128 (word128OfBytesLE (List.drop 504 bs520) 0)) ∗
         ptsToUninit (ab 0) 400 ∗ ptsToUninit (ab 0 + 432#64) 2240 ∗
         ptsToUninit (ab 0 + 2688#64) 1088 ∗ ptsToUninit (ab 0 + 3792#64) 272 ∗
         ptsToUninit outPtr 960 ∗
         ptsToU64 selfPtr .full 10#64 ∗
         ptsTo (selfPtr + 8#64) .full bs520 ∗
         ptsToU64 (selfPtr + 8#64 + 520#64) .full s.uc.epoch ∗
         ptsTo (selfPtr + 536#64) .full tail392 ∗
         H520 ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay ∗
         ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
         m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗ emp)
        (tailPost := fun _ =>
          RecvPostOut m.Heap m.Block outPtr selfPtr
            (States.recv K (.ekReceivedCt1Sampled s) msg)
            (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay)
            (LogFilterOff pl dqLog logVal)
            physAvail slotsAvail
            (statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s))
            (statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s))) := by
    intro hrecv_eq
    ir_enter
    ir_sep_rw [← h520_split, ← hcells72]
    ir_steps
    simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
    refine VDec.IR.IRReaches.conseq (by
      simp only [BitVec.add_assoc, BitVec.ofInt_ofNat]
      sep_rw [Entails.of_eq hcells72, Entails.of_eq h520_split]
      exact Entails.rfl) ?_
    ir_alloca_reclaim selfPtr 928 [8, 520, 8, 392]
    ir_alloca_reclaim (ab 0 + 896#64) 3168 [1776, 16, 1088, 16, 272]
    ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8]
    ir_alloca_split (ab 0 + 520#64) [352, 8]
    ir_materialize_uninit (ab 0 + 432#64) b432 hb432
    ir_materialize_uninit (ab 0 + 448#64) b448 hb448
    ir_materialize_uninit (ab 0 + 480#64) b480 hb480
    ir_materialize_uninit (ab 0 + 520#64) b520 hb520
    ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
    have hb496_eq :
        (ptsTo (ab 0 + 496#64) .full (leBytes128 (word128OfBytesLE (List.drop 504 bs520) 0)) ∗
         ptsToU64 (ab 0 + 512#64) .full s.uc.epoch ∗
         ptsTo (ab 0 + 520#64) .full b520) =
        ptsTo (ab 0 + 496#64) .full (leBytes128 (word128OfBytesLE (List.drop 504 bs520) 0) ++
          (leBytes64 s.uc.epoch ++ b520)) := by
      have h1 := ptsTo_join_off (ab 0) (o1 := 512#64) (o2 := 520#64)
        (bs1 := leBytes64 s.uc.epoch) (bs2 := b520) (by simp) (by simp [hb520])
      have h2 := ptsTo_join_off (ab 0) (o1 := 496#64) (o2 := 512#64)
        (bs1 := leBytes128 (word128OfBytesLE (List.drop 504 bs520) 0))
        (bs2 := leBytes64 s.uc.epoch ++ b520) (by simp) (by simp [hb520])
      rw [← h2, ← h1]; rfl
    have hb496_len : (leBytes128 (word128OfBytesLE (List.drop 504 bs520) 0) ++
        (leBytes64 s.uc.epoch ++ b520)).length = 376 := by simp [hb520]
    refine VDec.IR.IRReaches.conseq ?_
      (epilogue_163_raw_ok deps contracts ab hab _ _
        (ptsToUninit selfPtr 928 ∗ H520 ∗
          ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay ∗
          ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
          m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
        outPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (word64OfBytesLE (List.take 8 (List.drop 456 bs520)) 0)
        (word64OfBytesLE (List.take 8 (List.drop 72 (bs520.take 448))) 0)
        (word64OfBytesLE (List.take 8 (List.drop 448 bs520)) 0)
        (word64OfBytesLE (List.take 8 (List.drop 8 (bs520.take 448))) 0)
        (word64OfBytesLE b480 0) b432 b448
        (leBytes128 (word128OfBytesLE (List.drop 504 bs520) 0) ++ (leBytes64 s.uc.epoch ++ b520))
        (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 480 bs520)) 0))
        hout_bnd hb432 hb448 hb496_len (by simp) ?_)
    · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
      sep_rw [Entails.of_eq hb496_eq]
      sep_cancel
    · rw [hrecv_eq]
      refine Entails.trans ?_ (bupd_intro _)
      dsimp only [RecvPostOut]
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAvail))
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAvail))
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩ Entails.rfl))
      have hstate :
          (ptsTo outPtr .full
            (epilogueStateBytes
              (word64OfBytesLE (List.take 8 (List.drop 496 bs520)) 0)
              (word64OfBytesLE (List.take 8 (List.drop 16 (bs520.take 448))) 0)
              (BitVec.zeroExtend 64 10#32)
              (word64OfBytesLE (List.take 8 (bs520.take 448)) 0)
              (word64OfBytesLE (List.take 8 (List.drop 24 (bs520.take 448))) 0)
              (word64OfBytesLE (List.take 8 (List.drop 48 (bs520.take 448))) 0)
              (word64OfBytesLE (List.take 8 (List.drop 96 (bs520.take 448))) 0)
              (word64OfBytesLE (List.take 8 (List.drop 120 (bs520.take 448))) 0)
              (word64OfBytesLE (List.take 8 (List.drop 464 bs520)) 0)
              (word64OfBytesLE (List.take 8 (List.drop 472 bs520)) 0)
              (word128OfBytesLE (List.take 16 (List.drop 32 (bs520.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 56 (bs520.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 80 (bs520.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 104 (bs520.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 128 (bs520.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 144 (bs520.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 160 (bs520.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 176 (bs520.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 192 (bs520.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 208 (bs520.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 224 (bs520.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 240 (bs520.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 256 (bs520.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 272 (bs520.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 288 (bs520.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 304 (bs520.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 320 (bs520.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 336 (bs520.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 352 (bs520.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 368 (bs520.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 384 (bs520.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 400 (bs520.take 448))) 0)
              (word128OfBytesLE (List.take 16 (List.drop 416 (bs520.take 448))) 0)
              (word128OfBytesLE (List.drop 432 (bs520.take 448)) 0)
              (word64OfBytesLE (List.take 8 (List.drop 456 bs520)) 0)
              (word64OfBytesLE (List.take 8 (List.drop 72 (bs520.take 448))) 0)
              (word64OfBytesLE (List.take 8 (List.drop 448 bs520)) 0)
              (word64OfBytesLE (List.take 8 (List.drop 8 (bs520.take 448))) 0)
              (word64OfBytesLE b480 0) b448
              (leBytes128 (word128OfBytesLE (List.drop 504 bs520) 0) ++ (leBytes64 s.uc.epoch ++ b520))
              (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 480 bs520)) 0))) ∗ H520) ⊢
            StatesOwn m.Block outPtr .full (.ekReceivedCt1Sampled s) := by
        set stBytes := epilogueStateBytes
          (word64OfBytesLE (List.take 8 (List.drop 496 bs520)) 0)
          (word64OfBytesLE (List.take 8 (List.drop 16 (bs520.take 448))) 0)
          (BitVec.zeroExtend 64 10#32)
          (word64OfBytesLE (List.take 8 (bs520.take 448)) 0)
          (word64OfBytesLE (List.take 8 (List.drop 24 (bs520.take 448))) 0)
          (word64OfBytesLE (List.take 8 (List.drop 48 (bs520.take 448))) 0)
          (word64OfBytesLE (List.take 8 (List.drop 96 (bs520.take 448))) 0)
          (word64OfBytesLE (List.take 8 (List.drop 120 (bs520.take 448))) 0)
          (word64OfBytesLE (List.take 8 (List.drop 464 bs520)) 0)
          (word64OfBytesLE (List.take 8 (List.drop 472 bs520)) 0)
          (word128OfBytesLE (List.take 16 (List.drop 32 (bs520.take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 56 (bs520.take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 80 (bs520.take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 104 (bs520.take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 128 (bs520.take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 144 (bs520.take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 160 (bs520.take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 176 (bs520.take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 192 (bs520.take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 208 (bs520.take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 224 (bs520.take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 240 (bs520.take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 256 (bs520.take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 272 (bs520.take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 288 (bs520.take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 304 (bs520.take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 320 (bs520.take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 336 (bs520.take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 352 (bs520.take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 368 (bs520.take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 384 (bs520.take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 400 (bs520.take 448))) 0)
          (word128OfBytesLE (List.take 16 (List.drop 416 (bs520.take 448))) 0)
          (word128OfBytesLE (List.drop 432 (bs520.take 448)) 0)
          (word64OfBytesLE (List.take 8 (List.drop 456 bs520)) 0)
          (word64OfBytesLE (List.take 8 (List.drop 72 (bs520.take 448))) 0)
          (word64OfBytesLE (List.take 8 (List.drop 448 bs520)) 0)
          (word64OfBytesLE (List.take 8 (List.drop 8 (bs520.take 448))) 0)
          (word64OfBytesLE b480 0) b448
          (leBytes128 (word128OfBytesLE (List.drop 504 bs520) 0) ++ (leBytes64 s.uc.epoch ++ b520))
          (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 480 bs520)) 0))
        have hst_len : stBytes.length = 928 :=
          epilogueStateBytes_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb448 hb496_len (by simp)
        have hst_pref : stBytes.take 536 = leBytes64 10#64 ++ (bs520 ++ leBytes64 s.uc.epoch) := by
          dsimp only [stBytes]
          have h0 : List.take 8 (bs520.take 448) = List.take 8 bs520 := by
            rw [List.take_take]; rfl
          rw [h0, h432_eq]
          simp (discharger := omega) only [hslice_eq, BitVec.reduceZeroExtend]
          exact epilogueStateBytes_take536_of_slice 10#64 s.uc.epoch (word64OfBytesLE b480 0) bs520 b448 b520 hbs520_len
        refine pack_tagged_statesOwn m.Block outPtr 10#64 528 (.ekReceivedCt1Sampled s) stBytes
          (bs520 ++ leBytes64 s.uc.epoch) H520 hst_len (by omega) (by simp [hbs520_len]) hst_pref ?_
        dsimp only [StatesOwn]
        refine Entails.trans ?_ (sepExists_intro _ (List.drop (8 + 528) stBytes))
        refine pure_sepConj_intro_left ⟨by omega, by simp [hst_len]⟩ ?_
        have h536 : BitVec.ofNat 64 (8 + 528) = 0x218#64 := by decide
        rw [h536, ptsTo_append (by simp [hbs520_len])]
        have h520_bv : BitVec.ofNat 64 bs520.length = 520#64 := by rw [hbs520_len]
        rw [h520_bv]
        have hrec := hrec_ek (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 528) (by omega))
        sep_rw [hrec]
        sep_cancel
      have hopt := pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64) (word64OfBytesLE (List.take 8 (List.drop 472 bs520)) 0) b432
        (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
      dsimp only [StatesRecvResultOwn]
      set optBytes := leBytes64 18446744073709551615#64 ++
        (leBytes64 (word64OfBytesLE (List.take 8 (List.drop 472 bs520)) 0) ++ b432)
      refine Entails.trans (sepConj_mono_right _ (by sep_perm :
          (ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit (ab 0) 4064 ∗ ptsToUninit selfPtr 928 ∗ H520 ∗
            ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay ∗
            ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
            m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal) ⊢
          (H520 ∗ ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit selfPtr 928 ∗
            ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay ∗
            ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
            m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗ ptsToUninit (ab 0) 4064))) ?_
      rw [← sepConj_assoc]
      refine Entails.trans (sepConj_mono_left _ hstate) ?_
      sep_rw [hopt, ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
      refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (pure_sepConj_intro_left hmsg_bnd Entails.rfl)))))
      sep_cancel
  -- Prepare `blk 109 → 111 → sym 14 → blk 163` (ack path: transitions to `.ct2Sampled res`)
  have h_ack_109 :
      ∀ (e1 e2 : BitVec 64),
      e1 = s.uc.epoch →
      e2 = s.uc.epoch →
      msg.epoch = s.uc.epoch →
      (match msg.payload with | .ct1Ack true => true | .ekCt1Ack _ => true | _ => false) = true →
      IRReaches spqrStatesRecvIR
        (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
        (fun _ =>
          RecvPostOut m.Heap m.Block outPtr selfPtr
            (States.recv K (.ekReceivedCt1Sampled s) msg)
            (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay)
            (LogFilterOff pl dqLog logVal)
            physAvail slotsAvail
            (statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s))
            (statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s)) ∗
          ptsToUninit (ab 0) 4064 ∗ emp)
        109
        [.i64 (word64OfBytesLE (List.take 8 (List.drop 496 bs520)) 0),
         .i64 e1,
         .i64 (word64OfBytesLE (List.take 8 (bs520.take 448)) 0),
         .i64 (word64OfBytesLE (List.take 8 (List.drop 16 (bs520.take 448))) 0),
         .i64 (word64OfBytesLE (List.take 8 (List.drop 24 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 32 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 56 (bs520.take 448))) 0),
         .i64 (word64OfBytesLE (List.take 8 (List.drop 48 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 80 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 104 (bs520.take 448))) 0),
         .i64 (word64OfBytesLE (List.take 8 (List.drop 96 (bs520.take 448))) 0),
         .i64 (word64OfBytesLE (List.take 8 (List.drop 120 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 128 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 144 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 160 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 176 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 192 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 208 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 224 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 240 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 272 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 256 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 304 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 288 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 336 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 320 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 368 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 352 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 400 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 384 (bs520.take 448))) 0),
         .v128 (word128OfBytesLE (List.drop 432 (bs520.take 448)) 0),
         .v128 (word128OfBytesLE (List.take 16 (List.drop 416 (bs520.take 448))) 0),
         .i64 (word64OfBytesLE (List.take 8 (List.drop 464 bs520)) 0),
         .i64 (word64OfBytesLE (List.take 8 (List.drop 472 bs520)) 0),
         .i64 e2, .i64 outPtr, .i64 msgPtr]
        (ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE (List.take 8 (List.drop 456 bs520)) 0) ∗
         ptsToU64 (ab 0 + 408#64) .full (word64OfBytesLE (List.take 8 (List.drop 72 (bs520.take 448))) 0) ∗
         ptsToU64 (ab 0 + 416#64) .full (word64OfBytesLE (List.take 8 (List.drop 448 bs520)) 0) ∗
         ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE (List.take 8 (List.drop 8 (bs520.take 448))) 0) ∗
         ptsTo (ab 0 + 2672#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 480 bs520)) 0)) ∗
         ptsTo (ab 0 + 3776#64) .full (leBytes128 (word128OfBytesLE (List.drop 504 bs520) 0)) ∗
         ptsToUninit (ab 0) 400 ∗ ptsToUninit (ab 0 + 432#64) 2240 ∗
         ptsToUninit (ab 0 + 2688#64) 1088 ∗ ptsToUninit (ab 0 + 3792#64) 272 ∗
         ptsToUninit outPtr 960 ∗
         ptsToU64 selfPtr .full 10#64 ∗
         ptsTo (selfPtr + 8#64) .full bs520 ∗
         ptsToU64 (selfPtr + 8#64 + 520#64) .full s.uc.epoch ∗
         ptsTo (selfPtr + 536#64) .full tail392 ∗
         H520 ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay ∗
         ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
         m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗ emp)
        (tailPost := fun _ =>
          RecvPostOut m.Heap m.Block outPtr selfPtr
            (States.recv K (.ekReceivedCt1Sampled s) msg)
            (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay)
            (LogFilterOff pl dqLog logVal)
            physAvail slotsAvail
            (statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s))
            (statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s))) := by
    rintro e1 e2 rfl rfl heq hisAck
    have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
    have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
    have hrecv_unfold : States.recv K (.ekReceivedCt1Sampled s) msg =
        (do let s' ← StatesResult.ofPanic (s.recv_ct1_ack K msg.epoch); .ok { key := none, state := .ct2Sampled s' }) := by
      cases hpay : msg.payload with
      | ct1Ack b => cases b <;> simp_all [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.epoch]
      | _ => simp_all [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.epoch]
    rw [hrecv_unfold] at hnp ⊢
    cases hres : s.recv_ct1_ack K msg.epoch with
    | error err =>
      simp [hres, StatesResult.ofPanic, StatesResult.isPanic,
        CryptoVerification.LibsignalSpqrV1.StatesError.isPanic, Bind.bind, Except.bind] at hnp
    | ok res =>
      simp only [StatesResult.ofPanic]
      have _hlog_sym : (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs).symAddr 24 =
          pl.symAddr extMaxLogLevelFilterSym := rfl
      unfold LogFilterOff
      ir_pure_left hlog_le
      ir_enter
      ir_steps
      refine ⟨fun _ => ?_, fun h => absurd
        (by simp [BitVec.le_def]; omega : Arm64.ConditionHolds .LS (AtomSep.subPState logVal 2#64) = true)
        (by rw [h]; decide)⟩
      -- `blk 111`: copy `528` B to `ab 0 + 1776`, call `sym 14`, load `456` B from `ab 0 + 896`, jump `163`
      ir_enter
      ir_steps
      simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
      -- Reassemble `ptsTo (ab 0 + 1776) .full bs520` (`448` B + `72` B) and `ptsToU64 (ab 0 + 2296) .full s.uc.epoch`
      have h1776_lo := ptsTo_of_cells448_lo (ab 0 + 1776#64) (bs520.take 448) hbs448_len
      have h1776_hi := ptsTo_of_cells448_hi (ab 0 + 1776#64) (bs520.take 448) hbs448_len
      have h1776_jn := ptsTo_join_448_split (ab 0 + 1776#64) (bs520.take 448) hbs448_len
      have h1776_72 := ptsTo_of_cells72_tail (ab 0 + 1776#64) bs520 hbs520_len
      have h1776_520 := ekRecv_ptsTo_520_cells (ab 0 + 1776#64) bs520 hbs520_len
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1776_lo h1776_hi h1776_jn h1776_72 h1776_520
      refine wpOps.conseq (by
        simp only [BitVec.ofInt_ofNat, BitVec.add_assoc, BitVec.reduceAdd]
        sep_rw [Entails.of_eq h1776_lo, Entails.of_eq h1776_hi, Entails.of_eq h1776_jn,
                Entails.of_eq h1776_72, Entails.of_eq h1776_520]
        exact Entails.rfl) ?_
      have hpack_1776 := hrec_ek (ab 0 + 1776#64)
        (add_ofNat_bound (ptr := ab 0) (n1 := 1776) (n2 := 528) (by omega))
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_1776
      ir_sep_apply hpack_1776
      ir_alloca_split (ab 0 + 432#64) [464, 456, 424]
      have hlog_open : ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ⊢ LogFilterOff pl dqLog logVal :=
        pure_sepConj_intro_left hlog_le Entails.rfl
      ir_sep_apply hlog_open
      -- Call `sym 14`: `ekRecvCt1SampledRecvCt1AckSpec`
      ir_call (abiCallSpec 3 0 (ekRecvCt1SampledRecvCt1AckSpec F K m.Heap m.Block
          (ab 0 + 896#64) (ab 0 + 1776#64) s msg.epoch res (LogFilterOff pl dqLog logVal)
          physAvail slotsAvail (contracts.ekRecvAckPN s.uc.ct1.length)
          contracts.ekRecvAckSlN contracts.ekRecvAckSN))
      rotate_left 1
      · exact ⟨ab 0 + 896#64, ab 0 + 1776#64, s, msg.epoch, res, dqLog, logVal, physAvail, slotsAvail, rfl⟩
      · simp only [statesRecvPhysNeed, statesRecvSlotsNeed] at hphys hslots
        refine ⟨rfl, rfl, heq.symm, hres, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
        · exact add_ofNat_bound (ptr := ab 0) (n1 := 896) (n2 := 456) (by omega)
        · rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
        · exact add_ofNat_bound (ptr := ab 0) (n1 := 1776) (n2 := 528) (by omega)
        · omega
        · omega
      ir_exists physAfter
      ir_exists slotsAfter
      ir_pure_left ⟨hpa, hsa⟩
      -- Unpack `ChunkedCt2SampledOwn` at `ab 0 + 896` into `bs448` + `res.uc.epoch`
      dsimp only [ChunkedCt2SampledOwn, UnchunkedCt2SentOwn]
      ir_pure_left _
      ir_pure_left _
      have hopen448 := relocatable_chunkedCt2Sampled_prefix m.Block res (ab 0 + 896#64)
        (add_ofNat_bound (ptr := ab 0) (n1 := 896) (n2 := 448) (by omega))
      dsimp only at hopen448
      ir_sep_apply hopen448
      ir_exists bs448
      ir_exists H448
      ir_pure_left ⟨hbs448_len', h448_rec⟩
      have hrec_ct2 : ∀ q : BitVec 64, q.toNat + 456 ≤ 2 ^ 64 →
          (ptsTo q .full bs448 ∗ ptsToU64 (q + 448#64) .full res.uc.epoch ∗ H448) ⊢
            ChunkedCt2SampledOwn m.Block q .full res := by
        intro q hq
        dsimp only [ChunkedCt2SampledOwn, UnchunkedCt2SentOwn]
        refine pure_sepConj_intro_left hq ?_
        refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left
          (add_ofNat_bound (ptr := q) (n1 := 0x190) (n2 := 0x38) (by omega)) Entails.rfl))
        have h448p := h448_rec q (by omega)
        have hq_ep : q + 0x190#64 + 0x30#64 = q + 448#64 := by
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [hq_ep]
        sep_rw [h448p]
        sep_perm
      have hcells448' := ptsTo_of_cells448 (ab 0 + 896#64) bs448 hbs448_len'
      have hlo' := ptsTo_of_cells448_lo (ab 0 + 896#64) bs448 hbs448_len'
      have hhi' := ptsTo_of_cells448_hi (ab 0 + 896#64) bs448 hbs448_len'
      have hjn' := ptsTo_join_448_split (ab 0 + 896#64) bs448 hbs448_len'
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcells448' hlo' hhi' hjn'
      ir_sep_rw [← hcells448']
      ir_steps
      simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
      ir_undefs
      -- Rejoin `ab 0 + 896` (`448` B) and reclaim
      refine VDec.IR.IRReaches.conseq (by
        simp only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd]
        sep_rw [Entails.of_eq hlo', Entails.of_eq hhi', Entails.of_eq hjn']
        exact Entails.rfl) ?_
      ir_alloca_reclaim selfPtr 928 [8, 520, 8, 392]
      ir_alloca_reclaim (ab 0 + 896#64) 3168 [448, 8, 424, 528, 368, 16, 1088, 16, 272]
      ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8, 376, 8, 16]
      ir_materialize_uninit (ab 0 + 432#64) b432 hb432
      ir_materialize_uninit (ab 0 + 448#64) b448 hb448
      ir_materialize_uninit (ab 0 + 480#64) b480 hb480
      ir_materialize_uninit (ab 0 + 496#64) b496 hb496
      ir_materialize_uninit (ab 0 + 880#64) b880 hb880
      ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
      refine VDec.IR.IRReaches.conseq ?_
        (epilogue_163_raw_ok deps contracts ab hab _ _
          (ptsToUninit selfPtr 928 ∗ H448 ∗
            ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay ∗
            ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
            m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal)
          outPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (word64OfBytesLE (List.take 8 (List.drop 456 bs520)) 0)
          (word64OfBytesLE (List.take 8 (List.drop 72 bs448)) 0)
          res.uc.epoch
          (word64OfBytesLE (List.take 8 (List.drop 8 bs448)) 0)
          (word64OfBytesLE b480 0) b432 b448 b496 b880 hout_bnd hb432 hb448 hb496 hb880 ?_)
      · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
        sep_cancel
      · refine Entails.trans ?_ (bupd_intro _)
        dsimp only [RecvPostOut]
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAfter))
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAfter))
        have hpa' : physAvail - statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s) ≤ physAfter := by
          simp only [statesRecvPhysNeed]; omega
        have hsa' : slotsAvail - statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s) ≤ slotsAfter := by
          simp only [statesRecvSlotsNeed]; omega
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpa', hsa'⟩ Entails.rfl))
        have hstate : ∀ (p1 p7 p8 : BitVec 64) (p37 : BitVec 64),
            (ptsTo outPtr .full
              (epilogueStateBytes p1
                (word64OfBytesLE (List.take 8 (List.drop 16 bs448)) 0)
                (BitVec.zeroExtend 64 12#32)
                (word64OfBytesLE (List.take 8 bs448) 0)
                (word64OfBytesLE (List.take 8 (List.drop 24 bs448)) 0)
                (word64OfBytesLE (List.take 8 (List.drop 48 bs448)) 0)
                (word64OfBytesLE (List.take 8 (List.drop 96 bs448)) 0)
                (word64OfBytesLE (List.take 8 (List.drop 120 bs448)) 0)
                p7 p8
                (word128OfBytesLE (List.take 16 (List.drop 32 bs448)) 0)
                (word128OfBytesLE (List.take 16 (List.drop 56 bs448)) 0)
                (word128OfBytesLE (List.take 16 (List.drop 80 bs448)) 0)
                (word128OfBytesLE (List.take 16 (List.drop 104 bs448)) 0)
                (word128OfBytesLE (List.take 16 (List.drop 128 bs448)) 0)
                (word128OfBytesLE (List.take 16 (List.drop 144 bs448)) 0)
                (word128OfBytesLE (List.take 16 (List.drop 160 bs448)) 0)
                (word128OfBytesLE (List.take 16 (List.drop 176 bs448)) 0)
                (word128OfBytesLE (List.take 16 (List.drop 192 bs448)) 0)
                (word128OfBytesLE (List.take 16 (List.drop 208 bs448)) 0)
                (word128OfBytesLE (List.take 16 (List.drop 224 bs448)) 0)
                (word128OfBytesLE (List.take 16 (List.drop 240 bs448)) 0)
                (word128OfBytesLE (List.take 16 (List.drop 256 bs448)) 0)
                (word128OfBytesLE (List.take 16 (List.drop 272 bs448)) 0)
                (word128OfBytesLE (List.take 16 (List.drop 288 bs448)) 0)
                (word128OfBytesLE (List.take 16 (List.drop 304 bs448)) 0)
                (word128OfBytesLE (List.take 16 (List.drop 320 bs448)) 0)
                (word128OfBytesLE (List.take 16 (List.drop 336 bs448)) 0)
                (word128OfBytesLE (List.take 16 (List.drop 352 bs448)) 0)
                (word128OfBytesLE (List.take 16 (List.drop 368 bs448)) 0)
                (word128OfBytesLE (List.take 16 (List.drop 384 bs448)) 0)
                (word128OfBytesLE (List.take 16 (List.drop 400 bs448)) 0)
                (word128OfBytesLE (List.take 16 (List.drop 416 bs448)) 0)
                (word128OfBytesLE (List.drop 432 bs448) 0)
                p37
                (word64OfBytesLE (List.take 8 (List.drop 72 bs448)) 0)
                res.uc.epoch
                (word64OfBytesLE (List.take 8 (List.drop 8 bs448)) 0)
                (word64OfBytesLE b480 0) b448 b496 b880) ∗ H448) ⊢
              StatesOwn m.Block outPtr .full (.ct2Sampled res) := by
          intro p1 p7 p8 p37
          set stBytes := epilogueStateBytes p1
            (word64OfBytesLE (List.take 8 (List.drop 16 bs448)) 0)
            (BitVec.zeroExtend 64 12#32)
            (word64OfBytesLE (List.take 8 bs448) 0)
            (word64OfBytesLE (List.take 8 (List.drop 24 bs448)) 0)
            (word64OfBytesLE (List.take 8 (List.drop 48 bs448)) 0)
            (word64OfBytesLE (List.take 8 (List.drop 96 bs448)) 0)
            (word64OfBytesLE (List.take 8 (List.drop 120 bs448)) 0)
            p7 p8
            (word128OfBytesLE (List.take 16 (List.drop 32 bs448)) 0)
            (word128OfBytesLE (List.take 16 (List.drop 56 bs448)) 0)
            (word128OfBytesLE (List.take 16 (List.drop 80 bs448)) 0)
            (word128OfBytesLE (List.take 16 (List.drop 104 bs448)) 0)
            (word128OfBytesLE (List.take 16 (List.drop 128 bs448)) 0)
            (word128OfBytesLE (List.take 16 (List.drop 144 bs448)) 0)
            (word128OfBytesLE (List.take 16 (List.drop 160 bs448)) 0)
            (word128OfBytesLE (List.take 16 (List.drop 176 bs448)) 0)
            (word128OfBytesLE (List.take 16 (List.drop 192 bs448)) 0)
            (word128OfBytesLE (List.take 16 (List.drop 208 bs448)) 0)
            (word128OfBytesLE (List.take 16 (List.drop 224 bs448)) 0)
            (word128OfBytesLE (List.take 16 (List.drop 240 bs448)) 0)
            (word128OfBytesLE (List.take 16 (List.drop 256 bs448)) 0)
            (word128OfBytesLE (List.take 16 (List.drop 272 bs448)) 0)
            (word128OfBytesLE (List.take 16 (List.drop 288 bs448)) 0)
            (word128OfBytesLE (List.take 16 (List.drop 304 bs448)) 0)
            (word128OfBytesLE (List.take 16 (List.drop 320 bs448)) 0)
            (word128OfBytesLE (List.take 16 (List.drop 336 bs448)) 0)
            (word128OfBytesLE (List.take 16 (List.drop 352 bs448)) 0)
            (word128OfBytesLE (List.take 16 (List.drop 368 bs448)) 0)
            (word128OfBytesLE (List.take 16 (List.drop 384 bs448)) 0)
            (word128OfBytesLE (List.take 16 (List.drop 400 bs448)) 0)
            (word128OfBytesLE (List.take 16 (List.drop 416 bs448)) 0)
            (word128OfBytesLE (List.drop 432 bs448) 0)
            p37
            (word64OfBytesLE (List.take 8 (List.drop 72 bs448)) 0)
            res.uc.epoch
            (word64OfBytesLE (List.take 8 (List.drop 8 bs448)) 0)
            (word64OfBytesLE b480 0) b448 b496 b880
          have hst_len : stBytes.length = 928 :=
            epilogueStateBytes_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb448 hb496 hb880
          have hst_pref : stBytes.take 464 = leBytes64 12#64 ++ (bs448 ++ leBytes64 res.uc.epoch) := by
            dsimp only [stBytes]
            simpa only [BitVec.reduceZeroExtend] using
              epilogueStateBytes_take464_of_slice p1 12#64 res.uc.epoch p7 p8 p37
                (word64OfBytesLE b480 0) bs448 b448 b496 b880 hbs448_len'
          refine pack_tagged_statesOwn m.Block outPtr 12#64 456 (.ct2Sampled res) stBytes
            (bs448 ++ leBytes64 res.uc.epoch) H448 hst_len (by omega) (by simp [hbs448_len']) hst_pref ?_
          dsimp only [StatesOwn]
          refine Entails.trans ?_ (sepExists_intro _ (List.drop (8 + 456) stBytes))
          refine pure_sepConj_intro_left ⟨by omega, by simp [hst_len]⟩ ?_
          have h464 : BitVec.ofNat 64 (8 + 456) = 0x1d0#64 := by decide
          rw [h464, ptsTo_append (by simp [hbs448_len'])]
          have h448_bv : BitVec.ofNat 64 bs448.length = 448#64 := by rw [hbs448_len']
          rw [h448_bv]
          have hrec := hrec_ct2 (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 456) (by omega))
          sep_rw [hrec]
          sep_cancel
        have hopt := pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64)
          s.uc.epoch b432
          (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
        dsimp only [StatesRecvResultOwn]
        simp only [Bind.bind, Except.bind]
        set optBytes := leBytes64 18446744073709551615#64 ++ (leBytes64 s.uc.epoch ++ b432)
        refine Entails.trans (sepConj_mono_right _ (by sep_perm :
            (ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit (ab 0) 4064 ∗ ptsToUninit selfPtr 928 ∗ H448 ∗
              ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay ∗
              ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
              m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal) ⊢
            (H448 ∗ ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit selfPtr 928 ∗
              ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay ∗
              ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
              m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal ∗ ptsToUninit (ab 0) 4064))) ?_
        rw [← sepConj_assoc]
        refine Entails.trans (sepConj_mono_left _ (hstate _ _ _ _)) ?_
        have hlog_elim : LogFilterOff pl dqLog logVal ⊢ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal :=
          pure_sepConj_elim_left fun _ => Entails.rfl
        sep_rw [hopt, hlog_elim, ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
        refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_left _ (pure_sepConj_intro_left hmsg_bnd Entails.rfl)))))
        sep_cancel
  -- Branch on `msg.epoch == s.uc.epoch`
  by_cases heq : msg.epoch = s.uc.epoch
  · -- True branch (`blk 106`): `msg.epoch = s.uc.epoch`
    have hcmp_eq :
        (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
         else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 0#32 := by
      rw [heq]; simp
    rw [hcmp_eq]
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    refine VDec.IR.IRReaches.conseq (by
      simp only [BitVec.add_assoc]
      sep_rw [Entails.of_eq hself_lo, Entails.of_eq hself_hi, Entails.of_eq hself_jn,
              Entails.of_eq hcells72, Entails.of_eq h520_split]
      exact Entails.rfl) ?_
    rcases hpay_split heq with ⟨⟨c, hpay_c⟩, hopen⟩ | ⟨hnot_ack, tag, htag3, htag4, hopen⟩ | ⟨b, hpay_b, hopen⟩
    · -- `.ekCt1Ack c` (tag = 3#8): `blk 106 → 109`
      ir_sep_apply hopen
      ir_exists R
      ir_pure_left hclose
      ir_enter; ir_steps
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      refine VDec.IR.IRReaches.conseq (by
        simp only [BitVec.ofInt_ofNat, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
        sep_rw [hclose]; sep_cancel) (h_ack_109 _ _ (by simp [heq]) rfl heq (by simp [hpay_c]))
    · -- Other tag ≠ 3, ≠ 4: `blk 106 → 107 → 112`
      ir_sep_apply hopen
      ir_exists R
      ir_pure_left hclose
      ir_enter; ir_steps
      have hne3 : Arm64.ConditionHolds .EQ (AtomSep.subPState (BitVec.zeroExtend 32 tag) 3#32) = false := by
        simp only [Arm64.ConditionHolds, AtomSep.subPState, AtomSep.AddWithCarry, ↓reduceIte, beq_eq_false_iff_ne]
        intro h
        apply htag3
        apply BitVec.eq_of_toNat_eq
        have h1 := congrArg BitVec.toNat h
        have h2 : tag.toNat < 256 := tag.isLt
        simp [BitVec.truncate, BitVec.zeroExtend] at h1
        change tag.toNat = 3
        omega
      refine ⟨fun h => absurd hne3 (by rw [h]; decide), fun _ => ?_⟩
      ir_enter; ir_steps
      have htr_tag : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 tag)) = BitVec.zeroExtend 32 tag := by
        apply BitVec.eq_of_toNat_eq
        have h2 : tag.toNat < 256 := tag.isLt
        simp [BitVec.truncate, BitVec.zeroExtend]
      have hne4 : Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.zeroExtend 32 tag) 4#32) = true := by
        simp only [Arm64.ConditionHolds, AtomSep.subPState, AtomSep.AddWithCarry, ↓reduceIte,
          Bool.not_eq_true', beq_eq_false_iff_ne]
        intro h
        apply htag4
        apply BitVec.eq_of_toNat_eq
        have h1 := congrArg BitVec.toNat h
        have h2 : tag.toNat < 256 := tag.isLt
        simp [BitVec.truncate, BitVec.zeroExtend] at h1
        change tag.toNat = 4
        omega
      refine ⟨fun _ => ?_, fun h => absurd hne4 (by rw [htr_tag] at h; rw [h]; decide)⟩
      dsimp only [VDec.IR.envGetList, VDec.IR.envGet]
      refine VDec.IR.IRReaches.conseq (by
        simp only [BitVec.ofInt_ofNat, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
        sep_rw [hclose]; sep_cancel) (h_ignore_112 ?_)
      have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      cases hpay : msg.payload with
      | ct1Ack b => cases b <;> simp_all [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.epoch]
      | _ => simp_all [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.epoch]
    · -- `.ct1Ack b` (tag = 4#8): `blk 106 → 107 → 108 → {112 (b=false), 109 (b=true)}`
      ir_sep_apply hopen
      ir_exists R
      ir_pure_left hclose
      ir_enter; ir_steps
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_enter; ir_steps
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_enter; ir_steps
      cases b with
      | false =>
        refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        refine VDec.IR.IRReaches.conseq (by
          simp only [BitVec.ofInt_ofNat, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
          sep_rw [hclose]; sep_cancel) (h_ignore_112 ?_)
        have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
        have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.epoch,
          hgt_f, hlt_f, hpay_b]
      | true =>
        refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        refine VDec.IR.IRReaches.conseq (by
          simp only [BitVec.ofInt_ofNat, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
          sep_rw [hclose]; sep_cancel) (h_ack_109 _ _ (by simp [heq]) rfl heq (by simp [hpay_b]))
  · -- False branch (`blk 66`): `msg.epoch ≠ s.uc.epoch`
    by_cases hlt : msg.epoch < s.uc.epoch
    · -- `msg.epoch < s.uc.epoch`: `blk 66 → 112`
      have hlt_n : msg.epoch.toNat < s.uc.epoch.toNat := by simpa [BitVec.lt_def] using hlt
      simp only [hlt_n, ↓reduceIte]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      refine VDec.IR.IRReaches.conseq (by
        simp only [BitVec.add_assoc]
        sep_rw [Entails.of_eq hself_lo, Entails.of_eq hself_hi, Entails.of_eq hself_jn,
                Entails.of_eq hcells72, Entails.of_eq h520_split]
        exact Entails.rfl) ?_
      ir_enter; ir_steps
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      dsimp only [VDec.IR.envGetList, VDec.IR.envGet]
      refine VDec.IR.IRReaches.conseq (by
        simp only [BitVec.ofInt_ofNat, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
        sep_cancel) (h_ignore_112 ?_)
      have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by
        simp only [GT.gt, BitVec.lt_def] at hlt ⊢; omega
      simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.epoch,
        hgt_f, hlt]
    · -- `msg.epoch > s.uc.epoch`: `blk 66 → 67 → sym 7 → 166`
      have hgt : msg.epoch > s.uc.epoch := by
        simp only [GT.gt, BitVec.lt_def] at hlt ⊢
        have hne : msg.epoch.toNat ≠ s.uc.epoch.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        omega
      have hlt_n : ¬ (msg.epoch.toNat < s.uc.epoch.toNat) := by simpa [BitVec.lt_def] using hlt
      simp only [hlt_n, heq, ↓reduceIte]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      refine VDec.IR.IRReaches.conseq (by
        simp only [BitVec.add_assoc]
        sep_rw [Entails.of_eq hself_lo, Entails.of_eq hself_hi, Entails.of_eq hself_jn,
                Entails.of_eq hcells72, Entails.of_eq h520_split]
        exact Entails.rfl) ?_
      ir_enter; ir_steps
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      -- `blk 67`: write `.error (.err (.epochOutOfRange msg.epoch))` to `outPtr`, call `sym 7` drop glue, jump `166`
      ir_enter
      ir_alloca_split outPtr [8, 1, 7, 8, 8, 928]
      ir_steps
      -- Re-pack `ChunkedEkReceivedCt1SampledOwn` at `selfPtr + 8` for `sym 7`
      have hpack_self := hrec_ek (selfPtr + 8#64)
        (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 528) (by omega))
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_self
      ir_sep_apply hpack_self
      ir_call (abiCallSpec 1 0 (dropGlueSpec m.Heap (selfPtr + 8#64) 528
          (ChunkedEkReceivedCt1SampledOwn m.Block (selfPtr + 8#64) .full s)
          physAvail slotsAvail deps.dropEkRecvCt1SampledSN))
      rotate_left 1
      · exact ⟨selfPtr + 8#64, s, physAvail, slotsAvail, rfl⟩
      ir_exists physAfter
      ir_pure_left hpa
      ir_steps
      ir_alloca_reclaim selfPtr 928 [8, 528, 392]
      ir_alloca_reclaim (ab 0) 4064 [400, 8, 8, 8, 8, 2240, 16, 1088, 16, 272]
      ir_materialize_uninit (outPtr + 9#64) pad7 hpad7
      ir_materialize_uninit (outPtr + 24#64) pad8 hpad8
      ir_materialize_uninit (outPtr + 32#64) tail928 htail928
      have hrecv_err : States.recv K (.ekReceivedCt1Sampled s) msg =
          .error (.err (.epochOutOfRange msg.epoch)) := by
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.epoch, hgt]
      rw [hrecv_err]
      ir_enter; ir_ret_auto
      dsimp only [RecvPostOut]
      refine Entails.trans ?_ (sepExists_intro _ physAfter)
      refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
      refine Entails.trans ?_ (pure_sepConj_intro_left ⟨Nat.le_trans (Nat.sub_le _ _) hpa, Nat.sub_le _ _⟩ Entails.rfl)
      have herr := statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
        pad7 pad8 tail928 hout_bnd hpad7 hpad8 htail928
      sep_rw [herr, ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (pure_sepConj_intro_left hmsg_bnd Entails.rfl))))
      sep_cancel

/-- Arm 8 (`EkReceivedCt1Sampled`): `States::recv` on `MessageOwn` when `msg.payload ≠ .ct1Ack b`. -/
theorem arm_ekReceivedCt1Sampled_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (_hwf : StatesWf (.ekReceivedCt1Sampled s))
    (hno_ack : ∀ b, msg.payload ≠ .ct1Ack b) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg
        (.ekReceivedCt1Sampled s) msg (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s))
        (statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s))
        (statesRecvStackNeed deps contracts)) := by
  have hcore := arm_ekReceivedCt1Sampled_core deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal
    s msg (MessagePayloadOwn msgPtr dqMsg msg.payload) physAvail slotsAvail hctx hpl ?_
  · refine AbiCallOk.conseq (Nat.le_refl _) ?_ ?_ hcore
    · intro rb
      dsimp only [statesRecvSpec]
      rw [messageOwn_eq_split]
      exact Entails.rfl
    · intro _ _
      dsimp only [statesRecvSpec, RecvPostOut]
      rw [messageOwn_eq_split]
      exact Entails.rfl
  · intro _
    cases hp : msg.payload with
    | ekCt1Ack c =>
      left
      refine ⟨⟨c, rfl⟩, ?_⟩
      dsimp only [MessagePayloadOwn]
      refine sepExists_elim fun p0 => sepExists_elim fun p1 => ?_
      refine Entails.trans ?_ (sepExists_intro _ (⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
        LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1))
      refine pure_sepConj_intro_left ?_ (by sep_perm)
      refine Entails.trans ?_ (sepExists_intro _ p0)
      refine Entails.trans ?_ (sepExists_intro _ p1)
      sep_perm
    | ct1Ack b => exact False.elim (hno_ack b hp)
    | none =>
      right; left
      refine ⟨rfl, 0#8, by decide, by decide, ?_⟩
      dsimp only [MessagePayloadOwn]
      refine sepExists_elim fun pad => ?_
      refine Entails.trans ?_ (sepExists_intro _ (⌜pad.length = 39⌝ ∗ ptsTo (msgPtr + 9#64) dqMsg pad))
      refine pure_sepConj_intro_left ?_ (by sep_perm)
      refine Entails.trans ?_ (sepExists_intro _ pad)
      sep_perm
    | hdr c =>
      right; left
      refine ⟨rfl, 1#8, by decide, by decide, ?_⟩
      dsimp only [MessagePayloadOwn]
      refine sepExists_elim fun p0 => sepExists_elim fun p1 => ?_
      refine Entails.trans ?_ (sepExists_intro _ (⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
        LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1))
      refine pure_sepConj_intro_left ?_ (by sep_perm)
      refine Entails.trans ?_ (sepExists_intro _ p0)
      refine Entails.trans ?_ (sepExists_intro _ p1)
      sep_perm
    | ek c =>
      right; left
      refine ⟨rfl, 2#8, by decide, by decide, ?_⟩
      dsimp only [MessagePayloadOwn]
      refine sepExists_elim fun p0 => sepExists_elim fun p1 => ?_
      refine Entails.trans ?_ (sepExists_intro _ (⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
        LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1))
      refine pure_sepConj_intro_left ?_ (by sep_perm)
      refine Entails.trans ?_ (sepExists_intro _ p0)
      refine Entails.trans ?_ (sepExists_intro _ p1)
      sep_perm
    | ct1 c =>
      right; left
      refine ⟨rfl, 5#8, by decide, by decide, ?_⟩
      dsimp only [MessagePayloadOwn]
      refine sepExists_elim fun p0 => sepExists_elim fun p1 => ?_
      refine Entails.trans ?_ (sepExists_intro _ (⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
        LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1))
      refine pure_sepConj_intro_left ?_ (by sep_perm)
      refine Entails.trans ?_ (sepExists_intro _ p0)
      refine Entails.trans ?_ (sepExists_intro _ p1)
      sep_perm
    | ct2 c =>
      right; left
      refine ⟨rfl, 6#8, by decide, by decide, ?_⟩
      dsimp only [MessagePayloadOwn]
      refine sepExists_elim fun p0 => sepExists_elim fun p1 => ?_
      refine Entails.trans ?_ (sepExists_intro _ (⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
        LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1))
      refine pure_sepConj_intro_left ?_ (by sep_perm)
      refine Entails.trans ?_ (sepExists_intro _ p0)
      refine Entails.trans ?_ (sepExists_intro _ p1)
      sep_perm

/-- Arm 8 (`EkReceivedCt1Sampled`) on `SplitCt1AckMsgOwn` (`.ct1Ack b` with single-byte flag). -/
theorem arm_ekReceivedCt1Sampled_ct1Ack_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (b : Bool) (tail38 : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (_hwf : StatesWf (.ekReceivedCt1Sampled s)) :
    ∀ (rb : MachineRegs) (cap : Nat),
      rb.sp.toNat % 16 = 0 →
      statesRecvStackNeed deps contracts ≤ cap →
      Reaches onExit (pl.atomAddr statesRecvAtom.id)
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = msgPtr ∧
            outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 960 ≤ 2 ^ 64 ∧
            selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 928 ≤ 2 ^ 64 ∧
            msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 48 ≤ 2 ^ 64 ∧
            !(States.recv K (.ekReceivedCt1Sampled s) { epoch := ep, payload := .ct1Ack b }).isPanic ∧
            statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s) ≤ physAvail ∧
            statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s) ≤ slotsAvail⌝ ∗
          ptsToUninit outPtr 960 ∗ StatesOwn m.Block selfPtr .full (.ekReceivedCt1Sampled s) ∗
          SplitCt1AckMsgOwn msgPtr dqMsg ep b tail38 ∗
          m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal))
        (fun pc' =>
          ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
          RecvPostOut m.Heap m.Block outPtr selfPtr
            (States.recv K (.ekReceivedCt1Sampled s) { epoch := ep, payload := .ct1Ack b })
            (SplitCt1AckMsgOwn msgPtr dqMsg ep b tail38)
            (LogFilterOff pl dqLog logVal)
            physAvail slotsAvail
            (statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s))
            (statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s))) := by
  have hcore := arm_ekReceivedCt1Sampled_core deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal
    s { epoch := ep, payload := .ct1Ack b }
    (⌜tail38.length = 38⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 4#8 ∗
      ptsToU8 (msgPtr + 9#64) dqMsg (if b then 1#8 else 0#8) ∗ ptsTo (msgPtr + 0x0a#64) dqMsg tail38)
    physAvail slotsAvail hctx hpl ?_
  · intro rb cap hsp hneed
    have hfr := Reaches.frame (R := ctx) (hcore rb cap hsp hneed)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hfr)
    · refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
      dsimp only [SplitCt1AckMsgOwn]
      sep_perm
    · intro _
      dsimp only [SplitCt1AckMsgOwn]
      rw [sepConj_assoc]
      refine sepConj_mono_right _ ?_
      rw [AtomSep.sepExists_sepConj_left]
      exact sepExists_mono fun _ => by sep_perm
  · intro _
    right; right
    refine ⟨b, rfl, ?_⟩
    refine Entails.trans ?_ (sepExists_intro _ (⌜tail38.length = 38⌝ ∗ ptsTo (msgPtr + 0x0a#64) dqMsg tail38))
    exact pure_sepConj_intro_left (by sep_perm) (by sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSimple2
