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
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics

/-!
# SPQR v1.6.0 `States::recv` VDec Arm 4 `EkSentCt1Received` (`StatesRecvVDecArmEkSentCt1`)

VDec proof of Arm 4 (`EkSentCt1Received`, tag `6`,
`blk 6 → {73 → {74 → {104 → 166, 75 → {154 → 157 → 158 → 163, 76 → 70 → 163}}, 77 → 163}, 7 → {77 → 163, 8 → tailCall 10}}`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmEkSentCt1

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU8 ptsToU64 ptsToUninit
  bupd_intro ptsTo_append ptsToUninit_add
  sepConj_mono_left sepConj_mono_right sepConj_assoc
  sepExists_elim sepExists_intro pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement)
open VDec.IR (Val)
open VDec.Lift (abiCallSpec)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem States StatesResult Message MessagePayload spqrPolyApi spqrAuthApi
)
open GeneratedLean.VDec.SpqrStatesRecvDecomp (spqrStatesRecvMachCFG spqrStatesRecvIR)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord MessageOwn ChunkOwn PolyDecoderOwn extMaxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesOwn UnchunkedNoHeaderReceivedOwn ChunkedEkSentCt1ReceivedOwn dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx StatesWf StatesRootKeyMaxOk LogFilterOff statesRecvJtAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SpqrChunkedRecvContracts EkSentCt1RecvCt2ResOwn ekSentCt1RecvRecvCt2ChunkSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom StatesRecvResultOwn OptEpochSecretOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
  pack_tagged_statesOwn pack_optEpochSecret_none
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound ptsToUninit_split2)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase (
  statesRecvJtAtom_bytes_len statesRecvJtAtom_entry_eq statesRecvCalleeEnv
  epilogueStateBytes epilogueStateBytes_length
  MessagePayloadOwn messageOwn_eq_split messageOwn_of_split
  statesRecvResultOwn_err_epochOutOfRange
  ptsTo_bytes8_eq_u64 ptsTo_discarded_elim slice_append_contig
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecSliceHelpers (rustOrd64_eval)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecSliceHelpers2 (subPState_u8_ne_true)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3 (
  statesRecv_lift_spec epilogue_163_raw_ok blk104_err_ok
  addPState_eq_false_of_lt63 open_spqrErrorOwn open_chunkedEkSentCt1ReceivedOwn
  open_noHeaderReceivedOwn open_epochSecretOwn messageOwn_open_tag_ne
  leBytes64_word64OfBytesLE_eq_take_drop leBytes128_word128OfBytesLE_eq_readSlice
  epilogueStateBytes_take464_off epilogueStateBytes_take512_off
)

set_option maxHeartbeats 1600000 in
/-- Arm 4 (`EkSentCt1Received`): `States::recv` via VDec (`blk 6`). -/
theorem arm_ekSentCt1Received_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (hwf : StatesWf (.ekSentCt1Received s))
    (hrk : StatesRootKeyMaxOk (.ekSentCt1Received s) ∨ physAvail ≤ MAX_MALLOC_REQ) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ekSentCt1Received s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.ekSentCt1Received s))
        (statesRecvSlotsNeed deps contracts (.ekSentCt1Received s))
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
  -- Unpack `StatesOwn (.ekSentCt1Received s)` at `selfPtr` (`8 + 504 + 416 = 928`)
  dsimp only [StatesOwn]
  ir_exists tail416
  ir_pure_left ⟨_, htail416⟩
  ir_sep_apply (open_chunkedEkSentCt1ReceivedOwn m.Block s (selfPtr + 8#64))
  ir_exists bs504
  ir_exists H504
  ir_pure_left ⟨hbs504_len, _hcap_self, hepoch_self, h504_rec⟩
  -- Shared state packer for returning `.ekSentCt1Received s'` (`tag = 6`) from a `504`-byte slice
  have hpack_ekSent : ∀ (s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F)) (bs : List (BitVec 8)) (H : SepProp)
      (hbs : bs.length = 504)
      (hrec : ∀ dst : BitVec 64, dst.toNat + 504 ≤ 2 ^ 64 →
        (ptsTo dst .full bs ∗ H ⊢ ChunkedEkSentCt1ReceivedOwn m.Block dst .full s'))
      (w480 : BitVec 64) (b448 b496 : List (BitVec 8)),
      b448.length = 32 → b496.length = 376 →
      (ptsTo outPtr .full
        (epilogueStateBytes
          (word64OfBytesLE bs 496) (word64OfBytesLE bs 16) (BitVec.zeroExtend 64 6#32)
          (word64OfBytesLE bs 0) (word64OfBytesLE bs 24) (word64OfBytesLE bs 48)
          (word64OfBytesLE bs 96) (word64OfBytesLE bs 120)
          (word64OfBytesLE bs 464) (word64OfBytesLE bs 472)
          (word128OfBytesLE bs 32) (word128OfBytesLE bs 56) (word128OfBytesLE bs 80)
          (word128OfBytesLE bs 104) (word128OfBytesLE bs 128) (word128OfBytesLE bs 144)
          (word128OfBytesLE bs 160) (word128OfBytesLE bs 176) (word128OfBytesLE bs 192)
          (word128OfBytesLE bs 208) (word128OfBytesLE bs 224) (word128OfBytesLE bs 240)
          (word128OfBytesLE bs 256) (word128OfBytesLE bs 272) (word128OfBytesLE bs 288)
          (word128OfBytesLE bs 304) (word128OfBytesLE bs 320) (word128OfBytesLE bs 336)
          (word128OfBytesLE bs 352) (word128OfBytesLE bs 368) (word128OfBytesLE bs 384)
          (word128OfBytesLE bs 400) (word128OfBytesLE bs 416) (word128OfBytesLE bs 432)
          (word64OfBytesLE bs 456) (word64OfBytesLE bs 72) (word64OfBytesLE bs 448)
          (word64OfBytesLE bs 8) w480 b448 b496 (leBytes128 (word128OfBytesLE bs 480))) ∗ H) ⊢
        StatesOwn m.Block outPtr .full (.ekSentCt1Received s') := by
    intro s' bs H hbs hrec w480 b448 b496 hb448 hb496
    set stBytes := epilogueStateBytes
      (word64OfBytesLE bs 496) (word64OfBytesLE bs 16) (BitVec.zeroExtend 64 6#32)
      (word64OfBytesLE bs 0) (word64OfBytesLE bs 24) (word64OfBytesLE bs 48)
      (word64OfBytesLE bs 96) (word64OfBytesLE bs 120)
      (word64OfBytesLE bs 464) (word64OfBytesLE bs 472)
      (word128OfBytesLE bs 32) (word128OfBytesLE bs 56) (word128OfBytesLE bs 80)
      (word128OfBytesLE bs 104) (word128OfBytesLE bs 128) (word128OfBytesLE bs 144)
      (word128OfBytesLE bs 160) (word128OfBytesLE bs 176) (word128OfBytesLE bs 192)
      (word128OfBytesLE bs 208) (word128OfBytesLE bs 224) (word128OfBytesLE bs 240)
      (word128OfBytesLE bs 256) (word128OfBytesLE bs 272) (word128OfBytesLE bs 288)
      (word128OfBytesLE bs 304) (word128OfBytesLE bs 320) (word128OfBytesLE bs 336)
      (word128OfBytesLE bs 352) (word128OfBytesLE bs 368) (word128OfBytesLE bs 384)
      (word128OfBytesLE bs 400) (word128OfBytesLE bs 416) (word128OfBytesLE bs 432)
      (word64OfBytesLE bs 456) (word64OfBytesLE bs 72) (word64OfBytesLE bs 448)
      (word64OfBytesLE bs 8) w480 b448 b496 (leBytes128 (word128OfBytesLE bs 480))
    have hst_len : stBytes.length = 928 :=
      epilogueStateBytes_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb448 hb496 (by simp)
    have hst_pref : stBytes.take 512 = leBytes64 6#64 ++ bs := by
      have h0 := epilogueStateBytes_take512_off 6#64 w480 bs b448 b496 0 (by omega)
      simp only [Nat.zero_add, List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 504)] at h0
      simpa [stBytes] using h0
    refine pack_tagged_statesOwn m.Block outPtr 6#64 504 (.ekSentCt1Received s') stBytes
      bs H hst_len (by omega) hbs hst_pref ?_
    dsimp only [StatesOwn]
    refine Entails.trans ?_ (sepExists_intro _ (List.drop (8 + 504) stBytes))
    refine pure_sepConj_intro_left ⟨by omega, by simp [hst_len]⟩ ?_
    have h512 : BitVec.ofNat 64 (8 + 504) = 0x200#64 := by decide
    rw [h512]
    sep_rw [hrec (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 504) (by omega))]
    sep_cancel
  -- `blk 0`: jump-table dispatch tag `6` → index `4` → `36` → `blk 6`
  have hjt : (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs).symAddr 23 =
      pl.atomAddr statesRecvJtAtom.id := BitVec.add_zero _
  ir_enter
  ir_steps
  ir_load16_u32_slice_dq .discarded, (pl.atomAddr statesRecvJtAtom.id), 4, statesRecvJtAtom.bytes,
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [hjt]; congr 1),
    (by rw [statesRecvJtAtom_bytes_len]; omega)
  rw [statesRecvJtAtom_entry_eq 4 (by omega)]
  ir_switch (36#64)
  -- `blk 6`: step all 85 ops directly against flat `bs504`!
  ir_sep_rw [messageOwn_eq_split msgPtr dqMsg msg]
  ir_pure_left _
  ir_enter
  ir_steps_all
  rw [hepoch_self]
  have hord := rustOrd64_eval msg.epoch s.uc.epoch
  simp only [AtomSep.logicalPState, hord]
  -- Shared closure for `blk 77 → blk 163` (unchanged `.ekSentCt1Received s`)
  have hblk77_unchanged :
      ∀ (tailPost : List Val → SepProp)
      (hr : States.recv K (.ekSentCt1Received s) msg = .ok { key := none, state := .ekSentCt1Received s }),
      VDec.IR.IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
        (fun _ =>
          (∃ₛ physAfter slotsAfter,
            ⌜physAvail - statesRecvPhysNeed deps contracts (.ekSentCt1Received s) ≤ physAfter ∧
              slotsAvail - statesRecvSlotsNeed deps contracts (.ekSentCt1Received s) ≤ slotsAfter⌝ ∗
            StatesRecvResultOwn m.Block outPtr .full (States.recv K (.ekSentCt1Received s) msg) ∗
            ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
            m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal) ∗
          ptsToUninit (ab 0) 4064 ∗ AtomSep.emp)
        77
        [.i64 selfPtr, .i64 (word64OfBytesLE bs504 472), .i64 outPtr,
         .i64 (word64OfBytesLE bs504 496), .i64 (word64OfBytesLE bs504 16),
         .i64 (word64OfBytesLE bs504 0), .i64 (word64OfBytesLE bs504 24),
         .v128 (word128OfBytesLE bs504 32), .i64 (word64OfBytesLE bs504 48),
         .v128 (word128OfBytesLE bs504 56), .v128 (word128OfBytesLE bs504 80),
         .i64 s.uc.epoch, .v128 (word128OfBytesLE bs504 104),
         .i64 (word64OfBytesLE bs504 120),
         .v128 (word128OfBytesLE bs504 128), .v128 (word128OfBytesLE bs504 144),
         .v128 (word128OfBytesLE bs504 160), .v128 (word128OfBytesLE bs504 176),
         .v128 (word128OfBytesLE bs504 192), .v128 (word128OfBytesLE bs504 208),
         .v128 (word128OfBytesLE bs504 224), .v128 (word128OfBytesLE bs504 240),
         .i64 (outPtr + 264#64),
         .v128 (word128OfBytesLE bs504 256), .v128 (word128OfBytesLE bs504 272),
         .v128 (word128OfBytesLE bs504 288), .v128 (word128OfBytesLE bs504 304),
         .v128 (word128OfBytesLE bs504 320), .v128 (word128OfBytesLE bs504 336),
         .v128 (word128OfBytesLE bs504 352), .v128 (word128OfBytesLE bs504 368),
         .v128 (word128OfBytesLE bs504 384), .v128 (word128OfBytesLE bs504 400),
         .v128 (word128OfBytesLE bs504 416), .v128 (word128OfBytesLE bs504 432),
         .i64 (word64OfBytesLE bs504 464)]
        (ptsToUninit outPtr 960 ∗
          ptsToU64 selfPtr .full 6#64 ∗ ptsTo (selfPtr + 8#64) .full bs504 ∗
          ptsTo (selfPtr + 0x200#64) .full tail416 ∗ H504 ∗
          MessageOwn msgPtr dqMsg msg ∗
          ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
          m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
          ptsToUninit (ab 0) 400 ∗
          ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE bs504 456) ∗
          ptsToU64 (ab 0 + 408#64) .full (word64OfBytesLE bs504 72) ∗
          ptsToU64 (ab 0 + 416#64) .full (word64OfBytesLE bs504 448) ∗
          ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE bs504 8) ∗
          ptsToUninit (ab 0 + 432#64) 3632)
        (tailPost := tailPost) := by
    intro tailPost hr
    rw [hr]
    ir_enter
    ir_steps_all
    ir_alloca_reclaim selfPtr 928 [8, 504, 416]
    ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8, 376, 8]
    ir_materialize_uninit (ab 0 + 432#64) b432 hb432
    ir_materialize_uninit (ab 0 + 448#64) b448 hb448
    ir_materialize_uninit (ab 0 + 480#64) b480 hb480
    ir_materialize_uninit (ab 0 + 496#64) b496 hb496
    ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
    refine VDec.IR.IRReaches.conseq ?_
      (epilogue_163_raw_ok deps contracts ab hab _ _
        (ptsToUninit selfPtr 928 ∗ H504 ∗ MessageOwn msgPtr dqMsg msg ∗
          ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
          m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
        outPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (word64OfBytesLE bs504 456) (word64OfBytesLE bs504 72)
        (word64OfBytesLE bs504 448) (word64OfBytesLE bs504 8)
        (word64OfBytesLE b480 0) b432 b448 b496
        (leBytes128 (word128OfBytesLE bs504 480))
        hout_bnd hb432 hb448 hb496 (by simp) ?_)
    · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
      sep_cancel
    · refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAvail))
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAvail))
      refine Entails.trans ?_ (sepConj_mono_left _
        (pure_sepConj_intro_left ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩ Entails.rfl))
      have hstate := hpack_ekSent s bs504 H504 hbs504_len h504_rec (word64OfBytesLE b480 0) b448 b496 hb448 hb496
      rw [hepoch_self] at hstate
      have hopt := pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64)
        (word64OfBytesLE bs504 472) b432
        (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
      dsimp only [StatesRecvResultOwn]
      set optBytes := leBytes64 18446744073709551615#64 ++
        (leBytes64 (word64OfBytesLE bs504 472) ++ b432)
      refine Entails.trans (sepConj_mono_right _ (by sep_perm :
          (ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit (ab 0) 4064 ∗
            ptsToUninit selfPtr 928 ∗ H504 ∗ MessageOwn msgPtr dqMsg msg ∗
            ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
            m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal) ⊢
          (H504 ∗ ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit selfPtr 928 ∗
            MessageOwn msgPtr dqMsg msg ∗
            ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
            m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗ ptsToUninit (ab 0) 4064))) ?_
      rw [← sepConj_assoc]
      refine Entails.trans (sepConj_mono_left _ hstate) ?_
      sep_rw [hopt, ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
      sep_cancel
  -- Branch on `msg.epoch == s.uc.epoch`
  by_cases heq : msg.epoch = s.uc.epoch
  · -- `msg.epoch = s.uc.epoch` → `blk 73`
    have hcmp_eq :
        (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
         else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 0#32 := by
      rw [heq]; simp
    rw [hcmp_eq]
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    cases hpay : msg.payload with
    | ct2 c =>
      -- `blk 73` (`tag = 6#8`) → `blk 74`
      dsimp only [MessagePayloadOwn]
      ir_exists p0
      ir_exists p1
      ir_pure_left ⟨hp0, hp1⟩
      ir_enter; ir_steps
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hrecv_unfold : States.recv K (.ekSentCt1Received s) msg =
          match s.recv_ct2_chunk K msg.epoch c with
          | .error e => .error e
          | .ok (.stillReceiving s') => .ok { key := none, state := .ekSentCt1Received s' }
          | .ok (.done (nhr, sec)) => .ok { key := some sec, state := .noHeaderReceived nhr } := by
        unfold States.recv
        dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.epoch]
        simp only [hgt_f, hlt_f, hpay, ↓reduceIte, Bind.bind, Except.bind]
        cases s.recv_ct2_chunk K msg.epoch c with
        | error e => rfl
        | ok r => cases r with | stillReceiving _ => rfl | done p => cases p; rfl
      have hnp_inner : !(s.recv_ct2_chunk K msg.epoch c).isPanic = true := by
        rw [hrecv_unfold] at hnp
        cases h0 : s.recv_ct2_chunk K msg.epoch c with
        | error e =>
          rw [h0] at hnp; exact hnp
        | ok _ => rfl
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
      -- `blk 74`: `memcpy(ab 0 + 1776, selfPtr + 8, 504)`, call `sym 18`
      ir_enter
      ir_alloca_split (ab 0 + 432#64) [464, 504, 376, 504, 1784]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofInt_ofNat]
      ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full bs504)) with rvMc0
      rotate_left 1
      · exact ⟨.full, bs504, rfl⟩
      · refine ⟨by simp [hbs504_len],
          add_ofNat_bound (ptr := ab 0) (n1 := 1776) (n2 := 504) (by omega),
          add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 504) (by omega)⟩
      ir_pure_left _
      ir_steps
      ir_sep_apply (h504_rec (ab 0 + 1776#64) (add_ofNat_bound (ptr := ab 0) (n1 := 1776) (n2 := 504) (by omega)))
      ir_call (abiCallSpec 4 0 (ekSentCt1RecvRecvCt2ChunkSpec F K m.Heap m.Block
          (ab 0 + 896#64) (ab 0 + 1776#64) (msgPtr + 10#64) dqMsg s msg.epoch c
          physAvail slotsAvail (contracts.ekSentCt1PN s) (contracts.ekSentCt1SlN s) contracts.ekSentCt1SN))
      rotate_left 1
      · exact ⟨ab 0 + 896#64, ab 0 + 1776#64, msgPtr + 10#64, dqMsg, s, msg.epoch, c, physAvail, slotsAvail, rfl⟩
      · simp only [statesRecvPhysNeed, statesRecvSlotsNeed, StatesWf, StatesRootKeyMaxOk] at hphys hslots hwf hrk
        refine ⟨rfl, rfl, rfl, rfl, hnp_inner, hwf, hrk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
        · exact add_ofNat_bound (ptr := ab 0) (n1 := 896) (n2 := 0x1f8) (by omega)
        · rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
        · exact add_ofNat_bound (ptr := ab 0) (n1 := 1776) (n2 := 0x1f8) (by omega)
        · exact add_ofNat_bound (ptr := msgPtr) (n1 := 10) (n2 := 34) (by omega)
        · omega
        · omega
      ir_exists physAfter
      ir_exists slotsAfter
      ir_pure_left ⟨hpa, hsa⟩
      rw [hrecv_unfold]
      cases hres : s.recv_ct2_chunk K msg.epoch c with
      | error e =>
        cases e with
        | panic p =>
          rw [hres] at hnp_inner
          simp [StatesResult.isPanic, CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hnp_inner
        | err err =>
          dsimp only [EkSentCt1RecvCt2ResOwn]
          ir_exists tail472
          ir_pure_left ⟨_, htail472⟩
          ir_sep_apply (open_spqrErrorOwn (ab 0 + 896#64 + 8#64) err)
          simp only [BitVec.add_assoc]
          ir_exists w0; ir_exists w1; ir_exists w2; ir_exists Rerr
          ir_pure_left hpackErr
          ir_steps
          refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
          ir_alloca_reclaim selfPtr 928 [8, 504, 416]
          ir_alloca_reclaim (ab 0) 424 [400, 8, 8, 8]
          ir_alloca_reclaim (ab 0 + 432#64) 3632 [464, 8, 8, 8, 8, 472, 376, 504, 1784]
          refine VDec.IR.IRReaches.conseq ?_
            (blk104_err_ok deps contracts ab _ _
              (ptsToUninit selfPtr 928 ∗
                ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗
                ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
                ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal)
              outPtr w0 w1 w2 err hout_bnd Rerr
              (by simpa only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using
                hpackErr (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 24) (by omega))) ?_)
          · simp only [BitVec.ofNat_eq_ofNat]
            sep_cancel
          · refine Entails.trans ?_ (bupd_intro _)
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAfter))
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAfter))
            have hpa' : physAvail - statesRecvPhysNeed deps contracts (.ekSentCt1Received s) ≤ physAfter := by
              simp only [statesRecvPhysNeed]; omega
            have hsa' : slotsAvail - statesRecvSlotsNeed deps contracts (.ekSentCt1Received s) ≤ slotsAfter := by
              simp only [statesRecvSlotsNeed]; omega
            refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpa', hsa'⟩ Entails.rfl))
            sep_rw [hmsg_close, ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
            sep_cancel
      | ok res =>
        cases res with
        | stillReceiving s' =>
          dsimp only [EkSentCt1RecvCt2ResOwn]
          ir_pure_left _
          ir_sep_apply (open_chunkedEkSentCt1ReceivedOwn m.Block s' (ab 0 + 896#64))
          ir_exists bs504'
          ir_exists H504'
          ir_pure_left ⟨hbs504'_len, hcap', _hep', h504'_rec⟩
          ir_steps_all
          have hne_m2 := addPState_eq_false_of_lt63 (word64OfBytesLE bs504' 0) hcap' 2#64 (by decide) (by decide)
          refine ⟨fun h => absurd h (by rw [hne_m2]; decide), fun _ => ?_⟩
          -- `blk 75`: step all 173 ops directly against flat `bs504'`!
          ir_enter
          ir_steps_all
          have hne_m1 := addPState_eq_false_of_lt63 (word64OfBytesLE bs504' 0) hcap' 1#64 (by decide) (by decide)
          refine ⟨fun h => absurd h (by rw [hne_m1]; decide), fun _ => ?_⟩
          -- `blk 76 → blk 70 → blk 163`
          ir_enter; ir_steps_all
          ir_enter; ir_steps_all
          conv => arg 6; simp +zetaDelta only [AtomSep.Pure.word128OfBytesLE_leBytes128,
            VDec.IR.evalSimdThreeSameVal_orr_self, BitVec.zero_or]
          conv => arg 7; simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
          ir_alloca_reclaim selfPtr 928 [8, 504, 416]
          ir_alloca_reclaim (ab 0) 400 [128, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 32, 16, 16, 16, 16, 16]
          ir_alloca_reclaim (ab 0 + 896#64) 3168 [504, 376, 504, 376, 16, 1392]
          ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8, 376, 8]
          ir_materialize_uninit (ab 0 + 432#64) b432 hb432
          ir_materialize_uninit (ab 0 + 448#64) b448 hb448
          ir_materialize_uninit (ab 0 + 480#64) b480 hb480
          ir_materialize_uninit (ab 0 + 496#64) b496 hb496
          ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
          refine VDec.IR.IRReaches.conseq ?_
            (epilogue_163_raw_ok deps contracts ab hab _ _
              (ptsToUninit selfPtr 928 ∗ H504' ∗
                ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗
                ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
                ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal)
              outPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (word64OfBytesLE bs504' 456) (word64OfBytesLE bs504' 72)
              (word64OfBytesLE bs504' 448) (word64OfBytesLE bs504' 8)
              (word64OfBytesLE b480 0) b432 b448 b496
              (leBytes128 (word128OfBytesLE bs504' 480))
              hout_bnd hb432 hb448 hb496 (by simp) ?_)
          · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
            sep_cancel
          · refine Entails.trans ?_ (bupd_intro _)
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAfter))
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAfter))
            have hpa' : physAvail - statesRecvPhysNeed deps contracts (.ekSentCt1Received s) ≤ physAfter := by
              simp only [statesRecvPhysNeed]; omega
            have hsa' : slotsAvail - statesRecvSlotsNeed deps contracts (.ekSentCt1Received s) ≤ slotsAfter := by
              simp only [statesRecvSlotsNeed]; omega
            refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpa', hsa'⟩ Entails.rfl))
            have hstate := hpack_ekSent s' bs504' H504' hbs504'_len h504'_rec (word64OfBytesLE b480 0) b448 b496 hb448 hb496
            have hopt := pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64)
              (word64OfBytesLE bs504' 472) b432
              (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
            dsimp only [StatesRecvResultOwn]
            set optBytes := leBytes64 18446744073709551615#64 ++
              (leBytes64 (word64OfBytesLE bs504' 472) ++ b432)
            refine Entails.trans (sepConj_mono_right _ (by sep_perm :
                (ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit (ab 0) 4064 ∗
                  ptsToUninit selfPtr 928 ∗ H504' ∗
                  ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗
                  ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                  ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
                  ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                  m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal) ⊢
                (H504' ∗ ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit selfPtr 928 ∗
                  (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗
                   ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                   ptsTo (msgPtr + 0x2c#64) dqMsg p1) ∗
                  ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                  m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal ∗ ptsToUninit (ab 0) 4064))) ?_
            rw [← sepConj_assoc]
            refine Entails.trans (sepConj_mono_left _ hstate) ?_
            sep_rw [hopt, hmsg_close, ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
            sep_cancel
        | done p =>
          rcases p with ⟨nhr, sec⟩
          dsimp only [EkSentCt1RecvCt2ResOwn]
          ir_exists tail8
          ir_pure_left ⟨_, htail8, _⟩
          ir_sep_apply (show (UnchunkedNoHeaderReceivedOwn m.Block (ab 0 + 896#64 + 8#64) .full nhr.uc ∗
              PolyDecoderOwn m.Block (ab 0 + 896#64 + 0x40#64) .full nhr.receiving_hdr) ⊢
              UnchunkedNoHeaderReceivedOwn m.Block (ab 0 + 904#64) .full nhr.uc ∗
              PolyDecoderOwn m.Block (ab 0 + 904#64 + 0x38#64) .full nhr.receiving_hdr by
            simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl)
          ir_sep_apply (open_noHeaderReceivedOwn m.Block nhr (ab 0 + 904#64))
          ir_exists bs456; ir_exists Hnhr
          ir_pure_left ⟨hbs456_len, _hcap_nhr, _hep_nhr, hnhr_rec⟩
          ir_sep_apply (open_epochSecretOwn m.Block sec (ab 0 + 896#64 + 0x1d0#64))
          ir_exists bs32; ir_exists Hsec
          ir_pure_left ⟨hbs32_len, hsec_rec⟩
          -- Join `[896..1400]` into ONE flat `504`-byte `bsDone`
          let bsDone := leBytes64 vecNoneNicheWord ++ (bs456 ++ (bs32 ++ tail8))
          have hbsDone_len : bsDone.length = 504 := by simp [bsDone, hbs456_len, hbs32_len, htail8]
          have hjoinDone :
              (ptsToU64 (ab 0 + 896#64) .full vecNoneNicheWord ∗
                ptsTo (ab 0 + 904#64) .full bs456 ∗
                ptsTo (ab 0 + 896#64 + 0x1d0#64) .full bs32 ∗
                ptsTo (ab 0 + 896#64 + 0x1f0#64) .full tail8) ⊢
              ptsTo (ab 0 + 896#64) .full bsDone := by
            dsimp only [bsDone]
            rw [ptsTo_append (by simp [hbs456_len, hbs32_len, htail8]),
                ptsTo_append (by simp [hbs456_len, hbs32_len, htail8]),
                ptsTo_append (by simp [hbs32_len, htail8])]
            have h8 : BitVec.ofNat 64 (leBytes64 vecNoneNicheWord).length = 8#64 := by decide
            have h456 : BitVec.ofNat 64 bs456.length = 456#64 := by rw [hbs456_len]
            have h32 : BitVec.ofNat 64 bs32.length = 32#64 := by rw [hbs32_len]
            rw [h8, h456, h32]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
            change _ ⊢ ptsToU64 (ab 0 + 896#64) .full vecNoneNicheWord ∗ _
            sep_perm
          ir_sep_apply hjoinDone
          ir_steps_all
          have hw0_done : word64OfBytesLE bsDone 0 = vecNoneNicheWord := by
            rw [← VDec.IR.word64OfBytesLE_readSlice bsDone 0]
            have htk : AtomSep.Pure.readSlice bsDone 0 8 = leBytes64 vecNoneNicheWord := by
              dsimp only [bsDone, AtomSep.Pure.readSlice]; exact List.take_left' (by simp)
            rw [htk]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
          rw [hw0_done]
          refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          -- `blk 75`: step all 173 ops directly against flat `bsDone`!
          ir_enter
          ir_steps_all
          refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
          -- `blk 154`: check `LogFilterOff` → `blk 157 → blk 158 → blk 163`
          have _hlog_sym : (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs).symAddr 24 =
              pl.symAddr extMaxLogLevelFilterSym := rfl
          ir_sep_apply (show LogFilterOff pl dqLog logVal ⊢
            ⌜logVal.toNat ≤ 1⌝ ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal from Entails.rfl)
          ir_pure_left hlog_le
          ir_enter; ir_steps_all
          refine ⟨fun _ => ?_, fun h => absurd
            (by simp [BitVec.le_def]; omega : Arm64.ConditionHolds .LS (AtomSep.subPState logVal 2#64) = true)
            (by rw [h]; decide)⟩
          ir_enter; ir_steps_all
          ir_enter; ir_steps_all
          ir_undef _u64
          conv => arg 6; simp +zetaDelta only [AtomSep.Pure.word128OfBytesLE_leBytes128,
            VDec.IR.evalSimdThreeSameVal_orr_self, BitVec.zero_or]
          conv => arg 7; simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
          ir_alloca_reclaim selfPtr 928 [8, 504, 416]
          ir_alloca_reclaim (ab 0) 400 [128, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 32, 16, 16, 16, 16, 16]
          ir_alloca_reclaim (ab 0 + 896#64) 3168 [504, 376, 504, 376, 16, 16, 1376]
          ir_alloca_split (ab 0 + 448#64) [32, 8, 8, 376, 8, 16]
          ir_materialize_uninit (ab 0 + 448#64) b448 hb448
          ir_materialize_uninit (ab 0 + 480#64) b480 hb480
          ir_materialize_uninit (ab 0 + 496#64) b496 hb496
          ir_materialize_uninit (ab 0 + 880#64) b880 hb880
          ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
          refine VDec.IR.IRReaches.conseq ?_
            (epilogue_163_raw_ok deps contracts ab hab _ _
              (ptsToUninit selfPtr 928 ∗ Hnhr ∗ Hsec ∗
                ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗
                ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
                ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                m.Heap physAfter slotsAfter ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal)
              outPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (word64OfBytesLE bsDone 456) (word64OfBytesLE bsDone 80)
              (word64OfBytesLE bsDone 456) (word64OfBytesLE bsDone 16)
              (word64OfBytesLE b480 0)
              (leBytes128 (word128OfBytesLE bsDone 480)) b448 b496 b880
              hout_bnd (by simp) hb448 hb496 hb880 ?_)
          · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
            sep_cancel
          · refine Entails.trans ?_ (bupd_intro _)
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAfter))
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAfter))
            have hpa' : physAvail - statesRecvPhysNeed deps contracts (.ekSentCt1Received s) ≤ physAfter := by
              simp only [statesRecvPhysNeed]; omega
            have hsa' : slotsAvail - statesRecvSlotsNeed deps contracts (.ekSentCt1Received s) ≤ slotsAfter := by
              simp only [statesRecvSlotsNeed]; omega
            refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpa', hsa'⟩ Entails.rfl))
            have hnhr_slice : List.take 456 (List.drop 8 bsDone) = bs456 := by
              dsimp only [bsDone]
              rw [List.drop_append, List.drop_eq_nil_of_le (by simp), List.nil_append,
                  show 8 - (leBytes64 vecNoneNicheWord).length = 0 by simp, List.drop_zero]
              exact List.take_left' (by omega)
            have hsec_slice :
                leBytes64 (word64OfBytesLE bsDone 464) ++
                  (leBytes64 (word64OfBytesLE bsDone 472) ++
                    leBytes128 (word128OfBytesLE bsDone 480)) = bs32 := by
              rw [leBytes64_word64OfBytesLE_eq_take_drop bsDone 464 (by omega),
                  leBytes64_word64OfBytesLE_eq_take_drop bsDone 472 (by omega),
                  leBytes128_word128OfBytesLE_eq_readSlice bsDone 480 (by omega),
                  slice_append_contig bsDone (by omega) (by omega),
                  slice_append_contig bsDone (by omega) (by omega)]
              dsimp only [bsDone]
              rw [List.drop_append, List.drop_eq_nil_of_le (by simp), List.nil_append,
                  show 464 - (leBytes64 vecNoneNicheWord).length = 456 by simp]
              rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
                  show 456 - bs456.length = 0 by omega, List.drop_zero]
              exact List.take_left' (by omega)
            have hstate : ∀ (w0 w34 : BitVec 64),
                (ptsTo outPtr .full
                  (epilogueStateBytes
                    w0 (word64OfBytesLE bsDone 24) (BitVec.zeroExtend 64 7#32)
                    (word64OfBytesLE bsDone 8) (word64OfBytesLE bsDone 32)
                    (word64OfBytesLE bsDone 56) (word64OfBytesLE bsDone 104)
                    (word64OfBytesLE bsDone 128) w34 (word64OfBytesLE bsDone 472)
                    (word128OfBytesLE bsDone 40) (word128OfBytesLE bsDone 64)
                    (word128OfBytesLE bsDone 88) (word128OfBytesLE bsDone 112)
                    (word128OfBytesLE bsDone 136) (word128OfBytesLE bsDone 152)
                    (word128OfBytesLE bsDone 168) (word128OfBytesLE bsDone 184)
                    (word128OfBytesLE bsDone 200) (word128OfBytesLE bsDone 216)
                    (word128OfBytesLE bsDone 232) (word128OfBytesLE bsDone 248)
                    (word128OfBytesLE bsDone 264) (word128OfBytesLE bsDone 280)
                    (word128OfBytesLE bsDone 296) (word128OfBytesLE bsDone 312)
                    (word128OfBytesLE bsDone 328) (word128OfBytesLE bsDone 344)
                    (word128OfBytesLE bsDone 360) (word128OfBytesLE bsDone 376)
                    (word128OfBytesLE bsDone 392) (word128OfBytesLE bsDone 408)
                    (word128OfBytesLE bsDone 424) (word128OfBytesLE bsDone 440)
                    (word64OfBytesLE bsDone 456) (word64OfBytesLE bsDone 80)
                    (word64OfBytesLE bsDone 456) (word64OfBytesLE bsDone 16)
                    (word64OfBytesLE b480 0) b448 b496 b880) ∗ Hnhr) ⊢
                  StatesOwn m.Block outPtr .full (.noHeaderReceived nhr) := by
              intro w0 w34
              set stBytes := epilogueStateBytes
                w0 (word64OfBytesLE bsDone 24) (BitVec.zeroExtend 64 7#32)
                (word64OfBytesLE bsDone 8) (word64OfBytesLE bsDone 32)
                (word64OfBytesLE bsDone 56) (word64OfBytesLE bsDone 104)
                (word64OfBytesLE bsDone 128) w34 (word64OfBytesLE bsDone 472)
                (word128OfBytesLE bsDone 40) (word128OfBytesLE bsDone 64)
                (word128OfBytesLE bsDone 88) (word128OfBytesLE bsDone 112)
                (word128OfBytesLE bsDone 136) (word128OfBytesLE bsDone 152)
                (word128OfBytesLE bsDone 168) (word128OfBytesLE bsDone 184)
                (word128OfBytesLE bsDone 200) (word128OfBytesLE bsDone 216)
                (word128OfBytesLE bsDone 232) (word128OfBytesLE bsDone 248)
                (word128OfBytesLE bsDone 264) (word128OfBytesLE bsDone 280)
                (word128OfBytesLE bsDone 296) (word128OfBytesLE bsDone 312)
                (word128OfBytesLE bsDone 328) (word128OfBytesLE bsDone 344)
                (word128OfBytesLE bsDone 360) (word128OfBytesLE bsDone 376)
                (word128OfBytesLE bsDone 392) (word128OfBytesLE bsDone 408)
                (word128OfBytesLE bsDone 424) (word128OfBytesLE bsDone 440)
                (word64OfBytesLE bsDone 456) (word64OfBytesLE bsDone 80)
                (word64OfBytesLE bsDone 456) (word64OfBytesLE bsDone 16)
                (word64OfBytesLE b480 0) b448 b496 b880
              have hst_len : stBytes.length = 928 :=
                epilogueStateBytes_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb448 hb496 hb880
              have hst_pref : stBytes.take 464 = leBytes64 7#64 ++ bs456 := by
                have h0 := epilogueStateBytes_take464_off 7#64 w0 w34 (word64OfBytesLE bsDone 472)
                  (word64OfBytesLE bsDone 456) (word64OfBytesLE b480 0) bsDone b448 b496 b880 8 (by omega)
                rw [hnhr_slice] at h0
                simpa [stBytes] using h0
              refine pack_tagged_statesOwn m.Block outPtr 7#64 456 (.noHeaderReceived nhr) stBytes
                bs456 Hnhr hst_len (by omega) hbs456_len hst_pref ?_
              dsimp only [StatesOwn]
              refine Entails.trans ?_ (sepExists_intro _ (List.drop (8 + 456) stBytes))
              refine pure_sepConj_intro_left ⟨by omega, by simp [hst_len]⟩ ?_
              have h464 : BitVec.ofNat 64 (8 + 456) = 0x1d0#64 := by decide
              rw [h464]
              have hrec := hnhr_rec (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 456) (by omega))
              simp only [BitVec.add_assoc] at hrec ⊢
              sep_rw [hrec]
              sep_cancel
            have hopt : (ptsTo (outPtr + 0x3a0#64) .full
                (leBytes64 (word64OfBytesLE bsDone 464) ++
                  (leBytes64 (word64OfBytesLE bsDone 472) ++ leBytes128 (word128OfBytesLE bsDone 480))) ∗ Hsec) ⊢
                OptEpochSecretOwn m.Block (outPtr + 0x3a0#64) .full (some sec) := by
              rw [hsec_slice]
              exact hsec_rec (outPtr + 0x3a0#64) (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 32) (by omega))
            have hlog_repack : ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ⊢
                LogFilterOff pl dqLog logVal := pure_sepConj_intro_left hlog_le Entails.rfl
            dsimp only [StatesRecvResultOwn]
            set optBytes := leBytes64 (word64OfBytesLE bsDone 464) ++
              (leBytes64 (word64OfBytesLE bsDone 472) ++ leBytes128 (word128OfBytesLE bsDone 480))
            refine Entails.trans (sepConj_mono_right _ (by sep_perm :
                (ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit (ab 0) 4064 ∗
                  ptsToUninit selfPtr 928 ∗ Hnhr ∗ Hsec ∗
                  ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗
                  ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                  ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
                  ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                  m.Heap physAfter slotsAfter ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal) ⊢
                (Hnhr ∗ (ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ Hsec) ∗ ptsToUninit selfPtr 928 ∗
                  (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗
                   ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                   ptsTo (msgPtr + 0x2c#64) dqMsg p1) ∗
                  ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                  m.Heap physAfter slotsAfter ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
                  ptsToUninit (ab 0) 4064))) ?_
            rw [← sepConj_assoc]
            refine Entails.trans (sepConj_mono_left _ (hstate _ _)) ?_
            sep_rw [hopt, hmsg_close, hlog_repack,
              ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
            sep_cancel
    | none | hdr _ | ek _ | ekCt1Ack _ | ct1Ack _ | ct1 _ =>
      rw [← hpay]
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_sep_apply (messageOwn_open_tag_ne msgPtr dqMsg msg (· ≠ 6#8) (by rw [hpay]; intro h; cases h))
      ir_exists tag; ir_exists Rmsg
      ir_pure_left ⟨htag6, hclose_msg⟩
      ir_enter; ir_steps
      have hne6 := subPState_u8_ne_true tag 6#8 htag6
      simp only [BitVec.reduceZeroExtend] at hne6
      refine ⟨fun _ => ?_, fun h => absurd hne6 (by rw [h]; decide)⟩
      ir_sep_apply hclose_msg
      have hr : States.recv K (.ekSentCt1Received s) msg = .ok { key := none, state := .ekSentCt1Received s } := by
        have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
        have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
        unfold States.recv
        dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.epoch]
        simp only [hgt_f, hlt_f, hpay, ↓reduceIte]
      exact VDec.IR.IRReaches.conseq
        (by simp only [BitVec.add_assoc, BitVec.ofInt_ofNat, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]; sep_perm)
        (hblk77_unchanged _ hr)
  · -- `msg.epoch ≠ s.uc.epoch` → `blk 7`
    by_cases hlt : msg.epoch.toNat < s.uc.epoch.toNat
    · -- `msg.epoch < s.uc.epoch` → `blk 7` (`255 - 1 ≠ 0`) → `blk 77 → blk 163`
      have hcmp_lt :
          (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
           else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 255#32 := by simp [hlt]
      rw [hcmp_lt]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_enter; ir_steps
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      have hr : States.recv K (.ekSentCt1Received s) msg = .ok { key := none, state := .ekSentCt1Received s } := by
        have hlt_bv : msg.epoch < s.uc.epoch := by simp [BitVec.lt_def, hlt]
        have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by simp [BitVec.lt_def]; omega
        unfold States.recv
        dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.epoch]
        simp only [hgt_f, hlt_bv, ↓reduceIte]
      exact VDec.IR.IRReaches.conseq
        (by simp only [BitVec.add_assoc, BitVec.ofInt_ofNat, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]; sep_perm)
        (hblk77_unchanged _ hr)
    · -- `msg.epoch > s.uc.epoch` → `blk 7` (`1 - 1 = 0`) → `blk 8` (`tailCall 10`)
      have hcmp_gt :
          (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
           else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 1#32 := by
        simp [hlt, heq]
      rw [hcmp_gt]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_enter; ir_steps
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have hgt_bv : msg.epoch > s.uc.epoch := by
        have hne_nat : msg.epoch.toNat ≠ s.uc.epoch.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        simp [BitVec.lt_def]; omega
      have hr : States.recv K (.ekSentCt1Received s) msg = .error (.err (.epochOutOfRange msg.epoch)) := by
        unfold States.recv
        dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.epoch]
        simp only [hgt_bv, ↓reduceIte]
      rw [hr]
      -- `blk 8`: write `epochOutOfRange` to `outPtr`, tailCall `sym 10` (`dropGlueChunkedEkSentCt1RecvAtom`)
      ir_enter
      ir_alloca_reclaim (ab 0) 4064 [400, 8, 8, 8, 8, 3632]
      ir_sep_rw [ptsToUninit_split2 outPtr 32 928 (by decide)]
      ir_sep_rw [ptsToUninit_split2 outPtr 8 24 (by decide)]
      ir_sep_rw [ptsToUninit_split2 (outPtr + 8#64) 1 23 (by decide)]
      ir_sep_rw [ptsToUninit_split2 (outPtr + 9#64) 7 16 (by decide)]
      ir_sep_rw [ptsToUninit_split2 (outPtr + 16#64) 8 8 (by decide)]
      ir_materialize_uninit (outPtr + 9#64) pad7 hpad7
      ir_materialize_uninit (outPtr + 24#64) pad8 hpad8
      ir_materialize_uninit (outPtr + 32#64) tail928 htail928
      ir_alloca_reclaim selfPtr 8 [8]
      ir_alloca_reclaim (selfPtr + 0x200#64) 416 [416]
      ir_sep_apply (h504_rec (selfPtr + 8#64) (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 504) (by omega)))
      ir_steps
      have herr_pack := statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
        pad7 pad8 tail928 hout_bnd hpad7 hpad8 htail928
      ir_call (abiCallSpec 1 0
        (dropGlueSpec m.Heap (selfPtr + 8#64) 0x1f8
          (ChunkedEkSentCt1ReceivedOwn m.Block (selfPtr + 8#64) .full s)
          physAvail slotsAvail deps.dropEkSentCt1RecvSN))
      rotate_left 1
      · exact ⟨selfPtr + 8#64, s, physAvail, slotsAvail, rfl⟩
      · exact ⟨rfl, add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 0x1f8) (by omega)⟩
      intro rv
      dsimp only [VDec.Lift.abiCallPost, dropGlueSpec]
      cases rv with
      | nil =>
        change ((∃ₛ physAfter, ⌜physAvail ≤ physAfter⌝ ∗ ptsToUninit (selfPtr + 8#64) 0x1f8 ∗ m.Heap physAfter slotsAvail) ∗ _) ⊢ _
        rw [AtomSep.sepExists_sepConj_left]
        refine sepExists_elim fun physAfter => ?_
        refine Entails.trans (by sep_perm : _ ⊢ ⌜physAvail ≤ physAfter⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun hpa => ?_
        refine Entails.trans ?_ (sepExists_intro _ physAfter)
        refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
        refine Entails.trans ?_ (pure_sepConj_intro_left ⟨Nat.le_trans (Nat.sub_le _ _) hpa, Nat.sub_le _ _⟩ Entails.rfl)
        have hself_reclaim :
            (ptsToUninit selfPtr 8 ∗ ptsToUninit (selfPtr + 8#64) 0x1f8 ∗ ptsToUninit (selfPtr + 0x200#64) 416) ⊢
              ptsToUninit selfPtr 928 := by
          have h1 := ptsToUninit_add (addr := selfPtr + 8#64) (m := 504) (n := 416) (by decide)
          have h2 := ptsToUninit_add (addr := selfPtr) (m := 8) (n := 920) (by decide)
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1
          exact Entails.trans (by sep_perm : _ ⊢ ptsToUninit selfPtr 8 ∗ (ptsToUninit (selfPtr + 8#64) 504 ∗ ptsToUninit (selfPtr + 0x200#64) 416))
            (Entails.trans (sepConj_mono_right _ (Entails.of_eq h1.symm)) (Entails.of_eq h2.symm))
        have h4 : BitVec.truncate 8 4#32 = 4#8 := by decide
        rw [h4]
        sep_rw [herr_pack, hself_reclaim, ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
        sep_cancel
      | cons _ _ =>
        change (⌜False⌝ ∗ _) ⊢ _
        exact pure_sepConj_elim_left False.elim

end LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmEkSentCt1
