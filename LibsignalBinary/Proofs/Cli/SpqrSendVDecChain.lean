/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import ProofLib.VDec -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendChainPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVDecBase -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.Cli.SpqrSendReloc
import LibsignalBinary.Proofs.Cli.SpqrSendDropBase
import LibsignalBinary.Proofs.Cli.SpqrSend1a
import LibsignalBinary.Proofs.Cli.SpqrSendVDecChainTail
import GeneratedLean.VDec.CliSpqrSendDecomp

/-!
# VDec Chain & Post-Arm Tail (`B50..B75`, `B89..B98`, `B103`) (`Cli.SpqrSendVDecChain`)

Proves the post-`States::send` chain, serialization, state-encoding, and error-cleanup path
(`B50..B75`, `B89..B98`, `B103`) of `GeneratedLean.VDec.CliSpqrSendDecomp.cliSpqrSendIR` for both
the normal (`b50_chain_ok`) and counter-overflow panic (`b50_chain_panic`) paths.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVDecChain

attribute [local irreducible] LibsignalBinary.Proofs.Cli.SpqrSendOwn.StatesOwn

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_sepConj
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Chunk Error ChainPanic Chain ChainPB ChainEpoch EpochSecret VersionNegotiationPB
  PqRatchetState V1Send Send States Message Version spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith
  pqRatchetStateToPb chainFromVersionNegotiation sendAfterStates
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeState)
open CryptoVerification.SpqrV1Sync.SendTotal (BOkTight)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsJtAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn ChunkOwn ChainEpochSliceOwn VecDequeChainEpochOwn
  ChainOwn ChainPBOwn OptChainPBOwn VersionNegotiationPBOwn OptVersionNegotiationPBOwn
  EpochSecretOwn MessageOwn SpqrErrorBytesMatch SpqrErrorOwn
  ChainResultOwn SendKeyResultOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  StatesOwn V1StatePBOwn OptPqRatchetInnerPBOwn PqRatchetStatePBOwn SendResultOwn
  SpqrByteVecCapOwn spqrByteVecCapOwn_to_byteVecOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (
  optAllocPhysCost optAllocSlotsCost
  chainFromPbSpec chainFromVnCallSpec chainAddEpochCallSpec chainSendKeyCallSpec
  chainIntoPbSpec messageSerializeCallSpec statesIntoPbSpec
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (MsgSlotAt0c00 OptEsSlotAt0c00)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (message_serialize_cons_one)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (
  Relocatable relocatable_ptsTo relocatable_ptsToU64 relocatable_ptsToU32
  relocatable_spqrByteVecOwn relocatable_optChainParamsPBOwn
  relocatable_optVersionNegotiationPBOwn relocatable_optChainPBOwn relocatable_chainOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (
  statesTagWord StatesBodyOwn relocatable_statesBodyOwn statesOwn_iff_tag_and_body
  relocatable_v1StatePBOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (
  freeBlockNoRefundSpec dropGlueFixedSpec dropSliceChainEpochFixedSpec dropSliceChainEpochEmptySpec
)
open LibsignalBinary.Proofs.Cli.SpqrSend1a (chainSendKeyPanicSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendChainPure (
  Chain0Reached Chain1Reached
  sendAfterStates_chainFromPb_err sendAfterStates_missing_chain_vn
  sendAfterStates_vn_le_zero sendAfterStates_chainFromVn_err
  addEpoch_ok_of_chain0 sendKey_step_of_chain1
  chainFromPb_links_len chainFromVn_links_len
  sendAfterChain0Cost sendChainPhysNeed sendChainSlotsNeed
  ofNat64_ne_niche slt_zero_i32_iff
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecBase (
  cliSpqrSendCallees b102_ret_ok b99_check_chain_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecChainTail (
  ptsTo_split2 ptsTo_join2 ptsToUninit_split2 ptsToUninit_split_at ptsToUninit_join2 ptsTo_full_to_uninit_len ptsToU64_to_uninit ptsToU64_eq_ptsTo errPayloadProp spqrErrorOwn_eq q16_roundtrip w64_roundtrip spqrByteVecOwn_unfold chainPB_reloc_with_word0 chainOwn_reloc_with_word0 b99_finish_chain b66_err_drop_to_b99 b68_chain_not_avail_to_b99 b57_send_key_err_to_b99 b73_serialize_encode_drop_ok b64_into_pb_to_b73
)
open GeneratedLean.VDec.CliSpqrSendDecomp (cliSpqrSendIR)
open VDec.IR (AllocaId IRReaches Val)

/-! ## 4. Shared Chain Core (`B50..B56`, `B60..B63`, `B65`, `B71..B72`, `B103`) -/

/-- Shared `B53 -> B54/B55 -> B56`: reassembles `ChainOwn ch0` at `0x590`, optionally calls
`Chain::add_epoch` (`#22`) when `sOut.key = some es`, checks `epoch ≠ 0`, and enters CPS `hk56`. -/
private theorem b53_to_b56_core {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (ch0 ch1 : Chain) (ch0Cap : Nat) (ch0Tail80 : List (BitVec 8)) (ch0H : SepProp)
    (hch0Tail : ch0Tail80.length = 80)
    (hch0Rec : ∀ dst : BitVec 64, dst.toNat + 0x58 ≤ 2 ^ 64 →
      (ptsToU64 dst .full (BitVec.ofNat 64 ch0Cap) ∗ ptsTo (dst + 8#64) .full ch0Tail80 ∗ ch0H) ⊢
        ChainOwn m.Block dst .full ch0)
    (optEs : Option EpochSecret) (esCap x27 : BitVec 64)
    (epoch sretPtr x23 : BitVec 64) (hep_ne : epoch ≠ 0#64)
    (pa sa addPhys addSlots : Nat)
    (haddP : addPhys = match (generalizing := false) optEs with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length)
    (haddS : addSlots = match (generalizing := false) optEs with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length)
    (hstep : match (generalizing := false) optEs with
            | none => ch1 = ch0
            | some es => B.chainAddEpochPhys ch0.links.length ≤ pa ∧
                B.chainAddEpochSlots ch0.links.length ≤ sa ∧
                Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1 ∧
                112 * (ch0.links.length + 1) ≤ MAX_MALLOC_REQ)
    (R : SepProp)
    (hk56 : ∀ (pa1 sa1 : Nat) (dropCap : Nat) (dropFlag : BitVec 64),
      pa - addPhys ≤ pa1 →
      sa - addSlots ≤ sa1 →
      (dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64 ∨ dropCap < 2 ^ 63) →
      (dropFlag.toNat % 2 = 1 → dropCap ≠ 0 → BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64 → x27 ≠ 0#64) →
      (dropFlag.toNat % 2 = 1 → dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64) →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 56
        [.i64 epoch, .i64 sretPtr, .i64 dropFlag, .i64 x23, .i64 (BitVec.ofNat 64 dropCap), .i64 x27]
        (ChainOwn m.Block (ab 0 + 0x590#64) .full ch1 ∗
         ptsToUninit (ab 0 + 0xde0#64) 0x50 ∗
         ptsToUninit (ab 0 + 0x1260#64) 0x20 ∗
         ptsToUninit (ab 0 + 0x1bc0#64) 16 ∗
         m.Heap pa1 sa1 ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 53
      [.v128 (word128OfBytesLE ((ch0Tail80.take 64).drop 48) 0),
       .v128 (word128OfBytesLE (((ch0Tail80.take 64).take 48).take 32 |>.drop 16) 0),
       .i64 esCap,
       .v128 (word128OfBytesLE (((ch0Tail80.take 64).take 48).take 32 |>.take 16) 0),
       .v128 (word128OfBytesLE ((ch0Tail80.take 64).take 48 |>.drop 32) 0),
       .i64 (BitVec.ofNat 64 ch0Cap),
       .i64 epoch, .i64 x27, .i64 sretPtr, .i64 x23]
      (ptsTo (ab 0 + 0xe20#64) .full (ch0Tail80.drop 64) ∗ ch0H ∗
       ptsToUninit (ab 0 + 0x590#64) 0x58 ∗
       ptsToUninit (ab 0 + 0xde0#64) 0x40 ∗
       ptsToUninit (ab 0 + 0x1260#64) 0x20 ∗
       (match optEs with
        | none => ⌜esCap = vecNoneNicheWord⌝ ∗ ptsToUninit (ab 0 + 0x1bc0#64) 16
        | some es =>
          ∃ₛ cap : Nat,
            ⌜esCap = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
              x27 ≠ 0#64 ∧ x27.toNat + cap ≤ 2 ^ 64⌝ ∗
            ptsToU64 (ab 0 + 0x1bc0#64) .full (BitVec.ofNat 64 es.secret.length) ∗
            ptsToU64 (ab 0 + 0x1bc8#64) .full es.epoch ∗
            (if cap = 0 then emp
             else ptsTo x27 .full es.secret ∗
               ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗
               m.Block x27 cap)) ∗
       m.Heap pa sa ∗ R) := by
  ir_sep_rw [ptsToUninit_split2 (ab 0 + 0xde0#64) 48 16 (by decide)]
  ir_sep_rw [ptsToUninit_split2 (ab 0 + 0xde0#64) 32 16 (by decide)]
  ir_sep_rw [ptsToUninit_split2 (ab 0 + 0xde0#64) 16 16 (by decide)]
  ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x590#64) 8 80 (by decide)]
  ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x590#64 + 8#64) 64 16 (by decide)]
  ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x590#64 + 8#64) 48 16 (by decide)]
  ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x590#64 + 8#64) 32 16 (by decide)]
  ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x590#64 + 8#64) 16 16 (by decide)]
  have hre_ch0 : (ptsToU64 (ab 0 + 0x590#64) .full (BitVec.ofNat 64 ch0Cap) ∗
      ptsTo (ab 0 + 0x590#64 + 8#64) .full ((((ch0Tail80.take 64).take 48).take 32).take 16) ∗
      ptsTo (ab 0 + 0x590#64 + 8#64 + 16#64) .full ((((ch0Tail80.take 64).take 48).take 32).drop 16) ∗
      ptsTo (ab 0 + 0x590#64 + 8#64 + 32#64) .full (((ch0Tail80.take 64).take 48).drop 32) ∗
      ptsTo (ab 0 + 0x590#64 + 8#64 + 48#64) .full ((ch0Tail80.take 64).drop 48) ∗
      ptsTo (ab 0 + 0x590#64 + 8#64 + 64#64) .full (ch0Tail80.drop 64) ∗ ch0H) ⊢
      ChainOwn m.Block (ab 0 + 0x590#64) .full ch0 := by
    have j1 := ptsTo_join2 (ab 0 + 0x590#64 + 8#64) (ab 0 + 0x590#64 + 8#64 + 16#64)
      ((((ch0Tail80.take 64).take 48).take 32).take 16) ((((ch0Tail80.take 64).take 48).take 32).drop 16) 16 16 rfl
      (by simp [hch0Tail]) (by simp [hch0Tail]) (by bv_omega)
    rw [List.take_append_drop] at j1
    have j2 := ptsTo_join2 (ab 0 + 0x590#64 + 8#64) (ab 0 + 0x590#64 + 8#64 + 32#64)
      (((ch0Tail80.take 64).take 48).take 32) (((ch0Tail80.take 64).take 48).drop 32) 32 16 rfl
      (by simp [hch0Tail]) (by simp [hch0Tail]) (by bv_omega)
    rw [List.take_append_drop] at j2
    have j3 := ptsTo_join2 (ab 0 + 0x590#64 + 8#64) (ab 0 + 0x590#64 + 8#64 + 48#64)
      ((ch0Tail80.take 64).take 48) ((ch0Tail80.take 64).drop 48) 48 16 rfl
      (by simp [hch0Tail]) (by simp [hch0Tail]) (by bv_omega)
    rw [List.take_append_drop] at j3
    have j4 := ptsTo_join2 (ab 0 + 0x590#64 + 8#64) (ab 0 + 0x590#64 + 8#64 + 64#64)
      (ch0Tail80.take 64) (ch0Tail80.drop 64) 64 16 rfl
      (by simp [hch0Tail]) (by simp [hch0Tail]) (by bv_omega)
    rw [List.take_append_drop] at j4
    refine Entails.trans (sepConj_mono_right _ (by
      rw [← sepConj_assoc, j1, ← sepConj_assoc, j2, ← sepConj_assoc, j3, ← sepConj_assoc, j4]
      exact Entails.rfl)) ?_
    exact hch0Rec (ab 0 + 0x590#64) (by bv_omega)
  cases optEs with
  | none =>
    dsimp only at haddP haddS hstep hk56 ⊢
    subst haddP; subst haddS; subst hstep
    ir_pure_left hesCap; subst hesCap
    ir_enter; ir_steps
    repeat (rw [q16_roundtrip] <;> [skip; simp [hch0Tail]])
    ir_branch_bv hbr
    · -- B55 -> B56 with dropCap = 2^64 - 1 (ofNat 64 (2^64 - 1) = -1), dropFlag = 1
      ir_alloca_reclaim (ab 0 + 0xde0#64), 16
      ir_alloca_reclaim (ab 0 + 0xde0#64 + 16#64), 16
      ir_alloca_reclaim (ab 0 + 0xde0#64 + 32#64), 16
      ir_alloca_reclaim (ab 0 + 0xde0#64 + 48#64), 16
      ir_alloca_reclaim (ab 0 + 0xe20#64), 16
      ir_sep_rw [ptsToUninit_join2 (ab 0 + 0xde0#64) (ab 0 + 0xde0#64 + 16#64) 16 16 rfl (by decide)]
      ir_sep_rw [ptsToUninit_join2 (ab 0 + 0xde0#64) (ab 0 + 0xde0#64 + 32#64) 32 16 rfl (by decide)]
      ir_sep_rw [ptsToUninit_join2 (ab 0 + 0xde0#64) (ab 0 + 0xde0#64 + 48#64) 48 16 rfl (by decide)]
      ir_sep_rw [ptsToUninit_join2 (ab 0 + 0xde0#64) (ab 0 + 0xe20#64) 64 16 (by bv_omega) (by decide)]
      ir_sep_rw [hre_ch0]
      ir_enter; ir_branch_bv hep0
      · exfalso; exact hep_ne (of_decide_eq_true hep0)
      · have hk' := hk56 pa sa (2 ^ 64 - 1) 1#64 (by omega) (by omega)
          (Or.inr (Or.inl (by decide))) (fun _ _ h => absurd (by decide) h) (fun _ => Or.inr (by decide))
        exact VDec.IR.IRReaches.conseq (by sep_perm) hk'
    · exfalso; simp [vecNoneNicheWord] at hbr
  | some es =>
    dsimp only at haddP haddS hstep hk56 ⊢
    subst haddP; subst haddS
    ir_exists cap; ir_pure_left ⟨hesCap, hle, hlt, hnz, hbnd⟩; subst hesCap
    ir_enter; ir_steps
    repeat (rw [q16_roundtrip] <;> [skip; simp [hch0Tail]])
    ir_branch_bv hbr
    · exfalso
      have : (BitVec.ofNat 64 cap + 1#64).toNat = 0 := by rw [of_decide_eq_true hbr]; rfl
      have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1] at this; omega
    · -- B54: build EpochSecretOwn at 0x1260..0x1280 and call Chain::add_epoch (#22)
      ir_enter
      ir_alloca_reclaim (ab 0 + 0xde0#64), 16
      ir_alloca_reclaim (ab 0 + 0xde0#64 + 16#64), 16
      ir_alloca_reclaim (ab 0 + 0xde0#64 + 32#64), 16
      ir_alloca_reclaim (ab 0 + 0xde0#64 + 48#64), 16
      ir_alloca_reclaim (ab 0 + 0xe20#64), 16
      ir_sep_rw [ptsToUninit_join2 (ab 0 + 0xde0#64) (ab 0 + 0xde0#64 + 16#64) 16 16 rfl (by decide)]
      ir_sep_rw [ptsToUninit_join2 (ab 0 + 0xde0#64) (ab 0 + 0xde0#64 + 32#64) 32 16 rfl (by decide)]
      ir_sep_rw [ptsToUninit_join2 (ab 0 + 0xde0#64) (ab 0 + 0xde0#64 + 48#64) 48 16 rfl (by decide)]
      ir_sep_rw [ptsToUninit_join2 (ab 0 + 0xde0#64) (ab 0 + 0xe20#64) 64 16 (by bv_omega) (by decide)]
      ir_sep_rw [hre_ch0]
      ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x1260#64) 16 16 (by decide)]
      ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x1260#64) 8 8 (by decide)]
      have hj_es := ptsTo_join2 (ab 0 + 0x1bc0#64) (ab 0 + 0x1bc8#64)
        (leBytes64 (BitVec.ofNat 64 es.secret.length)) (leBytes64 es.epoch) 8 8
        (by bv_omega) rfl rfl (by bv_omega)
      ir_sep_rw [hj_es]
      ir_steps
      ir_alloca_reclaim (ab 0 + 0x1bc0#64), 16
      rw [q16_roundtrip (by simp [leBytes64])]
      have hsp_es := ptsTo_split2 (ab 0 + 0x1270#64)
        (leBytes64 (BitVec.ofNat 64 es.secret.length) ++ leBytes64 es.epoch) 8 8
        (by simp [leBytes64]) (by bv_omega)
      rw [List.take_left' (by simp [leBytes64]), List.drop_left' (by simp [leBytes64])] at hsp_es
      ir_sep_rw [hsp_es]
      have hes_own : (ptsToU64 (ab 0 + 0x1260#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (ab 0 + 0x1260#64 + 8#64) .full x27 ∗
          ptsToU64 (ab 0 + 0x1270#64) .full (BitVec.ofNat 64 es.secret.length) ∗
          ptsToU64 (ab 0 + 0x1270#64 + 8#64) .full es.epoch ∗
          (if cap = 0 then emp else ptsTo x27 .full es.secret ∗
            ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗
            m.Block x27 cap)) ⊢ EpochSecretOwn m.Block (ab 0 + 0x1260#64) .full es := by
        unfold EpochSecretOwn; rw [spqrByteVecOwn_unfold]
        refine pure_sepConj_intro_left (by bv_omega) ?_
        have ha1 : ab 0 + 0x1260#64 + 16#64 = ab 0 + 0x1270#64 := by bv_omega
        have ha2 : ab 0 + 0x1260#64 + 0x18#64 = ab 0 + 0x1270#64 + 8#64 := by bv_omega
        rw [ha1, ha2]
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 (ab 0 + 0x1260#64) .full (BitVec.ofNat 64 cap) ∗
           ptsToU64 (ab 0 + 0x1260#64 + 8#64) .full x27 ∗
           ptsToU64 (ab 0 + 0x1270#64) .full (BitVec.ofNat 64 es.secret.length) ∗
           (if cap = 0 then emp else ptsTo x27 .full es.secret ∗
             ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗ m.Block x27 cap)) ∗
          ptsToU64 (ab 0 + 0x1270#64 + 8#64) .full es.epoch) (sepConj_mono_left _ ?_)
        refine Entails.trans ?_ (sepExists_intro _ cap)
        refine Entails.trans ?_ (sepExists_intro _ x27)
        exact pure_sepConj_intro_left ⟨by bv_omega, hle, hlt, hnz, hbnd⟩ Entails.rfl
      ir_sep_rw [hes_own]
      ir_call (chainAddEpochCallSpec F m.Heap m.Block (ab 0 + 0x590#64) (ab 0 + 0x1260#64) ch0 ch1 es
        pa sa (B.chainAddEpochPhys ch0.links.length) (B.chainAddEpochSlots ch0.links.length) B.chainAddEpochStack)
      · ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
        ir_steps
        ir_enter; ir_branch_bv hep0
        · exfalso; exact hep_ne (of_decide_eq_true hep0)
        · have hne0 : BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by
            intro heq
            have : (BitVec.ofNat 64 cap + 1#64).toNat = 0 := by rw [heq]; rfl
            have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1] at this; omega
          have hcond : ConditionHolds CondCode.NE (AtomSep.addPState (BitVec.ofNat 64 cap) 1#64) = true := by
            unfold ConditionHolds AtomSep.addPState AtomSep.AddWithCarry
            simp only [Bool.false_eq_true, ite_false, BitVec.zero_add]
            have hsw : BitVec.truncate 64 (BitVec.zeroExtend 65 1#64 + BitVec.zeroExtend 65 (BitVec.ofNat 64 cap)) =
                BitVec.ofNat 64 cap + 1#64 := by bv_omega
            rw [hsw, Bool.not_eq_true', beq_eq_false_iff_ne]
            exact hne0
          have hzero : BitVec.zeroExtend 64
              (if ConditionHolds CondCode.NE (AtomSep.addPState (BitVec.ofNat 64 cap) 1#64) = true
               then 0#32 else 0#32 + 1#32) = 0#64 := by
            rw [hcond]; decide
          rw [hzero]
          have hk' := hk56 pa1 sa1 cap 0#64 hpa1 hsa1 (Or.inr (Or.inr hlt))
            (fun h => by simp at h) (fun h => by simp at h)
          exact VDec.IR.IRReaches.conseq (by sep_perm) hk'
      · exact ⟨ab 0 + 0x590#64, ab 0 + 0x1260#64, ch0, ch1, es, pa, sa, rfl⟩
      · exact ⟨rfl, rfl, hstep.2.2.1, by bv_omega, by bv_omega, by bv_omega, by bv_omega, hstep.2.2.2, hstep.1, hstep.2.1⟩

/-- `B52` or `B63` shuffle of `ch0Tail80` from `(src24, 0x1280..0x12b8)` to `B53`. -/
private theorem b52_shuffle_to_b53 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (ch0Cap : Nat) (ch0Tail80 : List (BitVec 8)) (hch0Tail : ch0Tail80.length = 80)
    (esCap epoch x27 sretPtr x23 : BitVec 64) (R : SepProp)
    (hk53 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 53
      [.v128 (word128OfBytesLE ((ch0Tail80.take 64).drop 48) 0),
       .v128 (word128OfBytesLE (((ch0Tail80.take 64).take 48).take 32 |>.drop 16) 0),
       .i64 esCap,
       .v128 (word128OfBytesLE (((ch0Tail80.take 64).take 48).take 32 |>.take 16) 0),
       .v128 (word128OfBytesLE ((ch0Tail80.take 64).take 48 |>.drop 32) 0),
       .i64 (BitVec.ofNat 64 ch0Cap),
       .i64 epoch, .i64 x27, .i64 sretPtr, .i64 x23]
      (ptsTo (ab 0 + 0xe20#64) .full (ch0Tail80.drop 64) ∗
       ptsToUninit (ab 0 + 0xd40#64) 0x50 ∗
       ptsToUninit (ab 0 + 0x1060#64) 24 ∗
       ptsToUninit (ab 0 + 0x1280#64) 56 ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 52
      [.i64 esCap, .i64 (BitVec.ofNat 64 ch0Cap), .i64 epoch, .i64 x27, .i64 sretPtr, .i64 x23]
      (ptsTo (ab 0 + 0x1060#64) .full (ch0Tail80.take 24) ∗
       ptsTo (ab 0 + 0x1280#64) .full (ch0Tail80.drop 24) ∗
       ptsToUninit (ab 0 + 0xd40#64) 0x50 ∗
       ptsToUninit (ab 0 + 0xe20#64) 16 ∗ R) := by
  ir_sep_rw [ptsTo_split2 (ab 0 + 0x1060#64) (ch0Tail80.take 24) 16 8 (by simp [hch0Tail]) (by bv_omega)]
  ir_sep_rw [ptsTo_split2 (ab 0 + 0x1280#64) (ch0Tail80.drop 24) 48 8 (by simp [hch0Tail]) (by bv_omega)]
  ir_sep_rw [ptsTo_split2 (ab 0 + 0x1280#64) ((ch0Tail80.drop 24).take 48) 32 16 (by simp [hch0Tail]) (by bv_omega)]
  ir_sep_rw [ptsTo_split2 (ab 0 + 0x1280#64) (((ch0Tail80.drop 24).take 48).take 32) 16 16 (by simp [hch0Tail]) (by bv_omega)]
  -- Split 0xd40..0xd90 (80B) into 16 + 8 + 16 + 16 + 16 + 8 for stores
  ir_sep_rw [ptsToUninit_split2 (ab 0 + 0xd40#64) 72 8 (by decide)]
  ir_sep_rw [ptsToUninit_split2 (ab 0 + 0xd40#64) 56 16 (by decide)]
  ir_sep_rw [ptsToUninit_split2 (ab 0 + 0xd40#64) 40 16 (by decide)]
  ir_sep_rw [ptsToUninit_split2 (ab 0 + 0xd40#64) 24 16 (by decide)]
  ir_sep_rw [ptsToUninit_split2 (ab 0 + 0xd40#64) 16 8 (by decide)]
  ir_enter; ir_steps
  -- B52 stored [0xd58..0xd90] (56B) and wants to loadQ [0xd70], [0xd60], [0xd80]!
  ir_sep_rw [ptsToU64_eq_ptsTo (ab 0 + 0xd40#64 + 72#64)]
  repeat (rw [q16_roundtrip] <;> [skip; simp [hch0Tail]])
  rw [w64_roundtrip] <;> [skip; simp [hch0Tail]]
  -- Re-slice 0xd58..0xd90 into 8B at 0xd58 + 16B at 0xd60 + 16B at 0xd70 + 16B at 0xd80!
  have hj1 := ptsTo_join2 (ab 0 + 0xd40#64 + 24#64) (ab 0 + 0xd40#64 + 40#64)
    ((((ch0Tail80.drop 24).take 48).take 32).take 16) ((((ch0Tail80.drop 24).take 48).take 32).drop 16) 16 16 (by bv_omega)
    (by simp [hch0Tail]) (by simp [hch0Tail]) (by bv_omega)
  rw [List.take_append_drop] at hj1
  have hj2 := ptsTo_join2 (ab 0 + 0xd40#64 + 24#64) (ab 0 + 0xd40#64 + 56#64)
    (((ch0Tail80.drop 24).take 48).take 32) (((ch0Tail80.drop 24).take 48).drop 32) 32 16 (by bv_omega)
    (by simp [hch0Tail]) (by simp [hch0Tail]) (by bv_omega)
  rw [List.take_append_drop] at hj2
  have hj3 := ptsTo_join2 (ab 0 + 0xd40#64 + 24#64) (ab 0 + 0xd40#64 + 72#64)
    ((ch0Tail80.drop 24).take 48) ((ch0Tail80.drop 24).drop 48) 48 8 (by bv_omega)
    (by simp [hch0Tail]) (by simp [hch0Tail]) (by bv_omega)
  rw [List.take_append_drop] at hj3
  ir_sep_rw [hj1, hj2, hj3]
  ir_sep_rw [ptsTo_split2 (ab 0 + 0xd40#64 + 24#64) (ch0Tail80.drop 24) 8 48 (by simp [hch0Tail]) (by bv_omega)]
  ir_sep_rw [ptsTo_split2 (ab 0 + 0xd40#64 + 24#64 + 8#64) ((ch0Tail80.drop 24).drop 8) 32 16 (by simp [hch0Tail]) (by bv_omega)]
  ir_sep_rw [ptsTo_split2 (ab 0 + 0xd40#64 + 24#64 + 8#64) (((ch0Tail80.drop 24).drop 8).take 32) 16 16 (by simp [hch0Tail]) (by bv_omega)]
  ir_steps
  -- Now B52 stored [0xd50] (8B = ch0Tail80[16..24]), joins with [0xd58] (8B = ch0Tail80[24..32]) -> loadQ [0xd50]!
  ir_sep_rw [ptsToU64_eq_ptsTo (ab 0 + 0xd40#64 + 16#64)]
  rw [w64_roundtrip (by simp [hch0Tail])]
  have hj_d50 := ptsTo_join2 (ab 0 + 0xd40#64 + 16#64) (ab 0 + 0xd40#64 + 24#64)
    ((ch0Tail80.take 24).drop 16) ((ch0Tail80.drop 24).take 8) 8 8 (by bv_omega)
    (by simp [hch0Tail]) (by simp [hch0Tail]) (by bv_omega)
  ir_sep_rw [hj_d50]
  ir_steps
  -- Reclaim 0xd40..0xd90 (80B), 0x1060..0x1078 (24B), 0x1280..0x12b8 (56B)
  ir_alloca_reclaim (ab 0 + 0xd40#64), 16
  ir_alloca_reclaim (ab 0 + 0xd40#64 + 16#64), 16
  ir_alloca_reclaim (ab 0 + 0xd40#64 + 24#64 + 8#64), 16
  ir_alloca_reclaim (ab 0 + 0xd40#64 + 24#64 + 8#64 + 16#64), 16
  ir_alloca_reclaim (ab 0 + 0xd40#64 + 24#64 + 8#64 + 32#64), 16
  ir_sep_rw [ptsToUninit_join2 (ab 0 + 0xd40#64) (ab 0 + 0xd40#64 + 16#64) 16 16 rfl (by decide)]
  ir_sep_rw [ptsToUninit_join2 (ab 0 + 0xd40#64) (ab 0 + 0xd40#64 + 24#64 + 8#64) 32 16 (by bv_omega) (by decide)]
  ir_sep_rw [ptsToUninit_join2 (ab 0 + 0xd40#64) (ab 0 + 0xd40#64 + 24#64 + 8#64 + 16#64) 48 16 (by bv_omega) (by decide)]
  ir_sep_rw [ptsToUninit_join2 (ab 0 + 0xd40#64) (ab 0 + 0xd40#64 + 24#64 + 8#64 + 32#64) 64 16 (by bv_omega) (by decide)]
  ir_alloca_reclaim (ab 0 + 0x1060#64), 16
  ir_alloca_reclaim (ab 0 + 0x1060#64 + 16#64), 8
  ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1060#64) (ab 0 + 0x1060#64 + 16#64) 16 8 rfl (by decide)]
  ir_alloca_reclaim (ab 0 + 0x1280#64), 16
  ir_alloca_reclaim (ab 0 + 0x1280#64 + 16#64), 16
  ir_alloca_reclaim (ab 0 + 0x1280#64 + 32#64), 16
  ir_alloca_reclaim (ab 0 + 0x1280#64 + 48#64), 8
  ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1280#64) (ab 0 + 0x1280#64 + 16#64) 16 16 rfl (by decide)]
  ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1280#64) (ab 0 + 0x1280#64 + 32#64) 32 16 rfl (by decide)]
  ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1280#64) (ab 0 + 0x1280#64 + 48#64) 48 8 rfl (by decide)]
  -- Match the 5 slices of ch0Tail80 with hk53
  have hs0 : (ch0Tail80.take 24).take 16 = (((ch0Tail80.take 64).take 48).take 32).take 16 := by
    simp [List.take_take]
  have hs1 : (ch0Tail80.take 24).drop 16 ++ (ch0Tail80.drop 24).take 8 =
      (((ch0Tail80.take 64).take 48).take 32).drop 16 := by
    apply List.ext_getElem (by simp [hch0Tail])
    intro i hi1 hi2
    simp only [List.getElem_append, List.length_drop, List.length_take, hch0Tail] at hi1 ⊢
    split
    · simp [List.getElem_drop, List.getElem_take]
    · simp [List.getElem_drop, List.getElem_take]; congr 1; omega
  have hs2 : (((ch0Tail80.drop 24).drop 8).take 32).take 16 = ((ch0Tail80.take 64).take 48).drop 32 := by
    apply List.ext_getElem (by simp [hch0Tail])
    intro i hi1 hi2; simp [List.getElem_drop, List.getElem_take]
  have hs3 : (((ch0Tail80.drop 24).drop 8).take 32).drop 16 = (ch0Tail80.take 64).drop 48 := by
    apply List.ext_getElem (by simp [hch0Tail])
    intro i hi1 hi2; simp [List.getElem_drop, List.getElem_take]; congr 1; omega
  have hs4 : ((ch0Tail80.drop 24).drop 8).drop 32 = ch0Tail80.drop 64 := by
    simp [List.drop_drop]
  rw [q16_roundtrip (by simp [hch0Tail]), hs0, hs1, hs2, hs3, hs4]
  exact VDec.IR.IRReaches.conseq (by sep_perm) hk53

/-- `B63` shuffle of `ch0Tail80` from `(0x590..0x5a8, 0x1280..0x12b8)` to `B53`. -/
private theorem b63_shuffle_to_b53 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (ch0Cap : Nat) (ch0Tail80 : List (BitVec 8)) (hch0Tail : ch0Tail80.length = 80)
    (esCap epoch x27 sretPtr x23 : BitVec 64) (R : SepProp)
    (hk53 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 53
      [.v128 (word128OfBytesLE ((ch0Tail80.take 64).drop 48) 0),
       .v128 (word128OfBytesLE (((ch0Tail80.take 64).take 48).take 32 |>.drop 16) 0),
       .i64 esCap,
       .v128 (word128OfBytesLE (((ch0Tail80.take 64).take 48).take 32 |>.take 16) 0),
       .v128 (word128OfBytesLE ((ch0Tail80.take 64).take 48 |>.drop 32) 0),
       .i64 (BitVec.ofNat 64 ch0Cap),
       .i64 epoch, .i64 x27, .i64 sretPtr, .i64 x23]
      (ptsTo (ab 0 + 0xe20#64) .full (ch0Tail80.drop 64) ∗
       ptsToUninit (ab 0 + 0xcf0#64) 0x50 ∗
       ptsToUninit (ab 0 + 0x590#64) 24 ∗
       ptsToUninit (ab 0 + 0x1280#64) 56 ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 63
      [.i64 esCap, .i64 (BitVec.ofNat 64 ch0Cap), .i64 epoch, .i64 x27, .i64 sretPtr, .i64 x23]
      (ptsTo (ab 0 + 0x590#64) .full (ch0Tail80.take 24) ∗
       ptsTo (ab 0 + 0x1280#64) .full (ch0Tail80.drop 24) ∗
       ptsToUninit (ab 0 + 0xcf0#64) 0x50 ∗
       ptsToUninit (ab 0 + 0xe20#64) 16 ∗ R) := by
  ir_sep_rw [ptsTo_split2 (ab 0 + 0x590#64) (ch0Tail80.take 24) 16 8 (by simp [hch0Tail]) (by bv_omega)]
  ir_sep_rw [ptsTo_split2 (ab 0 + 0x1280#64) (ch0Tail80.drop 24) 48 8 (by simp [hch0Tail]) (by bv_omega)]
  ir_sep_rw [ptsTo_split2 (ab 0 + 0x1280#64) ((ch0Tail80.drop 24).take 48) 32 16 (by simp [hch0Tail]) (by bv_omega)]
  ir_sep_rw [ptsTo_split2 (ab 0 + 0x1280#64) (((ch0Tail80.drop 24).take 48).take 32) 16 16 (by simp [hch0Tail]) (by bv_omega)]
  ir_sep_rw [ptsToUninit_split2 (ab 0 + 0xcf0#64) 72 8 (by decide)]
  ir_sep_rw [ptsToUninit_split2 (ab 0 + 0xcf0#64) 56 16 (by decide)]
  ir_sep_rw [ptsToUninit_split2 (ab 0 + 0xcf0#64) 40 16 (by decide)]
  ir_sep_rw [ptsToUninit_split2 (ab 0 + 0xcf0#64) 24 16 (by decide)]
  ir_sep_rw [ptsToUninit_split2 (ab 0 + 0xcf0#64) 16 8 (by decide)]
  ir_enter; ir_steps
  ir_sep_rw [ptsToU64_eq_ptsTo (ab 0 + 0xcf0#64 + 72#64)]
  repeat (rw [q16_roundtrip] <;> [skip; simp [hch0Tail]])
  rw [w64_roundtrip] <;> [skip; simp [hch0Tail]]
  have hj1 := ptsTo_join2 (ab 0 + 0xcf0#64 + 24#64) (ab 0 + 0xcf0#64 + 40#64)
    ((((ch0Tail80.drop 24).take 48).take 32).take 16) ((((ch0Tail80.drop 24).take 48).take 32).drop 16) 16 16 (by bv_omega)
    (by simp [hch0Tail]) (by simp [hch0Tail]) (by bv_omega)
  rw [List.take_append_drop] at hj1
  have hj2 := ptsTo_join2 (ab 0 + 0xcf0#64 + 24#64) (ab 0 + 0xcf0#64 + 56#64)
    (((ch0Tail80.drop 24).take 48).take 32) (((ch0Tail80.drop 24).take 48).drop 32) 32 16 (by bv_omega)
    (by simp [hch0Tail]) (by simp [hch0Tail]) (by bv_omega)
  rw [List.take_append_drop] at hj2
  have hj3 := ptsTo_join2 (ab 0 + 0xcf0#64 + 24#64) (ab 0 + 0xcf0#64 + 72#64)
    ((ch0Tail80.drop 24).take 48) ((ch0Tail80.drop 24).drop 48) 48 8 (by bv_omega)
    (by simp [hch0Tail]) (by simp [hch0Tail]) (by bv_omega)
  rw [List.take_append_drop] at hj3
  ir_sep_rw [hj1, hj2, hj3]
  ir_sep_rw [ptsTo_split2 (ab 0 + 0xcf0#64 + 24#64) (ch0Tail80.drop 24) 8 48 (by simp [hch0Tail]) (by bv_omega)]
  ir_sep_rw [ptsTo_split2 (ab 0 + 0xcf0#64 + 24#64 + 8#64) ((ch0Tail80.drop 24).drop 8) 32 16 (by simp [hch0Tail]) (by bv_omega)]
  ir_sep_rw [ptsTo_split2 (ab 0 + 0xcf0#64 + 24#64 + 8#64) (((ch0Tail80.drop 24).drop 8).take 32) 16 16 (by simp [hch0Tail]) (by bv_omega)]
  ir_steps
  ir_sep_rw [ptsToU64_eq_ptsTo (ab 0 + 0xcf0#64 + 16#64)]
  rw [w64_roundtrip (by simp [hch0Tail])]
  have hj_d00 := ptsTo_join2 (ab 0 + 0xcf0#64 + 16#64) (ab 0 + 0xcf0#64 + 24#64)
    ((ch0Tail80.take 24).drop 16) ((ch0Tail80.drop 24).take 8) 8 8 (by bv_omega)
    (by simp [hch0Tail]) (by simp [hch0Tail]) (by bv_omega)
  ir_sep_rw [hj_d00]
  ir_steps
  ir_alloca_reclaim (ab 0 + 0xcf0#64), 16
  ir_alloca_reclaim (ab 0 + 0xcf0#64 + 16#64), 16
  ir_alloca_reclaim (ab 0 + 0xcf0#64 + 24#64 + 8#64), 16
  ir_alloca_reclaim (ab 0 + 0xcf0#64 + 24#64 + 8#64 + 16#64), 16
  ir_alloca_reclaim (ab 0 + 0xcf0#64 + 24#64 + 8#64 + 32#64), 16
  ir_sep_rw [ptsToUninit_join2 (ab 0 + 0xcf0#64) (ab 0 + 0xcf0#64 + 16#64) 16 16 rfl (by decide)]
  ir_sep_rw [ptsToUninit_join2 (ab 0 + 0xcf0#64) (ab 0 + 0xcf0#64 + 24#64 + 8#64) 32 16 (by bv_omega) (by decide)]
  ir_sep_rw [ptsToUninit_join2 (ab 0 + 0xcf0#64) (ab 0 + 0xcf0#64 + 24#64 + 8#64 + 16#64) 48 16 (by bv_omega) (by decide)]
  ir_sep_rw [ptsToUninit_join2 (ab 0 + 0xcf0#64) (ab 0 + 0xcf0#64 + 24#64 + 8#64 + 32#64) 64 16 (by bv_omega) (by decide)]
  ir_alloca_reclaim (ab 0 + 0x590#64), 16
  ir_alloca_reclaim (ab 0 + 0x590#64 + 16#64), 8
  ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x590#64) (ab 0 + 0x590#64 + 16#64) 16 8 rfl (by decide)]
  ir_alloca_reclaim (ab 0 + 0x1280#64), 16
  ir_alloca_reclaim (ab 0 + 0x1280#64 + 16#64), 16
  ir_alloca_reclaim (ab 0 + 0x1280#64 + 32#64), 16
  ir_alloca_reclaim (ab 0 + 0x1280#64 + 48#64), 8
  ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1280#64) (ab 0 + 0x1280#64 + 16#64) 16 16 rfl (by decide)]
  ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1280#64) (ab 0 + 0x1280#64 + 32#64) 32 16 rfl (by decide)]
  ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1280#64) (ab 0 + 0x1280#64 + 48#64) 48 8 rfl (by decide)]
  have hs0 : (ch0Tail80.take 24).take 16 = (((ch0Tail80.take 64).take 48).take 32).take 16 := by
    simp [List.take_take]
  have hs1 : (ch0Tail80.take 24).drop 16 ++ (ch0Tail80.drop 24).take 8 =
      (((ch0Tail80.take 64).take 48).take 32).drop 16 := by
    apply List.ext_getElem (by simp [hch0Tail])
    intro i hi1 hi2
    simp only [List.getElem_append, List.length_drop, List.length_take, hch0Tail] at hi1 ⊢
    split
    · simp [List.getElem_drop, List.getElem_take]
    · simp [List.getElem_drop, List.getElem_take]; congr 1; omega
  have hs2 : (((ch0Tail80.drop 24).drop 8).take 32).take 16 = ((ch0Tail80.take 64).take 48).drop 32 := by
    apply List.ext_getElem (by simp [hch0Tail])
    intro i hi1 hi2; simp [List.getElem_drop, List.getElem_take]
  have hs3 : (((ch0Tail80.drop 24).drop 8).take 32).drop 16 = (ch0Tail80.take 64).drop 48 := by
    apply List.ext_getElem (by simp [hch0Tail])
    intro i hi1 hi2; simp [List.getElem_drop, List.getElem_take]; congr 1; omega
  have hs4 : ((ch0Tail80.drop 24).drop 8).drop 32 = ch0Tail80.drop 64 := by
    simp [List.drop_drop]
  rw [q16_roundtrip (by simp [hch0Tail]), hs0, hs1, hs2, hs3, hs4]
  exact VDec.IR.IRReaches.conseq (by sep_perm) hk53

set_option maxHeartbeats 800000 in
/-- Shared `B50` prefix: relocates `StatesBodyOwn` + tag into `StatesOwn` at `0x190..0x530`,
packs `MsgSlotAt0c00` into `MessageOwn` at `0x1d70..0x1da0`, copies `OptEsSlotAt0c00` to `0x1bc0..0x1bd0`,
and dispatches on `stPb.chain` to `B51` (`some`) or `B60` (`none`). -/
private theorem b50_dispatch_core {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (stPb : PqRatchetState) (sOut : V1Send spqrPolyApi (spqrAuthApi F))
    (epoch msgTag esCap x27 sretPtr : BitVec 64) (R : SepProp)
    (hk60 : stPb.chain = none →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 60
        [.i64 sretPtr, .i64 esCap, .i64 x27, .i64 vecNoneNicheWord, .i64 sOut.msg.epoch]
        (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
         OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none ∗
         ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
         StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
         ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗
         (match sOut.key with
          | none => ⌜esCap = vecNoneNicheWord⌝ ∗ ptsToUninit (ab 0 + 0x1bc0#64) 16
          | some es =>
            ∃ₛ cap : Nat,
              ⌜esCap = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
                x27 ≠ 0#64 ∧ x27.toNat + cap ≤ 2 ^ 64⌝ ∗
              ptsToU64 (ab 0 + 0x1bc0#64) .full (BitVec.ofNat 64 es.secret.length) ∗
              ptsToU64 (ab 0 + 0x1bc8#64) .full es.epoch ∗
              (if cap = 0 then emp
               else ptsTo x27 .full es.secret ∗
                 ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗
                 m.Block x27 cap)) ∗
         ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗
         MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗
         ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ R))
    (hk51 : ∀ (cPb : ChainPB) (chCap : Nat),
      stPb.chain = some cPb → chCap * 112 < 2 ^ 63 →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 51
        [.i64 sretPtr, .i64 esCap, .i64 x27, .i64 sOut.msg.epoch, .i64 (BitVec.ofNat 64 chCap)]
        (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
         ChainPBOwn m.Block (ab 0 + 0x60#64) .full cPb ∗
         ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
         StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
         ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗
         (match sOut.key with
          | none => ⌜esCap = vecNoneNicheWord⌝ ∗ ptsToUninit (ab 0 + 0x1bc0#64) 16
          | some es =>
            ∃ₛ cap : Nat,
              ⌜esCap = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
                x27 ≠ 0#64 ∧ x27.toNat + cap ≤ 2 ^ 64⌝ ∗
              ptsToU64 (ab 0 + 0x1bc0#64) .full (BitVec.ofNat 64 es.secret.length) ∗
              ptsToU64 (ab 0 + 0x1bc8#64) .full es.epoch ∗
              (if cap = 0 then emp
               else ptsTo x27 .full es.secret ∗
                 ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗
                 m.Block x27 cap)) ∗
         ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗
         MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗
         ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 50
      [.i64 epoch, .i64 msgTag, .i64 (statesTagWord sOut.state), .i64 sretPtr, .i64 esCap, .i64 x27]
      (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
       OptChainPBOwn m.Block (ab 0 + 0x60#64) .full stPb.chain ∗
       ptsToUninit (ab 0 + 0xb0#64) (0x550 - 0xb0) ∗
       MsgSlotAt0c00 (ab 0) epoch msgTag sOut.msg ∗
       ptsToUninit (ab 0 + 0x576#64) 10 ∗
       OptEsSlotAt0c00 m.Block (ab 0) esCap x27 sOut.key ∗
       StatesBodyOwn m.Block (ab 0 + 0x590#64) .full sOut.state ∗
       ptsToUninit (ab 0 + 0x928#64) (0x1f20 - 0x928) ∗ R) := by
  -- Inner body once MsgSlotAt0c00 has been materialized into 16 + (14 + 2) + 6 bytes
  have hbody : ∀ (b0 b1a b1b b2 : List (BitVec 8)),
      epoch = sOut.msg.epoch → b0.length = 16 → b1a.length = 14 → b1b.length = 2 → b2.length = 6 →
      (∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
        (ptsToU64 dst .full sOut.msg.epoch ∗
         ptsToU8 (dst + 8#64) .full (msgTag.truncate 8) ∗
         ptsToU8 (dst + 9#64) .full 1#8 ∗
         ptsTo (dst + 0x0a#64) .full b0 ∗
         ptsTo (dst + 0x1a#64) .full b1a ∗
         ptsTo (dst + 0x28#64) .full (b1b ++ b2)) ⊢ MessageOwn dst .full sOut.msg) →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 50
        [.i64 epoch, .i64 msgTag, .i64 (statesTagWord sOut.state), .i64 sretPtr, .i64 esCap, .i64 x27]
        (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
         OptChainPBOwn m.Block (ab 0 + 0x60#64) .full stPb.chain ∗
         ptsToUninit (ab 0 + 0xb0#64) (0x550 - 0xb0) ∗
         ptsTo (ab 0 + 0x550#64) .full b0 ∗
         ptsTo (ab 0 + 0x560#64) .full (b1a ++ b1b) ∗
         ptsTo (ab 0 + 0x570#64) .full b2 ∗
         ptsToUninit (ab 0 + 0x576#64) 10 ∗
         OptEsSlotAt0c00 m.Block (ab 0) esCap x27 sOut.key ∗
         StatesBodyOwn m.Block (ab 0 + 0x590#64) .full sOut.state ∗
         ptsToUninit (ab 0 + 0x928#64) (0x1f20 - 0x928) ∗ R) := by
    intro b0 b1a b1b b2 hep hb0 hb1a hb1b hb2 hmsgRec
    subst hep
    -- Relocate StatesBodyOwn (0x590..0x928, 0x398B = 16 + 8 + 0x380)
    ir_sep_rw [relocatable_statesBodyOwn m.Block sOut.state (ab 0 + 0x590#64) (by bv_omega)]
    ir_exists sbBs; ir_exists sbH; ir_pure_left ⟨hsbLen, hsbRec⟩
    ir_sep_rw [ptsTo_split2 (ab 0 + 0x590#64) sbBs 24 0x380 hsbLen (by bv_omega)]
    ir_sep_rw [ptsTo_split2 (ab 0 + 0x590#64) (sbBs.take 24) 16 8 (by simp [hsbLen]) (by bv_omega)]
    -- Materialize OptEsSlotAt0c00 (0x580..0x590, 16B) uniformly
    have hes_body : ∀ (esBytes : List (BitVec 8)) (esH : SepProp),
        esBytes.length = 16 →
        ((ptsTo (ab 0 + 0x1bc0#64) .full esBytes ∗ esH) ⊢ |==>
          match sOut.key with
          | none => ⌜esCap = vecNoneNicheWord⌝ ∗ ptsToUninit (ab 0 + 0x1bc0#64) 16
          | some es =>
            ∃ₛ cap : Nat,
              ⌜esCap = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
                x27 ≠ 0#64 ∧ x27.toNat + cap ≤ 2 ^ 64⌝ ∗
              ptsToU64 (ab 0 + 0x1bc0#64) .full (BitVec.ofNat 64 es.secret.length) ∗
              ptsToU64 (ab 0 + 0x1bc8#64) .full es.epoch ∗
              (if cap = 0 then emp
               else ptsTo x27 .full es.secret ∗
                 ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗
                 m.Block x27 cap)) →
        IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 50
          [.i64 sOut.msg.epoch, .i64 msgTag, .i64 (statesTagWord sOut.state), .i64 sretPtr, .i64 esCap, .i64 x27]
          (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
           OptChainPBOwn m.Block (ab 0 + 0x60#64) .full stPb.chain ∗
           ptsToUninit (ab 0 + 0xb0#64) (0x550 - 0xb0) ∗
           ptsTo (ab 0 + 0x550#64) .full b0 ∗
           ptsTo (ab 0 + 0x560#64) .full (b1a ++ b1b) ∗
           ptsTo (ab 0 + 0x570#64) .full b2 ∗
           ptsToUninit (ab 0 + 0x576#64) 10 ∗
           ptsTo (ab 0 + 0x580#64) .full esBytes ∗ esH ∗
           ptsTo (ab 0 + 0x590#64) .full ((sbBs.take 24).take 16) ∗
           ptsTo (ab 0 + 0x590#64 + 16#64) .full ((sbBs.take 24).drop 16) ∗
           ptsTo (ab 0 + 0x590#64 + 24#64) .full (sbBs.drop 24) ∗ sbH ∗
           ptsToUninit (ab 0 + 0x928#64) (0x1f20 - 0x928) ∗ R) := by
      intro esBytes esH hesLen hesRec
      -- Split 0xb0..0x550 into: 0xb0..0x190, 0x190 (8), 0x198 (16), 0x1a8 (8), 0x1b0 (0x380), 0x530 (16), 0x540 (8), 0x548 (8)
      ir_sep_rw [ptsToUninit_split2 (ab 0 + 0xb0#64) 0xe0 0x3c0 (by decide)]
      have h_190 : ab 0 + OfNat.ofNat 0xb0 + OfNat.ofNat 0xe0 = ab 0 + 0x190#64 := by bv_omega
      rw [h_190]
      ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x190#64) 0x3a0 0x20 (by decide)]
      have h_530 : ab 0 + OfNat.ofNat 0x190 + OfNat.ofNat 0x3a0 = ab 0 + 0x530#64 := by bv_omega
      rw [h_530]
      ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x190#64) 32 0x380 (by decide)]
      have h_1b0 : ab 0 + OfNat.ofNat 0x190 + OfNat.ofNat 32 = ab 0 + 0x1b0#64 := by bv_omega
      rw [h_1b0]
      ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x190#64) 24 8 (by decide)]
      ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x190#64) 8 16 (by decide)]
      ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x530#64) 24 8 (by decide)]
      ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x530#64) 16 8 (by decide)]
      -- Split 0x928..0x1f20 into: 0x928..0x1bc0 (0x1298), 0x1bc0 (16), 0x1bd0..0x1d70 (0x1a0), 0x1d70 (48), 0x1da0..0x1f20 (0x180)
      ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x928#64) 0x1298 0x360 (by decide)]
      have h_1bc0 : ab 0 + OfNat.ofNat 0x928 + OfNat.ofNat 0x1298 = ab 0 + 0x1bc0#64 := by bv_omega
      rw [h_1bc0]
      ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x1bc0#64) 16 0x350 (by decide)]
      have h_1bd0 : ab 0 + OfNat.ofNat 0x1bc0 + OfNat.ofNat 16 = ab 0 + 0x1bd0#64 := by bv_omega
      rw [h_1bd0]
      ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x1bd0#64) 0x1a0 0x1b0 (by decide)]
      have h_1d70 : ab 0 + OfNat.ofNat 0x1bd0 + OfNat.ofNat 0x1a0 = ab 0 + 0x1d70#64 := by bv_omega
      rw [h_1d70]
      ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x1d70#64) 48 0x180 (by decide)]
      have h_1da0 : ab 0 + OfNat.ofNat 0x1d70 + OfNat.ofNat 48 = ab 0 + 0x1da0#64 := by bv_omega
      rw [h_1da0]
      -- Split 0x1d70 (48B) into: 8 + 1 + 1 + 16 + 16 + 6
      ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x1d70#64) 42 6 (by decide)]
      ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x1d70#64) 26 16 (by decide)]
      ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x1d70#64) 10 16 (by decide)]
      ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x1d70#64) 9 1 (by decide)]
      ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x1d70#64) 8 1 (by decide)]
      have h_5a8 : ab 0 + OfNat.ofNat 0x590 + OfNat.ofNat 24 = ab 0 + 0x5a8#64 := by bv_omega
      rw [h_5a8]
      -- Peek first word of OptChainPBOwn at 0x60
      have hch_step : ∀ (chW0 : BitVec 64) (chTail : List (BitVec 8)) (chH0 : SepProp),
          chTail.length = 72 →
          ((stPb.chain = none → chW0 = vecNoneNicheWord) ∧
           (∀ cPb, stPb.chain = some cPb → ∃ c : Nat, c * 112 < 2 ^ 63 ∧ chW0 = BitVec.ofNat 64 c)) →
          ((ptsToU64 (ab 0 + 0x60#64) .full chW0 ∗ ptsTo (ab 0 + 0x60#64 + 8#64) .full chTail ∗ chH0) ⊢
            OptChainPBOwn m.Block (ab 0 + 0x60#64) .full stPb.chain) →
          IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 50
            [.i64 sOut.msg.epoch, .i64 msgTag, .i64 (statesTagWord sOut.state), .i64 sretPtr, .i64 esCap, .i64 x27]
            (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
             ptsToU64 (ab 0 + 0x60#64) .full chW0 ∗ ptsTo (ab 0 + 0x60#64 + 8#64) .full chTail ∗ chH0 ∗
             ptsToUninit (ab 0 + 0xb0#64) 0xe0 ∗
             ptsToUninit (ab 0 + 0x190#64) 8 ∗
             ptsToUninit (ab 0 + 0x190#64 + 8#64) 16 ∗
             ptsToUninit (ab 0 + 0x190#64 + 24#64) 8 ∗
             ptsToUninit (ab 0 + 0x1b0#64) 0x380 ∗
             ptsToUninit (ab 0 + 0x530#64) 16 ∗
             ptsToUninit (ab 0 + 0x530#64 + 16#64) 8 ∗
             ptsToUninit (ab 0 + 0x530#64 + 24#64) 8 ∗
             ptsTo (ab 0 + 0x550#64) .full b0 ∗
             ptsTo (ab 0 + 0x560#64) .full (b1a ++ b1b) ∗
             ptsTo (ab 0 + 0x570#64) .full b2 ∗
             ptsToUninit (ab 0 + 0x576#64) 10 ∗
             ptsTo (ab 0 + 0x580#64) .full esBytes ∗ esH ∗
             ptsTo (ab 0 + 0x590#64) .full ((sbBs.take 24).take 16) ∗
             ptsTo (ab 0 + 0x590#64 + 16#64) .full ((sbBs.take 24).drop 16) ∗
             ptsTo (ab 0 + 0x5a8#64) .full (sbBs.drop 24) ∗ sbH ∗
             ptsToUninit (ab 0 + 0x928#64) 0x1298 ∗
             ptsToUninit (ab 0 + 0x1bc0#64) 16 ∗
             ptsToUninit (ab 0 + 0x1bd0#64) 0x1a0 ∗
             ptsToUninit (ab 0 + 0x1d70#64) 8 ∗
             ptsToUninit (ab 0 + 0x1d70#64 + 8#64) 1 ∗
             ptsToUninit (ab 0 + 0x1d70#64 + 9#64) 1 ∗
             ptsToUninit (ab 0 + 0x1d70#64 + 10#64) 16 ∗
             ptsToUninit (ab 0 + 0x1d70#64 + 26#64) 16 ∗
             ptsToUninit (ab 0 + 0x1d70#64 + 42#64) 6 ∗
             ptsToUninit (ab 0 + 0x1da0#64) 0x180 ∗ R) := by
        intro chW0 chTail chH0 _ hchW0 hchBack
        ir_enter; ir_steps
        ir_call (memcpyUninitSpec .full (sbBs.drop 24))
        · ir_steps
          have hsp_560 := ptsTo_split2 (ab 0 + 0x560#64) (b1a ++ b1b) 14 2 (by simp [hb1a, hb1b]) (by bv_omega)
          rw [List.take_left' hb1a, List.drop_left' hb1a] at hsp_560
          have hj_56e := ptsTo_join2 (ab 0 + 0x560#64 + 14#64) (ab 0 + 0x570#64) b1b b2 2 6 (by bv_omega) hb1b hb2 (by bv_omega)
          ir_sep_rw [hsp_560, hj_56e]
          ir_steps
          have hm530 : (ptsToUninit (ab 0 + 0x530#64) 16 ∗
              ptsToUninit (ab 0 + 0x530#64 + 16#64) 8 ∗
              ptsToUninit (ab 0 + 0x530#64 + 24#64) 8 ∗
              ptsToUninit (ab 0 + 0x550#64) 16 ∗ ptsToUninit (ab 0 + 0x560#64) 14 ∗
              ptsToUninit (ab 0 + 0x560#64 + 14#64) 8 ∗ ptsToUninit (ab 0 + 0x576#64) 10 ∗
              ptsToUninit (ab 0 + 0x580#64) 16 ∗ ptsToUninit (ab 0 + 0x590#64) 16 ∗
              ptsToUninit (ab 0 + 0x590#64 + 16#64) 8 ∗ ptsToUninit (ab 0 + 0x5a8#64) 0x380 ∗
              ptsToUninit (ab 0 + 0x928#64) 0x1298) ⊢
              ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) := by
            have j1 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x530#64 + 16#64) 16 8 rfl (by decide)
            have j2 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x530#64 + 24#64) 24 8 rfl (by decide)
            have j3 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x550#64) 32 16 (by bv_omega) (by decide)
            have j4 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x560#64) 48 14 (by bv_omega) (by decide)
            have j5 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x560#64 + 14#64) 62 8 (by bv_omega) (by decide)
            have j6 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x576#64) 70 10 (by bv_omega) (by decide)
            have j7 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x580#64) 80 16 (by bv_omega) (by decide)
            have j8 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x590#64) 96 16 (by bv_omega) (by decide)
            have j9 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x590#64 + 16#64) 112 8 (by bv_omega) (by decide)
            have j10 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x5a8#64) 120 0x380 (by bv_omega) (by decide)
            have j11 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x928#64) (120 + 0x380) 0x1298 (by bv_omega) (by decide)
            rw [← sepConj_assoc, j1, ← sepConj_assoc, j2, ← sepConj_assoc, j3, ← sepConj_assoc, j4,
                ← sepConj_assoc, j5, ← sepConj_assoc, j6, ← sepConj_assoc, j7, ← sepConj_assoc, j8,
                ← sepConj_assoc, j9, ← sepConj_assoc, j10, j11]
            exact Entails.rfl
          have hst_re : (ptsToU64 (ab 0 + 0x190#64) .full (statesTagWord sOut.state) ∗
              ptsTo (ab 0 + 0x190#64 + 8#64) .full ((sbBs.take 24).take 16) ∗
              ptsTo (ab 0 + 0x190#64 + 24#64) .full ((sbBs.take 24).drop 16) ∗
              ptsTo (ab 0 + 0x1b0#64) .full (sbBs.drop 24) ∗ sbH) ⊢
              StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state := by
            have j1 := ptsTo_join2 (ab 0 + 0x190#64 + 8#64) (ab 0 + 0x190#64 + 24#64)
              ((sbBs.take 24).take 16) ((sbBs.take 24).drop 16) 16 8 (by bv_omega)
              (by simp [hsbLen]) (by simp [hsbLen]) (by bv_omega)
            rw [List.take_append_drop] at j1
            have j2 := ptsTo_join2 (ab 0 + 0x190#64 + 8#64) (ab 0 + 0x1b0#64)
              (sbBs.take 24) (sbBs.drop 24) 24 0x380 (by bv_omega)
              (by simp [hsbLen]) (by simp [hsbLen]) (by bv_omega)
            rw [List.take_append_drop] at j2
            refine Entails.trans (by sep_perm : _ ⊢
              ptsToU64 (ab 0 + 0x190#64) .full (statesTagWord sOut.state) ∗
              (((ptsTo (ab 0 + 0x190#64 + 8#64) .full ((sbBs.take 24).take 16) ∗
                 ptsTo (ab 0 + 0x190#64 + 24#64) .full ((sbBs.take 24).drop 16)) ∗
                ptsTo (ab 0 + 0x1b0#64) .full (sbBs.drop 24)) ∗ sbH)) ?_
            rw [j1, j2]
            refine Entails.trans (sepConj_mono_right _ (hsbRec (ab 0 + 0x190#64 + 8#64) (by bv_omega))) ?_
            exact (statesOwn_iff_tag_and_body m.Block (ab 0 + 0x190#64) .full sOut.state (by bv_omega)).2
          have hmsg_re : (ptsToU64 (ab 0 + 0x1d70#64) .full sOut.msg.epoch ∗
              ptsToU8 (ab 0 + 0x1d70#64 + 8#64) .full (BitVec.truncate 8 msgTag) ∗
              ptsToU8 (ab 0 + 0x1d70#64 + 9#64) .full (BitVec.truncate 8 1#32) ∗
              ptsTo (ab 0 + 0x1d70#64 + 10#64) .full b0 ∗
              ptsTo (ab 0 + 0x1d70#64 + 26#64) .full b1a ∗
              ptsTo (ab 0 + 0x1d98#64) .full (b1b ++ b2)) ⊢
              MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg := by
            have ha1 : ab 0 + 0x1d98#64 = ab 0 + 0x1d70#64 + 0x28#64 := by bv_omega
            have h18 : BitVec.truncate 8 1#32 = 1#8 := rfl
            rw [ha1, h18]
            exact hmsgRec (ab 0 + 0x1d70#64) (by bv_omega)
          have hst_ch : stPb.chain = none ∨ ∃ cPb, stPb.chain = some cPb := by
            cases stPb.chain <;> simp
          rcases hst_ch with hoptCh | ⟨cPb, hoptCh⟩
          · have hw0 := hchW0.1 hoptCh; subst hw0
            ir_branch_bv hbr
            · ir_sep_rw [ptsToU64_eq_ptsTo (ab 0 + 0x190#64 + 24#64)]
              ir_sep_rw [ptsToU64_eq_ptsTo (ab 0 + 0x1d98#64)]
              repeat (rw [q16_roundtrip] <;> [skip; simp [hsbLen, hb0, hb1a, hb1b, hesLen]])
              repeat (rw [w64_roundtrip] <;> [skip; simp [hsbLen, hb1b, hb2]])
              ir_alloca_reclaim (ab 0 + 0x530#64), 16
              ir_alloca_reclaim (ab 0 + 0x530#64 + 16#64), 8
              ir_alloca_reclaim (ab 0 + 0x550#64), 16
              ir_alloca_reclaim (ab 0 + 0x560#64), 14
              ir_alloca_reclaim (ab 0 + 0x560#64 + 14#64), 8
              ir_alloca_reclaim (ab 0 + 0x580#64), 16
              ir_alloca_reclaim (ab 0 + 0x590#64), 16
              ir_alloca_reclaim (ab 0 + 0x590#64 + 16#64), 8
              ir_alloca_reclaim (ab 0 + 0x5a8#64), 0x380
              rw [List.take_left' hb1a]
              ir_sep_rw [hm530, hst_re, hmsg_re, hchBack, hesRec]
              rw [hoptCh]
              exact VDec.IR.IRReaches.conseq (by sep_perm) (hk60 hoptCh)
            · exfalso; simp [vecNoneNicheWord] at hbr
          · obtain ⟨chCap, hchCap, rfl⟩ := hchW0.2 cPb hoptCh
            ir_branch_bv hbr
            · exfalso
              have : (BitVec.ofNat 64 chCap + 1#64).toNat = 0 := by rw [of_decide_eq_true hbr]; rfl
              have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1] at this; omega
            · ir_sep_rw [ptsToU64_eq_ptsTo (ab 0 + 0x190#64 + 24#64)]
              ir_sep_rw [ptsToU64_eq_ptsTo (ab 0 + 0x1d98#64)]
              repeat (rw [q16_roundtrip] <;> [skip; simp [hsbLen, hb0, hb1a, hb1b, hesLen]])
              repeat (rw [w64_roundtrip] <;> [skip; simp [hsbLen, hb1b, hb2]])
              ir_alloca_reclaim (ab 0 + 0x530#64), 16
              ir_alloca_reclaim (ab 0 + 0x530#64 + 16#64), 8
              ir_alloca_reclaim (ab 0 + 0x550#64), 16
              ir_alloca_reclaim (ab 0 + 0x560#64), 14
              ir_alloca_reclaim (ab 0 + 0x560#64 + 14#64), 8
              ir_alloca_reclaim (ab 0 + 0x580#64), 16
              ir_alloca_reclaim (ab 0 + 0x590#64), 16
              ir_alloca_reclaim (ab 0 + 0x590#64 + 16#64), 8
              ir_alloca_reclaim (ab 0 + 0x5a8#64), 0x380
              rw [List.take_left' hb1a]
              ir_sep_rw [hm530, hst_re, hmsg_re, hchBack, hesRec]
              rw [hoptCh]
              exact VDec.IR.IRReaches.conseq (by dsimp only [OptChainPBOwn]; sep_perm) (hk51 cPb chCap hoptCh hchCap)
        · exact ⟨.full, sbBs.drop 24, rfl⟩
        · exact ⟨by simp [hsbLen], by bv_omega, by bv_omega⟩
      have hst_ch0 : stPb.chain = none ∨ ∃ cPb, stPb.chain = some cPb := by cases stPb.chain <;> simp
      rcases hst_ch0 with hoptCh | ⟨cPb, hoptCh⟩
      · rw [hoptCh]; dsimp only [OptChainPBOwn]
        ir_exists chTail; ir_pure_left ⟨hchBd, hchTail⟩
        exact VDec.IR.IRReaches.conseq (by sep_perm)
          (hch_step vecNoneNicheWord chTail emp hchTail
            ⟨fun _ => rfl, (fun _ h => by rw [hoptCh] at h; cases h)⟩
            (by rw [hoptCh]; unfold OptChainPBOwn; refine Entails.trans ?_ (sepExists_intro _ chTail)
                exact pure_sepConj_intro_left ⟨hchBd, hchTail⟩ (by sep_perm)))
      · rw [hoptCh]; dsimp only [OptChainPBOwn]
        ir_sep_rw [chainPB_reloc_with_word0 m.Block (ab 0 + 0x60#64) cPb (by bv_omega)]
        ir_exists chCap; ir_exists chTail; ir_exists chH0
        ir_pure_left ⟨hchCap, hchTail, hchRec⟩
        exact VDec.IR.IRReaches.conseq (by sep_perm)
          (hch_step (BitVec.ofNat 64 chCap) chTail chH0 hchTail
            ⟨(fun h => by rw [hoptCh] at h; cases h), (fun _ _ => ⟨chCap, hchCap, rfl⟩)⟩
            (by rw [hoptCh]; exact hchRec (ab 0 + 0x60#64) (by bv_omega)))
    have hkey0 : sOut.key = none ∨ ∃ es, sOut.key = some es := by cases sOut.key <;> simp
    rcases hkey0 with hkey | ⟨es, hkey⟩
    · rw [hkey]; dsimp only [OptEsSlotAt0c00]; ir_pure_left hesCap
      ir_materialize_uninit (ab 0 + 0x580#64), esBytes, hesLen
      exact VDec.IR.IRReaches.conseq (by sep_perm) (hes_body esBytes emp hesLen (by
        rw [hkey]; dsimp only
        refine Entails.trans (by sep_perm) (Entails.trans (ptsTo_full_to_uninit_len (ab 0 + 0x1bc0#64) esBytes 16 hesLen) ?_)
        exact bupd_mono (pure_sepConj_intro_left hesCap Entails.rfl)))
    · rw [hkey]; dsimp only [OptEsSlotAt0c00]
      ir_exists cap; ir_pure_left ⟨hesCap, hle, hlt, hnz, hbnd⟩
      have hj_es := ptsTo_join2 (ab 0 + 0x580#64) (ab 0 + 0x588#64)
        (leBytes64 (BitVec.ofNat 64 es.secret.length)) (leBytes64 es.epoch) 8 8
        (by bv_omega) rfl rfl (by bv_omega)
      ir_sep_rw [hj_es]
      exact VDec.IR.IRReaches.conseq (by sep_perm)
        (hes_body (leBytes64 (BitVec.ofNat 64 es.secret.length) ++ leBytes64 es.epoch)
          (if cap = 0 then emp else ptsTo x27 .full es.secret ∗
            ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗ m.Block x27 cap)
          (by simp [leBytes64]) (by
            rw [hkey]; dsimp only
            refine Entails.trans ?_ (bupd_intro _)
            have hsp := ptsTo_split2 (ab 0 + 0x1bc0#64)
              (leBytes64 (BitVec.ofNat 64 es.secret.length) ++ leBytes64 es.epoch) 8 8 (by simp [leBytes64]) (by bv_omega)
            rw [List.take_left' (by simp [leBytes64]), List.drop_left' (by simp [leBytes64])] at hsp
            have ha : ab 0 + 0x1bc0#64 + 8#64 = ab 0 + 0x1bc8#64 := by bv_omega
            rw [ha] at hsp; rw [hsp]
            refine Entails.trans ?_ (sepExists_intro _ cap)
            exact pure_sepConj_intro_left ⟨hesCap, hle, hlt, hnz, hbnd⟩ (by sep_perm)))
  -- Now unpack MsgSlotAt0c00 (7 cases) using ir_materialize_uninit and call hbody!
  unfold MsgSlotAt0c00; ir_pure_left hep
  rcases sOut with ⟨msg, key, st⟩
  rcases msg with ⟨ep, pay⟩
  dsimp only at hep hbody ⊢
  cases pay with
  | none =>
    dsimp only; ir_pure_left htag
    ir_materialize_uninit (ab 0 + 0x550#64), bs, hbs
    have hsp1 := ptsTo_split2 (ab 0 + 0x550#64) bs 16 22 hbs (by bv_omega)
    have hsp2 := ptsTo_split2 (ab 0 + 0x560#64) (bs.drop 16) 16 6 (by simp [hbs]) (by bv_omega)
    have ha1 : ab 0 + 0x550#64 + 16#64 = ab 0 + 0x560#64 := by bv_omega
    have ha2 : ab 0 + 0x560#64 + 16#64 = ab 0 + 0x570#64 := by bv_omega
    rw [ha1] at hsp1; rw [ha2] at hsp2
    ir_sep_rw [hsp1, hsp2]
    let b0 := bs.take 16
    let b1 := (bs.drop 16).take 16
    let b1a := b1.take 14
    let b1b := b1.drop 14
    let b2 := (bs.drop 16).drop 16
    have hcat1 : (bs.drop 16).take 16 = b1a ++ b1b := (List.take_append_drop 14 b1).symm
    rw [hcat1]
    refine VDec.IR.IRReaches.conseq (by sep_perm)
      (hbody b0 b1a b1b b2 hep (by simp [b0, hbs]) (by simp [b1a, b1, hbs])
        (by simp [b1b, b1, hbs]) (by simp [b2, hbs]) fun dst hdst => by
          rw [htag]; unfold MessageOwn; dsimp only
          have hj1 := ptsTo_join2 (dst + 9#64) (dst + 0x0a#64) [1#8] b0 1 16 (by bv_omega) rfl (by simp [b0, hbs]) (by bv_omega)
          have hj2 := ptsTo_join2 (dst + 9#64) (dst + 0x1a#64) ([1#8] ++ b0) b1a 17 14 (by bv_omega)
            (by simp [b0, hbs]) (by simp [b1a, b1, hbs]) (by bv_omega)
          have hj3 := ptsTo_join2 (dst + 9#64) (dst + 0x28#64) (([1#8] ++ b0) ++ b1a) (b1b ++ b2) 31 8 (by bv_omega)
            (by simp [b0, b1a, b1, hbs]) (by simp [b1b, b1, b2, hbs]) (by bv_omega)
          refine pure_sepConj_intro_left hdst ?_
          refine Entails.trans (by sep_perm : _ ⊢
            ptsToU64 dst .full ep ∗ ptsToU8 (dst + 8#64) .full 0#8 ∗
            (((ptsTo (dst + 9#64) .full [1#8] ∗ ptsTo (dst + 0x0a#64) .full b0) ∗
              ptsTo (dst + 0x1a#64) .full b1a) ∗ ptsTo (dst + 0x28#64) .full (b1b ++ b2))) ?_
          rw [hj1, hj2, hj3]
          refine sepConj_mono_right _ ?_
          refine Entails.trans ?_ (sepExists_intro _ ((([1#8] ++ b0) ++ b1a) ++ (b1b ++ b2)))
          exact pure_sepConj_intro_left (by simp [b0, b1a, b1b, b1, b2, hbs]) Entails.rfl)
  | ct1Ack b =>
    dsimp only; ir_pure_left htag
    ir_materialize_uninit (ab 0 + 0x550#64), bs, hbs
    have hsp1 := ptsTo_split2 (ab 0 + 0x550#64) bs 16 22 hbs (by bv_omega)
    have hsp2 := ptsTo_split2 (ab 0 + 0x560#64) (bs.drop 16) 16 6 (by simp [hbs]) (by bv_omega)
    have ha1 : ab 0 + 0x550#64 + 16#64 = ab 0 + 0x560#64 := by bv_omega
    have ha2 : ab 0 + 0x560#64 + 16#64 = ab 0 + 0x570#64 := by bv_omega
    rw [ha1] at hsp1; rw [ha2] at hsp2
    ir_sep_rw [hsp1, hsp2]
    let b0 := bs.take 16
    let b1 := (bs.drop 16).take 16
    let b1a := b1.take 14
    let b1b := b1.drop 14
    let b2 := (bs.drop 16).drop 16
    have hcat1 : (bs.drop 16).take 16 = b1a ++ b1b := (List.take_append_drop 14 b1).symm
    rw [hcat1]
    refine VDec.IR.IRReaches.conseq (by sep_perm)
      (hbody b0 b1a b1b b2 hep (by simp [b0, hbs]) (by simp [b1a, b1, hbs])
        (by simp [b1b, b1, hbs]) (by simp [b2, hbs]) fun dst hdst => by
          rw [htag]; unfold MessageOwn; dsimp only
          have hj1 := ptsTo_join2 (dst + 9#64) (dst + 0x0a#64) [1#8] b0 1 16 (by bv_omega) rfl (by simp [b0, hbs]) (by bv_omega)
          have hj2 := ptsTo_join2 (dst + 9#64) (dst + 0x1a#64) ([1#8] ++ b0) b1a 17 14 (by bv_omega)
            (by simp [b0, hbs]) (by simp [b1a, b1, hbs]) (by bv_omega)
          have hj3 := ptsTo_join2 (dst + 9#64) (dst + 0x28#64) (([1#8] ++ b0) ++ b1a) (b1b ++ b2) 31 8 (by bv_omega)
            (by simp [b0, b1a, b1, hbs]) (by simp [b1b, b1, b2, hbs]) (by bv_omega)
          refine pure_sepConj_intro_left hdst ?_
          refine Entails.trans (by sep_perm : _ ⊢
            ptsToU64 dst .full ep ∗ ptsToU8 (dst + 8#64) .full 4#8 ∗
            (((ptsTo (dst + 9#64) .full [1#8] ∗ ptsTo (dst + 0x0a#64) .full b0) ∗
              ptsTo (dst + 0x1a#64) .full b1a) ∗ ptsTo (dst + 0x28#64) .full (b1b ++ b2))) ?_
          rw [hj1, hj2, hj3]
          refine sepConj_mono_right _ ?_
          refine Entails.trans ?_ (sepExists_intro _ ((([1#8] ++ b0) ++ b1a) ++ (b1b ++ b2)))
          exact pure_sepConj_intro_left (by simp [b0, b1a, b1b, b1, b2, hbs]) Entails.rfl)
  | hdr c | ek c | ekCt1Ack c | ct1 c | ct2 c =>
    all_goals
      dsimp only; ir_pure_left htag
      dsimp only [ChunkOwn]; ir_pure_left hcbd
      ir_materialize_uninit (ab 0 + 0x572#64), p1, hp1
      have h32 : (c : Chunk).data.toList.length = 32 := (c : Chunk).data.toList_length
      have hsp := ptsTo_split2 (ab 0 + 0x550#64) (c : Chunk).data.toList 16 16 h32 (by bv_omega)
      have ha1 : ab 0 + 0x550#64 + 16#64 = ab 0 + 0x560#64 := by bv_omega
      have ha2 : ab 0 + 0x550#64 + 0x20#64 = ab 0 + 0x570#64 := by bv_omega
      rw [ha1] at hsp; rw [ha2]
      have hj2 := ptsTo_join2 (ab 0 + 0x570#64) (ab 0 + 0x572#64) (leBytes16 (c : Chunk).index) p1 2 4
        (by bv_omega) rfl hp1 (by bv_omega)
      ir_sep_rw [hsp, hj2]
      let b0 := (c : Chunk).data.toList.take 16
      let b1 := (c : Chunk).data.toList.drop 16
      let b1a := b1.take 14
      let b1b := b1.drop 14
      have hcat1 : (c : Chunk).data.toList.drop 16 = b1a ++ b1b := (List.take_append_drop 14 b1).symm
      rw [hcat1]
      refine VDec.IR.IRReaches.conseq (by sep_perm)
        (hbody b0 b1a b1b (leBytes16 (c : Chunk).index ++ p1) hep
          (by simp [b0, h32]) (by simp [b1a, b1, h32]) (by simp [b1b, b1, h32]) (by simp [leBytes16, hp1])
          fun dst hdst => by
            rw [htag]; unfold MessageOwn; dsimp only
            refine pure_sepConj_intro_left hdst (sepConj_mono_right _ ?_)
            refine Entails.trans ?_ (sepExists_intro _ [1#8])
            refine Entails.trans ?_ (sepExists_intro _ p1)
            refine pure_sepConj_intro_left ⟨rfl, hp1⟩ ?_
            have hsp_a := ptsTo_split2 (dst + 0x28#64) ((b1b ++ leBytes16 (c : Chunk).index) ++ p1) 4 4
              (by simp [b1b, b1, h32, leBytes16, hp1]) (by bv_omega)
            rw [List.take_left' (by simp [b1b, b1, h32, leBytes16]),
                List.drop_left' (by simp [b1b, b1, h32, leBytes16])] at hsp_a
            have hsp_b := ptsTo_split2 (dst + 0x28#64) (b1b ++ leBytes16 (c : Chunk).index) 2 2
              (by simp [b1b, b1, h32, leBytes16]) (by bv_omega)
            rw [List.take_left' (by simp [b1b, b1, h32]), List.drop_left' (by simp [b1b, b1, h32])] at hsp_b
            have hj_c1 := ptsTo_join2 (dst + 0x0a#64) (dst + 0x1a#64) b0 b1a 16 14 (by bv_omega)
              (by simp [b0, h32]) (by simp [b1a, b1, h32]) (by bv_omega)
            have hj_c2 := ptsTo_join2 (dst + 0x0a#64) (dst + 0x28#64) (b0 ++ b1a) b1b 30 2 (by bv_omega)
              (by simp [b0, b1a, b1, h32]) (by simp [b1b, b1, h32]) (by bv_omega)
            have hcat_c : (b0 ++ b1a) ++ b1b = (c : Chunk).data.toList := by
              rw [List.append_assoc, ← hcat1]; exact List.take_append_drop 16 (c : Chunk).data.toList
            rw [← List.append_assoc, hsp_a, hsp_b]
            have hx1 : dst + 0x28#64 + 4#64 = dst + 0x2c#64 := by bv_omega
            have hx2 : dst + 0x28#64 + 2#64 = dst + 0x0a#64 + 0x20#64 := by bv_omega
            rw [hx1, hx2]; unfold ChunkOwn
            have hchunk : (ptsTo (dst + 0x0a#64) .full b0 ∗ ptsTo (dst + 0x1a#64) .full b1a ∗
                ptsTo (dst + 0x28#64) .full b1b) ⊢ ptsTo (dst + 0x0a#64) .full (c : Chunk).data.toList := by
              rw [← sepConj_assoc, hj_c1, hj_c2, hcat_c]; exact Entails.rfl
            have hu8 : ptsToU8 (dst + 9#64) .full 1#8 = ptsTo (dst + 9#64) .full [1#8] := rfl
            have hu16 : ptsTo (dst + 0x0a#64 + 0x20#64) .full (leBytes16 (c : Chunk).index) =
                ptsToU16 (dst + 0x0a#64 + 0x20#64) .full (c : Chunk).index := rfl
            rw [hu8, hu16]
            refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
            refine Entails.trans (by sep_perm : _ ⊢
              ((ptsTo (dst + 0x0a#64) .full b0 ∗ ptsTo (dst + 0x1a#64) .full b1a ∗
                ptsTo (dst + 0x28#64) .full b1b) ∗
               ptsToU16 (dst + 0x0a#64 + 0x20#64) .full (c : Chunk).index) ∗
              ptsTo (dst + 0x2c#64) .full p1) ?_
            refine sepConj_mono_left _ ?_
            exact Entails.trans (sepConj_mono_left _ hchunk) (pure_sepConj_intro_left (by bv_omega) Entails.rfl))

/-! ## 5. Top-Level Chain Entry Points (`b50_chain_ok` & `b50_chain_panic`) -/

private theorem merge_uninit_frame (ab0 : BitVec 64) :
    (ptsToUninit ab0 0x30 ∗ ptsToUninit (ab0 + 0x30#64) 0x30 ∗ ptsToUninit (ab0 + 0x60#64) 0x50 ∗
     ptsToUninit (ab0 + 0xb0#64) (0x190 - 0xb0) ∗ ptsToUninit (ab0 + 0x190#64) 0x3a0 ∗
     ptsToUninit (ab0 + 0x530#64) (0x1bc0 - 0x530) ∗ ptsToUninit (ab0 + 0x1bc0#64) 16 ∗
     ptsToUninit (ab0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ ptsToUninit (ab0 + 0x1d70#64) 48 ∗
     ptsToUninit (ab0 + 0x1da0#64) (0x1f20 - 0x1da0)) ⊢ ptsToUninit ab0 0x1f20 := by
  have j1 := ptsToUninit_join2 ab0 (ab0 + 0x30#64) 0x30 0x30 rfl (by decide)
  have j2 := ptsToUninit_join2 ab0 (ab0 + 0x60#64) 0x60 0x50 (by bv_omega) (by decide)
  have j3 := ptsToUninit_join2 ab0 (ab0 + 0xb0#64) 0xb0 (0x190 - 0xb0) (by bv_omega) (by decide)
  have j4 := ptsToUninit_join2 ab0 (ab0 + 0x190#64) 0x190 0x3a0 (by bv_omega) (by decide)
  have j5 := ptsToUninit_join2 ab0 (ab0 + 0x530#64) 0x530 (0x1bc0 - 0x530) (by bv_omega) (by decide)
  have j6 := ptsToUninit_join2 ab0 (ab0 + 0x1bc0#64) 0x1bc0 16 (by bv_omega) (by decide)
  have j7 := ptsToUninit_join2 ab0 (ab0 + 0x1bd0#64) 0x1bd0 (0x1d70 - 0x1bd0) (by bv_omega) (by decide)
  have j8 := ptsToUninit_join2 ab0 (ab0 + 0x1d70#64) 0x1d70 48 (by bv_omega) (by decide)
  have j9 := ptsToUninit_join2 ab0 (ab0 + 0x1da0#64) 0x1da0 (0x1f20 - 0x1da0) (by bv_omega) (by decide)
  rw [← sepConj_assoc, j1, ← sepConj_assoc, j2, ← sepConj_assoc, j3, ← sepConj_assoc, j4,
      ← sepConj_assoc, j5, ← sepConj_assoc, j6, ← sepConj_assoc, j7, ← sepConj_assoc, j8, j9]
  exact Entails.rfl

private theorem messageOwn_to_uninit (ptr : BitVec 64) (msg : Message spqrPolyApi) :
    MessageOwn ptr .full msg ⊢ |==> ptsToUninit ptr 48 := by
  unfold MessageOwn; apply pure_sepConj_elim_left; intro hbd
  rcases msg with ⟨ep, pay⟩
  cases pay with
  | none | ct1Ack _ =>
    all_goals
      dsimp only
      rw [sepConj_comm (ptsToU64 ptr .full ep), sepExists_sepConj_left]
      apply sepExists_elim; intro pad
      rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hpad
      have hm1 := ptsToUninit_join2 ptr (ptr + 8#64) 8 1 rfl (by decide)
      have hm2 := ptsToUninit_join2 ptr (ptr + 9#64) 9 39 (by bv_omega) (by decide)
      have hu8 : ∀ b : BitVec 8, ptsToU8 (ptr + 8#64) .full b ⊢ |==> ptsToUninit (ptr + 8#64) 1 := fun _ => by
        unfold ptsToU8; exact ptsTo_full_to_uninit_len _ _ 1 rfl
      refine Entails.trans (sepConj_mono (sepConj_mono (hu8 _) (ptsTo_full_to_uninit_len _ pad 39 hpad)) (ptsToU64_to_uninit _ _)) ?_
      refine Entails.trans (sepConj_mono_left _ (bupd_sepConj _ _)) ?_
      refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
      refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit ptr 8 ∗ ptsToUninit (ptr + 8#64) 1) ∗ ptsToUninit (ptr + 9#64) 39) ?_
      rw [hm1, hm2]; exact Entails.rfl
  | hdr c | ek c | ekCt1Ack c | ct1 c | ct2 c =>
    all_goals
      dsimp only [ChunkOwn]
      rw [sepConj_comm (ptsToU64 ptr .full ep), sepExists_sepConj_left]
      apply sepExists_elim; intro p0
      rw [sepExists_sepConj_left]
      apply sepExists_elim; intro p1
      rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hp0, hp1⟩
      have hu8 : ∀ b : BitVec 8, ptsToU8 (ptr + 8#64) .full b ⊢ |==> ptsToUninit (ptr + 8#64) 1 := fun _ => by
        unfold ptsToU8; exact ptsTo_full_to_uninit_len _ _ 1 rfl
      have hu16 : ptsToU16 (ptr + 0x0a#64 + 0x20#64) .full (c : Chunk).index ⊢ |==> ptsToUninit (ptr + 0x0a#64 + 0x20#64) 2 := by
        unfold ptsToU16; exact ptsTo_full_to_uninit_len _ _ 2 (by simp [leBytes16])
      have hm1 := ptsToUninit_join2 ptr (ptr + 8#64) 8 1 rfl (by decide)
      have hm2 := ptsToUninit_join2 ptr (ptr + 9#64) 9 1 (by bv_omega) (by decide)
      have hm3 := ptsToUninit_join2 ptr (ptr + 0x0a#64) 10 32 (by bv_omega) (by decide)
      have hm4 := ptsToUninit_join2 ptr (ptr + 0x0a#64 + 0x20#64) 42 2 (by bv_omega) (by decide)
      have hm5 := ptsToUninit_join2 ptr (ptr + 0x2c#64) 44 4 (by bv_omega) (by decide)
      refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
        (pure_sepConj_elim_left fun _ => Entails.rfl))))) ?_
      refine Entails.trans (sepConj_mono (sepConj_mono (hu8 _)
        (sepConj_mono (ptsTo_full_to_uninit_len _ p0 1 hp0)
          (sepConj_mono (sepConj_mono (ptsTo_full_to_uninit_len _ (c : Chunk).data.toList 32 (c : Chunk).data.toList_length) hu16)
            (ptsTo_full_to_uninit_len _ p1 4 hp1))))
        (ptsToU64_to_uninit _ _)) ?_
      refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (bupd_sepConj _ _))))) ?_
      refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _)))) ?_
      refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ (bupd_sepConj _ _))) ?_
      refine Entails.trans (sepConj_mono_left _ (bupd_sepConj _ _)) ?_
      refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
      refine Entails.trans (by sep_perm : _ ⊢
        ((((ptsToUninit ptr 8 ∗ ptsToUninit (ptr + 8#64) 1) ∗ ptsToUninit (ptr + 9#64) 1) ∗
           ptsToUninit (ptr + 0x0a#64) 32) ∗ ptsToUninit (ptr + 0x0a#64 + 0x20#64) 2) ∗
        ptsToUninit (ptr + 0x2c#64) 4) ?_
      rw [hm1, hm2, hm3, hm4, hm5]; exact Entails.rfl

set_option maxHeartbeats 600000 in
/-- Shared `B51` (`Chain::from_pb`): copies `ChainPBOwn` from `0x60..0xb0` to `0x590..0x5e0`,
calls `#19` (`Chain::from_pb`), and branches to `B65 -> B66` (error) or `B52 -> B53 -> B56` (ok). -/
private theorem b51_from_pb_core {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (cPb : ChainPB) (chCap : Nat) (_hchCap : chCap * 112 < 2 ^ 63)
    (sOut : V1Send spqrPolyApi (spqrAuthApi F))
    (optVn : Option VersionNegotiationPB) (esCap x27 sretPtr : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk66 : ∀ (err : Error) (errBs : List (BitVec 8)),
      Chain.fromPb cPb = .error err → SpqrErrorBytesMatch errBs err →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 66
        [.i64 sretPtr, .v128 (word128OfBytesLE (errBs.take 16) 0), .i64 (word64OfBytesLE (errBs.drop 16) 0),
         .i64 esCap, .i64 x27, .i64 (BitVec.ofNat 64 chCap)]
        (errPayloadProp err errBs ∗
         OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗
         ptsToUninit (ab 0 + 0x60#64) 0x50 ∗
         ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
         StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
         ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗
         (match sOut.key with
          | none => ⌜esCap = vecNoneNicheWord⌝ ∗ ptsToUninit (ab 0 + 0x1bc0#64) 16
          | some es =>
            ∃ₛ cap : Nat,
              ⌜esCap = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
                x27 ≠ 0#64 ∧ x27.toNat + cap ≤ 2 ^ 64⌝ ∗
              ptsToU64 (ab 0 + 0x1bc0#64) .full (BitVec.ofNat 64 es.secret.length) ∗
              ptsToU64 (ab 0 + 0x1bc8#64) .full es.epoch ∗
              (if cap = 0 then emp else ptsTo x27 .full es.secret ∗
                ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗ m.Block x27 cap)) ∗
         ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗
         MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗
         ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ m.Heap pa sa ∗ R))
    (hk56 : ∀ (ch0 ch1 : Chain) (pa1 sa1 dropCap : Nat) (dropFlag : BitVec 64),
      Chain.fromPb cPb = .ok ch0 →
      (match sOut.key with
       | none => ch1 = ch0
       | some es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1) →
      pa - (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length) ≤ pa1 →
      sa - (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length) ≤ sa1 →
      (dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64 ∨ dropCap < 2 ^ 63) →
      (dropFlag.toNat % 2 = 1 → dropCap ≠ 0 → BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64 → x27 ≠ 0#64) →
      (dropFlag.toNat % 2 = 1 → dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64) →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 56
        [.i64 sOut.msg.epoch, .i64 sretPtr, .i64 dropFlag, .i64 (BitVec.ofNat 64 chCap),
         .i64 (BitVec.ofNat 64 dropCap), .i64 x27]
        (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗
         ptsToUninit (ab 0 + 0x60#64) 0x50 ∗
         ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
         StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
         ptsToUninit (ab 0 + 0x530#64) 0x60 ∗
         ChainOwn m.Block (ab 0 + 0x590#64) .full ch1 ∗
         ptsToUninit (ab 0 + 0x590#64 + 0x58#64) (0x1bc0 - (0x590 + 0x58)) ∗
         ptsToUninit (ab 0 + 0x1bc0#64) 16 ∗
         ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗
         MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗
         ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ m.Heap pa1 sa1 ∗ R))
    (hadd_ok : ∀ ch0, Chain.fromPb cPb = .ok ch0 →
      (∃ ch1, match sOut.key with
        | none => ch1 = ch0
        | some es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1 ∧ (ch0.links.length + 1) * 112 ≤ MAX_MALLOC_REQ) ∧
      sOut.msg.epoch ≠ 0#64 ∧
      (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length) ≤ pa ∧
      (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length) ≤ sa) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 51
      [.i64 sretPtr, .i64 esCap, .i64 x27, .i64 sOut.msg.epoch, .i64 (BitVec.ofNat 64 chCap)]
      (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗
       OptChainPBOwn m.Block (ab 0 + 0x60#64) .full (some cPb) ∗
       ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
       StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
       ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗
       (match sOut.key with
        | none => ⌜esCap = vecNoneNicheWord⌝ ∗ ptsToUninit (ab 0 + 0x1bc0#64) 16
        | some es =>
          ∃ₛ cap : Nat,
            ⌜esCap = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
              x27 ≠ 0#64 ∧ x27.toNat + cap ≤ 2 ^ 64⌝ ∗
            ptsToU64 (ab 0 + 0x1bc0#64) .full (BitVec.ofNat 64 es.secret.length) ∗
            ptsToU64 (ab 0 + 0x1bc8#64) .full es.epoch ∗
            (if cap = 0 then emp else ptsTo x27 .full es.secret ∗
              ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗ m.Block x27 cap)) ∗
       ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗
       MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗
       ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ m.Heap pa sa ∗ R) := by
  ir_sep_rw [relocatable_optChainPBOwn m.Block (some cPb) (ab 0 + 0x60#64) (by bv_omega)]
  ir_exists cpBs; ir_exists cpH; ir_pure_left ⟨hcpLen, hcpRec⟩
  -- Split cpBs (80B) into 5x16B at 0x60..0xb0
  ir_sep_rw [ptsTo_split2 (ab 0 + 0x60#64) cpBs 64 16 hcpLen (by bv_omega)]
  ir_sep_rw [ptsTo_split2 (ab 0 + 0x60#64) (cpBs.take 64) 48 16 (by simp [hcpLen]) (by bv_omega)]
  ir_sep_rw [ptsTo_split2 (ab 0 + 0x60#64) ((cpBs.take 64).take 48) 32 16 (by simp [hcpLen]) (by bv_omega)]
  ir_sep_rw [ptsTo_split2 (ab 0 + 0x60#64) (((cpBs.take 64).take 48).take 32) 16 16 (by simp [hcpLen]) (by bv_omega)]
  -- Split 0x530..0x1bc0 into 0x530 (0x60) + 0x590 (0x50 = 5x16) + 0x5e0..0xd40 + 0xd40 (0x50) + 0xd90..0xde0 (0x50) +
  --   0xde0 (0x40) + 0xe20 (0x10) + 0xe30..0x1060 + 0x1060 (24 = 16+8) + 0x1078..0x1260 + 0x1260 (0x58) + 0x12b8..0x1bc0
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x530#64) (ab 0 + 0x590#64) 0x60 (0x1bc0 - 0x590) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x590#64) (ab 0 + 0x5e0#64) 0x50 (0x1bc0 - 0x5e0) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x5e0#64) (ab 0 + 0xd40#64) (0xd40 - 0x5e0) (0x1bc0 - 0xd40) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0xd40#64) (ab 0 + 0xd90#64) 0x50 (0x1bc0 - 0xd90) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0xd90#64) (ab 0 + 0xde0#64) 0x50 (0x1bc0 - 0xde0) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0xde0#64) (ab 0 + 0xe20#64) 0x40 (0x1bc0 - 0xe20) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0xe20#64) (ab 0 + 0xe30#64) 0x10 (0x1bc0 - 0xe30) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0xe30#64) (ab 0 + 0x1060#64) (0x1060 - 0xe30) (0x1bc0 - 0x1060) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1060#64) (ab 0 + 0x1078#64) 24 (0x1bc0 - 0x1078) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1078#64) (ab 0 + 0x1260#64) (0x1260 - 0x1078) (0x1bc0 - 0x1260) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1260#64) (ab 0 + 0x12b8#64) 0x58 (0x1bc0 - 0x12b8) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x590#64) 64 16 (by decide)]
  ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x590#64) 48 16 (by decide)]
  ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x590#64) 32 16 (by decide)]
  ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x590#64) 16 16 (by decide)]
  ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x1060#64) 16 8 (by decide)]
  ir_enter; ir_steps
  repeat (rw [q16_roundtrip] <;> [skip; simp [hcpLen]])
  -- Reclaim 0x60..0xb0 (5x16 -> 0x50) and pack ChainPBOwn at 0x590..0x5e0
  ir_alloca_reclaim (ab 0 + 0x60#64), 16
  ir_alloca_reclaim (ab 0 + 0x60#64 + 16#64), 16
  ir_alloca_reclaim (ab 0 + 0x60#64 + 32#64), 16
  ir_alloca_reclaim (ab 0 + 0x60#64 + 48#64), 16
  ir_alloca_reclaim (ab 0 + 0x60#64 + 64#64), 16
  ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x60#64) (ab 0 + 0x60#64 + 16#64) 16 16 rfl (by decide)]
  ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x60#64) (ab 0 + 0x60#64 + 32#64) 32 16 rfl (by decide)]
  ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x60#64) (ab 0 + 0x60#64 + 48#64) 48 16 rfl (by decide)]
  ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x60#64) (ab 0 + 0x60#64 + 64#64) 64 16 rfl (by decide)]
  have hcp_590 : (ptsTo (ab 0 + 0x590#64) .full ((((cpBs.take 64).take 48).take 32).take 16) ∗
      ptsTo (ab 0 + 0x590#64 + 16#64) .full ((((cpBs.take 64).take 48).take 32).drop 16) ∗
      ptsTo (ab 0 + 0x590#64 + 32#64) .full (((cpBs.take 64).take 48).drop 32) ∗
      ptsTo (ab 0 + 0x590#64 + 48#64) .full ((cpBs.take 64).drop 48) ∗
      ptsTo (ab 0 + 0x590#64 + 64#64) .full (cpBs.drop 64) ∗ cpH) ⊢
      ChainPBOwn m.Block (ab 0 + 0x590#64) .full cPb := by
    have j1 := ptsTo_join2 (ab 0 + 0x590#64) (ab 0 + 0x590#64 + 16#64)
      ((((cpBs.take 64).take 48).take 32).take 16) ((((cpBs.take 64).take 48).take 32).drop 16) 16 16 rfl
      (by simp [hcpLen]) (by simp [hcpLen]) (by bv_omega)
    rw [List.take_append_drop] at j1
    have j2 := ptsTo_join2 (ab 0 + 0x590#64) (ab 0 + 0x590#64 + 32#64)
      (((cpBs.take 64).take 48).take 32) (((cpBs.take 64).take 48).drop 32) 32 16 rfl
      (by simp [hcpLen]) (by simp [hcpLen]) (by bv_omega)
    rw [List.take_append_drop] at j2
    have j3 := ptsTo_join2 (ab 0 + 0x590#64) (ab 0 + 0x590#64 + 48#64)
      ((cpBs.take 64).take 48) ((cpBs.take 64).drop 48) 48 16 rfl
      (by simp [hcpLen]) (by simp [hcpLen]) (by bv_omega)
    rw [List.take_append_drop] at j3
    have j4 := ptsTo_join2 (ab 0 + 0x590#64) (ab 0 + 0x590#64 + 64#64)
      (cpBs.take 64) (cpBs.drop 64) 64 16 rfl
      (by simp [hcpLen]) (by simp [hcpLen]) (by bv_omega)
    rw [List.take_append_drop] at j4
    rw [← sepConj_assoc, j1, ← sepConj_assoc, j2, ← sepConj_assoc, j3, ← sepConj_assoc, j4]
    exact hcpRec (ab 0 + 0x590#64) (by bv_omega)
  ir_sep_rw [hcp_590]
  ir_call (VDec.Lift.abiCallSpecSret 1 0 (chainFromPbSpec m.Heap m.Block (ab 0 + 0x590#64) (ab 0 + 0x1260#64)
    cPb pa sa m.freeStackNeed))
  · cases hfp : Chain.fromPb cPb with
    | error err =>
      dsimp only [ChainResultOwn]
      ir_exists tail56; ir_pure_left ⟨_, htail56⟩
      ir_sep_rw [spqrErrorOwn_eq]
      ir_exists errBs; ir_pure_left ⟨_, herrBs⟩
      have herrLen : errBs.length = 24 := herrBs.1
      ir_sep_rw [ptsTo_split2 (ab 0 + 0x1260#64 + 8#64) errBs 16 8 herrLen (by bv_omega)]
      ir_steps
      ir_branch_bv hbr
      · -- B65 -> B66
        ir_alloca_reclaim (ab 0 + 0x1260#64), 8
        ir_alloca_reclaim (ab 0 + 0x1260#64 + 8#64), 16
        ir_alloca_reclaim (ab 0 + 0x1260#64 + 8#64 + 16#64), 8
        ir_alloca_reclaim (ab 0 + 0x1260#64 + 0x20#64), 56
        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1260#64 + 8#64) 8 16 rfl (by decide)]
        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1260#64 + 8#64 + 16#64) 24 8 (by bv_omega) (by decide)]
        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1260#64 + 0x20#64) 32 56 (by bv_omega) (by decide)]
        ir_enter; ir_steps
        ir_alloca_reclaim (ab 0 + 0x1060#64), 16
        ir_alloca_reclaim (ab 0 + 0x1060#64 + 16#64), 8
        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1060#64) (ab 0 + 0x1060#64 + 16#64) 16 8 rfl (by decide)]
        -- Rejoin 0x530..0x1bc0
        have hm530 : (ptsToUninit (ab 0 + 0x530#64) 0x60 ∗ ptsToUninit (ab 0 + 0x590#64) 0x50 ∗
            ptsToUninit (ab 0 + 0x5e0#64) (0xd40 - 0x5e0) ∗ ptsToUninit (ab 0 + 0xd40#64) 0x50 ∗
            ptsToUninit (ab 0 + 0xd90#64) 0x50 ∗ ptsToUninit (ab 0 + 0xde0#64) 0x40 ∗
            ptsToUninit (ab 0 + 0xe20#64) 0x10 ∗ ptsToUninit (ab 0 + 0xe30#64) (0x1060 - 0xe30) ∗
            ptsToUninit (ab 0 + 0x1060#64) 24 ∗ ptsToUninit (ab 0 + 0x1078#64) (0x1260 - 0x1078) ∗
            ptsToUninit (ab 0 + 0x1260#64) 0x58 ∗ ptsToUninit (ab 0 + 0x12b8#64) (0x1bc0 - 0x12b8)) ⊢
            ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) := by
          have j1 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x590#64) 0x60 0x50 (by bv_omega) (by decide)
          have j2 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x5e0#64) 0xb0 (0xd40 - 0x5e0) (by bv_omega) (by decide)
          have j3 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xd40#64) (0xd40 - 0x530) 0x50 (by bv_omega) (by decide)
          have j4 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xd90#64) (0xd90 - 0x530) 0x50 (by bv_omega) (by decide)
          have j5 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xde0#64) (0xde0 - 0x530) 0x40 (by bv_omega) (by decide)
          have j6 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xe20#64) (0xe20 - 0x530) 0x10 (by bv_omega) (by decide)
          have j7 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xe30#64) (0xe30 - 0x530) (0x1060 - 0xe30) (by bv_omega) (by decide)
          have j8 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1060#64) (0x1060 - 0x530) 24 (by bv_omega) (by decide)
          have j9 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1078#64) (0x1078 - 0x530) (0x1260 - 0x1078) (by bv_omega) (by decide)
          have j10 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1260#64) (0x1260 - 0x530) 0x58 (by bv_omega) (by decide)
          have j11 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x12b8#64) (0x12b8 - 0x530) (0x1bc0 - 0x12b8) (by bv_omega) (by decide)
          rw [← sepConj_assoc, j1, ← sepConj_assoc, j2, ← sepConj_assoc, j3, ← sepConj_assoc, j4,
              ← sepConj_assoc, j5, ← sepConj_assoc, j6, ← sepConj_assoc, j7, ← sepConj_assoc, j8,
              ← sepConj_assoc, j9, ← sepConj_assoc, j10, j11]
          exact Entails.rfl
        ir_sep_rw [hm530]
        rw [q16_roundtrip (by simp [herrLen])]
        exact VDec.IR.IRReaches.conseq (by sep_perm) (hk66 err errBs hfp herrBs)
      · exfalso; simp [vecNoneNicheWord] at hbr
    | ok ch0 =>
      dsimp only [ChainResultOwn]
      ir_sep_rw [chainOwn_reloc_with_word0 m.Block (ab 0 + 0x1260#64) ch0 (by bv_omega)]
      ir_exists ch0Cap; ir_exists ch0Tail80; ir_exists ch0H
      ir_pure_left ⟨hch0Cap, hch0Tail, hch0Rec⟩
      ir_sep_rw [ptsTo_split2 (ab 0 + 0x1260#64 + 8#64) ch0Tail80 24 56 hch0Tail (by bv_omega)]
      ir_sep_rw [ptsTo_split2 (ab 0 + 0x1260#64 + 8#64) (ch0Tail80.take 24) 16 8 (by simp [hch0Tail]) (by bv_omega)]
      ir_steps
      ir_branch_bv hbr
      · exfalso
        have : (BitVec.ofNat 64 ch0Cap + 1#64).toNat = 0 := by rw [of_decide_eq_true hbr]; rfl
        have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1] at this; omega
      · ir_sep_rw [ptsToU64_eq_ptsTo (ab 0 + 0x1060#64 + 16#64)]
        rw [q16_roundtrip (by simp [hch0Tail]), w64_roundtrip (by simp [hch0Tail])]
        have hj_1060 := ptsTo_join2 (ab 0 + 0x1060#64) (ab 0 + 0x1060#64 + 16#64)
          ((ch0Tail80.take 24).take 16) ((ch0Tail80.take 24).drop 16) 16 8 rfl
          (by simp [hch0Tail]) (by simp [hch0Tail]) (by bv_omega)
        rw [List.take_append_drop] at hj_1060
        ir_sep_rw [hj_1060]
        ir_alloca_reclaim (ab 0 + 0x1260#64), 8
        ir_alloca_reclaim (ab 0 + 0x1260#64 + 8#64), 16
        ir_alloca_reclaim (ab 0 + 0x1260#64 + 8#64 + 16#64), 8
        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1260#64 + 8#64) 8 16 rfl (by decide)]
        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1260#64 + 8#64 + 16#64) 24 8 (by bv_omega) (by decide)]
        have ha_1280 : ab 0 + 0x1260#64 + 8#64 + 24#64 = ab 0 + 0x1280#64 := by bv_omega
        ir_sep_rw [show ptsTo (ab 0 + 0x1260#64 + 8#64 + 24#64) .full (ch0Tail80.drop 24) =
          ptsTo (ab 0 + 0x1280#64) .full (ch0Tail80.drop 24) by rw [ha_1280]]
        obtain ⟨⟨ch1, hadd1⟩, hep_ne, hpa_add, hsa_add⟩ := hadd_ok ch0 hfp
        ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x5e0#64) 8 (0xd40 - 0x5e8) (by decide)]
        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x590#64) (ab 0 + 0x5e0#64) 0x50 8 (by bv_omega) (by decide)]
        refine VDec.IR.IRReaches.conseq (by sep_perm)
          (b52_shuffle_to_b53 pl m F K B abortPre callocStack ab retQ hab_bnd ch0Cap ch0Tail80 hch0Tail
            esCap sOut.msg.epoch x27 sretPtr (BitVec.ofNat 64 chCap) _ ?_)
        have hstep1 : match sOut.key with
            | none => ch1 = ch0
            | some es => B.chainAddEpochPhys ch0.links.length ≤ pa ∧
                B.chainAddEpochSlots ch0.links.length ≤ sa ∧
                Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1 ∧
                112 * (ch0.links.length + 1) ≤ MAX_MALLOC_REQ := by
          cases hk' : sOut.key <;> simp only [hk'] at hadd1 hpa_add hsa_add ⊢
          · exact hadd1
          · exact ⟨hpa_add, hsa_add, hadd1.1, by have := hadd1.2; omega⟩
        refine VDec.IR.IRReaches.conseq (by sep_perm)
          (b53_to_b56_core pl m F K B abortPre callocStack ab retQ hab_al hab_bnd ch0 ch1 ch0Cap ch0Tail80 ch0H
            hch0Tail hch0Rec sOut.key esCap x27 sOut.msg.epoch sretPtr (BitVec.ofNat 64 chCap) hep_ne pa sa
            (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length)
            (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length)
            rfl rfl hstep1 _ ?_)
        intro pa1 sa1 dropCap dropFlag hpa1 hsa1 hdc hnz1 hdrop_none
        have hm5e8 : (ptsToUninit (ab 0 + 0x5e0#64 + 8#64) (0xd40 - 0x5e8) ∗ ptsToUninit (ab 0 + 0xd40#64) 0x50 ∗
            ptsToUninit (ab 0 + 0xd90#64) 0x50 ∗ ptsToUninit (ab 0 + 0xde0#64) 0x50 ∗
            ptsToUninit (ab 0 + 0xe30#64) (0x1060 - 0xe30) ∗ ptsToUninit (ab 0 + 0x1060#64) 24 ∗
            ptsToUninit (ab 0 + 0x1078#64) (0x1260 - 0x1078) ∗ ptsToUninit (ab 0 + 0x1260#64) 0x20 ∗
            ptsToUninit (ab 0 + 0x1280#64) 56 ∗ ptsToUninit (ab 0 + 0x12b8#64) (0x1bc0 - 0x12b8)) ⊢
            ptsToUninit (ab 0 + 0x590#64 + 0x58#64) (0x1bc0 - (0x590 + 0x58)) := by
          have ha0 : ab 0 + 0x5e0#64 + 8#64 = ab 0 + 0x590#64 + 0x58#64 := by bv_omega
          rw [ha0]
          have j1 := ptsToUninit_join2 (ab 0 + 0x590#64 + 0x58#64) (ab 0 + 0xd40#64) (0xd40 - 0x5e8) 0x50 (by bv_omega) (by decide)
          have j2 := ptsToUninit_join2 (ab 0 + 0x590#64 + 0x58#64) (ab 0 + 0xd90#64) (0xd90 - 0x5e8) 0x50 (by bv_omega) (by decide)
          have j3 := ptsToUninit_join2 (ab 0 + 0x590#64 + 0x58#64) (ab 0 + 0xde0#64) (0xde0 - 0x5e8) 0x50 (by bv_omega) (by decide)
          have j4 := ptsToUninit_join2 (ab 0 + 0x590#64 + 0x58#64) (ab 0 + 0xe30#64) (0xe30 - 0x5e8) (0x1060 - 0xe30) (by bv_omega) (by decide)
          have j5 := ptsToUninit_join2 (ab 0 + 0x590#64 + 0x58#64) (ab 0 + 0x1060#64) (0x1060 - 0x5e8) 24 (by bv_omega) (by decide)
          have j6 := ptsToUninit_join2 (ab 0 + 0x590#64 + 0x58#64) (ab 0 + 0x1078#64) (0x1078 - 0x5e8) (0x1260 - 0x1078) (by bv_omega) (by decide)
          have j7 := ptsToUninit_join2 (ab 0 + 0x590#64 + 0x58#64) (ab 0 + 0x1260#64) (0x1260 - 0x5e8) 0x20 (by bv_omega) (by decide)
          have j8 := ptsToUninit_join2 (ab 0 + 0x590#64 + 0x58#64) (ab 0 + 0x1280#64) (0x1280 - 0x5e8) 56 (by bv_omega) (by decide)
          have j9 := ptsToUninit_join2 (ab 0 + 0x590#64 + 0x58#64) (ab 0 + 0x12b8#64) (0x12b8 - 0x5e8) (0x1bc0 - 0x12b8) (by bv_omega) (by decide)
          rw [← sepConj_assoc, j1, ← sepConj_assoc, j2, ← sepConj_assoc, j3, ← sepConj_assoc, j4,
              ← sepConj_assoc, j5, ← sepConj_assoc, j6, ← sepConj_assoc, j7, ← sepConj_assoc, j8, j9]
          exact Entails.rfl
        have hadd_pure : match sOut.key with | none => ch1 = ch0 | some es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1 := by
          cases hk' : sOut.key <;> simp only [hk'] at hadd1 ⊢
          · exact hadd1
          · exact hadd1.1
        ir_sep_rw [hm5e8]
        exact VDec.IR.IRReaches.conseq (by sep_perm) (hk56 ch0 ch1 pa1 sa1 dropCap dropFlag hfp hadd_pure hpa1 hsa1 hdc hnz1 hdrop_none)
  · exact ⟨ab 0 + 0x590#64, ab 0 + 0x1260#64, cPb, pa, sa, rfl⟩
  · exact ⟨rfl, rfl, by bv_omega⟩

set_option maxHeartbeats 600000 in
/-- Shared `B60 -> B68 / (B61 -> B71/B72/B73 | B62 -> B103/B66 | B63 -> B53 -> B56)`. -/
private theorem b60_from_vn_core {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (optVn : Option VersionNegotiationPB) (sOut : V1Send spqrPolyApi (spqrAuthApi F))
    (esCap x27 sretPtr : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk68 : optVn = none →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 68
        [.i64 sretPtr, .i64 esCap, .i64 x27, .i64 vecNoneNicheWord]
        (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full none ∗
         OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none ∗
         ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
         StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
         ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗
         (match sOut.key with
          | none => ⌜esCap = vecNoneNicheWord⌝ ∗ ptsToUninit (ab 0 + 0x1bc0#64) 16
          | some es =>
            ∃ₛ cap : Nat,
              ⌜esCap = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
                x27 ≠ 0#64 ∧ x27.toNat + cap ≤ 2 ^ 64⌝ ∗
              ptsToU64 (ab 0 + 0x1bc0#64) .full (BitVec.ofNat 64 es.secret.length) ∗
              ptsToU64 (ab 0 + 0x1bc8#64) .full es.epoch ∗
              (if cap = 0 then emp else ptsTo x27 .full es.secret ∗
                ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗ m.Block x27 cap)) ∗
         ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗
         MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗
         ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ m.Heap pa sa ∗ R))
    (hk71 : ∀ vn, optVn = some vn → Version.v0.toI32.slt vn.minVersion = false →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 71
        [.i64 esCap, .i64 sretPtr, .i64 x27, .i64 vecNoneNicheWord]
        (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full (some vn) ∗
         OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none ∗
         ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
         StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
         ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗
         (match sOut.key with
          | none => ⌜esCap = vecNoneNicheWord⌝ ∗ ptsToUninit (ab 0 + 0x1bc0#64) 16
          | some es =>
            ∃ₛ cap : Nat,
              ⌜esCap = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
                x27 ≠ 0#64 ∧ x27.toNat + cap ≤ 2 ^ 64⌝ ∗
              ptsToU64 (ab 0 + 0x1bc0#64) .full (BitVec.ofNat 64 es.secret.length) ∗
              ptsToU64 (ab 0 + 0x1bc8#64) .full es.epoch ∗
              (if cap = 0 then emp else ptsTo x27 .full es.secret ∗
                ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗ m.Block x27 cap)) ∗
         ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗
         MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗
         ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ m.Heap pa sa ∗ R))
    (hk66 : ∀ vn (err : Error) (errBs : List (BitVec 8)) (pa1 sa1 : Nat),
      optVn = some vn → Version.v0.toI32.slt vn.minVersion = true →
      chainFromVersionNegotiation (spqrHkdfWith F) vn = .error err → SpqrErrorBytesMatch errBs err →
      pa - B.chainFromVnPhys ≤ pa1 → sa - B.chainFromVnSlots ≤ sa1 →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 66
        [.i64 sretPtr, .v128 (word128OfBytesLE (errBs.take 16) 0), .i64 (word64OfBytesLE (errBs.drop 16) 0),
         .i64 esCap, .i64 x27, .i64 vecNoneNicheWord]
        (errPayloadProp err errBs ∗
         OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full (some vn) ∗
         OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none ∗
         ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
         StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
         ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗
         (match sOut.key with
          | none => ⌜esCap = vecNoneNicheWord⌝ ∗ ptsToUninit (ab 0 + 0x1bc0#64) 16
          | some es =>
            ∃ₛ cap : Nat,
              ⌜esCap = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
                x27 ≠ 0#64 ∧ x27.toNat + cap ≤ 2 ^ 64⌝ ∗
              ptsToU64 (ab 0 + 0x1bc0#64) .full (BitVec.ofNat 64 es.secret.length) ∗
              ptsToU64 (ab 0 + 0x1bc8#64) .full es.epoch ∗
              (if cap = 0 then emp else ptsTo x27 .full es.secret ∗
                ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗ m.Block x27 cap)) ∗
         ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗
         MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗
         ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ m.Heap pa1 sa1 ∗ R))
    (hk56 : ∀ vn (ch0 ch1 : Chain) (pa2 sa2 dropCap : Nat) (dropFlag : BitVec 64),
      optVn = some vn → Version.v0.toI32.slt vn.minVersion = true →
      chainFromVersionNegotiation (spqrHkdfWith F) vn = .ok ch0 →
      (match sOut.key with
       | none => ch1 = ch0
       | some es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1) →
      pa - B.chainFromVnPhys - (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length) ≤ pa2 →
      sa - B.chainFromVnSlots - (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length) ≤ sa2 →
      (dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64 ∨ dropCap < 2 ^ 63) →
      (dropFlag.toNat % 2 = 1 → dropCap ≠ 0 → BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64 → x27 ≠ 0#64) →
      (dropFlag.toNat % 2 = 1 → dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64) →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 56
        [.i64 sOut.msg.epoch, .i64 sretPtr, .i64 dropFlag, .i64 vecNoneNicheWord,
         .i64 (BitVec.ofNat 64 dropCap), .i64 x27]
        (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full (some vn) ∗
         OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none ∗
         ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
         StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
         ptsToUninit (ab 0 + 0x530#64) 0x60 ∗
         ChainOwn m.Block (ab 0 + 0x590#64) .full ch1 ∗
         ptsToUninit (ab 0 + 0x590#64 + 0x58#64) (0x1bc0 - (0x590 + 0x58)) ∗
         ptsToUninit (ab 0 + 0x1bc0#64) 16 ∗
         ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗
         MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗
         ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ m.Heap pa2 sa2 ∗ R))
    (hvn_ok : ∀ vn, optVn = some vn → Version.v0.toI32.slt vn.minVersion = true →
      B.chainFromVnPhys ≤ pa ∧ B.chainFromVnSlots ≤ sa ∧
      ∀ ch0, chainFromVersionNegotiation (spqrHkdfWith F) vn = .ok ch0 →
        (∃ ch1, match sOut.key with
          | none => ch1 = ch0
          | some es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1 ∧ (ch0.links.length + 1) * 112 ≤ MAX_MALLOC_REQ) ∧
        sOut.msg.epoch ≠ 0#64 ∧
        B.chainFromVnPhys + (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length) ≤ pa ∧
        B.chainFromVnSlots + (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length) ≤ sa) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 60
      [.i64 sretPtr, .i64 esCap, .i64 x27, .i64 vecNoneNicheWord, .i64 sOut.msg.epoch]
      (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗
       OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none ∗
       ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
       StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
       ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗
       (match sOut.key with
        | none => ⌜esCap = vecNoneNicheWord⌝ ∗ ptsToUninit (ab 0 + 0x1bc0#64) 16
        | some es =>
          ∃ₛ cap : Nat,
            ⌜esCap = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
              x27 ≠ 0#64 ∧ x27.toNat + cap ≤ 2 ^ 64⌝ ∗
            ptsToU64 (ab 0 + 0x1bc0#64) .full (BitVec.ofNat 64 es.secret.length) ∗
            ptsToU64 (ab 0 + 0x1bc8#64) .full es.epoch ∗
            (if cap = 0 then emp else ptsTo x27 .full es.secret ∗
              ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗ m.Block x27 cap)) ∗
       ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗
       MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗
       ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗ m.Heap pa sa ∗ R) := by
  cases optVn with
  | none =>
    dsimp only [OptVersionNegotiationPBOwn]
    ir_exists vnTail; ir_pure_left ⟨hvnBd, hvnTail⟩
    ir_enter; ir_steps; ir_branch_bv hbr
    · have hback : (ptsToU64 (ab 0 + 0x30#64) .full vecNoneNicheWord ∗
          ptsTo (ab 0 + 0x30#64 + 8#64) .full vnTail) ⊢ OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full none := by
        unfold OptVersionNegotiationPBOwn; refine Entails.trans ?_ (sepExists_intro _ vnTail)
        exact pure_sepConj_intro_left ⟨hvnBd, hvnTail⟩ Entails.rfl
      ir_sep_rw [hback]
      exact VDec.IR.IRReaches.conseq (by sep_perm) (hk68 rfl)
    · exfalso; simp [vecNoneNicheWord] at hbr
  | some vn =>
    dsimp only [OptVersionNegotiationPBOwn, VersionNegotiationPBOwn]
    ir_exists padV; ir_pure_left ⟨hvnBd, hpadV⟩
    ir_sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0x30#64) vn.authKey]
    ir_exists capA; ir_exists ptrA; ir_pure_left hcA
    have ha58 : ab 0 + 0x30#64 + 0x28#64 = ab 0 + 0x58#64 := by bv_omega
    have hback_vn : (ptsToU64 (ab 0 + 0x30#64) .full (BitVec.ofNat 64 capA) ∗
        ptsToU64 (ab 0 + 0x30#64 + 8#64) .full ptrA ∗
        ptsToU64 (ab 0 + 0x30#64 + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
        (if capA = 0 then emp else ptsTo ptrA .full vn.authKey ∗
          ptsToUninit (ptrA + BitVec.ofNat 64 vn.authKey.length) (capA - vn.authKey.length) ∗ m.Block ptrA capA) ∗
        SpqrSendDefs.OptChainParamsPBOwn (ab 0 + 0x30#64 + 0x18#64) .full vn.chainParams ∗
        ptsToU32 (ab 0 + 0x30#64 + 0x24#64) .full vn.direction ∗
        ptsToU32 (ab 0 + 0x58#64) .full vn.minVersion ∗
        ptsTo (ab 0 + 0x30#64 + 0x2c#64) .full padV) ⊢
        VersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full vn := by
      unfold VersionNegotiationPBOwn; rw [spqrByteVecOwn_unfold, ha58]
      refine Entails.trans ?_ (sepExists_intro _ padV)
      refine pure_sepConj_intro_left ⟨hvnBd, hpadV⟩ ?_
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 (ab 0 + 0x30#64) .full (BitVec.ofNat 64 capA) ∗
         ptsToU64 (ab 0 + 0x30#64 + 8#64) .full ptrA ∗
         ptsToU64 (ab 0 + 0x30#64 + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
         (if capA = 0 then emp else ptsTo ptrA .full vn.authKey ∗
           ptsToUninit (ptrA + BitVec.ofNat 64 vn.authKey.length) (capA - vn.authKey.length) ∗ m.Block ptrA capA)) ∗
        SpqrSendDefs.OptChainParamsPBOwn (ab 0 + 0x30#64 + 0x18#64) .full vn.chainParams ∗
        ptsToU32 (ab 0 + 0x30#64 + 0x24#64) .full vn.direction ∗
        ptsToU32 (ab 0 + 0x58#64) .full vn.minVersion ∗
        ptsTo (ab 0 + 0x30#64 + 0x2c#64) .full padV) (sepConj_mono_left _ ?_)
      refine Entails.trans ?_ (sepExists_intro _ capA)
      refine Entails.trans ?_ (sepExists_intro _ ptrA)
      exact pure_sepConj_intro_left hcA Entails.rfl
    ir_sep_rw [show ptsToU32 (ab 0 + 0x30#64 + 0x28#64) .full vn.minVersion =
        ptsToU32 (ab 0 + 0x58#64) .full vn.minVersion by rw [ha58]]
    ir_enter; ir_steps; ir_branch_bv hbr
    · exfalso
      have : (BitVec.ofNat 64 capA + 1#64).toNat = 0 := by rw [of_decide_eq_true hbr]; rfl
      have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1] at this; have := hcA.2.2.1; omega
    · ir_enter; ir_steps
      ir_branch_bv hle
      · -- B71: vn.minVersion ≤ 0
        have hslt_f : Version.v0.toI32.slt vn.minVersion = false := by
          have h1 : vn.minVersion.sle 0#32 = true := hle
          change (0#32 : BitVec 32).slt vn.minVersion = false
          simp only [BitVec.sle, BitVec.slt, decide_eq_true_eq, decide_eq_false_iff_not] at h1 ⊢
          omega
        ir_sep_rw [hback_vn]
        exact VDec.IR.IRReaches.conseq (by dsimp only [OptVersionNegotiationPBOwn]; sep_perm) (hk71 vn rfl hslt_f)
      · -- B62: 0 < vn.minVersion
        have hslt_t : Version.v0.toI32.slt vn.minVersion = true := by
          have h1 : vn.minVersion.sle 0#32 = false := hle
          change (0#32 : BitVec 32).slt vn.minVersion = true
          simp only [BitVec.sle, BitVec.slt, decide_eq_false_iff_not, decide_eq_true_eq] at h1 ⊢
          omega
        ir_sep_rw [hback_vn]
        obtain ⟨hpa_vn, hsa_vn, hvn_ch⟩ := hvn_ok vn rfl hslt_t
        ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x530#64) (ab 0 + 0x590#64) 0x60 (0x1bc0 - 0x590) (by rw [BitVec.add_assoc]; rfl) (by decide)]
        ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x590#64) (ab 0 + 0x5a8#64) 24 (0x1bc0 - 0x5a8) (by rw [BitVec.add_assoc]; rfl) (by decide)]
        ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x5a8#64) (ab 0 + 0xcf0#64) (0xcf0 - 0x5a8) (0x1bc0 - 0xcf0) (by rw [BitVec.add_assoc]; rfl) (by decide)]
        ir_sep_rw [ptsToUninit_split_at (ab 0 + 0xcf0#64) (ab 0 + 0xd40#64) 0x50 (0x1bc0 - 0xd40) (by rw [BitVec.add_assoc]; rfl) (by decide)]
        ir_sep_rw [ptsToUninit_split_at (ab 0 + 0xd40#64) (ab 0 + 0xde0#64) 0xa0 (0x1bc0 - 0xde0) (by rw [BitVec.add_assoc]; rfl) (by decide)]
        ir_sep_rw [ptsToUninit_split_at (ab 0 + 0xde0#64) (ab 0 + 0xe20#64) 0x40 (0x1bc0 - 0xe20) (by rw [BitVec.add_assoc]; rfl) (by decide)]
        ir_sep_rw [ptsToUninit_split_at (ab 0 + 0xe20#64) (ab 0 + 0xe30#64) 0x10 (0x1bc0 - 0xe30) (by rw [BitVec.add_assoc]; rfl) (by decide)]
        ir_sep_rw [ptsToUninit_split_at (ab 0 + 0xe30#64) (ab 0 + 0x1260#64) (0x1260 - 0xe30) (0x1bc0 - 0x1260) (by rw [BitVec.add_assoc]; rfl) (by decide)]
        ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1260#64) (ab 0 + 0x12b8#64) 0x58 (0x1bc0 - 0x12b8) (by rw [BitVec.add_assoc]; rfl) (by decide)]
        ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x590#64) 16 8 (by decide)]
        ir_enter
        ir_call (VDec.Lift.abiCallSpecSret 1 0 (chainFromVnCallSpec F m.Heap m.Block (ab 0 + 0x30#64)
          (ab 0 + 0x1260#64) .full vn pa sa B.chainFromVnPhys B.chainFromVnSlots B.chainFromVnStack))
        · ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
          cases hcv : chainFromVersionNegotiation (spqrHkdfWith F) vn with
          | error err =>
            dsimp only [ChainResultOwn]
            ir_exists tail56; ir_pure_left ⟨_, htail56⟩
            ir_sep_rw [spqrErrorOwn_eq]
            ir_exists errBs; ir_pure_left ⟨_, herrBs⟩
            have herrLen : errBs.length = 24 := herrBs.1
            ir_sep_rw [ptsTo_split2 (ab 0 + 0x1260#64 + 8#64) errBs 16 8 herrLen (by bv_omega)]
            ir_steps
            ir_branch_bv hbr2
            · -- B103 -> B66
              ir_alloca_reclaim (ab 0 + 0x1260#64), 8
              ir_alloca_reclaim (ab 0 + 0x1260#64 + 8#64), 16
              ir_alloca_reclaim (ab 0 + 0x1260#64 + 8#64 + 16#64), 8
              ir_alloca_reclaim (ab 0 + 0x1260#64 + 0x20#64), 56
              ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1260#64 + 8#64) 8 16 rfl (by decide)]
              ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1260#64 + 8#64 + 16#64) 24 8 (by bv_omega) (by decide)]
              ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1260#64 + 0x20#64) 32 56 (by bv_omega) (by decide)]
              ir_enter; ir_steps
              ir_alloca_reclaim (ab 0 + 0x590#64), 16
              ir_alloca_reclaim (ab 0 + 0x590#64 + 16#64), 8
              ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x590#64) (ab 0 + 0x590#64 + 16#64) 16 8 rfl (by decide)]
              have hm530 : (ptsToUninit (ab 0 + 0x530#64) 0x60 ∗ ptsToUninit (ab 0 + 0x590#64) 24 ∗
                  ptsToUninit (ab 0 + 0x5a8#64) (0xcf0 - 0x5a8) ∗ ptsToUninit (ab 0 + 0xcf0#64) 0x50 ∗
                  ptsToUninit (ab 0 + 0xd40#64) 0xa0 ∗ ptsToUninit (ab 0 + 0xde0#64) 0x40 ∗
                  ptsToUninit (ab 0 + 0xe20#64) 0x10 ∗ ptsToUninit (ab 0 + 0xe30#64) (0x1260 - 0xe30) ∗
                  ptsToUninit (ab 0 + 0x1260#64) 0x58 ∗ ptsToUninit (ab 0 + 0x12b8#64) (0x1bc0 - 0x12b8)) ⊢
                  ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) := by
                have j1 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x590#64) 0x60 24 (by bv_omega) (by decide)
                have j2 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x5a8#64) (0x5a8 - 0x530) (0xcf0 - 0x5a8) (by bv_omega) (by decide)
                have j3 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xcf0#64) (0xcf0 - 0x530) 0x50 (by bv_omega) (by decide)
                have j4 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xd40#64) (0xd40 - 0x530) 0xa0 (by bv_omega) (by decide)
                have j5 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xde0#64) (0xde0 - 0x530) 0x40 (by bv_omega) (by decide)
                have j6 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xe20#64) (0xe20 - 0x530) 0x10 (by bv_omega) (by decide)
                have j7 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xe30#64) (0xe30 - 0x530) (0x1260 - 0xe30) (by bv_omega) (by decide)
                have j8 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1260#64) (0x1260 - 0x530) 0x58 (by bv_omega) (by decide)
                have j9 := ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x12b8#64) (0x12b8 - 0x530) (0x1bc0 - 0x12b8) (by bv_omega) (by decide)
                rw [← sepConj_assoc, j1, ← sepConj_assoc, j2, ← sepConj_assoc, j3, ← sepConj_assoc, j4,
                    ← sepConj_assoc, j5, ← sepConj_assoc, j6, ← sepConj_assoc, j7, ← sepConj_assoc, j8, j9]
                exact Entails.rfl
              ir_sep_rw [hm530]
              rw [q16_roundtrip (by simp [herrLen])]
              exact VDec.IR.IRReaches.conseq (by dsimp only [OptVersionNegotiationPBOwn]; sep_perm)
                (hk66 vn err errBs pa1 sa1 rfl hslt_t hcv herrBs hpa1 hsa1)
            · exfalso; simp [vecNoneNicheWord] at hbr2
          | ok ch0 =>
            dsimp only [ChainResultOwn]
            ir_sep_rw [chainOwn_reloc_with_word0 m.Block (ab 0 + 0x1260#64) ch0 (by bv_omega)]
            ir_exists ch0Cap; ir_exists ch0Tail80; ir_exists ch0H
            ir_pure_left ⟨hch0Cap, hch0Tail, hch0Rec⟩
            ir_sep_rw [ptsTo_split2 (ab 0 + 0x1260#64 + 8#64) ch0Tail80 24 56 hch0Tail (by bv_omega)]
            ir_sep_rw [ptsTo_split2 (ab 0 + 0x1260#64 + 8#64) (ch0Tail80.take 24) 16 8 (by simp [hch0Tail]) (by bv_omega)]
            ir_steps
            ir_branch_bv hbr2
            · exfalso
              have : (BitVec.ofNat 64 ch0Cap + 1#64).toNat = 0 := by rw [of_decide_eq_true hbr2]; rfl
              have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1] at this; omega
            · ir_sep_rw [ptsToU64_eq_ptsTo (ab 0 + 0x590#64 + 16#64)]
              rw [q16_roundtrip (by simp [hch0Tail]), w64_roundtrip (by simp [hch0Tail])]
              have hj_590 := ptsTo_join2 (ab 0 + 0x590#64) (ab 0 + 0x590#64 + 16#64)
                ((ch0Tail80.take 24).take 16) ((ch0Tail80.take 24).drop 16) 16 8 rfl
                (by simp [hch0Tail]) (by simp [hch0Tail]) (by bv_omega)
              rw [List.take_append_drop] at hj_590
              ir_sep_rw [hj_590]
              ir_alloca_reclaim (ab 0 + 0x1260#64), 8
              ir_alloca_reclaim (ab 0 + 0x1260#64 + 8#64), 16
              ir_alloca_reclaim (ab 0 + 0x1260#64 + 8#64 + 16#64), 8
              ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1260#64 + 8#64) 8 16 rfl (by decide)]
              ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1260#64 + 8#64 + 16#64) 24 8 (by bv_omega) (by decide)]
              have ha_1280 : ab 0 + 0x1260#64 + 8#64 + 24#64 = ab 0 + 0x1280#64 := by bv_omega
              ir_sep_rw [show ptsTo (ab 0 + 0x1260#64 + 8#64 + 24#64) .full (ch0Tail80.drop 24) =
                ptsTo (ab 0 + 0x1280#64) .full (ch0Tail80.drop 24) by rw [ha_1280]]
              obtain ⟨⟨ch1, hadd1⟩, hep_ne, hpa_add, hsa_add⟩ := hvn_ch ch0 hcv
              ir_sep_rw [ptsToUninit_split2 (ab 0 + 0x5a8#64) 64 (0xcf0 - 0x5e8) (by decide)]
              refine VDec.IR.IRReaches.conseq (by sep_perm)
                (b63_shuffle_to_b53 pl m F K B abortPre callocStack ab retQ hab_bnd ch0Cap ch0Tail80 hch0Tail
                  esCap sOut.msg.epoch x27 sretPtr vecNoneNicheWord _ ?_)
              ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x590#64) (ab 0 + 0x5a8#64) 24 64 (by bv_omega) (by decide)]
              have hstep1 : match sOut.key with
                  | none => ch1 = ch0
                  | some es => B.chainAddEpochPhys ch0.links.length ≤ pa1 ∧
                      B.chainAddEpochSlots ch0.links.length ≤ sa1 ∧
                      Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1 ∧
                      112 * (ch0.links.length + 1) ≤ MAX_MALLOC_REQ := by
                cases hk' : sOut.key <;> simp only [hk'] at hadd1 hpa_add hsa_add ⊢
                · exact hadd1
                · exact ⟨by omega, by omega, hadd1.1, by have := hadd1.2; omega⟩
              refine VDec.IR.IRReaches.conseq (by sep_perm)
                (b53_to_b56_core pl m F K B abortPre callocStack ab retQ hab_al hab_bnd ch0 ch1 ch0Cap ch0Tail80 ch0H
                  hch0Tail hch0Rec sOut.key esCap x27 sOut.msg.epoch sretPtr vecNoneNicheWord hep_ne pa1 sa1
                  (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length)
                  (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length)
                  rfl rfl hstep1 _ ?_)
              intro pa2 sa2 dropCap dropFlag hpa2 hsa2 hdc hnz1 hdrop_none
              have hm5e8 : (ptsToUninit (ab 0 + 0x5a8#64 + 64#64) (0xcf0 - 0x5e8) ∗ ptsToUninit (ab 0 + 0xcf0#64) 0x50 ∗
                  ptsToUninit (ab 0 + 0xd40#64) 0xa0 ∗ ptsToUninit (ab 0 + 0xde0#64) 0x50 ∗
                  ptsToUninit (ab 0 + 0xe30#64) (0x1260 - 0xe30) ∗ ptsToUninit (ab 0 + 0x1260#64) 0x20 ∗
                  ptsToUninit (ab 0 + 0x1280#64) 56 ∗ ptsToUninit (ab 0 + 0x12b8#64) (0x1bc0 - 0x12b8)) ⊢
                  ptsToUninit (ab 0 + 0x590#64 + 0x58#64) (0x1bc0 - (0x590 + 0x58)) := by
                have ha0 : ab 0 + 0x5a8#64 + 64#64 = ab 0 + 0x590#64 + 0x58#64 := by bv_omega
                rw [ha0]
                have j1 := ptsToUninit_join2 (ab 0 + 0x590#64 + 0x58#64) (ab 0 + 0xcf0#64) (0xcf0 - 0x5e8) 0x50 (by bv_omega) (by decide)
                have j2 := ptsToUninit_join2 (ab 0 + 0x590#64 + 0x58#64) (ab 0 + 0xd40#64) (0xd40 - 0x5e8) 0xa0 (by bv_omega) (by decide)
                have j3 := ptsToUninit_join2 (ab 0 + 0x590#64 + 0x58#64) (ab 0 + 0xde0#64) (0xde0 - 0x5e8) 0x50 (by bv_omega) (by decide)
                have j4 := ptsToUninit_join2 (ab 0 + 0x590#64 + 0x58#64) (ab 0 + 0xe30#64) (0xe30 - 0x5e8) (0x1260 - 0xe30) (by bv_omega) (by decide)
                have j5 := ptsToUninit_join2 (ab 0 + 0x590#64 + 0x58#64) (ab 0 + 0x1260#64) (0x1260 - 0x5e8) 0x20 (by bv_omega) (by decide)
                have j6 := ptsToUninit_join2 (ab 0 + 0x590#64 + 0x58#64) (ab 0 + 0x1280#64) (0x1280 - 0x5e8) 56 (by bv_omega) (by decide)
                have j7 := ptsToUninit_join2 (ab 0 + 0x590#64 + 0x58#64) (ab 0 + 0x12b8#64) (0x12b8 - 0x5e8) (0x1bc0 - 0x12b8) (by bv_omega) (by decide)
                rw [← sepConj_assoc, j1, ← sepConj_assoc, j2, ← sepConj_assoc, j3, ← sepConj_assoc, j4,
                    ← sepConj_assoc, j5, ← sepConj_assoc, j6, j7]
                exact Entails.rfl
              have hadd_pure : match sOut.key with | none => ch1 = ch0 | some es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1 := by
                cases hk' : sOut.key <;> simp only [hk'] at hadd1 ⊢
                · exact hadd1
                · exact hadd1.1
              ir_sep_rw [hm5e8]
              exact VDec.IR.IRReaches.conseq (by dsimp only [OptVersionNegotiationPBOwn]; sep_perm)
                (hk56 vn ch0 ch1 pa2 sa2 dropCap dropFlag rfl hslt_t hcv hadd_pure (by omega) (by omega) hdc hnz1 hdrop_none)
        · exact ⟨ab 0 + 0x30#64, ab 0 + 0x1260#64, .full, vn, pa, sa, rfl⟩
        · exact ⟨rfl, rfl, by bv_omega, by bv_omega, by bv_omega, by bv_omega, hpa_vn, hsa_vn⟩

set_option maxHeartbeats 800000 in
/-- Top-level VDec `B50 -> B102` chain + serialize + encode + drop theorem (terminating ok/err path). -/
theorem b50_chain_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp) (dqJt : Dfrac)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (sretPtr : BitVec 64) (_hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (stPb : PqRatchetState) (sOut : V1Send spqrPolyApi (spqrAuthApi F))
    (hbok : BOkTight sOut.state)
    (epoch msgTag esCap x27 : BitVec 64)
    (pa sa encodePhysNeed encodeSlotsNeed : Nat)
    (hpa : sendChainPhysNeed F B encodePhysNeed stPb sOut ≤ pa)
    (hsa : sendChainSlotsNeed F B encodeSlotsNeed stPb sOut ≤ sa)
    (hnp : ∀ p, sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
      sOut.msg sOut.key sOut.state ≠ .error (.panic p))
    (hmax_links : ∀ cPb ch0, stPb.chain = some cPb → Chain.fromPb cPb = .ok ch0 →
      (ch0.links.length + 1) * 112 ≤ MAX_MALLOC_REQ)
    (hst_le : ∀ s : Send, sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
      sOut.msg sOut.key sOut.state = .ok s → s.state.length ≤ 1360000)
    (henc_p : ∀ pb : PqRatchetState, (encodeState pb).length ≤ 1360000 →
      mallocPhysCost (encodeState pb).length ≤ encodePhysNeed)
    (henc_s : ∀ pb : PqRatchetState, (encodeState pb).length ≤ 1360000 →
      mallocSlotsCost (encodeState pb).length ≤ encodeSlotsNeed)
    (R : SepProp)
    (hret : ∀ pa' sa' : Nat,
      pa - sendChainPhysNeed F B encodePhysNeed stPb sOut ≤ pa' →
      sa - sendChainSlotsNeed F B encodeSlotsNeed stPb sOut ≤ sa' →
      (SendResultOwn m.Block sretPtr .full
         (sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb) sOut.msg sOut.key sOut.state) ∗
       ptsToUninit (ab 0) 0x1f20 ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗
       m.Heap pa' sa' ∗ R) ⊢ |==> retQ []) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 50
      [.i64 epoch, .i64 msgTag, .i64 (statesTagWord sOut.state), .i64 sretPtr, .i64 esCap, .i64 x27]
      (ptsToUninit sretPtr 0x48 ∗
       ptsToUninit (ab 0) 0x30 ∗
       OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
       OptChainPBOwn m.Block (ab 0 + 0x60#64) .full stPb.chain ∗
       ptsToUninit (ab 0 + 0xb0#64) (0x550 - 0xb0) ∗
       MsgSlotAt0c00 (ab 0) epoch msgTag sOut.msg ∗
       ptsToUninit (ab 0 + 0x576#64) 10 ∗
       OptEsSlotAt0c00 m.Block (ab 0) esCap x27 sOut.key ∗
       StatesBodyOwn m.Block (ab 0 + 0x590#64) .full sOut.state ∗
       ptsToUninit (ab 0 + 0x928#64) (0x1f20 - 0x928) ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗
       m.Heap pa sa ∗ R) := by
  -- Helper for B56 (`Chain::send_key` -> B57 err OR B64 ok -> B73 -> B76/B80 -> B186 -> B99 -> B102)
  have h56_ok : ∀ (ch0 ch1 : Chain) (x23 : BitVec 64) (isNone : Bool)
      (pa1 sa1 dropCap : Nat) (dropFlag : BitVec 64),
      Chain0Reached F stPb ch0 →
      (match sOut.key with | none => ch1 = ch0 | some es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1) →
      ((isNone = true → x23 = vecNoneNicheWord) ∧ (isNone = false → x23 + 1#64 ≠ 0#64)) →
      (dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64 ∨ dropCap < 2 ^ 63) →
      (dropFlag.toNat % 2 = 1 → dropCap ≠ 0 → BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64 → x27 ≠ 0#64) →
      (dropFlag.toNat % 2 = 1 → dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64) →
      pa - (match stPb.chain with | some _ => 0 | none => B.chainFromVnPhys) -
        (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length) ≤ pa1 →
      sa - (match stPb.chain with | some _ => 0 | none => B.chainFromVnSlots) -
        (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length) ≤ sa1 →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 56
        [.i64 sOut.msg.epoch, .i64 sretPtr, .i64 dropFlag, .i64 x23, .i64 (BitVec.ofNat 64 dropCap), .i64 x27]
        (ptsToUninit sretPtr 0x48 ∗
         ptsToUninit (ab 0) 0x30 ∗
         OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
         (if isNone then OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none else ptsToUninit (ab 0 + 0x60#64) 0x50) ∗
         ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
         StatesOwn m.Block (ab 0 + 0x190#64) .full sOut.state ∗
         ptsToUninit (ab 0 + 0x530#64) 0x60 ∗
         ChainOwn m.Block (ab 0 + 0x590#64) .full ch1 ∗
         ptsToUninit (ab 0 + 0x590#64 + 0x58#64) (0x1bc0 - (0x590 + 0x58)) ∗
         ptsToUninit (ab 0 + 0x1bc0#64) 16 ∗
         ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗
         MessageOwn (ab 0 + 0x1d70#64) .full sOut.msg ∗
         ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗
         ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗
         m.Heap pa1 sa1 ∗ R) := by
    intro ch0 ch1 x23 isNone pa1 sa1 dropCap dropFlag hc0 hadd1 hx23 hdc hnz1 hdrop_none hpa1 hsa1
    have hcost_p : B.chainSendKeyPhys ≤ pa1 := by
      have hle_p : (match stPb.chain with | some _ => 0 | none => B.chainFromVnPhys) +
          (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length) +
          B.chainSendKeyPhys ≤ sendChainPhysNeed F B encodePhysNeed stPb sOut := by
        rcases hc0 with ⟨cPb, hch, hfp⟩ | ⟨hch, vn, hvn, hgt, hcv⟩
        · cases hkey : sOut.key <;> simp only [sendChainPhysNeed, hch, hfp, sendAfterChain0Cost, hkey] <;>
            exact Nat.le_trans (by omega) (Nat.le_add_right _ _)
        · cases hkey : sOut.key <;> simp only [sendChainPhysNeed, hch, hvn, hgt, ite_true, hcv, sendAfterChain0Cost, hkey] <;>
            exact Nat.le_trans (by omega) (Nat.add_le_add_left (Nat.le_add_right _ _) _)
      omega
    have hcost_s : B.chainSendKeySlots ≤ sa1 := by
      have hle_s : (match stPb.chain with | some _ => 0 | none => B.chainFromVnSlots) +
          (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length) +
          B.chainSendKeySlots ≤ sendChainSlotsNeed F B encodeSlotsNeed stPb sOut := by
        rcases hc0 with ⟨cPb, hch, hfp⟩ | ⟨hch, vn, hvn, hgt, hcv⟩
        · cases hkey : sOut.key <;> simp only [sendChainSlotsNeed, hch, hfp, sendAfterChain0Cost, hkey] <;>
            exact Nat.le_trans (by omega) (Nat.le_add_right _ _)
        · cases hkey : sOut.key <;> simp only [sendChainSlotsNeed, hch, hvn, hgt, ite_true, hcv, sendAfterChain0Cost, hkey] <;>
            exact Nat.le_trans (by omega) (Nat.add_le_add_left (Nat.le_add_right _ _) _)
      omega
    have hc1 : Chain1Reached F stPb sOut.key ch1 := ⟨ch0, hc0, hadd1⟩
    obtain ⟨_, hsk_cases⟩ := sendKey_step_of_chain1 hc1 hnp
    -- Split 0x590+0x58..0x1bc0 to expose 0x1260 (0x28 = 40B) for Chain::send_key sret
    ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x590#64 + 0x58#64) (ab 0 + 0x1260#64) (0x1260 - 0x5e8) (0x1bc0 - 0x1260) (by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl) (by decide)]
    ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1260#64) (ab 0 + 0x1288#64) 0x28 (0x1bc0 - 0x1288) (by rw [BitVec.add_assoc]; rfl) (by decide)]
    ir_enter
    rcases hsk_cases with ⟨err, hsk, hres_eq⟩ | ⟨ch2, idx, keyBs, hsk, hlen_ch2, hres_eq⟩
    · ir_call (VDec.Lift.abiCallSpecSret 2 0 (chainSendKeyCallSpec F m.Heap m.Block (ab 0 + 0x590#64)
        (ab 0 + 0x1260#64) ch1 ch1 (sOut.msg.epoch - 1#64) (.error err) pa1 sa1 B.chainSendKeyPhys B.chainSendKeySlots B.chainSendKeyStack))
      · ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2, hsa2⟩
        dsimp only [SendKeyResultOwn]
        ir_exists tail8; ir_pure_left ⟨_, htail8⟩
        ir_sep_rw [spqrErrorOwn_eq]
        ir_exists errBs; ir_pure_left ⟨_, herrBs⟩
        have herrLen : errBs.length = 24 := herrBs.1
        ir_sep_rw [ptsToU64_eq_ptsTo (ab 0 + 0x1260#64)]
        ir_sep_rw [ptsTo_split2 (ab 0 + 0x1260#64) (leBytes64 1#64) 4 4 (by decide) (by bv_omega)]
        ir_sep_rw [ptsTo_split2 (ab 0 + 0x1260#64 + 8#64) errBs 4 20 herrLen (by bv_omega)]
        ir_steps
        ir_branch_bv hbit0
        · exfalso; simp [leBytes64, word32OfBytesLE] at hbit0
        · ir_alloca_reclaim (ab 0 + 0x1260#64), 4
          ir_alloca_reclaim (ab 0 + 0x1260#64 + 4#64), 4
          ir_alloca_reclaim (ab 0 + 0x1260#64 + 8#64), 4
          ir_alloca_reclaim (ab 0 + 0x1260#64 + 0x20#64), 8
          ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1260#64 + 4#64) 4 4 rfl (by decide)]
          ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1260#64 + 8#64) 8 4 rfl (by decide)]
          have ha_126c : ab 0 + 0x1260#64 + 8#64 + 4#64 = ab 0 + 0x126c#64 := by bv_omega
          ir_sep_rw [show ptsTo (ab 0 + 0x1260#64 + 8#64 + 4#64) .full (errBs.drop 4) =
            ptsTo (ab 0 + 0x126c#64) .full (errBs.drop 4) by rw [ha_126c]]
          refine VDec.IR.IRReaches.conseq (by sep_perm)
            (b57_send_key_err_to_b99 pl m F K B abortPre callocStack ab retQ hab_bnd sretPtr hsret_bnd
              err errBs herrBs ch1 sOut.state stPb.versionNegotiation x23 pa2 sa2 _ ?_)
          ir_sep_rw [messageOwn_to_uninit (ab 0 + 0x1d70#64) sOut.msg]
          ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x126c#64) 12 20 (by bv_omega) (by decide)]
          ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1260#64 + 0x20#64) 32 8 rfl (by decide)]
          ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1288#64) 40 (0x1bc0 - 0x1288) (by bv_omega) (by decide)]
          ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x590#64) 0x60 0x58 (by bv_omega) (by decide)]
          ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x590#64 + 0x58#64) (0x60 + 0x58) (0x1260 - 0x5e8) (by bv_omega) (by decide)]
          ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1260#64) (0x1260 - 0x530) (0x1bc0 - 0x1260) (by bv_omega) (by decide)]
          refine VDec.IR.IRReaches.conseq (by sep_perm)
            (b99_finish_chain pl m F K B abortPre callocStack ab retQ x23 isNone pa2 sa2 _ hx23 ?_)
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsToUninit (ab 0) 0x30 ∗ ptsToUninit (ab 0 + 0x30#64) 0x30 ∗ ptsToUninit (ab 0 + 0x60#64) 0x50 ∗
             ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗ ptsToUninit (ab 0 + 0x190#64) 0x3a0 ∗
             ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗ ptsToUninit (ab 0 + 0x1bc0#64) 16 ∗
             ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ ptsToUninit (ab 0 + 0x1d70#64) 48 ∗
             ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0)) ∗
            SendResultOwn m.Block sretPtr .full (.error (.err err)) ∗
            ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa2 sa2 ∗ R) ?_
          refine Entails.trans (sepConj_mono_left _ (merge_uninit_frame (ab 0))) ?_
          have hpa2_le : pa - sendChainPhysNeed F B encodePhysNeed stPb sOut ≤ pa2 := by
            have hle_p : (match stPb.chain with | some _ => 0 | none => B.chainFromVnPhys) +
                (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length) +
                B.chainSendKeyPhys ≤ sendChainPhysNeed F B encodePhysNeed stPb sOut := by
              rcases hc0 with ⟨cPb, hch, hfp⟩ | ⟨hch, vn, hvn, hgt, hcv⟩
              · cases hkey : sOut.key <;> simp only [sendChainPhysNeed, hch, hfp, sendAfterChain0Cost, hkey] <;>
                  exact Nat.le_trans (by omega) (Nat.le_add_right _ _)
              · cases hkey : sOut.key <;> simp only [sendChainPhysNeed, hch, hvn, hgt, ite_true, hcv, sendAfterChain0Cost, hkey] <;>
                  exact Nat.le_trans (by omega) (Nat.add_le_add_left (Nat.le_add_right _ _) _)
            omega
          have hsa2_le : sa - sendChainSlotsNeed F B encodeSlotsNeed stPb sOut ≤ sa2 := by
            have hle_s : (match stPb.chain with | some _ => 0 | none => B.chainFromVnSlots) +
                (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length) +
                B.chainSendKeySlots ≤ sendChainSlotsNeed F B encodeSlotsNeed stPb sOut := by
              rcases hc0 with ⟨cPb, hch, hfp⟩ | ⟨hch, vn, hvn, hgt, hcv⟩
              · cases hkey : sOut.key <;> simp only [sendChainSlotsNeed, hch, hfp, sendAfterChain0Cost, hkey] <;>
                  exact Nat.le_trans (by omega) (Nat.le_add_right _ _)
              · cases hkey : sOut.key <;> simp only [sendChainSlotsNeed, hch, hvn, hgt, ite_true, hcv, sendAfterChain0Cost, hkey] <;>
                  exact Nat.le_trans (by omega) (Nat.add_le_add_left (Nat.le_add_right _ _) _)
            omega
          have hret0 := hret pa2 sa2 hpa2_le hsa2_le
          rw [hres_eq] at hret0
          exact Entails.trans (by sep_perm) hret0
      · exact Or.inl ⟨ab 0 + 0x590#64, ab 0 + 0x1260#64, ch1, ch1, sOut.msg.epoch - 1#64, .error err, pa1, sa1, rfl⟩
      · exact ⟨rfl, rfl, rfl, by rw [hsk]; exact ⟨rfl, rfl⟩, by bv_omega, by bv_omega, by bv_omega, by bv_omega, hcost_p, hcost_s⟩
    · ir_call (VDec.Lift.abiCallSpecSret 2 0 (chainSendKeyCallSpec F m.Heap m.Block (ab 0 + 0x590#64)
        (ab 0 + 0x1260#64) ch1 ch2 (sOut.msg.epoch - 1#64) (.ok (idx, keyBs)) pa1 sa1 B.chainSendKeyPhys B.chainSendKeySlots B.chainSendKeyStack))
      · ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2, hsa2⟩
        dsimp only [SendKeyResultOwn]
        ir_exists pad4; ir_pure_left ⟨_, hpad4⟩
        ir_sep_rw [ptsToU64_eq_ptsTo (ab 0 + 0x1260#64)]
        ir_sep_rw [ptsTo_split2 (ab 0 + 0x1260#64) (leBytes64 0#64) 4 4 (by decide) (by bv_omega)]
        ir_steps
        ir_branch_bv hbit0
        · ir_alloca_reclaim (ab 0 + 0x1260#64), 4
          ir_alloca_reclaim (ab 0 + 0x1260#64 + 4#64), 4
          ir_alloca_reclaim (ab 0 + 0x1260#64 + 8#64), 4
          ir_alloca_reclaim (ab 0 + 0x1260#64 + 0x0c#64), 4
          ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1260#64 + 4#64) 4 4 rfl (by decide)]
          ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1260#64 + 8#64) 8 4 rfl (by decide)]
          ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1260#64 + 0x0c#64) 12 4 rfl (by decide)]
          -- Split 0x00..0x30 -> 0x00(4)+0x04(4)+0x08(0x28), 0x590+0x58..0x1260, 0x1288..0x1bc0, 0x1bd0..0x1d70
          ir_sep_rw [ptsToUninit_split_at (ab 0) (ab 0 + 0x08#64) 8 0x28 rfl (by decide)]
          ir_sep_rw [ptsToUninit_split_at (ab 0) (ab 0 + 0x04#64) 4 4 rfl (by decide)]
          ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x590#64 + 0x58#64) (ab 0 + 0x670#64) (0xe0 - 0x58) (0x1260 - 0x670) (by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl) (by decide)]
          ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x670#64) (ab 0 + 0xd90#64) (0xd90 - 0x670) (0x1260 - 0xd90) (by rw [BitVec.add_assoc]; rfl) (by decide)]
          ir_sep_rw [ptsToUninit_split_at (ab 0 + 0xd90#64) (ab 0 + 0xdd8#64) 72 (0x1260 - 0xdd8) (by rw [BitVec.add_assoc]; rfl) (by decide)]
          ir_sep_rw [ptsToUninit_split_at (ab 0 + 0xdd8#64) (ab 0 + 0xff0#64) (0xff0 - 0xdd8) (0x1260 - 0xff0) (by rw [BitVec.add_assoc]; rfl) (by decide)]
          ir_sep_rw [ptsToUninit_split_at (ab 0 + 0xff0#64) (ab 0 + 0x1008#64) 24 (0x1260 - 0x1008) (by rw [BitVec.add_assoc]; rfl) (by decide)]
          ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1008#64) (ab 0 + 0x1060#64) (0x1060 - 0x1008) (0x1260 - 0x1060) (by rw [BitVec.add_assoc]; rfl) (by decide)]
          ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1060#64) (ab 0 + 0x10b0#64) 0x50 (0x1260 - 0x10b0) (by rw [BitVec.add_assoc]; rfl) (by decide)]
          ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1288#64) (ab 0 + 0x1600#64) (0x3a0 - 40) (0x1bc0 - 0x1600) (by rw [BitVec.add_assoc]; rfl) (by decide)]
          ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1bd0#64) (ab 0 + 0x1be0#64) 0x10 (0x1d70 - 0x1be0) (by rw [BitVec.add_assoc]; rfl) (by decide)]
          ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1be0#64) (ab 0 + 0x1bf0#64) 0x10 (0x1d70 - 0x1bf0) (by rw [BitVec.add_assoc]; rfl) (by decide)]
          ir_sep_rw [show SpqrByteVecOwn m.Block (ab 0 + 0x1260#64 + 0x10#64) .full keyBs =
            SpqrByteVecOwn m.Block (ab 0 + 0x1270#64) .full keyBs by rw [BitVec.add_assoc]; rfl]
          have hch1_len : ch1.links.length ≤ ch0.links.length + 1 := by
            cases hkey : sOut.key with
            | none => simp only [hkey] at hadd1; rw [hadd1]; omega
            | some es =>
              simp only [hkey] at hadd1
              obtain ⟨ch1', hadd', hlen'⟩ := addEpoch_ok_of_chain0 hc0 hkey hnp
              rw [hadd1] at hadd'; injection hadd' with hEq; rw [hEq]; omega
          have hch2_mal : 112 * ch2.links.length ≤ MAX_MALLOC_REQ := by
            rcases hc0 with ⟨cPb, hch, hfp⟩ | ⟨_, vn, _, _, hcv⟩
            · have hm := hmax_links cPb ch0 hch hfp; omega
            · have hcv_len := chainFromVn_links_len hcv; unfold MAX_MALLOC_REQ; omega
          have hpb_len : (encodeState { inner := some (.v1 sOut.state.into_pb), versionNegotiation := stPb.versionNegotiation, chain := some ch2.intoPb }).length ≤ 1360000 :=
            hst_le _ hres_eq
          have hfit : (encodeState { inner := some (.v1 sOut.state.into_pb), versionNegotiation := stPb.versionNegotiation, chain := some ch2.intoPb }).length ≤ MAX_MALLOC_REQ := by
            unfold MAX_MALLOC_REQ; omega
          have hle_p_full : (match stPb.chain with | some _ => 0 | none => B.chainFromVnPhys) +
              (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length) +
              B.chainSendKeyPhys +
              (optAllocPhysCost (112 * ch2.links.length) + B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed) ≤
              sendChainPhysNeed F B encodePhysNeed stPb sOut := by
            have hsc : sendAfterChain0Cost F B.chainAddEpochPhys B.chainSendKeyPhys optAllocPhysCost
                (B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed) sOut ch0 =
                (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length) +
                B.chainSendKeyPhys +
                (optAllocPhysCost (112 * ch2.links.length) + (B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed)) := by
              unfold sendAfterChain0Cost
              cases hkey : sOut.key <;> simp only [hkey] at hadd1 ⊢
              · rw [← hadd1, hsk]
              · rw [hadd1]; dsimp only [Except.toOption]; rw [hsk]
            rcases hc0 with ⟨cPb, hch, hfp⟩ | ⟨hch, vn, hvn, hgt, hcv⟩
            · simp only [sendChainPhysNeed, hch, hfp]; rw [hsc]; omega
            · simp only [sendChainPhysNeed, hch, hvn, hgt, ite_true, hcv]; rw [hsc]; omega
          have hle_s_full : (match stPb.chain with | some _ => 0 | none => B.chainFromVnSlots) +
              (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length) +
              B.chainSendKeySlots +
              (optAllocSlotsCost (112 * ch2.links.length) + B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed) ≤
              sendChainSlotsNeed F B encodeSlotsNeed stPb sOut := by
            have hsc : sendAfterChain0Cost F B.chainAddEpochSlots B.chainSendKeySlots optAllocSlotsCost
                (B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed) sOut ch0 =
                (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length) +
                B.chainSendKeySlots +
                (optAllocSlotsCost (112 * ch2.links.length) + (B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed)) := by
              unfold sendAfterChain0Cost
              cases hkey : sOut.key <;> simp only [hkey] at hadd1 ⊢
              · rw [← hadd1, hsk]
              · rw [hadd1]; dsimp only [Except.toOption]; rw [hsk]
            rcases hc0 with ⟨cPb, hch, hfp⟩ | ⟨hch, vn, hvn, hgt, hcv⟩
            · simp only [sendChainSlotsNeed, hch, hfp]; rw [hsc]; omega
            · simp only [sendChainSlotsNeed, hch, hvn, hgt, ite_true, hcv]; rw [hsc]; omega
          have hrem_p : optAllocPhysCost (112 * ch2.links.length) + B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed ≤ pa2 := by omega
          have hrem_s : optAllocSlotsCost (112 * ch2.links.length) + B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed ≤ sa2 := by omega
          have hif_emp : (if dropFlag.toNat % 2 = 1 ∧ dropCap ≠ 0 ∧ BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64
              then ptsToUninit x27 dropCap ∗ m.Block x27 dropCap else emp) = emp := by
            split_ifs with h
            · exfalso; rcases hdrop_none h.1 with h0 | hff
              · exact h.2.1 h0
              · exact h.2.2 hff
            · rfl
          refine VDec.IR.IRReaches.conseq (by rw [hif_emp]; sep_perm)
            (b64_into_pb_to_b73 pl m F K B abortPre callocStack ab retQ dqJt hab_al hab_bnd sretPtr hsret_bnd
              sOut.msg idx keyBs ch2 hch2_mal sOut.state hbok stPb.versionNegotiation
              dropCap x27 dropFlag x23 hdc hnz1 encodePhysNeed encodeSlotsNeed pa2 sa2
              { inner := some (.v1 sOut.state.into_pb), versionNegotiation := stPb.versionNegotiation, chain := some ch2.intoPb }
              rfl hfit (henc_p _ hpb_len) (henc_s _ hpb_len) hrem_p hrem_s _ ?_)
          intro pa3 sa3 hpa3 hsa3
          ir_sep_rw [messageOwn_to_uninit (ab 0 + 0x1d70#64) sOut.msg]
          ir_sep_rw [ptsToUninit_join2 (ab 0) (ab 0 + 0x04#64) 4 4 rfl (by decide)]
          ir_sep_rw [ptsToUninit_join2 (ab 0) (ab 0 + 0x08#64) 8 0x28 rfl (by decide)]
          ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x590#64) 0x60 0xe0 (by bv_omega) (by decide)]
          ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x670#64) 0x140 (0xd90 - 0x670) (by bv_omega) (by decide)]
          ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xd90#64) (0xd90 - 0x530) 72 (by bv_omega) (by decide)]
          ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xdd8#64) (0xdd8 - 0x530) (0xff0 - 0xdd8) (by bv_omega) (by decide)]
          ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xff0#64) (0xff0 - 0x530) 24 (by bv_omega) (by decide)]
          ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1008#64) (0x1008 - 0x530) (0x1060 - 0x1008) (by bv_omega) (by decide)]
          ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1060#64) (0x1060 - 0x530) 0x50 (by bv_omega) (by decide)]
          ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x10b0#64) (0x10b0 - 0x530) (0x1260 - 0x10b0) (by bv_omega) (by decide)]
          ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1260#64) (0x1260 - 0x530) 0x3a0 (by bv_omega) (by decide)]
          ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1600#64) (0x1600 - 0x530) (0x1bc0 - 0x1600) (by bv_omega) (by decide)]
          ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1bd0#64) (ab 0 + 0x1be0#64) 0x10 0x10 (by bv_omega) (by decide)]
          ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1bd0#64) (ab 0 + 0x1bf0#64) 0x20 (0x1d70 - 0x1bf0) (by bv_omega) (by decide)]
          refine VDec.IR.IRReaches.conseq (by sep_perm)
            (b99_finish_chain pl m F K B abortPre callocStack ab retQ x23 isNone pa3 sa3 _ hx23 ?_)
          have hpa3_le : pa - sendChainPhysNeed F B encodePhysNeed stPb sOut ≤ pa3 := by omega
          have hsa3_le : sa - sendChainSlotsNeed F B encodeSlotsNeed stPb sOut ≤ sa3 := by omega
          have hret0 := hret pa3 sa3 hpa3_le hsa3_le
          rw [hres_eq] at hret0
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsToUninit (ab 0) 0x30 ∗ ptsToUninit (ab 0 + 0x30#64) 0x30 ∗ ptsToUninit (ab 0 + 0x60#64) 0x50 ∗
             ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗ ptsToUninit (ab 0 + 0x190#64) 0x3a0 ∗
             ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗ ptsToUninit (ab 0 + 0x1bc0#64) 16 ∗
             ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ ptsToUninit (ab 0 + 0x1d70#64) 48 ∗
             ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0)) ∗
            SendResultOwn m.Block sretPtr .full
              (.ok { state := encodeState { inner := some (.v1 sOut.state.into_pb), versionNegotiation := stPb.versionNegotiation, chain := some ch2.intoPb },
                     msg := sOut.msg.serialize idx, key := if keyBs.isEmpty then none else some keyBs }) ∗
            ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa3 sa3 ∗ R) ?_
          refine Entails.trans (sepConj_mono_left _ (merge_uninit_frame (ab 0))) ?_
          exact Entails.trans (by sep_perm) hret0
        · exfalso; simp [leBytes64, word32OfBytesLE] at hbit0
      · exact Or.inl ⟨ab 0 + 0x590#64, ab 0 + 0x1260#64, ch1, ch2, sOut.msg.epoch - 1#64, .ok (idx, keyBs), pa1, sa1, rfl⟩
      · exact ⟨rfl, rfl, rfl, by rw [hsk]; exact ⟨rfl, rfl⟩, by bv_omega, by bv_omega, by bv_omega, by bv_omega, hcost_p, hcost_s⟩
  -- Main dispatch via b50_dispatch_core -> B51 / B60
  refine VDec.IR.IRReaches.conseq (by sep_perm)
    (b50_dispatch_core pl m F K B abortPre callocStack ab retQ hab_al hab_bnd stPb sOut
      epoch msgTag esCap x27 sretPtr _ ?_ ?_)
  · intro hch_none
    refine VDec.IR.IRReaches.conseq (by sep_perm)
      (b60_from_vn_core pl m F K B abortPre callocStack ab retQ hab_al hab_bnd stPb.versionNegotiation sOut
        esCap x27 sretPtr pa sa _ ?_ ?_ ?_ ?_ ?_)
    · intro hvn_none
      have hres_eq := sendAfterStates_missing_chain_vn (F := F) (K := K) (sOut := sOut) hch_none hvn_none
      -- Drop 0x1bc0..0x1bd0 (u64 pair in sOut.key = some, already uninit in none) into b68
      have hdrop_es : (match sOut.key with
          | none => ⌜esCap = vecNoneNicheWord⌝ ∗ ptsToUninit (ab 0 + 0x1bc0#64) 16
          | some es =>
            ∃ₛ cap : Nat,
              ⌜esCap = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
                x27 ≠ 0#64 ∧ x27.toNat + cap ≤ 2 ^ 64⌝ ∗
              ptsToU64 (ab 0 + 0x1bc0#64) .full (BitVec.ofNat 64 es.secret.length) ∗
              ptsToU64 (ab 0 + 0x1bc8#64) .full es.epoch ∗
              (if cap = 0 then emp else ptsTo x27 .full es.secret ∗
                ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗ m.Block x27 cap)) ⊢
          |==> (ptsToUninit (ab 0 + 0x1bc0#64) 16 ∗
            match sOut.key with
            | none => ⌜esCap = vecNoneNicheWord⌝
            | some es =>
              ∃ₛ cap : Nat,
                ⌜esCap = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
                  x27 ≠ 0#64 ∧ x27.toNat + cap ≤ 2 ^ 64⌝ ∗
                (if cap = 0 then emp else ptsTo x27 .full es.secret ∗
                  ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗ m.Block x27 cap)) := by
        cases sOut.key with
        | none => dsimp only; exact Entails.trans (by sep_perm) (bupd_intro _)
        | some es =>
          apply sepExists_elim; intro cap; apply pure_sepConj_elim_left; intro hc
          have hj := ptsToUninit_join2 (ab 0 + 0x1bc0#64) (ab 0 + 0x1bc8#64) 8 8 (by bv_omega) (by decide)
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsToU64 (ab 0 + 0x1bc0#64) .full (BitVec.ofNat 64 es.secret.length) ∗
             ptsToU64 (ab 0 + 0x1bc8#64) .full es.epoch) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _) (ptsToU64_to_uninit _ _))
            (Entails.trans (bupd_sepConj _ _) (bupd_mono (Entails.of_eq hj))))) ?_
          refine Entails.trans (bupd_frame_r _ _) (bupd_mono (sepConj_mono_right _ ?_))
          refine Entails.trans ?_ (sepExists_intro _ cap)
          exact pure_sepConj_intro_left hc Entails.rfl
      ir_sep_rw [hdrop_es, messageOwn_to_uninit (ab 0 + 0x1d70#64) sOut.msg]
      refine VDec.IR.IRReaches.conseq (by sep_cancel; exact Entails.rfl)
        (b68_chain_not_avail_to_b99 pl m F K B abortPre callocStack ab retQ sretPtr hsret_bnd
          sOut.state sOut.key esCap x27 vecNoneNicheWord none pa sa
          (OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none ∗
           ptsToUninit (ab 0) 0x30 ∗ ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
           ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗ ptsToUninit (ab 0 + 0x1bc0#64) 16 ∗
           ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ ptsToUninit (ab 0 + 0x1d70#64) 48 ∗
           ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗
           ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ?_)
      refine VDec.IR.IRReaches.conseq (by simp only [ite_true]; sep_perm)
        (b99_finish_chain pl m F K B abortPre callocStack ab retQ vecNoneNicheWord true pa sa _
          ⟨fun _ => rfl, fun h => by cases h⟩ ?_)
      have hret0 := hret pa sa (by omega) (by omega)
      rw [hres_eq] at hret0
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit (ab 0) 0x30 ∗ ptsToUninit (ab 0 + 0x30#64) 0x30 ∗ ptsToUninit (ab 0 + 0x60#64) 0x50 ∗
         ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗ ptsToUninit (ab 0 + 0x190#64) 0x3a0 ∗
         ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗ ptsToUninit (ab 0 + 0x1bc0#64) 16 ∗
         ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ ptsToUninit (ab 0 + 0x1d70#64) 48 ∗
         ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0)) ∗
        SendResultOwn m.Block sretPtr .full (.error (.err .chainNotAvailable)) ∗
        ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa sa ∗ R) ?_
      refine Entails.trans (sepConj_mono_left _ (merge_uninit_frame (ab 0))) ?_
      exact Entails.trans (by sep_perm) hret0
    · intro vn hvn_some hle
      obtain ⟨hkey_none, hres_eq⟩ := sendAfterStates_vn_le_zero (F := F) (K := K) hch_none hvn_some hle hnp
      rw [hkey_none]; dsimp only
      ir_pure_left hesCap; subst hesCap
      -- B71 -> B72 -> B73
      ir_enter; ir_branch_bv hbr71
      · exfalso; simp [vecNoneNicheWord] at hbr71
      · ir_sep_rw [ptsToUninit_split_at (ab 0) (ab 0 + 0x08#64) 8 0x28 rfl (by decide)]
        ir_sep_rw [ptsToUninit_split_at (ab 0) (ab 0 + 0x04#64) 4 4 rfl (by decide)]
        ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x08#64) (ab 0 + 0x28#64) 32 8 (by rw [BitVec.add_assoc]; rfl) (by decide)]
        ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x08#64) (ab 0 + 0x10#64) 8 24 (by rw [BitVec.add_assoc]; rfl) (by decide)]
        ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x530#64) (ab 0 + 0x590#64) 0x60 (0x1bc0 - 0x590) (by rw [BitVec.add_assoc]; rfl) (by decide)]
        ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x590#64) (ab 0 + 0x670#64) 0xe0 (0x1bc0 - 0x670) (by rw [BitVec.add_assoc]; rfl) (by decide)]
        ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x670#64) (ab 0 + 0xd90#64) (0xd90 - 0x670) (0x1bc0 - 0xd90) (by rw [BitVec.add_assoc]; rfl) (by decide)]
        ir_sep_rw [ptsToUninit_split_at (ab 0 + 0xd90#64) (ab 0 + 0xdd8#64) 72 (0x1bc0 - 0xdd8) (by rw [BitVec.add_assoc]; rfl) (by decide)]
        ir_sep_rw [ptsToUninit_split_at (ab 0 + 0xdd8#64) (ab 0 + 0xff0#64) (0xff0 - 0xdd8) (0x1bc0 - 0xff0) (by rw [BitVec.add_assoc]; rfl) (by decide)]
        ir_sep_rw [ptsToUninit_split_at (ab 0 + 0xff0#64) (ab 0 + 0x1008#64) 24 (0x1bc0 - 0x1008) (by rw [BitVec.add_assoc]; rfl) (by decide)]
        ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1008#64) (ab 0 + 0x1060#64) (0x1060 - 0x1008) (0x1bc0 - 0x1060) (by rw [BitVec.add_assoc]; rfl) (by decide)]
        ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1060#64) (ab 0 + 0x1090#64) 0x30 (0x1bc0 - 0x1090) (by rw [BitVec.add_assoc]; rfl) (by decide)]
        ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1090#64) (ab 0 + 0x1260#64) (0x1260 - 0x1090) (0x1bc0 - 0x1260) (by rw [BitVec.add_assoc]; rfl) (by decide)]
        ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1260#64) (ab 0 + 0x1600#64) 0x3a0 (0x1bc0 - 0x1600) (by rw [BitVec.add_assoc]; rfl) (by decide)]
        ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1bd0#64) (ab 0 + 0x1be0#64) 0x10 (0x1d70 - 0x1be0) (by rw [BitVec.add_assoc]; rfl) (by decide)]
        ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1be0#64) (ab 0 + 0x1bf0#64) 0x10 (0x1d70 - 0x1bf0) (by rw [BitVec.add_assoc]; rfl) (by decide)]
        ir_materialize_uninit (ab 0 + 0xd90#64), dummyTail, hdummyTail
        ir_enter; ir_steps
        have hpb_len : (encodeState { inner := some (.v1 sOut.state.into_pb), versionNegotiation := some vn, chain := none }).length ≤ 1360000 :=
          hst_le _ hres_eq
        have hfit : (encodeState { inner := some (.v1 sOut.state.into_pb), versionNegotiation := some vn, chain := none }).length ≤ MAX_MALLOC_REQ := by
          unfold MAX_MALLOC_REQ; omega
        have hrem_p : B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed ≤ pa := by
          simp only [sendChainPhysNeed, hch_none, hvn_some, hle, Bool.false_eq_true, ite_false] at hpa; omega
        have hrem_s : B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed ≤ sa := by
          simp only [sendChainSlotsNeed, hch_none, hvn_some, hle, Bool.false_eq_true, ite_false] at hsa; omega
        rw [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl,
            show (vecNoneNicheWord : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl]
        refine VDec.IR.IRReaches.conseq (by
            simp only [ite_true, show ¬((1#64 : BitVec 64).toNat % 2 = 1 ∧ 2 ^ 64 - 1 ≠ 0 ∧
              BitVec.ofNat 64 (2 ^ 64 - 1) ≠ 0xffffffffffffffff#64) by decide, ite_false]
            sep_perm)
          (b73_serialize_encode_drop_ok pl m F K B abortPre callocStack ab retQ dqJt hab_al hab_bnd sretPtr hsret_bnd
            sOut.msg 0#32 sOut.state hbok (some vn) none (BitVec.ofNat 64 (2 ^ 64 - 1)) dummyTail emp
            hdummyTail ⟨fun _ => rfl, fun _ h => by cases h⟩
            (fun dst hdst => by
              unfold OptChainPBOwn; refine Entails.trans ?_ (sepExists_intro _ dummyTail)
              exact pure_sepConj_intro_left ⟨hdst, hdummyTail⟩ (by sep_perm))
            [] 0 1#64 ⟨Nat.le_refl _, by decide, by decide, by decide⟩
            (2 ^ 64 - 1) x27 1#64 (BitVec.ofNat 64 (2 ^ 64 - 1))
            (Or.inr (Or.inl (by decide))) (fun _ _ h => absurd (by decide) h)
            encodePhysNeed encodeSlotsNeed pa sa _ rfl hfit (henc_p _ hpb_len) (henc_s _ hpb_len)
            hrem_p hrem_s _ ?_)
        intro pa1 sa1 hpa1 hsa1
        ir_sep_rw [messageOwn_to_uninit (ab 0 + 0x1d70#64) sOut.msg]
        ir_sep_rw [ptsToUninit_join2 (ab 0) (ab 0 + 0x04#64) 4 4 rfl (by decide)]
        ir_sep_rw [ptsToUninit_join2 (ab 0) (ab 0 + 0x08#64) 8 0x28 rfl (by decide)]
        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x590#64) 0x60 0xe0 (by bv_omega) (by decide)]
        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x670#64) 0x140 (0xd90 - 0x670) (by bv_omega) (by decide)]
        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xd90#64) (0xd90 - 0x530) 72 (by bv_omega) (by decide)]
        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xdd8#64) (0xdd8 - 0x530) (0xff0 - 0xdd8) (by bv_omega) (by decide)]
        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0xff0#64) (0xff0 - 0x530) 24 (by bv_omega) (by decide)]
        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1008#64) (0x1008 - 0x530) (0x1060 - 0x1008) (by bv_omega) (by decide)]
        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1060#64) (0x1060 - 0x530) 0x30 (by bv_omega) (by decide)]
        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1090#64) (0x1090 - 0x530) (0x1260 - 0x1090) (by bv_omega) (by decide)]
        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1260#64) (0x1260 - 0x530) 0x3a0 (by bv_omega) (by decide)]
        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x530#64) (ab 0 + 0x1600#64) (0x1600 - 0x530) (0x1bc0 - 0x1600) (by bv_omega) (by decide)]
        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1bd0#64) (ab 0 + 0x1be0#64) 0x10 0x10 (by bv_omega) (by decide)]
        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1bd0#64) (ab 0 + 0x1bf0#64) 0x20 (0x1d70 - 0x1bf0) (by bv_omega) (by decide)]
        refine VDec.IR.IRReaches.conseq (by simp only [ite_true]; sep_perm)
          (b99_finish_chain pl m F K B abortPre callocStack ab retQ vecNoneNicheWord true pa1 sa1 _
            ⟨fun _ => rfl, fun h => by cases h⟩ ?_)
        have hpa1_le : pa - sendChainPhysNeed F B encodePhysNeed stPb sOut ≤ pa1 := by
          have he := henc_p _ hpb_len
          simp only [sendChainPhysNeed, hch_none, hvn_some, hle, Bool.false_eq_true, ite_false]; omega
        have hsa1_le : sa - sendChainSlotsNeed F B encodeSlotsNeed stPb sOut ≤ sa1 := by
          have he := henc_s _ hpb_len
          simp only [sendChainSlotsNeed, hch_none, hvn_some, hle, Bool.false_eq_true, ite_false]; omega
        have hret0 := hret pa1 sa1 hpa1_le hsa1_le
        rw [hres_eq] at hret0
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToUninit (ab 0) 0x30 ∗ ptsToUninit (ab 0 + 0x30#64) 0x30 ∗ ptsToUninit (ab 0 + 0x60#64) 0x50 ∗
           ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗ ptsToUninit (ab 0 + 0x190#64) 0x3a0 ∗
           ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗ ptsToUninit (ab 0 + 0x1bc0#64) 16 ∗
           ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ ptsToUninit (ab 0 + 0x1d70#64) 48 ∗
           ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0)) ∗
          SendResultOwn m.Block sretPtr .full
            (.ok { state := encodeState { inner := some (.v1 sOut.state.into_pb), versionNegotiation := some vn, chain := none },
                   msg := sOut.msg.serialize 0#32, key := none }) ∗
          ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa1 sa1 ∗ R) ?_
        refine Entails.trans (sepConj_mono_left _ (merge_uninit_frame (ab 0))) ?_
        exact Entails.trans (by sep_perm) hret0
    · intro vn err errBs pa1 sa1 hvn_some hgt hcv herrBs hpa1 hsa1
      have hres_eq := sendAfterStates_chainFromVn_err (F := F) (K := K) (sOut := sOut) hch_none hvn_some hgt hcv
      have hdrop_es : (match sOut.key with
          | none => ⌜esCap = vecNoneNicheWord⌝ ∗ ptsToUninit (ab 0 + 0x1bc0#64) 16
          | some es =>
            ∃ₛ cap : Nat,
              ⌜esCap = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
                x27 ≠ 0#64 ∧ x27.toNat + cap ≤ 2 ^ 64⌝ ∗
              ptsToU64 (ab 0 + 0x1bc0#64) .full (BitVec.ofNat 64 es.secret.length) ∗
              ptsToU64 (ab 0 + 0x1bc8#64) .full es.epoch ∗
              (if cap = 0 then emp else ptsTo x27 .full es.secret ∗
                ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗ m.Block x27 cap)) ⊢
          |==> (ptsToUninit (ab 0 + 0x1bc0#64) 16 ∗
            match sOut.key with
            | none => ⌜esCap = vecNoneNicheWord⌝
            | some es =>
              ∃ₛ cap : Nat,
                ⌜esCap = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
                  x27 ≠ 0#64 ∧ x27.toNat + cap ≤ 2 ^ 64⌝ ∗
                (if cap = 0 then emp else ptsTo x27 .full es.secret ∗
                  ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗ m.Block x27 cap)) := by
        cases sOut.key with
        | none => dsimp only; exact Entails.trans (by sep_perm) (bupd_intro _)
        | some es =>
          apply sepExists_elim; intro cap; apply pure_sepConj_elim_left; intro hc
          have hj := ptsToUninit_join2 (ab 0 + 0x1bc0#64) (ab 0 + 0x1bc8#64) 8 8 (by bv_omega) (by decide)
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsToU64 (ab 0 + 0x1bc0#64) .full (BitVec.ofNat 64 es.secret.length) ∗
             ptsToU64 (ab 0 + 0x1bc8#64) .full es.epoch) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _) (ptsToU64_to_uninit _ _))
            (Entails.trans (bupd_sepConj _ _) (bupd_mono (Entails.of_eq hj))))) ?_
          refine Entails.trans (bupd_frame_r _ _) (bupd_mono (sepConj_mono_right _ ?_))
          refine Entails.trans ?_ (sepExists_intro _ cap)
          exact pure_sepConj_intro_left hc Entails.rfl
      ir_sep_rw [hdrop_es, messageOwn_to_uninit (ab 0 + 0x1d70#64) sOut.msg]
      refine VDec.IR.IRReaches.conseq (by dsimp only [OptVersionNegotiationPBOwn]; sep_cancel; exact Entails.rfl)
        (b66_err_drop_to_b99 pl m F K B abortPre callocStack ab retQ sretPtr hsret_bnd err errBs herrBs
          sOut.state sOut.key esCap x27 vecNoneNicheWord (some vn) pa1 sa1
          (OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none ∗
           ptsToUninit (ab 0) 0x30 ∗ ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
           ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗ ptsToUninit (ab 0 + 0x1bc0#64) 16 ∗
           ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ ptsToUninit (ab 0 + 0x1d70#64) 48 ∗
           ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗
           ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ?_)
      refine VDec.IR.IRReaches.conseq (by simp only [ite_true]; sep_perm)
        (b99_finish_chain pl m F K B abortPre callocStack ab retQ vecNoneNicheWord true pa1 sa1 _
          ⟨fun _ => rfl, fun h => by cases h⟩ ?_)
      have hpa1_le : pa - sendChainPhysNeed F B encodePhysNeed stPb sOut ≤ pa1 := by
        simp only [sendChainPhysNeed, hch_none, hvn_some, hgt, ite_true, hcv]; omega
      have hsa1_le : sa - sendChainSlotsNeed F B encodeSlotsNeed stPb sOut ≤ sa1 := by
        simp only [sendChainSlotsNeed, hch_none, hvn_some, hgt, ite_true, hcv]; omega
      have hret0 := hret pa1 sa1 hpa1_le hsa1_le
      rw [hres_eq] at hret0
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit (ab 0) 0x30 ∗ ptsToUninit (ab 0 + 0x30#64) 0x30 ∗ ptsToUninit (ab 0 + 0x60#64) 0x50 ∗
         ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗ ptsToUninit (ab 0 + 0x190#64) 0x3a0 ∗
         ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗ ptsToUninit (ab 0 + 0x1bc0#64) 16 ∗
         ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ ptsToUninit (ab 0 + 0x1d70#64) 48 ∗
         ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0)) ∗
        SendResultOwn m.Block sretPtr .full (.error (.err err)) ∗
        ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa1 sa1 ∗ R) ?_
      refine Entails.trans (sepConj_mono_left _ (merge_uninit_frame (ab 0))) ?_
      exact Entails.trans (by sep_perm) hret0
    · intro vn ch0 ch1 pa2 sa2 dropCap dropFlag hvn_some hgt hcv hadd1 hpa2 hsa2 hdc hnz1 hdrop_none
      have hc0 : Chain0Reached F stPb ch0 := Or.inr ⟨hch_none, vn, hvn_some, hgt, hcv⟩
      rw [← hvn_some]
      refine VDec.IR.IRReaches.conseq (by simp only [ite_true]; sep_perm)
        (h56_ok ch0 ch1 vecNoneNicheWord true pa2 sa2 dropCap dropFlag hc0 hadd1
          ⟨fun _ => rfl, fun h => by cases h⟩ hdc hnz1 hdrop_none (by simp [hch_none]; omega) (by simp [hch_none]; omega))
    · intro vn hvn_some hgt
      refine ⟨by simp only [sendChainPhysNeed, hch_none, hvn_some, hgt, ite_true] at hpa; cases chainFromVersionNegotiation (spqrHkdfWith F) vn <;> omega,
        by simp only [sendChainSlotsNeed, hch_none, hvn_some, hgt, ite_true] at hsa; cases chainFromVersionNegotiation (spqrHkdfWith F) vn <;> omega, ?_⟩
      intro ch0 hcv
      have hc0 : Chain0Reached F stPb ch0 := Or.inr ⟨hch_none, vn, hvn_some, hgt, hcv⟩
      have hlen0 := chainFromVn_links_len hcv
      cases hkey : sOut.key with
      | none =>
        have hc1 : Chain1Reached F stPb sOut.key ch0 := ⟨ch0, hc0, by simp [hkey]⟩
        obtain ⟨hep_ne, _⟩ := sendKey_step_of_chain1 hc1 hnp
        refine ⟨⟨ch0, rfl⟩, hep_ne,
          by simp only [sendChainPhysNeed, hch_none, hvn_some, hgt, ite_true, hcv, sendAfterChain0Cost, hkey] at hpa ⊢; omega,
          by simp only [sendChainSlotsNeed, hch_none, hvn_some, hgt, ite_true, hcv, sendAfterChain0Cost, hkey] at hsa ⊢; omega⟩
      | some es =>
        obtain ⟨ch1, hadd_ok, _⟩ := addEpoch_ok_of_chain0 hc0 hkey hnp
        have hc1 : Chain1Reached F stPb sOut.key ch1 := ⟨ch0, hc0, by simp [hkey, hadd_ok]⟩
        obtain ⟨hep_ne, _⟩ := sendKey_step_of_chain1 hc1 hnp
        refine ⟨⟨ch1, ⟨hadd_ok, by rw [hlen0]; unfold MAX_MALLOC_REQ; decide⟩⟩, hep_ne,
          by
            have hle : B.chainFromVnPhys + B.chainAddEpochPhys ch0.links.length ≤ sendChainPhysNeed F B encodePhysNeed stPb sOut := by
              simp only [sendChainPhysNeed, hch_none, hvn_some, hgt, ite_true, hcv, sendAfterChain0Cost, hkey]
              exact Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) _
            dsimp only; omega,
          by
            have hle : B.chainFromVnSlots + B.chainAddEpochSlots ch0.links.length ≤ sendChainSlotsNeed F B encodeSlotsNeed stPb sOut := by
              simp only [sendChainSlotsNeed, hch_none, hvn_some, hgt, ite_true, hcv, sendAfterChain0Cost, hkey]
              exact Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) _
            dsimp only; omega⟩
  · intro cPb chCap hch_some hchCap
    refine VDec.IR.IRReaches.conseq (by dsimp only [OptChainPBOwn]; sep_perm)
      (b51_from_pb_core pl m F K B abortPre callocStack ab retQ hab_al hab_bnd cPb chCap hchCap sOut
        stPb.versionNegotiation esCap x27 sretPtr pa sa _ ?_ ?_ ?_)
    · intro err errBs hfp herrBs
      have hres_eq := sendAfterStates_chainFromPb_err (F := F) (K := K) (sOut := sOut) hch_some hfp
      have hdrop_es : (match sOut.key with
          | none => ⌜esCap = vecNoneNicheWord⌝ ∗ ptsToUninit (ab 0 + 0x1bc0#64) 16
          | some es =>
            ∃ₛ cap : Nat,
              ⌜esCap = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
                x27 ≠ 0#64 ∧ x27.toNat + cap ≤ 2 ^ 64⌝ ∗
              ptsToU64 (ab 0 + 0x1bc0#64) .full (BitVec.ofNat 64 es.secret.length) ∗
              ptsToU64 (ab 0 + 0x1bc8#64) .full es.epoch ∗
              (if cap = 0 then emp else ptsTo x27 .full es.secret ∗
                ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗ m.Block x27 cap)) ⊢
          |==> (ptsToUninit (ab 0 + 0x1bc0#64) 16 ∗
            match sOut.key with
            | none => ⌜esCap = vecNoneNicheWord⌝
            | some es =>
              ∃ₛ cap : Nat,
                ⌜esCap = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
                  x27 ≠ 0#64 ∧ x27.toNat + cap ≤ 2 ^ 64⌝ ∗
                (if cap = 0 then emp else ptsTo x27 .full es.secret ∗
                  ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗ m.Block x27 cap)) := by
        cases sOut.key with
        | none => dsimp only; exact Entails.trans (by sep_perm) (bupd_intro _)
        | some es =>
          apply sepExists_elim; intro cap; apply pure_sepConj_elim_left; intro hc
          have hj := ptsToUninit_join2 (ab 0 + 0x1bc0#64) (ab 0 + 0x1bc8#64) 8 8 (by bv_omega) (by decide)
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsToU64 (ab 0 + 0x1bc0#64) .full (BitVec.ofNat 64 es.secret.length) ∗
             ptsToU64 (ab 0 + 0x1bc8#64) .full es.epoch) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _) (ptsToU64_to_uninit _ _))
            (Entails.trans (bupd_sepConj _ _) (bupd_mono (Entails.of_eq hj))))) ?_
          refine Entails.trans (bupd_frame_r _ _) (bupd_mono (sepConj_mono_right _ ?_))
          refine Entails.trans ?_ (sepExists_intro _ cap)
          exact pure_sepConj_intro_left hc Entails.rfl
      ir_sep_rw [hdrop_es, messageOwn_to_uninit (ab 0 + 0x1d70#64) sOut.msg]
      refine VDec.IR.IRReaches.conseq (by sep_cancel; exact Entails.rfl)
        (b66_err_drop_to_b99 pl m F K B abortPre callocStack ab retQ sretPtr hsret_bnd err errBs herrBs
          sOut.state sOut.key esCap x27 (BitVec.ofNat 64 chCap) stPb.versionNegotiation pa sa
          (ptsToUninit (ab 0) 0x30 ∗ ptsToUninit (ab 0 + 0x60#64) 0x50 ∗
           ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗
           ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗ ptsToUninit (ab 0 + 0x1bc0#64) 16 ∗
           ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ ptsToUninit (ab 0 + 0x1d70#64) 48 ∗
           ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0) ∗
           ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ?_)
      have hne : BitVec.ofNat 64 chCap + 1#64 ≠ 0#64 := by
        intro heq
        have : (BitVec.ofNat 64 chCap + 1#64).toNat = 0 := by rw [heq]; rfl
        have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1] at this; omega
      refine VDec.IR.IRReaches.conseq (by simp only [Bool.false_eq_true, ite_false]; sep_perm)
        (b99_finish_chain pl m F K B abortPre callocStack ab retQ (BitVec.ofNat 64 chCap) false pa sa _
          ⟨(fun h => by cases h), fun _ => hne⟩ ?_)
      have hret0 := hret pa sa (by omega) (by omega)
      rw [hres_eq] at hret0
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit (ab 0) 0x30 ∗ ptsToUninit (ab 0 + 0x30#64) 0x30 ∗ ptsToUninit (ab 0 + 0x60#64) 0x50 ∗
         ptsToUninit (ab 0 + 0xb0#64) (0x190 - 0xb0) ∗ ptsToUninit (ab 0 + 0x190#64) 0x3a0 ∗
         ptsToUninit (ab 0 + 0x530#64) (0x1bc0 - 0x530) ∗ ptsToUninit (ab 0 + 0x1bc0#64) 16 ∗
         ptsToUninit (ab 0 + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ ptsToUninit (ab 0 + 0x1d70#64) 48 ∗
         ptsToUninit (ab 0 + 0x1da0#64) (0x1f20 - 0x1da0)) ∗
        SendResultOwn m.Block sretPtr .full (.error (.err err)) ∗
        ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa sa ∗ R) ?_
      refine Entails.trans (sepConj_mono_left _ (merge_uninit_frame (ab 0))) ?_
      exact Entails.trans (by sep_perm) hret0
    · intro ch0 ch1 pa1 sa1 dropCap dropFlag hfp hadd1 hpa1 hsa1 hdc hnz1 hdrop_none
      have hc0 : Chain0Reached F stPb ch0 := Or.inl ⟨cPb, hch_some, hfp⟩
      have hne : BitVec.ofNat 64 chCap + 1#64 ≠ 0#64 := by
        intro heq
        have : (BitVec.ofNat 64 chCap + 1#64).toNat = 0 := by rw [heq]; rfl
        have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1] at this; omega
      refine VDec.IR.IRReaches.conseq (by simp only [Bool.false_eq_true, ite_false]; sep_perm)
        (h56_ok ch0 ch1 (BitVec.ofNat 64 chCap) false pa1 sa1 dropCap dropFlag hc0 hadd1
          ⟨(fun h => by cases h), fun _ => hne⟩ hdc hnz1 hdrop_none (by simp [hch_some]; omega) (by simp [hch_some]; omega))
    · intro ch0 hfp
      have hc0 : Chain0Reached F stPb ch0 := Or.inl ⟨cPb, hch_some, hfp⟩
      cases hkey : sOut.key with
      | none =>
        have hc1 : Chain1Reached F stPb sOut.key ch0 := ⟨ch0, hc0, by simp [hkey]⟩
        obtain ⟨hep_ne, _⟩ := sendKey_step_of_chain1 hc1 hnp
        refine ⟨⟨ch0, rfl⟩, hep_ne,
          by simp only [sendChainPhysNeed, hch_some, hfp, sendAfterChain0Cost, hkey] at hpa ⊢; omega,
          by simp only [sendChainSlotsNeed, hch_some, hfp, sendAfterChain0Cost, hkey] at hsa ⊢; omega⟩
      | some es =>
        obtain ⟨ch1, hadd_ok, _⟩ := addEpoch_ok_of_chain0 hc0 hkey hnp
        have hc1 : Chain1Reached F stPb sOut.key ch1 := ⟨ch0, hc0, by simp [hkey, hadd_ok]⟩
        obtain ⟨hep_ne, _⟩ := sendKey_step_of_chain1 hc1 hnp
        refine ⟨⟨ch1, ⟨hadd_ok, hmax_links cPb ch0 hch_some hfp⟩⟩, hep_ne,
          by simp only [sendChainPhysNeed, hch_some, hfp, sendAfterChain0Cost, hkey] at hpa ⊢; omega,
          by simp only [sendChainSlotsNeed, hch_some, hfp, sendAfterChain0Cost, hkey] at hsa ⊢; omega⟩

set_option maxHeartbeats 600000 in
/-- Top-level VDec `B50 -> B56` panic theorem (`Chain::send_key` counter-overflow panic -> `⌜False⌝`). -/
theorem b50_chain_panic {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (sretPtr : BitVec 64)
    (stPb : PqRatchetState) (sOut : V1Send spqrPolyApi (spqrAuthApi F))
    (ch0 ch1 : Chain)
    (epoch msgTag esCap x27 : BitVec 64) (pa sa : Nat)
    (hc0 : Chain0Reached F stPb ch0)
    (hadd_ok : match sOut.key with
      | none => ch1 = ch0
      | some es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1)
    (hep_ne : sOut.msg.epoch ≠ 0#64)
    (hsk_err : Chain.sendKey (spqrHkdfWith F) ch1 (sOut.msg.epoch - 1#64) = .error (.panic .ctrOverflow))
    (hmax_links : ∀ cPb ch, stPb.chain = some cPb → Chain.fromPb cPb = .ok ch →
      (ch.links.length + 1) * 112 ≤ MAX_MALLOC_REQ)
    (hpa : B.chainFromVnPhys + (match sOut.key with | none => 0 | some _ => B.chainAddEpochPhys ch0.links.length) +
      B.chainSendKeyPhys ≤ pa)
    (hsa : B.chainFromVnSlots + (match sOut.key with | none => 0 | some _ => B.chainAddEpochSlots ch0.links.length) +
      B.chainSendKeySlots ≤ sa)
    (R : SepProp) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 50
      [.i64 epoch, .i64 msgTag, .i64 (statesTagWord sOut.state), .i64 sretPtr, .i64 esCap, .i64 x27]
      (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
       OptChainPBOwn m.Block (ab 0 + 0x60#64) .full stPb.chain ∗
       ptsToUninit (ab 0 + 0xb0#64) (0x550 - 0xb0) ∗
       MsgSlotAt0c00 (ab 0) epoch msgTag sOut.msg ∗
       ptsToUninit (ab 0 + 0x576#64) 10 ∗
       OptEsSlotAt0c00 m.Block (ab 0) esCap x27 sOut.key ∗
       StatesBodyOwn m.Block (ab 0 + 0x590#64) .full sOut.state ∗
       ptsToUninit (ab 0 + 0x928#64) (0x1f20 - 0x928) ∗
       m.Heap pa sa ∗ abortPre ∗ R) := by
  have h56_pan : ∀ (x23 dropFlag dropCap : BitVec 64) (pa1 sa1 : Nat) (Q : SepProp),
      B.chainSendKeyPhys ≤ pa1 → B.chainSendKeySlots ≤ sa1 →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 56
        [.i64 sOut.msg.epoch, .i64 sretPtr, .i64 dropFlag, .i64 x23, .i64 dropCap, .i64 x27]
        (ChainOwn m.Block (ab 0 + 0x590#64) .full ch1 ∗
         ptsToUninit (ab 0 + 0x590#64 + 0x58#64) (0x1bc0 - (0x590 + 0x58)) ∗
         m.Heap pa1 sa1 ∗ abortPre ∗ Q) := by
    intro x23 dropFlag dropCap pa1 sa1 Q hpa1 hsa1
    ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x590#64 + 0x58#64) (ab 0 + 0x1260#64) (0x1260 - 0x5e8) (0x1bc0 - 0x1260) (by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl) (by decide)]
    ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1260#64) (ab 0 + 0x1288#64) 0x28 (0x1bc0 - 0x1288) (by rw [BitVec.add_assoc]; rfl) (by decide)]
    ir_enter
    ir_call (VDec.Lift.abiCallSpecSret 2 0 (chainSendKeyPanicSpec F m.Heap m.Block (ab 0 + 0x590#64)
      (ab 0 + 0x1260#64) ch1 (sOut.msg.epoch - 1#64) .ctrOverflow abortPre pa1 sa1
      B.chainSendKeyPhys B.chainSendKeySlots B.chainSendKeyStack))
    · ir_pure_left h; exact False.elim h
    · exact Or.inr ⟨ab 0 + 0x590#64, ab 0 + 0x1260#64, ch1, sOut.msg.epoch - 1#64, pa1, sa1, rfl⟩
    · exact ⟨rfl, rfl, rfl, hsk_err, by bv_omega, by bv_omega, by bv_omega, by bv_omega, hpa1, hsa1⟩
  refine VDec.IR.IRReaches.conseq (by sep_perm)
    (b50_dispatch_core pl m F K B abortPre callocStack ab retQ hab_al hab_bnd stPb sOut
      epoch msgTag esCap x27 sretPtr _ ?_ ?_)
  · intro hch_none
    rcases hc0 with ⟨cPb, hch_s, _⟩ | ⟨_, vn0, hvn0, hgt0, hcv0⟩
    · rw [hch_none] at hch_s; cases hch_s
    · refine VDec.IR.IRReaches.conseq (by sep_perm)
        (b60_from_vn_core pl m F K B abortPre callocStack ab retQ hab_al hab_bnd stPb.versionNegotiation sOut
          esCap x27 sretPtr pa sa _ ?_ ?_ ?_ ?_ ?_)
      · intro hvn_n; rw [hvn0] at hvn_n; cases hvn_n
      · intro vn hvn_s hle; rw [hvn0] at hvn_s; injection hvn_s with heq; subst heq; rw [hgt0] at hle; cases hle
      · intro vn err _ _ _ hvn_s _ hcv_e; rw [hvn0] at hvn_s; injection hvn_s with heq; subst heq; rw [hcv0] at hcv_e; cases hcv_e
      · intro vn ch0' ch1' pa2 sa2 dropCap dropFlag hvn_s _ hcv' hadd' hpa2 hsa2 _ _ _
        rw [hvn0] at hvn_s; injection hvn_s with heq; subst heq
        rw [hcv0] at hcv'; injection hcv' with hch0_eq; subst hch0_eq
        have hch1_eq : ch1' = ch1 := by
          cases hkey : sOut.key with
          | none => simp only [hkey] at hadd' hadd_ok; exact hadd'.trans hadd_ok.symm
          | some es => simp only [hkey] at hadd' hadd_ok; rw [hadd_ok] at hadd'; injection hadd' with heq; exact heq.symm
        subst hch1_eq
        exact VDec.IR.IRReaches.conseq (by sep_perm)
          (h56_pan vecNoneNicheWord dropFlag (BitVec.ofNat 64 dropCap) pa2 sa2 _
            (by cases hkey : sOut.key <;> simp only [hkey] at hpa hpa2 <;> omega)
            (by cases hkey : sOut.key <;> simp only [hkey] at hsa hsa2 <;> omega))
      · intro vn hvn_s _
        rw [hvn0] at hvn_s; injection hvn_s with heq; subst heq
        refine ⟨by omega, by omega, fun ch0' hcv' => ?_⟩
        rw [hcv0] at hcv'; injection hcv' with hch0_eq; subst hch0_eq
        have hlen0 := chainFromVn_links_len hcv0
        refine ⟨⟨ch1, ?_⟩, hep_ne,
          by cases hkey : sOut.key <;> simp only [hkey] at hpa ⊢ <;> omega,
          by cases hkey : sOut.key <;> simp only [hkey] at hsa ⊢ <;> omega⟩
        cases hkey : sOut.key <;> simp only [hkey] at hadd_ok ⊢
        · exact hadd_ok
        · exact ⟨hadd_ok, by rw [hlen0]; unfold MAX_MALLOC_REQ; decide⟩
  · intro cPb chCap hch_some hchCap
    rcases hc0 with ⟨cPb0, hch0, hfp0⟩ | ⟨hch_n, _⟩
    · rw [hch_some] at hch0; injection hch0 with heq; subst heq
      refine VDec.IR.IRReaches.conseq (by dsimp only [OptChainPBOwn]; sep_perm)
        (b51_from_pb_core pl m F K B abortPre callocStack ab retQ hab_al hab_bnd cPb chCap hchCap sOut
          stPb.versionNegotiation esCap x27 sretPtr pa sa _ ?_ ?_ ?_)
      · intro err _ hfp_e; rw [hfp0] at hfp_e; cases hfp_e
      · intro ch0' ch1' pa1 sa1 dropCap dropFlag hfp' hadd' hpa1 hsa1 _ _ _
        rw [hfp0] at hfp'; injection hfp' with hch0_eq; subst hch0_eq
        have hch1_eq : ch1' = ch1 := by
          cases hkey : sOut.key with
          | none => simp only [hkey] at hadd' hadd_ok; exact hadd'.trans hadd_ok.symm
          | some es => simp only [hkey] at hadd' hadd_ok; rw [hadd_ok] at hadd'; injection hadd' with heq; exact heq.symm
        subst hch1_eq
        exact VDec.IR.IRReaches.conseq (by sep_perm)
          (h56_pan (BitVec.ofNat 64 chCap) dropFlag (BitVec.ofNat 64 dropCap) pa1 sa1 _
            (by cases hkey : sOut.key <;> simp only [hkey] at hpa hpa1 <;> omega)
            (by cases hkey : sOut.key <;> simp only [hkey] at hsa hsa1 <;> omega))
      · intro ch0' hfp'
        rw [hfp0] at hfp'; injection hfp' with hch0_eq; subst hch0_eq
        refine ⟨⟨ch1, ?_⟩, hep_ne,
          by cases hkey : sOut.key <;> simp only [hkey] at hpa ⊢ <;> omega,
          by cases hkey : sOut.key <;> simp only [hkey] at hsa ⊢ <;> omega⟩
        cases hkey : sOut.key <;> simp only [hkey] at hadd_ok ⊢
        · exact hadd_ok
        · exact ⟨hadd_ok, hmax_links cPb ch0 hch_some hfp0⟩
    · rw [hch_some] at hch_n; cases hch_n

end LibsignalBinary.Proofs.Cli.SpqrSendVDecChain
