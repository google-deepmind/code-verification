/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSend1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPanic -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendChainPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncode5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs -- proof-setup: allow-public-import
import GeneratedLean.CliAtoms
import GeneratedLean.VDec.CliV5SpqrSendCoinsDecomp
import ProofLib.Arm64.V5
import ProofLib.Arm64.V4.Arm64ShallowBridges
import ProofLib.Arm64.V4.Arm64WpSteps
import ProofLib.Arm64.V4.Arm64ErasedSteps
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Cli.SpqrSendDefs
import LibsignalBinary.Proofs.Cli.SpqrSendReloc
import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates
import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.Cli.SpqrSendDropBase
import LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers
import LibsignalBinary.Proofs.Cli.SpqrSendPrologueBase
import LibsignalBinary.Proofs.Cli.SpqrSendVDecBase
import LibsignalBinary.Proofs.Cli.SpqrSendVDecArmsSimple
import LibsignalBinary.Proofs.Cli.SpqrSendVDecArmKU
import LibsignalBinary.Proofs.Cli.SpqrSendVDecArmHR
import LibsignalBinary.Proofs.Cli.SpqrSendVDecChain
import LibsignalBinary.Proofs.Common.FastSep

/-!
# Top-Level V5 VDec Prologue, 11-Arm Dispatch, & ABI Lifting for `spqr::send::<Coins>` (`Cli.SpqrSendVDecTop`)

Verifies `B0..B6`, `B13`, `B14` of `cliSpqrSendCoins_l2`, connects all 11 `States::send` arms to
`b51_chain_ok` / `b51_chain_panic`, and lifts via `cliSpqrSendEnvCtx_lowerSound` and
`abiCallOk_of_abiLowerSoundTermNoTpidrWith_conseq` to prove `spqr_send_coins_vdec_ok` and
`spqr_send_coins_vdec_panic` (`0-sorry`).
-/

set_option autoImplicit false
set_option maxRecDepth 4096

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVDecTop

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs StackBelow
  emp regsOwn ptsTo ptsToU16 ptsToU64 ptsToUninit Reaches
  pers_dup sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_append bupd_intro bupd_mono bupd_trans bupd_frame_r bupd_sepConj)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (AllocaId Val wpOps wpBlockTerm wpFnTerm V4CallSpec)
open ProofLib.Arm64.V4 (Arm64EnvCtx Arm64CallCfg arm64V4Arch allocaRes
  FrameChunksAbLayout wpTerm_switch_arm_erased)
open ProofLib.Arm64.V4.Bridges (abiCallOk_of_abiLowerSoundTermNoTpidrWith_conseq)
open ProofLib.Arm64.V4.ErasedSteps (wpOps_cons_assert_erased)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem VersionNegotiationPB ChainPB V1State
  PqRatchetState States V1Send PolyEncoder spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith
  spqrDecodeState send sendAfterStates pqRatchetStateToPb sendPanicsPureB)
open CryptoVerification.SpqrV1Sync.SendTotal (Encaps1Total BOkTight)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own OptVecU8Own)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Generated.Cli (cst32_off0Atom libsignal_cli_ratchet_cst16_off20Atom
  libsignal_cli_ratchet_cst16_off30Atom)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsAtom spqrSendCoinsJtAtom
  CliSpqrSendPlacement CliSpqrSendLoadedCtx ro_alias_ratchet_cst16_off30 roDataAtomLoaded_ptsTo_bounds)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn SpqrOptByteVecOwn
  OptChainPBOwn OptVersionNegotiationPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (nicheMinus2Word nicheMinus3Word
  OptPqRatchetInnerPBOwn PqRatchetStatePBOwn PqRatchetStateResultOwn StatesOwn StatesResultOwn
  SendResultOwn SpqrSendSampleNttTerminates)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad spqrSendTapeAfter
  spqrDecodeStateSpec statesFromPbSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (SpqrSendMlKemOk spqrSendNextPtrAfter spqrSendCoinsSpec
  CliSpqrSendBudgets CliSpqrSendExtDeps SignalMessageBuilder MkgGenerator)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (sckaKeyInfoAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (add_ofNat_bound relocatable_ptsTo relocatable_optChainPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (statesTagWord StatesBodyOwn
  relocatable_statesBodyOwn statesOwn_iff_tag_and_body relocatable_optPqRatchetInnerPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (send_of_decodeState_error send_of_inner_none
  send_of_statesFromPb_err not_statesFromPb_panic_of_no_panic topStateTight_v1Pb_exists_tight
  topStateTight_st0_tight statesSend_ok_of_no_panic sendAfterStates_no_panic
  spqrPolyApi_next_chunk_eq_ok bokTight_after_statesSend bokTight_auth_rootKey_len_headerReceived
  sampleNttTerminates_keysUnsampled sampleNttTerminates_headerReceived)
open LibsignalBinary.Proofs.Cli.SpqrSendPanic (spqrDecodeState_chain_max_malloc
  spqrSend_fst_ok_state_le_1360000 sendChainPhysNeed_le_uniform sendChainSlotsNeed_le_uniform
  topStateTight_send_panics_c4 spqrChainIntoPbMaxPhys)
open LibsignalBinary.Proofs.Cli.SpqrSendChainPure (sendChainPhysNeed sendChainSlotsNeed sendChainCalleeStack)
open LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1 (keysUnsampledArmPhys keysUnsampledArmSlots
  keysUnsampledArmStack)
open LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 (headerReceivedArmPhys headerReceivedArmSlots
  headerReceivedArmStack)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncode5 (spqrEncodeMaxPhysNeed spqrEncodeMaxSlotsNeed
  mallocPhysCost_le_spqrEncodeMaxPhysNeed mallocSlotsCost_le_spqrEncodeMaxSlotsNeed)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendPrologueBase (spqrErrorOwn_to_chunks
  pack_err_sendResultOwn OptVnRest optVnOwn_to_split optVnOwn_of_split optVnRest_drop_of_slt
  optVnRest_dealloc_of_not_slt v1StatePBOwn_peek_head statesTagWord_ne_minus1)
open LibsignalBinary.Proofs.Cli.SpqrSend1a (CliSpqrSendPanicExtDeps)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecBase (
  listAt regsOfGpr SpqrSendAbOk ab_mod16_of_layout allocaRes_spqrSend_eq ptsToUninit_to_allocaRes
  cliSpqrSendSymAddr cliSpqrSendSymAddr_4 cliSpqrSendSymAddr_5
  cliSpqrSendEnvCtx cliSpqrSendEnvCtx_lowerSound frame_pure_pre
  call_void call_gpr1 call_sret b103_ret_ok b101_drop_chain_ok
  ptsToUninit_split_at ptsToUninit_split2 ptsToUninit_join2 ptsTo_split2 ptsTo_join2
  ptsTo_full_to_uninit_len ptsToU64_to_uninit q16_roundtrip w64_roundtrip)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecArmsSimple (b15_arm_ekSentCt1Received_ok
  b16_arm_ct1Acknowledged_ok b21_arm_noHeaderReceived_ok b20_arm_keysSampled_ok
  b17_arm_headerSent_ok b18_arm_ct1Received_ok b19_arm_ct1Sampled_ok
  b37_arm_ekReceivedCt1Sampled_ok b36_arm_ct2Sampled_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecArmKU (b7_arm_keysUnsampled_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecArmHR (b23_arm_headerReceived_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecChain (b51_chain_ok b51_chain_panic)
open GeneratedLean.VDec.CliV5SpqrSendCoinsDecomp (cliSpqrSendCoins_cc cliSpqrSendCoins_hints
  cliSpqrSendCoins_l2)

attribute [local irreducible] CliSpqrSendLoadedCtx SpqrOnceStorageInv

/-! ## 1. Persistent `.rodata` + `MaxLogOff` Context & Pure V5 Helpers -/

private def spqrSendPersExtra (pl : LinkPlacement) : SepProp :=
  ⌜(pl.atomAddr sckaKeyInfoAtom.id).toNat + sckaKeyInfoAtom.bytes.length ≤ 2 ^ 64 ∧
    (pl.atomAddr cst32_off0Atom.id).toNat + 32 ≤ 2 ^ 64 ∧
    (pl.atomAddr spqrSendCoinsJtAtom.id).toNat + spqrSendCoinsJtAtom.size ≤ 2 ^ 64⌝ ∗
  ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off30Atom.id) .discarded libsignal_cli_ratchet_cst16_off30Atom.bytes ∗
  ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes ∗
  ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id) .discarded libsignal_cli_ratchet_cst16_off20Atom.bytes ∗
  ptsTo (pl.atomAddr sckaKeyInfoAtom.id) .discarded sckaKeyInfoAtom.bytes ∗
  ptsTo (pl.atomAddr cst32_off0Atom.id) .discarded cst32_off0Atom.bytes ∗
  ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64

private instance instSepPersistentSpqrSendPersExtra (pl : LinkPlacement) :
    SepPersistent (spqrSendPersExtra pl) := by
  unfold spqrSendPersExtra ptsToU64; infer_instance

private theorem pers_pair {P A B : SepProp} [SepPersistent P] (hA : P ⊢ A) (hB : P ⊢ B) : P ⊢ A ∗ B :=
  Entails.trans (Entails.of_eq (pers_dup P)) (sepConj_mono hA hB)

private theorem ctx_entails_spqrSendPersExtra {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {B : CliSpqrSendBudgets} {smBuild : SignalMessageBuilder} {allowOtr : Prop} {mkgGen : MkgGenerator}
    {allowMlKem : Prop} {callocStack hookStack : Nat} {abortPre : SepProp}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild allowOtr mkgGen allowMlKem)
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre allowOtr allowMlKem) :
    ctx ⊢ spqrSendPersExtra pl := by
  have hc30 : ctx ⊢ ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off30Atom.id) .discarded
      libsignal_cli_ratchet_cst16_off30Atom.bytes :=
    Entails.trans (Entails.trans (Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel))
      (ro_alias_ratchet_cst16_off30 hpl))
      (AtomSep.roDataAtomLoaded_noRelocs (atom := libsignal_cli_ratchet_cst16_off30Atom) (pl := pl) (by decide))
  have hjt_b : ctx ⊢ ⌜(pl.atomAddr spqrSendCoinsJtAtom.id).toNat % Nat.max spqrSendCoinsJtAtom.align 1 = 0 ∧
      (pl.atomAddr spqrSendCoinsJtAtom.id).toNat + spqrSendCoinsJtAtom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes :=
    Entails.trans (Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel))
      (roDataAtomLoaded_ptsTo_bounds (atom := spqrSendCoinsJtAtom) (pl := pl) (by rfl) (by decide))
  have hc20 : ctx ⊢ ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id) .discarded
      libsignal_cli_ratchet_cst16_off20Atom.bytes :=
    Entails.trans (Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel))
      (AtomSep.roDataAtomLoaded_noRelocs (atom := libsignal_cli_ratchet_cst16_off20Atom) (pl := pl) (by decide))
  have hscka_b : ctx ⊢ ⌜(pl.atomAddr sckaKeyInfoAtom.id).toNat % Nat.max sckaKeyInfoAtom.align 1 = 0 ∧
      (pl.atomAddr sckaKeyInfoAtom.id).toNat + sckaKeyInfoAtom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr sckaKeyInfoAtom.id) .discarded sckaKeyInfoAtom.bytes :=
    Entails.trans pdeps.arms_extra.ctx_scka_info
      (roDataAtomLoaded_ptsTo_bounds (atom := sckaKeyInfoAtom) (pl := pl) (by rfl) (by decide))
  have hz32_b : ctx ⊢ ⌜(pl.atomAddr cst32_off0Atom.id).toNat % Nat.max cst32_off0Atom.align 1 = 0 ∧
      (pl.atomAddr cst32_off0Atom.id).toNat + cst32_off0Atom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr cst32_off0Atom.id) .discarded cst32_off0Atom.bytes :=
    Entails.trans (Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel))
      (roDataAtomLoaded_ptsTo_bounds (atom := cst32_off0Atom) (pl := pl) (by rfl) (by decide))
  have hlog : ctx ⊢ ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 := deps.ctx_max_log
  have hall := pers_pair hc30 (pers_pair hjt_b (pers_pair hc20 (pers_pair hscka_b (pers_pair hz32_b hlog))))
  refine Entails.trans hall ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜(pl.atomAddr spqrSendCoinsJtAtom.id).toNat % Nat.max spqrSendCoinsJtAtom.align 1 = 0 ∧
      (pl.atomAddr spqrSendCoinsJtAtom.id).toNat + spqrSendCoinsJtAtom.size ≤ 2 ^ 48⌝ ∗
    ⌜(pl.atomAddr sckaKeyInfoAtom.id).toNat % Nat.max sckaKeyInfoAtom.align 1 = 0 ∧
      (pl.atomAddr sckaKeyInfoAtom.id).toNat + sckaKeyInfoAtom.size ≤ 2 ^ 48⌝ ∗
    ⌜(pl.atomAddr cst32_off0Atom.id).toNat % Nat.max cst32_off0Atom.align 1 = 0 ∧
      (pl.atomAddr cst32_off0Atom.id).toNat + cst32_off0Atom.size ≤ 2 ^ 48⌝ ∗
    (ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off30Atom.id) .discarded libsignal_cli_ratchet_cst16_off30Atom.bytes ∗
      ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes ∗
      ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id) .discarded libsignal_cli_ratchet_cst16_off20Atom.bytes ∗
      ptsTo (pl.atomAddr sckaKeyInfoAtom.id) .discarded sckaKeyInfoAtom.bytes ∗
      ptsTo (pl.atomAddr cst32_off0Atom.id) .discarded cst32_off0Atom.bytes ∗
      ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64)) ?_
  apply pure_sepConj_elim_left; intro ⟨_, hjt48⟩
  apply pure_sepConj_elim_left; intro ⟨_, hscka48⟩
  apply pure_sepConj_elim_left; intro ⟨_, hz3248⟩
  unfold spqrSendPersExtra
  refine pure_sepConj_intro_left ⟨?_, ?_, Nat.le_trans hjt48 (by decide)⟩ (by sep_perm)
  · rw [show sckaKeyInfoAtom.bytes.length = sckaKeyInfoAtom.size by decide]; exact Nat.le_trans hscka48 (by decide)
  · rw [← show cst32_off0Atom.size = 32 by decide]; exact Nat.le_trans hz3248 (by decide)

private theorem apply_lhs {P A B F Q : SepProp}
    (h1 : P ⊢ A ∗ F) (h2 : A ⊢ B) (h3 : (B ∗ F) ⊢ Q) : P ⊢ Q :=
  Entails.trans h1 (Entails.trans (sepConj_mono_left F h2) h3)

private theorem bupd_pair {A B C D : SepProp} (h1 : A ⊢ |==> B) (h2 : C ⊢ |==> D) :
    (A ∗ C) ⊢ |==> (B ∗ D) :=
  Entails.trans (sepConj_mono h1 h2) (bupd_sepConj B D)

private theorem bupd_elim_l {A B C : SepProp} (h : (A ∗ B) ⊢ |==> C) :
    ((|==> A) ∗ B) ⊢ |==> C :=
  Entails.trans (bupd_frame_r A B) (Entails.trans (bupd_mono h) (Entails.of_eq (bupd_trans C)))

private theorem elim_bupd_wpOps_store {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : ProofLib.V4.MemW} {av vv : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {P Q : SepProp}
    (hUpd : P ⊢ |==> Q)
    (hk : Q ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w av vv :: rest) env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w av vv :: rest) env k :=
  ProofLib.Arm64.V4.Bridges.wpOps_bupd_left_erased hUpd hk
    (ProofLib.Arm64.V4.Bridges.instElimBupd_wpOps_store_erased _ _ _ _ _ _ _ _ _ _).elim_bupd

private theorem elim_bupd_wpOps_store_frame {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : ProofLib.V4.MemW} {av vv : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {P A B F : SepProp}
    (hUpd : A ⊢ |==> B) (hPerm : P ⊢ A ∗ F)
    (hk : (B ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w av vv :: rest) env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w av vv :: rest) env k :=
  elim_bupd_wpOps_store (Entails.trans hPerm (Entails.trans (sepConj_mono_left F hUpd) (bupd_frame_r B F))) hk

private theorem elim_bupd_wpOps_load {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : ProofLib.V4.MemW} {av : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {P Q : SepProp}
    (hUpd : P ⊢ |==> Q)
    (hk : Q ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w av :: rest) env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w av :: rest) env k :=
  ProofLib.Arm64.V4.Bridges.wpOps_bupd_left_erased hUpd hk
    (ProofLib.Arm64.V5.instElimBupdArm64WpOpsLoad _ _ _ _ _ _ _ _ _).elim_bupd

private theorem elim_bupd_wpOps_load_frame {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : ProofLib.V4.MemW} {av : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {P A B F : SepProp}
    (hUpd : A ⊢ |==> B) (hPerm : P ⊢ A ∗ F)
    (hk : (B ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w av :: rest) env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w av :: rest) env k :=
  elim_bupd_wpOps_load (Entails.trans hPerm (Entails.trans (sepConj_mono_left F hUpd) (bupd_frame_r B F))) hk

private theorem elim_uninit_wpOps_load {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : ProofLib.V4.MemW} {av : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {p : BitVec 64} {n : Nat} {R : SepProp}
    (hk : ∀ bs : List (BitVec 8), bs.length = n →
      (ptsTo p .full bs ∗ R) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w av :: rest) env k) :
    (ptsToUninit p n ∗ R) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w av :: rest) env k :=
  (ProofLib.Arm64.V5.instElimUninitArm64WpOpsLoad _ _ _ _ _ _ _ _ _).elim_uninit p n R hk

set_option hygiene false in
local macro "elim_ex" x:ident : tactic =>
  `(tactic| ((conv_lhs => repeat rw [sepConj_assoc]); (conv_lhs => try rw [sepExists_sepConj_left]); refine sepExists_elim fun $x => ?_))

set_option hygiene false in
local macro "elim_pure" h:term : tactic =>
  `(tactic| ((conv_lhs => repeat rw [sepConj_assoc]); refine pure_sepConj_elim_left fun $h => ?_))

private theorem wp_if_split {P T F : SepProp} {b : Bool}
    (ht : b = true → P ⊢ T) (hf : b = false → P ⊢ F) :
    P ⊢ (if b = true then T else F) := by
  cases b with
  | true => simp only [↓reduceIte]; exact ht rfl
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hf rfl

private theorem v4_w128_rt {bs : List (BitVec 8)} (h : bs.length = 16) :
    Val.encodeLE .w128 (Val.decodeLE .w128 (List.take ProofLib.V4.MemW.w128.bytes (List.drop 0 bs))) = bs := by
  simp only [Val.encodeLE, Val.decodeLE, ProofLib.V4.MemW.bytes, List.drop_zero, Val.as128,
    List.take_of_length_le (le_of_eq h)]
  exact q16_roundtrip h

private theorem v4_w64_rt {bs : List (BitVec 8)} (h : bs.length = 8) :
    Val.encodeLE .w64 (Val.decodeLE .w64 (List.take ProofLib.V4.MemW.w64.bytes (List.drop 0 bs))) = bs := by
  simp only [Val.encodeLE, Val.decodeLE, ProofLib.V4.MemW.bytes, List.drop_zero, Val.as64,
    List.take_of_length_le (le_of_eq h)]
  exact w64_roundtrip h

private theorem cliSpqrSendSymAddr_2 (pl : LinkPlacement) :
    cliSpqrSendSymAddr pl 2 = pl.atomAddr libsignal_cli_ratchet_cst16_off30Atom.id := by
  simp [cliSpqrSendSymAddr, cliSpqrSendCoins_hints, AtomSep.ObjLink.LinkPlacement.resolveTarget,
    libsignal_cli_ratchet_cst16_off30Atom]

private theorem page_split_recombine (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0xfff#64) = a := by
  have h1 : (a &&& 0xfffffffffffff000#64) &&& (a &&& 0xfff#64) = 0#64 := by
    ext i hi
    have hbit : (0xfffffffffffff000#64 : BitVec 64)[i] = false ∨ (0xfff#64 : BitVec 64)[i] = false := by
      revert i; decide
    rcases hbit with h | h <;> simp [h]
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ h1]
  ext i hi
  have hbit : (0xfffffffffffff000#64 : BitVec 64)[i] = true ∨ (0xfff#64 : BitVec 64)[i] = true := by
    revert i; decide
  rcases hbit with h | h <;> simp [h] <;> exact fun ha _ => ha

private theorem jt_extract_u16 (addr : BitVec 64) (i : Nat)
    (hbd : addr.toNat + spqrSendCoinsJtAtom.size ≤ 2 ^ 64) (hi : i < 11) :
    ptsTo addr .discarded spqrSendCoinsJtAtom.bytes ⊢
      ptsTo addr .discarded spqrSendCoinsJtAtom.bytes ∗
      ptsToU16 (addr + BitVec.ofNat 64 (2 * i)) .discarded (word16OfBytesLE spqrSendCoinsJtAtom.bytes (2 * i)) := by
  have hlen : spqrSendCoinsJtAtom.bytes.length = spqrSendCoinsJtAtom.size := by decide
  have hge22 : 22 ≤ spqrSendCoinsJtAtom.size := by decide
  refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ ?_)
  have h1 := ptsTo_append (addr := addr) (dq := .discarded)
    (bs1 := spqrSendCoinsJtAtom.bytes.take (2 * i)) (bs2 := spqrSendCoinsJtAtom.bytes.drop (2 * i))
    (by simp [hlen]; omega)
  rw [List.take_append_drop, show (spqrSendCoinsJtAtom.bytes.take (2 * i)).length = 2 * i by simp [hlen]; omega] at h1
  have h2 := ptsTo_append (addr := addr + BitVec.ofNat 64 (2 * i)) (dq := .discarded)
    (bs1 := (spqrSendCoinsJtAtom.bytes.drop (2 * i)).take 2) (bs2 := (spqrSendCoinsJtAtom.bytes.drop (2 * i)).drop 2)
    (by simp [hlen]; omega)
  rw [List.take_append_drop, show ((spqrSendCoinsJtAtom.bytes.drop (2 * i)).take 2).length = 2 by simp [hlen]; omega] at h2
  have hle16 : (spqrSendCoinsJtAtom.bytes.drop (2 * i)).take 2 =
      leBytes16 (word16OfBytesLE spqrSendCoinsJtAtom.bytes (2 * i)) := by
    rw [AtomSep.Pure.leBytes16_word16OfBytesLE (by omega)]
  rw [h1, h2, hle16]; unfold ptsToU16; sep_cancel

private theorem empty_spqrByteVecOwn (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (hp : p.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗ ptsToU64 (p + 16#64) .full 0#64) ⊢
      SpqrByteVecOwn block p .full [] := by
  unfold SpqrByteVecOwn RustVecU8Own; refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 1#64); simp only [↓reduceIte, List.length_nil]
  sep_cancel; exact ⟨hp, Nat.zero_le _, by decide, by decide, by decide⟩

private theorem ptsTo_stp_pair (p a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) = (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)
  rwa [show (leBytes64 a).length = 8 from rfl] at h

private theorem pack_empty_sendResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (tail16 : List (BitVec 8))
    (hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64) (htail16 : tail16.length = 16) :
    (ptsTo sretPtr .full (leBytes128 0x00000000000000010000000000000000#128) ∗
      ptsTo (sretPtr + 0x10#64) .full (leBytes128 0#128) ∗
      ptsToU64 (sretPtr + 0x20#64) .full 1#64 ∗
      ptsTo (sretPtr + 0x28#64) .full (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) ∗
      ptsTo (sretPtr + 0x38#64) .full tail16) ⊢
    SendResultOwn block sretPtr .full (.ok { state := [], msg := [], key := none }) := by
  have h1 : leBytes128 0x00000000000000010000000000000000#128 = leBytes64 0#64 ++ leBytes64 1#64 := by decide
  have h2 : leBytes128 0#128 = leBytes64 0#64 ++ leBytes64 0#64 := by decide
  rw [h1, h2]
  have hv1 := empty_spqrByteVecOwn block sretPtr (by omega)
  have hv2 := empty_spqrByteVecOwn block (sretPtr + 0x18#64) (add_ofNat_bound (n1 := 0x18) (n2 := 24) (by omega))
  rw [show (sretPtr + 0x18#64) + 8#64 = sretPtr + 0x20#64 by bv_omega,
    show (sretPtr + 0x18#64) + 16#64 = sretPtr + 0x28#64 by bv_omega] at hv2
  have hv3 : (ptsToU64 (sretPtr + 0x30#64) .full vecNoneNicheWord ∗ ptsTo (sretPtr + 0x38#64) .full tail16) ⊢
      SpqrOptByteVecOwn block (sretPtr + 0x30#64) .full none := by
    unfold SpqrOptByteVecOwn OptVecU8Own; dsimp only; refine Entails.trans ?_ (sepExists_intro _ tail16)
    rw [show (sretPtr + 0x30#64) + 8#64 = sretPtr + 0x38#64 by bv_omega]
    exact pure_sepConj_intro_left ⟨add_ofNat_bound (n1 := 0x30) (n2 := 24) hsret_bnd, htail16⟩ Entails.rfl
  unfold SendResultOwn; dsimp only
  sep_rw [ptsTo_stp_pair, ptsTo_stp_pair, ptsTo_stp_pair]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [hv1, hv2, hv3]; exact pure_sepConj_intro_left hsret_bnd (by sep_cancel)

set_option hygiene false in
local macro "spqrWP" bid:term "," args:term : term =>
  `(wpBlockTerm arm64V4Arch .erased
    (cliSpqrSendEnvCtx pl m F K B abortPre callocStack useMlKem) cfg cliSpqrSendCoins_l2 ab retQ tailQ
    (fun out _ => onExit out) $bid $args)

/-! ## 2. Shared `B14` (Free VN) -> `B101` (Drop Chain) -> `B103` Cleanup -/

private theorem b101_chain_ret_join {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) (useMlKem : Bool)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (retQ tailQ : List Val → SepProp)
    (optCh : Option ChainPB) (pa sa : Nat) (R : SepProp)
    (hret : (ptsToUninit (ab 0) 0x1f20 ∗ m.Heap pa sa ∗ R) ⊢ |==> retQ [])
    (hElim : (|==> retQ []) ⊢ retQ []) :
    (ptsToUninit (ab 0) 0x60 ∗ OptChainPBOwn m.Block (ab 0 + 0x60#64) .full optCh ∗
     ptsToUninit (ab 0 + 0xb0#64) (0x1f20 - 0xb0) ∗ m.Heap pa sa ∗ R) ⊢ spqrWP 101, [] := by
  refine Entails.trans (by sep_perm)
    (b101_drop_chain_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ optCh pa sa _ ?_ hElim)
  have j1 := ptsToUninit_join2 (ab 0) (ab 0 + 0x60#64) 0x60 0x50 rfl (by decide)
  have j2 := ptsToUninit_join2 (ab 0) (ab 0 + 0xb0#64) 0xb0 (0x1f20 - 0xb0) rfl (by decide)
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsToUninit (ab 0) 0x60 ∗ ptsToUninit (ab 0 + 0x60#64) 0x50) ∗
      ptsToUninit (ab 0 + 0xb0#64) (0x1f20 - 0xb0)) ∗ _) ?_
  rw [j1, j2]
  exact Entails.trans (by sep_perm) hret

private theorem b14_drop_vn_to_b101 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) (useMlKem : Bool)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (retQ tailQ : List Val → SepProp)
    (optVn : Option VersionNegotiationPB) (optCh : Option ChainPB)
    (w0 : BitVec 64) (v0 v1 v2 : List (BitVec 8)) (pa sa : Nat)
    (hv0 : v0.length = 16) (hv1 : v1.length = 8) (hv2 : v2.length = 16)
    (hge : w0.slt 1#64 = false) (_hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64) (R : SepProp)
    (hret : (ptsToUninit (ab 0) 0x1f20 ∗ m.Heap pa sa ∗ R) ⊢ |==> retQ [])
    (hElim : (|==> retQ []) ⊢ retQ []) :
    (ptsToUninit (ab 0) 0x30 ∗ ptsToU64 (ab 0 + 0x30#64) .full w0 ∗
     ptsTo (ab 0 + 0x38#64) .full v0 ∗ ptsTo (ab 0 + 0x48#64) .full v1 ∗ ptsTo (ab 0 + 0x50#64) .full v2 ∗
     OptVnRest m.Block optVn w0 v0 v1 v2 ∗ OptChainPBOwn m.Block (ab 0 + 0x60#64) .full optCh ∗
     ptsToUninit (ab 0 + 0xb0#64) (0x1f20 - 0xb0) ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 14, [.int .w64 w0] := by
  refine apply_lhs (by sep_perm) (optVnRest_dealloc_of_not_slt m optVn w0 v0 v1 v2 hge) ?_
  elim_ex cap; elim_ex bufPtr; elim_pure ⟨_, _, hw0_eq, hne, hv0_w⟩
  have hv0_split : ptsTo (ab 0 + 0x38#64) .full v0 =
      (ptsToU64 (ab 0 + 0x38#64) .full bufPtr ∗ ptsTo (ab 0 + 0x40#64) .full (v0.drop 8)) := by
    have h := SpqrSendReloc.ptsTo_split_8 (ab 0 + 0x38#64) .full v0 (by omega) (by bv_omega)
    rwa [hv0_w, show (ab 0 + 0x38#64) + 8#64 = ab 0 + 0x40#64 by bv_omega] at h
  sep_rw [hv0_split]
  prog_steps 2
  apply elim_bupd_wpOps_load_frame (hUpd := (Entails.rfl : (|==> (ptsToUninit bufPtr cap ∗ m.Block bufPtr cap)) ⊢ _))
  · sep_perm
  repeat rw [sepConj_assoc]
  prog_steps 2
  apply call_void (xs := [bufPtr, w0, 1#64])
    (abi := freeBlockNoRefundSpec m.Heap m.Block bufPtr cap pa sa m.freeStackNeed)
  · dsimp only [freeBlockNoRefundSpec, regsOfGpr, listAt]
    exact frame_pure_pre ⟨rfl, hne⟩ (by sep_perm)
  · dsimp only [cliSpqrSendEnvCtx]
    exact ⟨bufPtr, cap, pa, sa, rfl⟩
  · rfl
  · dsimp only [freeBlockNoRefundSpec]
    prog_steps 2
    have hre60 : (ptsToUninit (ab 0) 0x30 ∗ ptsToU64 (ab 0 + 0x30#64) .full w0 ∗
        ptsToU64 (ab 0 + 0x38#64) .full bufPtr ∗ ptsTo (ab 0 + 0x40#64) .full (v0.drop 8) ∗
        ptsTo (ab 0 + 0x48#64) .full v1 ∗ ptsTo (ab 0 + 0x50#64) .full v2) ⊢ |==> ptsToUninit (ab 0) 0x60 := by
      refine Entails.trans (bupd_pair (bupd_intro _) (bupd_pair (ptsToU64_to_uninit _ _)
        (bupd_pair (ptsToU64_to_uninit _ _) (bupd_pair (ptsTo_full_to_uninit_len _ _ 8 (by simp [hv0]))
          (bupd_pair (ptsTo_full_to_uninit_len _ _ 8 hv1) (ptsTo_full_to_uninit_len _ _ 16 hv2)))))) (bupd_mono ?_)
      refine Entails.trans (by sep_perm : _ ⊢
        ((((ptsToUninit (ab 0) 0x30 ∗ ptsToUninit (ab 0 + 0x30#64) 8) ∗
          ptsToUninit (ab 0 + 0x38#64) 8) ∗ ptsToUninit (ab 0 + 0x40#64) 8) ∗
          ptsToUninit (ab 0 + 0x48#64) 8) ∗ ptsToUninit (ab 0 + 0x50#64) 16) ?_
      rw [ptsToUninit_join2 (ab 0) (ab 0 + 0x30#64) 0x30 8 rfl (by omega),
          ptsToUninit_join2 (ab 0) (ab 0 + 0x38#64) 0x38 8 rfl (by omega),
          ptsToUninit_join2 (ab 0) (ab 0 + 0x40#64) 0x40 8 rfl (by omega),
          ptsToUninit_join2 (ab 0) (ab 0 + 0x48#64) 0x48 8 rfl (by omega),
          ptsToUninit_join2 (ab 0) (ab 0 + 0x50#64) 0x50 16 rfl (by omega)]
      exact Entails.rfl
    refine apply_lhs (by sep_perm) hre60 ?_
    refine Entails.trans (by sep_perm)
      (b101_drop_chain_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ optCh pa sa _ ?_ hElim)
    refine Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit (ab 0) 0x60) ∗ _) (bupd_elim_l ?_)
    have j1 := ptsToUninit_join2 (ab 0) (ab 0 + 0x60#64) 0x60 0x50 rfl (by decide)
    have j2 := ptsToUninit_join2 (ab 0) (ab 0 + 0xb0#64) 0xb0 (0x1f20 - 0xb0) rfl (by decide)
    refine Entails.trans (by sep_perm : _ ⊢
      ((ptsToUninit (ab 0) 0x60 ∗ ptsToUninit (ab 0 + 0x60#64) 0x50) ∗
        ptsToUninit (ab 0 + 0xb0#64) (0x1f20 - 0xb0)) ∗ _) ?_
    rw [j1, j2]
    exact Entails.trans (by sep_perm) hret

private theorem b101_drop_vn_slt_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) (useMlKem : Bool)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (retQ tailQ : List Val → SepProp)
    (optVn : Option VersionNegotiationPB) (optCh : Option ChainPB)
    (w0 : BitVec 64) (v0 v1 v2 : List (BitVec 8)) (pa sa : Nat)
    (hv0 : v0.length = 16) (hv1 : v1.length = 8) (hv2 : v2.length = 16)
    (hslt : w0.slt 1#64 = true) (R : SepProp)
    (hret : (ptsToUninit (ab 0) 0x1f20 ∗ m.Heap pa sa ∗ R) ⊢ |==> retQ [])
    (hElim : (|==> retQ []) ⊢ retQ []) :
    (ptsToUninit (ab 0) 0x30 ∗ ptsToU64 (ab 0 + 0x30#64) .full w0 ∗
     ptsTo (ab 0 + 0x38#64) .full v0 ∗ ptsTo (ab 0 + 0x48#64) .full v1 ∗ ptsTo (ab 0 + 0x50#64) .full v2 ∗
     OptVnRest m.Block optVn w0 v0 v1 v2 ∗ OptChainPBOwn m.Block (ab 0 + 0x60#64) .full optCh ∗
     ptsToUninit (ab 0 + 0xb0#64) (0x1f20 - 0xb0) ∗ m.Heap pa sa ∗ R) ⊢ spqrWP 101, [] := by
  refine apply_lhs (by sep_perm) (optVnRest_drop_of_slt m.Block optVn w0 v0 v1 v2 hslt) ?_
  have hre60 : (ptsToUninit (ab 0) 0x30 ∗ ptsToU64 (ab 0 + 0x30#64) .full w0 ∗
      ptsTo (ab 0 + 0x38#64) .full v0 ∗ ptsTo (ab 0 + 0x48#64) .full v1 ∗
      ptsTo (ab 0 + 0x50#64) .full v2) ⊢ |==> ptsToUninit (ab 0) 0x60 := by
    refine Entails.trans (bupd_pair (bupd_intro _) (bupd_pair (ptsToU64_to_uninit _ _)
      (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hv0) (bupd_pair (ptsTo_full_to_uninit_len _ _ 8 hv1)
        (ptsTo_full_to_uninit_len _ _ 16 hv2))))) (bupd_mono ?_)
    refine Entails.trans (by sep_perm : _ ⊢
      (((ptsToUninit (ab 0) 0x30 ∗ ptsToUninit (ab 0 + 0x30#64) 8) ∗
        ptsToUninit (ab 0 + 0x38#64) 16) ∗ ptsToUninit (ab 0 + 0x48#64) 8) ∗
        ptsToUninit (ab 0 + 0x50#64) 16) ?_
    rw [ptsToUninit_join2 (ab 0) (ab 0 + 0x30#64) 0x30 8 rfl (by omega),
        ptsToUninit_join2 (ab 0) (ab 0 + 0x38#64) 0x38 16 rfl (by omega),
        ptsToUninit_join2 (ab 0) (ab 0 + 0x48#64) 0x48 8 rfl (by omega),
        ptsToUninit_join2 (ab 0) (ab 0 + 0x50#64) 0x50 16 rfl (by omega)]
    exact Entails.rfl
  refine apply_lhs (by sep_perm) hre60 ?_
  refine Entails.trans (by sep_perm)
    (b101_drop_chain_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ optCh pa sa _ ?_ hElim)
  refine Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit (ab 0) 0x60) ∗ _) (bupd_elim_l ?_)
  have j1 := ptsToUninit_join2 (ab 0) (ab 0 + 0x60#64) 0x60 0x50 rfl (by decide)
  have j2 := ptsToUninit_join2 (ab 0) (ab 0 + 0xb0#64) 0xb0 (0x1f20 - 0xb0) rfl (by decide)
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsToUninit (ab 0) 0x60 ∗ ptsToUninit (ab 0 + 0x60#64) 0x50) ∗
      ptsToUninit (ab 0 + 0xb0#64) (0x1f20 - 0xb0)) ∗ _) ?_
  rw [j1, j2]
  exact Entails.trans (by sep_perm) hret

/-! ## 3. Shared `B6` Jump-Table Switch & 11-Arm Dispatch (`B6 -> B51`) -/

local macro "unpack_next_chunk" fn:ident "," encExpr:term "," hst:ident : tactic =>
  `(tactic| (
    unfold States.send $fn at $hst:ident
    dsimp only [CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Bind.bind, Except.bind,
      CryptoVerification.LibsignalSpqrV1.liftSpqrPanic, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Except.mapError] at $hst:ident
    cases hnc : spqrPolyApi.next_chunk $encExpr with
    | error _ => rw [hnc] at $hst:ident; cases $hst:ident
    | ok pair =>
      rcases pair with ⟨enc', chunk⟩; rw [hnc] at $hst:ident; dsimp only at $hst:ident
      injection $hst:ident with h; injection h with h1 h2
      exact ⟨enc', chunk, spqrPolyApi_next_chunk_eq_ok hnc, h1.symm, h2.symm⟩
  ))

private theorem states_send_simple_unpack {F : ShaCompress} {K : MlKem}
    (st0 : States spqrPolyApi (spqrAuthApi F)) (padded : List (BitVec 8))
    (sOut : V1Send spqrPolyApi (spqrAuthApi F)) (tape' : List (BitVec 8))
    (hst : st0.send K padded = .ok (sOut, tape')) :
    match st0 with
    | .ekSentCt1Received s =>
        sOut = { state := .ekSentCt1Received s, msg := { epoch := s.uc.epoch, payload := .ct1Ack true }, key := none } ∧ tape' = padded
    | .ct1Acknowledged s =>
        sOut = { state := .ct1Acknowledged s, msg := { epoch := s.uc.epoch, payload := .none }, key := none } ∧ tape' = padded
    | .noHeaderReceived s =>
        sOut = { state := .noHeaderReceived s, msg := { epoch := s.uc.epoch, payload := .none }, key := none } ∧ tape' = padded
    | .keysSampled s =>
        ∃ enc' chunk, PolyEncoder.nextChunk s.sending_hdr = .ok (enc', chunk) ∧
          sOut = { state := .keysSampled { uc := s.uc, sending_hdr := enc' }, msg := { epoch := s.uc.epoch, payload := .hdr chunk }, key := none } ∧ tape' = padded
    | .headerSent s =>
        ∃ enc' chunk, PolyEncoder.nextChunk s.sending_ek = .ok (enc', chunk) ∧
          sOut = { state := .headerSent { uc := s.uc, sending_ek := enc', receiving_ct1 := s.receiving_ct1 }, msg := { epoch := s.uc.epoch, payload := .ek chunk }, key := none } ∧ tape' = padded
    | .ct1Received s =>
        ∃ enc' chunk, PolyEncoder.nextChunk s.sending_ek = .ok (enc', chunk) ∧
          sOut = { state := .ct1Received { uc := s.uc, sending_ek := enc' }, msg := { epoch := s.uc.epoch, payload := .ekCt1Ack chunk }, key := none } ∧ tape' = padded
    | .ct1Sampled s =>
        ∃ enc' chunk, PolyEncoder.nextChunk s.sending_ct1 = .ok (enc', chunk) ∧
          sOut = { state := .ct1Sampled { uc := s.uc, sending_ct1 := enc', receiving_ek := s.receiving_ek }, msg := { epoch := s.uc.epoch, payload := .ct1 chunk }, key := none } ∧ tape' = padded
    | .ekReceivedCt1Sampled s =>
        ∃ enc' chunk, PolyEncoder.nextChunk s.sending_ct1 = .ok (enc', chunk) ∧
          sOut = { state := .ekReceivedCt1Sampled { uc := s.uc, sending_ct1 := enc' }, msg := { epoch := s.uc.epoch, payload := .ct1 chunk }, key := none } ∧ tape' = padded
    | .ct2Sampled s =>
        ∃ enc' chunk, PolyEncoder.nextChunk s.sending_ct2 = .ok (enc', chunk) ∧
          sOut = { state := .ct2Sampled { uc := s.uc, sending_ct2 := enc' }, msg := { epoch := s.uc.epoch, payload := .ct2 chunk }, key := none } ∧ tape' = padded
    | .keysUnsampled _ | .headerReceived _ => True := by
  cases st0 with
  | keysUnsampled _ | headerReceived _ => trivial
  | ekSentCt1Received _ | ct1Acknowledged _ | noHeaderReceived _ =>
    unfold States.send at hst; injection hst with h; injection h with h1 h2; exact ⟨h1.symm, h2.symm⟩
  | keysSampled s => unpack_next_chunk CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.send_hdr_chunk, s.sending_hdr, hst
  | headerSent s => unpack_next_chunk CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.send_ek_chunk, s.sending_ek, hst
  | ct1Received s => unpack_next_chunk CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.send_ek_chunk, s.sending_ek, hst
  | ct1Sampled s => unpack_next_chunk CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.send_ct1_chunk, s.sending_ct1, hst
  | ekReceivedCt1Sampled s => unpack_next_chunk CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.send_ct1_chunk, s.sending_ct1, hst
  | ct2Sampled s => unpack_next_chunk CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.send_ct2_chunk, s.sending_ct2, hst

private theorem states_send_headerReceived_unpack_gen {F : ShaCompress} {K : MlKem}
    {tape : List (BitVec 8)} {s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F)}
    {sOut : V1Send spqrPolyApi (spqrAuthApi F)} {tape' : List (BitVec 8)}
    (hst : (States.headerReceived s).send K (coinsTapePad tape) = .ok (sOut, tape')) :
    let rand : List.Vector (BitVec 8) 32 := ⟨(coinsDraw tape 32).1, coinsDraw_fst_length tape 32⟩
    ∃ (ct1Vec : List.Vector (BitVec 8) 960) (esVec : List.Vector (BitVec 8) 2080)
      (ssVec : List.Vector (BitVec 8) 32) (enc0 enc1 : PolyEncoder) (chunk : spqrPolyApi.Chunk),
      K.encaps1 s.uc.hdr rand = some (ct1Vec, esVec, ssVec) ∧
      let info := CryptoVerification.LibsignalSpqrV1.sckaKeyInfoPrefix ++ CryptoVerification.LibsignalSpqrV1.u64ToBeBytes s.uc.epoch
      let secret := spqrHkdfWith F (List.replicate 32 0#8) ssVec.toList info 32
      let auth' := s.uc.auth.update F s.uc.epoch secret
      PolyEncoder.encodeBytes ct1Vec.toList = .ok (.ok enc0) ∧
      PolyEncoder.nextChunk enc0 = .ok (enc1, chunk) ∧
      sOut = { state := .ct1Sampled { uc := { epoch := s.uc.epoch, auth := auth', hdr := s.uc.hdr, es := esVec.toList, ct1 := ct1Vec.toList }, sending_ct1 := enc1, receiving_ek := s.receiving_ek }, msg := { epoch := s.uc.epoch, payload := .ct1 chunk }, key := some { epoch := s.uc.epoch, secret := secret } } ∧
      tape' = (coinsTapePad tape).drop 32 := by
  dsimp only
  let rand : List.Vector (BitVec 8) 32 := ⟨(coinsDraw tape 32).1, coinsDraw_fst_length tape 32⟩
  dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.send_ct1_chunk,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.send_ct1] at hst
  rw [SpqrSendPureBridge.encaps1_coinsTapePad_eq K s.uc.hdr tape] at hst
  dsimp only [spqrAuthApi, CryptoVerification.LibsignalSpqrV1.hkdfToVec,
    CryptoVerification.LibsignalSpqrV1.liftSpqrPanic, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Except.mapError, Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic] at hst
  cases hkem : K.encaps1 s.uc.hdr rand with
  | none => rw [hkem] at hst; cases hst
  | some triple =>
    rcases triple with ⟨ct1Vec, esVec, ssVec⟩
    rw [hkem] at hst; dsimp only at hst
    rw [CryptoVerification.LibsignalSpqrV1.hkdfToSlice_of_le F _ _ _ (by decide)] at hst; dsimp only at hst
    cases henc : CryptoVerification.LibsignalSpqrV1.expectEncodeBytes spqrPolyApi "v1/chunked/send_ct.rs:131" ct1Vec.toList with
    | error _ => rw [henc] at hst; cases hst
    | ok enc0 =>
      rw [henc] at hst; dsimp only at hst
      cases hnc : spqrPolyApi.next_chunk enc0 with
      | error _ => rw [hnc] at hst; cases hst
      | ok pair =>
        rcases pair with ⟨enc1, chunk⟩; rw [hnc] at hst; dsimp only at hst
        injection hst with h; injection h with h1 h2
        exact ⟨ct1Vec, esVec, ssVec, enc0, enc1, chunk, rfl,
          SpqrSendPureBridge.expectEncodeBytes_spqrPolyApi_eq_ok henc,
          spqrPolyApi_next_chunk_eq_ok hnc, h1.symm, h2.symm⟩

private theorem states_send_keysUnsampled_unpack_gen {F : ShaCompress} {K : MlKem}
    {tape : List (BitVec 8)} {s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F)}
    {sOut : V1Send spqrPolyApi (spqrAuthApi F)} {tape' : List (BitVec 8)}
    (hst : (States.keysUnsampled s).send K (coinsTapePad tape) = .ok (sOut, tape')) :
    let seed : List.Vector (BitVec 8) 64 := ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩
    ∃ (mac : List (BitVec 8)) (enc0 enc1 : PolyEncoder) (chunk : spqrPolyApi.Chunk),
      s.uc.auth.macHdr F s.uc.epoch (K.fromSeed seed).1.toList = .ok mac ∧ mac.length = 32 ∧
      PolyEncoder.encodeBytes ((K.fromSeed seed).1.toList ++ mac) = .ok (.ok enc0) ∧
      PolyEncoder.nextChunk enc0 = .ok (enc1, chunk) ∧
      sOut = { state := .keysSampled { uc := { epoch := s.uc.epoch, auth := s.uc.auth, ek := (K.fromSeed seed).2.1.toList, dk := (K.fromSeed seed).2.2.toList }, sending_hdr := enc1 }, msg := { epoch := s.uc.epoch, payload := .hdr chunk }, key := none } ∧
      tape' = (coinsTapePad tape).drop 64 := by
  dsimp only
  let seed : List.Vector (BitVec 8) 64 := ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩
  unfold States.send CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.send_hdr_chunk
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.send_header at hst
  rw [SpqrSendPureBridge.generate_coinsTapePad_eq K tape] at hst
  dsimp only [spqrAuthApi, CryptoVerification.LibsignalSpqrV1.liftSpqrPanic, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Except.mapError, Bind.bind, Except.bind,
    CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic] at hst
  cases hmac : CryptoVerification.LibsignalSpqrV1.Authenticator.macHdr F s.uc.auth s.uc.epoch (K.fromSeed seed).1.toList with
  | error _ => rw [hmac] at hst; cases hst
  | ok mac =>
    rw [hmac] at hst; dsimp only at hst
    cases henc : CryptoVerification.LibsignalSpqrV1.expectEncodeBytes spqrPolyApi "v1/chunked/send_ek.rs:63" ((K.fromSeed seed).1.toList ++ mac) with
    | error _ => rw [henc] at hst; cases hst
    | ok enc0 =>
      rw [henc] at hst; dsimp only at hst
      cases hnc : spqrPolyApi.next_chunk enc0 with
      | error _ => rw [hnc] at hst; cases hst
      | ok pair =>
        rcases pair with ⟨enc1, chunk⟩; rw [hnc] at hst; dsimp only at hst
        injection hst with h; injection h with h1 h2
        exact ⟨mac, enc0, enc1, chunk, rfl, SpqrSendKemHelpers.macHdr_length_eq_32 hmac,
          SpqrSendPureBridge.expectEncodeBytes_spqrPolyApi_eq_ok henc,
          spqrPolyApi_next_chunk_eq_ok hnc, h1.symm, h2.symm⟩

private theorem split_0b0_to_950 (ab0 : BitVec 64) :
    ptsToUninit (ab0 + 0xb0#64) (0x950 - 0xb0) =
      (ptsToUninit (ab0 + 0xb0#64) (0x550 - 0xb0) ∗ ptsToUninit (ab0 + 0x550#64) 38 ∗
       ptsToUninit (ab0 + 0x576#64) 10 ∗ ptsToUninit (ab0 + 0x580#64) 16 ∗
       ptsToUninit (ab0 + 0x590#64) 0x398 ∗ ptsToUninit (ab0 + 0x928#64) 0x28) := by
  have s1 := ptsToUninit_split_at (ab0 + 0xb0#64) (ab0 + 0x550#64) (0x550 - 0xb0) (0x950 - 0x550) (by rw [BitVec.add_assoc]; rfl) (by decide)
  have s2 := ptsToUninit_split_at (ab0 + 0x550#64) (ab0 + 0x576#64) 38 (0x950 - 0x576) (by rw [BitVec.add_assoc]; rfl) (by decide)
  have s3 := ptsToUninit_split_at (ab0 + 0x576#64) (ab0 + 0x580#64) 10 (0x950 - 0x580) (by rw [BitVec.add_assoc]; rfl) (by decide)
  have s4 := ptsToUninit_split_at (ab0 + 0x580#64) (ab0 + 0x590#64) 16 (0x950 - 0x590) (by rw [BitVec.add_assoc]; rfl) (by decide)
  have s5 := ptsToUninit_split_at (ab0 + 0x590#64) (ab0 + 0x928#64) 0x398 0x28 (by rw [BitVec.add_assoc]; rfl) (by decide)
  change ptsToUninit (ab0 + 0xb0#64) ((0x550 - 0xb0) + (0x950 - 0x550)) = _
  rw [s1, show (0x950 - 0x550 : Nat) = 38 + (0x950 - 0x576) from rfl, s2,
      show (0x950 - 0x576 : Nat) = 10 + (0x950 - 0x580) from rfl, s3,
      show (0x950 - 0x580 : Nat) = 16 + (0x950 - 0x590) from rfl, s4,
      show (0x950 - 0x590 : Nat) = 0x398 + 0x28 from rfl, s5]

private theorem merge_928_950_cf0 (ab0 : BitVec 64) :
    (ptsToUninit (ab0 + 0x928#64) 0x28 ∗ ptsToUninit (ab0 + 0x950#64) 0x3a0 ∗
     ptsToUninit (ab0 + 0xcf0#64) (0x1f20 - 0xcf0)) = ptsToUninit (ab0 + 0x928#64) (0x1f20 - 0x928) := by
  have j1 := ptsToUninit_join2 (ab0 + 0x928#64) (ab0 + 0x950#64) 0x28 0x3a0 (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j2 := ptsToUninit_join2 (ab0 + 0x928#64) (ab0 + 0xcf0#64) (0x28 + 0x3a0) (0x1f20 - 0xcf0) (by rw [BitVec.add_assoc]; rfl) (by decide)
  rw [← sepConj_assoc, j1, j2]

private theorem split_cf0_for_enc (ab0 : BitVec 64) (sz : Nat) (hsz : sz ≤ 0x1f20 - 0x1260) :
    ptsToUninit (ab0 + 0xcf0#64) (0x1f20 - 0xcf0) =
      (ptsToUninit (ab0 + 0xcf0#64) (0x1260 - 0xcf0) ∗ ptsToUninit (ab0 + 0x1260#64) sz ∗
       ptsToUninit (ab0 + BitVec.ofNat 64 (0x1260 + sz)) (0x1f20 - 0x1260 - sz)) := by
  have s1 := ptsToUninit_split_at (ab0 + 0xcf0#64) (ab0 + 0x1260#64) (0x1260 - 0xcf0) (0x1f20 - 0x1260) (by rw [BitVec.add_assoc]; rfl) (by decide)
  have s2 := ptsToUninit_split_at (ab0 + 0x1260#64) (ab0 + BitVec.ofNat 64 (0x1260 + sz)) sz (0x1f20 - 0x1260 - sz)
    (by rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]) (by omega)
  have h1 : (0x1f20 - 0x1260 : Nat) = sz + (0x1f20 - 0x1260 - sz) := by omega
  conv_lhs => rw [show (0x1f20 - 0xcf0 : Nat) = (0x1260 - 0xcf0) + (0x1f20 - 0x1260) from rfl, s1, h1, s2]

private def statesJtIdx {F : ShaCompress} : States spqrPolyApi (spqrAuthApi F) → Nat
  | .keysUnsampled _ => 0 | .keysSampled _ => 1 | .headerSent _ => 2 | .ct1Received _ => 3
  | .ekSentCt1Received _ => 4 | .noHeaderReceived _ => 5 | .headerReceived _ => 6
  | .ct1Sampled _ => 7 | .ekReceivedCt1Sampled _ => 8 | .ct1Acknowledged _ => 9 | .ct2Sampled _ => 10

private def statesJtVal {F : ShaCompress} : States spqrPolyApi (spqrAuthApi F) → BitVec 16
  | .keysUnsampled _ => 0x0#16 | .keysSampled _ => 0xd1#16 | .headerSent _ => 0x93#16
  | .ct1Received _ => 0xa7#16 | .ekSentCt1Received _ => 0x8a#16 | .noHeaderReceived _ => 0xe4#16
  | .headerReceived _ => 0xeb#16 | .ct1Sampled _ => 0xbd#16 | .ekReceivedCt1Sampled _ => 0x20a#16
  | .ct1Acknowledged _ => 0x91#16 | .ct2Sampled _ => 0x1f4#16

private theorem statesJtIdx_lt {F : ShaCompress} (st0 : States spqrPolyApi (spqrAuthApi F)) :
    statesJtIdx st0 < 11 := by cases st0 <;> simp [statesJtIdx]

private theorem b6_jt_idx_eq {F : ShaCompress} (st0 : States spqrPolyApi (spqrAuthApi F)) :
    (if (1#64 < statesTagWord st0) = true then statesTagWord st0 - 2#64 else 7#64) =
      BitVec.ofNat 64 (statesJtIdx st0) := by
  cases st0 with
  | ct1Sampled s => rcases s with ⟨_, ⟨_, _ | _⟩, _⟩ <;> simp only [statesTagWord, statesJtIdx] <;> decide
  | _ => simp only [statesTagWord, statesJtIdx]; decide

private theorem b6_jt_val_eq {F : ShaCompress} (st0 : States spqrPolyApi (spqrAuthApi F)) :
    word16OfBytesLE spqrSendCoinsJtAtom.bytes (2 * statesJtIdx st0) = statesJtVal st0 := by
  cases st0 <;> dsimp only [statesJtIdx, statesJtVal] <;> decide

set_option hygiene false in
local macro "dispatch_enc_arm" sz:term "," tag:term "," armCall:term : tactic =>
  `(tactic| (
    obtain ⟨enc', chunk, hnc, hsOut_eq, htape'_eq⟩ := hsimple
    subst hsOut_eq
    sep_rw [split_cf0_for_enc (ab 0) $sz (by decide)]
    refine Entails.trans (by sep_perm) ($armCall fun pa3 sa3 x27 hpa3 hsa3 => ?_)
    refine Entails.trans (bupd_mono ?_)
      (hk_b51 pa3 sa3 $tag vecNoneNicheWord x27 0 (hpa_nc_sub pa3 hpa3) (hsa_nc_sub sa3 hsa3) (by decide) (by simpa using htape'_eq))
    have h0 : nextPtr + BitVec.ofNat 64 (min tape.length 0) = nextPtr := by simp
    have hj := (split_cf0_for_enc (ab 0) $sz (by decide)).symm
    rw [h0, Nat.min_zero, List.drop_zero]; sep_rw [hj, merge_928_950_cf0 (ab 0), hpers_repack]; sep_cancel
  ))

set_option hygiene false in
local macro "dispatch_noop_arm" tag:term "," armCall:term : tactic =>
  `(tactic| (
    obtain ⟨hsOut_eq, htape'_eq⟩ := hsimple
    subst hsOut_eq
    refine Entails.trans (by sep_perm) ($armCall fun x27 => ?_)
    refine Entails.trans (bupd_mono ?_)
      (hk_b51 pa2 sa2 $tag vecNoneNicheWord x27 0 (Nat.sub_le _ _) (Nat.sub_le _ _) (by decide) (by simpa using htape'_eq))
    have h0 : nextPtr + BitVec.ofNat 64 (min tape.length 0) = nextPtr := by simp
    rw [h0, Nat.min_zero, List.drop_zero]; sep_rw [merge_928_950_cf0 (ab 0), hpers_repack]; sep_cancel
  ))

private theorem envGet_append_ge (vs env : List Val) (n : Nat) (h : vs.length ≤ n) :
    ProofLib.V4.envGet (vs ++ env) n = ProofLib.V4.envGet env (n - vs.length) := by
  simp only [ProofLib.V4.envGet, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

private theorem k_take46 {k : List Val → SepProp} {P : SepProp} {l tail : List Val}
    (h : List.drop 46 l = tail) (h46 : (List.take 46 l).length = 46)
    (hk : ∀ vs : List Val, vs.length = 46 → P ⊢ k (vs ++ tail)) : P ⊢ k l := by
  rw [← List.take_append_drop 46 l, h]; exact hk _ h46

private theorem wpOps_jt_select_step
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {k : List Val → SepProp} {P : SepProp} {rest : List ProofLib.V4.Op}
    {sym5 acc : BitVec 64} (h5 : envCtx.symAddr 5 = sym5)
    (idxK off : Nat) (idxVar : ProofLib.V4.VarId) (idxVal : BitVec 64)
    (b : Bool) (hb : (idxVal == BitVec.ofNat 64 idxK) = b)
    (env : List Val) (hidx : ProofLib.V4.envGet env idxVar = .int .w64 idxVal)
    (hacc : ProofLib.V4.envGet env 0 = .int .w64 acc)
    (hnext : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64 (if b then sym5 + BitVec.ofInt 64 (Int.ofNat off) else acc) ::
       .int .w64 (sym5 + BitVec.ofInt 64 (Int.ofNat off)) ::
       .bool b ::
       .int .w64 (BitVec.ofNat 64 idxK) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (ProofLib.V4.Op.pure (.const .w64 (BitVec.ofNat 64 idxK)) [] ::
       ProofLib.V4.Op.pure (.cmp .eq .w64) [idxVar + 1, 0] ::
       ProofLib.V4.Op.pure (.symAddr 5 (Int.ofNat off)) [] ::
       ProofLib.V4.Op.pure (.select (.int .w64)) [1, 0, 3] :: rest) env k := by
  apply ProofLib.Arm64.V4.wpOps_cons_pure_val_erased (v := .int .w64 (BitVec.ofNat 64 idxK)) rfl
  apply ProofLib.Arm64.V4.wpOps_cons_pure_val_erased (v := .bool b)
  · have hget : ProofLib.V4.envGet (.int .w64 (BitVec.ofNat 64 idxK) :: env) (idxVar + 1) = .int .w64 idxVal := hidx
    rw [ProofLib.V4.envGetList, List.map, List.map, List.map, hget]
    simp only [ProofLib.V4.evalCorePureOp, ProofLib.V4.evalCmpPred, ProofLib.V4.argAt,
      ProofLib.V4.envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.asInt, ↓reduceDIte, hb]
  apply ProofLib.Arm64.V4.wpOps_cons_pure_val_erased (v := .int .w64 (sym5 + BitVec.ofInt 64 (Int.ofNat off)))
  · simp only [ProofLib.V4.evalCorePureOp, h5]
  apply ProofLib.Arm64.V4.wpOps_cons_pure_val_erased
    (v := .int .w64 (if b then sym5 + BitVec.ofInt 64 (Int.ofNat off) else acc))
  · have hget3 : ProofLib.V4.envGet (.int .w64 (sym5 + BitVec.ofInt 64 (Int.ofNat off)) :: .bool b ::
        .int .w64 (BitVec.ofNat 64 idxK) :: env) 3 = .int .w64 acc := hacc
    rw [ProofLib.V4.envGetList, List.map, List.map, List.map, List.map, hget3]
    cases b
    · simp only [ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.envGet, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asBool, Val.ty,
        Bool.false_eq_true, ↓reduceIte]
    · simp only [ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.envGet, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asBool, Val.ty,
        ↓reduceIte]
  exact hnext

private theorem b6_jt_chain_step
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {k : List Val → SepProp} {P : SepProp} {sym5 : BitVec 64}
    (h5 : envCtx.symAddr 5 = sym5)
    {F : ShaCompress} (st0 : States spqrPolyApi (spqrAuthApi F))
    (v1 v2 v3 v5 v6 v7 v8 : Val) (envTail : List Val)
    (hk : ∀ vs : List Val, vs.length = 46 →
      P ⊢ k (vs ++ (Val.int .w16 (statesJtVal st0) :: v1 :: v2 :: v3 ::
        Val.int .w64 (sym5 + 376#64) :: v5 :: v6 :: v7 :: v8 ::
        Val.int .w64 (BitVec.ofNat 64 (statesJtIdx st0)) :: envTail))) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      [ProofLib.V4.Op.pure (.zext .w16 .w64) [0],
       ProofLib.V4.Op.pure (.const .w64 2#64) [],
       ProofLib.V4.Op.pure (.bin .shl .w64) [1, 0],
       ProofLib.V4.Op.pure (.bin .add .w64) [7, 0],
       ProofLib.V4.Op.pure (.symAddr 5 (Int.ofNat 376)) [],
       ProofLib.V4.Op.pure (.const .w64 1#64) [],
       ProofLib.V4.Op.pure (.cmp .eq .w64) [15, 0],
       ProofLib.V4.Op.pure (.symAddr 5 (Int.ofNat 1212)) [],
       ProofLib.V4.Op.pure (.select (.int .w64)) [1, 0, 3],
       ProofLib.V4.Op.pure (.const .w64 2#64) [],
       ProofLib.V4.Op.pure (.cmp .eq .w64) [19, 0],
       ProofLib.V4.Op.pure (.symAddr 5 (Int.ofNat 964)) [],
       ProofLib.V4.Op.pure (.select (.int .w64)) [1, 0, 3],
       ProofLib.V4.Op.pure (.const .w64 3#64) [],
       ProofLib.V4.Op.pure (.cmp .eq .w64) [23, 0],
       ProofLib.V4.Op.pure (.symAddr 5 (Int.ofNat 1044)) [],
       ProofLib.V4.Op.pure (.select (.int .w64)) [1, 0, 3],
       ProofLib.V4.Op.pure (.const .w64 4#64) [],
       ProofLib.V4.Op.pure (.cmp .eq .w64) [27, 0],
       ProofLib.V4.Op.pure (.symAddr 5 (Int.ofNat 928)) [],
       ProofLib.V4.Op.pure (.select (.int .w64)) [1, 0, 3],
       ProofLib.V4.Op.pure (.const .w64 5#64) [],
       ProofLib.V4.Op.pure (.cmp .eq .w64) [31, 0],
       ProofLib.V4.Op.pure (.symAddr 5 (Int.ofNat 1288)) [],
       ProofLib.V4.Op.pure (.select (.int .w64)) [1, 0, 3],
       ProofLib.V4.Op.pure (.const .w64 6#64) [],
       ProofLib.V4.Op.pure (.cmp .eq .w64) [35, 0],
       ProofLib.V4.Op.pure (.symAddr 5 (Int.ofNat 1316)) [],
       ProofLib.V4.Op.pure (.select (.int .w64)) [1, 0, 3],
       ProofLib.V4.Op.pure (.const .w64 7#64) [],
       ProofLib.V4.Op.pure (.cmp .eq .w64) [39, 0],
       ProofLib.V4.Op.pure (.symAddr 5 (Int.ofNat 1132)) [],
       ProofLib.V4.Op.pure (.select (.int .w64)) [1, 0, 3],
       ProofLib.V4.Op.pure (.const .w64 8#64) [],
       ProofLib.V4.Op.pure (.cmp .eq .w64) [43, 0],
       ProofLib.V4.Op.pure (.symAddr 5 (Int.ofNat 2464)) [],
       ProofLib.V4.Op.pure (.select (.int .w64)) [1, 0, 3],
       ProofLib.V4.Op.pure (.const .w64 9#64) [],
       ProofLib.V4.Op.pure (.cmp .eq .w64) [47, 0],
       ProofLib.V4.Op.pure (.symAddr 5 (Int.ofNat 956)) [],
       ProofLib.V4.Op.pure (.select (.int .w64)) [1, 0, 3],
       ProofLib.V4.Op.pure (.const .w64 10#64) [],
       ProofLib.V4.Op.pure (.cmp .eq .w64) [51, 0],
       ProofLib.V4.Op.pure (.symAddr 5 (Int.ofNat 2376)) [],
       ProofLib.V4.Op.pure (.select (.int .w64)) [1, 0, 3],
       ProofLib.V4.Op.pure (.cmp .eq .w64) [41, 0],
       ProofLib.V4.Op.assert 0]
      (Val.int .w16 (statesJtVal st0) :: v1 :: v2 :: v3 ::
        Val.int .w64 (sym5 + 376#64) :: v5 :: v6 :: v7 :: v8 ::
        Val.int .w64 (BitVec.ofNat 64 (statesJtIdx st0)) :: envTail)
      k := by
  cases st0 <;> dsimp only [statesJtIdx, statesJtVal] <;>
  · apply ProofLib.Arm64.V4.wpOps_cons_pure_val_erased (v := .int .w64 _) rfl
    apply ProofLib.Arm64.V4.wpOps_cons_pure_val_erased (v := .int .w64 2#64) rfl
    apply ProofLib.Arm64.V4.wpOps_cons_pure_val_erased (v := .int .w64 _) rfl
    apply ProofLib.Arm64.V4.wpOps_cons_pure_val_erased (v := .int .w64 (sym5 + _))
    · simp only [ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt,
        ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte, ProofLib.V4.W.bits,
        BitVec.add_assoc]; rfl
    apply ProofLib.Arm64.V4.wpOps_cons_pure_val_erased (v := .int .w64 (sym5 + 376#64))
    · simp only [ProofLib.V4.evalCorePureOp, h5]; rfl
    apply wpOps_jt_select_step h5 1 1212 14 _ _ rfl _ rfl rfl
    apply wpOps_jt_select_step h5 2 964 18 _ _ rfl _ rfl rfl
    apply wpOps_jt_select_step h5 3 1044 22 _ _ rfl _ rfl rfl
    apply wpOps_jt_select_step h5 4 928 26 _ _ rfl _ rfl rfl
    apply wpOps_jt_select_step h5 5 1288 30 _ _ rfl _ rfl rfl
    apply wpOps_jt_select_step h5 6 1316 34 _ _ rfl _ rfl rfl
    apply wpOps_jt_select_step h5 7 1132 38 _ _ rfl _ rfl rfl
    apply wpOps_jt_select_step h5 8 2464 42 _ _ rfl _ rfl rfl
    apply wpOps_jt_select_step h5 9 956 46 _ _ rfl _ rfl rfl
    apply wpOps_jt_select_step h5 10 2376 50 _ _ rfl _ rfl rfl
    apply ProofLib.Arm64.V4.wpOps_cons_pure_val_erased (v := .bool true)
    · simp only [ProofLib.V4.evalCorePureOp, ProofLib.V4.evalCmpPred, ProofLib.V4.argAt,
        ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte,
        BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      exact congrArg Val.bool (beq_iff_eq.mpr rfl)
    apply wpOps_cons_assert_erased
    · rfl
    · apply ProofLib.Arm64.V4.wpOps_nil_erased
      exact k_take46 rfl rfl hk

private theorem b6_switch_arms_nat_le_of_add3_le_l {a b c x : Nat} (h : a + b + c ≤ x) : a ≤ x :=
  Nat.le_trans (Nat.le_add_right a b) (Nat.le_trans (Nat.le_add_right (a + b) c) h)
private theorem b6_switch_arms_nat_sub_add2_le_of_sub1 {x a b y : Nat} (h : x - a ≤ y) : x - (a + b) ≤ y :=
  Nat.le_trans (Nat.sub_le_sub_left (Nat.le_add_right a b) x) h
private theorem b6_switch_arms_nat_le_of_add3_sub1 {x a b c y : Nat} (h1 : a + b + c ≤ x) (h2 : x - a ≤ y) : b ≤ y :=
  Nat.le_trans (Nat.add_sub_cancel_left a b ▸ Nat.sub_le_sub_right (Nat.le_trans (Nat.le_add_right (a + b) c) h1) a) h2
private theorem b6_switch_arms_nat_sub_add2_le_of_sub_sub {x a b y z : Nat} (h1 : x - a ≤ y) (h2 : y - b ≤ z) : x - (a + b) ≤ z :=
  Nat.sub_add_eq x a b ▸ Nat.le_trans (Nat.sub_le_sub_right h1 b) h2
private theorem b6_switch_arms_nat_le_of_add3_sub2 {x a b c y z : Nat} (h1 : a + b + c ≤ x) (h2 : x - a ≤ y) (h3 : y - b ≤ z) : c ≤ z :=
  Nat.le_trans (Nat.add_sub_cancel_left (a + b) c ▸ Nat.sub_le_sub_right h1 (a + b)) (b6_switch_arms_nat_sub_add2_le_of_sub_sub h2 h3)
private theorem b6_switch_arms_nat_sub_add3_le_of_chain {x a b c y z w : Nat} (h1 : x - a ≤ y) (h2 : y - b ≤ z) (h3 : z - c ≤ w) :
    x - (a + b + c) ≤ w :=
  Nat.sub_add_eq x (a + b) c ▸ Nat.le_trans (Nat.sub_le_sub_right (b6_switch_arms_nat_sub_add2_le_of_sub_sub h1 h2) c) h3
private theorem b6_switch_arms_nat_le_of_add4_le_prefix {a a' b c d x : Nat} (h1 : a ≤ a') (h2 : a' + b + c + d ≤ x) :
    a + b + c ≤ x :=
  Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right h1 b) c) (Nat.le_trans (Nat.le_add_right _ d) h2)
private theorem b6_switch_arms_nat_sub_add4_le_of_sub_add2 {a a' b c d x y : Nat} (h1 : a ≤ a') (h2 : x - (a + b) ≤ y) :
    x - (a' + b + c + d) ≤ y :=
  Nat.le_trans (Nat.sub_le_sub_left (Nat.le_trans (Nat.add_le_add_right h1 b) (Nat.le_trans (Nat.le_add_right _ c) (Nat.le_add_right _ d))) x) h2
private theorem b6_switch_arms_nat_le_of_add4_sub3 {a a' b c d d' x y : Nat} (h1 : a ≤ a') (h2 : d' ≤ d)
    (h3 : a' + b + c + d ≤ x) (h4 : x - (a + b + c) ≤ y) : d' ≤ y :=
  Nat.le_trans (Nat.add_sub_cancel_left (a + b + c) d' ▸ Nat.sub_le_sub_right
    (Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right h1 b) c) h2) h3) (a + b + c)) h4
private theorem b6_switch_arms_nat_sub_add4_le_of_sub3_sub {a a' b c d d' x y z : Nat} (h1 : a ≤ a') (h2 : d' ≤ d)
    (h3 : x - (a + b + c) ≤ y) (h4 : y - d' ≤ z) : x - (a' + b + c + d) ≤ z :=
  Nat.le_trans (Nat.sub_le_sub_left (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right h1 b) c) h2) x)
    (Nat.sub_add_eq x (a + b + c) d' ▸ Nat.le_trans (Nat.sub_le_sub_right h3 d') h4)
private theorem b6_switch_arms_nat_le_chain_panic {a a' b c e1 e2 e2' e3 r1 r2 r3 r4 x y : Nat}
    (h1 : a ≤ a') (h2 : e2' ≤ e2)
    (h3 : a' + b + c + (e1 + e2 + e3 + r1 + r2 + r3 + r4) ≤ x) (h4 : x - (a + b + c) ≤ y) :
    e1 + e2' + e3 ≤ y :=
  b6_switch_arms_nat_le_of_add4_sub3 h1
    (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left h2 e1) e3)
      (Nat.le_trans (Nat.le_add_right _ r1) (Nat.le_trans (Nat.le_add_right _ r2)
        (Nat.le_trans (Nat.le_add_right _ r3) (Nat.le_add_right _ r4))))) h3 h4
private theorem keysUnsampledArmPhys_ge_nextChunk (B : CliSpqrSendBudgets) :
    B.nextChunkPhys ≤ keysUnsampledArmPhys B := Nat.le_add_left _ _
private theorem keysUnsampledArmSlots_ge_nextChunk (B : CliSpqrSendBudgets) :
    B.nextChunkSlots ≤ keysUnsampledArmSlots B := Nat.le_add_left _ _

/-- Shared 11-arm `Term.switch` dispatch (`B6 -> B51`) over an opaque post-chain `env'`,
so the 39-element `env` and `B6` setup steps are never duplicated across the 11 arms. -/
private theorem b6_switch_arms {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) (useMlKem : Bool)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (retQ tailQ : List Val → SepProp)
    (dqTape : Dfrac) (sretPtr nextPtr w0 : BitVec 64) (stateBs tape : List (BitVec 8))
    (stPb : PqRatchetState) (v1Pb : V1State) (st0 : States spqrPolyApi (spqrAuthApi F))
    (sOut : V1Send spqrPolyApi (spqrAuthApi F)) (tape' : List (BitVec 8))
    (pa2 sa2 : Nat)
    (hab : SpqrSendAbOk ab)
    (hdec : spqrDecodeState stateBs = .ok stPb) (hinner : stPb.inner = some (.v1 v1Pb))
    (hfpb : States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .ok st0)
    (hbok0 : BOkTight st0)
    (hterm : SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape))
    (hst : st0.send K (coinsTapePad tape) = .ok (sOut, tape'))
    (hpa2 : Nat.max (keysUnsampledArmPhys B) (headerReceivedArmPhys B) ≤ pa2)
    (hsa2 : Nat.max (keysUnsampledArmSlots B) (headerReceivedArmSlots B) ≤ sa2)
    (hmlkem : useMlKem = true ∨ (∀ s, st0 ≠ .keysUnsampled s) ∧ (∀ s, st0 ≠ .headerReceived s))
    (hscka_bd : (pl.atomAddr sckaKeyInfoAtom.id).toNat + sckaKeyInfoAtom.bytes.length ≤ 2 ^ 64)
    (hz32_bd : (pl.atomAddr cst32_off0Atom.id).toNat + 32 ≤ 2 ^ 64)
    (hjt_bd : (pl.atomAddr spqrSendCoinsJtAtom.id).toNat + spqrSendCoinsJtAtom.size ≤ 2 ^ 64)
    (env' : List Val)
    (he55 : ProofLib.V4.envGet env' 55 = .int .w64 (BitVec.ofNat 64 (statesJtIdx st0)))
    (he68 : ProofLib.V4.envGet env' 68 = .int .w64 (ab 0 + 0x550#64))
    (he69 : ProofLib.V4.envGet env' 69 = .int .w64 (ab 0 + 0x1060#64))
    (he78 : ProofLib.V4.envGet env' 78 = .int .w64 (ab 0 + 0x950#64))
    (he79 : ProofLib.V4.envGet env' 79 = .int .w64 (statesTagWord st0))
    (he80 : ProofLib.V4.envGet env' 80 = .int .w64 (ab 0 + 0x1f20#64))
    (he81 : ProofLib.V4.envGet env' 81 = .int .w64 (ab 0 + 0x1260#64))
    (he82 : ProofLib.V4.envGet env' 82 = .int .w64 w0)
    (he84 : ProofLib.V4.envGet env' 84 = .int .w64 sretPtr)
    (R : SepProp)
    (hk_b51 : ∀ (pa3 sa3 : Nat) (msgTag esCap x27 : BitVec 64) (consumed : Nat),
      pa2 - Nat.max (keysUnsampledArmPhys B) (headerReceivedArmPhys B) ≤ pa3 →
      sa2 - Nat.max (keysUnsampledArmSlots B) (headerReceivedArmSlots B) ≤ sa3 →
      consumed ≤ 64 → tape' = (coinsTapePad tape).drop consumed →
      (|==> (ptsToUninit (ab 0) 0x30 ∗ OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
       OptChainPBOwn m.Block (ab 0 + 0x60#64) .full stPb.chain ∗ ptsToUninit (ab 0 + 0xb0#64) (0x550 - 0xb0) ∗
       SpqrSendCutPoints.MsgSlotAt0c00 (ab 0) sOut.msg.epoch msgTag sOut.msg ∗ ptsToUninit (ab 0 + 0x576#64) 10 ∗
       SpqrSendCutPoints.OptEsSlotAt0c00 m.Block (ab 0) esCap x27 sOut.key ∗
       StatesBodyOwn m.Block (ab 0 + 0x590#64) .full sOut.state ∗ ptsToUninit (ab 0 + 0x928#64) (0x1f20 - 0x928) ∗
       CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length consumed)) (tape.drop (min tape.length consumed)) ∗
       spqrSendPersExtra pl ∗ SpqrOnceStorageInv pl ∗ m.Heap pa3 sa3 ∗ R)) ⊢
        spqrWP 51, [.int .w64 sretPtr, .int .w64 esCap, .int .w64 (ab 0 + 0x1260#64),
          .int .w64 (statesTagWord sOut.state), .int .w64 msgTag, .int .w64 (ab 0 + 0x1060#64),
          .int .w64 (ab 0 + 0x550#64), .int .w64 sOut.msg.epoch, .int .w64 x27]) :
    (ptsToUninit (ab 0) 0x30 ∗ OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
     OptChainPBOwn m.Block (ab 0 + 0x60#64) .full stPb.chain ∗
     ptsToUninit (ab 0 + 0xb0#64) (0x550 - 0xb0) ∗
     ptsToUninit (ab 0 + 0x550#64) 0x26 ∗ ptsToUninit (ab 0 + 0x576#64) 10 ∗
     ptsToUninit (ab 0 + 0x580#64) 16 ∗ ptsToUninit (ab 0 + 0x590#64) 0x398 ∗
     ptsToUninit (ab 0 + 0x928#64) 0x28 ∗
     StatesOwn m.Block (ab 0 + 0x950#64) .full st0 ∗
     ptsToUninit (ab 0 + 0xcf0#64) (0x1f20 - 0xcf0) ∗
     CoinsState pl dqTape nextPtr tape ∗
     ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off30Atom.id) .discarded libsignal_cli_ratchet_cst16_off30Atom.bytes ∗
     ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes ∗
     ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id) .discarded libsignal_cli_ratchet_cst16_off20Atom.bytes ∗
     ptsTo (pl.atomAddr sckaKeyInfoAtom.id) .discarded sckaKeyInfoAtom.bytes ∗
     ptsTo (pl.atomAddr cst32_off0Atom.id) .discarded cst32_off0Atom.bytes ∗
     ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 ∗
     SpqrOnceStorageInv pl ∗ m.Heap pa2 sa2 ∗ R) ⊢
      ProofLib.V4.wpTerm arm64V4Arch .erased (cliSpqrSendEnvCtx pl m F K B abortPre callocStack useMlKem) 6
        (wpBlockTerm arm64V4Arch .erased (cliSpqrSendEnvCtx pl m F K B abortPre callocStack useMlKem)
          cfg cliSpqrSendCoins_l2 ab retQ tailQ (fun out _ => onExit out))
        retQ tailQ
        (ProofLib.V4.Term.switch 55
          [(7, [84, 81, 80, 78, 69]), (20, [84, 81, 78, 69, 68]), (17, [84, 81, 78, 69, 68]),
           (18, [84, 81, 78, 69, 68]), (15, [84, 81, 79, 78, 69, 68]), (21, [84, 81, 79, 78, 69, 68]),
           (23, [84, 82, 81, 80, 78, 69]), (19, [84, 82, 81, 69, 68]), (37, [84, 81, 78, 69, 68]),
           (16, [84, 81, 79, 78, 69, 68]), (36, [84, 81, 78, 69, 68])] none)
        env' := by
  have hpers_repack :
      (ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off30Atom.id) .discarded libsignal_cli_ratchet_cst16_off30Atom.bytes ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes ∗
       ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id) .discarded libsignal_cli_ratchet_cst16_off20Atom.bytes ∗
       ptsTo (pl.atomAddr sckaKeyInfoAtom.id) .discarded sckaKeyInfoAtom.bytes ∗
       ptsTo (pl.atomAddr cst32_off0Atom.id) .discarded cst32_off0Atom.bytes ∗
       ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64) ⊢ spqrSendPersExtra pl :=
    pure_sepConj_intro_left ⟨hscka_bd, hz32_bd, hjt_bd⟩ Entails.rfl
  have hnc_le_max_p : B.nextChunkPhys ≤ Nat.max (keysUnsampledArmPhys B) (headerReceivedArmPhys B) :=
    Nat.le_trans (keysUnsampledArmPhys_ge_nextChunk B) (Nat.le_max_left _ _)
  have hnc_le_max_s : B.nextChunkSlots ≤ Nat.max (keysUnsampledArmSlots B) (headerReceivedArmSlots B) :=
    Nat.le_trans (keysUnsampledArmSlots_ge_nextChunk B) (Nat.le_max_left _ _)
  have hpa_nc : B.nextChunkPhys ≤ pa2 := Nat.le_trans hnc_le_max_p hpa2
  have hsa_nc : B.nextChunkSlots ≤ sa2 := Nat.le_trans hnc_le_max_s hsa2
  have hpa_nc_sub : ∀ pa', pa2 - B.nextChunkPhys ≤ pa' → pa2 - Nat.max (keysUnsampledArmPhys B) (headerReceivedArmPhys B) ≤ pa' :=
    fun _ h => Nat.le_trans (Nat.sub_le_sub_left hnc_le_max_p pa2) h
  have hsa_nc_sub : ∀ sa', sa2 - B.nextChunkSlots ≤ sa' → sa2 - Nat.max (keysUnsampledArmSlots B) (headerReceivedArmSlots B) ≤ sa' :=
    fun _ h => Nat.le_trans (Nat.sub_le_sub_left hnc_le_max_s sa2) h
  have hsimple := states_send_simple_unpack st0 (coinsTapePad tape) sOut tape' hst
  cases st0 with
  | keysUnsampled s =>
    have htrue : useMlKem = true := hmlkem.resolve_right (fun h => h.1 s rfl); subst htrue
    apply wpTerm_switch_arm_erased (tgt := 7) (armArgs := [84, 81, 80, 78, 69])
    · simp only [he55, Val.asNat, statesJtIdx]; rfl
    simp only [ProofLib.V4.envGetList, List.map, he84, he81, he80, he78, he69]
    have hterm_ku := sampleNttTerminates_keysUnsampled hterm hdec hinner hfpb
    obtain ⟨mac, enc0, enc1, chunk, hmac, hmac_len, henc, hnc, hsOut_eq, htape'_eq⟩ := states_send_keysUnsampled_unpack_gen hst
    subst hsOut_eq
    have hpa_ku : keysUnsampledArmPhys B ≤ pa2 := Nat.le_trans (Nat.le_max_left _ _) hpa2
    have hsa_ku : keysUnsampledArmSlots B ≤ sa2 := Nat.le_trans (Nat.le_max_left _ _) hsa2
    refine Entails.trans (by sep_perm)
      (b7_arm_keysUnsampled_ok pl m F K B abortPre callocStack cfg ab retQ tailQ
        dqTape .discarded .discarded nextPtr tape s ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩ rfl
        hterm_ku mac enc0 enc1 chunk hmac hmac_len henc hnc pa2 sa2 hpa_ku hsa_ku sretPtr hab _
        fun pa3 sa3 x27 hpa3 hsa3 => ?_)
    refine Entails.trans (bupd_mono ?_)
      (hk_b51 pa3 sa3 1#64 vecNoneNicheWord x27 64
        (Nat.le_trans (Nat.sub_le_sub_left (Nat.le_max_left _ _) pa2) hpa3)
        (Nat.le_trans (Nat.sub_le_sub_left (Nat.le_max_left _ _) sa2) hsa3)
        (Nat.le_refl _) htape'_eq)
    have hj := ptsToUninit_join2 (ab 0 + 0x928#64) (ab 0 + 0x950#64) 0x28 (0x1f20 - 0x950) (by rw [BitVec.add_assoc]; rfl) (by decide)
    sep_rw [hj, hpers_repack]; sep_cancel
  | headerReceived s =>
    have htrue : useMlKem = true := hmlkem.resolve_right (fun h => h.2 s rfl); subst htrue
    apply wpTerm_switch_arm_erased (tgt := 23) (armArgs := [84, 82, 81, 80, 78, 69])
    · simp only [he55, Val.asNat, statesJtIdx]; rfl
    simp only [ProofLib.V4.envGetList, List.map, he84, he82, he81, he80, he78, he69]
    have hterm_hr := sampleNttTerminates_headerReceived hterm hdec hinner hfpb
    have hhdr_len : s.uc.hdr.length = 64 := SpqrSendKemHelpers.headerReceived_hdr_length hfpb
    have hauth_rk : s.uc.auth.rootKey.length = 32 := bokTight_auth_rootKey_len_headerReceived hbok0
    obtain ⟨ct1Vec, esVec, ssVec, enc0, enc1, chunk, henc1, henc, hnc, hsOut_eq, htape'_eq⟩ := states_send_headerReceived_unpack_gen hst
    subst hsOut_eq
    have hpa_hr : headerReceivedArmPhys B ≤ pa2 := Nat.le_trans (Nat.le_max_right _ _) hpa2
    have hsa_hr : headerReceivedArmSlots B ≤ sa2 := Nat.le_trans (Nat.le_max_right _ _) hsa2
    sep_rw [ptsToUninit_split_at (ab 0) (ab 0 + 0x20#64) 0x20 16 rfl (by decide),
      ptsToUninit_split_at (ab 0 + 0xb0#64) (ab 0 + 0x190#64) 0xe0 (0x550 - 0x190) (by rw [BitVec.add_assoc]; rfl) (by decide),
      ptsToUninit_split_at (ab 0 + 0x190#64) (ab 0 + 0x528#64) 0x398 0x28 (by rw [BitVec.add_assoc]; rfl) (by decide)]
    refine Entails.trans (by sep_perm)
      (b23_arm_headerReceived_ok pl m F K B abortPre callocStack cfg ab retQ tailQ
        dqTape .discarded .discarded .discarded nextPtr tape s hhdr_len hauth_rk
        ⟨(coinsDraw tape 32).1, coinsDraw_fst_length tape 32⟩ rfl hterm_hr
        ct1Vec esVec ssVec henc1 enc0 enc1 chunk henc hnc hscka_bd hz32_bd pa2 sa2 hpa_hr hsa_hr sretPtr w0 hab _
        fun pa3 sa3 esCap esPtr' hpa3 hsa3 => ?_)
    refine Entails.trans (bupd_mono ?_)
      (hk_b51 pa3 sa3 5#64 esCap esPtr' 32
        (Nat.le_trans (Nat.sub_le_sub_left (Nat.le_max_right _ _) pa2) hpa3)
        (Nat.le_trans (Nat.sub_le_sub_left (Nat.le_max_right _ _) sa2) hsa3)
        (by decide) htape'_eq)
    have j0 := ptsToUninit_join2 (ab 0) (ab 0 + 0x20#64) 0x20 16 rfl (by decide)
    have j1 := ptsToUninit_join2 (ab 0 + 0x190#64) (ab 0 + 0x528#64) 0x398 0x28 (by rw [BitVec.add_assoc]; rfl) (by decide)
    have j2 := ptsToUninit_join2 (ab 0 + 0xb0#64) (ab 0 + 0x190#64) 0xe0 (0x398 + 0x28) (by rw [BitVec.add_assoc]; rfl) (by decide)
    have j3 := ptsToUninit_join2 (ab 0 + 0x928#64) (ab 0 + 0x950#64) 0x28 (0x1f20 - 0x950) (by rw [BitVec.add_assoc]; rfl) (by decide)
    sep_rw [j0, j1, j2, j3, hpers_repack]; sep_cancel
  | keysSampled s =>
    apply wpTerm_switch_arm_erased (tgt := 20) (armArgs := [84, 81, 78, 69, 68])
    · simp only [he55, Val.asNat, statesJtIdx]; rfl
    simp only [ProofLib.V4.envGetList, List.map, he84, he81, he78, he69, he68]
    dispatch_enc_arm (0x1f8 + 0x22), 1#64,
      (b20_arm_keysSampled_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ s enc' chunk hbok0 hnc pa2 sa2 hpa_nc hsa_nc sretPtr hab _)
  | headerSent s =>
    apply wpTerm_switch_arm_erased (tgt := 17) (armArgs := [84, 81, 78, 69, 68])
    · simp only [he55, Val.asNat, statesJtIdx]; rfl
    simp only [ProofLib.V4.envGetList, List.map, he84, he81, he78, he69, he68]
    dispatch_enc_arm (0x370 + 0x22), 2#64,
      (b17_arm_headerSent_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ s enc' chunk hbok0 hnc pa2 sa2 hpa_nc hsa_nc sretPtr hab _)
  | ct1Received s =>
    apply wpTerm_switch_arm_erased (tgt := 18) (armArgs := [84, 81, 78, 69, 68])
    · simp only [he55, Val.asNat, statesJtIdx]; rfl
    simp only [ProofLib.V4.envGetList, List.map, he84, he81, he78, he69, he68]
    dispatch_enc_arm (0x1f8 + 0x22), 3#64,
      (b18_arm_ct1Received_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ s enc' chunk hbok0 hnc pa2 sa2 hpa_nc hsa_nc sretPtr hab _)
  | ekSentCt1Received s =>
    apply wpTerm_switch_arm_erased (tgt := 15) (armArgs := [84, 81, 79, 78, 69, 68])
    · simp only [he55, Val.asNat, statesJtIdx]; rfl
    simp only [ProofLib.V4.envGetList, List.map, he84, he81, he79, he78, he69, he68]
    dispatch_noop_arm 4#64,
      (b15_arm_ekSentCt1Received_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ s sretPtr hab _)
  | noHeaderReceived s =>
    apply wpTerm_switch_arm_erased (tgt := 21) (armArgs := [84, 81, 79, 78, 69, 68])
    · simp only [he55, Val.asNat, statesJtIdx]; rfl
    simp only [ProofLib.V4.envGetList, List.map, he84, he81, he79, he78, he69, he68]
    dispatch_noop_arm 0#64,
      (b21_arm_noHeaderReceived_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ s sretPtr hab _)
  | ct1Sampled s =>
    apply wpTerm_switch_arm_erased (tgt := 19) (armArgs := [84, 82, 81, 69, 68])
    · simp only [he55, Val.asNat, statesJtIdx]; rfl
    simp only [ProofLib.V4.envGetList, List.map, he84, he82, he81, he69, he68]
    dispatch_enc_arm (0x3a0 + 0x22), 5#64,
      (b19_arm_ct1Sampled_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ s enc' chunk hbok0 hnc pa2 sa2 hpa_nc hsa_nc sretPtr w0 hab _)
  | ekReceivedCt1Sampled s =>
    apply wpTerm_switch_arm_erased (tgt := 37) (armArgs := [84, 81, 78, 69, 68])
    · simp only [he55, Val.asNat, statesJtIdx]; rfl
    simp only [ProofLib.V4.envGetList, List.map, he84, he81, he78, he69, he68]
    dispatch_enc_arm (0x210 + 0x22), 5#64,
      (b37_arm_ekReceivedCt1Sampled_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ s enc' chunk hbok0 hnc pa2 sa2 hpa_nc hsa_nc sretPtr hab _)
  | ct1Acknowledged s =>
    apply wpTerm_switch_arm_erased (tgt := 16) (armArgs := [84, 81, 79, 78, 69, 68])
    · simp only [he55, Val.asNat, statesJtIdx]; rfl
    simp only [ProofLib.V4.envGetList, List.map, he84, he81, he79, he78, he69, he68]
    dispatch_noop_arm 0#64,
      (b16_arm_ct1Acknowledged_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ s sretPtr hab _)
  | ct2Sampled s =>
    apply wpTerm_switch_arm_erased (tgt := 36) (armArgs := [84, 81, 78, 69, 68])
    · simp only [he55, Val.asNat, statesJtIdx]; rfl
    simp only [ProofLib.V4.envGetList, List.map, he84, he81, he78, he69, he68]
    dispatch_enc_arm (0x1c8 + 0x22), 6#64,
      (b36_arm_ct2Sampled_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ s enc' chunk hbok0 hnc pa2 sa2 hpa_nc hsa_nc sretPtr hab _)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- Shared V5 `B6` jump-table switch & 11-arm dispatch (`B6 -> B51`), parametric over `hk_b51`
so both the terminating `AbiCallOk` proof and the panic proof reuse it verbatim. -/
private theorem b6_dispatch_to_b51 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) (useMlKem : Bool)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (retQ tailQ : List Val → SepProp)
    (dqTape : Dfrac) (sretPtr nextPtr w0 : BitVec 64) (stateBs tape : List (BitVec 8))
    (stPb : PqRatchetState) (v1Pb : V1State) (st0 : States spqrPolyApi (spqrAuthApi F))
    (sOut : V1Send spqrPolyApi (spqrAuthApi F)) (tape' : List (BitVec 8))
    (bs920 : List (BitVec 8)) (H920 : SepProp) (pa2 sa2 : Nat)
    (hab : SpqrSendAbOk ab) (hbs920 : bs920.length = 0x398)
    (hrec920 : ∀ dst : BitVec 64, dst.toNat + 0x398 ≤ 2 ^ 64 →
      (ptsTo dst .full bs920 ∗ H920) ⊢ StatesBodyOwn m.Block dst .full st0)
    (hdec : spqrDecodeState stateBs = .ok stPb) (hinner : stPb.inner = some (.v1 v1Pb))
    (hfpb : States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .ok st0)
    (hbok0 : BOkTight st0)
    (hterm : SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape))
    (hst : st0.send K (coinsTapePad tape) = .ok (sOut, tape'))
    (hpa2 : Nat.max (keysUnsampledArmPhys B) (headerReceivedArmPhys B) ≤ pa2)
    (hsa2 : Nat.max (keysUnsampledArmSlots B) (headerReceivedArmSlots B) ≤ sa2)
    (hmlkem : useMlKem = true ∨ (∀ s, st0 ≠ .keysUnsampled s) ∧ (∀ s, st0 ≠ .headerReceived s))
    (R : SepProp)
    (hk_b51 : ∀ (pa3 sa3 : Nat) (msgTag esCap x27 : BitVec 64) (consumed : Nat),
      pa2 - Nat.max (keysUnsampledArmPhys B) (headerReceivedArmPhys B) ≤ pa3 →
      sa2 - Nat.max (keysUnsampledArmSlots B) (headerReceivedArmSlots B) ≤ sa3 →
      consumed ≤ 64 → tape' = (coinsTapePad tape).drop consumed →
      (|==> (ptsToUninit (ab 0) 0x30 ∗ OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
       OptChainPBOwn m.Block (ab 0 + 0x60#64) .full stPb.chain ∗ ptsToUninit (ab 0 + 0xb0#64) (0x550 - 0xb0) ∗
       SpqrSendCutPoints.MsgSlotAt0c00 (ab 0) sOut.msg.epoch msgTag sOut.msg ∗ ptsToUninit (ab 0 + 0x576#64) 10 ∗
       SpqrSendCutPoints.OptEsSlotAt0c00 m.Block (ab 0) esCap x27 sOut.key ∗
       StatesBodyOwn m.Block (ab 0 + 0x590#64) .full sOut.state ∗ ptsToUninit (ab 0 + 0x928#64) (0x1f20 - 0x928) ∗
       CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length consumed)) (tape.drop (min tape.length consumed)) ∗
       spqrSendPersExtra pl ∗ SpqrOnceStorageInv pl ∗ m.Heap pa3 sa3 ∗ R)) ⊢
        spqrWP 51, [.int .w64 sretPtr, .int .w64 esCap, .int .w64 (ab 0 + 0x1260#64),
          .int .w64 (statesTagWord sOut.state), .int .w64 msgTag, .int .w64 (ab 0 + 0x1060#64),
          .int .w64 (ab 0 + 0x550#64), .int .w64 sOut.msg.epoch, .int .w64 x27]) :
    (ptsToUninit (ab 0) 0x30 ∗ OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
     OptChainPBOwn m.Block (ab 0 + 0x60#64) .full stPb.chain ∗ ptsToUninit (ab 0 + 0xb0#64) 0x880 ∗
     ptsTo (ab 0 + 0x930#64) .full (bs920.take 16) ∗ ptsTo (ab 0 + 0x940#64) .full ((bs920.drop 16).take 8) ∗
     ptsToUninit (ab 0 + 0x948#64) (0x1260 - 0x948) ∗ ptsToUninit (ab 0 + 0x1260#64) 0x20 ∗
     ptsTo (ab 0 + 0x1280#64) .full ((bs920.drop 16).drop 8) ∗ H920 ∗
     ptsToUninit (ab 0 + 0x1600#64) 0x920 ∗ CoinsState pl dqTape nextPtr tape ∗
     spqrSendPersExtra pl ∗ SpqrOnceStorageInv pl ∗ m.Heap pa2 sa2 ∗ R) ⊢
      spqrWP 6, [.int .w64 sretPtr, .int .w64 (ab 0 + 0x1260#64), .int .w64 w0,
        .int .w64 (ab 0 + 0x1260#64), .int .w64 (ab 0 + 0x1f20#64), .int .w64 (statesTagWord st0)] := by
  have hab_al : (ab 0).toNat % 16 = 0 := hab.1
  have hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64 := hab.2
  have h950_bnd : (ab 0 + 0x950#64).toNat + 0x3a0 ≤ 2 ^ 64 := by bv_omega
  have hb0_len : (bs920.take 16).length = 16 := by simp [hbs920]
  have hb1_len : ((bs920.drop 16).take 8).length = 8 := by simp [hbs920]
  have hb2_len : ((bs920.drop 16).drop 8).length = 0x380 := by simp [hbs920]
  -- Split `ab 0 + 0x948` (`0x918`): `[8, 8, 16, 8, 0x380, 0x570]`
  have hu0 := ptsToUninit_split2 (ab 0 + 0x948#64) 8 0x910 (by omega)
  have hu1 := ptsToUninit_split2 (ab 0 + 0x950#64) 8 0x908 (by omega)
  have hu2 := ptsToUninit_split2 (ab 0 + 0x958#64) 16 0x8f8 (by omega)
  have hu3 := ptsToUninit_split2 (ab 0 + 0x968#64) 8 0x8f0 (by omega)
  have hu4 := ptsToUninit_split2 (ab 0 + 0x970#64) 0x380 0x570 (by omega)
  rw [show ab 0 + 0x948#64 + 8#64 = ab 0 + 0x950#64 by bv_omega] at hu0
  rw [show ab 0 + 0x950#64 + 8#64 = ab 0 + 0x958#64 by bv_omega] at hu1
  rw [show ab 0 + 0x958#64 + 16#64 = ab 0 + 0x968#64 by bv_omega] at hu2
  rw [show ab 0 + 0x968#64 + 8#64 = ab 0 + 0x970#64 by bv_omega] at hu3
  rw [show ab 0 + 0x970#64 + 0x380#64 = ab 0 + 0xcf0#64 by bv_omega] at hu4
  sep_rw [hu0, hu1, hu2, hu3, hu4]
  prog_steps 2
  apply call_gpr1 (xs := [ab 0 + 0x970#64, ab 0 + 0x1280#64, 0x380#64])
    (abi := memcpyUninitSpec .full ((bs920.drop 16).drop 8))
  · dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
    exact frame_pure_pre ⟨hb2_len, by bv_omega, by bv_omega⟩ (by sep_perm)
  · dsimp only [cliSpqrSendEnvCtx]
    exact ⟨.full, (bs920.drop 16).drop 8, rfl⟩
  · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]; rfl
  · intro r0; dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜r0 = ab 0 + 0x970#64⌝ ∗ _) ?_; elim_pure _
    -- Step `[12..34]` up to `[35] load.w16`, and flatten `env` BEFORE `elim_bupd_wpOps_load_frame`
    -- so `elim_bupd_wpOps_load_frame` never carries a nested `evalCorePureOp` tree into the kernel!
    prog_steps 12
    have hsym4 : arm64V4Arch.symAddr (cliSpqrSendEnvCtx pl m F K B abortPre callocStack useMlKem) 4 =
        pl.atomAddr spqrSendCoinsJtAtom.id := cliSpqrSendSymAddr_4 pl
    have hsym5 : arm64V4Arch.symAddr (cliSpqrSendEnvCtx pl m F K B abortPre callocStack useMlKem) 5 =
        pl.atomAddr spqrSendCoinsAtom.id := cliSpqrSendSymAddr_5 pl
    have hsel : (if (1#64).ult (statesTagWord st0) = true then statesTagWord st0 - 2#64 else 7#64) =
        BitVec.ofNat 64 (statesJtIdx st0) := by
      cases st0 with
      | ct1Sampled s => rcases s with ⟨_, ⟨_, _ | _⟩, _⟩ <;> simp only [statesTagWord, statesJtIdx] <;> rfl
      | _ => simp only [statesTagWord, statesJtIdx]; rfl
    have hshl : BitVec.ofNat 64 (statesJtIdx st0) <<< 1 = BitVec.ofNat 64 (2 * statesJtIdx st0) := by
      cases st0 <;> simp only [statesJtIdx] <;> rfl
    conv_rhs => simp only [hsym4, hsym5, hsel, hshl]
    -- Reclaim dead source slots `0x930..0x948` and `0x1280..0x1600`, rejoin `0xb0..0x950` and `0xcf0..0x1f20`,
    -- unpack `spqrSendPersExtra`, and extract the jump-table u16 before `[35] load.w16`.
    have hre_src : (ptsTo (ab 0 + 0x930#64) .full (bs920.take 16) ∗
        ptsTo (ab 0 + 0x940#64) .full ((bs920.drop 16).take 8) ∗
        ptsTo (ab 0 + 0x1280#64) .full ((bs920.drop 16).drop 8)) ⊢
        |==> (ptsToUninit (ab 0 + 0x930#64) 24 ∗ ptsToUninit (ab 0 + 0x1280#64) 0x380) := by
      refine Entails.trans (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hb0_len)
        (bupd_pair (ptsTo_full_to_uninit_len _ _ 8 hb1_len) (ptsTo_full_to_uninit_len _ _ 0x380 hb2_len))) (bupd_mono ?_)
      rw [← sepConj_assoc, ptsToUninit_join2 (ab 0 + 0x930#64) (ab 0 + 0x940#64) 16 8 (by bv_omega) (by omega)]
      exact Entails.rfl
    apply elim_bupd_wpOps_load_frame (hUpd := hre_src)
    · sep_perm
    conv_lhs => rw [sepConj_assoc]
    have hj_b0 : (ptsToUninit (ab 0 + 0xb0#64) 0x880 ∗ ptsToUninit (ab 0 + 0x930#64) 24 ∗
        ptsToUninit (ab 0 + 0x948#64) 8) ⊢ ptsToUninit (ab 0 + 0xb0#64) (0x950 - 0xb0) := by
      rw [← sepConj_assoc,
          ptsToUninit_join2 (ab 0 + 0xb0#64) (ab 0 + 0x930#64) 0x880 24 (by bv_omega) (by omega),
          ptsToUninit_join2 (ab 0 + 0xb0#64) (ab 0 + 0x948#64) 0x898 8 (by bv_omega) (by omega)]
      exact Entails.rfl
    have hj_cf0 : (ptsToUninit (ab 0 + 0xcf0#64) 0x570 ∗ ptsToUninit (ab 0 + 0x1260#64) 0x20 ∗
        ptsToUninit (ab 0 + 0x1280#64) 0x380 ∗ ptsToUninit (ab 0 + 0x1600#64) 0x920) ⊢
        ptsToUninit (ab 0 + 0xcf0#64) (0x1f20 - 0xcf0) := by
      refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToUninit (ab 0 + 0xcf0#64) 0x570 ∗ ptsToUninit (ab 0 + 0x1260#64) 0x20) ∗
          ptsToUninit (ab 0 + 0x1280#64) 0x380) ∗ ptsToUninit (ab 0 + 0x1600#64) 0x920) ?_
      rw [ptsToUninit_join2 (ab 0 + 0xcf0#64) (ab 0 + 0x1260#64) 0x570 0x20 (by bv_omega) (by omega),
          ptsToUninit_join2 (ab 0 + 0xcf0#64) (ab 0 + 0x1280#64) 0x590 0x380 (by bv_omega) (by omega),
          ptsToUninit_join2 (ab 0 + 0xcf0#64) (ab 0 + 0x1600#64) 0x910 0x920 (by bv_omega) (by omega)]
      exact Entails.rfl
    refine apply_lhs (by sep_perm) hj_b0 ?_
    refine apply_lhs (by sep_perm) hj_cf0 ?_
    refine Entails.trans (by sep_perm : _ ⊢ spqrSendPersExtra pl ∗ _) ?_
    unfold spqrSendPersExtra; elim_pure ⟨hscka_bd, hz32_bd, hjt_bd⟩
    refine apply_lhs (by sep_perm)
      (jt_extract_u16 (pl.atomAddr spqrSendCoinsJtAtom.id) (statesJtIdx st0) hjt_bd (statesJtIdx_lt st0)) ?_
    -- Step `[35] load.w16` only; simplify `Val.decodeLE .w16` with `b6_jt_val_eq`!
    prog_steps 1
    have htake2 : List.take 2 (leBytes16 (word16OfBytesLE spqrSendCoinsJtAtom.bytes (2 * statesJtIdx st0))) =
        leBytes16 (word16OfBytesLE spqrSendCoinsJtAtom.bytes (2 * statesJtIdx st0)) := by
      simp [leBytes16]
    conv_rhs =>
      simp only [Val.decodeLE, ProofLib.V4.MemW.bytes, List.drop_zero, htake2,
        AtomSep.Pure.word16OfBytesLE_leBytes16, b6_jt_val_eq st0]
    -- Pack `StatesOwn` at `0x950` and split `0xb0..0x950` for arms!
    conv_lhs =>
      simp only [BitVec.add_assoc, BitVec.reduceAdd, v4_w128_rt hb0_len, v4_w64_rt hb1_len]
    have hpack_st : (ptsTo (ab 0 + 0x950#64) .full (Val.encodeLE .w64 (.int .w64 (statesTagWord st0))) ∗
        ptsTo (ab 0 + 0x958#64) .full (bs920.take 16) ∗
        ptsTo (ab 0 + 0x968#64) .full ((bs920.drop 16).take 8) ∗
        ptsTo (ab 0 + 0x970#64) .full ((bs920.drop 16).drop 8) ∗ H920) ⊢
        StatesOwn m.Block (ab 0 + 0x950#64) .full st0 := by
      have j1 := ptsTo_join2 (ab 0 + 0x968#64) (ab 0 + 0x970#64) ((bs920.drop 16).take 8) ((bs920.drop 16).drop 8)
        8 0x380 (by bv_omega) hb1_len hb2_len (by bv_omega)
      rw [List.take_append_drop] at j1
      have j2 := ptsTo_join2 (ab 0 + 0x958#64) (ab 0 + 0x968#64) (bs920.take 16) (bs920.drop 16)
        16 0x388 (by bv_omega) hb0_len (by simp [hbs920]) (by bv_omega)
      rw [List.take_append_drop] at j2
      have hbody := hrec920 (ab 0 + 0x958#64) (by bv_omega)
      have hiff := (statesOwn_iff_tag_and_body m.Block (ab 0 + 0x950#64) .full st0 h950_bnd).2
      rw [show ab 0 + 0x950#64 + 8#64 = ab 0 + 0x958#64 by bv_omega] at hiff
      change (ptsToU64 (ab 0 + 0x950#64) .full (statesTagWord st0) ∗ _) ⊢ _
      sep_rw [j1, j2, hbody]; exact Entails.trans (by sep_perm) hiff
    refine apply_lhs (by sep_perm) hpack_st ?_
    sep_rw [split_0b0_to_950 (ab 0)]
    -- Evaluate `[36..81]` + `[82] Op.assert 0` via the standalone, envCtx-opaque `b6_jt_chain_step` lemma!
    apply b6_jt_chain_step (h5 := hsym5)
    intro vs hvs
    have hge (n : Nat) (hn : 46 ≤ n) (e : List Val) :
        ProofLib.V4.envGet (vs ++ e) n = ProofLib.V4.envGet e (n - 46) := by
      rw [envGet_append_ge vs e n (by omega), hvs]
    refine Entails.trans ?_
      (b6_switch_arms pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ dqTape
        sretPtr nextPtr w0 stateBs tape stPb v1Pb st0 sOut tape' pa2 sa2 hab hdec hinner hfpb
        hbok0 hterm hst hpa2 hsa2 hmlkem hscka_bd hz32_bd hjt_bd _
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ R hk_b51)
    · refine Entails.trans (by sep_perm : _ ⊢
        ptsToU16 (pl.atomAddr spqrSendCoinsJtAtom.id + BitVec.ofNat 64 (2 * statesJtIdx st0)) .discarded
          (word16OfBytesLE spqrSendCoinsJtAtom.bytes (2 * statesJtIdx st0)) ∗ _)
        (AtomSep.sepConj_elim_right _ _)
    · rw [hge 55 (by decide)]; rfl
    · rw [hge 68 (by decide)]; rfl
    · rw [hge 69 (by decide)]; rfl
    · rw [hge 78 (by decide)]; rfl
    · rw [hge 79 (by decide)]; rfl
    · rw [hge 80 (by decide)]; rfl
    · rw [hge 81 (by decide)]; rfl
    · rw [hge 82 (by decide)]; rfl
    · rw [hge 84 (by decide)]; rfl

/-! ## 4. Shared Prologue `B0..B5` (`decode_state`, `inner`, `States::from_pb`, `B1`/`B3`/`B13`) -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
private theorem b0_prologue_core {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) (useMlKem : Bool)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (retQ tailQ : List Val → SepProp)
    (dqState dqTape : Dfrac) (sretPtr stateHdrPtr nextPtr : BitVec 64) (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hab : SpqrSendAbOk ab)
    (_hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (hhdr_al : stateHdrPtr.toNat % 8 = 0) (hhdr_bnd : stateHdrPtr.toNat + 24 ≤ 2 ^ 64)
    (hlen : stateBs.length ≤ 300000) (htight : TopStateTight F K stateBs)
    (hterm : SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape))
    (hpa_dec : B.decodeStatePhys stateBs.length + B.statesFromPbPhys +
      Nat.max (keysUnsampledArmPhys B) (headerReceivedArmPhys B) ≤ physAvail)
    (hsa_dec : B.decodeStateSlots stateBs.length + B.statesFromPbSlots +
      Nat.max (keysUnsampledArmSlots B) (headerReceivedArmSlots B) ≤ slotsAvail)
    (hmlkem : SpqrSendMlKemOk F (useMlKem = true) stateBs) (R : SepProp)
    (h_early_ret : ∀ pa' sa' : Nat,
      physAvail - (B.decodeStatePhys stateBs.length + B.statesFromPbPhys) ≤ pa' →
      slotsAvail - (B.decodeStateSlots stateBs.length + B.statesFromPbSlots) ≤ sa' →
      (SendResultOwn m.Block sretPtr .full (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 ∗
       RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
       CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape) (spqrSendTapeAfter F K stateBs tape) ∗
       ptsToUninit (ab 0) 0x1f20 ∗ spqrSendPersExtra pl ∗ SpqrOnceStorageInv pl ∗ m.Heap pa' sa' ∗ R) ⊢ |==> retQ [])
    (hElim : (|==> retQ []) ⊢ retQ [])
    (h_from_pb_panic : ∀ stPb v1Pb p,
      spqrDecodeState stateBs = .ok stPb → stPb.inner = some (.v1 v1Pb) →
      States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .error (.panic p) → False)
    (h_states_send_ok : ∀ stPb v1Pb st0,
      spqrDecodeState stateBs = .ok stPb → stPb.inner = some (.v1 v1Pb) →
      States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .ok st0 →
      ∃ sOut tape', st0.send K (coinsTapePad tape) = .ok (sOut, tape') ∧
        send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) =
          (sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb) sOut.msg sOut.key sOut.state, tape'))
    (hk_b51 : ∀ (stPb : PqRatchetState) (v1Pb : V1State) (st0 : States spqrPolyApi (spqrAuthApi F))
      (sOut : V1Send spqrPolyApi (spqrAuthApi F)) (tape' : List (BitVec 8))
      (pa3 sa3 : Nat) (msgTag esCap x27 : BitVec 64) (consumed : Nat),
      spqrDecodeState stateBs = .ok stPb → stPb.inner = some (.v1 v1Pb) →
      States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .ok st0 →
      st0.send K (coinsTapePad tape) = .ok (sOut, tape') →
      send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) =
        (sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb) sOut.msg sOut.key sOut.state, tape') →
      BOkTight sOut.state →
      physAvail - (B.decodeStatePhys stateBs.length + B.statesFromPbPhys +
        Nat.max (keysUnsampledArmPhys B) (headerReceivedArmPhys B)) ≤ pa3 →
      slotsAvail - (B.decodeStateSlots stateBs.length + B.statesFromPbSlots +
        Nat.max (keysUnsampledArmSlots B) (headerReceivedArmSlots B)) ≤ sa3 →
      consumed ≤ 64 → tape' = (coinsTapePad tape).drop consumed →
      (|==> (ptsToUninit sretPtr 0x48 ∗ ptsToUninit (ab 0) 0x30 ∗
       OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full stPb.versionNegotiation ∗
       OptChainPBOwn m.Block (ab 0 + 0x60#64) .full stPb.chain ∗ ptsToUninit (ab 0 + 0xb0#64) (0x550 - 0xb0) ∗
       SpqrSendCutPoints.MsgSlotAt0c00 (ab 0) sOut.msg.epoch msgTag sOut.msg ∗ ptsToUninit (ab 0 + 0x576#64) 10 ∗
       SpqrSendCutPoints.OptEsSlotAt0c00 m.Block (ab 0) esCap x27 sOut.key ∗
       StatesBodyOwn m.Block (ab 0 + 0x590#64) .full sOut.state ∗ ptsToUninit (ab 0 + 0x928#64) (0x1f20 - 0x928) ∗
       RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
       CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length consumed)) (tape.drop (min tape.length consumed)) ∗
       spqrSendPersExtra pl ∗ SpqrOnceStorageInv pl ∗ m.Heap pa3 sa3 ∗ R)) ⊢
        spqrWP 51, [.int .w64 sretPtr, .int .w64 esCap, .int .w64 (ab 0 + 0x1260#64),
          .int .w64 (statesTagWord sOut.state), .int .w64 msgTag, .int .w64 (ab 0 + 0x1060#64),
          .int .w64 (ab 0 + 0x550#64), .int .w64 sOut.msg.epoch, .int .w64 x27]) :
    (ptsToUninit (ab 0) 0x1f20 ∗ ptsToUninit sretPtr 0x48 ∗
     RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗ CoinsState pl dqTape nextPtr tape ∗
     spqrSendPersExtra pl ∗ SpqrOnceStorageInv pl ∗ m.Heap physAvail slotsAvail ∗ R) ⊢
      spqrWP 0, [.int .w64 sretPtr, .int .w64 stateHdrPtr] := by
  have hab_al : (ab 0).toNat % 16 = 0 := hab.1
  have hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64 := hab.2
  have hab_1260_al : (ab 0 + 0x1260#64).toNat % 8 = 0 := by bv_omega
  have hab_1260_160 : (ab 0 + 0x1260#64).toNat + 0x160 ≤ 2 ^ 64 := by bv_omega
  have hab_1260_3a0 : (ab 0 + 0x1260#64).toNat + 0x3a0 ≤ 2 ^ 64 := by bv_omega
  have hab_b0_al : (ab 0 + 0xb0#64).toNat % 8 = 0 := by bv_omega
  have hab_b0_e0 : (ab 0 + 0xb0#64).toNat + 0xe0 ≤ 2 ^ 64 := by bv_omega
  have hab_50_320 : (ab 0 + 0x50#64).toNat + 320 ≤ 2 ^ 64 := by bv_omega
  have hab_1280_320 : (ab 0 + 0x1280#64).toNat + 320 ≤ 2 ^ 64 := by bv_omega
  -- Split `ab 0` (`0x1f20`): `[8, 0xf18, 8, 0x338, 0x160, 0xb60]`
  have hs0 := ptsToUninit_split2 (ab 0) 8 0x1f18 (by omega)
  have hs1 := ptsToUninit_split2 (ab 0 + 8#64) 0xf18 0x1000 (by omega)
  have hs2 := ptsToUninit_split2 (ab 0 + 0xf20#64) 8 0xff8 (by omega)
  have hs3 := ptsToUninit_split2 (ab 0 + 0xf28#64) 0x338 0xcc0 (by omega)
  have hs4 := ptsToUninit_split2 (ab 0 + 0x1260#64) 0x160 0xb60 (by omega)
  rw [show ab 0 + 8#64 + 0xf18#64 = ab 0 + 0xf20#64 by bv_omega] at hs1
  rw [show ab 0 + 0xf20#64 + 8#64 = ab 0 + 0xf28#64 by bv_omega] at hs2
  rw [show ab 0 + 0xf28#64 + 0x338#64 = ab 0 + 0x1260#64 by bv_omega] at hs3
  rw [show ab 0 + 0x1260#64 + 0x160#64 = ab 0 + 0x13c0#64 by bv_omega] at hs4
  sep_rw [hs0, hs1, hs2, hs3, hs4]
  prog_steps 10
  apply call_sret (xs := [stateHdrPtr]) (x8 := ab 0 + 0x1260#64)
    (abi := spqrDecodeStateSpec m.Heap m.Block stateHdrPtr (ab 0 + 0x1260#64)
      dqState stateBs physAvail slotsAvail (B.decodeStatePhys stateBs.length) (B.decodeStateSlots stateBs.length) B.decodeStateStack)
  · dsimp only [spqrDecodeStateSpec, regsOfGpr, listAt]
    exact frame_pure_pre ⟨rfl, rfl, hhdr_bnd, hhdr_al, hab_1260_160, hab_1260_al,
      Nat.lt_of_le_of_lt hlen (by decide), b6_switch_arms_nat_le_of_add3_le_l hpa_dec, b6_switch_arms_nat_le_of_add3_le_l hsa_dec⟩ (by sep_perm)
  · dsimp only [cliSpqrSendEnvCtx]
    exact ⟨stateHdrPtr, ab 0 + 0x1260#64, dqState, stateBs, physAvail, slotsAvail, hlen, htight, rfl⟩
  · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]; rfl
  · dsimp only [spqrDecodeStateSpec]
    elim_ex pa1; elim_ex sa1; elim_pure ⟨hpa1, hsa1⟩
    -- Reclaim dead `0..0x1260` right on `[22] load.w64 (ab 0 + 0x1260)`!
    prog_steps 1
    have hre_0_1260 : (ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
        ptsToUninit (ab 0 + 8#64) 0xf18 ∗
        ptsTo (ab 0 + 0xf20#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
        ptsToUninit (ab 0 + 0xf28#64) 0x338) ⊢ |==> ptsToUninit (ab 0) 0x1260 := by
      refine Entails.trans (bupd_pair (ptsToU64_to_uninit (ab 0) 0#64)
        (bupd_pair (bupd_intro _) (bupd_pair (ptsToU64_to_uninit (ab 0 + 0xf20#64) 0#64) (bupd_intro _)))) (bupd_mono ?_)
      refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 0xf18) ∗
          ptsToUninit (ab 0 + 0xf20#64) 8) ∗ ptsToUninit (ab 0 + 0xf28#64) 0x338) ?_
      rw [ptsToUninit_join2 (ab 0) (ab 0 + 8#64) 8 0xf18 rfl (by omega),
          ptsToUninit_join2 (ab 0) (ab 0 + 0xf20#64) 0xf20 8 rfl (by omega),
          ptsToUninit_join2 (ab 0) (ab 0 + 0xf28#64) 0xf28 0x338 rfl (by omega)]
      exact Entails.rfl
    apply elim_bupd_wpOps_load_frame (hUpd := hre_0_1260)
    · sep_perm
    -- Split `ab 0` (`0x1260`): `[0x190, 16, 8, 0x10b8]`
    have hd0 := ptsToUninit_split2 (ab 0) 0x190 0x10d0 (by omega)
    have hd1 := ptsToUninit_split2 (ab 0 + 0x190#64) 16 0x10c0 (by omega)
    have hd2 := ptsToUninit_split2 (ab 0 + 0x1a0#64) 8 0x10b8 (by omega)
    rw [show ab 0 + 0x190#64 + 16#64 = ab 0 + 0x1a0#64 by bv_omega] at hd1
    rw [show ab 0 + 0x1a0#64 + 8#64 = ab 0 + 0x1a8#64 by bv_omega] at hd2
    sep_rw [hd0, hd1, hd2]
    cases hdec : spqrDecodeState stateBs with
    | error err =>
      refine Entails.trans (by sep_perm : _ ⊢ PqRatchetStateResultOwn m.Block (ab 0 + 0x1260#64) .full (.error err) ∗ _) ?_
      dsimp only [PqRatchetStateResultOwn]; elim_ex tail320; elim_pure ⟨_, htail320⟩
      refine apply_lhs (by sep_perm) (spqrErrorOwn_to_chunks ((ab 0 + 0x1260#64) + 8#64) err) ?_
      elim_ex c0; elim_ex c1; elim_pure ⟨hc0, hc1⟩
      rw [show ab 0 + 0x1260#64 + 8#64 + 16#64 = ab 0 + 0x1278#64 by bv_omega,
          show ab 0 + 0x1260#64 + 8#64 = ab 0 + 0x1268#64 by bv_omega,
          show ab 0 + 0x1260#64 + 0x20#64 = ab 0 + 0x1280#64 by bv_omega]
      prog_steps 12
      refine wp_if_split (fun hbr => ?_) (fun _ => ?_)
      · exfalso; revert hbr; decide
      · conv_lhs => rw [v4_w128_rt hc0, v4_w64_rt hc1]
        -- Split `sretPtr` (`0x48`): `[8, 16, 8, 40]`
        have hsr0 := ptsToUninit_split2 sretPtr 8 0x40 (by omega)
        have hsr1 := ptsToUninit_split2 (sretPtr + 8#64) 16 0x30 (by omega)
        have hsr2 := ptsToUninit_split2 (sretPtr + 0x18#64) 8 40 (by omega)
        rw [show sretPtr + 8#64 + 16#64 = sretPtr + 0x18#64 by bv_omega] at hsr1
        rw [show sretPtr + 0x18#64 + 8#64 = sretPtr + 32#64 by bv_omega] at hsr2
        sep_rw [hsr0, hsr1, hsr2]
        prog_steps 2
        refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (sretPtr + 32#64) 40 ∗ _)
          (elim_uninit_wpOps_load fun r3 hr3 => ?_)
        prog_steps 14
        conv_lhs =>
          simp only [BitVec.add_assoc, BitVec.reduceAdd, v4_w128_rt hc0, v4_w64_rt hc1]
        conv_lhs =>
          simp only [Val.encodeLE, Val.as64]
        have hpack := pack_err_sendResultOwn m.Block sretPtr err c0 c1 r3 hsret_bnd hc0 hc1 hr3
        simp only [ptsToU64, vecNoneNicheWord] at hpack
        refine apply_lhs (by sep_perm) hpack ?_
        have hre_all : (ptsToUninit (ab 0) 0x190 ∗ ptsTo (ab 0 + 0x190#64) .full c0 ∗
            ptsTo (ab 0 + 0x1a0#64) .full c1 ∗ ptsToUninit (ab 0 + 0x1a8#64) 0x10b8 ∗
            ptsToU64 (ab 0 + 0x1260#64) .full nicheMinus2Word ∗
            ptsTo (ab 0 + 0x1268#64) .full c0 ∗ ptsTo (ab 0 + 0x1278#64) .full c1 ∗
            ptsTo (ab 0 + 0x1280#64) .full tail320 ∗ ptsToUninit (ab 0 + 0x13c0#64) 0xb60) ⊢
            |==> ptsToUninit (ab 0) 0x1f20 := by
          refine Entails.trans (bupd_pair (bupd_intro _) (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hc0)
            (bupd_pair (ptsTo_full_to_uninit_len _ _ 8 hc1) (bupd_pair (bupd_intro _)
              (bupd_pair (ptsToU64_to_uninit _ _) (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hc0)
                (bupd_pair (ptsTo_full_to_uninit_len _ _ 8 hc1) (bupd_pair (ptsTo_full_to_uninit_len _ _ 320 htail320)
                  (bupd_intro _))))))))) (bupd_mono ?_)
          refine Entails.trans (by sep_perm : _ ⊢
            (((((((ptsToUninit (ab 0) 0x190 ∗ ptsToUninit (ab 0 + 0x190#64) 16) ∗
              ptsToUninit (ab 0 + 0x1a0#64) 8) ∗ ptsToUninit (ab 0 + 0x1a8#64) 0x10b8) ∗
              ptsToUninit (ab 0 + 0x1260#64) 8) ∗ ptsToUninit (ab 0 + 0x1268#64) 16) ∗
              ptsToUninit (ab 0 + 0x1278#64) 8) ∗ ptsToUninit (ab 0 + 0x1280#64) 320) ∗
              ptsToUninit (ab 0 + 0x13c0#64) 0xb60) ?_
          rw [ptsToUninit_join2 (ab 0) (ab 0 + 0x190#64) 0x190 16 rfl (by omega),
              ptsToUninit_join2 (ab 0) (ab 0 + 0x1a0#64) 0x1a0 8 rfl (by omega),
              ptsToUninit_join2 (ab 0) (ab 0 + 0x1a8#64) 0x1a8 0x10b8 rfl (by omega),
              ptsToUninit_join2 (ab 0) (ab 0 + 0x1260#64) 0x1260 8 rfl (by omega),
              ptsToUninit_join2 (ab 0) (ab 0 + 0x1268#64) 0x1268 16 rfl (by omega),
              ptsToUninit_join2 (ab 0) (ab 0 + 0x1278#64) 0x1278 8 rfl (by omega),
              ptsToUninit_join2 (ab 0) (ab 0 + 0x1280#64) 0x1280 320 rfl (by omega),
              ptsToUninit_join2 (ab 0) (ab 0 + 0x13c0#64) 0x13c0 0xb60 rfl (by omega)]
          exact Entails.rfl
        refine apply_lhs (by sep_perm) hre_all ?_
        obtain ⟨hsend_res, htape_eq, hnext_eq⟩ := send_of_decodeState_error F K (tape := tape) hdec
        refine Entails.trans (Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit (ab 0) 0x1f20) ∗ _) (bupd_elim_l ?_)) hElim
        have hret' := h_early_ret pa1 sa1 (b6_switch_arms_nat_sub_add2_le_of_sub1 hpa1) (b6_switch_arms_nat_sub_add2_le_of_sub1 hsa1)
        rw [hsend_res, htape_eq, hnext_eq nextPtr] at hret'
        exact Entails.trans (by unfold SpqrByteVecOwn; sep_perm) hret'
    | ok stPb =>
      refine Entails.trans (by sep_perm : _ ⊢ PqRatchetStateResultOwn m.Block (ab 0 + 0x1260#64) .full (.ok stPb) ∗ _) ?_
      dsimp only [PqRatchetStateResultOwn, PqRatchetStatePBOwn]; elim_pure _
      refine apply_lhs (by sep_perm) (optVnOwn_to_split m.Block (ab 0 + 0x1260#64) stPb.versionNegotiation (by omega)) ?_
      elim_ex w0; elim_ex v0; elim_ex v1; elim_ex v2; elim_pure ⟨hw0_ne, hv0, hv1, hv2⟩
      have hrel320 := ((relocatable_ptsTo v2 hv2).seq
        ((relocatable_optChainPBOwn m.Block stPb.chain).seq (relocatable_optPqRatchetInnerPBOwn m.Block stPb.inner)))
        (ab 0 + 0x1280#64) hab_1280_320
      dsimp only at hrel320
      rw [show ab 0 + 0x1260#64 + 8#64 = ab 0 + 0x1268#64 by bv_omega,
          show ab 0 + 0x1260#64 + 24#64 = ab 0 + 0x1278#64 by bv_omega,
          show ab 0 + 0x1260#64 + 32#64 = ab 0 + 0x1280#64 by bv_omega,
          show ab 0 + 0x1260#64 + 0x30#64 = ab 0 + 0x1280#64 + BitVec.ofNat 64 16 by bv_omega,
          show ab 0 + 0x1260#64 + 0x80#64 = ab 0 + 0x1280#64 + BitVec.ofNat 64 16 + BitVec.ofNat 64 80 by bv_omega]
      refine apply_lhs (by sep_perm) hrel320 ?_
      elim_ex bs320; elim_ex H320; elim_pure ⟨hbs320, hrec320⟩
      prog_steps 12
      refine wp_if_split (fun _ => ?_) (fun hbr2 => ?_)
      · conv_lhs => rw [v4_w128_rt hv0, v4_w64_rt hv1]
        -- Split `ab 0` (`0x190`): `[0x30, 8, 16, 8, 0x140]`
        have hb2_0 := ptsToUninit_split2 (ab 0) 0x30 0x160 (by omega)
        have hb2_1 := ptsToUninit_split2 (ab 0 + 0x30#64) 8 0x158 (by omega)
        have hb2_2 := ptsToUninit_split2 (ab 0 + 0x38#64) 16 0x148 (by omega)
        have hb2_3 := ptsToUninit_split2 (ab 0 + 0x48#64) 8 0x140 (by omega)
        rw [show ab 0 + 0x30#64 + 8#64 = ab 0 + 0x38#64 by bv_omega] at hb2_1
        rw [show ab 0 + 0x38#64 + 16#64 = ab 0 + 0x48#64 by bv_omega] at hb2_2
        rw [show ab 0 + 0x48#64 + 8#64 = ab 0 + 0x50#64 by bv_omega] at hb2_3
        sep_rw [hb2_0, hb2_1, hb2_2, hb2_3]
        prog_steps 2
        apply call_gpr1 (xs := [ab 0 + 0x50#64, ab 0 + 0x1280#64, 0x140#64])
          (abi := memcpyUninitSpec .full bs320)
        · dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
          exact frame_pure_pre ⟨by simpa using hbs320, by bv_omega, by bv_omega⟩ (by sep_perm)
        · dsimp only [cliSpqrSendEnvCtx]
          exact ⟨.full, bs320, rfl⟩
        · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]; rfl
        · intro r0_mc; dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
          refine Entails.trans (by sep_perm : _ ⊢ ⌜r0_mc = ab 0 + 0x50#64⌝ ∗ _) ?_; elim_pure _
          refine apply_lhs (by sep_perm) (hrec320 (ab 0 + 0x50#64) hab_50_320) ?_
          rw [show ab 0 + 0x50#64 + BitVec.ofNat 64 16 = ab 0 + 0x60#64 by bv_omega,
              show ab 0 + 0x60#64 + BitVec.ofNat 64 80 = ab 0 + 0xb0#64 by bv_omega]
          -- Reclaim `0x1260..0x13c0` (`0x160`B) right on `B2`'s `[9] load.w64 (ab 0 + 0xb0)`!
          prog_steps 1
          have hre_1260 : (ptsToUninit (ab 0 + 0x1a8#64) 0x10b8 ∗
              ptsToU64 (ab 0 + 0x1260#64) .full w0 ∗
              ptsTo (ab 0 + 0x1268#64) .full v0 ∗ ptsTo (ab 0 + 0x1278#64) .full v1 ∗
              ptsTo (ab 0 + 0x1280#64) .full bs320 ∗ ptsToUninit (ab 0 + 0x13c0#64) 0xb60) ⊢
              |==> ptsToUninit (ab 0 + 0x1a8#64) 0x1d78 := by
            refine Entails.trans (bupd_pair (bupd_intro _) (bupd_pair (ptsToU64_to_uninit _ _)
              (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hv0) (bupd_pair (ptsTo_full_to_uninit_len _ _ 8 hv1)
                (bupd_pair (ptsTo_full_to_uninit_len _ _ 320 (by simpa using hbs320)) (bupd_intro _)))))) (bupd_mono ?_)
            refine Entails.trans (by sep_perm : _ ⊢
              ((((ptsToUninit (ab 0 + 0x1a8#64) 0x10b8 ∗ ptsToUninit (ab 0 + 0x1260#64) 8) ∗
                ptsToUninit (ab 0 + 0x1268#64) 16) ∗ ptsToUninit (ab 0 + 0x1278#64) 8) ∗
                ptsToUninit (ab 0 + 0x1280#64) 320) ∗ ptsToUninit (ab 0 + 0x13c0#64) 0xb60) ?_
            rw [ptsToUninit_join2 (ab 0 + 0x1a8#64) (ab 0 + 0x1260#64) 0x10b8 8 (by bv_omega) (by omega),
                ptsToUninit_join2 (ab 0 + 0x1a8#64) (ab 0 + 0x1268#64) 0x10c0 16 (by bv_omega) (by omega),
                ptsToUninit_join2 (ab 0 + 0x1a8#64) (ab 0 + 0x1278#64) 0x10d0 8 (by bv_omega) (by omega),
                ptsToUninit_join2 (ab 0 + 0x1a8#64) (ab 0 + 0x1280#64) 0x10d8 320 (by bv_omega) (by omega),
                ptsToUninit_join2 (ab 0 + 0x1a8#64) (ab 0 + 0x13c0#64) 0x1218 0xb60 (by bv_omega) (by omega)]
            exact Entails.rfl
          apply elim_bupd_wpOps_load_frame (hUpd := hre_1260)
          · sep_perm
          cases hinner : stPb.inner with
          | none =>
            refine Entails.trans (by sep_perm : _ ⊢ OptPqRatchetInnerPBOwn m.Block (ab 0 + 0xb0#64) .full none ∗ _) ?_
            dsimp only [OptPqRatchetInnerPBOwn]; elim_ex tail216; elim_pure ⟨_, htail216⟩
            prog_steps 6
            -- Reclaim `0x190..0x1a8` (`24`B) + `0xb0..0x190` (`0xe0`B) on `[15] store.w64 (ab 0 + 0x30)`!
            have hre_b0 : (ptsToU64 (ab 0 + 0xb0#64) .full nicheMinus3Word ∗
                ptsTo (ab 0 + 0xb0#64 + 8#64) .full tail216 ∗
                ptsTo (ab 0 + 0x190#64) .full v0 ∗ ptsTo (ab 0 + 0x1a0#64) .full v1 ∗
                ptsToUninit (ab 0 + 0x1a8#64) 0x1d78) ⊢ |==> ptsToUninit (ab 0 + 0xb0#64) (0x1f20 - 0xb0) := by
              refine Entails.trans (bupd_pair (ptsToU64_to_uninit _ _)
                (bupd_pair (ptsTo_full_to_uninit_len _ _ 216 htail216)
                  (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hv0)
                    (bupd_pair (ptsTo_full_to_uninit_len _ _ 8 hv1) (bupd_intro _))))) (bupd_mono ?_)
              refine Entails.trans (by sep_perm : _ ⊢
                (((ptsToUninit (ab 0 + 0xb0#64) 8 ∗ ptsToUninit (ab 0 + 0xb0#64 + 8#64) 216) ∗
                  ptsToUninit (ab 0 + 0x190#64) 16) ∗ ptsToUninit (ab 0 + 0x1a0#64) 8) ∗
                  ptsToUninit (ab 0 + 0x1a8#64) 0x1d78) ?_
              rw [ptsToUninit_join2 (ab 0 + 0xb0#64) (ab 0 + 0xb0#64 + 8#64) 8 216 rfl (by omega),
                  ptsToUninit_join2 (ab 0 + 0xb0#64) (ab 0 + 0x190#64) 224 16 (by bv_omega) (by omega),
                  ptsToUninit_join2 (ab 0 + 0xb0#64) (ab 0 + 0x1a0#64) 240 8 (by bv_omega) (by omega),
                  ptsToUninit_join2 (ab 0 + 0xb0#64) (ab 0 + 0x1a8#64) 248 0x1d78 (by bv_omega) (by omega)]
              exact Entails.rfl
            apply elim_bupd_wpOps_store_frame (hUpd := hre_b0)
            · sep_perm
            prog_steps 8
            refine wp_if_split (fun hbr3 => ?_) (fun _ => ?_)
            · exfalso; revert hbr3; decide
            · conv_lhs => rw [v4_w128_rt hv0, v4_w64_rt hv1]
              -- Split `sretPtr` (`0x48`): `[16, 16, 8, 16, 16]`
              have hsr0 := ptsToUninit_split2 sretPtr 16 0x38 (by omega)
              have hsr1 := ptsToUninit_split2 (sretPtr + 0x10#64) 16 0x28 (by omega)
              have hsr2 := ptsToUninit_split2 (sretPtr + 0x20#64) 8 0x20 (by omega)
              have hsr3 := ptsToUninit_split2 (sretPtr + 0x28#64) 16 16 (by omega)
              rw [show sretPtr + 0x10#64 + 16#64 = sretPtr + 0x20#64 by bv_omega] at hsr1
              rw [show sretPtr + 0x20#64 + 8#64 = sretPtr + 0x28#64 by bv_omega] at hsr2
              rw [show sretPtr + 0x28#64 + 16#64 = sretPtr + 0x38#64 by bv_omega] at hsr3
              sep_rw [hsr0, hsr1, hsr2, hsr3]
              refine Entails.trans (by sep_perm : _ ⊢ spqrSendPersExtra pl ∗ _) ?_
              unfold spqrSendPersExtra; elim_pure ⟨hscka_bd, hz32_bd, hjt_bd⟩
              have hpers_back :
                  (ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off30Atom.id) .discarded libsignal_cli_ratchet_cst16_off30Atom.bytes ∗
                   ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes ∗
                   ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id) .discarded libsignal_cli_ratchet_cst16_off20Atom.bytes ∗
                   ptsTo (pl.atomAddr sckaKeyInfoAtom.id) .discarded sckaKeyInfoAtom.bytes ∗
                   ptsTo (pl.atomAddr cst32_off0Atom.id) .discarded cst32_off0Atom.bytes ∗
                   ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64) ⊢ spqrSendPersExtra pl :=
                pure_sepConj_intro_left ⟨hscka_bd, hz32_bd, hjt_bd⟩ Entails.rfl
              prog_steps 2
              have hsym2 : arm64V4Arch.symAddr (cliSpqrSendEnvCtx pl m F K B abortPre callocStack useMlKem) 2 =
                  pl.atomAddr libsignal_cli_ratchet_cst16_off30Atom.id := cliSpqrSendSymAddr_2 pl
              conv_rhs => simp only [hsym2, page_split_recombine]
              refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (sretPtr + 0x38#64) 16 ∗ _)
                (elim_uninit_wpOps_load fun q4b hq4b => ?_)
              prog_steps 12
              have hcst_eq : Val.encodeLE .w128 (Val.decodeLE .w128 (List.take ProofLib.V4.MemW.w128.bytes
                  (List.drop 0 libsignal_cli_ratchet_cst16_off30Atom.bytes))) =
                  leBytes64 0#64 ++ leBytes64 vecNoneNicheWord := by decide
              conv_lhs => simp only [hcst_eq, Val.encodeLE, Val.as128, Val.as64]
              refine apply_lhs (by sep_perm) (pack_empty_sendResultOwn m.Block sretPtr q4b hsret_bnd hq4b) ?_
              refine apply_lhs (by sep_perm) hpers_back ?_
              obtain ⟨hsend_res, htape_eq, hnext_eq⟩ := send_of_inner_none F K (tape := tape) hdec hinner
              have hret' := h_early_ret pa1 sa1 (b6_switch_arms_nat_sub_add2_le_of_sub1 hpa1) (b6_switch_arms_nat_sub_add2_le_of_sub1 hsa1)
              rw [hsend_res, htape_eq, hnext_eq nextPtr] at hret'
              refine wp_if_split (fun hge => ?_) (fun hlt => ?_)
              · have hslt_f : w0.slt 1#64 = false := by simp [BitVec.sle, BitVec.slt] at hge ⊢; omega
                refine Entails.trans (by sep_perm)
                  (b14_drop_vn_to_b101 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
                    stPb.versionNegotiation stPb.chain w0 v0 v1 v2 pa1 sa1 hv0 hv1 hv2 hslt_f hab_bnd _
                    (Entails.trans (by unfold SpqrByteVecOwn; sep_perm) hret') hElim)
              · have hslt_t : w0.slt 1#64 = true := by simp [BitVec.sle, BitVec.slt] at hlt ⊢; omega
                prog_steps 2
                refine Entails.trans (by sep_perm)
                  (b101_drop_vn_slt_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
                    stPb.versionNegotiation stPb.chain w0 v0 v1 v2 pa1 sa1 hv0 hv1 hv2 hslt_t _
                    (Entails.trans (by unfold SpqrByteVecOwn; sep_perm) hret') hElim)
          | some innerPb =>
            cases innerPb with
            | v1 v1Pb =>
              refine Entails.trans (by sep_perm : _ ⊢ OptPqRatchetInnerPBOwn m.Block (ab 0 + 0xb0#64) .full (some (.v1 v1Pb)) ∗ _) ?_
              dsimp only [OptPqRatchetInnerPBOwn]
              refine apply_lhs (by sep_perm) (v1StatePBOwn_peek_head m.Block (ab 0 + 0xb0#64) v1Pb) ?_
              elim_ex wInner; elim_ex Rv1; elim_pure ⟨hwInner_ne, hrec_v1⟩
              prog_steps 6
              -- Reclaim `0x190..0x1a8` (`24`B) into `0x190..0x1f20` (`0x1d90`B) on `[15] store.w64 (ab 0 + 0x30)`!
              have hre_190 : (ptsTo (ab 0 + 0x190#64) .full v0 ∗ ptsTo (ab 0 + 0x1a0#64) .full v1 ∗
                  ptsToUninit (ab 0 + 0x1a8#64) 0x1d78) ⊢ |==> ptsToUninit (ab 0 + 0x190#64) 0x1d90 := by
                refine Entails.trans (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hv0)
                  (bupd_pair (ptsTo_full_to_uninit_len _ _ 8 hv1) (bupd_intro _))) (bupd_mono ?_)
                refine Entails.trans (by sep_perm : _ ⊢
                  (ptsToUninit (ab 0 + 0x190#64) 16 ∗ ptsToUninit (ab 0 + 0x1a0#64) 8) ∗
                    ptsToUninit (ab 0 + 0x1a8#64) 0x1d78) ?_
                rw [ptsToUninit_join2 (ab 0 + 0x190#64) (ab 0 + 0x1a0#64) 16 8 (by bv_omega) (by omega),
                    ptsToUninit_join2 (ab 0 + 0x190#64) (ab 0 + 0x1a8#64) 24 0x1d78 (by bv_omega) (by omega)]
                exact Entails.rfl
              apply elim_bupd_wpOps_store_frame (hUpd := hre_190)
              · sep_perm
              prog_steps 8
              refine wp_if_split (fun _ => ?_) (fun hbr3 => ?_)
              · conv_lhs => rw [v4_w128_rt hv0, v4_w64_rt hv1]
                refine apply_lhs (by sep_perm) hrec_v1 ?_
                -- Split `ab 0 + 0x190` (`0x1d90`): `[0x7a0, 16, 8, 0x918, 0x3a0, 0x920]`
                have hf0 := ptsToUninit_split2 (ab 0 + 0x190#64) 0x7a0 0x15f0 (by omega)
                have hf1 := ptsToUninit_split2 (ab 0 + 0x930#64) 16 0x15e0 (by omega)
                have hf2 := ptsToUninit_split2 (ab 0 + 0x940#64) 8 0x15d8 (by omega)
                have hf3 := ptsToUninit_split2 (ab 0 + 0x948#64) 0x918 0xcc0 (by omega)
                have hf4 := ptsToUninit_split2 (ab 0 + 0x1260#64) 0x3a0 0x920 (by omega)
                rw [show ab 0 + 0x190#64 + 0x7a0#64 = ab 0 + 0x930#64 by bv_omega] at hf0
                rw [show ab 0 + 0x930#64 + 16#64 = ab 0 + 0x940#64 by bv_omega] at hf1
                rw [show ab 0 + 0x940#64 + 8#64 = ab 0 + 0x948#64 by bv_omega] at hf2
                rw [show ab 0 + 0x948#64 + 0x918#64 = ab 0 + 0x1260#64 by bv_omega] at hf3
                rw [show ab 0 + 0x1260#64 + 0x3a0#64 = ab 0 + 0x1600#64 by bv_omega] at hf4
                sep_rw [hf0, hf1, hf2, hf3, hf4]
                prog_steps 2
                apply call_sret (xs := [ab 0 + 0xb0#64]) (x8 := ab 0 + 0x1260#64)
                  (abi := statesFromPbSpec F m.Heap m.Block (ab 0 + 0xb0#64) (ab 0 + 0x1260#64)
                    v1Pb pa1 sa1 B.statesFromPbPhys B.statesFromPbSlots B.statesFromPbStack)
                · dsimp only [statesFromPbSpec, regsOfGpr, listAt]
                  exact frame_pure_pre ⟨rfl, rfl, hab_b0_e0, hab_b0_al, hab_1260_3a0, hab_1260_al,
                    b6_switch_arms_nat_le_of_add3_sub1 hpa_dec hpa1,
                    b6_switch_arms_nat_le_of_add3_sub1 hsa_dec hsa1⟩ (by sep_perm)
                · dsimp only [cliSpqrSendEnvCtx]
                  exact ⟨ab 0 + 0xb0#64, ab 0 + 0x1260#64, v1Pb, pa1, sa1,
                    topStateTight_v1Pb_exists_tight htight hdec hinner, rfl⟩
                · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]; rfl
                · dsimp only [statesFromPbSpec]
                  elim_ex pa2; elim_ex sa2; elim_pure ⟨hpa2, hsa2⟩
                  have hj_b0_880 := ptsToUninit_join2 (ab 0 + 0xb0#64) (ab 0 + 0x190#64) 0xe0 0x7a0 (by bv_omega) (by omega)
                  refine apply_lhs (by sep_perm) (Entails.of_eq hj_b0_880) ?_
                  cases hfpb : States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb with
                  | error sErr =>
                    cases sErr with
                    | panic p => exact False.elim (h_from_pb_panic stPb v1Pb p hdec hinner hfpb)
                    | err err =>
                      rw [← sepConj_assoc, AtomSep.sepConj_comm (ptsToUninit (ab 0 + 0xb0#64) (0xe0 + 0x7a0)), sepConj_assoc]
                      dsimp only [StatesResultOwn]; elim_ex tail896; elim_pure ⟨_, htail896⟩
                      refine apply_lhs (by sep_perm) (spqrErrorOwn_to_chunks ((ab 0 + 0x1260#64) + 8#64) err) ?_
                      elim_ex c0; elim_ex c1; elim_pure ⟨hc0, hc1⟩
                      rw [show ab 0 + 0x1260#64 + 8#64 + 16#64 = ab 0 + 0x1278#64 by bv_omega,
                          show ab 0 + 0x1260#64 + 8#64 = ab 0 + 0x1268#64 by bv_omega,
                          show ab 0 + 0x1260#64 + 0x20#64 = ab 0 + 0x1280#64 by bv_omega]
                      prog_steps 12
                      refine wp_if_split (fun _ => ?_) (fun hbr4 => ?_)
                      · conv_lhs => rw [v4_w128_rt hc0, v4_w64_rt hc1]
                        have hsr0 := ptsToUninit_split2 sretPtr 8 0x40 (by omega)
                        have hsr1 := ptsToUninit_split2 (sretPtr + 8#64) 16 0x30 (by omega)
                        have hsr2 := ptsToUninit_split2 (sretPtr + 0x18#64) 8 40 (by omega)
                        rw [show sretPtr + 8#64 + 16#64 = sretPtr + 0x18#64 by bv_omega] at hsr1
                        rw [show sretPtr + 0x18#64 + 8#64 = sretPtr + 32#64 by bv_omega] at hsr2
                        sep_rw [hsr0, hsr1, hsr2]
                        prog_steps 2
                        refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (sretPtr + 32#64) 40 ∗ _)
                          (elim_uninit_wpOps_load fun r3 hr3 => ?_)
                        -- Reclaim `0xb0..0x1f20` (`0x1e70`B) right on `B13`'s `[5] store.w64 sretPtr`!
                        prog_steps 4
                        have hre_e70 : (ptsToUninit (ab 0 + 0xb0#64) 0x880 ∗
                            ptsTo (ab 0 + 0x930#64) .full c0 ∗ ptsTo (ab 0 + 0x940#64) .full c1 ∗
                            ptsToUninit (ab 0 + 0x948#64) 0x918 ∗
                            ptsToU64 (ab 0 + 0x1260#64) .full vecNoneNicheWord ∗
                            ptsTo (ab 0 + 0x1268#64) .full c0 ∗ ptsTo (ab 0 + 0x1278#64) .full c1 ∗
                            ptsTo (ab 0 + 0x1280#64) .full tail896 ∗ ptsToUninit (ab 0 + 0x1600#64) 0x920) ⊢
                            |==> ptsToUninit (ab 0 + 0xb0#64) (0x1f20 - 0xb0) := by
                          refine Entails.trans (bupd_pair (bupd_intro _) (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hc0)
                            (bupd_pair (ptsTo_full_to_uninit_len _ _ 8 hc1) (bupd_pair (bupd_intro _)
                              (bupd_pair (ptsToU64_to_uninit _ _) (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hc0)
                                (bupd_pair (ptsTo_full_to_uninit_len _ _ 8 hc1) (bupd_pair (ptsTo_full_to_uninit_len _ _ 896 htail896)
                                  (bupd_intro _))))))))) (bupd_mono ?_)
                          refine Entails.trans (by sep_perm : _ ⊢
                            (((((((ptsToUninit (ab 0 + 0xb0#64) 0x880 ∗ ptsToUninit (ab 0 + 0x930#64) 16) ∗
                              ptsToUninit (ab 0 + 0x940#64) 8) ∗ ptsToUninit (ab 0 + 0x948#64) 0x918) ∗
                              ptsToUninit (ab 0 + 0x1260#64) 8) ∗ ptsToUninit (ab 0 + 0x1268#64) 16) ∗
                              ptsToUninit (ab 0 + 0x1278#64) 8) ∗ ptsToUninit (ab 0 + 0x1280#64) 896) ∗
                              ptsToUninit (ab 0 + 0x1600#64) 0x920) ?_
                          rw [ptsToUninit_join2 (ab 0 + 0xb0#64) (ab 0 + 0x930#64) 0x880 16 (by bv_omega) (by omega),
                              ptsToUninit_join2 (ab 0 + 0xb0#64) (ab 0 + 0x940#64) 0x890 8 (by bv_omega) (by omega),
                              ptsToUninit_join2 (ab 0 + 0xb0#64) (ab 0 + 0x948#64) 0x898 0x918 (by bv_omega) (by omega),
                              ptsToUninit_join2 (ab 0 + 0xb0#64) (ab 0 + 0x1260#64) 0x11b0 8 (by bv_omega) (by omega),
                              ptsToUninit_join2 (ab 0 + 0xb0#64) (ab 0 + 0x1268#64) 0x11b8 16 (by bv_omega) (by omega),
                              ptsToUninit_join2 (ab 0 + 0xb0#64) (ab 0 + 0x1278#64) 0x11c8 8 (by bv_omega) (by omega),
                              ptsToUninit_join2 (ab 0 + 0xb0#64) (ab 0 + 0x1280#64) 0x11d0 896 (by bv_omega) (by omega),
                              ptsToUninit_join2 (ab 0 + 0xb0#64) (ab 0 + 0x1600#64) 0x1550 0x920 (by bv_omega) (by omega)]
                          exact Entails.rfl
                        apply elim_bupd_wpOps_store_frame (hUpd := hre_e70)
                        · sep_perm
                        prog_steps 10
                        conv_lhs =>
                          simp only [BitVec.add_assoc, BitVec.reduceAdd, v4_w128_rt hc0, v4_w64_rt hc1]
                        conv_lhs =>
                          simp only [Val.encodeLE, Val.as64]
                        have hpack := pack_err_sendResultOwn m.Block sretPtr err c0 c1 r3 hsret_bnd hc0 hc1 hr3
                        simp only [ptsToU64, vecNoneNicheWord] at hpack
                        refine apply_lhs (by sep_perm) hpack ?_
                        obtain ⟨hsend_res, htape_eq, hnext_eq⟩ := send_of_statesFromPb_err F K (tape := tape) hdec hinner hfpb
                        have hret' := h_early_ret pa2 sa2
                          (b6_switch_arms_nat_sub_add2_le_of_sub_sub hpa1 hpa2)
                          (b6_switch_arms_nat_sub_add2_le_of_sub_sub hsa1 hsa2)
                        rw [hsend_res, htape_eq, hnext_eq nextPtr] at hret'
                        refine wp_if_split (fun hslt_t => ?_) (fun hslt_f => ?_)
                        · refine Entails.trans (by sep_perm)
                            (b101_drop_vn_slt_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
                              stPb.versionNegotiation stPb.chain w0 v0 v1 v2 pa2 sa2 hv0 hv1 hv2 hslt_t _
                              (Entails.trans (by unfold SpqrByteVecOwn; sep_perm) hret') hElim)
                        · refine Entails.trans (by sep_perm)
                            (b14_drop_vn_to_b101 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
                              stPb.versionNegotiation stPb.chain w0 v0 v1 v2 pa2 sa2 hv0 hv1 hv2 hslt_f hab_bnd _
                              (Entails.trans (by unfold SpqrByteVecOwn; sep_perm) hret') hElim)
                      · exfalso; revert hbr4; decide
                  | ok st0 =>
                    rw [← sepConj_assoc, AtomSep.sepConj_comm (ptsToUninit (ab 0 + 0xb0#64) (0xe0 + 0x7a0)), sepConj_assoc]
                    dsimp only [StatesResultOwn]
                    have hpack_vn := optVnOwn_of_split m.Block (ab 0 + 0x30#64) stPb.versionNegotiation
                      w0 v0 v1 v2 (by bv_omega) hv0 hv1 hv2
                    rw [show ab 0 + 0x30#64 + 8#64 = ab 0 + 0x38#64 by bv_omega,
                        show ab 0 + 0x30#64 + 24#64 = ab 0 + 0x48#64 by bv_omega,
                        show ab 0 + 0x30#64 + 32#64 = ab 0 + 0x50#64 by bv_omega] at hpack_vn
                    conv_lhs => simp only [Val.encodeLE, Val.as64]
                    refine apply_lhs (by dsimp only [ptsToU64]; sep_perm) hpack_vn ?_
                    refine apply_lhs (by sep_perm)
                      (Entails.trans ((statesOwn_iff_tag_and_body m.Block (ab 0 + 0x1260#64) .full st0 hab_1260_3a0).1)
                        (sepConj_mono_right _ (relocatable_statesBodyOwn m.Block st0 ((ab 0 + 0x1260#64) + 8#64) (by bv_omega)))) ?_
                    rw [AtomSep.sepConj_comm (ptsToU64 (ab 0 + 0x1260#64) .full (statesTagWord st0)), sepConj_assoc]
                    elim_ex bs920; elim_ex H920; elim_pure ⟨hbs920, hrec920⟩
                    have hsp_920 : ptsTo (ab 0 + 0x1260#64 + 8#64) .full bs920 =
                        (ptsTo (ab 0 + 0x1268#64) .full (bs920.take 16) ∗
                         ptsTo (ab 0 + 0x1278#64) .full ((bs920.drop 16).take 8) ∗
                         ptsTo (ab 0 + 0x1280#64) .full ((bs920.drop 16).drop 8)) := by
                      rw [show ab 0 + 0x1260#64 + 8#64 = ab 0 + 0x1268#64 by bv_omega,
                          ptsTo_split2 (ab 0 + 0x1268#64) bs920 16 904 hbs920 (by bv_omega),
                          show ab 0 + 0x1268#64 + BitVec.ofNat 64 16 = ab 0 + 0x1278#64 by bv_omega,
                          ptsTo_split2 (ab 0 + 0x1278#64) (bs920.drop 16) 8 896 (by simp [hbs920]) (by bv_omega),
                          show ab 0 + 0x1278#64 + BitVec.ofNat 64 8 = ab 0 + 0x1280#64 by bv_omega]
                    sep_rw [hsp_920]
                    have hlen16 : (bs920.take 16).length = 16 := by simp [hbs920]
                    have hlen8 : ((bs920.drop 16).take 8).length = 8 := by simp [hbs920]
                    -- Step `B5` `[9..20]` + pure allocaAddr up to `[21] store.w64 (ab 0 + 0x940)`, then reclaim `0x1260..0x1280` (32B)!
                    prog_steps 9
                    have hre_1260_32 : (ptsToU64 (ab 0 + 0x1260#64) .full (statesTagWord st0) ∗
                        ptsTo (ab 0 + 0x1268#64) .full (bs920.take 16) ∗
                        ptsTo (ab 0 + 0x1278#64) .full ((bs920.drop 16).take 8)) ⊢
                        |==> ptsToUninit (ab 0 + 0x1260#64) 0x20 := by
                      refine Entails.trans (bupd_pair (ptsToU64_to_uninit _ _)
                        (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hlen16) (ptsTo_full_to_uninit_len _ _ 8 hlen8))) (bupd_mono ?_)
                      rw [← sepConj_assoc,
                          ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1268#64) 8 16 (by bv_omega) (by omega),
                          ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1278#64) 24 8 (by bv_omega) (by omega)]
                      exact Entails.rfl
                    apply elim_bupd_wpOps_store_frame (hUpd := hre_1260_32)
                    · sep_perm
                    prog_steps 5
                    refine wp_if_split (fun hbr4 => ?_) (fun _ => ?_)
                    · exfalso
                      have hsum : statesTagWord st0 + 1#64 ≠ 0#64 := by
                        intro h; apply statesTagWord_ne_minus1 st0; unfold vecNoneNicheWord; bv_omega
                      exact hsum (beq_iff_eq.mp hbr4)
                    · conv_lhs => rw [v4_w128_rt hlen16, v4_w64_rt hlen8]
                      have hbok0 : BOkTight st0 := topStateTight_st0_tight htight hdec hinner hfpb
                      obtain ⟨sOut, tape', hst, hsend_eq⟩ := h_states_send_ok stPb v1Pb st0 hdec hinner hfpb
                      have hbok_out : BOkTight sOut.state := bokTight_after_statesSend hbok0 hst
                      have hml0 : useMlKem = true ∨ (∀ s, st0 ≠ .keysUnsampled s) ∧ (∀ s, st0 ≠ .headerReceived s) :=
                        hmlkem.elim Or.inl (fun hno => Or.inr (hno stPb v1Pb st0 hdec hinner hfpb))
                      refine Entails.trans (by sep_perm)
                        (b6_dispatch_to_b51 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
                          dqTape sretPtr nextPtr w0 stateBs tape stPb v1Pb st0 sOut tape' bs920 H920 pa2 sa2
                          hab hbs920 hrec920 hdec hinner hfpb hbok0 hterm hst
                          (b6_switch_arms_nat_le_of_add3_sub2 hpa_dec hpa1 hpa2)
                          (b6_switch_arms_nat_le_of_add3_sub2 hsa_dec hsa1 hsa2) hml0 _
                          fun pa3 sa3 msgTag esCap x27 consumed hpa3 hsa3 hcons htape'_eq => ?_)
                      exact Entails.trans (bupd_mono (by sep_perm))
                        (hk_b51 stPb v1Pb st0 sOut tape' pa3 sa3 msgTag esCap x27 consumed
                          hdec hinner hfpb hst hsend_eq hbok_out
                          (b6_switch_arms_nat_sub_add3_le_of_chain hpa1 hpa2 hpa3)
                          (b6_switch_arms_nat_sub_add3_le_of_chain hsa1 hsa2 hsa3) hcons htape'_eq)
              · exfalso
                have hsum : wInner + 3#64 ≠ 0#64 := by intro h; apply hwInner_ne; unfold nicheMinus3Word; bv_omega
                exact hsum (bne_eq_false_iff_eq.mp hbr3)
      · exfalso
        have hsum : w0 + 2#64 ≠ 0#64 := by intro h; apply hw0_ne; unfold nicheMinus2Word; bv_omega
        exact hsum (bne_eq_false_iff_eq.mp hbr2)

/-! ## 5. Headline V5 VDec `AbiCallOk` & Panic Theorems -/

private theorem spqrSend_calleeStack_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {B : CliSpqrSendBudgets} {callocStack hookStack calleeStack : Nat}
    (h : Nat.max B.decodeStateStack (Nat.max B.statesFromPbStack (Nat.max (64 + B.nextChunkStack)
      (Nat.max (keysUnsampledArmStack m B) (Nat.max (headerReceivedArmStack m B callocStack)
        (Nat.max (272 + hookStack) (Nat.max (sendChainCalleeStack m B) (Nat.max m.mallocStackNeed 176))))))) ≤ calleeStack) :
    B.decodeStateStack ≤ calleeStack ∧ B.statesFromPbStack ≤ calleeStack ∧ 64 + B.nextChunkStack ≤ calleeStack ∧
    keysUnsampledArmStack m B ≤ calleeStack ∧ headerReceivedArmStack m B callocStack ≤ calleeStack ∧
    sendChainCalleeStack m B ≤ calleeStack ∧ m.mallocStackNeed ≤ calleeStack ∧ 176 ≤ calleeStack := by
  simp only [Nat.max_le] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

private theorem spqrSend_readCallConvArgs (rb : MachineRegs) :
    ProofLib.Arm64.V4.readCallConvArgs cliSpqrSendCoins_cc rb = [.int .w64 rb.x0, .int .w64 rb.x1] := by
  rfl

private theorem spqr_send_coins_lift_abi {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (B : CliSpqrSendBudgets) {smBuild : SignalMessageBuilder} {allowOtr : Prop} {mkgGen : MkgGenerator}
    {allowMlKem : Prop} (callocStack hookStack calleeStack : Nat) (abortPre : SepProp)
    (useMlKem : Bool) (hml : useMlKem = true → allowMlKem)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild allowOtr mkgGen allowMlKem)
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre allowOtr allowMlKem)
    (hcs : Nat.max B.decodeStateStack (Nat.max B.statesFromPbStack (Nat.max (64 + B.nextChunkStack)
      (Nat.max (keysUnsampledArmStack m B) (Nat.max (headerReceivedArmStack m B callocStack)
        (Nat.max (272 + hookStack) (Nat.max (sendChainCalleeStack m B) (Nat.max m.mallocStackNeed 176))))))) ≤ calleeStack)
    (spec : AbiSpec) (hstack : spec.stackNeed = 0x1f80 + calleeStack)
    (preFn postFn : BitVec 64 → BitVec 64 → SepProp)
    (hPre : ∀ rb : MachineRegs, spec.pre rb ⊢ preFn rb.x0 rb.x1)
    (hPost : ∀ rb rb' : MachineRegs, postFn rb.x0 rb.x1 ⊢ spec.post rb rb')
    (hbody : ∀ (ab : AllocaId → BitVec 64) (v0 v1 : BitVec 64),
      SpqrSendAbOk ab →
      (preFn v0 v1 ∗ spqrSendPersExtra pl ∗ ptsToUninit (ab 0) 0x1f20) ⊢
        wpBlockTerm arm64V4Arch .erased
          (cliSpqrSendEnvCtx pl m F K B abortPre callocStack useMlKem)
          { tlsBase := 0#64 } cliSpqrSendCoins_l2 ab
          (fun _ => |==> (allocaRes cliSpqrSendCoins_l2.allocas ab ∗ (spqrSendPersExtra pl ∗ postFn v0 v1)))
          (fun _ => |==> (allocaRes cliSpqrSendCoins_l2.allocas ab ∗ (spqrSendPersExtra pl ∗ postFn v0 v1)))
          (fun out _ => onExit out) 0 [.int .w64 v0, .int .w64 v1]) :
    AbiCallOk onExit (pl.atomAddr spqrSendCoinsAtom.id) ctx spec := by
  obtain ⟨hs_dec, hs_fpb, hs_nc, hs_ku, hs_hr, hs_ch, hs_mal, hs_176⟩ := spqrSend_calleeStack_bounds hcs
  have hLower := cliSpqrSendEnvCtx_lowerSound m F K B callocStack hookStack calleeStack abortPre useMlKem
    hpl hctx hrt_ctx hm_ctx deps pdeps hml hs_dec hs_fpb hs_nc hs_ku hs_hr hs_ch hs_mal hs_176
  refine AbiCallOk.mono_ctx
    (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ (ctx_entails_spqrSendPersExtra hpl hctx deps pdeps)))
    (AbiCallOk.absorb_pers_ctx ?_)
  let v4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args => match args with
        | [.int .w64 v0, .int .w64 v1] => spqrSendPersExtra pl ∗ preFn v0 v1
        | _ => ⌜False⌝
      post := fun args _ => match args with
        | [.int .w64 v0, .int .w64 v1] => spqrSendPersExtra pl ∗ postFn v0 v1
        | _ => ⌜False⌝ }
  refine abiCallOk_of_abiLowerSoundTermNoTpidrWith_conseq (v4Spec := v4Spec) ?_ ?_ ?_ hLower ?_
  · dsimp only [AbiSpec.withPersCtx]
    rw [hstack]; change 0x1f80 + calleeStack ≤ 0x1f80 + calleeStack; exact Nat.le_refl _
  · intro rb; rw [spqrSend_readCallConvArgs]
    dsimp only [v4Spec, AbiSpec.withPersCtx]
    exact sepConj_mono_right _ (hPre rb)
  · intro rb rb'; rw [spqrSend_readCallConvArgs]
    dsimp only [v4Spec, AbiSpec.withPersCtx]
    exact Entails.trans (AtomSep.sepConj_elim_right _ _) (hPost rb rb')
  · intro args ab hLay
    cases args with
    | nil =>
      dsimp only [v4Spec]; exact pure_sepConj_elim_left False.elim
    | cons a0 rest0 =>
      cases a0 with
      | v128 _ => dsimp only [v4Spec]; exact pure_sepConj_elim_left False.elim
      | bool _ => dsimp only [v4Spec]; exact pure_sepConj_elim_left False.elim
      | int w0 v0 =>
        cases w0 with
        | w8 | w16 | w32 => dsimp only [v4Spec]; exact pure_sepConj_elim_left False.elim
        | w64 =>
          cases rest0 with
          | nil => dsimp only [v4Spec]; exact pure_sepConj_elim_left False.elim
          | cons a1 rest1 =>
            cases a1 with
            | v128 _ => dsimp only [v4Spec]; exact pure_sepConj_elim_left False.elim
            | bool _ => dsimp only [v4Spec]; exact pure_sepConj_elim_left False.elim
            | int w1 v1 =>
              cases w1 with
              | w8 | w16 | w32 => dsimp only [v4Spec]; exact pure_sepConj_elim_left False.elim
              | w64 =>
                cases rest1 with
                | cons _ _ => dsimp only [v4Spec]; exact pure_sepConj_elim_left False.elim
                | nil =>
                  dsimp only [v4Spec, wpFnTerm]
                  conv_lhs => rw [allocaRes_spqrSend_eq]
                  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 0x1f20 ≤ 2 ^ 64⌝ ∗ _) ?_
                  elim_pure hab_bnd
                  have hab : SpqrSendAbOk ab := ⟨ab_mod16_of_layout hLay, hab_bnd⟩
                  exact Entails.trans (by sep_perm) (hbody ab v0 v1 hab)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000 in
private theorem spqr_send_coins_vdec_ok_for {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (B : CliSpqrSendBudgets) {smBuild : SignalMessageBuilder} {allowOtr : Prop} {mkgGen : MkgGenerator}
    {allowMlKem : Prop} (decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack : Nat)
    (abortPre : SepProp) (useMlKem : Bool) (hml : useMlKem = true → allowMlKem)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild allowOtr mkgGen allowMlKem)
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre allowOtr allowMlKem)
    (hdec_p : ∀ n, n ≤ 300000 → B.decodeStatePhys n ≤ decodeMaxPhys) (hdec_s : ∀ n, n ≤ 300000 → B.decodeStateSlots n ≤ decodeMaxSlots)
    (hadd_p : ∀ n, n ≤ 300000 → B.chainAddEpochPhys n ≤ addEpochMaxPhys) (hadd_s : ∀ n, n ≤ 300000 → B.chainAddEpochSlots n ≤ addEpochMaxSlots)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac) (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail : Nat) :
    let chainMaxP := B.chainFromVnPhys + addEpochMaxPhys + B.chainSendKeyPhys +
      spqrChainIntoPbMaxPhys + B.msgSerializePhys + B.statesIntoPbPhys + spqrEncodeMaxPhysNeed
    let chainMaxS := B.chainFromVnSlots + addEpochMaxSlots + B.chainSendKeySlots +
      32 + B.msgSerializeSlots + B.statesIntoPbSlots + spqrEncodeMaxSlotsNeed
    let physNeed := decodeMaxPhys + B.statesFromPbPhys +
      Nat.max (keysUnsampledArmPhys B) (headerReceivedArmPhys B) + chainMaxP
    let slotsNeed := decodeMaxSlots + B.statesFromPbSlots +
      Nat.max (keysUnsampledArmSlots B) (headerReceivedArmSlots B) + chainMaxS
    let calleeStack := Nat.max B.decodeStateStack (Nat.max B.statesFromPbStack
      (Nat.max (64 + B.nextChunkStack) (Nat.max (keysUnsampledArmStack m B)
        (Nat.max (headerReceivedArmStack m B callocStack)
          (Nat.max (272 + hookStack) (Nat.max (sendChainCalleeStack m B)
            (Nat.max m.mallocStackNeed 176)))))))
    AbiCallOk onExit (pl.atomAddr spqrSendCoinsAtom.id) ctx
      (spqrSendCoinsSpec pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed (0x1f80 + calleeStack) (useMlKem = true)) := by
  intro chainMaxP chainMaxS physNeed slotsNeed calleeStack
  let preFn : BitVec 64 → BitVec 64 → SepProp := fun v0 v1 =>
    ⌜v0 = sretPtr ∧ v1 = stateHdrPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x48 ≤ 2 ^ 64 ∧
      stateHdrPtr.toNat % 8 = 0 ∧ stateHdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
      stateBs.length ≤ 300000 ∧ TopStateTight F K stateBs ∧
      SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape) ∧
      sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) = false ∧
      SpqrSendMlKemOk F (useMlKem = true) stateBs ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x48 ∗ RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
    CoinsState pl dqTape nextPtr tape ∗ SpqrOnceStorageInv pl ∗ m.Heap physAvail slotsAvail
  let postFn : BitVec 64 → BitVec 64 → SepProp := fun _ _ =>
    ∃ₛ pa' : Nat, ∃ₛ sa' : Nat,
      ⌜physAvail - physNeed ≤ pa' ∧ slotsAvail - slotsNeed ≤ sa'⌝ ∗
      SendResultOwn m.Block sretPtr .full (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 ∗
      RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
      CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape) (spqrSendTapeAfter F K stateBs tape) ∗
      SpqrOnceStorageInv pl ∗ m.Heap pa' sa'
  refine spqr_send_coins_lift_abi m F K B callocStack hookStack calleeStack abortPre useMlKem hml
    hpl hctx hrt_ctx hm_ctx deps pdeps (Nat.le_refl _) _ rfl preFn postFn
    (fun rb => by dsimp only [spqrSendCoinsSpec, preFn]; exact Entails.rfl)
    (fun rb rb' => by dsimp only [spqrSendCoinsSpec, postFn]; exact Entails.rfl)
    fun ab v0 v1 hab => ?_
  dsimp only [preFn, postFn]
  rw [sepConj_assoc]
  elim_pure ⟨hv0, hv1, hsret_al, hsret_bnd, hhdr_al, hhdr_bnd, hlen, htight, hterm, hnp_b, hmlkem, hpa, hsa⟩
  subst v0; subst v1
  have hdp := hdec_p stateBs.length hlen; have hds := hdec_s stateBs.length hlen
  have hElim : (|==> |==> (allocaRes cliSpqrSendCoins_l2.allocas ab ∗
      (spqrSendPersExtra pl ∗
        ∃ₛ pa' : Nat, ∃ₛ sa' : Nat,
          ⌜physAvail - physNeed ≤ pa' ∧ slotsAvail - slotsNeed ≤ sa'⌝ ∗
          SendResultOwn m.Block sretPtr .full (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 ∗
          RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
          CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape) (spqrSendTapeAfter F K stateBs tape) ∗
          SpqrOnceStorageInv pl ∗ m.Heap pa' sa'))) ⊢
      |==> (allocaRes cliSpqrSendCoins_l2.allocas ab ∗
        (spqrSendPersExtra pl ∗
          ∃ₛ pa' : Nat, ∃ₛ sa' : Nat,
            ⌜physAvail - physNeed ≤ pa' ∧ slotsAvail - slotsNeed ≤ sa'⌝ ∗
            SendResultOwn m.Block sretPtr .full (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 ∗
            RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
            CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape) (spqrSendTapeAfter F K stateBs tape) ∗
            SpqrOnceStorageInv pl ∗ m.Heap pa' sa')) := Entails.of_eq (bupd_trans _)
  refine Entails.trans (by sep_perm)
    (b0_prologue_core pl m F K B abortPre callocStack useMlKem { tlsBase := 0#64 } ab _ _
      dqState dqTape sretPtr stateHdrPtr nextPtr stateBs tape physAvail slotsAvail
      hab hsret_al hsret_bnd hhdr_al hhdr_bnd hlen htight hterm
      (b6_switch_arms_nat_le_of_add4_le_prefix hdp hpa) (b6_switch_arms_nat_le_of_add4_le_prefix hds hsa)
      hmlkem emp
      (fun pa' sa' hpa' hsa' => ?_) hElim
      (fun stPb v1Pb p hdec hinner hfpb => not_statesFromPb_panic_of_no_panic hdec hinner hnp_b hfpb)
      (fun stPb v1Pb st0 hdec hinner hfpb => statesSend_ok_of_no_panic hdec hinner hfpb hnp_b)
      (fun stPb v1Pb st0 sOut tape' pa3 sa3 msgTag esCap x27 consumed hdec hinner hfpb hst hsend_eq hbok_out hpa3 hsa3 hcons htape'_eq => ?_))
  · refine Entails.trans (Entails.trans ?_ (bupd_intro _)) (bupd_intro _)
    refine apply_lhs (by sep_perm) (ptsToUninit_to_allocaRes hab) ?_
    refine Entails.trans (by sep_perm : _ ⊢ allocaRes cliSpqrSendCoins_l2.allocas ab ∗ spqrSendPersExtra pl ∗ _) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    exact pure_sepConj_intro_left ⟨b6_switch_arms_nat_sub_add4_le_of_sub_add2 hdp hpa',
      b6_switch_arms_nat_sub_add4_le_of_sub_add2 hds hsa'⟩ (by sep_perm)
  · have hnp_after := sendAfterStates_no_panic hsend_eq hnp_b
    have hch_p := sendChainPhysNeed_le_uniform B (encodePhysNeed := spqrEncodeMaxPhysNeed) (addEpochMaxPhys := addEpochMaxPhys) sOut hlen hdec hadd_p
    have hch_s := sendChainSlotsNeed_le_uniform B (encodeSlotsNeed := spqrEncodeMaxSlotsNeed) (addEpochMaxSlots := addEpochMaxSlots) sOut hlen hdec hadd_s
    have htape_eq : spqrSendTapeAfter F K stateBs tape = tape.drop (min tape.length consumed) := by
      unfold spqrSendTapeAfter; dsimp only
      rw [hsend_eq]; dsimp only
      have hlen_t : tape'.length = tape.length + 64 - consumed := by
        rw [htape'_eq, List.length_drop, SpqrSendExtSpqrSpecs.length_coinsTapePad]
      rw [SpqrSendExtSpqrSpecs.length_coinsTapePad, hlen_t,
          show tape.length + 64 - (tape.length + 64 - consumed) = consumed by omega]
      by_cases hle : consumed ≤ tape.length
      · rw [Nat.min_eq_right hle]
      · rw [Nat.min_eq_left (by omega), List.drop_of_length_le (by omega), List.drop_of_length_le (Nat.le_refl _)]
    have hnext_eq : spqrSendNextPtrAfter F K nextPtr stateBs tape =
        nextPtr + BitVec.ofNat 64 (min tape.length consumed) := by
      unfold spqrSendNextPtrAfter; dsimp only
      rw [htape_eq, List.length_drop]; congr 1; congr 1; omega
    refine Entails.trans (bupd_mono ?_)
      (b51_chain_ok pl m F K B abortPre callocStack useMlKem { tlsBase := 0#64 } ab _ _ .discarded
        hab.1 hab.2 sretPtr hsret_al hsret_bnd stPb sOut hbok_out sOut.msg.epoch msgTag esCap x27
        pa3 sa3 spqrEncodeMaxPhysNeed spqrEncodeMaxSlotsNeed
        (b6_switch_arms_nat_le_of_add4_sub3 hdp hch_p hpa hpa3)
        (b6_switch_arms_nat_le_of_add4_sub3 hds hch_s hsa hsa3)
        hnp_after
        (fun cPb ch0 hch hfp => by have := (spqrDecodeState_chain_max_malloc hlen hdec cPb ch0 hch hfp).2; omega)
        (fun s hs => spqrSend_fst_ok_state_le_1360000 hlen (by rw [hsend_eq]; exact hs))
        (fun pb hpb => mallocPhysCost_le_spqrEncodeMaxPhysNeed hpb)
        (fun pb _ => mallocSlotsCost_le_spqrEncodeMaxSlotsNeed _)
        (RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
          CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length consumed)) (tape.drop (min tape.length consumed)) ∗
          spqrSendPersExtra pl ∗ SpqrOnceStorageInv pl)
        (fun pa4 sa4 hpa4 hsa4 => ?_) hElim)
    · unfold spqrSendPersExtra; sep_perm
    · rw [hsend_eq]; dsimp only
      rw [hnext_eq, htape_eq]
      refine Entails.trans (Entails.trans ?_ (bupd_intro _)) (bupd_intro _)
      refine apply_lhs (by sep_perm) (ptsToUninit_to_allocaRes hab) ?_
      refine Entails.trans (by sep_perm : _ ⊢ allocaRes cliSpqrSendCoins_l2.allocas ab ∗ spqrSendPersExtra pl ∗ _) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
      refine Entails.trans ?_ (sepExists_intro _ pa4)
      refine Entails.trans ?_ (sepExists_intro _ sa4)
      exact pure_sepConj_intro_left
        ⟨b6_switch_arms_nat_sub_add4_le_of_sub3_sub hdp hch_p hpa3 hpa4,
         b6_switch_arms_nat_sub_add4_le_of_sub3_sub hds hch_s hsa3 hsa4⟩ (by sep_perm)

/-- Headline V5 VDec-verified `AbiCallOk` contract for `spqr::send::<Coins>` (`spqrSendCoinsAtom`). -/
theorem spqr_send_coins_vdec_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (B : CliSpqrSendBudgets) {smBuild : SignalMessageBuilder} {allowOtr : Prop} {mkgGen : MkgGenerator}
    {allowMlKem : Prop} (decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack : Nat)
    (abortPre : SepProp) (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild allowOtr mkgGen allowMlKem)
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre allowOtr allowMlKem)
    (hdec_p : ∀ n, n ≤ 300000 → B.decodeStatePhys n ≤ decodeMaxPhys) (hdec_s : ∀ n, n ≤ 300000 → B.decodeStateSlots n ≤ decodeMaxSlots)
    (hadd_p : ∀ n, n ≤ 300000 → B.chainAddEpochPhys n ≤ addEpochMaxPhys) (hadd_s : ∀ n, n ≤ 300000 → B.chainAddEpochSlots n ≤ addEpochMaxSlots)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac) (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail : Nat) :
    let chainMaxP := B.chainFromVnPhys + addEpochMaxPhys + B.chainSendKeyPhys +
      spqrChainIntoPbMaxPhys + B.msgSerializePhys + B.statesIntoPbPhys + spqrEncodeMaxPhysNeed
    let chainMaxS := B.chainFromVnSlots + addEpochMaxSlots + B.chainSendKeySlots +
      32 + B.msgSerializeSlots + B.statesIntoPbSlots + spqrEncodeMaxSlotsNeed
    let physNeed := decodeMaxPhys + B.statesFromPbPhys +
      Nat.max (keysUnsampledArmPhys B) (headerReceivedArmPhys B) + chainMaxP
    let slotsNeed := decodeMaxSlots + B.statesFromPbSlots +
      Nat.max (keysUnsampledArmSlots B) (headerReceivedArmSlots B) + chainMaxS
    let calleeStack := Nat.max B.decodeStateStack (Nat.max B.statesFromPbStack
      (Nat.max (64 + B.nextChunkStack) (Nat.max (keysUnsampledArmStack m B)
        (Nat.max (headerReceivedArmStack m B callocStack)
          (Nat.max (272 + hookStack) (Nat.max (sendChainCalleeStack m B)
            (Nat.max m.mallocStackNeed 176)))))))
    AbiCallOk onExit (pl.atomAddr spqrSendCoinsAtom.id) ctx
      (spqrSendCoinsSpec pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed (0x1f80 + calleeStack) allowMlKem) := by
  intro chainMaxP chainMaxS physNeed slotsNeed calleeStack rb cap hsp hcap
  dsimp only [spqrSendCoinsSpec]
  refine Reaches.mono_pre (Entails.of_eq (by
    rw [← sepConj_assoc ctx, ← sepConj_assoc (ctx ∗ regsOwn rb),
        AtomSep.sepConj_comm ((ctx ∗ regsOwn rb) ∗ StackBelow rb.sp cap), sepConj_assoc])) ?_
  apply Reaches.pure_left
  intro ⟨hx0, hx1, hsret_al, hsret_bnd, hhdr_al, hhdr_bnd, hlen, htight, hterm, hnp_b, hmlkem, hpa, hsa⟩
  rcases hmlkem with hall | hno
  · have hok := spqr_send_coins_vdec_ok_for m F K B decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots
      callocStack hookStack abortPre true (fun _ => hall) hpl hctx hrt_ctx hm_ctx deps pdeps
      hdec_p hdec_s hadd_p hadd_s sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape physAvail slotsAvail
      rb cap hsp hcap
    dsimp only [spqrSendCoinsSpec] at hok
    have hp : rb.x0 = sretPtr ∧ rb.x1 = stateHdrPtr ∧
        sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x48 ≤ 2 ^ 64 ∧
        stateHdrPtr.toNat % 8 = 0 ∧ stateHdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
        stateBs.length ≤ 300000 ∧ TopStateTight F K stateBs ∧
        SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape) ∧
        sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) = false ∧
        SpqrSendMlKemOk F (true = true) stateBs ∧
        physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail :=
      ⟨hx0, hx1, hsret_al, hsret_bnd, hhdr_al, hhdr_bnd, hlen, htight, hterm, hnp_b, Or.inl rfl, hpa, hsa⟩
    exact Reaches.mono_pre (Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)) hok
  · have hok := spqr_send_coins_vdec_ok_for m F K B decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots
      callocStack hookStack abortPre false (fun h => by cases h) hpl hctx hrt_ctx hm_ctx deps pdeps
      hdec_p hdec_s hadd_p hadd_s sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape physAvail slotsAvail
      rb cap hsp hcap
    dsimp only [spqrSendCoinsSpec] at hok
    have hp : rb.x0 = sretPtr ∧ rb.x1 = stateHdrPtr ∧
        sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x48 ≤ 2 ^ 64 ∧
        stateHdrPtr.toNat % 8 = 0 ∧ stateHdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
        stateBs.length ≤ 300000 ∧ TopStateTight F K stateBs ∧
        SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape) ∧
        sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) = false ∧
        SpqrSendMlKemOk F (false = true) stateBs ∧
        physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail :=
      ⟨hx0, hx1, hsret_al, hsret_bnd, hhdr_al, hhdr_bnd, hlen, htight, hterm, hnp_b, Or.inr hno, hpa, hsa⟩
    exact Reaches.mono_pre (Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)) hok

private def spqrSendCoinsPanicAbiSpec (pl : LinkPlacement) (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (abortPre : SepProp)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8)) (pa0 sa0 physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = stateHdrPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x48 ≤ 2 ^ 64 ∧
      stateHdrPtr.toNat % 8 = 0 ∧ stateHdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
      stateBs.length ≤ 300000 ∧ TopStateTight F K stateBs ∧
      SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape) ∧
      sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) = true ∧
      physNeed ≤ pa0 ∧ slotsNeed ≤ sa0⌝ ∗
    ptsToUninit sretPtr 0x48 ∗ RustVecU8Own block stateHdrPtr dqState stateBs ∗
    CoinsState pl dqTape nextPtr tape ∗ heap pa0 sa0 ∗ SpqrOnceStorageInv pl ∗ abortPre
  post := fun _ _ => ⌜False⌝

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000 in
/-- V5 VDec-verified panic (`⌜False⌝`) contract for `spqr::send::<Coins>` (`spqrSendCoinsAtom`). -/
theorem spqr_send_coins_vdec_panic {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (hK : Encaps1Total K) (B : CliSpqrSendBudgets)
    {smBuild : SignalMessageBuilder} {allowOtr : Prop} {mkgGen : MkgGenerator} {allowMlKem : Prop}
    (decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack : Nat) (abortPre : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild allowOtr mkgGen allowMlKem)
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre allowOtr allowMlKem)
    (hdec_p : ∀ n, n ≤ 300000 → B.decodeStatePhys n ≤ decodeMaxPhys) (hdec_s : ∀ n, n ≤ 300000 → B.decodeStateSlots n ≤ decodeMaxSlots)
    (hadd_p : ∀ n, n ≤ 300000 → B.chainAddEpochPhys n ≤ addEpochMaxPhys) (hadd_s : ∀ n, n ≤ 300000 → B.chainAddEpochSlots n ≤ addEpochMaxSlots)
    (rb : MachineRegs) (sretPtr stateHdrPtr nextPtr : BitVec 64)
    (dqState dqTape : Dfrac) (stateBs tape : List (BitVec 8)) (pa0 sa0 cap : Nat) (hsp : rb.sp.toNat % 16 = 0)
    (hcap : 0x1f80 + Nat.max B.decodeStateStack (Nat.max B.statesFromPbStack (Nat.max (64 + B.nextChunkStack)
      (Nat.max (keysUnsampledArmStack m B) (Nat.max (headerReceivedArmStack m B callocStack)
        (Nat.max (272 + hookStack) (Nat.max (sendChainCalleeStack m B) (Nat.max m.mallocStackNeed 176))))))) ≤ cap)
    (hx0 : rb.x0 = sretPtr) (hx1 : rb.x1 = stateHdrPtr)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (hhdr_al : stateHdrPtr.toNat % 8 = 0) (hhdr_bnd : stateHdrPtr.toNat + 24 ≤ 2 ^ 64)
    (hlen : stateBs.length ≤ 300000) (htight : TopStateTight F K stateBs) (hterm : SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape))
    (hpan : sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) = true)
    (hpa : decodeMaxPhys + B.statesFromPbPhys + Nat.max (keysUnsampledArmPhys B) (headerReceivedArmPhys B) +
      (B.chainFromVnPhys + addEpochMaxPhys + B.chainSendKeyPhys + spqrChainIntoPbMaxPhys + B.msgSerializePhys + B.statesIntoPbPhys + spqrEncodeMaxPhysNeed) ≤ pa0)
    (hsa : decodeMaxSlots + B.statesFromPbSlots + Nat.max (keysUnsampledArmSlots B) (headerReceivedArmSlots B) +
      (B.chainFromVnSlots + addEpochMaxSlots + B.chainSendKeySlots + 32 + B.msgSerializeSlots + B.statesIntoPbSlots + spqrEncodeMaxSlotsNeed) ≤ sa0)
    (hmlkem : SpqrSendMlKemOk F allowMlKem stateBs := by exact Or.inl trivial) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x48 ∗
        RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗ CoinsState pl dqTape nextPtr tape ∗
        m.Heap pa0 sa0 ∗ SpqrOnceStorageInv pl ∗ abortPre)
      (fun _ => ⌜False⌝) := by
  let chainMaxP := B.chainFromVnPhys + addEpochMaxPhys + B.chainSendKeyPhys + spqrChainIntoPbMaxPhys + B.msgSerializePhys + B.statesIntoPbPhys + spqrEncodeMaxPhysNeed
  let chainMaxS := B.chainFromVnSlots + addEpochMaxSlots + B.chainSendKeySlots + 32 + B.msgSerializeSlots + B.statesIntoPbSlots + spqrEncodeMaxSlotsNeed
  let physNeed := decodeMaxPhys + B.statesFromPbPhys + Nat.max (keysUnsampledArmPhys B) (headerReceivedArmPhys B) + chainMaxP
  let slotsNeed := decodeMaxSlots + B.statesFromPbSlots + Nat.max (keysUnsampledArmSlots B) (headerReceivedArmSlots B) + chainMaxS
  let calleeStack := Nat.max B.decodeStateStack (Nat.max B.statesFromPbStack (Nat.max (64 + B.nextChunkStack) (Nat.max (keysUnsampledArmStack m B)
    (Nat.max (headerReceivedArmStack m B callocStack) (Nat.max (272 + hookStack) (Nat.max (sendChainCalleeStack m B) (Nat.max m.mallocStackNeed 176)))))))
  suffices hfor : ∀ (useMlKem : Bool), (useMlKem = true → allowMlKem) →
      SpqrSendMlKemOk F (useMlKem = true) stateBs →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id)
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x48 ∗
          RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗ CoinsState pl dqTape nextPtr tape ∗
          m.Heap pa0 sa0 ∗ SpqrOnceStorageInv pl ∗ abortPre)
        (fun _ => ⌜False⌝) by
    rcases hmlkem with ha | hno
    · exact hfor true (fun _ => ha) (Or.inl rfl)
    · exact hfor false (fun h => by cases h) (Or.inr hno)
  intro useMlKem hml hmlkem_use
  let preFn : BitVec 64 → BitVec 64 → SepProp := fun v0 v1 =>
    ⌜v0 = sretPtr ∧ v1 = stateHdrPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x48 ≤ 2 ^ 64 ∧
      stateHdrPtr.toNat % 8 = 0 ∧ stateHdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
      stateBs.length ≤ 300000 ∧ TopStateTight F K stateBs ∧
      SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape) ∧
      sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) = true ∧
      physNeed ≤ pa0 ∧ slotsNeed ≤ sa0⌝ ∗
    ptsToUninit sretPtr 0x48 ∗ RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
    CoinsState pl dqTape nextPtr tape ∗ m.Heap pa0 sa0 ∗ SpqrOnceStorageInv pl ∗ abortPre
  have habi : AbiCallOk onExit (pl.atomAddr spqrSendCoinsAtom.id) ctx
      (spqrSendCoinsPanicAbiSpec pl F K m.Heap m.Block abortPre sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape pa0 sa0 physNeed slotsNeed (0x1f80 + calleeStack)) := by
    refine spqr_send_coins_lift_abi m F K B callocStack hookStack calleeStack abortPre useMlKem hml
      hpl hctx hrt_ctx hm_ctx deps pdeps (Nat.le_refl _) _ rfl preFn (fun _ _ => ⌜False⌝)
      (fun rb => by dsimp only [spqrSendCoinsPanicAbiSpec, preFn]; exact Entails.rfl)
      (fun _ _ => Entails.rfl)
      fun ab v0 v1 hab => ?_
    dsimp only [preFn]
    rw [sepConj_assoc]
    elim_pure ⟨hx0', hx1', hsret_al', hsret_bnd', hhdr_al', hhdr_bnd', hlen', htight', hterm', hpan', hpa', hsa'⟩
    subst v0; subst v1
    obtain ⟨stPb0, v1Pb0, st00, sOut0, tape'0, ch0, ch1, hdec0, hinner0, hfpb0, hst0, hc0, hadd_ok, hep_ne, hsk_err⟩ :=
      topStateTight_send_panics_c4 hK htight' hpan'
    have hdp := hdec_p stateBs.length hlen'; have hds := hdec_s stateBs.length hlen'
    refine Entails.trans (by sep_perm)
      (b0_prologue_core pl m F K B abortPre callocStack useMlKem { tlsBase := 0#64 } ab _ _
        dqState dqTape sretPtr stateHdrPtr nextPtr stateBs tape pa0 sa0
        hab hsret_al' hsret_bnd' hhdr_al' hhdr_bnd'
        hlen' htight' hterm' (b6_switch_arms_nat_le_of_add4_le_prefix hdp hpa') (b6_switch_arms_nat_le_of_add4_le_prefix hds hsa')
        hmlkem_use abortPre
        (fun pa' sa' _ _ => ?_) (Entails.of_eq (bupd_trans _))
        (fun stPb v1Pb p hdec hinner hfpb => by
          rw [hdec0] at hdec; injection hdec with h1; subst h1
          rw [hinner0] at hinner; injection hinner with h2; injection h2 with h2; subst h2
          rw [hfpb0] at hfpb; cases hfpb)
        (fun stPb v1Pb st0 hdec hinner hfpb => by
          rw [hdec0] at hdec; injection hdec with h1; subst h1
          rw [hinner0] at hinner; injection hinner with h2; injection h2 with h2; subst h2
          rw [hfpb0] at hfpb; injection hfpb with h3; subst h3
          have hin : (pqRatchetStateToPb stPb0).inner = some v1Pb0 := by simp [pqRatchetStateToPb, hinner0]
          have hfpbD : (spqrDeps F K).statesFromPb v1Pb0 = .ok st00 := by
            simp [spqrDeps, CryptoVerification.LibsignalSpqrV1.liftStatesResult, hfpb0]
          have hD_send : (spqrDeps F K).statesSend st00 (coinsTapePad tape) =
              (.ok (sOut0.msg, sOut0.key, sOut0.state), tape'0) := by simp [spqrDeps, hst0]
          refine ⟨sOut0, tape'0, hst0, ?_⟩
          unfold send; rw [SpqrSendPureBridge.decodeState_spqrDeps_eq, hdec0]
          simp only [Functor.map, Except.map, hin, hfpbD, hD_send])
        (fun stPb v1Pb st0 sOut tape' pa3 sa3 msgTag esCap x27 _ hdec hinner hfpb hst _ _ hpa3 hsa3 _ _ => ?_))
    · unfold sendPanicsPureB at hpan'
      cases hsend1 : (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 with
      | ok _ => rw [hsend1] at hpan'; cases hpan'
      | error e =>
        cases e with
        | err _ => rw [hsend1] at hpan'; cases hpan'
        | panic _ =>
          dsimp only [SendResultOwn]
          exact Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)
    · rw [hdec0] at hdec; injection hdec with h1; subst h1
      rw [hinner0] at hinner; injection hinner with h2; injection h2 with h2; subst h2
      rw [hfpb0] at hfpb; injection hfpb with h3; subst h3
      rw [hst0] at hst; injection hst with h4; injection h4 with h4 _; subst h4
      have hch_len : ch0.links.length ≤ 300000 := by
        rcases hc0 with ⟨cPb, hch, hfp⟩ | ⟨_, vn0, _, _, hcv0⟩
        · exact (spqrDecodeState_chain_max_malloc hlen' hdec0 cPb ch0 hch hfp).1
        · have := SpqrSendChainPure.chainFromVn_links_len hcv0; omega
      have hpa_add := hadd_p ch0.links.length hch_len; have hsa_add := hadd_s ch0.links.length hch_len
      refine Entails.trans (bupd_mono (by sep_perm))
        (b51_chain_panic pl m F K B abortPre callocStack useMlKem { tlsBase := 0#64 } ab _ _
          hab.1 hab.2 sretPtr stPb0 sOut0
          ch0 ch1 sOut0.msg.epoch msgTag esCap x27 pa3 sa3 hc0
          (by cases hs : sOut0.key <;> rw [hs] at hadd_ok <;> exact hadd_ok) hep_ne hsk_err
          (fun cPb ch hch hfp => by have := (spqrDecodeState_chain_max_malloc hlen' hdec0 cPb ch hch hfp).2; omega)
          (by cases sOut0.key with
              | none => exact b6_switch_arms_nat_le_chain_panic hdp (Nat.zero_le _) hpa' hpa3
              | some _ => exact b6_switch_arms_nat_le_chain_panic hdp hpa_add hpa' hpa3)
          (by cases sOut0.key with
              | none => exact b6_switch_arms_nat_le_chain_panic hds (Nat.zero_le _) hsa' hsa3
              | some _ => exact b6_switch_arms_nat_le_chain_panic hds hsa_add hsa' hsa3) _)
  have hcall := habi rb cap hsp hcap
  dsimp only [spqrSendCoinsPanicAbiSpec] at hcall
  refine Reaches.mono_post (fun _ => ?_) (Reaches.mono_pre ?_ hcall)
  · apply pure_sepConj_elim_left; intro _; apply sepExists_elim; intro rb'
    exact Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)
  · have hpure : rb.x0 = sretPtr ∧ rb.x1 = stateHdrPtr ∧
        sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x48 ≤ 2 ^ 64 ∧
        stateHdrPtr.toNat % 8 = 0 ∧ stateHdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
        stateBs.length ≤ 300000 ∧ TopStateTight F K stateBs ∧
        SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape) ∧
        sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) = true ∧
        physNeed ≤ pa0 ∧ slotsNeed ≤ sa0 :=
      ⟨hx0, hx1, hsret_al, hsret_bnd, hhdr_al, hhdr_bnd, hlen, htight, hterm, hpan, hpa, hsa⟩
    exact Entails.trans (pure_sepConj_intro_left hpure Entails.rfl) (by sep_perm)

end LibsignalBinary.Proofs.Cli.SpqrSendVDecTop
