/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.LinkBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
import GeneratedLean.VDec.CliV5MainRunDecompShards.Meta
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.MainRunEpilogue1
import LibsignalBinary.Proofs.Cli.MainRun1a
import LibsignalBinary.Proofs.Cli.MainRun1
import LibsignalBinary.Proofs.Cli.MainRunInit
import LibsignalBinary.Proofs.Cli.MainRunSend
import LibsignalBinary.Proofs.Cli.MainRunRecv

/-!
# Top-Level `libsignal_cli::run` Proof (`Cli.MainRun`)

Assembles the ProofLib V5 entry prologue (`MainRun1.run_b0_entry_ok`), `Call::{Init,Send,Recv}`
dispatch (`MainRun1`, `MainRunInit`, `MainRunSend`, `MainRunRecv`), and whole-function ABI lifting
(`MainRun1a.abiCallOk_of_run_wpBlock`) into `cli_run_with_ok`, `cli_run_send_ok`, `cli_run_ok`,
`cli_run_with_sym_ok`, and `cli_run_sym_ok` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRun

open Arm64 (FsTree leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToUninit ptsToUninit_add
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc
  pure_sepConj_elim_left pure_sepConj_intro_left bupd_intro bupd_mono fsTreeOwn
)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 (AllocaId Val V4CallSpec)
open ProofLib.Arm64.V4 (Arm64Loc)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress SignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.SignalSession (pksmParse)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.LinkBase (
  CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_mainCore cliAllLoadedCtx_to_storesDrop
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord speTagBaseWord)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.StoresDefs (DIR_GET_PHYS DIR_GET_SLOTS)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliAddressOwn CliRunResultOwn StoresState StoresOwn CliCallVal CliCallOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (ratchetEncryptSym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  HrmEval CliHrmModelOps CliHrmContracts cliRunSpec cliRunAtom ratchetEncryptSpec
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  resolveOwnAddress? cliRunDom cliRunEval cliRunDomWith cliRunEvalWith
  cliRunDom_to_with cliRunEvalWith_eq cliRunEvalWith_of_me_none
  cmSerializedLen encodeSendWire
  CLI_RUN_FIXED_PHYS CLI_RUN_FIXED_SLOTS
  cliRunInitPhys cliRunInitSlots cliRunSendPhys cliRunRecvPhys cliRunMsgSlots
  cliRunPhys cliRunSlots cliRunStack CliMainRunLeafDeps VecU8Tail
)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (
  RunSpecPost pack_runSpecPost_err pack_runSpecPost_ok
)
open LibsignalBinary.Proofs.Cli.MainRun1a (
  runWpBlock RunAbOk abiCallOk_of_run_wpBlock
)
open LibsignalBinary.Proofs.Cli.MainRun1 (
  run_b0_entry_ok run_b22_dispatch_init_ok run_b22_dispatch_send_ok run_b22_dispatch_recv_ok
)
open LibsignalBinary.Proofs.Cli.MainRunInit (
  INIT_BUNDLE_PHYS INIT_BUNDLE_SLOTS run_b52_init_none_arm_ok run_b52_init_some_ok
)
open LibsignalBinary.Proofs.Cli.MainRunSend (
  run_b36_send_none_ok run_b36_send_some_ok
)
open LibsignalBinary.Proofs.Cli.MainRunRecv (
  run_b62_recv_none_ok run_b62_recv_some_ok
)

/-! ## 1. Public Domain Predicates -/

/-- `cliRunDom` together with the `2 MiB` wire/stdin input cap (`body.length ≤ 2097152`). -/
@[expose] def cliRunBoundedDom (hops : CliHrmModelOps)
    (tree : FsTree) (call : CliCallVal) (st : StoresState)
    (input tape : List (BitVec 8)) : Prop :=
  input.length ≤ 2097152 ∧ cliRunDom hops tree call st input tape

/-- `cliRunDomWith ops hops` together with the `2 MiB` wire/stdin input cap. -/
@[expose] def cliRunBoundedDomWith (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (tree : FsTree) (call : CliCallVal) (st : StoresState)
    (input tape : List (BitVec 8)) : Prop :=
  input.length ≤ 2097152 ∧ cliRunDomWith ops hops tree call st input tape

/-- Send-only domain for `libsignal_cli::run` (`call = .send rName rDev`). -/
@[expose] def cliRunSendBoundedDom (hops : CliHrmModelOps)
    (tree : FsTree) (call : CliCallVal) (st : StoresState)
    (input tape : List (BitVec 8)) : Prop :=
  (∃ rName rDev, call = .send rName rDev) ∧ cliRunBoundedDom hops tree call st input tape

/-! ## 2. Private Budget, Uninit-Carve, & ABI-Consequence Helpers -/

private theorem abiCallOk_conseq_ctx {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec target : AbiSpec}
    (hneed : spec.stackNeed ≤ target.stackNeed)
    (hpre : ∀ rb, ctx ∗ target.pre rb ⊢ spec.pre rb)
    (hpost : ∀ rb rb', spec.post rb rb' ⊢ target.post rb rb')
    (hok : AbiCallOk onExit entry ctx spec) : AbiCallOk onExit entry ctx target := by
  rw [AbiCallOk.def_iff] at hok ⊢
  intro rb cap hsp hcap
  have h1 := hok rb cap hsp (Nat.le_trans hneed hcap)
  refine AtomSep.Reaches.mono_pre ?_ (AtomSep.Reaches.mono_post ?_ h1)
  · conv_lhs => rw [AtomSep.pers_dup ctx]
    refine Entails.trans (by sep_perm : _ ⊢ (ctx ∗ target.pre rb) ∗ _) ?_
    exact Entails.trans (sepConj_mono_left _ (hpre rb)) (by sep_perm)
  · intro pc'
    refine sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' => ?_)
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb')))

private theorem bupd_elim_l {A B Q : SepProp} [AtomSep.IPM.ElimBupd Q]
    (h : (A ∗ B) ⊢ Q) : (|==> A ∗ B) ⊢ Q :=
  Entails.trans (AtomSep.bupd_frame_r A B)
    (Entails.trans (bupd_mono h) (AtomSep.IPM.ElimBupd.elim_bupd (Q := Q)))

private theorem bupd_forget_bytes (p : BitVec 64) (bs : List (BitVec 8)) {n : Nat}
    (hlen : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst hlen; exact AtomSep.IPM.ptsTo_reclaim (addr := p) (bs := bs)

private theorem bupd_forget_u64 (p w : BitVec 64) : ptsToU64 p .full w ⊢ |==> ptsToUninit p 8 := by
  unfold ptsToU64; exact bupd_forget_bytes p (leBytes64 w) (by simp [leBytes64])

private theorem bupd_rejoin_call56 (callPtr tagWord : BitVec 64) (tail16 : List (BitVec 8))
    (htail16 : tail16.length = 16) :
    (ptsToU64 callPtr .full tagWord ∗ ptsToUninit (callPtr + 8#64) 32 ∗
      ptsTo (callPtr + 40#64) .full tail16) ⊢ |==> ptsToUninit callPtr 56 := by
  refine Entails.trans (sepConj_mono (bupd_forget_u64 callPtr tagWord)
    (sepConj_mono_right _ (bupd_forget_bytes (callPtr + 40#64) tail16 htail16))) ?_
  refine bupd_elim_l (Entails.trans (by sep_perm :
    _ ⊢ |==> ptsToUninit (callPtr + 40#64) 16 ∗ ptsToUninit callPtr 8 ∗ ptsToUninit (callPtr + 8#64) 32) ?_)
  refine bupd_elim_l (Entails.trans ?_ (bupd_intro _))
  have h1 := ptsToUninit_add (addr := callPtr) (m := 8) (n := 32) (by decide)
  have h2 := ptsToUninit_add (addr := callPtr) (m := 40) (n := 16) (by decide)
  rw [h2, h1]; sep_perm

private theorem bupd_rejoin_ab0_464 (ab0 : BitVec 64) (lLen : Nat) (lDev : BitVec 8)
    (padMe7 : List (BitVec 8)) (hpadMe7 : padMe7.length = 7) :
    (ptsToUninit ab0 464 ∗
      ptsTo (ab0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lLen) ++ [lDev] ++ padMe7) ∗
      ptsToUninit (ab0 + 480#64) 10256) ⊢ |==> ptsToUninit ab0 10736 := by
  have h16 : (leBytes64 (BitVec.ofNat 64 lLen) ++ [lDev] ++ padMe7).length = 16 := by
    simp [leBytes64, hpadMe7]
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo (ab0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lLen) ++ [lDev] ++ padMe7) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_forget_bytes (ab0 + 464#64) _ h16)) ?_
  refine bupd_elim_l (Entails.trans ?_ (bupd_intro _))
  have h1 := ptsToUninit_add (addr := ab0) (m := 464) (n := 16) (by decide)
  have h2 := ptsToUninit_add (addr := ab0) (m := 480) (n := 10256) (by decide)
  rw [h2, h1]; sep_perm

private theorem uninit_carve_mid (p : BitVec 64) (a b c : Nat) (habc : a + b + c ≤ 2 ^ 64) :
    ptsToUninit p (a + b + c) =
      ptsToUninit p a ∗ ptsToUninit (p + BitVec.ofNat 64 a) b ∗
        ptsToUninit (p + BitVec.ofNat 64 (a + b)) c := by
  rw [ptsToUninit_add (addr := p) (m := a + b) (n := c) habc,
      ptsToUninit_add (addr := p) (m := a) (n := b) (by omega), sepConj_assoc]

private theorem ab0_send_some_split (ab0 : BitVec 64) :
    (ptsToUninit ab0 464 ∗ ptsToUninit (ab0 + 480#64) 10256) =
      (ptsToUninit ab0 12 ∗ ptsToUninit (ab0 + 12#64) 452) ∗
      (ptsToUninit (ab0 + 480#64) 40 ∗ ptsToUninit (ab0 + 520#64) 24 ∗
        ptsToUninit (ab0 + 544#64) 128 ∗ ptsToUninit (ab0 + 672#64) 1 ∗
        ptsToUninit (ab0 + 673#64) 127 ∗ ptsToUninit (ab0 + 800#64) 32 ∗
        ptsToUninit (ab0 + 832#64) 400 ∗ ptsToUninit (ab0 + 1232#64) 344 ∗
        ptsToUninit (ab0 + 1576#64) 4392 ∗ ptsToUninit (ab0 + 5968#64) 248 ∗
        ptsToUninit (ab0 + 6216#64) 2920 ∗ ptsToUninit (ab0 + 9136#64) 32 ∗
        ptsToUninit (ab0 + 9168#64) 1568) := by
  have h1 := ptsToUninit_add (addr := ab0) (m := 12) (n := 452) (by decide)
  have h2 := ptsToUninit_add (addr := ab0 + 480#64) (m := 40) (n := 10216) (by decide)
  have h3 := ptsToUninit_add (addr := ab0 + 520#64) (m := 24) (n := 10192) (by decide)
  have h4 := ptsToUninit_add (addr := ab0 + 544#64) (m := 128) (n := 10064) (by decide)
  have h5 := ptsToUninit_add (addr := ab0 + 672#64) (m := 1) (n := 10063) (by decide)
  have h6 := ptsToUninit_add (addr := ab0 + 673#64) (m := 127) (n := 9936) (by decide)
  have h7 := ptsToUninit_add (addr := ab0 + 800#64) (m := 32) (n := 9904) (by decide)
  have h8 := ptsToUninit_add (addr := ab0 + 832#64) (m := 400) (n := 9504) (by decide)
  have h9 := ptsToUninit_add (addr := ab0 + 1232#64) (m := 344) (n := 9160) (by decide)
  have h10 := ptsToUninit_add (addr := ab0 + 1576#64) (m := 4392) (n := 4768) (by decide)
  have h11 := ptsToUninit_add (addr := ab0 + 5968#64) (m := 248) (n := 4520) (by decide)
  have h12 := ptsToUninit_add (addr := ab0 + 6216#64) (m := 2920) (n := 1600) (by decide)
  have h13 := ptsToUninit_add (addr := ab0 + 9136#64) (m := 32) (n := 1568) (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

private theorem ab0_recv_some_split (ab0 : BitVec 64) :
    (ptsToUninit ab0 464 ∗ ptsToUninit (ab0 + 480#64) 10256) =
      (ptsToUninit ab0 40 ∗ ptsToUninit (ab0 + 40#64) 424) ∗
      (ptsToUninit (ab0 + 480#64) 40 ∗ ptsToUninit (ab0 + 520#64) 24 ∗
        ptsToUninit (ab0 + 544#64) 32 ∗ ptsToUninit (ab0 + 576#64) 32 ∗
        ptsToUninit (ab0 + 608#64) 32 ∗ ptsToUninit (ab0 + 640#64) 32 ∗
        ptsToUninit (ab0 + 672#64) 40 ∗ ptsToUninit (ab0 + 712#64) 88 ∗
        ptsToUninit (ab0 + 800#64) 48 ∗ ptsToUninit (ab0 + 848#64) 48 ∗
        ptsToUninit (ab0 + 896#64) 16 ∗ ptsToUninit (ab0 + 912#64) 80 ∗
        ptsToUninit (ab0 + 992#64) 240 ∗ ptsToUninit (ab0 + 1232#64) 344 ∗
        ptsToUninit (ab0 + 1576#64) 4392 ∗ ptsToUninit (ab0 + 5968#64) 232 ∗
        ptsToUninit (ab0 + 6200#64) 2936 ∗ ptsToUninit (ab0 + 9136#64) 48 ∗
        ptsToUninit (ab0 + 9184#64) 1552) := by
  have h1 := ptsToUninit_add (addr := ab0) (m := 40) (n := 424) (by decide)
  have h2 := ptsToUninit_add (addr := ab0 + 480#64) (m := 40) (n := 10216) (by decide)
  have h3 := ptsToUninit_add (addr := ab0 + 520#64) (m := 24) (n := 10192) (by decide)
  have h4 := ptsToUninit_add (addr := ab0 + 544#64) (m := 32) (n := 10160) (by decide)
  have h5 := ptsToUninit_add (addr := ab0 + 576#64) (m := 32) (n := 10128) (by decide)
  have h6 := ptsToUninit_add (addr := ab0 + 608#64) (m := 32) (n := 10096) (by decide)
  have h7 := ptsToUninit_add (addr := ab0 + 640#64) (m := 32) (n := 10064) (by decide)
  have h8 := ptsToUninit_add (addr := ab0 + 672#64) (m := 40) (n := 10024) (by decide)
  have h9 := ptsToUninit_add (addr := ab0 + 712#64) (m := 88) (n := 9936) (by decide)
  have h10 := ptsToUninit_add (addr := ab0 + 800#64) (m := 48) (n := 9888) (by decide)
  have h11 := ptsToUninit_add (addr := ab0 + 848#64) (m := 48) (n := 9840) (by decide)
  have h12 := ptsToUninit_add (addr := ab0 + 896#64) (m := 16) (n := 9824) (by decide)
  have h13 := ptsToUninit_add (addr := ab0 + 912#64) (m := 80) (n := 9744) (by decide)
  have h14 := ptsToUninit_add (addr := ab0 + 992#64) (m := 240) (n := 9504) (by decide)
  have h15 := ptsToUninit_add (addr := ab0 + 1232#64) (m := 344) (n := 9160) (by decide)
  have h16 := ptsToUninit_add (addr := ab0 + 1576#64) (m := 4392) (n := 4768) (by decide)
  have h17 := ptsToUninit_add (addr := ab0 + 5968#64) (m := 232) (n := 4536) (by decide)
  have h18 := ptsToUninit_add (addr := ab0 + 6200#64) (m := 2936) (n := 1600) (by decide)
  have h19 := ptsToUninit_add (addr := ab0 + 9136#64) (m := 48) (n := 1552) (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]

private theorem init_bundle_phys_le :
    DIR_GET_PHYS + 1200040 + INIT_BUNDLE_PHYS ≤ CLI_RUN_FIXED_PHYS := by decide

private theorem init_bundle_slots_le :
    DIR_GET_SLOTS + 32 + INIT_BUNDLE_SLOTS ≤ CLI_RUN_FIXED_SLOTS := by decide

private theorem entry_phys_le_fixed :
    Nat.max (mallocPhysCost 14) 1200040 ≤ 6 * 1200000 := by decide

private theorem entry_slots_le_fixed :
    Nat.max (mallocSlotsCost 14) 32 ≤ 6 * 32 := by decide

private theorem send_fixed_phys_le : 1200040 + 1200000 ≤ 6 * 1200000 := by decide
private theorem send_fixed_slots_le : 32 + 32 ≤ 6 * 32 := by decide

private theorem cliRun_entry_phys_ok (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (n physAvail : Nat) (h : cliRunPhys ops hops n ≤ physAvail) :
    DIR_GET_PHYS + Nat.max (mallocPhysCost 14) 1200040 ≤ physAvail ∧
    physAvail - cliRunPhys ops hops n ≤ physAvail - DIR_GET_PHYS - mallocPhysCost 14 ∧
    physAvail - cliRunPhys ops hops n ≤ physAvail - DIR_GET_PHYS - 1200040 := by
  have hS : cliRunSendPhys hops n ≤ cliRunPhys ops hops n :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  dsimp only [cliRunSendPhys] at hS
  have hE := entry_phys_le_fixed
  have h1 : mallocPhysCost 14 ≤ Nat.max (mallocPhysCost 14) 1200040 := Nat.le_max_left _ _
  have h2 : 1200040 ≤ Nat.max (mallocPhysCost 14) 1200040 := Nat.le_max_right _ _
  omega

private theorem cliRun_entry_slots_ok (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (n slotsAvail : Nat) (h : cliRunSlots ops hops n ≤ slotsAvail) :
    DIR_GET_SLOTS + Nat.max (mallocSlotsCost 14) 32 ≤ slotsAvail ∧
    slotsAvail - cliRunSlots ops hops n ≤ slotsAvail - DIR_GET_SLOTS - mallocSlotsCost 14 ∧
    slotsAvail - cliRunSlots ops hops n ≤ slotsAvail - DIR_GET_SLOTS - 32 := by
  have hM : cliRunMsgSlots ops hops n ≤ cliRunSlots ops hops n := Nat.le_max_right _ _
  dsimp only [cliRunMsgSlots] at hM
  have hE := entry_slots_le_fixed
  have h1 : mallocSlotsCost 14 ≤ Nat.max (mallocSlotsCost 14) 32 := Nat.le_max_left _ _
  have h2 : 32 ≤ Nat.max (mallocSlotsCost 14) 32 := Nat.le_max_right _ _
  omega

private theorem cliRun_init_budget_ok (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (n physAvail slotsAvail paCur saCur : Nat)
    (hpReq : cliRunPhys ops hops n ≤ physAvail) (hsReq : cliRunSlots ops hops n ≤ slotsAvail)
    (hpa : physAvail - DIR_GET_PHYS - 1200040 ≤ paCur)
    (hsa : slotsAvail - DIR_GET_SLOTS - 32 ≤ saCur) :
    INIT_BUNDLE_PHYS + hops.initPhys ≤ paCur ∧
    INIT_BUNDLE_SLOTS + hops.initSlots ≤ saCur ∧
    physAvail - cliRunPhys ops hops n ≤ paCur - (INIT_BUNDLE_PHYS + hops.initPhys) ∧
    slotsAvail - cliRunSlots ops hops n ≤ saCur - (INIT_BUNDLE_SLOTS + hops.initSlots) := by
  have hIP : cliRunInitPhys hops ≤ cliRunPhys ops hops n := Nat.le_max_left _ _
  have hIS : cliRunInitSlots hops ≤ cliRunSlots ops hops n := Nat.le_max_left _ _
  dsimp only [cliRunInitPhys] at hIP
  dsimp only [cliRunInitSlots] at hIS
  have hFP := init_bundle_phys_le
  have hFS := init_bundle_slots_le
  omega

private theorem cliRun_send_budget_ok (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (n physAvail slotsAvail paCur saCur : Nat)
    (hpReq : cliRunPhys ops hops n ≤ physAvail) (hsReq : cliRunSlots ops hops n ≤ slotsAvail)
    (hpa : physAvail - DIR_GET_PHYS - 1200040 ≤ paCur)
    (hsa : slotsAvail - DIR_GET_SLOTS - 32 ≤ saCur) :
    1200000 + n + 65537 + hops.hrmPhys n ≤ paCur ∧
    32 + hops.hrmSlots n ≤ saCur ∧
    physAvail - cliRunPhys ops hops n ≤ paCur - (1200000 + n + 65537 + hops.hrmPhys n) ∧
    slotsAvail - cliRunSlots ops hops n ≤ saCur - (32 + hops.hrmSlots n) := by
  have hSP : cliRunSendPhys hops n ≤ cliRunPhys ops hops n :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hMS : cliRunMsgSlots ops hops n ≤ cliRunSlots ops hops n := Nat.le_max_right _ _
  dsimp only [cliRunSendPhys] at hSP
  dsimp only [cliRunMsgSlots] at hMS
  have hFP := send_fixed_phys_le
  have hFS := send_fixed_slots_le
  have hMax : hops.hrmSlots n ≤ Nat.max (hops.hrmSlots (n - 1)) (hops.hrmSlots n) := Nat.le_max_right _ _
  omega

private theorem cliRun_recv_budget_ok (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (n physAvail slotsAvail paCur saCur : Nat)
    (hpReq : cliRunPhys ops hops n ≤ physAvail) (hsReq : cliRunSlots ops hops n ≤ slotsAvail)
    (hpa : physAvail - DIR_GET_PHYS - 1200040 ≤ paCur)
    (hsa : slotsAvail - DIR_GET_SLOTS - 32 ≤ saCur) :
    ops.tryFromPhys + hops.hrmPhys (n - 1) ≤ paCur ∧
    ops.tryFromSlots + hops.hrmSlots (n - 1) ≤ saCur ∧
    physAvail - cliRunPhys ops hops n ≤ paCur - (ops.tryFromPhys + hops.hrmPhys (n - 1)) ∧
    slotsAvail - cliRunSlots ops hops n ≤ saCur - (ops.tryFromSlots + hops.hrmSlots (n - 1)) := by
  have hRP : cliRunRecvPhys ops hops n ≤ cliRunPhys ops hops n :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hMS : cliRunMsgSlots ops hops n ≤ cliRunSlots ops hops n := Nat.le_max_right _ _
  dsimp only [cliRunRecvPhys] at hRP
  dsimp only [cliRunMsgSlots] at hMS
  have hFP := send_fixed_phys_le
  have hFS := send_fixed_slots_le
  have hMax : hops.hrmSlots (n - 1) ≤ Nat.max (hops.hrmSlots (n - 1)) (hops.hrmSlots n) := Nat.le_max_left _ _
  omega

/-! ## 3. Shared Entry + `me = none` Wrapper (`cli_run_entry_ok`) -/

private theorem cli_run_entry_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (deps : CliMainRunLeafDeps onExit pl ctx m)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (runDom : FsTree → CliCallVal → StoresState → List (BitVec 8) → List (BitVec 8) → Prop)
    (hDomToWith : ∀ tr c s i t, runDom tr c s i t → cliRunBoundedDomWith ops hops tr c s i t)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (tree : FsTree)
    (call : CliCallVal) (st : StoresState) (input tape : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hSomeB22 :
      ∀ (ab : AllocaId → BitVec 64) (lName : List (BitVec 8)) (lDev : BitVec 8)
        (lCap : Nat) (lPtr : BitVec 64) (padMe7 : List (BitVec 8)) (paCur saCur : Nat),
        let maxCallee := 16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed +
          ops.callStack + hops.hrmStack
        let res := cliRunEvalWith ops hops tree.entries call st input tape
        let retPost : List Val → SepProp := fun _ =>
          |==> (ptsToUninit (ab 0) 10736 ∗
            RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape tree input
              (physAvail - cliRunPhys ops hops input.length)
              (slotsAvail - cliRunSlots ops hops input.length) res)
        let tailPost : List Val → SepProp := fun _ =>
          |==> RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape tree input
            (physAvail - cliRunPhys ops hops input.length)
            (slotsAvail - cliRunSlots ops hops input.length) res
        RunAbOk maxCallee ab →
        sretPtr ≠ 0#64 → sretPtr.toNat % 8 = 0 → sretPtr.toNat + 344 ≤ 2 ^ 64 →
        callPtr ≠ 0#64 → callPtr.toNat % 8 = 0 → callPtr.toNat + 56 ≤ 2 ^ 64 →
        storesPtr ≠ 0#64 → storesPtr.toNat % 8 = 0 → storesPtr.toNat + 320 ≤ 2 ^ 64 →
        inputPtr.toNat + input.length ≤ 2 ^ 64 → input.length < 2 ^ 30 →
        (res.isPanic = true → dqFs = .full) →
        runDom tree call st input tape →
        cliRunPhys ops hops input.length ≤ physAvail →
        cliRunSlots ops hops input.length ≤ slotsAvail →
        resolveOwnAddress? tree.entries st.identityOwn = some (lName, lDev) →
        lName.length ≤ lCap → lCap < 2 ^ 63 → lPtr ≠ 0#64 → lPtr.toNat + lCap ≤ 2 ^ 64 →
        padMe7.length = 7 →
        physAvail - DIR_GET_PHYS - 1200040 ≤ paCur →
        slotsAvail - DIR_GET_SLOTS - 32 ≤ saCur →
        (ctx ∗ ptsToUninit (ab 0) 464 ∗
          ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
          ptsToUninit (ab 0 + 480#64) 10256 ∗
          ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          ptsToUninit sretPtr 344 ∗ CliCallOwn m.Block callPtr .full call ∗
          StoresOwn pl m.Block storesPtr .full st ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap paCur saCur ∗
          ptsTo inputPtr dqIn input ∗ CoinsState pl dqTape nextPtr tape ∗
          CliHwStorageInv pl ∗ (if res.isPanic then abortEnv else emp)) ⊢
          runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 22
            [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
             Val.int .w64 callPtr, Val.int .w64 inputPtr, Val.int .w64 (BitVec.ofNat 64 input.length),
             Val.int .w64 (ab 0 + 10736#64), Val.int .w64 lPtr]) :
    AbiCallOk onExit (pl.atomAddr cliRunAtom.id) ctx
      (cliRunSpec m runDom (cliRunEvalWith ops hops) (cliRunPhys ops hops)
        (cliRunSlots ops hops) (cliRunStack m ops hops) abortEnv
        sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape
        tree call st input tape physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliRunAtom pl :=
    Entails.trans (cliAllLoadedCtx_to_mainCore hctx) (by
      unfold Cli.ExtDepsPlacement.CliMainCoreLoadedCtx Cli.ExtDepsPlacement.CliMainCodeCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded cliRunAtom pl :=
    Entails.trans (Entails.of_eq (AtomSep.emp_sepConj ctx).symm)
      (Entails.trans (AtomSep.sepConj_elim_left emp ctx)
        (atomVeneersLoaded_of_noVeneers (hpl.hrm.no_veneers cliRunAtom.id)))
  let maxCallee := 16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed +
    ops.callStack + hops.hrmStack
  let targetSpec := cliRunSpec m runDom (cliRunEvalWith ops hops) (cliRunPhys ops hops)
    (cliRunSlots ops hops) (cliRunStack m ops hops) abortEnv
    sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape
    tree call st input tape physAvail slotsAvail
  let res := cliRunEvalWith ops hops tree.entries call st input tape
  let v4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args =>
        match args with
        | [Val.int .w64 a0, Val.int .w64 a1, Val.int .w64 a2, Val.int .w64 a3, Val.int .w64 a4] =>
          ⌜a0 = sretPtr ∧ a1 = callPtr ∧ a2 = storesPtr ∧
            a3 = inputPtr ∧ a4 = BitVec.ofNat 64 input.length ∧
            sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
            callPtr ≠ 0#64 ∧ callPtr.toNat % 8 = 0 ∧ callPtr.toNat + 56 ≤ 2 ^ 64 ∧
            storesPtr ≠ 0#64 ∧ storesPtr.toNat % 8 = 0 ∧ storesPtr.toNat + 320 ≤ 2 ^ 64 ∧
            inputPtr.toNat + input.length ≤ 2 ^ 64 ∧ input.length < 2 ^ 30 ∧
            (res.isPanic = true → dqFs = .full) ∧
            runDom tree call st input tape ∧
            cliRunPhys ops hops input.length ≤ physAvail ∧
            cliRunSlots ops hops input.length ≤ slotsAvail⌝ ∗
          ctx ∗
          ptsToUninit sretPtr 344 ∗
          CliCallOwn m.Block callPtr .full call ∗
          StoresOwn pl m.Block storesPtr .full st ∗
          ptsTo inputPtr dqIn input ∗
          CoinsState pl dqTape nextPtr tape ∗
          CliHwStorageInv pl ∗
          openatCap ∗
          fsTreeOwn dqFs tree ∗
          m.Heap physAvail slotsAvail ∗
          (if res.isPanic then abortEnv else emp)
        | _ => ⌜False⌝
      post := fun _ _ => targetSpec.post default default }
  have hMain := abiCallOk_of_run_wpBlock (onExit := onExit) (pl := pl) (ctx := ctx)
    maxCallee v4Spec hcode hven (fun args ab hAb => by
      dsimp only [v4Spec]
      split
      · rename_i a0 a1 a2 a3 a4
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨ha0, ha1, ha2, ha3, ha4,
            hsret_nz, hsret_al, hsret, hcall_nz, hcall_al, hcall,
            hstores_nz, hstores_al, hstores, hin_bnd, hin_lt, hPanicFs,
            hdom, hpReq, hsReq⟩ => ?_
        subst a0 a1 a2 a3 a4
        have hdomW := hDomToWith tree call st input tape hdom
        have ⟨hPhysEnt, hPhysFl14, hPhysFl120⟩ := cliRun_entry_phys_ok ops hops input.length physAvail hpReq
        have ⟨hSlotsEnt, hSlotsFl14, hSlotsFl32⟩ := cliRun_entry_slots_ok ops hops input.length slotsAvail hsReq
        have hPostEq : targetSpec.post default default =
            RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape tree input
              (physAvail - cliRunPhys ops hops input.length)
              (slotsAvail - cliRunSlots ops hops input.length) res := rfl
        rw [hPostEq]
        refine Entails.trans (by sep_perm :
          _ ⊢ ctx ∗ ptsToUninit (ab 0) 10736 ∗ ptsToUninit sretPtr 344 ∗
            CliCallOwn m.Block callPtr .full call ∗ StoresOwn pl m.Block storesPtr .full st ∗
            openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail ∗
            (ptsTo inputPtr dqIn input ∗ CoinsState pl dqTape nextPtr tape ∗
              CliHwStorageInv pl ∗ (if res.isPanic then abortEnv else emp))) ?_
        refine run_b0_entry_ok m deps sretPtr callPtr storesPtr inputPtr dqFs tree call st
          input.length physAvail slotsAvail _ hpl hctx hrt hm hAb hsret hstores
          (by dsimp only [maxCallee]; omega) hdomW.2.1 hPhysEnt hSlotsEnt ?_ ?_ ?_ ?_
        · -- Early return on `Dir::get` error / invalid UTF-8 (`me = none`)
          intro hme pa sa hpa hsa
          have hResErr : res = .err := cliRunEvalWith_of_me_none ops hops tree.entries call st input tape hme
          rw [hResErr]; dsimp only [HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte]
          refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans (by sep_perm :
            _ ⊢ ptsToUninit (ab 0) 10736 ∗
              (CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit storesPtr 320 ∗
                (ptsToUninit callPtr 56 ∗ ptsTo inputPtr dqIn input ∗
                  CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
                  openatCap ∗ fsTreeOwn dqFs tree) ∗ m.Heap pa sa)) ?_
          exact sepConj_mono_right _ (pack_runSpecPost_err m (by omega) (by omega))
        · -- Early tail return (`me = none`)
          intro hme pa sa hpa hsa
          have hResErr : res = .err := cliRunEvalWith_of_me_none ops hops tree.entries call st input tape hme
          rw [hResErr]; dsimp only [HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte]
          refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans (by sep_perm :
            _ ⊢ CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit storesPtr 320 ∗
              (ptsToUninit callPtr 56 ∗ ptsTo inputPtr dqIn input ∗
                CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
                openatCap ∗ fsTreeOwn dqFs tree) ∗ m.Heap pa sa) ?_
          exact pack_runSpecPost_err m (by omega) (by omega)
        · -- `B22` with `me = none`
          intro hme lPtr pa sa hpa hsa
          have hResErr : res = .err := cliRunEvalWith_of_me_none ops hops tree.entries call st input tape hme
          rw [hResErr]; dsimp only [HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte]
          have hctx_d := cliAllLoadedCtx_to_storesDrop hctx
          have hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64 := by have := hAb.2.2.2; omega
          cases call with
          | keygen _ _ _ =>
            exact False.elim hdomW.2.2
          | init rName rDev bundleDir =>
            refine Entails.trans (by sep_perm :
              _ ⊢ CliCallOwn m.Block callPtr .full (.init rName rDev bundleDir) ∗ _) ?_
            refine run_b22_dispatch_init_ok m.Block storesPtr sretPtr vecNoneNicheWord callPtr
              inputPtr (BitVec.ofNat 64 input.length) lPtr rName bundleDir rDev _ ?_
            refine Entails.trans (by sep_perm :
              _ ⊢ ptsToUninit (ab 0) 10736 ∗ ptsToUninit sretPtr 344 ∗
                CliCallOwn m.Block callPtr .full (.init rName rDev bundleDir) ∗
                StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗
                (ptsTo inputPtr dqIn input ∗ CoinsState pl dqTape nextPtr tape ∗
                  CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ ctx ∗ emp)) ?_
            refine run_b52_init_none_arm_ok m sretPtr callPtr storesPtr lPtr rName bundleDir rDev
              st pa sa _ hpl.storesDrop hctx_d hrt hm hAbBnd hsret (by dsimp only [maxCallee]; omega) ?_
            refine Entails.trans ?_ (bupd_intro _)
            refine Entails.trans (by sep_perm :
              _ ⊢ (ptsToUninit (ab 0) 10736 ∗
                (CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit storesPtr 320 ∗
                  (ptsToUninit callPtr 56 ∗ ptsTo inputPtr dqIn input ∗
                    CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
                    openatCap ∗ fsTreeOwn dqFs tree) ∗ m.Heap pa sa)) ∗ (ctx ∗ emp)) ?_
            exact Entails.trans (sepConj_mono_left _ (sepConj_mono_right _
              (pack_runSpecPost_err m (by omega) (by omega)))) (AtomSep.sepConj_elim_left _ _)
          | send rName rDev =>
            refine Entails.trans (by sep_perm :
              _ ⊢ CliCallOwn m.Block callPtr .full (.send rName rDev) ∗ _) ?_
            refine run_b22_dispatch_send_ok m.Block storesPtr sretPtr vecNoneNicheWord callPtr
              inputPtr (BitVec.ofNat 64 input.length) lPtr rName rDev _ fun tail16 _ htail16 => ?_
            have hAbCarve := uninit_carve_mid (ab 0) 800 32 9904 (by decide)
            have h10736 : 800 + 32 + 9904 = 10736 := rfl
            rw [h10736] at hAbCarve
            refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0) 10736 ∗ _) ?_
            rw [hAbCarve]
            refine Entails.trans (by sep_perm :
              _ ⊢ CliAddressOwn m.Block (callPtr + 8#64) .full rName rDev ∗
                ptsToUninit (ab 0 + 800#64) 32 ∗ ptsToUninit sretPtr 344 ∗
                StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗
                (ptsToUninit (ab 0) 800 ∗ ptsToUninit (ab 0 + 832#64) 9904 ∗
                  ptsToU64 callPtr .full (speTagBaseWord + 2#64) ∗
                  ptsTo (callPtr + 40#64) .full tail16 ∗
                  ptsTo inputPtr dqIn input ∗ CoinsState pl dqTape nextPtr tape ∗
                  CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ ctx ∗ emp)) ?_
            refine run_b36_send_none_ok m sretPtr callPtr storesPtr inputPtr
              (BitVec.ofNat 64 input.length) lPtr pa sa rName rDev st _
              hpl.storesDrop hctx_d hrt hm hAb hsret (by dsimp only [maxCallee]; omega) ?_
            refine Entails.trans (by sep_perm :
              _ ⊢ (ptsToU64 callPtr .full (speTagBaseWord + 2#64) ∗
                  ptsToUninit (callPtr + 8#64) 32 ∗ ptsTo (callPtr + 40#64) .full tail16) ∗
                (ptsToUninit (ab 0) 800 ∗ ptsToUninit (ab 0 + 800#64) 32 ∗ ptsToUninit (ab 0 + 832#64) 9904) ∗ _) ?_
            rw [← hAbCarve]
            refine Entails.trans (sepConj_mono_left _ (bupd_rejoin_call56 callPtr _ tail16 htail16)) ?_
            refine bupd_elim_l (Entails.trans ?_ (bupd_intro _))
            refine Entails.trans (by sep_perm :
              _ ⊢ (ptsToUninit (ab 0) 10736 ∗
                (CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit storesPtr 320 ∗
                  (ptsToUninit callPtr 56 ∗ ptsTo inputPtr dqIn input ∗
                    CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
                    openatCap ∗ fsTreeOwn dqFs tree) ∗ m.Heap pa sa)) ∗ (ctx ∗ emp)) ?_
            exact Entails.trans (sepConj_mono_left _ (sepConj_mono_right _
              (pack_runSpecPost_err m (by omega) (by omega)))) (AtomSep.sepConj_elim_left _ _)
          | recv rName rDev =>
            refine Entails.trans (by sep_perm :
              _ ⊢ CliCallOwn m.Block callPtr .full (.recv rName rDev) ∗ _) ?_
            refine run_b22_dispatch_recv_ok m.Block storesPtr sretPtr vecNoneNicheWord callPtr
              inputPtr (BitVec.ofNat 64 input.length) lPtr rName rDev _ fun tail16 _ htail16 => ?_
            have hAbCarve := uninit_carve_mid (ab 0) 544 32 10160 (by decide)
            have h10736 : 544 + 32 + 10160 = 10736 := rfl
            rw [h10736] at hAbCarve
            refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0) 10736 ∗ _) ?_
            rw [hAbCarve]
            refine Entails.trans (by sep_perm :
              _ ⊢ CliAddressOwn m.Block (callPtr + 8#64) .full rName rDev ∗
                StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗
                ptsToUninit sretPtr 344 ∗ ptsToUninit (ab 0 + 544#64) 32 ∗
                (ptsToUninit (ab 0) 544 ∗ ptsToUninit (ab 0 + 576#64) 10160 ∗
                  ptsToU64 callPtr .full (speTagBaseWord + 3#64) ∗
                  ptsTo (callPtr + 40#64) .full tail16 ∗
                  ptsTo inputPtr dqIn input ∗ CoinsState pl dqTape nextPtr tape ∗
                  CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ ctx ∗ emp)) ?_
            refine run_b62_recv_none_ok m sretPtr callPtr storesPtr inputPtr
              (BitVec.ofNat 64 input.length) lPtr pa sa rName rDev st _
              hpl.storesDrop hctx_d hrt hm hsret (by dsimp only [maxCallee]; omega) ?_
            refine Entails.trans (by sep_perm :
              _ ⊢ (ptsToU64 callPtr .full (speTagBaseWord + 3#64) ∗
                  ptsToUninit (callPtr + 8#64) 32 ∗ ptsTo (callPtr + 40#64) .full tail16) ∗
                (ptsToUninit (ab 0) 544 ∗ ptsToUninit (ab 0 + 544#64) 32 ∗ ptsToUninit (ab 0 + 576#64) 10160) ∗ _) ?_
            rw [← hAbCarve]
            refine Entails.trans (sepConj_mono_left _ (bupd_rejoin_call56 callPtr _ tail16 htail16)) ?_
            refine bupd_elim_l (Entails.trans ?_ (bupd_intro _))
            refine Entails.trans (by sep_perm :
              _ ⊢ (ptsToUninit (ab 0) 10736 ∗
                (CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit storesPtr 320 ∗
                  (ptsToUninit callPtr 56 ∗ ptsTo inputPtr dqIn input ∗
                    CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
                    openatCap ∗ fsTreeOwn dqFs tree) ∗ m.Heap pa sa)) ∗ (ctx ∗ emp)) ?_
            exact Entails.trans (sepConj_mono_left _ (sepConj_mono_right _
              (pack_runSpecPost_err m (by omega) (by omega)))) (AtomSep.sepConj_elim_left _ _)
        · -- `B22` with `me = some (lName, lDev)`
          intro lName lDev hme lCap lPtr padMe7 paCur saCur hlLe hl63 hlNe hlBnd hpadMe7 hpa hsa
          exact Entails.trans (by sep_perm)
            (hSomeB22 ab lName lDev lCap lPtr padMe7 paCur saCur hAb
              hsret_nz hsret_al hsret hcall_nz hcall_al hcall hstores_nz hstores_al hstores
              hin_bnd hin_lt hPanicFs hdom hpReq hsReq hme hlLe hl63 hlNe hlBnd hpadMe7 hpa hsa)
      · exact pure_sepConj_elim_left False.elim)
  refine abiCallOk_conseq_ctx
    (spec := ProofLib.Arm64.V4.V4CallSpec.toAbiSpec GeneratedLean.VDec.CliV5MainRunDecomp.cliRun_cc
      (MainRun1a.cliRunHintsSplit.frameSize + maxCallee) v4Spec)
    (target := targetSpec)
    (by
      have hFr : MainRun1a.cliRunHintsSplit.frameSize = 10832 := rfl
      dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, cliRunStack, targetSpec, cliRunSpec, maxCallee]; omega)
    (fun rb => by
      dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, ProofLib.Arm64.V4.readCallConvArgs,
        Arm64Loc.readMachineRegs, GeneratedLean.VDec.CliV5MainRunDecomp.cliRun_cc,
        v4Spec, targetSpec, cliRunSpec, List.map]
      sep_perm)
    (fun _ _ => by
      dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, ProofLib.Arm64.V4.readCallConvRets,
        GeneratedLean.VDec.CliV5MainRunDecomp.cliRun_cc, v4Spec, targetSpec, cliRunSpec, List.map]
      exact Entails.rfl)
    hMain

/-! ## 4. Per-Arm `me = some` Dispatch Helpers (`Send`, `Init`, `Recv`) -/

private theorem run_b22_send_some_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx] {ab : AllocaId → BitVec 64}
    (m : MallocngIface onExit pl) (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (henc : ∀ sr pp rp lp sp ip np dp dr dl df dt dsp tr pt rn rd ln ld c1 c2 c3 tp pa sa,
      AbiCallOk onExit (pl.symAddr ratchetEncryptSym) ctx
        (ratchetEncryptSpec m hops abortEnv sr pp rp lp sp ip np dp dr dl df dt dsp
          tr pt rn rd ln ld c1 c2 c3 tp pa sa))
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (sretPtr callPtr storesPtr inputPtr nextPtr lPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (tree : FsTree)
    (rName lName : List (BitVec 8)) (rDev lDev : BitVec 8)
    (st : StoresState) (input tape : List (BitVec 8))
    (lCap paCur saCur physAvail slotsAvail : Nat) (padMe7 : List (BitVec 8))
    (hAb : RunAbOk (16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed +
      ops.callStack + hops.hrmStack) ab)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores_nz : storesPtr ≠ 0#64) (hstores_al : storesPtr.toNat % 8 = 0)
    (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hin_bnd : inputPtr.toNat + input.length ≤ 2 ^ 64)
    (hin_cap : input.length ≤ 2097152)
    (hme : resolveOwnAddress? tree.entries st.identityOwn = some (lName, lDev))
    (hEncDom : hops.encDom tree input rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape)
    (hEncLen : ∀ cm c1 c2 c3,
      hops.encEval tree.entries input rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape =
        .ok (cm, c1, c2, c3) → cmSerializedLen cm ≤ input.length + 65536)
    (hPanicFs : ((cliRunEvalWith ops hops tree.entries (.send rName rDev) st input tape).isPanic = true → dqFs = .full))
    (hpReq : cliRunPhys ops hops input.length ≤ physAvail)
    (hsReq : cliRunSlots ops hops input.length ≤ slotsAvail)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64)
    (hlBnd : lPtr.toNat + lCap ≤ 2 ^ 64) (hpadMe7 : padMe7.length = 7)
    (hpa : physAvail - DIR_GET_PHYS - 1200040 ≤ paCur)
    (hsa : slotsAvail - DIR_GET_SLOTS - 32 ≤ saCur) :
    let maxCallee := 16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed +
      ops.callStack + hops.hrmStack
    let res := cliRunEvalWith ops hops tree.entries (.send rName rDev) st input tape
    let retPost : List Val → SepProp := fun _ =>
      |==> (ptsToUninit (ab 0) 10736 ∗
        RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape tree input
          (physAvail - cliRunPhys ops hops input.length)
          (slotsAvail - cliRunSlots ops hops input.length) res)
    let tailPost : List Val → SepProp := fun _ =>
      |==> RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape tree input
        (physAvail - cliRunPhys ops hops input.length)
        (slotsAvail - cliRunSlots ops hops input.length) res
    (ctx ∗ ptsToUninit (ab 0) 464 ∗
      ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
      ptsToUninit (ab 0 + 480#64) 10256 ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      ptsToUninit sretPtr 344 ∗ CliCallOwn m.Block callPtr .full (.send rName rDev) ∗
      StoresOwn pl m.Block storesPtr .full st ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap paCur saCur ∗
      ptsTo inputPtr dqIn input ∗ CoinsState pl dqTape nextPtr tape ∗
      CliHwStorageInv pl ∗ (if res.isPanic then abortEnv else emp)) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 22
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
         Val.int .w64 callPtr, Val.int .w64 inputPtr, Val.int .w64 (BitVec.ofNat 64 input.length),
         Val.int .w64 (ab 0 + 10736#64), Val.int .w64 lPtr] := by
  intro maxCallee res retPost tailPost
  have hResEq : res =
      match hops.encEval tree.entries input rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape with
      | .panic => .panic
      | .err => .err
      | .ok (cm, c1, c2, c3) =>
        .ok ({ st with identityOwn := c1, identityPeers := c2, sessions := c3 }, encodeSendWire cm) := by
    dsimp only [res, cliRunEvalWith]; rw [hme]; rfl
  have hPanicEq : res.isPanic =
      (hops.encEval tree.entries input rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape).isPanic := by
    rw [hResEq]
    cases hops.encEval tree.entries input rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape with
    | panic | err => rfl
    | ok v => rcases v with ⟨_, _, _, _⟩; rfl
  have ⟨hPhysS, hSlotsS, hPhysFl, hSlotsFl⟩ :=
    cliRun_send_budget_ok ops hops input.length physAvail slotsAvail paCur saCur hpReq hsReq hpa hsa
  refine Entails.trans (by sep_perm :
    _ ⊢ CliCallOwn m.Block callPtr .full (.send rName rDev) ∗ _) ?_
  refine run_b22_dispatch_send_ok m.Block storesPtr sretPtr (BitVec.ofNat 64 lCap) callPtr
    inputPtr (BitVec.ofNat 64 input.length) lPtr rName rDev _ fun tail16 _ htail16 => ?_
  have hAbSplit := ab0_send_some_split (ab 0)
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0) 464 ∗ ptsToUninit (ab 0 + 480#64) 10256) ∗ _) ?_
  rw [hAbSplit, hPanicEq]
  refine Entails.trans (by sep_perm :
    _ ⊢ CliAddressOwn m.Block (callPtr + 8#64) .full rName rDev ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      ptsTo inputPtr dqIn input ∗
      StoresOwn pl m.Block storesPtr .full st ∗
      CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap paCur saCur ∗
      (if (hops.encEval tree.entries input rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape).isPanic
        then abortEnv else emp) ∗
      ptsToUninit sretPtr 344 ∗
      ptsToUninit (ab 0) 12 ∗
      ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
      ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 672#64) 1 ∗
      ptsToUninit (ab 0 + 800#64) 32 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
      ptsToUninit (ab 0 + 5968#64) 248 ∗ ptsToUninit (ab 0 + 9136#64) 32 ∗
      (ptsToU64 callPtr .full (speTagBaseWord + 2#64) ∗ ptsTo (callPtr + 40#64) .full tail16 ∗
        ptsToUninit (ab 0 + 12#64) 452 ∗ ptsToUninit (ab 0 + 480#64) 40 ∗
        ptsToUninit (ab 0 + 544#64) 128 ∗ ptsToUninit (ab 0 + 673#64) 127 ∗
        ptsToUninit (ab 0 + 832#64) 400 ∗ ptsToUninit (ab 0 + 1576#64) 4392 ∗
        ptsToUninit (ab 0 + 6216#64) 2920 ∗ ptsToUninit (ab 0 + 9168#64) 1568 ∗ ctx)) ?_
  refine run_b36_send_some_ok m hops henc sretPtr callPtr storesPtr inputPtr nextPtr lPtr
    lCap paCur saCur padMe7 dqIn dqFs dqTape tree rName rDev lName lDev st input tape _
    hpl hctx hrt hm hAb hsret hstores_nz hstores_al hstores hin_bnd (by omega)
    hlLe hl63 hlNe hlBnd hpadMe7 (by dsimp only [maxCallee]; omega)
    hEncDom (by rw [← hPanicEq]; exact hPanicFs) hEncLen hPhysS hSlotsS ?_
  dsimp only
  cases hEv : hops.encEval tree.entries input rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape with
  | panic => exact trivial
  | err =>
    intro pa' sa' np' tp' hpa' hsa'
    have hResErr : res = .err := by rw [hResEq, hEv]
    dsimp only [retPost]; rw [hResErr]
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 12#64) 452) ∗
          (ptsToUninit (ab 0 + 480#64) 40 ∗ ptsToUninit (ab 0 + 520#64) 24 ∗
            ptsToUninit (ab 0 + 544#64) 128 ∗ ptsToUninit (ab 0 + 672#64) 1 ∗
            ptsToUninit (ab 0 + 673#64) 127 ∗ ptsToUninit (ab 0 + 800#64) 32 ∗
            ptsToUninit (ab 0 + 832#64) 400 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
            ptsToUninit (ab 0 + 1576#64) 4392 ∗ ptsToUninit (ab 0 + 5968#64) 248 ∗
            ptsToUninit (ab 0 + 6216#64) 2920 ∗ ptsToUninit (ab 0 + 9136#64) 32 ∗
            ptsToUninit (ab 0 + 9168#64) 1568)) ∗ _) ?_
    rw [← hAbSplit]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0) 464 ∗
          ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
          ptsToUninit (ab 0 + 480#64) 10256) ∗
        (ptsToU64 callPtr .full (speTagBaseWord + 2#64) ∗
          ptsToUninit (callPtr + 8#64) 32 ∗ ptsTo (callPtr + 40#64) .full tail16) ∗ _) ?_
    refine Entails.trans (sepConj_mono (bupd_rejoin_ab0_464 (ab 0) lName.length lDev padMe7 hpadMe7)
      (sepConj_mono_left _ (bupd_rejoin_call56 callPtr _ tail16 htail16))) ?_
    refine bupd_elim_l (Entails.trans (by sep_perm :
      _ ⊢ |==> ptsToUninit callPtr 56 ∗ _) (bupd_elim_l (Entails.trans ?_ (bupd_intro _))))
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0) 10736 ∗
        (CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit storesPtr 320 ∗
          (ptsToUninit callPtr 56 ∗ ptsTo inputPtr dqIn input ∗
            CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
            openatCap ∗ fsTreeOwn dqFs tree) ∗ m.Heap pa' sa')) ∗ ctx) ?_
    exact Entails.trans (sepConj_mono_left _ (sepConj_mono_right _
      (pack_runSpecPost_err m (by omega) (by omega)))) (AtomSep.sepConj_elim_left _ _)
  | ok val =>
    rcases val with ⟨cm, c1, c2, c3⟩
    intro pa' sa' np' tp' hpa' hsa'
    have hResOk : res = .ok ({ st with identityOwn := c1, identityPeers := c2, sessions := c3 }, encodeSendWire cm) := by
      rw [hResEq, hEv]
    dsimp only [retPost]; rw [hResOk]
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 12#64) 452) ∗
          (ptsToUninit (ab 0 + 480#64) 40 ∗ ptsToUninit (ab 0 + 520#64) 24 ∗
            ptsToUninit (ab 0 + 544#64) 128 ∗ ptsToUninit (ab 0 + 672#64) 1 ∗
            ptsToUninit (ab 0 + 673#64) 127 ∗ ptsToUninit (ab 0 + 800#64) 32 ∗
            ptsToUninit (ab 0 + 832#64) 400 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
            ptsToUninit (ab 0 + 1576#64) 4392 ∗ ptsToUninit (ab 0 + 5968#64) 248 ∗
            ptsToUninit (ab 0 + 6216#64) 2920 ∗ ptsToUninit (ab 0 + 9136#64) 32 ∗
            ptsToUninit (ab 0 + 9168#64) 1568)) ∗ _) ?_
    rw [← hAbSplit]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0) 464 ∗
          ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
          ptsToUninit (ab 0 + 480#64) 10256) ∗
        (ptsToU64 callPtr .full (speTagBaseWord + 2#64) ∗
          ptsToUninit (callPtr + 8#64) 32 ∗ ptsTo (callPtr + 40#64) .full tail16) ∗ _) ?_
    refine Entails.trans (sepConj_mono (bupd_rejoin_ab0_464 (ab 0) lName.length lDev padMe7 hpadMe7)
      (sepConj_mono_left _ (bupd_rejoin_call56 callPtr _ tail16 htail16))) ?_
    refine bupd_elim_l (Entails.trans (by sep_perm :
      _ ⊢ |==> ptsToUninit callPtr 56 ∗ _) (bupd_elim_l (Entails.trans ?_ (bupd_intro _))))
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0) 10736 ∗
        (CliRunResultOwn pl m.Block sretPtr
          (some ({ st with identityOwn := c1, identityPeers := c2, sessions := c3 }, encodeSendWire cm)) ∗
          ptsToUninit storesPtr 320 ∗
          (ptsToUninit callPtr 56 ∗ ptsTo inputPtr dqIn input ∗
            CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
            openatCap ∗ fsTreeOwn dqFs tree) ∗ m.Heap pa' sa')) ∗ ctx) ?_
    exact Entails.trans (sepConj_mono_left _ (sepConj_mono_right _
      (pack_runSpecPost_ok m (by omega) (by omega)))) (AtomSep.sepConj_elim_left _ _)

private theorem run_b22_init_some_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv abortPre : SepProp} [SepPersistent ctx] {ab : AllocaId → BitVec 64}
    (m : MallocngIface onExit pl) {F : ShaCompress} {K : MlKem}
    (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (ext : CliExtProtocol onExit pl ctx m F K ops abortPre)
    (deps : CliMainRunLeafDeps onExit pl ctx m)
    (hrm : CliHrmContracts onExit pl ctx m hops abortEnv)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (sretPtr callPtr storesPtr inputPtr nextPtr lPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (tree : FsTree)
    (rName bundleDir lName : List (BitVec 8)) (rDev lDev : BitVec 8)
    (st : StoresState) (input tape : List (BitVec 8))
    (lCap paCur saCur physAvail slotsAvail : Nat) (padMe7 : List (BitVec 8))
    (hAb : RunAbOk (16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed +
      ops.callStack + hops.hrmStack) ab)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores_nz : storesPtr ≠ 0#64) (hstores_al : storesPtr.toNat % 8 = 0)
    (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hme : resolveOwnAddress? tree.entries st.identityOwn = some (lName, lDev))
    (hbv : MainRunDefs.BundleAllValidRead tree bundleDir)
    (hInitDom : ∀ b, MainRunDefs.readBundleData? tree.entries bundleDir rDev = some b →
      hops.initDom tree rName rDev lName lDev st.identityOwn st.identityPeers st.sessions b tape)
    (hpReq : cliRunPhys ops hops input.length ≤ physAvail)
    (hsReq : cliRunSlots ops hops input.length ≤ slotsAvail)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64)
    (hlBnd : lPtr.toNat + lCap ≤ 2 ^ 64) (hpadMe7 : padMe7.length = 7)
    (hpa : physAvail - DIR_GET_PHYS - 1200040 ≤ paCur)
    (hsa : slotsAvail - DIR_GET_SLOTS - 32 ≤ saCur) :
    let maxCallee := 16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed +
      ops.callStack + hops.hrmStack
    let res := cliRunEvalWith ops hops tree.entries (.init rName rDev bundleDir) st input tape
    let retPost : List Val → SepProp := fun _ =>
      |==> (ptsToUninit (ab 0) 10736 ∗
        RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape tree input
          (physAvail - cliRunPhys ops hops input.length)
          (slotsAvail - cliRunSlots ops hops input.length) res)
    let tailPost : List Val → SepProp := fun _ =>
      |==> RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape tree input
        (physAvail - cliRunPhys ops hops input.length)
        (slotsAvail - cliRunSlots ops hops input.length) res
    (ctx ∗ ptsToUninit (ab 0) 464 ∗
      ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
      ptsToUninit (ab 0 + 480#64) 10256 ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      ptsToUninit sretPtr 344 ∗ CliCallOwn m.Block callPtr .full (.init rName rDev bundleDir) ∗
      StoresOwn pl m.Block storesPtr .full st ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap paCur saCur ∗
      ptsTo inputPtr dqIn input ∗ CoinsState pl dqTape nextPtr tape ∗
      CliHwStorageInv pl ∗ (if res.isPanic then abortEnv else emp)) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 22
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
         Val.int .w64 callPtr, Val.int .w64 inputPtr, Val.int .w64 (BitVec.ofNat 64 input.length),
         Val.int .w64 (ab 0 + 10736#64), Val.int .w64 lPtr] := by
  intro maxCallee res retPost tailPost
  have hResEq : res =
      match MainRunDefs.readBundleData? tree.entries bundleDir rDev with
      | none => .err
      | some b =>
        match hops.initEval tree.entries rName rDev lName lDev
            st.identityOwn st.identityPeers st.sessions b tape with
        | .panic => .panic
        | .err => .err
        | .ok (c1, c2, c3) =>
          .ok ({ st with identityOwn := c1, identityPeers := c2, sessions := c3 }, []) := by
    dsimp only [res, cliRunEvalWith]; rw [hme]; rfl
  have ⟨hPaIn, hSaIn, hPaFl, hSaFl⟩ :=
    cliRun_init_budget_ok ops hops input.length physAvail slotsAvail paCur saCur hpReq hsReq hpa hsa
  refine Entails.trans (by sep_perm :
    _ ⊢ CliCallOwn m.Block callPtr .full (.init rName rDev bundleDir) ∗ _) ?_
  refine run_b22_dispatch_init_ok m.Block storesPtr sretPtr (BitVec.ofNat 64 lCap) callPtr
    inputPtr (BitVec.ofNat 64 input.length) lPtr rName bundleDir rDev _ ?_
  rw [hResEq]
  refine Entails.trans (by sep_perm :
    _ ⊢ ctx ∗ ptsToUninit (ab 0) 464 ∗
      ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
      ptsToUninit (ab 0 + 480#64) 10256 ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      ptsToUninit sretPtr 344 ∗ CliCallOwn m.Block callPtr .full (.init rName rDev bundleDir) ∗
      StoresOwn pl m.Block storesPtr .full st ∗
      CoinsState pl dqTape nextPtr tape ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
      (if (match MainRunDefs.readBundleData? tree.entries bundleDir rDev with
           | none => (HrmSpecs.HrmEval.err : HrmSpecs.HrmEval (StoresState × List (BitVec 8)))
           | some b =>
             match hops.initEval tree.entries rName rDev lName lDev
                 st.identityOwn st.identityPeers st.sessions b tape with
             | .panic => .panic
             | .err => .err
             | .ok (cIdOwn, cIdPeers, cSess) =>
               .ok ({ st with identityOwn := cIdOwn, identityPeers := cIdPeers, sessions := cSess }, [])).isPanic
        then abortEnv else emp) ∗
      m.Heap paCur saCur ∗ (ptsTo inputPtr dqIn input ∗ CliHwStorageInv pl)) ?_
  refine run_b52_init_some_ok m F K ops hops ext deps hrm.initiate_ok
    sretPtr callPtr storesPtr lPtr nextPtr lCap paCur saCur
    (physAvail - cliRunPhys ops hops input.length)
    (slotsAvail - cliRunSlots ops hops input.length)
    padMe7 dqFs dqTape tree rName bundleDir lName tape rDev lDev st _
    hpl hctx hrt hm hAb hsret hstores_nz hstores_al hstores
    ⟨by dsimp only [maxCallee]; omega, by dsimp only [maxCallee]; omega⟩
    hlLe hl63 hlNe hlBnd hpadMe7 hbv hInitDom hPaIn hSaIn hPaFl hSaFl ?_
  cases hB : MainRunDefs.readBundleData? tree.entries bundleDir rDev with
  | none =>
    dsimp only
    intro pa' sa' hpa' hsa'
    dsimp only [retPost]; rw [hResEq, hB]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsToUninit (ab 0) 10736 ∗
        (CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit storesPtr 320 ∗
          (ptsToUninit callPtr 56 ∗ ptsTo inputPtr dqIn input ∗
            CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
            openatCap ∗ fsTreeOwn dqFs tree) ∗ m.Heap pa' sa')) ?_
    exact sepConj_mono_right _ (pack_runSpecPost_err m hpa' hsa')
  | some bundle =>
    dsimp only
    cases hEv : hops.initEval tree.entries rName rDev lName lDev
        st.identityOwn st.identityPeers st.sessions bundle tape with
    | panic => exact trivial
    | err =>
      dsimp only
      intro pa' sa' np' tp' hpa' hsa'
      dsimp only [retPost]; rw [hResEq, hB]; dsimp only; rw [hEv]
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans (by sep_perm :
        _ ⊢ ptsToUninit (ab 0) 10736 ∗
          (CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit storesPtr 320 ∗
            (ptsToUninit callPtr 56 ∗ ptsTo inputPtr dqIn input ∗
              CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
              openatCap ∗ fsTreeOwn dqFs tree) ∗ m.Heap pa' sa')) ?_
      exact sepConj_mono_right _ (pack_runSpecPost_err m hpa' hsa')
    | ok val =>
      rcases val with ⟨c1, c2, c3⟩
      dsimp only
      intro pa' sa' np' tp' hpa' hsa'
      dsimp only [retPost]; rw [hResEq, hB]; dsimp only; rw [hEv]
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans (by sep_perm :
        _ ⊢ ptsToUninit (ab 0) 10736 ∗
          (CliRunResultOwn pl m.Block sretPtr
            (some ({ st with identityOwn := c1, identityPeers := c2, sessions := c3 }, [])) ∗
            ptsToUninit storesPtr 320 ∗
            (ptsToUninit callPtr 56 ∗ ptsTo inputPtr dqIn input ∗
              CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
              openatCap ∗ fsTreeOwn dqFs tree) ∗ m.Heap pa' sa')) ?_
      exact sepConj_mono_right _ (pack_runSpecPost_ok m hpa' hsa')

private theorem run_b22_recv_some_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv abortPre : SepProp} [SepPersistent ctx] {ab : AllocaId → BitVec 64}
    (m : MallocngIface onExit pl) {F : ShaCompress} {K : MlKem}
    (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (ext : CliExtProtocol onExit pl ctx m F K ops abortPre)
    (hrm : CliHrmContracts onExit pl ctx m hops abortEnv)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (sretPtr callPtr storesPtr inputPtr nextPtr lPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (tree : FsTree)
    (rName lName : List (BitVec 8)) (rDev lDev : BitVec 8)
    (st : StoresState) (input tape : List (BitVec 8))
    (lCap paCur saCur physAvail slotsAvail : Nat) (padMe7 : List (BitVec 8))
    (hAb : RunAbOk (16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed +
      ops.callStack + hops.hrmStack) ab)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores_nz : storesPtr ≠ 0#64) (hstores_al : storesPtr.toNat % 8 = 0)
    (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hin_bnd : inputPtr.toNat + input.length ≤ 2 ^ 64)
    (hin_cap : input.length ≤ 2097152)
    (hme : resolveOwnAddress? tree.entries st.identityOwn = some (lName, lDev))
    (hRecvDom :
      match (generalizing := false) input with
      | 2#8 :: body =>
        ops.signalMsgTryFromDom body ∧
        ∀ sm, ops.signalMsgTryFromEval body = .ok sm →
          hops.decSignalDom tree sm rName rDev lName lDev
            st.identityOwn st.identityPeers st.sessions tape
      | 3#8 :: body =>
        ops.allowPksmTryFrom ∧
        ∀ pm, pksmParse body = some pm →
          hops.decPrekeyDom tree pm rName rDev lName lDev
            st.identityOwn st.identityPeers st.signed
            st.kyberOneTime st.kyberLastResort st.oneTime st.sessions tape
      | _ => True)
    (hPanicFs : (cliRunEvalWith ops hops tree.entries (.recv rName rDev) st input tape).isPanic = true → dqFs = .full)
    (hpReq : cliRunPhys ops hops input.length ≤ physAvail)
    (hsReq : cliRunSlots ops hops input.length ≤ slotsAvail)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64)
    (hlBnd : lPtr.toNat + lCap ≤ 2 ^ 64) (hpadMe7 : padMe7.length = 7)
    (hpa : physAvail - DIR_GET_PHYS - 1200040 ≤ paCur)
    (hsa : slotsAvail - DIR_GET_SLOTS - 32 ≤ saCur) :
    let maxCallee := 16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed +
      ops.callStack + hops.hrmStack
    let res := cliRunEvalWith ops hops tree.entries (.recv rName rDev) st input tape
    let retPost : List Val → SepProp := fun _ =>
      |==> (ptsToUninit (ab 0) 10736 ∗
        RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape tree input
          (physAvail - cliRunPhys ops hops input.length)
          (slotsAvail - cliRunSlots ops hops input.length) res)
    let tailPost : List Val → SepProp := fun _ =>
      |==> RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape tree input
        (physAvail - cliRunPhys ops hops input.length)
        (slotsAvail - cliRunSlots ops hops input.length) res
    (ctx ∗ ptsToUninit (ab 0) 464 ∗
      ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
      ptsToUninit (ab 0 + 480#64) 10256 ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      ptsToUninit sretPtr 344 ∗ CliCallOwn m.Block callPtr .full (.recv rName rDev) ∗
      StoresOwn pl m.Block storesPtr .full st ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap paCur saCur ∗
      ptsTo inputPtr dqIn input ∗ CoinsState pl dqTape nextPtr tape ∗
      CliHwStorageInv pl ∗ (if res.isPanic then abortEnv else emp)) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 22
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
         Val.int .w64 callPtr, Val.int .w64 inputPtr, Val.int .w64 (BitVec.ofNat 64 input.length),
         Val.int .w64 (ab 0 + 10736#64), Val.int .w64 lPtr] := by
  intro maxCallee res retPost tailPost
  let recvEval : HrmEval (StoresState × List (BitVec 8)) :=
    match (generalizing := false) input with
    | [] => .err
    | tagB :: body =>
      if tagB = 2#8 then
        match ops.signalMsgTryFromEval body with
        | .error _ => .err
        | .ok sm =>
          match hops.decSignalEval tree.entries sm rName rDev lName lDev
              st.identityOwn st.identityPeers st.sessions tape with
          | .panic => .panic
          | .err => .err
          | .ok (pt, c1, c2, c3) =>
            .ok ({ st with identityOwn := c1, identityPeers := c2, sessions := c3 }, pt)
      else if tagB = 3#8 then
        match pksmParse body with
        | none => .err
        | some pm =>
          match hops.decPrekeyEval tree.entries pm rName rDev lName lDev
              st.identityOwn st.identityPeers st.signed
              st.kyberOneTime st.kyberLastResort st.oneTime st.sessions tape with
          | .panic => .panic
          | .err => .err
          | .ok (pt, c1, c2, c4, c5, c6, c7) =>
            .ok ({ st with
              identityOwn := c1, identityPeers := c2,
              kyberOneTime := c4, kyberLastResort := c5,
              oneTime := c6, sessions := c7 }, pt)
      else .err
  have hResEq : res = recvEval := by
    have hL : res =
        match (generalizing := false) input with
        | 2#8 :: body =>
          match ops.signalMsgTryFromEval body with
          | .error _ => .err
          | .ok sm =>
            match hops.decSignalEval tree.entries sm rName rDev lName lDev
                st.identityOwn st.identityPeers st.sessions tape with
            | .panic => .panic
            | .err => .err
            | .ok (pt, cIdOwn, cIdPeers, cSess) =>
              .ok ({ st with identityOwn := cIdOwn, identityPeers := cIdPeers, sessions := cSess }, pt)
        | 3#8 :: body =>
          match pksmParse body with
          | none => .err
          | some pm =>
            match hops.decPrekeyEval tree.entries pm rName rDev lName lDev
                st.identityOwn st.identityPeers st.signed
                st.kyberOneTime st.kyberLastResort st.oneTime st.sessions tape with
            | .panic => .panic
            | .err => .err
            | .ok (pt, cIdOwn, cIdPeers, cKpkOt, cKpkLr, cOpk, cSess) =>
              .ok ({ st with
                identityOwn := cIdOwn, identityPeers := cIdPeers,
                kyberOneTime := cKpkOt, kyberLastResort := cKpkLr,
                oneTime := cOpk, sessions := cSess }, pt)
        | _ => .err := by
      dsimp only [res, cliRunEvalWith]; rw [hme]; rfl
    rw [hL]; dsimp only [recvEval]
    cases input with
    | nil => rfl
    | cons b body =>
      by_cases h2 : b = 2#8
      · subst h2; rfl
      · by_cases h3 : b = 3#8
        · subst h3; simp [h2]
        · simp [h2, h3]
  have hPanicEq : res.isPanic =
      (match (generalizing := false) input with
       | [] => false
       | tagB :: body =>
         if tagB = 2#8 then
           match ops.signalMsgTryFromEval body with
           | .error _ => false
           | .ok sm => (hops.decSignalEval tree.entries sm rName rDev lName lDev
               st.identityOwn st.identityPeers st.sessions tape).isPanic
         else if tagB = 3#8 then
           match pksmParse body with
           | none => false
           | some pm => (hops.decPrekeyEval tree.entries pm rName rDev lName lDev
               st.identityOwn st.identityPeers st.signed
               st.kyberOneTime st.kyberLastResort st.oneTime st.sessions tape).isPanic
         else false) := by
    rw [hResEq]; dsimp only [recvEval]
    cases input with
    | nil => rfl
    | cons b body =>
      by_cases h2 : b = 2#8
      · subst h2; simp only [↓reduceIte]
        cases ops.signalMsgTryFromEval body with
        | error _ => rfl
        | ok sm =>
          dsimp only
          cases hops.decSignalEval tree.entries sm rName rDev lName lDev
              st.identityOwn st.identityPeers st.sessions tape with
          | panic | err => rfl
          | ok v => rcases v with ⟨_, _, _, _⟩; rfl
      · by_cases h3 : b = 3#8
        · subst h3; simp only [h2, ↓reduceIte]
          cases pksmParse body with
          | none => rfl
          | some pm =>
            dsimp only
            cases hops.decPrekeyEval tree.entries pm rName rDev lName lDev
                st.identityOwn st.identityPeers st.signed
                st.kyberOneTime st.kyberLastResort st.oneTime st.sessions tape with
            | panic | err => rfl
            | ok v => rcases v with ⟨_, _, _, _, _, _, _⟩; rfl
        · simp [h2, h3]; rfl
  have hDom' :
      match (generalizing := false) input with
      | [] => True
      | tagB :: body =>
        if tagB = 2#8 then
          ops.signalMsgTryFromDom body ∧
          ∀ sm, ops.signalMsgTryFromEval body = .ok sm →
            hops.decSignalDom tree sm rName rDev lName lDev
              st.identityOwn st.identityPeers st.sessions tape
        else if tagB = 3#8 then
          ops.allowPksmTryFrom ∧
          ∀ pm, pksmParse body = some pm →
            hops.decPrekeyDom tree pm rName rDev lName lDev
              st.identityOwn st.identityPeers st.signed
              st.kyberOneTime st.kyberLastResort st.oneTime st.sessions tape
        else True := by
    cases input with
    | nil => exact trivial
    | cons b body =>
      by_cases h2 : b = 2#8
      · subst h2; simpa using hRecvDom
      · by_cases h3 : b = 3#8
        · subst h3; simpa using hRecvDom
        · simp [h2, h3]
  have ⟨hPhysR, hSlotsR, hPhysFl, hSlotsFl⟩ :=
    cliRun_recv_budget_ok ops hops input.length physAvail slotsAvail paCur saCur hpReq hsReq hpa hsa
  refine Entails.trans (by sep_perm :
    _ ⊢ CliCallOwn m.Block callPtr .full (.recv rName rDev) ∗ _) ?_
  refine run_b22_dispatch_recv_ok m.Block storesPtr sretPtr (BitVec.ofNat 64 lCap) callPtr
    inputPtr (BitVec.ofNat 64 input.length) lPtr rName rDev _ fun tail16 _ htail16 => ?_
  have hAbSplit := ab0_recv_some_split (ab 0)
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0) 464 ∗ ptsToUninit (ab 0 + 480#64) 10256) ∗ _) ?_
  rw [hAbSplit, hPanicEq]
  refine Entails.trans (by sep_perm :
    _ ⊢ CliAddressOwn m.Block (callPtr + 8#64) .full rName rDev ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      ptsTo inputPtr dqIn input ∗
      StoresOwn pl m.Block storesPtr .full st ∗
      CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap paCur saCur ∗
      (if (match (generalizing := false) input with
           | [] => false
           | tagB :: body =>
             if tagB = 2#8 then
               match ops.signalMsgTryFromEval body with
               | .error _ => false
               | .ok sm => (hops.decSignalEval tree.entries sm rName rDev lName lDev
                   st.identityOwn st.identityPeers st.sessions tape).isPanic
             else if tagB = 3#8 then
               match pksmParse body with
               | none => false
               | some pm => (hops.decPrekeyEval tree.entries pm rName rDev lName lDev
                   st.identityOwn st.identityPeers st.signed
                   st.kyberOneTime st.kyberLastResort st.oneTime st.sessions tape).isPanic
             else false)
        then abortEnv else emp) ∗
      ptsToUninit sretPtr 344 ∗
      ptsToUninit (ab 0) 40 ∗
      ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
      ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 544#64) 32 ∗
      ptsToUninit (ab 0 + 608#64) 32 ∗ ptsToUninit (ab 0 + 672#64) 40 ∗
      ptsToUninit (ab 0 + 800#64) 48 ∗ ptsToUninit (ab 0 + 896#64) 16 ∗
      ptsToUninit (ab 0 + 992#64) 240 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
      ptsToUninit (ab 0 + 5968#64) 232 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗
      (ptsToU64 callPtr .full (speTagBaseWord + 3#64) ∗ ptsTo (callPtr + 40#64) .full tail16 ∗
        ptsToUninit (ab 0 + 40#64) 424 ∗ ptsToUninit (ab 0 + 480#64) 40 ∗
        ptsToUninit (ab 0 + 576#64) 32 ∗ ptsToUninit (ab 0 + 640#64) 32 ∗
        ptsToUninit (ab 0 + 712#64) 88 ∗ ptsToUninit (ab 0 + 848#64) 48 ∗
        ptsToUninit (ab 0 + 912#64) 80 ∗ ptsToUninit (ab 0 + 1576#64) 4392 ∗
        ptsToUninit (ab 0 + 6200#64) 2936 ∗ ptsToUninit (ab 0 + 9184#64) 1552 ∗ ctx)) ?_
  refine run_b62_recv_some_ok m ops hops ext.signal_msg_try_from_ok ext.pksm_try_from_ok
    hrm.decrypt_signal_ok hrm.decrypt_prekey_ok
    sretPtr callPtr storesPtr inputPtr nextPtr lPtr lCap paCur saCur padMe7
    dqIn dqFs dqTape tree rName rDev lName lDev st input tape _
    hpl hctx hrt hm hAb hsret hstores_nz hstores_al hstores hin_bnd hin_cap
    hlLe hl63 hlNe hlBnd hpadMe7 (by dsimp only [maxCallee]; omega)
    hDom' (fun h => hPanicFs (by rw [hPanicEq]; cases input <;> exact h)) hPhysR hSlotsR ?_
  suffices hGoal :
      match (generalizing := false) recvEval with
      | .panic => True
      | .err =>
        ∀ (pa' sa' : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
          paCur - (ops.tryFromPhys + hops.hrmPhys (input.length - 1)) ≤ pa' →
          saCur - (ops.tryFromSlots + hops.hrmSlots (input.length - 1)) ≤ sa' →
          (CliRunResultOwn pl m.Block sretPtr none ∗
            ptsTo inputPtr dqIn input ∗
            CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
            openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa' ∗
            ptsToUninit (callPtr + 8#64) 32 ∗ ptsToUninit storesPtr 320 ∗
            ptsToUninit (ab 0) 40 ∗
            ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
            ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 544#64) 32 ∗
            ptsToUninit (ab 0 + 608#64) 32 ∗ ptsToUninit (ab 0 + 672#64) 40 ∗
            ptsToUninit (ab 0 + 800#64) 48 ∗ ptsToUninit (ab 0 + 896#64) 16 ∗
            ptsToUninit (ab 0 + 992#64) 240 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
            ptsToUninit (ab 0 + 5968#64) 232 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗
            (ptsToU64 callPtr .full (speTagBaseWord + 3#64) ∗ ptsTo (callPtr + 40#64) .full tail16 ∗
              ptsToUninit (ab 0 + 40#64) 424 ∗ ptsToUninit (ab 0 + 480#64) 40 ∗
              ptsToUninit (ab 0 + 576#64) 32 ∗ ptsToUninit (ab 0 + 640#64) 32 ∗
              ptsToUninit (ab 0 + 712#64) 88 ∗ ptsToUninit (ab 0 + 848#64) 48 ∗
              ptsToUninit (ab 0 + 912#64) 80 ∗ ptsToUninit (ab 0 + 1576#64) 4392 ∗
              ptsToUninit (ab 0 + 6200#64) 2936 ∗ ptsToUninit (ab 0 + 9184#64) 1552 ∗ ctx)) ⊢ retPost []
      | .ok (st', pt) =>
        ∀ (pa' sa' : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
          paCur - (ops.tryFromPhys + hops.hrmPhys (input.length - 1)) ≤ pa' →
          saCur - (ops.tryFromSlots + hops.hrmSlots (input.length - 1)) ≤ sa' →
          (CliRunResultOwn pl m.Block sretPtr (some (st', pt)) ∗
            ptsTo inputPtr dqIn input ∗
            CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
            openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa' ∗
            ptsToUninit (callPtr + 8#64) 32 ∗ ptsToUninit storesPtr 320 ∗
            ptsToUninit (ab 0) 40 ∗
            ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
            ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 544#64) 32 ∗
            ptsToUninit (ab 0 + 608#64) 32 ∗ ptsToUninit (ab 0 + 672#64) 40 ∗
            ptsToUninit (ab 0 + 800#64) 48 ∗ ptsToUninit (ab 0 + 896#64) 16 ∗
            ptsToUninit (ab 0 + 992#64) 240 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
            ptsToUninit (ab 0 + 5968#64) 232 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗
            (ptsToU64 callPtr .full (speTagBaseWord + 3#64) ∗ ptsTo (callPtr + 40#64) .full tail16 ∗
              ptsToUninit (ab 0 + 40#64) 424 ∗ ptsToUninit (ab 0 + 480#64) 40 ∗
              ptsToUninit (ab 0 + 576#64) 32 ∗ ptsToUninit (ab 0 + 640#64) 32 ∗
              ptsToUninit (ab 0 + 712#64) 88 ∗ ptsToUninit (ab 0 + 848#64) 48 ∗
              ptsToUninit (ab 0 + 912#64) 80 ∗ ptsToUninit (ab 0 + 1576#64) 4392 ∗
              ptsToUninit (ab 0 + 6200#64) 2936 ∗ ptsToUninit (ab 0 + 9184#64) 1552 ∗ ctx)) ⊢ retPost [] by
    cases input <;> (dsimp only [recvEval] at hGoal ⊢; exact hGoal)
  clear hPanicEq hDom'
  revert hResEq
  generalize recvEval = rv
  intro hResEq
  cases rv with
  | panic => exact trivial
  | err =>
    intro pa' sa' np' tp' hpa' hsa'
    dsimp only [retPost]; rw [hResEq]
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToUninit (ab 0) 40 ∗ ptsToUninit (ab 0 + 40#64) 424) ∗
          (ptsToUninit (ab 0 + 480#64) 40 ∗ ptsToUninit (ab 0 + 520#64) 24 ∗
            ptsToUninit (ab 0 + 544#64) 32 ∗ ptsToUninit (ab 0 + 576#64) 32 ∗
            ptsToUninit (ab 0 + 608#64) 32 ∗ ptsToUninit (ab 0 + 640#64) 32 ∗
            ptsToUninit (ab 0 + 672#64) 40 ∗ ptsToUninit (ab 0 + 712#64) 88 ∗
            ptsToUninit (ab 0 + 800#64) 48 ∗ ptsToUninit (ab 0 + 848#64) 48 ∗
            ptsToUninit (ab 0 + 896#64) 16 ∗ ptsToUninit (ab 0 + 912#64) 80 ∗
            ptsToUninit (ab 0 + 992#64) 240 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
            ptsToUninit (ab 0 + 1576#64) 4392 ∗ ptsToUninit (ab 0 + 5968#64) 232 ∗
            ptsToUninit (ab 0 + 6200#64) 2936 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗
            ptsToUninit (ab 0 + 9184#64) 1552)) ∗ _) ?_
    rw [← hAbSplit]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0) 464 ∗
          ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
          ptsToUninit (ab 0 + 480#64) 10256) ∗
        (ptsToU64 callPtr .full (speTagBaseWord + 3#64) ∗
          ptsToUninit (callPtr + 8#64) 32 ∗ ptsTo (callPtr + 40#64) .full tail16) ∗ _) ?_
    refine Entails.trans (sepConj_mono (bupd_rejoin_ab0_464 (ab 0) lName.length lDev padMe7 hpadMe7)
      (sepConj_mono_left _ (bupd_rejoin_call56 callPtr _ tail16 htail16))) ?_
    refine bupd_elim_l (Entails.trans (by sep_perm :
      _ ⊢ |==> ptsToUninit callPtr 56 ∗ _) (bupd_elim_l (Entails.trans ?_ (bupd_intro _))))
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0) 10736 ∗
        (CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit storesPtr 320 ∗
          (ptsToUninit callPtr 56 ∗ ptsTo inputPtr dqIn input ∗
            CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
            openatCap ∗ fsTreeOwn dqFs tree) ∗ m.Heap pa' sa')) ∗ ctx) ?_
    exact Entails.trans (sepConj_mono_left _ (sepConj_mono_right _
      (pack_runSpecPost_err m (by omega) (by omega)))) (AtomSep.sepConj_elim_left _ _)
  | ok val =>
    rcases val with ⟨st', pt⟩
    intro pa' sa' np' tp' hpa' hsa'
    dsimp only [retPost]; rw [hResEq]
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToUninit (ab 0) 40 ∗ ptsToUninit (ab 0 + 40#64) 424) ∗
          (ptsToUninit (ab 0 + 480#64) 40 ∗ ptsToUninit (ab 0 + 520#64) 24 ∗
            ptsToUninit (ab 0 + 544#64) 32 ∗ ptsToUninit (ab 0 + 576#64) 32 ∗
            ptsToUninit (ab 0 + 608#64) 32 ∗ ptsToUninit (ab 0 + 640#64) 32 ∗
            ptsToUninit (ab 0 + 672#64) 40 ∗ ptsToUninit (ab 0 + 712#64) 88 ∗
            ptsToUninit (ab 0 + 800#64) 48 ∗ ptsToUninit (ab 0 + 848#64) 48 ∗
            ptsToUninit (ab 0 + 896#64) 16 ∗ ptsToUninit (ab 0 + 912#64) 80 ∗
            ptsToUninit (ab 0 + 992#64) 240 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
            ptsToUninit (ab 0 + 1576#64) 4392 ∗ ptsToUninit (ab 0 + 5968#64) 232 ∗
            ptsToUninit (ab 0 + 6200#64) 2936 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗
            ptsToUninit (ab 0 + 9184#64) 1552)) ∗ _) ?_
    rw [← hAbSplit]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0) 464 ∗
          ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
          ptsToUninit (ab 0 + 480#64) 10256) ∗
        (ptsToU64 callPtr .full (speTagBaseWord + 3#64) ∗
          ptsToUninit (callPtr + 8#64) 32 ∗ ptsTo (callPtr + 40#64) .full tail16) ∗ _) ?_
    refine Entails.trans (sepConj_mono (bupd_rejoin_ab0_464 (ab 0) lName.length lDev padMe7 hpadMe7)
      (sepConj_mono_left _ (bupd_rejoin_call56 callPtr _ tail16 htail16))) ?_
    refine bupd_elim_l (Entails.trans (by sep_perm :
      _ ⊢ |==> ptsToUninit callPtr 56 ∗ _) (bupd_elim_l (Entails.trans ?_ (bupd_intro _))))
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0) 10736 ∗
        (CliRunResultOwn pl m.Block sretPtr (some (st', pt)) ∗ ptsToUninit storesPtr 320 ∗
          (ptsToUninit callPtr 56 ∗ ptsTo inputPtr dqIn input ∗
            CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
            openatCap ∗ fsTreeOwn dqFs tree) ∗ m.Heap pa' sa')) ∗ ctx) ?_
    exact Entails.trans (sepConj_mono_left _ (sepConj_mono_right _
      (pack_runSpecPost_ok m (by omega) (by omega)))) (AtomSep.sepConj_elim_left _ _)

/-! ## 5. Public Whole-Function `libsignal_cli::run` Contracts -/

/-- `libsignal_cli::run` (`0-sorry`, layout-independent over `CliAllPlacement`, parameterized by
`ops.signalMsgTryFromDom` / `ops.signalMsgTryFromEval` / `ops.allowPksmTryFrom`). -/
theorem cli_run_with_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (ext : CliExtProtocol onExit pl ctx m F K ops abortPre) (deps : CliMainRunLeafDeps onExit pl ctx m)
    (hrm : CliHrmContracts onExit pl ctx m hops abortEnv)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (tree : FsTree)
    (call : CliCallVal) (st : StoresState) (input tape : List (BitVec 8))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr cliRunAtom.id) ctx
      (cliRunSpec m (cliRunBoundedDomWith ops hops) (cliRunEvalWith ops hops) (cliRunPhys ops hops)
        (cliRunSlots ops hops) (cliRunStack m ops hops) abortEnv
        sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape
        tree call st input tape physAvail slotsAvail) :=
  cli_run_entry_ok m ops hops deps hpl hctx hrt hm (cliRunBoundedDomWith ops hops)
    (fun _ _ _ _ _ h => h) sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape
    tree call st input tape physAvail slotsAvail
    fun ab lName lDev lCap lPtr padMe7 paCur saCur hAb _ _ hsret _ _ _ hstores_nz hstores_al hstores
      hin_bnd _ hPanicFs hdom hpReq hsReq hme hlLe hl63 hlNe hlBnd hpadMe7 hpa hsa => by
      cases call with
      | keygen _ _ _ => exact False.elim hdom.2.2
      | init rName rDev bundleDir =>
        have hD := hdom.2.2; dsimp only at hD; rw [hme] at hD
        exact run_b22_init_some_ok m ops hops ext deps hrm hpl hctx hrt hm
          sretPtr callPtr storesPtr inputPtr nextPtr lPtr dqIn dqFs dqTape tree
          rName bundleDir lName rDev lDev st input tape lCap paCur saCur physAvail slotsAvail padMe7
          hAb hsret hstores_nz hstores_al hstores hme hD.1 hD.2 hpReq hsReq
          hlLe hl63 hlNe hlBnd hpadMe7 hpa hsa
      | send rName rDev =>
        have hD := hdom.2.2; dsimp only at hD; rw [hme] at hD
        exact run_b22_send_some_ok m ops hops hrm.encrypt_ok hpl hctx hrt hm
          sretPtr callPtr storesPtr inputPtr nextPtr lPtr dqIn dqFs dqTape tree
          rName lName rDev lDev st input tape lCap paCur saCur physAvail slotsAvail padMe7
          hAb hsret hstores_nz hstores_al hstores hin_bnd hdom.1 hme hD.1 hD.2 hPanicFs
          hpReq hsReq hlLe hl63 hlNe hlBnd hpadMe7 hpa hsa
      | recv rName rDev =>
        have hD := hdom.2.2; dsimp only at hD; rw [hme] at hD; dsimp only at hD
        exact run_b22_recv_some_ok m ops hops ext hrm hpl hctx hrt hm
          sretPtr callPtr storesPtr inputPtr nextPtr lPtr dqIn dqFs dqTape tree
          rName lName rDev lDev st input tape lCap paCur saCur physAvail slotsAvail padMe7
          hAb hsret hstores_nz hstores_al hstores hin_bnd hdom.1 hme hD hPanicFs
          hpReq hsReq hlLe hl63 hlNe hlBnd hpadMe7 hpa hsa

/-- Send-only `libsignal_cli::run` (`0-sorry`, no `CliExtProtocol`, no `Handshake*`, no
`RatchetDecrypt*`, no `mainAtom`, no ML-KEM). -/
theorem cli_run_send_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (deps : CliMainRunLeafDeps onExit pl ctx m)
    (henc : ∀ sr pp rp lp sp ip np dp dr dl df dt dsp tr pt rn rd ln ld c1 c2 c3 tp pa sa,
      AbiCallOk onExit (pl.symAddr ratchetEncryptSym) ctx
        (ratchetEncryptSpec m hops abortEnv sr pp rp lp sp ip np dp dr dl df dt dsp
          tr pt rn rd ln ld c1 c2 c3 tp pa sa))
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (tree : FsTree)
    (call : CliCallVal) (st : StoresState) (input tape : List (BitVec 8))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr cliRunAtom.id) ctx
      (cliRunSpec m (cliRunSendBoundedDom hops) (cliRunEval hops) (cliRunPhys ops hops)
        (cliRunSlots ops hops) (cliRunStack m ops hops) abortEnv
        sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape
        tree call st input tape physAvail slotsAvail) := by
  cases call with
  | send rName rDev =>
    exact cli_run_entry_ok m ops hops deps hpl hctx hrt hm (cliRunSendBoundedDom hops)
      (fun _ _ _ _ _ h => by
        rcases h with ⟨⟨_, _, rfl⟩, hcap, hdom⟩
        exact ⟨hcap, hdom⟩)
      sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape
      tree (.send rName rDev) st input tape physAvail slotsAvail
      fun ab lName lDev lCap lPtr padMe7 paCur saCur hAb _ _ hsret _ _ _ hstores_nz hstores_al hstores
        hin_bnd _ hPanicFs hdom hpReq hsReq hme hlLe hl63 hlNe hlBnd hpadMe7 hpa hsa => by
        have hD := hdom.2.2.2; dsimp only at hD; rw [hme] at hD
        exact run_b22_send_some_ok m ops hops henc hpl hctx hrt hm
          sretPtr callPtr storesPtr inputPtr nextPtr lPtr dqIn dqFs dqTape tree
          rName lName rDev lDev st input tape lCap paCur saCur physAvail slotsAvail padMe7
          hAb hsret hstores_nz hstores_al hstores hin_bnd hdom.2.1 hme hD.1 hD.2 hPanicFs
          hpReq hsReq hlLe hl63 hlNe hlBnd hpadMe7 hpa hsa
  | keygen _ _ _ | init _ _ _ | recv _ _ =>
    apply AbiCallOk.of_exact_stack; intro _ _
    dsimp only [cliRunSpec, cliRunSendBoundedDom]
    refine AtomSep.Reaches.assert_pure (φ := False) ?_ False.elim
    refine Entails.trans (AtomSep.sepConj_elim_right _ _)
      (Entails.trans (AtomSep.sepConj_elim_right _ _)
        (Entails.trans (AtomSep.sepConj_elim_right _ _)
          (Entails.trans (AtomSep.sepConj_elim_left _ _)
            (AtomSep.pure_elim fun h => AtomSep.pure_intro (by
              rcases h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 with ⟨_, _, hc⟩; cases hc)))))

/-- `libsignal_cli::run` (`0-sorry`, layout-independent over `CliAllPlacement`) specialized to
clean `SignalMessage::try_from` / `PreKeySignalMessage::try_from`. -/
theorem cli_run_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (ext : CliExtProtocol onExit pl ctx m F K ops abortPre) (deps : CliMainRunLeafDeps onExit pl ctx m)
    (hrm : CliHrmContracts onExit pl ctx m hops abortEnv)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (tree : FsTree)
    (call : CliCallVal) (st : StoresState) (input tape : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (htfDom : ∀ bs, ops.signalMsgTryFromDom bs := by intro _; trivial)
    (htfEval : ops.signalMsgTryFromEval = SignalMessage.tryFrom protoSignalCodec := by rfl)
    (hpksm : ops.allowPksmTryFrom := by trivial) :
    AbiCallOk onExit (pl.atomAddr cliRunAtom.id) ctx
      (cliRunSpec m (cliRunBoundedDom hops) (cliRunEval hops) (cliRunPhys ops hops)
        (cliRunSlots ops hops) (cliRunStack m ops hops) abortEnv
        sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape
        tree call st input tape physAvail slotsAvail) := by
  have hev := cliRunEvalWith_eq (ops := ops) (hops := hops) htfEval
  rw [← hev]
  refine AbiCallOk.conseq
    (spec := cliRunSpec m (cliRunBoundedDomWith ops hops) (cliRunEvalWith ops hops)
      (cliRunPhys ops hops) (cliRunSlots ops hops) (cliRunStack m ops hops) abortEnv
      sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape
      tree call st input tape physAvail slotsAvail)
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl)
    (cli_run_with_ok m ops hops ext deps hrm hpl hctx hrt hm
      sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape tree call st input tape physAvail slotsAvail)
  dsimp only [cliRunSpec]
  exact sepConj_mono_left _ (AtomSep.pure_elim fun
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, ⟨hcap, hdom⟩, h19, h20⟩ =>
    AtomSep.pure_intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      ⟨hcap, cliRunDom_to_with htfDom htfEval hpksm hdom⟩, h19, h20⟩)

/-- Symbol-addressed `libsignal_cli::run` wrapper (parametric `try_from` hooks). -/
theorem cli_run_with_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv abortPre : SepProp} [SepPersistent ctx] {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr cliRunAtom.id)
    (m : MallocngIface onExit pl) {F : ShaCompress} {K : MlKem}
    (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (ext : CliExtProtocol onExit pl ctx m F K ops abortPre) (deps : CliMainRunLeafDeps onExit pl ctx m)
    (hrm : CliHrmContracts onExit pl ctx m hops abortEnv)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (tree : FsTree)
    (call : CliCallVal) (st : StoresState) (input tape : List (BitVec 8))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (cliRunSpec m (cliRunBoundedDomWith ops hops) (cliRunEvalWith ops hops) (cliRunPhys ops hops)
        (cliRunSlots ops hops) (cliRunStack m ops hops) abortEnv
        sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape
        tree call st input tape physAvail slotsAvail) := by
  rw [hsym]
  exact cli_run_with_ok m ops hops ext deps hrm hpl hctx hrt hm
    sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape tree call st input tape physAvail slotsAvail

/-- Symbol-addressed `libsignal_cli::run` wrapper. -/
theorem cli_run_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv abortPre : SepProp} [SepPersistent ctx] {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr cliRunAtom.id)
    (m : MallocngIface onExit pl) {F : ShaCompress} {K : MlKem}
    (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (ext : CliExtProtocol onExit pl ctx m F K ops abortPre) (deps : CliMainRunLeafDeps onExit pl ctx m)
    (hrm : CliHrmContracts onExit pl ctx m hops abortEnv)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (tree : FsTree)
    (call : CliCallVal) (st : StoresState) (input tape : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (htfDom : ∀ bs, ops.signalMsgTryFromDom bs := by intro _; trivial)
    (htfEval : ops.signalMsgTryFromEval = SignalMessage.tryFrom protoSignalCodec := by rfl)
    (hpksm : ops.allowPksmTryFrom := by trivial) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (cliRunSpec m (cliRunBoundedDom hops) (cliRunEval hops) (cliRunPhys ops hops)
        (cliRunSlots ops hops) (cliRunStack m ops hops) abortEnv
        sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape
        tree call st input tape physAvail slotsAvail) := by
  rw [hsym]
  exact cli_run_ok m ops hops ext deps hrm hpl hctx hrt hm
    sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape tree call st input tape physAvail slotsAvail
    htfDom htfEval hpksm

end LibsignalBinary.Proofs.Cli.MainRun
