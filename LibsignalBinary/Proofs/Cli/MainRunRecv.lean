/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.MainRunRecv1
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.MainRunReloc2
import LibsignalBinary.Proofs.Cli.MainRunEpilogue
import LibsignalBinary.Proofs.Cli.MainRunRecv2
import LibsignalBinary.Proofs.Cli.MainRunRecv3

/-!
# `libsignal_cli::run` `Call::Recv` Top-Level Dispatcher (`Cli.MainRunRecv`)

Combines `MainRunRecv1` (`me = none` early exit + post-decrypt join), `MainRunRecv2`
(`wireWhisper` `2#8 :: body`), `MainRunRecv3` (`wirePrekey` `3#8 :: body`), and empty / invalid
wire-tag error exits (`+0x07a4..+0x2c84`) of `libsignal_cli::run` (`cliRunAtom`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunRecv

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails Reaches ReachesAt
  MachineRegs regsOwn StackBelow emp ptsTo ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append ptsToUninit_add fdCredit fsEntries)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn StoresState StoresOwn CliCallOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_storesDrop
  CliHrmModelOps CliHrmContracts cliRunAtom)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (reaches_bind_framed reaches_forget_ptsTo reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.MainRunDefs (resolveOwnAddress? cliRunDom cliRunEval
  cliRunPhys cliRunSlots VecU8Tail)
open LibsignalBinary.Proofs.Cli.MainRunReloc2 (cliAddr_detach_qpair reaches_open_cliAddr_raw)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (RunSimdSaved RunSpecPost RunPassthroughFrame
  pack_runSpecPost_err reaches_vecTail_to_raw)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue (run_err_cleanup_0fec_at)
open LibsignalBinary.Proofs.Cli.MainRunRecv1 (cliAddr_reattach_stp reaches_forget_u64_2 reaches_reclaim_call56)
open LibsignalBinary.Proofs.Cli.MainRunRecv2 (run_recv_signal_07e0_at)
open LibsignalBinary.Proofs.Cli.MainRunRecv3 (run_recv_prekey_0984_at)
attribute [local irreducible] CliHwStorageInv

/-! ## 1. `Call::Recv` Stack-Frame Carve, Merge, & Wire-Tag Helpers -/

private theorem reaches_merge_uninit2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (a b : BitVec 64) (m n : Nat)
    (h : m + n ≤ 2 ^ 64) (hb : a + BitVec.ofNat 64 m = b)
    (hperm : P ⊢ (ptsToUninit a m ∗ ptsToUninit b n) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit a (m + n) ∗ R) post) : Reaches onExit pc P post := by
  subst hb; exact reaches_merge_uninit a m n h hperm hk

private def RecvFrameGap (spF : BitVec 64) : SepProp :=
  ptsToUninit (spF + 40#64) (0x1d0 - 40) ∗
  ptsToUninit (spF + 0x1e0#64) 0x28 ∗
  ptsToUninit (spF + 0x240#64) 0x20 ∗
  ptsToUninit (spF + 0x280#64) 0x20 ∗
  ptsToUninit (spF + 0x2c8#64) 0x58 ∗
  ptsToUninit (spF + 0x350#64) 0x30 ∗
  ptsToUninit (spF + 0x390#64) 0x50 ∗
  ptsToUninit (spF + 0x628#64) 0x1128 ∗
  ptsToUninit (spF + 0x1838#64) 0xb78 ∗
  ptsToUninit (spF + 0x23e0#64) 1552

private theorem carve_recv_frame (spF : BitVec 64) :
    (ptsToUninit spF 0x1d0 ∗ ptsToUninit (spF + 0x1e0#64) (10736 - 0x1e0)) ⊢
      ptsToUninit spF 40 ∗ ptsToUninit (spF + 0x208#64) 24 ∗ ptsToUninit (spF + 0x220#64) 32 ∗
      ptsToUninit (spF + 0x260#64) 8 ∗ ptsToUninit (spF + 0x268#64) 8 ∗ ptsToUninit (spF + 0x270#64) 16 ∗
      ptsToUninit (spF + 0x2a0#64) 40 ∗ ptsToUninit (spF + 0x320#64) 48 ∗ ptsToUninit (spF + 0x380#64) 16 ∗
      ptsToUninit (spF + 0x3e0#64) 128 ∗ ptsToUninit (spF + 0x460#64) 112 ∗ ptsToUninit (spF + 0x4d0#64) 344 ∗
      ptsToUninit (spF + 0x1750#64) 232 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗ RecvFrameGap spF := by
  unfold RecvFrameGap
  rw [ptsToUninit_add (addr := spF) (m := 40) (n := 0x1d0 - 40) (by decide),
      ptsToUninit_add (addr := spF + 0x1e0#64) (m := 0x28) (n := 10736 - 0x208) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x208#64) (m := 24) (n := 10736 - 0x220) (by decide),
      ptsToUninit_add (m := 32) (n := 10736 - 0x240) (by decide),
      ptsToUninit_add (m := 0x20) (n := 10736 - 0x260) (by decide),
      ptsToUninit_add (m := 32) (n := 10736 - 0x280) (by decide),
      ptsToUninit_add (m := 0x20) (n := 10736 - 0x2a0) (by decide),
      ptsToUninit_add (m := 40) (n := 10736 - 0x2c8) (by decide),
      ptsToUninit_add (m := 0x58) (n := 10736 - 0x320) (by decide),
      ptsToUninit_add (m := 48) (n := 10736 - 0x350) (by decide),
      ptsToUninit_add (m := 0x30) (n := 10736 - 0x380) (by decide),
      ptsToUninit_add (m := 16) (n := 10736 - 0x390) (by decide),
      ptsToUninit_add (m := 0x50) (n := 10736 - 0x3e0) (by decide),
      ptsToUninit_add (m := 128) (n := 10736 - 0x460) (by decide),
      ptsToUninit_add (m := 112) (n := 10736 - 0x4d0) (by decide),
      ptsToUninit_add (m := 344) (n := 10736 - 0x628) (by decide),
      ptsToUninit_add (m := 0x1128) (n := 10736 - 0x1750) (by decide),
      ptsToUninit_add (m := 232) (n := 10736 - 0x1838) (by decide),
      ptsToUninit_add (m := 0xb78) (n := 10736 - 0x23b0) (by decide),
      ptsToUninit_add (m := 48) (n := 1552) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x260#64) (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := spF + 0x260#64) (m := 8) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem reaches_merge_recv_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (spF : BitVec 64)
    (hperm : P ⊢ (ptsToUninit spF 40 ∗ ptsToUninit (spF + 0x1d0#64) 16 ∗
      ptsToUninit (spF + 0x208#64) 24 ∗ ptsToUninit (spF + 0x220#64) 32 ∗
      ptsToUninit (spF + 0x260#64) 32 ∗ ptsToUninit (spF + 0x2a0#64) 40 ∗
      ptsToUninit (spF + 0x320#64) 48 ∗ ptsToUninit (spF + 0x380#64) 16 ∗
      ptsToUninit (spF + 0x3e0#64) 240 ∗ ptsToUninit (spF + 0x4d0#64) 344 ∗
      ptsToUninit (spF + 0x1750#64) 232 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗ RecvFrameGap spF) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit spF 10736 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [RecvFrameGap]
  refine reaches_merge_uninit spF 40 (0x1d0 - 40) (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x1d0 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x1e0 0x28 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x208 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x220 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x240 0x20 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x260 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x280 0x20 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x2a0 40 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x2c8 0x58 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x320 48 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x350 0x30 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x380 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x390 0x50 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x3e0 240 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x4d0 344 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x628 0x1128 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x1750 232 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x1838 0xb78 (by decide) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [Nat.reduceAdd]
  refine reaches_merge_uninit spF 0x23b0 48 (by decide) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [Nat.reduceAdd]
  refine reaches_merge_uninit spF 0x23e0 1552 (by decide) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [Nat.reduceAdd]; exact hk

/-! ## 2. `+0x07a4..+0x07c8` Prologue Move & `+0x0fec` Bad-Input Cleanup -/

private theorem run_recv_setup_07a4_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp) (rb0 rb : MachineRegs)
    (spF sretPtr callPtr storesPtr inputPtr lPtr : BitVec 64)
    (lCap inLen remCap : Nat) (qTail : BitVec 128) (rName : List (BitVec 8)) (rDev : BitVec 8)
    (hsp_al : spF.toNat % 16 = 0) (h220_bnd : (spF + 0x220#64).toNat + 32 ≤ 2 ^ 64) (hl63 : lCap < 2 ^ 63)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx23 : rb.x23 = inputPtr)
    (hx24 : rb.x24 = BitVec.ofNat 64 inLen) (hx25 : rb.x25 = callPtr)
    (hx26 : rb.x26 = spF + 0x4d0#64) (hx27 : rb.x27 = spF + 0x1750#64) (hx28 : rb.x28 = lPtr)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x07a4#64) (pl.atomAddr cliRunAtom.id + 0x07c8#64)
      (CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToU128 (spF + 0x1d0#64) .full qTail ∗ ptsToUninit (spF + 0x220#64) 32 ∗
        ptsToUninit (spF + 0x260#64) 8 ∗ ptsToUninit (spF + 0x268#64) 8 ∗
        ptsToUninit (spF + 0x270#64) 16 ∗ CliCallOwn block callPtr .full (.recv rName rDev))
      (∃ₛ rbS : MachineRegs,
        ⌜rbS.sp = spF ∧ rbS.x19 = storesPtr ∧ rbS.x20 = sretPtr ∧
          rbS.x21 = BitVec.ofNat 64 lCap ∧ rbS.x23 = inputPtr ∧
          rbS.x24 = BitVec.ofNat 64 inLen ∧ rbS.x26 = spF + 0x4d0#64 ∧
          rbS.x27 = spF + 0x1750#64 ∧ rbS.x28 = lPtr ∧ RunSimdSaved rb0 rbS⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbS ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x1d0#64) 16 ∗ CliAddressOwn block (spF + 0x220#64) .full rName rDev ∗
        ptsToU64 (spF + 0x260#64) .full (BitVec.ofNat 64 lCap) ∗
        ptsToU64 (spF + 0x268#64) .full lPtr ∗
        ptsToU128 (spF + 0x270#64) .full qTail ∗ ptsToUninit callPtr 56) := by
  unfold ReachesAt
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
                            x23 := inputPtr, x24 := BitVec.ofNat 64 inLen, x25 := callPtr,
                            x26 := spF + 0x4d0#64, x27 := spF + 0x1750#64, x28 := lPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx27 hx28
    rw [hsp, hx19, hx20, hx21, hx23, hx24, hx25, hx26, hx27, hx28]
  rw [hrb]; dsimp only [CliCallOwn]; sym_open_inv as ⟨tail16, _, htail16⟩
  sep_rw [cliAddr_detach_qpair block (callPtr + 8#64) rName rDev]; sym_open_inv as ⟨q0, q1, _, _⟩
  have hl_ne_neg1 : BitVec.ofNat 64 lCap + 1#64 ≠ 0#64 := by bv_omega
  sym_steps to 0x07b4; sym_branch hme_eq
  · exfalso; exact hl_ne_neg1 (beq_iff_eq.mp hme_eq)
  · refine reaches_reclaim_call56 callPtr (speTagBaseWord + 3#64) q0 q1 htail16 (by sep_frame; exact Entails.rfl) ?_
    sep_rw [cliAddr_reattach_stp block (dst := spF + 0x220#64) (name := rName) (dev := rDev) (q0 := q0) (q1 := q1) h220_bnd]
    sym_steps to 0x07c8
    refine reaches_forget_ptsTo (spF + 0x1d0#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
    dsimp only [ptsToU64, ptsToU128]; sym_bind_regs rbS; sym_pack_post [rbS]

/-! ## 3. Live `me = some (lName, lDev)` `Call::Recv` Arm (`+0x07a4..+0x2c84`) -/

set_option maxHeartbeats 400000 in
theorem run_recv_some_07a4_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (ext : CliExtProtocol onExit pl ctx m F K ops abortPre) (hrm : CliHrmContracts onExit pl ctx m hops abortEnv)
    (rb0 rb : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr : BitVec 64)
    (lCap : Nat) (qTail : BitVec 128) (padMe7 : List (BitVec 8))
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (st : StoresState) (input tape : List (BitVec 8))
    (paCur saCur physAvail slotsAvail remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (_hsret_nz : sretPtr ≠ 0#64) (_hsret_al : sretPtr.toNat % 8 = 0) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores_nz : storesPtr ≠ 0#64) (hstores_al : storesPtr.toNat % 8 = 0) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hin_bnd : inputPtr.toNat + input.length ≤ 2 ^ 64) (hin_lt : input.length < 2 ^ 30)
    (hin_cap : input.length ≤ 2097152)
    (hpadMe7 : padMe7.length = 7) (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63)
    (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hqTail : leBytes128 qTail = leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7))
    (hstack : 96 + m.freeStackNeed + ops.callStack + hops.hrmStack ≤ remCap)
    (hme : resolveOwnAddress? entries st.identityOwn = some (lName, lDev))
    (hdom : cliRunDom hops entries (.recv rName rDev) st input tape)
    (hdqFs : (cliRunEval hops entries (.recv rName rDev) st input tape).isPanic = true → dqFs = .full)
    (hpa_in : ops.tryFromPhys + hops.hrmPhys (input.length - 1) ≤ paCur)
    (hsa_in : ops.tryFromSlots + hops.hrmSlots (input.length - 1) ≤ saCur)
    (hpa_fl : physAvail - cliRunPhys ops hops input.length ≤ paCur - ops.tryFromPhys - hops.hrmPhys (input.length - 1))
    (hsa_fl : slotsAvail - cliRunSlots ops hops input.length ≤ saCur - ops.tryFromSlots - hops.hrmSlots (input.length - 1))
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx23 : rb.x23 = inputPtr)
    (hx24 : rb.x24 = BitVec.ofNat 64 input.length) (hx25 : rb.x25 = callPtr)
    (hx26 : rb.x26 = spF + 0x4d0#64) (hx27 : rb.x27 = spF + 0x1750#64) (hx28 : rb.x28 = lPtr)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x07a4#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit spF 0x1d0 ∗ ptsToU128 (spF + 0x1d0#64) .full qTail ∗
        ptsToUninit (spF + 0x1e0#64) (10736 - 0x1e0) ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsToUninit sretPtr 344 ∗ CliCallOwn m.Block callPtr .full (.recv rName rDev) ∗
        StoresOwn pl m.Block storesPtr .full st ∗ ptsTo inputPtr dqIn input ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗
        fsEntries dqFs entries ∗ m.Heap paCur saCur ∗
        (if (cliRunEval hops entries (.recv rName rDev) st input tape).isPanic then abortEnv else emp))
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗ ptsToUninit spF 10736 ∗
        RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input
          (physAvail - cliRunPhys ops hops input.length)
          (slotsAvail - cliRunSlots ops hops input.length)
          (cliRunEval hops entries (.recv rName rDev) st input tape)) := by
  unfold ReachesAt
  have h220_bnd : (spF + 0x220#64).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0x220#64 : BitVec 64).toNat = 0x220 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  sep_rw [carve_recv_frame spF]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_recv_setup_07a4_at m.Block rb0 rb spF sretPtr callPtr storesPtr inputPtr lPtr
      lCap input.length remCap qTail rName rDev hsp_al h220_bnd hl63
      hsp hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx27 hx28 hsimd) ?_
  sym_open_inv as ⟨rbS, hspS, hx19S, hx20S, hx21S, hx23S, hx24S, hx26S, hx27S, hx28S, hsimdS⟩
  have hrbS : rbS = { rbS with sp := spF, x19 := storesPtr, x20 := sretPtr, x21 := BitVec.ofNat 64 lCap,
                               x23 := inputPtr, x24 := BitVec.ofNat 64 input.length,
                               x26 := spF + 0x4d0#64, x27 := spF + 0x1750#64, x28 := lPtr } := by
    cases rbS; dsimp only at hspS hx19S hx20S hx21S hx23S hx24S hx26S hx27S hx28S
    rw [hspS, hx19S, hx20S, hx21S, hx23S, hx24S, hx26S, hx27S, hx28S]
  rw [hrbS]
  have herr_0fec : ∀ (rE : MachineRegs),
      rE.sp = spF → rE.x19 = storesPtr → rE.x20 = sretPtr →
      rE.x21 = BitVec.ofNat 64 lCap → rE.x28 = lPtr → RunSimdSaved rb0 rE →
      cliRunEval hops entries (.recv rName rDev) st input tape = .err →
      Reaches onExit (pl.atomAddr cliRunAtom.id + 0x0fec#64)
        (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rE ∗ StackBelow spF remCap ∗
          ptsToUninit spF 40 ∗ ptsToUninit (spF + 0x1d0#64) 16 ∗ ptsToUninit (spF + 0x208#64) 24 ∗
          CliAddressOwn m.Block (spF + 0x220#64) .full rName rDev ∗
          ptsToU64 (spF + 0x260#64) .full (BitVec.ofNat 64 lCap) ∗
          ptsToU64 (spF + 0x268#64) .full lPtr ∗ ptsToU128 (spF + 0x270#64) .full qTail ∗
          ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          ptsToUninit (spF + 0x2a0#64) 40 ∗ ptsToUninit (spF + 0x320#64) 48 ∗
          ptsToUninit (spF + 0x380#64) 16 ∗ ptsToUninit (spF + 0x3e0#64) 128 ∗
          ptsToUninit (spF + 0x460#64) 112 ∗ ptsToUninit (spF + 0x4d0#64) 344 ∗
          ptsToUninit (spF + 0x1750#64) 232 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
          RecvFrameGap spF ∗ ptsToUninit callPtr 56 ∗ ptsToUninit sretPtr 344 ∗
          StoresOwn pl m.Block storesPtr .full st ∗ ptsTo inputPtr dqIn input ∗
          CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗
          fsEntries dqFs entries ∗ m.Heap paCur saCur)
        (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗
          ∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
          CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗ ptsToUninit spF 10736 ∗
          RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input
            (physAvail - cliRunPhys ops hops input.length)
            (slotsAvail - cliRunSlots ops hops input.length)
            (cliRunEval hops entries (.recv rName rDev) st input tape)) := by
    intro rE h1 h2 h3 h4 h5 hs hev
    refine reaches_forget_u64_2 (spF + 0x260#64) (BitVec.ofNat 64 lCap) lPtr
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x270#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_merge_uninit2 (spF + 0x260#64) (spF + 0x270#64) 16 16 (by decide) (by bv_omega)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit2 (spF + 0x3e0#64) (spF + 0x460#64) 128 112 (by decide) (by bv_omega)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_vecTail_to_raw m.Block lCap lPtr lName hl_le hl_ne hl_bnd (by sep_frame; exact Entails.rfl) ?_
    refine reaches_open_cliAddr_raw m.Block (spF + 0x220#64) rName rDev (by sep_frame; exact Entails.rfl) fun pCap pPtr hp63 _ => ?_
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_err_cleanup_0fec_at m rb0 rE spF sretPtr storesPtr lPtr pPtr lCap pCap
        st paCur saCur remCap hpl.storesDrop (cliAllLoadedCtx_to_storesDrop hctx) hrt hm
        hsp_al hsp_bnd hsret (by clear * - hstack; omega) hl63 hp63 h1 h2 h3 h4 h5 hs) ?_
    sym_open_inv as ⟨rb1, hsp1, hsimd1⟩
    refine reaches_forget_u64_2 (spF + 0x220#64) (BitVec.ofNat 64 pCap) pPtr
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit2 (spF + 0x220#64) (spF + 0x230#64) 16 16 (by decide) (by bv_omega)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_recv_frame spF (by sep_frame; exact Entails.rfl) ?_
    rw [hev]
    have hpack := pack_runSpecPost_err m (sretPtr := sretPtr) (callPtr := callPtr) (storesPtr := storesPtr)
      (inputPtr := inputPtr) (np' := nextPtr) (dqIn := dqIn) (dqFs := dqFs) (dqTape := dqTape)
      (entries := entries) (input := input) (tp' := tape)
      (physFloor := physAvail - cliRunPhys ops hops input.length)
      (slotsFloor := slotsAvail - cliRunSlots ops hops input.length) (pa := paCur) (sa := saCur)
      (by clear * - hpa_fl; omega) (by clear * - hsa_fl; omega)
    dsimp only [RunPassthroughFrame] at hpack
    refine Reaches.mono_pre (by sep_rw [hpack]; exact Entails.rfl) ?_; sym_pack_post [rb1]
  cases input with
  | nil =>
    have hev0 : cliRunEval hops entries (.recv rName rDev) st [] tape = .err := by simp [cliRunEval, hme]
    rw [show (if (cliRunEval hops entries (.recv rName rDev) st [] tape).isPanic then abortEnv else emp) = emp by rw [hev0]; rfl]
    sym_step; sym_bind_regs rE
    refine Reaches.mono_pre ?_ (herr_0fec rE rfl rfl rfl rfl rfl hsimdS hev0); sep_perm
  | cons b0 body =>
    have hlen_ne : BitVec.ofNat 64 (b0 :: body).length ≠ 0#64 := by
      simp only [List.length_cons] at hin_lt ⊢; clear * - hin_lt; bv_omega
    have hin_split : ptsTo inputPtr dqIn (b0 :: body) =
        (ptsTo inputPtr dqIn [b0] ∗ ptsTo (inputPtr + 1#64) dqIn body) := by
      simpa using ptsTo_append (addr := inputPtr) (dq := dqIn) (bs1 := [b0]) (bs2 := body)
        (by clear * - hin_lt; simp at hin_lt ⊢; omega)
    sym_branch hcbz
    · exfalso; exact hlen_ne (beq_iff_eq.mp hcbz)
    · rw [hin_split]; sym_steps to 0x07d4
      sep_rw [Entails.of_eq hin_split.symm]
      sym_branch hb3
      · have hb0_3 : b0 = 3#8 := by have h := beq_iff_eq.mp hb3; clear * - h; bv_omega
        subst hb0_3
        refine reaches_merge_uninit2 (spF + 0x3e0#64) (spF + 0x460#64) 128 112 (by decide) (by bv_omega)
          (by sep_frame; exact Entails.rfl) ?_
        sym_bind_regs rPk
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
          (run_recv_prekey_0984_at (ctx := ctx) m ops hops ext hrm rb0 rPk
            spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr lCap qTail padMe7
            dqIn dqFs dqTape entries rName rDev lName lDev st body tape
            paCur saCur (physAvail - cliRunPhys ops hops (3#8 :: body).length)
            (slotsAvail - cliRunSlots ops hops (3#8 :: body).length) remCap
            hpl hctx hrt hm hsp_nz hsp_al hsp_bnd hsret hstores_nz hstores_al hstores
            hin_bnd hin_lt (by clear * - hin_cap; simp at hin_cap; omega) hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail hstack hme hdom hdqFs
            (by simpa using hpa_in) (by simpa using hsa_in)
            (by simpa using hpa_fl) (by simpa using hsa_fl)
            rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimdS) ?_
        sym_open_inv as ⟨rb1, hsp1, hsimd1⟩
        refine reaches_merge_recv_frame spF (by sep_frame; exact Entails.rfl) ?_
        sym_pack_post [rb1]
      · have hb0_ne3 : b0 ≠ 3#8 := by intro h; subst h; revert hb3; decide
        sym_step; sym_branch hb2
        · have hb0_ne2 : b0 ≠ 2#8 := by intro h; subst h; revert hb2; decide
          have hev_bad : cliRunEval hops entries (.recv rName rDev) st (b0 :: body) tape = .err := by
            simp [cliRunEval, hme, hb0_ne2, hb0_ne3]
          rw [show (if (cliRunEval hops entries (.recv rName rDev) st (b0 :: body) tape).isPanic then abortEnv else emp) = emp by rw [hev_bad]; rfl]
          sym_bind_regs rE
          refine Reaches.mono_pre ?_ (herr_0fec rE rfl rfl rfl rfl rfl hsimdS hev_bad); sep_perm
        · have hb0_2 : b0 = 2#8 := by have h := bne_eq_false_iff_eq.mp hb2; clear * - h; bv_omega
          subst hb0_2
          sym_bind_regs rSig
          refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
            (run_recv_signal_07e0_at (ctx := ctx) m ops hops ext hrm rb0 rSig
              spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr lCap qTail padMe7
              dqIn dqFs dqTape entries rName rDev lName lDev st body tape
              paCur saCur (physAvail - cliRunPhys ops hops (2#8 :: body).length)
              (slotsAvail - cliRunSlots ops hops (2#8 :: body).length) remCap
              hpl hctx hrt hm hsp_nz hsp_al hsp_bnd hsret hstores_nz hstores_al hstores
              hin_bnd hin_lt (by clear * - hin_cap; simp at hin_cap; omega) hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail hstack hme hdom hdqFs
              (by simpa using hpa_in) (by simpa using hsa_in)
              (by simpa using hpa_fl) (by simpa using hsa_fl)
              rfl rfl rfl rfl rfl rfl rfl rfl hsimdS) ?_
          sym_open_inv as ⟨rb1, hsp1, hsimd1⟩
          refine reaches_merge_uninit2 (spF + 0x3e0#64) (spF + 0x460#64) 128 112 (by decide) (by bv_omega)
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_recv_frame spF (by sep_frame; exact Entails.rfl) ?_
          sym_pack_post [rb1]

end LibsignalBinary.Proofs.Cli.MainRunRecv
