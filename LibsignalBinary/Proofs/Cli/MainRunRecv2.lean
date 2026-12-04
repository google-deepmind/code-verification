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
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresDropSpe
import LibsignalBinary.Proofs.Cli.StoresDropRec
import LibsignalBinary.Proofs.Cli.MainRunReloc
import LibsignalBinary.Proofs.Cli.MainRunReloc2
import LibsignalBinary.Proofs.Cli.MainRunReloc3
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves
import LibsignalBinary.Proofs.Cli.MainRunEpilogue
import LibsignalBinary.Proofs.Cli.MainRunRecv1

/-!
# `libsignal_cli::run` `Call::Recv` `wireWhisper` (`2#8`) Arm (`Cli.MainRunRecv2`)

Verifies `SignalMessage::try_from` + `libsignal_cli_ratchet::decrypt_signal` (`+0x07e0..+0x2c84`)
of `libsignal_cli::run` (`cliRunAtom`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunRecv2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent CalleeSavedPreserved Dfrac Qp Entails Reaches ReachesAt
  MachineRegs regsOwn StackBelow emp ptsTo ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append ptsToUninit_add fdCredit fsEntries sepConj_assoc)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress SignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (SignalMessageOwn SignalMessageResultOwn)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn StoresState StoresOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (sessionStoreVtAtom identityStoreVtAtom)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (signalMessageTryFromSpec_frameX16 signalMessageTryFromSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_storesDrop
  CliHrmModelOps CliHrmContracts ratchetDecryptSignalSpec_frameX16 ratchetDecryptSignalSpec_frameX30 cliRunAtom)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (reaches_bind_framed reaches_forget_ptsTo reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (dropGlueSpeAnySpec_frameX16
  dropGlueSpeAnySpec_frameX30 cli_drop_glue_spe_any_atom_ok)
open LibsignalBinary.Proofs.Cli.StoresDropRec (dropGlueSignalMessageSpec_frameX16
  dropGlueSignalMessageSpec_frameX30 cli_drop_glue_signal_message_atom_ok)
open LibsignalBinary.Proofs.Cli.MainRunDefs (resolveOwnAddress? cliRunDom cliRunEval
  signalMessage_tryFrom_serialized_len speOwn_to_any VecU8Tail)
open LibsignalBinary.Proofs.Cli.MainRunReloc (speAnyOwn_detach6 speAnyOwn_reattach6)
open LibsignalBinary.Proofs.Cli.MainRunReloc2 (cliAddr_borrow_half reaches_cliAddr_unborrow_raw
  reaches_open_cliAddr_raw storesOwn_split3 storesOwn_unsplit3)
open LibsignalBinary.Proofs.Cli.MainRunReloc3 (leBytes64_readSlice0 ptsTo_join_slice64
  ptsTo_join_slice128 smOwn_detach smOwn_reattach)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (aligned_off_props)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (RunSimdSaved runSimdSaved_step
  RunSpecPost RunPassthroughFrame pack_runSpecPost_err pack_runSpecPost_ok reaches_vecTail_to_raw)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue (run_err_cleanup_0fec_at)
open LibsignalBinary.Proofs.Cli.MainRunRecv1 (ptsToU64_pair_u128 reaches_forget_u64_2
  run_recv_post_decrypt_0d94_at)
attribute [local irreducible] CliHwStorageInv

attribute [local simp]
  dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30
  dropGlueSignalMessageSpec_frameX16 dropGlueSignalMessageSpec_frameX30
  signalMessageTryFromSpec_frameX16 signalMessageTryFromSpec_frameX30
  ratchetDecryptSignalSpec_frameX16 ratchetDecryptSignalSpec_frameX30

/-! ## 1. Arithmetic, Stack-Alignment, & `120`-Byte Block Reassembly Helpers -/

private theorem readSlice0_8_word64 {bs : List (BitVec 8)} (h8 : 8 ≤ bs.length) :
    word64OfBytesLE (Carbon.Pure.readSlice bs 0 8) 0 = word64OfBytesLE bs 0 := by
  have h1 := leBytes64_readSlice0 (bs := bs) (off := 0) (by omega)
  have h2 := Carbon.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  simpa only [Carbon.Pure.word64OfBytesLE_leBytes64] using congrArg (fun xs => word64OfBytesLE xs 0) (h1.trans h2.symm)

private theorem sp_off_props {base : BitVec 64} (off sz : Nat)
    (hnz : base ≠ 0#64) (hal : base.toNat % 16 = 0) (hbnd : base.toNat + 10736 ≤ 2 ^ 64)
    (hoff : off % 8 = 0) (hsz : 0 < sz) (hle : off + sz ≤ 10736) :
    (base + BitVec.ofNat 64 off) ≠ 0#64 ∧ (base + BitVec.ofNat 64 off).toNat % 8 = 0 ∧
      (base + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 :=
  aligned_off_props (by omega) hoff hsz (by omega) (Or.inl hnz)

private theorem join_copied_120 {dst : BitVec 64} {bs : List (BitVec 8)}
    (hdst : dst.toNat + 120 ≤ 2 ^ 64) (hlen : bs.length = 120) :
    (ptsToU64 dst .full (word64OfBytesLE (Carbon.Pure.readSlice bs 0 8) 0) ∗
      ptsToU128 (dst + 0x08#64) .full (word128OfBytesLE (Carbon.Pure.readSlice bs 8 16) 0) ∗
      ptsToU128 (dst + 0x18#64) .full (word128OfBytesLE (Carbon.Pure.readSlice bs 24 16) 0) ∗
      ptsToU128 (dst + 0x28#64) .full (word128OfBytesLE (Carbon.Pure.readSlice bs 40 16) 0) ∗
      ptsToU128 (dst + 0x38#64) .full (word128OfBytesLE (Carbon.Pure.readSlice bs 56 16) 0) ∗
      ptsToU128 (dst + 0x48#64) .full (word128OfBytesLE (Carbon.Pure.readSlice bs 72 16) 0) ∗
      ptsToU128 (dst + 0x58#64) .full (word128OfBytesLE (Carbon.Pure.readSlice bs 88 16) 0) ∗
      ptsToU128 (dst + 0x68#64) .full (word128OfBytesLE (Carbon.Pure.readSlice bs 104 16) 0)) =
      ptsTo dst .full bs := by
  have h0 : ptsToU64 dst .full (word64OfBytesLE (Carbon.Pure.readSlice bs 0 8) 0) = ptsTo dst .full (bs.take 8) := by
    simpa [Carbon.ptsTo_nil, Carbon.emp_sepConj] using ptsTo_join_slice64 (dst := dst) (bs := bs) (off := 0) (by omega) (by omega)
  rw [h0]
  iterate 6 (rw [← sepConj_assoc, ptsTo_join_slice128 (dst := dst) (bs := bs) (by omega) (by omega)]; dsimp only [Nat.reduceAdd])
  rw [ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 104) (by omega) (by omega), List.take_of_length_le (by omega)]

private theorem reaches_merge_uninit2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (a b : BitVec 64) (m n : Nat)
    (h : m + n ≤ 2 ^ 64) (hb : a + BitVec.ofNat 64 m = b)
    (hperm : P ⊢ (ptsToUninit a m ∗ ptsToUninit b n) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit a (m + n) ∗ R) post) : Reaches onExit pc P post := by
  subst hb; exact reaches_merge_uninit a m n h hperm hk

private theorem reaches_reclaim_q3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64) (q0 q1 q2 : BitVec 128)
    (hperm : P ⊢ (ptsTo p .full (leBytes128 q0) ∗ ptsTo (p + 16#64) .full (leBytes128 q1) ∗
      ptsTo (p + 32#64) .full (leBytes128 q2)) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 48 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_forget_ptsTo p 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (p + 16#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit2 p (p + 16#64) 16 16 (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (p + 32#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  exact reaches_merge_uninit2 p (p + 32#64) 32 16 (by decide) (by bv_omega) (by sep_perm) hk

private theorem reaches_reclaim_q7 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64) (q0 q1 q2 q3 q4 q5 q6 : BitVec 128)
    (hperm : P ⊢ (ptsTo p .full (leBytes128 q0) ∗ ptsTo (p + 0x10#64) .full (leBytes128 q1) ∗
      ptsTo (p + 0x20#64) .full (leBytes128 q2) ∗ ptsTo (p + 0x30#64) .full (leBytes128 q3) ∗
      ptsTo (p + 0x40#64) .full (leBytes128 q4) ∗ ptsTo (p + 0x50#64) .full (leBytes128 q5) ∗
      ptsTo (p + 0x60#64) .full (leBytes128 q6)) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 112 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_forget_ptsTo p 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (p + 0x10#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit2 p (p + 0x10#64) 16 16 (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (p + 0x20#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit2 p (p + 0x20#64) 32 16 (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (p + 0x30#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit2 p (p + 0x30#64) 48 16 (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (p + 0x40#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit2 p (p + 0x40#64) 64 16 (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (p + 0x50#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit2 p (p + 0x50#64) 80 16 (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (p + 0x60#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  exact reaches_merge_uninit2 p (p + 0x60#64) 96 16 (by decide) (by bv_omega) (by sep_perm) hk

/-! ## 2. Post-`try_from` `Ok(sm)` Continuation (`+0x07f0..+0x2c84`, polymorphic in `smAddrs`) -/

private abbrev SmScratch460 (spF : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsTo (spF + 0x460#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 56 16) 0)) ∗
  ptsTo (spF + 0x470#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 72 16) 0)) ∗
  ptsTo (spF + 0x480#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 88 16) 0)) ∗
  ptsTo (spF + 0x490#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 104 16) 0)) ∗
  ptsTo (spF + 0x4a0#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 8 16) 0)) ∗
  ptsTo (spF + 0x4b0#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 24 16) 0)) ∗
  ptsTo (spF + 0x4c0#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 40 16) 0))

set_option maxHeartbeats 400000 in
private theorem run_reloc_sm_a_07f0_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 rb : MachineRegs) (spF storesPtr sretPtr lPtr : BitVec 64)
    (lCap pqCap remCap : Nat) (bs120 : List (BitVec 8))
    (hsp_al : spF.toNat % 16 = 0) (hbs120 : bs120.length = 120) (hpq63 : pqCap < 2 ^ 63)
    (hw0_pq : word64OfBytesLE bs120 0 = BitVec.ofNat 64 pqCap)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx26 : rb.x26 = spF + 0x4d0#64) (hx28 : rb.x28 = lPtr)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x07f0#64) (pl.atomAddr cliRunAtom.id + 0x0d24#64)
      (CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x460#64) 112 ∗ ptsTo (spF + 0x4d0#64) .full bs120 ∗
        ptsToUninit (spF + 0x23b0#64) 48)
      (∃ₛ rbA : MachineRegs,
        ⌜rbA.x8 = word64OfBytesLE (Carbon.Pure.readSlice bs120 0 8) 0 ∧
          rbA.sp = spF ∧ rbA.x19 = storesPtr ∧ rbA.x20 = sretPtr ∧
          rbA.x21 = BitVec.ofNat 64 lCap ∧ rbA.x26 = spF + 0x4d0#64 ∧ rbA.x28 = lPtr ∧
          RunSimdSaved rb0 rbA⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbA ∗ StackBelow spF remCap ∗
        SmScratch460 spF bs120 ∗ ptsToUninit (spF + 0x4d0#64) 120 ∗
        ptsToUninit (spF + 0x23b0#64) 48) := by
  unfold ReachesAt
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr,
                            x21 := BitVec.ofNat 64 lCap, x26 := spF + 0x4d0#64, x28 := lPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx26 hx28; rw [hsp, hx19, hx20, hx21, hx26, hx28]
  rw [hrb]
  have hw0 := (readSlice0_8_word64 (bs := bs120) (by clear * - hbs120; omega)).trans hw0_pq
  have hpq_ne_neg1 : BitVec.ofNat 64 pqCap + 1#64 ≠ 0#64 := by bv_omega
  rw [ptsToUninit_add (addr := spF + 0x23b0#64) (m := 16) (n := 32) (by decide),
      ptsToUninit_add (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := spF + 0x460#64) (m := 16) (n := 96) (by decide),
      ptsToUninit_add (m := 16) (n := 80) (by decide), ptsToUninit_add (m := 16) (n := 64) (by decide),
      ptsToUninit_add (m := 16) (n := 48) (by decide), ptsToUninit_add (m := 16) (n := 32) (by decide),
      ptsToUninit_add (m := 16) (n := 16) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x0810; sym_branch hb_err
  · exfalso; rw [hw0] at hb_err; exact hpq_ne_neg1 (beq_iff_eq.mp hb_err)
  · sym_steps to 0x0d24
    refine reaches_forget_ptsTo (spF + 0x4d0#64) 120 (by sep_frame; exact Entails.rfl) hbs120 ?_
    refine reaches_reclaim_q3 (spF + 0x23b0#64) _ _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbA; dsimp only [SmScratch460]; sym_pack_post [rbA]

set_option maxHeartbeats 400000 in
private theorem run_reloc_sm_b_0d24_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 rbA : MachineRegs) (spF storesPtr sretPtr lPtr : BitVec 64)
    (lCap remCap : Nat) (bs120 : List (BitVec 8))
    (hsp_al : spF.toNat % 16 = 0) (h4d0_120 : (spF + 0x4d0#64).toNat + 120 ≤ 2 ^ 64) (hbs120 : bs120.length = 120)
    (hx8 : rbA.x8 = word64OfBytesLE (Carbon.Pure.readSlice bs120 0 8) 0)
    (hsp : rbA.sp = spF) (hx19 : rbA.x19 = storesPtr) (hx20 : rbA.x20 = sretPtr)
    (hx21 : rbA.x21 = BitVec.ofNat 64 lCap) (hx26 : rbA.x26 = spF + 0x4d0#64) (hx28 : rbA.x28 = lPtr)
    (hsimd : RunSimdSaved rb0 rbA) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x0d24#64) (pl.atomAddr cliRunAtom.id + 0x0d88#64)
      (CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbA ∗ StackBelow spF remCap ∗
        SmScratch460 spF bs120 ∗ ptsToUninit (spF + 0x4d0#64) 120)
      (∃ₛ rbC : MachineRegs,
        ⌜rbC.x8 = spF + 0x320#64 ∧ rbC.x0 = spF + 0x4d0#64 ∧ rbC.x1 = spF + 0x220#64 ∧
          rbC.x2 = spF + 0x260#64 ∧ rbC.x3 = storesPtr + 240#64 ∧
          rbC.x4 = pl.atomAddr sessionStoreVtAtom.id ∧ rbC.x5 = storesPtr ∧
          rbC.x6 = pl.atomAddr identityStoreVtAtom.id ∧
          rbC.sp = spF ∧ rbC.x19 = storesPtr ∧ rbC.x20 = sretPtr ∧
          rbC.x21 = BitVec.ofNat 64 lCap ∧ rbC.x26 = spF + 0x4d0#64 ∧ rbC.x28 = lPtr ∧
          RunSimdSaved rb0 rbC⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbC ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x460#64) 112 ∗ ptsTo (spF + 0x4d0#64) .full bs120) := by
  unfold ReachesAt; dsimp only [SmScratch460]
  have hrbA : rbA = { rbA with x8 := word64OfBytesLE (Carbon.Pure.readSlice bs120 0 8) 0,
                               sp := spF, x19 := storesPtr, x20 := sretPtr,
                               x21 := BitVec.ofNat 64 lCap, x26 := spF + 0x4d0#64, x28 := lPtr } := by
    cases rbA; dsimp only at hx8 hsp hx19 hx20 hx21 hx26 hx28; rw [hx8, hsp, hx19, hx20, hx21, hx26, hx28]
  rw [hrbA, ptsToUninit_add (addr := spF + 0x4d0#64) (m := 8) (n := 112) (by decide),
      ptsToUninit_add (m := 16) (n := 96) (by decide), ptsToUninit_add (m := 16) (n := 80) (by decide),
      ptsToUninit_add (m := 16) (n := 64) (by decide), ptsToUninit_add (m := 16) (n := 48) (by decide),
      ptsToUninit_add (m := 16) (n := 32) (by decide), ptsToUninit_add (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0d88
  have hjoin := join_copied_120 h4d0_120 hbs120; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoin
  refine Reaches.mono_pre (P' := ptsTo (spF + 0x4d0#64) .full bs120 ∗ _)
    (by rw [← hjoin]; dsimp (config := { failIfUnchanged := false }) only [ptsToU64, ptsToU128]; sep_frame; exact Entails.rfl) ?_
  refine reaches_reclaim_q7 (spF + 0x460#64) _ _ _ _ _ _ _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rbC; sym_pack_post [rbC]

set_option maxHeartbeats 400000 in
private theorem run_recv_signal_ok_07f0_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hops : CliHrmModelOps) (hrm : CliHrmContracts onExit pl ctx m hops abortEnv)
    (rb0 rb : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr : BitVec 64)
    (lCap : Nat) (qTail : BitVec 128) (padMe7 : List (BitVec 8))
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (st : StoresState) (body tape : List (BitVec 8))
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (paT saT physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores_nz : storesPtr ≠ 0#64) (hstores_al : storesPtr.toNat % 8 = 0) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hpadMe7 : padMe7.length = 7) (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63)
    (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hqTail : leBytes128 qTail = leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7))
    (hstack : 96 + m.freeStackNeed + hops.hrmStack ≤ remCap)
    (hme : resolveOwnAddress? entries st.identityOwn = some (lName, lDev))
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok sm)
    (hsm_addrs : smAddrs = sm.addresses)
    (hdqFs : (cliRunEval hops entries (.recv rName rDev) st (2#8 :: body) tape).isPanic = true → dqFs = .full)
    (hdec_dom : hops.decSignalDom entries sm rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape)
    (hpa_need : hops.hrmPhys sm.serialized.length ≤ paT)
    (hsa_need : hops.hrmSlots sm.serialized.length ≤ saT)
    (hpa_fl : physFloor ≤ paT - hops.hrmPhys sm.serialized.length)
    (hsa_fl : slotsFloor ≤ saT - hops.hrmSlots sm.serialized.length)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx26 : rb.x26 = spF + 0x4d0#64) (hx28 : rb.x28 = lPtr)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x07f0#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗
        regsOwn rb ∗ StackBelow spF remCap ∗ ptsToUninit (spF + 0x208#64) 24 ∗
        CliAddressOwn m.Block (spF + 0x220#64) .full rName rDev ∗
        ptsToU64 (spF + 0x260#64) .full (BitVec.ofNat 64 lCap) ∗
        ptsToU64 (spF + 0x268#64) .full lPtr ∗
        ptsToU128 (spF + 0x270#64) .full qTail ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsToUninit (spF + 0x320#64) 48 ∗ ptsToUninit (spF + 0x380#64) 16 ∗
        ptsToUninit (spF + 0x460#64) 112 ∗
        SignalMessageOwn m.Block (spF + 0x4d0#64) .full sm smAddrs ∗
        ptsToUninit (spF + 0x548#64) 224 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
        ptsToUninit callPtr 56 ∗ ptsToUninit sretPtr 344 ∗
        StoresOwn pl m.Block storesPtr .full st ∗
        ptsTo inputPtr dqIn (2#8 :: body) ∗ CoinsState pl dqTape nextPtr tape ∗
        CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap paT saT ∗
        (if (cliRunEval hops entries (.recv rName rDev) st (2#8 :: body) tape).isPanic then abortEnv else emp))
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x208#64) 24 ∗ ptsToUninit (spF + 0x220#64) 32 ∗
        ptsToUninit (spF + 0x260#64) 32 ∗ ptsToUninit (spF + 0x320#64) 48 ∗
        ptsToUninit (spF + 0x380#64) 16 ∗ ptsToUninit (spF + 0x460#64) 112 ∗
        ptsToUninit (spF + 0x4d0#64) 344 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
        RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries (2#8 :: body)
          physFloor slotsFloor (cliRunEval hops entries (.recv rName rDev) st (2#8 :: body) tape)) := by
  rcases sp_off_props 0x320 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨h320_nz, h320_al, h320_bnd⟩
  rcases sp_off_props 0x4d0 120 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨h4d0_nz, h4d0_al, h4d0_120⟩
  rcases sp_off_props 0x220 32 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨h220_nz, h220_al, _⟩
  rcases sp_off_props 0x260 32 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨h260_nz, h260_al, h260_bnd⟩
  rcases aligned_off_props (base := storesPtr) (off := 240) (sz := 40) hstores_al (by decide) (by decide)
    (by clear * - hstores; omega) (Or.inl hstores_nz) with ⟨hsess_nz, hsess_al, _⟩
  have hstores80 : storesPtr.toNat + 80 ≤ 2 ^ 64 := by clear * - hstores; omega
  have hstk_dec : hops.hrmStack ≤ remCap := by clear * - hstack; omega
  have hstk_drop : 32 + m.freeStackNeed ≤ remCap := by clear * - hstack; omega
  unfold ReachesAt
  have v0d88 := hpl.hrm.no_veneers cliRunAtom.id 0x0d88
  have v0d90 := hpl.storesDrop.no_veneers cliRunAtom.id 0x0d90
  have hpanic_eq : (cliRunEval hops entries (.recv rName rDev) st (2#8 :: body) tape).isPanic =
      (hops.decSignalEval entries sm rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape).isPanic := by
    simp only [cliRunEval, hme, htry]
    cases hops.decSignalEval entries sm rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape <;> rfl
  have hdqFs_dec : (hops.decSignalEval entries sm rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape).isPanic = true → dqFs = .full := hpanic_eq ▸ hdqFs
  rw [hpanic_eq]
  sep_rw [smOwn_detach m.Block (spF + 0x4d0#64) sm smAddrs]
  sym_open_inv as ⟨pqCap, bs120, _, hbs120, hpq63, hw0_pq⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_reloc_sm_a_07f0_at rb0 rb spF storesPtr sretPtr lPtr lCap pqCap remCap bs120
      hsp_al hbs120 hpq63 hw0_pq hsp hx19 hx20 hx21 hx26 hx28 hsimd) ?_
  sym_open_inv as ⟨rbA, hx8A, hspA, hx19A, hx20A, hx21A, hx26A, hx28A, hsimdA⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_reloc_sm_b_0d24_at rb0 rbA spF storesPtr sretPtr lPtr lCap remCap bs120
      hsp_al h4d0_120 hbs120 hx8A hspA hx19A hx20A hx21A hx26A hx28A hsimdA) ?_
  sym_open_inv as ⟨rbC, hx8C, hx0C, hx1C, hx2C, hx3C, hx4C, hx5C, hx6C, hspC, hx19C, hx20C, hx21C, hx26C, hx28C, hsimdC⟩
  sep_rw [smOwn_reattach m.Block (dst := spF + 0x4d0#64) (sm := sm) (addrs := smAddrs) (bs120 := bs120) h4d0_120]
  have hrbC : rbC = { rbC with x8 := spF + 0x320#64, x0 := spF + 0x4d0#64, x1 := spF + 0x220#64,
                                x2 := spF + 0x260#64, x3 := storesPtr + 240#64,
                                x4 := pl.atomAddr sessionStoreVtAtom.id, x5 := storesPtr,
                                x6 := pl.atomAddr identityStoreVtAtom.id,
                                sp := spF, x19 := storesPtr, x20 := sretPtr,
                                x21 := BitVec.ofNat 64 lCap, x26 := spF + 0x4d0#64, x28 := lPtr } := by
    cases rbC; dsimp only at hx8C hx0C hx1C hx2C hx3C hx4C hx5C hx6C hspC hx19C hx20C hx21C hx26C hx28C
    rw [hx8C, hx0C, hx1C, hx2C, hx3C, hx4C, hx5C, hx6C, hspC, hx19C, hx20C, hx21C, hx26C, hx28C]
  rw [hrbC]
  have hbor_me := cliAddr_borrow_half m.Block (ptr := spF + 0x260#64) (lPtr := lPtr)
    (lCap := lCap) (qTail := qTail) (lName := lName) (lDev := lDev) (pad7 := padMe7) h260_bnd hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbor_me; sep_rw [hbor_me]
  sep_rw [storesOwn_split3 pl m.Block storesPtr st]
  have hcall_dec := hrm.decrypt_signal_ok (spF + 0x320#64) (spF + 0x4d0#64) (spF + 0x220#64) (spF + 0x260#64)
    (storesPtr + 240#64) storesPtr nextPtr .full .full (.own Qp.half) dqFs dqTape
    entries sm smAddrs rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape paT saT
  sym_call hcall_dec
  have hcs_dec := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbD; have hsimd_dec : RunSimdSaved rb0 rbD := runSimdSaved_step hcs_dec hsimdC
  cases hdec : hops.decSignalEval entries sm rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape with
  | panic => dsimp only; exact Reaches.assert_pure (φ := False) (by sep_cancel) False.elim
  | err =>
    dsimp only; sym_open_inv as ⟨paE, saE, c1, c2, c3, np', tp', hpaE, hsaE⟩
    sep_rw [storesOwn_unsplit3 pl m.Block storesPtr st c1 c2 c3]
    refine reaches_cliAddr_unborrow_raw m.Block (spF + 0x260#64) lCap lPtr lName lDev padMe7 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_open_cliAddr_raw m.Block (spF + 0x220#64) rName rDev (by sep_frame; exact Entails.rfl) fun pCap pPtr hp63 _ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0d90
    sym_call (cli_drop_glue_signal_message_atom_ok m (spF + 0x4d0#64) sm smAddrs paE saE
      hpl.storesDrop (cliAllLoadedCtx_to_storesDrop hctx) hrt hm)
    have hcs_dr := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbDr
    refine reaches_merge_uninit2 (spF + 0x4d0#64) (spF + 0x548#64) 120 224 (by decide) (by bv_omega)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_recv_post_decrypt_0d94_at (ctx := ctx) m rb0 rbDr spF sretPtr storesPtr lPtr pPtr lCap pCap
        { st with identityOwn := c1, identityPeers := c2, sessions := c3 } none paE saE remCap
        hpl hctx hrt hm hsp_al hsp_bnd hsret hstores (by clear * - hstack; omega) hl63 hp63
        rfl rfl rfl rfl rfl rfl (runSimdSaved_step hcs_dr hsimd_dec)) ?_
    sym_open_inv as ⟨rb1, hsp1, hsimd1⟩
    refine reaches_forget_u64_2 (spF + 0x220#64) (BitVec.ofNat 64 pCap) pPtr
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit2 (spF + 0x220#64) (spF + 0x230#64) 16 16 (by decide) (by bv_omega)
      (by sep_frame; exact Entails.rfl) ?_
    rw [show cliRunEval hops entries (.recv rName rDev) st (2#8 :: body) tape = .err by simp [cliRunEval, hme, htry, hdec]]
    have hpack := pack_runSpecPost_err m (sretPtr := sretPtr) (callPtr := callPtr) (storesPtr := storesPtr)
      (inputPtr := inputPtr) (np' := np') (dqIn := dqIn) (dqFs := dqFs) (dqTape := dqTape) (entries := entries)
      (input := 2#8 :: body) (tp' := tp') (physFloor := physFloor) (slotsFloor := slotsFloor) (pa := paE) (sa := saE)
      (by clear * - hpa_fl hpaE; omega) (by clear * - hsa_fl hsaE; omega)
    dsimp only [RunPassthroughFrame, Option.map] at hpack ⊢
    refine Reaches.mono_pre (by sep_rw [hpack]; exact Entails.rfl) ?_; sym_pack_post [rb1]
  | ok val =>
    rcases val with ⟨pt, c1, c2, c3⟩; dsimp only; sym_open_inv as ⟨paO, saO, np', tp', hpaO, hsaO⟩
    sep_rw [storesOwn_unsplit3 pl m.Block storesPtr st c1 c2 c3]
    refine reaches_cliAddr_unborrow_raw m.Block (spF + 0x260#64) lCap lPtr lName lDev padMe7 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_open_cliAddr_raw m.Block (spF + 0x220#64) rName rDev (by sep_frame; exact Entails.rfl) fun pCap pPtr hp63 _ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x0d90
    sym_call (cli_drop_glue_signal_message_atom_ok m (spF + 0x4d0#64) sm smAddrs paO saO
      hpl.storesDrop (cliAllLoadedCtx_to_storesDrop hctx) hrt hm)
    have hcs_dr := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbDr
    refine reaches_merge_uninit2 (spF + 0x4d0#64) (spF + 0x548#64) 120 224 (by decide) (by bv_omega)
      (by sep_frame; exact Entails.rfl) ?_
    let st' : StoresState := { st with identityOwn := c1, identityPeers := c2, sessions := c3 }
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_recv_post_decrypt_0d94_at (ctx := ctx) m rb0 rbDr spF sretPtr storesPtr lPtr pPtr lCap pCap
        st' (some pt) paO saO remCap hpl hctx hrt hm hsp_al hsp_bnd hsret hstores
        (by clear * - hstack; omega) hl63 hp63 rfl rfl rfl rfl rfl rfl (runSimdSaved_step hcs_dr hsimd_dec)) ?_
    sym_open_inv as ⟨rb1, hsp1, hsimd1⟩
    refine reaches_forget_u64_2 (spF + 0x220#64) (BitVec.ofNat 64 pCap) pPtr
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit2 (spF + 0x220#64) (spF + 0x230#64) 16 16 (by decide) (by bv_omega)
      (by sep_frame; exact Entails.rfl) ?_
    rw [show cliRunEval hops entries (.recv rName rDev) st (2#8 :: body) tape = .ok (st', pt) by simp [cliRunEval, hme, htry, hdec, st']]
    have hpack := pack_runSpecPost_ok m (sretPtr := sretPtr) (callPtr := callPtr) (storesPtr := storesPtr)
      (inputPtr := inputPtr) (np' := np') (dqIn := dqIn) (dqFs := dqFs) (dqTape := dqTape) (entries := entries)
      (st' := st') (input := 2#8 :: body) (out := pt) (tp' := tp') (physFloor := physFloor) (slotsFloor := slotsFloor) (pa := paO) (sa := saO)
      (by clear * - hpa_fl hpaO; omega) (by clear * - hsa_fl hsaO; omega)
    dsimp only [RunPassthroughFrame, Option.map] at hpack ⊢
    refine Reaches.mono_pre (by sep_rw [hpack]; exact Entails.rfl) ?_; sym_pack_post [rb1]

/-! ## 3. Full `wireWhisper` (`2#8 :: body`) Arm (`+0x07e0..+0x2c84`) -/

set_option maxHeartbeats 400000 in
theorem run_recv_signal_07e0_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (ext : CliExtProtocol onExit pl ctx m F K ops abortPre) (hrm : CliHrmContracts onExit pl ctx m hops abortEnv)
    (rb0 rb : MachineRegs) (spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr : BitVec 64)
    (lCap : Nat) (qTail : BitVec 128) (padMe7 : List (BitVec 8))
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (st : StoresState) (body tape : List (BitVec 8))
    (paCur saCur physFloor slotsFloor remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_nz : spF ≠ 0#64) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores_nz : storesPtr ≠ 0#64) (hstores_al : storesPtr.toNat % 8 = 0) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hin_bnd : inputPtr.toNat + (2#8 :: body).length ≤ 2 ^ 64) (hin_lt : (2#8 :: body).length < 2 ^ 30)
    (hbody_cap : body.length ≤ 2097152)
    (hpadMe7 : padMe7.length = 7) (hl_le : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63)
    (hl_ne : lPtr ≠ 0#64) (hl_bnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hqTail : leBytes128 qTail = leBytes64 (BitVec.ofNat 64 lName.length) ++ (lDev :: padMe7))
    (hstack : 96 + m.freeStackNeed + ops.callStack + hops.hrmStack ≤ remCap)
    (hme : resolveOwnAddress? entries st.identityOwn = some (lName, lDev))
    (hdom : cliRunDom hops entries (.recv rName rDev) st (2#8 :: body) tape)
    (hdqFs : (cliRunEval hops entries (.recv rName rDev) st (2#8 :: body) tape).isPanic = true → dqFs = .full)
    (hpa_in : ops.tryFromPhys + hops.hrmPhys body.length ≤ paCur)
    (hsa_in : ops.tryFromSlots + hops.hrmSlots body.length ≤ saCur)
    (hpa_fl : physFloor ≤ paCur - ops.tryFromPhys - hops.hrmPhys body.length)
    (hsa_fl : slotsFloor ≤ saCur - ops.tryFromSlots - hops.hrmSlots body.length)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx23 : rb.x23 = inputPtr)
    (hx24 : rb.x24 = BitVec.ofNat 64 (body.length + 1))
    (hx26 : rb.x26 = spF + 0x4d0#64) (hx28 : rb.x28 = lPtr)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x07e0#64) (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗
        regsOwn rb ∗ StackBelow spF remCap ∗ ptsToUninit (spF + 0x208#64) 24 ∗
        CliAddressOwn m.Block (spF + 0x220#64) .full rName rDev ∗
        ptsToU64 (spF + 0x260#64) .full (BitVec.ofNat 64 lCap) ∗
        ptsToU64 (spF + 0x268#64) .full lPtr ∗
        ptsToU128 (spF + 0x270#64) .full qTail ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsToUninit (spF + 0x320#64) 48 ∗ ptsToUninit (spF + 0x380#64) 16 ∗
        ptsToUninit (spF + 0x460#64) 112 ∗ ptsToUninit (spF + 0x4d0#64) 344 ∗
        ptsToUninit (spF + 0x23b0#64) 48 ∗
        ptsToUninit callPtr 56 ∗ ptsToUninit sretPtr 344 ∗
        StoresOwn pl m.Block storesPtr .full st ∗
        ptsTo inputPtr dqIn (2#8 :: body) ∗ CoinsState pl dqTape nextPtr tape ∗
        CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap paCur saCur ∗
        (if (cliRunEval hops entries (.recv rName rDev) st (2#8 :: body) tape).isPanic then abortEnv else emp))
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x208#64) 24 ∗ ptsToUninit (spF + 0x220#64) 32 ∗
        ptsToUninit (spF + 0x260#64) 32 ∗ ptsToUninit (spF + 0x320#64) 48 ∗
        ptsToUninit (spF + 0x380#64) 16 ∗ ptsToUninit (spF + 0x460#64) 112 ∗
        ptsToUninit (spF + 0x4d0#64) 344 ∗ ptsToUninit (spF + 0x23b0#64) 48 ∗
        RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries (2#8 :: body)
          physFloor slotsFloor (cliRunEval hops entries (.recv rName rDev) st (2#8 :: body) tape)) := by
  rcases sp_off_props 0x4d0 120 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨_, h4d0_al, h4d0_120⟩
  rcases sp_off_props 0x23b0 48 hsp_nz hsp_al hsp_bnd (by decide) (by decide) (by decide) with ⟨_, _, h23b0_48⟩
  have hbody_lt32 : body.length < 2 ^ 32 := by clear * - hin_lt; simp only [List.length_cons] at hin_lt; omega
  have hbody_bnd : (inputPtr + 1#64).toNat + body.length ≤ 2 ^ 64 := by
    clear * - hin_bnd; simp only [List.length_cons] at hin_bnd; bv_omega
  have hpa_tf : ops.tryFromPhys ≤ paCur := by clear * - hpa_in; omega
  have hsa_tf : ops.tryFromSlots ≤ saCur := by clear * - hsa_in; omega
  have hstk_tf : ops.callStack ≤ remCap := by clear * - hstack; omega
  have hsub1 : BitVec.ofNat 64 (body.length + 1) - 1#64 = BitVec.ofNat 64 body.length := by
    clear * - hbody_lt32; bv_omega
  unfold ReachesAt
  have v07ec := hpl.hrm.no_veneers cliRunAtom.id 0x07ec
  have v0fe8 := hpl.storesDrop.no_veneers cliRunAtom.id 0x0fe8
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr,
                            x21 := BitVec.ofNat 64 lCap, x23 := inputPtr,
                            x24 := BitVec.ofNat 64 (body.length + 1),
                            x26 := spF + 0x4d0#64, x28 := lPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx23 hx24 hx26 hx28
    rw [hsp, hx19, hx20, hx21, hx23, hx24, hx26, hx28]
  rw [hrb, ptsToUninit_add (addr := spF + 0x4d0#64) (m := 120) (n := 224) (by decide)]
  have hin_split : ptsTo inputPtr dqIn (2#8 :: body) =
      (ptsTo inputPtr dqIn [2#8] ∗ ptsTo (inputPtr + 1#64) dqIn body) := by
    simpa using ptsTo_append (addr := inputPtr) (dq := dqIn) (bs1 := [2#8]) (bs2 := body) (by clear * - hbody_lt32; simp; omega)
  rw [hin_split]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x07ec; rw [hsub1]
  sym_call (ext.signal_msg_try_from_ok (spF + 0x4d0#64) (inputPtr + 1#64) dqIn body paCur saCur)
  have hcs_tf := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbT; have hsimd_tf : RunSimdSaved rb0 rbT := runSimdSaved_step hcs_tf hsimd
  sym_open_inv as ⟨paT, saT, hpaT, hsaT⟩
  sep_rw [Entails.of_eq hin_split.symm]
  cases htry : SignalMessage.tryFrom protoSignalCodec body with
  | error err =>
    have hev_err : cliRunEval hops entries (.recv rName rDev) st (2#8 :: body) tape = .err := by
      simp [cliRunEval, hme, htry]
    rw [hev_err]; dsimp only [HrmSpecs.HrmEval.isPanic, ↓reduceIte, SignalMessageResultOwn]
    sym_open_inv as ⟨tail64, _, htail64⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [speOwn_to_any m.Block (spF + 0x4d8#64) .full err]
    sep_rw [speAnyOwn_detach6 m.Block (spF + 0x4d8#64)]
    sym_open_inv as ⟨w0, w1, w2, w3, w4, w5, _, _, _⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hq01 := ptsToU64_pair_u128 (spF + 0x4d8#64) w0 w1
    have hq23 := ptsToU64_pair_u128 (spF + 0x4e8#64) w2 w3
    have hq45 := ptsToU64_pair_u128 (spF + 0x4f8#64) w4 w5
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq01 hq23 hq45
    sep_rw [Entails.of_eq hq01]; sep_rw [Entails.of_eq hq23]; sep_rw [Entails.of_eq hq45]
    rw [ptsToUninit_add (addr := spF + 0x23b0#64) (m := 16) (n := 32) (by decide),
        ptsToUninit_add (m := 16) (n := 16) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps to 0x0fe8
    have hd01 := (ptsToU64_pair_u128 (spF + 0x23b0#64) w0 w1).symm
    have hd23 := (ptsToU64_pair_u128 (spF + 0x23c0#64) w2 w3).symm
    have hd45 := (ptsToU64_pair_u128 (spF + 0x23d0#64) w4 w5).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hd01 hd23 hd45
    sep_rw [Entails.of_eq hd01]; sep_rw [Entails.of_eq hd23]; sep_rw [Entails.of_eq hd45]
    have hre := speAnyOwn_reattach6 m.Block (dst := spF + 0x23b0#64)
      (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (w4 := w4) (w5 := w5) h23b0_48
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hre; sep_rw [hre]
    refine reaches_forget_ptsTo (spF + 0x4d0#64) 8 (by dsimp (config := { failIfUnchanged := false }) only [ptsToU64]; sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_reclaim_q3 (spF + 0x4d8#64) _ _ _
      (by dsimp (config := { failIfUnchanged := false }) only [ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit2 (spF + 0x4d0#64) (spF + 0x4d8#64) 8 48 (by decide) (by bv_omega)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x508#64) 64 (by sep_frame; exact Entails.rfl) htail64 ?_
    refine reaches_merge_uninit2 (spF + 0x4d0#64) (spF + 0x508#64) 56 64 (by decide) (by bv_omega)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit2 (spF + 0x4d0#64) (spF + 0x548#64) 120 224 (by decide) (by bv_omega)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64_2 (spF + 0x260#64) (BitVec.ofNat 64 lCap) lPtr
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x270#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_merge_uninit2 (spF + 0x260#64) (spF + 0x270#64) 16 16 (by decide) (by bv_omega)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_vecTail_to_raw m.Block lCap lPtr lName hl_le hl_ne hl_bnd (by sep_frame; exact Entails.rfl) ?_
    refine reaches_open_cliAddr_raw m.Block (spF + 0x220#64) rName rDev (by sep_frame; exact Entails.rfl) fun pCap pPtr hp63 _ => ?_
    have hstk_sp : 32 + m.freeStackNeed ≤ remCap := by clear * - hstack; omega
    sym_call (cli_drop_glue_spe_any_atom_ok m (spF + 0x23b0#64) paT saT
      hpl.storesDrop (cliAllLoadedCtx_to_storesDrop hctx) hrt hm)
    have hcs_sp := ‹CalleeSavedPreserved _ _›; sym_bind_regs rbS
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_err_cleanup_0fec_at m rb0 rbS spF sretPtr storesPtr lPtr pPtr lCap pCap
        st paT saT remCap hpl.storesDrop (cliAllLoadedCtx_to_storesDrop hctx) hrt hm
        hsp_al hsp_bnd hsret (by clear * - hstack; omega) hl63 hp63
        rfl rfl rfl rfl rfl (runSimdSaved_step hcs_sp hsimd_tf)) ?_
    sym_open_inv as ⟨rb1, hsp1, hsimd1⟩
    refine reaches_forget_u64_2 (spF + 0x220#64) (BitVec.ofNat 64 pCap) pPtr
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit2 (spF + 0x220#64) (spF + 0x230#64) 16 16 (by decide) (by bv_omega)
      (by sep_frame; exact Entails.rfl) ?_
    have hpack := pack_runSpecPost_err m (sretPtr := sretPtr) (callPtr := callPtr) (storesPtr := storesPtr)
      (inputPtr := inputPtr) (np' := nextPtr) (dqIn := dqIn) (dqFs := dqFs) (dqTape := dqTape)
      (entries := entries) (input := 2#8 :: body) (tp' := tape) (physFloor := physFloor) (slotsFloor := slotsFloor) (pa := paT) (sa := saT)
      (by clear * - hpa_fl hpaT; omega) (by clear * - hsa_fl hsaT; omega)
    dsimp only [RunPassthroughFrame] at hpack ⊢
    refine Reaches.mono_pre (by sep_rw [hpack]; exact Entails.rfl) ?_; sym_pack_post [rb1]
  | ok sm =>
    have hser_len : sm.serialized.length = body.length := signalMessage_tryFrom_serialized_len htry
    rcases hdom with ⟨_, hdom_recv⟩; simp only [hme] at hdom_recv
    have hdec_dom : hops.decSignalDom entries sm rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape :=
      hdom_recv sm htry
    exact reaches_bind_framed (by dsimp only; sep_frame; exact Entails.rfl)
      (run_recv_signal_ok_07f0_at (ctx := ctx) m hops hrm rb0 rbT spF sretPtr callPtr storesPtr inputPtr nextPtr lPtr
        lCap qTail padMe7 dqIn dqFs dqTape entries rName rDev lName lDev st body tape sm sm.addresses
        paT saT physFloor slotsFloor remCap hpl hctx hrt hm hsp_nz hsp_al hsp_bnd hsret
        hstores_nz hstores_al hstores hpadMe7 hl_le hl63 hl_ne hl_bnd hqTail
        (by clear * - hstack; omega) hme htry rfl hdqFs hdec_dom
        (by rw [hser_len]; clear * - hpa_in hpaT; omega)
        (by rw [hser_len]; clear * - hsa_in hsaT; omega)
        (by rw [hser_len]; clear * - hpa_fl hpaT; omega)
        (by rw [hser_len]; clear * - hsa_fl hsaT; omega)
        rfl rfl rfl rfl rfl rfl hsimd_tf)
      (by sym_open_inv as ⟨rb1, hsp1, hsimd1⟩; sym_pack_post [rb1])

end LibsignalBinary.Proofs.Cli.MainRunRecv2
