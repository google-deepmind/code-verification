/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SmallClonePool3
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `message_decrypt_prekey` Stage B Part 1b: Error Forwarder, Setup, & Receiver Loop (`Cli.HandshakeDecryptPrekey2b`)

Proves `mdp_err_from_1774`, `mdp_setup_16b4_to_1738`, and `mdp_clone_receiver_loop`
(`+0x19c0..+0x1a1c`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  Reaches ReachesAt StackBelow regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append ptsToUninit_add emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_right)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoChainData ProtoChainOwn ProtoChainSliceOwn
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn RustVecVecU8Own
  SessionRecordRawOwn SignalProtocolErrorAnyOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PreKeySignalMessageOwn PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl_atomAddr_self)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (reaches_bind_framed)
open LibsignalBinary.Proofs.Cli.RatchetDefs (amortizedProtoChainClonePhys amortizedProtoChainCloneSlots
  amortizedChainSliceClonePhys amortizedChainSliceCloneSlots ProtoChainCloneBounded)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (ofNat64_sub_one)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word128 relocHead_speAny)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (ptsToU128_pair_eq readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 reaches_apply_sub
  sessionStructure_peek_cap)
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (pure_eq_emp ptsToU64_pair_eq ofNat64_toNat
  ofNat64_eq_zero_iff ofNat64_add_one_ne_zero reloc_protoChain)
open LibsignalBinary.Proofs.Cli.SmallClonePool3 (amortizedProtoChainCloneSpec_frameX16
  amortizedProtoChainCloneSpec_frameX30)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (MdpSavedRegs SimdV10To15Eq simdV10To15Eq_step)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpArgs MdpArgsValid simdV10To15Eq_upd
  sepImp_mp_swap split_ptsTo_word32 readSlice16_leBytes64_pair word64_leBytes64_pair_0
  word64_leBytes64_pair_8 zext128_trunc64 split_tail40_for_exit liftMdpAtomOk reaches_with_mdpSub
  mdp_drop_record_and_err_at_3558)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPoolFor
  mdpWin16b4Atom mdpWin16b4Atom_ok mdpWin1858Atom mdpWin1858Atom_ok mdpWin189cAtom mdpWin189cAtom_ok
  MdpArgsBlock reaches_finish_ex readSlice8_leBytes32_pair word32_leBytes32_pair_0 word32_leBytes32_pair_4
  reaches_with_maxLogSub uninit_merge reaches_forget_at reaches_merge_at
  reaches_exit_sub Words96At Words104At ptsTo_eq_words104 pksm_peek_msgVer)

attribute [local simp]
  amortizedProtoChainCloneSpec_frameX16 amortizedProtoChainCloneSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  readSlice16_leBytes64_pair word64_leBytes64_pair_0 word64_leBytes64_pair_8 zext128_trunc64
  readSlice8_leBytes32_pair word32_leBytes32_pair_0 word32_leBytes32_pair_4

/-! ## 1. `+0x1774` `process_prekey_impl` `Err` Forwarder (`+0x1774..+0x1874 -> +0x3558`) -/

theorem mdp_err_from_1774 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {prev : List (List (BitVec 8))}
    {curr : Option ProtoSessionData} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl) (ha : MdpArgsValid a)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat) (hrem : 208 + m.freeStackNeed ≤ rem)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr) (hx25 : rb.x25 = a.pollSretPtr)
    (hx26 : rb.x26 = (rb0.sp - 0xcf0#64) + 0x380#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : (PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
      ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
      ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗ m.Heap pa sa) ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1774#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0xe0 ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev curr ∗
        SignalProtocolErrorAnyOwn m.Block (a.futPtr + 0x250#64) .full ∗
        ptsToUninit (a.futPtr + 0x280#64) 0x40 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗ ptsToUninit spF 0xc80 ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out) := by
  intro spF
  have hsret48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  sep_rw [relocHead_speAny m.Block (a.futPtr + 0x250#64) a.pollSretPtr hsret48]
  sym_open_inv as ⟨w0, tail40, _, ht40⟩
  have hsrc48 : (ptsToU64 (a.futPtr + 0x250#64) .full w0 ∗ ptsTo ((a.futPtr + 0x250#64) + 8#64) .full tail40) =
      (ptsTo (a.futPtr + 0x250#64) .full (leBytes128 (word128OfBytesLE (leBytes64 w0 ++ tail40) 0) ++
          leBytes128 (word128OfBytesLE ((leBytes64 w0 ++ tail40).drop 16) 0)) ∗
        ptsToU128 (a.futPtr + 0x270#64) .full (word128OfBytesLE ((leBytes64 w0 ++ tail40).drop 32) 0)) := by
    have hm48 := (ptsTo_append (addr := a.futPtr + 0x250#64) (dq := .full) (bs1 := leBytes64 w0) (bs2 := tail40) (by simp [ht40])).symm
    dsimp only [ptsToU64]
    rw [show (a.futPtr + 0x250#64) + 8#64 = (a.futPtr + 0x250#64) + BitVec.ofNat 64 (leBytes64 w0).length from rfl, hm48,
        split_ptsTo_word128 (a.futPtr + 0x250#64) (n := 32) (by simp [ht40]),
        split_ptsTo_word128 ((a.futPtr + 0x250#64) + 16#64) (n := 16) (by simp [ht40]),
        split_ptsTo_word128 (((a.futPtr + 0x250#64) + 16#64) + 16#64) (n := 0) (by simp [ht40]),
        show List.drop 16 (List.drop 16 (List.drop 16 (leBytes64 w0 ++ tail40))) = [] by simp [ht40], AtomSep.ptsTo_nil, sepConj_emp,
        ← sepConj_assoc, ← ptsToU128_pair_eq (a.futPtr + 0x250#64)]
    simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [hsrc48]
  sep_rw [← uninit_merge spF 0x380 0x900 0xc80, ← uninit_merge (spF + 0x380#64) 0x20 0x8e0 0x900,
          ← uninit_merge (spF + 0x3a0#64) 4 0x8dc 0x8e0,
          ← uninit_merge (spF + 0x3a4#64) 0x6fc 0x1e0 0x8dc, ← uninit_merge (spF + 0xaa0#64) 32 0x1c0 0x1e0,
          ← uninit_merge (spF + 0xac0#64) 16 0x1b0 0x1c0]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_maxLogSub mdpWin16b4Atom 0x16b4 hlog (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_mdpSub mdpWin16b4Atom 0x16b4 0xc0 hpl hctx mdpWin16b4Atom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
  have _ := hsub; have _ := hfut_bnd; have _ := hsp_bnd; have _ := hspF_al
  have hr : rb = { rb with sp := spF, x19 := a.futPtr, x25 := a.pollSretPtr, x26 := spF + 0x380#64 } := by
    cases rb; dsimp only at hsp hx19 hx25 hx26 ⊢; rw [hsp, hx19, hx25, hx26]
  rw [hr]; sym_steps; sym_bind_regs r1
  refine reaches_exit_sub pl ctx 0x1858#64 ?_
  have hsp48 : (ptsTo (spF + 2720#64) .full (leBytes128 (word128OfBytesLE (leBytes64 w0 ++ tail40) 0) ++
        leBytes128 (word128OfBytesLE ((leBytes64 w0 ++ tail40).drop 16) 0)) ∗
      ptsTo (spF + 2752#64) .full (leBytes128 (word128OfBytesLE ((leBytes64 w0 ++ tail40).drop 32) 0))) =
      (ptsToU64 (spF + 0xaa0#64) .full w0 ∗ ptsToU32 (spF + 0xaa8#64) .full (word32OfBytesLE tail40 0) ∗
        ptsToU128 (spF + 0xaac#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
        ptsToU128 (spF + 0xabc#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
        ptsToU32 (spF + 0xacc#64) .full (word32OfBytesLE (tail40.drop 36) 0)) := by
    have hm48 := (ptsTo_append (addr := spF + 0xaa0#64) (dq := .full) (bs1 := leBytes64 w0) (bs2 := tail40) (by simp [ht40])).symm
    have hq3 : ptsTo (spF + 0xaa0#64) .full (leBytes64 w0 ++ tail40) =
        (ptsTo (spF + 2720#64) .full (leBytes128 (word128OfBytesLE (leBytes64 w0 ++ tail40) 0) ++
            leBytes128 (word128OfBytesLE ((leBytes64 w0 ++ tail40).drop 16) 0)) ∗
          ptsTo (spF + 2752#64) .full (leBytes128 (word128OfBytesLE ((leBytes64 w0 ++ tail40).drop 32) 0))) := by
      rw [split_ptsTo_word128 (spF + 0xaa0#64) (n := 32) (by simp [ht40]),
          split_ptsTo_word128 ((spF + 0xaa0#64) + 16#64) (n := 16) (by simp [ht40]),
          split_ptsTo_word128 (((spF + 0xaa0#64) + 16#64) + 16#64) (n := 0) (by simp [ht40]),
          show List.drop 16 (List.drop 16 (List.drop 16 (leBytes64 w0 ++ tail40))) = [] by simp [ht40], AtomSep.ptsTo_nil, sepConj_emp,
          ← sepConj_assoc, ← ptsToU128_pair_eq (spF + 0xaa0#64)]
      dsimp only [ptsToU128]; simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
    rw [hq3, show (spF + 0xaa0#64) + BitVec.ofNat 64 (leBytes64 w0).length = spF + 0xaa8#64 by
      rw [show (leBytes64 w0).length = 8 by simp, BitVec.add_assoc]; rfl] at hm48
    rw [← hm48, split_tail40_for_exit (spF + 0xaa8#64) ht40]
    dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [hsp48]
  refine reaches_with_mdpSub mdpWin1858Atom 0x1858 0 hpl hctx mdpWin1858Atom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub2 _ => ?_
  have _ := hsub2; sym_steps; sym_bind_regs r2
  refine reaches_exit_sub pl ctx 0x3558#64 ?_
  refine reaches_forget_at (a.futPtr + 0x250#64) 32 ?_; refine reaches_forget_at (a.futPtr + 0x270#64) 16 ?_
  refine reaches_merge_at (a.futPtr + 0x250#64) 32 16 ?_; refine reaches_merge_at (a.futPtr + 0x250#64) 48 0x40 ?_
  refine reaches_forget_at (spF + 0xaa0#64) 8 ?_; refine reaches_forget_at (spF + 0xaa8#64) 4 ?_
  refine reaches_forget_at (spF + 0xaac#64) 16 ?_; refine reaches_forget_at (spF + 0xabc#64) 16 ?_
  refine reaches_forget_at (spF + 0xacc#64) 4 ?_
  refine reaches_merge_at (spF + 0xaa0#64) 8 4 ?_; refine reaches_merge_at (spF + 0xaa0#64) 12 16 ?_
  refine reaches_merge_at (spF + 0xaa0#64) 28 16 ?_; refine reaches_merge_at (spF + 0xaa0#64) 44 4 ?_
  refine reaches_merge_at (spF + 0xaa0#64) 48 0x1b0 ?_; refine reaches_merge_at (spF + 0x3a4#64) 0x6fc 0x1e0 ?_
  exact Reaches.mono_pre (by dsimp only [PollReadyVecResultOwn, spF, ptsToU64, ptsToU32, ptsToU128]; sep_cancel)
    (mdp_drop_record_and_err_at_3558 m a (rb := r2) (w0 := w0) (Frame := Frame) hpl hctx hrt hm ha hsp0 hf_le hrem ht40
      rfl rfl rfl rfl rfl (by dsimp only [r2]; simp) (simdV10To15Eq_upd (simdV10To15Eq_upd hsimd)) hwand)

/-! ## 2. `+0x16b4..+0x1738` Frame Setup & `receiver_chains` Clone Loop (`+0x19c0..+0x1a1c`) -/

set_option maxHeartbeats 400000 in
theorem mdp_setup_16b4_to_1738 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {rb0 rb : MachineRegs} {spF : BitVec 64} {dqCt : Dfrac} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))} {prev : List (List (BitVec 8))} {sd : ProtoSessionData}
    {pko20 : List (BitVec 8)}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (ha : MdpArgsValid a)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64) (hpko : pko20.length = 20)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = a.futPtr) (hx25 : rb.x25 = a.pollSretPtr)
    (hx26 : rb.x26 = spF + 0x380#64) (hx27 : rb.x27 = a.remoteAddrPtr) (hx28 : rb.x28 = a.cxPtr)
    (hsimd : SimdV10To15Eq rb0 rb) :
    ReachesAt onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x16b4#64)
      (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1738#64)
      (ctx ∗ regsOwn rb ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ∗
        ptsTo (a.futPtr + 0x258#64) .full pko20 ∗ ptsToUninit (a.futPtr + 0x298#64) 20 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        ptsToUninit spF 0xb0 ∗ ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToUninit (spF + 0xb8#64) 0xbc8)
      (∃ₛ rb' : MachineRegs,
        ⌜rb'.sp = spF ∧ rb'.x19 = a.futPtr ∧ rb'.x20 = a.pollSretPtr ∧
          rb'.x26 = spF + 0x380#64 ∧ rb'.x29 = rb.x29 ∧ SimdV10To15Eq rb0 rb'⌝ ∗
        regsOwn rb' ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ∗
        ptsToUninit (a.futPtr + 0x258#64) 20 ∗ ptsTo (a.futPtr + 0x298#64) .full pko20 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
        ptsToU64 (spF + 0x60#64) .full a.remoteAddrPtr ∗ ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
        ptsToUninit (spF + 0x70#64) 0x18 ∗ ptsToU64 (spF + 0x88#64) .full a.localAddrPtr ∗
        ptsToUninit (spF + 0x90#64) 0x18 ∗ ptsToU64 (spF + 0xa8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToU32 (spF + 0xb8#64) .full (pm.message.messageVersion.zeroExtend 32) ∗ ptsToUninit (spF + 0xbc#64) 4 ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToUninit (spF + 0xc8#64) 0x2e8 ∗
        ptsToU64 (spF + 0x3b0#64) .full a.remoteAddrPtr ∗ ptsToUninit (spF + 0x3b8#64) 4 ∗
        ptsToU8 (spF + 0x3bc#64) .full 3#8 ∗ ptsToUninit (spF + 0x3bd#64) 3 ∗
        ptsToU64 (spF + 0x3c0#64) .full (spF + 0x3bc#64) ∗ ptsToU64 (spF + 0x3c8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0x3d0#64) .full (spF + 0x3b0#64) ∗ ptsToU64 (spF + 0x3d8#64) .full 0#64 ∗
        ptsToU64 (spF + 0x3e0#64) .full 8#64 ∗ ptsToU64 (spF + 0x3e8#64) .full 0#64 ∗
        ptsToUninit (spF + 0x3f0#64) 0x890) := by
  unfold ReachesAt
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have _ := hfut_bnd; have _ := hsp_al; have _ := hsp_bnd
  have hpko_sp : ptsTo (a.futPtr + 0x258#64) .full pko20 =
      (ptsToU128 (a.futPtr + 0x258#64) .full (word128OfBytesLE pko20 0) ∗
        ptsToU32 (a.futPtr + 0x268#64) .full (word32OfBytesLE (pko20.drop 16) 0)) := by
    rw [split_ptsTo_word128 (a.futPtr + 0x258#64) (n := 4) hpko,
        split_ptsTo_word32 ((a.futPtr + 0x258#64) + 16#64) (n := 0) (by simp [hpko]),
        show (pko20.drop 16).drop 4 = [] by simp [hpko], AtomSep.ptsTo_nil, sepConj_emp]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hpko_dst : (ptsToU128 (a.futPtr + 0x298#64) .full (word128OfBytesLE pko20 0) ∗
      ptsToU32 (a.futPtr + 0x2a8#64) .full (word32OfBytesLE (pko20.drop 16) 0)) =
      ptsTo (a.futPtr + 0x298#64) .full pko20 := by
    rw [split_ptsTo_word128 (a.futPtr + 0x298#64) (n := 4) hpko,
        split_ptsTo_word32 ((a.futPtr + 0x298#64) + 16#64) (n := 0) (by simp [hpko]),
        show (pko20.drop 16).drop 4 = [] by simp [hpko], AtomSep.ptsTo_nil, sepConj_emp]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [hpko_sp, ← uninit_merge (a.futPtr + 0x298#64) 16 4 20,
    ← uninit_merge spF 0x58 0x58 0xb0, ← uninit_merge (spF + 0x58#64) 16 0x48 0x58,
    ← uninit_merge (spF + 0x68#64) 8 0x40 0x48, ← uninit_merge (spF + 0x70#64) 0x18 0x28 0x40,
    ← uninit_merge (spF + 0x88#64) 8 0x20 0x28, ← uninit_merge (spF + 0x90#64) 0x18 8 0x20,
    ← uninit_merge (spF + 0xb8#64) 4 0xbc4 0xbc8, ← uninit_merge (spF + 0xbc#64) 4 0xbc0 0xbc4,
    ← uninit_merge (spF + 0xc0#64) 8 0xbb8 0xbc0, ← uninit_merge (spF + 0xc8#64) 0x2e8 0x8d0 0xbb8,
    ← uninit_merge (spF + 0x3b0#64) 8 0x8c8 0x8d0, ← uninit_merge (spF + 0x3b8#64) 4 0x8c4 0x8c8,
    ← uninit_merge (spF + 0x3bc#64) 1 0x8c3 0x8c4, ← uninit_merge (spF + 0x3bd#64) 3 0x8c0 0x8c3,
    ← uninit_merge (spF + 0x3c0#64) 8 0x8b8 0x8c0, ← uninit_merge (spF + 0x3c8#64) 8 0x8b0 0x8b8,
    ← uninit_merge (spF + 0x3d0#64) 8 0x8a8 0x8b0, ← uninit_merge (spF + 0x3d8#64) 8 0x8a0 0x8a8,
    ← uninit_merge (spF + 0x3e0#64) 8 0x898 0x8a0, ← uninit_merge (spF + 0x3e8#64) 8 0x890 0x898]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hunpack_rec : SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ⊢
      ⌜(a.futPtr + 0xe0#64).toNat + 368 ≤ 2 ^ 64⌝ ∗
      RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full prev ∗
      SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd := by
    dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
    rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]; exact Entails.rfl
  refine reaches_apply_sub hunpack_rec (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hrec368⟩
  refine reaches_apply_sub (sessionStructure_peek_cap (a.futPtr + 0xf8#64) sd) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨cap0, RestSS, hcap63⟩
  refine reaches_apply_sub (pksm_peek_msgVer m.Block a.ctPtr dqCt pm innerAddrs) (by sep_frame; exact Entails.rfl) ?_
  have hp70 := ptsToU64_pair_eq (a.futPtr + 0x70#64) a.ctPtr a.remoteAddrPtr
  have hp58 := ptsToU64_pair_eq (spF + 0x58#64) (a.futPtr + 0xf8#64) a.remoteAddrPtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp70 hp58
  dsimp only [MdpArgsBlock]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [hp70]
  refine reaches_with_mdpSub mdpWin16b4Atom 0x16b4 0 hpl hctx mdpWin16b4Atom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with sp := spF, x19 := a.futPtr, x25 := a.pollSretPtr, x26 := spF + 0x380#64, x27 := a.remoteAddrPtr, x28 := a.cxPtr } := by
    cases rb; dsimp only at hsp hx19 hx25 hx26 hx27 hx28 ⊢; rw [hsp, hx19, hx25, hx26, hx27, hx28]
  rw [hr]; sym_steps; sym_branch hcmn
  · exfalso; exact absurd hcmn (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hcap63))
  · refine reaches_exit_sub pl ctx 0x1738#64 ?_; sym_bind_regs r1
    sep_rw [← hp70, ← hp58]
    refine reaches_forget_at (a.futPtr + 0x258#64) 16 ?_; refine reaches_forget_at (a.futPtr + 0x268#64) 4 ?_
    refine reaches_merge_at (a.futPtr + 0x258#64) 16 4 ?_
    have hpack_rec : (RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full prev ∗
        (ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 cap0) ∗ RestSS) ∗
        ((ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 cap0) ∗ RestSS) -∗ SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd)) ⊢
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) := by
      dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
      rw [pure_eq_emp hrec368, emp_sepConj, show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]
      refine Entails.trans ?_ (sepConj_mono_right _ (sepImp_mp_swap (ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 cap0) ∗ RestSS) _))
      sep_perm
    refine reaches_apply_sub hpack_rec (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (sepImp_mp_swap (ptsToU8 (a.ctPtr + 0x70#64) dqCt pm.message.messageVersion)
        (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs))
      (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (Entails.of_eq hpko_dst)
      (by dsimp only [ptsToU128, ptsToU32]; sep_frame; exact Entails.rfl) ?_
    exact reaches_finish_ex r1 ⟨rfl, rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimd⟩
      (by dsimp only [MdpArgsBlock, ptsToU8, ptsToU32, ptsToU64, ptsToU128]
          simp only [Nat.reduceAdd,
            show (a.futPtr + 248#64) - 24#64 = a.futPtr + 224#64 by bv_omega,
            show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 from rfl,
            show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)) = 3#8 from rfl]
          sep_cancel)

set_option maxHeartbeats 400000 in
theorem mdp_clone_receiver_loop {PoolHeap : Nat → Nat → SepProp} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    (hpool : HandshakeSmallPoolFor PoolHeap onExit pl ctx m) {rb0 : MachineRegs}
    {spF outBase totLenBv : BitVec 64} {rem totBytes : Nat}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64)
    (hrem : 208 + m.mallocStackNeed ≤ rem) (htot64 : totBytes < 2 ^ 64) (chs : List ProtoChainData) :
    ∀ (ch : ProtoChainData) (doneBytes : Nat) (srcPtr : BitVec 64) (pa sa : Nat) (rb : MachineRegs),
      doneBytes + 104 * (ch :: chs).length = totBytes →
      (outBase + BitVec.ofNat 64 doneBytes).toNat + 104 * (ch :: chs).length ≤ 2 ^ 64 →
      (∀ c ∈ ch :: chs, ProtoChainCloneBounded c) →
      amortizedChainSliceClonePhys (ch :: chs) ≤ pa → amortizedChainSliceCloneSlots (ch :: chs) ≤ sa →
      rb.sp = spF → rb.x1 = srcPtr → rb.x19 = a.futPtr → rb.x20 = a.pollSretPtr →
      rb.x21 = BitVec.ofNat 64 doneBytes → rb.x22 = BitVec.ofNat 64 totBytes →
      rb.x23 = BitVec.ofNat 64 (ch :: chs).length → rb.x25 = outBase →
      rb.x27 = spF + 0x220#64 → rb.x28 = totLenBv → SimdV10To15Eq rb0 rb →
      ReachesAt onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x19c0#64)
        (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1a1c#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x3f0#64) 104 ∗
          ProtoChainSliceOwn m.Block srcPtr .full (ch :: chs) ∗
          ptsToUninit (outBase + BitVec.ofNat 64 doneBytes) (104 * (ch :: chs).length) ∗ PoolHeap pa sa)
        (∃ₛ rb' : MachineRegs,
          ⌜rb'.sp = spF ∧ rb'.x19 = a.futPtr ∧ rb'.x20 = a.pollSretPtr ∧ rb'.x25 = outBase ∧
            rb'.x27 = spF + 0x220#64 ∧ rb'.x28 = totLenBv ∧ rb'.x29 = rb.x29 ∧ SimdV10To15Eq rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x3f0#64) 104 ∗
          ProtoChainSliceOwn m.Block srcPtr .full (ch :: chs) ∗
          ProtoChainSliceOwn m.Block (outBase + BitVec.ofNat 64 doneBytes) .full (ch :: chs) ∗
          PoolHeap (pa - amortizedChainSliceClonePhys (ch :: chs)) (sa - amortizedChainSliceCloneSlots (ch :: chs))) := by
  induction chs with
  | nil =>
    intro ch doneBytes srcPtr pa sa rb htot hout_bnd hall hpa hsa hsp hx1 hx19 hx20 hx21 hx22 hx23 hx25 hx27 hx28 hsimd
    unfold ReachesAt; have _ := hsp_al; have _ := hrem
    simp only [List.length_singleton] at hx23
    rw [show ProtoChainSliceOwn m.Block srcPtr .full [ch] = ProtoChainOwn m.Block srcPtr .full ch by
          dsimp only [ProtoChainSliceOwn]; rw [sepConj_emp],
        show 104 * [ch].length = 104 from rfl]
    have hout104 : (outBase + BitVec.ofNat 64 doneBytes).toNat + 104 ≤ 2 ^ 64 := by simpa using hout_bnd
    have h3f0_104 : (spF + 0x3f0#64).toNat + 104 ≤ 2 ^ 64 := by bv_omega
    have hch_b : ProtoChainCloneBounded ch := hall ch (.head _)
    dsimp only [amortizedChainSliceClonePhys, amortizedChainSliceCloneSlots] at hpa hsa ⊢
    rw [Nat.add_zero] at hpa hsa ⊢
    refine reaches_with_mdpSub mdpWin189cAtom 0x189c 0x124 hpl hctx mdpWin189cAtom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
    have _ := hsub; have _ := hven mdpWin189cAtom.id 0x13c
    have hr : rb = { rb with
        sp := spF, x1 := srcPtr, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := BitVec.ofNat 64 doneBytes,
        x22 := BitVec.ofNat 64 totBytes, x23 := 1#64, x25 := outBase, x27 := spF + 0x220#64, x28 := totLenBv } := by
      cases rb; dsimp only at hsp hx1 hx19 hx20 hx21 hx22 hx23 hx25 hx27 hx28 ⊢
      rw [hsp, hx1, hx19, hx20, hx21, hx22, hx23, hx25, hx27, hx28]
    rw [hr]; sym_steps; sym_branch hcmp
    · exfalso; simp only [beq_iff_eq] at hcmp
      have ht := congrArg BitVec.toNat hcmp
      rw [ofNat64_toNat (by omega), ofNat64_toNat (by simp at htot; omega)] at ht
      simp at htot; omega
    · sym_steps
      have hp_cl : spF + 1008#64 = spF + 0x3f0#64 ∧ srcPtr = srcPtr ∧ (spF + 0x3f0#64).toNat + 104 ≤ 2 ^ 64 ∧
          ProtoChainCloneBounded ch ∧ amortizedProtoChainClonePhys ch ≤ pa ∧ amortizedProtoChainCloneSlots ch ≤ sa :=
        ⟨rfl, rfl, h3f0_104, hch_b, hpa, hsa⟩
      obtain ⟨_, _, _, _, _, _⟩ := hp_cl
      sym_call (liftMdpAtomOk mdpWin189cAtom 0x189c (hpool.chain_clone_ok m.Block (spF + 0x3f0#64) srcPtr .full ch pa sa))
      have hcs1 := ‹CalleeSavedPreserved _ _›; have hs1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimd) hcs1
      generalize houtE : outBase + BitVec.ofNat 64 doneBytes = outE at hout104 ⊢
      refine reaches_apply_sub (reloc_protoChain m.Block .full ch (spF + 0x3f0#64) outE hout104) (by sep_frame; exact Entails.rfl) ?_
      sym_open_inv as ⟨bs104, hbs104⟩
      rw [ptsTo_eq_words104 (spF + 0x3f0#64) hbs104]; dsimp only [Words104At, Words96At]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sym_steps; refine reaches_exit_sub pl ctx 0x1a1c#64 ?_; sym_bind_regs r2
      repeat rw [← ptsToU128_pair_eq]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hpack_dst : (Words104At outE bs104 ∗ (ptsTo outE .full bs104 -∗ ProtoChainOwn m.Block outE .full ch)) ⊢
          ProtoChainOwn m.Block outE .full ch := by
        rw [← ptsTo_eq_words104 outE hbs104]; exact sepImp_mp_swap _ _
      have hforget_sret : Words104At (spF + 0x3f0#64) bs104 = ptsTo (spF + 0x3f0#64) .full bs104 :=
        (ptsTo_eq_words104 (spF + 0x3f0#64) hbs104).symm
      refine reaches_apply_sub (Entails.of_eq hforget_sret)
        (by dsimp only [Words104At, Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_at (spF + 0x3f0#64) 104 ?_ (hlen := hbs104)
      refine reaches_apply_sub hpack_dst
        (by dsimp only [Words104At, Words96At]; sep_frame; exact Entails.rfl) ?_
      subst houtE
      rw [show ProtoChainSliceOwn m.Block (outBase + BitVec.ofNat 64 doneBytes) .full [ch] =
            ProtoChainOwn m.Block (outBase + BitVec.ofNat 64 doneBytes) .full ch by
          dsimp only [ProtoChainSliceOwn]; rw [sepConj_emp]]
      exact reaches_finish_ex r2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdV10To15Eq_upd hs1⟩ (by sep_cancel)
  | cons ch2 chs2 ih =>
    intro ch doneBytes srcPtr pa sa rb htot hout_bnd hall hpa hsa hsp hx1 hx19 hx20 hx21 hx22 hx23 hx25 hx27 hx28 hsimd
    unfold ReachesAt
    let nRem := (ch2 :: chs2).length
    have hx23' : rb.x23 = BitVec.ofNat 64 (nRem + 1) := hx23
    rw [show ProtoChainSliceOwn m.Block srcPtr .full (ch :: ch2 :: chs2) =
          (ProtoChainOwn m.Block srcPtr .full ch ∗ ProtoChainSliceOwn m.Block (srcPtr + 104#64) .full (ch2 :: chs2)) from rfl]
    have hout104 : (outBase + BitVec.ofNat 64 doneBytes).toNat + 104 ≤ 2 ^ 64 := by dsimp only [List.length_cons] at hout_bnd; omega
    have hsplit_out : ptsToUninit (outBase + BitVec.ofNat 64 doneBytes) (104 * (ch :: ch2 :: chs2).length) =
        (ptsToUninit (outBase + BitVec.ofNat 64 doneBytes) 104 ∗ ptsToUninit (outBase + BitVec.ofNat 64 (doneBytes + 104)) (104 * nRem)) := by
      have h := ptsToUninit_add (addr := outBase + BitVec.ofNat 64 doneBytes) (m := 104) (n := 104 * nRem)
        (by dsimp only [nRem, List.length_cons] at hout_bnd ⊢; omega)
      rw [show (outBase + BitVec.ofNat 64 doneBytes) + BitVec.ofNat 64 104 = outBase + BitVec.ofNat 64 (doneBytes + 104) by bv_omega,
          show 104 + 104 * nRem = 104 * (ch :: ch2 :: chs2).length by dsimp only [nRem, List.length_cons]; omega] at h
      exact h
    sep_rw [hsplit_out]
    have h3f0_104 : (spF + 0x3f0#64).toNat + 104 ≤ 2 ^ 64 := by bv_omega
    have hch_b : ProtoChainCloneBounded ch := hall ch (.head _)
    dsimp only [amortizedChainSliceClonePhys, amortizedChainSliceCloneSlots] at hpa hsa ⊢
    refine reaches_with_mdpSub mdpWin189cAtom 0x189c 0x124 hpl hctx mdpWin189cAtom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
    have _ := hsub; have _ := hven mdpWin189cAtom.id 0x13c
    have hr : rb = { rb with
        sp := spF, x1 := srcPtr, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := BitVec.ofNat 64 doneBytes,
        x22 := BitVec.ofNat 64 totBytes, x23 := BitVec.ofNat 64 (nRem + 1), x25 := outBase, x27 := spF + 0x220#64, x28 := totLenBv } := by
      cases rb; dsimp only at hsp hx1 hx19 hx20 hx21 hx22 hx23' hx25 hx27 hx28 ⊢
      rw [hsp, hx1, hx19, hx20, hx21, hx22, hx23', hx25, hx27, hx28]
    rw [hr]; sym_steps; sym_branch hcmp
    · exfalso; simp only [beq_iff_eq] at hcmp
      have ht := congrArg BitVec.toNat hcmp
      rw [ofNat64_toNat (by omega), ofNat64_toNat (by dsimp only [List.length_cons] at htot; omega)] at ht
      dsimp only [List.length_cons] at htot; omega
    · sym_steps
      have hp_cl : spF + 1008#64 = spF + 0x3f0#64 ∧ srcPtr = srcPtr ∧ (spF + 0x3f0#64).toNat + 104 ≤ 2 ^ 64 ∧
          ProtoChainCloneBounded ch ∧ amortizedProtoChainClonePhys ch ≤ pa ∧ amortizedProtoChainCloneSlots ch ≤ sa :=
        ⟨rfl, rfl, h3f0_104, hch_b, by omega, by omega⟩
      obtain ⟨_, _, _, _, _, _⟩ := hp_cl
      sym_call (liftMdpAtomOk mdpWin189cAtom 0x189c (hpool.chain_clone_ok m.Block (spF + 0x3f0#64) srcPtr .full ch pa sa))
      have hcs1 := ‹CalleeSavedPreserved _ _›; have hs1 := simdV10To15Eq_step (simdV10To15Eq_upd hsimd) hcs1
      generalize houtE : outBase + BitVec.ofNat 64 doneBytes = outE at hout104 ⊢
      refine reaches_apply_sub (reloc_protoChain m.Block .full ch (spF + 0x3f0#64) outE hout104) (by sep_frame; exact Entails.rfl) ?_
      sym_open_inv as ⟨bs104, hbs104⟩
      rw [ptsTo_eq_words104 (spF + 0x3f0#64) hbs104]; dsimp only [Words104At, Words96At]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sym_steps; sym_branch hcbnz
      · refine reaches_exit_sub pl ctx 0x19c0#64 ?_; sym_bind_regs r2
        repeat rw [← ptsToU128_pair_eq]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        have hpack_dst : (Words104At outE bs104 ∗ (ptsTo outE .full bs104 -∗ ProtoChainOwn m.Block outE .full ch)) ⊢
            ProtoChainOwn m.Block outE .full ch := by
          rw [← ptsTo_eq_words104 outE hbs104]; exact sepImp_mp_swap _ _
        have hforget_sret : Words104At (spF + 0x3f0#64) bs104 = ptsTo (spF + 0x3f0#64) .full bs104 :=
          (ptsTo_eq_words104 (spF + 0x3f0#64) hbs104).symm
        refine reaches_apply_sub (Entails.of_eq hforget_sret)
          (by dsimp only [Words104At, Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_at (spF + 0x3f0#64) 104 ?_ (hlen := hbs104)
        refine reaches_apply_sub hpack_dst
          (by dsimp only [Words104At, Words96At]; sep_frame; exact Entails.rfl) ?_
        subst houtE
        have hx21_2 : r2.x21 = BitVec.ofNat 64 (doneBytes + 104) := by dsimp only [r2]; bv_omega
        have hx23_2 : r2.x23 = BitVec.ofNat 64 nRem :=
          ofNat64_sub_one (by omega) (by dsimp only [nRem, List.length_cons] at htot ⊢; omega)
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
          (ih ch2 (doneBytes + 104) (srcPtr + 104#64) (pa - amortizedProtoChainClonePhys ch)
            (sa - amortizedProtoChainCloneSlots ch) r2
            (by dsimp only [List.length_cons] at htot ⊢; omega)
            (by dsimp only [List.length_cons] at hout_bnd ⊢; bv_omega)
            (fun c hc => hall c (.tail _ hc))
            (by dsimp only [amortizedChainSliceClonePhys]; omega)
            (by dsimp only [amortizedChainSliceCloneSlots]; omega)
            rfl rfl rfl rfl hx21_2 rfl hx23_2 rfl rfl rfl (simdV10To15Eq_upd hs1)) ?_
        sym_open_inv as ⟨r3, p1, p2, p3, p4, p5, p6, p7, hs3⟩
        rw [Nat.sub_sub, Nat.sub_sub,
            show ProtoChainSliceOwn m.Block (outBase + BitVec.ofNat 64 doneBytes) .full (ch :: ch2 :: chs2) =
              (ProtoChainOwn m.Block (outBase + BitVec.ofNat 64 doneBytes) .full ch ∗
                ProtoChainSliceOwn m.Block (outBase + BitVec.ofNat 64 (doneBytes + 104)) .full (ch2 :: chs2)) by
              dsimp only [ProtoChainSliceOwn]
              rw [show (outBase + BitVec.ofNat 64 doneBytes) + 104#64 = outBase + BitVec.ofNat 64 (doneBytes + 104) by bv_omega]]
        exact reaches_finish_ex r3 ⟨p1, p2, p3, p4, p5, p6, p7, hs3⟩
          (by dsimp only [amortizedChainSliceClonePhys, amortizedChainSliceCloneSlots]; sep_cancel)
      · exfalso
        have hsub0 : BitVec.ofNat 64 (nRem + 1) - 1#64 = BitVec.ofNat 64 nRem :=
          ofNat64_sub_one (by omega) (by dsimp only [nRem, List.length_cons] at htot ⊢; omega)
        have hne0 : nRem ≠ 0 := by simp [nRem]
        have hz : BitVec.ofNat 64 nRem = 0#64 := by simpa [hsub0, bne_iff_ne] using hcbnz
        exact hne0 ((ofNat64_eq_zero_iff (by dsimp only [nRem, List.length_cons] at htot ⊢; omega)).mp (beq_iff_eq.mpr hz))

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b
