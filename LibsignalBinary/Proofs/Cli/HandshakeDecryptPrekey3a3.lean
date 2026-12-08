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
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.StoresDropSpe
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeDrops1
import LibsignalBinary.Proofs.Cli.HandshakeDrops3
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `message_decrypt_prekey` Stage B Part 2a3: Version Mismatch & `.err` Branches (`Cli.HandshakeDecryptPrekey3a3`)

Proves the version-mismatch branch (`mdp_ver_mismatch_1db4`, `+0x1db4 -> +0x35bc` directly when
`prev = []` and via `hprev_1e38` when `prev ≠ []`) and the `try_decrypt_with_state` error branches
(`mdp_try_decrypt_err_dup_2d30` and `mdp_try_decrypt_err_gen_2d30`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  Reaches StackBelow regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_elim sepImp_intro)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  lanon_f338034f43cf1bed19add95adef97012_20Atom
  lanon_f338034f43cf1bed19add95adef97012_20AtomId
  libsignal_cli_handshake_cst16_off40Atom
  libsignal_cli_handshake_cst16_off40AtomId)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord SignalProtocolErrorAnyOwn
  RustVecVecU8Own ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PreKeySignalMessageOwn PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl_atomAddr_self)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (rawVecGrowOneSpec_frameX16 rawVecGrowOneSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30)
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom
  tryDecryptFromRecordClosureSpec_frameX16 tryDecryptFromRecordClosureSpec_frameX30
  try_decrypt_from_record_closure_ok)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (pure_eq_emp reaches_contradict_false reaches_mat_uninit
  ofNat64_eq_zero_iff reaches_strip_alloc_pure alloc_u8_pure)
open LibsignalBinary.Proofs.Cli.HandshakeDrops1 (handshake_drop_glue_spe_any_hrm_ok)
open LibsignalBinary.Proofs.Cli.HandshakeDrops3 (handshake_drop_glue_session_structure_hrm_ok)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (reloc_speAnyOwn)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (leBytes128_word128_exact split_ptsTo_word128)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (spe_copy_tag_own)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (ptsToU128_pair_eq readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  hrm_ctx_lanon_20 hrm_ctx_hs_cst16_40 MdpSavedRegs SimdV10To15Eq simdV10To15Eq_step)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpArgs MdpArgsValid simdV10To15Eq_upd
  reaches_pers_extract sepImp_mp_swap liftMdpSymOk liftMdpAtomOk reaches_with_mdpSub forget_ptsTo_len)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (MdpArgsBlock MdpPostCloneStackOwn
  reaches_with_maxLogSub uninit_merge reaches_forget_at reaches_exit_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 (mdpWin1d90Atom mdpWin2d30Atom
  mdpWin2e7cAtom mdpWin34a4Atom mdpWin1d90Atom_ok mdpWin2d30Atom_ok mdpWin2e7cAtom_ok
  mdpWin34a4Atom_ok SpeSliceOwn reaches_forget_stack_hdr split_ptsTo_48_q3
  pack_dec_failed_spe_wand lanon20_bytes_q0_b16 mdp_rawvec_dealloc_and_err_34d0)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (stripMdpSub_disc128 lanon20_split_sub
  cst16_40_u128_sub uninit_merge_off mdp_ver_mismatch_2cd4)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  LibsignalBinary.Proofs.Protocol.DropGlue.dropGlueSessionStructureSpec_frameX16
  LibsignalBinary.Proofs.Protocol.DropGlue.dropGlueSessionStructureSpec_frameX30
  dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30
  rawVecGrowOneSpec_frameX16 rawVecGrowOneSpec_frameX30
  tryDecryptFromRecordClosureSpec_frameX16 tryDecryptFromRecordClosureSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

private theorem split_ptsTo_48_p32 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 48) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE (bs.drop 16) 0)) ∗
        ptsToU128 (p + 32#64) .full (word128OfBytesLE (bs.drop 32) 0)) := by
  rw [split_ptsTo_48_q3 p h, ← sepConj_assoc, ptsToU128_pair_eq]

private theorem forget_pair128 (p : BitVec 64) (x y : BitVec 128) :
    ptsTo p .full (leBytes128 x ++ leBytes128 y) ⊢ |==> ptsToUninit p 32 :=
  forget_ptsTo_len p _ 32 rfl

theorem peek_sessionRecord_prev_len (block : BitVec 64 → Nat → SepProp)
    (recPtr : BitVec 64) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) :
    SessionRecordRawOwn block recPtr .full prev curr ⊢
      ∃ₛ rest : SepProp,
        ⌜prev.length < 2 ^ 63⌝ ∗
        ptsToU64 (recPtr + 16#64) .full (BitVec.ofNat 64 prev.length) ∗ rest ∗
        ((ptsToU64 (recPtr + 16#64) .full (BitVec.ofNat 64 prev.length) ∗ rest) -∗
          SessionRecordRawOwn block recPtr .full prev curr) := by
  conv_lhs => dsimp only [SessionRecordRawOwn, RustVecVecU8Own]
  refine pure_sepConj_elim_left fun hrec => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
  conv_lhs => simp only [↓reduceIte, sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hv24, hle, hc63, hbnz, hbbnd⟩ => ?_
  let rest := ptsToU64 recPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (recPtr + 8#64) .full bufPtr ∗
    (if cap = 0 then emp else
      LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8SliceOwn block bufPtr .full prev ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * prev.length)) (24 * (cap - prev.length)) ∗
      block bufPtr (24 * cap)) ∗
    OptSessionStructureOwn block (recPtr + 0x18#64) .full curr
  refine Entails.trans ?_ (sepExists_intro _ rest)
  refine pure_sepConj_intro_left (by omega) ?_
  have hw : emp ⊢ (ptsToU64 (recPtr + 16#64) .full (BitVec.ofNat 64 prev.length) ∗ rest) -∗
      SessionRecordRawOwn block recPtr .full prev curr := by
    refine sepImp_intro ?_; rw [emp_sepConj]; dsimp only [SessionRecordRawOwn, RustVecVecU8Own, rest]
    refine pure_sepConj_intro_left hrec ?_
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ cap))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ bufPtr))
    simp only [↓reduceIte]
    rw [pure_eq_emp ⟨hv24, hle, hc63, hbnz, hbbnd⟩, emp_sepConj]; sep_perm
  have hperm : (ptsToU64 recPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (recPtr + 8#64) .full bufPtr ∗
      ptsToU64 (recPtr + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
      (if cap = 0 then emp else
        LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8SliceOwn block bufPtr .full prev ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * prev.length)) (24 * (cap - prev.length)) ∗
        block bufPtr (24 * cap)) ∗
      OptSessionStructureOwn block (recPtr + 0x18#64) .full curr) =
      (ptsToU64 (recPtr + 16#64) .full (BitVec.ofNat 64 prev.length) ∗ rest ∗ emp) := by
    dsimp only [rest]; rw [sepConj_emp]; sep_perm
  rw [hperm]; exact sepConj_mono_right _ (sepConj_mono_right _ hw)

/-! ## 1. Version-Mismatch Branch (`+0x1db4 -> +0x35bc` on `prev = []`, `+0x1e38` Callback on `prev ≠ []`) -/

set_option maxHeartbeats 400000 in
theorem mdp_ver_mismatch_1db4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortPre : SepProp}
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {dqCt : Dfrac}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {prev : List (List (BitVec 8))} {sd : ProtoSessionData} {pko20 : List (BitVec 8)}
    {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (ha : MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 432 + pops.callStack + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hpa : pops.callPhys + mallocPhysCost 17 ≤ pa) (hsa : pops.callSlots + mallocSlotsCost 17 ≤ sa)
    (hpko : pko20.length = 20)
    (hsp : rb.sp = rb0.sp - 0xcf0#64)
    (hx9 : rb.x9 = (pm.message.messageVersion.zeroExtend 32).zeroExtend 64)
    (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr)
    (hx27 : rb.x27 = (rb0.sp - 0xcf0#64) + 0x220#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : ∀ pa' sa', pa - pops.callPhys - mallocPhysCost 17 ≤ pa' →
      sa - pops.callSlots - mallocSlotsCost 17 ≤ sa' →
      (PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
        ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗ m.Heap pa' sa') ∗
        (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ Frame) ⊢ Out)
    (hprev_1e38 : prev ≠ [] →
      ∀ (errCap pa1 sa1 : Nat) (errBuf : BitVec 64) (rLoop : MachineRegs),
        0 < errCap → 48 * errCap < 2 ^ 63 → errBuf ≠ 0#64 → errBuf.toNat % 8 = 0 →
        errBuf.toNat + 48 * errCap ≤ 2 ^ 64 →
        pa - pops.callPhys ≤ pa1 → sa - pops.callSlots ≤ sa1 →
        rLoop.sp = rb0.sp - 0xcf0#64 → rLoop.x8 = BitVec.ofNat 64 prev.length →
        rLoop.x19 = a.futPtr → rLoop.x20 = a.pollSretPtr → rLoop.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 →
        rLoop.x29 = rb.x29 → SimdV10To15Eq rb0 rLoop →
        let spF := rb0.sp - 0xcf0#64
        Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1e38#64)
          (ctx ∗ regsOwn rLoop ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
            ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
            SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ∗
            ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗ ptsTo (a.futPtr + 0x298#64) .full pko20 ∗
            ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
            ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
            ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
            ptsToU64 (spF + 0x60#64) .full a.remoteAddrPtr ∗ ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
            ptsToUninit (spF + 0x70#64) 0x18 ∗ ptsToU64 (spF + 0x88#64) .full a.localAddrPtr ∗
            ptsToUninit (spF + 0x90#64) 0x18 ∗ ptsToU64 (spF + 0xa8#64) .full a.ctPtr ∗
            ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
            ptsToU32 (spF + 0xb8#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
            ptsToUninit (spF + 0xbc#64) 4 ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
            ptsToUninit (spF + 0xc8#64) 0x2e8 ∗
            ptsToU64 (spF + 0x3b0#64) .full a.remoteAddrPtr ∗ ptsToUninit (spF + 0x3b8#64) 4 ∗
            ptsToU8 (spF + 0x3bc#64) .full 3#8 ∗ ptsToUninit (spF + 0x3bd#64) 3 ∗
            ptsToU64 (spF + 0x3c0#64) .full (spF + 0x3bc#64) ∗ ptsToU64 (spF + 0x3c8#64) .full a.ctPtr ∗
            ptsToU64 (spF + 0x3d0#64) .full (spF + 0x3b0#64) ∗
            ptsToU64 (spF + 0x3d8#64) .full (BitVec.ofNat 64 errCap) ∗
            ptsToU64 (spF + 0x3e0#64) .full errBuf ∗
            ptsToU64 (spF + 0x3e8#64) .full 1#64 ∗
            ptsToU64 (spF + 0x3f0#64) .full vecNoneNicheWord ∗
            ptsToUninit (spF + 0x3f8#64) 0x888 ∗
            SpeSliceOwn m.Block errBuf 1 ∗
            ptsToUninit (errBuf + 48#64) (48 * (errCap - 1)) ∗
            m.Block errBuf (48 * errCap) ∗
            PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
            MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa1 sa1 ∗ Frame)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out)) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1db4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗ ptsTo (a.futPtr + 0x298#64) .full pko20 ∗
        ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        MdpPostCloneStackOwn m spF a pm sd ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out) := by
  intro spF; dsimp only [MdpPostCloneStackOwn]
  have hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3d8_al : (spF + 0x3d8#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have haa0_al : (spF + 0xaa0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have haa0_nz : spF + 0xaa0#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  sep_rw [← uninit_merge_off spF 0x3f0 8 0x6a8 0x3f8 0x6b0,
    ← uninit_merge_off spF 0x3f8 4 0x6a4 0x3fc 0x6a8,
    ← uninit_merge_off spF 0x3fc 36 0x680 0x420 0x6a4]
  refine reaches_mat_uninit (spF + 0x3fc#64) 36 (by sep_frame; exact Entails.rfl) fun pad36 hl36 => ?_
  sep_rw [peek_sessionRecord_prev_len m.Block (a.futPtr + 0xe0#64) prev (some sd)]
  sym_open_inv as ⟨recRest, hprev63⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_mdpSub mdpWin1d90Atom 0x1d90 0x24 hpl hctx mdpWin1d90Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub hno_ven => ?_
  have _ := hsub
  have _ := hno_ven mdpWin1d90Atom.id 0x4c
  have _ := hno_ven mdpWin1d90Atom.id 0x64
  have _ := hno_ven mdpWin1d90Atom.id 0x94
  have _ := hspF_al; have _ := hrem; have _ := h3d8_al; have _ := haa0_al; have _ := haa0_nz
  have hr : rb = { rb with sp := spF, x9 := (pm.message.messageVersion.zeroExtend 32).zeroExtend 64,
                           x19 := a.futPtr, x20 := a.pollSretPtr, x27 := spF + 0x220#64 } := by
    cases rb; dsimp only at hsp hx9 hx19 hx20 hx27 ⊢; rw [hsp, hx9, hx19, hx20, hx27]
  rw [hr]; dsimp only [spF]; sym_steps 10
  sym_call (liftMdpAtomOk mdpWin1d90Atom 0x1d90 (try_decrypt_from_record_closure_ok hctx hlog))
  have hcs1 := ‹CalleeSavedPreserved _ _›; sym_steps 5
  have ⟨_, h3d8_16, h1_48, hnil_le, hmax62, hpa_c, hsa_c⟩ :
      ((rb0.sp - 0xcf0#64) + 0x3d8#64).toNat % 8 = 0 ∧
      ((rb0.sp - 0xcf0#64) + 0x3d8#64).toNat + 16 ≤ 2 ^ 64 ∧
      1 ≤ 48 ∧ ([] : List (BitVec 8)).length ≤ 48 * 0 ∧ 48 * max 4 (2 * 0) < 2 ^ 62 ∧
      pops.callPhys ≤ pa ∧ pops.callSlots ≤ sa :=
    ⟨h3d8_al, by bv_omega, by decide, by decide, by decide, by omega, by omega⟩
  have _ := h3d8_16; have _ := h1_48; have _ := hnil_le; have _ := hmax62; have _ := hpa_c; have _ := hsa_c
  sym_call (liftMdpSymOk mdpWin1d90Atom 0x1d90
    (hp.grow_one_spe_ok ((rb0.sp - 0xcf0#64) + 0x3d8#64) 8#64 0 [] pa sa (by decide)))
  have hcs2 := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨errCap, errBuf, pa1, sa1, hcap_pos, _, hcap48, hbuf_nz, hbuf_al, hbuf_bnd, hpa1, hsa1⟩
  dsimp only [List.length_nil, Nat.sub_zero]
  simp only [AtomSep.ptsTo_nil, emp_sepConj]
  let msgVer32 := pm.message.messageVersion.zeroExtend 32
  have hl8_6 : (leBytes64 0x8000000000000006#64).length = 8 := rfl
  have hl4_v : (leBytes32 msgVer32).length = 4 := rfl
  let spe6Bs := leBytes64 0x8000000000000006#64 ++ (leBytes32 msgVer32 ++ pad36)
  have hspe6_len : spe6Bs.length = 48 := by simp [spe6Bs, hl8_6, hl4_v, hl36]
  have hpack_src : (ptsToU64 ((rb0.sp - 0xcf0#64) + 0x3f0#64) .full 0x8000000000000006#64 ∗
      ptsToU32 ((rb0.sp - 0xcf0#64) + 0x3f8#64) .full msgVer32 ∗
      ptsTo ((rb0.sp - 0xcf0#64) + 0x3fc#64) .full pad36) =
      ptsTo ((rb0.sp - 0xcf0#64) + 0x3f0#64) .full spe6Bs := by
    dsimp only [spe6Bs, ptsToU64, ptsToU32]
    rw [ptsTo_append (addr := (rb0.sp - 0xcf0#64) + 0x3f0#64) (by simp [hl8_6, hl4_v, hl36]),
        hl8_6,
        show ((rb0.sp - 0xcf0#64) + 0x3f0#64) + BitVec.ofNat 64 8 = (rb0.sp - 0xcf0#64) + 0x3f8#64 by bv_omega,
        ptsTo_append (addr := (rb0.sp - 0xcf0#64) + 0x3f8#64) (by simp [hl4_v, hl36]),
        hl4_v,
        show ((rb0.sp - 0xcf0#64) + 0x3f8#64) + BitVec.ofNat 64 4 = (rb0.sp - 0xcf0#64) + 0x3fc#64 by bv_omega]
  have hsplit_eb : ptsToUninit errBuf (48 * errCap) =
      (ptsToUninit errBuf 32 ∗ ptsToUninit (errBuf + 32#64) 16 ∗
        ptsToUninit (errBuf + 48#64) (48 * (errCap - 1))) := by
    rw [← uninit_merge errBuf 48 (48 * (errCap - 1)) (48 * errCap),
        ← uninit_merge errBuf 32 16 48]
    simp only [sepConj_assoc]
  sep_rw [hpack_src, split_ptsTo_48_p32 ((rb0.sp - 0xcf0#64) + 0x3f0#64) hspe6_len, hsplit_eb]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps 11
  sym_call (liftMdpAtomOk mdpWin1d90Atom 0x1d90
    (handshake_drop_glue_session_structure_hrm_ok m ((rb0.sp - 0xcf0#64) + 0xaa0#64) sd pa1 sa1 hpl hctx hrt hm))
  have hcs3 := ‹CalleeSavedPreserved _ _›
  have hsrc_8_40 : (ptsTo ((rb0.sp - 0xcf0#64) + 0x3f0#64) .full
        (leBytes128 (word128OfBytesLE spe6Bs 0) ++ leBytes128 (word128OfBytesLE (spe6Bs.drop 16) 0)) ∗
      ptsToU128 ((rb0.sp - 0xcf0#64) + 0x410#64) .full (word128OfBytesLE (spe6Bs.drop 32) 0)) =
      (ptsToU64 ((rb0.sp - 0xcf0#64) + 0x3f0#64) .full 0x8000000000000006#64 ∗
        ptsTo ((rb0.sp - 0xcf0#64) + 0x3f8#64) .full (leBytes32 msgVer32 ++ pad36)) := by
    have hq := split_ptsTo_48_p32 ((rb0.sp - 0xcf0#64) + 0x3f0#64) hspe6_len
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq
    rw [← hq]
    dsimp only [spe6Bs, ptsToU64]
    rw [ptsTo_append (addr := (rb0.sp - 0xcf0#64) + 0x3f0#64) (by simp [hl8_6, hl4_v, hl36]),
        hl8_6,
        show ((rb0.sp - 0xcf0#64) + 0x3f0#64) + BitVec.ofNat 64 8 = (rb0.sp - 0xcf0#64) + 0x3f8#64 by bv_omega]
  have hdst_spe : (ptsTo errBuf .full
        (leBytes128 (word128OfBytesLE spe6Bs 0) ++ leBytes128 (word128OfBytesLE (spe6Bs.drop 16) 0)) ∗
      ptsToU128 (errBuf + 32#64) .full (word128OfBytesLE (spe6Bs.drop 32) 0)) ⊢
      SpeSliceOwn m.Block errBuf 1 := by
    rw [← split_ptsTo_48_p32 errBuf hspe6_len]
    dsimp only [spe6Bs, SpeSliceOwn]; rw [sepConj_emp]
    rw [ptsTo_append (addr := errBuf) (by simp [hl8_6, hl4_v, hl36]),
        hl8_6, show errBuf + BitVec.ofNat 64 8 = errBuf + 8#64 from rfl]
    exact spe_copy_tag_own m.Block errBuf 6 (bs := leBytes32 msgVer32 ++ pad36) (by omega) rfl (by simp [hl4_v, hl36])
  sep_rw [hsrc_8_40]; sym_steps 3
  have hrestore_rec : (ptsToU64 (a.futPtr + 0xf0#64) .full (BitVec.ofNat 64 prev.length) ∗ recRest ∗
      ((ptsToU64 (a.futPtr + 0xf0#64) .full (BitVec.ofNat 64 prev.length) ∗ recRest) -∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd))) ⊢
      SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) :=
    Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm) (sepImp_mp_swap _ _)
  sym_branch hcbz_prev
  · have hp0 : prev.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz_prev
    have hpnil : prev = [] := List.eq_nil_of_length_eq_zero hp0
    subst hpnil; sym_bind_regs r2cd4
    refine reaches_exit_sub pl ctx 0x2cd4#64 ?_
    refine reaches_apply_sub hdst_spe (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub hrestore_rec (by sep_frame; exact Entails.rfl) ?_
    sep_rw [forget_ptsTo_len ((rb0.sp - 0xcf0#64) + 0x3f8#64) (leBytes32 msgVer32 ++ pad36) 40 (by simp [hl4_v, hl36]),
      uninit_merge_off (rb0.sp - 0xcf0#64) 0x3f8 40 0x680 0x420 0x6a8,
      uninit_merge_off (rb0.sp - 0xcf0#64) 0x3f8 0x6a8 344 0xaa0 0x800,
      uninit_merge_off (rb0.sp - 0xcf0#64) 0x3f8 0x800 0x88 0xbf8 0x888]
    have hc_ne : errCap ≠ 0 := by omega
    have h2cd4 := mdp_ver_mismatch_2cd4 m a (rem := rem) (prev := []) (sd := sd) (errCap := errCap)
      (errLen := 1) (errBuf := errBuf) (pko20 := pko20) (msgVer32 := msgVer32)
      (rb := r2cd4) (pa := pa1) (sa := sa1)
      (Frame := PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ Frame)
      hpl hctx hrt hm hlog ha hsp0 hf_le (by omega) (by omega) (by omega)
      hcap_pos hcap48 (fun _ => hbuf_nz) (fun _ => hbuf_bnd) hpko
      rfl rfl rfl
      (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_step (simdV10To15Eq_step
        (simdV10To15Eq_upd hsimd) hcs1) hcs2) hcs3))
      (fun pa' sa' hpa' hsa' => hwand pa' sa' (by omega) (by omega))
    exact Reaches.mono_pre (by simp only [hc_ne, ↓reduceIte]; sep_perm) h2cd4
  · have hp_ne : prev ≠ [] := fun hnil => by subst hnil; simp at hcbz_prev
    sym_bind_regs rLoop
    refine reaches_exit_sub pl ctx 0x1e38#64 ?_
    refine reaches_apply_sub hdst_spe (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub hrestore_rec (by sep_frame; exact Entails.rfl) ?_
    sep_rw [forget_ptsTo_len ((rb0.sp - 0xcf0#64) + 0x3f8#64) (leBytes32 msgVer32 ++ pad36) 40 (by simp [hl4_v, hl36]),
      uninit_merge_off (rb0.sp - 0xcf0#64) 0x3f8 40 0x680 0x420 0x6a8,
      uninit_merge_off (rb0.sp - 0xcf0#64) 0x3f8 0x6a8 344 0xaa0 0x800,
      uninit_merge_off (rb0.sp - 0xcf0#64) 0x3f8 0x800 0x88 0xbf8 0x888]
    have h1e38 := hprev_1e38 hp_ne errCap pa1 sa1 errBuf rLoop hcap_pos hcap48 hbuf_nz hbuf_al hbuf_bnd hpa1 hsa1
      rfl rfl rfl rfl rfl rfl
      (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_step (simdV10To15Eq_step
        (simdV10To15Eq_upd hsimd) hcs1) hcs2) hcs3))
    exact Reaches.mono_pre (by sep_perm) h1e38

/-! ## 2. `try_decrypt_with_state` `.err` Branches (`+0x2d30..+0x3558 -> +0x35bc`) -/

theorem mdp_try_decrypt_err_dup_2d30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {pl40 pko20 : List (BitVec 8)}
    {msgVer32 : BitVec 32} {prev : List (List (BitVec 8))} {sd sdErr : ProtoSessionData}
    {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (ha : MdpArgsValid a)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat) (hrem : 208 + m.freeStackNeed ≤ rem)
    (hl40 : pl40.length = 40) (hpko : pko20.length = 20)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx8 : rb.x8 = 0x8000000000000017#64)
    (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr)
    (hx27 : rb.x27 = (rb0.sp - 0xcf0#64) + 0x220#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : (PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
      ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
      ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗ m.Heap pa sa) ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2d30#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗ ptsTo (a.futPtr + 0x298#64) .full pko20 ∗
        ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
        ptsToU64 (spF + 0x60#64) .full a.remoteAddrPtr ∗ ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
        ptsToUninit (spF + 0x70#64) 0x18 ∗ ptsToU64 (spF + 0x88#64) .full a.localAddrPtr ∗
        ptsToUninit (spF + 0x90#64) 0x18 ∗ ptsToU64 (spF + 0xa8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗ ptsToU32 (spF + 0xb8#64) .full msgVer32 ∗
        ptsToUninit (spF + 0xbc#64) 4 ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToUninit (spF + 0xc8#64) 0x1c0 ∗ ptsTo (spF + 0x288#64) .full pl40 ∗
        ptsToUninit (spF + 0x2b0#64) 0x100 ∗
        ptsToU64 (spF + 0x3b0#64) .full a.remoteAddrPtr ∗ ptsToUninit (spF + 0x3b8#64) 4 ∗
        ptsToU8 (spF + 0x3bc#64) .full 3#8 ∗ ptsToUninit (spF + 0x3bd#64) 3 ∗
        ptsToU64 (spF + 0x3c0#64) .full (spF + 0x3bc#64) ∗ ptsToU64 (spF + 0x3c8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0x3d0#64) .full (spF + 0x3b0#64) ∗ ptsToU64 (spF + 0x3d8#64) .full 0#64 ∗
        ptsToU64 (spF + 0x3e0#64) .full 8#64 ∗ ptsToU64 (spF + 0x3e8#64) .full 0#64 ∗
        ptsToUninit (spF + 0x3f0#64) 0x6b0 ∗
        SessionStructureOwn m.Block (spF + 0xaa0#64) .full sdErr ∗
        ptsToUninit (spF + 0xbf8#64) 0x88 ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out) := by
  intro spF
  have hsret48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1
  have hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have haa0_al : (spF + 0xaa0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have haa0_nz : spF + 0xaa0#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  refine reaches_with_mdpSub mdpWin2d30Atom 0x2d30 0 hpl hctx mdpWin2d30Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with sp := spF, x8 := 0x8000000000000017#64, x19 := a.futPtr,
                           x20 := a.pollSretPtr, x27 := spF + 0x220#64 } := by
    cases rb; dsimp only at hsp hx8 hx19 hx20 hx27 ⊢; rw [hsp, hx8, hx19, hx20, hx27]
  rw [hr]; dsimp only [spF]; sym_steps 6; sym_bind_regs r34a4
  refine reaches_exit_sub pl ctx 0x34a4#64 ?_
  refine reaches_with_mdpSub mdpWin34a4Atom 0x34a4 0 hpl hctx mdpWin34a4Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub2 hno_ven => ?_
  have _ := hsub2; have _ := hno_ven mdpWin34a4Atom.id 0x4
  have _ := hspF_al; have _ := hrem; have _ := haa0_al; have _ := haa0_nz
  sym_steps 1
  sym_call (liftMdpAtomOk mdpWin34a4Atom 0x34a4
    (handshake_drop_glue_session_structure_hrm_ok m ((rb0.sp - 0xcf0#64) + 0xaa0#64) sdErr pa sa hpl hctx hrt hm))
  have hcs := ‹CalleeSavedPreserved _ _›; sym_steps 3
  sym_bind_regs r34d0; refine reaches_exit_sub pl ctx 0x34d0#64 ?_
  refine reaches_forget_stack_hdr (rb0.sp - 0xcf0#64) a msgVer32 hsp_bnd (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x3e0#64) 8 ?_
  refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x3e8#64) 8 ?_
  sep_rw [uninit_merge_off (rb0.sp - 0xcf0#64) 0x3e0 8 8 0x3e8 16,
    uninit_merge_off (rb0.sp - 0xcf0#64) 0x3e0 16 0x6b0 0x3f0 0x6c0,
    uninit_merge_off (rb0.sp - 0xcf0#64) 0x3e0 0x6c0 344 0xaa0 0x818,
    uninit_merge_off (rb0.sp - 0xcf0#64) 0x3e0 0x818 0x88 0xbf8 0x8a0]
  have hwand23 : emp ⊢ ((ptsToU64 a.pollSretPtr .full 0x8000000000000017#64 ∗
      ptsTo (a.pollSretPtr + 8#64) .full pl40) -∗ PollReadyVecResultOwn m.Block a.pollSretPtr none) := by
    dsimp only [PollReadyVecResultOwn]; refine sepImp_intro ?_; rw [emp_sepConj]
    exact spe_copy_tag_own m.Block a.pollSretPtr 23 (bs := pl40) hsret48 rfl hl40
  refine reaches_apply_sub hwand23 (by sep_frame; exact Entails.rfl) ?_
  have h34d0 := mdp_rawvec_dealloc_and_err_34d0 m a (rem := rem) (pa := pa) (sa := sa) (prev := prev) (curr := some sd)
    (errCap := 0) (errBuf := 8#64) (w0 := 0x8000000000000017#64)
    (tail40 := pl40) (pko20 := pko20) (rb := r34d0) (Frame := Frame) hpl hctx hrt hm ha hsp0 hf_le (by omega)
    (by decide) (fun h => False.elim (h rfl)) (by decide) hl40 hpko
    rfl rfl rfl rfl rfl rfl rfl
    (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimd) hcs)) hwand
  exact Reaches.mono_pre (by simp only [↓reduceIte]; sep_perm) h34d0

set_option maxHeartbeats 400000 in
theorem mdp_try_decrypt_err_gen_2d30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortPre : SepProp}
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {w0 : BitVec 64} {bs40 pko20 : List (BitVec 8)}
    {msgVer32 : BitVec 32} {prev : List (List (BitVec 8))} {sd sdErr : ProtoSessionData}
    {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (ha : MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 432 + pops.callStack + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hpa : pops.callPhys + mallocPhysCost 17 ≤ pa) (hsa : pops.callSlots + mallocSlotsCost 17 ≤ sa)
    (hw0_ne23 : w0 ≠ 0x8000000000000017#64) (hl40 : bs40.length = 40) (hpko : pko20.length = 20)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx8 : rb.x8 = w0)
    (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr)
    (hx27 : rb.x27 = (rb0.sp - 0xcf0#64) + 0x220#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : ∀ pa' sa', pa - pops.callPhys - mallocPhysCost 17 ≤ pa' →
      sa - pops.callSlots - mallocSlotsCost 17 ≤ sa' →
      (PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
        ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗ m.Heap pa' sa') ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2d30#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗ ptsTo (a.futPtr + 0x298#64) .full pko20 ∗
        ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
        ptsToU64 (spF + 0x60#64) .full a.remoteAddrPtr ∗ ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
        ptsToUninit (spF + 0x70#64) 0x18 ∗ ptsToU64 (spF + 0x88#64) .full a.localAddrPtr ∗
        ptsToUninit (spF + 0x90#64) 0x18 ∗ ptsToU64 (spF + 0xa8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗ ptsToU32 (spF + 0xb8#64) .full msgVer32 ∗
        ptsToUninit (spF + 0xbc#64) 4 ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToUninit (spF + 0xc8#64) 0x1b8 ∗
        ptsToU64 (spF + 0x280#64) .full w0 ∗ ptsTo (spF + 0x288#64) .full bs40 ∗
        ((ptsToU64 (spF + 0x280#64) .full w0 ∗ ptsTo (spF + 0x288#64) .full bs40) -∗
          SignalProtocolErrorAnyOwn m.Block (spF + 0x280#64) .full) ∗
        ptsToUninit (spF + 0x2b0#64) 0x100 ∗
        ptsToU64 (spF + 0x3b0#64) .full a.remoteAddrPtr ∗ ptsToUninit (spF + 0x3b8#64) 4 ∗
        ptsToU8 (spF + 0x3bc#64) .full 3#8 ∗ ptsToUninit (spF + 0x3bd#64) 3 ∗
        ptsToU64 (spF + 0x3c0#64) .full (spF + 0x3bc#64) ∗ ptsToU64 (spF + 0x3c8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0x3d0#64) .full (spF + 0x3b0#64) ∗ ptsToU64 (spF + 0x3d8#64) .full 0#64 ∗
        ptsToU64 (spF + 0x3e0#64) .full 8#64 ∗ ptsToU64 (spF + 0x3e8#64) .full 0#64 ∗
        ptsToUninit (spF + 0x3f0#64) 0x6b0 ∗
        SessionStructureOwn m.Block (spF + 0xaa0#64) .full sdErr ∗
        ptsToUninit (spF + 0xbf8#64) 0x88 ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out) := by
  intro spF
  have hsret48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1
  have hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3d8_al : (spF + 0x3d8#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have haa0_al : (spF + 0xaa0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have haa0_nz : spF + 0xaa0#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have hl8_w0 : (leBytes64 w0).length = 8 := rfl
  let spe48 := leBytes64 w0 ++ bs40
  have hspe48_len : spe48.length = 48 := by simp [spe48, hl8_w0, hl40]
  have h280_p32 : (ptsToU64 (spF + 0x280#64) .full w0 ∗ ptsTo (spF + 0x288#64) .full bs40) =
      (ptsTo (spF + 0x280#64) .full
          (leBytes128 (word128OfBytesLE spe48 0) ++ leBytes128 (word128OfBytesLE (spe48.drop 16) 0)) ∗
        ptsToU128 (spF + 0x2a0#64) .full (word128OfBytesLE (spe48.drop 32) 0)) := by
    have hm := (ptsTo_append (addr := spF + 0x280#64) (dq := .full)
      (bs1 := leBytes64 w0) (bs2 := bs40) (by simp [hl8_w0, hl40])).symm
    rw [hl8_w0, show (spF + 0x280#64) + BitVec.ofNat 64 8 = spF + 0x288#64 by bv_omega] at hm
    dsimp only [ptsToU64]
    rw [hm, show leBytes64 w0 ++ bs40 = spe48 from rfl, split_ptsTo_48_p32 (spF + 0x280#64) hspe48_len]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [h280_p32, ← uninit_merge_off spF 0x3f0 0x550 0x160 0x940 0x6b0,
    ← uninit_merge_off spF 0x940 32 0x140 0x960 0x160,
    ← uninit_merge_off spF 0x960 16 0x130 0x970 0x140]
  refine reaches_with_maxLogSub mdpWin2d30Atom 0x2d30 hlog (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_mdpSub mdpWin2d30Atom 0x2d30 0 hpl hctx mdpWin2d30Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub hno_ven => ?_
  have _ := hsub
  have _ := hno_ven mdpWin2d30Atom.id 0x44
  have _ := hno_ven mdpWin2d30Atom.id 0x5c
  have _ := hspF_al; have _ := hrem; have _ := h3d8_al; have _ := haa0_al; have _ := haa0_nz
  have hr : rb = { rb with sp := spF, x8 := w0, x19 := a.futPtr, x20 := a.pollSretPtr, x27 := spF + 0x220#64 } := by
    cases rb; dsimp only at hsp hx8 hx19 hx20 hx27 ⊢; rw [hsp, hx8, hx19, hx20, hx27]
  rw [hr]; dsimp only [spF]; sym_steps 5; sym_branch hbeq
  · simp only [beq_iff_eq] at hbeq; exact False.elim (hw0_ne23 (by bv_omega))
  · sym_steps 11
    sym_call (liftMdpAtomOk mdpWin2d30Atom 0x2d30 (try_decrypt_from_record_closure_ok hctx hlog))
    have hcs1 := ‹CalleeSavedPreserved _ _›; sym_steps 5
    have ⟨_, h3d8_16, h1_48, hnil_le, hmax62, hpa_c, hsa_c⟩ :
        ((rb0.sp - 0xcf0#64) + 0x3d8#64).toNat % 8 = 0 ∧
        ((rb0.sp - 0xcf0#64) + 0x3d8#64).toNat + 16 ≤ 2 ^ 64 ∧
        1 ≤ 48 ∧ ([] : List (BitVec 8)).length ≤ 48 * 0 ∧ 48 * max 4 (2 * 0) < 2 ^ 62 ∧
        pops.callPhys ≤ pa ∧ pops.callSlots ≤ sa :=
      ⟨h3d8_al, by bv_omega, by decide, by decide, by decide, by omega, by omega⟩
    have _ := h3d8_16; have _ := h1_48; have _ := hnil_le; have _ := hmax62; have _ := hpa_c; have _ := hsa_c
    sym_call (liftMdpSymOk mdpWin2d30Atom 0x2d30
      (hp.grow_one_spe_ok ((rb0.sp - 0xcf0#64) + 0x3d8#64) 8#64 0 [] pa sa (by decide)))
    have hcs2 := ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨errCap, errBuf, pa1, sa1, hcap_pos, _, hcap48, hbuf_nz, hbuf_al, hbuf_bnd, hpa1, hsa1⟩
    dsimp only [List.length_nil, Nat.sub_zero]
    simp only [AtomSep.ptsTo_nil, emp_sepConj]
    have hrepack_spe : (ptsTo ((rb0.sp - 0xcf0#64) + 0x280#64) .full
          (leBytes128 (word128OfBytesLE spe48 0) ++ leBytes128 (word128OfBytesLE (spe48.drop 16) 0)) ∗
        ptsToU128 ((rb0.sp - 0xcf0#64) + 0x2a0#64) .full (word128OfBytesLE (spe48.drop 32) 0) ∗
        ((ptsToU64 ((rb0.sp - 0xcf0#64) + 0x280#64) .full w0 ∗
          ptsTo ((rb0.sp - 0xcf0#64) + 0x288#64) .full bs40) -∗
          SignalProtocolErrorAnyOwn m.Block ((rb0.sp - 0xcf0#64) + 0x280#64) .full)) ⊢
        SignalProtocolErrorAnyOwn m.Block ((rb0.sp - 0xcf0#64) + 0x280#64) .full := by
      dsimp only [spF] at h280_p32
      rw [← sepConj_assoc, ← h280_p32]; exact sepImp_mp_swap _ _
    refine reaches_apply_sub hrepack_spe (by sep_frame; exact Entails.rfl) ?_
    sep_rw [reloc_speAnyOwn m.Block .full ((rb0.sp - 0xcf0#64) + 0x280#64) errBuf (by omega)]
    sym_open_inv as ⟨relBs, hrel48⟩
    have hsplit_eb : ptsToUninit errBuf (48 * errCap) =
        (ptsToUninit errBuf 32 ∗ ptsToUninit (errBuf + 32#64) 16 ∗
          ptsToUninit (errBuf + 48#64) (48 * (errCap - 1))) := by
      rw [← uninit_merge errBuf 48 (48 * (errCap - 1)) (48 * errCap),
          ← uninit_merge errBuf 32 16 48]
      simp only [sepConj_assoc]
    sep_rw [split_ptsTo_48_p32 ((rb0.sp - 0xcf0#64) + 0x280#64) hrel48, hsplit_eb]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps 17; sym_bind_regs r2e7c
    refine reaches_exit_sub pl ctx 0x2e7c#64 ?_
    have hpack_eb : (ptsTo errBuf .full
          (leBytes128 (word128OfBytesLE relBs 0) ++ leBytes128 (word128OfBytesLE (relBs.drop 16) 0)) ∗
        ptsToU128 (errBuf + 32#64) .full (word128OfBytesLE (relBs.drop 32) 0) ∗
        (ptsTo errBuf .full relBs -∗ SignalProtocolErrorAnyOwn m.Block errBuf .full)) ⊢
        SignalProtocolErrorAnyOwn m.Block errBuf .full := by
      rw [← sepConj_assoc, ← split_ptsTo_48_p32 errBuf hrel48]
      exact sepImp_mp_swap _ _
    refine reaches_apply_sub hpack_eb (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x2a0#64) 16 ?_
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _) ?_
    refine reaches_pers_extract (hrm_ctx_lanon_20 hctx) ?_
    refine reaches_pers_extract (hrm_ctx_hs_cst16_40 hctx) ?_
    sep_rw [forget_pair128 ((rb0.sp - 0xcf0#64) + 0x280#64),
      ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x280 16 16 0x290 32,
      ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x290 8 8 0x298 16,
      ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x2a0 1 15 0x2a1 16,
      lanon20_split_sub pl mdpWin2e7cAtom 0x2e7c, cst16_40_u128_sub pl mdpWin2e7cAtom 0x2e7c]
    refine reaches_with_mdpSub mdpWin2e7cAtom 0x2e7c 0 hpl hctx mdpWin2e7cAtom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hsub2 hno_ven2 => ?_
    have _ := hsub2; have _ := hno_ven2 mdpWin2e7cAtom.id 0x0; have _ := hno_ven2 mdpWin2e7cAtom.id 0xc
    sym_call (liftMdpSymOk mdpWin2e7cAtom 0x2e7c (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt))
    have hcs3 := ‹CalleeSavedPreserved _ _›; sym_steps 2
    obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa1) (sa := sa1) (n := 17)
      (by decide) (by decide) (by omega) (by omega)
    sym_call (liftMdpSymOk mdpWin2e7cAtom 0x2e7c (rust_alloc_in_runtime_ctx m pa1 sa1 hpl.runtime hrt hm))
    have hcs4 := ‹CalleeSavedPreserved _ _›
    let buf17 := (fun {r0 r1 : MachineRegs} (_ : CalleeSavedPreserved r0 r1) => r1.x0) hcs4
    sym_branch hcbz_oom
    · simp only [beq_iff_eq] at hcbz_oom; simp only [hcbz_oom, ne_eq, not_true_eq_false, false_and]
      exact reaches_contradict_false (by sep_cancel)
    · refine reaches_strip_alloc_pure (o := buf17) (n := 17)
        (by sep_frame; exact Entails.rfl) fun hbuf17_nz _ hbuf17_bnd => ?_
      sep_rw [← uninit_merge buf17 16 1 17]
      sym_steps 18; sym_bind_regs r34a4
      refine reaches_exit_sub pl ctx 0x34a4#64 ?_
      refine reaches_with_mdpSub mdpWin34a4Atom 0x34a4 0 hpl hctx mdpWin34a4Atom_ok rfl
        (by sep_frame; exact Entails.rfl) fun hsub3 hno_ven3 => ?_
      have _ := hsub3; have _ := hno_ven3 mdpWin34a4Atom.id 0x4
      have _ := hno_ven3 mdpWin34a4Atom.id 0x1c; have _ := hbuf_al
      sym_steps 1
      sym_call (liftMdpAtomOk mdpWin34a4Atom 0x34a4
        (handshake_drop_glue_session_structure_hrm_ok m ((rb0.sp - 0xcf0#64) + 0xaa0#64) sdErr
          (pa1 - mallocPhysCost 17) (sa1 - mallocSlotsCost 17) hpl hctx hrt hm))
      have hcs5 := ‹CalleeSavedPreserved _ _›; sym_steps 5
      sym_call (liftMdpAtomOk mdpWin34a4Atom 0x34a4
        (handshake_drop_glue_spe_any_hrm_ok m errBuf
          (pa1 - mallocPhysCost 17) (sa1 - mallocSlotsCost 17) hpl hctx hrt hm))
      have hcs6 := ‹CalleeSavedPreserved _ _›; sym_steps 3
      sym_bind_regs r34d0; refine reaches_exit_sub pl ctx 0x34d0#64 ?_
      refine reaches_mat_uninit ((rb0.sp - 0xcf0#64) + 0x2a1#64) 15 (by sep_frame; exact Entails.rfl)
        fun tail15 ht15 => ?_
      have hl8_18 : (leBytes64 0x8000000000000018#64).length = 8 := rfl
      have hl8_17 : (leBytes64 17#64).length = 8 := rfl
      have hl8_buf : (leBytes64 buf17).length = 8 := rfl
      have hc40_split : ptsToU128 ((rb0.sp - 0xcf0#64) + 0x280#64) .full
          (word128OfBytesLE libsignal_cli_handshake_cst16_off40Atom.bytes 0) =
          (ptsToU64 ((rb0.sp - 0xcf0#64) + 0x280#64) .full 0x8000000000000018#64 ∗
            ptsToU64 ((rb0.sp - 0xcf0#64) + 0x288#64) .full 17#64) := by
        have hb : libsignal_cli_handshake_cst16_off40Atom.bytes =
            leBytes64 0x8000000000000018#64 ++ leBytes64 17#64 := by decide
        dsimp only [ptsToU128, ptsToU64]
        rw [leBytes128_word128_exact (by decide), hb,
            ptsTo_append (addr := (rb0.sp - 0xcf0#64) + 0x280#64) (by simp [hl8_18, hl8_17]),
            hl8_18,
            show ((rb0.sp - 0xcf0#64) + 0x280#64) + BitVec.ofNat 64 8 = (rb0.sp - 0xcf0#64) + 0x288#64 by bv_omega]
      let tail40 := leBytes64 17#64 ++ leBytes64 buf17 ++ leBytes64 17#64 ++ ([3#8] ++ tail15)
      have hpack40 : (ptsToU64 ((rb0.sp - 0xcf0#64) + 0x288#64) .full 17#64 ∗
          ptsToU64 ((rb0.sp - 0xcf0#64) + 0x290#64) .full buf17 ∗
          ptsToU64 ((rb0.sp - 0xcf0#64) + 0x298#64) .full 17#64 ∗
          ptsToU8 ((rb0.sp - 0xcf0#64) + 0x2a0#64) .full 3#8 ∗
          ptsTo ((rb0.sp - 0xcf0#64) + 0x2a1#64) .full tail15) =
          ptsTo ((rb0.sp - 0xcf0#64) + 0x288#64) .full tail40 := by
        dsimp only [tail40, ptsToU64, ptsToU8]; simp only [List.append_assoc]
        rw [ptsTo_append (addr := (rb0.sp - 0xcf0#64) + 0x288#64) (by simp [hl8_17, hl8_buf, ht15]),
            hl8_17,
            show ((rb0.sp - 0xcf0#64) + 0x288#64) + BitVec.ofNat 64 8 = (rb0.sp - 0xcf0#64) + 0x290#64 by bv_omega,
            ptsTo_append (addr := (rb0.sp - 0xcf0#64) + 0x290#64) (by simp [hl8_17, hl8_buf, ht15]),
            hl8_buf,
            show ((rb0.sp - 0xcf0#64) + 0x290#64) + BitVec.ofNat 64 8 = (rb0.sp - 0xcf0#64) + 0x298#64 by bv_omega,
            ptsTo_append (addr := (rb0.sp - 0xcf0#64) + 0x298#64) (by simp [hl8_17, ht15]),
            hl8_17,
            show ((rb0.sp - 0xcf0#64) + 0x298#64) + BitVec.ofNat 64 8 = (rb0.sp - 0xcf0#64) + 0x2a0#64 by bv_omega,
            ptsTo_append (addr := (rb0.sp - 0xcf0#64) + 0x2a0#64) (by simp [ht15]),
            show ([3#8] : List (BitVec 8)).length = 1 from rfl,
            show ((rb0.sp - 0xcf0#64) + 0x2a0#64) + BitVec.ofNat 64 1 = (rb0.sp - 0xcf0#64) + 0x2a1#64 by bv_omega]
      sep_rw [hc40_split, lanon20_bytes_q0_b16 buf17 hbuf17_bnd, hpack40,
        uninit_merge errBuf 48 (48 * (errCap - 1)) (48 * errCap)]
      refine reaches_apply_sub
        (pack_dec_failed_spe_wand m.Block a.pollSretPtr buf17 tail15 hsret48 hbuf17_nz hbuf17_bnd ht15)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_stack_hdr (rb0.sp - 0xcf0#64) a msgVer32 hsp_bnd (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x280#64) 8 ?_
      refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x3e0#64) 8 ?_
      refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x3e8#64) 8 ?_
      refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x960#64) 16 ?_
      sep_rw [forget_pair128 ((rb0.sp - 0xcf0#64) + 0x940#64),
        uninit_merge_off (rb0.sp - 0xcf0#64) 0xc8 0x1b8 8 0x280 0x1c0,
        uninit_merge_off (rb0.sp - 0xcf0#64) 0x3e0 8 8 0x3e8 16,
        uninit_merge_off (rb0.sp - 0xcf0#64) 0x3e0 16 0x550 0x3f0 0x560,
        uninit_merge_off (rb0.sp - 0xcf0#64) 0x3e0 0x560 32 0x940 0x580,
        uninit_merge_off (rb0.sp - 0xcf0#64) 0x3e0 0x580 16 0x960 0x590,
        uninit_merge_off (rb0.sp - 0xcf0#64) 0x3e0 0x590 0x130 0x970 0x6c0,
        uninit_merge_off (rb0.sp - 0xcf0#64) 0x3e0 0x6c0 344 0xaa0 0x818,
        uninit_merge_off (rb0.sp - 0xcf0#64) 0x3e0 0x818 0x88 0xbf8 0x8a0]
      have hc_ne : errCap ≠ 0 := by omega
      have h34d0 := mdp_rawvec_dealloc_and_err_34d0 m a (rem := rem)
        (pa := pa1 - mallocPhysCost 17) (sa := sa1 - mallocSlotsCost 17) (prev := prev) (curr := some sd)
        (errCap := errCap) (errBuf := errBuf)
        (w0 := 0x8000000000000018#64) (tail40 := tail40) (pko20 := pko20) (rb := r34d0) (Frame := Frame)
        hpl hctx hrt hm ha
        hsp0 hf_le (by omega) hcap48 (fun _ => hbuf_nz) (by decide)
        (by simp [tail40, hl8_17, hl8_buf, ht15]) hpko
        rfl rfl rfl rfl rfl rfl rfl
        (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_step (simdV10To15Eq_step
          (simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_step
            (simdV10To15Eq_upd hsimd) hcs1) hcs2)) hcs3) hcs4) hcs5) hcs6))
        (hwand (pa1 - mallocPhysCost 17) (sa1 - mallocSlotsCost 17) (by omega) (by omega))
      exact Reaches.mono_pre (by simp only [hc_ne, ↓reduceIte]; sep_perm) h34d0

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a3
