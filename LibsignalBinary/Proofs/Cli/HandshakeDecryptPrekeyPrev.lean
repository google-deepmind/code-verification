/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSignalMessage -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2e -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.ParseProstVarint1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2c
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2

/-!
# `message_decrypt_prekey` Archived-Session Loop (`Cli.HandshakeDecryptPrekeyPrev`)

Assembles the archived-sessions (`previous_sessions`) version-mismatch loop of
`message_decrypt_prekey` (`mdp_prev_loop_1e38_to_2cd4`) on canonical
`prev = [encodeSessionStructure old_sd]` (`old_sd.sessionVersion = 4#32`,
`SessionStructureArchiveBounded old_sd`, `msgVer32 ≠ 4#32`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk MachineRegs SepProp SepPersistent Entails
  ptsTo ptsToU32 ptsToU64 ptsToU128 ptsToUninit StackBelow regsOwn Reaches
  sepConj_assoc sepConj_mono_left sepConj_elim_right sepConj_emp sepExists_intro
  pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord ProstDecodeErrorInnerOwn
  RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  ProtoSessionData OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire MaxLogOffCtx decodeVarintSlowCallSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  reaches_forget_ptsTo reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (CliProstBufCursorOwn)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (SimdV10To15Eq)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpArgs simdV10To15Eq_upd reaches_pers_extract reaches_with_mdpSub
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPool reaches_exit_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  encodeSessionStructure encodeSessionStructure_ne_nil_of_ver_ne_zero
  sessionDecodePhys sessionDecodeSlots SessionStructureArchiveBounded
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c (
  chainMergeSubStack chainMergeSubStack_bounds
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2a (
  mdpPrev1e38Atom mdpPrev1e38Atom_ok
  hrm_ctx_cst8_10_u64 hrm_ctx_cst8_18_u64
  hrm_ctx_hs_cst16_20_u128 hrm_ctx_hs_cst16_50_u128 hrm_ctx_hs_cst16_70_u128
  MdpMergeSavedRegs
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2c (
  cst16Off20Val_eq cst16Off20Val_split
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2 (
  MdpEmptySessionSlotsOwn mdp_decode_old_session_at_2154
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2e (
  PrevSpeSliceOwn uninit_split_2 uninit_split_3
  zero128_split zero64_split_u32 EmptySessionUninitOwn
  split_prev_scratch_3f8 merge_prev_scratch_3f8
  mdp_prev_2070_to_2cd4
)

attribute [local irreducible] mallocPhysCost mallocSlotsCost CliHrmLoadedCtx RuntimeLoadedCtx

/-! ## 1. Archived-Session Loop (`+0x1e38 -> +0x2cd4`) -/

set_option maxHeartbeats 400000 in
/-- Proves the complete archived-session loop (`+0x1e38 -> +0x2cd4`) for a canonical archived
session `prev = [encodeSessionStructure old_sd]` (`old_sd.sessionVersion = 4#32`,
`SessionStructureArchiveBounded old_sd`, `msgVer32 ≠ 4#32`). -/
theorem mdp_prev_loop_1e38_to_2cd4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {K : MlKem}
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (pops : CliProtocolModelOps) (a : MdpArgs)
    (old_sd : ProtoSessionData) (curr : Option ProtoSessionData)
    (msgVer32 : BitVec 32) (errBuf : BitVec 64) (errCap rem pa sa : Nat)
    (rb0 rLoop : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : max (240 + chainMergeSubStack m pops) (432 + m.freeStackNeed) ≤ rem)
    (hver4 : old_sd.sessionVersion = 4#32)
    (harch : SessionStructureArchiveBounded old_sd)
    (hver_ne : msgVer32 ≠ 4#32)
    (hecap_pos : 0 < errCap) (hecap48 : 48 * errCap < 2 ^ 63)
    (hebuf_nz : errBuf ≠ 0#64) (hebuf_al : errBuf.toNat % 8 = 0)
    (hebuf_bd : errBuf.toNat + 48 * errCap ≤ 2 ^ 64)
    (hpa : sessionDecodePhys pops old_sd + pops.callPhys ≤ pa)
    (hsa : sessionDecodeSlots pops old_sd + pops.callSlots ≤ sa)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrt : RuntimeSatisfiesModule pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    {abortPre : SepProp} (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hslow : ∀ p s d dqO dqD b pa sa, AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
        (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
        (fun k bp => ProstDecodeErrorInnerOwn m.Block bp k 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (hsp : rLoop.sp = rb0.sp - 0xcf0#64)
    (hx8 : rLoop.x8 = 1#64)
    (hx19 : rLoop.x19 = a.futPtr) (hx20 : rLoop.x20 = a.pollSretPtr)
    (hx29 : rLoop.x29 = (rb0.sp - 0xcf0#64) + 0xc90#64)
    (hsimd : SimdV10To15Eq rb0 rLoop)
    (hk : ∀ (rOut : MachineRegs) (errCap' pa' sa' : Nat) (errBuf' : BitVec 64),
      2 ≤ errCap' → 48 * errCap' < 2 ^ 63 →
      errBuf' ≠ 0#64 → errBuf'.toNat % 8 = 0 →
      errBuf'.toNat + 48 * errCap' ≤ 2 ^ 64 →
      pa - sessionDecodePhys pops old_sd - pops.callPhys ≤ pa' →
      sa - sessionDecodeSlots pops old_sd - pops.callSlots ≤ sa' →
      rOut.sp = rb0.sp - 0xcf0#64 →
      rOut.x19 = a.futPtr → rOut.x20 = a.pollSretPtr →
      SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2cd4#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow (rb0.sp - 0xcf0#64) rem ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [encodeSessionStructure old_sd] curr ∗
          ptsToUninit ((rb0.sp - 0xcf0#64) + 0x70#64) 0x18 ∗
          ptsToUninit ((rb0.sp - 0xcf0#64) + 0x90#64) 0x18 ∗
          ptsToU32 ((rb0.sp - 0xcf0#64) + 0xb8#64) .full msgVer32 ∗
          ptsToUninit ((rb0.sp - 0xcf0#64) + 0xc8#64) 0x2e8 ∗
          ptsToU64 ((rb0.sp - 0xcf0#64) + 0x3d8#64) .full (BitVec.ofNat 64 errCap') ∗
          ptsToU64 ((rb0.sp - 0xcf0#64) + 0x3e0#64) .full errBuf' ∗
          ptsToU64 ((rb0.sp - 0xcf0#64) + 0x3e8#64) .full 2#64 ∗
          ptsToUninit ((rb0.sp - 0xcf0#64) + 0x3f8#64) 0x888 ∗
          PrevSpeSliceOwn m.Block errBuf' 2 ∗
          ptsToUninit (errBuf' + 96#64) (48 * (errCap' - 2)) ∗
          m.Block errBuf' (48 * errCap') ∗
          m.Heap pa' sa' ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1e38#64)
      (ctx ∗ regsOwn rLoop ∗ StackBelow spF rem ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [encodeSessionStructure old_sd] curr ∗
        ptsToUninit (spF + 0x70#64) 0x18 ∗
        ptsToUninit (spF + 0x90#64) 0x18 ∗
        ptsToU32 (spF + 0xb8#64) .full msgVer32 ∗
        ptsToUninit (spF + 0xc8#64) 0x2e8 ∗
        ptsToU64 (spF + 0x3d8#64) .full (BitVec.ofNat 64 errCap) ∗
        ptsToU64 (spF + 0x3e0#64) .full errBuf ∗
        ptsToU64 (spF + 0x3e8#64) .full 1#64 ∗
        ptsToUninit (spF + 0x3f8#64) 0x888 ∗
        PrevSpeSliceOwn m.Block errBuf 1 ∗
        ptsToUninit (errBuf + 48#64) (48 * (errCap - 1)) ∗
        m.Block errBuf (48 * errCap) ∗
        m.Heap pa sa ∗ Frame) post := by
  intro spF
  have hsp_bnd : spF.toNat + 0xc90 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hc80_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by omega
  let encBs := encodeSessionStructure old_sd
  have henc_ne : encBs ≠ [] :=
    encodeSessionStructure_ne_nil_of_ver_ne_zero (by rw [hver4]; decide)
  have henc_pos : 1 ≤ encBs.length := List.length_pos_of_ne_nil henc_ne
  have henc_24 : encBs.length ≤ 2 ^ 24 :=
    Nat.le_trans harch.2.2.2.2.2.2.2.2.2.2 (by decide)
  dsimp only [SessionRecordRawOwn]
  sym_open_inv as ⟨hrec368⟩
  sym_open_inv [RustVecVecU8Own] as ⟨prevCap, prevBuf, hprev24, hpcap_ge1, hpcap63, hp24_63, hpbuf_nz, hpbuf_al, hpbuf_bd⟩
  dsimp only [List.length_singleton] at hpcap_ge1 ⊢
  have hpcap_ne0 : prevCap ≠ 0 := by omega
  simp only [hpcap_ne0, ↓reduceIte]
  dsimp only [RustVecU8SliceOwn]; rw [sepConj_emp]
  sym_open_inv [RustVecU8Own] as ⟨elemCap, elemPtr, helem24, hecap_ge, hecap63, heptr_nz, heptr_bd⟩
  have hecap_ne0 : elemCap ≠ 0 := by dsimp only [encBs] at henc_pos; omega
  simp only [hecap_ne0, ↓reduceIte]
  have hu70 : ptsToUninit (spF + 0x70#64) 0x18 =
      (ptsToUninit (spF + 0x70#64) 16 ∗ ptsToUninit (spF + 0x80#64) 8) := by
    rw [show (0x18 : Nat) = 16 + 8 from rfl,
        uninit_split_2 (spF + 0x70#64) 16 8 (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hu90 : ptsToUninit (spF + 0x90#64) 0x18 =
      (ptsToUninit (spF + 0x90#64) 16 ∗ ptsToUninit (spF + 0xa0#64) 8) := by
    rw [show (0x18 : Nat) = 16 + 8 from rfl,
        uninit_split_2 (spF + 0x90#64) 16 8 (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have huc8 : ptsToUninit (spF + 0xc8#64) 0x2e8 =
      (ptsToUninit (spF + 0xc8#64) 8 ∗ ptsToUninit (spF + 0xd0#64) 16 ∗
        ptsToUninit (spF + 0xe0#64) 720) := by
    rw [show (0x2e8 : Nat) = 8 + 16 + 720 from rfl,
        uninit_split_3 (spF + 0xc8#64) 8 16 720 (by decide)]
    simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  rw [hu70, hu90, huc8, split_prev_scratch_3f8 spF]
  dsimp only [EmptySessionUninitOwn]
  refine reaches_with_mdpSub mdpPrev1e38Atom 0x1e38 0 hpl hctx mdpPrev1e38Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsubE _ => ?_
  have _ := hsubE
  have hc20 := hrm_ctx_hs_cst16_20_u128 hctx
  have hc50 := hrm_ctx_hs_cst16_50_u128 hpl hctx
  have hc70 := hrm_ctx_hs_cst16_70_u128 hpl hctx
  have hc18 := hrm_ctx_cst8_18_u64 hctx
  have hc10 := hrm_ctx_cst8_10_u64 hctx
  rw [← shiftAtomPl_atomAddr_ne pl messageDecryptPrekeyClosureAtom.id mdpPrev1e38Atom.id _ 0x1e38] at hc20
  rw [← shiftAtomPl_atomAddr_ne pl messageDecryptPrekeyClosureAtom.id mdpPrev1e38Atom.id _ 0x1e38] at hc50
  rw [← shiftAtomPl_atomAddr_ne pl messageDecryptPrekeyClosureAtom.id mdpPrev1e38Atom.id _ 0x1e38] at hc70
  rw [← shiftAtomPl_atomAddr_ne pl messageDecryptPrekeyClosureAtom.id mdpPrev1e38Atom.id _ 0x1e38] at hc18
  rw [← shiftAtomPl_atomAddr_ne pl messageDecryptPrekeyClosureAtom.id mdpPrev1e38Atom.id _ 0x1e38] at hc10
  dsimp only [ptsToU128, ptsToU64] at hc20 hc50 hc70 hc18 hc10
  refine reaches_pers_extract ((sepConj_elim_right _ _).trans hc20) ?_
  refine reaches_pers_extract ((sepConj_elim_right _ _).trans hc50) ?_
  refine reaches_pers_extract ((sepConj_elim_right _ _).trans hc70) ?_
  refine reaches_pers_extract ((sepConj_elim_right _ _).trans hc18) ?_
  refine reaches_pers_extract ((sepConj_elim_right _ _).trans hc10) ?_
  have hr : rLoop = { rLoop with sp := spF, x8 := 1#64, x19 := a.futPtr,
                                 x20 := a.pollSretPtr, x29 := spF + 0xc90#64 } := by
    cases rLoop; dsimp only [spF] at hsp hx8 hx19 hx20 hx29 ⊢
    rw [hsp, hx8, hx19, hx20, hx29]
  rw [hr]; dsimp only [spF]
  rw [show (a.futPtr + 0xe0#64) + 8#64 = a.futPtr + 0xe8#64 by bv_omega,
      cst16Off20Val_eq]
  sym_steps to 0x98; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps 22
  rw [show BitVec.ofNat 64 (2368 + 328) = 0xa88#64 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 from rfl]
  refine reaches_merge_uninit ((rb0.sp - 0xcf0#64) + 0xa88#64) 8 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_steps 5
  rw [show (rb0.sp - 0xcf0#64) + 0xbf8#64 = ((rb0.sp - 0xcf0#64) + 0xc90#64) - 152#64 by bv_omega]
  sym_steps 1
  rw [show ((rb0.sp - 0xcf0#64) + 0xc90#64) - 152#64 = (rb0.sp - 0xcf0#64) + 0xbf8#64 by bv_omega,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 24#64) = 24#64 from rfl,
      show prevBuf + 1#64 * 24#64 = prevBuf + 24#64 by bv_omega]
  sym_branch hcbnz_len
  · sym_bind_regs r2154; refine reaches_exit_sub pl ctx 0x2154#64 ?_
    have hz128 : ∀ p, ptsTo p .full (leBytes128 0#128) =
        (ptsTo p .full (leBytes64 0#64) ∗ ptsTo (p + 8#64) .full (leBytes64 0#64)) := zero128_split
    have hz64 : ∀ p, ptsTo p .full (leBytes64 0#64) =
        (ptsTo p .full (leBytes32 0#32) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32)) := zero64_split_u32
    rw [hz128 ((rb0.sp - 0xcf0#64) + 0x950#64), hz128 ((rb0.sp - 0xcf0#64) + 0x968#64),
        hz128 ((rb0.sp - 0xcf0#64) + 0x980#64), hz128 ((rb0.sp - 0xcf0#64) + 0x998#64),
        hz128 ((rb0.sp - 0xcf0#64) + 0x9b0#64), cst16Off20Val_split ((rb0.sp - 0xcf0#64) + 0x9c8#64),
        show leBytes64 0#64 ++ leBytes64 0#64 = leBytes128 0#128 by decide,
        hz128 ((rb0.sp - 0xcf0#64) + 0xa88#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hz64 ((rb0.sp - 0xcf0#64) + 0xa88#64), hz64 ((rb0.sp - 0xcf0#64) + 0xa90#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hpack_cur :
        (ptsTo ((rb0.sp - 0xcf0#64) + 0xbf8#64) .full (leBytes64 ((rb0.sp - 0xcf0#64) + 0x930#64)) ∗
          ptsTo ((rb0.sp - 0xcf0#64) + 0x930#64) .full (leBytes64 elemPtr) ∗
          ptsTo ((rb0.sp - 0xcf0#64) + 0x938#64) .full (leBytes64 (BitVec.ofNat 64 encBs.length))) ⊢
        CliProstBufCursorOwn ((rb0.sp - 0xcf0#64) + 0xbf8#64) ((rb0.sp - 0xcf0#64) + 0x930#64)
          elemPtr encBs := by
      unfold CliProstBufCursorOwn; dsimp only [ptsToU64]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact pure_sepConj_intro_left ⟨by bv_omega, by bv_omega, by dsimp only [encBs]; omega⟩ Entails.rfl
    sep_rw [hpack_cur]
    have hs2154 : MdpMergeSavedRegs rb0 a prevBuf r2154 :=
      ⟨rfl, rfl, rfl, rfl,
       rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimd⟩
    refine Reaches.mono_pre
      (by dsimp only [MdpEmptySessionSlotsOwn, ptsToU64, ptsToU32, vecNoneNicheWord]; sep_frame; exact Entails.rfl) <|
      mdp_decode_old_session_at_2154 m hpool pops a old_sd msgVer32 prevBuf elemPtr .full
        rem pa sa rb0 r2154 _ post hsp0 hf_le (by omega) hver4 harch hver_ne
        (by omega) (by omega) hpl hctx hrt_ctx hm hrt hwire hp hslow hs2154
        fun r2070 pa1 sa1 hsp_7 hx9_7 hx19_7 hx20_7 _ hx25_7 hx26_7 _ _ hsimd_7 hpa1 hsa1 => ?_
    have hpack_elem :
        (ptsToU64 prevBuf .full (BitVec.ofNat 64 elemCap) ∗
          ptsTo (prevBuf + 8#64) .full (leBytes64 elemPtr) ∗
          ptsTo (prevBuf + 16#64) .full (leBytes64 (BitVec.ofNat 64 encBs.length)) ∗
          ptsTo elemPtr .full encBs ∗
          ptsToUninit (elemPtr + BitVec.ofNat 64 encBs.length) (elemCap - encBs.length) ∗
          m.Block elemPtr elemCap) ⊢
        RustVecU8Own m.Block prevBuf .full encBs := by
      unfold RustVecU8Own; dsimp only [ptsToU64]
      refine Entails.trans ?_ (sepExists_intro _ elemCap)
      refine Entails.trans ?_ (sepExists_intro _ elemPtr)
      simp only [hecap_ne0, ↓reduceIte]
      exact pure_sepConj_intro_left ⟨helem24, hecap_ge, hecap63, heptr_nz, heptr_bd⟩ Entails.rfl
    sep_rw [hpack_elem]
    have hpack_rec :
        (ptsToU64 (a.futPtr + 0xe0#64) .full (BitVec.ofNat 64 prevCap) ∗
          ptsTo (a.futPtr + 0xe8#64) .full (leBytes64 prevBuf) ∗
          ptsToU64 (a.futPtr + 0xf0#64) .full 1#64 ∗
          RustVecU8Own m.Block prevBuf .full encBs ∗
          ptsToUninit (prevBuf + 24#64) (24 * (prevCap - 1)) ∗
          m.Block prevBuf (24 * prevCap) ∗
          OptSessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full curr) ⊢
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [encBs] curr := by
      unfold SessionRecordRawOwn RustVecVecU8Own; dsimp only [ptsToU64]
      refine pure_sepConj_intro_left hrec368 ?_
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ prevCap))
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ prevBuf))
      dsimp only [List.length_singleton, RustVecU8SliceOwn]
      rw [sepConj_emp]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, hpcap_ne0, ↓reduceIte, sepConj_assoc]
      exact pure_sepConj_intro_left
        ⟨hprev24, hpcap_ge1, hpcap63, hp24_63, hpbuf_nz, hpbuf_al, hpbuf_bd⟩ Entails.rfl
    sep_rw [hpack_rec]
    have hcall_st : pops.callStack ≤ chainMergeSubStack m pops :=
      (chainMergeSubStack_bounds m pops).2.2
    refine Reaches.mono_pre
      (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) <|
      mdp_prev_2070_to_2cd4 m pops a old_sd msgVer32 prevBuf errBuf errCap rem pa1 sa1
        rb0 r2070 _ post hsp0 hf_le (by omega) hecap_pos hecap48 hebuf_nz hebuf_al hebuf_bd
        (by omega) (by omega) hpl hctx hrt_ctx hm hlog hp
        hsp_7 hx9_7 hx19_7 hx20_7 hx25_7 hx26_7 hsimd_7
        fun rOut errCap' pa' sa' errBuf' hecap2 hecap48' hebuf_nz' hebuf_al' hebuf_bd'
            hpa' hsa' hsp_o hx19_o hx20_o hsimd_o => ?_
    refine reaches_forget_ptsTo ((rb0.sp - 0xcf0#64) + 0x70#64) 16
      (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_merge_uninit ((rb0.sp - 0xcf0#64) + 0x70#64) 16 8 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo ((rb0.sp - 0xcf0#64) + 0x90#64) 16
      (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_merge_uninit ((rb0.sp - 0xcf0#64) + 0x90#64) 16 8 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo ((rb0.sp - 0xcf0#64) + 0xc8#64) 8
      (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo ((rb0.sp - 0xcf0#64) + 0xd0#64) 16
      (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_merge_uninit ((rb0.sp - 0xcf0#64) + 0xc8#64) 8 16 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 0xcf0#64) + 0xc8#64) 24 720 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    have hm3f8 := merge_prev_scratch_3f8 (rb0.sp - 0xcf0#64)
    sep_rw [Entails.of_eq hm3f8]
    refine Reaches.mono_pre (by sep_frame)
      (hk rOut errCap' pa' sa' errBuf' hecap2 hecap48' hebuf_nz' hebuf_al' hebuf_bd'
        (by omega) (by omega) hsp_o hx19_o hx20_o hsimd_o)
  · exfalso
    simp only [bne_eq_false_iff_eq] at hcbnz_len
    have ht := congrArg BitVec.toNat hcbnz_len
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : encBs.length < 2 ^ 64),
        show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
    dsimp only [encBs] at henc_pos ht; omega

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev
