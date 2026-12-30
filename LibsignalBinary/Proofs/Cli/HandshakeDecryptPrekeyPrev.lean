/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2e -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ParseProstVarint1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2c
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `message_decrypt_prekey` Archived-Session Loop (`Cli.HandshakeDecryptPrekeyPrev`)

ProofLib V5 assembly of the archived-sessions (`previous_sessions`) version-mismatch loop of
`message_decrypt_prekey` (`mdp_prev_loop_b307_to_b505`: `b307 → b309 → b324 → ... → b317 → b505`)
on canonical `prev = [encodeSessionStructure old_sd]` (`old_sd.sessionVersion = 4#32`,
`SessionStructureArchiveBounded old_sd`, `msgVer32 ≠ 4#32`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev
open scoped LibsignalBinary.Proofs.Common.IpmBalance

open Arm64 (leBytes32 leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Entails emp
  ptsTo ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  sepConj_assoc sepConj_mono_left sepConj_mono_right sepConj_emp
  sepExists_intro pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open ProofLib.V4 (AllocaId Val)
open ProofLib.Arm64.V4 (arm64V4Arch)
open ProofLib.Core.V5 (MidProg progArch)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  ProtoSessionData OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (CliProstBufCursorOwn)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpArgs MdpEnv MdpHab mdpSymAddr mdpEnvCtx mdpWpBlock
  ab0_bound mdp_wpBlock_elimBupd_of_pures_load u_reclaim8
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPool)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b (adrp_add_eq u_reclaim16)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  encodeSessionStructure encodeSessionStructure_ne_nil_of_ver_ne_zero
  sessionDecodePhys sessionDecodeSlots SessionStructureArchiveBounded
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2a (
  hrm_ctx_cst8_10_u64 hrm_ctx_cst8_18_u64
  hrm_ctx_hs_cst16_20_u128 hrm_ctx_hs_cst16_50_u128 hrm_ctx_hs_cst16_70_u128
  mdpSymAddr_5 mdpSymAddr_42 mdpSymAddr_51 mdpSymAddr_52 mdpSymAddr_53
  mdpPrevLoopArgs
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2c (
  cst16Off20Val cst16Off20Val_eq cst16Off20Val_split
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2 (
  MdpEmptySessionSlotsOwn mdp_decode_old_session_b324
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2e (
  PrevSpeSliceOwn uninit_split_2 uninit_split_3
  zero128_split zero64_split_u32 EmptySessionUninitOwn
  split_prev_scratch_3f8 merge_prev_scratch_3f8
  mdp_prev_b317_to_b505
)

/-! ## 1. Archived-Session Loop (`b307 → b309 → b324 → b317 → b505`) -/

private def HeldCtx (P : SepProp) : SepProp := P

local instance instMdpElimBupdBlk505 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 505 args) :=
  mdp_wpBlock_elimBupd_of_pures_load
    [(.allocaAddr 0 192, [])] .w64 0 _ (by rfl) (by rfl)

set_option maxHeartbeats 1200000 in
/-- Proves the complete archived-session loop (`b307 → b505`, `+0x1e38 → +0x2cd4`) for a canonical
archived session `prev = [encodeSessionStructure old_sd]` (`old_sd.sessionVersion = 4#32`,
`SessionStructureArchiveBounded old_sd`, `msgVer32 ≠ 4#32`). -/
theorem mdp_prev_loop_b307_to_b505 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (hpool : HandshakeSmallPool onExit pl ctx m)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp) (a : MdpArgs)
    (old_sd : ProtoSessionData) (curr : Option ProtoSessionData)
    (msgVer32 : BitVec 32) (errBuf : BitVec 64) (errCap pa sa : Nat)
    (hver4 : old_sd.sessionVersion = 4#32)
    (harch : SessionStructureArchiveBounded old_sd)
    (hver_ne : msgVer32 ≠ 4#32)
    (hecap_pos : 0 < errCap) (hecap48 : 48 * errCap < 2 ^ 63)
    (hebuf_nz : errBuf ≠ 0#64) (hebuf_al : errBuf.toNat % 8 = 0)
    (hebuf_bd : errBuf.toNat + 48 * errCap ≤ 2 ^ 64)
    (hpa : sessionDecodePhys pops old_sd + pops.callPhys ≤ pa)
    (hsa : sessionDecodeSlots pops old_sd + pops.callSlots ≤ sa) :
    (ctx ∗
     SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [encodeSessionStructure old_sd] curr ∗
     ptsToUninit (ab 0 + 0x70#64) 0x18 ∗
     ptsToUninit (ab 0 + 0x90#64) 0x18 ∗
     ptsToU32 (ab 0 + 0xb8#64) .full msgVer32 ∗
     ptsToUninit (ab 0 + 0xc8#64) 0x2e8 ∗
     ptsToU64 (ab 0 + 0x3d8#64) .full (BitVec.ofNat 64 errCap) ∗
     ptsToU64 (ab 0 + 0x3e0#64) .full errBuf ∗
     ptsToU64 (ab 0 + 0x3e8#64) .full 1#64 ∗
     ptsToUninit (ab 0 + 0x3f8#64) 0x888 ∗
     PrevSpeSliceOwn m.Block errBuf 1 ∗
     ptsToUninit (errBuf + 48#64) (48 * (errCap - 1)) ∗
     m.Block errBuf (48 * errCap) ∗
     m.Heap pa sa ∗
     (∀ₛ (errCap' pa' sa' : Nat) (errBuf' : BitVec 64),
       (⌜2 ≤ errCap' ∧ 48 * errCap' < 2 ^ 63 ∧
         errBuf' ≠ 0#64 ∧ errBuf'.toNat % 8 = 0 ∧
         errBuf'.toNat + 48 * errCap' ≤ 2 ^ 64 ∧
         pa - sessionDecodePhys pops old_sd - pops.callPhys ≤ pa' ∧
         sa - sessionDecodeSlots pops old_sd - pops.callSlots ≤ sa'⌝ ∗
        ctx ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [encodeSessionStructure old_sd] curr ∗
        ptsToUninit (ab 0 + 0x70#64) 0x18 ∗
        ptsToUninit (ab 0 + 0x90#64) 0x18 ∗
        ptsToU32 (ab 0 + 0xb8#64) .full msgVer32 ∗
        ptsToUninit (ab 0 + 0xc8#64) 0x2e8 ∗
        ptsToU64 (ab 0 + 0x3d8#64) .full (BitVec.ofNat 64 errCap') ∗
        ptsToU64 (ab 0 + 0x3e0#64) .full errBuf' ∗
        ptsToU64 (ab 0 + 0x3e8#64) .full 2#64 ∗
        ptsToUninit (ab 0 + 0x3f8#64) 0x888 ∗
        PrevSpeSliceOwn m.Block errBuf' 2 ∗
        ptsToUninit (errBuf' + 96#64) (48 * (errCap' - 2)) ∗
        m.Block errBuf' (48 * errCap') ∗
        m.Heap pa' sa') -∗
       mdpWpBlock pl ctx m pops sops ab retPost tailPost 505
         [.int .w64 a.futPtr, .int .w64 a.pollSretPtr,
          .int .w64 (ab 0 + 0xc90#64), .int .w64 1#64])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 307
      [.int .w64 1#64, .int .w64 a.futPtr, .int .w64 a.pollSretPtr,
       .int .w64 (ab 0 + 0xc90#64)] := by
  have hab_bd : (ab 0).toNat + 3200 ≤ 2 ^ 64 := by
    have h := ab0_bound hab (off := 0) (len := 3200) (by decide)
    simpa only [BitVec.add_zero] using h
  let encBs := encodeSessionStructure old_sd
  have henc_ne : encBs ≠ [] :=
    encodeSessionStructure_ne_nil_of_ver_ne_zero (by rw [hver4]; decide)
  have henc_pos : 1 ≤ encBs.length := List.length_pos_of_ne_nil henc_ne
  have henc_24 : encBs.length ≤ 2 ^ 24 :=
    Nat.le_trans harch.2.2.2.2.2.2.2.2.2.2 (by decide)
  -- Prepare .discarded rodata projections indexed by progArch.symAddr s
  let pa_sym (s : Nat) : BitVec 64 :=
    (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
      { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr (mdpEnvCtx pl ctx m pops sops) s
  have hsym_eq : ∀ s, pa_sym s = mdpSymAddr pl s := fun _ => rfl
  have hc20 : ctx ⊢ ptsToU128 (pa_sym 5) .discarded cst16Off20Val := by
    rw [hsym_eq 5, mdpSymAddr_5, ← cst16Off20Val_eq]; exact hrm_ctx_hs_cst16_20_u128 E.hctx
  have hc50 := hrm_ctx_hs_cst16_50_u128 E.hpl E.hctx
  rw [← mdpSymAddr_42 pl, ← hsym_eq 42] at hc50
  have hc70 := hrm_ctx_hs_cst16_70_u128 E.hpl E.hctx
  rw [← mdpSymAddr_51 pl, ← hsym_eq 51] at hc70
  have hc18 := hrm_ctx_cst8_18_u64 E.hctx
  rw [← mdpSymAddr_52 pl, ← hsym_eq 52] at hc18
  have hc10 := hrm_ctx_cst8_10_u64 E.hctx
  rw [← mdpSymAddr_53 pl, ← hsym_eq 53] at hc10
  have hheld_proj : ∀ {P : SepProp}, (ctx ⊢ P) → (HeldCtx ctx ⊢ HeldCtx ctx ∗ P) := fun h => by
    dsimp only [HeldCtx]
    exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right _ h)
  -- Split uninit stack regions for b307 / b309
  have hu70_eq : ptsToUninit (ab 0 + 0x70#64) 0x18 =
      (ptsToUninit (ab 0 + 0x70#64) 16 ∗ ptsToUninit (ab 0 + 0x80#64) 8) := by
    rw [show (0x18 : Nat) = 16 + 8 from rfl, uninit_split_2 (ab 0 + 0x70#64) 16 8 (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hu90_eq : ptsToUninit (ab 0 + 0x90#64) 0x18 =
      (ptsToUninit (ab 0 + 0x90#64) 16 ∗ ptsToUninit (ab 0 + 0xa0#64) 8) := by
    rw [show (0x18 : Nat) = 16 + 8 from rfl, uninit_split_2 (ab 0 + 0x90#64) 16 8 (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have huc8_eq : ptsToUninit (ab 0 + 0xc8#64) 0x2e8 =
      (ptsToUninit (ab 0 + 0xc8#64) 8 ∗ ptsToUninit (ab 0 + 0xd0#64) 16 ∗
        ptsToUninit (ab 0 + 0xe0#64) 720) := by
    rw [show (0x2e8 : Nat) = 8 + 16 + 720 from rfl, uninit_split_3 (ab 0 + 0xc8#64) 8 16 720 (by decide)]
    simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  ipm enter as [hctx, hrec, hu70, hu90, hmver, huc8, h3d8, h3e0, h3e8, hu3f8, hspe, hueb, hblk, hheap, hk]
  -- Hold ctx non-persistently and project all 5 rodata globals into spatial before b307
  ipm have hheld consuming [hctx] by (Entails.rfl : ctx ⊢ HeldCtx ctx)
  ipm have [hheld, hro20] consuming [hheld] by hheld_proj hc20
  ipm have [hheld, hro50] consuming [hheld] by hheld_proj hc50
  ipm have [hheld, hro70] consuming [hheld] by hheld_proj hc70
  ipm have [hheld, hro18] consuming [hheld] by hheld_proj hc18
  ipm have [hheld, hro10] consuming [hheld] by hheld_proj hc10
  -- Unpack SessionRecordRawOwn and its single archived session Vec<u8>
  ipm have [pure hrec368, hprev_vec, hcurr_opt] consuming [hrec] by
    (Entails.rfl : SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [encBs] curr ⊢ _)
  ipm have ⟨pure prevCap, pure prevBuf, pure hpv_p, hpcap, hpbuf, hplen, hprev_body⟩ consuming [hprev_vec] by
    (by dsimp only [RustVecVecU8Own]; exact Entails.rfl :
      RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [encBs] ⊢ _)
  rcases hpv_p with ⟨hprev24, hpcap_ge1, hpcap63, hp24_63, hpbuf_nz, hpbuf_al, hpbuf_bd⟩
  dsimp only [List.length_singleton] at hpcap_ge1 ⊢
  have hpcap_ne0 : prevCap ≠ 0 := by omega
  ipm have [helem_sl, hprev_rem, hprev_blk] consuming [hprev_body] by
    Entails.of_eq (by simp only [hpcap_ne0, ↓reduceIte] :
      (if prevCap = 0 then emp else
        RustVecU8SliceOwn m.Block prevBuf .full [encBs] ∗
        (if (AtomSep.Dfrac.full : AtomSep.Dfrac) = .full then
          ptsToUninit (prevBuf + BitVec.ofNat 64 (24 * 1)) (24 * (prevCap - 1)) ∗
          m.Block prevBuf (24 * prevCap)
         else emp)) =
      (RustVecU8SliceOwn m.Block prevBuf .full [encBs] ∗
        ptsToUninit (prevBuf + 24#64) (24 * (prevCap - 1)) ∗
        m.Block prevBuf (24 * prevCap)))
  ipm have helem_vec consuming [helem_sl] by
    Entails.of_eq (by dsimp only [RustVecU8SliceOwn]; rw [sepConj_emp] :
      RustVecU8SliceOwn m.Block prevBuf .full [encBs] = RustVecU8Own m.Block prevBuf .full encBs)
  ipm have ⟨pure elemCap, pure elemPtr, pure hev_p, hecap, heptr, helen, helem_body⟩ consuming [helem_vec] by
    (by dsimp only [RustVecU8Own]; exact Entails.rfl :
      RustVecU8Own m.Block prevBuf .full encBs ⊢ _)
  rcases hev_p with ⟨helem24, hecap_ge, hecap63, heptr_nz, heptr_bd⟩
  have hecap_ne0 : elemCap ≠ 0 := by omega
  ipm have [helem_pts, helem_rem, helem_blk] consuming [helem_body] by
    Entails.of_eq (by simp only [hecap_ne0, ↓reduceIte] :
      (if elemCap = 0 then emp else
        ptsTo elemPtr .full encBs ∗
        (if (AtomSep.Dfrac.full : AtomSep.Dfrac) = .full then
          ptsToUninit (elemPtr + BitVec.ofNat 64 encBs.length) (elemCap - encBs.length) ∗
          m.Block elemPtr elemCap
         else emp)) =
      (ptsTo elemPtr .full encBs ∗
        ptsToUninit (elemPtr + BitVec.ofNat 64 encBs.length) (elemCap - encBs.length) ∗
        m.Block elemPtr elemCap))
  -- Normalize futPtr + 0xe0 + 8 = futPtr + 0xe8
  rw [show (a.futPtr + 0xe0#64) + 8#64 = a.futPtr + 0xe8#64 by bv_solve] at *
  -- Split uninit buffers
  ipm have [hu70_16, hu80_8] consuming [hu70] by Entails.of_eq hu70_eq
  ipm have [hu90_16, hua0_8] consuming [hu90] by Entails.of_eq hu90_eq
  ipm have [huc8_8, hud0_16, hue0_720] consuming [huc8] by Entails.of_eq huc8_eq
  ipm have [hu3f8_376, hu570, hu6b0, hu7f0, hu930_8, hu938_8, huemp, hua98_8, huaa0_104, hub08_240, hubf8_8, huc00_104, huc68_24] consuming [hu3f8] by
    Entails.of_eq (split_prev_scratch_3f8 (ab 0))
  ipm have [hu940, hu948, hu950, hu960, hu968, hu978, hu980, hu990, hu998, hu9a8, hu9b0, hu9c0, hu9c8, hu9d8, hua38, hua40, hua68, hua70, hua88, hua90] consuming [huemp] by
    (by dsimp only [EmptySessionUninitOwn]; exact Entails.rfl : EmptySessionUninitOwn (ab 0) ⊢ _)
  -- Step b307 -> b309 -> b324!
  v5_ipm_do (prog_enter; prog_steps)
  have henc_ne0 : (BitVec.ofNat 64 encBs.length != 0#64) = true := by
    rw [bne_iff_ne]; intro h0
    have ht := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : encBs.length < 2 ^ 64),
        show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
    omega
  rw [henc_ne0]; simp only [↓reduceIte]
  -- Recover ctx from HeldCtx
  have hheld_out : HeldCtx ctx ⊢ ctx := Entails.rfl
  ipm have hctx consuming [hheld] by hheld_out
  -- Normalize the decoded cst16Off20Val roundtrip at ab 0 + 0x9c8 (H11111111111)
  have hrt_cst20 :
      ProofLib.V4.Val.encodeLE ProofLib.V4.MemW.w128
        (ProofLib.V4.Val.decodeLE ProofLib.V4.MemW.w128
          (List.take ProofLib.V4.MemW.w128.bytes
            (List.drop 0 (ProofLib.V4.Val.encodeLE ProofLib.V4.MemW.w128 (ProofLib.V4.Val.v128 cst16Off20Val))))) =
      leBytes128 cst16Off20Val := by decide
  have hpack_slots_lem :
      (ptsToU64 (ab 0 + 0x940#64) .full 0#64 ∗ ptsToU64 (ab 0 + 0x948#64) .full 1#64 ∗
       ptsToU128 (ab 0 + 0x950#64) .full 0#128 ∗ ptsToU64 (ab 0 + 0x960#64) .full 1#64 ∗
       ptsToU128 (ab 0 + 0x968#64) .full 0#128 ∗ ptsToU64 (ab 0 + 0x978#64) .full 1#64 ∗
       ptsToU128 (ab 0 + 0x980#64) .full 0#128 ∗ ptsToU64 (ab 0 + 0x990#64) .full 8#64 ∗
       ptsToU128 (ab 0 + 0x998#64) .full 0#128 ∗ ptsToU64 (ab 0 + 0x9a8#64) .full 1#64 ∗
       ptsToU128 (ab 0 + 0x9b0#64) .full 0#128 ∗ ptsToU64 (ab 0 + 0x9c0#64) .full 1#64 ∗
       ptsToU128 (ab 0 + 0x9c8#64) .full cst16Off20Val ∗ ptsToUninit (ab 0 + 0x9d8#64) 96 ∗
       ptsToU64 (ab 0 + 0xa38#64) .full vecNoneNicheWord ∗ ptsToUninit (ab 0 + 0xa40#64) 40 ∗
       ptsToU64 (ab 0 + 0xa68#64) .full vecNoneNicheWord ∗ ptsToUninit (ab 0 + 0xa70#64) 24 ∗
       ptsToU64 (ab 0 + 0xa88#64) .full 0#64 ∗ ptsToU64 (ab 0 + 0xa90#64) .full 0#64) ⊢
      MdpEmptySessionSlotsOwn (ab 0) := by
    dsimp only [MdpEmptySessionSlotsOwn]
    rw [zero128_split (ab 0 + 0x950#64), zero128_split (ab 0 + 0x968#64),
        zero128_split (ab 0 + 0x980#64), zero128_split (ab 0 + 0x998#64),
        zero128_split (ab 0 + 0x9b0#64),
        show ptsToU128 (ab 0 + 0x9c8#64) .full cst16Off20Val =
            (ptsToU64 (ab 0 + 0x9c8#64) .full 0#64 ∗ ptsToU64 (ab 0 + 0x9d0#64) .full vecNoneNicheWord) by
          unfold ptsToU128
          simpa only [BitVec.add_assoc, BitVec.reduceAdd] using cst16Off20Val_split (ab 0 + 0x9c8#64),
        zero64_split_u32 (ab 0 + 0xa88#64), zero64_split_u32 (ab 0 + 0xa90#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
    exact Entails.rfl
  ipm have hcst20_9c8 consuming [H11111111111] by
    Entails.of_eq (congrArg (ptsTo (ab 0 + 2504#64) .full) hrt_cst20)
  ipm have hpack_slots consuming [
      H1111111111111111111, H1111111111, H11111111111111111, H111111111,
      H1111111111111111, H11111111, H111111111111111, H1111,
      H11111111111111, H111, H1111111111111, H1,
      hcst20_9c8, hu9d8, H11, hua40, H1111111, hua70, H111111, H11111] by hpack_slots_lem
  have hcur_pack :
      (ptsToU64 (ab 0 + 0xbf8#64) .full (ab 0 + 0x930#64) ∗
       ptsToU64 (ab 0 + 0x930#64) .full elemPtr ∗
       ptsToU64 (ab 0 + 0x938#64) .full (BitVec.ofNat 64 encBs.length)) ⊢
      CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64) elemPtr encBs := by
    unfold CliProstBufCursorOwn
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact pure_sepConj_intro_left ⟨by bv_omega, by bv_omega, by omega⟩ Entails.rfl
  ipm have hcur consuming [H, H111111111111111111, H111111111111] by hcur_pack
  -- Call Prev2.mdp_decode_old_session_b324
  ipm goal apply by mdp_decode_old_session_b324 E hpool hab retPost tailPost a old_sd msgVer32
    prevBuf elemPtr .full pa sa _ _ hver4 harch hver_ne (by omega) (by omega)
  ipm goal split left [hctx]; · ipm goal exact hctx
  ipm goal split left [H1111111111111111111111]; · ipm goal exact H1111111111111111111111
  ipm goal split left [hmver]; · ipm goal exact hmver
  ipm goal split left [hu570]; · ipm goal exact hu570
  ipm goal split left [hu6b0]; · ipm goal exact hu6b0
  ipm goal split left [hu7f0]; · ipm goal exact hu7f0
  ipm goal split left [hpack_slots]; · ipm goal exact hpack_slots
  ipm goal split left [huaa0_104]; · ipm goal exact huaa0_104
  ipm goal split left [huc00_104]; · ipm goal exact huc00_104
  ipm goal split left [hcur]; · ipm goal exact hcur
  ipm goal split left [helem_pts]; · ipm goal exact helem_pts
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm intro pure v8_1; ipm intro pure v9_1; ipm intro pure pa1; ipm intro pure sa1; ipm intro hp1
  ipm have [pure hres1, hctx1, hd0_1, hmver1, hu570_1, hu6b0_1, hu7f0_1, hu930_1, hss1, huaa0_1, hubf8_1, huc00_1, helem_pts1, hheap1] from hyp hp1
  rcases hres1 with ⟨hpa1, hsa1⟩
  -- Repack RustVecU8Own and SessionRecordRawOwn
  have hpack_elem :
      (ptsToU64 prevBuf .full (BitVec.ofNat 64 elemCap) ∗
       ptsToU64 (prevBuf + 8#64) .full elemPtr ∗
       ptsToU64 (prevBuf + 16#64) .full (BitVec.ofNat 64 encBs.length) ∗
       ptsTo elemPtr .full encBs ∗
       ptsToUninit (elemPtr + BitVec.ofNat 64 encBs.length) (elemCap - encBs.length) ∗
       m.Block elemPtr elemCap) ⊢
      RustVecU8Own m.Block prevBuf .full encBs := by
    unfold RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ elemCap)
    refine Entails.trans ?_ (sepExists_intro _ elemPtr)
    simp only [hecap_ne0, ↓reduceIte]
    exact pure_sepConj_intro_left ⟨helem24, hecap_ge, hecap63, heptr_nz, heptr_bd⟩ Entails.rfl
  ipm have helem_own consuming [hecap, heptr, helen, helem_pts1, helem_rem, helem_blk] by hpack_elem
  have hpack_rec :
      (ptsToU64 (a.futPtr + 0xe0#64) .full (BitVec.ofNat 64 prevCap) ∗
       ptsToU64 (a.futPtr + 0xe8#64) .full prevBuf ∗
       ptsToU64 ((a.futPtr + 0xe0#64) + 16#64) .full (BitVec.ofNat 64 1) ∗
       RustVecU8Own m.Block prevBuf .full encBs ∗
       ptsToUninit (prevBuf + 24#64) (24 * (prevCap - 1)) ∗
       m.Block prevBuf (24 * prevCap) ∗
       OptSessionStructureOwn m.Block ((a.futPtr + 0xe0#64) + 0x18#64) .full curr) ⊢
      SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [encBs] curr := by
    unfold SessionRecordRawOwn RustVecVecU8Own
    refine pure_sepConj_intro_left hrec368 ?_
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ prevCap))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ prevBuf))
    dsimp only [List.length_singleton, RustVecU8SliceOwn]
    rw [sepConj_emp]
    rw [show (a.futPtr + 0xe0#64) + 8#64 = a.futPtr + 0xe8#64 by bv_solve]
    simp only [hpcap_ne0, ↓reduceIte, sepConj_assoc]
    exact pure_sepConj_intro_left
      ⟨hprev24, hpcap_ge1, hpcap63, hp24_63, hpbuf_nz, hpbuf_al, hpbuf_bd⟩ Entails.rfl
  ipm have hrec_own consuming [hpcap, hpbuf, hplen, helem_own, hprev_rem, hprev_blk, hcurr_opt] by hpack_rec
  -- Call Prev2e.mdp_prev_b317_to_b505
  ipm goal apply by mdp_prev_b317_to_b505 E hab retPost tailPost a old_sd msgVer32
    prevBuf errBuf errCap pa1 sa1 v8_1 v9_1
    hecap_pos hecap48 hebuf_nz hebuf_al hebuf_bd (by omega) (by omega)
  ipm goal split left [hctx1]; · ipm goal exact hctx1
  ipm goal split left [H11111111111111111111111]; · ipm goal exact H11111111111111111111111
  ipm goal split left [h3d8]; · ipm goal exact h3d8
  ipm goal split left [h3e0]; · ipm goal exact h3e0
  ipm goal split left [h3e8]; · ipm goal exact h3e8
  ipm goal split left [hss1]; · ipm goal exact hss1
  ipm goal split left [huaa0_1]; · ipm goal exact huaa0_1
  ipm goal split left [hspe]; · ipm goal exact hspe
  ipm goal split left [hueb]; · ipm goal exact hueb
  ipm goal split left [hblk]; · ipm goal exact hblk
  ipm goal split left [hheap1]; · ipm goal exact hheap1
  ipm intro pure errCap'; ipm intro pure pa'; ipm intro pure sa'; ipm intro pure errBuf'; ipm intro hp2
  ipm have [pure hres2, hctx2, hc8_2, h3d8_2, h3e0_2, h3e8_2, hu940_2, huaa0_2, hspe2, hueb2, hblk2, hheap2] from hyp hp2
  rcases hres2 with ⟨hecap2, hecap48', hebuf_nz', hebuf_al', hebuf_bd', hpa', hsa'⟩
  -- At b505 (ElimBupd): reclaim 0x70 (16B), 0x90 (16B), 0xc8 (8B), 0xd0 (16B) and merge back
  ipm update hu70_16_2 consuming [H11111111111111111111] by u_reclaim16 _ _
  ipm update hu90_16_2 consuming [H111111111111111111111] by u_reclaim16 _ _
  ipm update huc8_8_2 consuming [hc8_2] by u_reclaim8 _ _
  ipm update hud0_16_2 consuming [hd0_1] by u_reclaim16 _ _
  ipm have hu70_2 consuming [hu70_16_2, hu80_8] by Entails.of_eq hu70_eq.symm
  ipm have hu90_2 consuming [hu90_16_2, hua0_8] by Entails.of_eq hu90_eq.symm
  ipm have huc8_2 consuming [huc8_8_2, hud0_16_2, hue0_720] by Entails.of_eq huc8_eq.symm
  ipm have hu3f8_2 consuming [hu3f8_376, hu570_1, hu6b0_1, hu7f0_1, hu930_1, hu940_2, hua98_8, huaa0_2, hub08_240, hubf8_1, huc00_1, huc68_24] by
    Entails.of_eq (merge_prev_scratch_3f8 (ab 0))
  ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ errCap'
  ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ pa'
  ipm have hk3 consuming [hk2] by AtomSep.sepForall_elim _ sa'
  ipm have hk4 consuming [hk3] by AtomSep.sepForall_elim _ errBuf'
  ipm goal apply hyp hk4
  ipm goal split left []
  · ipm goal pure
    exact ⟨hecap2, hecap48', hebuf_nz', hebuf_al', hebuf_bd', by omega, by omega⟩
  · ipm frame

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev
