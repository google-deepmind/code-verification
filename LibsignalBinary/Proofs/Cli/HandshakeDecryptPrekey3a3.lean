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
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeDrops3
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2c
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `message_decrypt_prekey` Stage B Part 2a3: Version Mismatch & `.err` Branches (`Cli.HandshakeDecryptPrekey3a3`)

ProofLib V5 proofs for the version-mismatch branch (`mdp_ver_mismatch_b302`: `b302..b306 → b505`
when `prev = []` and `→ b307` when `prev ≠ []`) and the `try_decrypt_with_state` error branches
(`mdp_try_decrypt_err_dup_b507` and `mdp_try_decrypt_err_gen_b507`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a3

open Arm64 (leBytes32 leBytes64 leBytes128 word128OfBytesLE)
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit ptsTo_append emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left
  sepConj_mono_right sepConj_elim_left pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_intro sepExists_elim sepImp_intro)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec)
open ProofLib.V4 (AllocaId Val)
open ProofLib.Arm64.V4 (arm64V4Arch)
open ProofLib.Core.V5 (MidProg)
open ProofLib.Arm64.V5 (aapcs64GprVals)
open GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecomp (cliHsMsgDecryptPrekey_hints cliHsMsgDecryptPrekey_l1)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  lanon_f338034f43cf1bed19add95adef97012_20Atom
  lanon_f338034f43cf1bed19add95adef97012_20AtomId
  libsignal_cli_handshake_cst16_off40Atom
  libsignal_cli_handshake_cst16_off40AtomId)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord SignalProtocolErrorAnyOwn
  RustVecVecU8Own ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (rawVecGrowOneSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HandshakeBase (tryDecryptFromRecordClosureSpec try_decrypt_from_record_closure_ok)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (pure_eq_emp ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.HandshakeDrops3 (handshake_drop_glue_session_structure_hrm_ok)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (reloc_speAnyOwn)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (leBytes128_word128_exact)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (spe_copy_tag_own)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (hrm_ctx_lanon_20 hrm_ctx_hs_cst16_40)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpEnv MdpHab MdpArgs MdpArgsValid
  mdpMcs mdpSymAddr mdpEnvCtx mdpWpBlock mdpWpOps mdpCheckCalleeGpr mdpRegsOfGprs mdpAllocSpec
  mdp_wp_abi_0 mdp_wp_abi_1 mdp_envs_rhs mdp_wpBlock_elimBupd_of_pures_load
  sepImp_mp_swap forget_ptsTo_len u_split_ab u_reclaim8)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (uninit_merge)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b (mdpSymAddr_19 u_reclaim16)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2c (mdp_materialize_post mdp_wpBlock_elimUninit_of_pures_load)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 (SpeSliceOwn split_ptsTo_48_q3
  pack_dec_failed_spe_wand lanon20_bytes_q0_b16 mdp_rawvec_dealloc_and_err_b560)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (mdpSymAddr_93 mdpSymAddr_94
  lanon20_split_disc cst16_40_u128 uninit_merge_off mdp_drop_spe_vec_b557 mdp_ver_mismatch_b505)

/-! ## 1. Pure Helpers & Shared V5 Callee Bridges (`sym=49`, `sym=50`, `sym=2`) -/

private def HeldCtx (P : SepProp) : SepProp := P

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

local instance instMdpElimBupdBlk307 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 307 args) :=
  mdp_wpBlock_elimBupd_of_pures_load
    [(.const .w32 24#32, []), (.zext .w32 .w64, [0]), (.const .w64 232#64, []), (.bin .add .w64, [5, 0])]
    .w64 0 _ (by rfl) (by rfl)

local instance instMdpElimBupdBlk505 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 505 args) :=
  mdp_wpBlock_elimBupd_of_pures_load
    [(.allocaAddr 0 192, [])] .w64 0 _ (by rfl) (by rfl)

local instance instMdpElimBupdBlk557 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 557 args) :=
  mdp_wpBlock_elimBupd_of_pures_load
    [(.allocaAddr 0 1000, [])] .w64 0 _ (by rfl) (by rfl)

local instance instMdpElimUninitBlk304 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimUninit (mdpWpBlock pl ctx m pops sops ab retPost tailPost 304 args) :=
  mdp_wpBlock_elimUninit_of_pures_load
    [(.const .w32 48#32, []), (.zext .w32 .w64, [0]), (.allocaAddr 0 992, [])] .w64 0 _ (by rfl) (by rfl)

local instance instMdpElimUninitBlk557 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimUninit (mdpWpBlock pl ctx m pops sops ab retPost tailPost 557 args) :=
  mdp_wpBlock_elimUninit_of_pures_load
    [(.allocaAddr 0 1000, [])] .w64 0 _ (by rfl) (by rfl)

/-! ## 2. Version-Mismatch Branch (`b302..b306 → b505` on `prev = []`, `→ b307` on `prev ≠ []`) -/

set_option maxHeartbeats 400000 in
theorem mdp_ver_mismatch_b302 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp) (a : MdpArgs)
    {pa sa : Nat} {msgVer32 : BitVec 32} {v29 v22 : BitVec 64}
    {prev : List (List (BitVec 8))} {sd : ProtoSessionData}
    (ha : MdpArgsValid a)
    (hpa : pops.callPhys + mallocPhysCost 17 ≤ pa) (hsa : pops.callSlots + mallocSlotsCost 17 ≤ sa) :
    (ctx ∗
     SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ∗
     ptsToUninit a.pollSretPtr 48 ∗
     ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
     ptsToU64 (ab 0 + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
     ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
     ptsToUninit (ab 0 + 0x260#64) 20 ∗
     ptsToUninit (ab 0 + 0x280#64) 48 ∗
     ptsToUninit (ab 0 + 0x380#64) 36 ∗
     ptsToU8 (ab 0 + 0x3bc#64) .full 3#8 ∗
     ptsToU64 (ab 0 + 0x3d8#64) .full 0#64 ∗
     ptsToU64 (ab 0 + 0x3e0#64) .full 8#64 ∗
     ptsToU64 (ab 0 + 0x3e8#64) .full 0#64 ∗
     ptsToUninit (ab 0 + 0x3f0#64) 48 ∗
     SessionStructureOwn m.Block (ab 0 + 0xaa0#64) .full sd ∗
     m.Heap pa sa ∗
     (if prev = [] then
       ∀ₛ (pa' sa' : Nat) (tail40 : List (BitVec 8)),
         (⌜pa - pops.callPhys - mallocPhysCost 17 ≤ pa' ∧
           sa - pops.callSlots - mallocSlotsCost 17 ≤ sa' ∧ tail40.length = 40⌝ ∗
          ptsToUninit (a.futPtr + 0xe0#64) 368 ∗
          PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
          ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
          ptsToU64 (ab 0 + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
          ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
          ptsToUninit (ab 0 + 0x260#64) 20 ∗
          ptsToUninit (ab 0 + 0x280#64) 48 ∗
          ptsTo (ab 0 + 0x380#64) .full (tail40.drop 4) ∗
          ptsToU8 (ab 0 + 0x3bc#64) .full 3#8 ∗
          ptsToUninit (ab 0 + 0x3d8#64) 72 ∗
          ptsToUninit (ab 0 + 0xaa0#64) 344 ∗
          m.Heap pa' sa') -∗ retPost []
     else
       ∀ₛ (errCap pa1 sa1 : Nat) (errBuf : BitVec 64),
         (⌜0 < errCap ∧ 48 * errCap < 2 ^ 63 ∧ errBuf ≠ 0#64 ∧
           errBuf.toNat % 8 = 0 ∧ errBuf.toNat + 48 * errCap ≤ 2 ^ 64 ∧
           pa - pops.callPhys ≤ pa1 ∧ sa - pops.callSlots ≤ sa1⌝ ∗
          ctx ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ∗
          ptsToUninit a.pollSretPtr 48 ∗
          ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
          ptsToU64 (ab 0 + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
          ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
          ptsToUninit (ab 0 + 0x260#64) 20 ∗
          ptsToUninit (ab 0 + 0x280#64) 48 ∗
          ptsToUninit (ab 0 + 0x380#64) 36 ∗
          ptsToU8 (ab 0 + 0x3bc#64) .full 3#8 ∗
          ptsToU64 (ab 0 + 0x3d8#64) .full (BitVec.ofNat 64 errCap) ∗
          ptsToU64 (ab 0 + 0x3e0#64) .full errBuf ∗
          ptsToU64 (ab 0 + 0x3e8#64) .full 1#64 ∗
          ptsToU64 (ab 0 + 0x3f0#64) .full vecNoneNicheWord ∗
          ptsToUninit (ab 0 + 0x3f8#64) 40 ∗
          ptsToUninit (ab 0 + 0xaa0#64) 344 ∗
          SpeSliceOwn m.Block errBuf 1 ∗
          ptsToUninit (errBuf + 48#64) (48 * (errCap - 1)) ∗
          m.Block errBuf (48 * errCap) ∗
          m.Heap pa1 sa1) -∗
          mdpWpBlock pl ctx m pops sops ab retPost tailPost 307
            [.int .w64 (BitVec.ofNat 64 prev.length), .int .w64 a.futPtr,
             .int .w64 a.pollSretPtr, .int .w64 v29])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 302
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 v29,
       .int .w64 v22, .int .w64 (msgVer32.zeroExtend 64)] := by
  have h3d8_al : (ab 0 + 0x3d8#64).toNat % 8 = 0 := by rcases hab with ⟨_, _, h1, h2, _⟩; bv_omega
  have h3d8_16 : (ab 0 + 0x3d8#64).toNat + 16 ≤ 2 ^ 64 := by rcases hab with ⟨_, _, h1, h2, _⟩; bv_omega
  have htrunc : (msgVer32.zeroExtend 64).truncate 32 = msgVer32 := by bv_solve
  ipm enter as [hctx, hrec, hsret, hst, h58, hc0, hu260, hu280, hu380, h3bc, h3d8, h3e0, h3e8, hu3f0, hss, hheap, hcont]
  ipm have hheld consuming [hctx] by (Entails.rfl : ctx ⊢ HeldCtx ctx)
  ipm have [hu3f0_8, hu3f8_40] consuming [hu3f0] by u_split_ab (ab 0) 0x3f0 8 40 0x3f8
  ipm have [hu3f8_4, hu3fc_36] consuming [hu3f8_40] by u_split_ab (ab 0) 0x3f8 4 36 0x3fc
  -- Step b302 up to call sym=49
  v5_ipm_do (prog_enter; prog_steps)
  mdp_exec 49, 22, 5, 1, try_decrypt_from_record_closure_ok E.hctx E.hproto.maxLogOff, tryDecryptFromRecordClosureSpec, [] by
    ipm frame
  ipm intro pure _r0; ipm intro _hcl
  -- Finish b302 -> b303 up to call sym=50 grow_one_spe
  v5_ipm_do prog_steps
  mdp_exec 50, 9, 1, 1, E.hproto.grow_one_spe_ok (ab 0 + 0x3d8#64) 8#64 0 [] pa sa (by decide),
    rawVecGrowOneSpec, [h3d8, h3e0, hheap] by
    ipm goal split left []
    · ipm goal pure
      exact ⟨rfl, h3d8_al, h3d8_16, by decide, by decide, by decide, by omega, by omega⟩
    · simp only [↓reduceIte, emp_sepConj]; ipm frame
  ipm intro pure _r0; ipm intro hgrow
  ipm have ⟨pure errCap, pure errBuf, pure pa1, pure sa1, pure hgp, h3d8, h3e0, hnil_eb, heb_u, heb_blk, hheap1⟩ from hyp hgrow
  rcases hgp with ⟨hcap_pos, _, hcap48, hbuf_nz, hbuf_al, hbuf_bnd, hpa1, hsa1⟩
  rw [show (ab 0 + 0x3d8#64) + 8#64 = ab 0 + 0x3e0#64 by bv_omega] at *
  dsimp only [ProofLib.V4.wpOps]
  v5_ipm_do prog_term
  -- Now at b304 (ElimUninit)! Materialize pad36 at ab 0 + 0x3fc
  ipm goal apply by mdp_materialize_post (ab 0 + 0x3fc#64) 36
  ipm goal split left [hu3fc_36]; · ipm goal exact hu3fc_36
  ipm intro pure pad36; ipm intro pure hl36; ipm intro hpad36
  -- Pack ab 0 + 0x3f0..0x420 into 3 x w128 for b304 copy
  have hl8_6 : (leBytes64 0x8000000000000006#64).length = 8 := rfl
  have hl4_v : (leBytes32 msgVer32).length = 4 := rfl
  let spe6Bs := leBytes64 0x8000000000000006#64 ++ (leBytes32 msgVer32 ++ pad36)
  have hspe6_len : spe6Bs.length = 48 := by simp [spe6Bs, hl8_6, hl4_v, hl36]
  have hsrc_pack : (ptsToU64 (ab 0 + 0x3f0#64) .full 0x8000000000000006#64 ∗
      ptsToU32 (ab 0 + 0x3f8#64) .full msgVer32 ∗
      ptsTo (ab 0 + 0x3fc#64) .full pad36) =
      (ptsToU128 (ab 0 + 0x3f0#64) .full (word128OfBytesLE spe6Bs 0) ∗
       ptsToU128 (ab 0 + 0x400#64) .full (word128OfBytesLE (spe6Bs.drop 16) 0) ∗
       ptsToU128 (ab 0 + 0x410#64) .full (word128OfBytesLE (spe6Bs.drop 32) 0)) := by
    have hq := split_ptsTo_48_q3 (ab 0 + 0x3f0#64) hspe6_len
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq
    rw [← hq]; dsimp only [spe6Bs, ptsToU64, ptsToU32]
    rw [ptsTo_append (addr := ab 0 + 0x3f0#64) (by simp [hl8_6, hl4_v, hl36]),
        hl8_6, show (ab 0 + 0x3f0#64) + BitVec.ofNat 64 8 = ab 0 + 0x3f8#64 by bv_omega,
        ptsTo_append (addr := ab 0 + 0x3f8#64) (by simp [hl4_v, hl36]),
        hl4_v, show (ab 0 + 0x3f8#64) + BitVec.ofNat 64 4 = ab 0 + 0x3fc#64 by bv_omega]
  have heb_split : ptsToUninit (errBuf + BitVec.ofNat 64 ([] : List (BitVec 8)).length) (48 * errCap - ([] : List (BitVec 8)).length) =
      (ptsToUninit errBuf 16 ∗ ptsToUninit (errBuf + 16#64) 16 ∗
       ptsToUninit (errBuf + 32#64) 16 ∗ ptsToUninit (errBuf + 48#64) (48 * (errCap - 1))) := by
    dsimp only [List.length_nil]; rw [Nat.sub_zero, BitVec.add_zero]
    rw [← uninit_merge errBuf 48 (48 * (errCap - 1)) (48 * errCap),
        ← uninit_merge errBuf 32 16 48, ← uninit_merge errBuf 16 16 32]
    simp only [sepConj_assoc]
  have hw8_eq : (BitVec.zeroExtend 64 ((32768#64).extractLsb' 0 16) <<< 48) ||| (6#64 &&& 281474976710655#64) =
      0x8000000000000006#64 := by decide
  dsimp only [Val.encodeLE, Val.asInt] at *
  rw [hw8_eq] at *
  rw [htrunc] at *
  ipm have [hs0, hs1, hs2] consuming [H, H1, hpad36] by Entails.of_eq hsrc_pack
  ipm have [he0, he1, he2, herest] consuming [heb_u] by Entails.of_eq heb_split
  -- Step b304 -> b305
  v5_ipm_do prog_steps_block
  dsimp only [Val.encodeLE, Val.as64, Val.as128, Val.asInt] at *
  ipm ctx rename H to h3e8_1
  -- Step b305 (call sym=2 drop_glue<SessionStructure>) -> b306
  v5_ipm_do (prog_enter; prog_steps)
  mdp_exec 2, 9, 1, 1, handshake_drop_glue_session_structure_hrm_ok m (ab 0 + 0xaa0#64) sd pa1 sa1 E.hpl E.hctx E.hs.runtimeCtx E.hm,
    dropGlueSessionStructureSpec, [hss, hheap1] by
    ipm goal split left []; · ipm goal pure; rfl
    ipm frame
  ipm intro pure _r0; ipm intro hdrop_ss
  ipm have [huaa0, hheap2] from hyp hdrop_ss
  v5_ipm_do prog_term
  -- Reunpack ab 0 + 0x3f0..0x420 back to 8B (overwritten by b306) + 40B, and pack errBuf into SpeSliceOwn 1
  have hsrc_un : (ptsToU128 (ab 0 + 0x3f0#64) .full (word128OfBytesLE spe6Bs 0) ∗
      ptsToU128 (ab 0 + 0x400#64) .full (word128OfBytesLE (spe6Bs.drop 16) 0) ∗
      ptsToU128 (ab 0 + 0x410#64) .full (word128OfBytesLE (spe6Bs.drop 32) 0)) =
      (ptsToU64 (ab 0 + 0x3f0#64) .full 0x8000000000000006#64 ∗
       ptsTo (ab 0 + 0x3f8#64) .full (leBytes32 msgVer32 ++ pad36)) := by
    rw [← hsrc_pack, show (ptsToU32 (ab 0 + 0x3f8#64) .full msgVer32 ∗ ptsTo (ab 0 + 0x3fc#64) .full pad36) =
        ptsTo (ab 0 + 0x3f8#64) .full (leBytes32 msgVer32 ++ pad36) by
      dsimp only [ptsToU32]
      rw [ptsTo_append (addr := ab 0 + 0x3f8#64) (by simp [hl4_v, hl36]),
          hl4_v, show (ab 0 + 0x3f8#64) + BitVec.ofNat 64 4 = ab 0 + 0x3fc#64 by bv_omega]]
  have hdst_spe : (ptsToU128 errBuf .full (word128OfBytesLE spe6Bs 0) ∗
      ptsToU128 (errBuf + 16#64) .full (word128OfBytesLE (spe6Bs.drop 16) 0) ∗
      ptsToU128 (errBuf + 32#64) .full (word128OfBytesLE (spe6Bs.drop 32) 0)) ⊢
      SpeSliceOwn m.Block errBuf 1 := by
    rw [← split_ptsTo_48_q3 errBuf hspe6_len]
    dsimp only [spe6Bs, SpeSliceOwn]; rw [sepConj_emp]
    rw [ptsTo_append (addr := errBuf) (by simp [hl8_6, hl4_v, hl36]),
        hl8_6, show errBuf + BitVec.ofNat 64 8 = errBuf + 8#64 from rfl]
    exact spe_copy_tag_own m.Block errBuf 6 (bs := leBytes32 msgVer32 ++ pad36) (by omega) rfl (by simp [hl4_v, hl36])
  ipm have [h3f0_old, h3f8_40] consuming [hs0, hs1, hs2] by Entails.of_eq hsrc_un
  ipm have hspe1 consuming [H111, H11, H1] by hdst_spe
  -- Peek prev.length from SessionRecordRawOwn and step b306
  ipm have hpeek consuming [hrec] by peek_sessionRecord_prev_len m.Block (a.futPtr + 0xe0#64) prev (some sd)
  ipm have ⟨pure recRest, pure hprev63, hplen, hrecRest, hrecW⟩ from hyp hpeek
  rw [show (a.futPtr + 0xe0#64) + 16#64 = a.futPtr + 0xf0#64 by bv_omega] at *
  v5_ipm_do prog_steps_block
  dsimp only [Val.encodeLE, Val.as64, Val.asInt] at *
  ipm ctx rename H to h3f0_niche
  ipm have hrec_p consuming [hplen, hrecRest] by Entails.rfl
  ipm have hrec consuming [hrec_p, hrecW] by sepImp_mp_swap _ _
  ipm have hctx consuming [hheld] by (Entails.rfl : HeldCtx ctx ⊢ ctx)
  have hc_ne : errCap ≠ 0 := by omega
  cases prev with
  | nil =>
    simp only [List.length_nil, beq_self_eq_true, ↓reduceIte] at *
    ipm update hu3f8_40 consuming [h3f8_40] by
      forget_ptsTo_len (ab 0 + 0x3f8#64) (leBytes32 msgVer32 ++ pad36) 40 (by simp [hl4_v, hl36])
    ipm have hbuf_if consuming [hspe1, herest, heb_blk] by
      Entails.of_eq (by simp only [hc_ne, ↓reduceIte] :
        (SpeSliceOwn m.Block errBuf 1 ∗ ptsToUninit (errBuf + 48#64) (48 * (errCap - 1)) ∗ m.Block errBuf (48 * errCap)) =
        (if errCap = 0 then emp else SpeSliceOwn m.Block errBuf 1 ∗
          ptsToUninit (errBuf + BitVec.ofNat 64 (48 * 1)) (48 * (errCap - 1)) ∗ m.Block errBuf (48 * errCap)))
    ipm goal apply by mdp_ver_mismatch_b505 E ab retPost tailPost a (pa := pa1) (sa := sa1)
      (errCap := errCap) (errLen := 1) (errBuf := errBuf) (v29 := v29) (v22 := v22)
      (prev := []) (curr := some sd) ha (by omega) (by omega) hcap_pos hcap48 (fun _ => hbuf_nz) (fun _ => hbuf_bnd)
    ipm goal split left [hctx]; · ipm goal exact hctx
    ipm goal split left [hrec]; · ipm goal exact hrec
    ipm goal split left [hsret]; · ipm goal exact hsret
    ipm goal split left [hst]; · ipm goal exact hst
    ipm goal split left [h58]; · ipm goal exact h58
    ipm goal split left [hc0]; · ipm goal exact hc0
    ipm goal split left [hu260]; · ipm goal exact hu260
    ipm goal split left [hu280]; · ipm goal exact hu280
    ipm goal split left [hu380]; · ipm goal exact hu380
    ipm goal split left [h3bc]; · ipm goal exact h3bc
    ipm goal split left [h3d8]; · ipm goal exact h3d8
    ipm goal split left [h3e0]; · ipm goal exact h3e0
    ipm goal split left [h3e8_1]; · ipm goal exact h3e8_1
    ipm goal split left [h3f0_niche]; · ipm goal exact h3f0_niche
    ipm goal split left [hbuf_if]; · ipm goal exact hbuf_if
    ipm goal split left [hheap2]; · ipm goal exact hheap2
    ipm intro pure tail40; ipm intro hfin
    ipm have [pure ht40, hurec, hpoll, hst1, h58', hc0', hu260', hu280', h380', h3bc', hu3d8_32, hheap3] from hyp hfin
    ipm have hu3d8_72 consuming [hu3d8_32, hu3f8_40] by
      Entails.of_eq (uninit_merge_off (ab 0) 0x3d8 32 40 0x3f8 72)
    ipm have hcont1 consuming [hcont] by AtomSep.sepForall_elim _ (pa1 - mallocPhysCost 17)
    ipm have hcont2 consuming [hcont1] by AtomSep.sepForall_elim _ (sa1 - mallocSlotsCost 17)
    ipm have hcont3 consuming [hcont2] by AtomSep.sepForall_elim _ tail40
    ipm goal apply hyp hcont3
    ipm goal split left []; · ipm goal pure; exact ⟨by omega, by omega, ht40⟩
    ipm frame
  | cons hd tl =>
    have hnz : BitVec.ofNat 64 (hd :: tl).length ≠ 0#64 := fun h => by
      have h0 := congrArg BitVec.toNat h
      simp at h0; simp only [List.length_cons] at hprev63; omega
    rw [beq_eq_false_iff_ne.mpr hnz]; simp only [Bool.false_eq_true, ↓reduceIte, List.cons_ne_nil] at *
    ipm update hu3f8_40 consuming [h3f8_40] by
      forget_ptsTo_len (ab 0 + 0x3f8#64) (leBytes32 msgVer32 ++ pad36) 40 (by simp [hl4_v, hl36])
    ipm have hcont1 consuming [hcont] by AtomSep.sepForall_elim _ errCap
    ipm have hcont2 consuming [hcont1] by AtomSep.sepForall_elim _ pa1
    ipm have hcont3 consuming [hcont2] by AtomSep.sepForall_elim _ sa1
    ipm have hcont4 consuming [hcont3] by AtomSep.sepForall_elim _ errBuf
    ipm goal apply hyp hcont4
    ipm goal split left []
    · ipm goal pure; exact ⟨hcap_pos, hcap48, hbuf_nz, hbuf_al, hbuf_bnd, hpa1, hsa1⟩
    · ipm frame
      ipm have h3f0_niche consuming [h3f0_niche, hnil_eb] by
        Entails.of_eq (by rw [AtomSep.ptsTo_nil, sepConj_emp] :
          (ptsTo (ab 0 + 1008#64) .full (leBytes64 18446744073709551615#64) ∗ ptsTo errBuf .full []) =
            ptsTo (ab 0 + 1008#64) .full (leBytes64 18446744073709551615#64))
      ipm goal split left [hctx]; · ipm goal exact hctx
      ipm goal split left [h3e8_1]; · ipm goal exact h3e8_1
      ipm goal exact h3f0_niche

/-! ## 3. `try_decrypt_with_state` `.err` Branches (`b507 → b556/b508..b517 → b557 → b560 → b565`) -/

theorem mdp_try_decrypt_err_dup_b507 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp) (a : MdpArgs)
    {pa sa : Nat} {pl40 : List (BitVec 8)} {v28 v29 v24 v22 : BitVec 64}
    {prev : List (List (BitVec 8))} {sd sdErr : ProtoSessionData}
    (ha : MdpArgsValid a) (hl40 : pl40.length = 40) :
    (SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ∗
     ptsToUninit a.pollSretPtr 48 ∗
     ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
     ptsToUninit (ab 0 + 0x260#64) 20 ∗
     ptsTo (ab 0 + 0x288#64) .full pl40 ∗
     ptsToUninit (ab 0 + 0x380#64) 36 ∗
     ptsToU64 (ab 0 + 0x3d8#64) .full 0#64 ∗
     ptsToU64 (ab 0 + 0x3e0#64) .full 8#64 ∗
     ptsToU64 (ab 0 + 0x3e8#64) .full 0#64 ∗
     SessionStructureOwn m.Block (ab 0 + 0xaa0#64) .full sdErr ∗
     m.Heap pa sa ∗
     ((ptsToUninit (a.futPtr + 0xe0#64) 368 ∗
       PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
       ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
       ptsToUninit (ab 0 + 0x260#64) 20 ∗
       ptsToUninit (ab 0 + 0x288#64) 40 ∗
       ptsTo (ab 0 + 0x380#64) .full (pl40.drop 4) ∗
       ptsToUninit (ab 0 + 0x3d8#64) 24 ∗
       ptsToUninit (ab 0 + 0xaa0#64) 344 ∗
       m.Heap pa sa) -∗ retPost [])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 507
      [.int .w64 0x8000000000000017#64, .int .w64 a.futPtr, .int .w64 a.pollSretPtr,
       .int .w64 (ab 0 + 0x220#64), .int .w64 v28, .int .w64 v29, .int .w64 v24, .int .w64 v22] := by
  have hsret48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1
  ipm enter as [hrec, hsret, hst, hu260, hpl40, hu380, h3d8, h3e0, h3e8, hss, hheap, hret]
  -- Step b507 -> b556
  v5_ipm_do prog_steps_block
  simp only [show (0x8000000000000017#64 - (9223372036854775814#64 + 17#64) == 0#64) = true by decide, ↓reduceIte]
  -- Step b556 (call sym=2 drop_glue<SessionStructure>) -> b557
  v5_ipm_do (prog_enter; prog_steps)
  mdp_exec 2, 9, 1, 1, handshake_drop_glue_session_structure_hrm_ok m (ab 0 + 0xaa0#64) sdErr pa sa E.hpl E.hctx E.hs.runtimeCtx E.hm,
    dropGlueSessionStructureSpec, [hss, hheap] by
    ipm goal split left []; · ipm goal pure; rfl
    ipm frame
  ipm intro pure _r0; ipm intro hdrop_ss
  ipm have [huaa0, hheap1] from hyp hdrop_ss
  v5_ipm_do prog_term
  -- Step b557 -> b560 -> b562 -> b564 -> b565
  have hwand23 : emp ⊢ ((ptsToU64 a.pollSretPtr .full 0x8000000000000017#64 ∗
      ptsTo (a.pollSretPtr + 8#64) .full pl40) -∗ PollReadyVecResultOwn m.Block a.pollSretPtr none) := by
    dsimp only [PollReadyVecResultOwn]; refine sepImp_intro ?_; rw [emp_sepConj]
    exact spe_copy_tag_own m.Block a.pollSretPtr 23 (bs := pl40) hsret48 rfl hl40
  ipm have hwand by hwand23
  ipm have hemp_buf by (Entails.rfl : emp ⊢ (if (0 : Nat) = 0 then emp
    else SpeSliceOwn m.Block 8#64 0 ∗ ptsToUninit (8#64 + BitVec.ofNat 64 (48 * 0)) (48 * (0 - 0)) ∗ m.Block 8#64 (48 * 0)))
  ipm goal apply by mdp_drop_spe_vec_b557 E ab retPost tailPost a (pa := pa) (sa := sa)
    (errCap := 0) (errLen := 0) (errBuf := 8#64) (w0 := 0x8000000000000017#64) (v28 := v28)
    (Nat.le_refl 0) (by decide) (fun h => False.elim (h rfl))
  ipm goal split left [h3e0]; · ipm goal exact h3e0
  ipm goal split left [h3e8]; · ipm goal exact h3e8
  ipm goal split left [hemp_buf]; · ipm goal exact hemp_buf
  ipm goal split left [hheap1]; · ipm goal exact hheap1
  ipm intro h560_in
  ipm have [hu3e0_16, hemp_buf2, hheap2] from hyp h560_in
  ipm goal apply by mdp_rawvec_dealloc_and_err_b560 E ab retPost tailPost a (pa := pa) (sa := sa)
    (errCap := 0) (errBuf := 8#64) (w0 := 0x8000000000000017#64) (v28 := v28) (tail40 := pl40)
    (prev := prev) (curr := some sd) (by decide) (fun h => False.elim (h rfl)) (by decide) hl40
  ipm goal split left [hrec]; · ipm goal exact hrec
  ipm goal split left [hsret]; · ipm goal exact hsret
  ipm goal split left [hst]; · ipm goal exact hst
  ipm goal split left [hu260]; · ipm goal exact hu260
  ipm goal split left [hpl40]; · ipm goal exact hpl40
  ipm goal split left [hu380]; · ipm goal exact hu380
  ipm goal split left [h3d8]; · ipm goal exact h3d8
  ipm goal split left [hemp_buf2]; · ipm goal exact hemp_buf2
  ipm goal split left [hheap2]; · ipm goal exact hheap2
  ipm goal split left [hwand]; · ipm goal exact hwand
  ipm intro hfin
  ipm have [hurec, hpoll, hst1, hu260', hu288_40, h380', hu3d8_8, hheap3] from hyp hfin
  ipm have hu3d8_24 consuming [hu3d8_8, hu3e0_16] by
    Entails.of_eq (uninit_merge_off (ab 0) 0x3d8 8 16 0x3e0 24)
  ipm goal apply hyp hret
  ipm frame

set_option maxHeartbeats 600000 in
theorem mdp_try_decrypt_err_gen_b507 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp) (a : MdpArgs)
    {pa sa : Nat} {w0 v28 v29 v24 v22 : BitVec 64} {bs40 : List (BitVec 8)}
    {prev : List (List (BitVec 8))} {sd sdErr : ProtoSessionData}
    (ha : MdpArgsValid a)
    (hpa : pops.callPhys + mallocPhysCost 17 ≤ pa) (hsa : pops.callSlots + mallocSlotsCost 17 ≤ sa)
    (hw0_ne23 : w0 ≠ 0x8000000000000017#64) (hl40 : bs40.length = 40) :
    (ctx ∗
     SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ∗
     ptsToUninit a.pollSretPtr 48 ∗
     ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
     ptsToUninit (ab 0 + 0x260#64) 20 ∗
     ptsToU64 (ab 0 + 0x280#64) .full w0 ∗
     ptsTo (ab 0 + 0x288#64) .full bs40 ∗
     ((ptsToU64 (ab 0 + 0x280#64) .full w0 ∗ ptsTo (ab 0 + 0x288#64) .full bs40) -∗
       SignalProtocolErrorAnyOwn m.Block (ab 0 + 0x280#64) .full) ∗
     ptsToUninit (ab 0 + 0x380#64) 36 ∗
     ptsToU8 (ab 0 + 0x3bc#64) .full 3#8 ∗
     ptsToU64 (ab 0 + 0x3d8#64) .full 0#64 ∗
     ptsToU64 (ab 0 + 0x3e0#64) .full 8#64 ∗
     ptsToU64 (ab 0 + 0x3e8#64) .full 0#64 ∗
     ptsToUninit (ab 0 + 0x940#64) 48 ∗
     SessionStructureOwn m.Block (ab 0 + 0xaa0#64) .full sdErr ∗
     m.Heap pa sa ∗
     (∀ₛ (pa' sa' : Nat) (tail40 : List (BitVec 8)),
       (⌜pa - pops.callPhys - mallocPhysCost 17 ≤ pa' ∧
         sa - pops.callSlots - mallocSlotsCost 17 ≤ sa' ∧ tail40.length = 40⌝ ∗
        ptsToUninit (a.futPtr + 0xe0#64) 368 ∗
        PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
        ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
        ptsToUninit (ab 0 + 0x260#64) 20 ∗
        ptsToUninit (ab 0 + 0x280#64) 48 ∗
        ptsTo (ab 0 + 0x380#64) .full (tail40.drop 4) ∗
        ptsToU8 (ab 0 + 0x3bc#64) .full 3#8 ∗
        ptsToUninit (ab 0 + 0x3d8#64) 24 ∗
        ptsToUninit (ab 0 + 0x940#64) 48 ∗
        ptsToUninit (ab 0 + 0xaa0#64) 344 ∗
        m.Heap pa' sa') -∗ retPost [])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 507
      [.int .w64 w0, .int .w64 a.futPtr, .int .w64 a.pollSretPtr,
       .int .w64 (ab 0 + 0x220#64), .int .w64 v28, .int .w64 v29, .int .w64 v24, .int .w64 v22] := by
  have hsret48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1
  have h3d8_al : (ab 0 + 0x3d8#64).toNat % 8 = 0 := by rcases hab with ⟨_, _, h1, h2, _⟩; bv_omega
  have h3d8_16 : (ab 0 + 0x3d8#64).toNat + 16 ≤ 2 ^ 64 := by rcases hab with ⟨_, _, h1, h2, _⟩; bv_omega
  have hlog_eq : MaxLogOffCtx pl = ptsToU64 ((ProofLib.Core.V5.progArch arm64V4Arch .erased
      MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 }
      (fun o _ => onExit o)).symAddr (mdpEnvCtx pl ctx m pops sops) 19) .discarded 0#64 := by
    dsimp only [MaxLogOffCtx]; rw [← mdpSymAddr_19 pl]; rfl
  have hheld_log : HeldCtx ctx ⊢ HeldCtx ctx ∗ MaxLogOffCtx pl := by
    dsimp only [HeldCtx]
    exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right _ E.hproto.maxLogOff)
  have hl20_q : ctx ⊢ ptsToU128 ((ProofLib.Core.V5.progArch arm64V4Arch .erased
      MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 }
      (fun o _ => onExit o)).symAddr (mdpEnvCtx pl ctx m pops sops) 93) .discarded
      (word128OfBytesLE lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes 0) := by
    change ctx ⊢ ptsToU128 (mdpSymAddr pl 93) .discarded _
    rw [mdpSymAddr_93]
    refine Entails.trans (hrm_ctx_lanon_20 E.hctx) ?_
    change ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_20AtomId) .discarded _ ⊢ _
    rw [lanon20_split_disc]
    exact sepConj_elim_left _ _
  have hc40_q : ctx ⊢ ptsToU128 ((ProofLib.Core.V5.progArch arm64V4Arch .erased
      MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 }
      (fun o _ => onExit o)).symAddr (mdpEnvCtx pl ctx m pops sops) 94) .discarded
      (word128OfBytesLE libsignal_cli_handshake_cst16_off40Atom.bytes 0) := by
    change ctx ⊢ ptsToU128 (mdpSymAddr pl 94) .discarded _
    rw [mdpSymAddr_94, ← cst16_40_u128]; exact hrm_ctx_hs_cst16_40 E.hctx
  have hheld_l20 : HeldCtx ctx ⊢ HeldCtx ctx ∗ ptsToU128 ((ProofLib.Core.V5.progArch arm64V4Arch .erased
      MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 }
      (fun o _ => onExit o)).symAddr (mdpEnvCtx pl ctx m pops sops) 93) .discarded
      (word128OfBytesLE lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes 0) := by
    dsimp only [HeldCtx]
    exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right _ hl20_q)
  have hheld_c40 : HeldCtx ctx ⊢ HeldCtx ctx ∗ ptsToU128 ((ProofLib.Core.V5.progArch arm64V4Arch .erased
      MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 }
      (fun o _ => onExit o)).symAddr (mdpEnvCtx pl ctx m pops sops) 94) .discarded
      (word128OfBytesLE libsignal_cli_handshake_cst16_off40Atom.bytes 0) := by
    dsimp only [HeldCtx]
    exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right _ hc40_q)
  ipm enter as [hctx, hrec, hsret, hst, hu260, hw0, hbs40, hspeW, hu380, h3bc, h3d8, h3e0, h3e8, hu940, hss, hheap, hret]
  ipm have hheld consuming [hctx] by (Entails.rfl : ctx ⊢ HeldCtx ctx)
  -- Step b507 -> b508 (w0 ≠ 0x8000000000000017)
  v5_ipm_do prog_steps_block
  have hne_sub : (w0 - (9223372036854775814#64 + 17#64) == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h; exact hw0_ne23 (by bv_omega)
  rw [hne_sub]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- Split ab 0 + 0x280 (w0 ++ bs40) into 3 x w128 and ab 0 + 0x940 into 3 x 16B uninit
  have hl8_w0 : (leBytes64 w0).length = 8 := rfl
  let spe48 := leBytes64 w0 ++ bs40
  have hspe48_len : spe48.length = 48 := by simp [spe48, hl8_w0, hl40]
  have h280_q3 : (ptsToU64 (ab 0 + 0x280#64) .full w0 ∗ ptsTo (ab 0 + 0x288#64) .full bs40) =
      (ptsToU128 (ab 0 + 0x280#64) .full (word128OfBytesLE spe48 0) ∗
       ptsToU128 (ab 0 + 0x290#64) .full (word128OfBytesLE (spe48.drop 16) 0) ∗
       ptsToU128 (ab 0 + 0x2a0#64) .full (word128OfBytesLE (spe48.drop 32) 0)) := by
    have hq := split_ptsTo_48_q3 (ab 0 + 0x280#64) hspe48_len
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq
    rw [← hq]; dsimp only [spe48, ptsToU64]
    rw [ptsTo_append (addr := ab 0 + 0x280#64) (by simp [hl8_w0, hl40]),
        hl8_w0, show (ab 0 + 0x280#64) + BitVec.ofNat 64 8 = ab 0 + 0x288#64 by bv_omega]
  ipm have [hs0, hs1, hs2] consuming [hw0, hbs40] by Entails.of_eq h280_q3
  ipm have [hu940_16, hu950_32] consuming [hu940] by u_split_ab (ab 0) 0x940 16 32 0x950
  ipm have [hu950_16, hu960_16] consuming [hu950_32] by u_split_ab (ab 0) 0x950 16 16 0x960
  -- Step b508 up to call sym=49
  v5_ipm_do (prog_enter; prog_steps)
  mdp_exec 49, 22, 5, 1, try_decrypt_from_record_closure_ok E.hctx E.hproto.maxLogOff, tryDecryptFromRecordClosureSpec, [] by
    ipm frame
  ipm intro pure _r0; ipm intro _hcl
  -- Finish b508 -> b509 up to call sym=50 grow_one_spe
  v5_ipm_do prog_steps
  mdp_exec 50, 9, 1, 1, E.hproto.grow_one_spe_ok (ab 0 + 0x3d8#64) 8#64 0 [] pa sa (by decide),
    rawVecGrowOneSpec, [h3d8, h3e0, hheap] by
    ipm goal split left []
    · ipm goal pure
      exact ⟨rfl, h3d8_al, h3d8_16, by decide, by decide, by decide, by omega, by omega⟩
    · simp only [↓reduceIte, emp_sepConj]; ipm frame
  ipm intro pure _r0; ipm intro hgrow
  ipm have ⟨pure errCap, pure errBuf, pure pa1, pure sa1, pure hgp, h3d8, h3e0, hnil_eb, heb_u, heb_blk, hheap1⟩ from hyp hgrow
  rcases hgp with ⟨hcap_pos, _, hcap48, hbuf_nz, hbuf_al, hbuf_bnd, hpa1, hsa1⟩
  rw [show (ab 0 + 0x3d8#64) + 8#64 = ab 0 + 0x3e0#64 by bv_omega] at *
  v5_ipm_do prog_term
  -- Repack ab 0 + 0x280 -> SignalProtocolErrorAnyOwn -> reloc_speAnyOwn to errBuf
  ipm have h280_pair consuming [hs0, hs1, hs2] by Entails.of_eq h280_q3.symm
  ipm have hspe_any consuming [h280_pair, hspeW] by sepImp_mp_swap _ _
  ipm have hrel consuming [hspe_any] by reloc_speAnyOwn m.Block .full (ab 0 + 0x280#64) errBuf (by omega)
  ipm have ⟨pure relBs, pure hrel48, hrelPts, hrelW⟩ from hyp hrel
  have hrel_q3 : ptsTo (ab 0 + 0x280#64) .full relBs =
      (ptsToU128 (ab 0 + 0x280#64) .full (word128OfBytesLE relBs 0) ∗
       ptsToU128 (ab 0 + 0x290#64) .full (word128OfBytesLE (relBs.drop 16) 0) ∗
       ptsToU128 (ab 0 + 0x2a0#64) .full (word128OfBytesLE (relBs.drop 32) 0)) := by
    have hq := split_ptsTo_48_q3 (ab 0 + 0x280#64) hrel48
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq; exact hq
  have heb_split : ptsToUninit (errBuf + BitVec.ofNat 64 ([] : List (BitVec 8)).length) (48 * errCap - ([] : List (BitVec 8)).length) =
      (ptsToUninit errBuf 16 ∗ ptsToUninit (errBuf + 16#64) 16 ∗
       ptsToUninit (errBuf + 32#64) 16 ∗ ptsToUninit (errBuf + 48#64) (48 * (errCap - 1))) := by
    dsimp only [List.length_nil]; rw [Nat.sub_zero, BitVec.add_zero]
    rw [← uninit_merge errBuf 48 (48 * (errCap - 1)) (48 * errCap),
        ← uninit_merge errBuf 32 16 48, ← uninit_merge errBuf 16 16 32]
    simp only [sepConj_assoc]
  ipm have [hr0, hr1, hr2] consuming [hrelPts] by Entails.of_eq hrel_q3
  ipm have [he0, he1, he2, herest] consuming [heb_u] by Entails.of_eq heb_split
  -- Step b510 -> b511 -> b512 -> b516
  v5_ipm_do prog_steps_block
  v5_ipm_do prog_steps_block
  ipm have [hheld, hlog_r] consuming [hheld] by hheld_log
  ipm have hlog_s consuming [hlog_r] by Entails.of_eq hlog_eq
  v5_ipm_do prog_steps_block
  -- Step b516 (no_alloc_shim + rust_alloc(17, 1)) -> b517
  v5_ipm_do prog_enter
  mdp_exec 14, 15, 0, 0, E.noAllocShimOk, rustNoAllocShimSpec, [] by
    ipm frame
  ipm intro _hshim
  v5_ipm_do prog_steps
  mdp_exec 15, 14, 2, 1, E.allocOk 17 1 pa1 sa1, mdpAllocSpec, [hheap1] by
    ipm goal split left []
    · ipm goal pure; exact ⟨rfl, rfl, by decide, by decide, by decide, by decide, by omega, by omega⟩
    · ipm frame
  ipm intro pure buf17; ipm intro halloc
  ipm have ⟨pure hb17_p, hb17_u, hb17_blk, hheap2⟩ from hyp halloc
  rcases hb17_p with ⟨hb17_nz, _, hb17_bnd⟩
  v5_ipm_do prog_steps
  rw [beq_eq_false_iff_ne.mpr hb17_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- Reclaim ab 0 + 0x280 (48B) & ab 0 + 0x940 (48B), split buf17 & ab 0 + 0x280 for b517!
  -- Wait: b517 writes to buf17+16, buf17, ab 0 + 0x280 (16B), 0x290 (8B), 0x298 (8B), 0x2a0 (1B).
  -- We can split hr0/hr1/hr2 (already initialized!) directly for b517 stores, OR reclaim after b556!
  -- Wait: b517 stores into ab 0 + 0x280..0x2a1 which are currently ptsToU128 (hr0, hr1, hr2)!
  -- Split hr1 (16B -> 8B + 8B) and hr2 (16B -> 1B + 15B) directly via ptsTo_append (no ElimBupd needed at b517!).
  have hhr1_split : ptsToU128 (ab 0 + 0x290#64) .full (word128OfBytesLE (relBs.drop 16) 0) =
      (ptsTo (ab 0 + 0x290#64) .full ((leBytes128 (word128OfBytesLE (relBs.drop 16) 0)).take 8) ∗
       ptsTo (ab 0 + 0x298#64) .full ((leBytes128 (word128OfBytesLE (relBs.drop 16) 0)).drop 8)) := by
    dsimp only [ptsToU128]
    conv_lhs => rw [← List.take_append_drop 8 (leBytes128 (word128OfBytesLE (relBs.drop 16) 0))]
    rw [ptsTo_append (addr := ab 0 + 0x290#64) (by simp),
        show ((leBytes128 (word128OfBytesLE (relBs.drop 16) 0)).take 8).length = 8 by simp,
        show (ab 0 + 0x290#64) + BitVec.ofNat 64 8 = ab 0 + 0x298#64 by bv_omega]
  have hhr2_split : ptsToU128 (ab 0 + 0x2a0#64) .full (word128OfBytesLE (relBs.drop 32) 0) =
      (ptsTo (ab 0 + 0x2a0#64) .full ((leBytes128 (word128OfBytesLE (relBs.drop 32) 0)).take 1) ∗
       ptsTo (ab 0 + 0x2a1#64) .full ((leBytes128 (word128OfBytesLE (relBs.drop 32) 0)).drop 1)) := by
    dsimp only [ptsToU128]
    conv_lhs => rw [← List.take_append_drop 1 (leBytes128 (word128OfBytesLE (relBs.drop 32) 0))]
    rw [ptsTo_append (addr := ab 0 + 0x2a0#64) (by simp),
        show ((leBytes128 (word128OfBytesLE (relBs.drop 32) 0)).take 1).length = 1 by simp,
        show (ab 0 + 0x2a0#64) + BitVec.ofNat 64 1 = ab 0 + 0x2a1#64 by bv_omega]
  ipm have [hb17_16, hb17_1] consuming [hb17_u] by
    Entails.of_eq (uninit_merge buf17 16 1 17).symm
  ipm have [h290_old, h298_old] consuming [hr1] by Entails.of_eq hhr1_split
  ipm have [h2a0_old, h2a1] consuming [hr2] by Entails.of_eq hhr2_split
  ipm ctx rename H20 to h940_0
  ipm ctx rename H21 to h950_0
  ipm ctx rename H22 to h960_0
  ipm ctx rename H111 to heb_0
  ipm ctx rename H11 to heb_1
  ipm ctx rename H1 to heb_2
  ipm ctx rename H to h3e8_1
  ipm have [hheld, hl20_p] consuming [hheld] by hheld_l20
  ipm have hl20_s consuming [hl20_p] by Entails.rfl
  ipm have [hheld, hc40_p] consuming [hheld] by hheld_c40
  ipm have hc40_s consuming [hc40_p] by Entails.rfl
  -- Step b517 -> b556
  v5_ipm_do prog_steps_block
  -- Step b556 (call sym=2 drop_glue<SessionStructure>) -> b557
  v5_ipm_do (prog_enter; prog_steps)
  mdp_exec 2, 9, 1, 1, handshake_drop_glue_session_structure_hrm_ok m (ab 0 + 0xaa0#64) sdErr
    (pa1 - mallocPhysCost 17) (sa1 - mallocSlotsCost 17) E.hpl E.hctx E.hs.runtimeCtx E.hm,
    dropGlueSessionStructureSpec, [hss, hheap2] by
    ipm goal split left []; · ipm goal pure; rfl
    ipm frame
  ipm intro pure _r0; ipm intro hdrop_ss
  ipm have [huaa0, hheap3] from hyp hdrop_ss
  dsimp only [ProofLib.V4.wpOps]
  v5_ipm_do prog_term
  -- Now at b557 (ElimBupd)! Pack errBuf SpeSliceOwn 1, buf17, tail40, reclaim ab 0 + 0x280 (8B) and ab 0 + 0x940 (48B)
  dsimp only [Val.encodeLE, Val.as64, Val.asInt, Val.as128, ↓reduceDIte] at *
  let tail15 := (leBytes128 (word128OfBytesLE (relBs.drop 32) 0)).drop 1
  have ht15 : tail15.length = 15 := by dsimp only [tail15]; simp
  have hl8_18 : (leBytes64 0x8000000000000018#64).length = 8 := rfl
  have hl8_17 : (leBytes64 17#64).length = 8 := rfl
  have hl8_buf : (leBytes64 buf17).length = 8 := rfl
  have hc40_split : ptsToU128 (ab 0 + 0x280#64) .full
        (word128OfBytesLE libsignal_cli_handshake_cst16_off40Atom.bytes 0) =
      (ptsToU64 (ab 0 + 0x280#64) .full 0x8000000000000018#64 ∗ ptsToU64 (ab 0 + 0x288#64) .full 17#64) := by
    have hb : libsignal_cli_handshake_cst16_off40Atom.bytes =
        leBytes64 0x8000000000000018#64 ++ leBytes64 17#64 := by decide
    dsimp only [ptsToU128, ptsToU64]
    rw [leBytes128_word128_exact (by decide), hb,
        ptsTo_append (addr := ab 0 + 0x280#64) (by simp [hl8_18, hl8_17]),
        hl8_18, show (ab 0 + 0x280#64) + BitVec.ofNat 64 8 = ab 0 + 0x288#64 by bv_omega]
  let tail40 := leBytes64 17#64 ++ leBytes64 buf17 ++ leBytes64 17#64 ++ ([3#8] ++ tail15)
  have ht40 : tail40.length = 40 := by simp [tail40, hl8_17, hl8_buf, ht15]
  have hpack40 : (ptsToU64 (ab 0 + 0x288#64) .full 17#64 ∗
      ptsToU64 (ab 0 + 0x290#64) .full buf17 ∗
      ptsToU64 (ab 0 + 0x298#64) .full 17#64 ∗
      ptsToU8 (ab 0 + 0x2a0#64) .full 3#8 ∗
      ptsTo (ab 0 + 0x2a1#64) .full tail15) =
      ptsTo (ab 0 + 0x288#64) .full tail40 := by
    dsimp only [tail40, ptsToU64, ptsToU8]; simp only [List.append_assoc]
    rw [ptsTo_append (addr := ab 0 + 0x288#64) (by simp [hl8_17, hl8_buf, ht15]),
        hl8_17, show (ab 0 + 0x288#64) + BitVec.ofNat 64 8 = ab 0 + 0x290#64 by bv_omega,
        ptsTo_append (addr := ab 0 + 0x290#64) (by simp [hl8_17, hl8_buf, ht15]),
        hl8_buf, show (ab 0 + 0x290#64) + BitVec.ofNat 64 8 = ab 0 + 0x298#64 by bv_omega,
        ptsTo_append (addr := ab 0 + 0x298#64) (by simp [hl8_17, ht15]),
        hl8_17, show (ab 0 + 0x298#64) + BitVec.ofNat 64 8 = ab 0 + 0x2a0#64 by bv_omega,
        ptsTo_append (addr := ab 0 + 0x2a0#64) (by simp [ht15]),
        show ([3#8] : List (BitVec 8)).length = 1 from rfl,
        show (ab 0 + 0x2a0#64) + BitVec.ofNat 64 1 = ab 0 + 0x2a1#64 by bv_omega]
  -- Pack errBuf (from b510 stores) into SpeSliceOwn 1
  -- Stores across b508 (3: 0x940, 0x950, 0x960), b510 (4: errBuf, errBuf+16, errBuf+32, 0x3e8),
  -- b517 (6: buf17+16, 0x298, buf17, 0x280, 0x290, 0x2a0)
  -- LIFO names:
  -- b517: H=0x2a0, H1=0x290, H11=0x280, H111=buf17, H1111=0x298, H11111=buf17+16
  -- b510: H111111=0x3e8, H1111111=errBuf+32, H11111111=errBuf+16, H111111111=errBuf
  -- b508: H1111111111=0x960, H11111111111=0x950, H111111111111=0x940
  ipm have hbuf17_bytes consuming [H111, H11111] by
    Entails.of_eq (lanon20_bytes_q0_b16 buf17 hb17_bnd)
  ipm have hwand consuming [hbuf17_bytes, hb17_blk] by
    pack_dec_failed_spe_wand m.Block a.pollSretPtr buf17 tail15 hsret48 hb17_nz hb17_bnd ht15
  ipm have [h280_tag, h288_17] consuming [H11] by Entails.of_eq hc40_split
  ipm update hu280_8 consuming [h280_tag] by u_reclaim8 _ _
  ipm have htail40 consuming [h288_17, H1, H1111, H, h2a1] by Entails.of_eq hpack40
  ipm have heb_pts consuming [heb_0, heb_1, heb_2] by
    Entails.of_eq (split_ptsTo_48_q3 errBuf hrel48).symm
  ipm have heb_spe consuming [heb_pts, hrelW] by sepImp_mp_swap _ _
  ipm have hspe1 consuming [heb_spe] by
    Entails.of_eq (by dsimp only [SpeSliceOwn]; rw [sepConj_emp] :
      SignalProtocolErrorAnyOwn m.Block errBuf .full = SpeSliceOwn m.Block errBuf 1)
  ipm update hu940_16' consuming [h940_0] by u_reclaim16 _ _
  ipm update hu950_16' consuming [h950_0] by u_reclaim16 _ _
  ipm update hu960_16' consuming [h960_0] by u_reclaim16 _ _
  ipm have hu940_32 consuming [hu940_16', hu950_16'] by
    Entails.of_eq (uninit_merge_off (ab 0) 0x940 16 16 0x950 32)
  ipm have hu940_48 consuming [hu940_32, hu960_16'] by
    Entails.of_eq (uninit_merge_off (ab 0) 0x940 32 16 0x960 48)
  have hc_ne : errCap ≠ 0 := by omega
  ipm have hbuf_if consuming [hspe1, herest, heb_blk] by
    Entails.of_eq (by simp only [hc_ne, ↓reduceIte] :
      (SpeSliceOwn m.Block errBuf 1 ∗ ptsToUninit (errBuf + 48#64) (48 * (errCap - 1)) ∗ m.Block errBuf (48 * errCap)) =
      (if errCap = 0 then emp else SpeSliceOwn m.Block errBuf 1 ∗
        ptsToUninit (errBuf + BitVec.ofNat 64 (48 * 1)) (48 * (errCap - 1)) ∗ m.Block errBuf (48 * errCap)))
  -- Step b557 -> b560 -> b562 -> b564 -> b565
  ipm goal apply by mdp_drop_spe_vec_b557 E ab retPost tailPost a
    (pa := pa1 - mallocPhysCost 17) (sa := sa1 - mallocSlotsCost 17)
    (errCap := errCap) (errLen := 1) (errBuf := errBuf) (w0 := 0x8000000000000018#64) (v28 := v28)
    hcap_pos hcap48 (fun _ => hbuf_bnd)
  ipm goal split left [h3e0]; · ipm goal exact h3e0
  ipm goal split left [h3e8_1]; · ipm goal exact h3e8_1
  ipm goal split left [hbuf_if]; · ipm goal exact hbuf_if
  ipm goal split left [hheap3]; · ipm goal exact hheap3
  ipm intro h560_in
  ipm have [hu3e0_16, hbuf_u, hheap4] from hyp h560_in
  ipm goal apply by mdp_rawvec_dealloc_and_err_b560 E ab retPost tailPost a
    (pa := pa1 - mallocPhysCost 17) (sa := sa1 - mallocSlotsCost 17)
    (errCap := errCap) (errBuf := errBuf) (w0 := 0x8000000000000018#64) (v28 := v28)
    (tail40 := tail40) (prev := prev) (curr := some sd) hcap48 (fun _ => hbuf_nz) (by decide) ht40
  ipm goal split left [hrec]; · ipm goal exact hrec
  ipm goal split left [hsret]; · ipm goal exact hsret
  ipm goal split left [hst]; · ipm goal exact hst
  ipm goal split left [hu260]; · ipm goal exact hu260
  ipm goal split left [htail40]; · ipm goal exact htail40
  ipm goal split left [hu380]; · ipm goal exact hu380
  ipm goal split left [h3d8]; · ipm goal exact h3d8
  ipm goal split left [hbuf_u]; · ipm goal exact hbuf_u
  ipm goal split left [hheap4]; · ipm goal exact hheap4
  ipm goal split left [hwand]; · ipm goal exact hwand
  ipm intro hfin
  ipm have [hurec, hpoll, hst1, hu260', hu288_40, h380', hu3d8_8, hheap5] from hyp hfin
  ipm have hu280_48 consuming [hu280_8, hu288_40] by
    Entails.of_eq (uninit_merge_off (ab 0) 0x280 8 40 0x288 48)
  ipm have hu3d8_24 consuming [hu3d8_8, hu3e0_16] by
    Entails.of_eq (uninit_merge_off (ab 0) 0x3d8 8 16 0x3e0 24)
  ipm have hret1 consuming [hret] by AtomSep.sepForall_elim _ (pa1 - mallocPhysCost 17)
  ipm have hret2 consuming [hret1] by AtomSep.sepForall_elim _ (sa1 - mallocSlotsCost 17)
  ipm have hret3 consuming [hret2] by AtomSep.sepForall_elim _ tail40
  ipm goal apply hyp hret3
  ipm goal split left []; · ipm goal pure; exact ⟨by omega, by omega, ht40⟩
  ipm frame

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a3
